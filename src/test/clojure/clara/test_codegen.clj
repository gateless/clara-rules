(ns clara.test-codegen
  "The node expressions that the generators of `clara.rules.compiler.expr`, e.g.
   `expr/compile-condition`, build: `fn*` and `let*` with keys looked up by keyword, and no map
   destructuring but a condition's `:args` of any shape other than `{:keys [...]}`, optionally with
   `:as`, which stay in a `let` of their own. Most tests build a session from rules that use the
   env, `:args`, result bindings, a test, an accumulator, a join filter and an RHS, then check both
   what the rules do and the forms. Also the ways a caller changes what is compiled: the
   `:unroll-fact-destructuring` and `:node-fn-wrapper` options of `com/mk-session`, and
   `expr/set-global-production-transform-opts!`."
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.durability :as d]
            [clara.rules.dsl :as dsl]
            [clara.rules.engine :as eng]
            [clojure.core.cache.wrapped :as cache]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]))

(def ^:private out-query
  (dsl/parse-query [] [[?out <- :out]]))

(defn- ->env-productions
  "A rule, and `out-query`. The rule's expressions capture the locals `limit` and `offset` as their
   env. It has an alpha condition with `:args`, the env and a result binding; a test on a token binding and the
   env; a join filter with `:args`, an element binding and a token binding; an accumulator whose
   condition uses the env and no `:args`; and an RHS that uses some of its bindings and the env."
  [limit offset]
  [(dsl/parse-rule [[?a <- :in/a [{:keys [v]}] (= ?v v) (< v limit)]
                    [:test (pos? (+ ?v offset))]
                    [:in/b [{:keys [w]}] (= ?w w) (> ?w ?v)]
                    [?n <- (acc/count) :from [:in/c (< (:w this) limit)]]]
                   (r/insert! {:type :out :v ?v :w ?w :n ?n :offset offset}))
   out-query])

(defn- build-session-recording-exprs
  "Builds a session of `productions` from an empty expression cache, recording every generated
   expression the expression sharing key fn is given, which is every one but a precompiled RHS.
   `options` are more options of `com/mk-session`. Returns the session and the `[expr-kind expr]`
   pairs recorded."
  ([productions]
   (build-session-recording-exprs productions {}))
  ([productions options]
   (let [recorded (atom [])
         session (com/mk-session (into [productions
                                        :fact-type-fn :type
                                        :cache false
                                        :compiler-cache (cache/basic-cache-factory {})
                                        :expr-sharing-key-fn (fn record-expr [{:keys [expr-kind expr ns-name]}]
                                                               (swap! recorded conj [expr-kind expr])
                                                               [expr-kind expr ns-name])]
                                       cat
                                       options))]
     {:session session
      :exprs @recorded})))

(defn- get-subforms
  "Every seq within `form`, `form` included."
  [form]
  (filter seq? (tree-seq coll? seq form)))

(defn- get-destructuring-maps
  "Every map within `form` that holds `:keys`, the shape of the map destructuring these rules use."
  [form]
  (filter #(and (map? %) (contains? % :keys))
          (tree-seq coll? seq form)))

(defn- get-rule-rhs-exprs
  "The `:action-expr` forms of `exprs` with a body. `out-query`'s production node has a nil one."
  [exprs]
  (into []
        (keep (fn [[expr-kind expr]]
                (when (and (= :action-expr expr-kind) (some? (last expr)))
                  expr)))
        exprs))

(defn- fire-out-query
  [session & facts]
  (into #{}
        (map :?out)
        (-> session
            (r/insert-all facts)
            r/fire-rules
            (r/query out-query))))

(deftest test-generated-forms-run-the-rules
  (let [{:keys [session]} (build-session-recording-exprs (->env-productions 10 1))]
    (is (= #{{:type :out :v 3 :w 5 :n 1 :offset 1}}
           (fire-out-query session
                           {:type :in/a :v 3}
                           ;; Fails the alpha condition's env constraint.
                           {:type :in/a :v 12}
                           ;; Fails the test, by the env's offset.
                           {:type :in/a :v -5}
                           ;; Fails the join filter for ?v 3, passes it for ?v -5.
                           {:type :in/b :w 1}
                           {:type :in/b :w 5}
                           ;; The accumulator counts only the first, by the env's limit.
                           {:type :in/c :w 2}
                           {:type :in/c :w 20}))
        "every constraint, test, join filter, accumulator and RHS sees its bindings and the env")))

(deftest test-generated-forms-have-no-map-destructuring
  (let [{:keys [exprs]} (build-session-recording-exprs (->env-productions 10 1))
        expr-kinds (into #{} (map first) exprs)]
    (is (= #{:alpha-expr :test-expr :join-filter-expr :accum-expr :action-expr}
           expr-kinds)
        "the rules generate every kind of expression")
    (doseq [[expr-kind expr] exprs
            :let [subforms (get-subforms expr)
                  [_ _ params] expr]]
      (testing (format "%s %s" expr-kind (pr-str expr))
        (is (= 'fn* (first expr))
            "the fn is a `fn*`")
        (is (and (vector? params) (every? simple-symbol? params))
            "the fn's params are simple symbols")
        (is (not-any? #(= `fn (first %)) subforms)
            "no `clojure.core/fn`")
        (is (not-any? #(= `let (first %)) subforms)
            "no `clojure.core/let`, since every `:args` is `{:keys [...]}`")
        (is (empty? (get-destructuring-maps expr))
            "no map destructuring, since every `:args` is unrolled")
        (is (not-any? #(= `get (first %)) subforms)
            "keys are looked up by keyword, not `get`")))
    (testing "each kind that captures the env looks its keys up by keyword"
      (doseq [expr (into (get-rule-rhs-exprs exprs)
                         (keep (fn [[expr-kind expr]]
                                 (when (#{:test-expr :join-filter-expr :accum-expr} expr-kind)
                                   expr)))
                         exprs)]
        (is (some #{'(:offset ?__env__)} (get-subforms expr))
            (pr-str expr))))))

(deftest test-generated-forms-without-env-or-args
  (testing "a rule with no env and no `:args` generates no let for either"
    (let [rule (dsl/parse-rule [[:in/a (= ?v (:v this))]
                                [:test (pos? ?v)]]
                               (r/insert! {:type :out :v ?v}))
          {:keys [session exprs]} (build-session-recording-exprs
                                   [rule out-query])]
      (is (= #{{:type :out :v 2}}
             (fire-out-query session {:type :in/a :v 2} {:type :in/a :v -2})))
      (is (not-any? #(= `let (first %))
                    (mapcat (comp get-subforms second) exprs))
          "no `clojure.core/let` at all")
      (is (= ['(fn* PN-AE [?__token__ ?__env__]
                    (let* [?__token-bindings__ (:bindings ?__token__)
                           ?v (:?v ?__token-bindings__)]
                      (r/insert! {:type :out :v ?v})))]
             (get-rule-rhs-exprs exprs))
          "the RHS takes its bindings from the token by keyword"))))

(deftest test-keyword-lookup-bindings
  (is (= '[limit (:limit ?__env__) offset (:offset ?__env__)]
         (expr/->keyword-lookup-bindings '?__env__ [:limit :offset]))
      "a simple keyword is its own lookup")
  (is (= '[limit (:limit ?__env__) ns-key (:ns-key ?__env__)]
         (expr/->keyword-lookup-bindings '?__env__ ['limit :a/ns-key]))
      "a symbol or namespaced key is looked up by its name alone, as `{:keys [...]}` did")
  (is (= [] (expr/->keyword-lookup-bindings '?__env__ nil))))

(deftest test-token-binding-lookups
  (is (= '[?__token-bindings__ (:bindings ?__token__) ?v (:?v ?__token-bindings__)]
         (expr/->token-binding-lookups [:?v])))
  (is (= [] (expr/->token-binding-lookups []))
      "no bindings, no lookup of the token's `:bindings`"))

(deftest test-nested-let-forms
  (is (= 'body (expr/->nested-let-forms [] 'body))
      "no bindings, no let")
  (is (= '(let* [a 1 b 2] body)
         (expr/->nested-let-forms '[a 1 b 2] 'body))
      "simple symbol targets share one `let*`")
  (is (= `(~'let* [~'a 1]
                  (let [{:keys [~'v]} ~'?__fact__]
                    (~'let* [~'b 2] ~'body)))
         (expr/->nested-let-forms '[a 1 {:keys [v]} ?__fact__ b 2] 'body))
      "a destructuring target gets a `clojure.core/let` of its own, in binding order"))

(deftest test-generated-forms-hold-no-source-position
  (testing "a form clara builds carries no `:line` or `:column` of clara's own source"
    ;; Read by `read-string`, so the rule's own code carries no position either.
    (let [rule (assoc (read-string "{:name \"no-position-rule\"
                                     :env {:limit 10}
                                     :lhs [{:type :in/a :constraints [(= ?v (:v this)) (< ?v limit)]}
                                           {:type :in/b
                                            :args [{:keys [w]}]
                                            :constraints [(= ?w w) (> ?w ?v)]}]
                                     :rhs (clara.rules/insert! {:type :out :v ?v :limit limit})}")
                      :ns-name (ns-name *ns*))
          {:keys [exprs]} (build-session-recording-exprs [rule])
          positioned (for [[_ expr] exprs
                           subform (tree-seq coll? seq expr)
                           :let [{:keys [line column]} (meta subform)]
                           :when (or line column)]
                       subform)]
      (is (seq exprs))
      (is (empty? positioned)
          (pr-str (mapv #(binding [*print-meta* true] (pr-str %)) positioned))))))

(def ^:private unrolled
  "The `compile-expr-opts` that unroll fact destructuring."
  {:unroll-fact-destructuring true})

(deftest test-fact-destructuring-bindings
  (is (= '[a (:a ?__fact__) b (:b ?__fact__)]
         (expr/->fact-destructuring-bindings '{:keys [a b]} unrolled))
      "each key is looked up on the fact by keyword")
  (is (= '[f ?__fact__ a (:a ?__fact__)]
         (expr/->fact-destructuring-bindings '{:keys [a] :as f} unrolled))
      "the `:as` local is bound first")
  (is (= '[type (:fact/type ?__fact__)]
         (expr/->fact-destructuring-bindings '{:keys [fact/type]} unrolled))
      "a namespaced key binds its name and looks up the namespaced keyword")
  (is (= 'String
         (-> (expr/->fact-destructuring-bindings '{:keys [^String s]} unrolled) first meta :tag)
         (-> (expr/->fact-destructuring-bindings '{:keys [^String x/s]} unrolled) first meta :tag))
      "a local keeps its type hint")
  (testing "any other destructuring is bound as it is, for a `let` of its own"
    (doseq [destructured-fact '[f
                                [a b]
                                {v :v}
                                {:keys [v] :or {v 0}}
                                {:keys [v] :strs [w]}
                                {:keys [:v]}
                                {:keys [v] :as [a]}]]
      (is (= [destructured-fact '?__fact__]
             (expr/->fact-destructuring-bindings destructured-fact unrolled))
          (pr-str destructured-fact))))
  (is (= '[{:keys [a] :as f} ?__fact__]
         (expr/->fact-destructuring-bindings '{:keys [a] :as f} {:unroll-fact-destructuring false}))
      "nothing is unrolled when `:unroll-fact-destructuring` is false"))

(deftest test-keys-only-args-are-unrolled
  (let [rule (dsl/parse-rule [[:in/a [{:keys [v fact/kind] :as a}] (= ?v v) (= ?kind kind) (= ?a a)]
                              [:in/b [{:keys [w ^String label]}] (= ?w w) (> ?w ?v) (= ?label (.toUpperCase label))]]
                             (r/insert! {:type :out :v ?v :w ?w :kind ?kind :label ?label :a-type (:type ?a)}))
        {:keys [session exprs]} (build-session-recording-exprs [rule out-query])
        subforms (mapcat (comp get-subforms second) exprs)]
    (is (= #{{:type :out :v 1 :w 2 :kind :k :label "X" :a-type :in/a}}
           (fire-out-query session
                           {:type :in/a :v 1 :fact/kind :k}
                           {:type :in/b :w 2 :label "x"}
                           ;; Fails the join filter.
                           {:type :in/b :w 0 :label "y"}))
        "keys, a namespaced key, `:as` and a hinted key bind as `{:keys [...]}` destructuring did")
    (is (not-any? #(= `let (first %)) subforms)
        "no `clojure.core/let`")
    (is (empty? (mapcat get-destructuring-maps (map second exprs)))
        "no map destructuring")
    (is (some #{'(:fact/kind ?__fact__)} subforms)
        "a namespaced key is looked up by its namespaced keyword")
    (is (some #{'(:label ?__fact__)} subforms)
        "the join filter looks its keys up too")))

(deftest test-other-args-keep-a-let
  (let [rule (dsl/parse-rule [[:in/a [{v :v}] (= ?v v)]
                              [:in/b [{:keys [w] :or {w 5}}] (= ?w w) (> ?w ?v)]]
                             (r/insert! {:type :out :v ?v :w ?w}))
        {:keys [session exprs]} (build-session-recording-exprs [rule out-query])
        lets (filter #(= `let (first %)) (mapcat (comp get-subforms second) exprs))]
    (is (= #{{:type :out :v 1 :w 5}}
           (fire-out-query session {:type :in/a :v 1} {:type :in/b}))
        "the destructuring still binds, `:or` default included")
    (is (= '#{{v :v} {:keys [w] :or {w 5}}}
           (into #{} (map (comp first second)) lets))
        "each pattern stays in a `clojure.core/let` of its own")))

(deftest test-unroll-fact-destructuring-false
  (let [rule (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]
                              [:in/b [{:keys [w]}] (= ?w w) (> ?w ?v)]]
                             (r/insert! {:type :out :v ?v :w ?w}))
        {:keys [session exprs]} (build-session-recording-exprs [rule out-query]
                                                               {:unroll-fact-destructuring false})
        lets (filter #(= `let (first %)) (mapcat (comp get-subforms second) exprs))]
    (is (= #{{:type :out :v 1 :w 2}}
           (fire-out-query session {:type :in/a :v 1} {:type :in/b :w 2} {:type :in/b :w 0})))
    (is (= '#{{:keys [v]} {:keys [w]}}
           (into #{} (map (comp first second)) lets))
        "each `:args` stays in a `clojure.core/let`, the alpha nodes' and the join filter's")))

(defn- replace-before-marker
  "Returns `form` with each `:before` replaced by `:after`, or `form` itself when it holds none."
  [form]
  (if (some #{:before} (tree-seq coll? seq form))
    (walk/postwalk-replace {:before :after} form)
    form))

(defn- replace-before-marker-transform
  "A production transform fn, see `expr/set-global-production-transform-opts!`, that replaces
   `:before` with `:after` in a production's `:lhs` and `:rhs`. Idempotent, and returns `production`
   itself when it holds no `:before`."
  [{:keys [lhs rhs] :as production}]
  (let [transformed-lhs (replace-before-marker lhs)
        transformed-rhs (some-> rhs replace-before-marker)]
    (if (and (identical? lhs transformed-lhs)
             (identical? rhs transformed-rhs))
      production
      (cond-> (assoc production :lhs transformed-lhs)
        rhs (assoc :rhs transformed-rhs)))))

(defn- call-with-production-transform
  "Calls `f` with `transform-fn` set as the global production transform fn, and clears it after."
  [transform-fn f]
  (expr/set-global-production-transform-opts! {:transform-fn transform-fn})
  (try
    (f)
    (finally
      (expr/set-global-production-transform-opts! nil))))

(defn- eval-marker-rule
  "Defines the rule `marker-rule` in this namespace by `r/defrule`, and returns its production."
  []
  (binding [*ns* (the-ns 'clara.test-codegen)]
    (eval '(clara.rules/defrule marker-rule
             [:in/a [{:keys [v]}] (= ?v v)]
             =>
             (clara.rules/insert! {:type :out :v ?v :marker :before}))))
  ((ns-resolve 'clara.test-codegen 'marker-rule)))

(deftest test-production-transform
  (try
    (testing "`defrule` defines the transformed rule, with its RHS precompiled from it"
      (let [rule (call-with-production-transform replace-before-marker-transform eval-marker-rule)
            {:keys [session exprs]} (build-session-recording-exprs [rule out-query])]
        (is (= '(do (clara.rules/insert! {:type :out :v ?v :marker :after})) (:rhs rule)))
        (is (some? (:handler rule)))
        (is (empty? (get-rule-rhs-exprs exprs))
            "the precompiled RHS is used")
        (is (= #{{:type :out :v 1 :marker :after}}
               (fire-out-query session {:type :in/a :v 1})))
        (testing "and `mk-session` transforms it again to the same rule, keeping the handler"
          (let [{:keys [session exprs]} (call-with-production-transform
                                         replace-before-marker-transform
                                         #(build-session-recording-exprs [rule out-query]))]
            (is (empty? (get-rule-rhs-exprs exprs)))
            (is (= #{{:type :out :v 1 :marker :after}}
                   (fire-out-query session {:type :in/a :v 1})))))))
    (testing "`mk-session` transforms a rule defined before the transform was set"
      (let [rule (eval-marker-rule)
            {:keys [session exprs]} (call-with-production-transform
                                     replace-before-marker-transform
                                     #(build-session-recording-exprs [rule out-query]))]
        (is (some? (:handler rule)))
        (is (= 1 (count (get-rule-rhs-exprs exprs)))
            "the handler is dropped, so the RHS is compiled from the transformed form")
        (is (= #{{:type :out :v 1 :marker :after}}
               (fire-out-query session {:type :in/a :v 1})))))
    (finally
      (ns-unmap 'clara.test-codegen 'marker-rule))))

(deftest test-production-transform-of-a-query
  (let [query (dsl/parse-query [] [[?out <- :out (= :before (:marker this))]])
        rule (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                             (r/insert! {:type :out :v ?v :marker :after}))
        session (call-with-production-transform
                 replace-before-marker-transform
                 #(com/mk-session [[rule query] :fact-type-fn :type :cache false]))
        results (-> session
                    (r/insert {:type :in/a :v 1})
                    r/fire-rules
                    (r/query query))]
    (is (= [{:type :out :v 1 :marker :after}]
           (mapv :?out results))
        "the transformed query is found by the original")))

(defn- ->counting-node-fn-wrapper
  "Returns a `:node-fn-wrapper` that records the args of each of its calls in `wrapped`, and wraps
   each node fn to count its calls by expr kind in `called`."
  [wrapped called]
  (fn wrap-node-fn [{:keys [expr-kind] :as wrapper-args} node-fn]
    (swap! wrapped conj wrapper-args)
    (fn counted-node-fn [& args]
      (swap! called update expr-kind (fnil inc 0))
      (apply node-fn args))))

(deftest test-node-fn-wrapper
  (let [wrapped (atom [])
        called (atom {})
        node-fn-wrapper (->counting-node-fn-wrapper wrapped called)
        {:keys [session]} (build-session-recording-exprs (->env-productions 10 1)
                                                         {:node-fn-wrapper node-fn-wrapper})
        all-expr-kinds #{:alpha-expr :test-expr :join-filter-expr :accum-expr :action-expr}]
    (is (= all-expr-kinds (into #{} (map :expr-kind) @wrapped))
        "every node fn is wrapped")
    (is (every? (comp int? :node-id) @wrapped))
    (is (every? (comp :compile-ctx :compilation-ctx) @wrapped)
        "the wrapper sees the compile-ctx at build")
    (is (= #{{:type :out :v 3 :w 5 :n 1 :offset 1}}
           (fire-out-query session {:type :in/a :v 3} {:type :in/b :w 5} {:type :in/c :w 2})))
    (is (= all-expr-kinds (set (keys @called)))
        "the session calls the wrapped fns")
    (testing "a restored rulebase's node fns are wrapped too, the stored expressions in hand"
      (let [restored-wrapped (atom [])
            expr-lookup (-> session eng/components :rulebase :node-expr-fn-lookup (update-vals second))]
        (d/reconstruct-node-expr-fn-lookup expr-lookup
                                           {:node-fn-wrapper (->counting-node-fn-wrapper restored-wrapped (atom {}))
                                            :compiler-cache false})
        (is (= (count @wrapped) (count @restored-wrapped)))
        (is (every? (fn [{:keys [expr-kind compilation-ctx]}]
                      (seq? (get compilation-ctx expr-kind)))
                    @restored-wrapped))))))

(def ^:private string-length-rule
  (dsl/parse-rule [[:in/a [{:keys [s]}] (= ?n (.length ^String s))]]
                  (r/insert! {:type :out :n ?n})))

(def ^:private char-sequence-length-rule
  ;; `=` to `string-length-rule`, but not strictly equivalent: only the type hint differs.
  (dsl/parse-rule [[:in/a [{:keys [s]}] (= ?n (.length ^CharSequence s))]]
                  (r/insert! {:type :out :n ?n})))

(defn- build-session
  [productions & options]
  (com/mk-session (into [productions :fact-type-fn :type :cache false] options)))

(defn- get-production-count
  [session]
  (-> session eng/components :rulebase :productions count))

(defn- fire-out-query-results
  "The `?out` of each result of `out-query`, duplicates kept, after `facts` are inserted and fired."
  [session & facts]
  (mapv :?out (-> session (r/insert-all facts) r/fire-rules (r/query out-query))))

(deftest test-productions-are-deduped-by-strict-equivalence
  (testing "strictly equivalent productions are one production, whatever their source position"
    (let [moved-rule (update string-length-rule :rhs vary-meta assoc :line 1000)
          session (build-session [string-length-rule moved-rule out-query])]
      (is (= 2 (get-production-count session)))
      (is (= [{:type :out :n 3}]
             (fire-out-query-results session {:type :in/a :s "abc"})))))
  (testing "productions that only `=` equates are kept apart, since they compile differently"
    (let [session (build-session [string-length-rule char-sequence-length-rule out-query])]
      (is (= 3 (get-production-count session)))
      (is (= [{:type :out :n 3} {:type :out :n 3}]
             (fire-out-query-results session {:type :in/a :s "abc"})))))
  (testing "`:expr-strict-equiv-fn` `identity` dedupes by `=`, as earlier versions did"
    (let [session (build-session [string-length-rule char-sequence-length-rule out-query]
                                 :expr-strict-equiv-fn identity)]
      (is (= 2 (get-production-count session)))))
  (testing "named productions that only `=` equates have non-unique names"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Non-unique production names"
                          (build-session [(assoc string-length-rule :name "dup")
                                          (assoc char-sequence-length-rule :name "dup")])))))

;; Defined at the top level: in a `let`, `dsl/parse-query` would capture the locals as an `:env`.
(def ^:private string-length-query
  (dsl/parse-query [] [[?out <- :out (= 3 (.length ^String (:s this)))]]))

(def ^:private char-sequence-length-query
  (dsl/parse-query [] [[?out <- :out (= 3 (.length ^CharSequence (:s this)))]]))

(deftest test-ambiguous-query-maps-throw
  (is (= string-length-query char-sequence-length-query))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"ambiguous"
                        (build-session [string-length-query char-sequence-length-query]))
      "two query nodes, which a query by the map cannot tell apart"))

(def ^:private before-marker-query
  (dsl/parse-query [] [[?out <- :out (= :before (:marker this))]]))

(def ^:private after-marker-query
  (dsl/parse-query [] [[?out <- :out (= :after (:marker this))]]))

(def ^:private after-marker-rule
  (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                  (r/insert! {:type :out :v ?v :marker :after})))

(deftest test-productions-are-deduped-after-the-production-transform
  (let [session (call-with-production-transform
                 replace-before-marker-transform
                 #(build-session [after-marker-rule before-marker-query after-marker-query]))
        fired (-> session (r/insert {:type :in/a :v 1}) r/fire-rules)]
    (is (= 2 (get-production-count session))
        "the transformed query is the other query, so they are one production")
    (is (= [{:type :out :v 1 :marker :after}]
           (mapv :?out (r/query fired before-marker-query))
           (mapv :?out (r/query fired after-marker-query)))
        "both queries find the one query node")))
