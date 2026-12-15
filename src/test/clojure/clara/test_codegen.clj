(ns clara.test-codegen
  "The node expressions `com/compile-condition` and the other generators build with
   `clara.rules.compiler.expr`: `fn*` and `let*` with keys looked up by keyword, and no map
   destructuring but a condition's `:args`, which stay in a `let` of their own. Most tests build a
   session from rules that use the env, `:args`, result bindings, a test, an accumulator, a join
   filter and an RHS, then check both what the rules do and the forms."
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.dsl :as dsl]
            [clojure.core.cache.wrapped :as cache]
            [clojure.test :refer [deftest is testing]]))

(def ^:private out-query
  (dsl/parse-query [] [[?out <- :out]]))

(def ^:private args-patterns
  "The `:args` patterns of the rules of `->env-productions`, the only map destructuring a generated
   form may hold."
  #{'{:keys [v]} '{:keys [w]}})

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
   expression the expression sharing key fn is given. Returns the session and the
   `[expr-kind expr]` pairs recorded."
  [productions]
  (let [recorded (atom [])
        session (com/mk-session [productions
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache (cache/basic-cache-factory {})
                                 :expr-sharing-key-fn (fn record-expr [{:keys [expr-kind expr ns-name]}]
                                                        (swap! recorded conj [expr-kind expr])
                                                        [expr-kind expr ns-name])])]
    {:session session
     :exprs @recorded}))

(defn- get-subforms
  "Every seq within `form`, `form` included."
  [form]
  (filter seq? (tree-seq coll? seq form)))

(defn- get-destructuring-maps
  "Every map within `form` that holds `:keys`, the shape of the map destructuring these rules use."
  [form]
  (filter #(and (map? %) (contains? % :keys))
          (tree-seq coll? seq form)))

(defn- args-let?
  "True when `form` is the `let` of a condition's `:args`: one pattern of `args-patterns`, bound to
   the fact."
  [form]
  (let [[_ bindings] form]
    (and (= 2 (count bindings))
         (contains? args-patterns (first bindings))
         (= '?__fact__ (second bindings)))))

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
        (is (every? args-let? (filter #(= `let (first %)) subforms))
            "no `clojure.core/let` but the one of a condition's `:args`")
        (is (every? args-patterns (get-destructuring-maps expr))
            "no map destructuring but a condition's `:args`")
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

(defn- record-generator-calls
  "Calls `f` with each node expression generator var of `com` replaced by one that records its kind
   in the returned set, then calls the original."
  [f]
  (let [called (atom #{})
        ->recording-generator (fn [kind generator]
                                (fn record-call [& args]
                                  (swap! called conj kind)
                                  (apply generator args)))]
    (with-redefs [com/compile-condition (->recording-generator :condition com/compile-condition)
                  com/compile-test (->recording-generator :test com/compile-test)
                  com/compile-test-handler (->recording-generator :test-handler com/compile-test-handler)
                  com/compile-action (->recording-generator :action com/compile-action)
                  com/compile-action-handler (->recording-generator :action-handler com/compile-action-handler)
                  com/compile-accum (->recording-generator :accum com/compile-accum)
                  com/compile-join-filter (->recording-generator :join-filter com/compile-join-filter)]
      (f))
    @called))

(deftest test-generators-are-called-by-their-compiler-vars
  (testing "replacing a generator var's root changes the forms clara compiles, as callers rely on"
    (is (= #{:condition :test :test-handler :action :action-handler :accum :join-filter}
           (record-generator-calls #(build-session-recording-exprs (->env-productions 10 1))))))
  (testing "`defrule` generates its RHS by the `compile-action-handler` var"
    (is (= #{:action-handler}
           (record-generator-calls #(macroexpand-1 '(clara.rules/defrule recorded-rule
                                                      [:in/a [{:keys [v]}] (= ?v v)]
                                                      =>
                                                      (clara.rules/insert! {:type :out :v ?v}))))))))
