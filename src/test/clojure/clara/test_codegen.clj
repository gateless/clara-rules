(ns clara.test-codegen
  "The node expressions that the generators of `clara.rules.compiler.expr` produce, and the hooks
  that change what is compiled: `:unroll-fact-destructuring` and `:node-fn-wrapper` on
  `com/mk-session`, and `transform/set-global-transform-opts!`.

  Organized into sections:

  1. Generated node expression forms

  2. Fact destructuring analysis and unrolling

  3. Expr specs (`fact-lookup-bindings`)

  4. Global RHS transforms

  5. `:node-fn-wrapper`"
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.compiler.transform :as transform]
            [clara.rules.durability :as d]
            [clara.rules.durability.fressian :as df]
            [clara.rules.dsl :as dsl]
            [clara.rules.engine :as eng]
            [clara.rules.schema :as schema]
            [clara.tools.testing-utils :as tu]
            [clojure.core.cache.wrapped :as cache]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk])
  (:import [java.io ByteArrayInputStream ByteArrayOutputStream]))

;;; Shared helpers

(def ^:private ->alpha-expr-analysis
  "Exposed for testing."
  #'expr/->alpha-expr-analysis)

(def ^:private alpha-expr-analysis->form
  "Exposed for testing."
  #'expr/alpha-expr-analysis->form)

(def ^:private unrolled
  "The `compile-expr-opts` that unroll fact destructuring."
  {:unroll-fact-destructuring true})

(def ^:private fact-source
  {:kind :fact-path :fact-path []})

(def ^:private out-query
  (dsl/parse-query [] [[?out <- :out]]))

(defn- ->spec
  "A fact lookup bindings expr spec of `bindings`, a map of variable key to fact path."
  [bindings]
  {:clara.rules.compiler/expr-spec 'clara.rules.compiler.expr-spec-kind/fact-lookup-bindings
   :bindings bindings})

(defn- ->env-productions
  "A rule, and `out-query`. The rule's expressions capture the locals `limit` and `offset` as their
  env. It has conditions and a RHS exercising many varieties of node types and env, :args, and/or
  binding usages."
  [limit offset]
  [(dsl/parse-rule [[?a <- :in/a [{:keys [v]}] (= ?v v) (< v limit)]
                    [:test (pos? (+ ?v offset))]
                    [:in/b [{:keys [w]}] (= ?w w) (> ?w ?v)]
                    [?n <- (acc/count) :from [:in/c (< (:w this) limit)]]]
                   (r/insert! {:type :out :v ?v :w ?w :n ?n :offset offset}))
   out-query])

(defn- get-node-exprs
  "The `[expr-kind expr]` pair of every expression of the rulebase of `session` but a precompiled
   RHS: a generated form or an expr spec."
  [session]
  (into []
        (keep (fn [[[_ expr-kind] [_ compilation-ctx]]]
                (when-not (:handler compilation-ctx)
                  [expr-kind (get compilation-ctx expr-kind)])))
        (-> session eng/components :rulebase :node-expr-fn-lookup)))

(defn- get-generated-exprs
  "The `[expr-kind expr]` pair of every expression the rulebase of `session` compiled from a
   generated form, which is every one but a precompiled RHS or an expr spec."
  [session]
  (into []
        (remove (comp schema/expr-spec? second))
        (get-node-exprs session)))

(defn- get-expr-specs
  "The `[expr-kind expr-spec]` pair of every expr spec of the rulebase of `session`."
  [session]
  (into []
        (filter (comp schema/expr-spec? second))
        (get-node-exprs session)))

(defn- build-session-recording-exprs
  "Builds a session of `productions` from an empty expression cache (unless `:compiler-cache` is
  supplied in `options`). Returns the session, its `get-generated-exprs` and its `get-expr-specs`."
  ([productions]
   (build-session-recording-exprs productions {}))
  ([productions options]
   (let [session (com/mk-session (into [productions]
                                       cat
                                       (merge {:fact-type-fn :type
                                               :cache false
                                               :compiler-cache (cache/basic-cache-factory {})}
                                              options)))]
     {:session session
      :exprs (get-generated-exprs session)
      :expr-specs (get-expr-specs session)})))

(defn- get-subforms
  "Every seq within `form`, `form` included."
  [form]
  (into []
        (filter seq?)
        (tree-seq coll? seq form)))

(defn- get-destructuring-maps
  "Every map within `form` that holds `:keys`, the shape of the map destructuring these rules use."
  [form]
  (into []
        (filter #(and (map? %) (contains? % :keys)))
        (tree-seq coll? seq form)))

(defn- get-let-forms
  "Every `clojure.core/let` subform across the `[expr-kind expr]` pairs of `exprs`."
  [exprs]
  (into []
        (comp (mapcat (comp get-subforms second))
              (filter #(= `let (first %))))
        exprs))

(defn- get-rule-rhs-exprs
  "The `:action-expr` forms of `exprs` with a body. `out-query`'s production node has a nil one."
  [exprs]
  (into []
        (keep (fn [[expr-kind expr]]
                (when (and (= :action-expr expr-kind) (some? (last expr)))
                  expr)))
        exprs))

(defn- fire-out-query-results
  "The `?out` of each result of `out-query`, duplicates kept, after `facts` are inserted and fired."
  [session & facts]
  (mapv :?out (-> session (r/insert-all facts) r/fire-rules (r/query out-query))))

(defn- fire-out-query
  [session & facts]
  (set (apply fire-out-query-results session facts)))

(defn- eval-defrule-in-ns
  "Evaluates `defrule-form` in `clara.test-codegen` and returns the production of `rule-sym`."
  [rule-sym defrule-form]
  (binding [*ns* (the-ns 'clara.test-codegen)]
    (eval defrule-form))
  ((ns-resolve 'clara.test-codegen rule-sym)))

(defn- call-with-evaled-defrule
  "Evaluates `defrule-form` defining `rule-sym` in `clara.test-codegen`, passes its production to
  `f`, and unmaps `rule-sym` in a `finally`."
  [rule-sym defrule-form f]
  (try
    (f (eval-defrule-in-ns rule-sym defrule-form))
    (finally
      (ns-unmap 'clara.test-codegen rule-sym))))

(defn- roundtrip-rulebase
  [session opts]
  (with-open [out (ByteArrayOutputStream.)]
    (d/serialize-rulebase session (df/create-session-serializer out))
    (with-open [in (ByteArrayInputStream. (.toByteArray out))]
      (d/deserialize-rulebase (df/create-session-serializer in) opts))))

;;; 1. Generated node expression forms

(deftest test-generated-forms
  (let [{:keys [session exprs]} (build-session-recording-exprs (->env-productions 10 1))
        expr-kinds (into #{} (map first) exprs)]
    (testing "every constraint, test, join filter, accumulator and RHS sees its bindings and the env"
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
                             {:type :in/c :w 20}))))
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
          {:keys [session exprs]} (build-session-recording-exprs [rule out-query])]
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

(deftest test-env-and-token-binding-locals
  (is (= '(fn* PN-AE [?__token__ ?__env__]
               (let* [limit (:limit ?__env__)
                      ns-key (:ns-key ?__env__)
                      ?__token-bindings__ (:bindings ?__token__)
                      ?v (:?v ?__token-bindings__)]
                 [?v limit ns-key]))
         (expr/->action-expr-form {:action-name 'PN-AE
                                   :binding-keys [:?v :?unused]
                                   :rhs '[?v limit ns-key]
                                   :env {:limit 1 :a/ns-key 2}}))
      (str "an env key is looked up by its name alone, as `{:keys [...]}` did, and the token's"
           " bindings come last"))
  (is (= '(fn* PN-AE [?__token__ ?__env__] [limit])
         (expr/->action-expr-form {:action-name 'PN-AE
                                   :binding-keys [:?v]
                                   :rhs '[limit]
                                   :env {}}))
      "no env and no bindings used, no let and no lookup of the token's `:bindings`"))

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

(deftest test-generated-forms-shadowing-order
  ;; Locks down the shadowing precedences that the unrolled `let*` bindings preserve:
  ;; * `:keys` shadows `:as` in fact destructuring
  ;; * fact destructuring shadows `:env`
  ;; * token bindings shadow `:env` in `:test` and in an RHS
  (let [rule {:name "shadowing-rule"
              :ns-name (ns-name *ns*)
              :env {:shared :from-env
                    :?v :from-env}
              :lhs [{:type :in/a
                     :args '[{:keys [v] :as v}]
                     :constraints '[(= ?v v)]}
                    {:type :in/b
                     :args '[{:keys [shared]}]
                     :constraints '[(= ?shared shared)]}
                    {:constraints '[(= ?v 42)]}]
              :rhs '(clara.rules/insert! {:type :out :rhs-v ?v :shared ?shared})}
        {:keys [session]} (build-session-recording-exprs [rule out-query])]
    (is (= #{{:type :out :rhs-v 42 :shared :from-fact}}
           (fire-out-query session
                           {:type :in/a :v 42}
                           {:type :in/b :shared :from-fact})))))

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
          positioned (vec (for [[_ expr] exprs
                                subform (tree-seq coll? seq expr)
                                :let [{:keys [line column]} (meta subform)]
                                :when (or line column)]
                            subform))]
      (is (seq exprs))
      (is (empty? positioned)
          (pr-str (mapv #(binding [*print-meta* true] (pr-str %)) positioned))))))

;;; 2. Fact destructuring analysis and unrolling

(defn- get-fact-locals
  "The `:scope` of the analysis of an alpha expr input with `destructured-fact` and no env, which is
  the fact's locals alone."
  [destructured-fact compile-expr-opts]
  (->> compile-expr-opts
       (->alpha-expr-analysis {:destructured-fact destructured-fact})
       :scope))

(deftest test-destructured-fact-locals
  (is (= '[{:local a :source {:kind :fact-path :fact-path [:a]}}
           {:local b :source {:kind :fact-path :fact-path [:b]}}]
         (get-fact-locals '{:keys [a b]} unrolled))
      "each key is looked up on the fact by keyword")
  (is (= [{:local 'f :source fact-source}
          {:local 'a :source {:kind :fact-path :fact-path [:a]}}]
         (get-fact-locals '{:keys [a] :as f} unrolled))
      "the `:as` local is bound to the fact first")
  (is (= '[{:local type :source {:kind :fact-path :fact-path [:fact/type]}}]
         (get-fact-locals '{:keys [fact/type]} unrolled))
      "a namespaced key binds its name and looks up the namespaced keyword")
  (is (= 'String
         (-> '{:keys [^String s]} (get-fact-locals unrolled) first :local meta :tag)
         (-> '{:keys [^String x/s]} (get-fact-locals unrolled) first :local meta :tag))
      "a local keeps its type hint")
  (is (= [{:local 'f :source fact-source}]
         (get-fact-locals 'f unrolled))
      "a symbol is bound to the fact")
  (testing "any other destructuring is a pattern bound to the fact, for a `let` of its own"
    (doseq [destructured-fact '[[a b]
                                {v :v}
                                {:keys [v] :or {v 0}}
                                {:keys [v] :strs [w]}
                                {:keys [:v]}
                                {:keys [v] :as [a]}]]
      (is (= [{:pattern destructured-fact :source fact-source}]
             (get-fact-locals destructured-fact unrolled))
          (pr-str destructured-fact))))
  (is (= [{:pattern '{:keys [a] :as f} :source fact-source}]
         (get-fact-locals '{:keys [a] :as f} {:unroll-fact-destructuring false}))
      "nothing is unrolled when `:unroll-fact-destructuring` is false"))

(deftest test-alpha-expr-analysis
  (is (= {:scope [{:local 'v :source {:kind :env-key :env-key :v}}
                  {:local 'limit :source {:kind :env-key :env-key :limit}}
                  {:local 'a :source fact-source}
                  {:local 'v :source {:kind :fact-path :fact-path [:v]}}
                  {:local 'kind :source {:kind :fact-path :fact-path [:fact/kind]}}]
          :constraints [{:form '(= ?v v)
                         :kind :unification
                         :variables '[?v]
                         :values [{:form 'v :source {:kind :fact-path :fact-path [:v]}}]}
                        {:form '(= ?w ?v)
                         :kind :unification
                         :variables '[?w]
                         :values [{:form '?v :source {:kind :fact-path :fact-path [:v]}}]}
                        {:form '(= ?v kind)
                         :kind :check}
                        {:form '(pos? v)
                         :kind :check}
                        {:form '(= ?n limit 1)
                         :kind :unification
                         :variables '[?n]
                         :values [{:form 'limit :source {:kind :env-key :env-key :limit}}
                                  {:form 1 :source {:kind :expr}}]}
                        {:form ()
                         :kind :empty}]
          :output [{:variable-key :?f :form '?__fact__ :source fact-source}
                   {:variable-key :?v :form '?v :source {:kind :fact-path :fact-path [:v]}}
                   {:variable-key :?w :form '?w :source {:kind :fact-path :fact-path [:v]}}
                   {:variable-key :?n :form '?n :source {:kind :env-key :env-key :limit}}]}
         (->alpha-expr-analysis {:destructured-fact '{:keys [v fact/kind] :as a}
                                 :constraints '[(= ?v v) (= ?w ?v) (= ?v kind) (pos? v)
                                                (= ?n limit 1) ()]
                                 :result-binding :?f
                                 :env {:v 0 :limit 10}}
                                unrolled))
      (str "the env's locals, then the fact's, each constraint with the variables it binds and the"
           " source of each value, and the bindings returned"))
  (is (= [{:variable-key :?f :form '?f :source fact-source}
          {:variable-key :?v :form '?v :source {:kind :fact-path :fact-path [:v]}}
          {:variable-key :?w :form '?w :source {:kind :fact-path :fact-path [:v]}}]
         (:output (->alpha-expr-analysis {:destructured-fact '{:keys [v] :as a}
                                          :constraints '[(= ?v v) (= ?w ?v) (= ?f a)]
                                          :result-binding :?f}
                                         unrolled)))
      "a variable that a constraint binds replaces the fact binding's entry in place")
  (is (= [{:local 'this :source fact-source}
          {:local 'temperature :source {:kind :fact-field :accessor '.-temperature}}]
         (:scope (->alpha-expr-analysis {:type 'clara.rules.testfacts.Temperature
                                         :constraints '[(= ?t temperature)]}
                                        unrolled)))
      "with no `:args`, `this` and the record fields the constraints use")
  (is (= [{:form '(= ?v v)
           :kind :unification
           :variables '[?v]
           :values [{:form 'v :source {:kind :unknown}}]}]
         (:constraints (->alpha-expr-analysis {:destructured-fact '{:keys [v]}
                                               :constraints '[(= ?v v)]
                                               :env {:v 0}}
                                              {:unroll-fact-destructuring false})))
      "a pattern may bind any symbol, so a symbol not bound after it has an unknown source"))

(deftest test-alpha-node-expr
  (let [form (expr/->alpha-node-expr {:node-id 1
                                      :destructured-fact '{:keys [v]}
                                      :constraints '[(= ?v v) (pos? v)]}
                                     unrolled)
        alpha-fn (eval form)]
    (is (= '(fn* AN-AE [?__fact__ ?__env__]
                 (let* [v (:v ?__fact__)]
                   (let* [?v v]
                     (if (pos? v) {:?v ?v} nil))))
           form)
        "an alpha node with a check gets a form returning its bindings as a map literal")
    (is (= {:?v 1} (alpha-fn {:v 1} {}))
        "which returns the bindings of a fact that meets the constraints")
    (is (nil? (alpha-fn {:v -1} {}))
        "and nil for a fact that fails one")))

(deftest test-keys-only-args-are-unrolled
  ;; The `(some? v)` test gives the alpha node of :in/a a form, which an expr spec would replace
  ;; were its constraints only bindings.
  (let [rule (dsl/parse-rule [[:in/a [{:keys [v fact/kind] :as a}]
                               (= ?v v) (= ?kind kind) (= ?a a) (some? v)]
                              [:in/b [{:keys [w ^String label]}]
                               (= ?w w) (> ?w ?v) (= ?label (.toUpperCase label))]]
                             (r/insert! {:type :out
                                         :v ?v
                                         :w ?w
                                         :kind ?kind
                                         :label ?label
                                         :a-type (:type ?a)}))
        {:keys [session exprs]} (build-session-recording-exprs [rule out-query])
        subforms (into [] (mapcat (comp get-subforms second)) exprs)]
    (is (= #{{:type :out :v 1 :w 2 :kind :k :label "X" :a-type :in/a}}
           (fire-out-query session
                           {:type :in/a :v 1 :fact/kind :k}
                           {:type :in/b :w 2 :label "x"}
                           ;; Fails the join filter.
                           {:type :in/b :w 0 :label "y"}))
        "keys, a namespaced key, `:as` and a hinted key bind as `{:keys [...]}` destructuring did")
    (is (not-any? #(= `let (first %)) subforms)
        "no `clojure.core/let`")
    (is (not-any? (comp seq get-destructuring-maps second) exprs)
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
        lets (get-let-forms exprs)]
    (is (= #{{:type :out :v 1 :w 5}}
           (fire-out-query session {:type :in/a :v 1} {:type :in/b}))
        "the destructuring still binds, `:or` default included")
    (is (= '#{{v :v} {:keys [w] :or {w 5}}}
           (into #{} (map (comp first second)) lets))
        "each pattern stays in a `clojure.core/let` of its own")))

(deftest test-unroll-fact-destructuring-false
  (testing "each `:args` stays in a `clojure.core/let`, the alpha nodes' and the join filter's"
    (let [rule (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]
                                [:in/b [{:keys [w]}] (= ?w w) (> ?w ?v)]]
                               (r/insert! {:type :out :v ?v :w ?w}))
          {:keys [session exprs]} (build-session-recording-exprs [rule out-query]
                                                                 {:unroll-fact-destructuring false})
          lets (get-let-forms exprs)]
      (is (= #{{:type :out :v 1 :w 2}}
             (fire-out-query session {:type :in/a :v 1} {:type :in/b :w 2} {:type :in/b :w 0})))
      (is (= '#{{:keys [v]} {:keys [w]}}
             (into #{} (map (comp first second)) lets)))))
  (testing "seq facts still work because map destructuring converts a seq to a map"
    (let [rule (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                               (r/insert! {:type :out :v ?v}))
          {:keys [session]} (build-session-recording-exprs [rule out-query]
                                                           {:unroll-fact-destructuring false
                                                            :fact-type-fn (fn [fact]
                                                                            (if (seq? fact)
                                                                              :in/a
                                                                              (:type fact)))})]
      (is (= #{{:type :out :v 1}}
             (fire-out-query session (list :v 1)))))))

;;; 3. Expr specs (`fact-lookup-bindings`)

(def ^:private qualifying-spec-cases
  "Cases where `expr/->alpha-node-expr` produces a `fact-lookup-bindings` expr spec:
  `[description alpha-expr-input expected-bindings fact]`. Shared between
  `test-fact-lookup-bindings-spec` and `test-fact-lookup-bindings-fn-binds-as-the-form-does`."
  [["a key's value, a namespaced key's, the `:as` local and the fact binding, in either order"
    {:destructured-fact '{:keys [v fact/kind] :as a}
     :constraints '[(= ?v v) (= kind ?kind) (== ?a a)]
     :result-binding :?f}
    {:?f [] :?a [] :?v [:v] :?kind [:fact/kind]}
    {:v 1 :fact/kind :k}]
   ["a key's local shadows the `:as` local of its name"
    {:destructured-fact '{:keys [a] :as a}
     :constraints '[(= ?a a)]}
    {:?a [:a]}
    {:a 1}]
   ["a symbol `:args` is bound to the fact"
    {:destructured-fact 'f
     :constraints '[(= ?f f)]}
    {:?f []}
    {:v 1}]
   ["with no `:args`, `this` is bound to the fact"
    {:constraints '[(= ?t this)]
     :result-binding :?f}
    {:?f [] :?t []}
    {:v 1}]
   ["a variable bound to another takes that one's fact path, and multiple vars bind to one value"
    {:destructured-fact '{:keys [v]}
     :constraints '[(= ?v v) (= ?w ?v) (= ?a ?b ?w)]}
    {:?v [:v] :?w [:v] :?a [:v] :?b [:v]}
    {:v 1}]
   ["a constraint that binds the fact binding's variable binds it in place of the fact"
    {:destructured-fact '{:keys [v]}
     :constraints '[(= ?f v)]
     :result-binding :?f}
    {:?f [:v]}
    {:v 1}]
   ["a fact local shadows an env key of its name"
    {:destructured-fact '{:keys [v]}
     :constraints '[(= ?v v)]
     :env {:v 0 :w 1}}
    {:?v [:v]}
    {:v 1}]
   ["a variable shadows a key's local of its name for the constraints after it"
    {:destructured-fact '{:keys [v ?v]}
     :constraints '[(= ?v v) (= ?w ?v)]}
    {:?v [:v] :?w [:v]}
    {:v 1 :?v 2}]
   ["a variable shadows the `:as` local of its name for the constraints after it"
    {:destructured-fact '{:keys [v] :as ?a}
     :constraints '[(= ?a v) (= ?b ?a)]}
    {:?a [:v] :?b [:v]}
    {:v 1}]
   ;; More bindings than the fns that build their map as a literal.
   (let [ks (mapv #(symbol (format "k%d" %)) (range 10))]
     ["more than 8 bindings"
      {:destructured-fact {:keys ks}
       :constraints (mapv #(list '= (symbol (format "?%s" %)) %) ks)
       :result-binding :?f}
      (into {:?f []} (map #(vector (keyword (format "?%s" %)) [(keyword %)])) ks)
      (into {} (map #(vector (keyword %) (name %))) ks)])
   ;; No-constraints cases.
   ["no constraints and no result binding"
    {}
    {}
    {:v 1}]
   ["no constraints with result binding"
    {:result-binding :?f}
    {:?f []}
    {:v 1}]
   ["no constraints with `:keys` destructuring"
    {:destructured-fact '{:keys [v]}}
    {}
    {:v 1}]
   ["no constraints with `:keys` destructuring and result binding"
    {:destructured-fact '{:keys [v]} :result-binding :?f}
    {:?f []}
    {:v 1}]
   ;; The spec skips the destructuring, which binds nothing that is used, where the form
   ;; destructures the fact, so the fact must be sequential for the form not to throw.
   ["no constraints with sequential destructuring"
    {:destructured-fact '[a b] :result-binding :?f}
    {:?f []}
    [1 2]]
   ["no constraints with nested destructuring"
    {:destructured-fact '{{:keys [id]} :header} :result-binding :?f}
    {:?f []}
    {:header {:id 1}}]])

(deftest test-fact-lookup-bindings-spec
  (testing "qualifying conditions get a `fact-lookup-bindings` expr spec"
    (doseq [[description alpha-expr-input expected-bindings] qualifying-spec-cases]
      (is (= (->spec expected-bindings)
             (expr/->alpha-node-expr alpha-expr-input unrolled))
          description)))
  (testing "a condition that does more than bind gets a form"
    (doseq [[description alpha-expr-input]
            [["a test"
              {:destructured-fact '{:keys [v]} :constraints '[(= ?v v) (pos? v)]}]
             ["a value that is not a symbol"
              {:destructured-fact '{:keys [v]} :constraints '[(= ?v 1)]}]
             ["a symbol that nothing in scope binds, e.g. a var"
              {:destructured-fact '{:keys [v]} :constraints '[(= ?v w)]}]
             ["an env key"
              {:destructured-fact '{:keys [v]} :constraints '[(= ?w w)] :env {:w 1}}]
             ["a variable bound to an env key"
              {:destructured-fact '{:keys [v]}
               :constraints '[(= ?w w) (= ?x ?w)]
               :env {:w 1}}]
             ["a record field it does not destructure"
              {:type 'clara.rules.testfacts.Temperature
               :destructured-fact '{:keys [location]}
               :constraints '[(= ?l location) (= ?t temperature)]}]
             ["a call"
              {:destructured-fact '{:keys [v]} :constraints '[(= ?v (inc v))]}]
             ["two values"
              {:destructured-fact '{:keys [v w]} :constraints '[(= ?v v w)]}]
             ["a variable twice, which checks it"
              {:destructured-fact '{:keys [v w]} :constraints '[(= ?v v) (= ?v w)]}]
             ["a record field, bound by its accessor"
              {:type 'clara.rules.testfacts.Temperature
               :constraints '[(= ?t temperature)]}]
             ["a key of `this`, which is a call"
              {:constraints '[(= ?v (:v this))]}]
             ["`this` alone with `:args`, which do not bind it"
              {:destructured-fact '{:keys [x]}
               :constraints '[(= ?t this)]}]
             ["other destructuring"
              {:destructured-fact '[a b] :constraints '[(= ?a a)]}]
             ["nested destructuring"
              {:destructured-fact '{{:keys [id]} :header} :constraints '[(= ?id id)]}]
             ["an env key that a pattern may shadow"
              {:destructured-fact '[a b]
               :constraints '[(= ?w w)]
               :env {:w 1}}]]]
      (is (seq? (expr/->alpha-node-expr alpha-expr-input unrolled))
          description)))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Malformed variable binding for \[\?v \?w\]"
                        (expr/->alpha-node-expr {:destructured-fact '{:keys [v]}
                                                 :constraints '[(= ?v ?w)]}
                                                unrolled))
      "two unbound variables throw for want of a value")
  (testing "with `:unroll-fact-destructuring` false"
    (is (seq? (expr/->alpha-node-expr {:destructured-fact '{:keys [v]}
                                       :constraints '[(= ?v v)]}
                                      {:unroll-fact-destructuring false}))
        "a condition with fact destructuring gets a form, so its destructuring converts a seq fact")
    (is (= (->spec {:?f []})
           (expr/->alpha-node-expr {:result-binding :?f}
                                   {:unroll-fact-destructuring false}))
        "a condition with no constraints still gets one")
    (is (= (->spec {})
           (expr/->alpha-node-expr {:destructured-fact '{:keys [v]}}
                                   {:unroll-fact-destructuring false}))
        "a condition with no constraints gets one even with fact destructuring")))

(deftest test-fact-lookup-bindings-fn-binds-as-the-form-does
  (doseq [[description alpha-expr-input _expected-bindings fact] qualifying-spec-cases
          :let [env (:env alpha-expr-input {})
                alpha-expr-input (assoc alpha-expr-input :node-id 1 :env env)
                expr-spec (expr/->alpha-node-expr alpha-expr-input unrolled)
                ;; The form the alpha node would get were it not given the expr spec, from the
                ;; same analysis.
                form-fn (->> unrolled
                             (->alpha-expr-analysis alpha-expr-input)
                             (alpha-expr-analysis->form alpha-expr-input)
                             eval)
                form-result (form-fn fact env)
                spec-result ((expr/->fact-lookup-bindings-fn expr-spec) fact env)]]
    (is (schema/expr-spec? expr-spec) description)
    (is (= form-result spec-result) description)
    (is (= (class form-result) (class spec-result))
        (format "the same kind of map: %s" description))))

(deftest test-fact-lookup-bindings-fn
  (let [fact (into {}
                   (map #(vector (keyword (format "k%d" %)) %))
                   (range 12))
        ->n-spec (fn [n]
                   (->spec (into {}
                                 (map #(vector (keyword (format "?v%d" %))
                                               [(keyword (format "k%d" %))]))
                                 (range n))))]
    (testing "each count of bindings, as a literal up to 8 and by an array past that"
      (doseq [n (range 13)
              :let [expected (into {}
                                   (map #(vector (keyword (format "?v%d" %)) %))
                                   (range n))
                    actual ((expr/->fact-lookup-bindings-fn (->n-spec n)) fact {})]]
        (is (= expected actual)
            (format "%d bindings" n))
        (is (= (class expected) (class actual))
            (format "%d bindings build the kind of map a map literal of as many entries does" n))))
    (is (= {:?f fact :?v0 0}
           ((expr/->fact-lookup-bindings-fn (->spec {:?f [] :?v0 [:k0]})) fact {}))
        "an empty path binds the fact itself")
    (is (= {:?v0 nil}
           ((expr/->fact-lookup-bindings-fn (->spec {:?v0 [:k0]})) {:other 1} {}))
        "a missing key binds nil, as `(:k0 fact)` does")
    (is (= {:?v0 nil}
           ((expr/->fact-lookup-bindings-fn (->spec {:?v0 [:k0]})) (Object.) {}))
        "a fact that is not a map binds nil, as `(:k0 fact)` does")
    (is (= {:?id 1 :?s 2 :?none nil}
           ((expr/->fact-lookup-bindings-fn (->spec {:?id [:header :id]
                                                     :?s ["s" 0]
                                                     :?none [:header :none :id]}))
            {:header {:id 1} "s" [2]}
            {}))
        "a longer path looks up each key in turn, a keyword by invoking it, any other by `get`")))

(deftest test-fact-lookup-bindings-specs-in-a-session
  (let [rule (dsl/parse-rule [[:in/a [{:keys [v fact/kind] :as a}] (= ?v v) (= ?kind kind) (= ?a a)]
                              ;; The join filter keeps the alpha node one that only binds.
                              [?b <- :in/b [{:keys [w]}] (= ?w w) (> ?w ?v)]
                              [:in/c]
                              [:in/d [{:keys [x]}] (= ?x x) (pos? x)]]
                             (r/insert! {:type :out
                                         :v ?v
                                         :w ?w
                                         :kind ?kind
                                         :a-type (:type ?a)
                                         :b ?b
                                         :x ?x}))
        facts [{:type :in/a :v 1 :fact/kind :k}
               {:type :in/b :w 2}
               ;; Fails the join filter.
               {:type :in/b :w 0}
               {:type :in/c}
               {:type :in/d :x 3}
               ;; Fails the alpha node's test.
               {:type :in/d :x -3}]
        expected #{{:type :out :v 1 :w 2 :kind :k :a-type :in/a :b {:type :in/b :w 2} :x 3}}
        {:keys [session exprs expr-specs]} (build-session-recording-exprs [rule out-query])]
    (is (= #{(->spec {:?a [] :?v [:v] :?kind [:fact/kind]})
             (->spec {:?b [] :?w [:w]})
             (->spec {})
             (->spec {:?out []})}
           (into #{} (map second) expr-specs))
        "each alpha node that only binds gets an expr spec")
    (is (every? (comp #{:alpha-expr} first) expr-specs))
    (is (= 1 (count (filter (comp #{:alpha-expr} first) exprs)))
        "the alpha node with a test gets a form")
    (is (= expected (apply fire-out-query session facts)))
    (testing (str "with `:unroll-fact-destructuring` false, only the alpha nodes with no"
                  " constraints get an expr spec, and the rules do the same")
      (let [{:keys [session exprs expr-specs]}
            (build-session-recording-exprs [rule out-query]
                                           {:unroll-fact-destructuring false})]
        (is (= #{(->spec {})
                 (->spec {:?out []})}
               (into #{} (map second) expr-specs)))
        (is (= 3 (count (filter (comp #{:alpha-expr} first) exprs))))
        (is (= expected (apply fire-out-query session facts)))))
    (testing "a restored rulebase holds the expr specs as they are, and builds their fns again"
      (let [restored-rb (roundtrip-rulebase session {:fact-type-fn :type :compiler-cache false})
            restored-session (d/assemble-restored-session restored-rb {})]
        (is (= (set expr-specs) (set (get-expr-specs restored-session))))
        (is (= expected (apply fire-out-query restored-session facts)))))))

(deftest test-unknown-expr-spec
  (let [expr-spec (->spec {})
        unknown-spec {:clara.rules.compiler/expr-spec
                      'clara.rules.compiler.expr-spec-kind/unknown}]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo
                          #"Unsupported expr spec clara.rules.compiler.expr-spec-kind/fact-lookup-bindings for the expr kind :test-expr"
                          (com/compile-exprs {[1 :test-expr] [expr-spec {:test-expr expr-spec}]}
                                             {}))
        "an expr spec's kind is for the expr kinds it is chosen under only")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo
                          #"Unsupported expr spec clara.rules.compiler.expr-spec-kind/unknown for the expr kind :alpha-expr"
                          (com/compile-exprs {[1 :alpha-expr] [unknown-spec
                                                               {:alpha-expr unknown-spec}]}
                                             {})))))

;;; 4. Global RHS transforms

(defn- replace-before-marker
  "Returns `form` with each `:before` replaced by `:after`, or `form` itself when it holds none."
  [form]
  (if (some #{:before} (tree-seq coll? seq form))
    (walk/postwalk-replace {:before :after} form)
    form))

(defn- replace-before-marker-in-rhs
  "An RHS transform fn, see `transform/set-global-transform-opts!`, that replaces `:before` with
   `:after` in an RHS. Idempotent."
  [rhs _ctx]
  (replace-before-marker rhs))

(defn- call-with-rhs-transform
  "Calls `f` with `transform-rhs-fn` set as the global RHS transform fn, and clears it after."
  [transform-rhs-fn f]
  (transform/set-global-transform-opts! {:transform-rhs-fn transform-rhs-fn})
  (try
    (f)
    (finally
      (transform/set-global-transform-opts! nil))))

(def ^:private marker-defrule-form
  '(clara.rules/defrule marker-rule
     [:in/a [{:keys [v]}] (= ?v v)]
     =>
     (clara.rules/insert! {:type :out :v ?v :marker :before})))

(deftest test-rhs-transform
  (try
    (testing "`r/defrule` transforms at `:definition` and `com/mk-session` at `:session`"
      (let [phases (atom [])
            record-phase (fn [rhs {:keys [compile-phase]}]
                           (swap! phases conj compile-phase)
                           (replace-before-marker rhs))
            rule (call-with-rhs-transform
                  record-phase
                  #(eval-defrule-in-ns 'marker-rule marker-defrule-form))
            {:keys [session exprs]} (build-session-recording-exprs [rule out-query])]
        (is (= '(do (clara.rules/insert! {:type :out :v ?v :marker :after})) (:rhs rule)))
        (is (some? (:handler rule)))
        (is (empty? (get-rule-rhs-exprs exprs))
            "the precompiled RHS is used")
        (is (= #{{:type :out :v 1 :marker :after}}
               (fire-out-query session {:type :in/a :v 1})))
        (let [{:keys [session exprs]} (call-with-rhs-transform
                                       record-phase
                                       #(build-session-recording-exprs [rule out-query]))]
          (is (= [:definition :session] @phases))
          (is (empty? (get-rule-rhs-exprs exprs))
              "an idempotent transform leaves the rule unchanged at `:session`, keeping handler")
          (is (= #{{:type :out :v 1 :marker :after}}
                 (fire-out-query session {:type :in/a :v 1}))))))
    (testing "`com/mk-session` transforms a rule defined before the transform was set"
      (let [rule (eval-defrule-in-ns 'marker-rule marker-defrule-form)
            {:keys [session exprs]} (call-with-rhs-transform
                                     replace-before-marker-in-rhs
                                     #(build-session-recording-exprs [rule out-query]))]
        (is (some? (:handler rule)))
        (is (= 1 (count (get-rule-rhs-exprs exprs)))
            "the handler is dropped, so the RHS is compiled from the transformed form")
        (is (= #{{:type :out :v 1 :marker :after}}
               (fire-out-query session {:type :in/a :v 1})))))
    (testing "an RHS transformed to a strictly equivalent copy is not changed, so its handler is kept"
      (let [rule (eval-defrule-in-ns 'marker-rule marker-defrule-form)
            given (atom [])
            copy-rhs (fn [rhs ctx]
                       (swap! given conj ctx)
                       (walk/postwalk identity rhs))
            {:keys [session exprs]} (call-with-rhs-transform
                                     copy-rhs
                                     #(build-session-recording-exprs [rule out-query]))]
        (is (= [{:production rule :compile-phase :session}] @given)
            "the transform is given the rule and :session phase, and not the query")
        (is (empty? (get-rule-rhs-exprs exprs)))
        (is (= #{{:type :out :v 1 :marker :before}}
               (fire-out-query session {:type :in/a :v 1})))))
    (testing "a transform may skip `:definition` and rewrite only at `:session`"
      (let [session-only (fn [rhs {:keys [compile-phase]}]
                           (if (= :session compile-phase)
                             (replace-before-marker rhs)
                             rhs))
            rule (call-with-rhs-transform
                  session-only
                  #(eval-defrule-in-ns 'marker-rule marker-defrule-form))
            {:keys [session exprs]} (call-with-rhs-transform
                                     session-only
                                     #(build-session-recording-exprs [rule out-query]))]
        (is (= '(do (clara.rules/insert! {:type :out :v ?v :marker :before})) (:rhs rule))
            "the rule is unchanged at definition time")
        (is (= 1 (count (get-rule-rhs-exprs exprs)))
            "the handler is dropped at session time so the rewritten RHS is compiled")
        (is (= #{{:type :out :v 1 :marker :after}}
               (fire-out-query session {:type :in/a :v 1})))))
    (testing "a transform may rewrite only at `:definition` and leave `:session` unchanged"
      (let [definition-only (fn [rhs {:keys [compile-phase]}]
                              (if (= :definition compile-phase)
                                (replace-before-marker rhs)
                                rhs))
            defrule-rule (call-with-rhs-transform
                          definition-only
                          #(eval-defrule-in-ns 'marker-rule marker-defrule-form))
            parsed-rule (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                                        (r/insert! {:type :out :v ?v :marker :before}))
            {:keys [session exprs]}
            (call-with-rhs-transform
             definition-only
             #(build-session-recording-exprs [defrule-rule parsed-rule out-query]))]
        (is (= 1 (count (get-rule-rhs-exprs exprs)))
            "`r/defrule` keeps its precompiled handler while `dsl/parse-rule` compiles its own RHS")
        (is (= #{{:type :out :v 1 :marker :after}
                 {:type :out :v 1 :marker :before}}
               (fire-out-query session {:type :in/a :v 1})))))
    (finally
      (ns-unmap 'clara.test-codegen 'marker-rule))))

(deftest test-rhs-transform-must-return-a-form
  (let [rule (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                             (r/insert! {:type :out :v ?v}))]
    (doseq [no-rhs [nil false]]
      (testing (format "a transform that returns %s throws, rather than make the rule a query"
                       (pr-str no-rhs))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"must return a form"
                              (call-with-rhs-transform
                               (constantly no-rhs)
                               #(build-session-recording-exprs [rule out-query]))))))))

(deftest test-rhs-transform-that-uses-a-local
  (let [replace-with-offset (fn [rhs _ctx]
                              (if (some #{:before} (tree-seq coll? seq rhs))
                                (walk/postwalk-replace {:before 'offset} rhs)
                                rhs))]
    (call-with-rhs-transform
     replace-with-offset
     #(call-with-evaled-defrule
       'offset-marker-rule
       '(let [offset 5
              unused 7]
          (clara.rules/defrule offset-marker-rule
            [:in/a [{:keys [v]}] (= ?v v)]
            =>
            (clara.rules/insert! {:type :out :v ?v :marker :before})))
       (fn [rule]
         (let [{:keys [session exprs]} (build-session-recording-exprs [rule out-query])]
           (is (= {:offset 5} (:env rule))
               "the local that the transformed RHS uses is in the rule's `:env`")
           (is (empty? (get-rule-rhs-exprs exprs))
               "the precompiled RHS is used")
           (is (= #{{:type :out :v 1 :marker 5}}
                  (fire-out-query session {:type :in/a :v 1})))))))))

(deftest test-rhs-transform-keeps-source-position
  (let [position {:file "rules.clj" :line 12 :column 3}
        rule {:name "position-rule"
              :lhs [{:type :in/a :constraints []}]
              :rhs (with-meta '(clara.rules/insert! {:type :out}) position)}
        wrap-in-do (fn [rhs _ctx]
                     (if (and (seq? rhs) (= 'do (first rhs)) (= 2 (count rhs)))
                       rhs
                       (list 'do rhs)))
        transform-rule (fn [f]
                         (call-with-rhs-transform wrap-in-do #(f rule)))]
    (testing "a transformed RHS keeps the source position of the RHS it replaces at each phase"
      (doseq [transformed-rule [(transform-rule transform/transform-definition-production)
                                (first (transform-rule #(transform/transform-session-productions [%])))]]
        (is (= '(do (clara.rules/insert! {:type :out})) (:rhs transformed-rule)))
        (is (= position (meta (:rhs transformed-rule))))))
    (testing "source position metadata the transformed RHS holds is kept"
      (let [transformed-rule (call-with-rhs-transform
                              (fn [rhs _ctx]
                                (with-meta (list 'do rhs) {:line 40}))
                              #(transform/transform-definition-production rule))]
        (is (= {:file "rules.clj" :line 40 :column 3}
               (meta (:rhs transformed-rule))))))))

(deftest test-productions-are-deduped-after-the-rhs-transform
  ;; Parsed with no enclosing `let` locals so both rules have the same `:env` (none).
  (let [{:keys [session]} (call-with-rhs-transform
                           replace-before-marker-in-rhs
                           #(build-session-recording-exprs
                             [(dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                                              (r/insert! {:type :out :v ?v :marker :before}))
                              (dsl/parse-rule [[:in/a [{:keys [v]}] (= ?v v)]]
                                              (r/insert! {:type :out :v ?v :marker :after}))
                              out-query]))]
    (is (= 2 (-> session eng/components :rulebase :productions count))
        "the transformed rule is the other rule, so they are one production")
    (is (= [{:type :out :v 1 :marker :after}]
           (fire-out-query-results session {:type :in/a :v 1})))))

(deftest test-async-actions-transform-idempotent-with-metadata-stripping-transform
  ;; A pre-existing `:transform-rhs-fn` that rebuilds forms without preserving metadata
  ;; (such as `walk/postwalk`) must not cause `tu/call-with-async-actions` to wrap an
  ;; already-async RHS a second time when `com/mk-session` transforms an `r/defrule` rule again.
  (let [strip-meta-and-replace (fn [rhs _ctx]
                                 (walk/postwalk #(if (= :before %) :after %) rhs))]
    (call-with-rhs-transform
     strip-meta-and-replace
     #(tu/call-with-async-actions
       (fn []
         (call-with-evaled-defrule
          'marker-rule
          marker-defrule-form
          (fn [rule]
            (let [{:keys [exprs]} (build-session-recording-exprs [rule out-query])]
              (is (= 'futurama.core/async (first (:rhs rule))))
              (is (not= 'futurama.core/async (first (second (:rhs rule))))
                  "the RHS is wrapped once, not nested")
              (is (empty? (get-rule-rhs-exprs exprs))
                  (str "the second pass at `com/mk-session` sees the RHS unchanged and keeps its"
                       " precompiled handler"))))))))))

;;; 5. `:node-fn-wrapper`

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
        wrapped-calls @wrapped
        all-expr-kinds #{:alpha-expr :test-expr :join-filter-expr :accum-expr :action-expr}]
    (is (= all-expr-kinds (into #{} (map :expr-kind) wrapped-calls))
        "every node fn is wrapped")
    (is (every? (comp int? :node-id) wrapped-calls))
    (is (every? (comp :compile-ctx :compilation-ctx) wrapped-calls)
        "the wrapper sees the compile-ctx at build")
    (is (= #{{:type :out :v 3 :w 5 :n 1 :offset 1}}
           (fire-out-query session {:type :in/a :v 3} {:type :in/b :w 5} {:type :in/c :w 2})))
    (is (= all-expr-kinds (set (keys @called)))
        "the session calls the wrapped fns")
    (testing "a restored rulebase's node fns are wrapped too, end-to-end through durability"
      (let [restored-wrapped (atom [])
            restored-called (atom {})
            restored-wrapper (->counting-node-fn-wrapper restored-wrapped restored-called)
            restored-rb (roundtrip-rulebase session
                                            {:fact-type-fn :type
                                             :compiler-cache false
                                             :node-fn-wrapper restored-wrapper})
            restored-wrapped-calls @restored-wrapped
            restored-session (d/assemble-restored-session restored-rb {})]
        (is (= (count wrapped-calls) (count restored-wrapped-calls)))
        (is (every? (fn [{:keys [expr-kind compilation-ctx]}]
                      ((some-fn seq? schema/expr-spec?) (get compilation-ctx expr-kind)))
                    restored-wrapped-calls)
            "the wrapper sees the restored form or expr spec")
        (is (= #{{:type :out :v 3 :w 5 :n 1 :offset 1}}
               (fire-out-query restored-session
                               {:type :in/a :v 3}
                               {:type :in/b :w 5}
                               {:type :in/c :w 2})))
        (is (= all-expr-kinds (set (keys @restored-called)))
            "the restored session calls the newly wrapped fns, including :accum-expr")))
    (testing "a rulebase restored without :node-fn-wrapper does not retain previously wrapped fns"
      (let [called-before @called
            restored-rb (roundtrip-rulebase session {:fact-type-fn :type :compiler-cache false})
            restored-session (d/assemble-restored-session restored-rb {})]
        (is (= #{{:type :out :v 3 :w 5 :n 1 :offset 1}}
               (fire-out-query restored-session
                               {:type :in/a :v 3}
                               {:type :in/b :w 5}
                               {:type :in/c :w 2})))
        (is (= called-before @called))))
    (testing "a rulebase restored read-only or query-only is not wrapped"
      (let [expr-lookup (-> session
                            eng/components
                            :rulebase
                            :node-expr-fn-lookup
                            (update-vals second))]
        (doseq [read-only-opt [:read-only? :query-only?]]
          (let [restored-wrapped (atom [])
                noop-wrapper (->counting-node-fn-wrapper restored-wrapped (atom {}))]
            (d/reconstruct-node-expr-fn-lookup expr-lookup
                                               {read-only-opt true
                                                :node-fn-wrapper noop-wrapper})
            (is (empty? @restored-wrapped) (pr-str read-only-opt))))))))

(deftest test-node-fn-wrapper-and-the-expression-cache
  (let [expr-cache (cache/basic-cache-factory {})
        called (atom {})
        build (fn [options]
                (:session (build-session-recording-exprs
                           (->env-productions 10 1)
                           (assoc options :compiler-cache expr-cache))))
        facts [{:type :in/a :v 3} {:type :in/b :w 5} {:type :in/c :w 2}]]
    (apply fire-out-query
           (build {:node-fn-wrapper (->counting-node-fn-wrapper (atom []) called)})
           facts)
    (let [called-before @called]
      (is (seq called-before))
      (testing "a session built from the same expression cache without wrapper calls no wrapped fn"
        (let [session (build {})]
          (is (= #{{:type :out :v 3 :w 5 :n 1 :offset 1}}
                 (apply fire-out-query session facts)))
          (is (= called-before @called)))))))

(deftest test-node-fn-wrapper-of-a-precompiled-rhs
  (call-with-evaled-defrule
   'plain-rule
   '(clara.rules/defrule plain-rule
      [:in/a [{:keys [v]}] (= ?v v)]
      =>
      (clara.rules/insert! {:type :out :v ?v}))
   (fn [rule]
     (let [wrapped-rhs (atom [])
           called (atom 0)
           node-fn-wrapper (fn [{:keys [expr-kind compilation-ctx]} node-fn]
                             (if (and (= :action-expr expr-kind) (:handler compilation-ctx))
                               (do (swap! wrapped-rhs conj [node-fn (:handler compilation-ctx)])
                                   (fn counted-rhs [& args]
                                     (swap! called inc)
                                     (apply node-fn args)))
                               node-fn))
           {:keys [session]} (build-session-recording-exprs [rule out-query]
                                                            {:node-fn-wrapper node-fn-wrapper})]
       (is (= [[(ns-resolve 'clara.test-codegen 'plain-rule) 'clara.test-codegen/plain-rule]]
              @wrapped-rhs)
           "the node fn is the rule's var, and the compilation-ctx holds its handler")
       (is (= #{{:type :out :v 1}}
              (fire-out-query session {:type :in/a :v 1})))
       (is (= 1 @called))))))
