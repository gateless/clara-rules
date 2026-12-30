(ns clara.rules.compiler.analysis-interpreter
  "Pure-Clojure relational token interpreter and independent conjunctive-path
  reference evaluator for verifying `clara.rules.compiler.analysis`.

  Reuses the production single-condition constraint helpers from
  `clara.rules.compiler` and `clara.rules.compiler.expr` while keeping
  disjunction expansion and single-path sorting completely independent of
  `clara.rules.compiler.analysis`."
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.schema :as schema]
            [clojure.set :as set]))

(def ^:private classify-variables "Exposed for testing." #'com/classify-variables)
(def ^:private non-equality-unifications "Exposed for testing." #'com/non-equality-unifications)
(def ^:private collect-variables "Exposed for testing." #'expr/collect-variables)
(def ^:private classify-constraint "Exposed for testing." #'expr/classify-constraint)

;;; ---------------------------------------------------------------------------
;;; Micro-domain expression evaluation (closed grammar, no eval)
;;; ---------------------------------------------------------------------------

(defn- keyword->symbol
  [k]
  (when k
    (-> k name symbol)))

(defn- lookup-variable
  [env variable-symbol]
  (let [variable-key (keyword variable-symbol)]
    (when-not (contains? env variable-key)
      (throw (ex-info (format "Unbound variable %s read during interpretation." variable-key)
                      {:type ::unbound-read
                       :variable variable-key
                       :env env})))
    (get env variable-key)))

(defn- evaluate-constraint-arg
  [fact env form]
  (cond
    (= 'this form) fact
    (#{'f1 'f2} form) (get fact (keyword form))
    (expr/is-variable? form) (lookup-variable env form)
    (and (seq? form) (= 2 (count form)) (keyword? (first form)))
    (get (evaluate-constraint-arg fact env (second form)) (first form))
    :else form))

(defn- evaluate-predicate
  [fact env constraint]
  (let [[op a b] constraint]
    (case op
      =       (= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      not=    (not= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      <       (< (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      >       (> (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      <=      (<= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      >=      (>= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      nil?    (nil? (evaluate-constraint-arg fact env a))
      some?   (some? (evaluate-constraint-arg fact env a))
      number? (number? (evaluate-constraint-arg fact env a))
      and     (every? #(evaluate-predicate fact env %) (rest constraint))
      or      (boolean (some #(evaluate-predicate fact env %) (rest constraint)))
      not     (not (evaluate-predicate fact env a))
      (throw (ex-info (format "Unsupported micro-domain operator: %s" op)
                      {:type ::unsupported-op
                       :op op
                       :constraint constraint})))))

(defn- collect-variable-symbols
  [form]
  (collect-variables identity form))

(defn- extract-alpha-binding-keys
  "Returns the keyword bindings produced by a fact condition's alpha node."
  [{:keys [constraints fact-binding]}]
  (let [[bound-variables _] (classify-variables constraints)]
    (cond-> (into #{} (map keyword) bound-variables)
      fact-binding (conj fact-binding))))

(defn- partition-fact-constraints
  "Partitions `constraints` into `:alpha-constraints` and
  `:join-filter-constraints` using `com/non-equality-unifications`."
  [constraints]
  (let [join-filter-set (non-equality-unifications constraints)]
    {:alpha-constraints (into [] (remove join-filter-set) constraints)
     :join-filter-constraints (filterv join-filter-set constraints)}))

(defn- evaluate-alpha-constraint
  [fact bindings constraint]
  (let [bound-symbols (into #{} (map keyword->symbol) (keys bindings))
        {:keys [kind variables value-forms]} (classify-constraint constraint bound-symbols)]
    (case kind
      :empty
      bindings

      :unification
      (let [evaluated-values (mapv #(evaluate-constraint-arg fact bindings %) value-forms)
            first-value (first evaluated-values)]
        (when (every? #(= first-value %) (rest evaluated-values))
          (reduce (fn [acc-bindings variable]
                    (assoc acc-bindings (keyword variable) first-value))
                  bindings
                  variables)))

      :check
      (when (evaluate-predicate fact bindings constraint)
        bindings))))

(defn- match-alpha-facts
  "Matches facts of `(:type condition)` in `working-memory`, returning
  `[fact element-bindings]` pairs."
  [{:keys [type fact-binding]} alpha-constraints working-memory]
  (let [initial-bindings (fn [fact]
                           (if fact-binding
                             {fact-binding fact}
                             {}))]
    (into []
          (keep (fn [fact]
                  (when (= type (:type fact))
                    (when-let [bindings (reduce (fn [acc-bindings constraint]
                                                  (if-let [next-bindings (evaluate-alpha-constraint
                                                                          fact
                                                                          acc-bindings
                                                                          constraint)]
                                                    next-bindings
                                                    (reduced nil)))
                                                (initial-bindings fact)
                                                alpha-constraints)]
                      [fact bindings]))))
          working-memory)))

(defn- join-filter-matches?
  [{:keys [fact token element-bindings join-filter-constraints]}]
  (if (empty? join-filter-constraints)
    true
    (let [env (merge token element-bindings)]
      (every? #(evaluate-predicate fact env %) join-filter-constraints))))

(defn- classify-leaf-kind
  [condition]
  (let [condition-type (schema/condition-type condition)]
    (case condition-type
      (:fact :accumulator :test :exists) condition-type
      :not (case (schema/condition-type (second condition))
             :fact :not-fact
             :test :not-test
             :not-compound)
      (throw (ex-info (format "Unexpected leaf condition: %s" (pr-str condition))
                      {:type ::unexpected-leaf
                       :condition condition})))))

(defn- assert-ancestor-bindings!
  [tokens ancestor-bindings leaf]
  (doseq [token tokens]
    (when-not (every? #(contains? token %) ancestor-bindings)
      (throw (ex-info "Token missing expected ancestor-bindings key."
                      {:type ::missing-ancestor-binding
                       :expected ancestor-bindings
                       :token token
                       :leaf leaf})))))

;;; ---------------------------------------------------------------------------
;;; Core relational token evaluator
;;; ---------------------------------------------------------------------------

(defn- evaluate-fact-leaf
  [{:keys [condition tokens ancestor-bindings working-memory]}]
  (let [{:keys [alpha-constraints join-filter-constraints]}
        (partition-fact-constraints (:constraints condition))
        matched-elements (match-alpha-facts condition alpha-constraints working-memory)
        element-keys (extract-alpha-binding-keys condition)
        join-keys (set/intersection element-keys ancestor-bindings)
        elements-by-join-key (group-by #(select-keys (second %) join-keys) matched-elements)]
    [(into []
           (for [token tokens
                 [fact element-bindings] (get elements-by-join-key (select-keys token join-keys))
                 :when (join-filter-matches? {:fact fact
                                              :token token
                                              :element-bindings element-bindings
                                              :join-filter-constraints join-filter-constraints})]
             (merge token element-bindings)))
     (set/union ancestor-bindings element-keys)]))

(defn- evaluate-negated-fact-leaf
  [{:keys [condition tokens ancestor-bindings working-memory]}]
  (let [{:keys [alpha-constraints join-filter-constraints]}
        (partition-fact-constraints (:constraints condition))
        matched-elements (match-alpha-facts condition alpha-constraints working-memory)
        element-keys (extract-alpha-binding-keys condition)
        join-keys (set/intersection element-keys ancestor-bindings)
        elements-by-join-key (group-by #(select-keys (second %) join-keys) matched-elements)]
    [(filterv (fn [token]
                (not-any? (fn [[fact element-bindings]]
                            (join-filter-matches?
                             {:fact fact
                              :token token
                              :element-bindings element-bindings
                              :join-filter-constraints join-filter-constraints}))
                          (get elements-by-join-key (select-keys token join-keys))))
              tokens)
     ancestor-bindings]))

(defn- reduce-accumulator-group
  [exists? accumulator-form facts]
  (cond
    exists?
    true

    (= accumulator-form `(acc/count))
    (count facts)

    (= accumulator-form `(acc/max :f1))
    (let [values (keep :f1 facts)]
      (when (seq values)
        (apply max values)))

    :else
    (throw (ex-info (format "Unsupported micro-domain accumulator: %s"
                            (pr-str accumulator-form))
                    {:type ::unsupported-accumulator
                     :accumulator accumulator-form}))))

(defn- emit-accumulator-token
  [{:keys [token group-bindings result-binding-key result-value]}]
  (let [merged (merge token group-bindings)]
    (cond
      (nil? result-binding-key) [merged]
      (contains? merged result-binding-key)
      (when (= (get merged result-binding-key) result-value)
        [merged])
      :else [(assoc merged result-binding-key result-value)])))

(defn- evaluate-accumulator-or-exists-leaf
  [{:keys [leaf-kind condition tokens ancestor-bindings working-memory]}]
  (let [exists? (= :exists leaf-kind)
        from-condition (if exists? (second condition) (:from condition))
        accumulator-form (when-not exists? (:accumulator condition))
        result-binding-key (when-not exists? (:result-binding condition))
        initial-value (when (= accumulator-form `(acc/count)) 0)
        {:keys [alpha-constraints join-filter-constraints]}
        (partition-fact-constraints (:constraints from-condition))
        matched-elements (match-alpha-facts from-condition alpha-constraints working-memory)
        from-keys (extract-alpha-binding-keys from-condition)
        join-keys (set/intersection from-keys ancestor-bindings)
        group-keys (set/difference from-keys ancestor-bindings)
        elements-by-join-key (group-by #(select-keys (second %) join-keys) matched-elements)]
    [(into []
           (for [token tokens
                 :let [matching (filter (fn [[fact element-bindings]]
                                          (join-filter-matches?
                                           {:fact fact
                                            :token token
                                            :element-bindings element-bindings
                                            :join-filter-constraints join-filter-constraints}))
                                        (get elements-by-join-key (select-keys token join-keys)))]
                 output-token (if (seq matching)
                                (for [[group-bindings group-elements]
                                      (group-by #(select-keys (second %) group-keys) matching)
                                      :let [reduced-value (reduce-accumulator-group
                                                           exists?
                                                           accumulator-form
                                                           (map first group-elements))]
                                      :when (some? reduced-value)
                                      emitted (emit-accumulator-token
                                               {:token token
                                                :group-bindings group-bindings
                                                :result-binding-key result-binding-key
                                                :result-value reduced-value})]
                                  emitted)
                                (when (and (some? initial-value) (empty? group-keys))
                                  (emit-accumulator-token
                                   {:token token
                                    :group-bindings {}
                                    :result-binding-key result-binding-key
                                    :result-value initial-value})))]
             output-token))
     (cond-> (set/union ancestor-bindings from-keys)
       result-binding-key (conj result-binding-key))]))

(defn- evaluate-leaf
  [{:keys [leaf tokens ancestor-bindings working-memory evaluate-compound-fn]}]
  (assert-ancestor-bindings! tokens ancestor-bindings leaf)
  (let [analyzed? (and (map? leaf) (contains? leaf :leaf-kind))
        raw-condition (if analyzed? (:condition leaf) leaf)
        leaf-kind (if analyzed? (:leaf-kind leaf) (classify-leaf-kind raw-condition))]
    (case leaf-kind
      :test
      [(filterv (fn [token]
                  (every? #(evaluate-predicate nil token %) (:constraints raw-condition)))
                tokens)
       ancestor-bindings]

      :not-test
      [(filterv (fn [token]
                  (not (every? #(evaluate-predicate nil token %)
                               (:constraints (second raw-condition)))))
                tokens)
       ancestor-bindings]

      :fact
      (evaluate-fact-leaf {:condition raw-condition
                           :tokens tokens
                           :ancestor-bindings ancestor-bindings
                           :working-memory working-memory})

      :not-fact
      (evaluate-negated-fact-leaf {:condition (second raw-condition)
                                   :tokens tokens
                                   :ancestor-bindings ancestor-bindings
                                   :working-memory working-memory})

      (:accumulator :exists)
      (evaluate-accumulator-or-exists-leaf {:leaf-kind leaf-kind
                                            :condition raw-condition
                                            :tokens tokens
                                            :ancestor-bindings ancestor-bindings
                                            :working-memory working-memory})

      :not-compound
      [(filterv (fn [token]
                  (empty? (evaluate-compound-fn {:leaf leaf
                                                 :token token
                                                 :ancestor-bindings ancestor-bindings
                                                 :working-memory working-memory})))
                tokens)
       ancestor-bindings])))

;;; ---------------------------------------------------------------------------
;;; Analyzed-plan interpreter (consumes `clara.rules.compiler.analysis/analyze-lhs`)
;;; ---------------------------------------------------------------------------

(declare evaluate-analyzed-units)

(defn- evaluate-analyzed-clause
  [{:keys [leaves tokens ancestor-bindings working-memory]}]
  (reduce (fn [[current-tokens current-bindings] leaf]
            (evaluate-leaf
             {:leaf leaf
              :tokens current-tokens
              :ancestor-bindings current-bindings
              :working-memory working-memory
              :evaluate-compound-fn
              (fn [{:keys [leaf token ancestor-bindings working-memory]}]
                (when-not (contains? leaf :inner-units)
                  (throw (ex-info "Analyzed :not-compound leaf missing :inner-units."
                                  {:type ::missing-inner-units
                                   :leaf leaf})))
                (first (evaluate-analyzed-units {:units (:inner-units leaf)
                                                 :tokens [token]
                                                 :ancestor-bindings ancestor-bindings
                                                 :working-memory working-memory})))}))
          [tokens ancestor-bindings]
          leaves))

(defn- assert-expected-bindings!
  [label expected actual unit]
  (when (and (some? expected) (not= expected actual))
    (throw (ex-info (format "%s disagrees with interpreter." label)
                    {:type ::ancestor-bindings-mismatch
                     :expected expected
                     :actual actual
                     :unit unit}))))

(defn- evaluate-analyzed-units
  [{:keys [units tokens ancestor-bindings working-memory]}]
  (reduce (fn [[current-tokens current-bindings] unit]
            (assert-expected-bindings! "Unit :ancestor-bindings-before"
                                       (:ancestor-bindings-before unit)
                                       current-bindings
                                       unit)
            (let [clauses (:clauses unit)
                  clause-results (mapv (fn [clause]
                                         (let [leaves (if (map? clause) (:leaves clause) clause)]
                                           (evaluate-analyzed-clause
                                            {:leaves leaves
                                             :tokens current-tokens
                                             :ancestor-bindings current-bindings
                                             :working-memory working-memory})))
                                       clauses)
                  out-tokens (into [] (mapcat first) clause-results)
                  out-bindings (if (= 1 (count clause-results))
                                 (second (first clause-results))
                                 (apply set/intersection (map second clause-results)))]
              (assert-expected-bindings! "Unit :ancestor-bindings-after"
                                         (:ancestor-bindings-after unit)
                                         out-bindings
                                         unit)
              [out-tokens out-bindings]))
          [tokens ancestor-bindings]
          units))

(defn evaluate-analyzed-lhs
  "Evaluates an analyzed LHS plan from `clara.rules.compiler.analysis/analyze-lhs`
  over `working-memory`."
  [{:keys [units ancestor-bindings]} working-memory]
  (let [[out-tokens out-bindings] (evaluate-analyzed-units {:units units
                                                            :tokens [{}]
                                                            :ancestor-bindings #{}
                                                            :working-memory working-memory})]
    (assert-expected-bindings! "Top-level :ancestor-bindings"
                               ancestor-bindings
                               out-bindings
                               nil)
    {:tokens out-tokens
     :ancestor-bindings out-bindings}))

;;; ---------------------------------------------------------------------------
;;; Independent expanded-path reference evaluator
;;; ---------------------------------------------------------------------------

(defn expand-condition-paths
  "Expands a condition into flat conjunctive leaf vectors by Cartesian product
  for `:and` and concatenation for `:or`, keeping compound negations opaque."
  [condition]
  (case (schema/condition-type condition)
    :and
    (let [children (rest condition)]
      (when (empty? children)
        (throw (ex-info "Empty :and condition."
                        {:type ::invalid-condition
                         :condition condition})))
      (reduce (fn [acc child]
                (let [child-paths (expand-condition-paths child)]
                  (into [] (for [left acc, right child-paths] (into left right)))))
              [[]]
              children))

    :or
    (let [children (rest condition)]
      (when (empty? children)
        (throw (ex-info "Empty :or condition."
                        {:type ::invalid-condition
                         :condition condition})))
      (into [] (mapcat expand-condition-paths) children))

    [[condition]]))

(defn expand-lhs-paths
  "Expands an LHS vector into all flat conjunctive sub-rule paths."
  [lhs]
  (if (empty? lhs)
    [[]]
    (expand-condition-paths (into [:and] lhs))))

(declare summarize-conjunctive-leaf)

(defn- summarize-compound-negation-paths
  [inner-condition]
  (let [inner-paths (expand-condition-paths inner-condition)
        path-summaries (mapv (fn [path]
                               (let [leaves (mapv summarize-conjunctive-leaf path)
                                     path-bound (into #{} (mapcat :bound) leaves)
                                     path-unbound (-> #{}
                                                      (into (mapcat :unbound) leaves)
                                                      (set/difference path-bound))
                                     path-neg-locals (-> #{}
                                                         (into (mapcat :negation-locals) leaves)
                                                         (set/difference path-bound))]
                                 {:bound path-bound
                                  :unbound path-unbound
                                  :negation-locals path-neg-locals}))
                             inner-paths)]
    {:unbound (into #{} (mapcat :unbound) path-summaries)
     :negation-locals (into (into #{} (mapcat :bound) path-summaries)
                            (mapcat :negation-locals)
                            path-summaries)}))

(defn- summarize-fact-variables
  [{:keys [constraints fact-binding]}]
  (let [[bound-variables free-variables] (classify-variables constraints)
        fact-binding-symbol (keyword->symbol fact-binding)]
    {:bound (cond-> bound-variables fact-binding-symbol (conj fact-binding-symbol))
     :unbound free-variables}))

(defn- summarize-conjunctive-leaf
  [leaf]
  (let [leaf-kind (classify-leaf-kind leaf)
        base {:condition leaf
              :leaf-kind leaf-kind
              :bound #{}
              :unbound #{}
              :negation-locals #{}
              :is-accumulator (= :accumulator leaf-kind)}]
    (case leaf-kind
      :fact
      (merge base (summarize-fact-variables leaf))

      :test
      (assoc base :unbound (collect-variable-symbols (:constraints leaf)))

      :accumulator
      (let [{:keys [bound unbound]} (summarize-fact-variables (:from leaf))
            result-binding-symbol (keyword->symbol (:result-binding leaf))]
        (assoc base
               :bound (cond-> bound result-binding-symbol (conj result-binding-symbol))
               :unbound unbound))

      :exists
      (let [[bound-variables free-variables] (classify-variables (:constraints (second leaf)))]
        (assoc base
               :bound bound-variables
               :unbound free-variables))

      :not-fact
      (let [{:keys [bound unbound]} (summarize-fact-variables (second leaf))]
        (assoc base
               :unbound unbound
               :negation-locals bound))

      :not-test
      (assoc base :unbound (collect-variable-symbols (:constraints (second leaf))))

      :not-compound
      (merge base (summarize-compound-negation-paths (second leaf))))))

(defn sort-conjunctive-path
  "Sorts a flat conjunctive path of leaves: needs bound, negation locals wait
  for remaining binders, accumulators deferred, ties keep written order."
  [seed-symbols leaves]
  (let [summarized (mapv summarize-conjunctive-leaf leaves)]
    (loop [sorted []
           bound (set seed-symbols)
           remaining summarized]
      (if (empty? remaining)
        (mapv :condition sorted)
        (let [remaining-bound (into #{} (mapcat :bound) remaining)
              satisfied? (fn [{:keys [unbound negation-locals]}]
                           (and (set/subset? unbound bound)
                                (empty? (set/intersection negation-locals remaining-bound))))
              satisfied-non-acc (filterv #(and (not (:is-accumulator %)) (satisfied? %)) remaining)
              chosen (if (seq satisfied-non-acc)
                       satisfied-non-acc
                       (filterv satisfied? remaining))]
          (when (empty? chosen)
            (throw (ex-info "Single-path conjunctive sort stalled."
                            {:type ::single-path-sort-failed
                             :bound bound
                             :remaining remaining})))
          (let [chosen-set (set chosen)
                next-remaining (into [] (remove chosen-set) remaining)
                next-bound (into bound (mapcat :bound) chosen)]
            (recur (into sorted chosen) next-bound next-remaining)))))))

(declare evaluate-expanded-paths-from-tokens)

(defn- evaluate-conjunctive-path
  [{:keys [leaves tokens ancestor-bindings working-memory]}]
  (let [seed-symbols (into #{} (map keyword->symbol) ancestor-bindings)
        sorted-leaves (sort-conjunctive-path seed-symbols leaves)]
    (reduce (fn [[current-tokens current-bindings] raw-leaf]
              (evaluate-leaf
               {:leaf raw-leaf
                :tokens current-tokens
                :ancestor-bindings current-bindings
                :working-memory working-memory
                :evaluate-compound-fn
                (fn [{:keys [leaf token ancestor-bindings working-memory]}]
                  (evaluate-expanded-paths-from-tokens
                   {:lhs [(second leaf)]
                    :tokens [token]
                    :ancestor-bindings ancestor-bindings
                    :working-memory working-memory}))}))
            [tokens ancestor-bindings]
            sorted-leaves)))

(defn- evaluate-expanded-paths-from-tokens
  [{:keys [lhs tokens ancestor-bindings working-memory]}]
  (into []
        (mapcat (fn [path]
                  (first (evaluate-conjunctive-path {:leaves path
                                                     :tokens tokens
                                                     :ancestor-bindings ancestor-bindings
                                                     :working-memory working-memory}))))
        (expand-lhs-paths lhs)))

(defn evaluate-expanded-paths
  "Reference evaluator: expands `lhs` into flat conjunctive paths, sorts and
  evaluates each path independently, and concatenates the output token bags."
  [lhs working-memory]
  (evaluate-expanded-paths-from-tokens {:lhs lhs
                                        :tokens [{}]
                                        :ancestor-bindings #{}
                                        :working-memory working-memory}))

;;; ---------------------------------------------------------------------------
;;; Multiset comparison & real `r/mk-session` helpers
;;; ---------------------------------------------------------------------------

(defn project-rhs-bindings
  "Projects `tokens` onto `rhs-bindings` (defaulting absent keys to `nil`) and
  returns a `frequencies` multiset."
  [tokens rhs-bindings]
  (frequencies
   (map (fn [token]
          (into {} (map (fn [k] [k (get token k)])) rhs-bindings))
        tokens)))

(defn run-lhs-in-session
  "Compiles `lhs` as a Clara query with `:fact-type-fn :type`, inserts
  `working-memory`, fires rules, and returns query result `frequencies`."
  ([lhs working-memory]
   (run-lhs-in-session lhs #{} working-memory))
  ([lhs params working-memory]
   (let [query {:name "verification-query"
                :lhs (vec lhs)
                :params (set params)}
         session (-> (r/mk-session [query]
                                   :fact-type-fn :type
                                   :cache false
                                   :compiler-cache false)
                     (r/insert-all working-memory)
                     (r/fire-rules))]
     (frequencies (r/query session "verification-query")))))

(defn run-expanded-paths-in-session
  "Expands `lhs` into flat conjunctive sub-queries, runs each through
  `r/mk-session`, and returns the projected RHS `frequencies`."
  [lhs rhs-bindings working-memory]
  (let [paths (expand-lhs-paths lhs)
        all-tokens (into []
                         (mapcat (fn [path]
                                   (let [query {:name "expanded-path-query"
                                                :lhs path
                                                :params #{}}
                                         session (-> (r/mk-session [query]
                                                                   :fact-type-fn :type
                                                                   :cache false
                                                                   :compiler-cache false)
                                                     (r/insert-all working-memory)
                                                     (r/fire-rules))]
                                     (r/query session "expanded-path-query"))))
                         paths)]
    (project-rhs-bindings all-tokens rhs-bindings)))
