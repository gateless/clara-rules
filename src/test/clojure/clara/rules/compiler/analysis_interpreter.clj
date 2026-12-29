(ns clara.rules.compiler.analysis-interpreter
  "Pure-Clojure relational token interpreter and independent conjunctive-path
  reference evaluator for verifying `clara.rules.compiler.analysis`.

  Intentionally does not require `clara.rules.compiler.analysis` so that
  constraint splitting, disjunction expansion, and single-path sorting remain
  independent of the implementation under test."
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clojure.set :as set]))

;;; ---------------------------------------------------------------------------
;;; Micro-domain expression evaluation (closed grammar, no eval)
;;; ---------------------------------------------------------------------------

(defn- var-sym?
  [x]
  (and (symbol? x) (String/.startsWith (name x) "?")))

(defn- keyword->symbol
  [k]
  (when k
    (-> k name symbol)))

(defn- fetch-var
  [env sym]
  (let [k (keyword sym)]
    (when-not (contains? env k)
      (throw (ex-info (format "Unbound variable %s read during interpretation." k)
                      {:type ::unbound-read
                       :var k
                       :env env})))
    (get env k)))

(defn- eval-arg
  [fact env form]
  (cond
    (= 'this form) fact
    (#{'f1 'f2} form) (get fact (keyword form))
    (var-sym? form) (fetch-var env form)
    (and (seq? form) (= 2 (count form)) (keyword? (first form)))
    (get (eval-arg fact env (second form)) (first form))
    :else form))

(defn- eval-pred
  [fact env constraint]
  (let [[op a b] constraint]
    (case op
      =       (= (eval-arg fact env a) (eval-arg fact env b))
      not=    (not= (eval-arg fact env a) (eval-arg fact env b))
      <       (< (eval-arg fact env a) (eval-arg fact env b))
      >       (> (eval-arg fact env a) (eval-arg fact env b))
      <=      (<= (eval-arg fact env a) (eval-arg fact env b))
      >=      (>= (eval-arg fact env a) (eval-arg fact env b))
      nil?    (nil? (eval-arg fact env a))
      some?   (some? (eval-arg fact env a))
      number? (number? (eval-arg fact env a))
      and     (every? #(eval-pred fact env %) (rest constraint))
      or      (boolean (some #(eval-pred fact env %) (rest constraint)))
      not     (not (eval-pred fact env a))
      (throw (ex-info (format "Unsupported micro-domain operator: %s" op)
                      {:type ::unsupported-op
                       :op op
                       :constraint constraint})))))

(defn- collect-vars
  "Returns the set of `?`-prefixed variable symbols anywhere in `form`."
  [form]
  (into #{} (filter var-sym?) (tree-seq coll? seq form)))

(defn- classify-equality-constraint
  [{:keys [eq-vars free-vars alpha-cs join-filter-cs]} constraint]
  (let [top-vars (into #{}
                       (comp (filter var-sym?)
                             (remove free-vars))
                       (rest constraint))
        nested-vars (into #{}
                          (comp (remove symbol?)
                                (mapcat collect-vars)
                                (remove eq-vars))
                          (rest constraint))
        next-eq (set/union eq-vars top-vars)
        next-free (set/union free-vars nested-vars)]
    (if (seq nested-vars)
      {:eq-vars next-eq
       :free-vars next-free
       :alpha-cs alpha-cs
       :join-filter-cs (conj join-filter-cs constraint)}
      {:eq-vars next-eq
       :free-vars next-free
       :alpha-cs (conj alpha-cs constraint)
       :join-filter-cs join-filter-cs})))

(defn- classify-non-equality-constraint
  [{:keys [eq-vars free-vars alpha-cs join-filter-cs]} constraint]
  (let [new-free (set/difference (collect-vars constraint) eq-vars)]
    (if (empty? new-free)
      {:eq-vars eq-vars
       :free-vars free-vars
       :alpha-cs (conj alpha-cs constraint)
       :join-filter-cs join-filter-cs}
      {:eq-vars eq-vars
       :free-vars (set/union free-vars new-free)
       :alpha-cs alpha-cs
       :join-filter-cs (conj join-filter-cs constraint)})))

(defn- split-constraints
  "Splits a fact condition's constraints into alpha vs. join-filter constraints
  and equality-bound vs. free variable symbols."
  [constraints]
  (reduce (fn [acc constraint]
            (if (and (seq? constraint) (= '= (first constraint)))
              (classify-equality-constraint acc constraint)
              (classify-non-equality-constraint acc constraint)))
          {:eq-vars #{}
           :free-vars #{}
           :alpha-cs []
           :join-filter-cs []}
          constraints))

(defn- extract-condition-elem-keys
  "Returns the keyword bindings produced by a fact condition's alpha node."
  [{:keys [constraints fact-binding]}]
  (let [{:keys [eq-vars]} (split-constraints constraints)]
    (cond-> (into #{} (map keyword) eq-vars)
      fact-binding (conj fact-binding))))

(defn- eval-alpha-constraint
  [fact bindings constraint]
  (cond
    (empty? constraint)
    bindings

    (and (seq? constraint) (= '= (first constraint)))
    (let [[_ lhs rhs] constraint
          l-var? (var-sym? lhs)
          r-var? (var-sym? rhs)
          l-key (when l-var? (keyword lhs))
          r-key (when r-var? (keyword rhs))]
      (cond
        (and l-var?
             (not (contains? bindings l-key))
             (or (not r-var?) (contains? bindings r-key)))
        (assoc bindings l-key (eval-arg fact bindings rhs))

        (and r-var?
             (not (contains? bindings r-key))
             (or (not l-var?) (contains? bindings l-key)))
        (assoc bindings r-key (eval-arg fact bindings lhs))

        (and l-var?
             r-var?
             (not (contains? bindings l-key))
             (not (contains? bindings r-key)))
        (throw (ex-info (format "Malformed variable binding for #{%s %s}." lhs rhs)
                        {:type ::malformed-alpha-binding
                         :constraint constraint}))

        (= (eval-arg fact bindings lhs) (eval-arg fact bindings rhs))
        bindings

        :else nil))

    :else
    (when (eval-pred fact bindings constraint)
      bindings)))

(defn- eval-alpha
  "Matches facts of `(:type cond-map)` in `wm`, returning `[fact elem-bindings]`
  pairs."
  [{:keys [type constraints fact-binding]} wm]
  (let [{:keys [alpha-cs]} (split-constraints constraints)
        init-bindings (fn [fact]
                        (if fact-binding
                          {fact-binding fact}
                          {}))]
    (into []
          (keep (fn [fact]
                  (when (= type (:type fact))
                    (when-let [bindings (reduce (fn [b c]
                                                  (if-let [b' (eval-alpha-constraint fact b c)]
                                                    b'
                                                    (reduced nil)))
                                                (init-bindings fact)
                                                alpha-cs)]
                      [fact bindings]))))
          wm)))

(defn- join-filter-passes?
  [{:keys [fact token elem-bindings join-filter-cs]}]
  (if (empty? join-filter-cs)
    true
    (let [env (merge token elem-bindings)]
      (every? #(eval-pred fact env %) join-filter-cs))))

(defn- classify-raw-leaf-kind
  [condition]
  (cond
    (map? condition)
    (cond
      (:type condition) :fact
      (:accumulator condition) :accumulator
      :else :test)

    (and (sequential? condition) (= :exists (first condition)))
    :exists

    (and (sequential? condition) (= :not (first condition)))
    (let [child (second condition)]
      (cond
        (and (map? child) (:type child)) :not-fact
        (and (map? child) (not (:accumulator child))) :not-test
        :else :not-compound))

    :else
    (throw (ex-info (format "Unexpected leaf condition: %s" (pr-str condition))
                    {:type ::unexpected-leaf
                     :condition condition}))))

(defn- assert-ancestor-bindings!
  [tokens ancestor-bindings leaf]
  (doseq [t tokens]
    (when-not (every? #(contains? t %) ancestor-bindings)
      (throw (ex-info "Token missing expected ancestor-bindings key."
                      {:type ::missing-ancestor-binding
                       :expected ancestor-bindings
                       :token t
                       :leaf leaf})))))

;;; ---------------------------------------------------------------------------
;;; Core relational token evaluator
;;; ---------------------------------------------------------------------------

(defn- eval-fact-leaf
  [{:keys [cond-map tokens ancestor-bindings wm]}]
  (let [elems (eval-alpha cond-map wm)
        {:keys [join-filter-cs]} (split-constraints (:constraints cond-map))
        elem-keys (extract-condition-elem-keys cond-map)
        join-keys (set/intersection elem-keys ancestor-bindings)
        by-key (group-by #(select-keys (second %) join-keys) elems)]
    [(into []
           (for [t tokens
                 [fact eb] (get by-key (select-keys t join-keys))
                 :when (join-filter-passes? {:fact fact
                                             :token t
                                             :elem-bindings eb
                                             :join-filter-cs join-filter-cs})]
             (merge t eb)))
     (set/union ancestor-bindings elem-keys)]))

(defn- eval-not-fact-leaf
  [{:keys [cond-map tokens ancestor-bindings wm]}]
  (let [elems (eval-alpha cond-map wm)
        {:keys [join-filter-cs]} (split-constraints (:constraints cond-map))
        elem-keys (extract-condition-elem-keys cond-map)
        join-keys (set/intersection elem-keys ancestor-bindings)
        by-key (group-by #(select-keys (second %) join-keys) elems)]
    [(filterv (fn [t]
                (not-any? (fn [[fact eb]]
                            (join-filter-passes? {:fact fact
                                                  :token t
                                                  :elem-bindings eb
                                                  :join-filter-cs join-filter-cs}))
                          (get by-key (select-keys t join-keys))))
              tokens)
     ancestor-bindings]))

(defn- reduce-accumulator-facts
  [exists? acc-form facts]
  (cond
    exists?
    true

    (= acc-form `(acc/count))
    (count facts)

    (= acc-form `(acc/max :f1))
    (let [vs (keep :f1 facts)]
      (when (seq vs)
        (apply max vs)))

    :else
    (throw (ex-info (format "Unsupported micro-domain accumulator: %s"
                            (pr-str acc-form))
                    {:type ::unsupported-accumulator
                     :accumulator acc-form}))))

(defn- emit-accumulator-result
  [{:keys [token group-eb res-key value]}]
  (let [merged (merge token group-eb)]
    (cond
      (nil? res-key) [merged]
      (contains? merged res-key) (when (= (get merged res-key) value) [merged])
      :else [(assoc merged res-key value)])))

(defn- eval-acc-or-exists-leaf
  [{:keys [leaf-kind raw-cond tokens ancestor-bindings wm]}]
  (let [exists? (= :exists leaf-kind)
        cond-map (if exists? (second raw-cond) (:from raw-cond))
        acc-form (when-not exists? (:accumulator raw-cond))
        res-key (when-not exists? (:result-binding raw-cond))
        init-val (when (= acc-form `(acc/count)) 0)
        elems (eval-alpha cond-map wm)
        {:keys [join-filter-cs]} (split-constraints (:constraints cond-map))
        from-keys (extract-condition-elem-keys cond-map)
        join-keys (set/intersection from-keys ancestor-bindings)
        new-keys (set/difference from-keys ancestor-bindings)
        by-key (group-by #(select-keys (second %) join-keys) elems)]
    [(into []
           (for [t tokens
                 :let [matching (filter (fn [[fact eb]]
                                          (join-filter-passes? {:fact fact
                                                                :token t
                                                                :elem-bindings eb
                                                                :join-filter-cs join-filter-cs}))
                                        (get by-key (select-keys t join-keys)))]
                 out (if (seq matching)
                       (for [[g-eb g-elems] (group-by #(select-keys (second %) new-keys) matching)
                             :let [v (reduce-accumulator-facts exists? acc-form (map first g-elems))]
                             :when (some? v)
                             r (emit-accumulator-result {:token t
                                                         :group-eb g-eb
                                                         :res-key res-key
                                                         :value v})]
                         r)
                       (when (and (some? init-val) (empty? new-keys))
                         (emit-accumulator-result {:token t
                                                   :group-eb {}
                                                   :res-key res-key
                                                   :value init-val})))]
             out))
     (cond-> (set/union ancestor-bindings from-keys)
       res-key (conj res-key))]))

(defn- eval-leaf-with-compound-fn
  [{:keys [leaf tokens ancestor-bindings wm eval-compound-fn]}]
  (assert-ancestor-bindings! tokens ancestor-bindings leaf)
  (let [analyzed? (and (map? leaf) (contains? leaf :leaf-kind))
        raw-cond (if analyzed? (:condition leaf) leaf)
        leaf-kind (if analyzed? (:leaf-kind leaf) (classify-raw-leaf-kind raw-cond))]
    (case leaf-kind
      :test
      [(filterv (fn [t]
                  (every? #(eval-pred nil t %) (:constraints raw-cond)))
                tokens)
       ancestor-bindings]

      :not-test
      [(filterv (fn [t]
                  (not (every? #(eval-pred nil t %) (:constraints (second raw-cond)))))
                tokens)
       ancestor-bindings]

      :fact
      (eval-fact-leaf {:cond-map raw-cond
                       :tokens tokens
                       :ancestor-bindings ancestor-bindings
                       :wm wm})

      :not-fact
      (eval-not-fact-leaf {:cond-map (second raw-cond)
                           :tokens tokens
                           :ancestor-bindings ancestor-bindings
                           :wm wm})

      (:accumulator :exists)
      (eval-acc-or-exists-leaf {:leaf-kind leaf-kind
                                :raw-cond raw-cond
                                :tokens tokens
                                :ancestor-bindings ancestor-bindings
                                :wm wm})

      :not-compound
      [(filterv (fn [t]
                  (empty? (eval-compound-fn {:leaf leaf
                                             :token t
                                             :ancestor-bindings ancestor-bindings
                                             :wm wm})))
                tokens)
       ancestor-bindings])))

;;; ---------------------------------------------------------------------------
;;; Analyzed-plan interpreter (consumes `clara.rules.compiler.analysis/analyze-lhs`)
;;; ---------------------------------------------------------------------------

(declare eval-analyzed-units)

(defn- eval-analyzed-clause
  [{:keys [leaves tokens ancestor-bindings wm]}]
  (reduce (fn [[ts ab] leaf]
            (eval-leaf-with-compound-fn
             {:leaf leaf
              :tokens ts
              :ancestor-bindings ab
              :wm wm
              :eval-compound-fn
              (fn [{:keys [leaf token ancestor-bindings wm]}]
                (when-not (contains? leaf :inner-units)
                  (throw (ex-info "Analyzed :not-compound leaf missing :inner-units."
                                  {:type ::missing-inner-units
                                   :leaf leaf})))
                (first (eval-analyzed-units {:units (:inner-units leaf)
                                             :tokens [token]
                                             :ancestor-bindings ancestor-bindings
                                             :wm wm})))}))
          [tokens ancestor-bindings]
          leaves))

(defn- assert-matching-bindings!
  [label expected actual unit]
  (when (and (some? expected) (not= expected actual))
    (throw (ex-info (format "%s disagrees with interpreter." label)
                    {:type ::ancestor-bindings-mismatch
                     :expected expected
                     :actual actual
                     :unit unit}))))

(defn- eval-analyzed-units
  [{:keys [units tokens ancestor-bindings wm]}]
  (reduce (fn [[ts ab] unit]
            (assert-matching-bindings! "Unit :ancestor-bindings-before"
                                       (:ancestor-bindings-before unit)
                                       ab
                                       unit)
            (let [clauses (:clauses unit)
                  clause-results (mapv (fn [clause]
                                         (let [leaves (if (map? clause) (:leaves clause) clause)]
                                           (eval-analyzed-clause {:leaves leaves
                                                                  :tokens ts
                                                                  :ancestor-bindings ab
                                                                  :wm wm})))
                                       clauses)
                  out-tokens (into [] (mapcat first) clause-results)
                  out-ab (if (= 1 (count clause-results))
                           (second (first clause-results))
                           (apply set/intersection (map second clause-results)))]
              (assert-matching-bindings! "Unit :ancestor-bindings-after"
                                         (:ancestor-bindings-after unit)
                                         out-ab
                                         unit)
              [out-tokens out-ab]))
          [tokens ancestor-bindings]
          units))

(defn eval-analyzed-lhs
  "Evaluates an analyzed LHS plan from `clara.rules.compiler.analysis/analyze-lhs`
  over working memory `wm`."
  [{:keys [units ancestor-bindings]} wm]
  (let [[out-tokens out-ab] (eval-analyzed-units {:units units
                                                  :tokens [{}]
                                                  :ancestor-bindings #{}
                                                  :wm wm})]
    (assert-matching-bindings! "Top-level :ancestor-bindings"
                               ancestor-bindings
                               out-ab
                               nil)
    {:tokens out-tokens
     :ancestor-bindings out-ab}))

;;; ---------------------------------------------------------------------------
;;; Independent expanded-path reference evaluator
;;; ---------------------------------------------------------------------------

(defn expand-cond
  "Expands a condition into flat conjunctive leaf vectors by Cartesian product
  for `:and` and concatenation for `:or`, keeping compound negations opaque."
  [c]
  (cond
    (map? c)
    [[c]]

    (and (sequential? c) (= :and (first c)))
    (let [children (rest c)]
      (when (empty? children)
        (throw (ex-info "Empty :and condition."
                        {:type ::invalid-condition
                         :condition c})))
      (reduce (fn [acc child]
                (let [child-paths (expand-cond child)]
                  (into [] (for [a acc, b child-paths] (into a b)))))
              [[]]
              children))

    (and (sequential? c) (= :or (first c)))
    (let [children (rest c)]
      (when (empty? children)
        (throw (ex-info "Empty :or condition."
                        {:type ::invalid-condition
                         :condition c})))
      (into [] (mapcat expand-cond) children))

    :else
    [[c]]))

(defn expand-paths
  "Expands an LHS vector into all flat conjunctive sub-rule paths."
  [lhs]
  (if (empty? lhs)
    [[]]
    (expand-cond (into [:and] lhs))))

(declare classify-path-leaf)

(defn- summarize-compound-negation-paths
  [inner-cond]
  (let [inner-paths (expand-cond inner-cond)
        path-summaries (mapv (fn [path]
                               (let [ls (mapv classify-path-leaf path)
                                     pb (into #{} (mapcat :bound) ls)
                                     pu (-> #{}
                                            (into (mapcat :unbound) ls)
                                            (set/difference pb))
                                     pnl (-> #{}
                                             (into (mapcat :neg-locals) ls)
                                             (set/difference pb))]
                                 {:bound pb
                                  :unbound pu
                                  :neg-locals pnl}))
                             inner-paths)]
    {:unbound (into #{} (mapcat :unbound) path-summaries)
     :neg-locals (into (into #{} (mapcat :bound) path-summaries)
                       (mapcat :neg-locals)
                       path-summaries)}))

(defn- classify-path-leaf
  [leaf]
  (case (classify-raw-leaf-kind leaf)
    :fact
    (let [{:keys [eq-vars free-vars]} (split-constraints (:constraints leaf))
          fb (keyword->symbol (:fact-binding leaf))]
      {:condition leaf
       :leaf-kind :fact
       :bound (cond-> eq-vars fb (conj fb))
       :unbound free-vars
       :neg-locals #{}
       :is-accumulator false})

    :test
    {:condition leaf
     :leaf-kind :test
     :bound #{}
     :unbound (collect-vars (:constraints leaf))
     :neg-locals #{}
     :is-accumulator false}

    :accumulator
    (let [{:keys [eq-vars free-vars]} (split-constraints (get-in leaf [:from :constraints]))
          fb (keyword->symbol (get-in leaf [:from :fact-binding]))
          rb (keyword->symbol (:result-binding leaf))]
      {:condition leaf
       :leaf-kind :accumulator
       :bound (cond-> eq-vars fb (conj fb) rb (conj rb))
       :unbound free-vars
       :neg-locals #{}
       :is-accumulator true})

    :exists
    (let [inner (second leaf)
          {:keys [eq-vars free-vars]} (split-constraints (:constraints inner))]
      {:condition leaf
       :leaf-kind :exists
       :bound eq-vars
       :unbound free-vars
       :neg-locals #{}
       :is-accumulator false})

    :not-fact
    (let [inner (second leaf)
          {:keys [eq-vars free-vars]} (split-constraints (:constraints inner))
          fb (keyword->symbol (:fact-binding inner))]
      {:condition leaf
       :leaf-kind :not-fact
       :bound #{}
       :unbound free-vars
       :neg-locals (cond-> eq-vars fb (conj fb))
       :is-accumulator false})

    :not-test
    {:condition leaf
     :leaf-kind :not-test
     :bound #{}
     :unbound (collect-vars (:constraints (second leaf)))
     :neg-locals #{}
     :is-accumulator false}

    :not-compound
    (let [{:keys [unbound neg-locals]} (summarize-compound-negation-paths (second leaf))]
      {:condition leaf
       :leaf-kind :not-compound
       :bound #{}
       :unbound unbound
       :neg-locals neg-locals
       :is-accumulator false})))

(defn sort-single-path
  "Sorts a flat conjunctive path of leaves: needs bound, negation locals wait
  for remaining binders, accumulators deferred, ties keep written order."
  [seed-syms leaves]
  (let [classified (mapv classify-path-leaf leaves)]
    (loop [sorted []
           bound (set seed-syms)
           remaining classified]
      (if (empty? remaining)
        (mapv :condition sorted)
        (let [rem-bound (into #{} (mapcat :bound) remaining)
              satisfied? (fn [{:keys [unbound neg-locals]}]
                           (and (set/subset? unbound bound)
                                (empty? (set/intersection neg-locals rem-bound))))
              sat-non-acc (filterv #(and (not (:is-accumulator %)) (satisfied? %)) remaining)
              chosen (if (seq sat-non-acc)
                       sat-non-acc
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

(declare eval-expanded-paths-seeded)

(defn- eval-single-path
  [{:keys [raw-leaves tokens ancestor-bindings wm]}]
  (let [seed-syms (into #{} (map keyword->symbol) ancestor-bindings)
        sorted-leaves (sort-single-path seed-syms raw-leaves)]
    (reduce (fn [[ts ab] raw-leaf]
              (eval-leaf-with-compound-fn
               {:leaf raw-leaf
                :tokens ts
                :ancestor-bindings ab
                :wm wm
                :eval-compound-fn
                (fn [{:keys [leaf token ancestor-bindings wm]}]
                  (eval-expanded-paths-seeded {:lhs [(second leaf)]
                                               :tokens [token]
                                               :ancestor-bindings ancestor-bindings
                                               :wm wm}))}))
            [tokens ancestor-bindings]
            sorted-leaves)))

(defn- eval-expanded-paths-seeded
  [{:keys [lhs tokens ancestor-bindings wm]}]
  (into []
        (mapcat (fn [path]
                  (first (eval-single-path {:raw-leaves path
                                            :tokens tokens
                                            :ancestor-bindings ancestor-bindings
                                            :wm wm}))))
        (expand-paths lhs)))

(defn eval-expanded-paths
  "Reference evaluator: expands `lhs` into flat conjunctive paths, sorts and
  evaluates each path independently, and concatenates the output token bags."
  [lhs wm]
  (eval-expanded-paths-seeded {:lhs lhs
                               :tokens [{}]
                               :ancestor-bindings #{}
                               :wm wm}))

;;; ---------------------------------------------------------------------------
;;; Multiset comparison & real `r/mk-session` helpers
;;; ---------------------------------------------------------------------------

(defn project-rhs
  "Projects `tokens` onto `rhs-bindings` (defaulting absent keys to `nil`) and
  returns a `frequencies` multiset."
  [tokens rhs-bindings]
  (frequencies
   (map (fn [t]
          (into {} (map (fn [k] [k (get t k)])) rhs-bindings))
        tokens)))

(defn run-lhs-in-mk-session
  "Compiles `lhs` as a Clara query with `:fact-type-fn :type`, inserts `wm`,
  fires rules, and returns query result `frequencies`."
  ([lhs wm]
   (run-lhs-in-mk-session lhs #{} wm))
  ([lhs params wm]
   (let [q {:name "verification-query"
            :lhs (vec lhs)
            :params (set params)}
         session (-> (r/mk-session [q]
                                   :fact-type-fn :type
                                   :cache false
                                   :compiler-cache false)
                     (r/insert-all wm)
                     (r/fire-rules))]
     (frequencies (r/query session "verification-query")))))

(defn run-expanded-paths-in-mk-session
  "Expands `lhs` into flat conjunctive sub-queries, runs each through
  `r/mk-session`, and returns the projected RHS `frequencies`."
  [lhs rhs-bindings wm]
  (let [paths (expand-paths lhs)
        all-tokens (into []
                         (mapcat (fn [path]
                                   (let [q {:name "expanded-path-query"
                                            :lhs path
                                            :params #{}}
                                         s (-> (r/mk-session [q]
                                                             :fact-type-fn :type
                                                             :cache false
                                                             :compiler-cache false)
                                               (r/insert-all wm)
                                               (r/fire-rules))]
                                     (r/query s "expanded-path-query"))))
                         paths)]
    (project-rhs all-tokens rhs-bindings)))
