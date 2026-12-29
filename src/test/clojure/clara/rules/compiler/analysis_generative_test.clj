(ns clara.rules.compiler.analysis-generative-test
  "Generative property tests for `clara.rules.compiler.analysis` and calibration
  of `clara.rules.compiler.analysis-interpreter` against `r/mk-session`."
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clara.rules.compiler.analysis :as analysis]
            [clara.rules.compiler.analysis-interpreter :as interp]
            [clara.tools.inspect :as inspect]
            [clojure.set :as set]
            [clojure.test :refer [deftest is]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

;;; ---------------------------------------------------------------------------
;;; Configuration & assertion helper
;;; ---------------------------------------------------------------------------

(def ^:dynamic *calibration-trials* 200)
(def ^:dynamic *equivalence-trials* 10000)
(def ^:dynamic *order-invariance-trials* 5000)
(def ^:dynamic *rejection-trials* 5000)
(def ^:dynamic *query-params-trials* 2000)
(def ^:dynamic *origin-path-trials* 2000)
(def ^:dynamic *session-equivalence-trials* 200)

(def valid-error-reasons
  "Compile-error `:reason` keywords accepted from `analysis/analyze-lhs`.
  Excludes `:not-implemented` so stubbed functions fail immediately."
  #{:empty-boolean-condition
    :illegal-negation
    :illegal-exists
    :unknown-condition-type
    :malformed-variable-binding
    :self-fact-binding
    :self-result-binding
    :exists-fact-binding
    :unbound-variable
    :wait-cycle
    :path-dependent-variable
    :path-dependent-accumulator
    :nested-compound-negation})

(defn- assert-quick-check!
  [prop-name num-tests property]
  (let [res (tc/quick-check num-tests property)]
    (is (true? (:pass? res))
        (format "%s failed (seed %s, after %s/%s tests).\nShrunk: %s\nResult: %s"
                prop-name
                (:seed res)
                (:num-tests res)
                num-tests
                (pr-str (get-in res [:shrunk :smallest]))
                (pr-str (or (get-in res [:shrunk :result-data])
                            (:result-data res)
                            (:result res)))))))

;;; ---------------------------------------------------------------------------
;;; Shared micro-domain constructors & working-memory generators
;;; ---------------------------------------------------------------------------

(def ^:private fact-types [:A :B :C :D])
(def ^:private value-domain [0 1 2 nil])
(def ^:private var-pool ['?x '?y '?z '?w])
(def ^:private fact-args '[{:keys [f1 f2]}])

(defn- ->fact-cond
  ([fact-type constraints]
   (->fact-cond fact-type constraints nil))
  ([fact-type constraints fact-binding]
   (cond-> {:type fact-type
            :args fact-args
            :constraints (vec constraints)}
     fact-binding (assoc :fact-binding fact-binding))))

(defn- ->test-cond
  [constraints]
  {:constraints (vec constraints)})

(defn- ->count-acc
  ([from-cond]
   (->count-acc from-cond nil))
  ([from-cond result-binding]
   (cond-> {:accumulator `(acc/count)
            :from from-cond}
     result-binding (assoc :result-binding result-binding))))

(defn- ->max-acc
  "Builds an `acc/max` condition over `:f1`, guarded with `(number? f1)` so nil
  `:f1` values do not throw NPE while preserving nil-initial-value semantics."
  ([from-cond]
   (->max-acc from-cond nil))
  ([from-cond result-binding]
   (let [guarded-from (update from-cond
                              :constraints
                              (fn [cs] (into ['(number? f1)] cs)))]
     (cond-> {:accumulator `(acc/max :f1)
              :from guarded-from}
       result-binding (assoc :result-binding result-binding)))))

(defn- gen-fact-of-type
  [fact-type]
  (gen/let [v1 (gen/elements value-domain)
            v2 (gen/elements value-domain)]
    {:type fact-type
     :f1 v1
     :f2 v2}))

(defn- collect-fact-types
  [lhs]
  (let [found (into #{}
                    (keep (fn [node]
                            (when (and (map? node) (:type node))
                              (:type node))))
                    (tree-seq coll? seq lhs))]
    (if (seq found)
      (-> found sort vec)
      fact-types)))

(defn- gen-working-memories
  "Generates `random-count` random working memories plus an empty working memory
  and a duplicate-fact working memory."
  [lhs random-count]
  (let [types (collect-fact-types lhs)
        gen-one-fact (gen/bind (gen/elements types) gen-fact-of-type)
        gen-rand-wm (gen/vector gen-one-fact 1 7)
        gen-dup-wm (gen/let [base (gen/vector gen-one-fact 1 3)]
                     (into base base))]
    (gen/let [rand-wms (gen/vector gen-rand-wm random-count)
              dup-wm gen-dup-wm]
      (into [[] dup-wm] rand-wms))))

;;; ---------------------------------------------------------------------------
;;; Constraint & leaf generators
;;; ---------------------------------------------------------------------------

(defn- var-sym?
  [x]
  (and (symbol? x) (String/.startsWith (name x) "?")))

(defn- extract-eq-vars
  [constraints]
  (into #{}
        (comp (filter #(and (seq? %) (= '= (first %))))
              (mapcat rest)
              (filter var-sym?))
        constraints))

(defn- gen-eq-constraint
  [var-sym]
  (gen/let [field-or-const (gen/elements ['f1 'f2 0 1])
            flip? gen/boolean]
    (if flip?
      (list '= field-or-const var-sym)
      (list '= var-sym field-or-const))))

(defn- gen-join-filter-constraint
  [var-sym]
  (gen/elements [(list 'not= 'f1 var-sym)
                 (list 'not= 'f2 var-sym)
                 (list 'and '(number? f1) (list 'number? var-sym) (list '< 'f1 var-sym))]))

(def ^:private gen-alpha-const-constraint
  (gen/elements ['(= f1 0) '(= f2 1) '(not= f1 2) '(some? f1)]))

(defn- gen-fact-leaf
  [eq-var-pool jf-var-pool {:keys [allow-fact-binding?]}]
  (gen/let [t (gen/elements fact-types)
            eq-vars (if (seq eq-var-pool)
                      (gen/vector-distinct (gen/elements eq-var-pool)
                                           {:min-elements 0
                                            :max-elements 2})
                      (gen/return []))
            eq-cs (apply gen/tuple (map gen-eq-constraint eq-vars))
            add-const? gen/boolean
            const-c gen-alpha-const-constraint
            jf-vars (if (seq jf-var-pool)
                      (gen/vector-distinct (gen/elements jf-var-pool)
                                           {:min-elements 0
                                            :max-elements 1})
                      (gen/return []))
            jf-cs (apply gen/tuple (map gen-join-filter-constraint jf-vars))
            use-fb? (if allow-fact-binding?
                      (gen/frequency [[1 (gen/return true)] [4 (gen/return false)]])
                      (gen/return false))
            fb-sym (if (and use-fb? (seq eq-var-pool))
                     (gen/elements (or (seq (remove (set eq-vars) var-pool)) var-pool))
                     (gen/return nil))]
    (let [cs (cond-> (vec eq-cs)
               add-const? (conj const-c)
               true (into jf-cs))]
      (->fact-cond t cs (when (and use-fb? fb-sym) (keyword fb-sym))))))

(defn- gen-test-leaf
  [bound-vars]
  (gen/let [v1 (gen/elements bound-vars)
            v2 (gen/elements bound-vars)
            c (gen/elements [(list '= v1 0)
                             (list 'not= v1 1)
                             (list 'nil? v1)
                             (list 'some? v1)
                             (list 'not= v1 v2)])]
    (->test-cond [c])))

(defn- gen-accumulator-leaf
  [eq-var-pool jf-var-pool res-var-pool]
  (gen/let [from-cond (gen-fact-leaf eq-var-pool jf-var-pool {:allow-fact-binding? false})
            acc-kind (gen/elements [:count :max])
            has-res? (gen/frequency [[4 (gen/return true)] [1 (gen/return false)]])
            res-candidates (let [from-eq-vars (extract-eq-vars (:constraints from-cond))]
                             (gen/return (into [] (remove from-eq-vars) res-var-pool)))
            res-sym (if (and has-res? (seq res-candidates))
                      (gen/elements res-candidates)
                      (gen/return nil))]
    (let [rb (when res-sym (keyword res-sym))]
      (case acc-kind
        :count (->count-acc from-cond rb)
        :max   (->max-acc from-cond rb)))))

;;; ---------------------------------------------------------------------------
;;; Generators
;;; ---------------------------------------------------------------------------

(defn- gen-calibration-backbone
  [v]
  (gen/let [t (gen/elements fact-types)
            eq-c (gen-eq-constraint v)
            use-fb? (gen/frequency [[1 (gen/return true)] [5 (gen/return false)]])]
    (->fact-cond t [eq-c] (when (and use-fb? (= v '?x)) :?w))))

(def gen-calibration-case
  "Single-path conjunctive rules (no `:or`) valid in `r/mk-session`, used to
  calibrate `clara.rules.compiler.analysis-interpreter` against the live engine."
  (gen/let [backbone-vars (gen/vector-distinct (gen/elements ['?x '?y])
                                               {:min-elements 1
                                                :max-elements 2})
            backbone-facts (apply gen/tuple (map gen-calibration-backbone backbone-vars))
            all-vars (gen/return (vec (distinct
                                       (cond-> backbone-vars
                                         (some :fact-binding backbone-facts) (conj '?w)))))
            extra-count (gen/choose 0 3)
            extras (gen/vector
                    (gen/frequency
                     [[3 (gen-fact-leaf var-pool backbone-vars {:allow-fact-binding? false})]
                      [2 (gen-test-leaf all-vars)]
                      [1 (gen/fmap (fn [t] [:not t]) (gen-test-leaf all-vars))]
                      [2 (gen/fmap (fn [f] [:not f])
                                   (gen-fact-leaf backbone-vars
                                                  backbone-vars
                                                  {:allow-fact-binding? false}))]
                      [2 (gen/fmap (fn [f] [:exists f])
                                   (gen-fact-leaf (conj backbone-vars '?z)
                                                  []
                                                  {:allow-fact-binding? false}))]
                      [3 (gen-accumulator-leaf (conj backbone-vars '?z)
                                               backbone-vars
                                               var-pool)]])
                    extra-count)
            lhs (gen/shuffle (into (vec backbone-facts) extras))
            wms (gen-working-memories lhs 3)]
    {:lhs lhs
     :wms wms}))

(defn- gen-simple-unit
  [backbone-vars]
  (let [local-vars (into [] (remove (set backbone-vars)) var-pool)]
    (gen/frequency
     [[4 (gen-fact-leaf var-pool backbone-vars {:allow-fact-binding? true})]
      [2 (gen-test-leaf backbone-vars)]
      [1 (gen/fmap (fn [t] [:not t]) (gen-test-leaf backbone-vars))]
      [3 (gen/fmap (fn [f] [:not f])
                   (gen-fact-leaf (into backbone-vars (take 1 local-vars))
                                  backbone-vars
                                  {:allow-fact-binding? true}))]
      [2 (gen/fmap (fn [f] [:exists f])
                   (gen-fact-leaf var-pool backbone-vars {:allow-fact-binding? false}))]
      [3 (gen-accumulator-leaf var-pool backbone-vars var-pool)]])))

(defn- gen-clause-branch
  [backbone-vars]
  (gen/frequency
   [[4 (gen-simple-unit backbone-vars)]
    [3 (gen/let [n (gen/choose 2 3)
                 leaves (gen/vector (gen-simple-unit backbone-vars) n)
                 shuffled (gen/shuffle leaves)]
         (into [:and] shuffled))]]))

(defn- gen-or-unit
  [backbone-vars]
  (gen/let [n (gen/choose 2 3)
            branches (gen/vector (gen-clause-branch backbone-vars) n)]
    (into [:or] branches)))

(defn- gen-distributing-and-unit
  [backbone-vars]
  (gen/let [or-u (gen-or-unit backbone-vars)
            side (gen-simple-unit backbone-vars)
            flip? gen/boolean]
    (if flip?
      [:and side or-u]
      [:and or-u side])))

(defn- gen-compound-negation
  [backbone-vars depth]
  (gen/frequency
   [[3 (gen/let [l1 (gen-simple-unit backbone-vars)
                 l2 (gen-simple-unit backbone-vars)]
         [:not [:and l1 l2]])]
    [2 (gen/fmap (fn [u] [:not u]) (gen-or-unit backbone-vars))]
    [1 (gen/fmap (fn [f] [:not [:not f]])
                 (gen-fact-leaf var-pool backbone-vars {:allow-fact-binding? false}))]
    [1 (gen/fmap (fn [f] [:not [:exists f]])
                 (gen-fact-leaf var-pool backbone-vars {:allow-fact-binding? false}))]
    [1 (gen/fmap (fn [a] [:not a])
                 (gen-accumulator-leaf var-pool backbone-vars var-pool))]
    [(if (pos? depth) 1 0)
     (gen/let [l1 (gen-simple-unit backbone-vars)
               inner-cn (gen-compound-negation backbone-vars (dec depth))]
       [:not [:and l1 inner-cn]])]]))

(defn- gen-structured-backbone
  [v]
  (gen/let [t (gen/elements fact-types)
            eq-c (gen-eq-constraint v)
            use-exists? (gen/frequency [[1 (gen/return true)] [4 (gen/return false)]])]
    (let [f (->fact-cond t [eq-c])]
      (if use-exists? [:exists f] f))))

(def gen-structured-lhs
  "Structured, mostly-valid LHS vectors with scrambled unit and clause order,
  covering `:or`, distributing `:and`, negation locals, `:exists`, accumulators,
  and top-level/nested/recursive compound negations."
  (gen/let [backbone-vars (gen/vector-distinct (gen/elements ['?x '?y])
                                               {:min-elements 1
                                                :max-elements 2})
            backbone-units (apply gen/tuple (map gen-structured-backbone backbone-vars))
            extra-count (gen/choose 1 4)
            extras (gen/vector
                    (gen/frequency
                     [[4 (gen-simple-unit backbone-vars)]
                      [4 (gen-or-unit backbone-vars)]
                      [2 (gen-distributing-and-unit backbone-vars)]
                      [2 (gen-compound-negation backbone-vars 1)]
                      [2 (gen/let [cn (gen-compound-negation backbone-vars 0)
                                   alt (gen-simple-unit backbone-vars)]
                           [:or cn alt])]])
                    extra-count)
            lhs (gen/shuffle (into (vec backbone-units) extras))
            wms (gen-working-memories lhs 4)]
    {:lhs lhs
     :wms wms}))

(def gen-adversarial-lhs
  "LHS vectors containing targeted invalid binding, ordering, or structural
  patterns to verify rejection soundness."
  (gen/one-of
   [;; Path-dependent :or variable referenced by later test
    (gen/return [[:or (->fact-cond :A ['(= ?x f1)]) (->fact-cond :B [])]
                 (->test-cond ['(some? ?x)])])
    ;; Partially-bound :or whose only other binder is an accumulator
    (gen/return [[:or (->fact-cond :A ['(= ?x f1)]) (->fact-cond :B [])]
                 (->count-acc (->fact-cond :C ['(= ?x f1)]) :?n)])
    ;; Two mutually-waiting :or units
    (gen/return [[:or
                  (->fact-cond :A ['(= ?x f1) '(= ?y f2)])
                  (->fact-cond :B ['(= ?y f2)])]
                 [:or
                  (->fact-cond :C ['(= ?y f1) '(= ?x f2)])
                  (->fact-cond :D ['(= ?x f2)])]])
    ;; Wait cycle between :or and outer binder needing :or's variable
    (gen/return [[:or
                  (->fact-cond :A ['(= ?x f1) '(= ?y f2)])
                  (->fact-cond :B ['(= ?y f2)])]
                 (->fact-cond :C ['(= ?x f1) '(not= f2 ?y)])])
    ;; Intra-clause cyclic dependency
    (gen/return [[:or
                  [:and
                   (->fact-cond :A ['(= ?x f1) '(not= f2 ?y)])
                   (->fact-cond :B ['(= ?y f1) '(not= f2 ?x)])]
                  (->fact-cond :C [])]])
    ;; Earlier negation referencing a path-dependent :or variable
    (gen/return [[:not (->fact-cond :C ['(= ?x f1) '(not= ?x 0)])]
                 [:or (->fact-cond :A ['(= ?x f1)]) (->fact-cond :B [])]])
    ;; Mixed-accumulator :or sharing a bound variable with another accumulator
    (gen/return [(->count-acc (->fact-cond :D ['(= ?x f1)]) :?m)
                 [:or
                  (->count-acc (->fact-cond :C ['(= ?x f1)]) :?n)
                  (->fact-cond :B ['(= ?x f1)])]])
    ;; Self-referencing :fact-binding
    (gen/return [(->fact-cond :A ['(= (:f1 ?f) 1)] :?f)])
    ;; Accumulator :result-binding referenced inside its own :from
    (gen/return [(->count-acc (->fact-cond :A ['(not= f1 ?n)]) :?n)])
    ;; :fact-binding on :exists
    (gen/return [[:exists (->fact-cond :A ['(= ?x f1)] :?f)]])
    ;; Negated test with unbound variable
    (gen/return [[:not (->test-cond ['(= ?z 1)])]])
    ;; Malformed variable-only equality with no value
    (gen/return [(->fact-cond :A ['(= ?x ?y)])])
    ;; Empty boolean conditions and illegal :not arity
    (gen/elements [[[:and]]
                   [[:or]]
                   [[:and (->fact-cond :A []) [:and]]]
                   [[:not]]
                   [[:not (->fact-cond :A []) (->fact-cond :B [])]]])
    ;; Structured LHS with a random invalid condition appended
    (gen/let [{:keys [lhs]} gen-structured-lhs
              hazard (gen/elements [[:or]
                                    [:and]
                                    [:exists (->fact-cond :A ['(= ?x f1)] :?f)]
                                    (->fact-cond :A ['(= (:f1 ?f) 0)] :?f)
                                    [:not (->test-cond ['(= ?unbound 1)])]])]
      (conj lhs hazard))]))

;;; ---------------------------------------------------------------------------
;;; Property helpers
;;; ---------------------------------------------------------------------------

(defn- condition-has-accumulator?
  [c]
  (boolean (some #(and (map? %) (contains? % :accumulator))
                 (tree-seq coll? seq c))))

(defn- permute-preserving-accumulator-order
  "Shuffles `items` while preserving the relative order of items containing
  accumulators, since accumulator ties break by written order."
  [items perm-order]
  (let [acc-items (filterv condition-has-accumulator? items)
        non-acc-items (into [] (remove condition-has-accumulator?) items)
        shuffled-non-acc (->> (map vector perm-order non-acc-items)
                              (sort-by first)
                              (mapv second))
        total (count items)
        acc-slots (->> (range total)
                       (map vector (drop (count non-acc-items) perm-order))
                       (sort-by first)
                       (into #{} (comp (take (count acc-items))
                                       (map second))))]
    (loop [idx 0
           accs acc-items
           non-accs shuffled-non-acc
           out []]
      (if (= idx total)
        out
        (if (contains? acc-slots idx)
          (recur (inc idx) (subvec accs 1) non-accs (conj out (first accs)))
          (recur (inc idx) accs (subvec non-accs 1) (conj out (first non-accs))))))))

(defn- scramble-and-branches
  [cond-form keys-seq]
  (cond
    (map? cond-form) cond-form

    (and (sequential? cond-form) (= :and (first cond-form)))
    (let [children (mapv #(scramble-and-branches % keys-seq) (rest cond-form))]
      (into [:and] (permute-preserving-accumulator-order children keys-seq)))

    (and (sequential? cond-form) (contains? #{:or :not :exists} (first cond-form)))
    (into [(first cond-form)]
          (map #(scramble-and-branches % keys-seq))
          (rest cond-form))

    :else cond-form))

(defn- permute-lhs
  [lhs perm-keys]
  (-> (mapv #(scramble-and-branches % perm-keys) lhs)
      (permute-preserving-accumulator-order perm-keys)))

(defn- resolve-origin-path
  "Resolves a 0-based child-index `:origin-path` vector against written `lhs`."
  [lhs path]
  (reduce (fn [node idx]
            (nth (rest node) idx))
          (nth lhs (first path))
          (rest path)))

(defn- collect-written-leaf-paths
  [lhs]
  (letfn [(walk [path node]
            (cond
              (map? node) #{path}

              (and (sequential? node) (#{:and :or} (first node)))
              (into #{}
                    (mapcat (fn [[j child]] (walk (conj path j) child)))
                    (map-indexed vector (rest node)))

              (and (sequential? node) (= :exists (first node)))
              #{path}

              (and (sequential? node) (= :not (first node)))
              (let [child (second node)]
                (if (and (map? child) (not (:accumulator child)))
                  #{path}
                  (into #{path} (walk (conj path 0) child))))

              :else #{path}))]
    (into #{}
          (mapcat (fn [[i c]] (walk [i] c)))
          (map-indexed vector lhs))))

(defn- collect-plan-leaves
  [units]
  (into []
        (mapcat (fn [u]
                  (mapcat (fn [clause]
                            (let [leaves (if (map? clause) (:leaves clause) clause)]
                              (mapcat (fn [leaf]
                                        (if (= :not-compound (:leaf-kind leaf))
                                          (into [leaf] (collect-plan-leaves (:inner-units leaf)))
                                          [leaf]))
                                      leaves)))
                          (:clauses u))))
        units))

(defn- try-analyze-lhs
  ([production]
   (try-analyze-lhs production {}))
  ([production opts]
   (try
     {:ok (analysis/analyze-lhs production opts)}
     (catch clojure.lang.ExceptionInfo e
       (let [reason (:reason (ex-data e))]
         (if (contains? valid-error-reasons reason)
           {:rejected reason
            :ex e}
           (throw e)))))))

;;; ---------------------------------------------------------------------------
;;; Generative properties
;;; ---------------------------------------------------------------------------

(deftest ^:generative test-interpreter-calibration-against-mk-session
  (assert-quick-check!
   "Interpreter calibration vs. real mk-session"
   *calibration-trials*
   (prop/for-all [{:keys [lhs wms]} gen-calibration-case]
                 (every? (fn [wm]
                           (let [real-res (interp/run-lhs-in-mk-session lhs wm)
                                 interp-res (frequencies (interp/eval-expanded-paths lhs wm))]
                             (= real-res interp-res)))
                         wms))))

(deftest ^:generative test-analysis-matches-expanded-paths
  (assert-quick-check!
   "Analyzed LHS equivalence against expanded conjunctive paths"
   *equivalence-trials*
   (prop/for-all [{:keys [lhs wms]} gen-structured-lhs]
                 (let [res (try-analyze-lhs {:name "gen-equiv"
                                             :lhs lhs
                                             :params #{}})]
                   (if (:rejected res)
                     true
                     (let [{:keys [ancestor-bindings rhs-bindings] :as plan} (:ok res)]
                       (every? (fn [wm]
                                 (let [{analyzed-tokens :tokens} (interp/eval-analyzed-lhs plan wm)
                                       ref-tokens (interp/eval-expanded-paths lhs wm)
                                       proj-analyzed (interp/project-rhs analyzed-tokens rhs-bindings)
                                       proj-ref (interp/project-rhs ref-tokens rhs-bindings)]
                                   (and (= proj-analyzed proj-ref)
                                        (or (not= ancestor-bindings rhs-bindings)
                                            (= (frequencies analyzed-tokens)
                                               (frequencies ref-tokens))))))
                               wms)))))))

(deftest ^:generative test-analysis-is-order-invariant
  (assert-quick-check!
   "Order invariance across top-level unit and :and clause permutations"
   *order-invariance-trials*
   (prop/for-all [{:keys [lhs wms]} gen-structured-lhs
                  perm-keys (gen/vector gen/small-integer 20)]
                 (let [res1 (try-analyze-lhs {:name "gen-order-orig"
                                              :lhs lhs
                                              :params #{}})]
                   (if (:rejected res1)
                     true
                     (let [permuted-lhs (permute-lhs lhs perm-keys)
                           res2 (try-analyze-lhs {:name "gen-order-perm"
                                                  :lhs permuted-lhs
                                                  :params #{}})]
                       (and (some? (:ok res2))
                            (let [plan1 (:ok res1)
                                  plan2 (:ok res2)
                                  rhs-b (:rhs-bindings plan1)]
                              (and (= rhs-b (:rhs-bindings plan2))
                                   (every?
                                    (fn [wm]
                                      (let [t1 (:tokens (interp/eval-analyzed-lhs plan1 wm))
                                            t2 (:tokens (interp/eval-analyzed-lhs plan2 wm))]
                                        (= (interp/project-rhs t1 rhs-b)
                                           (interp/project-rhs t2 rhs-b))))
                                    wms))))))))))

(deftest ^:generative test-analysis-rejection-soundness
  (assert-quick-check!
   "Rejection soundness: valid plan or documented :reason error"
   *rejection-trials*
   (prop/for-all [lhs (gen/one-of [gen-adversarial-lhs
                                   (gen/fmap :lhs gen-structured-lhs)])]
                 (let [res (try-analyze-lhs {:name "gen-reject"
                                             :lhs lhs
                                             :params #{}})]
                   (or (map? (:ok res))
                       (contains? valid-error-reasons (:rejected res)))))))

(deftest ^:generative test-query-params-soundness
  (assert-quick-check!
   "Query :params must be bound on every path"
   *query-params-trials*
   (prop/for-all [{:keys [lhs wms]} gen-structured-lhs
                  params (gen/set (gen/elements [:?x :?y :?z]) {:max-elements 2})]
                 (let [no-param-res (try-analyze-lhs {:name "gen-params-base"
                                                      :lhs lhs
                                                      :params #{}})
                       with-param-res (try-analyze-lhs {:name "gen-params"
                                                        :lhs lhs
                                                        :params params})]
                   (cond
                     (:rejected no-param-res)
                     (boolean (:rejected with-param-res))

                     (:ok with-param-res)
                     (let [{:keys [ancestor-bindings] :as plan} (:ok with-param-res)]
                       (and (set/subset? params ancestor-bindings)
                            (every? (fn [wm]
                                      (let [{:keys [tokens]} (interp/eval-analyzed-lhs plan wm)]
                                        (every? (fn [t] (every? #(contains? t %) params)) tokens)))
                                    wms)))

                     :else
                     (let [{:keys [ancestor-bindings rhs-bindings]} (:ok no-param-res)
                           path-dep (set/difference rhs-bindings ancestor-bindings)]
                       (if (seq (set/intersection params path-dep))
                         (= :path-dependent-variable (:rejected with-param-res))
                         (contains? #{:unbound-variable :path-dependent-variable}
                                    (:rejected with-param-res)))))))))

(deftest ^:generative test-origin-path-integrity
  (assert-quick-check!
   "Every analyzed leaf resolves back to its written LHS leaf via :origin-path"
   *origin-path-trials*
   (prop/for-all [{:keys [lhs]} gen-structured-lhs]
                 (let [res (try-analyze-lhs {:name "gen-origin"
                                             :lhs lhs
                                             :params #{}})]
                   (if (:rejected res)
                     true
                     (let [plan-leaves (collect-plan-leaves (:units (:ok res)))
                           written-paths (collect-written-leaf-paths lhs)
                           emitted-paths (into #{} (map :origin-path) plan-leaves)]
                       (and (every? (fn [{:keys [origin-path condition]}]
                                      (and (vector? origin-path)
                                           (seq origin-path)
                                           (= condition (resolve-origin-path lhs origin-path))))
                                    plan-leaves)
                            (= written-paths emitted-paths))))))))

(deftest ^:generative ^:session-seam test-compiled-session-matches-expanded-paths
  (assert-quick-check!
   "Compiled mk-session matches expanded conjunctive sub-queries and inspect"
   *session-equivalence-trials*
   (prop/for-all [{:keys [lhs wms]} gen-structured-lhs]
                 (let [res (try-analyze-lhs {:name "gen-session"
                                             :lhs lhs
                                             :params #{}})]
                   (if (:rejected res)
                     true
                     (let [{:keys [rhs-bindings]} (:ok res)
                           q {:name "gen-session-q"
                              :lhs lhs
                              :params #{}}
                           base-session (r/mk-session [q]
                                                      :fact-type-fn :type
                                                      :cache false
                                                      :compiler-cache false)]
                       (and (map? (inspect/inspect base-session))
                            (every?
                             (fn [wm]
                               (let [session (-> base-session
                                                 (r/insert-all wm)
                                                 (r/fire-rules))
                                     compiled-res (interp/project-rhs
                                                   (r/query session "gen-session-q")
                                                   rhs-bindings)
                                     ref-res (interp/run-expanded-paths-in-mk-session
                                              lhs
                                              rhs-bindings
                                              wm)]
                                 (= compiled-res ref-res)))
                             wms))))))))
