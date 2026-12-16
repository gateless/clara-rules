(ns clara.rules.compiler
  "This namespace is for internal use and may move in the future.
   This is the Clara rules compiler, translating raw data structures into compiled versions and functions.
   Most users should use only the clara.rules namespace."
  (:require [clara.rules.engine :as eng]
            [clara.rules.schema :as schema]
            [clara.rules.platform :refer [jeq-wrap] :as platform]
            [clara.rules.compiler.eval :as eva]
            [clara.rules.compiler.expr :as expr]
            [clojure.core.cache.wrapped :as cache]
            [ham-fisted.api :as hf]
            [ham-fisted.set :as hs]
            [ham-fisted.mut-map :as hm]
            [clojure.set :as set]
            [schema.core :as sc])
  (:import [clara.rules.platform
            JavaEqualityWrapper]
           [clara.rules.engine
            ProductionNode
            QueryNode
            AlphaNode
            RootJoinNode
            HashJoinNode
            ExpressionJoinNode
            NegationNode
            NegationWithJoinFilterNode
            TestNode
            AccumulateNode
            AccumulateWithJoinFilterNode
            LocalTransport
            Accumulator
            NegationResult
            ISystemFact]
           [clojure.lang
            IFn]))

;; Cache of sessions for fast reloading.
(defonce default-session-cache
  (cache/lru-cache-factory {}))

;; Cache of compiled expressions
(defonce default-compiler-cache
  (cache/soft-cache-factory {}))

(defn clear-session-cache!
  "Clears the cache of reusable Clara sessions, so any subsequent sessions
   will be re-compiled from the rule definitions. This is intended for use
   by tooling or specialized needs; most users can simply specify the :cache false
   option when creating sessions."
  []
  (swap! default-session-cache empty))

(defn clear-compiler-cache!
  "Clears the default compiler cache of re-usable compiled expressions, so any
  subsequent expressions will be re-compiled. This is intended for use by tooling
  or during testing; most users can simply specify the :compiler-cache false
  option when creating sessions."
  []
  (swap! default-compiler-cache empty))

(defn- resolve-cache
  "Resolve a cache option against a shared default cache.
   nil or true selects the default; false disables caching; any other value is
   used as-is (a caller-supplied cache atom). Used for both the :cache (session)
   and :compiler-cache options so they share identical opt-out semantics."
  [option default]
  (cond
    (true? option) default
    (nil? option) default
    :else option))

(defn- transform-session-production
  "Returns `production` transformed by `transform-fn`, the global production transform fn, see
   `expr/set-global-production-transform-opts!`, for `mk-session`, or `production` itself when
   that changes nothing. A transformed rule whose `:rhs` changed has no `:handler`, so its RHS is
   compiled from the new form. A transformed query keeps the original in the set `::originals` in
   its metadata, so it can be found by either, see `build-network`."
  [transform-fn production]
  (let [transformed (transform-fn production)]
    (cond
      (identical? transformed production)
      production

      (contains? production :rhs)
      (cond-> transformed
        (not (identical? (:rhs transformed) (:rhs production)))
        (dissoc :handler))

      :else
      (vary-meta transformed assoc ::originals #{production}))))

(defn- transform-session-productions
  "Returns `productions`, each transformed by the global production transform fn, see
   `transform-session-production`, or `productions` itself when none is set."
  [productions]
  (if-let [transform-fn (expr/get-production-transform-fn)]
    (mapv (partial transform-session-production transform-fn) productions)
    productions))

(defn- merge-production-originals
  "Returns `kept`, a production, with the `::originals` of `removed`, a production strictly
   equivalent to it, added to its own, see `transform-session-production`."
  [kept removed]
  (if-let [removed-originals (-> removed meta ::originals)]
    (vary-meta kept update ::originals (fnil set/union #{}) removed-originals)
    kept))

(defn- dedupe-productions
  "Returns `productions` in order, without each production that is strictly equivalent to an earlier
   one, compared by `expr-strict-equiv-fn`, the `:expr-strict-equiv-fn` option of `mk-session`, as
   network nodes are. A production's own metadata is left out of the comparison: it holds what
   `mk-session` adds, such as the load order, not what the production compiles to. The production
   kept gets the `::originals` of those removed, see `merge-production-originals`.

   Productions that only `=` equates, e.g. two whose conditions differ only by a type hint, are kept
   apart, since they compile to different code."
  [productions expr-strict-equiv-fn]
  (let [{:keys [production-keys key->production]}
        (reduce (fn add-production [{:keys [key->production] :as acc} production]
                  (let [production-key (expr-strict-equiv-fn (with-meta production nil))]
                    (if-let [kept (get key->production production-key)]
                      (assoc-in acc
                                [:key->production production-key]
                                (merge-production-originals kept production))
                      (-> acc
                          (update :production-keys conj production-key)
                          (assoc-in [:key->production production-key] production)))))
                {:production-keys []
                 :key->production {}}
                productions)]
    (mapv key->production production-keys)))

;; Protocol for loading a source of rules and fact hierarchies.
(defprotocol IClaraSource
  (load-source [source]))

(sc/defschema BetaNode
  "These nodes exist in the beta network."
  (sc/pred (comp #{ProductionNode
                   QueryNode
                   RootJoinNode
                   HashJoinNode
                   ExpressionJoinNode
                   NegationNode
                   NegationWithJoinFilterNode
                   TestNode
                   AccumulateNode
                   AccumulateWithJoinFilterNode}
                 class)
           "Some beta node type"))

;; A rulebase -- essentially an immutable Rete network with a collection of
;; alpha and beta nodes and supporting structure.
(sc/defrecord Rulebase [;; Map of matched type to the alpha nodes that handle them.
                        alpha-roots :- {sc/Any [AlphaNode]}
                        ;; Root beta nodes (join, accumulate, etc.).
                        beta-roots :- [BetaNode]
                        ;; Productions in the rulebase.
                        productions :- #{schema/Production}
                        ;; Production nodes.
                        production-nodes :- [ProductionNode]
                        ;; Map of queries to the nodes hosting them.
                        query-nodes :- {sc/Any QueryNode}
                        ;; Map of id to one of the  alpha or beta nodes (join, accumulate, etc).
                        id-to-node :- {sc/Num (sc/conditional
                                               :activation AlphaNode
                                               :else BetaNode)}
                        ;; Function for sorting activation groups of rules for firing.
                        activation-group-sort-fn
                        ;; Function that takes a rule and returns its activation group.
                        activation-group-fn
                        ;; Function that takes facts and determines what alpha nodes they match.
                        get-alphas-fn
                        ;; A map of [node-id field-name] to function.
                        node-expr-fn-lookup :- schema/NodeFnLookup])

(defn read-only-expr
  [& _]
  true)

(def ^:dynamic *compile-ctx* nil)

(defn try-eval
  "Evals the given `expr`.  If an exception is thrown, it is caught and an
   ex-info exception is thrown with more details added.  Uses *compile-ctx*
   for additional contextual info to add to the exception details."
  [expr]
  (try
    (eval expr)
    (catch Exception e
      (let [edata (merge {:expr expr}
                         (dissoc *compile-ctx* :msg))
            msg (:msg *compile-ctx*)]
        (throw (ex-info (str (if msg (str "Failed " msg) "Failed compiling.") \newline
                             ;; Put ex-data specifically in the string since
                             ;; often only ExceptionInfo.toString() will be
                             ;; called, which doesn't show this data.
                             edata \newline)
                        edata
                        e))))))

(def effective-type
  "Returns the class the fact type `type` names when it is a symbol, else `type` itself. Memoized."
  expr/effective-type*)

(def get-fields
  "Returns a map of each field name of the fact type `type` to the symbol of its accessor: a record's
   fields, by `.-field`, or a Java bean's properties, by their read method, with underscores in the
   name replaced by dashes. Empty for any other type. Memoized."
  expr/get-fields*)

(defn flatten-expression
  "Flattens `expression` as `clojure.core/flatten` does, except that it flattens any collection,
   not only sequential ones."
  [expression]
  (expr/flatten-expression* expression))

(defn variables-as-keywords
  "Returns the set of variables in the s-expression `expression`, the symbols that start with `?`,
   as keywords."
  [expression]
  (expr/variables-as-keywords* expression))

(defn field-name->accessors-used
  "Returns a map of the field names of the fact type `type` that `constraints` use to the symbols
   of their accessors, see `get-fields`."
  [type constraints]
  (expr/field-name->accessors-used* type constraints))

(defn mk-node-fn-name
  "Returns the name of a generated node fn, for a consistent naming pattern across the rulebase.

   * `node-type` - one of the node types of `clara.rules.engine`, a key of
     `eng/node-type->abbreviated-type`.
   * `node-id` - the node's id, reported when `node-type` is unknown.
   * `fn-type` - what the fn is for the node, since a node can have more than one fn, e.g. an
     accumulate node with a join filter."
  [node-type node-id fn-type]
  (expr/mk-node-fn-name* node-type node-id fn-type))

(defn- expr-type [expression]
  (if (map? expression)
    :condition
    (first expression)))

(defn- cartesian-join
  "Performs a cartesian join to distribute disjunctions for disjunctive normal form.,
  This distributing each disjunction across every other disjunction and also across each
  given conjunction. Returns a sequence where each element contains a sequence
  of conjunctions that can be used in rules."
  [disjunctions-to-distribute conjunctions]

  ;; For every disjuction, do a cartesian join to distribute it
  ;; across every other disjuction. We also must distributed it across
  ;; each conjunction
  (reduce
   (fn [distributed-disjunctions disjunction-to-distribute]

     (for [expression disjunction-to-distribute
           distributed-disjunction distributed-disjunctions]
       (conj distributed-disjunction expression)))

   ;; Start with our conjunctions to join to, since we must distribute
   ;; all disjunctions across these as well.
   [conjunctions]
   disjunctions-to-distribute))

(sc/defn to-dnf
  "Convert a lhs expression to disjunctive normal form."
  [expression :- schema/Condition]
  (condp = (expr-type expression)
    ;; Individual conditions can return unchanged.
    :condition
    expression

    :test
    expression

    :exists
    expression

    ;; Apply de Morgan's law to push negation nodes to the leaves.
    :not
    (let [children (rest expression)
          child (first children)]

      (when (not= 1 (count children))
        (throw (ex-info "Negation must have only one child." {:illegal-negation expression})))

      (condp = (expr-type child)

        ;; If the child is a single condition, simply return the ast.
        :condition expression

        :test expression

        ;; Note that :exists does not support further nested boolean conditions.
        ;; It is just syntax sugar over an accumulator.
        :exists expression

        ;; Double negation, so just return the expression under the second negation.
        :not
        (to-dnf (second child))

        ;; DeMorgan's law converting conjunction to negated disjuctions.
        :and (to-dnf (cons :or (for [grandchild (rest child)] [:not grandchild])))

        ;; DeMorgan's law converting disjuction to negated conjuctions.
        :or  (to-dnf (cons :and (for [grandchild (rest child)] [:not grandchild])))))

    ;; For all others, recursively process the children.
    (let [children (map to-dnf (rest expression))
          ;; Get all conjunctions, which will not conain any disjunctions since they were processed above.
          conjunctions (filter #(#{:and :condition :not :exists} (expr-type %)) children)]

      ;; If there is only one child, the and or or operator can simply be eliminated.
      (if (= 1 (count children))
        (first children)

        (condp = (expr-type expression)

          :and
          (let [disjunctions (map rest (filter #(= :or (expr-type %)) children))
                ;; Merge all child conjunctions into a single conjunction.
                combine-conjunctions (fn [children]
                                       (cons :and
                                             (for [child children
                                                   nested-child (if (= :and (expr-type child))
                                                                  (rest child)
                                                                  [child])]
                                               nested-child)))]
            (if (empty? disjunctions)
              (combine-conjunctions children)
              (cons :or
                    (for [c (cartesian-join disjunctions conjunctions)]
                      (combine-conjunctions c)))))
          :or
          ;; Merge all child disjunctions into a single disjunction.
          (let [disjunctions (mapcat rest (filter #(#{:or} (expr-type %)) children))]
            (cons :or (concat disjunctions conjunctions))))))))

(defn- non-equality-unification?
  "Returns true if the given expression does a non-equality unification against a variable that
   is not in the previously-bound set, indicating it can't be solved by simple unification."
  [expression previously-bound]
  ;; True when some form within the expression, the expression included, is a seq that is not an
  ;; equality expression and holds such a variable at any depth. So one walk down, noting whether a
  ;; form on the way is such a seq, finds it, stopping at the first.
  (letfn [(non-equality-form? [form]
            (and (seq? form)
                 (not (expr/equality-expression? form))))
          (unbound-variable? [form]
            (and (expr/is-variable? form)
                 (not (previously-bound form))))
          (find-unification [form within-non-equality?]
            (if (coll? form)
              (let [within-non-equality? (or within-non-equality?
                                             (non-equality-form? form))]
                (some #(find-unification % within-non-equality?) form))
              (and within-non-equality?
                   (unbound-variable? form))))]
    (boolean (find-unification expression false))))

(defn condition-type
  "Returns the type of a single condition that has been transformed
   to disjunctive normal form. The types are: :negation, :accumulator, :test, :exists, and :join"
  [condition]
  (let [is-negation (= :not (first condition))
        is-exists (= :exists (first condition))
        accumulator (:accumulator condition)
        condition (cond
                    is-negation (second condition)
                    accumulator (:from condition)
                    :else condition)
        node-type (cond
                    is-negation :negation
                    is-exists :exists
                    accumulator :accumulator
                    (:type condition) :join
                    :else :test)]

    node-type))

(defn- extract-exists
  "Converts :exists operations into an accumulator to detect
   the presence of a fact and a test to check that count is
   greater than zero.

   It may be possible to replace this conversion with a specialized
   ExtractNode in the future, but this transformation is simple
   and meets the functional needs."
  [conditions]
  (for [condition conditions]
    (if (= :exists (condition-type condition))
      ;; This is an :exists condition, so expand it into an accumulator
      {:accumulator '(clara.rules.accumulators/exists)
       :from (second condition)}

      ;; This is not an :exists condition, so do not change it.
      condition)))

(defn- classify-variables
  "Classifies the variables found in the given contraints into 'bound' vs 'free'
   variables.  Bound variables are those that are found in a valid
   equality-based, top-level binding form.  All other variables encountered are
   considered free.  Returns a tuple of the form
   [bound-variables free-variables]
   where bound-variables and free-variables are the sets of bound and free
   variables found in the constraints respectively."
  [constraints]
  (reduce (fn [[bound-variables free-variables] constraint]
            ;; Only top-level constraint forms can introduce new variable bindings.
            ;; If the top-level constraint is an equality expression, add the
            ;; bound variables to the set of bound variables.
            (if (and (seq? constraint) (expr/equality-expression? constraint))
              [(->> (rest constraint)
                    (filterv expr/is-variable?)
                    ;; A variable that was marked unbound in a previous expression should
                    ;; not be considered bound.
                    (remove free-variables)
                    (into bound-variables))
               ;; Any other variables in a nested form are now considered "free".
               (->> (rest constraint)
                    ;; We already have checked this level symbols for bound variables.
                    (remove symbol?)
                    flatten-expression
                    (filter expr/is-variable?)
                    ;; Variables previously bound in an expression are not free.
                    (remove bound-variables)
                    (into free-variables))]

              ;; Binding forms are not supported nested within other forms, so
              ;; any variables that occur now are considered "free" variables.
              [bound-variables
               (->> (flatten-expression constraint)
                    (filterv expr/is-variable?)
                    ;; Variables previously bound in an expression are not free.
                    (remove bound-variables)
                    (into free-variables))]))
          [#{} #{}]
          constraints))

(sc/defn analyze-condition :- {;; Variables used in the condition that are bound
                               :bound #{sc/Symbol}

                               ;; Variables used in the condition that are unbound.
                               :unbound #{sc/Symbol}

                               ;; The condition that was analyzed
                               :condition schema/Condition

                               ;; The condition converted to disjunctive normal form.
                               :dnf schema/Condition

                               ;; Flag indicating it is an accumulator.
                               :is-accumulator sc/Bool}
  [condition :- schema/Condition]
  (let [dnf-condition (to-dnf condition)

        ;; Break the condition up into leafs
        leaf-conditions (case (first dnf-condition)

                          ;; A top level disjunction, so get all child conjunctions and
                          ;; flatten them.
                          :or
                          (for [nested-condition (rest dnf-condition)
                                leaf-condition (if (= :and (first nested-condition))
                                                 (rest nested-condition)
                                                 [nested-condition])]
                            leaf-condition)

                          ;; A top level and of nested conditions, so just use them
                          :and
                          (rest dnf-condition)

                          ;; The condition itself is a leaf, so keep it.
                          [dnf-condition])]

    (reduce
     (fn [{:keys [bound unbound condition is-accumulator]} leaf-condition]

       ;; The effective leaf for variable purposes may be contained in a negation or
       ;; an accumulator, so extract it.
       (let [effective-leaf (condp = (condition-type leaf-condition)
                              :accumulator (:from leaf-condition)
                              :negation (second leaf-condition)
                              leaf-condition)

             constraints (:constraints effective-leaf)

             [bound-variables unbound-variables] (if (#{:negation :test} (condition-type leaf-condition))
                                                   ;; Variables used in a negation should be considered
                                                   ;; unbound since they aren't usable in another condition,
                                                   ;; so label all variables as unbound.  Similarly, :test
                                                   ;; conditions can't bind new variables since they don't
                                                   ;; have any new facts as input.  See:
                                                   ;; https://github.com/cerner/clara-rules/issues/357
                                                   [#{}
                                                    (apply set/union (classify-variables constraints))]

                                                   ;; It is not a negation, so simply classify variables.
                                                   (classify-variables constraints))

             bound-with-result-bindings (cond-> bound-variables
                                          (:fact-binding effective-leaf) (conj (symbol (name (:fact-binding effective-leaf))))
                                          (:result-binding leaf-condition) (conj (symbol (name (:result-binding leaf-condition)))))

             ;; All variables bound in this condition.
             all-bound (set/union bound bound-with-result-bindings)

             ;; Unbound variables, minus those that have been bound elsewhere in this condition.
             all-unbound (set/difference (set/union unbound-variables unbound) all-bound)]

         {:bound all-bound
          :unbound all-unbound
          :condition condition
          :dnf dnf-condition
          :is-accumulator (or is-accumulator
                              (= :accumulator
                                 (condition-type leaf-condition)))}))

     {:bound #{}
      :unbound #{}
      :condition condition
      :dnf dnf-condition
      :is-accumulator false}
     leaf-conditions)))

(defn- analyze-and-sort-conditions
  "Topologically sorts `conditions` so that variables needed by later conditions are bound by
   earlier ones. Returns each condition paired with its `analyze-condition` result."
  [conditions]
  ;; Get the bound and unbound variables for all conditions and sort them.
  (let [classified-conditions (map analyze-condition conditions)]

    (loop [sorted-conditions []
           bound-variables #{}
           remaining-conditions classified-conditions]

      (if (empty? remaining-conditions)
        ;; No more conditions to sort, so return the analyzed conditions
        ;; in sorted order.
        sorted-conditions

        ;; Unsatisfied conditions remain, so find ones we can satisfy.
        (let [satisfied? (fn [classified-condition]
                           (set/subset? (:unbound classified-condition)
                                        bound-variables))

              ;; Find non-accumulator conditions that are satisfied. We defer
              ;; accumulators until later in the rete network because they
              ;; may fire a default value if all needed bindings earlier
              ;; in the network are satisfied.
              satisfied-non-accum? (fn [classified-condition]
                                     (and (not (:is-accumulator classified-condition))
                                          (set/subset? (:unbound classified-condition)
                                                       bound-variables)))

              has-satisfied-non-accum (some satisfied-non-accum? remaining-conditions)

              newly-satisfied (if has-satisfied-non-accum
                                (filter satisfied-non-accum? remaining-conditions)
                                (filter satisfied? remaining-conditions))

              still-unsatisfied (if has-satisfied-non-accum
                                  (remove satisfied-non-accum? remaining-conditions)
                                  (remove satisfied? remaining-conditions))

              updated-bindings (apply set/union bound-variables
                                      (map :bound newly-satisfied))]

          ;; If no existing variables can be satisfied then the production is invalid.
          (when (empty? newly-satisfied)

            ;; Get the subset of variables that cannot be satisfied.
            (let [unsatisfiable (set/difference
                                 (apply set/union (map :unbound still-unsatisfied))
                                 bound-variables)]
              (throw (ex-info (str "Using variable that is not previously bound. This can happen "
                                   "when an expression uses a previously unbound variable, "
                                   "or if a variable is referenced in a nested part of a parent "
                                   "expression, such as (or (= ?my-expression my-field) ...). " \newline
                                   "Note that variables used in negations are not bound for subsequent
                                    rules since the negation can never match." \newline
                                   "Production: " \newline
                                   (:production *compile-ctx*) \newline
                                   "Unbound variables: "
                                   unsatisfiable)
                              {:production (:production *compile-ctx*)
                               :variables unsatisfiable}))))

          (recur (into sorted-conditions newly-satisfied)
                 updated-bindings
                 still-unsatisfied))))))

(sc/defn sort-conditions :- [schema/Condition]
  "Performs a topologic sort of conditions to ensure variables needed by
   child conditions are bound."
  [conditions :- [schema/Condition]]
  (map :condition (analyze-and-sort-conditions conditions)))

(defn- non-equality-unifications
  "Returns a set of unifications that do not use equality-based checks."
  [constraints]
  (let [[bound-variables _unbound-variables] (classify-variables constraints)]
    (into (hs/set)
          (for [constraint constraints
                :when (non-equality-unification? constraint bound-variables)]
            constraint))))

(sc/defn condition-to-node :- schema/ConditionNode
  "Converts a condition to a node structure."
  [condition :- schema/Condition
   env :- (sc/maybe {sc/Keyword sc/Any})
   parent-bindings :- #{sc/Keyword}]
  (let [node-type (condition-type condition)
        accumulator (:accumulator condition)
        result-binding (:result-binding condition) ; Get the optional result binding used by accumulators.
        condition (cond
                    (= :negation node-type) (second condition)
                    accumulator (:from condition)
                    :else condition)

        ;; Convert a test within a negation to a negation of the test. This is necessary
        ;; because negation nodes expect an additional condition to match against.
        [node-type condition] (if (and (= node-type :negation)
                                       (= :test (condition-type condition)))

                                ;; Create a negated version of our test condition.
                                [:test {:constraints [(list 'not (cons 'and (:constraints condition)))]}]

                                ;; This was not a test within a negation, so keep the previous values.
                                [node-type condition])

        ;; Get the set of non-equality unifications that cannot be resolved locally to the rule.
        non-equality-unifications (if (or (= :accumulator node-type)
                                          (= :negation node-type)
                                          (= :join node-type))
                                    (non-equality-unifications (:constraints condition))
                                    (hs/set))

        ;; If there are any non-equality unitifications, create a join with filter expression to handle them.
        join-filter-expressions (if (seq non-equality-unifications)

                                  (assoc condition :constraints (filterv non-equality-unifications (:constraints condition)))

                                  nil)

        ;; Remove instances of non-equality constraints from accumulator
        ;; and negation nodes, since those are handled with specialized node implementations.
        condition (if (seq non-equality-unifications)
                    (assoc condition
                           :constraints (into [] (remove non-equality-unifications (:constraints condition)))
                           :original-constraints (:constraints condition))

                    condition)

        ;; Variables used in the constraints this node keeps.
        constraint-bindings (variables-as-keywords (:constraints condition))

        ;; Variables used in the condition.
        cond-bindings (if (:fact-binding condition)
                        (conj constraint-bindings (:fact-binding condition))
                        constraint-bindings)

        ;; Variables used in the constraints moved to the join filter. Its :args are fact
        ;; destructuring locals, not logic variables.
        join-filter-bindings (when join-filter-expressions
                               (variables-as-keywords (:constraints join-filter-expressions)))]

    (cond-> {:node-type node-type
             :condition condition
             :new-bindings (set/difference constraint-bindings parent-bindings)
             :used-bindings (set/union cond-bindings join-filter-bindings)}
      (seq env) (assoc :env env)

      ;; Add the join bindings to join, accumulator or negation nodes.
      (#{:join :negation :accumulator} node-type) (assoc :join-bindings (set/intersection cond-bindings parent-bindings))

      accumulator (assoc :accumulator accumulator)

      result-binding (assoc :result-binding result-binding)

      join-filter-expressions (assoc :join-filter-expressions join-filter-expressions)

      join-filter-bindings (assoc :join-filter-join-bindings (set/intersection join-filter-bindings parent-bindings)))))

(sc/defn ^:private add-beta-node! :- schema/BetaGraph
  "Adds `target-node` to `beta-graph` under `target-id`, with edges from each of `source-ids`, by
   mutating the graph's maps. Returns `beta-graph`.

   `target-id` must be larger than every id in `source-ids`, so that every child in the graph has a
   larger id than its parents; `beta-graph->engine-nodes` relies on that order. Ids from a
   `create-id-fn` as `to-beta-graph` describes it always are, since a node is only ever added under
   parents that already exist."
  [beta-graph :- schema/BetaGraph
   source-ids :- [sc/Int]
   target-id :- sc/Int
   target-node :- (sc/conditional
                   (comp #{:production :query} :node-type) schema/ProductionNode
                   :else schema/ConditionNode)]
  (when-not (every? #(< % target-id) source-ids)
    (throw (ex-info (str "Beta node id " target-id " is not larger than the ids of its parents. "
                         "The create-id-fn must return a larger id on each call.")
                    {:target-id target-id
                     :source-ids source-ids})))
  (hf/assoc! (:id-to-new-bindings beta-graph) target-id
             ;; A ProductionNode will not have the set of new bindings previously created,
             ;; so we assign them an empty set here.  A ConditionNode will always have a set of new bindings,
             ;; even if it is an empty one; this is enforced by the schema.  Having an empty set of new bindings
             ;; is a valid and meaningful state that just means that all join bindings in that node come from right-activations
             ;; earlier in the network.
             (or (:new-bindings target-node)
                 (hs/set)))
  (if (#{:production :query} (:node-type target-node))
    (hf/assoc! (:id-to-production-node beta-graph) target-id target-node)
    (hf/assoc! (:id-to-condition-node beta-graph) target-id target-node))

  ;; Add the production or condition to the network.
  ;; Associate the forward and backward edges.
  (doseq [source-id source-ids]
    (hm/compute! (:forward-edges beta-graph) source-id
                 (fn [_ forward-previous]
                   (if forward-previous
                     (conj forward-previous target-id)
                     (sorted-set target-id))))
    (hm/compute! (:backward-edges beta-graph) target-id
                 (fn [_ backward-previous]
                   (if backward-previous
                     (conj backward-previous source-id)
                     (sorted-set source-id)))))
  beta-graph)

(declare add-beta-production!)

(sc/defn ^:private get-complex-negation :- (sc/maybe
                                            {:new-expression schema/Condition
                                             :generated-rule schema/Production})
  [previous-expressions :- [schema/Condition]
   expression :- schema/Condition
   ancestor-bindings :- #{sc/Keyword}
   production :- schema/Production]
  (when (and (= :not (first expression))
             (sequential? (second expression))
             (#{:and :or :not} (first (second expression))))

    ;; Dealing with a compound negation, so extract it out.
    (let [negation-expr (second expression)
          condition-index (count previous-expressions)
          ;;; generated rule names are deterministic based on the production name and negation index
          ;;; or for productions without names, a generated name is used so it remains unique.
          gen-rule-name (if-let [production-name (:name production)]
                          (if (= :extracted-negation
                                 (get-in production [:props :clara-rules/internal-salience]))
                            (str production-name "_" condition-index)
                            (str production-name "__gen__COMPLEX_NEGATION_" condition-index))
                          (str (gensym "gen-rule__COMPLEX_NEGATION") "__" (gensym)))

          ;; Insert the bindings from ancestors that are used in the negation
          ;; in the NegationResult fact so that the [:not [NegationResult...]]
          ;; condition can assert that the facts matching the negation
          ;; have the necessary bindings. 
          ;; See https://github.com/cerner/clara-rules/issues/304 for more details
          ;; and a case that behaves incorrectly without this check.
          ancestor-bindings-in-negation-expr (set/intersection
                                              (variables-as-keywords negation-expr)
                                              ancestor-bindings)

          ancestor-bindings-insertion-form (into {}
                                                 (map (fn [binding]
                                                        [binding (-> binding
                                                                     name
                                                                     symbol)]))
                                                 ancestor-bindings-in-negation-expr)

          ancestor-binding->restriction-form (fn [b]
                                               (list '= (-> b name symbol)
                                                     (list b 'ancestor-bindings)))

          modified-expression `[:not {:type NegationResult
                                      :constraints [(~'= ~gen-rule-name ~'gen-rule-name)
                                                    ~@(map ancestor-binding->restriction-form
                                                           ancestor-bindings-in-negation-expr)]}]

          generated-rule (cond-> {:name gen-rule-name
                                  :lhs (concat previous-expressions [negation-expr])
                                  :rhs `(clara.rules/insert! (eng/->NegationResult ~gen-rule-name
                                                                                   ~ancestor-bindings-insertion-form))}

                           ;; Propagate properties like salience to the generated production.
                           (:props production) (assoc :props (:props production))

                           true (assoc-in [:props :clara-rules/internal-salience] :extracted-negation)

                               ;; Propagate the the environment (such as local bindings) if applicable.
                           (:env production) (assoc :env (:env production)))]
      {:new-expression modified-expression
       :generated-rule generated-rule})))

;; A beta graph with no nodes.
(defn ^:private empty-beta-graph
  []
  {:forward-edges (hf/mut-long-map)
   :backward-edges (hf/mut-long-map)
   :id-to-condition-node (hf/mut-long-map {0 ::root-condition})
   :id-to-production-node (hf/mut-long-map)
   :id-to-new-bindings (hf/mut-long-map)
   :sharing-key-to-condition-id (hf/mut-map)})

(defn- ->condition-sharing-key
  "Returns the key that decides which condition node a conjunction shares: the set of `parent-ids`
   and what `expr-strict-equiv-fn` returns for its `node` description.

   At most one condition node has each key. A node is created only when no node has its key, and is
   reused only by a conjunction with exactly its parents, so its parents, and so its key, never
   change. Equal descriptions under other parents are other nodes: a condition after an `:or` has a
   parent for each branch, and the same condition after one branch alone has only that parent, so
   the two cannot share. See https://github.com/oracle-samples/clara-rules/issues/433."
  [parent-ids node expr-strict-equiv-fn]
  [(set parent-ids) (expr-strict-equiv-fn node)])

(defn- get-or-add-beta-condition-id!
  "Returns the id of the condition node in `beta-graph` that has `parent-ids` and `node` as its node
   description, compared by `expr-strict-equiv-fn`; see `->condition-sharing-key`. When there is none,
   adds `node` under `parent-ids` with an id from `create-id-fn` and returns that id.

   A node that exists is left as it is, keeping the description of the first conjunct that added
   it, as the alpha merge keeps the first condition. A later description it shares with can differ
   only in what `expr-strict-equiv-fn` ignores, such as source position metadata. Nothing else needs
   adding: its parents are part of the key, so its edges are already in the graph."
  [{:keys [beta-graph parent-ids node expr-strict-equiv-fn create-id-fn]}]
  (hm/compute-if-absent! (:sharing-key-to-condition-id beta-graph)
                         (->condition-sharing-key parent-ids node expr-strict-equiv-fn)
                         (fn add-condition-node [_]
                           (let [node-id (create-id-fn)]
                             (add-beta-node! beta-graph parent-ids node-id node)
                             node-id))))

(defn- conjunction->nodes
  "Returns `:nodes`, the node description of each of `conjuncts` in order, and `:bindings`,
   `ancestor-bindings` with the bindings the conjuncts add."
  [conjuncts env ancestor-bindings]
  (reduce (fn [{:keys [nodes bindings]} {:keys [result-binding fact-binding] :as conjunct}]
            (let [node (condition-to-node conjunct env bindings)]
              {:nodes (conj nodes node)
               :bindings (cond-> (set/union bindings (:used-bindings node))
                           result-binding (conj result-binding)
                           fact-binding (conj fact-binding))}))
          {:nodes []
           :bindings ancestor-bindings}
          conjuncts))

(sc/defn ^:private add-beta-conjunction! :- {:new-ids [sc/Int]
                                             :bindings #{sc/Keyword}}
  "Adds one conjunction to `beta-graph` as a chain of condition nodes: the first of `conjuncts`
   under `parent-ids`, and each later one under the node of the one before. The conjuncts are the
   flat leaf conditions of one disjunct of a production's condition. Each conjunct reuses the one
   node that has its parents and its node description, compared by `expr-strict-equiv-fn`, or else
   adds it; see `->condition-sharing-key`.

   Returns `:new-ids`, the id of the chain's last node, and `:bindings`, `ancestor-bindings` with the
   bindings the conjuncts add."
  [conjuncts :- [schema/Condition]
   parent-ids :- [sc/Int]
   env :- (sc/maybe {sc/Keyword sc/Any})
   ancestor-bindings :- #{sc/Keyword}
   beta-graph :- schema/BetaGraph
   create-id-fn
   expr-strict-equiv-fn]
  (let [{:keys [nodes bindings]} (conjunction->nodes conjuncts env ancestor-bindings)]
    {:new-ids (reduce (fn [parent-ids node]
                        [(get-or-add-beta-condition-id! {:beta-graph beta-graph
                                                         :parent-ids parent-ids
                                                         :node node
                                                         :expr-strict-equiv-fn expr-strict-equiv-fn
                                                         :create-id-fn create-id-fn})])
                      parent-ids
                      nodes)
     :bindings bindings}))

(defn- dnf->conjunctions
  "Returns the conjunctions of a DNF expression, each a sequence of leaf conditions."
  [dnf-expression]
  (for [expression (if (= :or (first dnf-expression)) ; Ignore top-level or in DNF.
                     (rest dnf-expression)
                     [dnf-expression])]
    (if (= :and (first expression)) ; Ignore nested ands in DNF.
      (rest expression)
      [expression])))

(defn- condition->conjunctions
  [condition]
  (dnf->conjunctions (to-dnf condition)))

(defn- fold-production-conditions
  "Folds `seed-build-state` over the conjunctions of `production`'s sorted conditions, with each
   complex negation replaced by its NegationResult trigger.

   * `process-generated-rule-fn!` - optional; called with each complex negation's generated rule,
     before that condition's conjunctions.
   * `process-conjunctions-fn` - called as `(f build-state conjuncts ancestor-bindings parent-ids)`
     for each conjunction of a condition; returns the next `build-state`. `ancestor-bindings` and
     `parent-ids` are the `:bindings` and `:new-ids` from before the condition.

   `:new-ids` is reset to `[]` before each condition's conjunctions."
  [{:keys [production
           seed-build-state
           process-generated-rule-fn!
           process-conjunctions-fn]}]
  ;; Flatten conditions, removing an extraneous ands so we can process them independently.
  (let [flattened-conditions (for [condition (:lhs production)
                                   child-condition (if (#{'and :and} (first condition))
                                                     (rest condition)
                                                     [condition])]
                               child-condition)

        sorted-conditions (analyze-and-sort-conditions flattened-conditions)]
    (loop [previous-conditions []
           [{:keys [condition dnf]} & remaining-conditions] sorted-conditions
           build-state seed-build-state]
      (if condition
        (let [ancestor-bindings (:bindings build-state)
              parent-ids (:new-ids build-state)

              {:keys [new-expression generated-rule]}
              (get-complex-negation previous-conditions
                                    condition
                                    ancestor-bindings
                                    production)

              ;; The analyzed :dnf is of the original condition, not a complex negation's replacement.
              conjunctions (if new-expression
                             (condition->conjunctions new-expression)
                             (dnf->conjunctions dnf))]

          (when (and generated-rule process-generated-rule-fn!)
            (process-generated-rule-fn! generated-rule))

          (recur (conj previous-conditions condition)
                 remaining-conditions
                 (reduce (fn [build-state conjuncts]
                           (process-conjunctions-fn build-state
                                                    (extract-exists conjuncts)
                                                    ancestor-bindings
                                                    parent-ids))
                         (assoc build-state :new-ids [])
                         conjunctions)))

        build-state))))

(sc/defn build-rule-node :- schema/ProductionNode
  [production :- schema/Production]
  (when (:rhs production)
    (let [env (:env production)
          add-conjunction-bindings (fn add-conjunction-bindings
                                     [build-state conjuncts ancestor-bindings _parent-ids]
                                     (let [{:keys [bindings]} (conjunction->nodes conjuncts env ancestor-bindings)]
                                       (update build-state :bindings set/union bindings)))
          {:keys [bindings]}
          (fold-production-conditions {:production production
                                       :seed-build-state {:bindings #{}}
                                       :process-conjunctions-fn add-conjunction-bindings})]
      {:node-type :production
       :production production
       :bindings bindings})))

(sc/defn ^:private add-beta-production! :- schema/BetaGraph
  "Adds `production` to `beta-graph`: its conditions, sharing nodes as `add-beta-conjunction!`
   does, a generated rule for each complex negation, and its production or query node. Returns
   `beta-graph`."
  [production :- schema/Production
   beta-graph :- schema/BetaGraph
   create-id-fn
   expr-strict-equiv-fn]

  (let [env (:env production)
        add-generated-rule! (fn add-generated-rule!
                              [generated-rule]
                              (add-beta-production! generated-rule
                                                    beta-graph
                                                    create-id-fn
                                                    expr-strict-equiv-fn))
        add-conjunction-nodes! (fn add-conjunction-nodes!
                                 [build-state conjuncts ancestor-bindings parent-ids]
                                 (let [{:keys [new-ids bindings]}
                                       (add-beta-conjunction! conjuncts
                                                              parent-ids
                                                              env
                                                              ancestor-bindings
                                                              beta-graph
                                                              create-id-fn
                                                              expr-strict-equiv-fn)]
                                   (-> build-state
                                       (update :new-ids into new-ids)
                                       (update :bindings set/union bindings))))
        {:keys [new-ids bindings]}
        (fold-production-conditions {:production production
                                     ;; 0 is the id of the root node.
                                     :seed-build-state {:new-ids [0]
                                                        :bindings #{}}
                                     :process-generated-rule-fn! add-generated-rule!
                                     :process-conjunctions-fn add-conjunction-nodes!})]

    ;; No more conditions to add, so connect the production.
    (if (:rhs production)
      ;; if its a production node simply add it
      (add-beta-node! beta-graph
                      new-ids
                      (create-id-fn)
                      {:node-type :production
                       :production production
                       :bindings bindings})
      ;; else its a query node and we need to validate that the query has at least the bindings
      ;; specified in the parameters
      (if (every? bindings (:params production))
        (add-beta-node! beta-graph
                        new-ids
                        (create-id-fn)
                        {:node-type :query
                         :query production})
        (throw (ex-info "Query does not contain bindings specified in parameters."
                        {:expected-bindings (:params production)
                         :available-bindings bindings
                         :query (:name production)}))))))

(sc/defn to-beta-graph :- schema/BetaGraph
  "Produces a description of the beta network.

   `create-id-fn` is a fn of no arguments that returns a new node id on each call, positive and
   larger than every id it returned before, such as an incrementing counter from 0. A node is only
   ever added under parents that already exist, so every child gets a larger id than its parents.
   Building the network's nodes relies on that order, and adding a node whose id is not larger than
   its parents' throws. The root that the first condition of each production hangs from has id 0.

   Options:
   * `:expr-strict-equiv-fn` - as documented at `clara.rules/mk-session`. A condition reuses an
     existing node of the same parents when the values it returns for their descriptions are equal."
  ([productions :- #{schema/Production}
    create-id-fn :- IFn]
   (to-beta-graph productions create-id-fn {}))
  ([productions :- #{schema/Production}
    create-id-fn :- IFn
    opts :- {sc/Keyword sc/Any}]
   (let [expr-strict-equiv-fn (expr/get-expr-strict-equiv-fn opts)
         beta-graph (empty-beta-graph)]
     (doseq [production productions]
       (binding [*compile-ctx* {:production production}]
         (add-beta-production! production beta-graph create-id-fn expr-strict-equiv-fn)))
     ;; The sharing keys only decide reuse while productions are added.
     (dissoc beta-graph :sharing-key-to-condition-id))))

(sc/defn ^:private root-node? :- sc/Bool
  "A helper function to determine if the node-id provided is a root node. A given node would be considered a root-node,
   if its only backward edge was that of the artificial root node, node 0."
  [backward-edges :- schema/MutableLongHashMap
   node-id :- sc/Int]
  (= #{0} (get backward-edges node-id)))

(defn ->compile-expr-opts
  "Returns the `compile-expr-opts` that the node expression generators take, see
   `expr/compile-condition`, from `options`, the options of `mk-session`, with their defaults:

   * `:unroll-fact-destructuring` - default true."
  [options]
  {:unroll-fact-destructuring (get options :unroll-fact-destructuring true)})

(defn- add-extracted-expr!
  [{:keys [node-expr-lookup id expr-node-type s-expr compilation-ctx]}]
  ;; clj-kondo 2026.08.04 infers a numeric key from ham-fisted's assoc!, so ignore it.
  #_{:clj-kondo/ignore [:type-mismatch]}
  (hf/assoc! node-expr-lookup
             [id expr-node-type]
             [s-expr (assoc compilation-ctx expr-node-type s-expr)])
  node-expr-lookup)

(defn- add-join-filter-expr!
  [{{:keys [join-filter-expressions join-filter-join-bindings new-bindings env]} :beta-node
    :keys [node-expr-lookup id condition node-type msg compile-expr-opts]}]
  (add-extracted-expr! {:node-expr-lookup node-expr-lookup
                        :id id
                        :expr-node-type :join-filter-expr
                        :s-expr (expr/compile-join-filter
                                 {:type (:type join-filter-expressions)
                                  :node-id id
                                  :node-type node-type
                                  :destructured-fact (first (:args join-filter-expressions))
                                  :constraints (:constraints join-filter-expressions)
                                  :ancestor-bindings join-filter-join-bindings
                                  :element-bindings new-bindings
                                  :env env}
                                 compile-expr-opts)
                        :compilation-ctx {:compile-ctx {:condition condition
                                                        :join-filter-expressions join-filter-expressions
                                                        :env env
                                                        :msg msg}}}))

(defn- extract-exprs-from-alpha-node!
  [{:keys [node-expr-lookup alpha-node compile-expr-opts]}]
  (let [{:keys [id condition env]} alpha-node
        {:keys [type constraints fact-binding args]} condition
        cmeta (meta condition)]
    (add-extracted-expr! {:node-expr-lookup node-expr-lookup
                          :id id
                          :expr-node-type :alpha-expr
                          :s-expr (with-meta (expr/compile-condition
                                              {:type type
                                               :node-id id
                                               :destructured-fact (first args)
                                               :constraints constraints
                                               :result-binding fact-binding
                                               :env env}
                                              compile-expr-opts)
                                    ;; Remove all metadata but file and line number
                                    ;; to protect from evaluating unsafe metadata
                                    ;; See PR 243 for more detailed discussion
                                    (select-keys cmeta [:line :file]))
                          :compilation-ctx {:file (or (:file cmeta) *file*)
                                            :compile-ctx {:condition condition
                                                          :env env
                                                          :msg "compiling alpha node"}}})))

(defn- extract-exprs-from-production-node!
  [{:keys [node-expr-lookup id production-node compile-expr-opts]}]
  (let [{:keys [production bindings]} production-node
        {:keys [rhs env] p-ns-name :ns-name} production]
    (add-extracted-expr! {:node-expr-lookup node-expr-lookup
                          :id id
                          :expr-node-type :action-expr
                          :s-expr (with-meta (expr/compile-action
                                              {:action-name (mk-node-fn-name "ProductionNode" id "AE")
                                               :binding-keys bindings
                                               :rhs rhs
                                               :env env}
                                              compile-expr-opts)
                                    (meta rhs))
                          ;; ProductionNode expressions can be arbitrary code, therefore we need the
                          ;; ns where the production was defined so that we can compile the expression
                          ;; later.
                          :compilation-ctx {:ns p-ns-name
                                            :file (-> rhs meta :file)
                                            :compile-ctx {:production production
                                                          :msg "compiling production node"}}})))

(defn- extract-exprs-from-beta-node!
  [{:keys [node-expr-lookup id beta-node is-root compile-expr-opts]}]
  (let [{:keys [condition node-type join-filter-expressions accumulator env]} beta-node
        condition (if (symbol? condition)
                    (clojure.lang.RT/classForName ^String (name condition))
                    condition)]
    (case (or node-type
              ;; If there is no :node-type then the node is the ::root-condition
              ;; however, creating a case for nil could potentially cause weird effects if something about the
              ;; compilation of the beta graph changes. Therefore making an explicit case for ::root-condition
              ;; and if there was anything that wasn't ::root-condition this case statement will fail rather than
              ;; failing somewhere else.
              beta-node)
      ::root-condition node-expr-lookup

      :join (if (or is-root
                    (not join-filter-expressions))
              ;; This is either a RootJoin or HashJoin node, in either case they do not have an expression
              ;; to capture.
              node-expr-lookup
              (add-join-filter-expr! {:node-expr-lookup node-expr-lookup
                                      :id id
                                      :beta-node beta-node
                                      :condition condition
                                      :node-type "ExpressionJoinNode"
                                      :msg "compiling expression join node"
                                      :compile-expr-opts compile-expr-opts}))
      :negation (if join-filter-expressions
                  (add-join-filter-expr! {:node-expr-lookup node-expr-lookup
                                          :id id
                                          :beta-node beta-node
                                          :condition condition
                                          :node-type "NegationWithJoinFilterNode"
                                          :msg "compiling negation with join filter node"
                                          :compile-expr-opts compile-expr-opts})
                  node-expr-lookup)
      :test (add-extracted-expr! {:node-expr-lookup node-expr-lookup
                                  :id id
                                  :expr-node-type :test-expr
                                  :s-expr (expr/compile-test {:node-id id
                                                              :constraints (:constraints condition)
                                                              :env env}
                                                             compile-expr-opts)
                                  :compilation-ctx {:compile-ctx {:condition condition
                                                                  :env env
                                                                  :msg "compiling test node"}}})
      :accumulator (let [join-filter? (some? join-filter-expressions)]
                     (add-extracted-expr! {:node-expr-lookup node-expr-lookup
                                           :id id
                                           :expr-node-type :accum-expr
                                           :s-expr (expr/compile-accum
                                                    {:node-id id
                                                     :node-type (if join-filter?
                                                                  "AccumulateWithJoinFilterNode"
                                                                  "AccumulateNode")
                                                     :accum accumulator
                                                     :env env}
                                                    compile-expr-opts)
                                           :compilation-ctx {:compile-ctx {:condition condition
                                                                           :accumulator accumulator
                                                                           :env env
                                                                           :msg "compiling accumulator"}}})
                     (when join-filter?
                       (add-join-filter-expr! {:node-expr-lookup node-expr-lookup
                                               :id id
                                               :beta-node beta-node
                                               :condition condition
                                               :node-type "AccumulateWithJoinFilterNode"
                                               :msg "compiling accumulate with join filter node"
                                               :compile-expr-opts compile-expr-opts}))
                     node-expr-lookup)
      :query node-expr-lookup

      ;; This error should only be thrown if there are changes to the compilation of the beta-graph
      ;; such as an addition of a node type.
      (throw (ex-info "Invalid node type encountered while compiling rulebase."
                      {:node beta-node})))))

(sc/defn extract-exprs :- schema/NodeExprLookup
  "Walks the alpha and beta graphs and extracts the expressions the final network is built from.
   Returns a map of `[node-id expr-node-type]` to `[s-expr compilation-ctx]`, so each compiled fn can
   be found by its key.

   The compilation-ctx holds what evaluation may use: the compile context, and the file and ns when
   known. It is kept beside the expression, not on it, because it holds forms that would fail to
   eval.

   `compile-expr-opts`, from `->compile-expr-opts`, decides how the expressions are generated,
   see `expr/compile-condition`."
  ([beta-graph :- schema/BetaGraph
    alpha-graph :- [schema/AlphaNode]]
   (extract-exprs beta-graph alpha-graph (->compile-expr-opts {})))
  ([{:keys [backward-edges id-to-production-node id-to-condition-node]} :- schema/BetaGraph
    alpha-graph :- [schema/AlphaNode]
    compile-expr-opts :- {sc/Keyword sc/Any}]
   (let [node-expr-lookup (hf/mut-map)]

     (doseq [alpha-node alpha-graph]
       (extract-exprs-from-alpha-node! {:node-expr-lookup node-expr-lookup
                                        :alpha-node alpha-node
                                        :compile-expr-opts compile-expr-opts}))

     (doseq [[id production-node] id-to-production-node]
       (extract-exprs-from-production-node! {:node-expr-lookup node-expr-lookup
                                             :id id
                                             :production-node production-node
                                             :compile-expr-opts compile-expr-opts}))

     (doseq [[id beta-node] id-to-condition-node]
       (extract-exprs-from-beta-node! {:node-expr-lookup node-expr-lookup
                                       :id id
                                       :beta-node beta-node
                                       :is-root (root-node? backward-edges id)
                                       :compile-expr-opts compile-expr-opts}))

     (persistent! node-expr-lookup))))

(def forms-per-eval-default
  "The default max number of forms that will be evaluated together as a single batch.
   5000 is chosen here due to the way that clojure will evaluate the vector of forms extracted from the nodes.
   The limiting factor here is the max java method size (64KiB), clojure will compile each form in the vector down into
   its own class file and generate another class file that will reference each of the other functions and wrap them in
   a vector inside a static method. For example,

   (eval [(fn one [_] ...) (fn two [_] ...)])
   would generate 3 classes.

   some_namespace$eval1234
   some_namespace$eval1234$one_1234
   some_namespace$eval1234$two_1235

   some_namespace$eval1234$one_1234 and some_namespace$eval1234$two_1235 contian the implementation of the functions,
   where some_namespace$eval1234 will contain two methods, invoke and invokeStatic.
   The invokeStatic method breaks down into something similar to a single create array call followed by 2 array set calls
   with new invocations on the 2 classes the method then returns a new vector created from the array.

   5000 is lower than the absolute max to allow for modifications to how clojure compiles without needing to modify this.
   The current limit should be 5471, this is derived from the following opcode investigation:

   Array creation:                                                    5B
   Creating and populating the first 6 elements of the array:        60B
   Creating and populating the next 122 elements of the array:    1,342B
   Creating and populating the next 5343 elements of the array:  64,116B
   Creating the vector and the return statement:                      4B

   This sums to 65,527B just shy of the 65,536B method size limit."
  5000)

(defn- try-eval-in-compilation-ctx
  "Evals `expr` alone with `try-eval`, with `*compile-ctx*` and `*file*` bound from its
   `compilation-ctx`, so a failure is reported with the context of its rule."
  [expr compilation-ctx]
  (with-bindings
    {#'*compile-ctx* (:compile-ctx compilation-ctx)
     #'*file* (:file compilation-ctx *file*)}
    (try-eval expr)))

(defn- wrap-node-fns
  "Returns `node-fn-lookup`, a map of `[node-id expr-kind]` to `[node-fn compilation-ctx]`, with each
   `node-fn` replaced by `(node-fn-wrapper {:node-id :expr-kind :compilation-ctx} node-fn)`, the fn
   the node uses instead. `node-fn-wrapper` is the `:node-fn-wrapper` option of `mk-session`."
  [node-fn-wrapper node-fn-lookup]
  (into (hf/hash-map)
        (map (fn wrap-node-fn [[[node-id expr-kind :as node-expr-key] [node-fn compilation-ctx]]]
               [node-expr-key
                [(node-fn-wrapper {:node-id node-id
                                   :expr-kind expr-kind
                                   :compilation-ctx compilation-ctx}
                                  node-fn)
                 compilation-ctx]]))
        node-fn-lookup))

(sc/defn compile-exprs :- schema/NodeFnLookup
  "Takes a map in the form produced by extract-exprs and evaluates the values(expressions) of the map in a batched manner.
   This allows the eval calls to be more effecient, rather than evaluating each expression on its own.
   See #381 for more details.

   An expression found in the expression cache (the `:compiler-cache` option) under its key is not eval'd again.
   The key comes from the `:expr-sharing-key-fn` option when it is given, else from the `:hash-expr-fn` option as in
   earlier versions, see `eva/compile-exprs`. Expressions with equal keys share one compiled fn, whichever batches
   they are in, also when `:compiler-cache` is false. With `:expr-sharing-key-fn`, an expression whose key is nil or
   false is neither looked up nor cached, and is eval'd on its own.

   The RHS expression of a production with an `:ns-name` is eval'd in that namespace, every other expression in a
   namespace that refers only `clojure.core`.

   With the `:node-fn-wrapper` option, each compiled fn is replaced by the fn that the wrapper returns for it, see
   `wrap-node-fns`. The expression cache holds the fns before they are wrapped."
  [key->expr :- schema/NodeExprLookup
   options :- {sc/Keyword sc/Any}]
  (let [{:keys [node-fn-wrapper]} options
        read-only? (:read-only? options false)]
    (cond->> (eva/compile-exprs key->expr
                                (into (select-keys options [:expr-sharing-key-fn :hash-expr-fn])
                                      {:read-only? read-only?
                                       :read-only-expr read-only-expr
                                       :try-eval-fn try-eval-in-compilation-ctx
                                       :expr-cache (resolve-cache (:compiler-cache options) default-compiler-cache)
                                       :forms-per-eval (or (:forms-per-eval options)
                                                           forms-per-eval-default)}))
      (and node-fn-wrapper (not read-only?))
      (wrap-node-fns node-fn-wrapper))))

(defn safe-get
  "A helper function for retrieving a given key from the provided map. If the key doesn't exist within the map this
   function will throw an exception."
  [m k]
  (let [not-found ::not-found
        v (get m k not-found)]
    (if (identical? v not-found)
      (throw (ex-info "Key not found with safe-get" {:map m :key k}))
      v)))

(sc/defn ^:private beta-node->engine-node
  "Returns the `clara.rules.engine` node for the `beta-node` description with `id`, its engine
   `children`, and the compiled expressions it needs from `expr-fn-lookup`. `is-root` is true when
   its only parent is the root, which selects a root join node."
  [beta-node :- (sc/conditional
                 (comp #{:production :query} :node-type) schema/ProductionNode
                 :else schema/ConditionNode)
   id :- sc/Int
   is-root :- sc/Bool
   children :- [sc/Any]
   expr-fn-lookup :- schema/NodeFnLookup]
  (let [{:keys [condition production query join-bindings env]} beta-node

        condition (if (symbol? condition)
                    (clojure.lang.RT/classForName ^String (name condition))
                    condition)

        compiled-expr-fn (fn [id field] (first (safe-get expr-fn-lookup [id field])))]

    (case (:node-type beta-node)

      :join
      ;; Use an specialized root node for efficiency in this case.
      (if is-root
        (eng/->RootJoinNode
         id
         condition
         children
         join-bindings)

        ;; If the join operation includes arbitrary expressions
        ;; that can't expressed as a hash join, we must use the expressions
        (if (:join-filter-expressions beta-node)
          (eng/->ExpressionJoinNode
           id
           condition
           (compiled-expr-fn id :join-filter-expr)
           children
           join-bindings)
          (eng/->HashJoinNode
           id
           condition
           children
           join-bindings)))

      :negation
      ;; Check to see if the negation includes an
      ;; expression that must be joined to the incoming token
      ;; and use the appropriate node type.
      (if (:join-filter-expressions beta-node)
        (eng/->NegationWithJoinFilterNode
         id
         condition
         (compiled-expr-fn id :join-filter-expr)
         children
         join-bindings)
        (eng/->NegationNode
         id
         condition
         children
         join-bindings))

      :test
      (eng/->TestNode
       id
       env
       (:constraints condition)
       (compiled-expr-fn id :test-expr)
       children)

      :accumulator
      ;; We create an accumulator that accepts the environment for the beta node
      ;; into its context, hence the function with the given environment.
      (let [compiled-node (compiled-expr-fn id :accum-expr)
            compiled-accum (compiled-node (:env beta-node))]

        ;; Ensure the compiled accumulator has the expected structure
        (when (not (instance? Accumulator compiled-accum))
          (throw (IllegalArgumentException. (str (:accumulator beta-node) " is not a valid accumulator."))))

        ;; If a non-equality unification is in place, compile the predicate and use
        ;; the specialized accumulate node.

        (if (:join-filter-expressions beta-node)
          (eng/->AccumulateWithJoinFilterNode
           id
           ;; Create an accumulator structure for use when examining the node or the tokens
           ;; it produces.
           {:accumulator (:accumulator beta-node)
            :env env
            ;; Include the original filter expressions in the constraints for inspection tooling.
            :from (update-in condition [:constraints]
                             into (-> beta-node :join-filter-expressions :constraints))}
           compiled-accum
           (compiled-expr-fn id :join-filter-expr)
           (:result-binding beta-node)
           children
           join-bindings
           (:new-bindings beta-node))

          ;; All unification is based on equality, so just use the simple accumulate node.
          (eng/->AccumulateNode
           id
           ;; Create an accumulator structure for use when examining the node or the tokens
           ;; it produces.
           {:accumulator (:accumulator beta-node)
            :from condition}
           compiled-accum
           (:result-binding beta-node)
           children
           join-bindings
           (:new-bindings beta-node))))

      :production
      (eng/->ProductionNode
       id
       production
       (compiled-expr-fn id :action-expr))

      :query
      (eng/->QueryNode
       id
       query
       (:params query)))))

(sc/defn ^:private beta-graph->engine-nodes :- schema/MutableLongHashMap
  "Returns a map of id to the `clara.rules.engine` node for each node of the beta graph, built by
   `beta-node->engine-node` with the compiled expressions of `expr-fn-lookup`."
  [{:keys [id-to-production-node id-to-condition-node forward-edges backward-edges]} :- schema/BetaGraph
   expr-fn-lookup :- schema/NodeFnLookup]
  (let [;; A node is built with its built children, so each node must come after all of its children.
        ;; Every child has a larger id than its parents, which `add-beta-node!` checks, so ids in
        ;; descending order are in that order.
        ids-to-compile (->> (keys id-to-condition-node)
                            (concat (keys id-to-production-node))
                            (sort >))
        id-to-compiled-nodes (hf/mut-long-map)]

    (doseq [id-to-compile ids-to-compile]
      ;; Get the condition or production node to compile
      (let [node-to-compile (get id-to-condition-node
                                 id-to-compile
                                 (get id-to-production-node id-to-compile))

            ;; Get the compiled children. Their order is the order a node passes tokens to them, so it
            ;; must stay the order the compiler has always used, for backwards compatibility. Each
            ;; node's child ids are a sorted set, but `select-keys` returns a new Clojure map in place of
            ;; that order: an array map, which keeps the ids in ascending order, for up to 8 children,
            ;; and a hash map, ordered by the hashes of the ids, beyond that. Both orders are the same
            ;; on every build of the same rules.
            children (->> (get forward-edges id-to-compile)
                          (select-keys id-to-compiled-nodes)
                          (vals))]

        ;; Sanity check for our logic...
        (assert (= (count children)
                   (count (get forward-edges id-to-compile)))
                "Each child should be compiled.")

        (when (not= ::root-condition node-to-compile)
          (hf/assoc! id-to-compiled-nodes
                     id-to-compile
                     (beta-node->engine-node node-to-compile
                                             id-to-compile
                                             (root-node? backward-edges id-to-compile)
                                             children
                                             expr-fn-lookup)))))
    id-to-compiled-nodes))

(sc/defn to-alpha-graph :- [schema/AlphaNode]
  "Returns the alpha nodes for the condition nodes of `beta-graph`: one for each distinct fact
   condition and env, with an id from `create-id-fn`, and the ids of the beta nodes it activates as
   `:beta-children`. Test conditions get no alpha node. Beta nodes share one alpha node when the
   `:expr-strict-equiv-fn` of `opts` returns equal values for their `[condition env]` pairs; see the
   option of `clara.rules/mk-session`.

   `create-id-fn` is a fn of no arguments that returns a new node id on each call. Alpha and beta
   nodes share one id space in the network, so its ids must differ from every id in `beta-graph`;
   continuing the `create-id-fn` given to `to-beta-graph` does that."
  ([beta-graph :- schema/BetaGraph
    create-id-fn :- IFn]
   (to-alpha-graph beta-graph create-id-fn {}))
  ([beta-graph :- schema/BetaGraph
    create-id-fn :- IFn
    opts :- {sc/Keyword sc/Any}]
   (let [expr-strict-equiv-fn (expr/get-expr-strict-equiv-fn opts)
         condition-to-node-map (hf/mut-map)]

     ;; Group the beta node ids by condition and env, keyed by what expr-strict-equiv-fn returns for
     ;; them. Each entry keeps the first condition and env, since the key may be any value. Test
     ;; conditions have no fact type and no alpha node.
     (doseq [[node-id {:keys [condition env]}] (:id-to-condition-node beta-graph)
             :when (:type condition)]
       (hm/compute! condition-to-node-map
                    (expr-strict-equiv-fn [condition env])
                    (fn add-beta-node-id
                      [_ entry]
                      (if entry
                        (update entry :node-ids conj node-id)
                        {:condition condition
                         :env env
                         :node-ids [node-id]}))))

     ;; Order the alpha nodes by the sorted ids of their beta nodes, so the order of the alpha nodes
     ;; for any type is consistent. Each sort key is computed once, ahead of the sort, as a vector
     ;; so that keys compare.
     (->> (vals condition-to-node-map)
          (map (fn ->sortable-entry
                 [entry]
                 [(-> entry :node-ids sort vec) entry]))
          (sort-by first)
          (into []
                (comp (map second)
                      (map (fn ->alpha-node
                             [{:keys [condition env node-ids]}]
                             ;; The node ids are distinct already, each from one key of
                             ;; `:id-to-condition-node`.
                             (cond-> {:id (create-id-fn)
                                      :condition condition
                                      :beta-children node-ids}
                               (seq env) (assoc :env env))))))))))

(sc/defn compile-alpha-nodes :- [{:id sc/Int
                                  :type sc/Any
                                  :alpha-fn schema/Function
                                  (sc/optional-key :env) {sc/Keyword sc/Any}
                                  :children [sc/Num]}]
  [alpha-nodes :- [schema/AlphaNode]
   expr-fn-lookup :- schema/NodeFnLookup]
  (vec
   (for [{:keys [id condition beta-children env] :as _node} alpha-nodes]
     (cond-> {:id id
              :type (effective-type (:type condition))
              :alpha-fn (first (safe-get expr-fn-lookup [id :alpha-expr]))
              :children beta-children}
       env (assoc :env env)))))

;; Wrap the fact-type so that Clojure equality and hashcode semantics are used
;; even though this is placed in a Java map.
(deftype AlphaRootsWrapper [^JavaEqualityWrapper fact-type wrapped]
  Object
  (equals [_this other]
    (let [other ^AlphaRootsWrapper other]
      (.equals fact-type (.fact_type other))))

  ;; Since know we will need to find the hashcode of this object in all cases just eagerly calculate it upfront
  ;; and avoid extra calls to hash later.
  (hashCode [_this] (.hash_code fact-type)))

(defn alpha-roots-wrap
  [fact-type roots]
  (AlphaRootsWrapper. (jeq-wrap fact-type) roots))

(defn create-get-alphas-fn
  "Returns a function that given a sequence of facts,
  returns a list of tuples with each containing alpha nodes and the facts they accept."
  [fact-type-fn ancestors-fn alpha-roots]
  (let [;; If a customized fact-type-fn is provided,
        ;; we must use a specialized grouping function
        ;; that handles internal control types that may not
        ;; follow the provided type function.
        wrapped-fact-type-fn (if (= fact-type-fn type)
                               type
                               (fn [fact]
                                 (if (instance? ISystemFact fact)
                                   ;; Internal system types always use Clojure's type mechanism.
                                   (type fact)
                                   ;; All other types defer to the provided function.
                                   (fact-type-fn fact))))

        ;; Wrap the ancestors-fn so that we don't send internal facts such as NegationResult
        ;; to user-provided productions.  Note that this work is memoized inside fact-type->roots.
        wrapped-ancestors-fn (fn [fact-type]
                               (if (isa? fact-type ISystemFact)
                                 ;; Exclude system types from having ancestors for now
                                 ;; since none of our use-cases require them.  If this changes
                                 ;; we may need to define a custom hierarchy for them.
                                 (hs/set)
                                 (ancestors-fn fact-type)))

        fact-type->roots (memoize
                          (fn [fact-type]
                            ;; There is no inherent ordering here but we put the AlphaRootsWrapper instances
                            ;; in a vector rather than a set to avoid nondeterministic ordering (and thus nondeterministic
                            ;; performance).
                            (into []
                                  ;; If a given type in the ancestors has no matching alpha roots,
                                  ;; don't return it as an ancestor.  Fact-type->roots is memoized on the fact type,
                                  ;; but work is performed per group returned on each call the to get-alphas-fn.  Therefore
                                  ;; removing groups with no alpha nodes here will improve performance on subsequent calls
                                  ;; to the get-alphas-fn with the same fact type.
                                  (keep #(when-let [roots (not-empty (get alpha-roots %))]
                                           (alpha-roots-wrap % roots)))
                                  ;; If a user-provided ancestors-fn returns a sorted collection, for example for
                                  ;; ensuring determinism, we respect that ordering here by conj'ing on to the existing
                                  ;; collection.
                                  (conj (wrapped-ancestors-fn fact-type) fact-type))))

        update-roots->facts! (fn [^java.util.Map roots->facts roots-group fact]
                               (hm/compute! roots->facts roots-group
                                            (fn update-roots
                                              [_ facts]
                                              (let [^java.util.List fact-list (or facts (hf/mut-list))]
                                                (.add fact-list fact)
                                                fact-list))))]

    ^{:fact-type-fn wrapped-fact-type-fn
      :ancestors-fn wrapped-ancestors-fn}
    (fn do-get-alphas
      [facts]
      (let [roots->facts (java.util.LinkedHashMap.)]
        (doseq [fact facts
                ;;; For each fact, find the matching alpha roots based on its type and ancestors.
                roots-group (fact-type->roots (wrapped-fact-type-fn fact))]
          ;;; Update the map of roots to facts
          (update-roots->facts! roots->facts roots-group fact))

        (let [matched-alphas (hf/mut-list)
              entries (.entrySet roots->facts)
              entries-it (.iterator entries)]
          ;; We iterate over the LinkedHashMap manually to avoid potential issues described at http://dev.clojure.org/jira/browse/CLJ-1738
          ;; where a Java iterator can return the same entry object repeatedly and mutate it after each next() call.  We use mutable lists
          ;; for performance but wrap them in unmodifiableList to make it clear that the caller is not expected to mutate these lists.
          ;; Since after this function returns the only reference to the fact lists will be through the unmodifiedList we can depend elsewhere
          ;; on these lists not changing.  Since the only expected workflow with these lists is to loop through them, not add or remove elements,
          ;; we don't gain much from using a transient (which can be efficiently converted to a persistent data structure)
          ;; rather than a mutable type.
          (loop []
            (when (.hasNext entries-it)
              (let [^java.util.Map$Entry e (.next entries-it)]
                (.add matched-alphas [(-> e ^AlphaRootsWrapper (.getKey) (.wrapped))
                                      (hf/persistent! (.getValue e))])
                (recur))))
          (hf/persistent! matched-alphas))))))

(defn create-ancestors-fn
  [{:keys [ancestors-fn
           hierarchy]}]
  (let [hierarchy-fn (when hierarchy
                       (partial ancestors hierarchy))]
    (if (and ancestors-fn hierarchy-fn)
      (comp (partial apply set/union) (juxt ancestors-fn hierarchy-fn))
      (or ancestors-fn hierarchy-fn ancestors))))

(defn- add-query-node!
  "Adds `node` under `query-key` to `query-nodes`, a mutable map, and returns it. Throws when another
   query node is under a key `=` to it already: queries that only `=` equates, such as two unnamed
   queries whose conditions differ only by a type hint, are different productions with their own
   nodes, see `dedupe-productions`, which a query given by its map cannot tell apart."
  [query-nodes [query-key node]]
  (let [other-node (get query-nodes query-key)]
    (cond
      (nil? other-node)
      (doto query-nodes
        (hf/assoc! query-key node))

      (identical? other-node node)
      query-nodes

      :else
      (throw (ex-info (str "Different queries are found by the same query map, so a query by it is "
                           "ambiguous. Give the queries distinct names.")
                      {:query query-key
                       :node-ids [(:id other-node) (:id node)]})))))

(defn- ->query-nodes
  "Returns the map a query node is found by, of `beta-nodes`: under its name, its query, and each
   query it was transformed from by the production transform, see `transform-session-production`."
  [beta-nodes]
  (->> (for [node beta-nodes
             :when (= QueryNode (type node))
             :let [query-map (:query node)
                   query-name (:name query-map)]
             query-key (cond-> (into [query-map] (-> query-map meta ::originals))
                         query-name (conj query-name))]
         [query-key node])
       (reduce add-query-node! (hf/mut-map))
       hf/persistent!))

(sc/defn build-network :- Rulebase
  "Constructs the network from compiled beta tree and condition functions."
  [id-to-node :- schema/MutableLongHashMap
   beta-roots
   alpha-fns
   productions
   fact-type-fn
   ancestors-fn
   activation-group-sort-fn
   activation-group-fn
   expr-fn-lookup]
  (let [beta-nodes (vals id-to-node)

        production-nodes (for [node beta-nodes
                               :when (= ProductionNode (type node))]
                           node)

        query-nodes (->query-nodes beta-nodes)
        alpha-map (hf/mut-map)]
    ;; Merge the alpha nodes into a multi-map of type to its alpha nodes. Each type's alpha nodes are
    ;; a list, so each node is added to the front and the list ends up in the reverse order of
    ;; `alpha-fns`. This is to preserve the order the compiler has used prior to refactors to the
    ;; underlying implementation details of how this is built, i.e. backwards compatibility.
    (doseq [{:keys [id type alpha-fn children env]} alpha-fns
            :let [beta-children (mapv id-to-node children)
                  alpha-node (eng/->AlphaNode id env beta-children alpha-fn type)]]
      (hf/assoc! id-to-node (:id alpha-node) alpha-node)
      (hm/compute! alpha-map type
                   (fn add-alpha
                     [_ alpha-nodes]
                     (if alpha-nodes
                       (conj alpha-nodes alpha-node)
                       (list alpha-node)))))
    (let [get-alphas-fn (create-get-alphas-fn fact-type-fn ancestors-fn alpha-map)]
      (strict-map->Rulebase
       {:alpha-roots (hf/persistent! alpha-map)
        :beta-roots beta-roots
        :productions productions
        :production-nodes production-nodes
        :query-nodes query-nodes
        :id-to-node (hf/persistent! id-to-node)
        :activation-group-sort-fn activation-group-sort-fn
        :activation-group-fn activation-group-fn
        :get-alphas-fn get-alphas-fn
        :node-expr-fn-lookup expr-fn-lookup}))))

(defn production-load-order-comp [a b]
  (< (-> a meta ::rule-load-order)
     (-> b meta ::rule-load-order)))

(defn validate-names-unique
  "Checks that all productions included in the session have unique names,
   throwing an exception if duplicates are found."
  [productions]
  (let [non-unique (->> productions
                        (group-by :name)
                        (filter (fn [[k v]] (and (some? k) (not= 1 (count v)))))
                        (map key)
                        set)]
    (if (empty? non-unique)
      productions
      (throw (ex-info (str "Non-unique production names: " non-unique) {:names non-unique})))))

(def omit-compile-ctx-default
  "During construction of the Session there is data maintained such that if the underlying expressions fail to compile
   then this data can be used to explain the failure and the constraints of the rule who's expression is being evaluated.
   The default behavior will be to discard this data, as there will be no use unless the session will be serialized and
   deserialized into a dissimilar environment, ie function or symbols might be unresolvable. In those sorts of scenarios
   it would be possible to construct the original Session with the `omit-compile-ctx` flag set to false, then the compile
   context should aid in debugging the compilation failure on deserialization."
  true)

(sc/defn mk-session*
  "Compile the rules into a rete network and return the given session."
  [productions :- #{schema/Production}
   options :- {sc/Keyword sc/Any}]
  (validate-names-unique productions)
  (let [;; A stateful counter used for unique ids of the nodes of the graph.
        id-counter (atom 0)
        create-id-fn (fn [] (swap! id-counter inc))

        ;; Nodes share as the :expr-strict-equiv-fn option decides, by default when their descriptions are strictly
        ;; equivalent, see to-beta-graph.
        graph-opts (select-keys options [:expr-strict-equiv-fn])

        beta-graph (to-beta-graph productions create-id-fn graph-opts)
        alpha-graph (to-alpha-graph beta-graph create-id-fn graph-opts)

        ;; Extract the expressions from the graphs and evaluate them in a batch manner.
        ;; This is a performance optimization, see Issue 381 for more information.
        exprs (-> beta-graph
                  (extract-exprs alpha-graph (->compile-expr-opts options))
                  (compile-exprs options))

        ;; If we have made it to this point, it means that we have succeeded in compiling all expressions
        ;; thus we can free the :compile-ctx used for troubleshooting compilation failures.
        ;; The reason that this flag exists is in the event that this session will be serialized with an
        ;; uncertain deserialization environment and this sort of troubleshooting information would be useful
        ;; in diagnosing compilation errors in specific rules.
        omit-compile-ctx (:omit-compile-ctx options omit-compile-ctx-default)
        exprs (if omit-compile-ctx
                (into (hf/hash-map)
                      (map
                       (fn [[k [expr ctx]]]
                         [k [expr (dissoc ctx :compile-ctx)]]))
                      exprs)
                exprs)

        beta-tree (beta-graph->engine-nodes beta-graph exprs)
        beta-root-ids (-> beta-graph :forward-edges (get 0)) ; 0 is the id of the virtual root node.
        beta-roots (vals (select-keys beta-tree beta-root-ids))
        alpha-nodes (compile-alpha-nodes alpha-graph exprs)

        ;; The fact-type uses Clojure's type function unless overridden.
        fact-type-fn (or (get options :fact-type-fn)
                         type)

        ;; The ancestors for a logical type uses Clojure's ancestors function unless overridden.
        ancestors-fn (create-ancestors-fn options)

        ;; The default is to sort activations in descending order by their salience.
        activation-group-sort-fn (eng/options->activation-group-sort-fn options)

        ;; The returned salience will be a tuple of the form [rule-salience internal-salience],
        ;; where internal-salience is considered after the rule-salience and is assigned automatically by the compiler.
        activation-group-fn (eng/options->activation-group-fn options)

        rulebase (build-network beta-tree beta-roots alpha-nodes productions
                                fact-type-fn ancestors-fn activation-group-sort-fn activation-group-fn
                                exprs)

        get-alphas-fn (:get-alphas-fn rulebase)

        transport (LocalTransport.)

        session (eng/assemble {:rulebase rulebase
                               :memory (eng/local-memory rulebase transport activation-group-sort-fn activation-group-fn)
                               :transport transport
                               :listeners (get options :listeners  [])
                               :get-alphas-fn get-alphas-fn})]
    session))

(defn add-production-load-order
  "Adds ::rule-load-order to metadata of productions. Custom DSL's may need to use this if
   creating a session in Clojure without calling mk-session below.
   Use add-production-load-data if you also want to merge default props."
  [productions]
  (map (fn [n production]
         (vary-meta production assoc ::rule-load-order (or n 0)))
       (range) productions))

(defn add-production-load-data
  "Adds ::rule-load-order to metadata of productions, and merges default props.
  Custom DSL's may need to use this if creating a session in Clojure without calling mk-session below."
  [productions {:keys [default-rule-props]}]
  (let [merge-with-default-rule-props (partial merge default-rule-props)
        maybe-merge-default-rule-props (if (and (map? default-rule-props)
                                                (not-empty default-rule-props))
                                         (fn do-merge
                                           [production]
                                           (update production :props merge-with-default-rule-props))
                                         identity)]
    (map (fn [n production]
           (cond-> (vary-meta production assoc ::rule-load-order (or n 0))
             (:rhs production)
             maybe-merge-default-rule-props))
         (range) productions)))

(defn- classify-load-type
  [source]
  (cond
    (:lhs source)
    :productions

    (and (:parents source)
         (:ancestors source)
         (:descendants source))
    :hierarchies

    :else nil))

(defn load-source*
  "loads the rules, queries and hierarchies from a source if it implements `IClaraSource`, or navigates inside
  collections to recursively load from vectors, lists, sets, seqs."
  [source]
  (cond
    (satisfies? IClaraSource source)
    (load-source source)

    (or (vector? source)
        (list? source)
        (set? source)
        (seq? source))
    (mapcat load-source* source)

    (var? source)
    (load-source* @source)

    (classify-load-type source)
    [source]

    :else []))

(defn mk-session
  "Creates a new session using the given rule source. The resulting session
  is immutable, and can be used with insert, retract, fire-rules, and query functions."
  ([sources-and-options]
   (let [sources (take-while (complement keyword?) sources-and-options)
         options (apply hash-map (drop-while (complement keyword?) sources-and-options))
         {:keys [productions
                 hierarchies]} (->> (mapcat load-source* sources)
                                    (group-by classify-load-type))
         productions-unique (-> productions
                                transform-session-productions
                                (add-production-load-data options)
                                (dedupe-productions (expr/get-expr-strict-equiv-fn options)))
         productions-sorted (with-meta
                              (into (sorted-set-by production-load-order-comp) productions-unique)
                              ;; Store the name of the custom comparator for durability.
                              {:clara.rules.durability/comparator-name `production-load-order-comp})
         options-hierarchy (get options :hierarchy)
         hierarchies-loaded (cond->> hierarchies
                              options-hierarchy
                              (cons (:hierarchy options)))
         hierarchy (when (seq hierarchies-loaded)
                     (->> (for [{:keys [parents]} hierarchies-loaded
                                [tag parent-set] parents
                                parent parent-set]
                            [tag parent])
                          (reduce (partial apply derive) (make-hierarchy))))
         options (cond-> options
                   (some? hierarchy)
                   (assoc :hierarchy hierarchy))
         session-cache (resolve-cache (get options :cache) default-session-cache)]
     (if session-cache
       (let [hash-expr-fn (or (:hash-expr-fn options) hash)
             ;; this is simpler than storing all the productions and options in the cache. Hashing
             ;; every production is not free, so only done when there is a cache to key.
             session-key [(hash-expr-fn productions-sorted)
                          (hash-expr-fn (dissoc options :cache :compiler-cache))]]
         (cache/lookup-or-miss session-cache session-key
                               (fn do-mk-session [_]
                                 (mk-session* productions-sorted options))))
       (mk-session* productions-sorted options)))))
