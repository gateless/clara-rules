(ns clara.rules
  "Forward-chaining rules for Clojure. The primary API is in this namespace."
  (:require [clara.rules.engine :as eng]
            [clara.rules.platform :as platform]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.dsl :as dsl]))

(defn insert
  "Inserts one or more facts into a working session. It does not modify the given
  session, but returns a new session with the facts added."
  [session & facts]
  (eng/insert session facts))

(defn insert-all
  "Inserts a sequence of facts into a working session. It does not modify the given
  session, but returns a new session with the facts added."
  [session fact-seq]
  (eng/insert session fact-seq))

(defn retract
  "Retracts a fact from a working session. It does not modify the given session,
  but returns a new session with the facts retracted."
  [session & facts]
  (eng/retract session facts))

(defn fire-rules
  "Fires are rules in the given session. Once a rule is fired, it is labeled in a fired
  state and will not be re-fired unless facts affecting the rule are added or retracted.

  This function does not modify the given session to mark rules as fired. Instead, it returns
  a new session in which the rules are marked as fired.

  This take an additional map of options as a second argument.  Current options:

  :cancelling true (EXPERIMENTAL, subject to change/removal.  Not supported in ClojureScript.):  
  Simultaneously propagate insertions and retractions through the rules network, at every step using the insertion and retractions of equals facts to cancel each
  other out and avoid operations deeper in the rules network.  The behavior of unconditional insertions and RHS (right-hand side) retractions
  is undefined when this option is enabled and this option should not be used when calling fire-rules can result in these operations.
  Note that this is purely a performance optimization and no guarantees are made at this time on whether a given rule's RHS will be called.
  When this option is used rule RHS code that is executed shouldn't do anything that impacts state other than perform logical insertions.

  :activation-cache <atom> (NEW, subject to change/updates in the future):
  An atom wrapping a clojure.core.cache/CacheProtocol implementation, used to cache rule right-hand-side (RHS) output across sessions.
  A rule opts in via its own :cache prop (see clara.rules.activation-cache.core).  On a cache hit the stored RHS output is replayed and the
  RHS is skipped; on a miss the RHS runs and its output is recorded under the activation's key.  Firing without a cache is unchanged;
  the value must be a valid cache atom, and supplying anything else is unsupported and may throw.  Cache policy (TTL, eviction, hit/miss metrics)
  is the responsibility of the caller's cache implementation.

  :activation-cache-key-fn <fn> (NEW, subject to change/updates in the future):
  A function used to derive the cache key for a cacheable activation, overriding the default
  (clara.rules.activation-cache.core/build-cache-key).  It receives the activation map ({:node :token}) and returns a key,
  or nil to skip caching for that activation (the RHS then runs uncached).  Equal activations must yield equal keys.
  Only consulted when :activation-cache is also supplied and the rule opted in via its :cache prop;
  choosing a sound key is the responsibility of the caller."
  ([session] (eng/fire-rules session {}))
  ([session opts] (eng/fire-rules session opts)))

(defn fire-rules-async
  "Fires are rules in the given session. Once a rule is fired, it is labeled in a fired
  state and will not be re-fired unless facts affecting the rule are added or retracted.

  This function does not modify the given session to mark rules as fired. Instead, it returns
  a new session in which the rules are marked as fired.

  This take an additional map of options as a second argument.  Current options:
  :parallel-batch-size <N> (NEW, subject to change/updates in the future):
  Allow the rules engine to fire rule RHS activations in batches of N (default N = 1) rules at most, allowing RHS of rules which return
  async results such as Futures, CompletableFutures, Deferreds, Channels to be fired simultaneously and await the results without blocking.

  :cancelling true (EXPERIMENTAL, subject to change/removal.):
  Simultaneously propagate insertions and retractions through the rules network, at every step using the insertion and retractions of equals facts to cancel each
  other out and avoid operations deeper in the rules network.  The behavior of unconditional insertions and RHS (right-hand side) retractions
  is undefined when this option is enabled and this option should not be used when calling fire-rules can result in these operations.
  Note that this is purely a performance optimization and no guarantees are made at this time on whether a given rule's RHS will be called.
  When this option is used rule RHS code that is executed shouldn't do anything that impacts state other than perform logical insertions.

  :activation-cache <atom> (NEW, subject to change/updates in the future):
  An atom wrapping a clojure.core.cache/CacheProtocol implementation, used to cache rule right-hand-side (RHS) output across sessions.
  A rule opts in via its own :cache prop (see clara.rules.activation-cache.core).  On a cache hit the stored RHS output is replayed and the
  RHS is skipped; on a miss the RHS runs and its output is recorded under the activation's key.  Firing without a cache is unchanged;
  the value must be a valid cache atom, and supplying anything else is unsupported and may throw.  Cache policy (TTL, eviction, hit/miss metrics)
  is the responsibility of the caller's cache implementation.

  :activation-cache-key-fn <fn> (NEW, subject to change/updates in the future):
  A function used to derive the cache key for a cacheable activation, overriding the default
  (clara.rules.activation-cache.core/build-cache-key).  It receives the activation map ({:node :token}) and returns a key,
  or nil to skip caching for that activation (the RHS then runs uncached).  Equal activations must yield equal keys.
  Only consulted when :activation-cache is also supplied and the rule opted in via its :cache prop;
  choosing a sound key is the responsibility of the caller."
  ([session] (eng/fire-rules-async session {}))
  ([session opts] (eng/fire-rules-async session opts)))

(defn query
  "Runs the given query with the optional given parameters against the session.
  The optional parameters should be in map form. For example, a query call might be:

  (query session get-by-last-name :?last-name \"Jones\")

  The query itself may be either the var created by a defquery statement,
  or the actual name of the query.
  "
  [session query & params]
  (let [params-map (->> (for [[param value] (apply hash-map params)]
                          [(platform/query-param param) value])
                        (into {}))]
    (eng/query session query params-map)))

(defn insert!
  "To be executed within a rule's right-hand side, this inserts a new fact or facts into working memory.

  Inserted facts are logical, in that if the support for the insertion is removed, the fact
  will automatically be retracted. For instance, if there is a rule that inserts a \"Cold\" fact
  if a \"Temperature\" fact is below a threshold, and the \"Temperature\" fact that triggered
  the rule is retracted, the \"Cold\" fact the rule inserted is also retracted. This is the underlying
  truth maintenance facillity.

  This truth maintenance is also transitive: if a rule depends on some criteria to fire, and a
  criterion becomes invalid, it may retract facts that invalidate other rules, which in turn
  retract their conclusions. This way we can ensure that information inferred by rules is always
  in a consistent state."
  [& facts]
  (eng/insert-facts! facts false))

(defn insert-all!
  "Behaves the same as insert!, but accepts a sequence of facts to be inserted. This can be simpler and more efficient for
  rules needing to insert multiple facts.

  See the doc in insert! for details on insert behavior.."
  [facts]
  (eng/insert-facts! facts false))

(defn insert-unconditional!
  "To be executed within a rule's right-hand side, this inserts a new fact or facts into working memory.

  This differs from insert! in that it is unconditional. The facts inserted will not be retracted
  even if the rule activation doing the insert becomes false.  Most users should prefer the simple insert!
  function as described above, but this function is available for use cases that don't wish to use
  Clara's truth maintenance."
  [& facts]
  (eng/insert-facts! facts true))

(defn insert-all-unconditional!
  "Behaves the same as insert-unconditional!, but accepts a sequence of facts to be inserted rather than individual facts.

  See the doc in insert-unconditional! for details on uncondotional insert behavior."
  [facts]
  (eng/insert-facts! facts true))

(defn retract!
  "To be executed within a rule's right-hand side, this retracts a fact or facts from the working memory.

  Retracting facts from the right-hand side has slightly different semantics than insertion. As described
  in the insert! documentation, inserts are logical and will automatically be retracted if the rule
  that inserted them becomes false. This retract! function does not follow the inverse; retracted items
  are simply removed, and not re-added if the rule that retracted them becomes false.

  The reason for this is that retractions remove information from the knowledge base, and doing truth
  maintenance over retractions would require holding onto all retracted items, which would be an issue
  in some use cases. This retract! method is included to help with certain use cases, but unless you
  have a specific need, it is better to simply do inserts on the rule's right-hand side, and let
  Clara's underlying truth maintenance retract inserted items if their support becomes false."
  [& facts]
  (eng/rhs-retract-facts! facts))

(extend-type clojure.lang.Fn
  com/IClaraSource
  (load-source [afn]
    [(afn)]))

(extend-type clojure.lang.Symbol
  com/IClaraSource
  (load-source [sym]
    ;; Find the rules and queries in the namespace, shred them,
    ;; and compile them into a rule base.
    (if (namespace sym)
      ;; The symbol is qualified, so load rules in the qualified symbol.
      (let [resolved (resolve sym)]
        (when (nil? resolved)
          (throw (ex-info (str "Unable to resolve clara source: " sym) {:sym sym})))

        (cond
          ;; The symbol references a rule or query, so just load it
          (or (:query (meta resolved))
              (:rule (meta resolved))
              (:hierarchy (meta resolved)))
          (com/load-source* @resolved)

          ;; The symbol references a sequence, so ensure we load all sources.
          (sequential? @resolved)
          (mapcat com/load-source* @resolved)

          :else
          []))

      ;; The symbol is not qualified, so treat it as a namespace.
      (->> (ns-interns sym)
           (vals) ; Get the references in the namespace.
           (filter var?)
           (filter (comp (some-fn :rule :query :hierarchy :hierarchy-seq :production-seq) meta)) ; Filter down to rules, queries, and seqs of both.
           ;; If definitions are created dynamically (i.e. are not reflected in an actual code file)
           ;; it is possible that they won't have :line metadata, so we have a default of 0.
           (sort (fn [v1 v2]
                   (compare (or (:line (meta v1)) 0)
                            (or (:line (meta v2)) 0))))
           (mapcat com/load-source*)))))

(defmacro mk-session
  "Creates a new session using the given rule sources. The resulting session is immutable, and can
  be used with insert, retract, fire-rules, and query functions.

  If no sources are provided, it will attempt to load rules from the caller's namespace, which is
  determined by reading Clojure's *ns* var.

  This will use rules defined with defrule, queries defined with defquery, and sequences of rule
  and/or query structures in vars that are annotated with the metadata ^:production-seq.

  The caller may also specify keyword-style options at the end of the parameters:

  * :fact-type-fn - a function used to determine the logical type of a given fact. Defaults to
  Clojure's type function.

  * :cache - indicating whether the session creation can be cached, effectively memoizing
  mk-session, valid values are true, false, or a wrapped CacheProtocol. Defaults to true.

  * :compiler-cache - indicating whether the expression compilation can be cached, effectively
  memoizing eval expr, valid values are true, false, or a wrapped CacheProtocol. Defaults to true.
  Callers may wish to set this to false when needing to dynamically reload rules.

  * :expr-sharing-key-fn - optional, a function that returns the key a compiled expression is shared
  by. Expressions with equal keys share one compiled fn, within a compile, also when :compiler-cache
  is false, and, through :compiler-cache, across compiles. It receives a map of :expr-kind (eg.
  :alpha-expr or :action-expr), :expr (the form), and, for an RHS of a production with an
  :ns-name, :ns-name (the symbol naming the namespace it is eval'd in). A nil or false key compiles
  the expression on its own, uncached. Keys are compared by =, and by
  the default :compiler-cache with Java equals and hashCode, so use values that compare the same
  under both, such as maps of keywords, symbols and strings. When not given, :hash-expr-fn keys
  expressions instead.

  * :hash-expr-fn - a function used to hash the productions and options into the session cache key
  (see :cache), and, without :expr-sharing-key-fn, each expression and its compilation context into
  its expression cache key. Defaults to hash.

  * :expr-strict-equiv-fn - a function of a node description returning the value compared to decide
  which network nodes share: nodes share when these values are equal by = and hash. A description is
  arbitrary Clojure data: a beta condition node map, or a [condition env] vector for an alpha node.
  Defaults to a function from clara.rules.compiler.expr/->expr-strict-equiv-builder, so nodes share
  only when their descriptions, :env included, are strictly equivalent as it describes. Pass another
  function from it to skip different metadata keys, or identity to compare descriptions by =. The
  productions given are deduped by the same function, each without its own metadata: strictly
  equivalent productions are one production, while productions that only = equates are kept apart.
  Two such unnamed queries cannot be told apart by a query of the map, so a session that has both
  throws; give them distinct names.

  * :ancestors-fn - a function that returns a collection of ancestors for a given type. Defaults to
  Clojure's ancestors function. A fact of a given type will match any rule that uses one of that type's
  ancestors. Note that if the collection is ordered this ordering will be maintained by Clara;
  ordering the ancestors consistently will increase the consistency of overall performance.

  * :hierarchy - a hierarchy to get ancestors from with Clojure's ancestors function. This is an
  alternative or complement to providing a custom :ancestors-fn function.

  * :activation-group-fn - a function applied to production structures that returns the group they
  should be activated with. It defaults to checking the :salience property, or 0 if none exists.

  * :activation-group-sort-fn - a comparator function used to sort the values returned by the above
  :activation-group-fn. Defaults to >, so rules with a higher salience are executed first.

  * :forms-per-eval - The maximum number of expressions that will be evaluated per call to eval.
  Larger batch sizes should see better performance compared to smaller batch sizes. (Only applicable
  to Clojure) Defaults to 5000, see clara.rules.compiler/forms-per-eval-default for more
  information.

  * :omit-compile-ctx - When false Clara, in Clojure, retains additional information to improve
  error messages during session deserialization at the cost of additional memory use. By default
  this information is retained until the session is initially compiled and then will be discarded.
  This information might prove useful for debugging compilation errors within the rulebase, eg.
  rulebase serialization (ie. via Clara's durability support). Defaults to true, see
  clara.rules.compiler/omit-compile-ctx-default for more information.

  * :default-rule-props - A map of rule properties merged into every rule (productions with an
  :rhs); queries are unaffected. The defaults sit beneath each rule's own props, so precedence is
  session-default < namespace-level < rule-level; a rule can override or opt out of a default (eg. a
  rule with {:cache false} stays false even when :default-rule-props is {:cache true}). For example,
  :default-rule-props {:cache true} enables activation caching (see the :cache prop) for all rules
  by default. This option also applies to defsession, which delegates to the same session creation.

  * :unroll-fact-destructuring - When true, a condition's fact destructuring of only {:keys [...]},
  optionally with :as, is compiled to keyword lookups on the fact, with no let to macroexpand, which
  compiles faster. It assumes the fact is a map: a fact that is a seq is not converted to a map, as
  Clojure's map destructuring would. When false, every fact destructuring is compiled through
  regular clojure.core/let. Defaults to true. It changes only how expressions are built, so a
  restored session is as it was built.

  * :node-fn-wrapper - optional, a function called as (node-fn-wrapper wrapper-args node-fn) for each
  compiled node fn, which returns the fn the node uses instead, e.g. to instrument the nodes.
  wrapper-args is a map of :node-id, :expr-kind (eg. :alpha-expr or :action-expr), and
  :compilation-ctx, which holds the generated form under the :expr-kind key, and, when the session
  is built from rules, the :compile-ctx of the node's condition or production. The expression cache
  (see :compiler-cache) holds the fns before they are wrapped, and the wrapped fns are not
  serialized: pass the option to clara.rules.durability deserialization too, to wrap the fns of a
  restored session.

  This is not supported in ClojureScript, since it requires eval to dynamically build a session.
  ClojureScript users must use pre-defined rule sessions using defsession."
  [& args]
  (if (and (seq args) (not (keyword? (first args))))
    `(com/mk-session ~(vec args)) ; At least one namespace given, so use it.
    `(com/mk-session (concat [(ns-name *ns*)] ~(vec args))))) ; No namespace given, so use the current one.

(defmacro defsession
  "Creates a sesson given a list of sources and keyword-style options, which are typically Clojure namespaces.

  Typical usage would be like this, with a session defined as a var:

  (defsession my-session 'example.namespace)

  That var contains an immutable session that then can be used as a starting point to create sessions with
  caller-provided data. Since the session itself is immutable, it can be safely used from multiple threads
  and will not be modified by callers. So a user might grab it, insert facts, and otherwise
  use it as follows:

  (-> my-session
      (insert (->Temperature 23))
      (fire-rules))"
  [name & sources-and-options]
  `(def ~name (com/mk-session ~(vec sources-and-options))))

(defn- transform-rule-definition
  "Returns `[rule rule-action]`, the rule `defrule` defines as code and as data, with the `:lhs` and
   `:rhs` of `rule-action` transformed by the global production transform, see
   `expr/set-global-production-transform-opts!`. Returns them as given when it changes neither."
  [rule rule-action]
  (let [{:keys [lhs rhs]} (expr/transform-production (cond-> rule-action
                                                       (contains? rule :props)
                                                       (assoc :props (:props rule))))]
    (if (and (identical? lhs (:lhs rule-action))
             (identical? rhs (:rhs rule-action)))
      [rule rule-action]
      [(assoc rule
              :lhs (list 'quote lhs)
              :rhs (list 'quote rhs))
       (assoc rule-action
              :lhs lhs
              :rhs rhs)])))

(defn- transform-query-definition
  "Returns `query`, the query `defquery` defines as code, with its `:lhs` transformed by the
   global production transform, see `expr/set-global-production-transform-opts!`. Returns it as
   given when that changes nothing."
  [query]
  (let [;; The LHS is code, `(quote lhs)`.
        lhs (second (:lhs query))
        transformed-lhs (:lhs (expr/transform-production (assoc query :lhs lhs)))]
    (if (identical? lhs transformed-lhs)
      query
      (assoc query :lhs (list 'quote transformed-lhs)))))

(defmacro defrule
  "Defines a rule and stores it in the given var. For instance, a simple rule would look like this:

  (defrule hvac-approval
    \"HVAC repairs need the appropriate paperwork, so insert
    a validation error if approval is not present.\"
    [WorkOrder (= type :hvac)]
    [:not [ApprovalForm (= formname \"27B-6\")]]
    =>
    (insert! (->ValidationError
               :approval
               \"HVAC repairs must include a 27B-6 form.\")))

  See the [rule authoring documentation](http://www.clara-rules.org/docs/rules/) for details."
  [rule-name & body]
  (let [doc (if (string? (first body)) (first body) nil)
        ns-props (dsl/get-ns-props *ns*)
        [rule rule-action] (transform-rule-definition
                            (dsl/build-rule rule-name body &env (meta &form) ns-props) ;;; Full rule LHS + RHS
                            (dsl/build-rule-action rule-name body &env (meta &form))) ;;; Only the RHS
        rule-node (com/build-rule-node rule-action) ;;; The Node of the RHS
        {:keys [bindings production]} rule-node
        rule-handler (expr/compile-action {:action-name rule-name
                                           :binding-keys bindings
                                           :rhs (:rhs production)
                                           :env &env}
                                          (com/->compile-expr-opts {}))
        [rule-args & rule-body] (drop 2 rule-handler)
        name-with-meta (vary-meta rule-name assoc :rule true :doc doc)
        handler-name (symbol (name (ns-name *ns*)) (name rule-name))] ;;; The compiled RHS
    `(defn ~name-with-meta
       ([]
        (assoc ~rule :handler '~handler-name))
       ([~'?__token__]
        (~rule-name ~'?__token__ {}))
       ([~@rule-args]
        ~@rule-body))))

(defmacro defquery
  "Defines a query and stores it in the given var. For instance, a simple query that accepts no
  parameters would look like this:

  (defquery check-job
    \"Checks the job for validation errors.\"
    []
    [?issue <- ValidationError])

  See the [query authoring documentation](http://www.clara-rules.org/docs/queries/) for details."
  [name & body]
  (let [doc (if (string? (first body)) (first body) nil)]
    `(def ~(vary-meta name assoc :query true :doc doc)
       ~(transform-query-definition (dsl/build-query name body &env (meta &form))))))

(defmacro defhierarchy
  "Defines a hierarchy and stores it in the given var. For instance, a simple hierarchy that adds
  several child->parent relationships would look like this:
  (defhierarchy order-types
    \"Defines several order types\"
    :order/hvac     :order/service
    :order/plumber  :order/service
    :order/cinema   :order/service)"
  [name & body]
  (let [doc (if (and (string? (first body))
                     (odd? (count body)))
              (first body)
              nil)
        derive-seq (if doc (rest body) body)
        derive-all (for [[tag parent] (partition 2 derive-seq)]
                     (list 'clojure.core/derive tag parent))]
    `(def ~(vary-meta name assoc :hierarchy true :doc doc)
       (-> (make-hierarchy)
           ~@derive-all))))

(defmacro clear-ns-vars!
  "Ensures that any rule/query definitions which have been cached will be cleared from the associated namespace.
  Rule and query definitions can be cached such that if their definitions are not explicitly overwritten with the same
  name (i.e. deleted or renamed), the stale definitions can be loaded into a session using that namespace on
  reload via the REPL or mechanism such as figwheel. Place (clear-ns-vars!) at the top of any namespace
  defining rules/queries to ensure the cache is cleared properly."
  []
  (let [clara-syms (->> (ns-interns *ns*)
                        (filter (comp var? second))
                        (filter (comp (some-fn :rule
                                               :query
                                               :hierarchy
                                               :production-seq) meta second)) ; Filter down to rules, queries, facts, and hierarchy.
                        (map first))] ; Take the symbols for each var
    (doseq [psym clara-syms]
      (ns-unmap *ns* psym))))
