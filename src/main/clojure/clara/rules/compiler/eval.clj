(ns clara.rules.compiler.eval
  "Gets the compiled fn of each node expression: from the precompiled RHS var, the expression
   cache, or a batched eval.
   This namespace is for internal use and may change without notice."
  (:require [clojure.core.cache.wrapped :as cache]
            [ham-fisted.api :as hf])
  (:import [clojure.lang Var]))

(defn- resolve-precompiled
  "Returns the rule var that holds the precompiled RHS fn, or nil when it is not available or not
   bound, as a var that is only declared is not.

   A handler whose namespace exists resolves by `find-var` alone, so a missing var costs a map
   lookup, and an alias in the compiling thread's `*ns*` cannot shadow the namespace. Only a
   namespace that does not exist yet is loaded from the classpath, by `requiring-resolve`, as when
   a rulebase is restored before its rule namespaces are loaded. A namespace that exists without
   having been loaded by `require`, such as one built from data or from class bytes, is not on the
   classpath: requiring it would search the classpath and throw, once for every RHS of every
   compile."
  [handler]
  (let [handler-var (if (some-> handler namespace symbol find-ns)
                      (find-var handler)
                      (try (requiring-resolve handler) (catch Exception _ nil)))]
    (when (and handler-var (Var/.isBound handler-var))
      handler-var)))

(def ^:private lhs-eval-ns
  "The namespace each expression without an `:ns` is eval'd in: every LHS expression, and the RHS
   of a production without an `:ns-name`. It refers `clojure.core` and nothing else, so such a form
   compiles to the same code whatever namespace the compiling thread is in. A form must qualify
   every other var it references, as `clara.rules/defrule` does for an LHS."
  (let [lhs-ns (create-ns 'clara.rules.compiler.gen.lhs-eval)]
    (binding [*ns* lhs-ns]
      (refer 'clojure.core))
    lhs-ns))

(defn- build-sharing-cache-key
  "Returns an expression's cache key from `expr-sharing-key-fn`, the `:expr-sharing-key-fn` option,
   given `{:expr-kind :expr :ns-name}`, `:ns-name` for an RHS only."
  [expr-sharing-key-fn expr-kind expr {:keys [ns]}]
  (expr-sharing-key-fn (cond-> {:expr-kind expr-kind
                                :expr expr}
                         ns (assoc :ns-name ns))))

(defn- build-hash-cache-key
  "Returns an expression's cache key from the `:hash-expr-fn` option `hash-expr-fn`. See:
  `->cache-key-fn`."
  [hash-expr-fn _ expr compilation-ctx]
  [(hash-expr-fn expr) (hash-expr-fn compilation-ctx)])

(defn- ->cache-key-fn
  "Returns the fn of an expression's kind, form and compilation-ctx that returns its cache key: from
  the `:expr-sharing-key-fn` option when given, else from the `:hash-expr-fn` option, `hash` by
  default.

  NOTE: Using simple `hash` equates forms that eval differently, e.g. `[a b]` and `(a b)`, so such
  expressions share one fn erroneously. `:expr-sharing-key-fn` is preferred. `hash` as a default
  fallback is left for backwards compatibility and for basic rulebases that do not hit this nuance."
  [{:keys [expr-sharing-key-fn hash-expr-fn]
    :or {hash-expr-fn hash}}]
  (if expr-sharing-key-fn
    (partial build-sharing-cache-key expr-sharing-key-fn)
    (partial build-hash-cache-key hash-expr-fn)))

(defn- get-handler
  "Returns the symbol naming the var that holds an RHS precompiled, or nil. A deserialized
   `compilation-ctx` holds it as `:handler`; in `clara.rules.compiler/mk-session` it comes from the
   production, e.g. from `clara.rules/defrule`."
  [compilation-ctx]
  (or (:handler compilation-ctx)
      (some-> compilation-ctx :compile-ctx :production :handler)))

(defn- prepare-expr
  "Returns `[:compiled [node-expr-key [fn compilation-ctx]]]` for an expression that needs no eval,
   checked in this order:

   * a read-only session's, which is replaced by `read-only-expr`;

   * an RHS whose `:handler` var resolves, see `resolve-precompiled` (does not use the `expr-cache`).
     The var is used for normal var semantics, and is not cached since it already exists.

   * one found in `expr-cache` under its key.

   Else returns `[:prepared prepared-expr]`, `prepared-expr` a map of `:node-expr-key`, `:expr`,
   `:compilation-ctx`, `:cache-key` and `:dedupe-key` for `eval-prepared-exprs`. A key is computed
   only when `keyed?`, and not for an expression of the first two kinds listed above."
  [{:keys [read-only? read-only-expr expr-cache keyed? cache-key-fn]}
   [node-expr-key [expr compilation-ctx]]]
  (let [;; Older rulebases may have stored this here. It was stale and unused information that does
        ;; not need preserved (eg. via serialization). Removing it here to ensure the
        ;; compilation-ctx does not consider it in any new hashing passes since it is recomputed
        ;; where applicable.
        compilation-ctx (dissoc compilation-ctx :cache-key)
        handler (when-not read-only?
                  (get-handler compilation-ctx))
        precompiled (some-> handler resolve-precompiled)
        cache-key (when (and keyed?
                             (not read-only?)
                             (not precompiled))
                    (cache-key-fn (second node-expr-key) expr compilation-ctx))
        compilation-ctx (cond-> compilation-ctx
                          precompiled (assoc :handler handler))
        compiled-expr (cond
                        read-only? read-only-expr
                        precompiled precompiled
                        (and expr-cache cache-key) (cache/lookup expr-cache cache-key))]
    (if compiled-expr
      [:compiled [node-expr-key [compiled-expr compilation-ctx]]]
      [:prepared {:node-expr-key node-expr-key
                  :expr expr
                  :compilation-ctx compilation-ctx
                  :cache-key cache-key
                  ;; An expression without a key shares with no other: its node expression key is
                  ;; unique, and tagged so that it cannot equal a key from `cache-key-fn`.
                  :dedupe-key (or cache-key [::unshared node-expr-key])}])))

(defn- batch-eval-exprs
  "Evals the `:expr` of each of `prepared` as one batch and returns a vector of tuples of the form
  `[dedupe-key fn]` in the order given. Each evaluated fn is added to `expr-cache`, when given,
  under its `:cache-key` when that is non-nil.

  If the batch fails, evals each expression on its own with `try-eval-fn`, given the expression and
  its `:compilation-ctx`, so the failing expression is reported with its context."
  [expr-cache try-eval-fn prepared]
  (try
    (mapv (fn cache-compiled-expr [compiled-expr {:keys [dedupe-key cache-key]}]
            (when (and expr-cache cache-key)
              (cache/miss expr-cache cache-key compiled-expr))
            [dedupe-key compiled-expr])
          (eval (mapv :expr prepared))
          prepared)
    (catch Exception e
      ;; Using `doseq` here since the result is not used and is being computed only to find the
      ;; first exception throwing case.
      (doseq [{:keys [expr compilation-ctx]} prepared]
        (try-eval-fn expr compilation-ctx))

      ;; If none of the rules are the issue, it is likely that the
      ;; size of the code trying to be evaluated has exceeded the limit
      ;; set by java.
      (throw (ex-info (str "There was a failure while batch evaling the node expressions, " \newline
                           "but wasn't present when evaling them individually. This likely indicates " \newline
                           "that the method size exceeded the maximum set by the jvm, see the cause for the actual error.")
                      {:compilation-ctxs (mapv :compilation-ctx prepared)}
                      e)))))

(defn- dedupe-prepared-exprs
  "Returns the first of `prepared` for each `:dedupe-key`, in order."
  [prepared]
  (->> prepared
       (reduce (fn add-first-of-key [{:keys [dedupe-keys] :as acc} {:keys [dedupe-key] :as prepared-expr}]
                 (if (contains? dedupe-keys dedupe-key)
                   acc
                   (-> acc
                       (update :dedupe-keys conj dedupe-key)
                       (update :distinct-prepared conj prepared-expr))))
               {:dedupe-keys #{}
                :distinct-prepared []})
       :distinct-prepared))

(defn- eval-prepared-exprs
  "Evals `distinct-prepared`, maps from `prepare-expr` with distinct `:dedupe-key`s, and returns a
  map of each `:dedupe-key` to its fn. They are eval'd by namespace, each in batches of
  `forms-per-eval`. The RHS expr of a production with an `:ns-name` is eval'd in that namespace,
  every other expression in `lhs-eval-ns`."
  [{:keys [expr-cache try-eval-fn forms-per-eval]}
   distinct-prepared]
  (let [fn-map-holder (volatile! {})]
    (doseq [[nspace ns-prepared] (->> distinct-prepared
                                      (group-by (comp :ns :compilation-ctx))
                                      (sort-by key))
            ;; Partitioning the number of forms to be evaluated, Java has a limit to the size of
            ;; methods if we were evaluate all expressions at once it would likely exceed this limit
            ;; and throw an exception.
            expr-batch (partition-all forms-per-eval ns-prepared)]
      ;; Avoid any type of lazy eval so bindings are present during `batch-eval-exprs`.
      (with-bindings {#'*ns* (if nspace
                               (the-ns nspace)
                               lhs-eval-ns)}
        (vswap! fn-map-holder into (batch-eval-exprs expr-cache try-eval-fn expr-batch))))
    @fn-map-holder))

(defn ^:internal compile-exprs
  "Evals the expressions of `key->expr`, a map of node expression key to `[expr compilation-ctx]`,
  in batches, and returns a map of each key to `[fn compilation-ctx]`.

   Every expression is first looked up, see `prepare-expr`, and only those left are eval'd. An
  expression found in `expr-cache` under its key is not eval'd again. The key comes from the fn
  created by `->cache-key-fn`. Expressions with equal keys share one compiled fn: the first of them,
  in namespace order, is eval'd once. With `:expr-sharing-key-fn`, they share also without an
  `expr-cache`, and an expression whose key is nil or false is neither looked up, shared nor cached.
  Without it and without an `expr-cache`, no expression is keyed or shared.

   The expressions left are eval'd in full batches, see `eval-prepared-exprs`.

   Options:

  * `:read-only?` - when true, nothing is eval'd and every expression is replaced by
  `:read-only-expr`.

  * `:try-eval-fn` - a fn of an expression and its compilation-ctx that evals it alone, reporting a
  failure with that context. Used when a batch fails to eval.

  * `:expr-cache` - the cache atom of compiled fns, or nil for none.

  * `:forms-per-eval` - the max number of expressions eval'd together as one batch.

  * `:expr-sharing-key-fn` - optional, see `->cache-key-fn`.

  * `:hash-expr-fn` - optional, see `->cache-key-fn`."
  [key->expr
   {:keys [read-only? read-only-expr try-eval-fn expr-cache forms-per-eval expr-sharing-key-fn]
    :as options}]
  (let [prepare-opts {:read-only? read-only?
                      :read-only-expr read-only-expr
                      :expr-cache expr-cache
                      :keyed? (boolean (or expr-cache expr-sharing-key-fn))
                      :cache-key-fn (->cache-key-fn options)}
        {:keys [compiled prepared]} (->> key->expr
                                         (mapv (partial prepare-expr prepare-opts))
                                         (group-by first))
        ;; In namespace order, so that of expressions with equal keys, the first in that order is eval'd.
        ;; Sorted after lookup, so only the expressions left to eval are.
        prepared (->> prepared
                      (map second)
                      (sort-by (comp :ns :compilation-ctx))
                      vec)
        ;; Nothing is prepared when every expression is precompiled, cached or read-only. No namespace
        ;; is then needed, and need not exist, as when a rulebase is restored from a warm cache before
        ;; its rule namespaces load.
        dedupe-key->fn (when (seq prepared)
                         (eval-prepared-exprs {:expr-cache expr-cache
                                               :try-eval-fn try-eval-fn
                                               :forms-per-eval forms-per-eval}
                                              (dedupe-prepared-exprs prepared)))]
    (-> (hf/hash-map)
        (into (map second) compiled)
        (into (map (fn [{:keys [node-expr-key compilation-ctx dedupe-key]}]
                     [node-expr-key [(get dedupe-key->fn dedupe-key) compilation-ctx]]))
              prepared))))
