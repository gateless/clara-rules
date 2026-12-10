(ns clara.rules.compiler.expr
  "Compares the compiler's expressions strictly, and compiles them in batches.

   Clojure's `=` equates expressions that compile differently: `1` and `1N`, `[a b]` and `(a b)`,
   `0.0` and `-0.0`, or a symbol with a type hint and one without. An
   `ExprStrictEquiv` wraps an expression, or data holding expressions such as a network node
   description, so that Java `equals` and Clojure `=` compare it by `strict-equiv?`, and maps and sets
   keyed by it keep such expressions apart.

   Two values are strictly equivalent when, at every nested level, they are the same kind of value
   with the same metadata, apart from ignored keys, and equal contents; see `strict-equiv?`. That is
   stricter than `=`, whose `clojure.lang.Util/equiv` equates numbers of different types and
   collections of different kinds with equal contents. An `ExprStrictEquiv` hashes by `hash` of what
   it wraps, which `strict-equiv?` never contradicts: strictly equivalent values always hash alike,
   while values that only `=` equates may share a hash and are told apart on comparison.

   The compiler shares network nodes by these comparisons; see the `:expr-strict-equiv-fn` option of
   `clara.rules.compiler/to-beta-graph`.

   `compile-exprs` evals the expressions of a network's nodes in batches. Expressions with equal
   cache keys share one compiled fn, within a batch and, through the expression cache, across
   batches and sessions; see the `:expr-sharing-key-fn` option of `clara.rules/mk-session`."
  (:require [clojure.core.cache.wrapped :as cache]
            [ham-fisted.api :as hf])
  (:import [clojure.lang IHashEq IRecord]))

(def default-ignored-meta-keys
  "The metadata keys a comparison skips by default: the source position that the reader and
   `defrule` put on forms and conditions, which differs between otherwise identical expressions."
  #{:line :column :file})

(declare strict-equiv?)

(defn- get-compared-meta
  "Returns the metadata of `x` that a comparison counts, or nil when there is none."
  [ignored-meta-keys x]
  (when-some [m (meta x)]
    (-> (apply dissoc m ignored-meta-keys)
        not-empty)))

(defn- same-meta?
  [ignored-meta-keys a b]
  (strict-equiv? ignored-meta-keys
                 (get-compared-meta ignored-meta-keys a)
                 (get-compared-meta ignored-meta-keys b)))

(defn- same-items?
  "Returns true when the seqables `a` and `b` are equal in number and strictly equivalent pairwise."
  [ignored-meta-keys a b]
  (loop [a (seq a)
         b (seq b)]
    (cond
      (nil? a) (nil? b)
      (nil? b) false
      (strict-equiv? ignored-meta-keys (first a) (first b)) (recur (next a) (next b))
      :else false)))

(defn- same-entries?
  "Returns true when the maps `a` and `b` have strictly equivalent keys and values. A key of `a` can
   only be strictly equivalent to the one key of `b` that is `=` to it, so `find` locates the
   candidate."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-entry? [[k v]]
                 (when-let [b-entry (find b k)]
                   (and (strict-equiv? ignored-meta-keys k (key b-entry))
                        (strict-equiv? ignored-meta-keys v (val b-entry)))))
               a)))

(defn- same-members?
  "Returns true when every member of the set `a` is strictly equivalent to the member of the set `b`
   that is `=` to it."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-member? [x]
                 (and (contains? b x)
                      (strict-equiv? ignored-meta-keys x (get b x))))
               a)))

(defn- same-map-kind?
  "Returns true when the maps `a` and `b` are both plain maps, or records of one class."
  [a b]
  (if (instance? IRecord a)
    (identical? (class a) (class b))
    (not (instance? IRecord b))))

(defn- strict-equiv?
  "Returns true when `a` and `b` are strictly equivalent: at every nested level of both, the same
   kind of value (any seq, a vector, a plain map or a record of one class, a set, else one class),
   the same metadata apart from the keys in `ignored-meta-keys`, and equal contents. Other values
   compare by their own `equals`, so a number compares with its class, `-0.0` is not `0.0`, and a
   regex `Pattern` is strictly equivalent only to itself."
  [ignored-meta-keys a b]
  (or (identical? a b)
      (and (same-meta? ignored-meta-keys a b)
           (cond
             (seq? a) (and (seq? b)
                           (same-items? ignored-meta-keys a b))
             (vector? a) (and (vector? b)
                              (= (count a) (count b))
                              (same-items? ignored-meta-keys a b))
             (map? a) (and (map? b)
                           (same-map-kind? a b)
                           (same-entries? ignored-meta-keys a b))
             (set? a) (and (set? b)
                           (same-members? ignored-meta-keys a b))
             :else (and (some? a)
                        (some? b)
                        (identical? (class a) (class b))
                        (.equals ^Object a b))))))

(deftype ExprStrictEquiv [expr ignored-meta-keys ^int hash-code]
  Object
  (equals [_ other]
    (and (instance? ExprStrictEquiv other)
         (= ignored-meta-keys (.-ignored-meta-keys ^ExprStrictEquiv other))
         (strict-equiv? ignored-meta-keys expr (.-expr ^ExprStrictEquiv other))))
  (hashCode [_] hash-code)
  (toString [_] (pr-str expr))

  IHashEq
  (hasheq [_] hash-code))

(defn ->expr-strict-equiv-builder
  "Returns a fn of one expression, or data holding expressions, that wraps it in an
   `ExprStrictEquiv`, equal to another when `strict-equiv?` and hashed by `hash`. Wrapping computes the hash once;
   Clojure collections cache theirs, so wrapping a value again costs little. Wrappers from builders
   with other ignored keys are never equal.

   Options:
   * `:ignored-meta-keys` - the metadata keys a comparison skips, `default-ignored-meta-keys` when
     not given."
  ([]
   (->expr-strict-equiv-builder {}))
  ([{:keys [ignored-meta-keys]
     :or {ignored-meta-keys default-ignored-meta-keys}}]
   (let [ignored-meta-keys (set ignored-meta-keys)]
     (fn ->expr-strict-equiv [expr]
       (ExprStrictEquiv. expr ignored-meta-keys (hash expr))))))

(defn unwrap-expr-strict-equiv
  "Returns the expression, or data holding expressions, that `expr-strict-equiv` wraps."
  [^ExprStrictEquiv expr-strict-equiv]
  (.-expr expr-strict-equiv))

(def ^:private default-expr-strict-equiv-fn
  "The `:expr-strict-equiv-fn` when none is given: wraps a value in an `ExprStrictEquiv` with the
   default ignored metadata keys."
  (->expr-strict-equiv-builder))

(defn get-expr-strict-equiv-fn
  "Returns the `:expr-strict-equiv-fn` of `opts`, or `default-expr-strict-equiv-fn`."
  [opts]
  (:expr-strict-equiv-fn opts default-expr-strict-equiv-fn))

(defn- resolve-precompiled
  "Returns the rule var that holds the precompiled RHS fn, or nil when it is not available.

   A handler whose namespace exists resolves by `resolve` alone, so a missing var costs a map
   lookup. Only a namespace that does not exist yet is loaded from the classpath, by
   `requiring-resolve`, as when a rulebase is restored before its rule namespaces are loaded. A
   namespace that exists without having been loaded by `require`, such as one built from data or
   from class bytes, is not on the classpath: requiring it would search the classpath and throw,
   once for every RHS of every compile."
  [handler]
  (if (some-> handler namespace symbol find-ns)
    (resolve handler)
    (try (requiring-resolve handler) (catch Exception _ nil))))

(def ^:private lhs-eval-ns
  "The namespace each expression without an `:ns`, i.e. every one but an RHS, is eval'd in. It
   refers `clojure.core` and nothing else: an LHS form qualifies every other var it references,
   so it compiles to the same code whatever namespace the compiling thread is in."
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
  "Returns an expression's cache key from the `:hash-expr-fn` option `hash-expr-fn`, as in earlier
   versions."
  [hash-expr-fn _ expr compilation-ctx]
  [(hash-expr-fn expr) (hash-expr-fn compilation-ctx)])

(defn- drop-cache-key
  "Returns `compilation-ctx` without a `:cache-key`. A key from the `:expr-sharing-key-fn` option is
   computed again from the form on every compile, so a stored copy is never read; it would only
   be serialized with each rulebase, and go stale when the key fn changes. This also drops the
   `:cache-key` that a rulebase compiled without the option holds."
  [compilation-ctx _]
  (dissoc compilation-ctx :cache-key))

(defn- store-cache-key
  [compilation-ctx cache-key]
  (cond-> compilation-ctx
    cache-key (assoc :cache-key cache-key)))

(defn- ->expr-cache-fns
  "Returns the fns `compile-exprs` keys expressions in the expression cache with, as a map of:

   * `:cache-key-fn` - a fn of an expression's kind, form and compilation-ctx that returns its key.
   * `:compilation-ctx-fn` - a fn of a compilation-ctx and that key that returns the ctx kept with
     the compiled fn.

   With the `:expr-sharing-key-fn` option, the key is what that fn returns, and the ctx holds no
   `:cache-key`, see `drop-cache-key`. Without it, expressions are keyed as in earlier versions, by
   the `:hash-expr-fn` option, `hash` by default, and the ctx holds the key as `:cache-key`."
  [{:keys [expr-sharing-key-fn hash-expr-fn]
    :or {hash-expr-fn hash}}]
  (if expr-sharing-key-fn
    {:cache-key-fn (partial build-sharing-cache-key expr-sharing-key-fn)
     :compilation-ctx-fn drop-cache-key}
    {:cache-key-fn (partial build-hash-cache-key hash-expr-fn)
     :compilation-ctx-fn store-cache-key}))

(defn- get-handler
  "Returns the symbol naming the var that holds an RHS precompiled, or nil. A deserialized
   `compilation-ctx` holds it as `:handler`; in `clara.rules.compiler/mk-session` it comes from the
   production, e.g. from `defrule`."
  [compilation-ctx]
  (or (:handler compilation-ctx)
      (some-> compilation-ctx :compile-ctx :production :handler)))

(defn- prepare-expr
  "Returns `[:compiled [node-expr-key [fn compilation-ctx]]]` for an expression that needs no eval,
   checked in this order:

   * a read-only session's, which is replaced by `read-only-expr`;
   * an RHS whose `:handler` var resolves, see `resolve-precompiled`, whichever the `expr-cache`.
     The var is used for normal var semantics, and is not cached since it already exists. Its ctx
     keeps the `:handler`, so a serialized rulebase points at the var again;
   * one found in `expr-cache` under its key.

   Else returns `[:prepared prepared-expr]`, `prepared-expr` a map of `:node-expr-key`, `:expr`,
   `:compilation-ctx`, `:cache-key` and `:dedupe-key` for `eval-prepared-exprs`. No key is computed
   for an expression of the first two kinds. `expr-cache-fns` is from `->expr-cache-fns`."
  [{:keys [read-only? read-only-expr expr-cache expr-cache-fns]}
   [node-expr-key [expr compilation-ctx]]]
  (let [{:keys [cache-key-fn compilation-ctx-fn]} expr-cache-fns
        handler (when-not read-only?
                  (get-handler compilation-ctx))
        precompiled (some-> handler resolve-precompiled)
        cache-key (when (and expr-cache
                             (not read-only?)
                             (not precompiled))
                    (cache-key-fn (second node-expr-key) expr compilation-ctx))
        compilation-ctx (cond-> (compilation-ctx-fn compilation-ctx cache-key)
                          precompiled (assoc :handler handler))
        compiled-expr (cond
                        read-only? read-only-expr
                        precompiled precompiled
                        cache-key (cache/lookup expr-cache cache-key))]
    (if compiled-expr
      [:compiled [node-expr-key [compiled-expr compilation-ctx]]]
      [:prepared {:node-expr-key node-expr-key
                  :expr expr
                  :compilation-ctx compilation-ctx
                  :cache-key cache-key
                  :dedupe-key (or cache-key node-expr-key)}])))

(defn- batch-eval-exprs
  "Evals the `:expr` of each of `prepared` as one batch and returns their fns in order, adding each to
   `expr-cache` under its `:cache-key` when that is non-nil. When the batch fails, evals each
   expression on its own with `try-eval-fn`, given the expression and its `:compilation-ctx`, so the
   failing expression is reported with its context."
  [expr-cache try-eval-fn prepared]
  (try
    (mapv (fn cache-compiled-expr [compiled-expr {:keys [cache-key]}]
            (when cache-key
              (cache/miss expr-cache cache-key compiled-expr))
            compiled-expr)
          (eval (mapv :expr prepared))
          prepared)
    (catch Exception e
      ;; Using mapv here rather than map to avoid laziness, otherwise compilation failure might
      ;; fall into the throw below for the wrong reason.
      (mapv (fn [{:keys [expr compilation-ctx]}]
              (try-eval-fn expr compilation-ctx))
            prepared)
      ;; If none of the rules are the issue, it is likely that the
      ;; size of the code trying to be evaluated has exceeded the limit
      ;; set by java.
      (throw (ex-info (str "There was a failure while batch evaling the node expressions, " \newline
                           "but wasn't present when evaling them individually. This likely indicates " \newline
                           "that the method size exceeded the maximum set by the jvm, see the cause for the actual error.")
                      {:compilation-ctxs (mapv :compilation-ctx prepared)}
                      e)))))

(defn- eval-prepared-exprs
  "Evals the `prepared` expressions of one batch, each a map from `prepare-expr`, and returns
   `[node-expr-key [fn compilation-ctx]]` for each. Expressions with equal `:dedupe-key`s are
   eval'd once and share the one fn. A batch looks up all its expressions before it evals any, so
   this is what lets equal keys in one batch share, as equal keys in different batches do through
   the cache, and makes sharing independent of where `:forms-per-eval` cuts the batches."
  [expr-cache try-eval-fn prepared]
  (let [distinct-prepared (->> prepared
                               (group-by :dedupe-key)
                               vals
                               (mapv first))
        dedupe-key->fn (zipmap (mapv :dedupe-key distinct-prepared)
                               (batch-eval-exprs expr-cache try-eval-fn distinct-prepared))]
    (mapv (fn [{:keys [node-expr-key compilation-ctx dedupe-key]}]
            [node-expr-key [(dedupe-key->fn dedupe-key) compilation-ctx]])
          prepared)))

(defn compile-exprs
  "Evals the expressions of `key->expr`, a map of node expression key to `[expr compilation-ctx]`,
   in batches, and returns a map of each key to `[fn compilation-ctx]`.

   An expression found in `expr-cache` under its key is not eval'd again. The key comes from
   `expr-sharing-key-fn` when it is given, else from `hash-expr-fn` as in earlier versions, see
   `->expr-cache-fns`. Expressions with equal keys share one compiled fn, whichever batches they are
   in. With `expr-sharing-key-fn`, an expression whose key is nil is neither looked up nor cached,
   and is eval'd on its own.

   RHS expressions are eval'd in their production's namespace, every other expression in a
   namespace that refers only `clojure.core`.

   Options:
   * `:read-only?` - when true, nothing is eval'd and every expression is replaced by
     `read-only-expr`.
   * `:read-only-expr` - the fn that replaces each expression when `read-only?`.
   * `:try-eval-fn` - a fn of an expression and its compilation-ctx that evals it alone, reporting a
     failure with that context. Used when a batch fails to eval.
   * `:expr-cache` - the cache atom of compiled fns, or nil for none.
   * `:forms-per-eval` - the max number of expressions eval'd together as one batch.
   * `:expr-sharing-key-fn` - optional, see `->expr-cache-fns`.
   * `:hash-expr-fn` - optional, see `->expr-cache-fns`."
  [key->expr {:keys [read-only? read-only-expr try-eval-fn expr-cache forms-per-eval]
              :as options}]
  (let [prepare-opts {:read-only? read-only?
                      :read-only-expr read-only-expr
                      :expr-cache expr-cache
                      :expr-cache-fns (->expr-cache-fns options)}]
    (into (hf/hash-map)
          cat
          ;; Grouping by ns, most expressions will not have a defined ns, only expressions from production nodes.
          ;; These expressions must be evaluated in the ns where they were defined, as they will likely contain code
          ;; that is namespace dependent.
          (for [[nspace ns-expr-group] (sort-by key (group-by (comp :ns second val) key->expr))
                ;; Partitioning the number of forms to be evaluated, Java has a limit to the size of methods if we were
                ;; evaluate all expressions at once it would likely exceed this limit and throw an exception.
                expr-batch (partition-all forms-per-eval ns-expr-group) ;;;; [<node-expr-keys> [<expr> <ctx>]]
                :let [{:keys [compiled prepared]} (group-by first (mapv (partial prepare-expr prepare-opts) expr-batch))
                      next-compiled-exprs (with-bindings (if read-only?
                                                           {}
                                                           {#'*ns* (if nspace
                                                                     (the-ns nspace)
                                                                     lhs-eval-ns)})
                                            (->> prepared
                                                 (mapv second)
                                                 (eval-prepared-exprs expr-cache try-eval-fn)))]]
            (into (mapv second compiled) next-compiled-exprs)))))
