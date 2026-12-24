(ns clara.rules.compiler.expr
  "Rule expressions as data: the ?variables they bind and use, strict equivalence for node sharing,
   and the node expression forms the compiler generates from them.

   `->expr-strict-equiv-builder`, the `ExprStrictEquiv` it wraps values in, and
   `default-ignored-meta-keys` are public: they make the values the `:compile-equiv-fn` option
   of `clara.rules/mk-session` takes. Every other var is marked `^:internal`: it is for internal use
   and may change without notice."
  (:require [clara.rules.engine :as eng]
            [clojure.string :as string])
  (:import [clojure.lang IHashEq Sorted]
           [java.beans PropertyDescriptor]))

(def default-ignored-meta-keys
  "The metadata keys a comparison skips by default: the source position that the reader and
   `clara.rules/defrule` put on forms and conditions, which differs between otherwise identical
   expressions. `:end-line` and `:end-column` are from readers such as `clojure.tools.reader`. See
   `->expr-strict-equiv-builder` for how the rest of the metadata is compared."
  #{:line :column :end-line :end-column :file})

(declare strict-equiv?)

(defn- get-compared-meta
  "Returns the entries of the metadata map `m` that a comparison counts, or nil when there are none."
  [ignored-meta-keys m]
  (when (some? m)
    (-> (reduce dissoc m ignored-meta-keys)
        not-empty)))

(defn- same-meta?
  [ignored-meta-keys a b]
  (let [ma (meta a)
        mb (meta b)]
    ;; Most often both are nil.
    (or (identical? ma mb)
        (strict-equiv? ignored-meta-keys
                       (get-compared-meta ignored-meta-keys ma)
                       (get-compared-meta ignored-meta-keys mb)))))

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

(defn- find-map-candidate-entry
  "Returns the entry of the map `m` whose key is `=` to `k`, or nil. A sorted `m` holds no key that
   its comparator cannot compare with `k`: the comparator throws for one, as `=` does, e.g. for `k`
   of another type than its keys, or nil."
  [m k]
  (try
    (find m k)
    (catch ClassCastException _
      nil)
    (catch NullPointerException _
      nil)))

(def ^:private absent-set-member
  "What `get-set-candidate-member` returns for a member that a set does not hold, since nil can be
   one."
  (Object.))

(defn- get-set-candidate-member
  "Returns the member of the set `s` that is `=` to `x`, or `absent-set-member`. A sorted `s` holds
   no member that its comparator cannot compare with `x`, see `find-map-candidate-entry`."
  [s x]
  (try
    (get s x absent-set-member)
    (catch ClassCastException _
      absent-set-member)
    (catch NullPointerException _
      absent-set-member)))

(defn- same-entries?
  "Returns true when the maps `a` and `b` have strictly equivalent keys and values. A key of `a` can
   only be strictly equivalent to the one key of `b` that is `=` to it, so a lookup finds the
   candidate."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-entry? [[k v]]
                 (when-let [b-entry (find-map-candidate-entry b k)]
                   (and (strict-equiv? ignored-meta-keys k (key b-entry))
                        (strict-equiv? ignored-meta-keys v (val b-entry)))))
               a)))

(defn- same-members?
  "Returns true when every member of the set `a` is strictly equivalent to the member of the set `b`
   that is `=` to it."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-member? [x]
                 (let [b-member (get-set-candidate-member b x)]
                   (and (not (identical? absent-set-member b-member))
                        (strict-equiv? ignored-meta-keys x b-member))))
               a)))

(defn- same-map-kind?
  "Returns true when the maps `a` and `b` are both plain maps, or records of one class."
  [a b]
  (if (record? a)
    (identical? (class a) (class b))
    (not (record? b))))

(defn- same-sort?
  "Returns true when the maps or sets `a` and `b` are both unsorted, or both sorted by `=`
   comparators. A sorted collection orders its contents by its comparator, so it behaves unlike one
   with the same contents sorted otherwise, or unsorted, e.g. as an `:env` value that a condition
   takes the `first` of."
  [a b]
  (if (sorted? a)
    (and (sorted? b)
         ;; clojure.core has no accessor for a sorted collection's comparator.
         (= (Sorted/.comparator a) (Sorted/.comparator b)))
    (not (sorted? b))))

(defn- strict-equiv?
  "Returns true when `a` and `b` are strictly equivalent, as `->expr-strict-equiv-builder` describes,
   with the metadata keys in `ignored-meta-keys` skipped."
  [ignored-meta-keys a b]
  (or (identical? a b)
      (and (same-meta? ignored-meta-keys a b)
           (cond
             (seq? a) (and (seq? b)
                           (same-items? ignored-meta-keys a b))
             (vector? a) (and (vector? b)
                              ;; A map entry is a vector that behaves unlike one, e.g. as an `:env`
                              ;; value passed to `key`, see `same-sort?`.
                              (identical? (map-entry? a) (map-entry? b))
                              (= (count a) (count b))
                              (same-items? ignored-meta-keys a b))
             (map? a) (and (map? b)
                           (same-map-kind? a b)
                           (same-sort? a b)
                           (same-entries? ignored-meta-keys a b))
             (set? a) (and (set? b)
                           (same-sort? a b)
                           (same-members? ignored-meta-keys a b))
             ;; Any other sequential collection, e.g. a `PersistentQueue`, whose `equals` would equate
             ;; it with a vector or a list, and skip the metadata of its items.
             (sequential? a) (and (identical? (class a) (class b))
                                  (same-items? ignored-meta-keys a b))
             ;; Any other value, e.g. a number, by its own `equals`, which within one class keeps
             ;; apart what `=` equates but compiles differently, e.g. `0.0` and `-0.0`, or `1.0M`
             ;; and `1.00M`.
             :else (and (some? a)
                        (some? b)
                        (identical? (class a) (class b))
                        (Object/.equals a b))))))

(deftype ExprStrictEquiv [expr ignored-meta-keys ^int hash-code]
  Object
  (equals [this other]
    (or (identical? this other)
        (and (instance? ExprStrictEquiv other)
             ;; Strictly equivalent values hash alike, so a hash mismatch, as for most values in
             ;; one hash bucket, settles it before a walk.
             (== hash-code (.-hash-code ^ExprStrictEquiv other))
             (= ignored-meta-keys (.-ignored-meta-keys ^ExprStrictEquiv other))
             (strict-equiv? ignored-meta-keys expr (.-expr ^ExprStrictEquiv other)))))
  (hashCode [_] hash-code)
  (toString [_] (pr-str expr))

  IHashEq
  (hasheq [_] hash-code))

(defn ->expr-strict-equiv-builder
  "Returns a `:compile-equiv-fn` that keys by strict equivalence, the default. See
  `clara.rules/mk-session` for what a `:compile-equiv-fn` is called with and returns, and
  `clara.rules.compiler.eval/compile-exprs` for how the keys of expressions are used.

  Clojure's `=` equates expressions that compile differently: `1` and `1N`, `[a b]` and `(a b)`,
  `0.0` and `-0.0`, or a symbol with a type hint and one without. Keying by `=`, e.g. by `:form`
  itself, would share one compiled result between such forms. The returned fn instead wraps the
  map's `:form` in an `ExprStrictEquiv`, ignoring the map's other keys. Java `equals` and Clojure
  `=` compare such wrappers by strict equivalence of what they wrap, and they hash by its `hash`.

  Two values are strictly equivalent when, at every nested level, they are the same kind of value
  (any seq, a vector, a plain map or a record of one class, a set, any other sequential collection
  of one class, else one class), with the same metadata apart from the ignored keys, and equal
  contents. A sorted map or set is strictly equivalent only to one sorted by an `=` comparator, and
  a map entry only to a map entry: unlike the other rules, these are for how a value behaves rather
  than how it compiles, as a node description's `:env` values are passed to its fns as they are. Any
  other value compares by its own `equals`, so a number compares with its class and a regex
  `Pattern` is strictly equivalent only to itself. Strictly equivalent values always hash alike;
  values that only `=` equates may share a hash, and are told apart when compared.

  Metadata is compared as the compiler uses it, not as Clojure `=` does, which skips it entirely.
  After the ignored keys are removed, an empty metadata map counts as no metadata: the compiler
  reads keys such as `:tag` from metadata, and an empty map and nil give it the same answer. Telling
  apart forms that compile alike only loses sharing.

  Wrapping computes the hash once, and Clojure collections cache theirs, so wrapping a value again
  costs little. Wrappers from builders with different ignored keys are never equal.

  Options: * `:ignored-meta-keys` - the metadata keys a comparison skips,
  `default-ignored-meta-keys` when not given."
  ([]
   (->expr-strict-equiv-builder {}))
  ([{:keys [ignored-meta-keys]
     :or {ignored-meta-keys default-ignored-meta-keys}}]
   (let [ignored-meta-keys (set ignored-meta-keys)]
     (fn ->expr-strict-equiv [{:keys [form]}]
       (ExprStrictEquiv. form ignored-meta-keys (hash form))))))

(defn ^:internal unwrap-expr-strict-equiv
  "Returns the expression, or data holding expressions, that `expr-strict-equiv` wraps."
  [^ExprStrictEquiv expr-strict-equiv]
  (.-expr expr-strict-equiv))

(def ^:private default-compile-equiv-fn
  "The `:compile-equiv-fn` when none is given: wraps a `:form` in an `ExprStrictEquiv` with the
   default ignored metadata keys."
  (->expr-strict-equiv-builder))

(defn ^:internal get-compile-equiv-fn
  "Returns the `:compile-equiv-fn` of `opts`, or `default-compile-equiv-fn`."
  [opts]
  (:compile-equiv-fn opts default-compile-equiv-fn))

(defn ^:internal ->sharing-key
  "Returns what `compile-equiv-fn`, a `:compile-equiv-fn`, returns for `form`: the value
   compared to decide what `form` shares with, or nil when it shares with nothing."
  [compile-equiv-fn form]
  (compile-equiv-fn {:form form}))

(defn ^:internal ->keyword-lookup-bindings
  "Returns `let*` bindings, a flat vector, that bind a local for each key of `ks` to its value in
   the map named by the symbol `map-sym`, looked up by keyword invocation, `(:k map-sym)`. The
   local and the lookup take the key's name alone, as `{:keys [...]}` destructuring of
   `(symbol (name k))` did, so a key may be a keyword or a symbol.

   A simple keyword, the usual key, is its own lookup and gives its own symbol, so only other keys
   pay to intern a keyword."
  [map-sym ks]
  (into []
        (mapcat (fn [k]
                  (if (simple-keyword? k)
                    [(symbol k) (list k map-sym)]
                    (let [key-name (name k)]
                      [(symbol key-name) (list (keyword key-name) map-sym)]))))
        ks))

(defn ^:internal ->token-binding-lookups
  "Returns `let*` bindings, a flat vector, that bind a local for each of `binding-keys` to its value
   in the `:bindings` of `?__token__`, or an empty vector when there are none."
  [binding-keys]
  (if (seq binding-keys)
    ;; Built by `list`, not quoted: a quoted list carries this file's `:line` and `:column`
    ;; into every generated form.
    (into ['?__token-bindings__ (list :bindings '?__token__)]
          (->keyword-lookup-bindings '?__token-bindings__ binding-keys))
    []))

(defn- keys-only-destructuring?
  "Returns true when `destructured-fact`, a condition's fact destructuring, is a map of `:keys`, a
   vector of symbols, and optionally `:as`, a simple symbol, and nothing else."
  [destructured-fact]
  (and (map? destructured-fact)
       (vector? (:keys destructured-fact))
       (every? #{:keys :as} (keys destructured-fact))
       (every? symbol? (:keys destructured-fact))
       (or (not (contains? destructured-fact :as))
           (simple-symbol? (:as destructured-fact)))))

(defn- ->fact-destructuring-assignments
  "Returns the fact scope assignments, see `->fact-scope-assignments`, of a condition's fact
   destructuring, `destructured-fact`.

   A map of only `:keys`, a vector of symbols, and optionally `:as` is unrolled: the `:as` local is
   assigned the fact, then each key's local its value under the key, as `clojure.core/destructure`
   binds them, but with no `let` to macroexpand. A key `ns/k` assigns the local `k` the value under
   `:ns/k`, and each local keeps its metadata, such as a type hint. Destructuring a fact assumes it
   is a map: unlike `clojure.core/destructure`, a fact that is a seq is not converted to a map.

   A simple symbol is assigned the fact. Any other `destructured-fact`, or one of only `:keys` when
   the `:unroll-fact-destructuring` of `compile-expr-opts` is false, is a `:destructuring`
   assignment, which gets a `clojure.core/let` of its own, see `->nested-let-forms`.
   `compile-expr-opts` is described at `compile-condition`."
  [destructured-fact {:keys [unroll-fact-destructuring] :as _compile-expr-opts}]
  (cond
    (and unroll-fact-destructuring
         (keys-only-destructuring? destructured-fact))
    (let [{ks :keys as-sym :as} destructured-fact]
      ;; The `:as` local first, so a key's local of the same name shadows it, as in
      ;; `clojure.core/destructure`.
      (into (if as-sym
              [{:target as-sym
                :kind :fact}]
              [])
            (map (fn [k]
                   {:target (if (simple-symbol? k)
                              k
                              (with-meta (symbol (name k)) (meta k)))
                    :kind :key-lookup
                    :fact-key (keyword (namespace k) (name k))}))
            ks))

    (simple-symbol? destructured-fact)
    [{:target destructured-fact
      :kind :fact}]

    :else
    [{:target destructured-fact
      :kind :destructuring}]))

(defn- ->fact-scope-bindings
  "Returns the `let*` bindings, a flat vector of targets and inits, of `fact-scope-assignments`, see
   `->fact-scope-assignments`, in order."
  [fact-scope-assignments]
  (into []
        (mapcat (fn [{:keys [target kind fact-key accessor]}]
                  [target (case kind
                            (:fact :destructuring) '?__fact__
                            :key-lookup (list fact-key '?__fact__)
                            :field-accessor (list accessor '?__fact__))]))
        fact-scope-assignments))

(defn ^:internal ->fact-destructuring-bindings
  "Returns `let*` bindings, a flat vector, that bind a condition's fact destructuring,
   `destructured-fact`, to the fact `?__fact__`, see `->fact-destructuring-assignments`. For
   example, `{:keys [a ns/b] :as f}` gives `[f ?__fact__ a (:a ?__fact__) b (:ns/b ?__fact__)]`.
   `compile-expr-opts` is described at `compile-condition`."
  [destructured-fact compile-expr-opts]
  (->fact-scope-bindings (->fact-destructuring-assignments destructured-fact compile-expr-opts)))

(defn ^:internal ->nested-let-forms
  "Returns `body` inside nested lets that bind `bindings`, a flat vector of targets and inits, in
   order. Each run of pairs whose targets are simple symbols becomes one `let*`. Any other target,
   such as a condition's `:args` destructuring that `->fact-destructuring-bindings` does not
   unroll, keeps a `clojure.core/let` of its own. Returns `body`
   alone when there are no bindings."
  [bindings body]
  (let [simple-target? (comp simple-symbol? first)]
    (->> bindings
         (partition 2)
         (partition-by simple-target?)
         reverse
         (reduce (fn wrap-in-let [inner pairs]
                   (list (if (simple-target? (first pairs)) 'let* `let)
                         (into [] cat pairs)
                         inner))
                 body))))

(defn ^:internal is-variable?
  "Returns true if the given expression is a variable (a symbol prefixed by ?)"
  [expr]
  (and (symbol? expr)
       (.startsWith (name expr) "?")))

(defn- get-field-accessors
  "Given a clojure.lang.IRecord subclass, returns a map of field name to a
   symbol representing the function used to access it."
  [cls]
  (into {}
        (for [field-name (clojure.lang.Reflector/invokeStaticMethod ^Class cls
                                                                    "getBasis"
                                                                    ^Object/1 (make-array Object 0))]
          ;; Do not preserve the metadata on the field names returned from
          ;; IRecord.getBasis() since it may not be safe to eval this metadata
          ;; in other contexts.  This mostly applies to :tag metadata that may
          ;; be unqualified class names symbols at this point.
          [(with-meta field-name {}) (symbol (str ".-" field-name))])))

(defn- get-bean-accessors
  "Returns a map of bean property name to a symbol representing the function used to access it."
  [cls]
  (into {}
        ;; Iterate through the bean properties, returning tuples and the corresponding methods.
        (for [^PropertyDescriptor property (seq (.. java.beans.Introspector
                                                    (getBeanInfo cls)
                                                    (getPropertyDescriptors)))
              :let [read-method (.getReadMethod property)]
              ;; In the event that there the class has an indexed property without a basic accessor we will simply skip
              ;; the accessor as we will not know how to retrieve the value. see https://github.com/cerner/clara-rules/issues/446
              :when read-method]
          [(symbol (string/replace (.getName property) #"_" "-")) ; Replace underscore with idiomatic dash.
           (symbol (str "." (.getName read-method)))])))

(defn- effective-type*
  [type]
  (if (symbol? type)
    (clojure.lang.RT/classForName ^String (name type))
    type))

(def ^:internal effective-type
  "Returns the class a fact type symbol names, else the type. Memoized."
  (memoize effective-type*))

(defn- get-fields*
  "Returns a map of field name to a symbol representing the function used to access it."
  [type]
  (let [type (effective-type type)]
    (cond
      (isa? type clojure.lang.IRecord) (get-field-accessors type)
      (class? type) (get-bean-accessors type) ; Treat unrecognized classes as beans.
      :else [])))

(def ^:internal get-fields
  "Returns a map of a fact type's field names to their accessor symbols. Memoized."
  (memoize get-fields*))

(defn ^:internal equality-expression? [expression]
  (let [qualify-when-sym #(when-let [resolved (and (symbol? %)
                                                   (resolve %))]
                            (and (var? resolved)
                                 (symbol (-> resolved meta :ns ns-name name)
                                         (-> resolved meta :name name))))
        op (first expression)]
    ;; Check for unqualified = or == to support original Clara unification
    ;; syntax where clojure.core/== was supposed to be excluded explicitly.
    (boolean (or (#{'= '== 'clojure.core/= 'clojure.core/==} op)
                 (#{'clojure.core/= 'clojure.core/==} (qualify-when-sym op))))))

(defn- ->constraint-new-variable-bindings
  "Returns `{:variables :values}` when `constraint` is an equality, see `equality-expression?`, with
  ?variables not in `bound-variables`: `:variables` the set of those variables, and `:values` a
  vector of its other args, in order. Else nil.

  A ?variable already in `bound-variables` is left in `:values`, like any other arg, eg. with `?x`
  bound:

  `(= ?y ?x v)` returns: `{:variables #{?y} :values [?x v]}`

  `:values` is empty when the equality has no other args. See `->analyzed-constraints` for how a
  constraint is analyzed from it."
  [constraint bound-variables]
  (when (equality-expression? constraint)
    (let [variables (into #{}
                          (filter (fn [item]
                                    (and (is-variable? item)
                                         (not (bound-variables item)))))
                          constraint)]
      (when (seq variables)
        {:variables variables
         :values (into [] (remove variables) (rest constraint))}))))

(defn- ->analyzed-constraints
  "Returns a vector of a map for each of `constraints`, in order, with the constraint as
   `:constraint`, and what `compile-constraints` compiles it from:

   * `:new-variables` - the set of ?variables it binds, see `->constraint-new-variable-bindings`,
     empty when it binds none, so it is a check.
   * `:values` - the values it binds them to, see `->constraint-new-variable-bindings`, empty when
     it binds none.
   * `:fact-scope-assignment` - when it has one value, the assignment of `fact-scope-assignments`,
     see `->fact-scope-assignments`, that binds that value, if any. Absent when the value is
     anything else, such as an env key, a literal or a call.

   `bound-variables` are the variables bound before the first constraint, such as a join's ancestor
   bindings. The constraints after one only compare the variables it binds, and do not bind them
   again, see https://github.com/cerner/clara-rules/issues/417"
  [{:keys [constraints fact-scope-assignments bound-variables]}]
  (let [;; The symbols a `:destructuring` assignment binds are not known, so it may shadow any
        ;; assigned before it.
        target->assignment (reduce (fn add-assignment [acc {:keys [target kind] :as assignment}]
                                     (if (= :destructuring kind)
                                       {}
                                       (assoc acc target assignment)))
                                   {}
                                   fact-scope-assignments)
        analyze-constraint
        (fn analyze-constraint [{:keys [bound-variables] :as acc} constraint]
          (let [{:keys [variables values]} (->constraint-new-variable-bindings constraint
                                                                               bound-variables)
                fact-scope-assignment (when (= 1 (count values))
                                        (get target->assignment (first values)))
                analyzed-constraint (cond-> {:constraint constraint
                                             :new-variables (or variables #{})
                                             :values (or values [])}
                                      fact-scope-assignment
                                      (assoc :fact-scope-assignment fact-scope-assignment))]
            (-> acc
                (update :bound-variables into variables)
                (update :analyzed-constraints conj analyzed-constraint))))]
    (:analyzed-constraints (reduce analyze-constraint
                                   {:bound-variables bound-variables
                                    :analyzed-constraints []}
                                   constraints))))

(defn- compile-constraints
  "Returns the form that checks `analyzed-constraints`, a condition's constraints, see
   `->analyzed-constraints`, in order, and returns `?__bindings__` with the variables they bind, or
   nil when one fails.

   * A constraint with new variables binds each of them to its first value, and is a check that its
     values are equal when it has more than one. It throws when it has no value, e.g. `(= ?a ?b)`
     with neither bound.
   * Any other constraint is a check that it is truthy. An empty constraint is skipped."
  [analyzed-constraints]
  (if (empty? analyzed-constraints)
    '?__bindings__
    (let [[{:keys [constraint new-variables values]} & rest-constraints] analyzed-constraints
          compiled-rest (compile-constraints rest-constraints)]

      (when (and (seq new-variables)
                 (empty? values))
        (throw (ex-info (format "Malformed variable binding for %s. No associated value."
                                new-variables)
                        {:variables (map keyword new-variables)})))

      (cond
        (seq new-variables)
        ;; Each variable is bound to the first value. Any other values are then checked equal to
        ;; it, so which value is bound does not matter: (= ?x value-1 value-2) binds ?x to
        ;; value-1, and checks that value-1 and value-2 are equal.
        ;;
        ;; Every target is a simple symbol, so `let*`, which skips macroexpansion.
        (let [first-value (first values)]
          `(let* [~@(mapcat (fn [variable] [variable first-value]) new-variables)
                  ;; Shadows ?__bindings__ with the variables bound here added.
                  ~'?__bindings__ (assoc ~'?__bindings__
                                         ~@(mapcat (juxt keyword identity) new-variables))]
             ~(if (> (count values) 1)
                `(if ~(cons '= values) ~compiled-rest nil)
                compiled-rest)))

        ;; An empty constraint checks nothing.
        (empty? constraint)
        compiled-rest

        ;; It binds no variable, so it is a check that it is truthy. That includes an equality
        ;; whose variables are all bound already, which compares them.
        :else
        `(if ~constraint ~compiled-rest nil)))))

(defn- reduce-leaves
  "Reduces `f` over the leaves of `form`, every value at any depth within it that is not a
   collection, in the order `(tree-seq coll? seq form)` visits them. `form` itself is its only leaf
   when it is not a collection.

   The compiler walks every constraint and RHS several times per build. A walk by `tree-seq` and
   `filter` allocates a lazy seq at each step and costs several times as much."
  [f init form]
  (if (coll? form)
    (reduce (fn reduce-leaves-of-item [acc item]
              (reduce-leaves f acc item))
            init
            ;; By its seq, so the order is the one `tree-seq` takes.
            (seq form))
    (f init form)))

(defn ^:internal flatten-expression
  "Returns the leaves of `expression` as a seq, see `reduce-leaves`. Realized."
  [expression]
  (->> expression
       (reduce-leaves conj! (transient []))
       persistent!
       sequence))

(defn ^:internal variables-as-keywords
  "Returns the set of the ?variables in `expression`, as keywords."
  [expression]
  (->> expression
       (reduce-leaves (fn add-variable [variables leaf]
                        (if (is-variable? leaf)
                          (conj! variables (keyword leaf))
                          variables))
                      (transient #{}))
       persistent!))

(defn ^:internal field-name->accessors-used
  "Returns the entries of `get-fields` for `type` whose field names `constraints` use."
  [type constraints]
  (let [field-name->accessor (get-fields type)]
    ;; A type with no fields, such as a keyword type, needs no walk.
    (if (empty? field-name->accessor)
      {}
      (let [fields-used (->> constraints
                             (reduce-leaves (fn add-field [fields-used leaf]
                                              (if (contains? field-name->accessor leaf)
                                                (conj! fields-used leaf)
                                                fields-used))
                                            (transient #{}))
                             persistent!)]
        ;; In `field-name->accessor`'s order, which sets the order of the bindings generated forms
        ;; make.
        (into {}
              (filter (comp fields-used key))
              field-name->accessor)))))

(defn- add-meta
  "Helper function to add metadata."
  [fact-symbol fact-type]
  (let [fact-type (if (symbol? fact-type)
                    (try
                      (resolve fact-type)
                      (catch Exception _e
                        ;; We shouldn't have to worry about exceptions being thrown here according
                        ;; to `resolve`s docs.
                        ;; However, due to http://dev.clojure.org/jira/browse/CLJ-1403 being open
                        ;; still, it is safer to catch any exceptions thrown.
                        fact-type))
                    fact-type)]
    (if (class? fact-type)
      (->> (Class/.getName fact-type)
           symbol
           (vary-meta fact-symbol assoc :tag))
      fact-symbol)))

(defn ^:internal mk-node-fn-name
  "Returns the name of a generated node fn: the abbreviation of `node-type` and `fn-type`, e.g.
   `AN-AE`. Throws for an unknown `node-type`."
  [node-type node-id fn-type]
  (if-let [abbreviated-node-type (get eng/node-type->abbreviated-type node-type)]
    (symbol (str abbreviated-node-type "-" fn-type))
    (throw (ex-info "Unrecognized node type"
                    {:node-type node-type
                     :node-id node-id
                     :fn-type fn-type}))))

(defn- ->fact-scope-assignments
  "Returns the fact scope assignments of a condition: a vector of what binds each name in scope for
   its `constraints` from its fact `?__fact__`, in order. Each is a map of `:target`, the symbol or
   destructuring form it binds, and `:kind`, how:

   * `:fact` - the target is bound to the fact itself, such as an `:as` local, a symbol `:args`, or
     `this`.
   * `:key-lookup` - the target is bound to the fact's value under `:fact-key`, such as an
     unrolled `{:keys [k]}`.
   * `:field-accessor` - the target is bound to a field of the fact by `:accessor`, a record field
     or bean property accessor.
   * `:destructuring` - the target is a destructuring form, bound to the fact by
     `clojure.core/let`.

   With `destructured-fact`, the condition's first `:args`, see `->fact-destructuring-assignments`.
   Else `this` is bound to the fact, and each field of the fact type `type` that the constraints use
   by its accessor. See `->fact-scope-bindings` for the `let*` bindings."
  [{:keys [type destructured-fact constraints]} compile-expr-opts]
  (if destructured-fact
    (->fact-destructuring-assignments destructured-fact compile-expr-opts)
    (into [{:target 'this
            :kind :fact}]
          (map (fn [[field-name accessor]]
                 {:target field-name
                  :kind :field-accessor
                  :accessor accessor}))
          (field-name->accessors-used type constraints))))

(defn- ->alpha-condition-analysis
  "Returns the analysis of an alpha node's condition, which both its form and its expr spec are
   built from: its `:fact-scope-assignments`, see `->fact-scope-assignments`, and its
   `:analyzed-constraints`, see `->analyzed-constraints`. Takes the condition as `compile-condition`
   does."
  [{:keys [constraints] :as condition-args} compile-expr-opts]
  (let [fact-scope-assignments (->fact-scope-assignments condition-args compile-expr-opts)]
    {:fact-scope-assignments fact-scope-assignments
     :analyzed-constraints (->analyzed-constraints {:constraints constraints
                                                    :fact-scope-assignments fact-scope-assignments
                                                    :bound-variables #{}})}))

(defn- alpha-condition-analysis->form
  "Returns the form of an alpha node's condition fn from `condition-args` and its analysis, see
   `->alpha-condition-analysis` and `compile-condition`."
  [{:keys [type node-id result-binding env]}
   {:keys [fact-scope-assignments analyzed-constraints]}]
  (let [;; Initial bindings used in the return of the compiled condition expresion.
        initial-bindings (if result-binding {result-binding '?__fact__} {})
        fn-name (mk-node-fn-name "AlphaNode" node-id "AE")]
    `(fn* ~fn-name [~(add-meta '?__fact__ type)
                    ~'?__env__]
          ~(->nested-let-forms (-> (->keyword-lookup-bindings '?__env__ (keys env))
                                   (into (->fact-scope-bindings fact-scope-assignments))
                                   (conj '?__bindings__ initial-bindings))
                               (compile-constraints analyzed-constraints)))))

(defn ^:internal compile-condition
  "Returns the form of an alpha node's condition fn, of the fact and the env. The fn returns the
   bindings that `constraints` make, with the fact under `result-binding` when given, or nil when
   the fact fails a constraint.

   * `:type` - the condition's fact type.
   * `:node-id` - the alpha node's id.
   * `:destructured-fact` - the condition's first `:args`, optional, see
     `->fact-scope-assignments`.
   * `:constraints` - the condition's constraints.
   * `:result-binding` - the variable the condition binds the fact to, optional.
   * `:env` - the production's env, whose keys are bound by name.

   `compile-expr-opts`, which every generator takes, is the map of options that decide how forms are
   generated, rather than what they compute:

   * `:unroll-fact-destructuring` - see `->fact-destructuring-assignments`, and
     `->fact-lookup-bindings-spec`."
  [condition-args compile-expr-opts]
  (alpha-condition-analysis->form condition-args
                                  (->alpha-condition-analysis condition-args compile-expr-opts)))

(def ^:private max-fact-lookup-bindings
  "The most bindings a `:fact-lookup-bindings` expr spec holds, see `->fact-lookup-bindings-fn`: the
   most entries a map literal builds as an array map. Past that, it builds a hash map, which is no
   faster than the generated form."
  8)

(defn- ->fact-lookup-binding
  "Returns `[variable fact-scope-assignment]` when `analyzed-constraint`, see
   `->analyzed-constraints`, does nothing but bind one new ?variable to the fact or to the fact's
   value under a key, e.g. `(= ?v v)`, else nil."
  [{:keys [new-variables values fact-scope-assignment]}]
  (when (and (= 1 (count new-variables))
             (= 1 (count values))
             (contains? #{:fact :key-lookup} (:kind fact-scope-assignment)))
    [(first new-variables) fact-scope-assignment]))

(defn- alpha-condition-analysis->fact-lookup-bindings-spec
  "Returns the `:fact-lookup-bindings` expr spec of an alpha node's condition from `condition-args`
   and its analysis, see `->alpha-condition-analysis` and `->fact-lookup-bindings-spec`, or nil."
  [{:keys [result-binding]} {:keys [analyzed-constraints]}]
  (let [;; The generated form binds a constraint's variable over the fact binding's, so a
        ;; constraint that binds that variable has no spec.
        result-variable (some-> result-binding name symbol)
        ;; A `:destructuring` assignment needs no check of its own. Its symbols are not known, so no
        ;; constraint has a `:fact-scope-assignment`, and any constraint has no spec. With no
        ;; constraints, nothing uses its symbols, so the spec skips it.
        add-fact-lookup-binding
        (fn add-fact-lookup-binding [acc analyzed-constraint]
          (let [[variable {:keys [kind fact-key]}] (->fact-lookup-binding analyzed-constraint)]
            (if (and variable
                     (not= result-variable variable))
              (let [variable-key (keyword variable)]
                (if (= :fact kind)
                  (update acc :fact-bindings conj variable-key)
                  (update acc :lookup-bindings conj [variable-key fact-key])))
              (reduced nil))))
        spec-bindings (reduce add-fact-lookup-binding
                              {:fact-bindings (if result-binding [result-binding] [])
                               :lookup-bindings []}
                              analyzed-constraints)]
    (when (and spec-bindings
               (<= (+ (count (:fact-bindings spec-bindings))
                      (count (:lookup-bindings spec-bindings)))
                   max-fact-lookup-bindings))
      (into {:clara.rules.compiler/expr-spec :fact-lookup-bindings} spec-bindings))))

(defn ^:internal ->fact-lookup-bindings-spec
  "Returns the `:fact-lookup-bindings` expr spec, see `clara.rules.schema/expr-spec?`, of an alpha
   node's condition when its fn only binds variables, so it needs no eval, else nil. Takes the
   condition as `compile-condition` does, and is read from the same analysis, see
   `->alpha-condition-analysis`, so the spec describes the fn the form would. See
   `->fact-lookup-bindings-fn`.

   A condition qualifies when each of its constraints binds one new ?variable to one value that a
   fact scope assignment binds to the fact or to the fact's value under a key, such as `(= ?v v)`,
   and it binds no more than `max-fact-lookup-bindings` variables, its fact binding included. For
   example:

   * `[:a]`, `[?a <- :a]`, or any other condition with no constraints, such as `[:a [[x y]]]`,
     qualify, for any `compile-expr-opts`. Its fact destructuring binds nothing that is used.
   * `[:a [{:keys [v]}] (= ?v v)]` qualifies only when the `:unroll-fact-destructuring` of
     `compile-expr-opts` is true. Else its destructuring is a `:destructuring` assignment, whose
     symbols are not known.
   * `[:a [{:keys [v]}] (= ?v v) (pos? v)]` does not, since `(pos? v)` is a check.
   * `[:a [{:keys [v]}] (= ?v limit)]` does not, since `limit`, e.g. an env key, is not bound by a
     fact scope assignment.
   * `[Rec (= ?f f)]` does not, since a record field `f` is bound by its accessor.

   `compile-expr-opts` is described at `compile-condition`."
  [condition-args compile-expr-opts]
  (alpha-condition-analysis->fact-lookup-bindings-spec
   condition-args
   (->alpha-condition-analysis condition-args compile-expr-opts)))

(defn ^:internal ->alpha-node-expr
  "Returns the node expression of an alpha node's condition: its expr spec when it has one, see
   `->fact-lookup-bindings-spec`, else its form, see `compile-condition`. The condition is analyzed
   once for both. Takes the condition as `compile-condition` does."
  [condition-args compile-expr-opts]
  (let [analysis (->alpha-condition-analysis condition-args compile-expr-opts)]
    (or (alpha-condition-analysis->fact-lookup-bindings-spec condition-args analysis)
        (alpha-condition-analysis->form condition-args analysis))))

(defn ^:internal ->fact-lookup-bindings-fn
  "Returns the alpha node fn, of a fact and the env, that the `:fact-lookup-bindings` expr spec
   `expr-spec` describes. The fn returns a map of each variable of `:fact-bindings`, a vector of
   variable keywords, to the fact, and of each variable of `:lookup-bindings`, a vector of
   `[variable-keyword key]`, to the fact's value under `key`, looked up by invoking the keyword.
   It never returns nil, since the condition has no test.

   The variables must be distinct and no more than `max-fact-lookup-bindings`. Each count gets a
   fn of its own that builds its map as a literal, with no loop. Each fn's name starts with the
   `AN-AE` of the alpha node fn forms that `compile-condition` generates, so stack traces name the
   node type as they do for a generated form."
  [{:keys [fact-bindings lookup-bindings] :as expr-spec}]
  (let [entries (into (mapv (fn [variable-key] [variable-key identity]) fact-bindings)
                      lookup-bindings)
        entry-count (count entries)
        [[v1 k1] [v2 k2] [v3 k3] [v4 k4] [v5 k5] [v6 k6] [v7 k7] [v8 k8]] entries]
    (when-not (and (<= entry-count max-fact-lookup-bindings)
                   (= entry-count (count (into #{} (map first) entries))))
      (throw (ex-info (format "A :fact-lookup-bindings expr spec must bind at most %d distinct variables."
                              max-fact-lookup-bindings)
                      {:expr-spec expr-spec})))
    (case entry-count
      0 (fn AN-AE-fact-lookup-bindings-0 [_fact _env]
          {})
      1 (fn AN-AE-fact-lookup-bindings-1 [fact _env]
          {v1 (k1 fact)})
      2 (fn AN-AE-fact-lookup-bindings-2 [fact _env]
          {v1 (k1 fact) v2 (k2 fact)})
      3 (fn AN-AE-fact-lookup-bindings-3 [fact _env]
          {v1 (k1 fact) v2 (k2 fact) v3 (k3 fact)})
      4 (fn AN-AE-fact-lookup-bindings-4 [fact _env]
          {v1 (k1 fact) v2 (k2 fact) v3 (k3 fact) v4 (k4 fact)})
      5 (fn AN-AE-fact-lookup-bindings-5 [fact _env]
          {v1 (k1 fact) v2 (k2 fact) v3 (k3 fact) v4 (k4 fact) v5 (k5 fact)})
      6 (fn AN-AE-fact-lookup-bindings-6 [fact _env]
          {v1 (k1 fact) v2 (k2 fact) v3 (k3 fact) v4 (k4 fact) v5 (k5 fact) v6 (k6 fact)})
      7 (fn AN-AE-fact-lookup-bindings-7 [fact _env]
          {v1 (k1 fact) v2 (k2 fact) v3 (k3 fact) v4 (k4 fact) v5 (k5 fact) v6 (k6 fact)
           v7 (k7 fact)})
      8 (fn AN-AE-fact-lookup-bindings-8 [fact _env]
          {v1 (k1 fact) v2 (k2 fact) v3 (k3 fact) v4 (k4 fact) v5 (k5 fact) v6 (k6 fact)
           v7 (k7 fact) v8 (k8 fact)}))))

(defn ^:internal compile-test
  "Returns the form of a test node's fn, of a token and the env. The fn returns whether every one of
   `constraints` holds, with the token's bindings that they use and the env's keys bound by name. A
   binding shadows an env key of the same name.

   * `:node-id` - the test node's id.
   * `:constraints` - the test condition's constraints.
   * `:env` - the production's env.

   `compile-expr-opts` is described at `compile-condition`."
  [{:keys [node-id constraints env]} _compile-expr-opts]
  (let [binding-keys (variables-as-keywords constraints)
        fn-name (mk-node-fn-name "TestNode" node-id "TE")]
    ;; exceedingly unlikely that we'd have a test node without bound variables to be tested,
    ;; however since the contract is that of arbitrary clojure there is nothing preventing users
    ;; from defining tests that look outside the Session here. In such event, those without bound variables,
    ;; we can avoid the bindings entirely.
    ;; The env is bound before the token's bindings, so a binding shadows an env key of its name.
    `(fn* ~fn-name [~'?__token__ ~'?__env__]
          ~(->nested-let-forms (into (->keyword-lookup-bindings '?__env__ (keys env))
                                     (->token-binding-lookups binding-keys))
                               `(and ~@constraints)))))

(defn ^:internal compile-action
  "Returns the form of an RHS fn, `(fn* action-name [?__token__ ?__env__] body)`. The body runs
   `rhs` with the token's bindings in `binding-keys` that `rhs` uses, and the env's keys, bound by
   name. An env key shadows a binding of the same name.

   `clara.rules/defrule` splices the params and body into an arity of the rule's var, so that shape
   is relied on.

   * `:action-name` - the fn's name.
   * `:binding-keys` - the variables, as keywords, that the production's LHS binds.
   * `:rhs` - the production's RHS form.
   * `:env` - the production's env.

   `compile-expr-opts` is described at `compile-condition`."
  [{:keys [action-name binding-keys rhs env]} _compile-expr-opts]
  (let [;; Avoid creating let bindings in the compile code that aren't actually used in the body.
        ;; The bindings only exist in the scope of the RHS body, not in any code called by it,
        ;; so this scanning strategy will detect all possible uses of binding variables in the RHS.
        ;; Note that some strategies with macros could introduce bindings, but these aren't something
        ;; we're trying to support.  If necessary a user could macroexpand their RHS code manually before
        ;; providing it to Clara.
        rhs-bindings-used (variables-as-keywords rhs)
        token-binding-keys (sequence
                            (filter rhs-bindings-used)
                            binding-keys)]
    ;; similar to test nodes, nothing in the contract of an RHS enforces that bound variables must be used.
    ;; similarly we will not bind anything in this event, and thus the let block would be superfluous.
    ;; The token's bindings are bound before the env, so an env key shadows a binding of its name, as
    ;; when both were destructured in the fn's params in that order.
    `(fn* ~action-name [~'?__token__ ~'?__env__]
          ~(->nested-let-forms (into (->token-binding-lookups token-binding-keys)
                                     (->keyword-lookup-bindings '?__env__ (keys env)))
                               rhs))))

(defn ^:internal compile-accum
  "Returns the form of the fn that builds an accumulator node's accumulator. The fn takes the env
   and returns the value of the `accum` expression, with the env's keys bound by name.

   * `:node-id` - the accumulator node's id.
   * `:node-type` - the node's type, a key of `eng/node-type->abbreviated-type`.
   * `:accum` - the accumulator expression.
   * `:env` - the production's env.

   `compile-expr-opts` is described at `compile-condition`."
  [{:keys [node-id node-type accum env]} _compile-expr-opts]
  (let [;; AccE will stand for AccumExpr
        fn-name (mk-node-fn-name node-type node-id "AccE")]
    `(fn* ~fn-name [~'?__env__]
          ~(->nested-let-forms (->keyword-lookup-bindings '?__env__ (keys env))
                               accum))))

(defn ^:internal compile-join-filter
  "Returns the form of a join filter fn, a predicate that is truthy when a fact unifies with a token.
   The fn takes a token from the parent node, the fact, a map of bindings from the fact, typically
   computed on the alpha side, and the env.

   * `:type` - the joined condition's fact type.
   * `:node-id` - the node's id.
   * `:node-type` - the node's type, a key of `eng/node-type->abbreviated-type`.
   * `:destructured-fact` - the joined condition's first `:args`, optional, see
     `->fact-scope-assignments`.
   * `:constraints` - the constraints that unify the fact with the token.
   * `:ancestor-bindings` - the variables the token already binds, which the constraints only
     check for equality.
   * `:element-bindings` - the variables the fact's bindings hold.
   * `:env` - the production's env.

   `compile-expr-opts` is described at `compile-condition`."
  [{:keys [type node-id node-type constraints ancestor-bindings element-bindings env]
    :as join-filter-args}
   compile-expr-opts]
  (let [fact-scope-assignments (->fact-scope-assignments join-filter-args compile-expr-opts)

        ;; Get the bindings used in the join filter expression that are pulled from
        ;; the token. This is simply the bindings in the constraints with the newly
        ;; created element bindings for this condition removed.
        token-binding-keys (remove element-bindings (variables-as-keywords constraints))

        equality-only-variables (into #{} (for [binding ancestor-bindings]
                                            (symbol (name (keyword binding)))))

        ;; JFE will stand for JoinFilterExpr
        fn-name (mk-node-fn-name node-type node-id "JFE")]
    ;; We should always have some form of bound variables here, however in the event that we ever didn't
    ;; there would be no need to generate non-existent bindings.
    `(fn* ~fn-name
          [~'?__token__
           ~(add-meta '?__fact__ type)
           ~'?__element-bindings__
           ~'?__env__]
          ~(->nested-let-forms (-> (->keyword-lookup-bindings '?__env__ (keys env))
                                   (into (->fact-scope-bindings fact-scope-assignments))
                                   (into (->keyword-lookup-bindings '?__element-bindings__ element-bindings))
                                   (into (->token-binding-lookups token-binding-keys))
                                   (conj '?__bindings__ {}))
                               (compile-constraints
                                (->analyzed-constraints {:constraints constraints
                                                         :fact-scope-assignments fact-scope-assignments
                                                         :bound-variables equality-only-variables}))))))
