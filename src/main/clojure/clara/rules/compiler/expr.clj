(ns clara.rules.compiler.expr
  "Rule expressions as data: the ?variables they bind and use, strict equivalence for node sharing,
   and the node expression forms the compiler generates from them.

   `->expr-strict-equiv-builder`, the `ExprStrictEquiv` it wraps values in, and
   `default-ignored-meta-keys` are public: they make the values the `:expr-strict-equiv-fn` option
   of `clara.rules/mk-session` takes. Every other var is marked `^:internal`: it is for internal use
   and may change without notice."
  (:require [clara.rules.engine :as eng]
            [clojure.string :as string])
  (:import [clojure.lang IHashEq Sorted]
           [java.beans PropertyDescriptor]))

(def default-ignored-meta-keys
  "The metadata keys a comparison skips by default: the source position that the reader and
   `clara.rules/defrule` put on forms and conditions, which differs between otherwise identical
   expressions. `:end-line` and `:end-column` are from readers such as `clojure.tools.reader`."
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
                              (= (count a) (count b))
                              (same-items? ignored-meta-keys a b))
             (map? a) (and (map? b)
                           (same-map-kind? a b)
                           (same-sort? a b)
                           (same-entries? ignored-meta-keys a b))
             (set? a) (and (set? b)
                           (same-sort? a b)
                           (same-members? ignored-meta-keys a b))
             :else (and (some? a)
                        (some? b)
                        (identical? (class a) (class b))
                        (.equals ^Object a b))))))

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
  "Returns a fn that wraps a value, an expression or data holding expressions such as a network node
   description, in an `ExprStrictEquiv`. Java `equals` and Clojure `=` compare such wrappers by
   strict equivalence of what they wrap, and they hash by its `hash`. The fn is a value for the
   `:expr-strict-equiv-fn` option of `clara.rules/mk-session`.

   Clojure's `=` equates expressions that compile differently: `1` and `1N`, `[a b]` and `(a b)`,
   `0.0` and `-0.0`, or a symbol with a type hint and one without. Two values are strictly
   equivalent when, at every nested level, they are the same kind of value (any seq, a vector, a
   plain map or a record of one class, a set, else one class), with the same metadata apart from the
   ignored keys, and equal contents. A sorted map or set is strictly equivalent only to one sorted by
   an `=` comparator: unlike the other rules, this is for how a value behaves rather than how it
   compiles, as a node description's `:env` values are passed to its fns as they are. Any other
   value compares by its own `equals`, so a number
   compares with its class and a regex `Pattern` is strictly equivalent only to itself. Strictly
   equivalent values always hash alike; values that only `=` equates may share a hash, and are told
   apart when compared.

   Wrapping computes the hash once, and Clojure collections cache theirs, so wrapping a value again
   costs little. Wrappers from builders with different ignored keys are never equal.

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

(defn ^:internal unwrap-expr-strict-equiv
  "Returns the expression, or data holding expressions, that `expr-strict-equiv` wraps."
  [^ExprStrictEquiv expr-strict-equiv]
  (.-expr expr-strict-equiv))

(def ^:private default-expr-strict-equiv-fn
  "The `:expr-strict-equiv-fn` when none is given: wraps a value in an `ExprStrictEquiv` with the
   default ignored metadata keys."
  (->expr-strict-equiv-builder))

(defn ^:internal get-expr-strict-equiv-fn
  "Returns the `:expr-strict-equiv-fn` of `opts`, or `default-expr-strict-equiv-fn`."
  [opts]
  (:expr-strict-equiv-fn opts default-expr-strict-equiv-fn))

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

(defn ^:internal ->fact-destructuring-bindings
  "Returns `let*` bindings, a flat vector, that bind a condition's fact destructuring,
   `destructured-fact`, to the fact `?__fact__`.

   A map of only `:keys`, a vector of symbols, and optionally `:as` binds the `:as` local to the
   fact, then each key's local to its value looked up by keyword, as `clojure.core/destructure`
   binds them, but with no `let` to macroexpand. A key `ns/k` binds the local `k` to
   `(:ns/k ?__fact__)`, and each local keeps its metadata, such as a type hint. Destructuring a fact
   assumes it is a map: unlike `clojure.core/destructure`, a fact that is a seq is not converted to
   a map.

   Any other `destructured-fact`, or any at all when the `:unroll-fact-destructuring` of
   `compile-expr-opts` is false, is bound as it is, so it gets a `clojure.core/let` of its own, see
   `->nested-let-forms`. `compile-expr-opts` is described at `compile-condition`."
  [destructured-fact {:keys [unroll-fact-destructuring] :as _compile-expr-opts}]
  (if (and unroll-fact-destructuring
           (keys-only-destructuring? destructured-fact))
    (let [{ks :keys as-sym :as} destructured-fact]
      ;; The `:as` local first, so a key's local of the same name shadows it, as in
      ;; `clojure.core/destructure`.
      (into (if as-sym [as-sym '?__fact__] [])
            (mapcat (fn [k]
                      [(if (simple-symbol? k)
                         k
                         (with-meta (symbol (name k)) (meta k)))
                       (list (keyword (namespace k) (name k)) '?__fact__)]))
            ks))
    [destructured-fact '?__fact__]))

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

(defn- resolve-effective-type
  [type]
  (if (symbol? type)
    (clojure.lang.RT/classForName ^String (name type))
    type))

(def ^:internal effective-type*
  "Returns the class a fact type symbol names, else the type. Memoized."
  (memoize resolve-effective-type))

(defn- resolve-fields
  "Returns a map of field name to a symbol representing the function used to access it."
  [type]
  (let [type (effective-type* type)]
    (cond
      (isa? type clojure.lang.IRecord) (get-field-accessors type)
      (class? type) (get-bean-accessors type) ; Treat unrecognized classes as beans.
      :else [])))

(def ^:internal get-fields*
  "Returns a map of a fact type's field names to their accessor symbols. Memoized."
  (memoize resolve-fields))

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

(defn- compile-constraints
  "Compiles a sequence of constraints into a structure that can be evaluated.

   Callers may also pass a collection of equality-only-variables, which instructs
   this function to only do an equality check on them rather than create a unification binding."
  ([exp-seq]
   (compile-constraints exp-seq #{}))
  ([exp-seq equality-only-variables]

   (if (empty? exp-seq)
     '?__bindings__
     (let [[exp & rest-exp] exp-seq
           variables (into #{}
                           (filter (fn [item]
                                     (and (symbol? item)
                                          (= \? (first (name item)))
                                          (not (equality-only-variables item))))
                                   exp))
           expression-values (remove variables (rest exp))
           binds-variables? (and (equality-expression? exp)
                                 (seq variables))

           ;; if we intend on binding any variables at this level of the
           ;; expression then future layers should not be able to rebind them.
           ;; see https://github.com/cerner/clara-rules/issues/417 for more info
           equality-only-variables (if binds-variables?
                                     (into equality-only-variables
                                           variables)
                                     equality-only-variables)

           compiled-rest (compile-constraints rest-exp equality-only-variables)]

       (when (and binds-variables?
                  (empty? expression-values))
         (throw (ex-info (str "Malformed variable binding for " variables ". No associated value.")
                         {:variables (map keyword variables)})))

       (cond
         binds-variables?
         ;; Bind each variable with the first value we encounter.
         ;; The additional equality checks are handled below so which value
         ;; we bind to is not important. So an expression like (= ?x value-1 value-2) will
         ;; bind ?x to value-1, and then ensure value-1 and value-2 are equal below.

         ;; First assign each value in a let, so it is visible to subsequent expressions.
         ;; Every target is a simple symbol, so `let*`, which skips macroexpansion.
         `(let* [~@(for [variable variables
                         let-expression [variable (first expression-values)]]
                     let-expression)
                ;; Update the bindings produced by this expression.
                ;; intentional shadowing here of the ?__bindings__ variable with each newly
                ;; bound variables associated.
                 ~'?__bindings__ (assoc ~'?__bindings__ ~@(mapcat (juxt keyword identity) variables))]

            ;; If there is more than one expression value, we need to ensure they are
            ;; equal as well as doing the bind. This ensures that value-1 and value-2 are
            ;; equal.
            ~(if (> (count expression-values) 1)

               `(if ~(cons '= expression-values) ~compiled-rest nil)
               ;; No additional values to check, so move on to the rest of
               ;; the expression
               compiled-rest))

         ;; A contraint that is empty doesn't need to be added as a check,
         ;; simply move on to the rest
         (empty? exp)
         compiled-rest

         ;; No variables to unify, so simply check the expression and
         ;; move on to the rest.
         :else
         `(if ~exp ~compiled-rest nil))))))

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

(defn ^:internal flatten-expression*
  "Returns the leaves of `expression` as a seq, see `reduce-leaves`. Realized."
  [expression]
  (sequence (persistent! (reduce-leaves conj! (transient []) expression))))

(defn ^:internal variables-as-keywords*
  "Returns the set of the ?variables in `expression`, as keywords."
  [expression]
  (persistent!
   (reduce-leaves (fn add-variable [variables leaf]
                    (if (is-variable? leaf)
                      (conj! variables (keyword leaf))
                      variables))
                  (transient #{})
                  expression)))

(defn ^:internal field-name->accessors-used*
  "Returns the entries of `get-fields*` for `type` whose field names `constraints` use."
  [type constraints]
  (let [field-name->accessor (get-fields* type)]
    ;; A type with no fields, such as a keyword type, needs no walk.
    (if (empty? field-name->accessor)
      {}
      (let [fields-used (persistent!
                         (reduce-leaves (fn add-field [fields-used leaf]
                                          (if (contains? field-name->accessor leaf)
                                            (conj! fields-used leaf)
                                            fields-used))
                                        (transient #{})
                                        constraints))]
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
      (vary-meta fact-symbol assoc :tag (symbol (.getName ^Class fact-type)))
      fact-symbol)))

(defn ^:internal mk-node-fn-name*
  "Returns the name of a generated node fn: the abbreviation of `node-type` and `fn-type`, e.g.
   `AN-AE`. Throws for an unknown `node-type`."
  [node-type node-id fn-type]
  (if-let [abbreviated-node-type (get eng/node-type->abbreviated-type node-type)]
    (symbol (str abbreviated-node-type "-" fn-type))
    (throw (ex-info "Unrecognized node type"
                    {:node-type node-type
                     :node-id node-id
                     :fn-type fn-type}))))

(defn- ->fact-assignments
  "Returns the `let*` bindings, a flat vector, that bind a condition's fact `?__fact__` for its
   `constraints`: by `destructured-fact`, the condition's first `:args`, when given, see
   `->fact-destructuring-bindings`. Else `this` is bound to the fact, and each field of the fact
   type `type` that the constraints use to its value by the field's name."
  [{:keys [type destructured-fact constraints]} compile-expr-opts]
  (if destructured-fact
    (->fact-destructuring-bindings destructured-fact compile-expr-opts)
    (into '[this ?__fact__]
          (mapcat (fn [[field-name accessor]]
                    [field-name (list accessor '?__fact__)]))
          (field-name->accessors-used* type constraints))))

(defn ^:internal compile-condition
  "Returns the form of an alpha node's condition fn, of the fact and the env. The fn returns the
   bindings that `constraints` make, with the fact under `result-binding` when given, or nil when
   the fact fails a constraint.

   * `:type` - the condition's fact type.
   * `:node-id` - the alpha node's id.
   * `:destructured-fact` - the condition's first `:args`, optional, see `->fact-assignments`.
   * `:constraints` - the condition's constraints.
   * `:result-binding` - the variable the condition binds the fact to, optional.
   * `:env` - the production's env, whose keys are bound by name.

   `compile-expr-opts`, which every generator takes, is the map of options that decide how forms are
   generated, rather than what they compute:

   * `:unroll-fact-destructuring` - see `->fact-destructuring-bindings`."
  [{:keys [type node-id constraints result-binding env] :as condition-args}
   compile-expr-opts]
  (let [fact-assignments (->fact-assignments condition-args compile-expr-opts)
        ;; Initial bindings used in the return of the compiled condition expresion.
        initial-bindings (if result-binding {result-binding '?__fact__} {})
        fn-name (mk-node-fn-name* "AlphaNode" node-id "AE")]
    `(fn* ~fn-name [~(add-meta '?__fact__ type)
                    ~'?__env__]
          ~(->nested-let-forms (-> (->keyword-lookup-bindings '?__env__ (keys env))
                                   (into fact-assignments)
                                   (conj '?__bindings__ initial-bindings))
                               (compile-constraints constraints)))))

(defn ^:internal compile-test
  "Returns the form of a test node's fn, of a token and the env. The fn returns whether every one of
   `constraints` holds, with the token's bindings that they use and the env's keys bound by name. A
   binding shadows an env key of the same name.

   * `:node-id` - the test node's id.
   * `:constraints` - the test condition's constraints.
   * `:env` - the production's env.

   `compile-expr-opts` is described at `compile-condition`."
  [{:keys [node-id constraints env]} _compile-expr-opts]
  (let [binding-keys (variables-as-keywords* constraints)
        fn-name (mk-node-fn-name* "TestNode" node-id "TE")]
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
        rhs-bindings-used (variables-as-keywords* rhs)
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
        fn-name (mk-node-fn-name* node-type node-id "AccE")]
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
     `->fact-assignments`.
   * `:constraints` - the constraints that unify the fact with the token.
   * `:ancestor-bindings` - the variables the token already binds, which the constraints only
     check for equality.
   * `:element-bindings` - the variables the fact's bindings hold.
   * `:env` - the production's env.

   `compile-expr-opts` is described at `compile-condition`."
  [{:keys [type node-id node-type constraints ancestor-bindings element-bindings env]
    :as join-filter-args}
   compile-expr-opts]
  (let [fact-assignments (->fact-assignments join-filter-args compile-expr-opts)

        ;; Get the bindings used in the join filter expression that are pulled from
        ;; the token. This is simply the bindings in the constraints with the newly
        ;; created element bindings for this condition removed.
        token-binding-keys (remove element-bindings (variables-as-keywords* constraints))

        equality-only-variables (into #{} (for [binding ancestor-bindings]
                                            (symbol (name (keyword binding)))))

        ;; JFE will stand for JoinFilterExpr
        fn-name (mk-node-fn-name* node-type node-id "JFE")]
    ;; We should always have some form of bound variables here, however in the event that we ever didn't
    ;; there would be no need to generate non-existent bindings.
    `(fn* ~fn-name
          [~'?__token__
           ~(add-meta '?__fact__ type)
           ~'?__element-bindings__
           ~'?__env__]
          ~(->nested-let-forms (-> (->keyword-lookup-bindings '?__env__ (keys env))
                                   (into fact-assignments)
                                   (into (->keyword-lookup-bindings '?__element-bindings__ element-bindings))
                                   (into (->token-binding-lookups token-binding-keys))
                                   (conj '?__bindings__ {}))
                               (compile-constraints constraints equality-only-variables)))))

(defonce ^:internal global-production-transform-opts
  ;; The production transform opts, see `set-global-production-transform-opts!`. A `defonce`, so
  ;; reloading this namespace keeps them.
  (atom {}))

(defn ^:internal set-global-production-transform-opts!
  "Sets `production-transform-opts`, a map, as the global production transform opts, which apply to
   every rule and query defined, and every session made, after they are set. nil clears them.
   Returns nil.

   * `:transform-fn` - optional, a fn that clara calls on each production, a rule or query, before
     it compiles it, so a caller can rewrite the rules it compiles, e.g. a form in an RHS or a
     condition's `:args`.

   `:transform-fn` is called at two points:

   * When `clara.rules/defrule` or `clara.rules/defquery` defines a production, before the RHS is
     compiled into the rule's var. So the precompiled RHS, and a production serialized from the var,
     hold what it returns. Of the returned production, only `:lhs` and `:rhs` are kept. At this point
     the production's values are as written in the definition, e.g. the values of `:env` are the
     symbols of the locals, not their values.
   * When `clara.rules.compiler/mk-session` loads the productions, on every production, before
     anything else is done with them. This covers productions that were defined before it was set,
     or not by `defrule` and `defquery`, e.g. rules held as data.

   Its contract:

   * It takes a production, see `clara.rules.schema/Production`, and returns one.
   * It is idempotent and deterministic, since a production defined by `defrule` is transformed
     again by `mk-session`.
   * It returns its argument itself, and the same `:lhs` and `:rhs` objects, when it changes
     nothing. A production that `mk-session` gets back changed and with an RHS that is not
     `identical?` to its RHS before has its `:handler` dropped, so its precompiled RHS is not used,
     and the RHS is compiled from the returned form instead. A query that `mk-session` gets back
     changed can still be found by the query given, see `clara.rules/query`."
  [production-transform-opts]
  (reset! global-production-transform-opts (or production-transform-opts {}))
  nil)

(defn ^:internal get-production-transform-fn
  "Returns the `:transform-fn` of the global production transform opts, or nil, see
   `set-global-production-transform-opts!`."
  []
  (:transform-fn @global-production-transform-opts))

(defn ^:internal transform-production
  "Returns `production` transformed by the `:transform-fn` of the global production transform opts,
   see `set-global-production-transform-opts!`, or `production` itself when there is none."
  [production]
  (if-let [transform-fn (get-production-transform-fn)]
    (transform-fn production)
    production))
