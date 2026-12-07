(ns clara.rules.compiler.expr
  "Compares expressions strictly. Clojure's `=` equates expressions that compile differently: `1` and
   `1N`, `[a b]` and `(a b)`, `0.0` and `-0.0`, or a symbol with a type hint and one without. An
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
   `clara.rules.compiler/to-beta-graph`."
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
