(ns clara.rules.compiler.expr
  "Compares expressions as code. Clojure's `=` equates forms that compile to different code: `1` and
   `1N`, `[a b]` and `(a b)`, `0.0` and `-0.0`, or a symbol with a type hint and one without. A
   `CompilableExpr` wraps an expression, or data holding expressions such as a network node
   description, so that Java `equals` and Clojure `=` compare it as code, and maps and sets keyed by
   it keep such forms apart.

   Two expressions are the same code when, at every nested level, they are the same kind of value
   with the same metadata, apart from ignored keys, and equal contents; see `same-code?`. A
   `CompilableExpr` hashes by `hash` of what it wraps, which `same-code?` never contradicts: the
   same code always hashes alike, while forms that only `=` equates may share a hash and are told
   apart on comparison.

   The compiler shares network nodes by these comparisons; see the `:compilable-expr-fn` option of
   `clara.rules.compiler/to-beta-graph`."
  (:import [clojure.lang IHashEq IRecord]))

(set! *warn-on-reflection* true)

(def default-ignored-meta-keys
  "The metadata keys a comparison skips by default: the source position that the reader and
   `defrule` put on forms and conditions, which differs between otherwise identical code."
  #{:line :column :file})

(declare same-code?)

(defn- get-compared-meta
  "Returns the metadata of `x` that a comparison counts, or nil when there is none."
  [ignored-meta-keys x]
  (some-> (meta x)
          (as-> m (apply dissoc m ignored-meta-keys))
          not-empty))

(defn- same-meta?
  [ignored-meta-keys a b]
  (same-code? ignored-meta-keys
              (get-compared-meta ignored-meta-keys a)
              (get-compared-meta ignored-meta-keys b)))

(defn- same-items?
  "Returns true when the seqables `a` and `b` hold the same code pairwise and equal in number."
  [ignored-meta-keys a b]
  (loop [a (seq a)
         b (seq b)]
    (cond
      (nil? a) (nil? b)
      (nil? b) false
      (same-code? ignored-meta-keys (first a) (first b)) (recur (next a) (next b))
      :else false)))

(defn- same-entries?
  "Returns true when the maps `a` and `b` hold the same code as keys and values. A key of `a` can
   only be the same code as the one key of `b` that is `=` to it, so `find` locates the candidate."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-entry? [[k v]]
                 (when-let [b-entry (find b k)]
                   (and (same-code? ignored-meta-keys k (key b-entry))
                        (same-code? ignored-meta-keys v (val b-entry)))))
               a)))

(defn- same-members?
  "Returns true when every member of the set `a` is the same code as the member of the set `b` that
   is `=` to it."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-member? [x]
                 (and (contains? b x)
                      (same-code? ignored-meta-keys x (get b x))))
               a)))

(defn- same-map-kind?
  "Returns true when the maps `a` and `b` are both plain maps, or records of one class."
  [a b]
  (if (instance? IRecord a)
    (identical? (class a) (class b))
    (not (instance? IRecord b))))

(defn same-code?
  "Returns true when `a` and `b` are the same code: at every nested level of both, the same kind of
   value (any seq, a vector, a plain map or a record of one class, a set, else one class), the same
   metadata apart from the keys in `ignored-meta-keys`, and equal contents. Other values compare by
   their own `equals`, so a number compares with its class, `-0.0` is not `0.0`, and a regex
   `Pattern` is the same code only as itself."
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

(deftype CompilableExpr [expr ignored-meta-keys ^int hash-code]
  Object
  (equals [_ other]
    (and (instance? CompilableExpr other)
         (= ignored-meta-keys (.-ignored-meta-keys ^CompilableExpr other))
         (same-code? ignored-meta-keys expr (.-expr ^CompilableExpr other))))
  (hashCode [_] hash-code)
  (toString [_] (pr-str expr))

  IHashEq
  (hasheq [_] hash-code))

(defn ->compilable-expr-builder
  "Returns a fn of one expression, or data holding expressions, that wraps it in a `CompilableExpr`,
   equal to another when `same-code?` and hashed by `hash`. Wrapping computes the hash once;
   Clojure collections cache theirs, so wrapping a value again costs little. Wrappers from builders
   with other ignored keys are never equal.

   Options:
   * `:ignored-meta-keys` - the metadata keys a comparison skips, `default-ignored-meta-keys` when
     not given."
  ([]
   (->compilable-expr-builder {}))
  ([{:keys [ignored-meta-keys]
     :or {ignored-meta-keys default-ignored-meta-keys}}]
   (let [ignored-meta-keys (set ignored-meta-keys)]
     (fn ->compilable-expr [expr]
       (CompilableExpr. expr ignored-meta-keys (hash expr))))))

(defn unwrap-expr
  "Returns the expression `compilable-expr` wraps."
  [^CompilableExpr compilable-expr]
  (.-expr compilable-expr))
