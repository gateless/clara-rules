(ns clara.rules.compiler.codegen
  "Builds the parts of the node expression forms that `clara.rules.compiler` generates.
   This namespace is for internal use and may change without notice.")

(defn ->keyword-lookup-bindings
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

(defn ->token-binding-lookups
  "Returns `let*` bindings, a flat vector, that bind a local for each of `binding-keys` to its value
   in the `:bindings` of `?__token__`, or an empty vector when there are none."
  [binding-keys]
  (if (seq binding-keys)
    (into ['?__token-bindings__ '(:bindings ?__token__)]
          (->keyword-lookup-bindings '?__token-bindings__ binding-keys))
    []))

(defn ->nested-let-forms
  "Returns `body` inside nested lets that bind `bindings`, a flat vector of targets and inits, in
   order. Each run of pairs whose targets are simple symbols becomes one `let*`. Any other target,
   such as a condition's `:args` destructuring, keeps a `clojure.core/let` of its own. Returns `body`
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
