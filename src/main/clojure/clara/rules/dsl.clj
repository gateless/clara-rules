(ns clara.rules.dsl
  "Implementation of the defrule-style DSL for Clara. Most users should simply use the clara.rules namespace."
  (:require [clojure.walk :as walk]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.compiler.transform :as transform]
            [clara.rules.platform :as platform])
  (:import [clojure.lang Namespace]))

;; Let operators be symbols or keywords.
(def ops #{'and 'or 'not 'exists :and :or :not :exists})

;; Define the set of allowed properties for rules and queries that are imported from their namespaces.
(defonce allowed-ns-props-set #{})

(defn- flatten-coll
  [x]
  (filter (complement coll?)
          (rest (tree-seq coll? seq x))))

(defn add-allowed-ns-props!
  "Adds the given properties to the set of allowed properties for rules and queries."
  [& props]
  (alter-var-root #'allowed-ns-props-set
                  (constantly (into allowed-ns-props-set (flatten-coll props)))))

(defn set-allowed-ns-props!
  "Sets the allowed properties for rules and queries to the given set of properties."
  [& props]
  (alter-var-root #'allowed-ns-props-set
                  (constantly (set (flatten-coll props)))))

(set-allowed-ns-props! :author :cache :no-loop :salience)

(defn get-ns-props
  "Returns a map of namespace properties for rules and queries, or nil if none are found."
  [^Namespace ns]
  (->> (for [[k v] (meta ns)
             :when (contains? allowed-ns-props-set k)]
         [k v])
       (into {})
       (not-empty)))

(defn- separator?
  "True iff `x` is a rule body separator symbol."
  [x] (and (symbol? x) (= "=>" (name x))))

(defn split-lhs-rhs
  "Given a rule with the =>, splits the left- and right-hand sides."
  [rule-body]
  (let [[pre [sep & post]] (split-with (complement separator?) rule-body)
        [lhs rhs] (if sep
                    [pre post]
                    ['() pre])]
    {:lhs lhs
     :rhs (when-not (empty? rhs)
            (conj rhs 'do))}))

(defn- throw-dsl-ex
  "Throws an exception indicating a failure parsing a form."
  [message info expr-meta]
  (if expr-meta
    (let [{:keys [line column file]} expr-meta]
      (throw (ex-info
              (str message
                   (when line
                     (str " line: " line))
                   (when column
                     (str " column: " column))
                   (when file
                     (str " file: " file)))

              (into info expr-meta))))
    (throw (ex-info message info))))

(defn- construct-condition
  "Creates a condition with the given optional result binding when parsing a rule."
  [condition result-binding expr-meta]
  (let [type (if (symbol? (first condition))
               (if-let [resolved (resolve (first condition))]

                 ;; If the type resolves to a var, grab its contents for the match.
                 (if (var? resolved)
                   (deref resolved)
                   resolved)

                 (first condition)) ; For ClojureScript compatibility, we keep the symbol if we can't resolve it.
               (first condition))
        ;; Args is an optional vector of arguments following the type.
        args (if (vector? (second condition)) (second condition) nil)
        constraints (vec (if args (drop 2 condition) (rest condition)))]

    (when (and (vector? type)
               (some seq? type))

      (throw-dsl-ex (str "Type " type " is a vector and appears to contain expressions. "
                         "Is there an extraneous set of brackets in the condition?")
                    {}
                    expr-meta))

    (when (> (count args) 1)
      (throw-dsl-ex "Only one argument can be passed to a condition."
                    {}
                    expr-meta))

    ;; Check if a malformed rule has a nested operator where we expect a type.
    (when (and (sequential? type)
               (seq type)
               (ops (first type)))
      (throw-dsl-ex (str "Attempting to bind into " result-binding
                         " nested expression: " (pr-str condition)
                         " Nested expressions cannot be bound into higher-level results")
                    {}
                    expr-meta))

    ;; Include the original metadata in the returned condition so line numbers
    ;; can be preserved when we compile it.
    (with-meta
      (cond-> {:type type
               :constraints constraints}
        args (assoc :args args)
        result-binding (assoc :fact-binding result-binding))

      (when (seq constraints)
        (assoc (meta (first constraints))
               :file *file*)))))

(defn- parse-condition-or-accum
  "Parse an expression that could be a condition or an accumulator."
  [condition expr-meta]
  ;; Grab the binding of the operation result, if present.
  (let [result-binding (if (= '<- (second condition)) (keyword (first condition)) nil)
        condition (if result-binding (drop 2 condition) condition)]

    (when (and (not= nil result-binding)
               (not= \? (first (name result-binding))))
      (throw-dsl-ex (str "Invalid binding for condition: " result-binding)
                    {}
                    expr-meta))

    ;; If it's an s-expression, simply let it expand itself, and assoc the binding with the result.
    (if (#{'from :from} (second condition)) ; If this is an accumulator....
      (let [parsed-accum {:accumulator (first condition)
                          :from (construct-condition (nth condition 2) nil expr-meta)}]
        ;; A result binding is optional for an accumulator.
        (if result-binding
          (assoc parsed-accum :result-binding result-binding)
          parsed-accum))
      ;; Not an accumulator, so simply create the condition.
      (construct-condition condition result-binding expr-meta))))

(defn- parse-expression
  "Convert each expression into a condition structure."
  [expression expr-meta]
  (cond

    (contains? ops (first expression))
    (into [(keyword (name (first expression)))] ; Ensure expression operator is a keyword.
          (for [nested-expr (rest expression)]
            (parse-expression nested-expr expr-meta)))

    (contains? #{'test :test} (first expression))
    (if (= 1 (count expression))
      (throw-dsl-ex "Empty :test conditions are not allowed."
                    {}
                    expr-meta)
      {:constraints (vec (rest expression))})

    :else
    (parse-condition-or-accum expression expr-meta)))

(defn- maybe-qualify
  "Attempt to qualify the given symbol, returning the symbol itself
   if we can't qualify it for any reason."
  [env sym]
  (let [env (set env)]
    (if (and (symbol? sym)
             (not= '.. sym) ; Skip the special .. host interop macro.
             (.endsWith (name sym) "."))

      ;; The . suffix indicates a type constructor, so we qualify the type instead, then
      ;; re-add the . to the resolved type.
      (-> (subs (name sym)
                0
                (dec (count (name sym)))) ; Get the name without the trailing dot.
          (symbol) ; Convert it back to a symbol.
          ^Class (resolve) ; Resolve into the type class.
          (.getName) ; Get the qualified name.
          (str ".") ; Re-add the dot for the constructor, which is now qualified
          (symbol)) ; Convert back into a symbol used at compile time.

      ;; Qualify a normal clojure symbol.
      (if (and (symbol? sym) ; Only qualify symbols...
               (not (env sym))) ; not in env (env contains locals).) ; that we can resolve

        (cond
         ;; If it's a Java class, simply qualify it.
          (instance? Class (resolve sym))
          (symbol (.getName ^Class (resolve sym)))

         ;; Don't qualify clojure.core for portability, since CLJS uses a different namespace.
          (and (resolve sym)
               (not (= "clojure.core"
                       (str (ns-name (:ns (meta (resolve sym)))))))
               (name sym))
          (symbol (str (ns-name (:ns (meta (resolve sym))))) (name sym))

         ;; See if it's a static method call and qualify it.
          (and (namespace sym)
               (not (resolve sym))
               (instance? Class (resolve (symbol (namespace sym))))) ; The namespace portion is the class name we try to resolve.
          (symbol (.getName ^Class (resolve (symbol (namespace sym))))
                  (name sym))

         ;; Finally, just return the symbol unchanged if it doesn't match anything above,
         ;; assuming it's a local parameter or variable.n
          :else
          sym)
        sym))))

(defn- qualify-tag
  "Returns the type hint `tag` as the full name of the class it names, e.g. `String` as
   `java.lang.String`, or `tag` itself when it names no class, e.g. the primitive `long`. An array
   class hint, e.g. `String/1`, returns its class name as a string, e.g. `\"[Ljava.lang.String;\"`,
   since a symbol of that name is not readable."
  [tag]
  (let [resolved (when (symbol? tag)
                   (resolve tag))]
    (cond
      (not (class? resolved)) tag
      (Class/.isArray resolved) (Class/.getName resolved)
      :else (-> resolved Class/.getName symbol))))

(defn- qualify-meta
  "Qualify metadata associated with the symbol."
  [_env sym]
  (if (:tag (meta sym))
    (vary-meta sym update :tag qualify-tag)
    sym))

(defn- resolve-vars
  "Returns `form` with the symbols it uses qualified by what they resolve to, see `maybe-qualify`,
  and their type hints qualified, see `qualify-meta`. The symbols of `env`, the locals in scope of
  `form`, are not qualified, though their type hints are."
  [form env]
  (walk/postwalk
   (fn [sym]
     (->> sym
          (maybe-qualify env)
          (qualify-meta env)))
   form))

(defn- ->condition-destructured-symbols
  "Returns the set of symbols that the fact destructuring, the `:args` of the given parsed fact
  condition binds, or an empty set when it has none. The symbols are taken from
  `clojure.core/destructure`, see: https://clojure.org/guides/destructuring#_macros

  It throws when the destructuring is malformed."
  [{:keys [args] :as _condition}]
  (if args
    (into #{} (take-nth 2) (destructure [args nil]))
    #{}))

(defn- ->env-local-symbols
  "Returns the set of the local symbols of `env`, the `&env` of the macro that parses a production."
  [env]
  (into #{} (filter symbol?) (keys env)))

(defn- resolve-condition-vars
  "Returns the given parsed LHS `condition` with the vars it uses resolved, see `resolve-vars`. The
  symbols of `local-symbols`, see `->env-local-symbols`, are not resolved. Each fact condition, at
  any depth, also keeps the symbols its own fact destructuring binds as they are, see
  `->condition-destructured-symbols`:

   * A boolean condition, e.g. `[:not ...]`, resolves each of its child conditions.

   * An accumulator condition resolves its `:accumulator` form and its `:from` condition.

   * Any other condition, a fact condition or a `:test`, is resolved with the symbols its own
  `:args` bind, if any."
  [local-symbols condition]
  (cond
    (vector? condition)
    (into [(first condition)]
          (map (partial resolve-condition-vars local-symbols))
          (rest condition))

    (contains? condition :accumulator)
    (-> condition
        (update :accumulator resolve-vars local-symbols)
        (update :from (partial resolve-condition-vars local-symbols)))

    :else
    (->> condition
         ->condition-destructured-symbols
         (into local-symbols)
         (resolve-vars condition))))

(defn- ->production-name
  [prod-name]
  (cond
    (qualified-keyword? prod-name) prod-name
    :else (str (name (ns-name *ns*)) "/" (name prod-name))))

(defn- ->referenced-env
  "Returns the `:env` of a production whose forms are `form`: each local of `env`, the `&env` of
   the macro that parses it, that `form` uses, keyed by its name as a keyword, to its symbol."
  [env form]
  (let [symbols-used (->> form
                          com/flatten-expression
                          (into #{} (filter symbol?)))]
    (into {}
          (comp (filter symbols-used)
                (map (fn [sym] [(keyword (name sym)) sym])))
          (keys env))))

(defn- ->rule-map
  "Returns the rule, as data, of `lhs` and `rhs` in the DSL syntax, with `props`, and, when given,
   `rule-name` and `doc`. Its `:env` maps each local of `env`, the `&env` of the macro that parses
   the rule, that the rule uses to its symbol. `form-meta` is the metadata of that macro's form.
   `*ns*` should be bound to the namespace the rule is meant to be defined in."
  [{:keys [rule-name doc props lhs rhs env form-meta]}]
  (let [conditions (mapv (fn [expr] (parse-expression expr form-meta))
                         lhs)
        referenced-env (->referenced-env env [lhs rhs])
        ns-name-sym (ns-name *ns*)
        resolved-lhs (mapv (partial resolve-condition-vars (->env-local-symbols env))
                           conditions)]
    (cond-> {:ns-name ns-name-sym
             :lhs resolved-lhs
             :rhs (vary-meta rhs assoc :file *file*)}
      (seq props) (assoc :props props)
      (seq env) (assoc :env referenced-env)
      rule-name (assoc :name (->production-name rule-name))
      doc (assoc :doc doc))))

(defn- rule-map->form
  "Returns `rule-map`, a rule as data, as the code that evaluates to it: with its `:ns-name`,
   `:lhs` and `:rhs` quoted. The values of its `:env` are the symbols of the locals, so they
   evaluate to the locals' values."
  [rule-map]
  (-> rule-map
      (update :ns-name #(list 'quote %))
      (update :lhs #(list 'quote %))
      (update :rhs #(list 'quote %))))

(defn parse-rule-action*
  "Deprecated, for internal use. Creates a rule, as data, from the DSL syntax using the given
   environment map. *ns* should be bound to the namespace the rule is meant to be defined in."
  {:deprecated "1.8.0"}
  ([lhs rhs properties rule-env rule-meta]
   (->rule-map {:lhs lhs
                :rhs rhs
                :props properties
                :env rule-env
                :form-meta rule-meta})))

(defn parse-rule*
  "Creates a rule from the DSL syntax using the given environment map, as the code that evaluates
   to it. The implementation of `parse-rule`. *ns* should be bound to the namespace the rule is
   meant to be defined in."
  ([lhs rhs properties rule-env rule-meta]
   (rule-map->form (->rule-map {:lhs lhs
                                :rhs rhs
                                :props properties
                                :env rule-env
                                :form-meta rule-meta}))))

(defn parse-query*
  "Creates a query from the DSL syntax using the given environment map."
  ([params lhs query-env query-meta]
   (let [conditions (into [] (for [expr lhs]
                               (parse-expression expr query-meta)))

         resolved-lhs (mapv (partial resolve-condition-vars (->env-local-symbols query-env))
                            conditions)
         query {:lhs (list 'quote resolved-lhs)
                :params (set (map platform/query-param params))}]

     (cond-> query
       (seq query-env) (assoc :env (->referenced-env query-env lhs))))))

(defmacro parse-rule
  "Macro used to dynamically create a new rule using the DSL syntax."
  ([lhs rhs]
   (parse-rule* lhs rhs nil &env (meta &form)))
  ([lhs rhs properties]
   (parse-rule* lhs rhs properties &env (meta &form))))

(defn- parse-rule-body
  "Returns the parts of `body`, the DSL syntax of a rule after its name: `:doc`, `:props`, `:lhs`
   and `:rhs`. The doc and props are nil when not given."
  [body]
  (let [doc (when (string? (first body))
              (first body))
        body (if doc (rest body) body)
        props (when (map? (first body))
                (first body))
        definition (if props (rest body) body)
        {:keys [lhs rhs]} (split-lhs-rhs definition)]
    {:doc doc
     :props props
     :lhs lhs
     :rhs rhs}))

(defn- rule-body->rule-map
  "Returns the rule, as data, named `rule-name`, of `body`, the DSL syntax of a rule after its
   name, see `parse-rule-body`. `extra-props` are merged beneath the props of the body, e.g. the
   namespace properties, see `get-ns-props`. `env` and `form-meta` are as `->rule-map` takes them."
  [rule-name body env form-meta extra-props]
  (let [{:keys [doc props lhs rhs]} (parse-rule-body body)]
    (->rule-map {:rule-name rule-name
                 :doc doc
                 :props (merge extra-props props)
                 :lhs lhs
                 :rhs rhs
                 :env env
                 :form-meta form-meta})))

(defn build-rule-action
  "Deprecated, for internal use. Builds a rule, as data, from the DSL syntax of a rule after its
   name."
  {:deprecated "1.8.0"}
  ([name body rule-env rule-meta]
   (rule-body->rule-map name body rule-env rule-meta nil)))

(defn build-rule
  "Deprecated, use `clara.rules/defrule`, or `parse-rule` or `parse-rule*`. Builds a rule from the
   DSL syntax of a rule after its name, as the code that evaluates to it. `extra-properties` are
   merged beneath the properties of the body."
  {:deprecated "1.8.0"}
  [name body rule-env rule-meta & {:as extra-properties}]
  (rule-map->form (rule-body->rule-map name body rule-env rule-meta extra-properties)))

(defn- transform-definition-rule-map
  "Returns `rule-map`, a rule as data parsed from a `clara.rules/defrule` form, with its RHS
  transformed by the global RHS transform at the `:definition` compile phase, see
  `transform/transform-definition-production`. The transformed RHS can use locals that the rule as
  written does not, so each local of `env`, the `&env` of the defining form, that the transformed
  RHS uses is added to its `:env`. Returns `rule-map` itself when the transform leaves it
  unchanged."
  [rule-map env]
  (let [transformed-rule-map (transform/transform-definition-production rule-map)]
    (if (or (identical? transformed-rule-map rule-map)
            (empty? env))
      transformed-rule-map
      (update transformed-rule-map :env merge (->referenced-env env (:rhs transformed-rule-map))))))

(defn- ->rule-handler-form
  "Returns the `fn` form named `rule-name` of the RHS of `rule-map`, a rule as data, compiled with
   its bindings and its `:env`, as `com/mk-session` compiles the RHS when the rule has no
   `:handler`."
  [rule-name rule-map]
  (let [{:keys [bindings]} (com/build-rule-node rule-map)]
    (expr/->action-expr-form {:action-name rule-name
                              :binding-keys bindings
                              :rhs (:rhs rule-map)
                              :env (:env rule-map)}
                             (com/->compile-expr-opts {}))))

(defn ^:internal rule-body->rule-def-form
  "Returns the form that defines the rule `rule-name` of `body`, the DSL syntax of a rule after its
  name, as `clara.rules/defrule` does: a `defn` of a fn that is both the rule and its RHS. Called
  with no args, it returns the rule, with the namespace properties merged into its props, see
  `get-ns-props`, and a `:handler` naming its own var. Called with a token, and optionally an env,
  it runs the rule's RHS, precompiled.

  The RHS is transformed by the global RHS transform at the `:definition` compile phase, see
  `transform/transform-definition-production`, before it is compiled, so the rule returned holds the
  RHS that is compiled. `env` and `form-meta` are the `&env` and the metadata of the defining form,
  and `*ns*` is the namespace the rule is defined in."
  [rule-name body env form-meta]
  (let [rule-map (-> (rule-body->rule-map rule-name body env form-meta (get-ns-props *ns*))
                     (transform-definition-rule-map env))
        [handler-args & handler-body] (drop 2 (->rule-handler-form rule-name rule-map))
        name-with-meta (vary-meta rule-name assoc :rule true :doc (:doc rule-map))
        handler-name (symbol (name (ns-name *ns*)) (name rule-name))]
    `(defn ~name-with-meta
       ([]
        (assoc ~(rule-map->form rule-map) :handler '~handler-name))
       ([~'?__token__]
        (~rule-name ~'?__token__ {}))
       ([~@handler-args]
        ~@handler-body))))

(defmacro parse-query
  "Macro used to dynamically create a new rule using the DSL syntax."
  [params lhs]
  (parse-query* params lhs &env (meta &form)))

(defn build-query
  "Function used to parse and build a query using the DSL syntax."
  ([name body env form-meta]
   (let [doc (if (string? (first body)) (first body) nil)
         binding (if doc (second body) (first body))
         definition (if doc (drop 2 body) (rest body))]
     (cond-> (parse-query* binding definition env form-meta)
       name (assoc :name (->production-name name))
       doc (assoc :doc doc)))))
