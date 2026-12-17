(ns clara.rules.compiler.transform
  "The global RHS transform: a fn a caller sets to rewrite the RHS of every rule that clara compiles,
   e.g. to replace a form in it. For internal use, it may change without notice.

   The transform applies at two points, so that it covers every RHS compiled:

   * `clara.rules/defrule` transforms the RHS of the rule it defines before it compiles the RHS into
     the rule's var. So the var's precompiled RHS, and the production it returns, hold the
     transformed RHS.
   * `clara.rules.compiler/mk-session` transforms the RHS of every rule it is given, before anything
     else is done with them. This covers rules defined before the transform was set, and rules not
     defined by `clara.rules/defrule`, e.g. rules held as data.

   Since a rule defined by `clara.rules/defrule` is transformed again by
   `clara.rules.compiler/mk-session`, the transform must be idempotent: a rule whose RHS it leaves
   strictly equivalent keeps its precompiled RHS."
  (:require [clara.rules.compiler.expr :as expr]))

(defonce ^:private global-transform-opts
  ;; The global transform opts, see `set-global-transform-opts!`. A `defonce`, so reloading this
  ;; namespace keeps them.
  (atom {}))

(defn ^:internal set-global-transform-opts!
  "Sets `transform-opts`, a map, as the global transform opts, which apply to every rule defined,
   and every session made, after they are set. nil clears them. Returns nil.

   * `:transform-rhs-fn` - optional, a fn called as `(transform-rhs-fn rhs production)` with the RHS
     form of a rule and the rule, see `clara.rules.schema/Production`, that returns the RHS form to
     compile instead. It must be deterministic and idempotent, and return a form, not nil or false,
     which throws. Returning `rhs` itself when it changes nothing is not required, but is cheaper.
     At definition time, the rule's `:env` and `:props` values are unevaluated forms, e.g. the
     symbols of the locals, and it has no `:handler`. The `:default-rule-props` of
     `clara.rules.compiler/mk-session` are never merged into the rule it is given."
  [transform-opts]
  (reset! global-transform-opts (or transform-opts {}))
  nil)

(defn ^:internal get-global-transform-opts
  "Returns the global transform opts, see `set-global-transform-opts!`."
  []
  @global-transform-opts)

(defn- rhs-changed?
  "Returns true when `transformed-rhs` is not strictly equivalent to `rhs`, as the default
   `:compile-equiv-fn` of `clara.rules/mk-session` compares them, so their compiled code can
   differ."
  [rhs transformed-rhs]
  (and (not (identical? rhs transformed-rhs))
       (let [compile-equiv-fn (expr/get-compile-equiv-fn {})]
         (not= (expr/->sharing-key compile-equiv-fn rhs)
               (expr/->sharing-key compile-equiv-fn transformed-rhs)))))

(defn- transform-rhs-with
  "Returns `production` with its `:rhs` replaced by what `transform-rhs-fn` returns for it, or
   `production` itself when it is a query, or the RHS returned is strictly equivalent to its own,
   see `rhs-changed?`. Throws when the RHS returned is nil or false, which would make the rule a
   query."
  [transform-rhs-fn production]
  (if (contains? production :rhs)
    (let [rhs (:rhs production)
          transformed-rhs (transform-rhs-fn rhs production)]
      (when-not transformed-rhs
        (throw (ex-info (format "The :transform-rhs-fn returned %s for the RHS of the rule %s; it must return a form."
                                (pr-str transformed-rhs)
                                (pr-str (:name production)))
                        {:production production
                         :transformed-rhs transformed-rhs})))
      (if (rhs-changed? rhs transformed-rhs)
        (assoc production :rhs transformed-rhs)
        production))
    production))

(defn ^:internal transform-rhs
  "Returns `production` with its RHS transformed by the global `:transform-rhs-fn`, see
   `set-global-transform-opts!`, or `production` itself when none is set, it is a query, or the
   transform leaves its RHS strictly equivalent. `clara.rules/defrule` calls this."
  [production]
  (if-let [transform-rhs-fn (:transform-rhs-fn (get-global-transform-opts))]
    (transform-rhs-with transform-rhs-fn production)
    production))

(defn ^:internal transform-session-productions
  "Returns `productions`, each with its RHS transformed as `transform-rhs` does, for
   `clara.rules.compiler/mk-session`. A rule whose RHS changed has no `:handler`, so its precompiled
   RHS is not used and its RHS is compiled from the transformed form instead. Returns `productions`
   itself when no `:transform-rhs-fn` is set."
  [productions]
  (if-let [transform-rhs-fn (:transform-rhs-fn (get-global-transform-opts))]
    (mapv (fn transform-session-production [production]
            (let [transformed (transform-rhs-with transform-rhs-fn production)]
              (if (identical? transformed production)
                production
                (dissoc transformed :handler))))
          productions)
    productions))
