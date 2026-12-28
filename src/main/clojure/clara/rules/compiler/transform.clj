(ns clara.rules.compiler.transform
  "Offers options to transform productions while compiling the network or parsing and building the
  production structures.

  This namespace is for internal use and may change without notice"
  (:require [clara.rules.compiler.expr :as expr]))

(defonce ^:private global-transform-opts
  ;; The global transform opts, see `set-global-transform-opts!`. A `defonce`, so reloading this
  ;; namespace keeps them.
  (atom {}))

(defn ^:internal set-global-transform-opts!
  "Sets `transform-opts`, a map, as the global transform opts, which apply to every rule defined,
  and every session made, after they are set. nil clears them. Returns nil.

   * `:transform-rhs-fn` - optional, a fn called as:

     `(transform-rhs-fn rhs {:keys [production compile-phase]})`

  with the RHS form of a rule, the rule (`production`, see `clara.rules.schema/Rule`), and the
  `compile-phase` (`:definition` or `:session`), that returns the RHS form to compile instead. It
  must return a form, not nil or false, which throws. Returning `rhs` itself when it changes nothing
  is not required, but is cheaper/preferred.

  It can be called in these compile phases:

  * `:definition` - called by `clara.rules/defrule` before precompiling the RHS into the rule's var,
  only for `defrule` forms expanded while the transform is set. It is not called at `:definition`
  for rules defined before the transform was set or rules built in a way that does not align with
  `clara.rules/defrule` (see: `clara.rules.dsl/rule-body->rule-def-form`). At `:definition`,
  rule-body `:props` and `:env` values are unevaluated forms (e.g. the symbols of locals) and
  `production` has no `:handler`.

  * `:session` - called by `clara.rules.compiler/mk-session` on every rule passed to it while the
  transform is set, covering rules already transformed at `:definition`, rules defined before the
  transform was set, and non-`defrule` rules. At `:session`, `:props` and `:env` values are
  evaluated and a `defrule` rule holds its `:handler`. The `:default-rule-props` of
  `clara.rules.compiler/mk-session` are not merged into `production`.

  A transform that rewrites at both phases must be deterministic and idempotent so that a rule
  already transformed at `:definition` produces an equivalent RHS at `:session` and keeps its
  precompiled `:handler`. A caller may also branch on `:compile-phase`: returning `rhs` unchanged at
  `:definition` defers rewriting to `:session` (where a changed RHS drops `:handler` and is compiled
  at session time); returning `rhs` unchanged at `:session` keeps any `:definition`-time rewrite and
  leaves rules not transformed at `:definition` unchanged."
  [transform-opts]
  (reset! global-transform-opts (or transform-opts {}))
  nil)

(defn ^:internal get-global-transform-opts
  "Returns the global transform opts, see `set-global-transform-opts!`."
  []
  @global-transform-opts)

(defn- rhs-changed?
  "Returns true when `transformed-rhs` is not strictly equivalent to `rhs`, as
   `expr/default-compile-equiv-fn` compares them, so their compiled code can differ."
  [rhs transformed-rhs]
  ;; Intentionally uses strict equivalence rather than a session's `:compile-equiv-fn`: this is an
  ;; internal soundness check on the transform, not a pluggable sharing option.
  (and (not (identical? rhs transformed-rhs))
       (not= (expr/->sharing-key expr/default-compile-equiv-fn rhs)
             (expr/->sharing-key expr/default-compile-equiv-fn transformed-rhs))))

(def ^:private source-position-meta-keys
  "The metadata keys of a form that locate it in its source file."
  [:file :line :column :end-line :end-column])

(defn- preserve-rhs-position-meta
  "Returns `transformed-rhs` with each source position entry of the metadata of `rhs`, see
   `source-position-meta-keys`, that its own metadata lacks. A transform that builds a new form
   drops them, and the compiler reports compile errors of the RHS by them."
  [rhs transformed-rhs]
  (let [position-meta (select-keys (meta rhs) source-position-meta-keys)]
    (if (and (seq position-meta)
             (instance? clojure.lang.IObj transformed-rhs))
      (vary-meta transformed-rhs #(merge position-meta %))
      transformed-rhs)))

(defn- transform-rhs-with
  "Returns `production` with its `:rhs` replaced by what `transform-rhs-fn` returns for it at
   `compile-phase` (`:definition` or `:session`), or `production` itself when it is a query, or the
   RHS returned is strictly equivalent to its own, see `rhs-changed?`. The RHS returned keeps the
   source position metadata of the RHS it replaces, see `preserve-rhs-position-meta`. Throws when
   the RHS returned is nil or false, which would make the rule a query."
  [transform-rhs-fn {:keys [rhs] :as production} compile-phase]
  (if rhs
    (let [transformed-rhs (transform-rhs-fn rhs {:production production
                                                 :compile-phase compile-phase})]
      (when-not transformed-rhs
        (throw (ex-info (format "The :transform-rhs-fn returned %s for the RHS of the rule %s; it must return a form."
                                (pr-str transformed-rhs)
                                (pr-str (:name production)))
                        {:production production
                         :compile-phase compile-phase
                         :transformed-rhs transformed-rhs})))
      (if (rhs-changed? rhs transformed-rhs)
        (assoc production :rhs (preserve-rhs-position-meta rhs transformed-rhs))
        production))
    production))

(defn ^:internal transform-definition-production
  "Returns `production` with its RHS transformed by the global `:transform-rhs-fn` at the
   `:definition` compile phase, see `set-global-transform-opts!`, or `production` itself when none
   is set, it is a query, or the transform leaves its RHS strictly equivalent. `clara.rules/defrule`
   calls this."
  [production]
  (if-let [transform-rhs-fn (:transform-rhs-fn (get-global-transform-opts))]
    (transform-rhs-with transform-rhs-fn production :definition)
    production))

(defn ^:internal transform-session-productions
  "Returns `productions`, each with its RHS transformed by the global `:transform-rhs-fn` at the
  `:session` compile phase, see `set-global-transform-opts!`, for `clara.rules.compiler/mk-session`.
  A rule whose RHS changed has no `:handler`, so its precompiled RHS is not used and its RHS is
  compiled from the transformed form instead. Returns `productions` itself when no
  `:transform-rhs-fn` is set."
  [productions]
  (if-let [transform-rhs-fn (:transform-rhs-fn (get-global-transform-opts))]
    (mapv (fn transform-session-production [production]
            (let [transformed (transform-rhs-with transform-rhs-fn production :session)]
              (if (identical? transformed production)
                production
                (dissoc transformed :handler))))
          productions)
    productions))
