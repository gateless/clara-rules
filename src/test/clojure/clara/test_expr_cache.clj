(ns clara.test-expr-cache
  (:require [clara.rules :as r]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.durability :as d]
            [clara.rules.durability.fressian :as df]
            [clara.rules.engine :as eng]
            [clojure.core.cache.wrapped :as cache]
            [clojure.test :refer [deftest is testing]])
  (:import [clara.rules.engine ProductionNode]
           [java.io ByteArrayInputStream ByteArrayOutputStream]))

(defn- ->form-key
  "An `:expr-sharing-key-fn` for these tests: the expression's kind, form and RHS namespace name,
  compared by `=`. A real key fn must also tell apart forms that `=` equates but that compile
  differently, such as `[a b]` and `(a b)`."
  [{:keys [expr-kind expr ns-name]}]
  [expr-kind expr ns-name])

(def ^:private rule-a
  {:name "rule-a"
   :ns-name (ns-name *ns*)
   :lhs [{:type :in/a
          :constraints '[(= ?v v) (pos? v)]
          :args '[{:keys [v]}]}]
   :rhs '(clara.rules/insert! {:type :out :v (inc ?v)})})

(def ^:private rule-b
  "Same RHS as `rule-a`, other LHS."
  {:name "rule-b"
   :ns-name (ns-name *ns*)
   :lhs [{:type :in/b
          :constraints '[(= ?v v)]
          :args '[{:keys [v]}]}]
   :rhs '(clara.rules/insert! {:type :out :v (inc ?v)})})

(def ^:private out-query
  {:name "out-query"
   :lhs [{:type :out :constraints [] :fact-binding :?out}]
   :params #{}})

(defn- get-node-expr-fn-lookup
  [session]
  (-> session eng/components :rulebase :node-expr-fn-lookup))

(defn- get-rhs-fns-by-rule
  [session]
  (into {}
        (keep (fn [node]
                (when (instance? ProductionNode node)
                  [(-> node :production :name) (:rhs node)])))
        (-> session eng/components :rulebase :id-to-node vals)))

(defn- get-stored-cache-keys
  "The `:cache-key` each compilation-ctx of `node-expr-fn-lookup` holds, nil for one without."
  [node-expr-fn-lookup]
  (map (fn [[_ [_ ctx]]] (:cache-key ctx)) node-expr-fn-lookup))

(defn- rulebase-serde
  [session opts]
  (with-open [out (ByteArrayOutputStream.)]
    (d/serialize-rulebase session (df/create-session-serializer out))
    (with-open [in (ByteArrayInputStream. (.toByteArray out))]
      (d/deserialize-rulebase (df/create-session-serializer in) opts))))

(defn- fire-out-query
  [session & facts]
  (-> session
      (r/insert-all facts)
      r/fire-rules
      (r/query "out-query")
      set))

(deftest test-hash-keys-without-a-key-fn
  (let [expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[rule-a out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache
                                 :hash-expr-fn (fn [x] (hash [::salted x]))])]
    (testing "each expression is keyed by `:hash-expr-fn` of its form and compilation-ctx, as before"
      (is (seq @expr-cache))
      (is (every? (fn [[h1 h2 :as k]]
                    (and (= 2 (count k)) (int? h1) (int? h2)))
                  (keys @expr-cache))))
    (testing "the compilation-ctxs hold no key"
      (is (every? nil? (get-stored-cache-keys (get-node-expr-fn-lookup session)))))
    (is (= #{{:?out {:type :out :v 2}}}
           (fire-out-query session {:type :in/a :v 1})))))

(defn- ->rule-with-test-condition
  "Returns a rule on `fact-type` with a `(pos? ?v)` test condition. The same test condition after
   different first conditions makes two test nodes, whose expressions and compilation-ctxs are
   equal, so their keys are too."
  [rule-name fact-type]
  {:name rule-name
   :ns-name (ns-name *ns*)
   :lhs [{:type fact-type
          :constraints '[(= ?v v)]
          :args '[{:keys [v]}]}
         {:constraints '[(pos? ?v)]}]
   :rhs '(clara.rules/insert! {:type :out :v ?v})})

(defn- get-test-node-fns
  [session]
  (keep (fn [[[_ expr-kind] [compiled-fn]]]
          (when (= :test-expr expr-kind) compiled-fn))
        (get-node-expr-fn-lookup session)))

(defn- build-test-condition-session
  "Builds a session of two rules that share a test condition, with `opts` added to the options of
   `clara.rules.compiler/mk-session`."
  [opts]
  (com/mk-session (into [[(->rule-with-test-condition "rule-x" :in/x)
                          (->rule-with-test-condition "rule-y" :in/y)
                          out-query]
                         :fact-type-fn :type
                         :cache false]
                        cat
                        opts)))

(deftest test-equal-hash-keys-in-one-batch-share-a-fn
  (let [session (build-test-condition-session {:compiler-cache (cache/basic-cache-factory {})})
        test-fns (get-test-node-fns session)]
    (is (= 2 (count test-fns)))
    (is (apply identical? test-fns))
    (is (= #{{:?out {:type :out :v 1}} {:?out {:type :out :v 2}}}
           (fire-out-query session {:type :in/x :v 1} {:type :in/y :v 2} {:type :in/x :v -1})))))

(deftest test-sharing-does-not-depend-on-batches
  ;; With one expression per batch, the two equal test expressions are eval'd in different batches.
  (doseq [[key-desc key-opts] [["hash keys" {}]
                               ["`:expr-sharing-key-fn` keys" {:expr-sharing-key-fn ->form-key}]]
          forms-per-eval [1 5000]]
    (testing (format "%s, %d forms per eval" key-desc forms-per-eval)
      (let [test-fns (-> key-opts
                         (assoc :compiler-cache (cache/basic-cache-factory {})
                                :forms-per-eval forms-per-eval)
                         build-test-condition-session
                         get-test-node-fns)]
        (is (= 2 (count test-fns)))
        (is (apply identical? test-fns))))))

(deftest test-expr-sharing-key-fn-without-a-compiler-cache
  (testing "equal keys share one fn within a compile, across batches"
    (doseq [forms-per-eval [1 5000]]
      (let [session (build-test-condition-session {:compiler-cache false
                                                   :expr-sharing-key-fn ->form-key
                                                   :forms-per-eval forms-per-eval})]
        (is (apply identical? (get-test-node-fns session))))))
  (testing "no fn is kept between compiles"
    (let [build-session #(build-test-condition-session {:compiler-cache false
                                                        :expr-sharing-key-fn ->form-key})]
      (is (not (identical? (first (get-test-node-fns (build-session)))
                           (first (get-test-node-fns (build-session))))))))
  (testing "without a key fn, nothing is shared, as before"
    (let [test-fns (get-test-node-fns (build-test-condition-session {:compiler-cache false}))]
      (is (not (apply identical? test-fns))))))

(deftest test-restore-hits-the-built-expressions
  (let [expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[rule-a rule-b out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache
                                 :expr-sharing-key-fn ->form-key])
        cached-before-restore (count @expr-cache)
        restored (rulebase-serde session {:fact-type-fn :type
                                          :compiler-cache expr-cache
                                          :expr-sharing-key-fn ->form-key})]
    (testing "a restore evals nothing the build evaled"
      (is (= cached-before-restore (count @expr-cache))))
    (testing "the restored rulebase holds the built fns"
      (is (= (->> session get-node-expr-fn-lookup (into {} (map (fn [[k [f]]] [k f]))))
             (->> restored :node-expr-fn-lookup (into {} (map (fn [[k [f]]] [k f])))))))
    (testing "no compilation-ctx stores a cache key"
      (is (every? nil? (get-stored-cache-keys (get-node-expr-fn-lookup session)))))))

(deftest test-restore-hits-with-strict-equiv-keys
  ;; Keys that count metadata, here on forms read with type hints and source positions, are equal
  ;; again for the forms that a serialized rulebase restores.
  (let [->expr-strict-equiv (expr/->expr-strict-equiv-builder)
        ->strict-key (fn [{:keys [expr-kind expr ns-name]}]
                       [expr-kind (->expr-strict-equiv expr) ns-name])
        hinted-rule (assoc rule-a
                           :name "hinted-rule"
                           :lhs [{:type :in/c
                                  :constraints (read-string "[(= ?v ^long v) (pos? v)]")
                                  :args '[{:keys [v]}]}]
                           :rhs (read-string "(clara.rules/insert! {:type :out :v (inc ^long ?v)})"))
        expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[rule-a hinted-rule out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache
                                 :expr-sharing-key-fn ->strict-key])
        cached-before-restore (count @expr-cache)
        restored (rulebase-serde session {:fact-type-fn :type
                                          :compiler-cache expr-cache
                                          :expr-sharing-key-fn ->strict-key})]
    (testing "a restore evals nothing the build evaled"
      (is (= cached-before-restore (count @expr-cache))))
    (testing "the restored rulebase holds the built fns"
      (is (= (->> session get-node-expr-fn-lookup (into {} (map (fn [[k [f]]] [k f]))))
             (->> restored :node-expr-fn-lookup (into {} (map (fn [[k [f]]] [k f])))))))))

(deftest test-warm-restore-without-the-rule-namespace
  ;; Every expression is in the cache, so the restore evals nothing, and needs no namespace to eval
  ;; in.
  (let [rule-ns-name 'clara.test-expr-cache.removed
        _ (binding [*ns* (create-ns rule-ns-name)] (refer 'clojure.core))
        expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[(assoc rule-a :ns-name rule-ns-name) out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache
                                 :expr-sharing-key-fn ->form-key])
        _ (remove-ns rule-ns-name)
        restored (rulebase-serde session {:fact-type-fn :type
                                          :compiler-cache expr-cache
                                          :expr-sharing-key-fn ->form-key})]
    (is (= (->> session get-node-expr-fn-lookup (into {} (map (fn [[k [f]]] [k f]))))
           (->> restored :node-expr-fn-lookup (into {} (map (fn [[k [f]]] [k f]))))))))

(deftest test-a-stored-cache-key-is-dropped
  ;; As a compilation-ctx from an earlier version holds one.
  (let [key->expr {[1 :test-expr] ['(fn* TN-TE [?__token__ ?__env__] true)
                                   {:cache-key [1 2]}]}]
    (doseq [[key-desc key-opts] [["hash keys" {}]
                                 ["`:expr-sharing-key-fn` keys" {:expr-sharing-key-fn ->form-key}]]]
      (testing key-desc
        (let [compiled (com/compile-exprs key->expr (assoc key-opts
                                                           :compiler-cache (cache/basic-cache-factory {})))]
          (is (every? nil? (get-stored-cache-keys compiled))))))))

(defn- ->rule-with-bound
  "Returns a rule whose condition is `(> v bound)`, so each `bound` makes a distinct alpha
   expression. Every such rule has the same RHS."
  [bound]
  {:name (str "rule-with-bound-" bound)
   :ns-name (:ns-name rule-a)
   :lhs [{:type :in/a
          :constraints [(list '> 'v bound)]
          :args '[{:keys [v]}]}]
   :rhs '(clara.rules/insert! {:type :out})})

(deftest test-batches-are-full-after-cache-hits
  (let [expr-cache (cache/basic-cache-factory {})
        build-session (fn [bounds]
                        (com/mk-session [(mapv ->rule-with-bound bounds)
                                         :fact-type-fn :type
                                         :cache false
                                         :compiler-cache expr-cache
                                         :expr-sharing-key-fn ->form-key
                                         :forms-per-eval 2]))
        _ (build-session (range 0 10 2))
        batch-sizes (atom [])
        core-eval eval]
    (with-redefs [eval (fn [form]
                         (swap! batch-sizes conj (count form))
                         (core-eval form))]
      (build-session (range 10)))
    (testing "the 5 alpha expressions not cached, of 10, fill batches of 2, cache hits taking none"
      (is (= [2 2 1] @batch-sizes)))))

(deftest test-same-rhs-in-one-namespace-shares-a-fn
  (let [session (com/mk-session [[rule-a rule-b out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache (cache/basic-cache-factory {})
                                 :expr-sharing-key-fn ->form-key])]
    (is (identical? (get (get-rhs-fns-by-rule session) "rule-a")
                    (get (get-rhs-fns-by-rule session) "rule-b")))
    (is (= #{{:?out {:type :out :v 2}} {:?out {:type :out :v 3}}}
           (fire-out-query session {:type :in/a :v 1} {:type :in/b :v 2})))))

(deftest test-same-rhs-in-other-namespaces-does-not-share
  (let [other-ns (create-ns 'clara.test-expr-cache.other)
        _ (binding [*ns* other-ns] (refer 'clojure.core))
        session (com/mk-session [[rule-a (assoc rule-b :ns-name (ns-name other-ns)) out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache (cache/basic-cache-factory {})
                                 :expr-sharing-key-fn ->form-key])]
    (is (not (identical? (get (get-rhs-fns-by-rule session) "rule-a")
                         (get (get-rhs-fns-by-rule session) "rule-b"))))))

(deftest test-expr-sharing-key-fn-option
  (let [calls (atom [])
        expr-cache (cache/basic-cache-factory {})]
    (com/mk-session [[rule-a out-query]
                     :fact-type-fn :type
                     :cache false
                     :compiler-cache expr-cache
                     :hash-expr-fn (constantly 0)
                     :expr-sharing-key-fn (fn [key-input]
                                            (swap! calls conj key-input)
                                            (->form-key key-input))])
    (testing "called once per expression with its kind, form, and the namespace name of an RHS"
      (is (= #{#{:expr-kind :expr} #{:expr-kind :expr :ns-name}}
             (into #{} (map (comp set keys)) @calls)))
      (is (= #{'clara.test-expr-cache}
             (into #{} (keep :ns-name) @calls)))
      (is (= #{:alpha-expr :action-expr}
             (into #{} (map :expr-kind) @calls))))
    (testing "its keys are the cache keys, and `:hash-expr-fn` keys no expression"
      (is (= (set (map ->form-key @calls))
             (set (keys @expr-cache)))))))

(deftest test-nil-or-false-key-compiles-uncached
  (doseq [no-key [nil false]]
    (testing (format "a %s key" (pr-str no-key))
      (let [expr-cache (cache/basic-cache-factory {})
            session (com/mk-session [[rule-a rule-b out-query]
                                     :fact-type-fn :type
                                     :cache false
                                     :compiler-cache expr-cache
                                     :expr-sharing-key-fn (constantly no-key)])]
        (is (empty? @expr-cache))
        (testing "an expression without a key shares no fn"
          (is (not (identical? (get (get-rhs-fns-by-rule session) "rule-a")
                               (get (get-rhs-fns-by-rule session) "rule-b")))))
        (is (= #{{:?out {:type :out :v 2}}}
               (fire-out-query session {:type :in/a :v 1})))))))

(deftest test-unkeyed-expression-shares-with-no-keyed-one
  ;; The key of the second expression is the node expression key of the first, which has no key.
  (let [key->expr {[1 :test-expr] ['(fn* TN-TE-1 [] 1) {}]
                   [2 :test-expr] ['(fn* TN-TE-2 [] 2) {}]}
        compiled (com/compile-exprs key->expr
                                    {:compiler-cache false
                                     :expr-sharing-key-fn (fn [{:keys [expr]}]
                                                            (when (= 'TN-TE-2 (second expr))
                                                              [1 :test-expr]))})]
    (is (= {[1 :test-expr] 1
            [2 :test-expr] 2}
           (update-vals compiled (fn [[compiled-fn]] (compiled-fn)))))))

(deftest test-lhs-eval-namespace
  ;; An LHS leaves clojure.core symbols unqualified; they resolve to clojure.core whatever
  ;; namespace the compiling thread is in.
  (let [shadowing-ns (create-ns 'clara.test-expr-cache.shadowing)
        _ (binding [*ns* shadowing-ns]
            (refer 'clojure.core :exclude '[pos?])
            (intern shadowing-ns 'pos? (fn [_] (throw (ex-info "shadowed pos? called" {})))))
        session (binding [*ns* shadowing-ns]
                  (com/mk-session [[rule-a out-query]
                                   :fact-type-fn :type
                                   :cache false
                                   :compiler-cache false]))]
    (is (= #{{:?out {:type :out :v 2}}}
           (fire-out-query session {:type :in/a :v 1})))))

(defn- build-session-recording-requires
  "Builds a session of `rules` with no expression cache, recording each symbol passed to
  `requiring-resolve` while it builds. Returns `{:session :required}`."
  [rules]
  (let [required (atom [])
        requiring-resolve* requiring-resolve
        session (with-redefs [requiring-resolve (fn [sym]
                                                  (swap! required conj sym)
                                                  (requiring-resolve* sym))]
                  (com/mk-session [rules
                                   :fact-type-fn :type
                                   :cache false
                                   :compiler-cache false]))]
    {:session session
     :required @required}))

(deftest test-unresolved-handler-in-an-existing-namespace
  ;; As for rules loaded from data: the namespace exists, the rule var does not, and the
  ;; namespace is not on the classpath under its name.
  (let [data-ns (create-ns 'clara.test-expr-cache.from-data)
        _ (binding [*ns* data-ns] (refer 'clojure.core))
        {:keys [session required]} (build-session-recording-requires
                                    [(assoc rule-a
                                            :ns-name (ns-name data-ns)
                                            :handler 'clara.test-expr-cache.from-data/rule-a)
                                     out-query])]
    (testing "the namespace is not required again"
      (is (empty? required)))
    (testing "the RHS is eval'd"
      (is (= #{{:?out {:type :out :v 2}}}
             (fire-out-query session {:type :in/a :v 1}))))))

(declare unbound-rule-handler)

(deftest test-unbound-handler-is-not-precompiled
  ;; As for a rule var that is only declared.
  (let [{:keys [session]} (build-session-recording-requires
                           [(assoc rule-a :handler `unbound-rule-handler)
                            out-query])]
    (testing "the RHS is eval'd"
      (is (= #{{:?out {:type :out :v 2}}}
             (fire-out-query session {:type :in/a :v 1}))))))

(deftest test-handler-in-a-missing-namespace
  (let [{:keys [session required]} (build-session-recording-requires
                                    [(assoc rule-a :handler 'clara.test-expr-cache.never-defined/rule-a)
                                     out-query])]
    (testing "a namespace that does not exist is required from the classpath"
      (is (= ['clara.test-expr-cache.never-defined/rule-a] required)))
    (testing "when it is not there, the RHS is eval'd"
      (is (= #{{:?out {:type :out :v 2}}}
             (fire-out-query session {:type :in/a :v 1}))))))
