(ns clara.test-expr-cache
  (:require [clara.rules :as r]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.durability :as d]
            [clara.rules.durability.fressian :as df]
            [clara.rules.engine :as eng]
            [clara.rules.schema :as schema]
            [clojure.core.cache.wrapped :as cache]
            [clojure.test :refer [deftest is testing]])
  (:import [clara.rules.compiler.expr ExprStrictEquiv]
           [clara.rules.engine ProductionNode]
           [java.io ByteArrayInputStream ByteArrayOutputStream]))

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

(defn- get-evaled-fns-by-key
  "A map of each node expression key of `node-expr-fn-lookup` to its fn, for each expression that is
   eval'd. An expr spec's fn is not cached, but built from the spec by each build and restore, so it
   is left out."
  [node-expr-fn-lookup]
  (into {}
        (keep (fn [[[_ expr-kind :as node-expr-key] [compiled-fn compilation-ctx]]]
                (when-not (schema/expr-spec? (get compilation-ctx expr-kind))
                  [node-expr-key compiled-fn])))
        node-expr-fn-lookup))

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

(deftest test-strict-equiv-keys-by-default
  (let [expr-cache (cache/basic-cache-factory {})
        hashed (atom 0)
        session (com/mk-session [[rule-a out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache
                                 :hash-expr-fn (fn [x]
                                                 (swap! hashed inc)
                                                 (hash x))])]
    (testing "each expression is keyed by its kind, RHS namespace and strictly equivalent form"
      (let [cached @expr-cache]
        (is (seq cached))
        (is (every? (fn [[_ _ form-key]] (instance? ExprStrictEquiv form-key)) (keys cached)))
        ;; `out-query`'s production node has an RHS with no namespace.
        (is (= #{[:alpha-expr nil] [:action-expr 'clara.test-expr-cache] [:action-expr nil]}
               (into #{}
                     (map (fn [[expr-kind nspace]] [expr-kind nspace]))
                     (keys cached))))))
    (testing "`:hash-expr-fn` keys no expression"
      (is (zero? @hashed)))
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
   `com/mk-session`."
  [opts]
  (com/mk-session (into [[(->rule-with-test-condition "rule-x" :in/x)
                          (->rule-with-test-condition "rule-y" :in/y)
                          out-query]
                         :fact-type-fn :type
                         :cache false]
                        cat
                        opts)))

(deftest test-equal-keys-in-one-batch-share-a-fn
  (let [session (build-test-condition-session {:compiler-cache (cache/basic-cache-factory {})})
        test-fns (get-test-node-fns session)]
    (is (= 2 (count test-fns)))
    (is (apply identical? test-fns))
    (is (= #{{:?out {:type :out :v 1}} {:?out {:type :out :v 2}}}
           (fire-out-query session {:type :in/x :v 1} {:type :in/y :v 2} {:type :in/x :v -1})))))

(deftest test-sharing-does-not-depend-on-batches
  ;; With one expression per batch, the two equal test expressions are eval'd in different batches.
  (doseq [forms-per-eval [1 5000]]
    (testing (format "%d forms per eval" forms-per-eval)
      (let [test-fns (-> {:compiler-cache (cache/basic-cache-factory {})
                          :forms-per-eval forms-per-eval}
                         build-test-condition-session
                         get-test-node-fns)]
        (is (= 2 (count test-fns)))
        (is (apply identical? test-fns))))))

(deftest test-sharing-without-a-compiler-cache
  (testing "equal keys share one fn within a compile, across batches"
    (doseq [forms-per-eval [1 5000]]
      (let [session (build-test-condition-session {:compiler-cache false
                                                   :forms-per-eval forms-per-eval})]
        (is (apply identical? (get-test-node-fns session))))))
  (testing "no fn is kept between compiles"
    (let [build-session #(build-test-condition-session {:compiler-cache false})]
      (is (not (identical? (first (get-test-node-fns (build-session)))
                           (first (get-test-node-fns (build-session)))))))))

(defn- compile-unshared-pair
  "Compiles the forms `a` and `b` as two test node expressions with no expression cache, and
   returns their two compiled fns."
  [a b]
  (let [compiled (com/compile-exprs {[1 :test-expr] [a {}]
                                     [2 :test-expr] [b {}]}
                                    {:compiler-cache false})]
    [(first (get compiled [1 :test-expr]))
     (first (get compiled [2 :test-expr]))]))

(deftest test-forms-that-compile-differently-do-not-share
  ;; Each pair is `=`, so a key compared by `=` would share one fn between them.
  (testing "a vector and a list"
    (let [[vector-fn list-fn] (compile-unshared-pair '(fn* [] (quote [1 2]))
                                                     '(fn* [] (quote (1 2))))]
      (is (vector? (vector-fn)))
      (is (seq? (list-fn)))))
  (testing "a long and a BigInt"
    (let [[long-fn bigint-fn] (compile-unshared-pair '(fn* [] 1) '(fn* [] 1N))]
      (is (instance? Long (long-fn)))
      (is (instance? clojure.lang.BigInt (bigint-fn)))))
  (testing "0.0 and -0.0"
    (let [[zero-fn negative-zero-fn] (compile-unshared-pair '(fn* [] 0.0) '(fn* [] -0.0))]
      (is (zero? (Double/compare 0.0 (zero-fn))))
      (is (zero? (Double/compare -0.0 (negative-zero-fn))))))
  (testing "a type hint"
    (let [[string-fn char-sequence-fn] (compile-unshared-pair
                                        (read-string "(fn* [x] (.length ^String x))")
                                        (read-string "(fn* [x] (.length ^CharSequence x))"))]
      (is (not (identical? string-fn char-sequence-fn)))
      (is (= 2 (string-fn "ab") (char-sequence-fn (StringBuilder. "ab")))))))

(deftest test-restore-hits-the-built-expressions
  (let [expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[rule-a rule-b out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache])
        cached-before-restore (count @expr-cache)
        restored (rulebase-serde session {:fact-type-fn :type
                                          :compiler-cache expr-cache})]
    (testing "a restore evals nothing the build evaled"
      (is (= cached-before-restore (count @expr-cache))))
    (testing "the restored rulebase holds the built fns"
      (is (= (-> session get-node-expr-fn-lookup get-evaled-fns-by-key)
             (-> restored :node-expr-fn-lookup get-evaled-fns-by-key))))
    (testing "no compilation-ctx stores a cache key"
      (is (every? nil? (get-stored-cache-keys (get-node-expr-fn-lookup session)))))))

(deftest test-restore-hits-with-hinted-forms
  ;; Keys count metadata, here on forms read with type hints and source positions, and are equal
  ;; again for the forms that a serialized rulebase restores.
  (let [hinted-rule (assoc rule-a
                           :name "hinted-rule"
                           :lhs [{:type :in/c
                                  :constraints (read-string "[(= ?v ^long v) (pos? v)]")
                                  :args '[{:keys [v]}]}]
                           :rhs (read-string "(clara.rules/insert! {:type :out :v (inc ^long ?v)})"))
        expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[rule-a hinted-rule out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache])
        cached-before-restore (count @expr-cache)
        restored (rulebase-serde session {:fact-type-fn :type
                                          :compiler-cache expr-cache})]
    (testing "a restore evals nothing the build evaled"
      (is (= cached-before-restore (count @expr-cache))))
    (testing "the restored rulebase holds the built fns"
      (is (= (-> session get-node-expr-fn-lookup get-evaled-fns-by-key)
             (-> restored :node-expr-fn-lookup get-evaled-fns-by-key))))))

(deftest test-warm-restore-without-the-rule-namespace
  ;; Every expression is in the cache, so the restore evals nothing, and needs no namespace to eval
  ;; in.
  (let [rule-ns-name 'clara.test-expr-cache.removed
        _ (binding [*ns* (create-ns rule-ns-name)] (refer 'clojure.core))
        expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[(assoc rule-a :ns-name rule-ns-name) out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache])
        _ (remove-ns rule-ns-name)
        restored (rulebase-serde session {:fact-type-fn :type
                                          :compiler-cache expr-cache})]
    (is (= (-> session get-node-expr-fn-lookup get-evaled-fns-by-key)
           (-> restored :node-expr-fn-lookup get-evaled-fns-by-key)))))

(deftest test-a-stored-cache-key-is-dropped
  ;; As a compilation-ctx from an earlier version holds one.
  (let [key->expr {[1 :test-expr] ['(fn* TN-TE [?__token__ ?__env__] true)
                                   {:cache-key [1 2]}]}
        compiled (com/compile-exprs key->expr {:compiler-cache (cache/basic-cache-factory {})})]
    (is (every? nil? (get-stored-cache-keys compiled)))))

(defn- ->legacy-test-expr
  "A test node expression as Clara 1.7.x generated it for node `node-id`: the id is metadata of the
   fn name. `fn-head`, `fn-name`, and `fn-name-meta` override parts of that shape."
  ([node-id]
   (->legacy-test-expr node-id {}))
  ([node-id {:keys [fn-head fn-name fn-name-meta]
             :or {fn-head `fn
                  fn-name 'TN-TE
                  fn-name-meta {:node-id node-id}}}]
   (list fn-head (with-meta fn-name fn-name-meta) '[?__token__ ?__env__] true)))

(defn- restore-test-exprs
  "Restores test node expressions `[node-id expr]` with `d/reconstruct-node-expr-fn-lookup`."
  [node-id+exprs]
  (-> (into {}
            (map (fn [[node-id expr]]
                   [[node-id :test-expr] {:test-expr expr}]))
            node-id+exprs)
      (d/reconstruct-node-expr-fn-lookup {:compiler-cache false})))

(defn- get-restored-test-expr
  "Returns the form that the restored compilation-ctx of test node `node-id` holds."
  [restored node-id]
  (-> restored
      (get [node-id :test-expr])
      second
      :test-expr))

(deftest test-restored-legacy-node-ids-share
  (let [restored (restore-test-exprs [[1 (->legacy-test-expr 1)]
                                      [2 (->legacy-test-expr 2)]])]
    (testing "equal forms that differ only by their node id share one fn"
      (is (identical? (first (get restored [1 :test-expr]))
                      (first (get restored [2 :test-expr])))))
    (testing "the restored compilation-ctxs hold the forms without node ids"
      (is (= [nil nil]
             (mapv #(-> restored (get-restored-test-expr %) second meta)
                   [1 2]))))))

(deftest test-restore-strips-only-the-node-s-own-id
  (testing "any fn head, and any name, has the node's own id removed"
    (doseq [overrides [{:fn-head 'fn}
                       {:fn-head 'fn*}
                       {:fn-name 'any-name}]]
      (let [restored (restore-test-exprs [[1 (->legacy-test-expr 1 overrides)]])]
        (is (nil? (-> restored (get-restored-test-expr 1) second meta))
            (pr-str overrides)))))
  (testing "other metadata of the name is kept"
    (let [restored (restore-test-exprs [[1 (->legacy-test-expr 1 {:fn-name-meta {:node-id 1
                                                                                 :other true}})]])]
      (is (= {:other true}
             (-> restored (get-restored-test-expr 1) second meta)))))
  (testing "a form that is not a fn, or whose name has another node's id, is kept as it is"
    (doseq [overrides [{:fn-head `comment}
                       {:fn-name-meta {:node-id 3}}]]
      (let [expr (->legacy-test-expr 1 overrides)
            restored (restore-test-exprs [[1 expr]])]
        (is (identical? expr (get-restored-test-expr restored 1))
            (pr-str overrides))))))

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
                                 :compiler-cache (cache/basic-cache-factory {})])]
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
                                 :compiler-cache (cache/basic-cache-factory {})])]
    (is (not (identical? (get (get-rhs-fns-by-rule session) "rule-a")
                         (get (get-rhs-fns-by-rule session) "rule-b"))))))

(defn- expr-form?
  "Returns true when `form` is a generated node expression, a fn form, rather than a node
   description, a production, or a condition and its env, which are maps and vectors."
  [form]
  (and (seq? form)
       (contains? #{'fn 'fn* `fn} (first form))))

(deftest test-compile-equiv-fn-option
  (let [expr-forms (atom [])
        default-compile-equiv-fn (expr/->expr-strict-equiv-builder)
        expr-cache (cache/basic-cache-factory {})
        session (com/mk-session [[rule-a out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache expr-cache
                                 :compile-equiv-fn (fn [{:keys [form] :as m}]
                                                     (when (expr-form? form)
                                                       (swap! expr-forms conj form))
                                                     (default-compile-equiv-fn m))])]
    (testing "called with a map of the `:form` of each eval'd expression, none precompiled here"
      (is (= (count (get-evaled-fns-by-key (get-node-expr-fn-lookup session)))
             (count @expr-forms))))
    (testing "what it returns for a form is the form's part of its cache key"
      (is (= (set (map #(default-compile-equiv-fn {:form %}) @expr-forms))
             (into #{} (map (fn [[_ _ form-key]] form-key)) (keys @expr-cache)))))))

(defn- count-nodes-and-fns
  "The number of nodes of `session`, of its production nodes, and of the distinct fns of its node
   expressions."
  [session]
  (let [{:keys [id-to-node production-nodes node-expr-fn-lookup]} (-> session eng/components :rulebase)]
    {:nodes (count id-to-node)
     :production-nodes (count production-nodes)
     :fns (count (into #{} (map (comp System/identityHashCode first)) (vals node-expr-fn-lookup)))}))

(deftest test-nil-shares-with-nothing
  ;; rule-x and rule-y have the same alpha condition, test condition and RHS. The unnamed rule twice
  ;; is one production when deduped; a named one twice would throw for its non-unique name.
  (let [unnamed-rule (dissoc (->rule-with-test-condition nil :in/x) :name)
        productions [(->rule-with-test-condition "rule-x" :in/x)
                     (->rule-with-test-condition "rule-y" :in/x)
                     unnamed-rule
                     unnamed-rule
                     out-query]
        build-session (fn [opts]
                        (com/mk-session (into [productions :fact-type-fn :type :cache false] cat opts)))
        expr-cache (cache/basic-cache-factory {})
        shared (count-nodes-and-fns (build-session {:compiler-cache false}))
        unshared-session (build-session {:compiler-cache expr-cache
                                         :compile-equiv-fn (constantly nil)})
        unshared (count-nodes-and-fns unshared-session)]
    (testing "by default the rules share nodes and fns, and the unnamed rule is deduped"
      (is (= 3 (:production-nodes shared)))
      (is (< (:nodes shared) (:nodes unshared)))
      (is (< (:fns shared) (:fns unshared))))
    (testing "a nil key dedupes no production"
      (is (= 4 (:production-nodes unshared))))
    (testing "a nil key shares no fn and caches none"
      (is (= (count (get-node-expr-fn-lookup unshared-session)) (:fns unshared)))
      (is (empty? @expr-cache)))
    (is (= #{{:?out {:type :out :v 1}}}
           (fire-out-query unshared-session {:type :in/x :v 1})))))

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

(deftest test-false-compile-equiv-fn-shares-unlike-nil
  ;; Only `nil` means "share with nothing"; `false` is a regular sharing key everywhere.
  (let [make-id-fn #(let [c (atom 0)] (fn [] (swap! c inc)))
        rules #{(->rule-with-test-condition "rule-x" :in/x)
                (->rule-with-test-condition "rule-y" :in/y)}]
    (testing "beta and alpha graphs share nodes keyed by `false`"
      ;; Under root 0, both rules' first condition share 1 beta node, and both test nodes share 1.
      ;; Plus the virtual root 0 -> 3 entries in :id-to-condition-node.
      (let [false-beta (com/to-beta-graph rules
                                          (make-id-fn)
                                          {:compile-equiv-fn (constantly false)})
            two-fact-beta (com/to-beta-graph rules (make-id-fn))]
        (is (= 3 (count (:id-to-condition-node false-beta))))
        (is (= 1 (count (com/to-alpha-graph two-fact-beta
                                            (make-id-fn)
                                            {:compile-equiv-fn (constantly false)})))
            "`false` shares alpha nodes")
        (is (= 2 (count (com/to-alpha-graph two-fact-beta
                                            (make-id-fn)
                                            {:compile-equiv-fn (constantly nil)})))
            "`nil` shares no alpha nodes")))
    (testing "expressions keyed by `false` share one fn and cache under `false`"
      (let [expr-cache (cache/basic-cache-factory {})
            compiled (com/compile-exprs {[1 :test-expr] ['(fn* [] true) {}]
                                         [2 :test-expr] ['(fn* [] false) {}]}
                                        {:compiler-cache expr-cache
                                         :compile-equiv-fn (constantly false)})]
        (is (identical? (first (get compiled [1 :test-expr]))
                        (first (get compiled [2 :test-expr]))))
        (is (= #{[:test-expr nil false]} (set (keys @expr-cache))))))
    (testing "productions keyed by `false` are deduped"
      (let [unnamed-a (dissoc rule-a :name)
            unnamed-b (dissoc rule-b :name)
            session (com/mk-session [[unnamed-a unnamed-b]
                                     :fact-type-fn :type
                                     :cache false
                                     :compiler-cache false
                                     :compile-equiv-fn (constantly false)])]
        (is (= 1 (count (-> session eng/components :rulebase :productions))))))))

(deftest test-restore-with-compile-equiv-fn
  (let [session (com/mk-session [[rule-a rule-b out-query]
                                 :fact-type-fn :type
                                 :cache false
                                 :compiler-cache false])]
    (testing "restoring with `(constantly nil)` shares no fns and populates no expression cache"
      (let [expr-cache (cache/basic-cache-factory {})
            restored-rb (rulebase-serde session {:fact-type-fn :type
                                                 :compiler-cache expr-cache
                                                 :compile-equiv-fn (constantly nil)})
            restored-session (d/assemble-restored-session restored-rb {})
            rhs-fns (get-rhs-fns-by-rule restored-session)]
        (is (empty? @expr-cache))
        (is (not (identical? (get rhs-fns "rule-a") (get rhs-fns "rule-b"))))
        (is (= #{{:?out {:type :out :v 2}} {:?out {:type :out :v 3}}}
               (fire-out-query restored-session {:type :in/a :v 1} {:type :in/b :v 2})))))
    (testing "restoring with default `:compile-equiv-fn` shares equal RHS fns"
      (let [expr-cache (cache/basic-cache-factory {})
            restored-rb (rulebase-serde session {:fact-type-fn :type
                                                 :compiler-cache expr-cache})
            restored-session (d/assemble-restored-session restored-rb {})
            rhs-fns (get-rhs-fns-by-rule restored-session)]
        (is (seq @expr-cache))
        (is (identical? (get rhs-fns "rule-a") (get rhs-fns "rule-b")))
        (is (= #{{:?out {:type :out :v 2}} {:?out {:type :out :v 3}}}
               (fire-out-query restored-session {:type :in/a :v 1} {:type :in/b :v 2})))))))

(deftest test-deterministic-dedupe-and-eval-order
  (let [core-eval eval]
    (testing "of equal-keyed expressions, the lowest `[node-id expr-kind]` is always eval'd"
      (let [entry-2 [[2 :test-expr] [(with-meta '(fn* [] :ok) {:line 2}) {}]]
            entry-10 [[10 :test-expr] [(with-meta '(fn* [] :ok) {:line 10}) {}]]]
        (doseq [entries [[entry-10 entry-2]
                         [entry-2 entry-10]]]
          (let [evaled-lines (atom [])
                key->expr (apply array-map (apply concat entries))]
            (with-redefs [eval (fn [forms]
                                 (swap! evaled-lines into (map (comp :line meta) forms))
                                 (core-eval forms))]
              (com/compile-exprs key->expr {:compiler-cache false}))
            (is (= [2] @evaled-lines))))))
    (testing "distinct expressions in one namespace are eval'd in ascending `[node-id expr-kind]` order"
      (let [evaled-results (atom [])
            key->expr (array-map [30 :test-expr] ['(fn* [] 30) {}]
                                 [10 :test-expr] ['(fn* [] 10) {}]
                                 [20 :test-expr] ['(fn* [] 20) {}])]
        (with-redefs [eval (fn [forms]
                             (let [fns (core-eval forms)]
                               (swap! evaled-results into (map #(%) fns))
                               fns))]
          (com/compile-exprs key->expr {:compiler-cache false}))
        (is (= [10 20 30] @evaled-results))))))
