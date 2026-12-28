(ns clara.test-compiler
  (:require [clojure.test :refer [deftest testing is]]
            [clara.tools.testing-utils :as tu]
            [clara.rules :as r]
            [clara.rules.engine :as eng]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.dsl :as dsl]
            [clojure.core.cache.wrapped :as cache]
            [clojure.string :as str]
            #_{:clj-kondo/ignore [:unused-namespace]}
            [clara.rules.accumulators :as acc]
            [clojure.main :as m])
  (:import [clara.rules.engine
            AlphaNode
            TestNode
            AccumulateNode
            AccumulateWithJoinFilterNode
            ProductionNode
            NegationWithJoinFilterNode
            ExpressionJoinNode
            RootJoinNode]))

(deftest test-resolve-cache-opt-out-semantics
  ;; The :cache (session) and :compiler-cache options share these semantics via
  ;; resolve-cache: nil/true select the shared default, a supplied cache is used
  ;; as-is, and false disables caching. false must NOT fall through to the
  ;; default -- that was a bug where (or option default) swallowed false.
  (let [default (cache/basic-cache-factory {})
        supplied (cache/basic-cache-factory {})]
    (is (identical? default (#'com/resolve-cache nil default))
        "nil selects the default cache")
    (is (identical? default (#'com/resolve-cache true default))
        "true selects the default cache")
    (is (identical? supplied (#'com/resolve-cache supplied default))
        "a caller-supplied cache is used as-is")
    (is (false? (#'com/resolve-cache false default))
        "false disables caching rather than falling through to the default")))

(deftest test-mk-session-hashes-for-the-session-cache-only
  (let [hashed (atom 0)
        counting-hash (fn counting-hash [x]
                        (swap! hashed inc)
                        (hash x))
        query (dsl/parse-query [] [[?a <- ::a]])]
    (com/mk-session [[query] :cache false :compiler-cache false :hash-expr-fn counting-hash])
    (is (zero? @hashed)
        "no session cache and no expression cache, nothing to key")
    (com/mk-session [[query]
                     :cache (cache/basic-cache-factory {})
                     :compiler-cache false
                     :hash-expr-fn counting-hash])
    (is (= 2 @hashed)
        "a session cache keys the session by a hash of the productions and one of the options")
    (reset! hashed 0)
    (com/mk-session [[query]
                     :cache false
                     :compiler-cache (cache/basic-cache-factory {})
                     :hash-expr-fn counting-hash])
    (is (zero? @hashed)
        "an expression cache is keyed by strict equivalence, not by :hash-expr-fn")))

(defrecord WalkedFact [a b c])

(defn- flatten-by-tree-seq
  "The leaves of `form` as `expr/flatten-expression` returned them before it walked eagerly."
  [form]
  (filter (complement coll?) (tree-seq coll? seq form)))

(deftest test-expression-walks
  (let [forms ['(and (or (< ?a 1) (> ?b ?c)) {:k ?d ?e [?f #{?g}]} [1 2 (3 ?h)] (quote ?i))
               '{:a {:b [?x (quote (?y))]} ?z 3}
               (zipmap (range 20) (map #(symbol (format "?v%d" %)) (range 20)))
               (sorted-map 'c 1 'a '?q)
               (clojure.lang.MapEntry. '?k '?v)
               '?x
               nil
               []
               ()
               {}]]
    (doseq [form forms]
      (testing (pr-str form)
        (let [leaves (expr/flatten-expression form)]
          (is (seq? leaves))
          (is (= (flatten-by-tree-seq form) leaves)
              "the leaves of a form, in the order `tree-seq` visits them")
          (is (= (into #{} (comp (filter #(and (symbol? %) (= \? (first (name %)))))
                                 (map keyword))
                       leaves)
                 (expr/variables-as-keywords form)))))))
  (testing "the fields a condition uses, in the order of the type's fields"
    (is (= '[a c]
           (keys (expr/field-name->accessors-used WalkedFact '[(= ?x c) (< a (count [?y b-not-a-field]))]))))
    (is (= '{a .-a c .-c}
           (expr/field-name->accessors-used WalkedFact '[(= ?x c) (< a 1)])))
    (is (= {} (expr/field-name->accessors-used ::keyword-type '[(= ?x a)]))
        "a type with no fields uses none")))

(deftest test-non-equality-unifications
  (let [constraints '[;; Locally binds `?x`; alpha node evaluates it and hash-joins if needed.
                      (= ?x (:x this))
                      ;; Non-equality form, but `?x` is bound locally in this condition.
                      (> (:y this) ?x)
                      ;; Non-equality form referencing ancestor variable `?z`.
                      (> (:y this) ?z)
                      ;; Top-level `=`, but ancestor variable `?z` is nested inside non-equality
                      ;; `(inc ?z)`, so the alpha node cannot bind or hash-join on `?z`.
                      (= ?w (inc ?z))
                      ;; `=` nested inside non-equality `not`, so `?q` is not bound locally.
                      (not (= ?q (:q this)))
                      ;; Ancestor variable `?m` nested inside non-seq collections within `contains?`.
                      (contains? #{[?m]} (:m this))
                      (= ?v 1)]]
    (is (= '#{(> (:y this) ?z)
              (= ?w (inc ?z))
              (not (= ?q (:q this)))
              (contains? #{[?m]} (:m this))}
           (#'com/non-equality-unifications constraints))
        "each constraint that uses a variable no equality binds, within a form that is not an equality")))

;; See https://github.com/cerner/clara-rules/pull/451 for more info
(tu/def-rules-test test-nodes-have-named-fns
  {:rules [;; covers AlphaNode, ExpressionJoinNode and ProductionNode
           expression-node-rule [[[::a [{:keys [some-field]}] (= ?some-field some-field)]
                                  [::b [{:keys [another-field]}] (contains? another-field ?some-field)]]
                                 (r/insert! {:fact-type ::c})]
           ;; covers AccumulateNode, TestNode
           accum-test-rule [[[?cs <- (acc/all) :from [::c]]
                             [:test (seq ?cs)]]
                            (r/insert! {:fact-type ::d :vals ?cs})]
           ;; covers AccumulateWithJoinFilterNode
           accum-join-filter [[[::a [{:keys [some-field]}] (= ?some-field some-field)]
                               [?ds <- (acc/all) :from [::d [{:keys [another-field]}] (contains? another-field ?some-field)]]]
                              (r/insert! {:fact-type ::e :vals ?ds})]
           ;; covers NegationWithJoinFilter
           negation-join-filter [[[::e [{:keys [some-field]}] (= ?some-field some-field)]
                                  [:not [::d [{:keys [another-field]}] (contains? another-field ?some-field)]]]
                                 (r/insert! {:fact-type ::f})]]
   :queries []
   :sessions [base-session [expression-node-rule
                            accum-test-rule
                            accum-join-filter
                            negation-join-filter] {:fact-type-fn :fact-type}]}
  (let [get-node-fns (fn [node]
                       (condp instance? node
                         AlphaNode [(:activation node)]
                         TestNode [(:test node)]
                         AccumulateNode []
                         AccumulateWithJoinFilterNode [(:join-filter-fn node)]
                         ProductionNode [(:rhs node)]
                         NegationWithJoinFilterNode [(:join-filter-fn node)]
                         ExpressionJoinNode [(:join-filter-fn node)]
                         RootJoinNode []))]
    (doseq [node (-> base-session eng/components :rulebase :id-to-node vals)
            node-fn (get-node-fns node)]
      (is (seq (re-find (re-pattern (str (get eng/node-type->abbreviated-type (.getSimpleName (class node)))))
                        (-> node-fn str m/demunge (str/split #"/") last)))
          (str "For node: " node " and node-fn: " node-fn)))))

(tu/def-rules-test test-join-filter-nodes-hold-split-constraints
  {:rules [expression-join-rule [[[::a [{:keys [x]}] (= ?x x)]
                                  [::b [{:keys [y]}] (pos? y) (< y ?x)]]
                                 (r/insert! {:fact-type ::c})]
           negation-join-rule [[[::a [{:keys [x]}] (= ?x x)]
                                [:not [::b [{:keys [y]}] (pos? y) (< y ?x)]]]
                               (r/insert! {:fact-type ::c})]
           accum-join-rule [[[::a [{:keys [x]}] (= ?x x)]
                             [?bs <- (acc/all) :from [::b [{:keys [y]}] (pos? y) (< y ?x)]]]
                            (r/insert! {:fact-type ::c})]]
   :queries []
   :sessions [base-session [expression-join-rule
                            negation-join-rule
                            accum-join-rule] {:fact-type-fn :fact-type}]}
  (let [join-filter-node? (fn [node]
                            (some #(instance? % node)
                                  [ExpressionJoinNode
                                   NegationWithJoinFilterNode
                                   AccumulateWithJoinFilterNode]))
        get-condition (fn [node]
                        (or (-> node :accum-condition :from)
                            (:condition node)))]
    (is (= {ExpressionJoinNode '{:constraints [(pos? y)]
                                 :original-constraints [(pos? y) (< y ?x)]}
            NegationWithJoinFilterNode '{:constraints [(pos? y)]
                                         :original-constraints [(pos? y) (< y ?x)]}
            AccumulateWithJoinFilterNode '{:constraints [(pos? y)]
                                           :original-constraints [(pos? y) (< y ?x)]}}
           (into {}
                 (comp (filter join-filter-node?)
                       (map (juxt class
                                  #(-> %
                                       get-condition
                                       (select-keys [:constraints :original-constraints])))))
                 (-> base-session eng/components :rulebase :id-to-node vals)))
        "each join filter node's condition holds its alpha node's constraints as :constraints, and all of its constraints as :original-constraints")))

;; See https://github.com/cerner/clara-rules/issues/454 for more info
(deftest test-query-node-requires-bindings-exist
  (let [;; (defquery a-query
        ;;   [:?b]
        ;;   [?c <- ::a-fact-type])
        query {:lhs [{:type ::a-fact-type
                      :constraints []
                      :args []
                      :fact-binding :?c}]
               :params #{:?b}
               :name "a-query"}]
    (tu/assert-ex-data {:expected-bindings #{:?b}
                        :available-bindings #{:?c}
                        :query "a-query"}
                       (r/mk-session [query]))))
