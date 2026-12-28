(ns clara.test-expr-strict-equiv
  "Strict compile equivalence (`expr/->expr-strict-equiv-builder` and `ExprStrictEquiv`) and how
  `:compile-equiv-fn` decides network node sharing and production deduplication.

  Organized into sections:
  1. Strict equivalence semantics
  2. Network node sharing
  3. Production and query deduplication"
  (:require [clara.rules :as r]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.dsl :as dsl]
            [clara.rules.engine :as eng]
            [clojure.core.cache.wrapped :as cache]
            [clojure.test :refer [deftest is testing]]
            [ham-fisted.api :as hf]
            [ham-fisted.mut-map :as hm])
  (:import [java.util ArrayList Collection]))

;;; 1. Strict equivalence semantics

(def ^:private default-compile-equiv-fn
  (expr/->expr-strict-equiv-builder))

(defn- ->expr-strict-equiv
  "Wraps `form` as `compile-equiv-fn`, the default when not given, wraps the `:form` it is
   given."
  ([form]
   (->expr-strict-equiv default-compile-equiv-fn form))
  ([compile-equiv-fn form]
   (compile-equiv-fn {:form form})))

(defn- strict-equiv?
  "Returns true when `a` and `b` are equal as wrapped by `->expr-strict-equiv`, after checking that
   equal wrappers hash alike, as any map keyed by them requires."
  [a b]
  (let [wrapped-a (->expr-strict-equiv a)
        wrapped-b (->expr-strict-equiv b)
        same? (= wrapped-a wrapped-b)]
    (when same?
      (is (= (hash wrapped-a) (hash wrapped-b))
          "Equal wrappers must have equal hashes."))
    same?))

(defrecord RecordForm [a])

(deftest test-strict-equiv
  (testing "Strictly equivalent expressions in different objects are equal"
    (is (strict-equiv? '(= x 1) (list '= 'x 1)))
    (is (strict-equiv? '(f [a {:b #{1 2}}]) (list 'f ['a {:b #{2 1}}]))))

  (testing "A seq of any class is a seq"
    (is (strict-equiv? '(f a) (cons 'f '(a))))
    (is (strict-equiv? '(f a) (lazy-seq (list 'f 'a)))))

  (testing "Forms that = equates but that compile to different code are not equal"
    (is (not (strict-equiv? '(= x 1) '(= x 1N))))
    (is (not (strict-equiv? '(= x 1.0) '(= x 1.0M))))
    (is (not (strict-equiv? '(= x 0.0) '(= x -0.0))))
    (is (not (strict-equiv? '(str [a b]) '(str (a b)))))
    (is (not (strict-equiv? {:a 1} (->RecordForm 1))))
    (is (not (strict-equiv? '(f #{1}) '(f #{1N})))))

  (testing "Metadata counts at every nested level"
    (is (not (strict-equiv? (list '.length (with-meta 's {:tag 'String}))
                            (list '.length 's))))
    (is (not (strict-equiv? (list 'f (list 'g (with-meta 'x {:tag 'long})))
                            (list 'f (list 'g 'x)))))
    (is (not (strict-equiv? (list 'f (with-meta ['x] {:custom true}))
                            (list 'f ['x])))))

  (testing "Ignored metadata keys do not count, at any level"
    (is (strict-equiv? (list 'f (with-meta (list 'g 'x) {:line 1 :column 2 :file "a.clj"}))
                       (list 'f (with-meta (list 'g 'x) {:line 9 :column 8 :file "b.clj"}))))
    (is (strict-equiv? (with-meta (list 'g 'x) {:line 1 :column 2 :end-line 1 :end-column 9})
                       (with-meta (list 'g 'x) {:line 5 :column 4 :end-line 6 :end-column 1}))))

  (testing "Map keys and set members compare strictly, metadata included"
    (is (not (strict-equiv? {1 :a} {1N :a})))
    (is (not (strict-equiv? {(with-meta 'k {:tag 'long}) 1} {'k 1})))
    (is (not (strict-equiv? #{(with-meta 'k {:tag 'long})} #{'k}))))

  (testing "Sets may hold nil and false"
    (is (strict-equiv? #{nil false 1} #{1 false nil}))
    (is (not (strict-equiv? #{nil 1} #{false 1}))))

  (testing "A sorted map or set is equal only to one sorted by an = comparator"
    (is (strict-equiv? (sorted-map :a 1 :b 2) (sorted-map :b 2 :a 1)))
    (is (strict-equiv? (sorted-set-by > 1 2) (sorted-set-by > 2 1)))
    (is (not (strict-equiv? {:a 1 :b 2} (sorted-map :b 2 :a 1))))
    (is (not (strict-equiv? (sorted-map :b 2 :a 1) {:a 1 :b 2})))
    (is (not (strict-equiv? #{:a :b} (sorted-set :b :a))))
    (is (not (strict-equiv? (sorted-set 1 2 3) (sorted-set-by > 1 2 3))))
    (is (not (strict-equiv? (sorted-map 1 :a) (sorted-map-by > 1 :a)))))

  (testing "A regex is equal only to itself"
    (let [pattern #"a+"]
      (is (strict-equiv? (list 're-find pattern 's) (list 're-find pattern 's)))
      (is (not (strict-equiv? (list 're-find #"a+" 's) (list 're-find #"a+" 's))))))

  (testing "nil compares as a value"
    (is (strict-equiv? '(f nil) '(f nil)))
    (is (not (strict-equiv? '(f nil) '(f false)))))

  (testing "A map entry is equal only to a map entry"
    (is (strict-equiv? (first {:a 1}) (first {:a 1})))
    (is (not (strict-equiv? (first {:a 1}) [:a 1])))
    (is (not (strict-equiv? [:a 1] (first {:a 1}))))
    (is (not (strict-equiv? {:pair (first {:a 1})} {:pair [:a 1]}))))

  (testing "Any other sequential collection is equal only to one of its class, compared strictly"
    (let [->queue (fn [& xs] (into clojure.lang.PersistentQueue/EMPTY xs))]
      (is (strict-equiv? (->queue 'a 'b) (->queue 'a 'b)))
      (is (not (strict-equiv? (->queue 'a 'b) '[a b])))
      (is (not (strict-equiv? '[a b] (->queue 'a 'b))))
      (is (not (strict-equiv? (->queue '[a b]) (->queue '(a b)))))
      (is (not (strict-equiv? (->queue 1) (->queue 1N))))
      (is (not (strict-equiv? (->queue (with-meta 'x {:tag 'String})) (->queue 'x))))))

  (testing "Any other value is equal to one of its class that it `equals`, and they hash alike"
    ;; Each pair is distinct instances, so the comparison and the hash are not settled by
    ;; `identical?`. `strict-equiv?` checks the hashes of each equal pair.
    (let [->nan #(Double/valueOf ##NaN)]
      (is (strict-equiv? (->nan) (->nan))
          "NaN is not `=` to itself, but `equals` it")
      (is (strict-equiv? (->nan) (Double/longBitsToDouble 0x7ff8000000000001))
          "NaNs of different bits are `equals`, as `Double/hashCode` takes their bits as one")
      (is (strict-equiv? (Float/valueOf Float/NaN) (Float/valueOf Float/NaN)))
      (is (strict-equiv? [(->nan)] [(->nan)])
          "a collection hashes by the hashes of its items, not by `=`")
      (is (strict-equiv? {:a (->nan)} {:a (->nan)})))
    (is (strict-equiv? (Float/valueOf -0.0) (Float/valueOf -0.0)))
    (is (strict-equiv? 1.50M (BigDecimal. "1.50")))
    (let [^Collection xs [1.0M]
          ^Collection ys [(BigDecimal. "1.0")]]
      (is (strict-equiv? (ArrayList. xs) (ArrayList. ys)))))

  (testing "Values that `=` equates within one class but that `equals` does not are not equal"
    (is (not (strict-equiv? 1.0M 1.00M))
        "a BigDecimal's scale is part of the value it evaluates to")
    (is (not (strict-equiv? 0.0M 0.00M)))
    (is (not (strict-equiv? (Float/valueOf -0.0) (Float/valueOf 0.0))))))

(defn- unwrapped-strict-equiv?
  "Returns `expr/strict-equiv?` of `a` and `b` with the default ignored keys,
   without the hash check of `ExprStrictEquiv`, which tells apart most values that hash unalike."
  [a b]
  (#'expr/strict-equiv? expr/default-ignored-meta-keys a b))

(deftest test-strict-equiv-of-sorted-colls-with-incomparable-contents
  ;; One comparator can still throw for keys of another sorted collection.
  (testing "keys of another type than the other's are not equal, without throwing"
    (is (not (unwrapped-strict-equiv? (sorted-map 1 :a) (sorted-map :k :a))))
    (is (not (unwrapped-strict-equiv? (sorted-set 1) (sorted-set :k)))))
  (testing "a nil key that the other's comparator cannot compare is not equal, without throwing"
    ;; A sorted collection of one item never calls its comparator, so it can hold nil.
    (is (not (unwrapped-strict-equiv? (sorted-map-by String/CASE_INSENSITIVE_ORDER nil 1)
                                      (sorted-map-by String/CASE_INSENSITIVE_ORDER "a" 1))))
    (is (not (unwrapped-strict-equiv? (sorted-set-by String/CASE_INSENSITIVE_ORDER nil)
                                      (sorted-set-by String/CASE_INSENSITIVE_ORDER "a")))))
  (testing "a set member found by its lookup is compared, nil included"
    (is (unwrapped-strict-equiv? #{nil 1} #{1 nil}))
    (is (not (unwrapped-strict-equiv? #{nil} #{1})))))

(deftest test-ignored-meta-keys-option
  (let [hinted (list '.length (with-meta 's {:tag 'String :line 3}))
        plain (list '.length 's)
        ignore-tags (expr/->expr-strict-equiv-builder {:ignored-meta-keys #{:tag :line}})
        only-tags (expr/->expr-strict-equiv-builder {:ignored-meta-keys #{:tag}})]
    (is (= (->expr-strict-equiv ignore-tags hinted) (->expr-strict-equiv ignore-tags plain))
        "Keys passed as :ignored-meta-keys do not count.")
    (is (not= (->expr-strict-equiv only-tags hinted) (->expr-strict-equiv only-tags plain))
        "Keys missing from :ignored-meta-keys count, including the default ones.")
    (is (not= (->expr-strict-equiv ignore-tags plain) (->expr-strict-equiv plain))
        "Wrappers from builders with other ignored keys are never equal.")
    (is (= plain (expr/unwrap-expr-strict-equiv (->expr-strict-equiv ignore-tags plain))))
    (is (= (->expr-strict-equiv plain)
           (default-compile-equiv-fn {:form plain :other-key :ignored}))
        "Keys of the map other than :form are ignored.")))

(deftest test-expr-strict-equivs-as-map-keys
  (let [conditions [{:constraints ['(= x 1)]}
                    {:constraints [(list '= 'x 1)]}
                    {:constraints ['(= x 1N)]}
                    {:constraints [(list '= (with-meta 'x {:tag 'Long}) 1)]}]
        mut-map (hf/mut-map)]
    (doseq [condition conditions]
      (hm/compute! mut-map (->expr-strict-equiv condition) (fn [_ n] (inc (or n 0)))))
    (is (= [2 1 1] (sort > (vals mut-map)))
        "Equal code shares a key; 1N and a type hint each get their own.")
    (is (= 3 (count (into #{} (map ->expr-strict-equiv) conditions))))))

;;; 2. Network node sharing

(def fired (atom #{}))

(defn- build-session
  "Builds a session of `productions` with `:fact-type-fn :type`, `:cache false`, and `opts`."
  ([productions]
   (build-session productions {}))
  ([productions opts]
   (com/mk-session (into [productions]
                         cat
                         (merge {:fact-type-fn :type
                                 :cache false}
                                opts)))))

(defn- ->order-rule
  "Returns a rule named `rule-name` matching `:order` (`status` and `amount`) with `constraint`,
   optionally preceded by a `:customer` condition when `:parent?` is true, whose RHS records
   `rule-name` in `fired`."
  [rule-name constraint & {:keys [parent?]}]
  {:name rule-name
   :ns-name (ns-name *ns*)
   :lhs (cond->> [{:type :order
                   :constraints [constraint]
                   :args '[{:keys [status amount]}]}]
          parent? (into [{:type :customer
                          :constraints '[(= ?cid id)]
                          :args '[{:keys [id]}]}]))
   :rhs (list 'swap! `fired 'conj rule-name)})

(def ^:private order {:type :order :status :open :amount 1})
(def ^:private customer {:type :customer :id 7})

(defn- fire
  [productions]
  (reset! fired #{})
  (-> productions
      (build-session {:compiler-cache (cache/basic-cache-factory {})})
      (r/insert order customer)
      r/fire-rules)
  @fired)

(deftest test-node-sharing-tells-apart-equal-forms
  ;; Rules whose conditions `=` equates but whose code behaves differently. For `order` (status
  ;; `:open`, amount `1`): `(pr-str (+ 1 1))` is `"2"` while `(pr-str (+ 1 1N))` is `"2N"`, and
  ;; `(str [status amount])` is `"[:open 1]"` while `(str (status amount))` calls `:open` on `1`
  ;; and gives `""`.
  (doseq [[description parent?]
          [["Conditions under the same parents share neither beta nor alpha nodes" false]
           ["Conditions under different parents do not share an alpha node" true]]]
    (testing description
      (is (= #{"long"}
             (fire [(->order-rule "long" '(= "2" (pr-str (+ amount 1))) :parent? parent?)
                    (->order-rule "big" '(= "2" (pr-str (+ amount 1N))))])))
      (is (= #{"vector"}
             (fire [(->order-rule "vector" '(= "[:open 1]" (str [status amount])) :parent? parent?)
                    (->order-rule "list" '(= "[:open 1]" (str (status amount))))]))))))

(defn- count-nodes
  [productions & {:as options}]
  (let [session (build-session productions options)
        {:keys [alpha-roots id-to-node]} (-> session eng/components :rulebase)
        alpha-count (->> alpha-roots vals (map count) (reduce + 0))]
    {:alpha alpha-count
     :beta (- (count id-to-node) alpha-count)}))

(deftest test-node-sharing-tells-apart-envs-sorted-otherwise
  ;; The same condition with :env values that hold the same members, sorted by other comparators.
  ;; A shared node keeps one rule's env, and `first` takes another member of each.
  (let [->env-rule (fn [rule-name amounts]
                     (assoc (->order-rule rule-name '(= amount (first amounts)))
                            :env {:amounts amounts}))
        productions [(->env-rule "ascending" (sorted-set 0 1))
                     (->env-rule "descending" (sorted-set-by > 0 1))]]
    (is (= #{"descending"} (fire productions)))
    (is (= {:alpha 2 :beta 4}
           (count-nodes productions)))))

(deftest test-node-sharing-tells-apart-map-entry-envs
  ;; The same condition with a vector :env value and a map entry :env value of the same items.
  (let [->env-rule (fn [rule-name pair]
                     (assoc (->order-rule rule-name '(map-entry? pair))
                            :env {:pair pair}))]
    (doseq [productions [[(->env-rule "vector" [:a 1]) (->env-rule "map-entry" (first {:a 1}))]
                         [(->env-rule "map-entry" (first {:a 1})) (->env-rule "vector" [:a 1])]]]
      (is (= #{"map-entry"} (fire productions))
          "Each rule keeps its own env, whichever rule is first.")
      (is (= {:alpha 2 :beta 4}
             (count-nodes productions))))))

(deftest test-node-sharing-of-strictly-equivalent-exprs
  (let [constraint '(= "2" (pr-str (+ amount 1)))
        hinted (list '= "2" (list 'pr-str (list '+ (with-meta 'amount {:tag 'Long}) 1)))]
    (testing "Strictly equivalent expressions in two rules, read at different source lines, share their nodes"
      (is (= {:alpha 1 :beta 3}
             (count-nodes [(->order-rule "a" constraint)
                           (->order-rule "b" (with-meta (list '= "2" (list 'pr-str (list '+ 'amount 1)))
                                               {:line 99}))]))
          "One alpha node and one join node, plus a production node per rule."))
    (testing "A type hint keeps nodes apart by default"
      (is (= {:alpha 2 :beta 4}
             (count-nodes [(->order-rule "a" constraint)
                           (->order-rule "b" hinted)]))))
    (testing "A :compile-equiv-fn from a builder that ignores :tag shares them"
      (is (= {:alpha 1 :beta 3}
             (count-nodes [(->order-rule "a" constraint)
                           (->order-rule "b" hinted)]
                          :compile-equiv-fn (expr/->expr-strict-equiv-builder
                                             {:ignored-meta-keys #{:line :column :file :tag}})))))))

(deftest test-form-compile-equiv-fn
  (let [productions [(->order-rule "long" '(= "2" (pr-str (+ amount 1))))
                     (->order-rule "big" '(= "2" (pr-str (+ amount 1N))))]]
    (testing "`:form` compares node descriptions by =, as earlier versions did"
      (is (= {:alpha 1 :beta 3}
             (count-nodes productions :compile-equiv-fn :form))
          "The pair = equates shares one alpha and one join node.")
      (is (= {:alpha 2 :beta 4}
             (count-nodes productions))
          "By default the pair keeps its own nodes."))))

;;; 3. Production and query deduplication

(def ^:private dedupe-out-query
  (dsl/parse-query [] [[?out <- :out]]))

(def ^:private string-length-rule
  (dsl/parse-rule [[:in/a [{:keys [s]}] (= ?n (.length ^String s))]]
                  (r/insert! {:type :out :n ?n})))

(def ^:private char-sequence-length-rule
  ;; `=` to `string-length-rule`, but not strictly equivalent: only the type hint differs.
  (dsl/parse-rule [[:in/a [{:keys [s]}] (= ?n (.length ^CharSequence s))]]
                  (r/insert! {:type :out :n ?n})))

(defn- get-production-count
  [session]
  (-> session eng/components :rulebase :productions count))

(defn- fire-dedupe-query-results
  "The `?out` of each result of `dedupe-out-query`, duplicates kept, after `facts` are inserted and
  fired."
  [session & facts]
  (mapv :?out (-> session (r/insert-all facts) r/fire-rules (r/query dedupe-out-query))))

(deftest test-productions-are-deduped-by-strict-equivalence
  (testing "strictly equivalent productions are one production, whatever their source position"
    (let [moved-rule (update string-length-rule :rhs vary-meta assoc :line 1000)
          session (build-session [string-length-rule moved-rule dedupe-out-query])]
      (is (= 2 (get-production-count session)))
      (is (= [{:type :out :n 3}]
             (fire-dedupe-query-results session {:type :in/a :s "abc"})))))
  (testing "productions that only `=` equates are kept apart, since they compile differently"
    (let [session (build-session [string-length-rule char-sequence-length-rule dedupe-out-query])]
      (is (= 3 (get-production-count session)))
      (is (= [{:type :out :n 3} {:type :out :n 3}]
             (fire-dedupe-query-results session {:type :in/a :s "abc"})))))
  (testing "`:compile-equiv-fn` `:form` dedupes by `=`, as earlier versions did"
    (let [session (build-session [string-length-rule char-sequence-length-rule dedupe-out-query]
                                 {:compile-equiv-fn :form})]
      (is (= 2 (get-production-count session)))))
  (testing "named productions that only `=` equates have non-unique names"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Non-unique production names"
                          (build-session [(assoc string-length-rule :name "dup")
                                          (assoc char-sequence-length-rule :name "dup")])))))

;; Defined at the top level: in a `let`, `dsl/parse-query` would capture the locals as an `:env`.
(def ^:private string-length-query
  (dsl/parse-query [] [[?out <- :out (= 3 (.length ^String (:s this)))]]))

(def ^:private char-sequence-length-query
  (dsl/parse-query [] [[?out <- :out (= 3 (.length ^CharSequence (:s this)))]]))

(deftest test-ambiguous-query-maps-throw
  (is (= string-length-query char-sequence-length-query))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"ambiguous"
                        (build-session [string-length-query char-sequence-length-query]))
      "two query nodes, which a query by the map cannot tell apart"))
