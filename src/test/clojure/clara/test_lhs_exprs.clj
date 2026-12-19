(ns clara.test-lhs-exprs
  "Tests for LHS expressions that defrule and defquery compile at load time.
  The 1-arity of a rule or query fn takes an expr-key and returns the compiled LHS fn.
  The :all key returns all of them. mk-session uses these fns in place of eval."
  (:require [clara.rules :refer [defrule defquery mk-session insert insert! fire-rules query]]
            [clara.rules.accumulators :as acc]
            [clara.rules.dsl :as dsl]
            [clara.rules.durability :as d]
            [clara.rules.durability.fressian :as df]
            [clara.rules.engine :as eng]
            [clara.rules.testfacts :refer [->Temperature ->WindSpeed ->Cold]]
            [clojure.test :refer [deftest is testing]])
  (:import [clara.rules.testfacts Temperature WindSpeed Cold]
           [java.io ByteArrayInputStream ByteArrayOutputStream]))

(defrule cold-rule
  [Temperature (< temperature 0) (= ?t temperature)]
  =>
  (insert! (->Cold ?t)))

(defrule cold-and-windy-rule
  [Temperature (< temperature 0) (= ?t temperature)]
  [WindSpeed (< ?t windspeed)]
  [:test (some? ?t)]
  =>
  (insert! (->Cold (dec ?t))))

(defrule exists-rule
  [:exists [Temperature (< temperature 0)]]
  [WindSpeed (= ?w windspeed)]
  =>
  (insert! (->Cold ?w)))

(defrule complex-negation-rule
  [Temperature (= ?t temperature)]
  [:not [:or [WindSpeed (= ?t windspeed)]
         [Cold (= ?t temperature)]]]
  =>
  (insert! (->Cold (* 10 ?t))))

(defquery cold-count-query
  []
  [?n <- (acc/count) :from [Cold]])

(defquery cold-query
  []
  [Cold (= ?t temperature)])

;; The clj-kondo defrule hook does not see the use of threshold in the condition.
#_{:clj-kondo/ignore [:unused-binding]}
(let [threshold 100]
  (defrule env-rule
    [Temperature (< temperature threshold) (= ?t temperature)]
    =>
    (insert! (->Cold ?t))))

(defn- precompiled-by?
  "Returns true when the class of f is nested in the fn class of one of the vars."
  [vars f]
  (let [class-name (.getName (class f))]
    (some (fn [v]
            (.startsWith class-name (str (.getName (class @v)) "$")))
          vars)))

(defn- lhs-fns
  "Returns the [expr-node-type fn ctx] of each LHS expression of a rulebase."
  [rulebase]
  (for [[[_ expr-node-type] [f ctx]] (:node-expr-fn-lookup rulebase)
        :when (not= :action-expr expr-node-type)]
    [expr-node-type f ctx]))

(defn- eval-expr-keys
  "Returns the set of expr-keys whose LHS fn is not precompiled by one of the vars."
  [vars rulebase]
  (set (for [[_ f ctx] (lhs-fns rulebase)
             :when (not (precompiled-by? vars f))]
         (:expr-key ctx))))

(defn- session-rulebase
  [session]
  (-> session eng/components :rulebase))

(def ^:private all-productions
  [#'cold-rule #'cold-and-windy-rule #'exists-rule #'complex-negation-rule
   #'cold-count-query #'cold-query #'env-rule])

(defn- eval-in-scratch-ns
  [form]
  (binding [*ns* (create-ns 'clara.test-lhs-exprs.scratch)]
    (refer-clojure)
    (eval form)))

(deftest test-precompiled-lhs-fns-are-used
  (let [session (mk-session (mapv deref all-productions) :cache false :compiler-cache false)
        fns (lhs-fns (session-rulebase session))]
    (testing "every LHS expression type of these productions is present"
      (is (= #{:alpha-expr :join-filter-expr :test-expr :accum-expr}
             (set (map first fns)))))
    (testing "each LHS fn is precompiled, with the compiler cache disabled"
      (is (= #{}
             (eval-expr-keys all-productions (session-rulebase session)))))
    (testing "the session gives the expected results"
      (let [fired (-> session
                      (insert (->Temperature -5 "MCI") (->WindSpeed 10 "MCI"))
                      (fire-rules))]
        (is (= [{:?n 4}] (query fired cold-count-query)))
        (is (= [{:?n 4}] (query fired "clara.test-lhs-exprs/cold-count-query")))))))

(deftest test-shared-condition-uses-precompiled-fn
  (let [session (mk-session [cold-rule cold-and-windy-rule] :cache false :compiler-cache false)
        temperature-alphas (-> session session-rulebase :alpha-roots (get Temperature))]
    (testing "both rules share the alpha node of the Temperature condition"
      (is (= 1 (count temperature-alphas))))
    (testing "the shared node uses the precompiled fn of one of the rules"
      (is (precompiled-by? [#'cold-rule #'cold-and-windy-rule]
                           (:activation (first temperature-alphas)))))))

(deftest test-env-rule
  (testing "a rule with captured locals uses precompiled LHS fns"
    (let [session (mk-session [env-rule cold-query] :cache false :compiler-cache false)]
      (is (every? (fn [[_ f]] (precompiled-by? [#'env-rule #'cold-query] f))
                  (lhs-fns (session-rulebase session))))
      (is (= [{:?t 50}]
             (-> session
                 (insert (->Temperature 50 "MCI") (->Temperature 150 "MCI"))
                 (fire-rules)
                 (query cold-query)))))))

(deftest test-expr-key-lookup
  (testing "the 1-arity returns nil for an unknown expr-key"
    (is (nil? (cold-rule [:unknown])))
    (is (nil? (cold-query [:unknown])))
    (is (nil? (cold-rule nil))))
  (testing "the :all key returns the map of every expr-key to its LHS fn"
    (doseq [production-fn [cold-and-windy-rule cold-count-query]
            :let [lhs-fns (production-fn :all)]]
      (is (seq lhs-fns))
      (is (every? fn? (vals lhs-fns)))
      (is (every? #(identical? (class (get lhs-fns %)) (class (production-fn %)))
                  (keys lhs-fns)))))
  (testing "an expr-key holds no classes, so a serialized key reads back before the fact classes load"
    (let [session (mk-session (mapv deref all-productions) :cache false)]
      (is (not-any? class?
                    (mapcat (fn [[_ _ ctx]] (tree-seq coll? seq (:expr-key ctx)))
                            (lhs-fns (session-rulebase session))))))))

(deftest test-lhs-error-at-load-time
  (testing "an LHS that does not compile fails when defrule is evaluated"
    (is (thrown? Exception
                 (eval-in-scratch-ns
                  '(clara.rules/defrule bad-rule
                     [clara.rules.testfacts.Temperature (= ?t (no-such-fn temperature))]
                     =>
                     nil)))))
  (testing "an LHS that does not compile fails when defquery is evaluated"
    (is (thrown? Exception
                 (eval-in-scratch-ns
                  '(clara.rules/defquery bad-query
                     []
                     [clara.rules.testfacts.Temperature (= ?t (no-such-fn temperature))]))))))

(deftest test-fallback-to-eval
  (testing "a rule built at runtime has no fn and still compiles and fires"
    (let [rule (dsl/parse-rule [[Temperature (= ?t temperature)]]
                               (insert! (->Cold ?t)))]
      (is (= [{:?t 7}]
             (-> (mk-session [rule cold-query] :cache false :compiler-cache false)
                 (insert (->Temperature 7 "MCI"))
                 (fire-rules)
                 (query cold-query)))))))

(defn- rulebase-serde
  [session]
  (with-open [baos (ByteArrayOutputStream.)]
    (d/serialize-rulebase session (df/create-session-serializer baos))
    (with-open [bais (ByteArrayInputStream. (.toByteArray baos))]
      (d/deserialize-rulebase (df/create-session-serializer bais) {:compiler-cache false}))))

(deftest test-deserialize-uses-precompiled-lhs-fns
  (let [session (mk-session (mapv deref all-productions) :cache false :compiler-cache false)
        restored (rulebase-serde session)]
    (testing "each LHS fn of the restored rulebase is precompiled"
      (is (= #{}
             (eval-expr-keys all-productions restored))))
    (testing "the restored session gives the same results"
      (is (= [{:?n 4}]
             (-> (d/assemble-restored-session restored {})
                 (insert (->Temperature -5 "MCI") (->WindSpeed 10 "MCI"))
                 (fire-rules)
                 (query cold-count-query)))))))
