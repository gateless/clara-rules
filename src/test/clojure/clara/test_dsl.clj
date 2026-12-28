(ns clara.test-dsl
  (:require
   [clara.rules :refer :all]
   [clara.rules.accumulators]
   [clara.rules.dsl :as dsl]
   [clara.rules.testfacts :refer [->Cold ->First ->Fourth ->Second
                                  ->Temperature ->Third ->WindSpeed map->FlexibleFields]]
   [clara.tools.testing-utils :refer [def-rules-test] :as tu]
   [clojure.test :refer [deftest is testing use-fixtures]]
   [schema.test :as st])
  (:import
   [java.util TimeZone])
  (:import [clara.rules.testfacts
            Temperature
            WindSpeed
            Cold
            ColdAndWindy
            LousyWeather
            First
            Second
            Third
            Fourth
            FlexibleFields]))

;; Tests focused on DSL functionality such as binding visibility in edge cases, fact field access, etc.
;; The distinction between tests here and tests in files focused on the aspects of Clara that the DSL represents
;; may not be clear and there are borderline cases.

(use-fixtures :once st/validate-schemas tu/opts-fixture)

(def side-effect-holder (atom nil))

(def-rules-test test-simple-binding-variable-ordering

  {:rules [rule1 [[[Temperature (< temperature 20) (= ?t temperature)]]
                  (reset! side-effect-holder ?t)]

           rule2 [[[Temperature (= ?t temperature) (< temperature 20)]]
                  (reset! side-effect-holder ?t)]

           rule3 [[[Temperature (< temperature 20) (= temperature ?t)]]
                  (reset! side-effect-holder ?t)]

           rule4 [[[Temperature (= temperature ?t) (< temperature 20)]]
                  (reset! side-effect-holder ?t)]]

   :sessions [rule1-session [rule1] {}
              rule2-session [rule2] {}
              rule3-session [rule3] {}
              rule4-session [rule4] {}]}

  (testing "Unrelated constraint on the field and then a binding with the variable first"
    (reset! side-effect-holder nil)

    (-> rule1-session
        (insert (->Temperature 10 "MCI"))
        fire-rules)

    (is (= 10 @side-effect-holder)))

  (testing "A binding with the variable first and then an unrelated constraint on the field"
    (reset! side-effect-holder nil)

    (-> rule2-session
        (insert (->Temperature 10 "MCI"))
        fire-rules)

    (is (= 10 @side-effect-holder)))

  (testing "Unrelated constraint on the field and then a binding with the variable second"
    (reset! side-effect-holder nil)

    (-> rule3-session
        (insert (->Temperature 10 "MCI"))
        fire-rules)

    (is (= 10 @side-effect-holder)))

  (testing "A binding with the variable second and then an unrelated constraint on the field"
    (reset! side-effect-holder nil)

    (-> rule4-session
        (insert (->Temperature 10 "MCI"))
        fire-rules)

    (is (= 10 @side-effect-holder))))

(def-rules-test test-multiple-binding

  {:rules [multi-binding-rule [[[Temperature (< temperature 20) (= ?t temperature ?u ?v)]]
                               (do (swap! side-effect-holder assoc :?t ?t)
                                   (swap! side-effect-holder assoc :?u ?u)
                                   (swap! side-effect-holder assoc :?v ?v))]]

   :sessions [empty-session [multi-binding-rule] {}]}

  (reset! side-effect-holder {})

  (-> empty-session
      (insert (->Temperature 10 "MCI"))
      fire-rules)

  (is (= @side-effect-holder {:?t 10
                              :?u 10
                              :?v 10})))

(def-rules-test test-bean-test
  {:queries [tz-offset-query [[:?offset]
                              [[java.util.TimeZone (= ?offset rawOffset)
                                (= ?id ID)]]]]

   :sessions [empty-session [tz-offset-query] {}]}

  (let [session (-> empty-session
                    (insert (TimeZone/getTimeZone "America/Chicago")
                            (TimeZone/getTimeZone "UTC"))
                    fire-rules)]

    (is (= #{{:?id "America/Chicago" :?offset -21600000}}
           (set (query session tz-offset-query :?offset -21600000))))

    (is (= #{{:?id "UTC" :?offset 0}}
           (set (query session tz-offset-query :?offset 0))))))

(def-rules-test test-destructured-args
  {:queries [cold-query [[]
                         [[Temperature
                           [{temp-arg :temperature}] (< temp-arg 20) (= ?t temp-arg)]]]]

   :sessions [empty-session [cold-query] {}]}

  (let [session (-> empty-session
                    (insert (->Temperature 15 "MCI"))
                    (insert (->Temperature 10 "MCI"))
                    (insert (->Temperature 80 "MCI"))
                    fire-rules)]

    (is (= (frequencies [{:?t 15} {:?t 10}])
           (frequencies (query session cold-query))))))

(deftest test-destructured-args-without-eval
  (testing "defrule and defquery find the locals of a destructured condition without eval"
    (binding [*ns* (the-ns 'clara.test-dsl)]
      (with-redefs [eval (fn [& _] (throw (ex-info "eval is not expected" {})))]
        (is (macroexpand-1 '(clara.rules/defrule destructured-rule
                              [Temperature [{temp-arg :temperature}] (< temp-arg 20)]
                              =>
                              (reset! side-effect-holder temp-arg))))
        (is (macroexpand-1 '(clara.rules/defquery destructured-query
                              []
                              [Temperature [{temp-arg :temperature}] (= ?t temp-arg)])))))))

(def-rules-test test-general-map

  {:queries [cold-query [[]
                         [[:temperature [{temp :value}] (< temp 20) (= ?t temp)]]]]

   :sessions [empty-session [cold-query] {:fact-type-fn :type}]}

  (let [session (-> empty-session
                    (insert {:type :temperature :value 15 :location "MCI"}
                            {:type :temperature :value 10 :location "MCI"}
                            {:type :windspeed :value 5 :location "MCI"}
                            {:type :temperature :value 80 :location "MCI"})
                    fire-rules)

        retracted-session (-> empty-session
                              (insert {:type :temperature :value 15 :location "MCI"}
                                      {:type :temperature :value 10 :location "MCI"}
                                      {:type :windspeed :value 5 :location "MCI"}
                                      {:type :temperature :value 80 :location "MCI"})
                              (retract {:type :temperature :value 15 :location "MCI"})
                              fire-rules)]

    (is (= (frequencies [{:?t 15} {:?t 10}])
           (frequencies (query session cold-query))))

    (is (= {{:?t 10} 1}
           (frequencies (query retracted-session cold-query))))))

;;; vars with the same names as the locals in test-general-map-qualified-keys
(def qualified-reading nil)
(def qualified-place nil)

(def-rules-test test-general-map-qualified-keys

  {:queries [cold-query [[]
                         [[:temperature [{:keys [temperature/qualified-reading :temperature/qualified-place]}]
                           (< qualified-reading 20)
                           (= ?t qualified-reading)
                           (= ?loc qualified-place)]]]]

   :sessions [empty-session [cold-query] {:fact-type-fn :type}]}

  (let [session (-> empty-session
                    (insert {:type :temperature :temperature/qualified-reading 15 :temperature/qualified-place "MCI"}
                            {:type :temperature :temperature/qualified-reading 80 :temperature/qualified-place "MCI"})
                    fire-rules)]

    (is (= [{:?t 15 :?loc "MCI"}]
           (query session cold-query)))))

(def-rules-test test-nested-destructured-symbols-are-not-qualified
  ;; The vars `qualified-reading` and `qualified-place` have the same names as the destructured
  ;; symbols, so resolving the symbols would read the nil vars, and the keys they qualify, instead.
  {:queries [temps-by-location-query [[]
                                      [[?temps <- (clara.rules.accumulators/all)
                                        :from [:temperature [{:keys [qualified-place]}]
                                               (= ?loc qualified-place)]]
                                       [:not [:wind [{:keys [qualified-reading]}]
                                              (= qualified-reading 40)]]]]]

   :sessions [empty-session [temps-by-location-query] {:fact-type-fn :type}]}

  (let [mci {:type :temperature :qualified-place "MCI"}
        sfo {:type :temperature :qualified-place "SFO"}
        session (-> empty-session
                    (insert mci sfo)
                    fire-rules)]
    (is (= #{{:?loc "MCI" :?temps [mci]}
             {:?loc "SFO" :?temps [sfo]}}
           (set (query session temps-by-location-query)))
        "an accumulator's `:from` condition binds the values of its own destructured symbols")
    (is (empty? (-> session
                    (insert {:type :wind :qualified-reading 40})
                    fire-rules
                    (query temps-by-location-query)))
        "a negated condition tests the values of its own destructured symbols")))

(deftest test-local-symbols-are-not-qualified
  ;; The local has the same name as the var `qualified-reading`, which is nil.
  (let [qualified-reading 20
        rule (dsl/parse-rule [[:temperature [{:keys [reading]}] (= reading qualified-reading)]]
                             (println))
        cold-query (dsl/parse-query [] [[?t <- :temperature [{:keys [reading]}]
                                         (= reading qualified-reading)]])
        session (-> (mk-session [cold-query] :fact-type-fn :type :cache false)
                    (insert {:type :temperature :reading 20}
                            {:type :temperature :reading 10})
                    fire-rules)]
    (is (= '[(= reading qualified-reading)]
           (-> rule :lhs first :constraints))
        "a rule's conditions")
    (is (= [{:?t {:type :temperature :reading 20}}]
           (query session cold-query))
        "a query's conditions")))

(deftest test-nested-fact-destructuring-is-checked
  (doseq [lhs '[[[:a [{:keys v}]]]
                [[:not [:a [{:keys v}]]]]
                [[:or [:a [{:keys v}]] [:b]]]
                [[?x <- (clara.rules.accumulators/all) :from [:a [{:keys v}]]]]]]
    (is (thrown? Exception (macroexpand `(dsl/parse-query [] ~lhs)))
        (pr-str lhs))))

(deftest test-defrule-handler-binds-only-the-locals-its-rule-uses
  (let [rule-def-form (binding [*ns* (the-ns 'clara.test-dsl)]
                        (dsl/rule-body->rule-def-form 'env-rule
                                                      '([:in/a [{:keys [v]}] (= ?v v)]
                                                        =>
                                                        (clara.rules/insert! {:type :out :v (+ ?v used)}))
                                                      {'used nil
                                                       'unused nil}
                                                      {}))
        rule-def-symbols (into #{} (filter symbol?) (tree-seq coll? seq rule-def-form))]
    (is (contains? rule-def-symbols 'used))
    (is (not (contains? rule-def-symbols 'unused))
        "the precompiled RHS does not bind a local that its rule's `:env` does not hold")))

(deftest test-type-hints-in-a-parsed-rule
  ;; Eval'd, so that a parse that throws fails this test rather than the loading of this namespace.
  (let [out-query (dsl/parse-query [] [[?out <- :out]])
        fire-out (fn [rule fact]
                   (into #{}
                         (map :?out)
                         (-> [rule out-query]
                             (mk-session :fact-type-fn :type :cache false)
                             (insert fact)
                             fire-rules
                             (query out-query))))]
    (testing "`dsl/parse-rule` qualifies class hints, keeps primitive hints, and uses readable string tags for arrays"
      (let [rule (binding [*ns* (the-ns 'clara.test-dsl)]
                   (eval '(clara.rules.dsl/parse-rule [[:in/a [{:keys [v s xs ns-arr]}]
                                                        (= ?v (inc ^long v))
                                                        (= ?n (.length ^String s))
                                                        (= ?xs-len (alength ^String/1 xs))
                                                        (= ?ns-len (alength ^long/1 ns-arr))]]
                                                      (clara.rules/insert! {:type :out
                                                                            :v ?v
                                                                            :n ?n
                                                                            :xs-len ?xs-len
                                                                            :ns-len ?ns-len}))))
            constraints (-> rule :lhs first :constraints)
            tags (into #{}
                       (keep (comp :tag meta))
                       (tree-seq coll? seq constraints))]
        (is (= '#{long java.lang.String "[Ljava.lang.String;" "[J"} tags)
            "primitive hints stay symbols, class hints are qualified, array hints are readable strings")
        (is (= constraints
               (read-string (binding [*print-meta* true] (pr-str constraints))))
            "constraints with metadata round-trip cleanly through print/read")
        (is (= #{{:type :out :v 2 :n 3 :xs-len 2 :ns-len 3}}
               (fire-out rule {:type :in/a
                               :v 1
                               :s "abc"
                               :xs (into-array String ["a" "b"])
                               :ns-arr (long-array [1 2 3])})))))
    (testing "`clara.rules/defrule` supports primitive and Clojure 1.12 array hints"
      (try
        (binding [*ns* (the-ns 'clara.test-dsl)]
          (eval '(clara.rules/defrule hinted-defrule
                   [:in/a [{:keys [v xs]}]
                    (= ?v (inc ^long v))
                    (= ?xs-len (alength ^String/1 xs))]
                   =>
                   (clara.rules/insert! {:type :out :v ?v :xs-len ?xs-len}))))
        (let [rule ((ns-resolve 'clara.test-dsl 'hinted-defrule))]
          (is (= #{{:type :out :v 2 :xs-len 2}}
                 (fire-out rule {:type :in/a :v 1 :xs (into-array String ["a" "b"])}))))
        (finally
          (ns-unmap 'clara.test-dsl 'hinted-defrule))))))

(defrecord RecordWithDash [test-field])

(def-rules-test test-record-with-dash-in-field

  {:queries [q [[] [[RecordWithDash (= ?f test-field)]]]]

   :sessions [empty-session [q] {}]}

  (let [session (-> empty-session
                    (insert (->RecordWithDash 15))
                    fire-rules)]

    (is (= {{:?f 15} 1}
           (frequencies (query session q))))))

(def-rules-test test-variable-visibility
  {:rules [temps-for-locations [[[:location (= ?loc (:loc this))]

                                 [Temperature
                                  (= ?temp temperature)
                                  ;; TODO: This comment was copied from clara.test-rules, is it still accurate?
                                  ;;
                                  ;; This can only have one binding right
                                  ;; now due to work that needs to be done
                                  ;; still in clara.rules.compiler/extract-from-constraint
                                  ;; around support multiple bindings in a condition.
                                  (contains? #{?loc} location)]]
                                (insert! (->Cold ?temp))]]

   :queries [find-cold [[] [[?c <- Cold]]]]

   :sessions [empty-session [temps-for-locations find-cold] {}]}

  (let [session  (-> empty-session
                     (insert ^{:type :location} {:loc "MCI"})
                     (insert (->Temperature 10 "MCI"))
                     fire-rules)]

    (is (= {{:?c (->Cold 10)} 1}
           (frequencies (query session find-cold))))))

(def-rules-test test-nested-binding

  {:queries [same-wind-and-temp [[]
                                 [[Temperature (= ?t temperature)]
                                  [WindSpeed (or (= ?t windspeed)
                                                 (= "MCI" location))]]]]

   :sessions [empty-session [same-wind-and-temp] {}]}

  ;; Matches because temperature and windspeed match.
  (is (= [{:?t 10}]
         (-> empty-session
             (insert (->Temperature 10  "MCI")
                     (->WindSpeed 10  "SFO"))
             (fire-rules)
             (query same-wind-and-temp))))

  ;; Matches because cities match.
  (is (= [{:?t 10}]
         (-> empty-session
             (insert (->Temperature 10  "MCI")
                     (->WindSpeed 20  "MCI"))
             (fire-rules)
             (query same-wind-and-temp))))

  ;; No match because neither city nor temperature/windspeed match.
  (is (empty? (-> empty-session
                  (insert (->Temperature 10  "MCI")
                          (->WindSpeed 20  "SFO"))
                  (fire-rules)
                  (query same-wind-and-temp)))))

;; Test for: https://github.com/cerner/clara-rules/issues/97
(def-rules-test test-nested-binding-with-disjunction

  {:rules [any-cold [[[Temperature (= ?t temperature)]
                      [:or
                       [Cold (< temperature ?t)]
                       [Cold (< temperature 5)]]]

                     (insert! ^{:type :found-cold} {:found true})]]

   :queries [found-cold [[] [[?f <- :found-cold]]]]

   :sessions [empty-session [any-cold found-cold] {}]}

  (let [session (-> empty-session
                    (insert (->Temperature 10 "MCI")
                            (->Cold 5))
                    fire-rules)

        results (query session found-cold)]

    (is (= 1 (count results)))

    (is (= ^{:type found-cold} {:?f {:found true}}
           (first results)))))

(def locals-shadowing-tester
  "Used to demonstrate local shadowing works in `test-rhs-locals-shadowing-vars` below."
  :bad)

(def-rules-test test-rhs-locals-shadowing-vars

  {:rules [r1 [[[Temperature]]
               (let [{:keys [locals-shadowing-tester]} {:locals-shadowing-tester :good}]
                 (insert! ^{:type :result}
                  {:r :r1
                   :v locals-shadowing-tester}))]

           r2 [[[Temperature]]
               (let [locals-shadowing-tester :good]
                 (insert! ^{:type :result}
                  {:r :r2
                   :v locals-shadowing-tester}))]

           r3 [[[Temperature]]
               (let [[locals-shadowing-tester] [:good]]
                 (insert! ^{:type :result}
                  {:r :r3
                   :v locals-shadowing-tester}))]

           r4 [[[Temperature]]
               (insert-all! (for [_ (range 1)
                                  :let [locals-shadowing-tester :good]]
                              ^{:type :result}
                              {:r :r4
                               :v locals-shadowing-tester}))]]

   :queries [q [[] [[?r <- :result]]]]

   :sessions [empty-session [r1 r2 r3 r4 q] {}]}

  (is (= (frequencies [{:r :r1
                        :v :good}
                       {:r :r2
                        :v :good}
                       {:r :r3
                        :v :good}
                       {:r :r4
                        :v :good}])
         (->> (-> empty-session
                  (insert (->Temperature 10 "MCI"))
                  fire-rules
                  (query q))
              (map :?r)
              frequencies))))

(def-rules-test test-qualified-java-introp

  {:queries [find-string-substring [[]
                                    [[?s <- String (and (<= 2 (count this))
                                                        (.. this (substring 2) toString))]]]]

   :sessions [empty-session [find-string-substring] {}]}

  (let [session (-> empty-session
                    (insert "abc")
                    fire-rules)]

    (is (= [{:?s "abc"}]
           (query session find-string-substring)))))

(def-rules-test record-fields-with-munged-names
  {:queries [q [[]
                [[?ff <- FlexibleFields (= ?it-works? it-works?)
                  (= ?a->b a->b)
                  (= ?x+y x+y)
                  (= ?bang! bang!)]]]]

   :sessions [empty-session [q] {}]}

  (let [ff (map->FlexibleFields {:it-works? true
                                 :a->b {:a :b}
                                 :x+y [:x :y]
                                 :bang! :bang!})

        res (-> empty-session
                (insert ff)
                fire-rules
                (query q)
                set)]

    (is (= #{{:?ff ff
              :?it-works? true
              :?a->b {:a :b}
              :?x+y [:x :y]
              :?bang! :bang!}}
           res))))

;; Test for https://github.com/cerner/clara-rules/issues/352
;; A test to validate the construction of rules containing empty constraints
(def-rules-test test-condition-with-empty-constraint
  {:rules [rule-without-constraint [[[First]]
                                    (swap! side-effect-holder conj :no-constraints)]
           rule-with-an-empty [[[Second ()]]
                               (swap! side-effect-holder conj :one-empty-constraint)]
           rule-with-two-empty [[[Third () ()]]
                                (swap! side-effect-holder conj :two-empty-constraint)]
           rule-with-empty-and-non-empty [[[Fourth () (not= this ())]]
                                          (swap! side-effect-holder conj :one-empty-one-populated)]
           rule-with-non-empty-and-empty [[[Cold (not= this ()) ()]]
                                          (swap! side-effect-holder conj :one-populated-one-empty)]]
   :sessions [empty-session [rule-without-constraint
                             rule-with-an-empty
                             rule-with-two-empty
                             rule-with-empty-and-non-empty
                             rule-with-non-empty-and-empty] {}]}
  (reset! side-effect-holder [])
  (let [session (-> empty-session
                    (insert (->First)
                            (->Second)
                            (->Third)
                            (->Fourth)
                            (->Cold -10))
                    fire-rules)]
    (is (= (frequencies @side-effect-holder)
           (frequencies [:no-constraints
                         :one-empty-constraint
                         :two-empty-constraint
                         :one-empty-one-populated
                         :one-populated-one-empty])))))
