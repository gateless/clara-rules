(ns hooks.schema
  "clj-kondo hooks for schema.core macros."
  (:require [clj-kondo.hooks-api :as api]))

(defn- split-field-schemas
  "Returns `[fields schemas]`: the field nodes of a `schema.core/defrecord` field vector, and the
   schema nodes of their `:- Schema` parts."
  [field-nodes]
  (loop [[node & more] field-nodes
         fields []
         schemas []]
    (cond
      (nil? node) [fields schemas]
      (= :- (api/sexpr node)) (recur (next more) fields (conj schemas (first more)))
      :else (recur more (conj fields node) schemas))))

(defn analyze-defrecord
  "Analyzes `schema.core/defrecord` as `clojure.core/defrecord` with the field schemas removed, plus
   the `strict-map->Name` constructor it also defines, which takes one map like `map->Name`. The
   constructor returns the field schemas, so that what they refer to is still analyzed as used."
  [{:keys [node]}]
  (let [[_ name-node fields-node & body] (:children node)
        [fields schemas] (split-field-schemas (:children fields-node))
        strict-map-sym (symbol (str "strict-map->" (api/sexpr name-node)))]
    {:node (api/list-node
            [(api/token-node 'do)
             (api/list-node (into [(api/token-node 'clojure.core/defrecord)
                                   name-node
                                   (api/vector-node fields)]
                                  body))
             (api/list-node [(api/token-node 'clojure.core/defn)
                             (api/token-node strict-map-sym)
                             (api/vector-node [(api/token-node '_m)])
                             (api/vector-node schemas)])])}))
