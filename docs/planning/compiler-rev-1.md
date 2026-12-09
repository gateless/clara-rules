# Compiler review 1: simplifications for building the rete network

Review of `clara.rules.compiler` (`src/main/clojure/clara/rules/compiler.clj`), with
`clara.rules.compiler.expr` (`src/main/clojure/clara/rules/compiler/expr.clj`) consulted
for the sharing machinery. The review itself changed no code; the Status section below tracks
what has since been implemented or skipped. Findings are grouped into simplifications,
compile-time performance, and node sharing, with a priority summary at the end.

## Status

- [x] **A1 — done.** Extracted `fold-production-conditions` (with helper
      `condition-conjunctions`), the single walk over a production's sorted conditions;
      `build-rule-node` and `add-beta-production!` are now thin consumers of it, and
      `add-beta-complex-negation!` is gone (its graph-side job moved to the fold's
      `process-generated-rule-fn` callback). Verified against `test-rules`,
      `test-negation`, `test-node-sharing`, `test-accumulation`, `test-exists`,
      `test-bindings`, `test-dsl`, `test-queries`, `test-expr-strict-equiv`, and
      `test-compiler` — all passing.
- [x] **A2 + B2 — done.** The duplicated `variables-as-keywords` re-walk (A2) is gone:
      `new-bindings` reuses `constraint-bindings`. `join-filter-bindings` now walks only the
      moved constraints (`:constraints` of `join-filter-expressions`); the old whole-map walk
      also walked the non-`:constraints` keys, but those are metadata that never hold logic
      variables (`:type` is a class/namespaced symbol, `:fact-binding` a keyword, `:args`
      destructuring locals), so that part always yielded `#{}` and is dropped. Each constraint
      is still walked exactly once (kept and moved are disjoint). Deliberately does **not**
      build a map keyed on the constraint forms: that would compare them by `=`, conflating code
      forms `=` equates but that are not semantically equal as evaluable code — the exact trap
      `clara.rules.compiler.expr` exists to avoid. A first attempt keyed a per-constraint
      variable map on the constraint forms and was reverted for this reason. Verified by a
      differential check of old vs. new `condition-to-node` over a corpus of 12 conditions ×
      envs × parent-binding sets (96 combinations, byte-identical output) plus the full
      `make test` suite — all passing.

      **Structural note (not yet acted on):** `join-filter-expressions` is typed as a
      `LeafCondition` but is really "the filter predicate + the metadata the filter compiler
      needs (`:type`, `:args`)" — a full condition map whose `:constraints` hold only the
      non-equality predicates. The node's own `:condition` keeps the equality predicates and
      `:original-constraints` preserves the full list. Restructuring it into a minimal descriptor
      instead of a whole condition is a possible follow-up, but it is cross-cutting (schema,
      `compile-join-filter`, `beta-node->engine-node`, and the accumulator tooling merge all
      read it).
- [x] **A3 — done.** Extracted a local `add-join-filter-expr` helper inside `extract-exprs`
      that the `:join`, `:negation`, and `:accumulator` branches share; they differ only in
      the node-type string and the compile message. The helper takes a map of named args
      (six parameters) and destructures `beta-node` once, so its join-filter fields are bound
      rather than pulled repeatedly. The accumulator's `cond->` that threaded a second
      `handle-expr` through the first is now two plain sequential steps (`let` + `if`).
      Verified by the full `make test` suite (`test-compiler` covers all three join-filter
      node types) — passing.
- [x] **B1 — done.** The repeated `to-dnf` + `sc/validate` pass is gone.
      `analyze-condition` now returns the `:dnf` it already computed; `sort-conditions` is a
      thin public wrapper over a new private `analyze-and-sort-conditions` that returns those
      analyzed maps; and the fold reuses each condition's `:dnf` (via `dnf->conjunctions`,
      split out of `condition-conjunctions`) instead of calling `to-dnf` a second time.
      Complex negations — where the fold replaces the condition — still recompute from the
      replacement, since the analyzed `:dnf` is of the original. `condition-conjunctions` is
      now `(dnf->conjunctions (to-dnf condition))`. Verified by the full `make test` suite —
      passing.
- [x] **B3 — skipped (not enough value).** The loop's `filter` + `remove` are two
      traversals with the same predicate and could collapse to a single partition pass, but
      this runs at compile time, once per production, over a short list — negligible. group-by
      is not the right tool for a binary split (it builds an intermediate map), and the
      predicate isn't fixed (the accumulator-deferral gate picks `satisfied-non-accum?` vs.
      `satisfied?`), so a clean single pass isn't available. Left as-is.
- [x] **C1 — skipped (risk outweighs benefit).** Shrinking the sharing key by dropping the
      `parent-bindings`-derived fields (`:new-bindings`, `:used-bindings`, `:join-bindings`,
      `:join-filter-join-bindings`) is only safe if same `parent-ids` ⇒ same `parent-bindings`.
      The binding fold accumulates condition-determined `:used-bindings`, so the invariant
      probably holds — but it cannot be proven across accumulators, complex negations, and
      `:exists`, and the failure mode is incorrect node sharing (a correctness bug), while the
      payoff is compile-time compare cost only. Too much risk for not enough benefit.
- [x] **C2 — skipped (too dramatic for this branch).** Merging parent-independent condition
      nodes is an engine-level restructure — a shared node's activations must reach contexts
      with different expected parent sets — and its runtime/network payoff is unproven.
- [x] **C3 — skipped (env must stay in the alpha key).** The alpha sharing key is `[condition env]`
      (`to-alpha-graph` groups by what `expr-strict-equiv-fn` returns for `[condition env]`).
      `env` genuinely affects alpha matching: `compile-condition` destructures env's keys into
      locals (`destructured-env`), and constraints reference them — that is env's entire purpose
      (e.g. `(let [x 1] (defrule r [:t (= x (:x this))]))`). Dropping `env` would merge rules
      differing only in env (x=1 vs x=2) into one alpha node and match the wrong value — a
      correctness bug. The only safe drop case (constraint references no env local) is degenerate
      and would need free-variable analysis over constraint code. Nothing safe to gain.

      (Note: B2's remaining flattenings — `field-name->accessors-used`, `compile-constraints` —
      happen in the expression-compile phase (`extract-exprs`), per node id after sharing; a
      separate phase from `condition-to-node`, deliberately out of B2's scope.)

## A. Simplifications

### A1. `build-rule-node` is a read-only clone of `add-beta-production!`'s analysis pass — ✅ implemented

`build-rule-node` exists only so `clara.rules/defrule` can compute the RHS `bindings` at
macro-expansion time, before any session exists. To do that it reimplements the entire
loop of `add-beta-production!`:

- flatten `:lhs`,
- `sort-conditions`,
- `get-complex-negation`,
- `to-dnf` and disjunction extraction,
- `extract-exists`,
- `get-condition-bindings` — which itself duplicates the `condition-to-node` / binding
  math from `add-beta-conjunction!`.

This is a drift hazard: any semantic change to how bindings are computed (like the #417
and #357 fixes) has to be mirrored in both places. Worse, in `build-rule-node` the
`get-complex-negation` call constructs the whole `generated-rule` map and immediately
discards it, keeping only `:new-expression` — pure waste on top of the duplication.

**Consolidation idea:** extract one analysis fn ("`analyze-conditions`") that walks sorted
conditions and returns, per condition, its DNF conjunctions and the bindings they add.
`build-rule-node` consumes just the bindings; `add-beta-production!` consumes the
conjunctions *and* builds nodes from them. One analysis, two consumers.

### A2. `new-bindings` is literally recomputed in `condition-to-node` — ✅ implemented

```clojure
constraint-bindings (variables-as-keywords (:constraints condition))
new-bindings (set/difference (variables-as-keywords (:constraints condition)) parent-bindings)
```

The second call re-flattens/re-walks the same constraints the first just walked.
`(set/difference constraint-bindings parent-bindings)` is the same thing. Trivial on its
own, but representative of the multiple-walks problem in B2.

### A3. `extract-exprs` repeats the join-filter block four times — ✅ implemented

The `compile-join-filter` call for `:join`, `:negation`, `:accumulator`, and inside the
accumulator's `cond->` differ only in the node-type string and the `:msg`. A local helper
(e.g. `add-join-filter-expr!`) keyed on those two values would cut the ~120-line `case`
noticeably. The `cond->` for `:accumulator` that threads a second `handle-expr` result
through the first is also hard to read; two sequential `handle-expr` calls say the same
thing more plainly.

## B. Compile-time performance

### B1. Every condition goes through `to-dnf` (and `sc/validate schema/Condition`) at least twice per session build — ✅ implemented

`sort-conditions` → `analyze-condition` → `to-dnf` runs first, then `add-beta-production!`
calls `to-dnf` again on each sorted condition, and `build-rule-node` did it again at
`defrule` time. Schema validation inside `to-dnf` runs on every one of those calls. Since
`analyze-condition` already computes the DNF leaf structure that the graph pass then
re-derives, threading the analyzed result through (as in A1) eliminates a full DNF +
validation pass per condition per compile. For large rulebases recompiled often, this is
probably the largest single compile-time win available.

### B2. `condition-to-node` walks the same constraints several times — ✅ implemented (within `condition-to-node`)

Per condition it does:

- `variables-as-keywords` (×2–3 full `tree-seq` flattens),
- `non-equality-unifications` (a `walk/postwalk` per constraint),
- and later `field-name->accessors-used` / `compile-constraints` flatten again.

These all happen once per *shared-node miss*, but the inputs are the same constraint
sequence. A single per-condition analysis (one traversal producing constraint var sets,
non-equality unifications, used fields) would collapse all of it.

### B3. Minor: `sort-conditions`' loop re-scans `remaining-conditions` twice per iteration — skipped (not enough value)

`some`/`filter`/`remove` each traverse `remaining-conditions` per loop iteration. The
`filter` + `remove` pair is the real redundancy (same predicate, complementary results — a
single partition pass would yield both), but this runs at compile time, once per production,
over a short list, so the win is negligible. group-by would build an intermediate map for a
binary split, and the predicate isn't fixed (the accumulator-deferral gate chooses
`satisfied-non-accum?` vs. `satisfied?`), so a clean single pass isn't available.
**Decision: skip.**

## C. Node sharing opportunities

### C1. The sharing key carries data that is a function of the key itself — skipped (risk outweighs benefit)

`->condition-sharing-key` wraps the whole node description from `condition-to-node`, which
includes derived fields: `:new-bindings`, `:used-bindings`, `:join-bindings`,
`:join-filter-join-bindings`. All of those are pure functions of (condition, env,
ancestor-bindings), and ancestor-bindings is itself determined by the parent ids (same
parent ids ⇒ same chain of conditions ⇒ same bindings). So they can never *differ* between
two descriptions with an equal key — they only make the `ExprStrictEquiv`
comparison/hash do more work. Keying on condition + env alone would be strictly safe and
produce a smaller key. No sharing is gained, only per-node compare cost.

**Decision: skip.** The safety claim is not airtight on inspection: same `parent-ids` ⇒ same
`parent-bindings` is not provable across accumulators, complex negations, and `:exists`, and the
failure mode is incorrect node sharing — a correctness bug — for a compile-time compare-cost win
only. Too much risk for not enough benefit.

### C2. The real missed sharing: parent-independent conditions — skipped (too dramatic for this branch)

Today a condition node is shared only when its *exact* parent-id set matches. Consider a
condition with empty `join-bindings` (it references nothing bound upstream — e.g.
`[Person (= city "Boston")]` appearing as a second conjunct in one rule and a first
conjunct in another). Its output token depends only on its own fact; the parent's token
contributes nothing to matching or to element bindings. Semantically such a node is
parent-independent, yet it currently gets a distinct beta node per parent context — and
its alpha sibling is already globally shared, so you get one alpha and N structurally
near-identical beta join nodes evaluating the same predicate.

The catch is token *flow*, not token *content*: downstream join nodes expect tokens from
their specific predecessor, and a merged node would activate from every parent that
pointed at it, fanning extra activations into contexts that never wanted them — and the
"chain position" that accumulates bindings for later conjuncts would no longer be unique.
So this is a genuine structural idea (a "shared context-free condition node" keyed by
description alone, with parent edges merged), but it needs engine-level thought about how
a shared node's activations reach contexts with different expected parent sets. It's the
one place where real network-size reduction is available.

**Decision: skip.** Too dramatic an engine-level change for this branch, and the
runtime/network payoff is unproven.

### C3. Alpha nodes keyed by `[condition env]` — skipped (env does affect matching)

`compile-condition` generates a fn taking `destructured-env`, but the body (assignments
from accessors + `compile-constraints`) never references env-bound names in the normal
case. If env genuinely cannot influence alpha matching (worth an audit of whether
constraints may reference env locals), the alpha sharing key could drop env, letting
conditions with equal constraints but different production `:env` share one alpha node.
Given `env` is also carried on the `AlphaNode` record for tooling/inspection, this would
need care — but it's plausibly free sharing.

**Decision: skip.** The audit shows env *does* matter: `compile-condition` destructures env's
keys into locals (`destructured-env`), and constraints reference them — that is env's entire
purpose. So the `[condition env]` alpha key must keep env; dropping it would merge rules
differing only in env and match the wrong value. The only safe drop case (constraint references
no env local) is degenerate and would need free-variable analysis over constraint code. Nothing
safe to gain.

## Things that looked wrong but are actually fine

- **Descending-id compile order** in `beta-graph->engine-nodes` and the child-ordering
  comment — correct and well-justified.
- **`sorted-set` for edges** — compile-time only, ordering requirement is documented; no
  runtime cost.
- **`gensym` in unnamed productions' complex-negation rule names** — doesn't leak into the
  session cache key since generated rules never enter `productions`; only affects
  determinism across recompiles, which the `:clara-rules/internal-salience` naming path
  already special-cases.

## Priority summary

1. **A1 + B1 together** — one analyzed-conditions pass, eliminating the duplicate
   `build-rule-node` traversal and the repeated `to-dnf` + schema validation.
   - [x] A1 implemented (fold extracted; see Status).
   - [x] B1 implemented — `analyze-condition` returns `:dnf`, and the fold reuses it via
         `dnf->conjunctions`, so `to-dnf` runs once per condition (see Status).
2. **A2 + B2** — single constraint walk in `condition-to-node`.
   - [x] Implemented; see Status. The expression-phase flattenings noted in B2
         (`field-name->accessors-used`, `compile-constraints`) run per node id in
         `extract-exprs`, after node sharing — out of scope for this item.
3. **A3** — cosmetic, but cheap.
   - [x] Implemented; see Status.
4. **C2** — skipped: too dramatic a change for this branch, and the payoff is unproven.