# Independent Audit Report — Row 173 (`ARXM-30134` Problems 7.1/7.2 — Complexity of Type-A and Type-B Vertex Orderings)

- **Auditor:** Independent cross-model read-only audit (`Anthropic/claude-opus-5-5`)
- **Date:** 2026-11-30
- **Lean file:** `lean/Conjectures/CaroTuzaOddOrderingComplexity.lean` (4,607 lines, namespace `CaroTuzaOddOrderingComplexity`)
- **Result package:** `results/caro-tuza-odd-ordering-complexity/`
- **Verdict:** **PASS (all 5 gold-standard gates)**

## Gate Summary

| Gate | Status | Notes |
|---|---|---|
| 1. Mathematical faithfulness of definitions | **PASS** | `dMinus`/`dPlus`, `IsTypeAOrder`, `IsTypeBOrder` checked word for word against Tuza's Section 7 text in `arXiv:2411.10046v1` (`d^-(v)` odd or `0`; or `d^-(v)` even and `d^+(v) = 0`). Orders are bijections `V ≃ Fin (card V)`. `IsBipartite` is a proper `Bool` 2-coloring. `CNF`/`Satisfiable` use the standard semantics with nonempty clauses. `Is3CNF` means every clause has length 3. `Is21CNF` bounds clause length to 2–3 and each variable to at most 3 occurrences, at most 2 of each sign. `HGraph`/`HBipGraph`, the pendant `C_4`/`K_4` gadgets and `GBipTypeAGraph`/`GTypeBGraph` are explicit graphs with no hypotheses built in. `toveySplit` is a concrete renaming plus implication cycle. No vacuous or conclusion-encoding definitions. |
| 2. Statement strength & non-vacuity | **PASS** | `end_to_end_3SAT_to_bipTypeA` gives `Satisfiable Φ ↔ HasTypeAOrder`, bipartiteness, `Δ ≤ 5` and `≤ 51 L` vertices. `end_to_end_3SAT_to_typeB` gives both `Satisfiable Φ ↔ HasTypeAOrder` and `Satisfiable Φ ↔ HasTypeBOrder` on a single graph, plus `Δ ≤ 6` and `≤ 39 L` vertices. Both hold for every 3-CNF with no extra premises. The linear-size and degree bounds need `Is21CNF`, which `is21CNF_toveySplit` supplies. `dichotomyGraph_*` gives an explicit 18-vertex bipartite graph that has a Type-B order and no Type-A order, derived from the reduction applied to the unsatisfiable `(x_0) ∧ (¬x_0)`. |
| 3. Lean integrity & axioms | **PASS** | All 11 forbidden tokens: 0 hits anywhere in the file, comments included. Ran the Tincan `axioms` job on node `ariia` with the toolchain `v4.33.1`: `rc=0`, 176 s, no errors, warnings or info lines. All 10 declarations depend only on `[propext, Classical.choice, Quot.sound]`; `dichotomyGraph_isBipartite` uses the subset `[propext, Quot.sound]`. |
| 4. Companion artifacts & prose alignment | **PASS** | `python -O -W error verify.py` printed `ALL CHECKS PASSED`. `tools/verify_result.py --skip-lean` passed every local gate: forbidden tokens, style lint (0 disallowed Markdown operator macros), verifier, and a tectonic build of `paper.pdf` with 0 TeX warnings. `paper.tex` has `\author{Salem Levinstein}` and 0 `\thanks`. README, PROOF and paper state the same constants as the Lean theorems (`Δ ≤ 5`/`Δ ≤ 6`, `51 L`/`39 L`, 18 vertices). They also scope the Lean work correctly: Cook–Levin, planar 3-SAT and sparsification are cited in prose, not formalized. |
| 5. Overall verdict | **PASS** | No blocking findings. |

## Non-blocking notes

- Polynomial-time computability of the reductions is argued in prose only. The Lean constructions are `noncomputable`, and the formalized content is correctness plus size and degree bounds.
- The planar sharpening (PROOF.md, Corollary 1) cycles each variable's occurrences in the planar rotation order. The Lean `toveySplit` cycles them in occurrence-index order. Both orders are equisatisfiable, but only the rotation order is claimed to preserve planarity, and planarity is outside the Lean scope.
