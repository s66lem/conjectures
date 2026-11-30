# Independent Cross-Model Audit — Row 156 (`BresarDirectProductPercolation`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/bresar-direct-product-percolation/`
- **Lean module:** `lean/Conjectures/BresarDirectProductPercolation.lean` (namespace `BresarDirectProductPercolation`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python tools/tincan_run.py --slot cpu --wait 1200 file Conjectures/BresarDirectProductPercolation.lean` exited `0` with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 20 listed main theorems (`layer_percolates`, `directProd_percNum_eq_r`, `cliqueChain_percNum_ge_block`, `cliqueChain_percNum_ge`, `cliqueChain_two_percNum`, `problem_4_false_all_r`, `problem_4_smallest`, `starGraph_percNum`, `Ht_percNum`, `problem_3_theorem_2`, `problem_3_factor_product`, `problem_3_false_unbounded_gap`, `problem_3_smallest`, `starGraph_connected`, `Ht_connected`, `Ht_nonBipartite`, `cliqueChain_connected`, `cliqueChain_nonBipartite`, `cliqueChain_degree`, `exists_time`). Every declaration depends only on subsets of `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (including comments and docstrings) returned `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - Definitions (`directProd`, inductive $r$-neighbor closure `Reach`, `percNum`, `IsNonBipartite`, `starGraph`, `Ht`, `cliqueChain`) match the standard mathematical definitions and Brešar–Hedžet–Herrman (*DMGT* 46) Problems 3 and 4.
   - `problem_4_false_all_r` refutes Problem 4 for every $r \ge 2$ and arbitrary additive gap $M$, with non-vacuous connectivity, non-bipartiteness, and minimum-degree hypotheses discharged explicitly.
   - `problem_3_false_unbounded_gap` refutes Problem 3 for $r = 2$ with arbitrary additive gap $M$, with exact formula $k(5t - 2) + t$ (safe `Nat` subtraction for $t \ge 1$) and hand-verified smallest witnesses ($P_3 \times H_1$: $7 > 6$; two bridged triangles: $3 > 2$).
   - Block-counting bound `cliqueChain_percNum_ge_block` and its consequence `cliqueChain_percNum_ge` verified sound.

3. **Gate 3 (Prose alignment): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file match on theorem names, formulas, and the block-counting argument.
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/bresar-direct-product-percolation/verify.py` exited `0` (`ALL CHECKS PASSED`).
   - `python tools/verify_result.py --skip-lean --lean Conjectures.BresarDirectProductPercolation --dir results/bresar-direct-product-percolation` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit156` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository; scope statements are accurate (Problem 4 refuted for all $r \ge 2$; Problem 3 refuted for $r = 2$ with unbounded additive gap; multiplicative ratio question noted open).

## Non-Blocking Notes
- Prose background mentions Proposition 2 and Problem 5 of the source paper for context only; neither affects any Lean-verified theorem.
