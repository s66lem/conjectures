# Independent Adversarial Audit — Row 113

- **Target:** M. Khan, P. Panigrahi, and S. K. Panda, *Bull. ICA* **106** (2026) — Signless Laplacian permanental polynomial of balanced trees: Problem 5.1 proved for connected graphs (disconnected case open beyond $T(3, 3)$), Theorem 4.9 disproved via 22-vertex `g49`, Problem 5.2 answered NO for all $d \ge 3$ via $(13d - 11)$-vertex co-permanental non-isomorphic tree pairs, and Problem 5.3 credited to Botti–Merris (1993)
- **Lean module:** `lean/Conjectures/KhanBalancedTreePermanental.lean` (namespace `KhanBalancedTreePermanental`, 3,038 lines)
- **Result directory:** `results/khan-balanced-tree-permanental/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ariia` build `rc=0` (1,169 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `ash` axiom check `rc=0` confirms standard axioms only across all 16 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | Literal signless Laplacian permanent `permPoly`, BFS `balancedTree h d`, `problem_5_1_connected`, `theorem_4_9_false` (22-vertex `g49`), and `problem_5_2_false` (trees on `13d - 11` vertices with non-leaf degree `d` via `PendInv`) match the paper faithfully with zero degeneracies. |
| 3. Mathematical rigor & consistency | **PASS** | `g49` (21 edges) and `A13`/`B13` edges match identically across `.lean`, `PROOF.md`, `paper.tex`, and `verify.py`. Scope framing honest across all documents (connected case vs. disconnected case, Botti–Merris 1993 credited for Problem 5.3). |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-I -O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `ash`)

All 16 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- Headline theorems: `problem_5_1_connected`, `theorem_4_9_false`, `problem_5_2_false`
- Key helpers: `iso_of_layers`, `tree_stage`, `stage_counts`, `starDegree_g49`, `starDegree_B33`, `Z_A13_eq_B13`, `permPoly_fill`, `A13_not_iso_B13`, `fill_not_iso`, `balanced_isTree`, `lay_balanced`, `psi_tree_coeffs`, `rootMult_stage`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
