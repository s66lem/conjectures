# Independent Adversarial Audit — Row 131

- **Target:** L.-P. Huang, *Linear rank-$k$ nonincreasing and preserving maps* (`arXiv:2611.31807`, 24 Nov 2026), §7.4 Open Question 1 — Resolution for all matrix shapes $(m, n)$ over $\mathbb{F}_2$ except square $(k+1) \times (k+1)$ at $k \ge 4$ (existence for $(k, k), (k, k+1), (k+1, k)$ for all $k \ge 2$; non-existence for $\max(m, n) \ge k + 2$ for all $k \ge 2$ and for square $(k+1)\times(k+1)$ at $k = 2, 3$)
- **Lean module:** `lean/Conjectures/HuangRankPreservingF2.lean` (namespace `HuangRankPreservingF2`, 1,055 lines)
- **Result directory:** `results/huang-rank-preserving-f2/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ariia` build `rc=0` (92 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `kimik3` axiom check `rc=0` confirms standard axioms only across all 8 headline declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `PreservesRankK`, `RaisesSomeLowRank`, and `HasRankRaisingPreserver` use Mathlib's `Matrix.rank` over `ZMod 2`, matching §7.4 Question 1 faithfully with zero loopholes. |
| 3. Mathematical rigor & honest scope | **PASS** | `GaloisField 2 (k + 1)` linearized-polynomial existence (`Tmap`), `f2_poly_vanishing_full_rank` (`flat_sum_zero` + downward induction on rank), `(k+1)`-minor application (`no_preserver_of_max_ge_k_add_two`), certified 3×3/4×4 flats (`Iso2`, `Low2`, `Iso3`, `One3`, `Low3`), and `huang_open_question_1_resolved_cases` audited sound. Scope honestly notes $(k+1)\times(k+1)$ for $k \ge 4$ and classification remain open. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings (73,770 bytes). |

## Verified Axioms (Tincan `kimik3`)

All 8 headline declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `HuangRankPreservingF2.exists_k_k_succ`
- `HuangRankPreservingF2.exists_k_succ_k`
- `HuangRankPreservingF2.exists_k_k`
- `HuangRankPreservingF2.f2_poly_vanishing_full_rank`
- `HuangRankPreservingF2.no_preserver_of_max_ge_k_add_two`
- `HuangRankPreservingF2.no_preserver_square_two`
- `HuangRankPreservingF2.no_preserver_square_three`
- `HuangRankPreservingF2.huang_open_question_1_resolved_cases`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
