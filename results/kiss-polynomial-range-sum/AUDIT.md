# Independent Adversarial Audit — Row 129

- **Target:** G. Kiss, R. Markó, G. P. Nagy, and G. Somlai, *Ars Mathematica Contemporanea* (accepted July 2026, `doi:10.26493/1855-3974.3884.4ae`, `arXiv:2311.06136`), Problem 5.2 — Disproof for every $k \ge 2$ and quantitative degree bounds for polynomials of small range sum (Theorems A–D; Problem 5.1 not addressed)
- **Lean module:** `lean/Conjectures/KissPolynomialRangeSum.lean` (namespace `KissPolynomialRangeSum`)
- **Result directory:** `results/kiss-polynomial-range-sum/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ariia` build `rc=0` (1,132 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `ash` axiom check `rc=0` confirms standard axioms only across all 11 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `rangeSum`, `IsAffineLegendreTranslate` (pointwise function equality on $\mathbb{F}_p$, making negation strictly stronger), `Problem52`, and `theorem_D` / `theorem_D_reduced` match *AMC* 3884 faithfully with non-vacuous parameter bounds. |
| 3. Mathematical rigor & consistency | **PASS** | `theorem_A`, `kiss_problem_5_2_false`, `theorem_B`, `minDeg_le`, `theorem_C`, and `theorem_D` audited sound and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex` (with Problem 5.1 honestly marked unaddressed). |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings (80,355 bytes). |

## Verified Axioms (Tincan `ash`)

All 11 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `KissPolynomialRangeSum.theorem_A`
- `KissPolynomialRangeSum.kiss_problem_5_2_false`
- `KissPolynomialRangeSum.kiss_problem_5_2_false_all`
- `KissPolynomialRangeSum.exceptional_primes_infinite`
- `KissPolynomialRangeSum.theorem_B`
- `KissPolynomialRangeSum.minDeg_le`
- `KissPolynomialRangeSum.theorem_C`
- `KissPolynomialRangeSum.theorem_D`
- `KissPolynomialRangeSum.theorem_D_reduced`
- `KissPolynomialRangeSum.not_affine_general`
- `KissPolynomialRangeSum.isAffineLegendreTranslate_of_eq`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
