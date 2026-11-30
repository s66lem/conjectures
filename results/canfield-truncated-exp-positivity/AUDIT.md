# Independent Adversarial Audit — Row 126

- **Target:** E. R. Canfield, S. Helton, and J. Hughes, *Contributions to Discrete Mathematics* **21(1)** (2026), 227–244 (`arXiv:2409.01489`), Conjecture 3.2 — Power-series nonnegativity of $e^{-ax} B_r(x)$ and sharp threshold $a \le \frac{1}{r+1}$
- **Lean module:** `lean/Conjectures/CanfieldTruncatedExpPositivity.lean` (namespace `CanfieldTruncatedExpPositivity`)
- **Result directory:** `results/canfield-truncated-exp-positivity/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `bishop` build `ok=True rc=0` (62.8 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `bishop` axiom check `rc=0` confirms standard axioms only across all 9 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `expNegSeries a` and `B_r r` bridged directly to Mathlib's `PowerSeries.exp ℝ` (`expNegSeries_eq_rescale`, `B_r_eq`); `canfield_conjecture_3_2`, `critical_sign_pattern`, and `sharp_threshold_iff` match Conjecture 3.2 faithfully. |
| 3. Mathematical rigor & attribution | **PASS** | `beta_nat`, `coeff_eq_integral`, reflection decomposition (`critical_J1`, `odd_decomp`), `odd_integral_mono`, `critical_sign_pattern`, and `sharp_threshold_iff` audited sound and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex` (with honest Skorski `arXiv:2101.02094` attribution). |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `bishop`)

All 9 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `CanfieldTruncatedExpPositivity.expNegSeries_eq_rescale`
- `CanfieldTruncatedExpPositivity.expNegSeries_mul_expNegSeries_neg`
- `CanfieldTruncatedExpPositivity.B_r_eq`
- `CanfieldTruncatedExpPositivity.beta_nat`
- `CanfieldTruncatedExpPositivity.coeff_mul_eq_sum`
- `CanfieldTruncatedExpPositivity.coeff_eq_integral`
- `CanfieldTruncatedExpPositivity.canfield_conjecture_3_2`
- `CanfieldTruncatedExpPositivity.critical_sign_pattern`
- `CanfieldTruncatedExpPositivity.sharp_threshold_iff`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
