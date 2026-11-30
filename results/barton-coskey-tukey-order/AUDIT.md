# Independent Adversarial Audit — Row 128

- **Target:** M. Barton, S. Coskey, and A. Ellis, *Art of Discrete and Applied Mathematics* **9** (2026) #P3.08 (`arXiv:2302.02772`), Questions 6.2 & 6.3 — Subfactorial minimum-order relations ($\exists A$ with $|A| < n!$ and $\delta(A) = \delta(A^\perp) = n$ iff $n \ge 4$) and negative resolution of self-dual uniqueness for all $n \ge 4$
- **Lean module:** `lean/Conjectures/BartonCoskeyTukeyOrder.lean` (namespace `BartonCoskeyTukeyOrder`, 795 lines)
- **Result directory:** `results/barton-coskey-tukey-order/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `mickey17` build `ok=True rc=0` (47.8 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `mickey17` axiom check `ok=True rc=0` confirms standard axioms only across all 14 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `domNum` (`ℕ∞`), `dual A` (`¬ A.rel x y`), `order` (`max |A⁻| |A⁺|`), `Iso`, `IsSelfDual`, and `canon n` ($C_n$) match *ADAM* 9 #P3.08 faithfully. |
| 3. Mathematical rigor & consistency | **PASS** | `canon_spec`, `no_subfactorial_le_three`, `block_lift`, `block_lift_selfDual`, `P19_domNum`/`P19_dual_domNum`, `barton_question_6_2_iff`, `Q20_selfDual`/`Q20_domNum`/`Q20_dual_domNum`, `barton_question_6_3_false`, and `barton_question_6_3_negative` audited sound and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `mickey17`)

All 14 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `BartonCoskeyTukeyOrder.canon_spec`
- `BartonCoskeyTukeyOrder.no_subfactorial_le_three`
- `BartonCoskeyTukeyOrder.block_lift`
- `BartonCoskeyTukeyOrder.block_lift_selfDual`
- `BartonCoskeyTukeyOrder.P19_domNum`
- `BartonCoskeyTukeyOrder.P19_dual_domNum`
- `BartonCoskeyTukeyOrder.paley_tower`
- `BartonCoskeyTukeyOrder.barton_question_6_2_iff`
- `BartonCoskeyTukeyOrder.Q20_selfDual`
- `BartonCoskeyTukeyOrder.Q20_domNum`
- `BartonCoskeyTukeyOrder.Q20_dual_domNum`
- `BartonCoskeyTukeyOrder.selfDual_tower`
- `BartonCoskeyTukeyOrder.barton_question_6_3_false`
- `BartonCoskeyTukeyOrder.barton_question_6_3_negative`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
