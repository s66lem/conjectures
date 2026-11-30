# Independent Adversarial Audit — Row 127

- **Target:** H. V. Chu, R. Geng, K. King, S. J. Miller, K. Tresch, and A. Vasseur, *INTEGERS* **26** (2026) #A53, Section 5, Problem 2 — General companion-matrix determinant recurrence for Schreier-type multisets $|A^{(s)}_{p,q,n}|$ for all $(s, p, q) \in \mathbb{N}_{>0}^3$
- **Lean module:** `lean/Conjectures/ChuSchreierMultisetRecurrence.lean` (namespace `ChuSchreierMultiset`, 1,030 lines)
- **Result directory:** `results/chu-schreier-multiset-recurrence/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `johnny5` build `rc=0` (34.6 s, 0 errors, 0 warnings, 0 info). Tincan `ash` axiom check `rc=0` confirms standard axioms only across all 17 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `ground`, `A`, `a`, `minF`, `compC`, and `D` match *INTEGERS* 26 #A53 faithfully; `a_eq_G` bridges the minimum condition, `a s p q 0 = 0` is proved, and concrete instances `recurrence_2_1_3` / `recurrence_2_1_5` confirm non-vacuity. |
| 3. Mathematical rigor & consistency | **PASS** | Slack-family `G(n, j)` linear system, Cramer's rule identity `D_mul_gps`, `diag(t^{pr})` conjugation degree bounds (`natDegree_Q_lt`, `coeff_D_top`), `D_q_eq_one`, `D_s_eq_one`, and all five Section 5 cases audited sound and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex` (with prior work credited and the $\gcd(s, q) > 1$ sharpening honestly marked open). |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `ash`)

All 17 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `ChuSchreierMultiset.D_coeff_zero`
- `ChuSchreierMultiset.D_natDegree`
- `ChuSchreierMultiset.D_degree`
- `ChuSchreierMultiset.D_leadingCoeff_abs_one`
- `ChuSchreierMultiset.compC_pow_self`
- `ChuSchreierMultiset.schreier_multiset_recurrence_of_le`
- `ChuSchreierMultiset.schreier_multiset_recurrence`
- `ChuSchreierMultiset.D_q_eq_one`
- `ChuSchreierMultiset.recurrence_q_eq_one`
- `ChuSchreierMultiset.D_s_eq_one`
- `ChuSchreierMultiset.D_2_1_3`
- `ChuSchreierMultiset.D_2_1_5`
- `ChuSchreierMultiset.recurrence_2_1_3`
- `ChuSchreierMultiset.recurrence_2_1_5`
- `ChuSchreierMultiset.D_2_1_2`
- `ChuSchreierMultiset.D_2_1_4`
- `ChuSchreierMultiset.D_2_3_2`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
