# Independent Adversarial Audit — Row 93 (Budden–Moun–Jakhar–Prange Conjecture 4.1)

- **Auditor:** Independent cross-model line-by-line review (`gemini-4-neon`, reviewing `claude-opus-5-5` formalization)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/BuddenConnectedRamseyStars.lean`, `results/budden-connected-ramsey-stars/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (after fixing the swapped first/second case label for $\delta$ in `PROOF.md` and `paper.tex` and rebuilding `paper.pdf`).

## Summary of Checks

1. **Build and axioms (`PASS`):** Post-edit remote Tincan build on `kimik3` (`leanprover/lean4:v4.33.1`, Mathlib; `scratch/tincan_row93/build/lean.log`) succeeded with `rc=0`, 0 errors, and 0 warnings (`8706/8706`). Post-edit `#print axioms` check (`scratch/tincan_row93/axioms/lean.log`, `rc=0`) confirmed ALL 38/38 public theorems in `BuddenConnectedRamseyStars.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]` or subsets.
2. **Forbidden tokens (`PASS`):** Full line-by-line inspection of all 766 lines and `tools/verify_result.py --skip-lean` confirmed 0 hits for all forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `).
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsStronglyConnected`, `starRamseyNumber`, and `starConnectedRamseyNumber` match Section 1 of M. Budden, M. Moun, J. Jakhar, and R. Prange (*Australas. J. Combin.* **95**(2) (2026), 364–380) verbatim, with `avoidsStars_iff_not_hasMonoStar` bridging degree caps to monochromatic $K_{1, n_c}$ avoidance.
4. **Mathematical rigor (`PASS`):** Verified all 766 lines of Lean (self-contained Burr–Roberts theorem `starRamseyNumber_eq_burrRoberts`, `obstruction_no_sc_avoiding`, infinite families `not_ramseyConnected_three_family` and `not_ramseyConnected_caseB_family`, `forall_t_ge_three_exists_counterexample`, `conjecture_4_1_false`, and exact `r_334_eq_nine`, `rc_334_eq_eight`, `rc_334_lt_r_334`), `PROOF.md`, and `paper.tex`. `python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** Fixed the single prose swap between the two Burr–Roberts cases for $\delta$ in `PROOF.md` (line 42) and `paper.tex` (line 77) and recompiled `paper.pdf` with 0 TeX warnings. All docs agree with Lean, clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`).
