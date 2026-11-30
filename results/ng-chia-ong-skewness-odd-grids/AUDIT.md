# Independent Adversarial Audit — Row 95 (Ng–Chia–Ong Conjectures 1.3 and 2.4)

- **Auditor:** Independent cross-model line-by-line review (`gemini-4-neon`, reviewing `claude-opus-5-5` formalization)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/NgChiaOngSkewnessOddGrids.lean`, `results/ng-chia-ong-skewness-odd-grids/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks.

## Summary of Checks

1. **Build and axioms (`PASS`):** Post-edit remote Tincan build on `kimik3` (`leanprover/lean4:v4.33.1`, Mathlib; `scratch/tincan_row95/build/lean.log`) succeeded with `rc=0`, 0 errors, and 0 warnings (`8706/8706`). Post-edit `#print axioms` check (`scratch/tincan_row95/axioms/lean.log`, `rc=0`) confirmed ALL 55/55 public theorems in `NgChiaOngSkewnessOddGrids.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]` or subsets (45 exact, 9 `[propext, Quot.sound]`, `forall_of_closed` zero axioms).
2. **Forbidden tokens (`PASS`):** Full line-by-line inspection of all 878 lines and `tools/verify_result.py --skip-lean` confirmed 0 hits for all forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `).
3. **Spec faithfulness and anti-vacuity (`PASS`):** Faithful rotation-system planarity, exact `boxGraph` vertex/edge counts, and $\mu = q - 2(p - 2)$ definitions matching C. L. Ng, G. L. Chia, and P.-H. Ong (*Australas. J. Combin.* **96**(3) (2026), 412–422), with the paper's upper bounds passed transparently as hypotheses in `conjecture_1_3_of_upper_bound` and `conjecture_2_4_of_upper_bound`.
4. **Mathematical rigor (`PASS`):** Verified all 878 lines of Lean (`planar_edges_le`, $\mathbb{Z}/2\mathbb{Z}$ dart-marking double count on unit squares, `kainenMu_add_one_le_skewness`, `hypercube_skewness_ge`, `grid3_skewness_ge`), `PROOF.md`, and `paper.tex` line by line. `python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `README.md`, `PROOF.md`, `paper.tex`, `verify.py`, and Lean agree on all theorem names, bounds, and citations, with clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` compiled with 0 TeX warnings (`verify_result.py --skip-lean`: `ALL GOLD-STANDARD LOCAL GATES PASSED`).
