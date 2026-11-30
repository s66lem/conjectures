# Independent Adversarial Audit — Row 97 (Curtis–Flagg–Hogben Question 3.47)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`) + local TeX gate verification (`gemini-4-neon`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/CurtisFlaggHogbenSkewIrredundance.lean`, `results/curtis-flagg-hogben-skew-irredundance/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks.

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/CurtisFlaggHogbenSkewIrredundance.lean` returned `ok=True rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification from a temp copy confirmed all main theorems (`curtis_flagg_hogben_q347`, `mem_skewClosure_iff`, `acyclic_core`, `exists_null_vector`, `card_eq_finrank_of_maximal`, `card_eq_finrank_of_minimal`, `skewIR_eq`, `skewir_eq`, `skewZ_eq`, `upperSkewZ_eq`, `lin_subset_skewClosure`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire 668-line `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsSkewFort`, `IsSkewIr`, `skewStep`, `skewClosure`, and the four parameters `skewir`, `skewZ`, `upperSkewZ`, `skewIR` faithfully match B. Curtis, M. Flagg, and L. Hogben (*Australas. J. Combin.* **96**(2) (2026), 335–373, Question 3.47, `arXiv:2509.18486`), including degenerate edge cases (empty vertex set, edgeless graphs, non-emptiness of `sInf`/`sSup` domains via `exists_maximal_skewIr` and `exists_minimal_skewForcing`).
4. **Mathematical rigor (`PASS`):** Line-by-line review of all 668 lines of Lean (`acyclic_core`, `exists_null_vector`, `mem_skewClosure_iff`, `card_eq_finrank_of_maximal`, `card_eq_finrank_of_minimal`, `curtis_flagg_hogben_q347`), `PROOF.md`, and `paper.tex` found zero defects. `python -O -W error verify.py` passed on 3,421 forests plus paper calibrations (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` confirmed `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (64,100 bytes) compiled with 0 TeX warnings.
