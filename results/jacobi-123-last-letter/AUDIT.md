# Independent Adversarial Audit — Row 102 (Henke–Hoffman–Stephens–Yuan–Zhuang Problem 9.1)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`) + minor citation fix & PDF rebuild (`gemini-4-neon`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/Jacobi123LastLetter.lean`, `results/jacobi-123-last-letter/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 blocking defects; fixed minor `Theorem 6.1` -> `Proposition 6.1` citation label in `paper.tex`).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/Jacobi123LastLetter.lean` returned `ok=True rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification from a temp copy confirmed all ten main theorems (`F_functional_eq`, `F_eq`, `a_last_one`, `A_ell_gf`, `A_ell_closed`, `example_jacobi`, `example_not_jacobi`, `card_last_zero`, `card_last_pos`, `main`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire 1,097-line `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `rho`, `IsJacobi`, `Avoids123`, `J123`, `j`, `a`, `F`, and `A` on `Equiv.Perm (Fin n)` faithfully match Problem 9.1 of Henke–Hoffman–Stephens–Yuan–Zhuang (*Enumerative Combinatorics and Applications* **7:1** (2027) #S2R2, `arXiv:2509.11494`), including consistent 1-based last-letter indexing (`a n ℓ`), empty/singleton base cases, and calibration examples `416972` (Jacobi) and `417926` (non-Jacobi).
4. **Mathematical rigor (`PASS`):** Line-by-line review of all Lean proof steps (`J_app_zero`, `cap_app_zero`, `J_app2`, `cap_app2`, `decomp2`, `card_last_zero`, `card_last_pos`, `main`, `F_functional_eq`, `a_last_one`, `A_ell_gf`, `A_ell_closed`), `PROOF.md` (including hand-verification of §4 Lagrange inversion), and `paper.tex` found zero gaps, with transparent documentation of Lean vs. paper-only scope. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** Aligned `paper.tex` line 32 to `Proposition~6.1` matching `PROOF.md`, recompiled `paper.pdf` with 0 TeX warnings, and confirmed `tools/verify_result.py --skip-lean` returns `ALL GOLD-STANDARD LOCAL GATES PASSED` (clean Markdown/LaTeX lint, `\author{Salem Levinstein}`, no `\thanks`).
