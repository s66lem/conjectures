# Independent Adversarial Audit — Row 106 (Blecher–Knopfmacher Dyck Sojourns)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/BlecherKnopfmacherDyckSojourns.lean`, `results/blecher-knopfmacher-dyck-sojourns/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build on `ariia` (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/BlecherKnopfmacherDyckSojourns.lean` returned `ok=True rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification confirmed all main theorems (`sojourns_bijection`, `height_spec`, `blecher_knopfmacher_refined`, `blecher_knopfmacher_conjecture`, `blecher_knopfmacher_one_one`, `phi_mem`, `psi_mem`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire 791-line `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsDyck`, `dyckPaths`, `height` (`height_spec`), `sojourns` (`sojourns_bijection`), `V`, `W`, `Vh`, `Wh`, and the `(1, 1)` boundary exception faithfully match the Conjecture on p. 106 of A. Blecher and A. Knopfmacher (*Contributions to Discrete Mathematics* **20**(2) (2025), 98–108), including edge cases `n = 0`, `r = 1`, and `(n, r) = (1, 1)`.
4. **Mathematical rigor (`PASS`):** Line-by-line review of all Lean proof steps (`phi`, `psi`, `phi_mem`, `psi_mem`, `splitHigh_spec`, `splitHigh_eq`, `blecher_knopfmacher_refined`, `blecher_knopfmacher_conjecture`, `blecher_knopfmacher_one_one`), `PROOF.md`, and `paper.tex` found zero gaps. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (52,524 bytes) compiled with 0 TeX warnings.
