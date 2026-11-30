# Independent Adversarial Audit — Row 96 (Cenek et al., Second Gonality of Crown Graphs)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`) + post-edit Tincan axiom/TeX gate verification (`gemini-4-neon`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/CenekCrownSecondGonality.lean`, `results/cenek-crown-second-gonality/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks.

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build on `ariia` (`leanprover/lean4:v4.33.1`, Mathlib) returned `ok=True rc=0` (774 s) with 0 errors, 0 warnings, and 0 info messages. Post-edit `#print axioms` verification (`scratch/tincan_row96/axioms/lean.log`, 14:09:29 vs `.lean` mtime 14:06:09, `rc=0`) confirmed ALL 70/70 public theorems (including `alpha2_crown_eq_two`, `gon2_crown_eq`, `gon2_crown_eq_bound`, `gon2_crown_three`, `gon2_crown_three_lt`) depend exclusively on `[propext, Classical.choice, Quot.sound]` or subsets.
2. **Forbidden tokens (`PASS`):** Full grep of `CenekCrownSecondGonality.lean` (including comments and docstrings) and `tools/verify_result.py --skip-lean` confirmed 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `laplacian`, `LinEquiv`, `HasRankGe`, `gon2`, `IsTwoIndep`, and `crownGraph n` (`K_{n,n}` minus a perfect matching on `Fin 2 × Fin n`) faithfully match Baker–Norine chip-firing and Cenek et al. (*Australas. J. Combin.* **96**(3) (2026), 395–411, p. 403, `arXiv:2206.06907`), with exact handling of both `n ≥ 4` (`gon2 = 2n - 2`) and the `n = 3` exception (`gon2(Cr_6) = 3 < 4`).
4. **Mathematical rigor (`PASS`):** Independent line-by-line review confirmed `PROOF.md` and `paper.tex` match the Lean proof with no gaps (edge-firing bound `-2n² + 10n - 10 < 0` for `n ≥ 4`, padding reduction to degree `2n - 3`, kernel-checked `n = 4` orbit table `cube_table`). `python -O -W error verify.py` (stdlib-only) exited `0` (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** Fixed the minor wording nit in `README.md` line 21 ("Explicit firing families ($A$, $B$/$C$/$F_k$, and their mirrors)"). `tools/verify_result.py --skip-lean` passed all local gold-standard gates: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (73,970 bytes) compiled with 0 TeX warnings.
