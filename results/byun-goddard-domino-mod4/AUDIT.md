# Independent Adversarial Audit — Row 101 (Byun–Goddard Conjecture 2 / Domino Mod 4)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/ByunGoddardDominoMod4.lean`, `results/byun-goddard-domino-mod4/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build on `bishop` (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/ByunGoddardDominoMod4.lean` returned `rc=0` (754 s) with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification on `ultron` (`rc=0`) confirmed all five main theorems (`byun_goddard_conjecture_2`, `four_dvd_tilingCount`, `tilingCount_mod_four`, `theorem_A`, `spanningTreeCount_grid_odd_iff`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire 2,683-line `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `tilingCount r c h` faithfully counts perfect matchings (`pmR` involutions along grid edges) on the 1-indexed board `Icc 1 r ×ˢ Icc 1 c` minus even white hole `(2i, 2j)`, and `spanningTreeCount` counts spanning trees (`SimpleGraph.IsTree`) on Mathlib's `pathGraph p □ pathGraph q`. `byun_goddard_conjecture_2`, `four_dvd_tilingCount`, `tilingCount_mod_four`, `theorem_A`, and `spanningTreeCount_grid_odd_iff` match Byun–Goddard (*Bull. Inst. Combin. Appl.* **107** (2026), 32–43, `arXiv:2502.05918`) verbatim.
4. **Mathematical rigor (`PASS`):** Line-by-line review of the Lean route and `PROOF.md` (Temperley split `cnt_union`, connected-component mod-4 parity Lemmas 3.1–3.3, permanent ≡ determinant mod 2 `perm_sum_eq_det` + involution `card_zmod_two_fixed`, `ZMod 2` kernel criteria `cnt_odd_iff_vertex` / `cnt_odd_iff_edge`, and reflection-unfolding even-cut proof `ECT_iff` / `spanningTreeCount_zmod`) found zero gaps. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (79,033 bytes) compiled with 0 TeX warnings.
