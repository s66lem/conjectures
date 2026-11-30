# Independent Adversarial Audit — Row 100 (Bozeman Conjecture 3.3 / Girth Tree Cover)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/BozemanTreeCoverGirth.lean`, `results/bozeman-tree-cover-girth/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build on `kimik3` (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) returned `ok=True rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification from a temp copy confirmed all eight main theorems (`exists_normalTree`, `NormalTree.induce_isTree`, `exists_treeCover`, `treeCoverNumber_le_ceil`, `bozeman_conjecture_3_3`, `treeCoverNumber_sharp`, `hasGirthAtLeast_four_iff`, `hasGirthAtLeast_iff_le_egirth`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire 877-line `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsTreeCover`, `treeCoverNumber`, `HasGirthAtLeast` (bridged to both `G.CliqueFree 3` at `g = 4` and Mathlib's `egirth`), `NormalTree`, and the sharpness theorem `treeCoverNumber_sharp` (for every `g ≥ 3` and `n ≥ 1`, including edge cases `n = 1` and `g = 3`) faithfully match C. Bozeman (*Australas. J. Combin.* **92**(2) (2025), 96–115; `arXiv:1810.09728` Conjecture 19) with zero vacuity.
4. **Mathematical rigor (`PASS`):** Line-by-line review of all 877 lines of Lean (`exists_normalTree` via `rehang` maximizing total depth, `adj_eq_par` / `induce_isTree` via maximal-depth potential `not_isCycle_of_potential`, `exists_cut`, and bouquet + pendant-path sharpness lower bound `bouquet_lower`), `PROOF.md`, and `paper.tex` found zero gaps. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), accurate Lean theorem statements, and `paper.pdf` (62,257 bytes) compiled with 0 TeX warnings.
