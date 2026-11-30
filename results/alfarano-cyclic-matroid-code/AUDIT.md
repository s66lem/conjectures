# Independent Adversarial Audit — Row 110 (Alfarano–Khathuria–Tinani Problems 4.8 & 4.11)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/AlfaranoCyclicMatroidCode.lean`, `results/alfarano-cyclic-matroid-code/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/AlfaranoCyclicMatroidCode.lean` returned `ok=True rc=0` (518 s) with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification confirmed all thirteen main theorems (`C3_9_isCyclic`, `C3_9_hasRank`, `C39_dependent_triples`, `C3_9_representable_F5`, `cyclicCode_orbit`, `orbit_isCodeMatroid`, `conjMatroid_isCodeMatroid`, `codeMatroid_eq_columns`, `core`, `C3_9_not_cyclicCode`, `problem_4_8_false`, `problem_4_11_false`, `infinite_family_not_cyclicCode`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over all 661 lines of `AlfaranoCyclicMatroidCode.lean` (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsCyclicCode`, `codeCol` / `codeMatroid` (`codeMatroid_eq_columns`), `IsCyclicMatroid`, `HasRank`, `conjMatroid`, `C39`, `inflate`, `Problem_4_8`, and `Problem_4_11` faithfully match G. N. Alfarano, K. Khathuria, and S. Tinani (*Bull. Inst. Combin. Appl.* **104** (2025), 114–152; `arXiv:2107.14214`) with no universe traps or loopholes.
4. **Mathematical rigor (`PASS`):** Hand-verified the universal identity `(a^4 + 3 a b^2)(a^4 - 3 a b^2) - 3 b^3 (-3 a^2 b) = a^8` in `core`, `cyclicCode_orbit`, `orbit_isCodeMatroid`, `conjMatroid_isCodeMatroid`, `inflate_not_cyclicCode`, and the paper-side $C_3(12)$ proofs across all characteristics, confirming transparent Lean vs. paper scope across `README.md`, `PROOF.md`, and `paper.tex`. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (70,796 bytes) compiled with 0 TeX warnings.
