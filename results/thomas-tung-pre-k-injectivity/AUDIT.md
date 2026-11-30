# Independent Adversarial Audit — Row 104 (Thomas–Tung Conjecture 6.1 for $k \ge 4$)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/ThomasTungPreKInjectivity.lean`, `results/thomas-tung-pre-k-injectivity/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/ThomasTungPreKInjectivity.lean` returned `rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification from a temp copy confirmed all main theorems (`pre_complement_eq`, `pre_eq_indexed`, `pre_reindex`, `pre_flip`, `base_distinct`, `not_injective_pre4_of_ge`, `not_injective_pre_of_ge`, `thomas_tung_conjecture_6_1_ge_four`, `pre_not_injOn`) depend exclusively on `[propext, Classical.choice, Quot.sound]` (`M_four` uses `[propext]` only).
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `Nat.Partition n` faithfully enforces positive integer parts summing to `n` as multisets, `pre k s = (s.powersetCard k).map prod` is proved equivalent to indexed `k`-subset products (`pre_eq_indexed`) and invariant under part reordering (`pre_reindex`), and `pre_not_injOn` / `thomas_tung_conjecture_6_1_ge_four` strictly enforce `k < card parts` matching Thomas–Tung (*Enumerative Combinatorics and Applications* **7:1** (2027) #S2R4, `arXiv:2606.19796`, Conjecture 6.1).
4. **Mathematical rigor (`PASS`):** Hand-verified all algebraic identities and Lean steps (base sum `119`, product `635040`, reciprocal sum `188` with $\kappa = 1260$, sum-of-squares 2-adic separation `two_sq_ne_five_sq`, padding coprimality `Tk_eq`, complement flip lemma, Frobenius two-coin bound, `M 4 = 22373`, `M 5 = 83356910917`), confirming honest scope statements ($k \ge 4$ proved, $k = 3$ open) across all docs. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (62,310 bytes) compiled with 0 TeX warnings.
