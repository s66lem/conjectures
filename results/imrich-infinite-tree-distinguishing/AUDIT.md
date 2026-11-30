# Independent Adversarial Audit — Row 99 (Imrich–Kalinowski–Lehner–Pilśniak–Stawiski Conjecture 4.3)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`) + verbatim AMC PDF/DOI verification (`gemini-4-neon`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/ImrichInfiniteTreeDistinguishing.lean`, `results/imrich-infinite-tree-distinguishing/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/ImrichInfiniteTreeDistinguishing.lean` returned `rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification from a temp copy confirmed all main theorems (`conjecture_4_3_false`, `T_isTree`, `T_condition`, `T_not_two_dist`, `lemma1_mu_le_a`, `conjecture_only_if`, `theorem2`, `theorem2_vertex`, `theorem2_edge`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Case-insensitive scan over the entire 1,311-line `.lean` file (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** Verified verbatim against the AMC accepted manuscript PDF (`scratch/strike_130a_opus/dl/amc/3485.pdf`, `doi:10.26493/1855-3974.3485.2c5`, `arXiv:2506.14402v1`): `Is2Distinguishable`, `branchSet` / `Branch`, `RootedIso`, `mu`, `rootedA`, and `ConjCondition` match Conjecture 4.3 faithfully with no universe loophole (`Conjecture_4_3` quantifies over `Type`, where the countable counterexample lives) and exhaustive coverage of all vertex types and directions in `T_condition`.
4. **Mathematical rigor (`PASS`):** Line-by-line review of all Lean proof steps (`T_isTree`, `T_condition`, `T_not_two_dist`, `lemma1_mu_le_a`, `theorem2_vertex`, `theorem2_edge`, `theorem2`), `PROOF.md`, and `paper.tex` found zero gaps, with transparent documentation of the paper-only items (`a(Y) = 2` Claim A and the finite-tree invariant centre corollary). `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (61,562 bytes) compiled with 0 TeX warnings.
