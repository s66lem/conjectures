# Independent Adversarial Audit — Row 67 (Dimitrov Dedekind $\psi$-Quadratic Triples)

- **Auditor:** Independent read-only cross-model review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-27
- **Target:** `lean/Conjectures/DimitrovPsiQuadraticTriples.lean`, `results/dimitrov-psi-quadratic-triples/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks.

## Summary of Checks

1. **Build (`PASS`):** Compiled cleanly on remote Tincan node `ash` (`leanprover/lean4:v4.33.1`, `rc=0`, `ok=True`), with 0 errors, 0 warnings, and 0 info messages beyond `#print axioms`.
2. **Axioms (`PASS`):** All 12 public definitions, lemmas, and theorems (`dedekindPsi`, `IsPsiQuadraticTriple`, `dedekindPsi_one`, `dedekindPsi_pos`, `dedekindPsi_prime_pow`, `dedekindPsi_two_pow`, `dedekindPsi_mul_of_coprime`, `dedekindPsi_two_pow_mul_odd`, `two_dvd_dedekindPsi_of_odd_gt_one`, `psi_quadratic_triple_classification`, `isPsiQuadraticTriple_iff`, `dimitrov_question_1_answer_no`) depend on exactly `[propext, Classical.choice, Quot.sound]`.
3. **Forbidden tokens (`PASS`):** 0 matches across the entire file (including comments and docstrings) for `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`.
4. **Spec faithfulness and mathematical rigor (`PASS`):** `dedekindPsi` faithfully defines $\psi(n) = \prod_{p \mid n} p^{\nu_p(n)-1}(p+1)$ with $\psi(1) = 1$, prime powers, multiplicativity, and positivity proved; `IsPsiQuadraticTriple` matches Dimitrov (*NNTDM* 32(1) 2026, §4, eq. (23)); `psi_quadratic_triple_classification` is an unconditional `↔` over positive `a, b, c` without vacuous hypotheses; `python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`, 18 triples for $a \le b \le 300{,}000$).
5. **Doc consistency (`PASS`):** `README.md`, `PROOF.md`, `paper.tex`, `verify.py`, and Lean theorems are completely consistent, with zero `\operatorname` in `.md` files.
