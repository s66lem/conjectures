# Independent Adversarial Audit — Row 70 (Curtis–Hogben–Roux Question 7.9, $\gamma(G) \le \mathrm{ZIR}(G)$)

- **Auditor:** Independent read-only cross-model review (`claude-sonnet-5-5`, effort `high`)
- **Date:** 2026-11-27
- **Target:** `lean/Conjectures/CurtisHogbenRouxZIR.lean`, `results/curtis-hogben-roux-zir/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks.

## Summary of Checks

1. **Build and axioms (`PASS`):** Final remote Tincan build on `kimik3` (`leanprover/lean4:v4.33.1`, Mathlib) succeeded with `rc=0`, 0 errors, and 0 warnings (`Build completed successfully (758 jobs)`). Axiom check prior to removing `#print axioms` returned exactly `[propext, Classical.choice, Quot.sound]` for all three public theorems (`CurtisHogbenRouxZIR.exists_dominating_isZIr`, `CurtisHogbenRouxZIR.gamma_le_ZIR`, `CurtisHogbenRouxZIR.sharp_K2`); private helpers are covered through the public theorems and the final file has 0 forbidden tokens and no `axiom` declarations.
2. **Forbidden tokens (`PASS`):** 0 hits across the entire file (including comments and docstrings) for `sorry`, `admit`, `axiom `, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, and `Classical.choose`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsFort`, `IsPrivateFort`, `IsZIr`, `IsMaximalZIr`, `IsDominating`, `dominationNumber`, and `upperZIrNumber` faithfully match Curtis–Hogben–Roux (*Australas. J. Combin.* 95(1) 2026 / `arXiv:2403.03921v3`, §1.3–1.4, Question 7.9). No empty-set traps (`Nat.find` witnessed by `univ`; maximal ZIr-sets nonempty via maximum-cardinality ZIr-set), empty graph is consistent ($\gamma = \mathrm{ZIR} = 0$), and `sharp_K2` witnesses non-degeneracy ($\gamma(K_2) = 1 = \mathrm{ZIR}(K_2)$).
4. **Mathematical rigor (`PASS`):** Private-fort construction $F_v$, leaf-centre lemma, domination-by-maximality argument, and $K_2$ sharpness verified line by line across `PROOF.md`, `paper.tex`, and Lean. `python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`, using explicit `require` checks across 1,100 labelled graphs on 0–5 vertices, 600 seeded graphs on 6–9 vertices, 2,100 seeded graphs on 10–16 vertices, and $K_2, P_4$ sharpness).
5. **Doc consistency (`PASS`):** Citations, theorem names, toolchain version, `\author{Salem Levinstein}`, 0 `\thanks`, 0 `\operatorname` in `.md` files, and fresh `paper.pdf` (0 TeX warnings) all match.
