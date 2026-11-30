# Independent Audit Report — Row 160 (Spahn-Zeilberger DML 11 Conjs. 3.1 & 4.1 — River Crossing)

- **Auditor:** Independent cross-model read-only audit (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-30
- **Lean file:** `lean/Conjectures/SpahnZeilbergerRiverCrossing.lean` (namespace `SpahnZeilbergerRiverCrossing`)
- **Result package:** `results/spahn-zeilberger-river-crossing/`
- **Verdict:** **PASS (all 5 gold-standard gates)**

## Gate Summary

| Gate | Status | Notes |
|---|---|---|
| 1. Build, axioms, tokens | **PASS** | Tincan Lean v4.33.1 exited 0 (`758 s`) with 0 errors, 0 warnings, and 0 info lines. `#print axioms` on all main and key supporting declarations (`conjecture_3_1`, `conjecture_3_1_boundary`, `conjecture_4_1_corrected`, `conjecture_4_1_printed_false`, `conjecture_4_1_printed_ne`, `conjecture_4_1_sign_restored_ne`, `transfer`, `shortest_eq`, `tab_spec`, `conj31_base`, `A41_rec`, `pow_apply_eq_W`, `cut`) reports only `[propext, Classical.choice, Quot.sound]`. Zero forbidden tokens across the entire file including comments. |
| 2. Mathematical fidelity & anti-tautology | **PASS** | `stateGraph` is a genuine Mathlib `SimpleGraph` on `Fin (M+1) x Fin (C+1) x Bool` with `Legal` and `BoatOK` constraints; `minSteps` is `SimpleGraph.dist`, `solutionCount` counts walks of exact length, and `shortestCount` combines them. `conjecture_3_1` covers all `i >= 3` with boundary failures proved at `i = 1, 2`. `conjecture_4_1_corrected` proves the power-series identity `mk A41 * mk den41 = mk num41` in `Z[[X]]` (`den41 0 = 1`), while `printed_false` and `sign_restored_ne` refute the printed numerator at `x^0` and `x^7`. |
| 3. Prose & LaTeX alignment | **PASS** | `README.md`, `PROOF.md`, and `paper.tex` match Lean statements, ranges, and honest scope limits (companion families clearly flagged as computational/unformalized). `\author{Salem Levinstein}` present; 0 `\thanks` and 0 disallowed LaTeX operator macros. |
| 4. Artifact verification | **PASS** | `python -O -W error verify.py` printed `ALL CHECKS PASSED`. `verify_result.py --skip-lean` passed all local gates; Tectonic rebuilt `paper.pdf` (68,823 bytes) with 0 TeX errors and 0 TeX warnings. |
| 5. Scope & prior art | **PASS** | No duplicate entry exists in the repository; scope claims match the formalized Lean theorems. |
