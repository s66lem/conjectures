# Independent Cross-Model Audit — da Fonseca & Saraiva (*DML* 16, Problem 2.1)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.DaFonsecaIntegralGraphDiameter` (`lean/Conjectures/DaFonsecaIntegralGraphDiameter.lean`)
- **Result package:** `results/da-fonseca-integral-graph-diameter/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build: `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 10 main declarations (`eigenvalue_int_of_isIntegralGraph`, `eigenvector_int_of_isIntegralGraph`, `charpoly_eq_of_cert`, `blk_le_of_walk`, `connected_and_diam`, `G4_connected`, `G4_diam`, `G4_isIntegral`, `G4_below_bound`, `da_fonseca_saraiva_problem_2_1`) depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings (`decide +kernel` only on finite `G4` certificate checks). |
| 2. Fidelity & Anti-Tautology | **PASS** | `diam` (sup of `SimpleGraph.dist`), `blockGraph` (`symm`, `loopless`), `IsIntegralGraph` (`charpoly (adjZ G) = ∏ (X - C (lam i))`), `adjZ_eq`, `eigenvalue_int_of_isIntegralGraph`, `eigenvector_int_of_isIntegralGraph`, `charpoly_eq_of_cert` (via `Pᵀ P = diag d` with `d i ≠ 0` and `charpoly_mul_comm`), `sumFin`/`allFin`/`ballL` soundness lemmas, `G4_diam` (`= 8`), and `da_fonseca_saraiva_problem_2_1` (`4 * 20 < 8 * 11`) are completely sound and non-vacuous. Scope accurately notes that `G4` is formalized in Lean while `G6` and the general even-`p` family are in `PROOF.md` and `verify.py`, and infinitely many `D` remains open. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `ALL CHECKS PASSED`, checking the Moran lemma for `p = 1..12`, order/diameter/spectrum of `G2, G4, G6, G8`, bound check for even `p ≤ 20`, parsed Lean `G4` matrices, and a negative control. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and all numbers agree across `README.md`, `PROOF.md`, `paper.tex`, and Lean. |
| 5. Prior Art & Attribution | **PASS** | Exact attribution to C. M. da Fonseca & P. Saraiva (*Discrete Math. Lett.* 16 (2025) 116–120, `doi:10.47443/dml.2025.170`, Problem 2.1) with no overclaims. |

## Non-Blocking Notes

- The `n ≤ 9` `nauty-geng` non-existence remark in `paper.tex` is a background aside from discovery notes, outside `verify.py`.
