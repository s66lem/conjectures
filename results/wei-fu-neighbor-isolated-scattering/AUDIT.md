# Independent Cross-Model Audit — Wei–Fu (*Utilitas Math.* 126, Conjecture 2.10)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.WeiFuNeighborIsolatedScattering` (`lean/Conjectures/WeiFuNeighborIsolatedScattering.lean`)
- **Result package:** `results/wei-fu-neighbor-isolated-scattering/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build: `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 13 main declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings (`decide +kernel` only on the 64-subset hexagon lemma). |
| 2. Fidelity & Anti-Tautology | **PASS** | `closedNbhd`, `survivalSet`, `survivalGraph`, `IsAdmissible`, `isAdmissible_iff_paper`, `isAdmissible_iff_p3Free`, and `Conjecture_2_10` (exact two-range piecewise formula) match Wei–Fu (*Utilitas Math.* 126 (2026) 159–169, Conj. 2.10). `NIS (W q) = -q` is proved via both the upper bound and explicit attained witness `Sstar`; `W19` on `Fin 19` via `NIS_eq_of_iso` refutes literal `Conjecture_2_10` with zero vacuous hypotheses; perfect-square behavior is transparently explained. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `ALL CHECKS PASSED`, checking exhaustive `NIS` over all `2^n` subsets for `W_1, W_2, W_3` (`-1, -2, -3`), all 64 subsets for the hexagon lemma, `conjBound`/`ceilSqrt` up to `n < 5000`, and gap witnesses. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and all formulas and theorem names match across `README.md`, `PROOF.md`, `paper.tex`, and Lean. |
| 5. Prior Art & Attribution | **PASS** | Exact attribution to Z. Wei and W. Fu (*Utilitas Math.* 126 (2026) 159–169, `doi:10.61091/um126-07`), with no overclaims and clean 4-layer prior-art provenance. |

## Non-Blocking Notes

1. `verify.py` runs exhaustive `2^n` subset verification for `q ≤ 3` and checks the lemma-derived formula and bound comparisons up to `q = 60` (disclosed in `README.md` and `paper.tex`).
2. For square orders such as `6q + 1 = 25` (`q = 4`), `conjBound` uses `2 - √n` while literal `Conjecture_2_10` has empty ranges (disclosed in `README.md`; literal refutation uses `n = 19`).
