# Independent Cross-Model Audit — Brešar–Hedžet–Henning (*AJC* 96(1) §4, `arXiv:2506.18345`)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.BresarPollutedGridPercolation` (`lean/Conjectures/BresarPollutedGridPercolation.lean`)
- **Result package:** `results/bresar-polluted-grid-percolation/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build: `rc=0` (705 s), `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 13 primary theorems (`perimeter_step`, `perimeter_monovariant`, `perimeter_lower_bound`, `leaf_mem`, `gadget_bound`, `per_gridGraph`, `per_pollutedGrid`, `grid_percNum_eq`, `counterexample_7x7`, `counterexample_8x6_k7`, `unbounded_gap_family`, `open_problem_false`, `pollutedMax_gap_unbounded`) depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings (`decide +kernel` only). |
| 2. Fidelity & Anti-Tautology | **PASS** | `Reach` encodes standard 2-bootstrap percolation (`≥ 2` distinct infected neighbors); `gridGraph`, `pollutedGrid`, `percNum` (nonempty via `percolates_univ`), `pollutedMaxPercNum` (bounded by `m*n` and invoked via `le_pollutedMax` on explicit `A`), and ceiling formula `((m-2)*(n-2)+1)/2` match the paper cleanly with no vacuous bounds. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, `require()` with zero `assert`) prints `ALL CHECKS PASSED` (~2 s), checking small-grid brute force (`m, n ≤ 5`), Lean seed sets up to `14×14`, perimeter identity, and the `7×7`, `8×6`, and `7×(6p+1)` (`p = 1..8`) families. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and remaining open cases (`k = ⌈(m-2)(n-2)/2⌉`, `k ≤ 6`, tori, exact `m_k^max`) are stated accurately. |
| 5. Prior Art & Attribution | **PASS** | Attribution to Brešar–Hedžet–Henning (*Australas. J. Combin.* 96(1) (2026) 27–37, `arXiv:2506.18345`) is consistent across all package files with no overclaims. |

## Non-Blocking Notes

1. The audit verified axioms on the 13 main theorems (the formalizer checked all 99 declarations).
2. The docstring for `unbounded_gap_family` exceeds 100 columns and is trivially true at `p = 0` (already documented as meaningful for `p ≥ 1`).
