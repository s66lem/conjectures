# Independent Cross-Model Audit — Burchett (*Utilitas Math.* 124, Conjecture 5.1)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.BurchettBishopTwoDomination` (`lean/Conjectures/BurchettBishopTwoDomination.lean`)
- **Result package:** `results/burchett-bishop-two-domination/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build: `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 8 main declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (`flipCol_adj` uses `[propext, Quot.sound]`). Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings. |
| 2. Fidelity & Anti-Tautology | **PASS** | `bishopGraph` compares both diagonal and antidiagonal sums in `ℤ` (no mod-`n` wraparound). `IsKDom`, `kDomNum` (nonempty via `kDomSizes_nonempty`), `upperSet m` (card `4m`, 2-dominating), `flipCol` color-swapping reflection, `colorClass_twoDom_lower`, and `burchett_conjecture_5_1` (`2 ≤ n`, `Even n`) are faithful with zero vacuous hypotheses. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `ALL CHECKS PASSED`, checking the line-graph model and reflection (`n ≤ 12`), degree criterion on all subsets (`m ≤ 3`), matchings `M_1/M_2` and border columns (`n ≤ 40`), exhaustive color-class lower bounds (`n = 2, 4, 6`), and `γ_2(B_4) = 8`. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces matching 56,962-byte PDF with `0` TeX warnings, and all files agree consistently. |
| 5. Prior Art & Attribution | **PASS** | Exact attribution to P. A. Burchett (*Utilitas Math.* 124 (2025) 53–81, `doi:10.61091/um124-04`) across all files with no overclaims. |

## Non-Blocking Notes

- `PROOF.md` describes the Lean diagonal index offset slightly loosely (`2k+1±2t` vs `2k+3+2t` and `2k-1-2t` in code); mathematically identical set shifted to avoid `ℕ` truncation.
