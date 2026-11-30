# Independent Cross-Model Audit — Kuzman–Šparl (*EJC* 32(3) #P3.9, Question 21)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.KuzmanFractionalExtendableCayley` (`lean/Conjectures/KuzmanFractionalExtendableCayley.lean`)
- **Result package:** `results/kuzman-fractional-extendable-cayley/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build (`bishop`, 751 s): `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 9 main declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`. Zero forbidden tokens across code, comments, and docstrings (`decide +kernel` only on finite decidable checks). |
| 2. Fidelity & Anti-Tautology | **PASS** | `IsFracTExtendable` uses the exact primary definition (every `t`-matching extends to an FPM with weight `1` on `M`), with `extend_of_hasFPM_induce` and symmetric `permWeight` (`½([σv=u]+[σu=v])`) rigorously sound (2-cycles get weight `1`, longer cycles `½`, vertex sum `1`). `kuzman_sparl_question_21` has no vacuous hypotheses and settles Question 21 completely (`n = 13`, `t = 2`, minimum allowed `t ≥ 2`); `circ23_not_twoHalfExtendable` holds for all `n ≥ 8`. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`) prints `ALL CHECKS PASSED`, checking the witness for odd `9 ≤ n ≤ 79`, fractional 2-extendability for odd `13 ≤ n ≤ 61, n ≠ 15`, failure at `n ∈ {7, 9, 11, 15}`, cycle invariants up to `n = 41`, 63-graph minimality scan (`n ∈ {7, 9, 11}`), and all 76 Lean certificates. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and scope cleanly separates unconditional Lean theorems (`n = 13` Q21 answer, `¬THalfExt` for `n ≥ 8`, triangle-free for `n ≥ 10`) from the paper-level Theorem 19 infinite family and open Question 20. |
| 5. Prior Art & Attribution | **PASS** | Exact attribution to Kuzman–Šparl (*EJC* 32(3) (2025) #P3.9, `doi:10.37236/13360`, `arXiv:2409.01729`) with no overclaims. |

## Non-Blocking Notes

- `circ23_not_twoHalfExtendable` does not need the connectivity clause of `IsTExtendable` (it refutes perfect-matching extension directly), which is harmless.
