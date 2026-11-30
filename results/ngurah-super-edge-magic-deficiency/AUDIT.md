# Independent Cross-Model Audit — Ngurah–Simanjuntak–Baskoro (*EJGTA* 13(1), Open Problem 1)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.NgurahSuperEdgeMagicDeficiency` (`lean/Conjectures/NgurahSuperEdgeMagicDeficiency.lean`)
- **Result package:** `results/ngurah-super-edge-magic-deficiency/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build (`ultron`, 446 s): `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms` (`bishop`, 749 s): all 10 main declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings (`decide +kernel` only on `n = 16, 20`). |
| 2. Fidelity & Anti-Tautology | **PASS** | `IsSEMT` (0-indexed with documented shift of 1 / magic-constant shift of 3), `isSEMT_iff` (Lemma 1.1), `semd` on `WithTop ℕ`, `twoC4UnionCn n` (`2C_4 ∪ C_n`), parity lower bound `twoC4UnionCn_not_semt_even`, and complete case coverage (`16`, `20`, `16R+32`, `16R+36`) faithfully settle the first sentence of Open Problem 1 (`4 < n`, `n % 16 ∈ {0, 4}`), with the second sentence explicitly noted as open. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `499 labelings verified` and `ALL CHECKS PASSED`, checking all labelings directly on the graph and cross-checking the Lean `gammaZ`/`gammaF` formulas. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and all files agree consistently. |
| 5. Prior Art & Attribution | **PASS** | Exact attribution to Ngurah–Simanjuntak–Baskoro (*EJGTA* 13(1) (2025) 43–56, `doi:10.5614/ejgta.2025.13.1.4`), claiming only the first sentence of Open Problem 1 with no overclaims. |

## Non-Blocking Notes

- Helper lemmas `natCard_neighborSet_*` and `semd_eq_one_of` have no docstrings (harmless).
