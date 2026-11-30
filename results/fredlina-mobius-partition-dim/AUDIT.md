# Independent Cross-Model Audit — Fredlina–Putri–Baskoro (*EJGTA* 14(2), Problem 1)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.FredlinaMobiusPartitionDim` (`lean/Conjectures/FredlinaMobiusPartitionDim.lean`)
- **Result package:** `results/fredlina-mobius-partition-dim/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build (`kimik3`, Lean v4.33.1): `rc=0` (823.9 s), `0` errors, `0` warnings, `0` info messages. Tincan `axioms` (`kimik3`, `rc=0`, 653.7 s): all 8 main theorems (`mobiusLadder_dist`, `partitionDim_ge_three`, `mobiusLadder_partitionDim_ge_three`, `mobiusLadder_partitionDim_small`, `mobiusLadder_partitionDim_ten`, `mobiusLadder_partitionDim_ge_twelve`, `fredlina_mobius_partitionDim`, `burger_depends_on_permutation`) depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `set_option`) across code, comments, and docstrings. |
| 2. Mathematical Fidelity | **PASS** | `partitionDim` (`sInf` over surjective resolving `π : V → Fin k` with non-emptiness proved via `discrete_resolving`), `classDist`, `IsResolvingPartition`, `mobiusLadder` (`i ± 1`, `i + n/2 mod n`), and `burgerGraph` (`IsBurgerPerm` with `σ_min`, `σ_full`) faithfully match the definitions. |
| 3. Proof Soundness & Scope | **PASS** | Distance formula proved via descent certificates; lower bound `p ≥ 3` proved from 3 distinct neighbors per vertex; `M_4, M_6, M_8` certified via sound Boolean exhaustive search (`failB_sound`/`goodB_sound`, symmetry reduction proved via `comp_perm`/`no_resolving_of_check`); `M_10` by explicit 3-partition; all even `n ≥ 12` via Patterns A (even `m`) and A' (odd `m`); burger graph `B(4, 1)` permutation dependence certified with `p = 4` vs `p = 3`. Scope accurately distinguishes the completely resolved Möbius ladder half from the still-open general burger-graph classification. |
| 4. Automated Verification | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`; standalone `verify.py` (`python -O -W error`, `collections.deque` only, `require()` with zero `assert`) passes. |
| 5. Package & LaTeX Quality | **PASS** | Zero Markdown/LaTeX lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces matching 65,765-byte PDF with `0` TeX warnings. |

## Non-Blocking Notes

- The `n = 5` burger-graph swap remark (`σ_min` gives 3 vs `(12)(34)` gives 4) is exhaustively verified in `verify.py` (Python-level, outside the Lean theorem).
- The exploratory SAT remark for `5 ≤ n ≤ 25` is explicitly labeled in `PROOF.md` as not proved in the package.
