# Independent Cross-Model Audit — Pereira–Campos (*AMC* 25 #P3.01, Conjecture 3.1)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.PereiraCamposLP0SnarkDomination` (`lean/Conjectures/PereiraCamposLP0SnarkDomination.lean`)
- **Result package:** `results/pereira-campos-lp0-snark-domination/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build: `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 15 main declarations depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`block_is_petersen_minus_path` uses `[propext]`, `block_monochromatic_parity` uses no axioms). Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings. |
| 2. Fidelity & Anti-Tautology | **PASS** | `lpGraph`, `IsLP0Central`, `IsLP0Snark`, `lp0Snark`, `IsCubic`, `IsBridgeless`, `IsThreeEdgeColorable`, `IsSnark`, `IsDominatingSet`, `domNum`, and `HasDisjointCopies` faithfully match Pereira–Campos (*AMC* 25, #P3.01, Conjecture 3.1). Petersen-minus-$P_3$ isomorphism is certified against $K(5,2)$ via `decide +kernel`; packing bound $50\mu \le 7k+1$ holds for any interpretation of $G_T^3$; no vacuous hypotheses. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `ALL CHECKS PASSED`, checking $K(5,2)$ labeling, all $3^8$ block colorings, cubic/connected/bridgeless/LP0 checks for $j \le 6$, dominating set consistency with Lean, gap for $j \le 2000$, and exact frontier DP confirming $\gamma = i = 24$ at $k = 13$ ($n = 92$). |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and all numbers match across `README.md`, `PROOF.md`, `paper.tex`, and Lean. |
| 5. Prior Art & Attribution | **PASS** | Conjecture 3.1 and Theorem 2.7 are accurately quoted and attributed (AMC 3285, DOI recorded), with no overclaims. |

## Non-Blocking Notes

1. The prose remark that $\mu(G_j) = 1$ (giving gap $j$) under the block-aligned reading of $G_T^3$ is remark-level and not needed for the main theorem, which proves the unconditional bound for all $\mu$ with $50\mu \le 7k+1$.
2. Hypothesis `hj : 1 ≤ j` in `pereira_campos_conjecture_3_1_false_infinite` and `_packing` is harmlessly stronger than needed (the statement also holds at `j = 0`).
3. Prior-art search logs are stored in the discovery notes (`scratch/strike_180a_opus/NOTES.md`).
