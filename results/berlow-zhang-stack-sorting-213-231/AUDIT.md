# Independent Cross-Model Audit — Berlow (*Discrete Math.* 344, Conj. 5.1) & Zhang (*ECA* 5:3, Conj. 4.2)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.BerlowZhangStackSorting213231` (`lean/Conjectures/BerlowZhangStackSorting213231.lean`)
- **Result package:** `results/berlow-zhang-stack-sorting-213-231/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build (`kimik3`): `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 11 main declarations depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings. |
| 2. Fidelity & Anti-Tautology | **PASS** | `Avoids213`, `Avoids231`, `Legal`, `stackInsert` (top-to-bottom stack avoidance), generic `sT`, `s213_231_eq_fast`, `s213_231_perm`, `ext_monovariant`, and `berlow_conjecture_5_1_213_231` faithfully match Berlow (2021) & Zhang (2025) with zero vacuous hypotheses; the companion `s_{132,213}` / `s_{231,312}` half is explicitly noted as open in `README.md` and `paper.tex`. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `ALL CHECKS PASSED`, checking literal-vs-fast machine equivalence (`n ≤ 7`), F1/F2/`S_n`/complement symmetry, monovariant (`n ≤ 8`), `s(id)=rev` & `s(rev)=id` (`n ≤ 30`), and periodic points (`n ≤ 8`). |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and 0-indexed vs 1-indexed conventions are clearly documented. |
| 5. Prior Art & Attribution | **PASS** | Exact citations to Berlow (*Discrete Math.* 344(11) (2021) 112571, `arXiv:2008.01164`), Zhang (*ECA* 5:3 (2025) #S2R18, `doi:10.54550/ECA2025V5S3R18`, `arXiv:2405.01854`), and Cerbai–Claesson–Ferrari (2020), scoped strictly to the `s_{213,231}` half. |

## Non-Blocking Notes

- `paper.tex` refers to Zhang's Conjecture 4.2 via the two Berlow maps without repeating Zhang's third complement pair `(231,312)` (which `README.md` lists explicitly).
