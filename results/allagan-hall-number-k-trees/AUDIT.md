# Independent Cross-Model Audit — Allagan & Pereyra (*Utilitas Math.* 127, Section 5)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.AllaganHallNumberKTrees` (`lean/Conjectures/AllaganHallNumberKTrees.lean`)
- **Result package:** `results/allagan-hall-number-k-trees/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build (`kimik3`, Lean v4.33.1): `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 11 main declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings. |
| 2. Fidelity & Anti-Tautology | **PASS** | `SatisfiesHall`, `alpha`, `HallGood`, `hallNumber`, `choosability` (all `sInf` calls backed by explicit witnesses), `IsKTree` (base `K_{k+1}`, simplicial step, relabeling), `F_k` (`P_{k+3}^k ≅ K_{k-1} ∨ P_4`), `basis_lemma`, `hallBad_of_induced`, `ktree_dichotomy`, `ktree_hallNumber_classification`, and `allagan_pereyra_threshold_2k_plus_1` are faithful and non-vacuous. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`, stdlib only, `require()` with zero `assert`) prints `ALL CHECKS PASSED`, checking gadgets A–C, 4,227 basis-lemma families, all 48,400 three-list assignments on `S_{3,3}`, and 30 `k`-trees. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings. Post-audit polish added a scope note in `README.md` clarifying that chordality/2-connectedness of `S_{k,s}` and `F_k ≅ K_{k-1} ∨ P_4` are standard prose remarks rather than separate Lean predicates. |
| 5. Prior Art & Attribution | **PASS** | Exact attribution to J. A. Allagan & K. Pereyra (*Utilitas Math.* 127 (2026) 129–139, `doi:10.61091/um127-09`, Section 5) with no overclaims. |
