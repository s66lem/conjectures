# Independent Audit Report — Row 167 (Ferland JCMCC 125 Directed Torus Toughness & Conj. 4.2)

- **Auditor:** Independent cross-model read-only audit (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-30
- **Lean file:** `lean/Conjectures/FerlandDirectedTorusToughness.lean` (namespace `FerlandDirectedTorusToughness`)
- **Result package:** `results/ferland-directed-torus-toughness/`
- **Verdict:** **PASS (all 5 gold-standard gates)**

## Gate Summary

| Gate | Status | Notes |
|---|---|---|
| 1. Build, axioms, tokens | **PASS** | `tincan_run.py file Conjectures/FerlandDirectedTorusToughness.lean` exited 0 (`rc=0`, Lean v4.33.1) with 0 errors, 0 warnings, 0 info lines. All 11 main theorems depend only on `[propext, Classical.choice, Quot.sound]` (`rc=0`, no `sorryAx`, `ofReduceBool`, `trustCompiler`, or custom axioms). 0 forbidden tokens across the entire file including comments/docstrings. |
| 2. Mathematical fidelity & anti-tautology | **PASS** | `Digraph` from Mathlib; `Arc`, `SC`, `numComp`, `separating`, `toughness` (`WithTop Q`), `dirTorus` on `ZMod n x ZMod m`, and `graphToughness` match Ferland's definitions. `Conjecture42` ranges over arbitrary finite `V` with `|V| >= 4` and `m <= |V|(|V|-1)/2`; `ferland_conjecture_4_2_false` refutes it cleanly at `ZMod 4`, `m = 2` via `cycleChord`, and `ferland_conj42_counterexample` establishes the general `n >= 4`, `ceil(n/2) <= m <= n-2` counterexample family. `ferland_torus_toughness` proves `tau = m / (n + m^2 - 2m)` for all `2 <= m <= n` with no vacuous hypotheses. |
| 3. Prose & LaTeX alignment | **PASS** | `README.md`, `PROOF.md`, and `paper.tex` match the Lean statements, ranges, and proof structure (winding/singleton lemmas, `s < m` case split, potential `pi`). `\author{Salem Levinstein}` present; 0 `\thanks` and 0 disallowed LaTeX operator macros in Markdown/LaTeX. |
| 4. Artifact verification | **PASS** | `python -O -W error verify.py` exited 0 (`ALL CHECKS PASSED`). `verify_result.py` passed all local gates; `tectonic` built `paper.pdf` with 0 TeX errors and 0 TeX warnings. |
| 5. Scope & prior art | **PASS** | Ferland's directed torus toughness conjecture after Theorem 3.5 is proved for all `n >= m >= 2`, and Conjecture 4.2 is disproved cleanly. No duplicate topic exists in the repository. Minor non-blocking nits noted: closing remarks in `PROOF.md`/`paper.tex` on `m < n/2`, `m = n-1`, `m = n`, and `n <= 5` are clearly labelled as unformalized remarks. |
