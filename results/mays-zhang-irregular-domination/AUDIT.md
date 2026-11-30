# Independent Cross-Model Audit — Row 157 (`MaysZhangIrregularDomination`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/mays-zhang-irregular-domination/`
- **Lean module:** `lean/Conjectures/MaysZhangIrregularDomination.lean` (namespace `MaysZhangIrregularDomination`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python tools/tincan_run.py --slot cpu --wait 1200 file Conjectures/MaysZhangIrregularDomination.lean` exited `0` (608 s) with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 12 main declarations (`mays_zhang_conjecture_4_1`, `mays_zhang_problem_5_2`, `irrDomGraph_of_triple`, `prismC5K2_isIrrDomGraph`, `extGraph_connected`, `extGraph_comap`, `extGraph_dist_tail`, `extGraph_dist_h`, `extGraph_dist_v2_W`, `extGraph_dist_v0_W`, `rank_injective`, `rank_surjective`). Every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (including comments and docstrings) returned `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - `MinIrrDom` (`pos`, `inj`, `dom` over all of $V(G)$, and `priv`) matches Mays–Zhang (*DML* 11, 2023) minimal irregular dominating set verbatim; `IsIrrDomGraph` uses `G.comap ι = H` (slightly stronger than isomorphism, hence completely sound); `diam` matches graph diameter for connected graphs.
   - All hypotheses in `mays_zhang_conjecture_4_1`, `mays_zhang_problem_5_2`, and `irrDomGraph_of_triple` are non-vacuous and match `PROOF.md`.
   - Bonus prism theorem `prismC5K2_isIrrDomGraph` independently verified: `prismAdj` defines $C_5 \square K_2$ (10 vertices, 15 edges, 3-regular) and the witness triple `h = 0, v2 = 1, v0 = 9` satisfies every distance and privacy condition rigorously.

3. **Gate 3 (Prose alignment): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file match on theorem names, definitions, triple conditions (T1–T3), and the $C_5 \square K_2$ finding.
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/mays-zhang-irregular-domination/verify.py` exited `0` (`ALL CHECKS PASSED`).
   - `python tools/verify_result.py --skip-lean --lean Conjectures.MaysZhangIrregularDomination --dir results/mays-zhang-irregular-domination` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit157` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository with honest scoping; external 4-layer prior-art check was verified clean during discovery.

## Non-Blocking Notes
- `IsIrrDomGraph` formalizes the induced-subgraph relation via exact equality `G.comap ι = H` (stronger than graph isomorphism).
- The prism refutation of Mays–Zhang (*Contrib. Math.* 6, 2022) Prop. 4.1 / Cor. 4.1 is scoped specifically to $C_5 \square K_2$.
