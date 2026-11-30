# Independent Cross-Model Audit — Row 154 (`ChatterjeeZhangGalaxyRamseyIndex`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/chatterjee-zhang-galaxy-ramsey-index/`
- **Lean module:** `lean/Conjectures/ChatterjeeZhangGalaxyRamseyIndex.lean` (namespace `ChatterjeeZhangGalaxyRamseyIndex`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python -u tools/tincan_run.py --slot cpu --wait 1800 --timeout 5400 file Conjectures/ChatterjeeZhangGalaxyRamseyIndex.lean` exited `0` (779 s) with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 17 main declarations (`chatterjee_zhang_twoGalaxy_ramsey_index`, `jcmcc_conjecture_4_1`, `ejm_conjecture_4_1`, `ejm_conjecture_4_2`, `ejm_question_4_1_packing`, `hasRamseyChain_twoGalaxy_iff`, `capacities_surj`, `hasStarRamseyChain_twoGalaxy_iff`, `ascendingRamseyIndex_le_k`, `ascendingRamseyIndex_le_k_sub_one`, `model_slack0`, `model_slack1`, `lemmaP`, `lemmaP0`, `SS_one`, `SS_two`, `SS_three`). Every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (including comments and docstrings) returned `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - Graph definitions (`twoGalaxy x y`, monochromatic subgraph chains with Mathlib's `SimpleGraph.Copy`, pairwise edge-disjointness, `edgeSet.ncard = i`, well-defined `sSup`/`sInf` for `ramseyIndexColoring` and `ascendingRamseyIndex`) faithfully match *JCMCC* 129 Conj. 4.1 and *EJM* 10 Conjs. 4.1–4.2 & Q4.1.
   - Bridge theorems (`hasRamseyChain_twoGalaxy_iff`, `capacities_surj`, `hasStarRamseyChain_twoGalaxy_iff`), soundness of the exhaustive search (`back_sound`), and kernel table soundness (`checkAll_sound`, `checkSorted_sound`, `packB_iff`) verified gap-free and non-vacuous.
   - Exact statements of `jcmcc_conjecture_4_1`, `ejm_conjecture_4_1`, `ejm_conjecture_4_2`, and `ejm_question_4_1_packing` (exact exceptional patterns `E1pat`/`E0pat` for $k \ge 8$) verified faithfully.

3. **Gate 3 (Prose alignment): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file match on all theorem names, formulas, and exceptional sets.
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/chatterjee-zhang-galaxy-ramsey-index/verify.py` exited `0` (`ALL CHECKS PASSED`), with no `assert` statements.
   - `python tools/verify_result.py --skip-lean --lean Conjectures.ChatterjeeZhangGalaxyRamseyIndex --dir results/chatterjee-zhang-galaxy-ramsey-index` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit154` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository with honest scoping (`ejm_question_4_1_packing` scoped to $k \ge 8$ and $m \in \{T_k, T_k + 1\}$; external 4-layer prior-art check was verified clean during discovery).

## Non-Blocking Notes
- `ejm_question_4_1_packing` encodes Question 4.1 via the star-chain characterization, clearly noted in `README.md`.
- `lean/Conjectures.lean` and root `README.md` intentionally left untouched pending PR integration.
