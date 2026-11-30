# Independent Cross-Model Audit — Row 164 (`TranTsujieTypeBIsh`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/tran-tsujie-type-b-ish/`
- **Lean module:** `lean/Conjectures/TranTsujieTypeBIsh.lean` (namespace `TranTsujieTypeBIsh`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python -u tools/tincan_run.py --slot cpu --wait 1800 --timeout 3600 file Conjectures/TranTsujieTypeBIsh.lean` exited `0` (`ok=True`, `0` errors, `0` warnings, `0` info lines).
   - Foreground Tincan axiom check covered all 16 main declarations (`tran_tsujie_conjecture_1_17`, `finite_field_method`, `charPoly_eq_rookPoly`, `card_complement_S_eq_rook`, `card_complement_I_eq_rook`, `card_complement_S_eq_I`, `count_subsystem`, `rank_map_eq`, `card_solutions`, `card_IE`, `card_ST`, `card_IT`, `card_ExtCfg`, `card_Cfg`, `card_Cfg_empty`, `card_Cfg_contract`). Every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (1,769 lines, including comments and docstrings) found `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - `coxArr` ($B_\ell$), `shiArr`, `ishArr`, `board`, `charPoly` (Whitney's formula over $\mathbb{Q}$), `rookPoly`, and `rookVal` faithfully match Tran–Tsujie (*ALCO* 8(1), 2025) Conjecture 1.17.
   - `finite_field_method` (Athanasiadis's finite-field method) is proved completely unconditionally inside Lean; `charPoly_eq_rookPoly` deduces polynomial equality from agreement at infinitely many large primes.
   - `tran_tsujie_conjecture_1_17` proves `charPoly (shiArr G) = charPoly (ishArr G) ∧ charPoly (shiArr G) = rookPoly G` for all $\ell$ and all digraphs $G$ with no freeness hypothesis.

3. **Gate 3 (Prose alignment): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file agree throughout (including transparent documentation of the Lean recursive block-contraction proof vs. prose stars-and-bars proof on the Shi side).
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/tran-tsujie-type-b-ish/verify.py` exited `0` (`ALL CHECKS PASSED`).
   - `python tools/verify_result.py --skip-lean --lean Conjectures.TranTsujieTypeBIsh --dir results/tran-tsujie-type-b-ish` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit164` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository with honest scoping (Theorem 1.16 credited to the authors; external 4-layer prior-art check verified clean during discovery).
