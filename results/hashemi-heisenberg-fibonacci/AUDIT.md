# Independent Cross-Model Audit — Row 171 (`HashemiHeisenbergFibonacci`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/hashemi-heisenberg-fibonacci/`
- **Lean module:** `lean/Conjectures/HashemiHeisenbergFibonacci.lean` (namespace `HashemiHeisenbergFibonacci`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python -u tools/tincan_run.py --slot cpu --wait 1500 --timeout 3000 file Conjectures/HashemiHeisenbergFibonacci.lean` exited `0` (480 s) with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 28 main declarations (`Heis.equivUT`, `HeisSym.equivSym`, `Heis.card`, `paperSeq_eq_padSeed`, `LEN_spec`, `K_spec`, `root_identity`, `root_mul_root`, `fpoly_isRoot_one_iff_dvd`, `main_window`, `fpoly_separable_ZMod`, `not_dvd_K`, `minimalPeriod_eq_pK`, `minimalPeriod_eq_K`, `minimalPeriod_eq_of_invariant`, `LEN_HP`, `LEN_MDH`, `LEN_MGH`, `HP_conjecture_false`, `HP_conjecture_iff`, `HP_counterexample_family`, `MDH_question_true`, `MGH_question_false`, `K_four_three`, `LEN_four_three`, `K_three_three`, `K_three_nine`, `LEN_MGH_three`). Twenty-seven depend on `[propext, Classical.choice, Quot.sound]` and `paperSeq_eq_padSeed` depends on `[propext, Quot.sound]`; zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (2,085 lines, including comments and docstrings) found `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - Group construction (`Heis`, explicit isomorphism `equivUT` to upper-unitriangular $3 \times 3$ matrices over `ZMod p`, BCH isomorphism `equivSym` for $p \ne 2$, relations $x^p = y^p = 1$, $z = [y, x]$ central) is completely faithful.
   - `paperSeq`, `paperSeq_eq_padSeed`, `LEN_spec`, `K_spec`, and all three published seeds (`window_HP`, `window_MDH`, `window_MGH`) faithfully match Hashemi–Pirzadeh (*JCMCC* 120), Mehraban–Deveci–Hincal (*NNTDM* 29(4)), and Mehraban–Gulliver–Hincal (*AMEN* 25).
   - Product lemma (`root_identity`, `root_mul_root`), coprime-annihilator non-resonant proof (`central_per_NR`), $f = (X-1)f_1$ resonant drift (`central_per_R`), invariant criterion (`minimalPeriod_eq_of_invariant`), and all three resolutions (`HP_conjecture_false`, `MDH_question_true`, `MGH_question_false`) verified rigorous and non-vacuous.

3. **Gate 3 (Prose alignment & scope honesty): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file agree on all theorems, seed conventions, and the odd-prime scope ($p \ne 2$).
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/hashemi-heisenberg-fibonacci/verify.py` exited `0` (`ALL CHECKS PASSED`).
   - `python tools/verify_result.py --skip-lean --lean Conjectures.HashemiHeisenbergFibonacci --dir results/hashemi-heisenberg-fibonacci` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit171` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository with honest scoping across all three papers (external 4-layer prior-art check + LeftToSolve PR search verified clean during discovery).

## Non-Blocking Notes
- Mathlib's commutator convention gives `⁅x, y⁆ = hz⁻¹`, which is harmless because its abelian coordinates vanish under either convention.
- In `README.md`, `G_2` with $\alpha=\beta=\gamma=1$ refers to the MDH paper's group-family notation, not $p = 2$.
