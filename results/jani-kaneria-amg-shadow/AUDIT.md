# Independent Cross-Model Audit — Row 145 (`JaniKaneriaAMGShadow`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/jani-kaneria-amg-shadow/`
- **Lean module:** `lean/Conjectures/JaniKaneriaAMGShadow.lean` (namespace `JaniKaneriaAMGShadow`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python tools/tincan_run.py --slot cpu --wait 1200 file Conjectures/JaniKaneriaAMGShadow.lean` exited `0` (781 s) with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 11 main declarations (`D4_C3_not_AMG`, `jani_kaneria_open_problem_negative`, `D2_C3_hasAMG`, `D3_C3_hasAMG`, `D2_C5_hasAMG`, `search_complete`, `search_complete96`, `valid_of_isAMG`, `normalise`, `edge47`, `sym96`). Every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (including comments and docstrings) returned `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - Definitions (`edgeLabel`, `IsAMG` via `Set.BijOn` onto `Icc 1 q`, `shadowGraph`, `cycleGraph`) faithfully match Jani–Kaneria (*Utilitas Math.* 127).
   - `valid_of_isAMG` bridges the graph definition to the shifted `Valid` state model (`[0,96]`, `q = 48`) with no unproved steps.
   - Symmetry normalization (`normalise`, `edge47`, `sym96`) and search completeness (`search_complete`, `search_complete96`) verified gap-free; all 5 search roots are kernel-refuted via pure `decide +kernel` (zero `native_decide`).
   - All three positive witnesses (`D2_C3_hasAMG`, `D3_C3_hasAMG`, `D2_C5_hasAMG`) are formally verified and independently checked by `verify.py`.

3. **Gate 3 (Prose alignment & scope honesty): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean docstring agree on claims and exact scope ($D_4(C_3)$ refutes the shadow-graph question; splitting graphs $\mathrm{Spl}_m(C_{2k+1})$, $m \ge 6$, and $D_4(C_5)$ remain open; $D_5(C_3)$ is noted computational only and not formalized in Lean).
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/jani-kaneria-amg-shadow/verify.py` exited `0` (`ALL CHECKS PASSED`), using `require()` without `assert`.
   - `python tools/verify_result.py --skip-lean --lean Conjectures.JaniKaneriaAMGShadow --dir results/jani-kaneria-amg-shadow` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit145` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Claims are strictly scoped without overclaiming; external prior-art gate was verified clean during discovery.

## Non-Blocking Notes
- `README.md` lists "Zenodo DOI pending" prior to preprint minting and estimates `verify.py` runtime at ~5 s (actual ~8 s under load).
