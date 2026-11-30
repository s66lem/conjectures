# Independent Cross-Model Audit — Row 158 (`ZhouLiStrongDiameterTorus`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/zhou-li-strong-diameter-torus/`
- **Lean module:** `lean/Conjectures/ZhouLiStrongDiameterTorus.lean` (namespace `ZhouLiStrongDiameterTorus`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python -u tools/tincan_run.py --slot cpu --wait 1800 --timeout 3600 file Conjectures/ZhouLiStrongDiameterTorus.lean` exited `0` (50 s on ultron) with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 11 main declarations (`cut_lemma`, `HamPath.SDIAM_ge`, `cut_of_back`, `cartTorus_SDIAM_ge`, `zhouLi_conj41_false`, `zhouLi_conj41_not`, `cartTorus_three_four`, `strongTorus_SDIAM_ge`, `zhouLi_conj43_false`, `zhouLi_conj43_not`, `strongTorus_three_four`). Ten depend on `[propext, Classical.choice, Quot.sound]` and `cut_of_back` depends on `[propext, Quot.sound]`; zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (656 lines, including comments and docstrings) found `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - Standard definitions (`IsOrientation`, `IsStrong`, `IsStrongSub`, `sd`, `sdiam`, `SDIAM`, `strongProd`, `cartTorus`, `strongTorus`) match Zhou–Li (*JCMCC* 125 (2025) 165–184).
   - Non-vacuity verified (`backArc_isOrientation`, `HamPath.isStrong`, `sd_le_card`, `le_sd`).
   - Gap-free proofs verified for `cut_lemma`, `HamPath.SDIAM_ge`, `cartTorus_SDIAM_ge` (all $n, m \ge 3$), `strongTorus_SDIAM_ge` (all $n \ne m$ and all even $n = m$), and concrete $3 \times 4$ witnesses ($13 > 12$).

3. **Gate 3 (Prose alignment & scope honesty): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file agree throughout; odd $C_n \boxtimes C_n$ and Conjecture 4.2 are explicitly noted as still open.
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/zhou-li-strong-diameter-torus/verify.py` exited `0` (`ALL CHECKS PASSED`).
   - `python tools/verify_result.py --skip-lean --lean Conjectures.ZhouLiStrongDiameterTorus --dir results/zhou-li-strong-diameter-torus` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit158` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository with honest scoping; external 4-layer prior-art check was verified clean during discovery.

## Non-Blocking Notes
- Line 282 (`cut_of_back` signature) is long (style nit only).
- Auxiliary SAT-derived exact values for $3 \times 5$ are noted as computational background only, distinct from the Lean-verified lower bounds.
