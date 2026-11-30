# Independent Cross-Model Audit — Row 152 (`AlmeidaSMagicProducts`)

- **Auditor:** Claude Sonnet (`claude-sonnet-5-5`, independent read-only audit)
- **Date:** 2026-11-29
- **Result directory:** `results/almeida-s-magic-products/`
- **Lean module:** `lean/Conjectures/AlmeidaSMagicProducts.lean` (namespace `AlmeidaSMagicProducts`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Gate-by-Gate Summary

1. **Gate 1 (Build, axioms, forbidden tokens): PASS**
   - Foreground Tincan build `python tools/tincan_run.py --slot cpu --wait 1200 file Conjectures/AlmeidaSMagicProducts.lean` exited `0` (63 s) with `0` errors, `0` warnings, and `0` info lines.
   - Foreground Tincan axiom check covered all 21 top-level theorems (`almeida_problem_2_8`, `almeida_problem_2_15`, `direct_nec`, `cart_nec`, `direct_suff`, `cart_suff`, `good3`, `good3_even`, `good3_odd`, `good5_even`, `good5_odd`, `good_pad`, `good_all`, `askol_i1`–`i3`, `ahook_i1`–`i3`, etc.). Every declaration depends only on `[propext, Classical.choice, Quot.sound]` (with `askol_*` and `ahook_*` using only `[propext, Quot.sound]`). Zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - Full-file forbidden-token scan (including comments and docstrings) found `0` hits.

2. **Gate 2 (Mathematical fidelity & anti-tautology): PASS**
   - Standard definitions verified: S-magic labeling (injective, positive integer labels with uniform open-neighborhood sum over `neighborFinset`), `completeMultipartite n r`, `cycle4` on `ZMod 4`, `directProd`, and `cartesianProd`.
   - `almeida_problem_2_8` establishes the exact set equality for all $n \ge 1, r \ge 2$ (covering the source's $n \ge 2$ and the $n = 1$ case $K_r \times C_4$).
   - `almeida_problem_2_15` establishes the exact set equality for all $r \ge 2$ and odd $n \ge 3$ with $h_{\min} = 2nr + 1$ ($r$ even) and $2nr + 2$ ($r$ odd), proved unconditionally in both directions via `good_all` (base cases $n = 3, 5$ and step-4 induction `good_pad`).
   - All Skolem (`askol`) and hooked Skolem (`ahook`, O'Keefe) sequences are explicitly constructed and verified in closed form inside Lean with no external hypotheses.

3. **Gate 3 (Prose alignment): PASS**
   - `README.md`, `PROOF.md`, `paper.tex`, and the Lean file match on all theorem names, formulas, and sequence tables.
   - Zero forbidden LaTeX macros in Markdown files; `paper.tex` has `\author{Salem Levinstein}` without `\thanks`; O'Keefe and Blackburn–Etzion are cited strictly for attribution.

4. **Gate 4 (Artifacts & reproducible checks): PASS**
   - `python -O -W error results/almeida-s-magic-products/verify.py` exited `0` (`ALL CHECKS PASSED`), using `require()` without `assert`.
   - `python tools/verify_result.py --skip-lean --lean Conjectures.AlmeidaSMagicProducts --dir results/almeida-s-magic-products` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`.
   - Independent `tectonic` compile of `paper.tex` to `D:\conjectures_tmp\audit152` exited `0` with `0` TeX warnings or errors.

5. **Gate 5 (Prior-art & scope sanity): PASS**
   - Unique in the repository with no overlapping entries; claims strictly scoped to Almeida (*BICA* 106, 2026) Problems 2.8 and 2.15 (external 4-layer prior-art check was already verified clean during discovery).

## Non-Blocking Notes
- A few Lean lines exceed 100 characters (style nit only).
- Root `README.md` and `lean/Conjectures.lean` intentionally left untouched pending PR integration.
