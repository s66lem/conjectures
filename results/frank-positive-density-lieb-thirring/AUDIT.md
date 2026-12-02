# Independent 5-Gate Gold-Standard Audit: `Conjectures.FrankPositiveDensityLiebThirring` (`ARXM-30154`)

- **Date:** 2026-12-02 (Build 3 Gate 2 / SHA / local-gate re-check; Gates 1, 4, 5 audited 2026-12-01 and re-verified)
- **Target:** `Conjectures.FrankPositiveDensityLiebThirring` (Rupert L. Frank, `arXiv:2007.09326`, Positive-Density Lieb–Thirring Questions A & B, `ARXM-30154`)
- **Lean file SHA-256:** `E7D1D98358224DEECC24C57AFEEE5EA4AE6F94B7A8AB5ED629E6683FE3C8CB82` (`lean/Conjectures/FrankPositiveDensityLiebThirring.lean`, 1,247 lines)
- **Public declarations:** 92 total (`14` definitions + `78` theorems; `0` private declarations)
- **Overall Verdict:** **PASS (5 / 5 Gates Passed — Gold Standard)**

## Gate Summary

| Gate | Verdict | Key Evidence |
|---|---|---|
| **Gate 1 — Faithfulness & Scope** | **PASS** | Faithful formalization of Frank `arXiv:2007.09326` Questions A & B constants, Beta/Gamma phase-space integrals, Aizenman–Lieb lifting, 1D log-free assembly, and exact Lindhard threshold against `SOLUTION.md`; 92/92 exact Scope table match on Build 3 (`0` missing, `0` extra, `0` duplicates); honest paper-only separation; `0` row numbers, `0` `operatorname` macros in `.md`, `0` `file:///` links in repo docs. |
| **Gate 2 — Independent Tincan Build & Axiom Audit** | **PASS** | `lake build Conjectures.FrankPositiveDensityLiebThirring` on `ariia` (job `20598a153cb47d9954843db8`, `cpu` slot, 16 threads, `15.12s`) exited `rc=0` (`Build completed successfully (8706 jobs)`), `0` errors / `0` warnings / `0` info. Full `#print axioms` audit across all `78/78` public theorems on `tars` (job `cd3983681143a9d109c977a0`, `cpu` slot, 18 threads, `18.72s`, `rc=0`) confirmed every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. |
| **Gate 3 — Zero Forbidden Tokens & Naming** | **PASS** | Re-verified on Build 3 (1,247 lines): `verify_result.py --skip-lean` printed `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`; `0` hits across all 11 forbidden tokens (code and comments); `92/92` public declarations have ASCII non-dotted names. |
| **Gate 4 — Verifier Gate** | **PASS** | `python -O -W error results/frank-positive-density-lieb-thirring/verify.py` exited `0`, `0` warnings, printed `ALL CHECKS PASSED` (stdlib-only: `cmath`, `math`, `time`; `0` `assert` statements; also re-verified inside `verify_result.py`). |
| **Gate 5 — Manuscript Gate** | **PASS** | `paper.tex` has `\author{Salem Levinstein}`, `0` `\thanks`, `9/9` labels resolved, `4/4` citations resolved, faithful to Lean + `verify.py` with honest scope separation; `paper.pdf` (`108,109` bytes, `%PDF-1.5`, 6 pages) compiled with `0` TeX warnings. |

---

## Detailed Audit Findings

### Gate 1: Faithfulness & Scope — **PASS**

- **Mathematical faithfulness against `scratch/pr31_sources/218_frank_lt/SOLUTION.md` and `arXiv:2007.09326`:**
  - **Beta/Gamma & semiclassical constants:** `betaR`, `integral_beta`, `integral_scaled_beta`, `integral_posPart_beta`, `integral_sym_beta`, `Lcl`, `Lcl_three_halves_one` ($L^{\mathrm{cl}}_{3/2,1} = 3/16$), `dim_step_constant`, `three_sixteenths_mul_Lcl_two` ($\frac{3}{16} L^{\mathrm{cl}}_{2,d-1} = L^{\mathrm{cl}}_{3/2,d}$), and `lift_constant` match the exact formulas in `SOLUTION.md` (§3, §6).
  - **1D phase-space integrals:** `phase_space_one_dim`, `linear_coeff_one_dim`, and `linear_coeff_three_halves` ($3\mu/8$) faithfully formalize the 1D semiclassical constant and linear term.
  - **Positive-density Aizenman–Lieb lifting & induction (Question A):** `psi`, `liftDensity`, `lift_density_identity`, `positive_density_lifting`, `aizenman_lieb_lifting`, `semiclassical_induction`, and `soliton_vacuum_identity` accurately formalize the pointwise Beta lifting identity, step-potential lifting from $\gamma_0 = 3/2$ to all $\gamma > 3/2$, and dimensional induction giving $L'_{\gamma,d} = L^{\mathrm{cl}}_{\gamma,d}$ for all $d \ge 1, \gamma \ge 3/2$.
  - **Exact 1D Lindhard threshold at $\gamma = 3/2$ (Question B, Part 2):** `fermiDeriv`, `lindhardIntegrand`, `chi`, `chiZero`, `lindhardHalf`, `chi_two_eq`, `chiZero_eq`, `chiZero_closed`, `chi_two_div_chiZero` ($\chi_{\gamma,1}(2)/\chi_{\gamma,1}(0) = 1/(2(\gamma-1))$), `lindhard_above_semiclassical`, `lindhard_eq_semiclassical_three_halves`, `lindhard_below_semiclassical`, `chiZero_three_halves` ($3/8$), and `semiclassical_fails_below_threshold` faithfully match `SOLUTION.md` §7 Part II.
  - **Log-free 1D constant assembly for $1 < \gamma < 3/2$ (Question B, Part 1):** `flls_weight`, `flls_beta_ratio`, `prufer_jacobian_constant`, `weight_subadditive`, `young_three_halves`, constants `cSm`, `deltaP`, `kappaP`, `bigK`, pointwise inequalities `psi_split_one` through `W_bound`, and `logFreeConst` / `log_free_assembly` match the exact constants and factors of 2 in `SOLUTION.md` §7 Part I and `paper.tex` §5.
- **Honest scope separation:** Both `README.md` (lines 8, 33, 62) and `paper.tex` (Abstract, Section 6 `Verification`) explicitly state which operator-theoretic components remain paper-only (trace-class and $\mathfrak{S}_1$-convergence lemmas, adiabatic vanishing of the reflection term, Laptev–Weidl matrix inequality, Buslaev–Faddeev and Kreĭn trace formulas, Prüfer spectral-shift bound, FLLS $\gamma = 1$ bound and $M_\gamma$ bound, Weyl asymptotics, and second-order expansion) and enter Lean only as hypotheses of the abstract assembly theorems.
- **Scope table audit (Build 3):** `README.md` lists `92` unique backticked declarations matching the `92` public declarations (`14` definitions + `78` theorems, `0` private) in `FrankPositiveDensityLiebThirring.lean` (`0` missing, `0` extra, `0` duplicates).
- **Doc hygiene:** `0` hardcoded row numbers (`218`, `row`, `ARXM`) in `README.md` or `paper.tex`; `0` occurrences of the LaTeX `operatorname` macro in `README.md`; `0` `file:///` links in `README.md` or `paper.tex`. `README.md` line 8 matches `lean/lean-toolchain` (`leanprover/lean4:v4.33.1`), and the axiom-cleanliness claim in `README.md` and `paper.tex` is certified by Gate 2 below.

### Gate 2: Independent Tincan Build & Axiom Audit — **PASS**

All Lean verification was executed remotely on Tincan (`leanprover/lean4:v4.33.1`, `cpu` slot); local Windows `lean`/`lake` was never invoked. Build 3 (`1,247` lines, SHA-256 `E7D1D98358224DEECC24C57AFEEE5EA4AE6F94B7A8AB5ED629E6683FE3C8CB82`) resolved both prior Build 2 compiler errors (lines `674` and `709`, previously seen in job `72a204957182ad071c57d249` on `tars`): the docstring for `chiZero_closed` was relocated directly above `theorem chiZero_closed` (lines `680–682`), and the application of `chiZero_closed_alg` (lines `709–710`) supplies the two missing `ℝ` arguments `_ _` before `g2`.

1. **Module build (`python tools/tincan_run.py --node ariia lean Conjectures.FrankPositiveDensityLiebThirring`):**
   - **Tincan Job ID:** `20598a153cb47d9954843db8`
   - **Node:** `ariia` (`cpu` slot, `16` threads, `cache_hit=true`, `elapsed_s=15.12`)
   - **Exit code:** `0` (`ok=true`)
   - **Lean file SHA-256:** `E7D1D98358224DEECC24C57AFEEE5EA4AE6F94B7A8AB5ED629E6683FE3C8CB82`
   - **Result:** `Build completed successfully (8706 jobs).`
   - **Diagnostics:** `0` errors, `0` warnings, `0` info messages.

2. **Full `#print axioms` audit (`78/78` public theorems via `python tools/tincan_run.py --node tars axioms Conjectures.FrankPositiveDensityLiebThirring FrankPositiveDensityLiebThirring.<decl> ...`):**
   - **Tincan Job ID:** `cd3983681143a9d109c977a0`
   - **Node:** `tars` (`cpu` slot, `18` threads, `cache_hit=true`, `elapsed_s=18.72`)
   - **Exit code:** `0` (`ok=true`)
   - **Coverage:** `78 / 78` public theorems parsed and verified (`0` missing, `0` extra), `0` errors / `0` warnings.
   - **Axioms:** Every single one of the `78` public theorems depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` disallowed axioms, `0` `sorryAx`, `0` custom axioms).

### Gate 3: Zero Forbidden Tokens & Naming — **PASS**

- Re-executed on Build 3: `python tools/verify_result.py --lean Conjectures.FrankPositiveDensityLiebThirring --dir results/frank-positive-density-lieb-thirring --skip-lean`:
  - Exit code `0`, output: `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`.
- Independent scan of all `1,247` lines (code and comments) of `FrankPositiveDensityLiebThirring.lean` for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, and `Classical.choose`: **0 hits**.
- Public declaration naming check across all `92` declarations (`14` `def`, `78` `theorem`): **92/92** match `^[A-Za-z0-9_]+$` (ASCII, non-dotted).

### Gate 4: Verifier Gate — **PASS**

- Executed `python -O -W error results/frank-positive-density-lieb-thirring/verify.py` (and re-verified via `verify_result.py`):
  - Exit code `0`, `0` warnings, printed all 8 `[PASS]` sections and `ALL CHECKS PASSED`.
- AST inspection of `verify.py` (713 lines):
  - Imports: `cmath`, `math`, `time` (100% Python standard library).
  - `assert` statements: `0` (uses explicit `check(cond, msg)` raising `RuntimeError`, active under `-O`).

### Gate 5: Manuscript Gate — **PASS**

- Inspected `results/frank-positive-density-lieb-thirring/paper.tex` (337 lines, `18,548` bytes):
  - Author line: `\author{Salem Levinstein}` (exact match).
  - `\thanks`: `0` occurrences.
  - Cross-references: `9/9` `\label`s (`eq:LT`, `eq:linear`, `thm:A`, `thm:B`, `lem:adiabatic`, `lem:duhamel`, `thm:matrix`, `eq:liftpoint`, `eq:liftconst`) resolved and referenced (`18` refs, `0` unresolved); `4/4` `\bibitem` entries (`BF`, `Fr`, `FLLS`, `LW`) cited and resolved (`7` citations, `0` unresolved).
  - Faithful to `SOLUTION.md`, Lean statements, and `verify.py` with honest scope separation and no overclaims.
- Inspected `results/frank-positive-density-lieb-thirring/paper.pdf`:
  - Present (`108,109` bytes), valid `%PDF-1.5` header, `6` pages (verified visually and via decompressed PDF object streams: `/Pages /Count 6`, `6` `/Type /Page` objects).
  - Re-verified via `tectonic.exe` inside `verify_result.py` with exit code `0` and `0` TeX warnings.
