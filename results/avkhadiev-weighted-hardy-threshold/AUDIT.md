# Independent 5-Gate Gold-Standard Audit: `Conjectures.AvkhadievWeightedHardyThreshold`

- **Target:** `Conjectures.AvkhadievWeightedHardyThreshold` (`FORM-20196`; F. G. Avkhadiev, *Anal. Math. Phys.* **11** (2021), Article 134, Problem 10)
- **Lean File:** [`lean/Conjectures/AvkhadievWeightedHardyThreshold.lean`](../../lean/Conjectures/AvkhadievWeightedHardyThreshold.lean) (1,011 lines)
- **Lean SHA-256:** `275618B1866D477CEFFBE41F06204D8C6927936E2A5BC3D9972589245E50BD59`
- **Public Declarations:** **63** total (**16** `def`, **47** `theorem`, **0** `private`)
- **Overall Verdict:** **PASS (5/5 Gates Passed — 0 blocking defects)**

---

## Gate Summary

| Gate | Description | Verdict | Key Evidence |
|---|---|---|---|
| **Gate 1** | Faithfulness, Scope & Bibliography | **PASS** | 63/63 Scope match (0 missing/extra/dup); BFT 2004 citation verified (`Trans. Amer. Math. Soc. 356 (2004)`); honest paper-only separation; 0 doc-lint hits |
| **Gate 2** | Independent Tincan `tars` Build & Axiom Audit | **PASS** | Build job `955e31760093d55a765f16d9` (`rc=0`, 0 diag); Axiom job `0cd80cd5d027c89bb85b91b9` (`rc=0`, 47/47 theorems strictly `⊆ [propext, Classical.choice, Quot.sound]`) |
| **Gate 3** | Zero Forbidden Tokens & Naming | **PASS** | `verify_result.py` passed; 0/11 forbidden tokens (incl. comments); 63/63 ASCII non-dotted names |
| **Gate 4** | Verifier Gate (`verify.py`) | **PASS** | `python -O -W error verify.py` -> `ALL CHECKS PASSED`; AST confirms stdlib-only (`math`, `random`), 0 `assert` |
| **Gate 5** | Manuscript Gate (`paper.tex` / `paper.pdf`) | **PASS** | `\author{Salem Levinstein}`, 0 `\thanks`, 0 TeX warnings, 6 valid PDF pages (114,168 bytes), faithful to Lean & `verify.py` |

---

## Gate 1: Faithfulness, Scope & Bibliography — PASS

### 1.1 Mathematical Faithfulness to Avkhadiev (2021) Problem 10 & `SOLUTION.md`
Compared `lean/Conjectures/AvkhadievWeightedHardyThreshold.lean`, `results/avkhadiev-weighted-hardy-threshold/README.md`, and `results/avkhadiev-weighted-hardy-threshold/paper.tex` against `scratch/pr31_sources/219_avkhadiev/SOLUTION.md`:

- **Core definitions:**
  - `weightedHardyConst` (`hardyConst`, `TestFn`, `bdist`, `hardyNum`, `hardyDen`) faithfully formalizes $c_p(s,\Omega)$ over $C_0^1(\Omega)$ on `EuclideanSpace ℝ (Fin n)`.
  - `maxModulus` (`shell`, `IsSeparatingShell`, `shellModulus`) faithfully formalizes $M_0(\Omega) \in [0,\infty]$ via `ℝ≥0∞`, correctly encoding $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$ for unbounded domains via `¬ Bornology.IsBounded Ω` and assigning `0` when $\mathrm{Ann}(\Omega) = \emptyset$.
- **Theorem 1 ingredients:** `frontier_meets_of_preconnected`, `isConnected_shell`, `ray_mem_ball`, `far_frontier_point`, `exists_frontier_in_shell`, `boundary_companion` (Lemma 1(2)), `cantor_step` (Lemma 2 inductive step), `cantor_nested`, `cantor_separated`, `frostmanExponent` / `frostmanExponent_bounds` / `frostman_base` / `pow_rpow_comm` / `frostman_scale` / `frostman_bound`, `rieszConst` / `riesz_series`, `whitney_series`, `unitBallVolume`, `overlapConst`, `cStar`, `cStar_pos`, and `holder_upgrade` / `holder_upgrade_const`. All explicit constants match `SOLUTION.md` and `paper.tex` identically; geometric lemmas hold in any real inner product space `E` with `1 < Module.rank ℝ E`.
- **Theorem 2 ingredients:** `convexPotential`, `affine_le_convexPotential`, `convexOn_convexPotential`, `divergence_identity`, `p_convexity_tangent`, `p_convexity_two`, `ground_state_pointwise`, `ground_state_lower`, `excess_of_pointwise`, `strict_excess_of_pointwise`, `excess_of_holder_bound`, and `excess_lt_two` (with $M = 2^{p-1}((2^p+1)\alpha^p+1)$ matching `SOLUTION.md` and `paper.tex`).
- **Theorem 3 ingredients ($p=1$):** `p_one_case_split`, `cap_exclusion` ($|w - y| < |w| - 1/(20\lambda)$), `rigidity_integrands_nonneg` (signs of the three-term rigidity identity), and `quarter_ball_in_annulus` ($B_{1/4}(e_n) \subset \{3/4 < |x| < 5/4\}$).
- **Theorem 4 ingredients (converse):** `shell_distance_lower`, `shell_infDist_bounds` ($(1-\delta)|x - x_0| \le \rho(x) \le |x - x_0|$), `shell_middle_radii`, `radial_test_hasDerivAt`, `converse_bound_tendsto`, and `eq_of_lower_of_tendsto`.
- **Logical assembly:** `characterization_of_components` assembles `(maxModulus Ω < ⊤ ↔ 0 < weightedHardyConst Ω p n) ∧ (maxModulus Ω < ⊤ ↔ ((s - n) / p) ^ p < weightedHardyConst Ω p s)` cleanly from the four theorem hypotheses.

### 1.2 Honest Scope Separation & Prior-Art Attribution
Both [`README.md`](README.md) and [`paper.tex`](paper.tex) honestly separate the formalized geometric/algebraic/limit steps from the paper-only analytical components (Whitney decomposition, Frostman measure construction, ray integration and Tonelli/coarea steps, mollification and distributional Laplacian $\nu = \Delta\Phi$, the $p > 2$ and $1 < p < 2$ cases of vector $p$-convexity, $BV$-compactness and rigidity, and integral shell test-function estimates).

Prior work is accurately attributed to Avkhadiev (2006), Beardon–Pommerenke (1978), Ancona (1986), Lewis (1988), Järvi–Vuorinen (1996), Lehrbäck (2008), Koskela–Lehrbäck (2009), and Barbatis–Filippas–Tertikas (2004).

### 1.3 Specific Bibliography Verification (Barbatis–Filippas–Tertikas 2004)
Verified against primary bibliographic records:
- **G. Barbatis, S. Filippas, and A. Tertikas**, *A unified approach to improved $L^p$ Hardy inequalities with best constants*, **Trans. Amer. Math. Soc.** **356** (2004), no. 6, 2169–2196 (`arXiv:math/0302326`) — this is the exact paper developing the unified $L^p$ distance-to-boundary/surface Hardy framework, nonlinear ground-state substitution, and vector $p$-convexity remainder inequalities cited here.
- **G. Barbatis, S. Filippas, and A. Tertikas**, *Critical heat kernel estimates for Schrödinger operators via Hardy–Sobolev inequalities*, **J. Funct. Anal.** **208** (2004), no. 1, 1–30 (DOI `10.1016/j.jfa.2003.09.004`) — a distinct $p=2$ Schrödinger heat-kernel paper.

The audited draft `SOLUTION.md` had conflated the journal of the second paper with the arXiv ID of the first (`J. Funct. Anal. 208, 2004, arXiv:math/0302326`). Both `README.md` and `paper.tex` (`\bibitem{bft2004}`) **correctly** cite **Trans. Amer. Math. Soc. 356 (2004), 2169–2196**.

### 1.4 Scope Table Match & Repo Doc Lint
- **Scope table match (`README.md` vs `.lean`):** **63 / 63** exact match (**0 missing**, **0 extra**, **0 duplicates**).
- **Hardcoded row numbers in `README.md`:** **0 hits**.
- **Forbidden LaTeX `operatorname` macro in `README.md`:** **0 hits**.
- **Local `file:` URI links in `README.md` and `paper.tex`:** **0 hits**.

---

## Gate 2: Independent Tincan `tars` Build & Axiom Audit — PASS

All Lean verification ran remotely on Tincan node `tars` (`cpu` slot, 18 threads, toolchain `leanprover/lean4:v4.33.1`); no local `lean`/`lake` was executed.

### 2.1 `lake build` Verification
- **Command:** `python tools/tincan_run.py --node tars -- lake build Conjectures.AvkhadievWeightedHardyThreshold`
- **Tincan Job ID:** `955e31760093d55a765f16d9`
- **Exit Code:** `0` (`ok: true`, `elapsed_s: 4.39`, `cache_hit: true`, 8,706 jobs)
- **Diagnostics:** **0 errors, 0 warnings, 0 info**
- **Source SHA-256:** `275618B1866D477CEFFBE41F06204D8C6927936E2A5BC3D9972589245E50BD59`

### 2.2 Full `#print axioms` Audit (All 47 Public Theorems)
- **Command:** `python tools/tincan_run.py --node tars axioms Conjectures.AvkhadievWeightedHardyThreshold <all 47 theorems>` (re-elaborates the full `.lean` file from scratch via `lake env lean -j 18 Conjectures/_AxiomCheck.lean`)
- **Tincan Job ID:** `0cd80cd5d027c89bb85b91b9`
- **Exit Code:** `0` (`ok: true`, `elapsed_s: 18.49`)
- **Diagnostics:** **0 errors, 0 warnings, 0 info** (other than the 47 `#print axioms` lines)
- **Theorems Audited:** **47 / 47** (`hardyConst_nonneg`, `le_hardyConst`, `hardyConst_mul_le`, `weightedHardyConst_nonneg`, `ratio_le_exp_of_separating`, `modulus_gt_of_ratio`, `frontier_meets_of_preconnected`, `isConnected_shell`, `ray_mem_ball`, `far_frontier_point`, `exists_frontier_in_shell`, `boundary_companion`, `cantor_step`, `cantor_nested`, `cantor_separated`, `frostmanExponent_bounds`, `frostman_base`, `pow_rpow_comm`, `frostman_scale`, `frostman_bound`, `riesz_series`, `whitney_series`, `cStar_pos`, `holder_upgrade`, `holder_upgrade_const`, `affine_le_convexPotential`, `convexOn_convexPotential`, `divergence_identity`, `p_convexity_tangent`, `p_convexity_two`, `ground_state_pointwise`, `ground_state_lower`, `excess_of_pointwise`, `strict_excess_of_pointwise`, `excess_of_holder_bound`, `excess_lt_two`, `p_one_case_split`, `cap_exclusion`, `rigidity_integrands_nonneg`, `quarter_ball_in_annulus`, `shell_distance_lower`, `shell_infDist_bounds`, `shell_middle_radii`, `radial_test_hasDerivAt`, `converse_bound_tendsto`, `eq_of_lower_of_tendsto`, `characterization_of_components`)
- **Axiom Result:** Every single one of the **47 / 47** public theorems depends exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## Gate 3: Zero Forbidden Tokens & Naming — PASS

- **Local verifier:** `python tools/verify_result.py --lean Conjectures.AvkhadievWeightedHardyThreshold --dir results/avkhadiev-weighted-hardy-threshold --skip-lean` exited `0` and printed:
  `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **Independent full-file token scan (code + comments):** **0 hits** for all 11 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`).
- **Naming audit:** All 63 public declarations (16 `def`, 47 `theorem`) have ASCII, non-dotted identifiers.

---

## Gate 4: Verifier Gate — PASS

- **Command:** `python -O -W error results/avkhadiev-weighted-hardy-threshold/verify.py`
- **Exit Code:** `0`
- **Output:** All 8 numerical/symbolic check suites passed and printed `ALL CHECKS PASSED` (vector $p$-convexity for $p \ge 2$ and $1 < p < 2$; 5-level dyadic Cantor tree, Frostman, and Riesz bounds; exact $p=2$ ground-state identity for singular and absolutely continuous $\Delta\Phi$; converse shell sharpness; ray complement $\mathbb{R}^3 \setminus [0,\infty)e_1$ with $c_2(3) \approx 0.2543$; spherical cap exclusion; explicit constructive bounds; and random spot-checks of formalized Lean identities).
- **AST inspection:** Imports strictly stdlib (`math`, `random`); **0** `assert` statements.

---

## Gate 5: Manuscript Gate — PASS

- **LaTeX inspection (`paper.tex`, 380 lines, inspected via PowerShell/Python):**
  - Author: `\author{Salem Levinstein}` (exact match).
  - `\thanks`: **0** occurrences.
  - Cross-references & citations: **0** unresolved `\ref`/`\eqref`/`\cite`, **0** unused `\label`/`\bibitem`.
  - Faithfulness: Matches the mathematical statements in `SOLUTION.md`, the exact Lean formalization scope in `AvkhadievWeightedHardyThreshold.lean`, and the numerical checks in `verify.py` (including $c_2(3) \approx 0.254$ on $\mathbb{R}^3 \setminus [0,\infty)e_1$) with zero overclaims.
- **PDF inspection (`paper.pdf`):**
  - Exists, valid `%PDF-1.5` (`114,168` bytes, proper `%%EOF`), **6 pages** with clean extractable text across pages 1–6.
  - `verify_result.py` confirmed compilation with **0 TeX warnings**.
