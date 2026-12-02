# Independent Cross-Provider 5-Gate Gold-Standard Audit — `BuragoIvanovMetricGraphApproximation` (`FORM-20816`)

- **Auditor:** Independent cross-provider review sub-agent (Gemini 4 Neon)
- **Date:** 2026-12-01
- **Catalog ID:** `FORM-20816` (Burago–Chen–Lu–Qiu, *Groups Geom. Dyn.* **20** (2026), no. 4, §3; Burago–Ivanov, *Proc. AMS* **143** (2015))
- **Result directory:** `results/burago-ivanov-metric-graph-approximation/`
- **Lean module:** `lean/Conjectures/BuragoIvanovMetricGraphApproximation.lean` (namespace `BuragoIvanovMetricGraphApproximation`, 1,015 lines)
- **Lean SHA-256:** `4bcfd550bb7c583b94a07c3c761e7849febccc3714a5c0b24a3f9ed948224226`
- **Public declarations:** 106 total (32 `def`, 74 `theorem`, 0 `private`)
- **Overall Verdict:** **PASS (5/5 gates passed; zero blocking defects)**

---

## Gate-by-Gate Verdicts

### Gate 1 — Faithfulness & Scope: **PASS**
- **Mathematical faithfulness to `FORM-20816` (`scratch/pr32_sources/220_burago_graph/SOLUTION.md`):**
  - **Constants & checkerboard strip graphs (Lemma 1):** `xi0 = 3/10`, `D1 = 13/10`, `Dc = 31/20`, `rhombusNorm`, `rhombusNorm_horizontal`, `rhombusNorm_flatten`, `strip_edge_lengths` ($D \pm \beta \in [1/4, 57/20]$), concave conjugate `stripDual` ($D - |\xi - \beta|$) lower bound (`stripDual_le_stripCost`), attainment (`stripDual_attained`), outer region (`stripDual_outer`), and weak Legendre duality (`legendre_lower_bound`).
  - **Clairaut comparison (Lemma 2):** `clairaut_dual_le_norm` ($\eta v_x + \sqrt{1 - \eta^2/a^2}|v_y| \le \sqrt{v_y^2 + a^2 v_x^2}$) and exact equality along a Clairaut geodesic (`clairaut_geodesic_identity`).
  - **Chart gluing (Lemma 3) & assembly:** `chart_gluing_lower_bound` formalized in an arbitrary `[PseudoMetricSpace X]` with switching-edge cost $2C + 2\rho + 2$; two-sided additive error (`IsUniformApprox`, `isUniformApprox_of_bounds`, `routing_upper_bound`).
  - **Unified quadratic dual profile (Lemma 4):** `g0`, `s0`, `cA`, `bernstein`, endpoint and derivative identities (`bernstein_endpoints`, `bernstein_hasDerivAt`), exact integral (`bernstein_integral`, `profile_value_at_xi0`), rational quadratic certificates on $a \in [0.80, 1.01]$ (`slope_core`, `profile_slope_bounds`, `bernstein_slope_bounds`, `bernstein_deriv_bounds` giving $0.019 \le c - s_0 \le 0.5$, $0.19 \le 1 - c \le 0.48$, $0.038 \le P_a' \le 1$), curvature comparison (`clairaut_curvature_lt_one`), and `dScale_gt_sqrt` ($D > \sqrt{1 + a^2}$).
  - **Golden-ratio discrepancy ingredients (Theorem 1):** `goldenAlpha_sq` ($\alpha^2 + \alpha = 1$), `golden_form_ne_zero` (via irrationality of $\sqrt{5}$), `golden_liouville` and `golden_liouville_distZ` ($\|k\alpha\| \ge 1/(3k)$), `resonance_spacing` ($1 \le 6\Delta(k_1 - k_2)$), Cassini sharpness (`fib_golden_form`), geometric sum bound (`geom_sum_norm_le`), Abel summation in a general normed space (`abel_summation_bound`), affine kink decomposition (`kink_affine_decomposition`), and $2 \times 2$ Wronskian inversion (`wronskian_inversion`).
  - **Exact Wronskians (Lemma 6):** Full explicit 3rd-order `HasDerivAt` calculus for the paraboloid model (`jetFun_hasDerivAt`, `jet_D_step`, `gJet_steps`, `sJet_steps`, `tau_step`, `parabG_hasDerivAt`, `parabS_hasDerivAt`, `paraboloid_model_profiles`), exact closed-form Wronskian (`jet_wronskian_polynomial`, `paraboloid_wronskian`), and strict negativity (`paraboloid_wronskian_neg`); sphere Wronskian polynomial lower bound $P_{\mathrm{sph}}(x,q) \ge 6x - 24q \ge 48/25$ and positivity of the closed form (`Psph`, `Psph_lower`, `Psph_pos_box`, `sphere_wronskian_pos`).
  - **Spheres & paraboloid geometry (§8–§9):** `sphere_scale_bounds`, `sphere_warp_range`, inner-product space latitude/Clairaut identities (`sphere_latitude_identity`, `sphere_chart_clairaut`, `sphere_clairaut_numeric`), paraboloid arclength (`yOfR`, `yOfR_hasDerivAt`, `yOfR_gt_sq`), meridional tree slope/edge/climb excess $< 0.01$ (`tree_branch_slope`, `tree_branch_edge`, `geom_quarter_sum`, `tree_climb_excess`), ellipse containment (`ellipse_minor_bound`, `ellipse_excursion`), and all §9 numerical thresholds (`dip_fraction`, `clairaut_threshold_numeric`, `annulus_clairaut_numeric`, `annulus_overlap_numeric`, `case4_threshold`, `band_margin`, `flat_band_numeric`).
- **Honest scope separation:** `README.md`, `paper.tex`, and the Lean module docstring consistently state that the van der Corput/Kusmin–Landau estimates and Fourier analysis of Theorem 1, the integral representation of Lemma 4(4), strong duality in Lemmas 1–2, the derivative computation behind the sphere Wronskian (verified in exact `Fraction` arithmetic in `verify.py`), Riemannian geodesic facts, the Burago–Ivanov planar graph, and the graph-level assembly of Theorems A and B are proved in `paper.tex` only.
- **100% Scope table alignment:** Parsed all 106 public declarations in `BuragoIvanovMetricGraphApproximation.lean` against the `## Scope` table in `results/burago-ivanov-metric-graph-approximation/README.md`: **106 matched, 0 missing, 0 extra, 0 duplicates**.
- **Markdown hygiene:** `README.md` has 0 hardcoded row numbers, 0 forbidden operator-name LaTeX macros, and 0 local file-URI links.

### Gate 2 — Independent Tincan `tars` Build & Axiom Audit: **PASS**
- **Build command:** `python tools/tincan_run.py --node tars --wait 300 lean Conjectures.BuragoIvanovMetricGraphApproximation`
  - **Tincan job ID:** `799119f9b6c09d3c99221cd0`
  - **Node / Slot / Toolchain:** `tars` / `cpu` (18 threads) / `leanprover/lean4:v4.33.1`
  - **Exit code:** `0` (`ok=True`, `elapsed_s=4.42`, `Build completed successfully (8706 jobs).`)
  - **Diagnostics:** 0 errors, 0 warnings, 0 info lines.
  - **Verified file SHA-256:** `4bcfd550bb7c583b94a07c3c761e7849febccc3714a5c0b24a3f9ed948224226`
- **Axiom audit command:** `python tools/tincan_run.py --node tars --wait 600 axioms Conjectures.BuragoIvanovMetricGraphApproximation <all 74 public theorems>`
  - **Tincan job ID:** `76b6cba15f0616916867ca24`
  - **Node / Slot / Toolchain:** `tars` / `cpu` (18 threads) / `leanprover/lean4:v4.33.1`
  - **Exit code:** `0` (`ok=True`, `elapsed_s=22.11`)
  - **Public theorems audited:** **74 / 74**
  - **Axioms observed:** Every single one of the 74 public theorems depends exclusively on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms; 0 warning/error lines.

### Gate 3 — Zero Forbidden Tokens & Naming: **PASS**
- **Automated local gate check:** `python tools/verify_result.py --lean Conjectures.BuragoIvanovMetricGraphApproximation --dir results/burago-ivanov-metric-graph-approximation --skip-lean` exited `0` with:
  - `[PASS] Forbidden tokens: 0 hits in BuragoIvanovMetricGraphApproximation.lean`
  - `[PASS] Markdown & LaTeX style lint clean in burago-ivanov-metric-graph-approximation`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (106,808 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **Independent full-file scan (including comments and docstrings):** 0 hits across all 1,015 lines for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, and `Classical.choose`.
- **Naming check:** All 74 public theorems (and all 106 public declarations) have ASCII, non-dotted identifiers.

### Gate 4 — Verifier Gate: **PASS**
- **Command:** `python -O -W error results/burago-ivanov-metric-graph-approximation/verify.py`
- **Exit code:** `0`; final line `ALL CHECKS PASSED`.
- **AST audit:** Stdlib-only imports (`fractions`, `heapq`, `math`), **0 `assert` statements** (uses explicit `check(...)` raising `RuntimeError`).
- **Key checks verified:** Unified profile bounds (`c-s0>=0.0198`, `1-c>=0.1934`, `max(-H'')=0.9973 < min(-g'')=1.1260`, `D-sqrt(1+a^2)>=0.1287`) and integral identity; exact `Fraction` + 4th-order jet Wronskian checks (`W_sphere >= 3.1968e-03 > 0`, `W_parab <= -7.0954e-04 < 0`); discrepancy across $R \le 8000$ (max `1.7612`) and $Y_m \le 6400$ (max `1.7541`); Dijkstra on 9,287-vertex sphere band and 15,678-vertex paraboloid annulus; 6,168-axis $0.05$-net; tree climb excess (`0.034233` over $4^4..4^{16}$); Lean certificate mirrors (Cassini, Liouville $1/(3k)$, `slope_core` quadratics, jet numerators).

### Gate 5 — Manuscript Gate: **PASS**
- **`paper.tex` inspection (via PowerShell/Python, 336 lines):**
  - Author line: `\author{Salem Levinstein}`, **0** `\thanks` commands, **0** local file-URI links.
  - Content faithfully mirrors the mathematical proof, Lean 4 scope (Section 8 explicitly separates what is Lean-formalized vs. paper-only with no overclaims), and `verify.py` outputs.
- **`paper.pdf` verification:** Exists (106,808 bytes), compiles with **0 TeX warnings** (verified by `verify_result.py`), contains **6 valid pages** (`pypdf`), and has **0 unresolved references** (`??` or `[?]`).

---

## Summary Table

| Gate | Description | Result |
|---|---|---|
| Gate 1 | Faithfulness to `FORM-20816`, Scope table (106/106), honest scope & MD hygiene | **PASS** |
| Gate 2 | Independent Tincan `tars` build (`799119f9b6c09d3c99221cd0`) & 74/74 `#print axioms` (`76b6cba15f0616916867ca24`) | **PASS** |
| Gate 3 | `verify_result.py` local gates, 0 forbidden tokens (incl. comments), ASCII non-dotted names | **PASS** |
| Gate 4 | `python -O -W error verify.py` (stdlib-only, 0 `assert`, `ALL CHECKS PASSED`) | **PASS** |
| Gate 5 | `paper.tex` (`\author{Salem Levinstein}`, 0 `\thanks`, no overclaims) & `paper.pdf` (6 pages, 0 warnings) | **PASS** |
