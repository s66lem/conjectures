# Independent 5-Gate Gold-Standard Audit: `Conjectures.BracciOktenKobayashiHorosphere`

- **Target:** `Conjectures.BracciOktenKobayashiHorosphere` (`FORM-21841`; F. Bracci and A. Y. Ökten, *Some open questions and conjectures about visibility and iteration in bounded convex domains in $\mathbb{C}^N$*, Complex Anal. Synerg. **11**, 23 (2025), `arXiv:2507.19967`, Conjecture 3.5 & Conjecture 3.11)
- **Lean File:** [`lean/Conjectures/BracciOktenKobayashiHorosphere.lean`](../../lean/Conjectures/BracciOktenKobayashiHorosphere.lean) (1,945 lines, 92,755 bytes)
- **Lean SHA-256:** `b86b29dd86a05c04055d72cac22233205d0806e10d8304fa0e10ed254f688b11`
- **Public Declarations:** **178** total (**37** `def`, **141** `theorem`, **0** `lemma`, **0** `private`)
- **Overall Verdict:** **PASS (5/5 Gates Passed — 0 blocking defects)**

---

## Gate Summary

| Gate | Description | Verdict | Key Evidence |
|---|---|---|---|
| **Gate 1** | Faithfulness & Scope | **PASS** | 178/178 Scope match (0 missing/extra/dup); faithful formalization of Theorems A, B (incl. `omegaB_no_boundary_discs`), and Conjecture 3.11; honest paper-only separation; 0 doc-lint hits |
| **Gate 2** | Independent Tincan `johnnys` Build & Axiom Audit | **PASS** | Build job `abaa95501a6a25601186dbca` (`rc=0`, 0 diag); Axiom job `841982b0d52bf7cdd1752e5a` (`rc=0`, 0 diag, 141/141 theorems strictly `⊆ [propext, Classical.choice, Quot.sound]`) |
| **Gate 3** | Zero Forbidden Tokens & Naming | **PASS** | `verify_result.py --skip-lean` passed; 0/11 forbidden tokens (incl. comments); 178/178 ASCII non-dotted names |
| **Gate 4** | Verifier Gate (`verify.py`) | **PASS** | `python -O -W error verify.py` -> `ALL CHECKS PASSED`; AST confirms stdlib-only (`cmath`, `math`), 0 `assert` |
| **Gate 5** | Manuscript Gate (`paper.tex` / `paper.pdf`) | **PASS** | `\author{Salem Levinstein}`, 0 `\thanks`, 0 TeX warnings, 5 valid PDF pages (98,012 bytes), faithful to Lean & `verify.py` |

---

## Gate 1: Faithfulness & Scope — PASS

### 1.1 Mathematical Faithfulness to Bracci–Ökten (2025) & `SOLUTION.md`
Compared `lean/Conjectures/BracciOktenKobayashiHorosphere.lean`, `results/bracci-okten-kobayashi-horosphere/README.md`, and `results/bracci-okten-kobayashi-horosphere/paper.tex` against `scratch/pr31_sources/216_bracci_okten/SOLUTION.md`:

- **Conjecture 3.5 alternatives:** `Conj35Alternatives` encodes the verbatim disjunction of Conjecture 3.5 (either the open segment `(p, q)` lies in `Ω`, or the closed segment `[p, q]` lies in `frontier Ω` and the complex affine line `q + ℂ(p - q)` misses `Ω`), and `not_conj35Alternatives` proves both alternatives fail whenever `Ω` is open, `[p, q] ⊆ frontier Ω`, and `q + c • (p - q) ∈ Ω`.
- **Theorem A (`OmegaA = halfDisc ×ˢ unitDisc`):**
  - Openness, convexity, and boundedness (`halfDisc_isOpen`, `halfDisc_convex`, `omegaA_isOpen`, `omegaA_convex`, `omegaA_isBounded`).
  - Boundary segments `[p, q]` and `[p, q₀]` in `frontier OmegaA` (`omegaA_segment_frontier`, `omegaA_segment0_frontier`), explicit interior witnesses `(1/2 + i/2, i/2)` and `(1/2 + i/2, 0)` on the complex lines (`omegaA_witness`, `omegaA_witness0`), and failure of both alternatives (`not_conj35_omegaA`, `not_conj35_omegaA0`).
  - Explicit Riemann map `PhiA = cayley ∘ mobU ∘ (·^2) ∘ mobW` matching Lemma 3.1 verbatim, proved holomorphic and mapping `halfDisc → unitDisc` (`PhiA_mapsTo`, `PhiA_differentiableOn`).
  - Blaschke products `blaschke r ζ = (ζ^2 - r^2)/(1 - r^2 ζ^2)` (`blaschke_mem`, `blaschke_at_r`, `blaschke_at_neg_r`, `blaschke_add_one_le`, `blaschke_norm_gt`) and compact-escape of the holomorphic graphs `z ↦ (z, B_{1-1/k}(Φ z))` (`exists_radius_of_isCompact`, `omegaA_graph_mapsTo`, `omegaA_graph_differentiableOn`, `omegaA_graph_escapes`).
- **Theorem B (`OmegaB` — super-flat convex domain without boundary analytic discs):**
  - Super-flat profile `fflat u = exp(-exp(u⁻¹))` (`u > 0`), proved continuous, strictly increasing on `[0, ∞)`, convex on `[0, 1/2]` via monotonicity of `fflatDeriv`, super-flat (`fflat_le_exp`), and satisfying `2 exp(-exp(2k)) < exp(-exp k)` for `k ≥ 1` (`superflat_gap`).
  - Confocal-ellipse functionals `sfoc`, `s1`, `s2` and defining functions `gB0`, `gB1`, `gB2` defining `OmegaB`, proved open, bounded, nonempty (`(1/2, 1/2) ∈ OmegaB`), and convex (`omegaB_isOpen`, `omegaB_isBounded`, `omegaB_nonempty`, `omegaB_convex`).
  - Boundary segment `[p, q] ⊆ frontier OmegaB`, explicit interior witness `(1/100 + i/2, i/100) ∈ OmegaB`, and failure of both alternatives (`omegaB_segment_frontier`, `omegaB_witness`, `not_conj35_omegaB`).
  - **Absence of nonconstant holomorphic boundary discs (`omegaB_no_boundary_discs`):** Every holomorphic map `h : 𝔻 → frontier OmegaB` is proved constant (`∀ ζ ∈ ball 0 1, h ζ = h 0`). The proof uses `RCLike.geometric_hahn_banach_open_point` and the open mapping theorem (`AnalyticOnNhd.is_constant_or_isOpen`) to reduce any nonconstant boundary disc of an open convex set in `ℂ²` to an affine boundary disc (`exists_affine_boundary_disc`), then eliminates affine discs via midpoint convexity and strict midpoint convexity of `sfoc` orthogonal to the focal vector (`no_affine_flat_piece`, `omegaB_no_affine_boundary_disc`).
  - Rectangle product inclusion `R_k^{(1)} × R_k^{(2)} ⊆ OmegaB` for `k ≥ 200` (`s1_le_quad`, `s2_le_quad`, `inv_sqrt_facts`, `omegaB_rect_subset`) and Steps 5–6 disc-chain ratios and asymptotic distance gap (`discChain_ratio_first`, `discChain_ratio_second`, `half_log_inv_eps`, `half_log_div_eps`, `omegaB_gap`, `omegaB_geodesic_gap`).
- **Conjecture 3.11 (Theorem C):**
  - Schwarz-lemma lower bound `kobayashiRoyden_lower` (`κ_Ω(z; v) ≥ ‖v‖/D`) and uniform `D`-Lipschitz bound `unit_speed_lipschitz` for curves of Kobayashi–Royden speed `≤ 1`. (Non-blocking note: `unit_speed_lipschitz` assumes `HasDerivWithinAt` on `[a, b]`, matching the mean-value-inequality proof in Proposition 6 of `paper.tex`.)
  - Non-landing bidisc geodesic ray `(\tanh s, \frac{1}{2}\sin s)` (`bidisc_ray_speed_first`, `bidisc_ray_speed_second`, `bidisc_ray_not_tendsto`).
  - Equivalence between `d_tanh`-uniform equicontinuity and `(UC∞)` for uniformly Lipschitz families on subsets of `[0, ∞)` (`uCinfty_of_tanhEquicontinuous`, `tanhEquicontinuous_of_uCinfty`).
  - Smooth test domain `OmegaSm`: openness, boundedness, convexity, slice inclusions `{-ε_k} × ((-3/4, 3/4) + i(-η_k, η_k)) ⊆ OmegaSm` for `k ≥ 3`, `artanh` excess identity/bound, and limit jump `≥ 1/2` (`omegaSm_isOpen`, `omegaSm_isBounded`, `omegaSm_convex`, `omegaSm_slice`, `artanhR_excess`, `artanhR_half_le`, `jump_ge_half`).

### 1.2 Honest Scope Separation
Both [`README.md`](README.md) (Scope section) and [`paper.tex`](paper.tex) (Section 5, *Formalization*) clearly and honestly separate the formalized geometric/analytic statements from the paper-only components: the Kobayashi distance and Kobayashi–Royden metric on convex domains, the product formula, Lempert's theorem and uniqueness of disc geodesics, geodesic verification in Theorem A(2)–(3), surjectivity and boundary extension of `Φ`, half-plane lower bound / contractivity / disc chains in Theorem B(4), `C^∞`-smoothness of `φ₁, φ₂` and `∂Ω_sm`, visibility `⇒ (UC∞)`, non-visibility and absence of boundary discs in `∂Ω_sm`, and the Montel–Fatou limit argument of Proposition C.3.

### 1.3 Scope Table Match & Repo Doc Lint
- **Scope table match (`README.md` vs `.lean`):** **178 / 178** exact match (**0 missing**, **0 extra**, **0 duplicates**).
- **Hardcoded row numbers in `README.md`:** **0 hits**.
- **Forbidden LaTeX `operatorname` macro in `README.md`:** **0 hits**.
- **Local `file:` URI links in `README.md` and `paper.tex`:** **0 hits**.

---

## Gate 2: Independent Tincan `johnnys` Build & Axiom Audit — PASS

All Lean verification ran remotely on Tincan node `johnnys` (`johnny5`, `cpu` slot, 18 threads, toolchain `leanprover/lean4:v4.33.1`); no local `lean`/`lake` was executed.

### 2.1 `lake build` Verification
- **Command:** `python tools/tincan_run.py --node johnnys -- lake build Conjectures.BracciOktenKobayashiHorosphere`
- **Tincan Job ID:** `abaa95501a6a25601186dbca`
- **Exit Code:** `0` (`ok: true`, `elapsed_s: 6.77`, `cache_hit: true`, 8,706 jobs)
- **Diagnostics:** **0 errors, 0 warnings, 0 info**
- **Source SHA-256:** `b86b29dd86a05c04055d72cac22233205d0806e10d8304fa0e10ed254f688b11`

### 2.2 Full `#print axioms` Audit (All 141 Public Theorems)
- **Command:** `python tools/tincan_run.py --node johnnys --wait 1200 axioms Conjectures.BracciOktenKobayashiHorosphere <all 141 public theorems>` (freshly elaborates the entire `.lean` source via `lake env lean -j 18 Conjectures/_AxiomCheck.lean` and prints axioms for every public theorem)
- **Tincan Job ID:** `841982b0d52bf7cdd1752e5a`
- **Exit Code:** `0` (`ok: true`, `elapsed_s: 662.58`, `cache_hit: true`, 18 threads)
- **Diagnostics:** **0 errors, 0 warnings, 0 info** (other than the 141 `#print axioms` lines)
- **Theorems Audited:** **141 / 141** (0 missing, 0 extra)
- **Axiom Result:** Every single one of the **141 / 141** public theorems depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.

---

## Gate 3: Zero Forbidden Tokens & Naming — PASS

- **Local gate runner:** `python tools/verify_result.py --lean Conjectures.BracciOktenKobayashiHorosphere --dir results/bracci-okten-kobayashi-horosphere --skip-lean` exited `0` and printed:
  `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **Independent full-file token scan (code + comments):** **0 hits** across all 11 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`).
- **Naming audit:** All **178 / 178** public declarations (37 `def`, 141 `theorem`) use strictly ASCII, non-dotted identifiers.

---

## Gate 4: Verifier Gate — PASS

- **Command:** `python -O -W error results/bracci-okten-kobayashi-horosphere/verify.py`
- **Exit Code:** `0`
- **Output:** `ALL CHECKS PASSED`
- **AST inspection:** Imports strictly from the Python standard library (`cmath`, `math`); **0** `assert` statements.
- **Coverage:** Independently verifies the half-disc Riemann map `Φ` and its inverse `ψ`, exact unit-speed geodesic distances and escape in Theorem A(i), Blaschke product bounds in Theorem A(ii), monotonicity/convexity/subharmonicity/bounds of `f`, `s₁`, `s₂`, `φ₁`, `φ₂`, boundary segment and interior witness, rectangle inclusions, disc-chain ratios, and distance gap in Theorem B, plus the bidisc ray, `f_tilde`, `arctanh` excess identity, limit jump, `s₀` quadratic bound, and Lean-mirrored inequalities in Theorem C.

---

## Gate 5: Manuscript Gate — PASS

- **LaTeX inspection (`paper.tex`, 329 lines, 17,457 bytes, inspected via PowerShell/Python):**
  - Author: `\author{Salem Levinstein}` (exact match).
  - `\thanks`: **0** occurrences.
  - Cross-references & citations: 7 labels / 7 refs (`lem:alt`, `lem:f`, `prop:lip`, `prop:sm`, `prop:uc`, `thm:A`, `thm:B`) and 4 bibitems / 4 cites (`BO25`, `BO25b`, `JP13`, `Okt24`) — **0 unresolved**, **0 unused**.
  - Faithfulness: Accurately reflects the Lean formalization, `verify.py` checks, and `SOLUTION.md` mathematics with honest paper-only separation and zero overclaims. (Non-blocking stylistic note: in the proof of Theorem 5(4), the open rectangles are written `(\frac{\varepsilon_k}2,\eta_k)\times i(-\frac12-\eta_k,\frac12+\eta_k)` rather than `+ i(...)` as in Proposition 8; unambiguous in context.)
- **PDF inspection (`paper.pdf`):**
  - Exists, valid `%PDF-1.5` ending in `%%EOF` (`98,012` bytes), **5 pages** with clean extractable text on every page (pages 1–5).
  - `verify_result.py` compiled `paper.tex` via `tectonic.exe` with **0 TeX warnings**.
