# Cross-Provider Audit: `ARXM-30171` (`Conjectures.ChenTwoTypeEvenSphereTori`)

- **Target:** Bang-Yen Chen, *Some open problems and conjectures on submanifolds of finite type: revisited*, arXiv:1307.6582v1 (2013), Section 3.3, Problem 7 (originally posed in Soochow J. Math. 17 (1991), 169–188; restated as Problem 6 in arXiv:1401.3793v1 / Tamkang J. Math. 45 (2014), 87–108): do there exist (mass-symmetric) 2-type surfaces lying fully in an even-dimensional hypersphere of a Euclidean space?
- **Files audited:**
  - `lean/Conjectures/ChenTwoTypeEvenSphereTori.lean` (2,301 lines, 155,661 bytes, SHA-256 `7A9293F8A06BB526EBCD8257BA82260DAE60B5AAC20F93E764619CCAD519F888`)
  - `results/chen-two-type-even-sphere-tori/README.md` (72 lines, 11,503 bytes, SHA-256 `DE0ADDA5401B2931F143EB0C69E8135E4F42E7545D197DD73720B4B048DFD757`)
  - `results/chen-two-type-even-sphere-tori/verify.py` (726 lines, 28,776 bytes, SHA-256 `33862F70F5B635A6168FF8835F2B537CBE8989A3483486A07D4DDEE16EC933D4`)
  - `results/chen-two-type-even-sphere-tori/paper.tex` (264 lines, 15,431 bytes, SHA-256 `1592F513AFABEFA522DBB92728C3A7DF37EC7842B0CDB62476146091859C6D37`)
  - `results/chen-two-type-even-sphere-tori/paper.pdf` (95,363 bytes, 5 pages)
  - Reference source compared: `scratch/pr28_sources/210_chen/SOLUTION.md`
- **Overall verdict:** **PASS** (all 5 gates passed independently; 0 blocking defects).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement & construction faithfulness:** Compared `ChenTwoTypeEvenSphereTori.lean`, `README.md`, `paper.tex`, and `verify.py` against `scratch/pr28_sources/210_chen/SOLUTION.md`. All conventions, constants ($k^2 = \frac{q^2-1}{q(q+2)}$, $A = q(q+2)$, $c_0 = \frac{q+2}{3(q+1)}$, $A_p = \frac{\sqrt{3}}{2}$, $B_0, B_1, B_2$), positive-spectrum Laplace–Beltrami operator $\Delta_g = -y^{-1}(\partial_t^2 + A^{-1}\partial_\theta^2)$, and differential-geometric identities match verbatim with genuine Mathlib `deriv` (no stubbed or weakened definitions):
  - **Jacobi system & Lamé identities:** `JacobiSystem` (with first-integral derivation `jacobiSystem_of_initial`), derivative lemmas for all 7 radial profiles, and all 7 Lamé identities (`lame_sn`, `lame_cn`, `lame_dn`, `lame_sn_sq`, `lame_cn_dn`, `lame_sn_dn`, `lame_sn_cn`).
  - **Sphere, orthogonality, metric, and 2-type eigenmaps in $S^8(1) \subset \mathbb{E}^9$:** $x = x_p + x_q$ (`chenTorus_eq_add`), $x_p \perp x_q$ (`chenTorusP_dot_Q`), $|x|^2 = 1$ (`chenTorus_norm_sq`), $|x_p|^2 = 3/4$ (`chenTorusP_norm_sq`), $|x_q|^2 = 1/4$ (`chenTorusQ_norm_sq`); metric $E = y_q$, $F = 0$, $G = q(q+2)y_q$, $y_q > 0$ (`chen_metric_E`, `chen_metric_F`, `chen_metric_G`, `chen_metric_pos`, `yq_bounds`); Laplacian $\Delta x_p = \frac{4}{3} x_p$, $\Delta x_q = 4 x_q$, $\Delta x = \frac{4}{3} x_p + 4 x_q$ (`chen_laplacian_P`, `chen_laplacian_Q`, `chen_laplacian`).
  - **Mean curvature, nowhere-pseudoumbilicality, $\nabla^\perp H' \neq 0$, $\dim N_1 = 3$, and normal curvature witness:** $|H|^2 = 4/3$ (`chen_meanCurv_norm_sq`), $H' = H + x = \frac{1}{3} x_p - x_q$ with $|H'|^2 = 1/3$ and $H' \perp x, x_t, x_\theta$ (`chen_Hprime_eq`, `chen_Hprime_norm_sq`, `chen_Hprime_normal`); exact shape bilinear form and nonvanishing traceless part $\mathrm{diag}(-\frac{1}{(q+2)y_q}, \frac{1}{(q+2)y_q})$ (`chen_shape`, `chen_nowhere_pseudoumbilical`); exact normal projection $N = \nabla^\perp_{\partial_t} H'$ orthogonal to $x_t, x_\theta, x$ with $|N|^2 > 0$ everywhere (`chenNablaH`, `chen_nablaH_normal`, `chen_nablaH_norm_sq_pos`); at $\mathrm{sn} = 0$, normality of $x_{tt} + Ex$, $x_{t\theta}$, $x_{\theta\theta} + Gx$ with Gram determinant $\frac{27q(q-1)^2(q+1)^4}{16(q+2)} > 0$ (`chen_firstNormal_orth`, `chen_dimN1_three`) and nonzero $(t,\theta)$ commutator entry of $[A_{H'}, A_\eta]$ (`chen_normal_curvature_witness`).
  - **Gauss curvature & pairwise non-isometry:** Liouville curvature via `Real.log` and `deriv` (`conformalK`, `chen_gaussK`), closed form $K_q = \frac{2}{3} - \frac{4q^2}{3(q+1)(q-(q-1)\mathrm{sn}^2)^3}$, extremes $K_{\max} > 0 > K_{\min}$, strict monotonicity in $\mathrm{sn}^2 \in [0, 1]$, strict decrease and injectivity of $q \mapsto K_{\min}(q)$ on $(1, \infty)$ (`gaussK_zero`, `gaussK_one`, `Kmax_pos`, `Kmin_neg`, `gaussK_strictAntiOn`, `gaussK_mem_Icc`, `Kmin_strictAntiOn`, `Kmin_injOn`).
  - **Fullness in $\mathbb{E}^9$:** Linear independence of $1, \cos m\theta, \sin m\theta, \cos n\theta, \sin n\theta$ (`trig_indep`) and fullness of $x$ in $\mathbb{E}^9$ given points with $\mathrm{sn}\,t_0 = 0$ and $\mathrm{sn}\,t_1 = 1$ (`chen_full`).
  - **Deformations in $\mathbb{E}^{13}$ ($S^{10}(1)$ and $S^{12}(1)$):** Parameter positivity, opposite-sign Neumann energies, $\lambda_p \in (2/3, 2)$, $\lambda_q = 3\lambda_p$, $c_p^2 + c_q^2 = 1$, $\lambda_p c_p^2 + \lambda_q c_q^2 = 2$, $c_p^2 E_p + c_q^2 E_q = 0$, origin specialization, extra-amplitude positivity, conformal factor $y_{q,u,w} = 3\,\mathrm{ep}/\lambda_q$, sphere condition, metric, and 2-type Laplacian (`deform_params_pos`, `deform_rho_pos`, `deform_eigen`, `deform_origin`, `deform_amp_sq`, `deform_extra_amp`, `deform_yD_pos`, `deform_lam_mul_yD`, `yD_eq`, `deform_pT`, `deform_pTh`, `deform_norm_sq`, `deform_metric_E`, `deform_metric_F`, `deform_metric_G`, `deform_laplacian`).
- **Honest scope separation:** `README.md`, `paper.tex` (Section "Verification" and Remark on `[HV96A]`), and the module docstring of `ChenTwoTypeEvenSphereTori.lean` consistently and transparently separate Lean-proved results from items proved in `paper.tex` / checked in `verify.py` only: existence and periodicity of $\mathrm{sn}, \mathrm{cn}, \mathrm{dn}$ (and attainment of $\mathrm{sn} = 0, 1$), global embeddedness and the odd-$q$ quotient torus, integral mass-symmetry via Green's theorem, the Ricci equation turning $[A_{H'}, A_\eta] \neq 0$ into $R^\perp \neq 0$, deformation fullness, the cited non-existence results of Barros–Chen (1987, $S^4$) and Hasanis–Vlachos (Kodai Math. J. 19 (1996), Thm. 4.1, $S^6$), and the conflict note regarding `Zbl 0862.53042` (Hasanis–Vlachos, Arch. Math. 67 (1996)).
- **100% Scope table match:** Programmatic comparison of every public declaration in `ChenTwoTypeEvenSphereTori.lean` (**178** public declarations: **58** `def`, **1** `structure`, **119** `theorem`; plus **37** `private` theorems) against the Scope table in `README.md` shows **178 / 178** exact match (**0** missing, **0** extra, **0** duplicates).
- **Doc hygiene:** Verified **0** hardcoded row numbers, **0** disallowed operator macros, and **0** `file:///` links in `results/chen-two-type-even-sphere-tori/README.md`.

---

## Gate 2 — Independent Tincan `ultron` Build & Axiom Audit: PASS

- **Lean file integrity:** `lean/Conjectures/ChenTwoTypeEvenSphereTori.lean` (2,301 lines, 155,661 bytes, SHA-256 `7A9293F8A06BB526EBCD8257BA82260DAE60B5AAC20F93E764619CCAD519F888`, last modified `2026-12-01 18:38:01`).
- **Independent build on `ultron`:**
  - Command: `python tools/tincan_run.py --node ultron -- lake build Conjectures.ChenTwoTypeEvenSphereTori`
  - Tincan CPU Job ID: `496e9953f08259f4168f1a62` (`node=ultron`, `slot=cpu`, `threads=18`, `toolchain=leanprover/lean4:v4.33.1`, `cache_hit=True`, `elapsed_s=478.97`)
  - Result: `ok=True`, `rc=0`, `Build completed successfully (8706 jobs).`
  - Diagnostics: **0** errors, **0** warnings, **0** info messages.
- **Independent `#print axioms` audit on ALL public theorems (`ultron`):**
  - Command: `python tools/tincan_run.py --node ultron --wait 300 axioms Conjectures.ChenTwoTypeEvenSphereTori ...` (all 119 public theorems via ephemeral staged `Conjectures/_AxiomCheck.lean`; zero files added to `lean/`)
  - Tincan CPU Job ID: `040aba29e584320dd8469299` (`node=ultron`, `slot=cpu`, `threads=18`, `toolchain=leanprover/lean4:v4.33.1`, `cache_hit=True`, `elapsed_s=65.59`)
  - Result: `ok=True`, `rc=0`.
  - Coverage: **119 / 119** public theorems audited (**0** missing, **0** extra, **0** stray diagnostics).
  - Axioms: every public theorem depends strictly on `[propext, Classical.choice, Quot.sound]`; union is `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Zero Forbidden Tokens & Naming: PASS

- Ran `python tools/verify_result.py --lean Conjectures.ChenTwoTypeEvenSphereTori --dir results/chen-two-type-even-sphere-tori --skip-lean` (exit code `0`):
  - `[PASS] Forbidden tokens: 0 hits in ChenTwoTypeEvenSphereTori.lean`
  - `[PASS] Markdown & LaTeX style lint clean in chen-two-type-even-sphere-tori`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (95,363 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- Independent full-text scan of `ChenTwoTypeEvenSphereTori.lean` (including all comments) confirmed **0** occurrences of `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, and `Classical.choose`.
- Naming check: all **178** public declarations (including all **119** public theorems) have ASCII, non-dotted identifiers.

---

## Gate 4 — Verifier Gate (`verify.py`): PASS

- Ran `python -O -W error results/chen-two-type-even-sphere-tori/verify.py` (exit code `0`, printed `ALL CHECKS PASSED`):
  - Exact rational polynomial verification passed for 13 rational $S^8(1)$ tori + strict $K(1)$ monotonicity ($q = 2\dots 20$).
  - Exact rational polynomial verification passed for 8 $S^{10}(1)/S^{12}(1)$ deformed tori.
  - Independent AGM numerical checks passed for $q = 2, 3, 4, 5$ in $S^8(1)$ and 4 deformations in $S^{10}(1)/S^{12}(1)$ ($|x|^2$ err $\le 3.3 \times 10^{-16}$, metric err $\le 1.1 \times 10^{-11}$, Laplacian err $\le 1.3 \times 10^{-9}$, CoM $\le 4.0 \times 10^{-16}$, Gauss–Bonnet $\le 1.7 \times 10^{-9}$, normalized fullness Gram determinant $= 1.000$, positive grid separation `min_dist`).
  - Lean closed forms ($A_{H'}$, $\nabla^\perp H'$, $N_1$ Gram determinant at $\mathrm{sn} = 0$, Gauss curvature) checked exactly over $\mathbb{Q}$ at 126 $(q, \mathrm{sn}^2)$ points.
- AST audit of `verify.py`: stdlib-only imports (`fractions`, `math`) and **0** `assert` statements (all checks use `check(...)` raising `RuntimeError`).

---

## Gate 5 — Manuscript Gate (`paper.tex` & `paper.pdf`): PASS

- Inspected `results/chen-two-type-even-sphere-tori/paper.tex` via Python (264 lines, 15,431 bytes):
  - `\author{Salem Levinstein}` present; **0** `\thanks` commands; **0** disallowed operator macros; **0** `file:///` links; **0** hardcoded row numbers.
  - Citations and cross-references: **10 / 10** `\cite` keys match **10 / 10** `\bibitem` entries (`BC87`, `Chen91`, `Chen96`, `Chen13`, `Chen14`, `Ga88`, `HV96K`, `HV96A`, `Ko90`, `Mi88`; 0 uncited, 0 missing); **2 / 2** `\label` entries (`thm:main`, `thm:deform`) match **2 / 2** `\ref` usages.
  - Mathematical faithfulness & honesty: all formulas (Theorem 1, Theorem 2, Corollary, Remark on `Zbl 0862.53042`, Section "Verification") match `ChenTwoTypeEvenSphereTori.lean`, `verify.py`, and `SOLUTION.md` with no overclaims.
- Verified `results/chen-two-type-even-sphere-tori/paper.pdf`: exists (95,363 bytes, valid `%PDF-1.5` header, **5** pages), compiled with **0** TeX warnings as confirmed by `verify_result.py`.

---

## Final Verdict

| Gate | Description | Verdict |
|---|---|---|
| Gate 1 | Faithfulness, Scope Table (178/178), & Doc Hygiene | **PASS** |
| Gate 2 | Independent Tincan `ultron` Build (`496e9953f08259f4168f1a62`) & Axiom Audit (`040aba29e584320dd8469299`, 119/119) | **PASS** |
| Gate 3 | Zero Forbidden Tokens, Naming, & `verify_result.py` | **PASS** |
| Gate 4 | `verify.py` (`-O -W error`, stdlib-only, 0 `assert`) | **PASS** |
| Gate 5 | Manuscript (`paper.tex` & 5-page `paper.pdf`, 0 TeX warnings) | **PASS** |

All 5 gates passed independently with 0 blocking defects. Only `results/chen-two-type-even-sphere-tori/AUDIT.md` was written; no other repository files were modified.
