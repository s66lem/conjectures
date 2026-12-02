# Non-visible geodesics and boundary segments in bounded convex domains

## Status

- **Problem:** F. Bracci and A. Y. Ökten, *Some open questions and conjectures about visibility and iteration in bounded convex domains in $\mathbb C^N$*, Complex Anal. Synerg. **11**, 23 (2025), [arXiv:2507.19967](https://arxiv.org/abs/2507.19967). Conjecture 3.5: if $p\ne q$ are boundary limit points of a sequence of non-visible geodesic segments in a bounded convex $\Omega\subset\mathbb C^N$, then either the open segment $(p,q)$ lies in $\Omega$, or $[p,q]\subset\partial\Omega$ and $(\mathbb C(p-q)+q)\cap\Omega=\emptyset$. Conjecture 3.11: $\Omega$ is visible iff the unit-speed geodesics from $z_0$ form a uniformly equicontinuous family on $[0,\infty)$.
- **Outcome:** Conjecture 3.5 is **false** in $\mathbb C^2$, also for domains whose boundary contains no nonconstant holomorphic disc and for endpoints that are not essentially visible. Ökten (J. Geom. Anal. 34 (2024) 371) proved it for $\mathcal C^{1+\varepsilon}$ boundaries; here the boundary is flat at $p$ and has a corner at $q$. For Conjecture 3.11 the stated Euclidean topology makes the family equicontinuous on every bounded domain. The compactified version (metric $\lvert\tanh s-\tanh t\rvert$) is equivalent to a uniform Cauchy condition $(\mathrm{UC}_\infty)$, which visibility implies and which fails on an explicit smooth non-visible domain. The converse of the compactified version is not addressed.
- **Lean 4 formalization:** [`lean/Conjectures/BracciOktenKobayashiHorosphere.lean`](../../lean/Conjectures/BracciOktenKobayashiHorosphere.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the explicit geometry of the counterexamples, listed under Scope. The Kobayashi distance is not defined in Lean.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $p=(i/2,0)$, $q=(-i/2,1)$, $q_0=(-i/2,0)$.

**Theorem A.** For $\Omega_A=D\times\mathbb D$, $D$ the right half-disc: $[p,q],[p,q_0]\subset\partial\Omega_A$ while $(\tfrac12+\tfrac i2,\tfrac i2)$ and $(\tfrac12+\tfrac i2,0)$ lie on the respective complex lines and in $\Omega_A$. The unique geodesics from $(\tfrac1k+\tfrac i2,0)$ to $(\tfrac1k-\tfrac i2,\tanh L_k)$ form a non-visible sequence from $p$ to $q$. The complex geodesics $\zeta\mapsto(\Phi^{-1}\zeta,\frac{\zeta^2-r_k^2}{1-r_k^2\zeta^2})$, $r_k=1-\frac1k$, leave every compact set and give a non-visible sequence from $p$ to $q_0$.

**Theorem B.** With $f(u)=e^{-e^{1/u}}$, $s_1,s_2$ the confocal-ellipse functions vanishing on $[-\frac14,\frac54]$ and $[-\frac{3i}4,\frac{3i}4]$, and
$\Omega_B=\{\lvert z-\tfrac12\rvert^2+\lvert w-\tfrac12\rvert^2<1,\ \mathrm{Re}\,z>f(s_1(w)/4),\ \mathrm{Re}\,w<1-f(s_2(z)/4)\}$:
$\Omega_B$ is a nonempty bounded convex domain, every holomorphic map $\mathbb D\to\partial\Omega_B$ is constant, $[p,q]\subset\partial\Omega_B$, and $(\tfrac1{100}+\tfrac i2,\tfrac i{100})\in(\mathbb C(p-q)+q)\cap\Omega_B$. For $\varepsilon_k=e^{-e^k}$ and $\eta_k=(2k)^{-1/2}$, every geodesic from $(\varepsilon_k+\tfrac i2,0)$ to $(\tfrac{\eta_k}2-\tfrac i2,1-\varepsilon_k)$ eventually misses each compact set.

**Theorem C.** Unit-speed curves in a domain of diameter $D$ are $D$-Lipschitz. The bidisc ray $(\tanh s,\tfrac12\sin s)$ is unit-speed and does not land. For uniformly Lipschitz families, $\tanh$-uniform equicontinuity is equivalent to $(\mathrm{UC}_\infty)$. On $\Omega_{\mathrm{sm}}=\{\lvert z+1\rvert^2+e^{e^4}f(s_0(w)/4)<1\}$, $(\mathrm{UC}_\infty)$ fails for geodesics from $(-1,0)$.

## Proof outline

1. Lemma: if $\Omega$ is open, $[p,q]\subset\partial\Omega$ and the complex line meets $\Omega$, both alternatives fail (the midpoint is not in $\Omega$).
2. Theorem A uses the product formulas for $k_\Omega$ and $\kappa_\Omega$, uniqueness of geodesics in $\mathbb D$, and the estimate $\lvert B_r(\zeta)+1\rvert\le 2(1-r^2)/(1-R^2)$ on $\lvert\zeta\rvert\le R$.
3. Theorem B: $f$ is increasing and convex on $[0,\frac12]$, so the defining functions are convex. A holomorphic boundary disc lies in a complex supporting line (open mapping theorem), hence contains an affine disc. Midpoint convexity forces one defining function to be affine on that disc, which strict convexity of $s_j$ across the focal direction rules out. A product of rectangles in $\Omega_B$ gives $k_{\Omega_B}(z_k,w_k)\le\frac12e^k+3\sqrt{2k}$, while passing through a compact $K$ costs $e^k+O_K(1)$.
4. Theorem C: Schwarz lemma; $\tanh t-\tanh s\ge4(t-s)/(e^{2M}+1)^2$ on $[0,M]$; for $\Omega_{\mathrm{sm}}$, a Montel/Fatou limit of complex geodesics through $(-\varepsilon_k,\frac12)$.

## Scope

Formalized in Lean (namespace `BracciOktenKobayashiHorosphere`):

| Declarations | Statement |
|---|---|
| `cnorm_sq`, `cnorm_lt_of_sq`, `cnorm_le_of_sq`, `combo_lt`, `norm_combo_sub_le`, `norm_sq_combo_le` | Elementary inequalities for complex norms and convex combinations. |
| `Conj35Alternatives`, `not_conj35Alternatives` | The two alternatives of Conjecture 3.5 for subsets of $\mathbb C^2$; both fail when $[p,q]\subset\partial\Omega$ and the complex line meets the open set $\Omega$. |
| `unitDisc`, `halfDisc`, `OmegaA`, `mem_unitDisc`, `mem_halfDisc`, `halfDisc_isOpen`, `halfDisc_convex`, `omegaA_isOpen`, `omegaA_convex`, `omegaA_isBounded` | $\Omega_A=D\times\mathbb D$ is open, convex and bounded. |
| `pointP`, `pointQ`, `pointQ0`, `seg_eq`, `seg0_eq`, `mem_closure_halfDisc`, `omegaA_frontier_of`, `omegaA_segment_frontier`, `omegaA_segment0_frontier`, `omegaA_witness`, `omegaA_witness0`, `not_conj35_omegaA`, `not_conj35_omegaA0` | Theorem A, boundary segments and interior witnesses: both alternatives fail for $(p,q)$ and $(p,q_0)$. |
| `mobW`, `mobU`, `cayley`, `PhiA`, `re_div_pos`, `im_div_pos`, `ne_zero_of_im_ne_zero`, `mobW_den_ne`, `mobW_mem_Q1`, `mobU_den_ne`, `mobU_im_pos`, `cayley_den_ne`, `cayley_mem`, `mobW_sq_im_pos`, `PhiA_mapsTo`, `PhiA_differentiableOn` | The map $\Phi$ of Lemma 3.1 is holomorphic on $D$ with $\Phi(D)\subset\mathbb D$. |
| `blaschke`, `norm_sub_lt_norm_one_sub`, `blaschke_den_ne`, `blaschke_mem`, `blaschke_at_r`, `blaschke_at_neg_r`, `blaschke_add_one`, `blaschke_add_one_le`, `blaschke_norm_gt` | The Blaschke products $B_r$ map $\mathbb D$ to $\mathbb D$, vanish at $\pm r$, and satisfy the estimate of Theorem A(ii). |
| `exists_radius_of_isCompact`, `omegaA_graph_mapsTo`, `omegaA_graph_differentiableOn`, `omegaA_graph_escapes` | The holomorphic discs $z\mapsto(z,B_{1-1/k}(\Phi z))$ lie in $\Omega_A$ and eventually miss every compact subset. |
| `fflat`, `fflat_of_nonpos`, `fflat_of_pos`, `fflat_nonneg`, `fflat_le_abs`, `fflat_le_self`, `fflat_continuous`, `fflat_strictMonoOn`, `fflat_monotone`, `fflatDeriv`, `hasDerivAt_fflat`, `fflatDeriv_eq`, `fflatDeriv_key`, `fflatDeriv_monotoneOn`, `fflat_convexOn`, `fflat_le_exp`, `superflat_gap` | Lemma 4.1(1) without smoothness: $f$ is continuous, strictly increasing, convex on $[0,\frac12]$, and super-flat; $2e^{-e^{2k}}<e^{-e^k}$. |
| `sfoc`, `sfoc_continuous`, `sfoc_nonneg`, `sfoc_combo`, `sfoc_midpoint`, `sfoc_midpoint_strict`, `sfoc_le_of_norm_le`, `norm_sub_real_le`, `norm_sub_imag_le`, `norm_le_quad_re`, `norm_le_quad_im` | Confocal-ellipse functions: nonnegativity, convexity, strict midpoint convexity across the focal direction, and quadratic bounds. |
| `focA1`, `focB1`, `focA2`, `focB2`, `s1`, `s2`, `phi1`, `phi2`, `half`, `gB0`, `gB1`, `gB2`, `OmegaB`, `mem_omegaB`, `focDist1`, `focDist2`, `s1_nonneg`, `s2_nonneg`, `s1_le_abs_im`, `s2_le_abs_re`, `s1_eq_zero`, `s2_eq_zero`, `phi_le_quarter`, `s1_le_two`, `s2_le_two`, `region_of_gB0` | Definition of $\Omega_B$ and bounds for $s_1,s_2,\phi_1,\phi_2$. |
| `phi1_continuous`, `phi2_continuous`, `gB0_continuous`, `gB1_continuous`, `gB2_continuous`, `omegaB_isOpen`, `closure_omegaB_le`, `omegaB_isBounded`, `omegaB_nonempty`, `fflat_sfoc_combo`, `omegaB_convex` | Theorem B(1): $\Omega_B$ is a nonempty bounded open convex set. |
| `omegaB_mem_near_segment`, `omegaB_segment_frontier`, `omegaB_witness`, `not_conj35_omegaB` | Theorem B(3): $[p,q]\subset\partial\Omega_B$, the witness lies in $\Omega_B$, and both alternatives fail. |
| `s1_le_quad`, `s2_le_quad`, `re_add_mul_I`, `norm_sq_sub_half`, `inv_sqrt_facts`, `omegaB_rect_subset` | Step 4: $R_k^{(1)}\times R_k^{(2)}\subset\Omega_B$ for $k\ge200$. |
| `discChain_ratio_first`, `discChain_ratio_second`, `half_log_inv_eps`, `half_log_div_eps`, `omegaB_gap`, `omegaB_geodesic_gap` | Steps 5–6: the disc-chain ratios are at most $1/\varepsilon_k$, and $\frac12e^k+3\sqrt{2k}$ is eventually below the lower bound $\frac12\log(\alpha/\varepsilon_k)+\frac12\log(\beta/\varepsilon_k)$. |
| `eq_zero_of_re_mul_eq_zero`, `fflat_sfoc_midpoint`, `no_affine_flat_piece`, `omegaB_no_affine_boundary_disc`, `exists_affine_boundary_disc`, `omegaB_no_boundary_discs` | Theorem B(2): a nonconstant holomorphic disc in the boundary of an open convex set in $\mathbb C^2$ yields an affine boundary disc; $\partial\Omega_B$ has none, so every holomorphic $\mathbb D\to\partial\Omega_B$ is constant. |
| `kobayashiRoyden_lower`, `AdmissibleDisc`, `KRMetricLeOne`, `norm_le_of_KRMetricLeOne`, `unit_speed_lipschitz` | Theorem C.1: $\kappa_\Omega(z;v)\ge\lVert v\rVert/D$ via admissible discs, and curves of Kobayashi–Royden speed $\le1$ are $D$-Lipschitz. |
| `kappaDisc`, `bidisc_ray_speed_first`, `bidisc_ray_speed_second`, `bidisc_ray_not_tendsto` | The bidisc ray $(\tanh s,\frac12\sin s)$: speeds $1$ and $\le\frac23$, and no limit. |
| `tanh_eq_exp`, `tanh_sub_ge`, `tanh_mono`, `one_sub_tanh_lt`, `UCinfty`, `TanhEquicontinuous`, `uCinfty_of_tanhEquicontinuous`, `tanhEquicontinuous_of_uCinfty` | Proposition C.2(1): for uniformly Lipschitz families on subsets of $[0,\infty)$, $d_{\tanh}$-uniform equicontinuity is equivalent to $(\mathrm{UC}_\infty)$. |
| `ftilde`, `s0`, `OmegaSm`, `focDist0`, `ftilde_quarter`, `omegaSm_isOpen`, `omegaSm_isBounded`, `omegaSm_convex`, `s0_le_quad`, `omegaSm_slice` | Proposition C.3: $\Omega_{\mathrm{sm}}$ is open, bounded and convex, and contains the slices $\{-\varepsilon_k\}\times((-\frac34,\frac34)+i(-\eta_k,\eta_k))$. |
| `artanhR`, `artanhR_excess`, `artanhR_half_le`, `jump_ge_half` | The identity $\mathrm{arctanh}\frac1{1+\varepsilon}-\mathrm{arctanh}(1-\varepsilon)=\mathrm{arctanh}\frac\varepsilon2\le\varepsilon$ and the limit jump $\ge\frac12$. |

Proved in `paper.tex` only: the Kobayashi distance and Kobayashi–Royden metric of a convex domain, their product formula, Lempert's theorem and uniqueness of geodesics in $\mathbb D$; Theorem A(ii)–(iii) as statements about geodesics (the Lean file proves the disc estimates); surjectivity and boundary extension of $\Phi$; the half-plane lower bound, contractivity and disc-chain upper bounds in Theorem B(4) (the Lean file proves the inclusions, ratios and final gap); $\mathcal C^\infty$-smoothness of $\phi_1,\phi_2$ and of $\partial\Omega_{\mathrm{sm}}$; Proposition C.2(2) (visibility implies $(\mathrm{UC}_\infty)$); the non-visibility of $\Omega_{\mathrm{sm}}$, the absence of boundary discs in $\partial\Omega_{\mathrm{sm}}$, and the Montel–Fatou limit argument of Proposition C.3.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the half-disc Riemann map and its inverse, the geodesic distances and unit speeds of Theorem A, the Blaschke estimate, convexity and subharmonicity of the super-flat functions, the boundary segment and witnesses of Theorem B, the rectangle bounds, disc-chain ratios and distance gap, the bidisc ray, the $\mathrm{arctanh}$ identity, and the inequalities mirrored in Lean.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
