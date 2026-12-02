# Uniform metric-graph approximation of round spheres and of the paraboloid

## Status

- **Problem:** D. Burago, D. Chen, J. Lu and H. Qiu, *Some open problems of geometric origin*, Groups Geom. Dyn. **20** (2026), no. 4, 1245–1270, §3, [doi:10.4171/ggd/1020](https://doi.org/10.4171/ggd/1020): "it is not known whether the paraboloid $\{(x,y,z)\in\mathbb R^3: x^2+y^2\le x\}$ is approximable, nor is the disjoint union of spheres of radii $n:n\in\mathbb N$." The sphere question goes back to D. Burago and S. Ivanov, *Uniform approximation of metrics by graphs*, Proc. AMS **143** (2015), 1241–1256, [arXiv:1210.2435](https://arxiv.org/abs/1210.2435), §1. Catalog entry `FORM-20816`.
- **Reading:** the paraboloid is taken to be the surface of revolution $P=\{z=x^2+y^2\}$ with its intrinsic metric. The solid region $\{x^2+y^2\le z\}$ contains Euclidean balls of every radius, so its approximability would imply that of $\mathbb R^3$, which is open.
- **Outcome:** both resolved affirmatively. $\bigsqcup_{n\ge1}\mathbb S^2(n)$ and $P$ are each within finite Gromov–Hausdorff distance of a uniform metric graph. Questions (1) and (2) of the same section (approximability of $\mathbb R^3$; a non-approximable manifold of bounded geometry) remain open.
- **Lean 4 formalization:** [`lean/Conjectures/BuragoIvanovMetricGraphApproximation.lean`](../../lean/Conjectures/BuragoIvanovMetricGraphApproximation.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the algebraic, Diophantine and geometric core; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

**Theorem A.** The disjoint union $\bigsqcup_{n\ge1}\mathbb S^2(n)$ of round spheres of integer radii is approximable by a uniform metric graph.

**Theorem B.** The paraboloid $P=\{(x,y,z)\in\mathbb R^3:z=x^2+y^2\}$ with its intrinsic metric is approximable by a uniform metric graph.

## Proof outline

1. **Strip graphs.** On a cylinder with checkerboard vertices, diagonal edges of lengths $D\pm\beta_j$ give the graph distance $\sup_{|\xi|\le D}\big(\xi\,\Delta x+\sum_j(D-|\xi-\beta_j|)\big)$ (rhombus norms, concave conjugate $D-|\xi-\beta|$, Legendre duality).
2. **Finsler comparison.** If the partial sums of $D-|\xi-\beta_j|$ track $\int\mathcal H(\xi,y)\,dy$ up to $C$, where $\mathcal H\ge\sqrt{1-\xi^2/a^2}$ with equality for $|\xi|\le\xi_0$, the graph never shortcuts the warped metric $dy^2+a(y)^2dx^2$ and is $C$-accurate along Clairaut geodesics with constant $|\xi|\le\xi_0$.
3. **Unified profile.** With $\xi_0=0.30$, $D_1=1.30$, $D=1.55$, a quadratic Bernstein spline joins $\sqrt{1-\xi^2/a^2}$ on $[0,\xi_0]$ to $D-\xi$ on $[D_1,D]$ for every $a\in[0.80,1.01]$, strictly concave and dominating the Clairaut profile.
4. **Discrepancy.** For $\beta_j=\Psi(\rho(j\alpha),a((j+\frac12)/R))$ with $\alpha=(\sqrt5-1)/2$ the discrepancy is bounded independently of $R$, provided $a$ is concave and the Wronskian of $s_0\circ a$, $g_0\circ a$ does not vanish. Ingredients: $\|k\alpha\|\ge1/(3k)$, resonance spacing, Abel summation, van der Corput second and third derivative estimates.
5. **Wronskians.** For spheres ($a=\lambda\cos\tau$) the Wronskian is a positive multiple of $P_{\rm sph}(x,q)\ge6x-24q\ge1.92$; for the paraboloid model ($a=c_0\sqrt\tau$) it equals $-\frac{3Kq^3}{16\tau^8}\cdot\frac{8(1-u)+u^2}{(1-u)^5}<0$, $u=q/\tau$.
6. **Spheres.** Bands of latitude $[0.15R,0.60R]$ about the axes of a fixed $0.05$-net, glued by switching edges; every short great-circle arc lies in one band with Clairaut constant $\le1.01\cdot0.05$.
7. **Paraboloid.** A compact cap, a binary meridional tree (climb excess $<0.01$), ratio-$1.5$ annuli with strip graphs, and flat rectangles carrying the Burago–Ivanov planar graph (ellipse containment keeps shortest paths inside); a case analysis on $y_2-y_1$ versus $28\sqrt{y_1}$ and $y_1$ gives the upper bound.

## Scope

Formalized in Lean (namespace `BuragoIvanovMetricGraphApproximation`):

| Declaration | Statement |
|---|---|
| `xi0`, `D1`, `Dc`, `constants_relations` | $\xi_0=0.30$, $D_1=1.30$, $D=1.55$; $D-D_1=\frac14$, $D_1-\xi_0=1$. |
| `rhombusNorm`, `rhombusNorm_horizontal`, `rhombusNorm_flatten` | Strip norm $\frac u2\lvert x+y\rvert+\frac v2\lvert x-y\rvert$; horizontal length $D\lvert x\rvert$ when $u+v=2D$; flattening inequality. |
| `strip_edge_lengths` | $\lvert\beta\rvert\le D_1\Rightarrow D\pm\beta\in[\frac14,\frac{57}{20}]$, $u+v=2D$. |
| `stripCost`, `stripDual`, `stripDual_le_stripCost`, `stripDual_attained`, `stripDual_outer`, `legendre_lower_bound` | Concave conjugate $D-\lvert\xi-\beta\rvert$ of the crossing length: lower bound, attainment, the case $\xi\ge D_1$, and weak Legendre duality over a path (Lemma 1). |
| `clairaut_dual_le_norm`, `clairaut_geodesic_identity` | $\eta v_x+\sqrt{1-\eta^2/a^2}\lvert v_y\rvert\le\sqrt{v_y^2+a^2v_x^2}$; along a Clairaut geodesic $\xi x'+s=1/s=\sqrt{1+a^2x'^2}$ (Lemma 2). |
| `chart_gluing_lower_bound` | No-shortcut gluing with switching edges $2C+2\rho+2$ in any pseudometric space (Lemma 3). |
| `IsUniformApprox`, `isUniformApprox_of_bounds`, `routing_upper_bound` | Two-sided additive approximation from lower and upper bounds; routing cost through $r$ charts. |
| `g0`, `s0`, `cA`, `bernstein`, `bernstein_endpoints`, `bernstein_hasDerivAt`, `bernstein_integral`, `profile_value_at_xi0` | The unified profile data; $P_a(0)=s_0$, $P_a(1)=1$, $P_a'$, $\int_0^1P_a=(s_0+c+1)/3$ and $C^0$ matching at $\xi_0$ (Lemma 4(2)). |
| `slope_core`, `profile_slope_bounds`, `bernstein_slope_bounds`, `bernstein_deriv_bounds` | $0.019\le c-s_0\le\frac12$, $0.19\le1-c\le0.48$ and $0.038\le P_a'\le1$ for $a\in[0.80,1.01]$ (Lemma 4(1)). |
| `clairaut_curvature_lt_one`, `dScale_gt_sqrt` | $a^2(1-\xi^2/a^2)^{3/2}<1$ on $[\xi_0,a]$, i.e. $-g_{\xi\xi}>1\ge P_a'$; $D>\sqrt{1+a^2}$ (Lemma 4(3)). |
| `kink_affine_decomposition`, `wronskian_inversion` | $1+P_a(t)=(1-t)(1-3t)s_0+6t(1-t)g_0+w_0(t)$; the $2\times2$ inversion giving $\max(\lvert y_1\rvert,\lvert y_2\rvert)\ge c_W(\lvert w_1\rvert+\lvert w_2\rvert)/M$ (Theorem 1, Step 3). |
| `goldenAlpha`, `goldenAlpha_sq`, `goldenAlpha_bounds`, `golden_product_identity`, `golden_form_ne_zero` | $\alpha^2+\alpha=1$, $(k\alpha-p)(k\alpha+p+k)=k^2-kp-p^2\ne0$ for $k\ne0$. |
| `golden_liouville`, `distZ`, `distZ_le`, `distZ_sub_le`, `golden_liouville_distZ`, `resonance_spacing` | $\lvert k\alpha-p\rvert\ge1/(3k)$; distance to $\mathbb Z$ and its subadditivity; two resonances $k_1>k_2$ at level $\Delta$ satisfy $6\Delta(k_1-k_2)\ge1$. |
| `fib_golden_form` | Cassini: $F_{n+1}^2-F_{n+1}F_n-F_n^2=(-1)^n$, so the Liouville numerator $1$ is attained. |
| `geom_sum_norm_le`, `abel_summation_bound` | $\lvert\sum_{j<N}z^j\rvert\le2/\lvert z-1\rvert$ on the unit circle; Abel summation with bounded sums of the unweighted terms (Theorem 1, Step 2). |
| `jetFun`, `jetFun_hasDerivAt`, `jet_D_step`, `gN0`, `gN1`, `gN2`, `gN3`, `sN0`, `sN1`, `sN2`, `sN3`, `pow_hasDerivAt_small`, `jetNumerators_hasDerivAt`, `gJet_steps`, `sJet_steps`, `tau_step` | Derivative calculus for $N(u)/\sqrt{1-u}^{\,m}$ under $\mathcal D=u^2\,d/du$ and $u=q/\tau$, with the explicit jets of $\sqrt{1-u}$ and $u/\sqrt{1-u}$. |
| `parabG`, `parabG1`, `parabG2`, `parabG3`, `parabS`, `parabS1`, `parabS2`, `parabS3`, `parabG_hasDerivAt`, `parabS_hasDerivAt` | $g_0(a(\tau))$, $s_0(a(\tau))$ for $a=c_0\sqrt\tau$ and their first three $\tau$-derivatives. |
| `jet_wronskian_polynomial`, `paraboloid_wronskian`, `paraboloid_wronskian_neg`, `paraboloid_model_profiles` | Exact paraboloid Wronskian $-\frac{3Kq^3}{16\tau^8}\frac{8(1-u)+u^2}{(1-u)^5}<0$ and its link to $g_0,s_0$ at $a=c_0\sqrt\tau$ (Lemma 6(2)). |
| `Psph`, `Psph_lower`, `Psph_pos_box`, `sphere_wronskian_pos` | $P_{\rm sph}\ge6x-24q\ge\frac{48}{25}$ on the sphere box and positivity of the closed form (Lemma 6(1), polynomial part). |
| `sphere_scale_bounds`, `sphere_warp_range` | $R\ge2000\Rightarrow2\pi R/(2\lfloor\pi R\rfloor)\in[1,1.01]$; $\lambda\cos\tau\in[0.80,1.01]$ and $a''\le-0.8$ on $[0.15,0.60]$. |
| `sphere_latitude_identity`, `sphere_chart_clairaut`, `sphere_clairaut_numeric` | $\langle\cos t\,m+\sin t\,v,\sin c\,m+\cos c\,v\rangle=\sin(c+t)$; $\lvert\langle N,e\rangle\rvert\le\lVert e-e^*\rVert$; $1.01\cdot0.05+1.01\cdot0.10<0.16<\xi_0$. |
| `yOfR`, `yOfR_hasDerivAt`, `yOfR_gt_sq` | $y(r)=\frac12r\sqrt{1+4r^2}+\frac14\mathrm{arsinh}(2r)$ has $y'=\sqrt{1+4r^2}$ and $y(r)>r^2$. |
| `sqrt_one_add_sq_sub_one_le`, `tree_branch_slope`, `tree_branch_edge`, `geom_quarter_sum`, `tree_climb_excess` | Meridional tree: slope $\le2\pi/(3\cdot4^k)<0.01$ and total climb excess $<0.01$ for $k_0\ge9$. |
| `ellipse_minor_bound`, `ellipse_excursion` | Ellipse with foci at distance $d$ and sum $d+3C$: $4h^2\le600CK+9C^2$ when $d\le100K$. |
| `dip_fraction`, `clairaut_threshold_numeric`, `annulus_clairaut_numeric`, `annulus_overlap_numeric`, `case4_threshold`, `band_margin`, `flat_band_numeric` | Numerical thresholds of §9: $\frac\pi2\sqrt y\le y/20$, $2\pi/0.225<28$, $0.82\cdot0.225\sqrt{4/3}<0.214$, annulus overlap, $28\sqrt y<y$, band margins, $256/1.56<165$, $\frac\pi8\cdot0.78>0.30$. |

Proved in `paper.tex` only: the van der Corput and Kusmin–Landau estimates and the Fourier analysis of the discrepancy theorem (Theorem 1); the integral representation of Lemma 4(4) and the strong duality of Lemmas 1–2; the derivative computation behind the sphere Wronskian (checked in exact rational arithmetic by `verify.py`); the Riemannian facts about geodesics on $\mathbb S^2(R)$ and $P$ (Lemma 7) and the $C^4$ closeness of $a_m$ to $0.815\sqrt\tau$; the Burago–Ivanov planar graph; and the graph-level assembly of Theorems A and B.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the profile inequalities on $a\in[0.80,1.01]$ and the integral representation, both Wronskian identities in exact `Fraction` arithmetic and against fourth-order jets, the discrepancy bound for $R\le8000$ (spheres) and $Y_m\le6400$ (paraboloid), Dijkstra distances on a 9287-vertex sphere band and a 15678-vertex paraboloid annulus, an explicit 6168-axis net, the tree climb excess, and the Lean certificates (Cassini, $1/(3k)$, `slope_core` quadratics, jet numerators).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
