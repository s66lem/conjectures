# Monge–Ampère domains of definition on compact Kähler surfaces (Coman–Guedj–Zeriahi)

## Status

- **Problem:** D. Coman, V. Guedj and A. Zeriahi, *Domains of definition of Monge–Ampère operators on compact Kähler manifolds*, Math. Z. **259** (2008), 393–418 ([arXiv:0705.4529](https://arxiv.org/abs/0705.4529)), §5.3: for $\dim_{\mathbb C}X=2$, is $\mathrm{DMA}(X,\omega)\subset\mathcal E(\omega,\omega)$ and/or $\mathcal E(\omega,\omega)\subset\mathrm{DMA}(X,\omega)$? §5.2: is $\varphi_\alpha\in\mathrm{DMA}(\mathbb P^2,\omega)$ for some $\alpha\in[1/2,1]$? These are referred to in S. Dinew, V. Guedj and A. Zeriahi, *Open problems in pluripotential theory*, Complex Var. Elliptic Equ. **61** (2016), 902–930 ([arXiv:1511.00705](https://arxiv.org/abs/1511.00705)), Questions 5–6.
- **Outcome:** $\mathrm{DMA}(X,\omega)\subset\mathcal E(\omega,\omega)$ on every compact Kähler surface (and $\mathrm{DMA}_2\subset\mathcal E(\omega^{n-1},\omega)$ for $n\ge2$). On $\mathbb P^2$, for $\varphi=v_p+u\circ\pi$ with Lelong number $1$ at $p$: $\varphi\in\mathrm{DMA}\iff u\in\mathcal E(\mathbb P^1,\omega')\iff\varphi\in\mathcal E(\omega,\omega)$, so $\varphi_\alpha\in\mathrm{DMA}(\mathbb P^2,\omega)$ for all $\alpha\in(0,1)$ and $\varphi_1\notin\mathrm{DMA}(\mathbb P^2,\omega)$. Toric elements of $\mathcal E(\omega,\omega)$ on $\mathbb P^2$ are characterized. The reverse inclusion for general surfaces remains open.
- **Lean 4 formalization:** [`lean/Conjectures/ComanGuedjZeriahiComplexMongeAmpere.lean`](../../lean/Conjectures/ComanGuedjZeriahiComplexMongeAmpere.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the real-variable, convex and measure-theoretic steps listed under Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

$\omega_\varphi=\omega+dd^c\varphi$, $dd^c=\frac i\pi\partial\bar\partial$. $\varphi\in\mathrm{DMA}(X,\omega)$ if $\omega_{\varphi_j}^n$ has the same weak limit for every sequence of bounded $\omega$-psh $\varphi_j\downarrow\varphi$; $\mathcal E(\omega,\omega)=\{\varphi:\omega_\varphi\wedge\omega(\{\varphi=-\infty\})=0\}$. On $\mathbb P^2$, $v_p=\frac12\log\frac{|z|^2+|w|^2}{|t|^2+|z|^2+|w|^2}$, $g=\log\frac{|z|}{\sqrt{|z|^2+|w|^2}}$ and $\varphi_\alpha=v_p-(1-g)^\alpha$.

**Theorem 1.** For $\varphi\le0$ $\omega$-psh, smooth $\omega$-psh $v\le0$ and smooth $\chi$, with $\varphi_j=\max(\varphi,-j)$, $\psi_j=\max(\varphi,v-j)$: $\lim_j\int\chi(\omega_{\varphi_j}^2-\omega_{\psi_j}^2)\wedge\omega^{n-2}=\int_{\{\varphi=-\infty\}}(-v)\,dd^c\chi\wedge\omega_\varphi\wedge\omega^{n-2}$. Hence $\mathrm{DMA}_2(X,\omega)\subset\mathcal E(\omega^{n-1},\omega)$.

**Theorem 2.** For $\varphi=v_p+u\circ\pi$: $\varphi\in\mathrm{DMA}(\mathbb P^2,\omega)\iff u\in\mathcal E(\mathbb P^1,\omega')\iff\varphi\in\mathcal E(\omega,\omega)$, and then $(\omega+dd^c\varphi)^2=\delta_p$. $\mathrm{DMA}\cap\{\nu(\cdot,p)=1\}$ is convex and stable under maxima.

**Theorem 3.** A toric $\varphi$ lies in $\mathcal E(\omega,\omega)$ iff $\overline{\{U^*<\infty\}}$ meets all three edges of the moment simplex, iff all bounded toric approximations have the common limit $\mu(\varphi)+\sum_k2\,\mathrm{Area}(C_k)\delta_{p_k}$.

## Prior work

- $\mathrm{DMA}_{\mathrm{loc}}=W^{1,2}\cap\mathrm{PSH}$ in dimension 2: Błocki (2004, 2006). $\mathcal E(X,\omega)\subset\mathrm{DMA}(X,\omega)$: Guedj–Zeriahi (2007), Coman–Guedj–Zeriahi (2008).
- Coman–Guedj–Zeriahi (2008), Prop. 5.1 (direct sums on $\mathbb P^1\times\mathbb P^1$) and Prop. 5.2 ($u\notin\mathcal E(\mathbb P^1,\omega')\Rightarrow\varphi\notin\mathrm{DMA}$; $\varphi_\alpha\in\mathrm{DMA}_{\mathrm{loc}}\iff\alpha<1/2$).
- $\mathrm{DMA}(X,\omega)\cap\mathcal G(X,\omega)\subset\mathcal E(\omega,\omega)$ on surfaces: Andersson–Witt Nyström–Wulcan, J. Reine Angew. Math. **792** (2022), Thm. 6.8 ([arXiv:2106.10883](https://arxiv.org/abs/2106.10883)); Liu, [arXiv:2412.03445](https://arxiv.org/abs/2412.03445) (2025), Prop. 3.1. Theorem 1 removes the assumption $\varphi\in\mathcal G$, which fails for $\varphi_\alpha$, $\alpha\ge1/2$.

New here: Theorem 1 without $\mathcal G$, the equivalence of Theorem 2 for arbitrary (non-toric) approximations, and Theorem 3.

## Proof outline

1. **Theorem 1.** Plurifine locality identifies $\mathbf 1_{\{\varphi>v-j\}}\omega_{\psi_j}\wedge\eta$ with $\mathbf 1_{\{\varphi>v-j\}}\omega_\varphi\wedge\eta$. Integration by parts with $g_j=\varphi_j-\psi_j=\min(-v,\max(0,-j-\varphi))$ gives the limit formula. If $\varphi\in\mathrm{DMA}$ the limit vanishes for $v_1=\varepsilon f-M$ and $v_2=-M$, so $\int_{\{\varphi=-\infty\}}f\,dd^c\chi\wedge\omega_\varphi=0$ for all $f,\chi$; local choices with $dd^c\chi\ge c_0\omega$ give zero mass.
2. **Theorem 2.** For $u\in\mathcal E(\mathbb P^1,\omega')$ and any bounded $\psi_j\downarrow\varphi$, a barrier $B_j=\max(f_m+a_j,G_j)$ built from the Poisson integral, a truncated Green potential (annulus bound $g\le16\delta/r$), three-circles slopes $\lambda_j\le5/4$ and quasicontinuity is compared with $\psi_j$ on a polydisc. Smoothing with $\theta_\tau$ gives a three-term nonnegative Levi-form expansion whose mass is controlled by $\varepsilon$, $\nu(O_m)$ and a sublevel mass that vanishes because $\nu$ charges no polar set. Hence the limit is $\delta_p$.
3. **$\varphi_\alpha$.** $\Phi_\alpha=\frac12\log(1+e^{2y})-(1-g)^\alpha$ is strictly convex with $\Phi_\alpha'\in(0,1)$, $\Phi_\alpha'(-\infty)=0$, $\Phi_\alpha'(+\infty)=1$ for $0<\alpha<1$; $\Phi_1=y-1$.
4. **Theorem 3.** Kiselman's formula gives the edge criterion; necessity uses Theorem 1 with toric $v,\chi$; sufficiency uses Legendre duality and a direction lemma sending a.e. point of each corner component to the corresponding fixed point.

## Scope

Formalized in Lean (namespace `ComanGuedjZeriahiComplexMongeAmpere`). The radial profile is written in $y=\log|z|$; the Dirichlet density in $t=1-y$.

| Declarations | Statement |
|---|---|
| `rho1`, `d1poly`, `Theta`, `rho1_nonneg`, `hasDerivAt_rho1`, `rho1_endpoints` | The kernel $\rho_1$, $\theta_1'$ and the normalized smoothing $\Theta$ with $\theta_\tau(s)=\tau\Theta(s/\tau)$ on $\lvert s\rvert\le\tau$; $\rho_1(\pm1)=\rho_1'(\pm1)=0$. |
| `hasDerivAt_d1poly`, `d1poly_eq`, `one_sub_d1poly`, `d1poly_endpoints`, `d1poly_mem_Icc` | $\theta_1''=\rho_1$, factorizations, $\theta_1'(-1)=0$, $\theta_1'(1)=1$, $0\le\theta_1'\le1$ on $[-1,1]$. |
| `hasDerivAt_Theta`, `Theta_eq`, `Theta_sub_self`, `Theta_endpoints`, `Theta_nonneg`, `self_le_Theta` | $\Theta'=\theta_1'$, $\Theta(-1)=0$, $\Theta(1)=1$, $\Theta\ge\max(0,a)$. |
| `integral_rho1`, `integral_rho1_mul_one_sub_d1poly` | $\int_{-1}^1\rho_1=1$ and $\int_{-1}^1\rho_1(1-\theta_1')=\frac12$ (Lemma 3(2)). |
| `hasDerivAt_theta_scale`, `theta_scale_rate_nonneg` | $\partial_\tau(\tau\Theta(s/\tau))=\frac5{32}(1-(s/\tau)^2)^3\ge0$: monotonicity in $\tau$. |
| `gfun`, `wfun`, `Phi`, `PhiDeriv`, `PhiDeriv2`, `uDeriv`, `energyDensity` | $g$, $1-g$, $\Phi_\alpha$, $\Phi_\alpha'$, $\Phi_\alpha''$, $u_\alpha'$ and $(u_\alpha')^2$ in $t=1-y$. |
| `two_mul_le_log_one_add_exp`, `gfun_nonpos`, `one_le_wfun`, `wfun_pos` | $g\le0$, $1-g\ge1$. |
| `hasDerivAt_log_one_add_exp`, `hasDerivAt_gfun`, `hasDerivAt_wfun`, `continuous_wfun`, `hasDerivAt_Phi`, `hasDerivAt_u`, `hasDerivAt_PhiDeriv`, `deriv_Phi` | Derivative formulas for the radial profile. |
| `alpha_mul_rpow_le`, `mass_density_lower`, `PhiDeriv_pos`, `PhiDeriv_lt_one`, `PhiDeriv2_pos`, `strictConvexOn_Phi` | $\omega'+dd^cu_\alpha\ge(1-\alpha)\omega'$, $\Phi_\alpha'\in(0,1)$, $\Phi_\alpha''>0$, strict convexity for $0<\alpha<1$. |
| `tendsto_wfun_atBot`, `tendsto_PhiDeriv_atBot`, `tendsto_PhiDeriv_atTop` | No atom at $[0:1]$ and total mass $1$: $u_\alpha\in\mathcal E(\mathbb P^1,\omega')$. |
| `Phi_one`, `PhiDeriv_one`, `tendsto_PhiDeriv_one_atBot` | $\alpha=1$: $\Phi_1=y-1$, all mass at $[0:1]$, $u_1\notin\mathcal E(\mathbb P^1,\omega')$. |
| `continuous_uDeriv`, `continuous_energyDensity`, `energyDensity_bounds`, `dirichlet_integrable_iff` | $(\alpha2^{\alpha-2})^2t^{2\alpha-2}\le(u_\alpha')^2\le\alpha^2t^{2\alpha-2}$ and $\int_1^\infty(u_\alpha')^2<\infty\iff\alpha<1/2$. |
| `green_identity`, `green_annulus_bound` | Lemma 3(1): $\lvert1-\bar\zeta z\rvert^2-\lvert z-\zeta\rvert^2=(1-\lvert z\rvert^2)(1-\lvert\zeta\rvert^2)$ and $0\le g\le16\delta$ on the unit disc. |
| `three_circles`, `lambdaStar_le`, `slope_le_lambdaStar` | Three-circles bound for convex functions of $\log\lvert t\rvert$ and the choice $\lambda_j\le5/4$ in (22). |
| `barrier_slope_bounds`, `slope_sq_le_four` | $0\le\hat s_\sigma'\le2$. |
| `levi_three_term`, `levi_three_term_nonneg` | The three-term determinant expansion (28) of the split Levi form and its nonnegativity. |
| `quadratic_term_bounds`, `barrier_interior_reversal`, `barrier_exclusion`, `barrier_boundary_dominance` | The inequalities of Step 3: boundary dominance, interior reversal, exclusion of $K_m\times\{R_0\le\lvert t\rvert<R_j\}$. |
| `truncation_difference`, `truncation_difference_bounds`, `cutoff_pos_iff` | $\varphi_j-\psi_j=\min(-v,\max(0,-j-\varphi))\in[0,-v]$; $\{u_s>0\}=\{\varphi>-s\}$. |
| `limit_difference_eq_zero`, `pairing_of_two_potentials`, `mass_zero_of_vanishing_pairing`, `polar_mass_zero_of_dma` | Theorem 1, Step 4, for an abstract finite measure: equal limits plus the two difference formulas force zero mass. |
| `theorem2_equivalence`, `conical_convex_comb`, `conical_max` | Assembly of Theorem 2 and the identities behind convexity and max-stability on $\mathcal C_p$. |
| `legendre_young`, `legendre_young_eq`, `legendre_critical`, `legendre_value`, `model_legendre` | $\sup_{y\le1}(\eta y+(1-y)^\alpha)=\eta+(1-\alpha)\alpha^{\alpha/(1-\alpha)}\eta^{-\alpha/(1-\alpha)}$, attained. |
| `separation_direction`, `tendsto_fixed_point`, `gradient_unbounded` | Theorem 3, Step 3: $\lvert\nabla v_j(q)\rvert\to\infty$, limit directions satisfy $a>0$, $a>b$, and $[1:e^{x_j}:e^{y_j}]\to p_1$. |
| `necessity_sign`, `toric_mass_split` | Theorem 3, Step 2 sign; mass split $c$ and $1-c$ for the non-$\mathcal E(\omega,\omega)$ example. |
| `example_line_integral`, `example_limit_value` | $\int_0^1u(1-2u)\,du=-\frac16$; the Theorem 1 limit $-c\varepsilon/3$ for $\varphi=c\log(\lvert z_1\rvert/\lVert z\rVert)$. |

Proved in `paper.tex` only: Lemma 1 (Bedford–Taylor convergence, plurifine locality and the identification of $\mu_\infty$); the integration by parts and limit passages of Theorem 1; the localization on $X$ with $dd^c\chi\ge c_0\omega$; Lemma 2 (polar sets are $\nu$-null, quasicontinuity); the Stokes identity (16); the construction of the barrier, the comparison principle and the limits in Theorem 2; Kiselman's formula, Siu's decomposition, the toric Monge–Ampère representation (30) and the a.e. gradient convergence in Theorem 3; the Dirichlet energy identity $\int\lvert\nabla u\rvert^2=2\pi\int(u')^2\,dy$ for radial $u$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the $\theta_\tau$ identities, the Theorem 1 limit by direct quadrature of toric Monge–Ampère determinants ($c\in\{0.3,0.5,0.7\}$), positivity, mass and the energy threshold of $u_\alpha$, the Green bound, the Stokes identity and the barrier Monge–Ampère mass, the Legendre asymptotics and mass split, and every formalized identity and inequality on grids and random inputs.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
