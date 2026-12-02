# Semiclassical constants and the 1D threshold for positive-density Lieb–Thirring inequalities

## Status

- **Problem:** R. L. Frank, *The Lieb–Thirring inequalities: recent results and open problems*, [arXiv:2007.09326](https://arxiv.org/abs/2007.09326) (EMS Series of Congress Reports, 2021), section on Lieb–Thirring inequalities at positive density. (A) Are the optimal constants $L'_{\gamma,d}$ in the positive-density inequality of Frank–Lewin–Lieb–Seiringer semiclassical for $\gamma\ge3/2$? (B) In $d=1$, does the inequality hold without the logarithmic correction for $\gamma>1$?
- **Outcome:** Both answered affirmatively. $L'_{\gamma,d}=L^{\mathrm{cl}}_{\gamma,d}$ for all $d\ge1$, $\gamma\ge3/2$; in $d=1$ the inequality holds with an explicit finite constant for every $\gamma>1$. The exact Lindhard ratio $\chi_{\gamma,1}(2\sqrt\mu)/\chi_{\gamma,1}(0)=1/(2(\gamma-1))$ gives $L'_{\gamma,1}>L^{\mathrm{cl}}_{\gamma,1}$ for $1<\gamma<3/2$, so $\gamma=3/2$ is the semiclassicality threshold in $d=1$.
- **Prior work:** R. L. Frank, M. Lewin, E. H. Lieb, R. Seiringer, Duke Math. J. 162 (2013), [arXiv:1108.4246](https://arxiv.org/abs/1108.4246) ($\gamma\ge1$, $d\ge2$; $d=1$, $\gamma=1$ with a logarithmic term). A. Laptev, T. Weidl, Acta Math. 184 (2000) (matrix-valued vacuum inequality at $\gamma=3/2$, constant $3/16$). V. S. Buslaev, L. D. Faddeev (1960) (trace identity).
- **Lean 4 formalization:** [`lean/Conjectures/FrankPositiveDensityLiebThirring.lean`](../../lean/Conjectures/FrankPositiveDensityLiebThirring.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). The constant algebra, Beta-function lifting, phase-space integrals, Lindhard ratio and pointwise inequalities are formalized; operator-theoretic inputs are hypotheses. See Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For $\mu>0$ and $V\in L^\infty_c(\mathbb R^d;\mathbb R)$ let
$\mathcal E_{\gamma,d}(V;\mu)=\mathrm{Tr}\bigl((-\Delta+V-\mu)_-^\gamma-(-\Delta-\mu)_-^\gamma+\gamma(-\Delta-\mu)_-^{\gamma-1}V\bigr)$,
$\psi_{\gamma,d,\mu}(v)=(v-\mu)_-^{s}-\mu^{s}+s\mu^{s-1}v$ with $s=\gamma+d/2$, and
$L^{\mathrm{cl}}_{\gamma,d}=\Gamma(\gamma+1)/((4\pi)^{d/2}\Gamma(\gamma+1+d/2))$.

1. **Theorem A.** For $d\ge1$, $\gamma\ge3/2$: $\mathcal E_{\gamma,d}(V;\mu)\le L^{\mathrm{cl}}_{\gamma,d}\int\psi_{\gamma,d,\mu}(V)$, and the constant is sharp.
2. **Theorem B(1).** For $\gamma>1$, $d=1$: $\mathcal E_{\gamma,1}(V;\mu)\le C_\gamma\int\psi_{\gamma,1,\mu}(V)$ with explicit $C_\gamma<\infty$.
3. **Theorem B(2).** $\chi_{\gamma,1}(2\sqrt\mu)/\chi_{\gamma,1}(0)=1/(2(\gamma-1))$; hence $L'_{\gamma,1}\ge L^{\mathrm{cl}}_{\gamma,1}/(2(\gamma-1))$.

## Proof outline

1. Matrix-valued $\gamma=3/2$ bound in $d=1$ with background $M_0=\mathrm{diag}(m_j)$: pointwise comparison with $-\partial_x^2-U_L$, Laptev–Weidl, and the Buslaev–Faddeev identity for the adiabatically cut-off background; the reflection term vanishes as $L\to\infty$.
2. Lifting in $\gamma$: $\mathcal E_{\gamma,d}(V;\mu)=c_\gamma\int_{E_0}^\mu(\mu-\nu)^{\gamma-5/2}\mathcal E_{3/2,d}(V;\nu)\,d\nu$, the pointwise Beta identity for $\psi$, and $L^{\mathrm{cl}}_{3/2,d}B(\frac{5+d}2,\gamma-\frac32)/B(\frac52,\gamma-\frac32)=L^{\mathrm{cl}}_{\gamma,d}$.
3. Dimension $d-1\to d$ at $\gamma=3/2$: transverse Dirichlet modes give a matrix operator in $x_1$; interlacing and $\frac3{16}L^{\mathrm{cl}}_{2,d-1}=L^{\mathrm{cl}}_{3/2,d}$.
4. $1<\gamma<3/2$: truncation at $V=1$, convex splitting $V=V_1+V_2$, the integrated FLLS $\gamma=1$ bound for $2V_1$, vacuum bounds and the Prüfer bound $-\xi_W(k^2)\le\frac1{\pi k}\int|W|$ for $2V_2$, and pointwise bounds by $\psi$.
5. Lindhard: at $k=2\sqrt\mu$ the two halves of the response integrand have disjoint supports; a Beta integral and $B(a,a+1)=B(a,a)/2$ give the ratio.

## Scope

Formalized in Lean (namespace `FrankPositiveDensityLiebThirring`; Lindhard and log-free statements use units $\mu=1$, so $2k_F=2$):

| Declaration | Statement |
|---|---|
| `betaR`, `betaR_pos`, `betaR_succ_left`, `betaR_self_succ`, `betaR_self_dup` | Real Beta function; positivity; $(x+y)B(x+1,y)=xB(x,y)$; $B(x,x+1)=B(x,x)/2$; Legendre duplication form. |
| `integral_beta`, `integral_scaled_beta`, `integral_posPart_beta`, `integral_sym_beta` | $\int_0^1s^{x-1}(1-s)^{y-1}=B(x,y)$; scaled form on $[a,b]$; positive-part form; $\int_{-1}^1(1-p^2)_+^r=2^{2r+1}B(r+1,r+1)$. |
| `weight_integrable`, `weighted_integrable`, `integral_split_vanish`, `integral_eq_interval_of_vanish`, `integrable_of_vanish`, `one_lt_sq_of_not_mem` | Integrability of $(b-\nu)^{y-1}$ weights and support-reduction helpers. |
| `Lcl`, `Lcl_pos`, `four_pi_rpow_half`, `gamma_five_halves`, `gamma_three`, `Lcl_three_halves_one` | $L^{\mathrm{cl}}_{\gamma,d}$; positivity; $(4\pi)^{1/2}=2\sqrt\pi$; $\Gamma(5/2)$, $\Gamma(3)$; $L^{\mathrm{cl}}_{3/2,1}=3/16$. |
| `dim_step_constant`, `three_sixteenths_mul_Lcl_two`, `lift_constant` | $L^{\mathrm{cl}}_{3/2,1}L^{\mathrm{cl}}_{2,e}=L^{\mathrm{cl}}_{3/2,e+1}$; $\frac3{16}L^{\mathrm{cl}}_{2,d-1}=L^{\mathrm{cl}}_{3/2,d}$; Aizenman–Lieb constant identity. |
| `integral_scale_mu`, `vanish_rpow`, `phase_space_one_dim`, `linear_coeff_one_dim`, `linear_coeff_three_halves` | $\int(p^2-1)_-^\gamma\,dp/(2\pi)=L^{\mathrm{cl}}_{\gamma,1}$; linear term $\gamma\int(p^2-\mu)_-^{\gamma-1}dp/(2\pi)=L^{\mathrm{cl}}_{\gamma,1}(\gamma+\frac12)\mu^{\gamma-1/2}$; value $3\mu/8$ at $\gamma=3/2$. |
| `psi`, `liftDensity`, `liftDensity_of_pos`, `liftDensity_of_nonpos`, `psi_two_le_sq`, `psi_two_eq_sq`, `continuous_liftDensity` | Semiclassical density $\psi$; base density at level $\nu$ (vacuum for $\nu\le0$); $\psi_{2}(\mu,v)\le v^2$ with equality for $v\le\mu$. |
| `lift_density_identity`, `lift_weighted_integrable` | Pointwise Beta lifting $\int_{E_0}^\mu(\mu-\nu)^{y-1}\mathrm{liftDensity}_t(\nu,a)\,d\nu=B(t+1,y)\psi_{t+y}(\mu,a)$. |
| `positive_density_lifting`, `aizenman_lieb_lifting` | Lifting $\gamma_0\to\gamma$ (and $3/2\to\gamma$) for step potentials, with the trace representation and the base bound as hypotheses. |
| `semiclassical_induction` | Induction over $d$ combining the base case, lifting in $\gamma$, and the dimensional step. |
| `soliton_vacuum_identity` | $\sum_{j\le N}j^3=\frac3{16}\cdot\frac43N^2(N+1)^2$ (trace identity for $-N(N+1)\mathrm{sech}^2$). |
| `fermiDeriv`, `lindhardIntegrand`, `chi`, `chiZero`, `lindhardHalf` | $f'_\gamma$, the response integrand, $\chi_{\gamma,1}(k)$, $\chi_{\gamma,1}(0)$, one half of the integrand at $k=2$. |
| `lindhardIntegrand_two`, `lindhardHalf_vanish`, `lindhardHalf_eq`, `lindhardHalf_intervalIntegrable` | Splitting at $k=2$ into disjointly supported halves; explicit form and integrability. |
| `chi_two_eq`, `chiZero_eq`, `chiZero_closed`, `chiZero_pos`, `chiZero_three_halves` | $\chi_{\gamma,1}(2)=\gamma2^{2\gamma-2}B(\gamma-1,\gamma)/(4\pi)$; $\chi_{\gamma,1}(0)=L^{\mathrm{cl}}_{\gamma,1}(\gamma+\frac12)(\gamma-\frac12)$; value $3/8$ at $\gamma=3/2$. |
| `chiZero_closed_alg`, `chi_two_div_chiZero`, `chi_two_eq_mul` | Field identity behind the closed form of $\chi_{\gamma,1}(0)$; $\chi_{\gamma,1}(2)/\chi_{\gamma,1}(0)=1/(2(\gamma-1))$. |
| `lindhard_above_semiclassical`, `lindhard_eq_semiclassical_three_halves`, `lindhard_below_semiclassical` | Ratio $>1$ for $1<\gamma<3/2$, $=1$ at $3/2$, $<1$ for $\gamma>3/2$. |
| `semiclassical_fails_below_threshold` | If $\chi_{\gamma,1}(2)L^{\mathrm{cl}}_{\gamma,1}\le L\chi_{\gamma,1}(0)$ and $1<\gamma<3/2$, then $L\ge L^{\mathrm{cl}}_{\gamma,1}/(2(\gamma-1))>L^{\mathrm{cl}}_{\gamma,1}$. |
| `flls_weight`, `flls_beta_ratio`, `prufer_jacobian_constant` | $1/B(2,\gamma-1)=\gamma(\gamma-1)$; $B(\frac52,\gamma-1)/B(2,\gamma-1)=\frac{3\sqrt\pi\Gamma(\gamma+1)}{4\Gamma(\gamma+3/2)}$; Prüfer constant $\Gamma(\gamma+1)/(\sqrt\pi\Gamma(\gamma+\frac12))$. |
| `weight_subadditive`, `young_three_halves` | $(1-\lambda)^r\le1+(-\lambda)^r$; $w^{3/2}\le w+w^p$. |
| `cSm`, `deltaP`, `kappaP`, `bigK`, `cSm_pos`, `deltaP_pos`, `kappaP_pos`, `bigK_nonneg` | Constants $c_{\mathrm{sm}}$, $\delta_p$, $\kappa_p$, $K_p$ and their signs. |
| `nonneg_of_deriv_sign`, `nonneg_of_deriv_nonneg_Ici`, `psi_deriv_aux`, `sq_deriv_aux` | Calculus helpers for the pointwise inequalities. |
| `psi_split_one`, `psi_ge_quad`, `psi_le_half_sq`, `psi_big_lower`, `psi_neg_one`, `psi_big_bound`, `psi_nonneg_of_le_one` | $\psi(v)=\psi(\min(v,1))+p(v-1)_+$; $c_{\mathrm{sm}}v^2\le\psi(v)$ on $[-1,1]$; $\psi(u)\le\frac p2u^2$ on $[-2,2]$; $\psi(-1-t)\ge\delta_p+\kappa_pt^p$; $\psi(-1)=\delta_p$. |
| `sq_V1_bound`, `psi_V1_bound`, `W_bound` | $c_{\mathrm{sm}}V_1^2\le\psi(V)$, $\psi(2V_1)\le2pV_1^2$, $\lvert W\rvert^p+\lvert W\rvert\le K_p\psi(V)$. |
| `logFreeConst`, `log_free_assembly` | Explicit $C_\gamma$ and assembly of Theorem B(1) from the operator bounds (hypotheses) for step potentials. |

Proved in `paper.tex` only (operator theory, not formalized): trace-class and $\mathfrak S_1$-convergence lemmas, adiabatic vanishing of the reflection term, the Laptev–Weidl inequality, the Buslaev–Faddeev and Kreĭn trace formulas (including the positive-density identity), the Prüfer spectral-shift bound, the FLLS bound at $\gamma=1$ and the bound on $M_\gamma$, Weyl asymptotics for sharpness, and the second-order expansion relating $\chi_{\gamma,1}$ to $\mathcal E_{\gamma,1}$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the trace identity on solitons and non-reflectionless potentials, decay of the reflection term, the matrix bound on $2\times2$ examples with open and closed channels, 2D instances at $\gamma\in\{3/2,2\}$, the Prüfer identity, the Lindhard ratio, a numerical violation of the semiclassical bound at $\gamma\in\{1.15,1.25\}$, the $M_\gamma$ bound, and the Lean closed forms and pointwise inequalities.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
