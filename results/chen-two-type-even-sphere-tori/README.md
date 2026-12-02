# Mass-symmetric 2-type tori lying fully in even-dimensional hyperspheres

## Status

- **Problem:** B.-Y. Chen, *Some open problems and conjectures on submanifolds of finite type: revisited*, [arXiv:1307.6582](https://arxiv.org/abs/1307.6582) (2013), Section 3.3, Problem 7 (posed in Soochow J. Math. 17 (1991); Problem 6 of [arXiv:1401.3793](https://arxiv.org/abs/1401.3793)): do there exist (mass-symmetric) 2-type surfaces lying fully in an even-dimensional hypersphere?
- **Outcome:** Resolved, affirmatively. For every integer $q\ge2$ there is a compact embedded mass-symmetric orthogonal 2-type torus lying fully in $S^8(1)\subset\mathbb E^9$; the tori are pairwise non-isometric and nowhere pseudoumbilical. Deformations lie fully in $S^{10}(1)$ and $S^{12}(1)$. With Barros–Chen (1987, $S^4$) and Hasanis–Vlachos (Kodai Math. J. 19 (1996), Thm. 4.1, $S^6$), $S^8(1)$ is the smallest even-dimensional example.
- **Lean 4 formalization:** [`lean/Conjectures/ChenTwoTypeEvenSphereTori.lean`](../../lean/Conjectures/ChenTwoTypeEvenSphereTori.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It proves the local differential-geometric identities for any solution of the Jacobi elliptic system; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic plus 15-digit numerics).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $k^2=\frac{q^2-1}{q(q+2)}$, $A=q(q+2)$, $c_0=\frac{q+2}{3(q+1)}$, $s,c,d=\mathrm{sn},\mathrm{cn},\mathrm{dn}(t,k)$, and
$A_p=\frac{\sqrt3}2$, $B_0=\frac{3(q^2-1)}{2(q+2)(2q+1)}$, $B_1=\frac{\sqrt{3q(q+2)}}{2(2q+1)}$, $B_2=\frac12\sqrt{\frac{3q}{q+2}}$.
Define $x=x_p+x_q:\mathbb R^2\to\mathbb E^9$ by

$$x_p=A_p(s\cos\theta,\ s\sin\theta,\ c\cos q\theta,\ c\sin q\theta),$$
$$x_q=\bigl(B_0(s^2-c_0),\ B_1cd\cos(2q+1)\theta,\ B_1cd\sin(2q+1)\theta,\ B_2sd\cos(q+2)\theta,\ B_2sd\sin(q+2)\theta\bigr).$$

**Theorem 1.** For integers $q\ge2$: $|x_p|^2=\frac34$, $|x_q|^2=\frac14$, $x_p\perp x_q$; the metric is $y_q(dt^2+A\,d\theta^2)$ with $y_q=\frac{3(q+1)}{2q(q+2)}(q-(q-1)\mathrm{sn}^2)>0$; $\Delta x_p=\frac43x_p$, $\Delta x_q=4x_q$; $x$ embeds the torus $(\mathbb R/4K)\times(\mathbb R/2\pi)$ (even $q$) or its quotient by $(t,\theta)\mapsto(t+2K,\theta+\pi)$ (odd $q$) fully into $S^8(1)$; $K_q=\frac23-\frac{4q^2}{3(q+1)(q-(q-1)\mathrm{sn}^2)^3}$ ranges over $[K_q(K),K_q(0)]$ with $\min K_q$ strictly decreasing in $q$; $A_{H'}-|H'|^2I=\mathrm{diag}(-\frac1{(q+2)y_q},\frac1{(q+2)y_q})$, $\nabla^\perp H'\ne0$, and at $\mathrm{sn}=0$ $\dim N_1=3$ and $R^\perp\ne0$.

**Theorem 2.** For $0\le u<\frac q{2q+1}$, $0\le w<\frac{3(q+1)^2}{(2q+1)(q+2)}$, rescaling by $c_p\sqrt{a_\bullet}$, $c_q\sqrt{b_\bullet}$ and adding the modes $d\,e^{i(q+1)\theta}$, $sc\,e^{i(q-1)\theta}$ gives mass-symmetric 2-type embeddings with eigenvalues $\lambda_p=\frac{2(\rho+1)}{\rho+3}\in(\frac23,2)$, $\lambda_q=3\lambda_p$, lying fully in $S^{10}(1)$ (one of $u,w$ positive) or $S^{12}(1)$ (both positive).

**Note on Zbl 0862.53042.** The zbMATH review of Hasanis–Vlachos, *Arch. Math.* 67 (1996), 430–440, states that no mass-symmetric, 2-type, non-pseudoumbilical surface lies fully in an even-dimensional hypersphere. The tori above are such surfaces. The full text was not available to us; either that theorem is contradicted, or its proof uses a hypothesis absent from the review (for example $\dim N_1\le2$, parallel $H'$, or flat normal bundle). Chen restated the problem as open in 2013 and 2014.

## Proof outline

1. **Lamé identities.** $\mathrm{sn},\mathrm{cn},\mathrm{dn}$ solve the $n=1$ Lamé equation and $\mathrm{sn}^2-c_0$, $\mathrm{cn}\,\mathrm{dn}$, $\mathrm{sn}\,\mathrm{dn}$, $\mathrm{sn}\,\mathrm{cn}$ the $n=2$ one; with $\frac43y_q=\frac{2(q+1)}{q+2}-2k^2\mathrm{sn}^2$ these are the eigen-equations $-f''+\frac{m^2}Af=\lambda y_qf$ for frequencies $m=1,q$ ($\lambda=\frac43$) and $0,2q+1,q+2$ ($\lambda=4$).
2. **Sphere and metric.** Coefficient comparison in $\sigma=\mathrm{sn}^2$ gives $|x_q|^2=\frac14$ and $|x_\theta|^2=Ay_q$; the Neumann energies of $x_p$ and $x_q$ cancel, giving $|x_t|^2=y_q$.
3. **Shape operator.** $H'=\frac13x_p-x_q$, $\langle x_{tt},H'\rangle=\frac{y_q}3-\frac1{q+2}$, $\langle x_{t\theta},H'\rangle=0$, $\langle x_{\theta\theta},H'\rangle=\frac{Ay_q}3+q$.
4. **Curvature.** $K=-\frac1{2y}(\log y)''=\frac{(y')^2-yy''}{2y^3}$ and $(y')^2-yy''=\frac43y^3-\frac{8q^2\gamma^3}{3(q+1)}$, $\gamma=\frac{3(q+1)}{2q(q+2)}$.
5. **Fullness and embeddedness.** Distinct frequencies $0<1<q<q+2<2q+1$; evaluation at $\mathrm{sn}=0$ and $\mathrm{sn}=1$; matching phases of the coordinate pairs.
6. **Deformations.** Unit weights for both Lamé families, opposite Neumann energies $E_p>0>E_q$ balanced by $c_p^2E_p+c_q^2E_q=0$.

## Scope

Formalized in Lean (namespace `ChenTwoTypeEvenSphereTori`). All statements about the tori are proved for an arbitrary triple $(s,c,d)$ with `JacobiSystem (k2 q) s c d`; derivatives are Mathlib's `deriv`, and `lap A y` is $-y^{-1}(\partial_t^2+A^{-1}\partial_\theta^2)$, the Laplace–Beltrami operator of $y(dt^2+A\,d\theta^2)$.

| Declaration | Statement |
|---|---|
| `k2`, `c0`, `ep`, `yq`, `Ap`, `B0`, `B1`, `B2` | $k^2$, $c_0$, $\lambda_py_q$ and $y_q$ as functions of $\sigma=\mathrm{sn}^2$, the amplitudes. |
| `k2_pos`, `k2_lt_one`, `one_sub_k2`, `four_mul_yq`, `yq_pos`, `ep_pos`, `yq_bounds` | $0<k^2<1$, $1-k^2=\frac{2q+1}{q(q+2)}$, $4y_q=3\,\mathrm{ep}$, $y_q>0$ and its bounds on $[0,1]$. |
| `Ap_sq`, `Ap_pos`, `B0_pos`, `B1_sq`, `B1_pos`, `B2_sq`, `B2_pos` | Squares and positivity of the amplitudes. |
| `JacobiSystem`, `jacobiSystem_of_initial`, `sn_sq_le_one` | The Jacobi system $s'=cd$, $c'=-sd$, $d'=-k^2sc$, $s^2+c^2=1$, $d^2+k^2s^2=1$; the two identities follow from the differential system and one initial point. |
| `hasDerivAt_cn_dn`, `hasDerivAt_neg_sn_dn`, `hasDerivAt_neg_sn_cn`, `hasDerivAt_sn_sq_sub`, `hasDerivAt_two_sn_cn_dn`, `hasDerivAt_cn_dn'`, `hasDerivAt_sn_dn`, `hasDerivAt_sn_dn'`, `hasDerivAt_sn_cn`, `hasDerivAt_sn_cn'` | First and second derivatives of the seven radial profiles. |
| `lame_sn`, `lame_cn`, `lame_dn`, `lame_sn_sq`, `lame_cn_dn`, `lame_sn_dn`, `lame_sn_cn` | Lamé identities $f''-\frac{m^2}{A}f=-\lambda yf$ for all seven modes. |
| `dT`, `dTh`, `lap`, `dot`, `coord`, `pT`, `pTh`, `pTT`, `pTTh`, `pThTh`, `lapV`, `meanCurv` | $\partial_t$, $\partial_\theta$, Laplace–Beltrami operator, Euclidean inner product, coordinate derivatives, $H=-\frac12\Delta x$. |
| `dot_comm`, `dot_add_smul_left`, `dot_add_smul_right`, `dot_add_smul_self` | Bilinearity of the inner product. |
| `V9`, `W9`, `dT_V9`, `dTh_V9`, `dTh_W9`, `lap_V9`, `V9_add_smul`, `V9_smul`, `V9_congr`, `V9_add`, `dot_V9_V9`, `dot_W9_W9`, `dot_V9_W9`, `dot_W9_V9` | Vectors $(p_j(t)\cos m_j\theta, p_j(t)\sin m_j\theta)$ with $m_j\in\{1,q,0,2q+1,q+2\}$: derivatives, Laplacian from radial Lamé equations, linear algebra, inner products. |
| `V13`, `W13`, `dT_V13`, `dTh_V13`, `dTh_W13`, `lap_V13`, `V13_add_smul`, `V13_smul`, `V13_congr`, `V13_add`, `dot_V13_V13`, `dot_W13_W13`, `dot_V13_W13`, `dot_W13_V13` | The same with $m_j\in\{1,q,q+1,0,2q+1,q+2,q-1\}$. |
| `chenTorus`, `chenTorusP`, `chenTorusQ`, `chenTorus_eq`, `chenTorus_eq_add`, `chenTorusP_dot_Q` | $x$, $x_p$, $x_q$; explicit coordinates; $x=0+x_p+x_q$; $x_p\perp x_q$. |
| `chenTorus_norm_sq`, `chenTorusP_norm_sq`, `chenTorusQ_norm_sq` | $\lvert x\rvert^2=1$, $\lvert x_p\rvert^2=\frac34$, $\lvert x_q\rvert^2=\frac14$. |
| `chen_pT`, `chen_pTT`, `chen_pTh`, `chen_pThTh`, `chen_pTTh` | Closed forms of $x_t,x_{tt},x_\theta,x_{\theta\theta},x_{t\theta}$. |
| `chen_metric_E`, `chen_metric_F`, `chen_metric_G`, `chen_metric_pos` | $E=y_q$, $F=0$, $G=Ay_q$, $y_q>0$. |
| `chen_laplacian_V9`, `chen_laplacian`, `chen_laplacian_P`, `chen_laplacian_Q` | $\Delta x=\frac43x_p+4x_q$, $\Delta x_p=\frac43x_p$, $\Delta x_q=4x_q$. |
| `chenHprime`, `chen_Hprime_eq`, `chen_meanCurv_norm_sq`, `chen_Hprime_norm_sq`, `chen_Hprime_normal` | $H'=H+x=\frac13x_p-x_q$, $\lvert H\rvert^2=\frac43$, $\lvert H'\rvert^2=\frac13$, $H'\perp x,x_t,x_\theta$. |
| `chen_shape`, `chen_nowhere_pseudoumbilical` | $\langle x_{tt},H'\rangle$, $\langle x_{t\theta},H'\rangle=0$, $\langle x_{\theta\theta},H'\rangle$; traceless part $\mathrm{diag}(-\frac1{(q+2)y_q},\frac1{(q+2)y_q})\ne0$. |
| `chen_pT_Hprime`, `chenNablaH`, `chen_nablaH_normal`, `chen_nablaH_norm_sq_pos` | The normal part $N$ of $\partial_tH'$ is orthogonal to $x_t,x_\theta,x$ and $\lvert N\rvert^2>0$ everywhere. |
| `normTT`, `normThTh`, `chen_firstNormal_orth`, `chen_dimN1_three` | At $\mathrm{sn}=0$: $x_{tt}+Ex$, $x_{t\theta}$, $x_{\theta\theta}+Gx$ are normal, with Gram determinant $\frac{27q(q-1)^2(q+1)^4}{16(q+2)}>0$. |
| `chen_normal_curvature_witness` | At $\mathrm{sn}=0$ the $(t,\theta)$ entry of $[A_{H'},A_\eta]$, $\eta=x_{t\theta}$, is nonzero. |
| `conformalK`, `gaussK`, `Kmax`, `Kmin`, `chen_gaussK`, `gaussK_zero`, `gaussK_one`, `Kmax_pos`, `Kmin_neg`, `gaussK_strictAntiOn`, `gaussK_mem_Icc`, `Kmin_strictAntiOn`, `Kmin_injOn` | $-\frac1{2y}(\log y)''=K_q(\mathrm{sn}^2)$; extremes; strict monotonicity in $\mathrm{sn}^2$ and of $\min K_q$ in $q$; injectivity of $q\mapsto\min K_q$. |
| `trig_indep`, `chen_full` | Independence of $1,\cos m\theta,\sin m\theta,\cos n\theta,\sin n\theta$; fullness of $x$ in $\mathbb E^9$ given $t_0,t_1$ with $\mathrm{sn}\,t_0=0$, $\mathrm{sn}\,t_1=1$. |
| `aSn`, `aCn`, `aDn`, `bb0`, `bb1`, `bb2`, `EpD`, `EqD`, `rhoD`, `cp2`, `cq2`, `lamPD`, `lamQD`, `yD`, `InRect`, `dAs`, `dAc`, `dAd`, `dB0`, `dB1`, `dB2`, `dB3`, `deformTorus` | Parameters, amplitudes and the deformed map into $\mathbb E^{13}$. |
| `deform_params_pos`, `deform_rho_pos`, `deform_eigen`, `deform_origin`, `deform_amp_sq`, `deform_extra_amp`, `deform_yD_pos`, `deform_lam_mul_yD`, `yD_eq` | Positivity of weights, $E_p>0>E_q$, $\frac23<\lambda_p<2$, $\lambda_q=3\lambda_p$, $c_p^2+c_q^2=1$, $\lambda_pc_p^2+\lambda_qc_q^2=2$, $c_p^2E_p+c_q^2E_q=0$, values at $u=w=0$, $y=3\,\mathrm{ep}/\lambda_q$. |
| `deform_pT`, `deform_pTh`, `deform_norm_sq`, `deform_metric_E`, `deform_metric_F`, `deform_metric_G`, `deform_laplacian` | For the deformation: $\lvert x\rvert^2=1$, metric $y(dt^2+A\,d\theta^2)$, $\Delta x=\lambda_px_p+\lambda_qx_q$. |

Proved in `paper.tex` and checked by `verify.py` only: existence and periodicity of $\mathrm{sn},\mathrm{cn},\mathrm{dn}$ (in particular that `JacobiSystem` has the solution $(\mathrm{sn},\mathrm{cn},\mathrm{dn})$ and that $\mathrm{sn}$ takes the values $0$ and $1$); global injectivity and the quotient torus for odd $q$; the integral form of mass-symmetry; the Ricci equation turning the commutator into $R^\perp\ne0$; fullness of the deformations. Cited without proof: Barros–Chen (1987) for $S^4$ and Hasanis–Vlachos (Kodai 1996, Thm. 4.1) for $S^6$, which give the minimality of $S^8$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks over $\mathbb Q$ the sphere, metric and Lamé identities for 13 values of $q$ and 8 deformations, the closed forms of the Lean file ($A_{H'}$, $\lvert N\rvert^2$, the Gram determinant at $\mathrm{sn}=0$, $K_q$) at 126 points $(q,\mathrm{sn}^2)$, and, with AGM-computed Jacobi functions, metric, Laplacian, centre of mass, Gauss–Bonnet, fullness and injectivity on grids for $q=2,3,4,5$ and four deformations.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
