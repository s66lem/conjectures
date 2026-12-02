# Weighted p-Hardy constants above the critical exponent

## Status

- **Problem:** F. G. Avkhadiev, *Selected results and open problems on Hardy–Rellich and Poincaré–Friedrichs inequalities*, Anal. Math. Phys. **11** (2021), Article 134 ([doi:10.1007/s13324-021-00568-3](https://doi.org/10.1007/s13324-021-00568-3)), Problem 10: for $n\ge3$, $p\ge1$, $s>n$ and a domain $\Omega\subset\mathbb R^n$ with at least two boundary points, does $M_0(\Omega)<\infty$ imply $c_p(s,\Omega)>((s-n)/p)^p$?
- **Outcome:** **yes**, for all $n\ge2$, $p\ge1$, $s>n$, together with the converse: $M_0(\Omega)<\infty \iff c_p(n,\Omega)>0 \iff c_p(s,\Omega)>((s-n)/p)^p$.
- **Lean 4 formalization:** [`lean/Conjectures/AvkhadievWeightedHardyThreshold.lean`](../../lean/Conjectures/AvkhadievWeightedHardyThreshold.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the geometric, algebraic and limit steps listed under Scope, not the integral inequalities themselves.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $\rho=\mathrm{dist}(\cdot,\partial\Omega)$ and let $c_p(s,\Omega)$ be the largest $c\ge0$ with $\int_\Omega|\nabla u|^p\rho^{p-s}\ge c\int_\Omega|u|^p\rho^{-s}$ for all $u\in C^1_0(\Omega)$. $M_0(\Omega)$ is the supremum of $\frac1{2\pi}\log(R/r)$ over shells $\{r<|x-x_0|<R\}\subset\Omega$ centred at $x_0\in\partial\Omega$ whose outer complement meets the boundary of $\Omega$ in $\mathbb R^n\cup\{\infty\}$.

**Theorem.** For $n\ge2$, $p\in[1,\infty)$, $s\in(n,\infty)$ and a domain $\Omega\subsetneq\mathbb R^n$ with at least two boundary points in $\mathbb R^n\cup\{\infty\}$: $M_0(\Omega)<\infty \iff c_p(n,\Omega)>0 \iff c_p(s,\Omega)>((s-n)/p)^p$. For $p\ge2$, $c_p(s,\Omega)\ge((s-n)/p)^p+\kappa_p\,c_p(n,\Omega)$ with $\kappa_2=1$, $\kappa_p=2^{-p}(p-1)^{-1}$; for $1<p<2$ the excess is at least $\min\{1,\frac{p(p-1)}2c_p(n,\Omega)^{2/p}[2^{p-1}((2^p+1)\alpha^p+1)]^{-(2-p)/p}\}$, $\alpha=(s-n)/p$.

## Prior work

- $c_p(s,\Omega)\ge((s-n)/p)^p$ for $s>n$ and the convex potential $\Phi=\frac12|x|^2-\frac12\rho^2$: Avkhadiev, Lobachevskii J. Math. 21 (2006).
- $n=2$: Avkhadiev, via the hyperbolic radius and the Beardon–Pommerenke theorem.
- $M_0(\Omega)<\infty\iff c_p(n,\Omega)>0$ is essentially known: Ancona (1986) and Lewis (1988) for $p=n$; Lehrbäck (2008), Koskela–Lehrbäck (2009) with Järvi–Vuorinen (1996) for general $p$. The paper gives a self-contained proof with an explicit constant.
- Ground-state substitution and vector $p$-convexity: Barbatis–Filippas–Tertikas, Trans. Amer. Math. Soc. 356 (2004).

New here: the strict excess at $s>n$ (explicit for $p>1$; a compactness and rigidity argument for $p=1$) and the converse equality $c_p(s,\Omega)=((s-n)/p)^p$ when $M_0(\Omega)=\infty$.

## Proof outline

1. **Boundary companions.** If $\lambda>e^{2\pi M_0}$, every boundary point nearest to $x$ has boundary points at all scales $t/\lambda<|y-x_0|<t$, $t\le2\rho(x)$ (shells are connected for $n\ge2$). Iterating gives a dyadic Cantor set in $\partial\Omega$ carrying a Frostman measure of dimension $Q=\log2/\log(6\lambda)$.
2. **Critical exponent.** Ray integration from the Cantor set, the Riesz potential series and a Whitney summation give $c_1(n,\Omega)\ge c_*(n,\lambda)>0$; Hölder gives $c_p(n,\Omega)\ge(c_*/p)^p$.
3. **$p>1$.** With $u=\rho^\alpha w$, $\nabla u=A+B$, the pointwise ground-state identity and $\int\rho^{1-s}\nabla\rho\cdot\nabla v=(s-n)\int v\rho^{-s}+\int v\rho^{-s}\,d\Delta\Phi$ give excess $\ge\int\rho^{p-s}(|A+B|^p-|A|^p-p|A|^{p-2}\langle A,B\rangle)$, bounded below by $c_p(n,\Omega)$ via vector $p$-convexity.
4. **$p=1$.** A local coarea deficit inequality at unit scale, proved by contradiction: in the limit, a three-term identity with nonnegative integrands forces radial symmetry, which is incompatible with the excluded cap near the companion point. Summation over Whitney cubes gives $c_1(s,\Omega)\ge s-n+\varepsilon_0$.
5. **Converse.** On shells with $R_k/r_k\to\infty$, radial test functions $|x-x_k|^\alpha h_k(\log(|x-x_k|/a_k))$ have Rayleigh quotients tending to $\alpha^p$.

## Scope

Formalized in Lean (namespace `AvkhadievWeightedHardyThreshold`). Geometric statements hold in any real inner product space `E` with `1 < Module.rank ℝ E`; `c_p(s, Ω)` is defined on `EuclideanSpace ℝ (Fin n)`.

| Declarations | Statement |
|---|---|
| `hardyConst`, `hardyConst_nonneg`, `le_hardyConst`, `hardyConst_mul_le` | Sharp constant of a Rayleigh family and its basic properties. |
| `TestFn`, `bdist`, `hardyNum`, `hardyDen`, `weightedHardyConst`, `weightedHardyConst_nonneg` | $C^1_0(\Omega)$, $\rho$, the two weighted integrals and $c_p(s,\Omega)$. |
| `shell`, `IsSeparatingShell`, `shellModulus`, `maxModulus`, `ratio_le_exp_of_separating`, `modulus_gt_of_ratio` | Separating shells (with $\infty$ encoded by unboundedness of $\Omega$), $M_0(\Omega)\in[0,\infty]$, and $R/r\le e^{2\pi M_0}$ for separating shells. |
| `frontier_meets_of_preconnected`, `isConnected_shell`, `ray_mem_ball`, `far_frontier_point`, `exists_frontier_in_shell` | Connected sets crossing $\partial\Omega$; shells are connected; the far boundary point of a bounded domain. |
| `boundary_companion`, `cantor_step` | Lemma 1(2) and the inductive step of the Cantor construction (Lemma 2). |
| `cantor_nested`, `cantor_separated`, `frostmanExponent`, `frostmanExponent_bounds`, `frostman_base`, `pow_rpow_comm`, `frostman_scale`, `frostman_bound` | Nesting and separation of the Cantor balls; $(6\lambda)^Q=2$; the Frostman bound. |
| `rieszConst`, `riesz_series`, `whitney_series`, `unitBallVolume`, `overlapConst`, `cStar`, `cStar_pos` | The Riesz series (5.2), the Whitney series and $c_*(n,\lambda)>0$. |
| `holder_upgrade`, `holder_upgrade_const` | $c_p(s)\ge(c_1(s)/p)^p$ from the Hölder bound. |
| `convexPotential`, `affine_le_convexPotential`, `convexOn_convexPotential`, `divergence_identity` | $\Phi$ is convex; the pointwise divergence computation behind (6.1). |
| `p_convexity_tangent`, `p_convexity_two` | Lemma 4: tangent inequality ($p\ge1$) and the exact $p=2$ case. |
| `ground_state_pointwise`, `ground_state_lower`, `excess_of_pointwise`, `strict_excess_of_pointwise`, `excess_of_holder_bound`, `excess_lt_two` | Theorem 2: pointwise identity, (6.3), and the excess bounds for $p\ge2$ and $1<p<2$ for abstract Rayleigh families. |
| `p_one_case_split`, `cap_exclusion`, `rigidity_integrands_nonneg`, `quarter_ball_in_annulus` | Theorem 3 and Lemma 6: the final case split, cap exclusion, signs in (7.7), $B_{1/4}(e_n)\subset\{3/4<\lvert x\rvert<5/4\}$. |
| `shell_distance_lower`, `shell_infDist_bounds`, `shell_middle_radii`, `radial_test_hasDerivAt`, `converse_bound_tendsto`, `eq_of_lower_of_tendsto` | Theorem 4: $(1-\delta_k)\lvert x-x_k\rvert\le\rho\le\lvert x-x_k\rvert$, the middle radii, the radial derivative, and the limit of the Rayleigh bound. |
| `characterization_of_components` | The equivalences of the Main Theorem from Theorems 1–4. |

Proved in `paper.tex` only: the Whitney decomposition and the measure-theoretic construction of the Frostman measure; ray integration and the Tonelli/coarea steps; the mollification limits and the distributional Laplacian $\nu=\Delta\Phi$ in (6.1) and Lemma 5; the $p>2$ and $1<p<2$ cases of Lemma 4; the $BV$ compactness, Hausdorff convergence and rigidity argument of Lemma 6; the integral form of the shell test-function estimates.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks Lemma 4 on grids and random vectors, explicit Cantor trees with the Frostman and Riesz bounds, the $p=2$ ground-state identity with singular and absolutely continuous $\Delta\Phi$, convergence of the shell quotients to $((s-n)/p)^p$, the excess on $\mathbb R^3\setminus[0,\infty)e_1$, cap exclusion, the explicit constants, and the formalized identities on random inputs.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
