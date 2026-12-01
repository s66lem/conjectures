# Zaidenberg: contractible zero fibre, non-isotrivial polynomial

## Status

- **Problem:** *Open problems on open algebraic varieties* (Montreal 1994 problems), [arXiv:alg-geom/9506006v1](https://arxiv.org/abs/alg-geom/9506006), Section 2.2 (M. Zaidenberg), p. 17; catalog ID `ARXM-30040`. If $p\in\mathbb C[x_1,\dots,x_n]$ has contractible zero fibre, is $p$ isotrivial, i.e. are its generic fibres pairwise isomorphic?
- **Outcome:** No. For $p=x^2y+z^2+t^3+x(1+t)$ on $\mathbb C^4$ every fibre is smooth and irreducible, $X_0$ is contractible and is the only contractible fibre, and each algebraic isomorphism class of nonzero fibres contains at most countably many fibres. Every nonempty Zariski-open set of parameters therefore contains uncountably many pairwise non-isomorphic fibres (abstract isomorphism, hence also ambient equivalence).
- **Lean 4 formalization:** [`lean/Conjectures/ZaidenbergContractibleFiber.lean`](../../lean/Conjectures/ZaidenbergContractibleFiber.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the algebraic and local-analytic steps; see the scope section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Write $X_c=p^{-1}(c)$, $D_c=X_c\cap\{x=0\}$, $U_c=X_c\setminus D_c$, $C_c=\{z^2+t^3=c\}$.

1. The gradient $(2xy+1+t,\ x^2,\ 2z,\ 3t^2+x)$ vanishes nowhere; with $m=2xy+t$ and $R=40t^3y^2+80t^2xy^3+80tx^2y^4+32x^3y^5$,
   $9=9(1-m+m^2-m^3+m^4)p_x-(t+10xy+9R)p_y-(t+10xy)(3t^2-x)p_t$.
2. $U_c\cong\mathbb C^*\times\mathbb C^2$ and $D_c\cong\mathbb C\times C_c$.
3. $X_0$ is contractible.
4. For $c\ne0$, $H_3(X_c;\mathbb Z)\cong H_1(C_c;\mathbb Z)\cong\mathbb Z^2$, and the period functional of the Gelfand–Leray form $\Omega_c$ is $-2\pi i$ times integration of $(1+t)\,dt/2z$.
5. With $c=s^6$ and $C_1\cong C_c$ by $(Z,T)\mapsto(s^3Z,s^2T)$, the period line is $[P_\alpha+s^2P_\beta]$ for the periods of $\alpha=dT/2Z$, $\beta=T\,dT/2Z$, which are linearly independent. Since $\mathcal O(X_c)^*=\mathbb C^*$, an isomorphism of fibres preserves this line up to $\mathrm{GL}_2(\mathbb Z)$, so each class is countable.

All curves $C_c$ ($c\ne0$) have $j=0$; the fibres differ through the position of the differential $(1+t)\,dt/2z$, not through the curve.

## Proof outline

- Smoothness: certificate in item 1. Irreducibility: $p-c$ is primitive and linear in $y$ over $\mathbb C[x,z,t]$.
- Contractibility: Thom isomorphisms for $D_0\setminus L\cong\mathbb C\times\mathbb C^*$ and the line $L=\{x=z=t=0\}$; the cusp link $|u|^6+|u|^4=\varepsilon^2$ is one circle, so $H_4(X,X')\to H_3(X',U)$ is an isomorphism; then $\tilde H_*(X_0)=0$, $\pi_1(X_0)=1$, Hurewicz and Whitehead.
- Periods: lift a loop in $C_c$ to the chain $(x,0,Z(x),t)$, $|x|\le\delta$, close it in $U_c$, and apply Stokes with $\eta=-zx^{-2}dx\wedge dt$ and the residue $\oint -Z(x)x^{-2}dx=2\pi i(1+t)/2z$.
- Independence: at infinity of $C_1$, $\alpha=-du/(1-3V^2)$ and $\beta$ has a double pole with zero residue ($V$ odd); a vanishing-period combination would give a meromorphic differential with one simple pole, contradicting the residue theorem.

## Scope

**Formalized in Lean** (public declarations by part):

| Part | Declarations | Content |
|---|---|---|
| Smoothness | `dp_apply`, `hasStrictFDerivAt_p`, `grad_ne_zero`, `exists_dp_ne_zero`, `range_dp`, `finrank_ker_dp`, `fiber_chart`, `eval_pPoly`, `pderiv_pPoly`, `gradIdeal_eq_top` | Strict derivative, surjectivity everywhere, implicit-function chart with 3-dimensional tangent space; the gradient ideal of `pPoly` in $\mathbb C[x,y,z,t]$ is the unit ideal. |
| Fibre decomposition | `uHomeo`, `dHomeo` | $U_c\cong\mathbb C^*\times\mathbb C^2$, $D_c\cong\mathbb C\times C_c$ as homeomorphisms. |
| Cusp | `cusp_mem`, `cusp_injective`, `cusp_surjective`, `cusp_inv`, `link_radius`, `link_eq_sphere` | Bijective parametrization of $C_0$ and the link circle. |
| Curves $C_c$ | `curve_grad_ne_zero`, `branch_simple`, `W_equation_iff`, `W_disc`, `W_isElliptic`, `W_nonsingular`, `W_c4`, `W_j`, `scaleEquiv`, `pullback_integrand` | Smoothness, Weierstrass model with $\Delta=-432c^2$, $j=0$, scaling and pullback $s^{-1}\alpha+s\beta$. |
| Periods | `lift_deriv`, `exists_lift`, `fiber_residue`, `period_integrand` | Holomorphic lifts into $X_c\cap\{y=0\}$ and the fibrewise residue via Cauchy's formula. |
| Infinity of $C_1$ | `chart_unique`, `chart_odd`, `alpha_at_infinity`, `beta_coeff_even`, `circleIntegral_eq_zero_of_even` | Local expansions of $\alpha,\beta$ and zero residue of $\beta$. |
| Non-isotriviality | `period_line_inj`, `periodVec_ne_zero`, `countable_class`, `exists_sixth_root`, `uncountable_of_cofinite`, `uncountably_many_classes` | From period invariance and independence of $P_\alpha,P_\beta$ to an uncountable pairwise non-isomorphic family in every cofinite set. |
| $n\ge4$ | `restr_surjective`, `hasStrictFDerivAt_pn`, `range_dpn`, `pn_fiber_chart` | $p(x_1,\dots,x_4)$ on $\mathbb C^n$ has smooth fibres. |

**Proved in `paper.tex` only:** irreducibility of the fibres; contractibility of $X_0$; $H_3(X_c)\cong H_1(C_c)\cong\mathbb Z^2$ and genus one of $\overline{C_c}$; regularity of $\Omega_c$ and $\mathcal O(X_c)^*=\mathbb C^*$; invariance of the projective period functional under isomorphisms (the hypothesis `hR` of `uncountably_many_classes`); the chain $T-B$ and Stokes step identifying periods with fibrewise residues; linear independence of $P_\alpha,P_\beta$ (residue theorem on $\overline{C_1}$).

**Not claimed:** for $n\ge5$, $p(x_1,\dots,x_4)$ has smooth fibres $X_c\times\mathbb C^{n-4}$, contractible zero fibre and non-contractible other fibres, but pairwise non-isomorphism of $X_c\times\mathbb C^{n-4}$ is a cancellation question not settled here. The $n=4$ example answers the question as posed.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the gradient identities and the unit-ideal certificate, the cusp parametrization and link radius, the residue coefficient of the lift, the scaling $c=s^6$ and the pullback $s^{-1}\alpha+s\beta$, the cubic's branch points and expansion at infinity (including $\alpha=-du/(1-3v^2)$ and the zero residue of $\beta$), the factorization behind `chart_unique`, and the Weierstrass discriminant.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

A literature check (arXiv API, Crossref, zbMATH, Semantic Scholar citations of the problem list, MathOverflow, the authors' publication pages, GitHub, and the problem catalog's pull requests; November 2026) found no resolution of the question. Kaliman–Zaidenberg (arXiv:math/9801076) and Dubouloz–Moser-Jauslin–Poloni (arXiv:1309.7363, arXiv:0903.4278) study the class $x^dy+r_0(z,t)+xg=0$ containing $X_0$, but compare different polynomials or fix the cusp and vary $g$, rather than the fibres of one polynomial.
