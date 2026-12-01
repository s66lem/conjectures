# Jelisiejew: the smoothability defect of finite schemes

## Status

- **Problem:** J. Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around*, [arXiv:2307.08777v2](https://arxiv.org/abs/2307.08777), Section 2.9, Problem XXXV (catalog ID `ARXM-30168`): for finite $\Gamma\subseteq\mathbb A^n$ let $\delta(\Gamma)$ be the least $\deg\Gamma'-\deg\Gamma$ over finite smoothable $\Gamma'\supseteq\Gamma$. How does $\delta$ behave, and can $\delta(\Gamma)>\deg\Gamma$?
- **Outcome:** **Yes**, over every algebraically closed field of every characteristic: for every $d\ge25$ there are local schemes of degree $d$ with $\delta>\deg$, and Gorenstein ones for every even $d\ge48$. Structural properties of $\delta$ and growth rates are also established (below).
- **Lean 4 formalization:** [`lean/Conjectures/JelisiejewSmoothabilityDefect.lean`](../../lean/Conjectures/JelisiejewSmoothabilityDefect.lean) (Lean `v4.33.1` + Mathlib; 45 public theorems, each depending only on `propext`, `Classical.choice`, `Quot.sound`). It covers the algebraic and arithmetic steps; see the coverage section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Results

Notation: $R=k[x_1,\dots,x_n]$, $\mathfrak m=(x_1,\dots,x_n)$, $S_s=\binom{n+s-1}{n-1}$, $T_{s-1}=\binom{n+s-1}{n}$, $\sigma(\Gamma)=\deg\Gamma+\delta(\Gamma)$. $\mathcal V_{n,s,r}$ is the Grassmannian of codimension-$r$ subspaces $L\subseteq\mathfrak m^s/\mathfrak m^{s+1}$, and $\Gamma_L=V(\mathfrak m^{s+1}+L)$ has degree $d=T_{s-1}+r$.

**Theorem A.** $\delta$ depends only on $\mathcal O(\Gamma)$; it is additive over connected components, and for local $\Gamma$ the minimum is attained by a punctual smoothable scheme; $\sigma(\Gamma_1\times\Gamma_2)\le\sigma(\Gamma_1)\sigma(\Gamma_2)$, so $\lim_m\sigma(\Gamma^{\times m})^{1/m}$ exists; $\{\delta\le\delta_0\}$ is closed in $\mathrm{Hilb}_d(\mathbb A^n,0)$; $V(\mathfrak m^{s+1})$ is smoothable, giving $\delta(\Gamma)\le\binom{n+s}{n}-d$ when $\mathfrak m_A^{s+1}=0$, $\delta(\Gamma)\le\binom dn-d<2^d$ in embedding dimension $n$, and $\delta(\Gamma)\le\binom d2$ when $\mathfrak m_A^3=0$.

**Theorem B.** With $\Delta(n,s,r)=r(S_s-r)-n(T_{s-1}+r-1)+1$, a general $L\in\mathcal V_{n,s,r}$ satisfies $\lceil\Delta/(n+r)\rceil\le\delta(\Gamma_L)\le S_s-r$.

- **B1.** $\delta>\deg$ for some local $\Gamma$ of each degree $d\ge25$ (with $\mathfrak m^3=0$); at $d=25$: $\mathcal V_{14,2,10}$ gives $\delta\ge26$, $\mathcal V_{15,2,9}$ and $\mathcal V_{16,2,8}$ give $\delta\ge27$. No $(n,s,r)$ with $d\le24$ gives $\lceil\Delta/(n+r)\rceil>d$.
- **B2.** For $\mathfrak m^3=0$ the maximal defect in degree $d\ge25$ lies between $\frac2{27}d^2-d$ and $\binom d2$.
- **B3.** $\delta\equiv0$ on $\mathbb A^1,\mathbb A^2$. For $n\ge3$, $s\ge2$, $r=\lfloor\sqrt{(s+n)S_s}\rfloor$: a general $L\in\mathcal V_{n,s,r}$ satisfies $S_s-2\sqrt{(s+n)S_s}<\delta(\Gamma_L)\le S_s-r$, and $\delta/(\deg)^{1-1/n}\to n(n!)^{-1/n}$.

**Theorem C.** For $n\ge10$, a general compressed Gorenstein $A_F$ of Hilbert function $(1,n,n,1)$ and degree $d=2n+2$ has $\delta\ge\lceil(\binom{n+2}3-n(2n+1))/(n+1)\rceil\ge d^2/24-d+17/6-2/d$; this exceeds $d$ for $n\ge23$ ($\delta\ge51>48$ at $n=23$).

## Proof outline

1. A smoothable scheme has a smoothing over a complete DVR whose generic fibre is split. Perturbing one coordinate by $t\cdot c$ makes it separate the $N$ generic points, so its image in $\mathbb A^n$ is again a smoothing; this gives ambient independence. Hensel decomposition gives additivity, tensor products give submultiplicativity, and properness of punctual Hilbert schemes gives closedness.
2. The $t$-scaled simplex grid $\{(tc_{a_1},\dots,tc_{a_n}):\sum a_i\le s\}$ degenerates flatly to $V(\mathfrak m^{s+1})$: the polynomials $\prod_i\prod_{r<e_i}(x_i-tc_r)$, $|e|=s+1$, vanish on the grid and specialize to $x^e$.
3. Punctual smoothable schemes of degree $N\ge2$ form a family of dimension at most $n(N-1)-1$ (translates are a proper closed subset of the $nN$-dimensional smoothable component). The incidence correspondence with $\mathcal V_{n,s,r}$ has fibres of dimension at most $r\delta$, so for small $\delta$ it cannot dominate $\mathcal V_{n,s,r}$, of dimension $r(S_s-r)$.
4. For Gorenstein cubics, apolarity turns $I_0\subseteq\mathrm{Ann}(F)$ into a linear condition $\lambda_F(I_0)=0$, and the fibre is the open subset $\mathbb P(E)\cap U_{\mathrm{comp}}$ of a projective space of dimension at most $\delta$.

## Lean coverage

| Declaration | Statement |
|---|---|
| `colen_add_dimTop`, `mul_colen`, `colen_two`, `dimTop_two`, `choose_two_mul`, `choose_three_mul` | $T_{s-1}+S_s=\binom{n+s}n$, $nT_{s-1}=sS_s$, and the $s=2$ values. |
| `Delta`, `lb`, `dimCount`, `dimCount_lt`, `dimCount_ge`, `Delta_le_lb_mul`, `div_le_lb`, `envelope_gap` | Theorem B count: for every $0\le j<\lceil\Delta/(n+r)\rceil$, $n(d+j-1)-1+rj<r(S_s-r)$; the bound is the best this count gives; upper bound $S_s-r$. |
| `exceeds_degree`, `witness_25`, `quadratic_lower_bound`, `quadratic_all_degrees`, `fixed_dim_bound` | Corollaries B1, B2 (both forms), and the non-asymptotic B3 inequality. |
| `cube_zero_envelope`, `envelope_lt_two_pow`, `socle_degree_le` | Arithmetic of Theorem A(5). |
| `DeltaGor`, `lbGor`, `gorenstein_dimCount_lt`, `gorenstein_formula`, `gorenstein_exceeds_degree`, `lbGor_23` | Theorem C count, closed form in $d$, $\delta>d$ for $n\ge23$. |
| `fiber_codim_bound`, `gorenstein_socle_bound` | Linear algebra of the fibre bounds (Lemmas 3.2, 4.2). |
| `apolarAnn`, `le_apolarAnn_iff`, `lamCubes`, `catalecticant_linearIndependent` | $I\subseteq\mathrm{Ann}(F)\iff\lambda_F(I)=0$; $\mathrm{rank}\,C_1(\sum y_i^{[3]})=n$ over every field. |
| `adjoin_eq_top_of_injective`, `exists_perturb_injective`, `exists_generator` | Separating step of ambient independence (Lagrange interpolation, perturbation over an infinite field). |
| `hull_growth_limit` | Fekete limit for a submultiplicative $\sigma\ge1$, with limit $\ge d$ when $\sigma(m)\ge d^m$. |
| `gridPoint`, `scaledGen`, `gridIdeal`, `flatLimit`, `scaledGen_eval`, `scaledGen_specialize`, `prod_X_pow_mem_flatLimit`, `maxIdeal_pow_le_flatLimit`, `gridPoint_injective` | Monomial envelope: $\mathfrak m^{s+1}$ lies in the $t=0$ specialization of the grid ideal over $k[t]$; grid points are distinct. |

Not formalized (proved in `paper.tex`): Hilbert schemes, the smoothable component and the definition of $\delta$; the split complete-DVR smoothing; freeness of the image module and the remaining steps of ambient independence, additivity and submultiplicativity; flatness of the grid degeneration (needed for $I_0=\mathfrak m^{s+1}$); semicontinuity; the dimension bound for punctual smoothable schemes; closedness of incidence loci and the theorem on dimension of fibres; Fogarty's theorem; and the asymptotic limit in B3.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the simplex-grid evaluation rank over $\mathbb Q,\mathbb F_5,\mathbb F_7,\mathbb F_{11}$ and vanishing of the shifted generators; catalecticant rank over $\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5$ and the apolarity criterion on test ideals; the Theorem B count on a grid, minimality of $d=25$, the cubic identities of B1 for $25\le d\le 1824$, B2 for $d<2000$, B3 for $n\le7$; and the Theorem C bounds for $n<300$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

A literature check (arXiv versions of 2307.08777, the problem catalog, general web and code search; November 2026) found no result on the smoothability defect. Version 2 of the source marks seven other problems as solved and keeps Problem XXXV open.
