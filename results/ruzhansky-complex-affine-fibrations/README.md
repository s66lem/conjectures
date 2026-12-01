# Ruzhansky: essential singularities of affine fibrations

## Status

- **Problem:** M. Ruzhansky, *An open problem in complex analytic geometry arising in harmonic analysis*, [arXiv:0711.0605v1](https://arxiv.org/abs/0711.0605) (Math. Model. Nat. Phenom. 8 (2013) 230–236; catalog ID `ARXM-30178`). For holomorphic $\Gamma:\Omega\to\mathbb C^n$ with generic Jacobian rank $k\in[1,n-1]$ (A1) whose level sets through points of maximal rank are affine $(n-k)$-planes (A2), the paper conjectures that the set $\Omega_{\mathrm{sing}}$ of essential singularities of $\xi\mapsto\ker D\Gamma(\xi)$ is a union of affine spaces when $\Gamma=\nabla\psi$, asks whether $\dim\Omega_{\mathrm{sing}}=n-2$ is necessary and whether the affine spaces are $(n-2)$-dimensional, and states (Theorem 1) $\max\{k-1,n-k+1\}\le\dim_\xi\Omega_{\mathrm{sing}}\le n-2$.
- **Outcome:** The conjecture holds for every $\Gamma$ satisfying (A1)–(A2), with affine pieces of dimension $n-k$ (Theorem A). The lower bound $k-1$ of Theorem 1 is false for all even $n\ge6$; the corrected bound is $\lceil n-k+\frac{k-1}{n-k+1}\rceil\le\dim\Omega_{\mathrm{sing}}\le n-2$ (Theorem B), attained for every $n$ when $k=n-1$. Both questions have negative answers (Theorem C, Corollary). For $n=4$ every component is an affine $2$-plane.
- **Lean 4 formalization:** [`lean/Conjectures/RuzhanskyComplexAffineFibrations.lean`](../../lean/Conjectures/RuzhanskyComplexAffineFibrations.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the arithmetic and linear-algebra parts and the explicit counterexamples; see the coverage section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $f=n-k$, let $S_0$ be an irreducible component of $\Omega_{\mathrm{sing}}$ and $d=\dim S_0$. For $\xi\in\Omega$, $V\in\mathbb G_f(\mathbb C^n)$ let $A_{\xi,V}$ be the component of $(\xi+V)\cap\Omega$ through $\xi$.

**Theorem A.** There is an irreducible $(n-1)$-dimensional analytic set $E_0$ in the closure $\mathcal C$ of the graph of the kernel map with $\pi_1(E_0)=S_0$ and $A_{\xi,V}\subset S_0$ for all $(\xi,V)\in E_0$. So $S_0$ is a union of pieces of affine $(n-k)$-planes, with at least an $(n-1-d)$-dimensional family through each point. No gradient assumption is needed.

**Theorem B.** $\lceil f+\frac{k-1}{f+1}\rceil\le d\le n-2$, i.e. $(f+1)d\ge f^2+n-1$; this implies $d\ge n-k+1$ and recovers $\Omega_{\mathrm{sing}}=\emptyset$ for $n\le3$ or $k\le2$. If $(f+1)d=f^2+n-1$, then $S_0$ is a piece of one affine $d$-plane. For $n=4$ every component is a piece of an affine $2$-plane.

**Theorem C.** For $m\ge1$, $r\ge0$, $m+r\ge2$, $n=2m+r+2$, coordinates $(x,y,z,w,s)\in\mathbb C\times\mathbb C^m\times\mathbb C\times\mathbb C^m\times\mathbb C^r$,
$u=z-\sum y_jw_j+\sum s_l^2$ and $\psi_{m,r}=x\sum y_j^2+u^2$: $\nabla\psi_{m,r}$ satisfies (A1) with $k=n-1$, $\Omega_k=\{u\ne0\}$, (A2) globally with level sets $\xi+\mathbb C v(\xi)$, $v=(u,0,\sum y_j^2,y,0)$, and $\Omega_{\mathrm{sing}}=\{y=0,\ z+\sum s_l^2=0\}$ of dimension $m+r+1$.

**Corollary.**
1. $r=0$, $m\ge2$: $\dim\Omega_{\mathrm{sing}}=m+1=n/2<2m=k-1=n-2$. Theorem 1's bound $k-1$ fails ($n=6$: $3<4$), and Theorem B is attained.
2. Every $d\in[\lceil n/2\rceil,n-2]$ occurs for $k=n-1$, $n\ge4$; adding dummy variables gives failures of $d\ge k-1$ for all $k\ge5$, $k+1\le n\le\lfloor(3k-3)/2\rfloor$.
3. $m=r=1$ ($n=5$): $\Omega_{\mathrm{sing}}=\{x_2=0,\ x_3+x_5^2=0\}$ is smooth, irreducible, $3$-dimensional, and its affine subspaces have dimension at most $2$; so it is not a finite union of affine spaces and contains no affine $(n-2)$-space.

**Theorem D.** Replacing $\sum s_l^2$ by $\sum e^{s_l}$ on $\mathbb C^{2m+2}\times\{|\mathrm{Im}\,s_l|<\pi/2\}$ gives $\dim\Omega_{\mathrm{sing}}=m+r+1$ while affine pieces in $\Omega_{\mathrm{sing}}$ have dimension at most $m+1$.

The seven-dimensional example of the paper prints kernel vectors with the third and fourth coordinates interchanged; the corrected vectors and the quadric singular sets are checked in `verify.py`.

## Proof outline

1. Locally the kernel map is $[g_0:\dots:g_N]$ with coprime holomorphic $g_I$ (Plücker minors divided by their gcd). On a chart $\{\zeta_{I_0}\ne0\}$ of the graph closure $\mathcal C$, all $g_I\circ\pi_1$ are multiples of $g_{I_0}\circ\pi_1$, so $\pi_1^{-1}(\{g=0\})$ is a hypersurface: pure of dimension $n-1$. The fibre-dimension inequality then shows $\Omega_{\mathrm{sing}}=\{g=0\}$ locally, and Remmert's proper mapping theorem gives a component $E_0$ over each $S_0$.
2. Limits of affine leaves are affine leaves of $\mathcal C$; over $\Omega_{\mathrm{sing}}$ they avoid $\Omega_k$ (two limit directions would put two planes in one level set); $E_0$ is a component of $\pi_1^{-1}(\Omega\setminus\Omega_k)$, so the identity theorem traps each leaf in $E_0$.
3. At a smooth point the fibre of $E_0$ sits in $\mathbb G_f(T_\xi S_0)$, giving $n-1-d\le f(d-f)$; equality makes the fibre the whole Grassmannian, which fills $\xi+T_\xi S_0$.
4. For $\psi_{m,r}$: explicit kernel on $\{u\ne0\}$, an explicit $(m+r)$-dimensional kernel on $\{u=0\}$, exact inversion of $\nabla\psi$, and two curves $\xi_0+\varepsilon(0,b,\alpha,0,0)$ with non-proportional limit lines.

## Lean coverage

| Declaration | Statement |
|---|---|
| `lowerBound`, `grassmann_count_iff`, `lowerBound_le_iff`, `lowerBound_eq_iff`, `ceil_lowerBound_le_iff` | $f+\frac{k-1}{f+1}$ and the equivalence of $n-1-d\le f(d-f)$ with $(f+1)d\ge f^2+n-1$, exact over $\mathbb Q$ and with ceiling over $\mathbb Z$. |
| `sharp_bound_of_fiber_count`, `fiber_succ_le_of_lowerBound_le`, `fiber_fills_of_equality` | Theorem B(1) from the two fibre inequalities; it implies $d\ge n-k+1$ for $k\ge2$; equality forces fibre dimension $=f(d-f)$. |
| `corollary1`, `corollary1_small_n`, `range_nonempty_iff`, `lowerBound_n4`, `n4_unique` | Emptiness for $k\le2$ or $n\le3$; the range is nonempty iff $k\ge3$; $n=4$ pins $d=2$ with exact equality. |
| `family_equality`, `family_beats_theorem1`, `realization`, `theorem1_failure_range` | Parameter arithmetic of the Corollary. |
| `exists_between_finrank`, `exists_plane_through`, `affine_fill`, `grassmannChart_finrank` | Every $w\in T$ lies in an $f$-dimensional $V\le T$; if $\xi+V\subset S$ for all such $V$ then $\xi+T\subset S$; $\dim\mathrm{Hom}(\mathbb C^f,\mathbb C^e)=fe$. |
| `psi`, `Gam`, `hasFDerivAt_psi`, `Jac`, `hasFDerivAt_Gam`, `fderiv_Gam` | $\psi_{m,r}$ on $\mathbb C^{2m+r+2}$; `Gam` is its gradient and `Jac` the derivative of `Gam` (genuine `HasFDerivAt`). |
| `jac_kerVec`, `jac_ker_iff`, `ker_eq_span`, `jacRank_of_ne`, `jacRank_add_le_of_eq_zero`, `jacRank_le`, `jacRank_eq_iff`, `exists_uf_ne` | Kernel $=\mathbb C v$ and rank $n-1$ on $\{u\ne0\}$; rank $\le m+2$ on $\{u=0\}$; (A1) with $k=n-1$ and $\Omega_k=\{u\ne0\}$. |
| `level_set_iff` | Global (A2): $\nabla\psi(\eta)=\nabla\psi(\xi)\iff\eta\in\xi+\mathbb C v(\xi)$ when $u(\xi)\ne0$. |
| `sing`, `mem_sing_iff`, `kerVec_eq_zero_iff`, `curve`, `uf_curve`, `kerVec_curve`, `limDir_not_proportional` | $\{v=0\}=\{y=0,\ z+\sum s_l^2=0\}$; along the curves, $v=\varepsilon(\ell_\alpha+\varepsilon\,\cdot)$ and $u=\varepsilon(\alpha-b\cdot w)$; limits for $\alpha\ne\alpha'$ are not proportional. |
| `flatMap`, `flat_finrank`, `sing_eq_flat_r0`, `theorem1_counterexample` | For $r=0$, $\{v=0\}$ is an $(m+1)$-dimensional linear space; the bundled counterexample to Theorem 1 for $m\ge2$. |
| `parabola_no_line`, `affine_in_sing_r1`, `finrank_affine_in_sing_r1` | For $r=1$, affine subspaces of $\{v=0\}$ have dimension $\le m+1$. |
| `exp_re_pos`, `exp_injOn_strip`, `sum_exp_ne_zero` | $\mathrm{Re}\,e^s>0$ and injectivity of $e^s$ on $|\mathrm{Im}\,s|<\pi/2$; nonempty sums of such exponentials are nonzero. |

Not formalized (proved in `paper.tex`): analyticity of the graph closure, local representation by coprime Plücker coordinates, purity of $\pi_1^{-1}(\Omega_{\mathrm{sing}})$, $\Omega_{\mathrm{sing}}$ analytic with $\dim\le n-2$, the dominating component (Remmert proper mapping), Theorem A, and Theorem B as statements about analytic sets (fibre-dimension inequality; the Grassmannian as an irreducible manifold of dimension $f(d-f)$, of which only the chart dimension is in Lean); the step from two non-proportional limit lines to non-extendibility in $\mathbb G_f$ and to $\Omega_{\mathrm{sing}}=\{v=0\}$; the direct-sum constructions of the Corollary; the exponential family's kernel, level sets and affine bound (linear independence of exponentials); the seven-dimensional example (checked in `verify.py`).

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks, in exact arithmetic over $\mathbb Q$, the kernel identity, fibre invariance, block congruence and $\det H_{-x,-x}=(-1)^m2^{2m+2r+1}u^{2m+r}$, the rank drop and level-set inversion, and the limit curves for $(m,r)\in\{(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)\}$; the second level-set branch of $\psi_{1,0}$ on $\mathbb C^4$ (excluded on $\mathrm{Re}\,x>0$); the parabola; the exponential family in a differential polynomial ring; the seven-dimensional example; and the arithmetic of Theorem B for $n\le30$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

A literature check (arXiv, MathOverflow, the problem catalog and its open pull requests; November 2026) found no resolution of the conjecture, no erratum for Theorem 1, and no competing solution for `ARXM-30178`. The only follow-up on the fibration framework found is F. Nicola, arXiv:0805.4122, which does not address the structure of $\Omega_{\mathrm{sing}}$.
