# Alpan–Goncharov Problem 9: comb-domain counterexamples

## Status

- **Problem:** G. Alpan and A. Goncharov, *Some open problems concerning orthogonal polynomials on fractals and related questions*, Dolomites Res. Notes Approx. 10 (2017) ([arXiv:1612.00862](https://arxiv.org/abs/1612.00862)), Problem 9: if $K\subset\mathbb R$ is regular, non-polar and compact with $\mu_K([\alpha,c])\in\mathbb Q$ for all $c\in\mathbb R\setminus K$ ($\alpha=\min K$), is $K$ a polynomial generalized Julia set? Is $K=\bigcap_n F_n^{-1}([-1,1])$ for admissible $f_n$, $F_n=f_n\circ\dots\circ f_1$, with decreasing $F_n^{-1}([-1,1])$?
- **Outcome:** both answers are negative. The counterexamples contain intervals; for totally disconnected $K$, and for decreasing $T$-sets not given by compositions, the questions remain open.
- **Lean 4 formalization:** [`lean/Conjectures/AlpanGoncharovCombDomain.lean`](../../lean/Conjectures/AlpanGoncharovCombDomain.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the finite-dimensional steps listed under Scope; the topological and potential-theoretic steps are proved in the paper only.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $\mathrm{Acc}(X)$ be the set of points of a compact $X\subset\mathbb C$ every neighbourhood of which meets infinitely many components of $X$.

**Theorem 1.** If $K=J_{(f_n)}\subset\mathbb R$ is compact for polynomials $f_n$ of degree $\ge2$, then $\mathrm{Acc}(K)$ is empty or infinite.

**Theorem 2.** Let $f_n$ be admissible, $F_n=f_n\circ\dots\circ f_1$, $E_n$ decreasing with intersection $K$. If $E_n=\{z\in\mathbb C:F_n(z)\in[-1,1]\}$, then $\mathrm{Acc}(K)$ is empty or infinite. If $E_n=\{x\in\mathbb R:F_n(x)\in[-1,1]\}$ and $\mathrm{Acc}(K)=\{x_*\}$, then $\deg f_1=2$ and $2x_*-K=K$.

**Theorem 3.** Let $q_k=(2^k-1)/2^{k+1}$, $h_k>0$, $h_k\to0$, and $\Omega$ the half-strip $\{0<\mathrm{Re}\,w<\pi,\ \mathrm{Im}\,w>0\}$ minus the slits $\{\pi q_k+it:0<t\le h_k\}$. For the conformal map $\Theta:\mathbb C_+\to\Omega$ with $\Theta(\infty)=\infty$, the set $K=\{x:\mathrm{Im}\,\Theta(x)=0\}=[x_*,\beta]\cup\bigcup_k[a_k,b_k]$ is regular and non-polar, $g_{\mathbb C\setminus K}=\mathrm{Im}\,\Theta$, $\mu_K([\alpha,c])=q_k$ on the $k$-th gap, $\mathrm{Acc}(K)=\{x_*\}$ and $2x_*-K\ne K$. Distinct $(h_k)$ give affinely inequivalent sets.

## Proof outline

1. $P^{-1}(C)$ has at most $\deg P$ components for compact connected $C$; hence $\mathrm{Acc}(P^{-1}(Y))=P^{-1}(\mathrm{Acc}(Y))$.
2. $J_{(f_n)}=F_n^{-1}(J_{(f_{n+1},\dots)})$. If $1\le|\mathrm{Acc}(K)|=m$ and $\deg F_n>2m$, the Riemann–Hurwitz count forces $\mathrm{Acc}(J_{(f_{n+1},\dots)})$ to be one point and a local degree $e\ge3$ at some $x_0\in\mathrm{Acc}(K)$.
3. Of the $e$ local preimages of nearby points of the shifted Julia set, one has $|\mathrm{Im}|\ge c\,r\sin(2\pi/e)/2-Mr^2>0$, contradicting $K\subset\mathbb R$.
4. Fibres of admissible polynomials over $[-1,1]$ are real, so decreasing composed preimages are $F_n^{-1}(L_n)$ with compact $L_n$ and step 2–3 applies. With real preimages, $K=f_1^{-1}(L)$ and a single accumulation point forces $f_1=a(z-x_*)^2+y_*$.
5. Carathéodory and prime ends give the boundary decomposition of the comb; reflection gives the Green's function; $\Theta=\pi+i\bigl(\int\log(z-t)\,d\mu_K+\gamma\bigr)$ gives $\mathrm{Re}\,\Theta(c)=\pi\mu_K([\alpha,c])$ off $K$.

## Scope

Formalized in Lean:

| Declaration | Statement |
|---|---|
| `localDegree`, `preimageFinset`, `mem_preimageFinset` | $e_P(z)$ as the root multiplicity of $z$ in $P-P(z)$; $P^{-1}(S)$ for finite $S$, with $z\in P^{-1}(S)\iff P(z)\in S$. |
| `sum_count_le_card_multiset`, `sum_localDegree_fiber`, `sum_localDegree_preimage`, `sum_localDegree_sub_one_le` | $\sum_{P(z)=w}e_P(z)=\deg P$, $\sum_{P^{-1}(S)}e_P=\deg P\cdot\lvert S\rvert$, $\sum_A(e_P-1)\le\deg P-1$ over $\mathbb C$. |
| `riemann_hurwitz_preimage_card`, `single_value_high_ramification` | $\deg P\cdot\lvert S\rvert\le\lvert P^{-1}(S)\rvert+\deg P-1$; if $S\ne\emptyset$ and $2\lvert P^{-1}(S)\rvert<\deg P$ then $\lvert S\rvert=1$ and some $e_P(z)\ge3$. |
| `sin_le_abs_sin_add_abs_sin`, `exists_angle_escape`, `exists_root_escape` | $\sin\varphi\le\lvert\sin\theta\rvert+\lvert\sin(\theta+\varphi)\rvert$; for $e\ge3$ some $l<e$ has $\lvert\sin(\theta+2\pi l/e)\rvert\ge\frac12\sin(2\pi/e)>0$; the same bound for $\lvert\mathrm{Im}(c\,r\,e^{i(\theta+2\pi l/e)})\rvert$. |
| `eval_map_ofReal`, `fiber_real_of_alternating_strict`, `fiber_real_of_alternating` | If $\deg T\ge1$ and $T(s_0),\dots,T(s_d)$ alternate in sign with modulus $\ge1$ at $s_0<\dots<s_d$, every $z\in\mathbb C$ with $T(z)\in[-1,1]$ is real (IVT, root count, open mapping theorem). |
| `single_fiber_quadratic` | If $P^{-1}(y)=\{x\}$, $\deg P\ge2$ and $P'$ has $\ge\deg P-1$ distinct roots, then $\deg P=2$ and $P(2x-z)=P(z)$. |
| `combQ`, `combQ_eq`, `combQ_pos`, `combQ_lt_half`, `combQ_strictMono`, `combQ_tendsto`, `combQ_index` | $q_k=\frac12-2^{-k-1}$, $0<q_k<\frac12$ ($k\ge1$), strictly increasing, $q_k\to\frac12$, and $2^{N-k}(2^k-1)/2^{N+1}=q_k$. |
| `combSet`, `combSet_not_reflection_symmetric`, `combSet_ne_symmetric_preimage` | For $a_k<b_k<a_{k+1}$, $b_k<x_*$, $b_k\to x_*<\beta$, the set $[x_*,\beta]\cup\bigcup_k[a_k,b_k]$ has a point $c\notin K$ with $2x_*-c\in K$, so it is not $f^{-1}(L)$ for any $f$ with $f(2x_*-x)=f(x)$. |

Proved in the paper only: component counting for polynomial preimages and the invariance of $\mathrm{Acc}$ (Lemmas 1–2); complete invariance of generalized Julia sets (Lemma 3); the local normal form $F_n-y=\phi^e$ and the error term in Theorem 1; the Rolle argument that an admissible polynomial supplies the alternation hypotheses of `fiber_real_of_alternating`; the identification of decreasing intersections with $F_n^{-1}(L_n)$; and all of Theorem 3 beyond the properties of $q_k$ and the asymmetry of the set shape (conformal map, prime ends, Green's function, equilibrium masses, regularity, affine invariants).

`verify.py` checks an exact rational asymmetric admissible quartic and its real fibres, computes the finite comb $T$-set approximants for $N=1,2,3$ slits and their gap masses $q_k$ by a contour integral (error $<10^{-11}$), and checks the counting, angle, escape and symmetry statements numerically or exactly.
