# Zhao's asymptotic criterion for Hessian nilpotency

## Status

- **Problem:** W. Zhao, *Some properties of and open problems on Hessian nilpotent polynomials*, Ann. Polon. Math. 93 (2008) 135–162, Conjecture 6.4 (= Conjecture 4.3 of *Hessian nilpotent polynomials and the Jacobian conjecture*, Trans. Amer. Math. Soc. 359 (2007) 249–274; catalog ID `ARXM-30120`): if $P\in\mathbb C[[z_1,\dots,z_n]]$ has order $o(P)\ge2$ and $\Delta^m(P^m)=0$ for all $m\gg0$, then the Hessian of $P$ is nilpotent.
- **Outcome:** False for power series in every $n\ge4$ (explicit convergent counterexamples). True for polynomials in every $n$, in a form with an arbitrary symmetric constant-coefficient operator $\Lambda_C$. True for power series in $n=1,2$. Open for power series in $n=3$.
- **Lean 4 formalization:** [`lean/Conjectures/ZhaoHessianNilpotentConjecture.lean`](../../lean/Conjectures/ZhaoHessianNilpotentConjecture.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). See the coverage section for what is and is not formalized.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact $\mathbb Q(i)$ arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $u=z_1+iz_2$, $v=z_1-iz_2$, $e=(1+u)^{-1}$, $q=z_3^2+\dots+z_{2r+2}^2$, $\varphi=v+qe$.

**Theorem A.** For $r\ge1$, $n\ge2r+2$, $d\ge2$, the series $P=\varphi^d\in\mathbb C[[z_1,\dots,z_n]]$ has $o(P)=d$, $\Delta^s(P^m)=0$ for all $m\ge1$ and $s\ge r+1$, $\Delta^m(P^m)=4^m\frac{r!}{(r-m)!}\frac{(dm)!}{(dm-m)!}e^m\varphi^{(d-1)m}\ne0$ for $1\le m\le r$, and $\mathrm{Tr}\,\mathrm{Hes}\,P=\Delta P\ne0$. The smallest case is $n=4$: $P=\bigl(z_1-iz_2+(z_3^2+z_4^2)/(1+z_1+iz_2)\bigr)^2$ has $\Delta^m(P^m)=0$ for all $m\ge2$ and is not Hessian nilpotent.

**Theorem B.** Let $R$ be an integral domain of characteristic $0$, $C\in\mathrm{Sym}_n(R)$, $\Lambda_C=\sum C_{ij}\partial_i\partial_j$. If $P\in R[z]$ and $\Lambda_C^m(P^m)=0$ for all $m\ge M$, then $(C\,\mathrm{Hes}\,P)^n=0$.

**Theorem C.** The conjecture holds for $n=1$ and $n=2$.

## Proof outline

1. Theorem A: $\langle\nabla\varphi,\nabla\varphi\rangle=0$, $\langle\nabla u,\nabla\varphi\rangle=2$, $\Delta\varphi=4re$ and $\Delta(e^k)=0$ give $\Delta(e^k\varphi^t)=4(r-k)\,t\,e^{k+1}\varphi^{t-1}$. Iterating, the factor $r-k$ vanishes at the $(r+1)$-st step. A nilpotent matrix over a domain has trace $0$, and $\mathrm{Tr}\,\mathrm{Hes}\,P=\Delta P\ne0$.
2. Theorem B: after the Taylor shift $\widetilde P(w)=P(z+w)-P(z)-\nabla P(z)\cdot w$, a degree count and the commutation rule $[\Lambda_C^s,L]=2sD\Lambda_C^{s-1}$ for linear $L$ give $\Lambda_C^m(q_A^m)=0$ for $m\gg0$, where $q_A=\frac12w^TAw$, $A=\mathrm{Hes}\,P(z)$. The identity $\sum_m\frac{t^m}{2^m(m!)^2}\Lambda_C^m(q_A^m)=\det(I-tCA)^{-1/2}$ then makes $\det(I-tCA)^{-1/2}$ a polynomial over the domain $K[z]$, so $\det(I-tCA)=1$ and $CA$ is nilpotent.
3. Theorem C: $n=1$ by the lowest term. For $n=2$ in coordinates $(u,v)$: if $u\mid P$, then $P^M,P^{M+1}\in\mathbb C((u))[v]$ of $v$-degree $<M$, $M+1$, and integral closedness of $\mathbb C((u))[v]$ forces $P\in\mathbb C[[u]]$; otherwise a Newton polygon vertex off the axes contradicts the hypothesis, and if there is none, the initial form $Q$ is a polynomial satisfying the hypothesis, so Theorem B applies.

## Lean coverage

| Declaration | Statement |
|---|---|
| `lap`, `gr`, `hes`, `IsHN`, `ZhaoConjecture` | $\Delta$, $\langle\nabla\cdot,\nabla\cdot\rangle$, the Hessian, Hessian nilpotency, and the conjecture over $\mathbb C[[z_i : i\in\sigma]]$ with order from Mathlib's `MvPowerSeries.order`. |
| `lap_mul`, `lap_of_pderiv`, `lap_pow_of_gr_self`, `gr_mul_left`, `gr_pow_left`, `trace_hes` | Leibniz rules, $\Delta(f^k)=kf^{k-1}\Delta f$ for isotropic $f$, and $\mathrm{Tr}\,\mathrm{Hes}\,f=\Delta f$. |
| `gr_UU`, `gr_UV`, `gr_QQ`, `lap_quadQ`, `lap_invE`, `gr_U_phiR`, `gr_phiR_phiR`, `lap_phiR` | The identities of Lemma 2.1 for distinct indices $a,b$ and any finite $T\not\ni a,b$ (with $\Delta\varphi=2|T|e$). |
| `lap_invE_pow_mul_phiR_pow`, `lap_iterate_invE_phiR`, `lap_iterate_zhaoP_pow` | $\Delta(e^k\varphi^t)=(2|T|-4k)\,t\,e^{k+1}\varphi^{t-1}$ and the closed form of $\Delta^j(e^k\varphi^t)$. |
| `order_phiR`, `order_zhaoP` | $o(\varphi)=1$, $o(\varphi^d)=d$. |
| `zhaoP_counterexample` | Theorem A for $|T|=2r$, $r\ge1$, $d\ge2$: order $d$, vanishing for $s>r$, non-vanishing for $1\le m\le r$, $\Delta P\ne0$, not Hessian nilpotent. |
| `not_zhaoConjecture_fin` | The conjecture is false over `Fin n` for every $n\ge4$. |
| `zhaoConjecture_fin_one` | The conjecture holds over `Fin 1`. |
| `pow_card_eq_zero_of_sq_mul_charpolyRev_eq_one` | Over a domain, $h(t)^2\det(I-tA)=1$ with $h$ a polynomial implies $A^n=0$ (last step of Theorem B). |

**Not formalized** (proved in `paper.tex`, checked in `verify.py`): Theorem B apart from its last step (the commutation lemma, the generating-function identity of Lemma 3.2, and the Taylor-shift degree argument); Theorem C for $n=2$; convergence of $P$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks, on truncated series in exact $\mathbb Q(i)$ arithmetic, the one-step identity for $(n,r)=(4,1),(6,2)$, the vanishing and non-vanishing patterns for $(n,r,d)=(4,1,2),(4,1,3),(6,2,2)$ including $\Delta^2(P^2)=384e^2\varphi^2$ for $(6,2,2)$, the commutation lemma, the generating-function identity on three symmetric matrix pairs, the shift-and-cutoff step on cubics, and the example $u^2(1+v)^{1/2}$ showing why two consecutive exponents are needed for $n=2$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint with complete proofs.

## Prior art

Zhao proved that $P$ is Hessian nilpotent iff $\Delta^m(P^m)=0$ for all $m\ge1$ (Trans. AMS 2007, Section 4) and posed the asymptotic version as Conjecture 4.3 there and Conjecture 6.4 in the 2008 survey. A search of arXiv (all preprints mentioning Hessian nilpotent polynomials), Zenodo and GitHub found no proof or disproof of either version.
