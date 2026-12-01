# Hofmann problem: singular values of composite Hausdorff moment operators

## Status

- **Problem:** D. Gerth and B. Hofmann, *Open questions asked to analysis and numerics concerning the Hausdorff moment problem*, Eurasian J. Math. Comput. Appl. 10(1) (2022) 40–50, [arXiv:2206.04127v1](https://arxiv.org/abs/2206.04127) (catalog ID `FORM-21844`), Open Question 2: is $Ax=y$ with $A=B^{(H)}\circ J:L^2(0,1)\to\ell^2$, $[B^{(H)}z]_j=\int_0^1t^{j-1}z(t)\,dt$, $[Jx](s)=\int_0^sx$, moderately or exponentially ill-posed (Definition 1 of the paper)?
- **Outcome:** $-\ln\sigma_i(A)/\sqrt i\to\pi$. The equation is not moderately ill-posed; it is exponentially ill-posed with exponent $\theta=1/2$, and no $\theta>1/2$ is possible. The rate comes from the weighted operators $T_\alpha=D_\alpha B^{(H)}$, $D_\alpha=\mathrm{diag}(j^{-\alpha})$, for which $-\ln\sigma_i(T_\alpha)/\sqrt i\to\pi\sqrt\alpha$ (Theorem A).
- **Lean 4 formalization:** [`lean/Conjectures/HofmannProblemHausdorffMoment.lean`](../../lean/Conjectures/HofmannProblemHausdorffMoment.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the approximation-number calculus, the interlacing theorems, the moment identities, the Mellin symbol, the sampling and counting arithmetic, and the asymptotic bookkeeping; see the scope section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

**Theorem A.** For $\alpha>0$, $\lim_{i\to\infty}-\ln\sigma_i(T_\alpha)/\sqrt i=\pi\sqrt\alpha$. More precisely $\sigma_i(T_\alpha)\le C_1\exp(-\pi\sqrt{\alpha i}+C_2i^{1/3})$, and for each $\varepsilon>0$, $\sigma_i(T_\alpha)\ge c\exp(-(\pi\sqrt\alpha+\varepsilon)\sqrt i)$.

**Theorem B.**
1. $\sigma_{i+2}(T_1)\le\sigma_i(A)\le2\sigma_{i-1}(T_1)$ ($i\ge2$), so $-\ln\sigma_i(A)/\sqrt i\to\pi$.
2. Hence $A$ is severely ill-posed, exponentially ill-posed with $\theta=1/2$, and $\sigma_i(A)\le C_1e^{-C_2i^\theta}$ fails for every $\theta>1/2$.
3. $B^{(H)}\circ C^*=T_1$ for the Cesàro operator $C$, so its rate is $\pi$.
4. $\frac1{k!}\sigma_{i+2k}(T_k)\le\sigma_i(B^{(H)}J^k)\le(1+k)^k\sigma_{i-k}(T_k)$ ($i>k$), rate $\pi\sqrt k$.
5. For the embedding $E^k:H^k(0,1)\to L^2(0,1)$: $\frac1{\sqrt2}\sigma_i(B^{(H)}J^k)\le\sigma_i(B^{(H)}E^k)$ and $\sigma_{i+k}(B^{(H)}E^k)\le\sigma_i(B^{(H)}J^k)$, rate $\pi\sqrt k$.

Parts 3 and 5 concern the compositions left open in Kindermann–Hofmann (arXiv:2401.14701) and Mathé–Hofmann (arXiv:2410.17729).

**Context.** Under $t=e^{-w}$, $T_\alpha T_\alpha^*$ is the Cauchy kernel $(x+y)^{-1}$ on $L^2(\mu)$ for the atomic measure $\mu=\sum_jj^{-2\alpha}\delta_{j-1/2}$. For absolutely continuous measures, Widom (Trans. Amer. Math. Soc. 121 (1966), §3, Theorem 3.3 and the closing remark on kernels $k(s+t)$) obtained $\lambda_n=\exp(-\pi\sqrt{2\sigma n}+o(\sqrt n))$, the same constant for $\sigma=2\alpha$; Theorem A is the atomic counterpart, proved directly. Zolotarev displacement-rank bounds (Beckermann–Townsend) give a non-sharp $\exp(-c\sqrt i)$ upper bound.

**Open Question 3 (remark).** The kernel $k(s,t)=\sum_j(1-s^j)(1-t^j)/j^2$ of $A^*A$ is continuous but not $C^1$ on $[0,1]^2$ (Proposition 1 of the source), and $A$ is severely ill-posed. This is one example; it does not characterize the class asked about in Open Question 3.

## Proof outline

1. **Mellin representation.** With $u_j=\ln(j-\frac12)$ and $W(\xi)=\sqrt{\pi/\cosh\pi\xi}$, $T_\alpha$ is unitarily equivalent to $g\mapsto\big(j^{-\alpha}(j-\frac12)^{-1/2}\,\mathcal F(Wg)(u_j)\big)_j$, using $|\Gamma(\frac12+i\xi)|^2=\pi/\cosh(\pi\xi)$.
2. **Upper bound.** Split the indices into $M$ logarithmic blocks of length $L/(2\alpha M)$ and a tail. On block $m$ cut frequencies at $\Xi_m=(L-2\alpha a_{m-1})/\pi$ and replace $e^{-i\xi u}$ by a Gaussian-windowed Shannon sampling series (error $5e^{-L}$ by Poisson summation). The total rank is $(1+\delta)(1+\frac1M)\frac{L^2}{4\alpha\pi^2}+\frac{8(1+\delta)ML}{\pi\delta}+3M+1$ with error $(\pi+\frac L{2\alpha}+M)^{1/2}e^{-L/2}$; $M\approx L^{1/3}$, $\delta=L^{-1/3}$ give the $O(i^{1/3})$ remainder.
3. **Lower bound.** For blocks $2\le m\le M-1$ use functions $w_m(u)\sum_\lambda c_\lambda e^{i\lambda u}$, with $w_m$ a Gaussian-smoothed indicator and $\lambda$ on the lattice $\frac{2\pi}P\mathbb Z$, $|\lambda|\le(L-2\alpha a_m)/\pi-\tau$. Riemann-sum, leakage and frequency-tail estimates give an $N$-dimensional subspace with $\|T_\alpha g\|\ge c_{\alpha,M}e^{-L/2}\|g\|$ and $N\ge(1-6\varepsilon)\frac{(M-2)(M-1-2\varepsilon)}{M^2}\frac{L^2}{4\alpha\pi^2}-M$; min-max finishes.
4. **Interlacing.** Fubini gives $[B^{(H)}Jx]_j=\frac1j([B^{(H)}x]_1-[B^{(H)}x]_{j+1})$, i.e. $A=R-MS^*T_1$ with $\mathrm{rank}\,R=1$, $1\le M_{jj}=\frac{j+1}j\le2$; iterating gives $B^{(H)}J^k$. Rank-$k$ perturbation and norm bounds give Theorem B.

## Scope of the Lean formalization

All theorems are about approximation numbers $a_n(T)=\inf\{\lVert T-K\rVert:\mathrm{rank}\,K\le n\}$ of bounded operators between normed spaces; $a_n=\sigma_{n+1}$ for compact operators between Hilbert spaces (proved in the paper's references, not in Lean). Rates are stated as $-\log a_n/\sqrt n$, which has the same limit as $-\ln\sigma_n/\sqrt n$.

| Declaration | Statement |
|---|---|
| `RankLE`, `approxNum`, `approxNum_le`, `le_approxNum`, `approxNum_nonneg`, `approxNum_le_norm`, `approxNum_antitone` | Definition and basic properties of approximation numbers. |
| `approxNum_add_rank_le`, `approxNum_comp_left_le`, `approxNum_comp_right_le`, `approxNum_neg`, `approxNum_le_mul_of` | Rank-$k$ interlacing $a_{n+k}(T+R)\le a_n(T)$ and $a_n(STU)\le\lVert S\rVert a_n(T)\lVert U\rVert$. |
| `le_approxNum_of_subspace` | Min-max lower bound: $\lVert Tv\rVert\ge c\lVert v\rVert$ on a subspace of dimension $>n$ gives $a_n(T)\ge c$. |
| `interlacing`, `hofmann_interlacing_J`, `sobolev_interlacing` | Abstract form of the interlacing for $B^{(H)}J^k$ (constants $(1+k)^k$, $k!$), $B^{(H)}J$ (constants $2$, $1$) and $B^{(H)}E^k$ ($\sqrt2$, $1$). |
| `mom_vol`, `mom_volR`, `mom_vol_iter`, `tail_weight` | Coordinate identities for $B^{(H)}J$, $B^{(H)}C^*$, $B^{(H)}J^k$ (continuous $x$, integration by parts). |
| `rising_*`, `pow_le_rising`, `rising_le_pow_mul_factorial`, `diag_weight_bounds` | $j^k\le(j)_k\le j^kk!$ and $\frac1{k!}\le(j+k)^k/(j)_k\le(1+k)^k$. |
| `Gamma_half_normSq`, `sech_bounds` | $\lvert\Gamma(\frac12+i\xi)\rvert^2=\pi/\cosh\pi\xi$; $\pi e^{-\pi\lvert\xi\rvert}\le\pi/\cosh\pi\xi\le2\pi e^{-\pi\lvert\xi\rvert}$. |
| `gaussian_tail_window`, `sampling_identities`, `aliasing_gap`, `alias_sum_le`, `lattice_orthogonal` | Gaussian tail on finite windows; parameter identities, aliasing gap and aliasing sum of the sampling lemma; orthogonality of $\frac{2\pi}P\mathbb Z$ on $[0,P]$. |
| `sum_range_cast`, `sum_range_reverse`, `upper_rank_count`, `upper_rank_count_le`, `lower_count_identity` | Exact rank count of the upper bound, its bound $\frac{t^6}{4\alpha\pi^2}+O(t^5)$ for $L=t^3$, and the count identity of the lower bound. |
| `lower_rate_of_rank_bounds`, `upper_rate_of_subspace_bounds`, `tendsto_rate`, `rate_constant`, `weighted_rate` | From the two phase-space estimates (hypotheses) to $-\log a_n/\sqrt n\to\pi\sqrt\alpha$. |
| `tendsto_sqrt_shift`, `rate_transfer` | Interlacing with fixed index shifts and constants preserves the rate. |
| `eventually_lt_rpow_of_rate`, `not_moderately_illposed`, `exponentially_illposed_half`, `not_illposed_beyond_half` | Definition 1 consequences of a positive rate. |
| `hofmann_problem_resolution` | From the $k=1$ operator identities and the rate $\pi$ of $T_1$: the rate $\pi$ for $A$ and the three Definition 1 conclusions. |

Proved in `paper.tex`, not formalized: compactness of $T_\alpha$, $A$ and $a_n=\sigma_{n+1}$; the unitary Mellin representation; Poisson summation and the sampling lemma as a statement about functions; the operator-norm estimates of the upper bound and the wave-packet subspace of the lower bound (Propositions 5.1 and 6.1), which supply the hypotheses of `weighted_rate`; the extension of the coordinate identities from continuous functions to $L^2(0,1)$ and the construction of the operators $R$, $M$, $S^*$ on $\ell^2$; the Sobolev-space bounds for $E^k$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks in exact arithmetic the $B^{(H)}J^k$ formula on monomials ($k\le4$), the Gram identity for $A$, $B^{(H)}C^*=D_1B^{(H)}$, the weight bounds and both rank counts; numerically the Hilbert-matrix Schur sums, the Mellin kernel identity, $\lvert\Gamma(\frac12+i\xi)\rvert^2$, the sampling error $\le5e^{-L}$, the cell and window bounds and the constants of the proofs; and, with a Jacobi eigensolver, interlacing on finite sections and the approach of $-\ln\sigma_i/\sqrt i$ to $\pi\sqrt\alpha$ in a continuous model.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint with complete proofs.

## Prior art

Checked November 2026: arXiv:2206.04127v1, 2401.14701v2, 2402.05503v1, 2410.17729v2, 2502.03164v1, 2505.12931v1, 2511.06690v1, Widom (1966), Pushnitski–Yafaev (2015), OpenAlex citations, MathOverflow, GitHub and the problem catalog. The question was stated as open in the 2024–2025 papers, and no resolution was found.
