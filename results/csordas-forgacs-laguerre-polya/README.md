# Csordas–Forgács Problem 40: $\sum k^s z^k/(k!)^m$ is in $\mathcal{LP}^+$ for $m\ge 30$

## Status

- **Problem:** G. Csordas and T. Forgács, *Multiplier sequences, classes of generalized Bessel functions and open problems*, J. Math. Anal. Appl. 433 (2016) 1369–1389 (arXiv:1505.00355), Problem 40; catalog ID `ARXM-30192`: is it true that for every $s>0$ there is $m\in\mathbb N$ with $\sum_{k\ge0}\frac{k^s}{(k!)^m}x^k\in\mathcal{LP}^+$?
- **Outcome:** Yes, uniformly in $s$: $m=30$ works for every $s>0$, and so does every $m\ge30$. All zeros are real, simple and nonpositive.
- **Lean 4 formalization:** [`lean/Conjectures/CsordasForgacsLaguerrePolya.lean`](../../lean/Conjectures/CsordasForgacsLaguerrePolya.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It formalizes parts of the proof, not the main theorem; see the coverage section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only; rational interval arithmetic for all constants).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $f_{s,m}(z)=\sum_{k\ge1}a_kz^k$ with $a_k=k^s/(k!)^m$ (the $k=0$ term vanishes since $0^s=0$).

**Theorem.** For every real $s>0$ and every integer $m\ge30$, $f_{s,m}$ is entire of order $1/m$, has a simple zero at $0$ and infinitely many simple negative zeros, and no other zeros. Hence $f_{s,m}\in\mathcal{LP}^+$, and $\{k^s/(k!)^{m-1}\}_{k\ge0}$ is a multiplier sequence.

## Proof outline

1. **Reduction.** $f_{s,m}=(z\,d/dz)^n f_{\alpha,m}$ with $s=n+\alpha$, $\alpha\in(0,1]$. For an entire function of order $<1$ with nonnegative coefficients and simple nonpositive zeros, $z g'$ has the same properties (Hadamard product and $\mathrm{Im}(g'/g)\ne0$ off $\mathbb R$). It remains to show that all zeros of $f_{\alpha,m}$, $\alpha\in[0,1]$, are real, simple and nonpositive.
2. **Small radii** ($1\le N\le\lfloor m/3\rfloor$). At $R_N=(N+\frac12)^m$ the term $a_NR_N^N$ exceeds the sum of all other terms (ratios $\le0.3124$ to the right, $\le0.2397$ to the left, tail sum $<0.77$). Rouché gives $N$ zeros in $|z|<R_N$ and $(-1)^Nf(-R_N)>0$.
3. **Large radii.** On $|z|=K^m$, $K\ge m/3$, an Abel–Plana contour argument writes $f=J_1+J_2+R_++R_-$. With the symmetric Stirling remainder $\tilde\mu(v)=\log\Gamma(v+\frac12)-(v\log v-v+\frac12\log2\pi)$, $|\tilde\mu(v)|\le1/(24\,\mathrm{Re}\,v)$, steepest descent gives $|J_i-S(v_i)|\le0.1981|S(v_i)|$ for explicit saddle approximants $S(v_1),S(v_2)$, and $|R_+|<0.012|S(v_1)|$, $|R_-|<3\cdot10^{-5}|S(v_1)|$.
4. **Phase coherence.** Radii $K_N$ are fixed by $\arg S(K_Ne^{i\pi/m})=N\pi$. Then $|S(v_1)+S(v_2)|\ge0.97|S(v_1)|$, so $|f-h|<0.43|h|$ on the upper semicircle with $h=S(v_1)+S(v_2)$. Therefore the argument of $f$ increases by $2N\pi$ around $|z|=K_N^m$, and $(-1)^Nf(-K_N^m)>0$.
5. **Counting.** For each $N$, $f$ has exactly $N$ zeros in the $N$-th disc and, by sign changes at $-R_1,\dots,-R_N$ together with $f(0)=0$, at least $N$ distinct real zeros in $(-R_N,0]$. So all zeros are real, simple and nonpositive.

## Lean coverage

| Declaration | Statement |
|---|---|
| `coeff`, `coeff_succ_exponent`, `coeff_add_nat`, `f`, `fReal`, `f_differentiable` | Coefficients $a_k$; the Euler operator maps $s\mapsto s+1$ and $s\mapsto s+n$; $f_{s,m}$ is entire for $s\ge0$, $m\ge1$. |
| `rho_right`, `rho_left`, `term_right_tail`, `term_left_tail`, `regimeI_tsum_lt` | Step 2 for $m\ge30$, $0\le\alpha\le1$, $1\le N$, $3N\le m$: $\sum_kT_k<2T_N$. |
| `regimeI_rouche`, `regimeI_sign` | The Rouché hypothesis $\lvert f(z)-a_Nz^N\rvert<\lvert a_Nz^N\rvert$ on $\lvert z\rvert=R_N$, and $(-1)^Nf(-R_N)>0$. |
| `regimeI_zero_between`, `regimeI_real_zeros` | $f_{\alpha,m}$ has a zero in each $(-R_{j+1},-R_j)$ and at least $\lfloor m/3\rfloor$ distinct real zeros in $(-R_{\lfloor m/3\rfloor},0]$. |
| `sinh_kernel_bound`, `binet_kernel_bounds` | $(6-x^2)\sinh x\le6x$ for $x\ge0$, and $0<\frac1u-\frac1{2\sinh(u/2)}\le\frac u{24}$ for $u>0$. |
| `norm_le_norm_add_of_re_nonneg`, `norm_add_ge_of_small`, `regimeII_budget`, `arg_lock` | The complex-number steps of step 4 and the endpoint argument in step 5. |
| `euler_operator_nonpos_roots` | If all roots of a polynomial $P$ lie in $(-\infty,0]$, so do those of $XP'$ (Gauss–Lucas). |
| `gammaSeq`, `turan_inequality` | Turán inequalities $\gamma_{k+1}^2\ge\gamma_k\gamma_{k+2}$ for $\gamma_k=k^s/(k!)^m$. |
| `LPplus`, `Problem40`, `UniformAnswer`, `uniformAnswer_imp_problem40` | The target statements; `UniformAnswer` implies `Problem40`. |

**Not formalized** (proved in `paper.tex`, constants checked in `verify.py`): the Abel–Plana representation; Binet's integral for $\tilde\mu$ and the bounds on $\tilde\mu,\tilde\mu'$; the steepest-descent and remainder estimates; the phase function and the radii $K_N$; Rouché's theorem and the argument principle for entire functions; Hadamard factorization; the transfer along $z\,d/dz$ for entire functions. `UniformAnswer` itself is stated, not proved, in Lean.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks every constant of the proof with interval arithmetic over exact rationals (including an $(m,K)$ grid for the monotonicity claims), Step 2 exactly for $30\le m\le40$ and all $N\le m/3$, real-rootedness of Jensen polynomials of degree $\le12$ of $f_{s,30}(x)/x$ for $s=1,2,3$ by exact Sturm sequences, and, as a floating-point cross-check, the Abel–Plana identity and $\lvert f-h\rvert/\lvert h\rvert\le0.002$ on the circles $\lvert z\rvert=K_N^m$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Remarks

The threshold $30$ comes from the explicit constants in steps 2–4 and is not claimed to be sharp.
