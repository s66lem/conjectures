# Swisher's supercongruence (C.3) for van Hamme's series (C)

## Status

- **Problem:** H. Swisher, *On the supercongruence conjectures of van Hamme*, Res. Math. Sci. 2 (2015), Article 18 ([arXiv:1504.01028](https://arxiv.org/abs/1504.01028)), Section 7, Conjecture (C.3): with $S(m)=\sum_{k=0}^{m}(4k+1)\frac{(1/2)_k^4}{k!^4}$,
  $S(\frac{p^r-1}{2})\equiv p\,S(\frac{p^{r-1}-1}{2})\pmod{p^{4r}}$ for primes $p\ge5$, $r\ge1$. The companion (CC) of Guo and Wang (Proc. Roy. Soc. Edinburgh Sect. A, 2019) replaces the upper limits by $p^r-1$ and $p^{r-1}-1$. Guo ([arXiv:1910.07551](https://arxiv.org/abs/1910.07551)) proved both modulo $p^{3r}$.
- **Outcome:** (C.3) and (CC) hold modulo $p^{4r}$ for every prime $p\ge5$ and every $r\ge1$. For $p=3$ both hold modulo $3^{4r-1}$ for every $r\ge1$; modulo $3^4$ they fail at $r=1$ ($S(1)-3S(0)=-27/16$).
- **Lean 4 formalization:** [`lean/Conjectures/SwisherVanHammeC3.lean`](../../lean/Conjectures/SwisherVanHammeC3.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the algebraic steps listed under Scope; the congruences in the local rings of $\mathbb Q[q]$ are proved in the paper only.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $P_k(q)=(q;q^2)_k/(q^2;q^2)_k$, $L_d(N;q)=\sum_{k=0}^{(N-1)/d}[4k+1]_qP_k(q)^4$ for $d\in\{1,2\}$, and $t_a=((1/2)_a/a!)^4$.

**Theorem 1.** For odd $m=2M+1$ and $a\ge0$, modulo $\Phi_m(q)^4$,
$\sum_{b=0}^{M}[4(am+b)+1]_qP_{am+b}(q)^4\equiv q^{(1-m)/2}[m]_q[4a+1]_{q^m}P_a(q^m)^4+\frac{m^2-1}{24}(1-q)^2q^{(1-m)/2}[m]_q^3(4a+1)(8a^2+4a+1)t_a$.

**Theorem 2.** For odd $m,N$, modulo $\Phi_m(q)^4$,
$L_2(mN;q)\equiv q^{(1-m)/2}[m]_qL_2(N;q^m)+\frac{m^2-1}{24}(1-q)^2q^{(1-m)/2}[m]_q^3N^4t_{(N-1)/2}$, and the same for $L_1$ with $(2N)^4t_N$.

**Theorem 3.** For primes $p\ge5$ and $r\ge1$, (C.3) and (CC) hold modulo $p^{4r}$; for $p=3$ they hold modulo $3^{4r-1}$.

## Proof outline

1. An $x$-shifted $q$-WZ pair $(F_x,G_x)$ splits each block sum into three pieces (A: boundary term, B: $G$-column, C: deformation $x=q^{2am}$).
2. Piece A: after pairing residues $s\leftrightarrow m-s$, each factor $H_{a,t}$ has weights with $\sum c=\sum ce=\sum ce^2=0$, so it is $\equiv1\pmod{\delta^3}$, $\delta=q^m-1$; the prefactor is $q^{(1-m)/2}$.
3. Piece B reduces to $a=0$ and the root-of-unity sum $\sum_{j<M}\zeta^{j+1}(1+\zeta^{2j+1})/(1-\zeta^{2j+1})^2=\frac{m^2-1}{24}\zeta^{-M}$.
4. Piece C is computed from Jackson's ${}_6\phi_5$ sum by differentiating in $x$ at $x=1$.
5. $(4a+1)(8a^2+4a+1)t_a=(2a+2)^4t_{a+1}-(2a)^4t_a$ telescopes the block errors (Theorem 2).
6. For $m=p^j$, $j=1,\dots,r$, the differences $D_{r,d}$ are matched by $R=\sum c_kE_k$ with $c_k$ from an upper-triangular recursion; backward induction gives $v_p(c_j)\ge j-1-\delta_{p,3}$.
7. $p^{\delta_{p,3}}M_r(D-R)\in\mathbb Z_{(p)}[q]$ is divisible by the monic $\prod_j\Phi_{p^j}^4$, so its value at $q=1$ lies in $p^{4r}\mathbb Z_{(p)}$.

## Scope

Formalized in Lean:

| Declaration | Statement |
|---|---|
| `S`, `pochHalf`, `SwisherC3`, `GuoWangCC`, `ThreeAdicC3`, `ThreeAdicCC`, `IsPInt` | Exact statements; $S$ via `ascPochhammer`; $x\in p^e\mathbb Z_{(p)}$ as `IsPInt p (x / p^e)`. |
| `pochHalf_eq_halfRatio`, `halfRatio_eq_centralBinom`, `S_eq`, `S_isPInt` | $(1/2)_k/k!=\prod_{j<k}\frac{2j+1}{2j+2}=\binom{2k}{k}/4^k$; $S(m)\in\mathbb Z_{(p)}$ for odd $p$. |
| `swisherC3_five_one`, `guoWangCC_five_one`, `swisherC3_seven_one`, `threeAdicC3_one`, `threeAdic_not_mod_three_pow_four` | The cases $r=1$, $p\in\{3,5,7\}$, and failure modulo $3^4$. |
| `telescope_step`, `telescope_sum`, `telescope_half`, `telescope_full`, `pieceBC_coefficient` | The telescoping identity, its sum $(2K+2)^4t_{K+1}=(2K+1)^4t_K$, the closed forms $N^4t_{(N-1)/2}$ and $(2N)^4t_N$, and $(4a+1)(2a+1)^2+4a^2(4a+1)=(4a+1)(8a^2+4a+1)$. |
| `poch`, `wzF`, `wzG`, `wz_core_diag`, `wz_core_off`, `wz_pair`, `wz_telescope`, `wz_sum` | The $x$-shifted WZ pair over any field with no vanishing factor $1-q^k$, $1-xq^k$, $1-x^2q^k$ ($k\ge1$), and $\mathcal K_0=F_x(M,M)-\sum_{n<M}G_x(n,M+1)$. |
| `unit_zpow_val`, `factor_eq`, `facProd_eq`, `unit_product_cancel` | The unit-product lemma in any commutative ring with $\delta^3=0$: $\prod(1-(1+\delta)^{e}u)^{c}$ depends only on $\sum c,\sum ce,\sum ce^2$. |
| `numH`, `denH`, `numH_sum_c`, `numH_sum_e`, `numH_sum_e2`, `H_cancel`, `prefactor_exponent_sum` | The weights of $H_{a,t}$, $H_{a,t}\equiv1\pmod{\delta^3}$, and $\sum_{j<M}(2(2j+1)-m)=(1-m)/2$. |
| `lemma4_partial_fraction` | $\frac{u(1+u^2)}{(1-u^2)^2}=\frac12\bigl(\frac{u}{(1-u)^2}+\frac{u}{(1+u)^2}\bigr)$. |
| `peel`, `peel_spec`, `peel_isPInt`, `peelData`, `peelCoeff`, `twentyfour_dvd`, `coeff24_isPInt`, `peelCoeff_isPInt` | The backward recursion for $c_j$ solves the triangular system; $v_p(c_j)\ge j-1-\delta_{p,3}$ for the actual $\alpha_j$. |
| `bridge`, `Certificate`, `of_certificate`, `swisherC3_of_certificate`, `guoWangCC_of_certificate`, `threeAdic_of_certificate` | Division by the monic $\prod_{j\le r}\Phi_{p^j}^4$ over $\mathbb Z_{(p)}$, and (C.3), (CC), the $p=3$ forms from a polynomial $F\in\mathbb Z_{(p)}[q]$ divisible by each $\Phi_{p^j}^4$ with $F(1)=p^\delta u\,x$, $u$ a $p$-adic unit. |

Proved in `paper.tex` only: Jackson's ${}_6\phi_5$ specialization (from Gasper–Rahman (II.21)); the root-of-unity sum beyond the partial-fraction step; the specialization $F(am+n,am+b)=P_{am}^2P_{2am}F_{q^{2am}}(n,b)$; the congruences for Pieces A, B, C in the localization of $\mathbb Q[q]$ at $\Phi_m$; Theorems 1 and 2; the congruences for $D_{r,d}$ modulo $\Phi_{p^j}^4$ and the values of $E_k$ there; and the construction of the certificate polynomial $F=p^\delta M_r(D-R)$ with its divisibility. Theorem 3 in Lean is therefore conditional on `Certificate`, whose existence is the content of Theorem 2 and Section 3 of the paper.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the WZ pair and Jackson's sum exactly at rational points; Lemma 5, $H_{a,t}\equiv1$, Theorems 1 and 2 by expansion in $\mathbb F_P[[t]]/(t^6)$ around a primitive $m$-th root of unity ($m\le15$); exact division by $\prod\Phi_{p^j}^4$ for small $(p,r,d)$ and the bound on $v_p(c_j)$; (C.3) and (CC) modulo $p^{4r}$ for $p=5,r\le4$; $p=7,r\le3$; $11\le p\le31,r\le2$; the $p=3$ valuations $4r-1$ for $r\le5$; and the telescoping, weight and prefactor identities.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

Van Hamme (1997) stated (C.2); Long (2011) proved it modulo $p^4$ for $p\ge5$. Guo–Wang (2019) proved the $q$-analogue of $r=1$ modulo $[n]\Phi_n(q)^3$; Guo (arXiv:1910.07551) and Guo–Zudilin (J. Combin. Theory Ser. A 178, 2021) give (C.3) and (CC) modulo $p^{3r}$ and record $p^{4r}$ as open. A search of arXiv, Zenodo and MathOverflow (December 2026) found no proof modulo $p^{4r}$.
