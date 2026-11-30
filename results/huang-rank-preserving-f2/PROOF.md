# Proof: rank-raising rank-$k$ preservers over $\mathbb{F}_2$

Source: Huajun Huang, *Linear rank-k nonincreasing and preserving maps*,
[arXiv:2611.31807v1](https://arxiv.org/abs/2611.31807) (24 Nov 2026), §7.4, Open Question 1.

## Question

Fix $k \ge 2$ and $p, q \ge k+1$. For which $m, n \ge k$ is there an $\mathbb{F}_2$-linear map
$\varphi : M_{m,n}(\mathbb{F}_2) \to M_{p,q}(\mathbb{F}_2)$ with

- (P) $\mathrm{rank} X = k \Rightarrow \mathrm{rank} \varphi(X) = k$, and
- (R) $\mathrm{rank} \varphi(X) > k$ for some $X$ with $\mathrm{rank} X < k$?

Call such a map *exceptional*. The question also asks for a classification of these maps; that part
is not addressed here.

## Answer

**Theorem.** Let $k \ge 2$, $m, n \ge k$, $p, q \ge k+1$, and exclude the single shape
$m = n = k+1$ with $k \ge 4$. An exceptional map exists if and only if
$(m,n) \in \{(k,k), (k,k+1), (k+1,k)\}$.

The excluded shape $m = n = k+1$, $k \ge 4$, is open. The shapes $m = n = k+1$ with $k = 2, 3$ are
settled (no exceptional map). The non-existence statements hold for all $p, q$.

Lean: `huang_open_question_1_resolved_cases` in
[`HuangRankPreservingF2.lean`](../../lean/Conjectures/HuangRankPreservingF2.lean).

## Notation and two tools

$F = \mathbb{F}_2$. A polynomial in the entries of a matrix is a polynomial in $MN$ variables.

**(F1) Flat sums.** Let $A = \{C + D(t) : t \in F^d\}$ with $D$ linear (repetitions allowed). If
$\deg f < d$ then $\sum_{t \in F^d} f(C + D(t)) = 0$.
*Proof.* $t \mapsto f(C + D(t))$ is a polynomial in $t$ of degree $\le \deg f < d$ (substitute the
affine entries). By Chevalley–Warning summation, $\sum_{t \in F^d} g(t) = 0$ whenever
$\deg g < (|F| - 1) d = d$. (Lean: `flat_sum_zero`, from `MvPolynomial.sum_eval_eq_zero`.)

**(F2) Equivalence.** Two matrices of the same shape and rank are equivalent: $X = P Y Q$ with
$P, Q$ invertible. (Lean: `exists_units_of_rank_eq`, built from complements of kernels and images.)

**Step lemma.** Suppose $\deg f < d$, $\mathrm{rank} C = s$, and every point $C + D(t)$ with
$t \ne 0$ has a rank at which $f$ is known to vanish. Then $f$ vanishes on every matrix of rank $s$.
*Proof.* Given $X$ of rank $s$, write $X = PCQ$ by (F2). The flat $P(C + D(t))Q$ has the same ranks.
By (F1), $0 = \sum_t f(P(C + D(t))Q) = f(X)$. (Lean: `vanish_step`.)

**Minors.** If $\mathrm{rank} Z \ge r$ then $AZB = I_r$ for some $A, B$ (by (F2) against the
canonical rank form; Lean: `exists_compress`). If $\varphi$ satisfies (P) and $L = A\varphi(\cdot)B$
is $(k+1) \times (k+1)$, then $g(X) = \det L(X)$ is a polynomial of degree $\le k+1$ in the entries
of $X$ (Lean: `exists_poly_det`) and vanishes on rank-$k$ matrices, since
$\mathrm{rank} L(X) \le \mathrm{rank}\varphi(X) = k$. If $X_0$ witnesses (R), choosing
$A, B$ with $A\varphi(X_0)B = I$ gives $g(X_0) = 1$. So:

> To exclude exceptional maps on $M_{a,b}$ it suffices to show: every $g = \det L(\cdot)$, $L$ linear,
> that vanishes on rank $k$ also vanishes on every rank $< k$.

(Lean: `no_preserver_of_det_vanishing`.)

## Part 1: existence for $(k,k+1)$, $(k+1,k)$, $(k,k)$

Let $L = \mathrm{GF}(2^{k+1})$ with an $F$-basis $b_0, \dots, b_k$. For $n \le k+1$ and
$X \in M_{k,n}$ read row $i$ as $r_i(X) = \sum_j X_{ij} b_j \in L$. Define
$$\Phi(X) = \text{matrix of } u \mapsto r_k(X)\,u + r_1(X)\,u^2 .$$
$u \mapsto u^2$ is $F$-linear, so $\Phi$ is $F$-linear in $X$.

**Lemma L.** For $\alpha, \beta \in L$: if $\alpha\beta \ne 0$ the map $u \mapsto \alpha u + \beta u^2$
has kernel $\{0, \alpha/\beta\}$, hence rank $k$; if $\alpha \ne 0 = \beta$ it is injective, rank $k+1$.
(Lean: `finrank_range_Tmap`, `finrank_range_Tmap_inj`.)

If $\mathrm{rank} X = k$ the rows are independent, so $r_1, r_k \ne 0$ and
$\mathrm{rank}\Phi(X) = k$. The matrix $E$ with row $k$ equal to $e_1$ and other rows zero has
rank $1 < k$, $r_k(E) = b_0 \ne 0$ and $r_1(E) = 0$ (as $k \ge 2$), so $\mathrm{rank}\Phi(E)
= k+1$. Padding with zero rows and columns preserves rank and reaches every $p, q \ge k+1$. This
gives $(k, k+1)$ and $(k, k)$ (take $n = k$); transposing the source gives $(k+1, k)$.
(Lean: `exists_k_k_succ`, `exists_k_k`, `exists_k_succ_k`.)

## Part 2: vanishing on full rank and $\max(m,n) \ge k+2$

**Flat lemma.** Let $0 \le s < n$. In $M_{s+1,n}$ let row $i < s$ of $R(t)$ be
$e_i + e_{i-1} + t_i e_i$ for $i \ge 1$ and $e_0 + e_s + t_0 e_0$ for $i = 0$; row $s$ is $t$.
Then $\mathrm{rank} R(0) = s$ and $\mathrm{rank} R(t) = s+1$ for $t \ne 0$.
(Lean: `rank_R0`, `rank_R_pos`.)

*Proof.* Take a relation $\sum_{i<s} x_i\,\mathrm{row}_i + \delta\, t = 0$ and extend $x_j = 0$ for
$j \ge s$. Coordinate $j$ reads
$$x_j(1 + t_j) + x_{j+1} + [j = s]\,x_0 + \delta t_j = 0 \qquad (0 \le j < n).$$
If $\delta = 0$: coordinate $s$ gives $x_0 = 0$, and coordinate $j < s$ gives
$x_{j+1} = x_j(1+t_j)$, so all $x_j = 0$. If $\delta = 1$: over $F$, $x(1+t) + t = 0$ forces
$x = t = 0$; going down from $j = s-1$ (where $x_s = 0$) gives $x_j = t_j = 0$ for $j < s$, then
coordinate $s$ gives $t_s = x_0 = 0$ and coordinates $j > s$ give $t_j = 0$. So for $t \ne 0$ the
$s+1$ rows are independent, and for $t = 0$ the first $s$ rows are independent while row $s$ is
zero. (Lean: `core`, `rows_dep`.) $\square$

Embedding $R(t)$ as the top $s+1$ rows of a $k \times n$ matrix ($s < k$) gives an $n$-dimensional
flat in $M_{k,n}$ through a rank-$s$ matrix whose other points have rank $s+1$.

**Theorem 2.** Let $k \le n$. A polynomial $f$ over $F$ in the entries of a $k \times n$ matrix with
$\deg f < n$ that vanishes on all rank-$k$ matrices vanishes everywhere.
*Proof.* Downward induction on the rank $s = k-1, \dots, 0$, using the step lemma with the flat
above ($d = n > \deg f$). (Lean: `f2_poly_vanishing_full_rank`.) $\square$

The bound is sharp: on $M_{2,3}$, degree-3 polynomials vanishing on rank 2 form a 3-dimensional
space of functions that are nonzero on lower ranks (`verify.py` §6).

**Corollary 3.** If $k \le m$, $k \le n$ and $\max(m,n) \ge k+2$, no exceptional map exists, for any
$p, q$.
*Proof.* Transposing if needed, $n \ge k+2$. Let $L$ be linear with $\det L$ vanishing on rank $k$
and let $X_0$ have rank $s < k$. By (F2), $X_0 = P\,\iota(Y_0)\,Q$ where $\iota$ pads a $k \times n$
matrix with zero rows and $Y_0$ is the rank-$s$ base point of the flat. The map
$Y \mapsto \det L(P\iota(Y)Q)$ is a polynomial on $M_{k,n}$ of degree $\le k+1 < n$ vanishing on
rank $k$, so Theorem 2 gives $\det L(X_0) = 0$. (Lean: `no_preserver_of_max_ge_k_add_two`.) $\square$

## Part 3: the squares $(3,3)$ with $k=2$ and $(4,4)$ with $k=3$

Here $\deg g \le k+1$, so flats of dimension $k+2$ are needed. The Lean file lists five explicit
flats (`Iso2`, `Low2`, `Iso3`, `One3`, `Low3`), each $C + \sum_j t_j G_j$ with $k+2$ generators:

| Flat | Space | rank $C$ | ranks of the other points |
|---|---|---|---|
| `Iso2` | $M_3$ | 1 | 2 |
| `Low2` | $M_3$ | 0 | 1–2 |
| `Iso3` | $M_4$ | 2 | 3 |
| `One3` | $M_4$ | 1 | 2–3 |
| `Low3` | $M_4$ | 0 | 1–3 |

`Iso2` and `Iso3` were found by computer search; `verify.py` §5 checks all points of all five flats.
Ranks are certified in Lean by counting kernel vectors ($|\ker X| = 2^{N - \mathrm{rank} X}$,
`kerCard`) with `decide`. Applying the step lemma at ranks $k-1, \dots, 0$ in turn shows that
$\det L$ vanishing on rank $k$ vanishes on all lower ranks. Hence no exceptional map exists on
$M_3$ for $k = 2$ or on $M_4$ for $k = 3$, for any $p, q$.
(Lean: `no_preserver_square_two`, `no_preserver_square_three`.)

## Combining

For $m, n \ge k$: if $\max(m,n) \ge k+2$, Corollary 3 applies. Otherwise $m, n \in \{k, k+1\}$; the
shapes $(k,k)$, $(k,k+1)$, $(k+1,k)$ have exceptional maps by Part 1, and $(k+1,k+1)$ has none for
$k = 2, 3$ by Part 3.

## Open case

$m = n = k+1$, $k \ge 4$. By the argument of Part 3 it would suffice to find, in $M_{k+1}(F)$, a
$(k+2)$-dimensional flat through a rank-$(k-1)$ matrix whose other points all have rank $k$, together
with $(k+2)$-flats for the lower ranks $s \le k-2$. The latter exist for every $k$: place the flat of
Part 2 (with $n = k+1$) in rows $0..s-1$ and $k$ of $M_{k+1}$ and add a free entry $u$ at position
$(s, s+1)$; every other point has rank $s+1$ or $s+2 \le k$ (for $u = 0$ this is the flat lemma; for
$u = 1$ the first $s$ rows are independent and span a subspace of $\langle e_0, \dots, e_s \rangle$
not containing $e_{s+1}$; `verify.py` §5b checks $k \le 6$). No isolating flat at rank $k-1$ is known
for $k \ge 4$.
