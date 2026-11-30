# Proof: $\gamma_2(B_n) = 2n$ for every even $n \ge 2$

**Source.** P. A. Burchett, *k-domination and k-tuple total domination for some chessboard
graphs*, Utilitas Math. 124 (2025) 53–81, doi:10.61091/um124-04, Conjecture 5.1.

## Definitions

$B_n$ has vertex set $\{0,\dots,n-1\}^2$; distinct squares $p, q$ are adjacent iff
$p_1 - p_2 = q_1 - q_2$ (same diagonal) or $p_1 + p_2 = q_1 + q_2$ (same antidiagonal).
A set $S$ is *2-dominating* if every square outside $S$ has at least two neighbours in $S$, and
$\gamma_2(B_n)$ is the least size of such a set.

**Theorem.** For $n = 2m$, $m \ge 1$: $\gamma_2(B_n) = 2n$.

## Upper bound

Let $U$ be the two border columns $j = 0$ and $j = n-1$, so $|U| = 2n$. Take $v = (i, j) \notin U$,
so $0 < j < n-1$. The diagonal of $v$ meets $U$ at $(i-j, 0)$ if $i \ge j$ and at
$(i + n-1-j, n-1)$ otherwise. The antidiagonal meets $U$ at $(i+j, 0)$ if $i + j \le n-1$ and at
$(i+j-(n-1), n-1)$ otherwise. Both hits differ from $v$ because $v \notin U$. They differ from
each other because a square on both lines of $v$ is $v$. So $v$ has two neighbours in $U$.

## Lower bound

**Colour classes.** Adjacent squares have the same colour $(p_1 + p_2) \bmod 2$. The map
$\rho(i, j) = (i, n-1-j)$ exchanges diagonals and antidiagonals, so it is an automorphism of
$B_n$. Since $n$ is even it swaps the two colours. If $S$ is 2-dominating, then $S_0$, the colour-0
part of $S$, 2-dominates the colour-0 class, because the neighbours of a colour-0 square have
colour 0. The same holds for the colour-0 part of $\rho(S)$, which is $\rho$ of the colour-1 part
of $S$. So it suffices to prove:

**Lemma.** If $T$ is a set of colour-0 squares such that every colour-0 square outside $T$ has
at least two neighbours in $T$, then $|T| \ge n = 2m$.

*Proof.* Write $D(d)$ for the number of squares of $T$ with $i - j = d$ and $A(e)$ for the number
with $i + j = e$.

(★) Every colour-0 square $v$ satisfies $D(i_v - j_v) + A(i_v + j_v) \ge 2$. If $v \in T$, both
terms are at least 1. Otherwise the neighbours of $v$ in $T$ lie on its diagonal or its
antidiagonal, and there are at least two of them.

Colour-0 diagonals are $d = 2a$ with $|a| \le m-1$. Colour-0 antidiagonals are $e = 2b$ with
$0 \le b \le 2m-1$. Counting $T$ by diagonals and by antidiagonals gives

$$|T| = D(0) + \sum_{t=1}^{m-1} \bigl(D(2t) + D(-2t)\bigr)
      = A(0) + A(4m-2) + \sum_{t=1}^{m-1} \bigl(A(2t) + A(4m-2-2t)\bigr).$$

Consider the colour-0 squares

- $M_1$: $(0,0)$, $(2t, 0)$ and $(2m-1-2t, 2m-1)$ for $1 \le t \le m-1$;
- $M_2$: $(2m-1, 2m-1)$, $(2m-1, 2m-1-2t)$ and $(0, 2t)$ for $1 \le t \le m-1$.

In the model where colour-0 squares are the edges of the bipartite graph between diagonals and
antidiagonals, $M_1$ and $M_2$ are matchings of size $2m-1$. Both cover every diagonal. $M_1$
misses only the antidiagonal $4m-2$, and $M_2$ misses only the antidiagonal $0$. Applying (★)
to these squares gives, for each $1 \le t \le m-1$,

$$D(2t) + A(2t) \ge 2,\quad D(-2t) + A(4m-2-2t) \ge 2,\quad
  D(2t) + A(4m-2-2t) \ge 2,\quad D(-2t) + A(2t) \ge 2,$$

together with $D(0) + A(0) \ge 2$ and $D(0) + A(4m-2) \ge 2$.

Let $Y_t = D(2t) + D(-2t)$ and $Z_t = A(2t) + A(4m-2-2t)$. The first two inequalities give
$Y_t + Z_t \ge 4$. If $Y_t + Z_t = 4$, all four inequalities are equalities, so
$D(2t) = D(-2t)$ and $Y_t$ is even. Hence $Y_t + Z_t \ge 4 + (Y_t \bmod 2)$.

Suppose $|T| \le 2m-1$. Adding the two counts of $|T|$ gives

$$2|T| = D(0) + A(0) + A(4m-2) + \sum_t (Y_t + Z_t)
       \ge D(0) + A(0) + A(4m-2) + 4(m-1) + \sum_t (Y_t \bmod 2).$$

So $D(0) + A(0) + A(4m-2) + \sum_t (Y_t \bmod 2) \le 2$. With $D(0) + A(0) \ge 2$ and
$D(0) + A(4m-2) \ge 2$ this forces $A(0) = A(4m-2) = 0$, $D(0) = 2$, and every $Y_t$ even.
Then $|T| = 2 + \sum_t Y_t$ is even, while $2|T| \ge 2 + 4(m-1)$ gives $|T| \ge 2m-1$, so
$|T| = 2m-1$ is odd. This is a contradiction, so $|T| \ge 2m$. $\square$

Applying the lemma to both colours gives $|S| \ge 2 \cdot 2m = 2n$ for every 2-dominating $S$.
With the upper bound, $\gamma_2(B_n) = 2n$. $\blacksquare$

## Lean theorem map

File: `lean/Conjectures/BurchettBishopTwoDomination.lean`, namespace `BurchettBishopTwoDomination`.

| Statement | Lean |
|---|---|
| $B_n$, 2-domination, $\gamma_k$ | `bishopGraph`, `IsKDom`, `kDomNum` |
| `Finset.univ` is $k$-dominating | `isKDom_univ`, `kDomSizes_nonempty` |
| Upper bound (border columns) | `upperSet`, `upperSet_isKDom`, `upperSet_card`, `bishop_twoDom_upper_bound` |
| $\rho$ is an automorphism; colour swap | `flipCol`, `flipCol_adj`, `isKDom_image_flipCol` |
| Colour-0 part 2-dominates its class | `col0`, `col0_twoDom` |
| (★) | `star` |
| Diagonal / antidiagonal counts | `diag_sum`, `anti_sum` |
| Lemma (one colour class, via $M_1$, $M_2$) | `colorClass_twoDom_lower` |
| $\vert S\vert \ge 4m$ | `bishop_twoDom_lower_bound` |
| Theorem | `burchett_conjecture_5_1` |

In Lean the board coordinates are `Fin (2 * m)`. The diagonal of $(i, j)$ is indexed by the
natural number $i + (2m - 1) - j$, so $D(2t)$ and $D(-2t)$ are `dCount k T (2k+1+2t)` and
`dCount k T (2k+1-2t)` with $m = k + 1$.
