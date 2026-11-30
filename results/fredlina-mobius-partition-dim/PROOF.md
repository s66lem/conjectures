# Proof: partition dimension of Möbius ladders, and burger graphs $B(n,1)$

Source: K. Q. Fredlina, P. E. Putri, E. T. Baskoro, *On the dominating partition dimension of Möbius ladders and burger graphs*, Electron. J. Graph Theory Appl. **14**(2) (2026) 455–469, DOI [10.5614/ejgta.2026.14.2.13](https://doi.org/10.5614/ejgta.2026.14.2.13). The paper proves $\gamma_p(M_n) = 4$ (even $n \ge 4$) and $\gamma_p(B(n,1)) = 4$ ($n \ge 4$), and asks:

> **Problem 1.** Determine $p(M_n)$ and $p(B(n, 1))$. In particular, for which values of $n$ do we have $\gamma_p = p + 1$?

## Definitions

For a connected graph $G$ and an ordered partition $\Pi = (S_1, \dots, S_k)$ into nonempty classes, $r(v \mid \Pi) = (d(v, S_1), \dots, d(v, S_k))$ with $d(v, S) = \min_{u \in S} d(v, u)$. $\Pi$ is resolving if $r(\cdot \mid \Pi)$ is injective, and $p(G)$ is the least such $k$. Two vertices in different classes always have different representations (each has a $0$ exactly in its own class), so $\Pi$ is resolving iff the representations are distinct inside every class.

$M_{2m}$ ($m \ge 2$) has vertices $\mathbb{Z}_{2m}$ and edges $i \sim i \pm 1$, $i \sim i + m$. $B(n, q)$ has vertices $v_1, \dots, v_n, u_1, \dots, u_n$, cycle edges $v_i v_{i+1}$ and $u_i u_{i+1}$ (indices mod $n$), and edges $v_i u_{\sigma(i)}$, for a permutation $\sigma$ with $|\sigma(i) - i| \le q$ and $\sigma(1) = q + 1$.

## Results

**Theorem 1.** $p(M_{2m}) = 4$ for $m \in \{2, 3, 4\}$ and $p(M_{2m}) = 3$ for every $m \ge 5$. Combined with $\gamma_p(M_n) = 4$, $\gamma_p(M_n) = p(M_n) + 1$ holds exactly for $n \ge 10$; for $n \in \{4, 6, 8\}$, $\gamma_p = p = 4$.

**Theorem 2.** For $n = 4$, $\sigma_{\min} = (1\,2)$ and $\sigma_{\text{full}} = (1\,2)(3\,4)$ are admissible for $q = 1$, and $p(B(4,1)) = 4$ for $\sigma_{\min}$ while $p(B(4,1)) = 3$ for $\sigma_{\text{full}}$. So $p(B(n, 1))$ is not determined by $n$ alone. (At $n = 5$ the values swap: $3$ for $\sigma_{\min}$, $4$ for $(1\,2)(3\,4)$; checked by `verify.py`.)

The value of $p(B(n,1))$ for general admissible $\sigma$ is left open. SAT computations in the working notes indicate $\sigma_{\min}$ gives $3$ and $(1\,2)(3\,4)\cdots$ gives $4$ for $5 \le n \le 25$; that is not proved here.

## Lemma 1 (distance)

Let $c(i, j) = \min(|i - j|, 2m - |i - j|) \in [0, m]$. Then $d(i, j) = \min(c, m + 1 - c)$.

*Proof.* Fix $i$ and let $f(u) = \min(c(i,u), m + 1 - c(i,u))$. Then $f(i) = 0$ and $f(u) > 0$ for $u \ne i$. Along a cycle edge $c$ changes by at most $1$; along a rung $c(i, u + m) = m - c(i, u)$. In both cases $f$ changes by at most $1$, so $f(u) \le d(i, u)$ by induction along any walk. Conversely, for $u \ne i$: if $2c \le m + 1$ the cycle neighbour of $u$ toward $i$ has $c$ one smaller and $f$ one smaller; otherwise the rung neighbour $u \pm m$ has $c' = m - c$ and $f = m - c = f(u) - 1$. Descending gives a walk of length $f(u)$. ∎

## Lower bound $p(M_{2m}) \ge 3$

Let $G$ be connected with every vertex of degree at least $3$. A single class gives every vertex the representation $(0)$. Suppose $(S_1, S_2)$ is resolving. By connectivity some edge $xy$ has $x \in S_1$, $y \in S_2$, so $r(x) = (0, 1)$. Choose distinct neighbours $w_1, w_2$ of $x$ other than $y$. If $w_t \in S_2$, then $r(w_t) = (1, 0) = r(y)$, a contradiction. So $w_1, w_2 \in S_1$, and $d(w_t, S_2) \in \{1, 2\}$ (at most $2$ through $x, y$). The value $1$ would give $r(w_t) = (0,1) = r(x)$. Hence $r(w_1) = r(w_2) = (0, 2)$, a contradiction. So $p(G) \ge 3$, and $M_{2m}$ is cubic.

## Upper bound for $m \ge 6$

Write $a(v) = d(v, S_2)$, $b(v) = d(v, S_3)$; $S_1$ is everything else.

**Pattern A ($m$ even):** $S_2 = \{0, m\}$, $S_3 = \{1, 2\}$.
**Pattern A$'$ ($m$ odd):** $S_2 = \{0, m - 1, m\}$, $S_3 = \{1, 2\}$.

By Lemma 1, $a$ and $b$ are minima of explicit piecewise-linear terms. For $v \in S_1$ they take the following values (the same for both patterns except where noted):

| region | $a(v)$ | $b(v)$ |
|---|---|---|
| $3 \le v \le m - 1$ (A), $3 \le v \le m - 2$ (A$'$) | $\min(v, m - v)$ (A), $\min(v, m - 1 - v)$ (A$'$) | $\min(v - 2, m + 2 - v)$ |
| $v = m + 1$ | $1$ | $1$ |
| $m + 2 \le v \le 2m - 1$ | $\min(v - m, 2m - v)$ | $\min(v - m - 1, 2m + 1 - v)$ |

These regions cover $S_1$. In each region the cyclic distances to $0, 1, 2, m - 1, m$ are linear in $v$ and $m$; substituting them into Lemma 1 gives the table. A check of all pairs of regions shows the pairs $(a, b)$ are distinct on $S_1$ (for A this uses that $m$ is even: the only value with $a = b$ in the first region is $v = m/2 + 1$, and it differs from $(1,1)$ because $m \ge 6$).

On $S_2$: $b(0) = 1$, $b(m) = \min(\min(m-1, 2), \min(m-2, 3)) = 2$, and for A$'$ $b(m-1) = 3$ (using $m \ge 7$). On $S_3$: $a(1) = 1$, $a(2) = 2$. So both patterns are resolving, and $p(M_{2m}) \le 3$.

## Small cases

- $m = 5$ ($n = 10$): $S_2 = \{3, 7, 8\}$, $S_3 = \{4, 5, 9\}$ is resolving (direct check).
- $m = 2, 3, 4$: no resolving 3-partition exists (exhaustive search over labelings with vertex $0$ in class $1$; any resolving partition can be relabelled to have this form). Resolving 4-partitions: $M_4$: singletons; $M_6$: $\{0,1\},\{2,3\},\{4\},\{5\}$; $M_8$: $\{0,1,2,4,5\},\{3\},\{6\},\{7\}$.

This proves Theorem 1. ∎

## Burger graphs $B(4, 1)$

Index $v_i \mapsto i - 1$ and $u_i \mapsto 3 + i$. The distance tables of both graphs are listed in `verify.py` and in the Lean file, where they are certified edge by edge. Both graphs are cubic and connected, so $p \ge 3$ by the lower-bound argument. For $\sigma_{\text{full}}$, the partition $S_2 = \{u_2, u_3\}$, $S_3 = \{u_4\}$, $S_1$ the rest, is resolving, so $p = 3$. For $\sigma_{\min}$, exhaustive search shows no resolving 3-partition, and singleton classes $\{u_2\}, \{u_3\}, \{u_4\}$ with the remaining five vertices give a resolving 4-partition, so $p = 4$. ∎

## Formal verification

[`lean/Conjectures/FredlinaMobiusPartitionDim.lean`](../../lean/Conjectures/FredlinaMobiusPartitionDim.lean) proves Theorems 1 and 2 with standard axioms only. Lemma 1 is `mobiusLadder_dist`; the lower bound is `no_small_resolving` / `partitionDim_ge_three`; the table above is `regionA` / `regionO` and injectivity is `injA` / `injO` (Presburger arithmetic); the finite cases use `decide +kernel` on an explicit enumeration of labelings (`no_resolving_of_check`).
