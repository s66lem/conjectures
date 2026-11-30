# Proof: identification index of non-symmetric caterpillars

## Setting

R. Wang, *Graph identification index*, *Utilitas Math.* **125** (2025), 109–119, [doi:10.61091/um125-08](https://doi.org/10.61091/um125-08) (arXiv:2410.07019v1, where the problem is numbered 2.9).

Let $G$ have diameter $d$ and let $f : V \to \mathbb Z$. The string of $v$ is the $d$-vector $S(v)$ whose $e$-th coordinate $S_e(v)$ is the sum of $f(w)$ over the vertices $w$ at distance $e$ from $v$. $f$ is an ID assignment if all strings are distinct, and $IDI(G)$ is the least $|f(V)|$ over ID assignments.

A caterpillar has spine $s_1, \dots, s_n$ (a path) and $L_i \ge 0$ leaves attached to $s_i$, with $L_1, L_n \ge 1$. Let $L = \max_i L_i$. The caterpillar is symmetric if $L_j = L_{n+1-j}$ for all $j$.

**Problem 2.8.** Determine $IDI(G)$ for a non-symmetric caterpillar.

## Theorem

Every non-symmetric caterpillar has $IDI(G) = L$. The value is attained by $f(s_i) = 1$ for all $i$ and ranks $1, 2, \dots, L_i$ on the leaves of $s_i$.

Together with Theorem 2.7 of the paper (symmetric caterpillars have $IDI = L$ if $L \ge 2$ and $IDI = 2$ if $L = 1$), this determines $IDI$ for all caterpillars. For $L = 1$ the assignment is constant, so a non-symmetric caterpillar with at most one leaf per spine vertex is distance-degree injective.

## Distances

A non-symmetric caterpillar has $n \ge 2$. For spine vertices and leaves:

- $d(s_i, s_j) = |i - j|$;
- $d(s_i, u) = |i - j| + 1$ for a leaf $u$ on $s_j$;
- $d(u, u') = |i - j| + 2$ for distinct leaves $u$ on $s_i$ and $u'$ on $s_j$.

The walks along the spine give the upper bounds. For the lower bounds, the right-hand side $F(\cdot)$ (distance from a fixed vertex) changes by at most $1$ along each edge, so every walk is at least as long as $F$ at its endpoint. The diameter is $n + 1$, realized by a leaf on $s_1$ and a leaf on $s_n$.

## Lower bound

$IDI \ge 1$ trivially. Two leaves $u, u'$ on the same $s_k$ have $d(u, w) = d(u', w)$ for every $w \notin \{u, u'\}$, and $d(u, u') = 2$. If $f(u) = f(u')$, then $S_e(u) = S_e(u')$ for $e \ne 2$, and $S_2(u) + f(u) = S_2(u') + f(u')$. So $S(u) = S(u')$. Hence the $L_k$ leaves on $s_k$ have distinct ranks, and $|f(V)| \ge L$.

## Upper bound

Fix the assignment above. It uses the ranks $\{1, \dots, L\}$, so exactly $L$ values. Let $\lambda_j = L_j(L_j+1)/2$ for $1 \le j \le n$ and $\lambda_j = 0$ otherwise. This is the rank sum of the leaves on $s_j$. It is strictly increasing in $L_j$. Let $I(j) = 1$ for $1 \le j \le n$ and $0$ otherwise. From the distance formulas:

- $S_1(s_k) = I(k-1) + I(k+1) + \lambda_k$, and for $t \ge 1$, $S_{t+1}(s_k) = I(k-t-1) + I(k+t+1) + \lambda_{k-t} + \lambda_{k+t}$;
- for a leaf $u$ of rank $r$ on $s_k$: $S_1(u) = 1$, and $S_{t+2}(u) = S_{t+1}(s_k)$ for $t \ge 1$.

Let $x \ne y$. We show $S(x) \ne S(y)$.

1. *Leaf and spine vertex.* $S_1(\text{leaf}) = 1$. Every $S_1(s_k) \ge 2$: $s_k$ has a spine neighbour, and either a second spine neighbour or (for $k \in \{1, n\}$) at least one leaf.
2. *Two spine vertices $s_k, s_{k'}$ with $S_e(s_k) = S_e(s_{k'})$ for $2 \le e \le n$.* Let $m_k = \max(k - 1, n - k)$. All ranks are positive, so $S_{t+1}(s_k) > 0$ for $t = m_k$, since $\lambda_1 > 0$ or $\lambda_n > 0$ appears there. $S_{t+1}(s_k) = 0$ for $t > m_k$. Also $1 \le m_k \le n - 1$. Hence $m_k = m_{k'}$, so either $k = k'$ or $k + k' = n + 1$. In the mirror case, assume $k < k'$. The $I$-terms agree, because $I(j) = I(n+1-j)$. Put $c(j) = \lambda_j - \lambda_{n+1-j}$. The equalities for $1 \le t \le n - 1$ give $c(k - t) + c(k + t) = 0$. For $t \ge n$ all four terms vanish. So $c(2k - j) = -c(j)$ for every $j \ne k$. Also $c(n+1-j) = -c(j)$, $c$ has finite support, and $2k < n + 1$. By the lemma below $c \equiv 0$. So $\lambda$, and hence $(L_j)$, is palindromic, which contradicts non-symmetry.
3. *Two spine vertices with $S(s_k) = S(s_{k'})$.* This is case 2, since the diameter is $n + 1 \ge n$.
4. *Two leaves $u$ on $s_k$ and $u'$ on $s_{k'}$.* For $1 \le t \le n - 1$, $S_{t+1}(s_k) = S_{t+2}(u) = S_{t+2}(u') = S_{t+1}(s_{k'})$, with $t + 2 \le n + 1$. By case 2, $k = k'$. The twin identity $S_2(u) + f(u) = S_2(u') + f(u')$ then gives $f(u) = f(u')$, so $u$ and $u'$ have the same rank and $u = u'$.

The case $t = 0$ is not used in case 4. This matters because $S_2(u) = S_1(s_k) - f(u)$.

## Two-reflection lemma

**Lemma.** Let $c : \mathbb Z \to \mathbb Z$ have finite support. Let $N, k \in \mathbb Z$ with $2k < N$. Suppose $c(N - j) = -c(j)$ for all $j$, and $c(2k - j) = -c(j)$ for all $j \ne k$. Then $c \equiv 0$.

*Proof.* Let $p = N - 2k > 0$. For $j \ne k$,
$c(j + p) = c(N - (2k - j)) = -c(2k - j) = c(j)$.

- If $j > k$, then $j + ip > k$ for all $i \ge 0$, so $c(j) = c(j + mp)$ for every $m \ge 0$. This is $0$ for large $m$.
- If $j \le k$, then $j - ip < k$ for all $i \ge 1$. Applying the relation at $j - ip$ gives $c(j - mp) = c(j)$ for every $m \ge 0$. This is $0$ for large $m$. ∎

The problem uses $N = n + 1$ with 1-indexed spine positions. The Lean file uses 0-indexed positions and $N = n - 1$.

## Lean theorem map

File: [`lean/Conjectures/WangCaterpillarIDIndex.lean`](../../lean/Conjectures/WangCaterpillarIDIndex.lean). Spine positions are `0, …, n - 1`.

| Statement | Lean |
|---|---|
| Definitions | `diam`, `rankString`, `IsIDAssignment`, `IDI`, `caterpillar`, `IsPalindromic` |
| Connectedness | `caterpillar_connected` |
| Distances | `caterpillar_dist` (closed form `D`), `caterpillar_dist_self`, `caterpillar_dist_spine`, `caterpillar_dist_spine_leaf`, `caterpillar_dist_leaf_leaf` |
| Diameter $n + 1$ (for $n \ge 2$) | `caterpillar_diam` |
| Twin leaves need distinct ranks | `twin_rank_ne`, `sup_le_card` |
| Lower bound | `idi_lower_bound` |
| Two-reflection lemma | `two_reflection_lemma` |
| Spine strings, mirror case | `str_spine_closed`, `spine_pos`, `spine_zero`, `mirror`, `spine_eq` |
| Assignment uses $L$ ranks | `canonicalAssignment_card` |
| Assignment is an ID assignment | `canonicalAssignment_isID` |
| Main theorem | `wang_problem_2_8` |
| $L = 1$: all-ones is an ID assignment, $IDI = 1$ | `nonsymmetric_caterpillar_ddi` |

`caterpillar_diam` assumes $n \ge 2$, because $n = 1$, $L_1 = 1$ gives $K_2$ with diameter $1$. Non-symmetry forces $n \ge 2$ (`two_le_of_not_palindromic`).
