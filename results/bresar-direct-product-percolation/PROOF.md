# Proof: Problems 3 and 4 of Brešar–Hedžet–Herrman are false

Source: B. Brešar, J. Hedžet, R. Herrman, *Bootstrap percolation and $P_3$-hull number in direct
products of graphs*, Discuss. Math. Graph Theory **46** (2026) 257–278,
[doi:10.7151/dmgt.2603](https://doi.org/10.7151/dmgt.2603), [arXiv:2403.10957v2](https://arxiv.org/abs/2403.10957).

## Definitions

For $r \ge 2$, $r$-neighbour bootstrap percolation infects, in each step, every vertex with at least
$r$ infected neighbours. A set $S$ *percolates* if all vertices become infected; $m(G,r)$ is the least
size of a percolating set. In the direct product $G \times H$, $(g,h) \sim (g',h')$ iff $gg' \in E(G)$
and $hh' \in E(H)$.

> **Problem 3.** Let $G, H$ be connected graphs, one of which is not bipartite. Is it true that
> $m(G \times H, r) \le m(G,r)\, m(H,r)$?
>
> **Problem 4.** Is it true that $\min\{m(G,r), m(H,r)\} \le m(G \times H, r)$?

**Infection times.** If $S$ percolates, fix a function $\tau$ giving each vertex its first infection
round. Every $v \notin S$ has at least $r$ neighbours $u$ with $\tau(u) < \tau(v)$. All lower bounds
below use only this property (Lean: `exists_time`, `exists_timed`).

**Forced vertices.** A vertex of degree $< r$ lies in every percolating set.

## Problem 4

**Proposition 3 of the paper** (`layer_percolates`). If $\delta(G) \ge r$ and $H$ is connected, then
every layer $V(G) \times \{h_0\}$ percolates $G \times H$: if the layer at $h$ is infected and
$h' \sim h$, then $(g,h')$ has the $\deg g \ge r$ infected neighbours $(g',h)$, $g' \sim g$.

**Theorem 1** (`directProd_percNum_eq_r`). Let $r \ge 2$, let $G, H$ be connected graphs containing
cliques $K = \{f_0, \dots, f_r\}$ and $K' = \{p_0, \dots, p_r\}$, and let $\delta(G) \ge r$. Then
$m(G \times H, r) = r$.

*Proof.* Fewer than $r$ infected vertices infect nothing, and $|V(G \times H)| > r$, so
$m \ge r$. For the upper bound let $a = f_0$ and $S = \{(a, p_0), \dots, (a, p_{r-1})\}$.

- (A) For $x \in K \setminus \{a\}$, $(x, p_r)$ is adjacent to all $r$ seeds.
- (B) For $x \in K \setminus \{a\}$ and $i < r$, $(x, p_i)$ is adjacent to the $r - 1$ seeds
  $(a, p_j)$, $j \ne i$, and to $(x', p_r)$ for any $x' \in K \setminus \{a, x\}$, which is infected
  by (A). This is $r$ infected neighbours.
- (C) $(a, p_r)$ is adjacent to the $r$ vertices $(f_1, p_i)$, $i < r$, infected by (B).
- (D) So $K \times K'$ is infected. If $\{g\} \times K'$ is infected and $g' \sim g$, then
  $(g', p_i)$ is adjacent to the $r$ vertices $(g, p_j)$, $j \ne i$. Since $G$ is connected,
  $V(G) \times K'$ is infected, in particular the layer at $p_0$, which percolates by
  Proposition 3. ∎

**Clique chains.** Let $Q_t^{(r)}$ (`cliqueChain r t`) consist of $t$ copies $B_0, \dots, B_{t-1}$
of $K_{r+1}$ on vertex set $\{0, \dots, r\}$, with vertex $1$ of $B_i$ joined to vertex $0$ of
$B_{i+1}$. It is connected, contains a triangle, has $\delta = r$ and contains $K_{r+1}$.

**Lemma (block bound,** `cliqueChain_percNum_ge_block`**).** $m(Q_t^{(r)}, r) \ge (r-1)t + 1$.

*Proof.* Let $S$ percolate, with infection times $\tau$, and let $s_i = |S \cap B_i|$. Each vertex
has at most one neighbour outside its block. Suppose $s_i < r$ and let $v$ be the earliest-infected
vertex of $B_i \setminus S$ (nonempty since $|B_i| = r + 1$). Its earlier neighbours inside $B_i$
are seeds, so at most $s_i$ of them; at most one earlier neighbour $w$ is outside $B_i$. Hence
$s_i \ge r - 1$, and since $s_i < r$, the outside neighbour $w$ exists with $\tau(w) < \tau(v)$.
So $v$ is an endpoint of a bridge and $w$ the other endpoint.

Map each such block to the index of that bridge. Two blocks cannot map to the same bridge: the
bridge would join the two chosen vertices $v, v'$, with $\tau(v') < \tau(v)$ and
$\tau(v) < \tau(v')$. There are $t - 1$ bridges, so at most $t - 1$ blocks have $s_i < r$, and
$|S| = \sum s_i \ge (r-1)t + 1$. ∎

Since $(r-1)(r-2) \ge 0$ gives $r(r+1)/2 - 1 \le r(r-1)$, the block bound implies the potential form
$r\, m(Q_t^{(r)}, r) \ge t(r(r+1)/2 - 1) + 1$ (`cliqueChain_percNum_ge`).

For $r = 2$ the seeds $\{(0,0)\} \cup \{(i,2) : i < t\}$ percolate block by block, so
$m(Q_t^{(2)}, 2) = t + 1$ (`cliqueChain_two_percNum`).

**Corollary** (`problem_4_false_all_r`, `problem_4_smallest`). For every $r \ge 2$ and $M$, the graph
$G = Q_{r+M}^{(r)}$ is connected, non-bipartite, has $\delta(G) \ge r$, and satisfies
$m(G \times G, r) = r$ while $m(G, r) \ge (r-1)(r+M) + 1 \ge r + M$. The smallest instance is two
triangles joined by an edge: $m(G,2) = 3 > 2 = m(G \times G, 2)$.

## Problem 3

**Graphs.** $K_{1,k}$ (`starGraph k`) has centre $z$ and leaves $\ell_1, \dots, \ell_k$. $H_t$
(`Ht t`, $t \ge 1$) has units $i = 1, \dots, t$, each a triangle $a_i b_i c_i$ with leaves $p_i, q_i$
at $a_i$ and $s_i$ at $b_i$; for $i < t$ a connector $y_i$ is adjacent to $c_i$ and $c_{i+1}$ and
carries leaves $u_i, w_i$. $H_t$ is connected, non-bipartite, has $9t - 3$ vertices and $5t - 2$
leaves.

**Factors.** $m(K_{1,k}, 2) = k$ for $k \ge 2$ (`starGraph_percNum`): the leaves are forced and
infect $z$. $m(H_t, 2) = 5t - 2$ (`Ht_percNum`): the leaves are forced and infect $a_i$, then $b_i$,
then $c_i$, and each $y_i$.

**Theorem 2** (`problem_3_theorem_2`). For $k \ge 2$, $t \ge 1$:
$m(K_{1,k} \times H_t, 2) = k(5t-2) + t$.

In the product, $(z, h) \sim (\ell_j, h')$ iff $h \sim h'$; there are no other edges.

*Upper bound* (`PG_upper`). Let $F$ be the $k(5t-2)$ vertices $(\ell_j, \lambda)$, $\lambda$ a leaf,
and take $F \cup \{(z, c_i)\}$. In order: $(z, a_i)$ from $(\ell_j, p_i), (\ell_j, q_i)$;
$(z, b_i)$ from two copies of $s_i$; $(z, y_i)$ from $(\ell_j, u_i), (\ell_j, w_i)$;
$(\ell_j, c_i)$ from $(z,a_i), (z,b_i)$; $(\ell_j, a_i)$ from $(z,b_i),(z,c_i)$; $(\ell_j, b_i)$
from $(z,a_i),(z,c_i)$; $(z, p_i), (z, q_i)$ from two copies of $a_i$ and $(z, s_i)$ from two
copies of $b_i$; $(\ell_j, y_i)$ from $(z,c_i),(z,c_{i+1})$; $(z,u_i),(z,w_i)$ from two copies of
$y_i$.

*Lower bound* (`PG_lower`). Let $S$ percolate with infection times $\tau$. $F \subseteq S$ since
these vertices have degree 1. Partition the remaining vertices of interest into regions:

- unit region $U_i = \{(\ell_j, a_i), (\ell_j, b_i)\}_j \cup \{(z, c_i), (z, p_i), (z, q_i), (z, s_i)\}$;
- connector region $C_i = \{(\ell_j, y_i)\}_j \cup \{(z, u_i), (z, w_i)\}$.

These regions, $F$, and the rest are disjoint (Lean: the labelling `κ`). We show
$\sum_i |S \cap U_i| + \sum_i |S \cap C_i| \ge t$.

**Claim 1** (`claim_unit`, `unit_passive`). If $S \cap U_i = \emptyset$, then $(z, c_i)$ is infected
before every other vertex of $U_i$, and it has two earlier neighbours, both copies $(\ell_j, y)$ of
adjacent connector centres. Indeed, by induction on $\tau$: $(\ell_j, a_i)$ has neighbours
$(z, b_i)$ and $(z, c_i), (z, p_i), (z, q_i) \in U_i$, so one of its two earlier neighbours lies in
$U_i$; similarly for $(\ell_j, b_i)$; $(z, p_i), (z, q_i), (z, s_i)$ have all neighbours in $U_i$.
The neighbours of $(z, c_i)$ outside $U_i$ are the copies of $y_{i-1}$ and $y_i$.

Write $T_i = \tau(z, c_i)$. For connector $i$ let $L_i$ be the number of copies of $y_i$ infected
before $T_i$, $R_i$ the number infected before $T_{i+1}$, and $x_i = |S \cap C_i|$.

**Claim 2** (`conn_ineq`). $\min(L_i, 2) + \min(R_i, 2) \le 2 x_i$.

- $x_i \ge 2$: trivial.
- $x_i = 0$, or $x_i = 1$ with the seed a copy $(\ell_{j_0}, y_i)$ (`claim_conn_copy`): every other
  vertex of $C_i$ is infected after both $T_i$ and $T_{i+1}$. By induction on $\tau$: $(z, u_i)$ and
  $(z, w_i)$ need two earlier copies of $y_i$, at least one not the seed; a non-seed copy needs two
  earlier neighbours among $(z,c_i), (z,c_{i+1}), (z,u_i), (z,w_i)$, and if neither is $(z,u_i)$ or
  $(z,w_i)$ both are the $c$'s. So $L_i, R_i \le x_i$. (For $x_i = 0$ apply this with any
  $j_0 \ne j$, using $k \ge 2$, to get $L_i = R_i = 0$.)
- $x_i = 1$ with the seed $(z, u_i)$ or $(z, w_i)$ (`claim_conn_one`): every copy is infected after
  $\min(T_i, T_{i+1})$, by the same induction, since two distinct earlier neighbours cannot both be
  the seed. So $L_i = 0$ or $R_i = 0$, and the left side is at most $2$.

**Counting.** For each unit $i$ (`unit_ineq`),
$2 \le 2|S \cap U_i| + \min(R_{i-1}, 2) + \min(L_i, 2)$ (terms for missing connectors are $0$): if
$S \cap U_i \ne \emptyset$ this is clear, and otherwise Claim 1 gives two earlier copies, from the
left or the right connector. Summing over units and applying Claim 2 to each connector,
$2t \le 2 \sum_i |S \cap U_i| + 2 \sum_i x_i$. Hence
$|S| \ge |F| + t = k(5t-2) + t$. ∎

**Corollary** (`problem_3_false_unbounded_gap`, `problem_3_smallest`).
$m(K_{1,k} \times H_t, 2) - m(K_{1,k}, 2)\, m(H_t, 2) = t$, so the additive gap is unbounded. The
smallest case is $P_3 \times H_1$: $7 > 6$. Here $H_t$ is non-bipartite and both factors are connected.

## Remarks

- If $\delta(G) \ge r$ or $\delta(H) \ge r$, Proposition 2 of the paper gives
  $m(G \times H, r) \le 2 m(G,r) \le m(G,r) m(H,r)$, so every counterexample to Problem 3 needs both
  minimum degrees below $r$.
- The ratio $m(K_{1,k} \times H_t, 2) / (m(K_{1,k},2)\, m(H_t,2))$ tends to $1 + 1/(5k)$. Whether
  $m(G \times H, 2) / (m(G,2)\, m(H,2))$ can be unbounded is open.
- Problem 5 of the paper ($m(C_n \times P_m, 2) = n$) was resolved elsewhere and is not treated here.
