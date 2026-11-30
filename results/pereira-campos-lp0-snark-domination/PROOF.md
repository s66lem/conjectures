# Disproof of Pereira–Campos Conjecture 3.1 on LP0-snarks

## Statement

A. A. Pereira and C. N. Campos, *The domination and independent domination numbers of some families of snarks*,
Ars Math. Contemp. 25 (2025) #P3.01, doi:10.26493/1855-3974.3285.dc4.

- A *block* $B$ is the Petersen graph minus a path $p\,q\,r$. Its vertices of degree 2 are $u, v$ (old neighbours
  of $p$), $w$ (of $q$) and $x, y$ (of $r$); its edges are $ws, wt, vx, vt, xs, su, ty, uy$.
- $G_B$: blocks $B_0, \dots, B_{k-1}$ where $B_i, B_{i+1}$ are joined by parallel link edges
  $\{x_i v_{i+1}, y_i u_{i+1}\}$ or crossing link edges $\{x_i u_{i+1}, y_i v_{i+1}\}$ (indices mod $k$).
- $G_C$: components $K_2$ or $K_{1,3}$, exactly $k$ vertices of degree one $z_0, \dots, z_{k-1}$, and
  $\sigma$ link vertices of degree three. $G_L$ is obtained by identifying $w_i$ with $z_i$.
- $G_L$ is an LP1-snark if it is a snark (connected, bridgeless, cubic, not 3-edge-colourable), and an
  LP0-snark if moreover each component of $G_C$ meets consecutively indexed blocks.
- $\mu$ is the maximum number of disjoint subgraphs $G_T^3$ ($7$ consecutive blocks, $50$ vertices).

**Conjecture 3.1.** If $G$ is an LP0-snark with $7k + \sigma$ vertices, $0 < \sigma \le \lfloor k/3 \rfloor$, then
$\gamma(G) = 2k - \mu$.

Theorem 2.7 of the paper gives $\gamma \le 2k - \mu$, so the conjecture is the matching lower bound.

## Counterexample family

Fix $j \ge 1$, $k = 6j + 7$ (odd). $G_j$ has blocks $B_0, \dots, B_{k-1}$, all links parallel, and central graph
made of $K_2$ on $\{z_{2m}, z_{2m+1}\}$ for $0 \le m \le 3j + 1$ and one $K_{1,3}$ with link vertex $h$ on
$\{z_{k-3}, z_{k-2}, z_{k-1}\}$. So $\sigma = 1 \le \lfloor k/3 \rfloor$, $n = 7k + 1 = 42j + 50$, and every central
component meets consecutive blocks.

### $G_j$ is a snark

$G_j$ is cubic, and every edge lies on a cycle (block edges on the 5-cycles $wsxvt$, $wsuyt$; link and $K_2$
edges on cycles through two adjacent blocks; hub edges on cycles through two hub neighbours), so $G_j$ is
connected and bridgeless.

**Block lemma.** In every proper 3-edge-colouring of $B$ with its five dangling edges, exactly one of the pairs
$\{e_u, e_v\}$, $\{e_x, e_y\}$ is monochromatic.

*Proof.* By the parity lemma each colour appears an odd number of times on the five dangling edges, so the
counts are $(3,1,1)$. If both pairs were monochromatic, two colours would have even counts. Suppose neither is,
say $\{e_u, e_v\} = \{a, b\}$, and let $c$ be the third colour. If $\{e_x, e_y\} = \{a, b\}$, parity forces
$e_w = a$ and $b$ has count 2. So $\{e_x, e_y\} = \{c, a\}$ up to naming and $e_w = a$. Restoring $p, q, r$
with $pq = c$, $rq = b$, $qw = a$ 3-edge-colours the Petersen graph, which is impossible. ∎

Link pair $L_i$ (between $B_{i-1}$ and $B_i$) is the $\{u,v\}$-pair of $B_i$ and the $\{x,y\}$-pair of
$B_{i-1}$. By the lemma, $L_{i+1}$ is monochromatic exactly when $L_i$ is not. Going round the odd cycle gives
$\mathrm{mono}(L_0) = \neg^{k}\,\mathrm{mono}(L_0)$, a contradiction. Hence $G_j$ is not 3-edge-colourable,
for any central graph.

### A small independent dominating set

For block $i \le k - 2$ take $\{w_i\}$, $\{u_i, v_i\}$ or $\{x_i, y_i\}$ according to $i \bmod 3 = 0, 1, 2$; for
block $k-1$ take $\{x_{k-1}, y_{k-1}\}$; for each $K_2$ pair $(2m, 2m+1)$ with $m \equiv 2 \pmod 3$ (types
$(uv, xy)$) add $w_{2m+1}$; add $h$. Then

$$|D| = 5(2j+2) + 2 + j + 1 = 11j + 13 = 2k - (j+1).$$

- $\{u_i, v_i\}$ dominates $B_i \setminus \{w_i\}$ and $x_{i-1}, y_{i-1}$; $\{x_i, y_i\}$ dominates
  $B_i \setminus \{w_i\}$ and $u_{i+1}, v_{i+1}$.
- A $w$-type block $i$ has $s_i, t_i$ covered by $w_i$, $u_i, v_i$ by block $i-1$ (block $k-1$ for $i = 0$) and
  $x_i, y_i$ by block $i+1$.
- Each $K_2$ pair has types $(w, uv)$, $(xy, w)$ or $(uv, xy)$ plus $w_{2m+1}$, so both $w$'s are covered; the
  last three $w$'s are covered by $h$.

$D$ is independent, so $\gamma(G_j) \le i(G_j) \le 11j + 13$.

### Contradiction

Disjoint copies of $G_T^3$ have $50$ vertices each, so $50\mu \le n = 42j + 50$ under any reading of
"$G_T^3$ subgraph". Then

$$2k - \mu - \gamma \ge (j + 1) - \mu \ge j - \lfloor 21j/25 \rfloor = \lceil 4j/25 \rceil = \lfloor (4j+24)/25 \rfloor \ge 1.$$

The gap is unbounded. Under the paper's block-aligned reading $\mu(G_j) = 1$ and the gap is $j$.

Smallest case $j = 1$: $k = 13$, $n = 92$, $\sigma = 1$, $\mu \le 1$, and $\gamma = i = 24$ (exact, frontier DP),
while the conjecture predicts $26 - \mu \ge 25$:

$D = \{w_0, u_1, v_1, x_2, y_2, w_3, u_4, v_4, x_5, y_5, w_5, w_6, u_7, v_7, x_8, y_8, w_9, u_{10}, v_{10},
x_{11}, y_{11}, x_{12}, y_{12}, h\}$.

The period-3 pattern $(w \mid uv \mid xy)$ costs 11 per 6 blocks, less than the 13 per 7 blocks of $G_T^3$; the
paper's decomposition into $G_T^1, G_T^2, G_T^3$ never uses it.

## Lean formalization

[`lean/Conjectures/PereiraCamposLP0SnarkDomination.lean`](../../lean/Conjectures/PereiraCamposLP0SnarkDomination.lean)
proves, for every $j \ge 1$ and with standard axioms only:

- `block_is_petersen_minus_path`: the block with $p, q, r$ restored is the Kneser graph $K(5,2)$.
- `block_monochromatic_parity`: the block lemma, over all proper colourings (`decide +kernel`).
- `lpGraph_not_colorable`: an odd cycle of blocks with parallel links is not 3-edge-colourable, for any
  central graph.
- `lp0Snark_cubic`, `lp0Snark_connected`, `lp0Snark_bridgeless`, `lp0Snark_not_threeEdgeColorable`,
  `lp0Snark_isSnark`, `central_isLP0`, `lp0Snark_isLP0Snark`.
- `lp0Snark_domSet`: explicit independent dominating set of size $11j + 13$; $\gamma, i \le 11j + 13$.
- `pereira_campos_mu_bound`: $\mu$ disjoint 50-vertex sets force $50\mu \le 7k + 1$.
- `pereira_campos_conjecture_3_1_false_infinite`, `pereira_campos_conjecture_3_1_false_packing`,
  `pereira_campos_conjecture_3_1_false_n92`.
