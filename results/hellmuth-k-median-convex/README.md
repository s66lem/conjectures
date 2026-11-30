# Convex subgraphs of k-median graphs are 1-median graphs

M. Hellmuth and S. Thekkumpadan Puthiyaveedu, *On a generalization of median graphs:
k-median graphs*, Ars Math. Contemp. **25** (2025) #P3.06,
doi:[10.26493/1855-3974.3134.87b](https://doi.org/10.26493/1855-3974.3134.87b)
([arXiv:2304.06453](https://arxiv.org/abs/2304.06453)), Section 5.1:

> **Problem 3.** Is every convex subgraph of a k-median graph a 1-median graph?

A vertex $\mu$ is *medico* if $I(\mu,v,w)=I(\mu,v)\cap I(\mu,w)\cap I(v,w)$ is a singleton for all
distinct $v,w\ne\mu$, and a k-median graph is a connected graph with $k\ge1$ medico vertices. The
paper answers Problem 3 for modular k-median graphs (Proposition 5.19).

**Answer: yes, for every k-median graph.** Let $\mu$ be a medico vertex of a connected graph $G$
and $S$ a nonempty convex vertex set. The vertex $v\in S$ closest to $\mu$ is unique, lies in
$I(\mu,w)$ for every $w\in S$ (gate property), and is a medico vertex of $G[S]$. For
$x,y\in S$ the unique median of $v,x,y$ is $\mathrm{med}(\mu,x,y)$. Finiteness and modularity are
not needed. The proof is in [`PROOF.md`](PROOF.md) and the [preprint](paper.pdf).

## Lean theorems

All results are in
[`HellmuthKMedianConvex.lean`](../../lean/Conjectures/HellmuthKMedianConvex.lean) and depend only on
`propext`, `Classical.choice` and `Quot.sound`. Graphs are `SimpleGraph V` on an arbitrary vertex
type and use Mathlib's `SimpleGraph.dist`. `interval`, `medianSet`, `IsMedico` (Definition 3.1,
distinct $v,w\ne\mu$), `IsKMedian` (connected, at least $k$ medico vertices) and `IsConvex` are
defined there.

| Theorem | Statement |
|---|---|
| `mem_interval_iff` | $z\in I(u,v)$ iff $z$ lies on a walk of length $d(u,v)$ |
| `isConvex_iff_geodesics` | `IsConvex` is the paper's convexity: shortest walks between vertices of $S$ stay in $S$ |
| `isMedico_iff_isMedicoAll` | Definition 3.1 is equivalent to $\lvert I(\mu,v,w)\rvert=1$ for all $v,w$ |
| `convex_induce_connected` | A nonempty convex set induces a connected subgraph |
| `convex_induce_dist` | $d_{G[S]}(a,b)=d_G(a,b)$ for convex $S$ |
| `closest_is_gate` | The closest vertex $v\in S$ to a medico $\mu$ lies in $I(\mu,w)$ for all $w\in S$ |
| `closest_unique` | The closest vertex is unique |
| `closest_medianSet_singleton` | $I_G(v,x,y)$ is a singleton for $x,y\in S$ |
| `closest_is_medico_in_induce` | $v$ is a medico vertex of $G[S]$ |
| `hellmuth_problem_3` | `IsKMedian G k`, $k\ge1$, $S$ convex and nonempty imply `IsKMedian (G.induce S) 1` |
| `hellmuth_problem_3_finite` | The same statement for finite $V$ |
| `k_median_convex_not_necessarily_k_median` | $K_2$ is 2-median, $\{0\}$ is convex, and $K_2[\{0\}]$ is not 2-median |

`IsKMedian` asks for at least $k$ medico vertices, so it covers the reading "exactly $k$" in the
hypothesis. "1-median" in the conclusion must mean "at least one": a median graph is a convex
subgraph of itself and all its vertices are medico.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages. No computation by
  `decide` is needed.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in about 20 s.
  It checks all labelled graphs with at most $6$ vertices, $1500$ random graphs with $7$ to $10$
  vertices, $K_{2,3}$ and $Q_3^-$. For each medico vertex $\mu$ and each convex set $S$ it checks
  the gate property, uniqueness of the closest vertex, the medico property in $G[S]$, and that
  distances and intervals in $G[S]$ agree with those in $G$ ($418002$ pairs $(\mu,S)$). It also
  checks that Definition 3.1 agrees with the all-pairs condition.
- A separate scan of all connected bipartite graphs with $5\le n\le12$ found no counterexample.

Zenodo DOI pending.
