# Bootstrap Percolation in Direct Products: Problems 3 and 4 of Brešar–Hedžet–Herrman Are False

**Problems:** Problems 3 and 4 of B. Brešar, J. Hedžet, R. Herrman, *Bootstrap percolation and
$P_3$-hull number in direct products of graphs*, Discuss. Math. Graph Theory **46** (2026) 257–278,
[doi:10.7151/dmgt.2603](https://doi.org/10.7151/dmgt.2603),
[arXiv:2403.10957v2](https://arxiv.org/abs/2403.10957).

**Status:** **Both answered negatively**, with unbounded gaps. Formalized in Lean 4 with standard
axioms only.

## Questions

$m(G,r)$ is the least size of a set from which $r$-neighbour bootstrap percolation infects every
vertex; $G \times H$ is the direct product.

> **Problem 3.** Let $G, H$ be connected graphs, one of which is not bipartite. Is it true that
> $m(G \times H, r) \le m(G,r)\, m(H,r)$?
>
> **Problem 4.** Is it true that $\min\{m(G,r), m(H,r)\} \le m(G \times H, r)$?

## Results

**Theorem 1 (Problem 4).** If $r \ge 2$, $G$ and $H$ are connected and contain $K_{r+1}$, and
$\delta(G) \ge r$, then $m(G \times H, r) = r$. For $t$ copies of $K_{r+1}$ joined in a path by
single edges, $Q_t^{(r)}$, we have $m(Q_t^{(r)}, r) \ge (r-1)t + 1$, so $G = H = Q_t^{(r)}$ (connected,
non-bipartite, $\delta = r$) gives a counterexample for every $r \ge 2$ with an unbounded gap.
Smallest case: two triangles joined by an edge, $m(G,2) = 3 > 2 = m(G \times G, 2)$.

**Theorem 2 (Problem 3, $r = 2$).** For $k \ge 2$, $t \ge 1$ and an explicit connected non-bipartite
graph $H_t$ on $9t - 3$ vertices (a chain of $t$ triangles with leaves, joined through connector
vertices with two leaves),

$$m(K_{1,k} \times H_t, 2) = k(5t-2) + t, \qquad m(K_{1,k},2)\, m(H_t,2) = k(5t-2).$$

Smallest case: $m(P_3 \times H_1, 2) = 7 > 6$.

The lower bound in Theorem 2 is a charging argument on infection times: a unit of $H_t$ without seeds
must be fed by two earlier copies of adjacent connector centres, and a connector region with $x$ seeds
feeds at most $2x$ such copies (capped at 2 per side). See [PROOF.md](PROOF.md).

**Scope.** Problems 3 and 4 are answered NO. Every counterexample to Problem 3 needs both minimum
degrees below $r$ (by Proposition 2 of the paper). Theorem 2 gives an unbounded additive gap but a
bounded ratio; whether $m(G \times H, 2) / (m(G,2)\, m(H,2))$ can be unbounded remains open. Problem 5
of the paper ($m(C_n \times P_m, 2) = n$) was already resolved elsewhere and is not treated here.

## Lean 4

[`BresarDirectProductPercolation.lean`](../../lean/Conjectures/BresarDirectProductPercolation.lean),
namespace `BresarDirectProductPercolation`. Definitions: `directProd G H` on `V × W`; the inductive
closure `Reach G r S` (a vertex with `r` reached neighbours is reached);
`Percolates G r S := ∀ v, Reach G r S v`;
`percNum G r := sInf {k | ∃ S, Percolates G r S ∧ S.card = k}`;
`IsNonBipartite G := ¬ ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v`; `cliqueChain r t`;
`starGraph k`; `Ht t`.

| Theorem | Statement |
|---|---|
| `layer_percolates` | `δ(G) ≥ r`, `H` connected: `univ ×ˢ {h₀}` percolates `directProd G H` (Prop. 3) |
| `directProd_percNum_eq_r` | Theorem 1: `percNum (directProd G H) r = r` |
| `cliqueChain_percNum_ge_block` | `(r - 1) * t + 1 ≤ percNum (cliqueChain r t) r` |
| `cliqueChain_percNum_ge` | `t * (r * (r + 1) / 2 - 1) + 1 ≤ r * percNum (cliqueChain r t) r` |
| `cliqueChain_two_percNum` | `percNum (cliqueChain 2 t) 2 = t + 1` for `t ≥ 1` |
| `problem_4_false_all_r` | `∀ r ≥ 2, ∀ M, ∃ t`, `cliqueChain r t` connected, non-bipartite, `δ ≥ r`, product number `r`, own number `≥ r + M` |
| `problem_4_smallest` | `percNum (cliqueChain 2 2) 2 = 3`, product `= 2` |
| `starGraph_percNum` | `percNum (starGraph k) 2 = k` for `k ≥ 2` |
| `Ht_percNum` | `percNum (Ht t) 2 = 5 * t - 2` for `t ≥ 1` |
| `problem_3_theorem_2` | `percNum (directProd (starGraph k) (Ht t)) 2 = k * (5 * t - 2) + t` |
| `problem_3_false_unbounded_gap` | `∀ M`, connected `G, H`, `H` non-bipartite, `percNum G 2 * percNum H 2 + M ≤ percNum (directProd G H) 2` |
| `problem_3_smallest` | `P₃ × H₁`: `7` vs `6` |

Build and axiom check (Tincan): `lake env lean Conjectures/BresarDirectProductPercolation.lean`
returns 0 with no messages. All listed theorems depend on at most
`[propext, Classical.choice, Quot.sound]`. No `native_decide`.

## Files

- [PROOF.md](PROOF.md): self-contained proof.
- [verify.py](verify.py): standalone checks (`python -O -W error verify.py`, under 1 s): exact
  $m(Q_t^{(r)}, r)$ for small $r, t$ and the block and potential bounds; Theorem 1 on all labelled
  connected $G$ ($\le 5$ vertices, $\delta \ge 2$, a triangle) against all connected $H$ ($\le 4$
  vertices, a triangle); books $K_{1,1,b}$ for $r = 3$; Theorem 2 for six $(k, t)$ pairs, with the
  lower bound checked exhaustively over $F$ plus $t - 1$ further vertices.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.
