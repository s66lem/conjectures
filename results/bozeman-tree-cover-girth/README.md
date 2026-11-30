# Proof of Bozeman's tree cover conjecture and the sharp girth bound

## Status

- **Conjecture.** Every connected triangle-free graph on $n$ vertices satisfies $T(G)\le\lceil n/3\rceil$. Here $T(G)$ is the minimum number of vertex-disjoint induced trees covering $V(G)$. C. Bozeman stated this as Conjecture 3.3 in *On the tree cover number and the positive semidefinite maximum nullity of a graph*, *Australasian Journal of Combinatorics* **92**(2) (2025), 96–115. It appears as Conjecture 19 in arXiv:1810.09728. [Journal paper](https://ajc.maths.uq.edu.au/pdf/92/ajc_v92_p096.pdf) · [arXiv:1810.09728](https://arxiv.org/abs/1810.09728)
- **Outcome.** Proved. More generally, every connected graph on $n\ge 1$ vertices with girth at least $g\ge 3$ satisfies $T(G)\le\lceil n/(g-1)\rceil$. This bound is attained for every $g\ge 3$ and every $n\ge 1$.
  - The case $g=4$ is the conjecture.
  - The case $g=5$ improves the paper's Theorem 3.1 from $\lceil n/3\rceil$ to $\lceil n/4\rceil$.
  - The case $g=3$ recovers the paper's general bound $\lceil n/2\rceil$.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [TeX source](paper.tex)

## Summary of proof

Take a normal (depth-first) spanning tree, in which every edge of $G$ joins an ancestor to a descendant.

In such a tree, a branch of height at most $g-2$ induces a tree in $G$. A non-tree edge inside it would close a cycle of length at most $g-1$.

Repeatedly cut off the branch of height exactly $g-2$ above a deepest remaining vertex. Each cut part has at least $g-1$ vertices, and the remaining root part has height at most $g-2$. Hence $(p-1)(g-1)\le n-1$.

The bound is attained by $k$ cycles of length $g$ sharing one vertex, together with a pendant path on $s<g-1$ vertices. Here $n=k(g-1)+s+1$. A tree through the shared vertex misses a vertex of every cycle, and a tree avoiding that vertex meets only one cycle. [Complete proof](PROOF.md)

## Lean 4 formalization

The module uses Lean 4 v4.33.1 and Mathlib. [Lean source](../../lean/Conjectures/BozemanTreeCoverGirth.lean)

Definitions:
- `IsTreeCover` is a family of pairwise disjoint vertex sets that covers $V$, each set inducing a tree (`SimpleGraph.IsTree` of `G.induce`).
- `treeCoverNumber` is the least size of such a family.
- `HasGirthAtLeast G g` says that every cycle has length at least `g`.
  - `hasGirthAtLeast_four_iff` shows that girth at least four is equivalent to `G.CliqueFree 3`.
  - `hasGirthAtLeast_iff_le_egirth` relates it to Mathlib's `egirth`.
- `NormalTree` is a parent map with exact depths in which every edge of `G` joins comparable vertices.

Theorems:
- `exists_normalTree` shows that every finite connected graph has a normal spanning tree at any root.
- `NormalTree.induce_isTree` shows that a parent-closed branch of height at most `g - 2` induces a tree.
- `treeCoverNumber_le_ceil` proves `treeCoverNumber G ≤ (Fintype.card V + g - 2) / (g - 1)` for connected `G` of girth at least `g ≥ 3`.
- `bozeman_conjecture_3_3` proves `treeCoverNumber G ≤ (Fintype.card V + 2) / 3` for connected triangle-free `G`.
- `treeCoverNumber_sharp` gives, for every `g ≥ 3` and `n ≥ 1`, a connected graph on `n` vertices with girth at least `g` and tree cover number `(n + g - 2) / (g - 1)`.

The expression $(n+g-2)/(g-1)$ in natural-number division equals $\lceil n/(g-1)\rceil$.

## Finite checks

The verifier is standalone and uses only the Python standard library. [Verifier](verify.py)
- It enumerates all labelled connected graphs on at most six vertices. For each one it checks the cutting construction for every admissible $g$, together with the exact value of $T(G)$.
- It runs 1500 random graphs with girth at least $g$, for $3\le g\le 7$ and $n<90$.
- It computes $T$ exactly for every bouquet with at most 18 vertices.

```sh
python -O -W error results/bozeman-tree-cover-girth/verify.py
```
