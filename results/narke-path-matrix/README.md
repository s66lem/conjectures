# Disproof of the Narke–Malavadkar–Shikare path-matrix conjectures

## Status

**Disproved.** The 2-connected graph $K_2\vee\overline{K_5}$ has positive path eigenvalues $7+\sqrt{41}$ and $7-\sqrt{41}$. Its seven vertices are minimal. Conjecture 1 predicts one positive eigenvalue for every 2-connected graph. Conjecture 2 makes the same prediction for this graph because it has one 2-connected block. [Narke, Malavadkar and Shikare, *Bounds on Path Energy of Graphs*, Conjectures 1 and 2](https://arxiv.org/abs/2205.05100v4)

More generally, $K_2\vee\overline{K_m}$ has exactly two positive path eigenvalues for every $m\ge5$. For $t\ge2$ and $q\ge3$, the join $K_2\vee tK_q$ has at least $t$. Thus the number of positive path eigenvalues is unbounded even among 2-connected graphs. [Proof](PROOF.md) · [Preprint](paper.pdf) · [TeX source](paper.tex) · [Audit](AUDIT.md) (`PASS`). Zenodo DOI pending.

## Lean verification

The Lean 4 v4.33.1 module represents paths by their ordered internal vertices. It bounds disjoint path families by injection into the neighbors of each endpoint, attains the seven-vertex bounds by explicit paths, and verifies two distinct positive eigenvalues in Mathlib's indexed Hermitian spectrum. The module has eight public theorems, all in the `NarkePathMatrix` namespace. [Lean source](../../lean/Conjectures/NarkePathMatrix.lean)

| Theorem | Statement |
| --- | --- |
| `maxDisjointPaths_isGreatest` | On every finite graph the path count is attained and bounds every admissible family. |
| `G7_twoConnected` | The counterexample is 2-connected. |
| `pathMatrix_G7` | Every entry is determined from the actual disjoint-path maximum. |
| `pathMatrix_G7_symmetric` | The real path matrix is Hermitian. |
| `gram_certificate` | The form on hub and leaf indicators is positive definite. |
| `explicit_positive_eigenpairs` | Both $7\pm\sqrt{41}$ have explicit nonzero eigenvectors and are positive. |
| `hermitian_positive_count_ge_two` | At least two indices of the Hermitian eigenvalue list have positive value. |
| `single_block_counterexample` | The graph is 2-connected and its positive-eigenvalue count differs from one. |

## Python verification

The standalone verifier builds all graphs through seven vertices up to isomorphism by successive vertex extensions. It computes path numbers by integral flow and counts positive eigenvalues using exact characteristic polynomials. It finds $1,3,10,56,468$ two-connected classes at orders three through seven. The first four orders contain no counterexample. At order seven exactly two classes have two positive eigenvalues.

The verifier also checks the split-family formula for $1\le m\le12$ and the clique-family formula for $1\le q\le4$, $2\le t\le4$, with $t=5$ included when $q\le2$. The proofs for all parameters and the exact spectrum at seven appear in the written argument. [Verifier](verify.py) · [Proof](PROOF.md)

```sh
python -O -W error results/narke-path-matrix/verify.py
```
