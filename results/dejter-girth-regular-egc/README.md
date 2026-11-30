# Disproof of the 3221 half of Dejter's edge-girth colouring conjecture

## Status

- **Conjecture.** "Graphs $\Gamma$ with signatures 3221 and 433 are not egc." I. J. Dejter, *Tight factorizations of girth-g-regular graphs*, *Open J. Discrete Appl. Math.* **8**(3) (2025) 59–92, Conjecture 1, doi:10.30538/psrp-odam2025.0123; also Conjecture 12 of [arXiv:2102.06956](https://arxiv.org/abs/2102.06956).
- **Outcome.** The signature-3221 half is **false**.
  - $\Gamma_{32}=K_2\,\square\,\Lambda_{16}$, the prism of the 16-vertex toroidal truncated-square graph, is connected, 4-regular, of girth 4, has signature $(3,2,2,1)$ at every vertex, and has an edge-girth colouring.
  - Infinitely many counterexamples: $K_2\,\square\,T(H)$ for every connected bipartite 4-regular multigraph $H$ with a proper 4-edge-colouring in which no two parallel edges have cyclically adjacent colours, on $8|V(H)|$ vertices.
  - Characterization: for such prisms of square truncations, $\Gamma$ is egc if and only if $H$ is bipartite and has a proper edge labelling $\lambda:E(H)\to\mathbb Z_4$ with opposite edges at each vertex labelled $\lambda$ and $\lambda+2$.
- **The 433 half is open.** It is not addressed here. In the paper, the 433 example (the prism of $K_{3,3}$) has signature $(5,5,5,3)$ under the definition above, so the intended class is unclear.
- **Related work.** Dejter, [arXiv:2604.02991](https://arxiv.org/abs/2604.02991), Example 44 gives an ETGC (an efficient total colouring using four colours on the vertices and on the edges of each 4-cycle) of the toroidal truncated-square graph $\Lambda_{16}$, and Corollary 21 there says that two orthogonal ETGCs give an egc of the prism. That paper does not state that $\Lambda_{16}\,\square\,K_2$ is egc or relate it to Conjecture 1, and the conjecture was republished as open in December 2025. The characterization and the infinite family appear to be new; no resolution was found in arXiv, Zenodo or GitHub searches.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [TeX source](paper.tex)

## Summary of proof

- **4-cycles.** If no two parallel edges of $H$ sit at adjacent positions, the 4-cycles of $K_2\,\square\,T(H)$ are the layer copies of the squares $Q_u$ and the prism squares over edges of $T(H)$. A spoke lies in 3 of them, a square edge in 2 and an outer edge in 1, so every vertex has signature $(3,2,2,1)$.
- **Colouring.** For bipartite $H$ coloured properly by $\mathbb Z_4$, an explicit table depending only on side, colour and layer is proper and makes every 4-cycle rainbow.
- **Necessity.** An egc restricted to each cube $Q_u\,\square\,K_2$ is one of 48 patterns, described by an element of $S_4$ and an orientation. Outer edges act by a reflection, so an egc exists exactly when a $D_4$-valued voltage on $T(H)$ has trivial holonomy. This forces $H$ to be bipartite and reduces to the labelling $\lambda$.

[Complete proof](PROOF.md)

## Lean 4 formalization

The module uses Lean 4 v4.33.1 and Mathlib. [Lean source](../../lean/Conjectures/DejterGirthRegularEGC.lean)

Definitions:
- `fourCycles G`: 4-cycles as edge sets of closed walks `a b c d a` with adjacent consecutive vertices, `a ≠ c` and `b ≠ d`.
- `fourCyclesThrough G e`: the number of 4-cycles containing the edge `e`.
- `signature G v`: the multiset of `fourCyclesThrough G s(v, w)` over the neighbours `w`; `HasSignature3221 G` requires it to equal `{3, 2, 2, 1}` at every vertex.
- `FourRegular`, `GirthFour` (`CliqueFree 3` and a 4-cycle), `IsProperEdgeColoring` for `c : Sym2 V → Fin 4`, and `IsEGC` (a proper colouring with every 4-cycle receiving 4 colours).
- `DejterConjecture3221`: every connected 4-regular girth-4 graph with signature 3221 is not egc.

Theorems:
- `fourCyclesThrough_eq` reduces the count of 4-cycles through an edge to a count of neighbour pairs; `rainbow_of_quads` reduces rainbowness to closed 4-walks.
- `gamma32_connected`, `gamma32_four_regular`, `gamma32_triangleFree`, `gamma32_girthFour`, `gamma32_signature_3221`, `gamma32_isEGC` for the explicit graph on `Fin 32`, checked with `decide +kernel`.
- `dejter_conjecture_1_3221_false : ¬ DejterConjecture3221`.
- `prism_counterexample`: for every `ColouredBipartite W` (colour-`k` neighbour map, bipartite, no parallel edges at adjacent colours) with `H` connected, the prism `K₂ □ T(H)` is connected, 4-regular, girth 4, signature 3221 and egc.
- `doubledCycle_counterexample n`: the doubled cycle $2C_{2(n+2)}$ gives a counterexample on $16(n+2)$ vertices, for every `n`.

The axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Scope.** Lean proves the counterexample $\Gamma_{32}$ and the sufficiency direction for all $H$ as above. The necessity direction of the characterization, the cube lemma, and the torus, $K_{4,4}$ and planar corollaries rest on [PROOF.md](PROOF.md) and `verify.py`.

## Finite checks

The verifier is standalone and uses only the Python standard library. [Verifier](verify.py)

It checks, by enumerating all 4-cycles:
- $\Gamma_{32}$, $K_2\,\square\,T(K_{4,4})$ (64 vertices), $K_2\,\square\,T(C_4\square C_4)$ (128 vertices) and the doubled-cycle prisms for $m=2,3,4,5$ are connected, 4-regular, triangle-free, have signature $(3,2,2,1)$, and the table colouring is a proper egc;
- the cube lemma: exactly 48 rainbow-face colourings of the cube, each with a uniform rotation step $\sigma^{\pm1}$, determined by the first record and the orientation, with $\tau\sigma\tau=\sigma^{-1}$.

Run `python -O -W error verify.py`; it prints `ALL CHECKS PASSED`.
