# Odd Facial Total-Coloring of Connected Outerplane Graphs: Czap's Problem 2.1 Has a Negative Answer

**Problem:** Problem 2.1 of J. Czap, *Odd facial total-coloring of maximal plane and outerplane
graphs*, Contributions to Mathematics **10** (2024), 20–24,
[doi:10.47443/cm.2024.045](https://doi.org/10.47443/cm.2024.045).

**Status:** **Answered (no).** Every connected outerplane graph with only triangular internal faces
satisfies $\chi''_o \le 11$, and 11 is attained. Formalized in Lean 4 with standard axioms only.

## Problem

A facial total-coloring of a plane graph colors vertices and edges so that adjacent vertices, an
edge and its endvertices, and facially adjacent edges get different colors. It is odd if for every
face $f$ and color $c$, either no element or an odd number of elements incident with $f$ has color
$c$. Czap's Theorem 2.4 gives $\chi''_o \le 12$ for outerplane graphs with only triangular internal
faces, tight for two disjoint triangles, and asks:

> **Problem 2.1.** Is there a connected outerplane graph $G$ with only triangular internal faces such
> that $\chi''_o(G) = 12$?

## Result

**Theorem.** If $G$ is a connected outerplane graph (in any outerplane drawing) whose internal faces
are all triangles, then $\chi''_o(G) \le 11$. The bowtie and two triangles joined by a bridge have
$\chi''_o = 11$.

Proof outline ([PROOF.md](PROOF.md)): Czap's Lemma gives a 6-coloring in which every internal
triangle is rainbow. If at most five colors occur an even, positive number of times on the outer
face, one fresh color per such color gives at most 11 colors. If all six do, there is a pendant
vertex, an ear vertex whose opposite edge is a chord, or three pairwise independent outer elements
of distinct colors; a corresponding recoloring removes two or three bad colors at the cost of at
most one new color.

## Lean 4

[`CzapOddFacialTotalColoring.lean`](../../lean/Conjectures/CzapOddFacialTotalColoring.lean),
namespace `CzapOddFacialTotalColoring`.

Model: `OMap` stores the vertex count, the corners `(p, c, q)` of the outer face, and the internal
triangles. `IsEdge`, `FacAdj` (two edges at a corner of a face), `outerEls`, `triEls` and
`IsOddFacial` follow Czap's definitions; `chi` is the least `k` with an odd facial total-coloring
`El → Fin k`. `Gen` generates the connected outerplane maps with only triangular internal faces and
at least two vertices: `K₂`, a pendant vertex in an outer corner, an ear on an outer edge, and
reordering of the corner list. The single-vertex graph ($\chi''_o = 1$) is not modelled.

| Theorem | Statement |
|---|---|
| `czap_lemma` | `Gen M → ∃ φ, (∀ x, φ x < 6) ∧ Nice M φ` (rainbow internal triangles) |
| `step0` | one fresh color per bad color turns a nice `K`-coloring into an odd one |
| `gen_ends` | `K₂`, a triangle, or two non-adjacent pendant/ear vertices |
| `trick_pendant`, `trick_chord`, `trick_triple` | the three recolorings with all six colors bad |
| `six_bad` | all six colors bad ⇒ an odd facial total-coloring with `< 11` colors |
| `upper_bound` | `Gen M → ∃ φ : El → Fin 11, IsOddFacial M φ` |
| `chi_le` | `Gen M → chi M ≤ 11` |
| `bowtie_lower`, `bridged_lower` | no odd facial total-coloring with 10 colors |
| `chi_bowtie`, `chi_bridged` | `chi bowtie = 11`, `chi bridged = 11` |
| `problem_2_1` | `¬ ∃ M, Gen M ∧ chi M = 12`, together with the three facts above |

The equivalence of `Gen` with outerplane maps is the standard leaf-block decomposition (see
[PROOF.md](PROOF.md)); `verify.py` checks it for $n \le 6$ against all rotation systems.

## Verification

`python -O -W error verify.py` (standard library, about 40 s):

- for $n \le 6$, the generated maps equal all genus-0 rotation systems of connected simple graphs
  with one face through every vertex and all other faces triangles (map counts 1, 2, 4, 10, 31,
  106, 424 for $n = 2..8$);
- exhaustive search: the bowtie and two triangles joined by a bridge have no odd facial
  total-coloring with 10 colors and have one with 11;
- the proof's procedure, run on all 578 maps with $n \le 8$ from random nice 6-colorings and on a
  16-vertex map that reaches the triple branch, always outputs an odd facial total-coloring with at
  most 11 colors.

## Files

- [PROOF.md](PROOF.md): full proof.
- [verify.py](verify.py): standalone check.
- [paper.tex](paper.tex), [paper.pdf](paper.pdf): write-up.
