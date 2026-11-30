# Every ASD graph is super ASD-antimagic

**Proved.** Conjecture 3.1 of S. Pancahayani, R. Simanjuntak, M. Bača, A. Semaničová-Feňovčíková, and S. Uttunggadewa states “All ASD graphs are ASD-antimagic.” The article defines an ascending subgraph decomposition (ASD) and the weight condition on pp. 384–385 and poses the conjecture on p. 391. *Electronic Journal of Graph Theory and Applications* **13**(2) (2025), 383–393. [Article](https://doi.org/10.5614/ejgta.2025.13.2.11)

For every partition of the edges into nonempty parts, every prescribed bijection from the vertices to $\{1,\ldots,p\}$ extends to a super total labeling with distinct part weights. Reserve one edge per part and assign the largest remaining labels in order of the sums already fixed. Tied sums receive different reserved labels. [Proof](PROOF.md)

**Preprint.** Zenodo DOI pending. [PDF](paper.pdf) · [LaTeX source](paper.tex)

## Verification

The Lean 4 v4.33.1 module built on `ash` with zero warnings. Each of the four public theorems in the namespace `PancahayaniASDAntimagic` depends only on `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](../../lean/Conjectures/PancahayaniASDAntimagic.lean)

| Theorem | Statement |
|---|---|
| `edge_partition_super_labeling` | Every vertex numbering extends to a super total labeling with distinct weights for the given partition. There is one reserved edge per part such that sorting the sums with its label omitted gives strictly increasing full weights. |
| `asd_super_antimagic` | Every ASD graph has a super ASD-antimagic labeling. |
| `conjecture_3_1` | Every ASD graph has an ASD-antimagic labeling. |
| `empty_first_super_labeling` | When the first part is empty and the remaining parts form an edge partition, each prescribed vertex numbering extends to a super labeling with all weights distinct. |

Run `python -O -W error verify.py` from this directory. The verifier checks all 21,024 combinations of a nonempty simple graph on four named vertices, an edge partition, and a vertex numbering. It also checks tied sums, a three-star ASD of $K_4$, and empty parts under the stated convention. [Verifier](verify.py)
