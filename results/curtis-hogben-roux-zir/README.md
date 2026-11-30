# A dominating ZIr-set answers Curtis–Hogben–Roux Question 7.9

## Status

- **Question.** Does the domination number satisfy $\gamma(G)\leq\mathrm{ZIR}(G)$ for every finite simple graph? B. A. Curtis, L. Hogben and A. Roux posed this as Question 7.9 in *Zero forcing irredundant sets*, *Australasian Journal of Combinatorics* **95**(1) (2026), 1–32. [Journal paper](https://ajc.maths.uq.edu.au/download/95/ajc_v95_p001.pdf) · [arXiv:2403.03921v3](https://arxiv.org/abs/2403.03921v3)
- **Outcome.** Yes. Every finite simple graph has a dominating ZIr-set. The single edge $K_2$ attains equality with both parameters equal to one.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [TeX source](paper.tex)
- **Audit.** [`AUDIT.md`](AUDIT.md) (independent read-only Sonnet audit: `PASS`).

## Summary of proof

Select a maximal family of vertices each having a leaf outside the family as a neighbour. Every leaf is then either selected or adjacent to a selected vertex. Enlarge this family to a maximal set $S$ in which each vertex is isolated, has two outside neighbours, or has a leaf outside $S$. Any undominated vertex could be added while preserving these conditions, so $S$ dominates.

For $v\in S$, start its private fort with $(V\setminus S)\cup\{v\}$. Delete the unique outside neighbour of each $w\in S\setminus\{v\}$ for which that neighbour is a leaf and $w$ is nonadjacent to $v$. Each outside vertex then has either zero or at least two neighbours in the fort. [Complete proof](PROOF.md)

## Lean 4 formalization

The module uses Lean 4 v4.33.1 and Mathlib. [Lean source](../../lean/Conjectures/CurtisHogbenRouxZIR.lean)

- `CurtisHogbenRouxZIR.exists_dominating_isZIr` gives a dominating ZIr-set.
- `CurtisHogbenRouxZIR.gamma_le_ZIR` proves the numerical inequality with the upper parameter defined over inclusion-maximal ZIr-sets.
- `CurtisHogbenRouxZIR.sharp_K2` computes both parameters on the single edge.

## Finite checks

The standalone verifier enumerates all labelled graphs through five vertices, including the empty graph. It checks larger seeded examples and tests sharpness on $K_2$ and $P_4$. [Verifier](verify.py)

```sh
python -O -W error results/curtis-hogben-roux-zir/verify.py
```
