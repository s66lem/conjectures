# Skew irredundance parameters coincide on forests (Curtis–Flagg–Hogben Question 3.47)

## Status

- **Question.** Are $z_-\mathrm{ir}(T)=Z_-(T)=\bar Z_-(T)=Z_-\mathrm{IR}(T)$ for every forest $T$? B. Curtis, M. Flagg and L. Hogben posed this as Question 3.47 in *Universal perspectives on irredundance for X-set parameters*, *Australasian Journal of Combinatorics* **96**(2) (2026), 335–373. They reported a computer search through 11 vertices. [Journal paper](https://ajc.maths.uq.edu.au/pdf/96/ajc_v96_p335-373.pdf) · [arXiv:2509.18486](https://arxiv.org/abs/2509.18486)
- **Outcome.** Yes. For every finite forest, all four parameters equal the nullity $\dim\ker A(T)$ of the adjacency matrix over $\mathbb{Q}$, which is $n-2\nu(T)$.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [TeX source](paper.tex)

## Summary of proof

Let $K=\ker A$. For $Y\subseteq V$, let $\mathrm{Lin}(Y)$ be the set of vertices $w$ such that every $x\in K$ vanishing on $Y$ also vanishes at $w$. Write $\mathrm{cl}(Y)$ for the skew closure of $Y$.

In every graph, the white set $V\setminus\mathrm{cl}(Y)$ is the largest skew fort disjoint from $Y$. Consequently $S$ is a Z-Ir-set if and only if $u\notin\mathrm{cl}(S\setminus\{u\})$ for all $u\in S$. Also $\mathrm{cl}(Y)\subseteq\mathrm{Lin}(Y)$, because a force $z\to w$ gives $0=(Ax)_z=x_w$.

On forests the reverse inclusion holds. The white set is independent. A null vector supported on it that is nonzero at a prescribed white vertex is built by stripping vertices with at most one relevant neighbour. When no such vertex remains, the graph would contain arbitrarily long paths.

With $\mathrm{cl}=\mathrm{Lin}$, Z-Ir-sets are the sets on which the coordinate functionals of $K$ are linearly independent, and skew forcing sets are those on which they span. Maximal independent and minimal spanning subfamilies are bases, so all have size $\dim K$. [Complete proof](PROOF.md)

## Lean 4 formalization

The module uses Lean 4 v4.33.1 and Mathlib. [Lean source](../../lean/Conjectures/CurtisFlaggHogbenSkewIrredundance.lean)

- The definitions `skewStep`, `skewClosure`, `IsSkewForcing`, `IsSkewFort`, `IsSkewIr`, `skewZ`, `upperSkewZ`, `skewIR` and `skewir` follow §1.3 and §3.2 of the paper. Inclusion-maximality and inclusion-minimality use Mathlib's `Maximal` and `Minimal`.
- `mem_skewClosure_iff` proves $\mathrm{cl}=\mathrm{Lin}$ for acyclic graphs.
- `card_eq_finrank_of_maximal` and `card_eq_finrank_of_minimal` show that every maximal Z-Ir-set and every minimal skew forcing set has size `Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (G.adjMatrix ℚ)))`.
- `curtis_flagg_hogben_q347` gives `skewir G = skewZ G = upperSkewZ G = skewIR G = finrank` for every acyclic `G`.

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks

The standalone verifier computes all four parameters by brute force from the definitions. It covers all 3,271 labelled forests through six vertices and 150 random forests on 7–10 vertices. It compares them with the nullity and with $n-2\nu$, and checks $\mathrm{cl}(Y)=\mathrm{Lin}(Y)$ on random sets. Calibrations from the paper include the empty graph, $K_{2,3}$ and Theorem 3.42; the triangle shows that $\mathrm{cl}\neq\mathrm{Lin}$ in general. [Verifier](verify.py)

```sh
python -O -W error results/curtis-flagg-hogben-skew-irredundance/verify.py
```
