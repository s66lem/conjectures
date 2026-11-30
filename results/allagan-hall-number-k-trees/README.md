# Hall numbers of $k$-trees

## Status

- **Problem.** Allagan and Pereyra ask: for $k$-trees, is there a threshold $n_0(k)$ such that $h(G)=ch(G)=k+1$ for every $k$-tree with $|V(G)|\ge n_0(k)$? More generally, can a chordal graph satisfy $h(G)<ch(G)$? J. A. Allagan, K. Pereyra, *Hall numbers of complete multipartite graphs, 2-trees, and wheels*, Utilitas Mathematica 127 (2026) 129–139, Section 5. [doi:10.61091/um127-09](https://doi.org/10.61091/um127-09)
- **Outcome.** **Resolved for every $k\ge2$.** The optimal threshold is $n_0(k)=2k+1$. The Hall number of every $k$-tree is determined: $h=1$ for $K_{k+1}$, $h=k$ for the $k$-stars $S_{k,s}=K_k\vee sK_1$ with $2\le s\le k$, and $h=k+1=ch$ otherwise. The 2-connected chordal graphs $S_{k,s}$, $2\le s\le k$, have $h<ch$.
- **Preprint.** [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Summary of proof

Every $k$-tree is a $k$-star or contains an induced $F_k=K_{k-1}\vee P_4$. Explicit list assignments show that $F_k$ and $S_{k,k+1}$ are Hall-bad with lists of size $k$, and $S_{k,2}=K_{k+2}-e$ with lists of size $k-1$. Hall-badness passes to supergraphs by private colours, and $k$-degeneracy gives $ch=k+1$. For $s\le k$, a basis lemma for transversal matroids shows $S_{k,s}$ is Hall-good at $k$: if $k$ sets of size $\ge k$ have two distinct SDR images, they have at least $k+1$, so some image differs from every leaf list. For $k=2$ the result recovers Theorem 3.4 of the paper. [Complete proof](PROOF.md)

## Lean formalization

Lean 4.33.1 with Mathlib; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Definitions follow the paper: `alpha`, `SatisfiesHall`, `HallGood`, `hallNumber`, `choosability`, the inductive `IsKTree` on `Fin n` (base `K_{k+1}`, simplicial step, relabelling), `kStar k s` on `Fin k ⊕ Fin s`, and `F_k k` on `Fin (k + 3)`. [Lean source](../../lean/Conjectures/AllaganHallNumberKTrees.lean)

- `AllaganHallNumberKTrees.allagan_pereyra_threshold_2k_plus_1`: $h=ch=k+1$ for $n\ge2k+1$, and a $k$-tree on $2k$ vertices isomorphic to `kStar k k` with $h=k$, $ch=k+1$.
- `AllaganHallNumberKTrees.ktree_hallNumber_classification`: the Hall number of every $k$-tree, $k\ge2$.
- `AllaganHallNumberKTrees.ktree_choosability`: $ch=k+1$ for every $k$-tree.
- `AllaganHallNumberKTrees.ktree_dichotomy`: every $k$-tree on $n$ vertices is isomorphic to `kStar k (n - k)` or contains an induced `F_k k`.
- `AllaganHallNumberKTrees.hallBad_of_induced`: monotonicity of the Hall number under induced subgraphs.
- `AllaganHallNumberKTrees.basis_lemma`: the transversal-matroid basis lemma.
- `AllaganHallNumberKTrees.hallNumber_F_k`, `hallNumber_kStar_one`, `hallNumber_kStar_small`, `hallNumber_kStar_large`: the individual values.

*(Scope note: chordality and 2-connectedness of $k$-trees, as well as the presentation $F_k \cong K_{k-1} \vee P_4$, are standard structural remarks stated in prose rather than separate Lean predicates.)*

## Computational verification

From the repository root, run `python -O -W error results/allagan-hall-number-k-trees/verify.py`. The standard-library script checks the three bad assignments and the colourings used in Lean, the basis lemma on 4227 families, all 48 400 three-list assignments on $S_{3,3}$, and the structure dichotomy on all 2- and 3-trees with at most 7 vertices. [Verifier](verify.py)
