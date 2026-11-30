# Balanced trees and the signless Laplacian permanental polynomial

Source: A. Khan, P. Panigrahi, S. K. Panda, *Some results on the signless Laplacian permanental polynomial and star degree of balanced trees*, Bull. Inst. Combin. Appl. **106** (2026), 95–112.

Notation: φ(G; x) = per(xI − Q(G)) with Q(G) = D(G) + A(G). For d ≥ 3, T(h, d) is the tree of height h in which every non-leaf vertex has degree d and every leaf has depth h. The star degree SD(G) is the multiplicity of x = 1 as a root of φ(G; x).

## Results

| Item | Status |
|---|---|
| Open Problem 5.1 (is T(h, d) determined by φ for h > 2?) | **Proved among connected graphs** for all h ≥ 2, d ≥ 3: a connected G with φ(G) = φ(T(h, d)) is isomorphic to T(h, d). For disconnected competitors the problem stays open, except for T(3, 3), which an exhaustive computer search over all candidate graphs (not part of this package) shows to be determined. |
| Theorem 4.9 of the paper (a disconnected graph with the degree sequence of T(h, d) has smaller star degree) | **False**: an explicit disconnected graph on 22 vertices has the degree sequence of T(3, 3) and star degree 6 = SD(T(3, 3)). |
| Open Problem 5.2 (is T(n₁, …, n_h, d) determined by φ?) | **No, for every d ≥ 3**: two non-isomorphic trees on 13d − 11 vertices, all non-leaf degrees equal to d, with equal φ. |
| Open Problem 5.3 (are all trees determined?) | Known to be false: Botti and Merris, J. Graph Theory 17 (1993), show that almost all trees share their Laplacian immanantal polynomials with another tree. The smallest signless-Laplacian copermanental pair of trees has 11 vertices (`verify.py`). |

## Files

- [`PROOF.md`](PROOF.md): complete proofs.
- [`verify.py`](verify.py): exact stdlib checks (`python -O -W error verify.py`).
- [`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf): write-up.
- [`../../lean/Conjectures/KhanBalancedTreePermanental.lean`](../../lean/Conjectures/KhanBalancedTreePermanental.lean): Lean 4 formalization.

## Lean statements

- `problem_5_1_connected (h d) (hh : 2 ≤ h) (hd : 3 ≤ d) (G) (hG : G.Connected) (hφ : permPoly G = permPoly (balancedTree h d)) : Nonempty (G ≃g balancedTree h d)`.
- `theorem_4_9_false : ¬ g49.Connected ∧ (degree multisets agree) ∧ starDegree g49 = starDegree (balancedTree 3 3) ∧ starDegree (balancedTree 3 3) = 6`.
- `problem_5_2_false (d) (hd : 3 ≤ d)`: two trees on `Fin (13 * d - 11)`, non-leaf degrees `d`, equal `permPoly`, not isomorphic.

`permPoly G` is `(X • 1 - (signlessLaplacian G).map C).permanent`, with `signlessLaplacian G = diagonal degree + adjMatrix`. `balancedTree h d` is defined on `Fin (btN d h)` in breadth-first numbering: the children of `p` are the indices in `[cl d p, cl d (p + 1))` with `cl d 0 = 1` and `cl d p = p(d − 1) + 2`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
