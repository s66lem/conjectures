# Identification index of non-symmetric caterpillars (Wang, Problem 2.8)

## Status

- **Problem:** Problem 2.8 of R. Wang, *Graph identification index*, *Utilitas Math.* **125** (2025), 109–119, [doi:10.61091/um125-08](https://doi.org/10.61091/um125-08) (Problem 2.9 in arXiv:2410.07019v1). It asks for $IDI(G)$ when $G$ is a non-symmetric caterpillar, that is, $L_j \ne L_{n+1-j}$ for some $j$, where $L_i$ is the number of leaves on spine vertex $s_i$ and $L_1, L_n \ge 1$.
- **Outcome:** **Resolved.** Every non-symmetric caterpillar has $IDI(G) = L = \max_i L_i$. The value is attained by ranking every spine vertex $1$ and the leaves on $s_i$ as $1, 2, \dots, L_i$. With Theorem 2.7 of the paper (the symmetric case), this settles $IDI$ for all caterpillars. For $L = 1$ the all-ones assignment works, so every non-symmetric caterpillar with at most one leaf per spine vertex is distance-degree injective.
- **Lean 4 formalization:** [`lean/Conjectures/WangCaterpillarIDIndex.lean`](../../lean/Conjectures/WangCaterpillarIDIndex.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`).
- **Python verification:** [`verify.py`](verify.py), standard library only. It uses BFS distances to check the assignment on 8452 non-symmetric caterpillars, along with the distance formulas, the twin-leaf lower bound and the two-reflection lemma.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Definitions

For a graph of diameter $d$ and $f : V \to \mathbb Z$, the string of $v$ is the $d$-vector whose $e$-th coordinate is the sum of $f(w)$ over the vertices $w$ at distance $e$ from $v$. $IDI(G)$ is the least $|f(V)|$ over assignments $f$ that give distinct strings to all vertices.

## Lean theorems

| Theorem | Statement |
|---|---|
| `wang_problem_2_8` | $0 < n$, $L_0 > 0$, $L_{n-1} > 0$, $L$ not palindromic $\Rightarrow$ `IDI (caterpillar n L) = Finset.univ.sup L`. |
| `nonsymmetric_caterpillar_ddi` | If moreover $\max L_i = 1$: the all-ones assignment is an ID assignment and $IDI = 1$. |
| `canonicalAssignment_isID`, `canonicalAssignment_card` | The explicit assignment is an ID assignment using exactly $\max L_i$ ranks. |
| `idi_lower_bound` | If an ID assignment exists: $1 \le IDI$ and $\max L_i \le IDI$ (twin leaves need distinct ranks, `twin_rank_ne`). |
| `two_reflection_lemma` | Finitely supported $c : \mathbb Z \to \mathbb Z$ with $c(N - j) = -c(j)$ and $c(2k - j) = -c(j)$ for $j \ne k$, $2k < N$, vanishes. |
| `caterpillar_connected`, `caterpillar_dist` | Connected; graph distance equals the closed form `D`. |
| `caterpillar_dist_spine`, `caterpillar_dist_spine_leaf`, `caterpillar_dist_leaf_leaf`, `caterpillar_dist_self` | $\lvert i-j\rvert$, $\lvert i-j\rvert + 1$, $\lvert i-j\rvert + 2$ (distinct leaves), $0$. |
| `caterpillar_diam` | For $n \ge 2$: diameter $n + 1$. |

Definitions in Lean: `diam` (supremum of `SimpleGraph.dist`), `rankString` (coordinates for distances $1, \dots,$ `diam G`), `IsIDAssignment` (injective `rankString`), `IDI` (`sInf` of the numbers of ranks), `caterpillar n L` on `Fin n ⊕ Σ i, Fin (L i)`, and `IsPalindromic L` ($L_i = L_{n-1-i}$). Spine positions are 0-indexed.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (about 1 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
