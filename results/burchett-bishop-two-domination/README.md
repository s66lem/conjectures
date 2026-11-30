# 2-Domination of the Even Bishop's Graph: Burchett's Conjecture 5.1 Proved

**Problem:** Conjecture 5.1 of P. A. Burchett, *k-domination and k-tuple total domination for
some chessboard graphs*, Utilitas Math. 124 (2025) 53–81,
[doi:10.61091/um124-04](https://doi.org/10.61091/um124-04).

**Status:** **Proved** for every even $n \ge 2$. The proof is formalized in Lean 4 with standard
axioms only.

## Statement (verbatim)

> For n = 2, n = 4, and n = 6, γ2(Bn) = 2n. It is the case that for even n, γ2(Bn) = 2n − 2 or
> γ2(Bn) = 2n. … Conjecture 5.1. For all even n, γ2(Bn) = 2n.

Here $B_n$ is the $n \times n$ bishop's graph, and $\gamma_2$ is the least size of a set $S$ such
that every vertex outside $S$ has at least two neighbours in $S$. The paper proves
$2n - 2 \le \gamma_2(B_n) \le 2n$ for even $n$.

## Result

**Theorem.** $\gamma_2(B_n) = 2n$ for every even $n \ge 2$.

- Upper bound: the two border columns form a 2-dominating set of size $2n$.
- Lower bound: each colour class needs at least $n$ squares. The reflection
  $(i, j) \mapsto (i, n-1-j)$ swaps the colours, so it is enough to treat one class. That class is
  the line graph of a bipartite graph between diagonals and antidiagonals. Summing the
  2-domination inequality over two explicit matchings of size $n - 1$ shows that a set of size at
  most $n - 1$ would have to have size exactly $n - 1$ and also even size.

Full proof: [PROOF.md](PROOF.md). Paper: [paper.pdf](paper.pdf).

## Lean

File: [`lean/Conjectures/BurchettBishopTwoDomination.lean`](../../lean/Conjectures/BurchettBishopTwoDomination.lean)
(namespace `BurchettBishopTwoDomination`).

| Result | Theorem |
|---|---|
| $\gamma_2(B_n) = 2n$, $n \ge 2$ even | `burchett_conjecture_5_1` |
| every 2-dominating $S \subseteq V(B_{2m})$ has $\vert S\vert \ge 4m$ | `bishop_twoDom_lower_bound` |
| border columns: 2-dominating, size $4m$ | `bishop_twoDom_upper_bound` |
| one colour class needs $\ge 2m$ | `colorClass_twoDom_lower` |
| reflection is an automorphism | `flipCol_adj`, `isKDom_image_flipCol` |

Definitions: `bishopGraph n : SimpleGraph (Fin n × Fin n)` (distinct squares with equal
$i - j$ or equal $i + j$ over $\mathbb{Z}$), `IsKDom G k S`, `kDomNum G k`
(the infimum of sizes of $k$-dominating sets; `isKDom_univ` shows the set of sizes is nonempty).

## Verification

```
python -O -W error verify.py
```

This checks the line-graph reduction and the colour-swapping automorphism ($n \le 12$). It checks
the degree criterion for 2-domination on all subsets for $m \le 3$, the matchings $M_1$ and
$M_2$ ($n \le 40$), and the border-column construction ($n \le 40$). It also confirms
exhaustively that each colour class of $B_2$, $B_4$, $B_6$ needs $n$ squares and that
$\gamma_2(B_4) = 8$. It prints `ALL CHECKS PASSED`.
