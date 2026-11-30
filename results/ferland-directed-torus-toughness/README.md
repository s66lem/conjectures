# Toughness of directed tori and Ferland's Conjecture 4.2

**Status:** Ferland's conjecture $\tau(C_n \square C_m) = m/(n + m^2 - 2m)$ is proved for all $n \ge m \ge 2$.
Conjecture 4.2 is disproved for every $n \ge 4$ and $\lceil n/2 \rceil \le m \le n - 2$. Both results are formalized in
Lean 4 with standard axioms only.

## Source

K. K. Ferland, *Toughness of directed graphs*, J. Combin. Math. Combin. Comput. **125** (2025) 271–275,
doi:[10.61091/jcmcc125-19](https://doi.org/10.61091/jcmcc125-19).

> **Theorem 3.5.** For each integer $n \ge m \ge 2$, $\tau(C_n \square C_m) \le m/(n + m^2 - 2m)$. […] we have equality in
> Theorem 3.5 when $m = 2$. In fact, we conjecture equality there for all $m$.

> **Conjecture 4.2.** For any $n \ge 4$ and $0 \le m \le n(n-1)/2$, the maximum toughness among digraphs with $n$ vertices
> and $2m$ arcs equals the maximum toughness among ordinary graphs with $n$ vertices and $m$ arcs.

Here $\tau(G) = \min |S|/\omega(G - S)$ over sets $S$ with $\omega(G - S) > 1$, where $\omega$ counts strong components.

## Results

**Theorem A.** For all $n \ge m \ge 2$, every separating set $S$ of $T = C_n \square C_m$ satisfies
$m \cdot \omega(T - S) \le |S|(n + m^2 - 2m)$, and Ferland's anti-diagonal set of size $m$ leaves exactly $n + m^2 - 2m$ strong
components. Hence $\tau(C_n \square C_m) = m/(n + m^2 - 2m)$.

**Theorem B.** For $n \ge 4$ and $\lceil n/2 \rceil \le m \le n - 2$, every graph with $n$ vertices and $m$ edges is disconnected,
so its toughness is $0$. The directed $n$-cycle plus $2m - n$ chords $u \to u + 2$ is a simple strongly connected digraph with
$2m$ arcs and toughness at least $1/(n-1)$. Smallest case: the directed 4-cycle ($\tau = 1/3$) against graphs with 4 vertices
and 2 edges.

The proof of the lower bound in Theorem A uses a winding lemma (a strong component with two or more vertices meets every
row or every column) and a singleton lemma (a singleton component lies in a row and a column that both meet $S$).
See [PROOF.md](PROOF.md).

## Lean

[`Conjectures/FerlandDirectedTorusToughness.lean`](../../lean/Conjectures/FerlandDirectedTorusToughness.lean), namespace
`FerlandDirectedTorusToughness`.

| Statement | Lean name |
| --- | --- |
| Lower bound for every separating set | `torus_lower_bound` |
| Winding lemma | `winding` |
| Singleton lemma | `mem_IJ_of_card_scomp_eq_one` |
| $\omega(T - S^*) = n + m^2 - 2m$, $\lvert S^* \rvert = m$ | `numComp_antiDiag`, `card_antiDiag` |
| $\tau(C_n \square C_m) = m/(n + m^2 - 2m)$ | `torus_toughness`, `ferland_torus_toughness`, `ferland_torus_conjecture_true` |
| Graphs with at most $n - 2$ edges have toughness $0$ | `graphToughness_eq_zero` |
| Theorem B family | `ferland_conj42_counterexample` |
| Conjecture 4.2 is false | `ferland_conjecture_4_2_false` |

Toughness takes values in `WithTop ℚ`, with `⊤` when no separating set exists. Graph toughness is the toughness of the
symmetric digraph.

## Files

- [PROOF.md](PROOF.md): full proof.
- [paper.tex](paper.tex), [paper.pdf](paper.pdf): write-up.
- [verify.py](verify.py): stdlib-only check (`python -O -W error verify.py`, about 7 s). It computes exact toughness of small
  tori by exhaustive search, checks the anti-diagonal count for $2 \le m \le 10$, $m \le n \le 12$, checks both lemmas on
  every subset of four small tori, and checks Theorem B for $4 \le n \le 6$ against all graphs.
