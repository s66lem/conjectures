# Disproof of Gao's Conjecture 5.1(2) on $R + RR$ of uniform hypergraphs

## Status

- **Problem:** W. Gao, *On the Sum of the Randić Index and the Reciprocal Randić Index of Uniform Hypergraphs*, *Discrete Math. Lett.* **17** (2026) 7–14, doi:[10.47443/dml.2025.164](https://doi.org/10.47443/dml.2025.164) ([PDF](https://www.dmlett.com/archive/v17/DML26_v17_pp7-14.pdf)). With $P_e = \prod_{v \in e} d_H(v)$, the index is $(R+RR)(H) = \sum_{e} (\sqrt{P_e} + 1/\sqrt{P_e})$. Conjecture 5.1(2) states that if $\binom nk < m < \binom{n+1}k$, then a connected $k$-uniform hypergraph with $m$ edges that maximises $R+RR$ has $n+1$ vertices and satisfies $|d(v_1)-d(v_2)| \le 1$.
- **Outcome:** **Part (2) is false for every $k \ge 2$ and every $n \ge k+1$**, with $m = \binom nk + 1$. Let $G^* = K_n^{(k)}$ plus one edge through $k-1$ old vertices and a new vertex. $G^*$ is connected and not almost regular, and every almost-regular $k$-uniform hypergraph on $n+1$ vertices with $m$ edges has strictly smaller $R+RR$. So no maximiser satisfies Part (2).
- **Smallest counterexample:** $k = 2$, $m = 4$, $n = 3$. The paw (a triangle plus a pendant edge) has value $5/2 + 14/\sqrt6 + 4/\sqrt3 \approx 10.525$. Every almost-regular graph on 4 vertices with 4 edges is $C_4$, with value $10$. An exhaustive search shows that the paw is the global maximiser.
- **Scope:** Part (1), that $K_n^{(k)}$ is the maximiser when $m = \binom nk$, is not addressed and remains open. It holds in the small exhaustive cases listed in `verify.py`. Since Conjecture 5.1 is the conjunction of (1) and (2), it is false as stated.
- **Lean 4 formalization:** [`lean/Conjectures/GaoHypergraphRandicReciprocal.lean`](../../lean/Conjectures/GaoHypergraphRandicReciprocal.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`). The existence of a maximiser (finitely many isomorphism classes) is not formalised. Instead, the Lean file proves that no maximiser satisfies Part (2), and that Part (2) implies that no maximiser exists.
- **Python verification:** [`verify.py`](verify.py), standard library only.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Lean theorems

| Theorem | Statement |
|---|---|
| `gao_conjecture_5_1_part2_false_all_k_n` | For $k \ge 2$, $n \ge k+1$: `Gstar k n` is connected, has $\binom nk + 1$ edges, $\binom nk < \lvert E\rvert < \binom{n+1}k$, is not almost regular, and beats every almost-regular `H : UniformHypergraph (Fin (n+1)) k` with $\binom nk + 1$ edges. |
| `randicSum_lt_Gstar` | The same comparison for `H` on any vertex type with $n+1$ elements. |
| `no_maximizer_satisfies_part2` | A maximiser with $\binom nk + 1$ edges never has $n+1$ vertices and is never almost regular. |
| `conjecture51Part2_implies_no_maximizer` | `Conjecture51Part2 k` implies that no maximiser with $\binom nk+1$ edges exists. |
| `gao_conjecture_5_1_part2_false_paw` | $k=2$, $m=4$, $n=3$: the paw is connected, has 4 edges, is not almost regular, and beats every almost-regular 4-vertex hypergraph with 4 edges. |
| `paw_randicSum_eq`, `paw_randicSum_gt` | $(R+RR)(\text{paw}) = 5/2 + 14/\sqrt6 + 4/\sqrt3 > 21/2$. |
| `almostRegular_four_four_eq_ten` (`_graph`) | Every almost-regular 2-uniform hypergraph (or simple graph on `Fin 4`) with 4 vertices and 4 edges has value $10$. |
| `randicSum_le_of_deg_bounds`, `randicSum_le_two` | Lemma 1: upper bounds from degree bounds, and AM–GM for $k=2$. |
| `Gstar_lower` | Lemma 2: lower bound for $\sqrt D \cdot (R+RR)(G^*)$. |

### Definitions

- `UniformHypergraph V k`: `edges : Finset (Finset V)` with every edge of size `k`. `deg`, `edgeProd` and `randicSum` follow Gao's eq. (1)–(2). `Connected` is connectivity of the primal graph, and `AlmostRegular` is `∀ u v, deg u ≤ deg v + 1`.
- `ofGraph`/`toGraph` identify simple graphs with 2-uniform hypergraphs (`ofGraph_toGraph`, `toGraph_ofGraph`, `ofGraph_deg`). `ofGraph_randicSum` gives the usual graph formula. `pawGraph = toGraph paw`.
- `Gstar k n : UniformHypergraph (Fin (n+1)) k` consists of the $k$-subsets of $\{0,\dots,n-1\}$ together with $\{0,\dots,k-2,n\}$.
- `IsMaximizer m H`: `H` is connected with `m` edges and no connected `k`-uniform hypergraph with `m` edges, on any finite vertex type, has larger value. `Conjecture51Part2 k` is Part (2) stated for all `m, n`.

## Computational checks

`python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 3 s. It checks:

- exhaustive search for $k=2$, $m=4$ (at most 5 vertices) and $k=3$, $m=5$ (5 vertices);
- exact rational bounds showing that $G^*$ beats the almost-regular bound for $k=2$, $3 \le n < 40$, and for $3 \le k \le 8$, $k+1 \le n \le k+15$;
- the case split of the proof: $\binom{n-1}{k-1} < n+k+1$ with $n \ge k+2$ only for $(3,5)$ and $(4,6)$; $n=k+1$ forces $k$-regularity; the degree ranges in the small cases;
- the polynomial and closing inequalities used in the Lean case lemmas.

## Files

- [`PROOF.md`](PROOF.md): complete proof and Lean theorem map.
- [`verify.py`](verify.py): standalone verifier.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
