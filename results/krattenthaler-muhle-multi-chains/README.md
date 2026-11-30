# Geometric multi-chains of t-filters (Krattenthaler–Mühle, ALCO 5(3), Conjecture 5.2)

## Status

- **Problem:** Conjecture 5.2 of C. Krattenthaler and H. Mühle, *The rank enumeration of certain parabolic non-crossing partitions*, *Algebraic Combinatorics* **5**(3) (2022), 437–468, [doi:10.5802/alco.219](https://doi.org/10.5802/alco.219), [arXiv:1910.13244](https://arxiv.org/abs/1910.13244): the number of geometric multi-chains of $t$-filters $(V_m, \dots, V_1)$ in the triangular poset $T_n$ is $\frac{mt+1}{mn+1}\binom{(m+1)n-t}{n-t}$. The case $t = 1$ was known (Athanasiadis, dominant $m$-Shi regions).
- **Outcome:** **Proved** for all $m \ge 0$, $n \ge 1$ and $1 \le t \le n$, by an explicit bijection with $m$-Dyck paths that begin with at least $t$ north steps.
- **Not addressed:** the companion Conjecture 5.6 of the same paper (the $H$-triangle) remains open. It was checked numerically for $m \le 2$, $n \le 5$ and $m = 3$, $n \le 4$, but the bijection here does not send the relevant statistic to $m$-valleys for $m \ge 2$.
- **Lean 4 formalization:** [`lean/Conjectures/KrattenthalerMuhleMultiChains.lean`](../../lean/Conjectures/KrattenthalerMuhleMultiChains.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

$T_n = \{(i, j) \mid 1 \le i < j \le n\}$ with $(i, j) \preceq (k, l)$ iff $i \ge k$ and $j \le l$, and $(i, j) + (j, l) = (i, l)$. A multi-chain of filters $V_m \subseteq \dots \subseteq V_1$ is geometric (Definition 5.1) if, with $V_0 = T_n$ and $V_k = V_m$ for $k > m$, $V_i + V_j \subseteq V_{i+j}$ for all $i, j \ge 1$ and $(T_n \setminus V_i) + (T_n \setminus V_j) \subseteq T_n \setminus V_{i+j}$ for $i + j \le m$. A $t$-filter is a filter of $T_{n;t} = \{(i, j) \in T_n \mid j > t\}$.

With $k_{ij} = \#\{l : (i, j) \in V_l\}$, geometricity is equivalent to $\min(m, k_{ab} + k_{bc}) \le k_{ac} \le k_{ab} + k_{bc} + 1$ for $a < b < c$, and $t$-filters to $k_{ij} = 0$ for $j \le t$. The column sums $e_j = \sum_{i<j} k_{ij}$ give a bijection onto $\{0 = e_1 \le \dots \le e_n : e_j \le m(j-1),\ e_t = 0\}$, which has the conjectured size by the Raney recurrence. See [`PROOF.md`](PROOF.md).

## Lean definitions

Pairs are `ℕ × ℕ` with the paper's `1`-based indices. `Tn n`, `Prec`, `fsum` (formal sum of sets), `Tnt n t` and `IsFilterIn` follow §5.1. A chain is `V : Fin m → Finset (ℕ × ℕ)` with `V l` standing for $V_{l+1}$; `Vat` extends it by $V_0 = T_n$ and $V_k = V_m$ for $k > m$. `IsMultiChainT` says every `V l` is a filter of `Tnt n t` and the chain is nested; `IsGeometric` is (27) ∧ (28). `GeomMultiChains n m t` is the `Finset` of such chains. `IsGeomArray` and `TVanish` are the array conditions, `kOf` and `chainOf` the two directions of the encoding, `colSum` and `phi` the column sums, and `DyckT n m t` the target set of sequences.

## Lean theorems

| Theorem | Statement |
|---|---|
| `geomMultiChain_iff_array` | Chains in `GeomMultiChains n m t` ↔ arrays with `IsGeomArray n m k` and `TVanish t k`, via `kOf` / `chainOf`, mutually inverse on `T_n`. |
| `upset` | Column `j` of a geometric array is an up-set of the shadow tournament `Beats`. |
| `eq_of_colSum_eq` | Geometric arrays with equal column sums are equal (injectivity). |
| `realize`, `exists_array` | Every sequence in `DyckT n m t` is the column-sum vector of `min(m, ⌊x_i - x_j⌋)` for rationals `x_1 > ⋯ > x_n` (surjectivity). |
| `card_geom_eq_card_dyck` | `1 ≤ n → t ≤ n → (GeomMultiChains n m t).card = (DyckT n m t).card`. |
| `card_Seqs_mul` | Raney count: `g(N, r) * ((m + 1) * N + r) = r * choose ((m + 1) * N + r) N`. |
| `krattenthaler_muhle_conjecture_5_2` | For `t ∈ Icc 1 n`: `(m * n + 1) * card = (m * t + 1) * choose ((m + 1) * n - t) (n - t)`, the divisibility, the `Nat` division form, and the `ℚ` form. |
| `example_5_3` | `(GeomMultiChains 3 2 2).card = 5`. |

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in a few seconds. It checks the array encoding against a direct implementation of Definition 5.1 for $(n, m) \in \{(2..4, 1), (3..4, 2), (3, 3)\}$ and all $t$ (including Example 5.3), the bijection, up-set lemma and rational realization for $n \le 6$, $m \le 2$ and $n \le 5$, $m = 3$, the count of sequences for $n \le 8$, $m \le 4$, and the Raney recurrence and closed form for $m \le 6$, $N, r < 30$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-29)

arXiv, Zenodo, GitHub and web searches found only the source paper. The follow-up of Mühle and Tzanaki (*Refined lattice path enumeration and combinatorial reciprocity*, arXiv:2207.14544) counts $m$-Dyck paths starting with at least $t$ north steps but does not treat filters or Conjecture 5.2. Encoding dominant $m$-Shi regions by row sums of the Shi tableau is close to known constructions (Richards, Athanasiadis, Fishel–Vazirani); the $t$-refinement and the self-contained proof are new here.
