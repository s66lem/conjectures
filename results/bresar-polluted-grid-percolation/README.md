# Polluted 2-Percolation in Grids: $m_k^{\max}(P_m \square P_n, 2) \ne m(P_m \square P_n, 2) + k$, with Unbounded Gap

**Problem:** §4 open problem of B. Brešar, J. Hedžet, M. A. Henning, *On polluted bootstrap percolation
in Cartesian grids*, Australas. J. Combin. **96(1)** (2026) 27–37,
[arXiv:2506.18345](https://arxiv.org/abs/2506.18345).

**Status:** **Answered negatively.** The paper's lower bound $m_k^{\max} \ge m + k$ is not the exact
value: it fails for $7\times7$, $k=8$ and for $8\times6$, $k=7$, and the gap is unbounded. Formalized in
Lean 4 with standard axioms only.

## Question

Theorem 3.7 of the paper: if $k \le \lceil (m-2)(n-2)/2 \rceil$ then
$m_k^{\max}(P_m \square P_n,2) \ge m(P_m \square P_n,2) + k$. Section 4:

> We suspect the lower bound could be the exact value and we pose it as an open problem.

Here $m(H,2)$ is the 2-neighbour bootstrap percolation number and
$m_k^{\max}(G,2) = \max\{m(G-A,2) : |A| = k\}$ (polluted vertices are never infected).

## Result

| Grid | $k$ | $\lceil (m-2)(n-2)/2 \rceil$ | $m(G,2)+k$ | $m(G-A,2)$ |
|---|---|---|---|---|
| $7 \times 7$ | 8 | 13 | 15 | **16** |
| $8 \times 6$ | 7 | 12 | 14 | **15** |
| $7 \times (6p+1)$ | $8p$ | $15p-2$ | $11p+4$ | $\ge 12p+4$ |

The lower bounds refine the paper's perimeter argument: if a vertex $w$ has $\ell$ neighbours whose only
neighbour is $w$, those leaves are forced into $S$, and $w$ is then either in $S$ or infected with at
least $\ell$ infected neighbours, which costs $2\ell - 4$ extra in the identity
$4|S| = \mathrm{per}(H) + 2e(S) + 2\sum_t (d_t-2)$. A ring of 8 polluted cells around $w$ isolates a plus
pentomino ($\ell = 4$); in $8\times6$ seven cells give a T with $\ell = 3$. See [PROOF.md](PROOF.md).

**Open:** $k = \lceil (m-2)(n-2)/2 \rceil$ exactly; $k \le 6$ on large grids (no counterexample found,
and exhaustive search finds none on grids up to $6\times5$); the analogous question on tori; the exact
value of $m_k^{\max}$.

## Lean 4

[`BresarPollutedGridPercolation.lean`](../../lean/Conjectures/BresarPollutedGridPercolation.lean),
namespace `BresarPollutedGridPercolation`. Definitions: `gridGraph m n : SimpleGraph (Fin m × Fin n)`,
`pollutedGrid m n A := (gridGraph m n).induce {v | v ∉ A}`, the inductive closure `Reach H S`,
`Percolates H S := ∀ v, Reach H S v`, `percNum H := sInf {s | ∃ S, S.card = s ∧ Percolates H S}`, and
`pollutedMaxPercNum m n k := sSup {percNum (pollutedGrid m n A) | A.card = k}`.

| Theorem | Statement |
|---|---|
| `perimeter_step` | `phi H (insert v X) = phi H X + 4 - 2 * nb H X v` for `v ∉ X` |
| `perimeter_monovariant` | `Seq H S X → phi H X ≤ phi H S` (one-vertex-at-a-time infection) |
| `perimeter_lower_bound` | `Percolates H S → per H ≤ 4 * S.card` |
| `leaf_mem` | a vertex with at most one neighbour lies in every percolating set |
| `gadget_bound` | `per H + (2ℓ - 4) * W.card ≤ 4 * S.card` for gadget centres `W` with `ℓ ≤ 4` leaves |
| `per_gridGraph`, `per_pollutedGrid` | `per = 2(m+n)`, and `2(m+n) + 4|A|` for `A` interior and independent |
| `grid_percNum_eq` | `percNum (gridGraph m n) = (m + n + 1) / 2` for all `m, n ≥ 1` |
| `counterexample_7x7` | `A.card = 8`, `percNum (gridGraph 7 7) = 7`, `percNum (pollutedGrid 7 7 A) = 16` |
| `counterexample_8x6_k7` | `A.card = 7`, `percNum (gridGraph 8 6) = 7`, `percNum (pollutedGrid 8 6 A) = 15` |
| `open_problem_false` | `¬ ∀ m n k, 1 ≤ m → 1 ≤ n → k ≤ ⌈(m-2)(n-2)/2⌉ → pollutedMaxPercNum m n k = percNum (gridGraph m n) + k` |
| `unbounded_gap_family` | `∀ p, ∃ m n A, A.card = 8p ∧ 8p ≤ ⌈(m-2)(n-2)/2⌉ ∧ percNum (gridGraph m n) + A.card + p ≤ percNum (pollutedGrid m n A)` |
| `pollutedMax_gap_unbounded` | `∀ g, ∃ m n k, k ≤ ⌈(m-2)(n-2)/2⌉ ∧ percNum (gridGraph m n) + k + g ≤ pollutedMaxPercNum m n k` |

Build and axiom check (Tincan): `lake env lean Conjectures/BresarPollutedGridPercolation.lean` returns 0
with no messages. All 99 theorems depend on at most `[propext, Classical.choice, Quot.sound]`. No
`native_decide`. The explicit percolating sets are checked with `decide +kernel` on a bounded number of
synchronous rounds (`S77_rounds`, `S86_rounds`).

## Files

- [PROOF.md](PROOF.md): self-contained proof.
- [verify.py](verify.py): standalone checks (`python -O -W error verify.py`, about 2 s): grid formula by
  brute force for $m, n \le 5$ and the Lean seed set for $m, n \le 14$, the perimeter identity on random
  instances, both counterexamples, and the hypotheses of the gadget bound for the family, $p \le 8$.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.
