# Antichain rowmotion on constant fences (Elizalde–Plante–Roby–Sagan, ALCO 6(1), Conjecture 5.4(a))

## Status

- **Problem:** Conjecture 5.4(a) of S. Elizalde, M. Plante, T. Roby, B. E. Sagan, *Rowmotion on fences*, *Algebraic Combinatorics* **6**(1) (2023) 17–36, [doi:10.5802/alco.256](https://doi.org/10.5802/alco.256), [arXiv:2108.12443](https://arxiv.org/abs/2108.12443). The conjecture states that on the constant fence $\breve F(a^t)$ the antichain cardinality statistic $\chi$ is homometric under rowmotion: rowmotion orbits of antichains of equal size have equal $\chi(O) = \sum_{A \in O} \#A$. The authors checked $a + t \le 12$ and proved $t \le 4$ and $a = 2$.
- **Outcome:** **Disproved.** In $\breve F(3^{14})$ ($n = 41$), the antichains $A_1 = \{x_7, x_{18}, x_{30}\}$ and $A_2 = \{x_6, x_{13}, x_{23}, x_{30}\}$ lie in orbits of size $90$ with $\chi = 792$ and $\chi = 798$. A second counterexample is $\breve F(4^{12})$ ($n = 47$): the orbits of $\{x_1, x_8, x_{16}, x_{25}\}$ and $\{x_1, x_9, x_{17}, x_{25}, x_{33}\}$ have size $180$ and $\chi = 1564$ and $\chi = 1598$. $\breve F(3^{14})$ is the smallest counterexample by $n$.
- **Prior work:** Part (b), about order ideals and the statistic $\hat\chi$, was disproved in `aliromman/math` PR #51 (`conjectures/FenceRowmotion`) using an orbit of size $237$ in $\breve F(3^{11})$. That work leaves part (a), about antichains, open. This result settles part (a).
- **Lean 4 formalization:** [`lean/Conjectures/ElizaldeFenceRowmotion.lean`](../../lean/Conjectures/ElizaldeFenceRowmotion.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`; the orbit computations use `decide +kernel`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Definitions

The fence $F(\alpha)$ for $\alpha = (\alpha_1, \dots, \alpha_t)$ is a path whose $i$-th segment has $\alpha_i$ edges. The first segment increases and the directions alternate. $\breve F(\alpha)$ removes the two end points of $F(\alpha)$, which leaves $x_1, \dots, x_n$ with $n = \sum \alpha_i - 1$. Antichain rowmotion is $\rho(A) = \min(P \setminus {\downarrow}A)$. Its inverse $\rho^{-1}(A) = \max(P \setminus {\uparrow}A)$ has the same orbits, so orbit sizes and $\chi$ do not depend on the direction.

## Lean definitions

For any finite poset `P`: `downClosure A` is ${\downarrow}A$, and `maximals` and `minimals` give the maximal and minimal elements. `rowmotion A := minimals (univ \ downClosure A)` is rowmotion on antichains, and `rowmotionIdeal I := downClosure (minimals (univ \ I))` is rowmotion on ideals. `orbitSize A := Function.minimalPeriod rowmotion A`, `orbit A` is the image of `k ↦ rowmotion^[k] A` for `k < orbitSize A`, and `chiSum A := ∑ B ∈ orbit A, B.card`. `IsChiHomometric P` says that antichains with equal `orbitSize` have equal `chiSum`.

`Fence α` (with `α : List ℕ`) is `Fin (α.sum - 1)`. Element `i` is $x_{i+1}$. The order says $x \le y$ iff the path from $x$ to $y$ is monotone increasing. `up α v` gives the direction of the edge $x_{v+1}$ — $x_{v+2}$, which is edge $v + 2$ of $F(\alpha)$. `constFence a t := Fence (List.replicate t a)`. `paperSet α S` is $\{x_j : j \in S\}$ in the paper's 1-based indexing.

## Lean theorems

| Theorem | Statement |
|---|---|
| `elizalde_conjecture_5_4a_false` | `¬ ∀ a t : ℕ, 1 ≤ a → 1 ≤ t → IsChiHomometric (constFence a t)` |
| `fence_3_14_not_homometric` | `¬ IsChiHomometric (constFence 3 14)` |
| `A1_period`, `A2_period` | `rowmotion^[90] A = A` |
| `A1_aperiodic`, `A2_aperiodic` | `∀ k, 1 ≤ k → k ≤ 89 → rowmotion^[k] A ≠ A` |
| `A1_isAntichain`, `A2_isAntichain` | `A₁`, `A₂` are antichains |
| `A1_orbitSize`, `A2_orbitSize` | `orbitSize A = 90` |
| `A1_chiSum`, `A2_chiSum` | `chiSum A₁ = 792`, `chiSum A₂ = 798` |
| `fence_4_12_not_homometric` | `¬ IsChiHomometric (constFence 4 12)`, from `B1_*`, `B2_*` (period 180, `χ` 1564 and 1598) |
| `fence_4_3_4_orbit` | In $\breve F(4,3,4)$, $\{x_1, x_7\}$ has orbit size $5$, $\chi = 10$, and the orbit printed in the paper |
| `fence_5_4_orbit` | In $\breve F(5,4)$, $\{x_1\}$ has orbit size $21$ and $\chi = 32$ (Figure 5) |
| `le_iff_reflTransGen` | The order of `Fence α` is the reflexive transitive closure of the cover relation `Covers α` |
| `downClosure_maximals`, `maximals_downClosure` | `I ↦ max I` and `A ↦ ↓A` are inverse bijections between order ideals and antichains |
| `downClosure_rowmotion`, `rowmotion_eq_maximals` | Antichain rowmotion corresponds to ideal rowmotion |
| `rowmotion_dec` | The bit-mask step `rhoMask` computes `rowmotion` on the corresponding `Finset` |

## Files

- [`PROOF.md`](PROOF.md): statement, proof, tiling cross-check and minimality.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in under a second. It reproduces the paper's $\breve F(4,3,4)$ and $\breve F(5,4)$ data and checks homometry on all constant fences with $a + t \le 9$. It verifies both counterexamples and checks that $\rho^{-1}$ produces the same orbits.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
