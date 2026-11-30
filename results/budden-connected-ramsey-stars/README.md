# Multicolor connected Ramsey numbers of stars (Budden–Moun–Jakhar–Prange, Conjecture 4.1)

## Status

- **Conjecture:** Conjecture 4.1 of M. Budden, M. Moun, J. Jakhar and R. Prange, *Multicolor connected Ramsey numbers*, *Australas. J. Combin.* **95**(2) (2026), 364–380 ([PDF](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p364.pdf)). It states: for $t \ge 2$ and all $n_i \ge 3$, the tuple $(K_{1,n_1}, \dots, K_{1,n_t})$ is Ramsey-connected, i.e. $rc = r$.
- **Outcome:** **Disproved for every $t \ge 3$.** Write $a_c = n_c - 1$, $p = r - 1$, $\delta = \sum_c a_c - (p - 1) \in \{0, 1\}$ and $s = \#\{c : n_c = 3\}$. If $p \ge 2t + 2$ and $s \ge \delta + 2$, then no strongly connected coloring of $K_p$ avoids the stars, so $rc < r$. Examples:
  - $(3, \dots, 3, m)$ with $t \ge 3$ and $m \ge 4$;
  - $(3, \dots, 3, 4, 4)$ with $t \ge 5$;
  - the smallest, $rc(K_{1,3}, K_{1,3}, K_{1,4}) = 8 < 9 = r(K_{1,3}, K_{1,3}, K_{1,4})$.
- **Lean 4 formalization:** [`lean/Conjectures/BuddenConnectedRamseyStars.lean`](../../lean/Conjectures/BuddenConnectedRamseyStars.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only). It contains the definitions, a full proof of the Burr–Roberts theorem, the obstruction, both families, and the exact values for $(3,3,4)$. Everything is checked by the kernel; there is no `native_decide`.
- **Python verification:** [`verify.py`](verify.py), standard library only. It:
  - calibrates against Theorems 2.1 and 2.2 of the paper;
  - refutes $(3,3,4)$ on $K_8$ and $(3,3,5)$ on $K_9$ exhaustively;
  - checks the Lean witnesses on $K_6$ and $K_7$;
  - checks the factorizations used in the Burr–Roberts lower bound and the arithmetic of the families.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Lean theorems

| Theorem | Statement |
|---|---|
| `avoidsStars_iff_not_hasMonoStar` | Degree caps $\deg_c < n_c$ are equivalent to having no monochromatic $K_{1,n_c}$. |
| `starRamseyNumber_eq_burrRoberts` | Burr–Roberts: $r(K_{1,n_1}, \dots, K_{1,n_t}) = N - t + 1$ if the number $k$ of even $n_i$ is even and $\ge 2$, and $N - t + 2$ otherwise ($t \ge 1$, $n_i \ge 1$). |
| `obstruction_no_sc_avoiding` | If $p \ge 2t + 2$ and $s \ge \sum_c (n_c - 1) - (p - 1) + 2$, no strongly connected coloring of $K_p$ avoids the stars. |
| `not_ramseyConnected_of_obstruction` | Under the same hypotheses at $p = r - 1$: $rc < r$, so the tuple is not Ramsey-connected. |
| `not_ramseyConnected_three_family` | $(3^{t'}, m)$ is not Ramsey-connected for $t' \ge 2$ and $m \ge 4$. |
| `not_ramseyConnected_caseB_family` | $(3^{t'}, 4, 4)$ is not Ramsey-connected for $t' \ge 3$. |
| `not_ramseyConnected_33m`, `not_ramseyConnected_33344` | The instances $(3,3,m)$ with $m \ge 4$, and $(3,3,3,4,4)$. |
| `conjecture_4_1_false` | The negation of Conjecture 4.1. |
| `forall_t_ge_three_exists_counterexample` | A counterexample exists for every $t \ge 3$. |
| `r_334_eq_nine`, `rc_334_eq_eight`, `rc_334_lt_r_334` | $r(3,3,4) = 9$ and $rc(3,3,4) = 8$. |

### Definitions

- A coloring is `Sym2 (Fin p) → Fin t`. `colorGraph col c` joins distinct $u, v$ with color $c$.
- `IsStronglyConnected` follows Section 1 of the paper verbatim, with a removal sequence `Fin (p - 2t) ↪ Fin p`.
- `starRamseyNumber` is the least $p \ge 1$ with no avoiding coloring.
- `starConnectedRamseyNumber` is the least $p \ge 2t$ with no avoiding strongly connected coloring. For $1 < p < 2t$, no connected $t$-coloring of $K_p$ exists.

## Computational results (not formalized)

A SAT model gives $rc(3,3,5) = 9$, $rc(3,3,6) = 10$, $rc(3,3,3,4) = 10$, $rc(3,3,4,5) = 12$ and $rc(3,3,3,5) = 10 = r - 2$.

It also supports a refined conjecture: for $t \ge 3$, the tuple is Ramsey-connected iff $s \le \delta + 1$ or all $n_i = 3$. This was checked for all $t = 3$ tuples with $n_i \le 7$ and all $t = 4$ tuples with $n_i \le 6$.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (about 1 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
