# Complete Characterization of Realizable Proper Total Domination Triples (Chartrand–Salehi–Zhang, `DML` 17, 2026, Problem 3.1)

## Status

- **Problem:** Problem 3.1 of G. Chartrand, E. Salehi, and P. Zhang, *Realizability in Proper Total Domination in Graphs*, *Discrete Mathematics Letters* **17** (2026), 37–44, DOI `10.47443/dml.2026.029`: does there exist a triple $(a, b, c)$ with $(a, b, c) \in \{(3, 4, 4), (3, 4, 5), (4, 5, 5), (4, 5, 6)\}$ or $5 \le a \le b \le 2a - 2$ ($b \le c$) that is not realizable as $(\gamma_t(G), \gamma_{pt}(G), \Gamma_{pt}(G))$ for any connected graph $G$?
- **Outcome:** **Resolved (No — complete realizability characterization proved).** Every triple listed in Problem 3.1 is realizable. Combined with Theorem 1.3 of the paper, a triple $(a, b, c)$ with $2 \le a \le b \le c$ is realizable by a connected graph if and only if either $2 \le a \le 4$ and $b \ge a + 1$, or $a \ge 5$.
- **Lean 4 formalization:** [`lean/Conjectures/ProperTotalDominationTriples.lean`](../../lean/Conjectures/ProperTotalDominationTriples.lean) (complete, standard axioms only).
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)).

## Summary of Constructions

- **Four exceptional triples:** explicit connected graphs on $8$–$9$ vertices for $(3, 4, 4)$, $(3, 4, 5)$, $(4, 5, 5)$, and $(4, 5, 6)$.
- **Odd rigid triples $(2k - 1, 2k - 1, 2k - 1)$ ($k \ge 3$):** family $O(k)$ of order $4k$ built on $K_{k-1, k}$ with a pendant leaf on every core vertex and two auxiliary vertices $t, z$.
- **Odd non-rigid triples $(2k - 1, 2k - 1 + p, 2k - 1 + p + q)$ ($k \ge 3$, $p + q \ge 1$):** family $H(k, p, q)$ attaching $p$ blades (triangles) and $q$ leaves to one vertex $x_1$ of $K_{k-1, k}$.
- **Even non-rigid triples $(2k, 2k + p, 2k + p + q)$ ($k \ge 3$, $p + q \ge 1$):** family $\mathrm{Ev}(k, p, q)$ attaching $p$ blades and $q$ leaves to a hub vertex $h$.
- **Even rigid triples $(a, a, a)$ ($a \ge 6$ even):** explicit rigid graphs $E_2$ ($a = 6$, order $15$) and $R_8$ ($a = 8$, order $18$), and single-edge joins $J(3, (a - 4)/2)$ of $O(3)$ and $O((a - 4)/2)$ for all even $a \ge 10$.

## Files

- [`PROOF.md`](PROOF.md): Complete constructive proofs for all four exceptional triples and all infinite families ($O, H, \mathrm{Ev}, J, E_2, R_8$).
- [`verify.py`](verify.py): Standalone verification script checking all four exceptional graphs by full $2^n$ enumeration, pruning equivalence, and all constructions over $55$ parameter triples.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): Self-contained preprint.
