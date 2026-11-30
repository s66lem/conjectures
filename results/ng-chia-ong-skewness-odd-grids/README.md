# Proof of Ng–Chia–Ong Conjectures 1.3 and 2.4 (Skewness of Odd Grids, `AJC` 96(3), 2026)

## Status

- **Conjectures:** C. L. Ng, G. L. Chia, P.-H. Ong, *On the skewness of hypercubes of paths*, *Australas. J. Combin.* 96(3) (2026), 412–422.
  - Conjecture 1.3: for $n \ge 3$ and odd $k$, $Q_{k,n} = P_k^{\square n}$ is nearly $\mu$-skew.
  - Conjecture 2.4: for odd $k, m, n$, $P_k \square P_m \square P_n$ is nearly $\mu$-skew.

  Nearly $\mu$-skew means $\mathrm{sk} = \mu + 1$, where $\mu = q - 2(p-2)$.
- **Outcome:** **Proved.** The paper's Theorems 1.2 and 2.3(ii) give $\mathrm{sk} \le \mu + 1$. We prove $\mathrm{sk} \ge \mu + 1$.
- **Lean 4 formalization:** [`lean/Conjectures/NgChiaOngSkewnessOddGrids.lean`](../../lean/Conjectures/NgChiaOngSkewnessOddGrids.lean). It proves the lower bound $\mathrm{sk} \ge \mu + 1$ and the exact $\mu$ formulas using standard axioms only. The paper's upper bound enters only as a hypothesis of `conjecture_1_3_of_upper_bound` and `conjecture_2_4_of_upper_bound`.
- **Preprint:** [`paper.pdf`](paper.pdf), compiled from [`paper.tex`](paper.tex).

## Summary of Proof

Let $H$ be a finite subgraph of the lattice $\mathbb{Z}^d$ with an odd number $p \ge 5$ of vertices. Then every planar subgraph of $H$ has at most $2p - 5$ edges.

- A planar subgraph with $2p - 4$ edges must be connected. In a genus-0 rotation system of such a subgraph, every face is a non-backtracking closed walk of length 4, hence a unit square.
- Mark the edge $\{u, u \pm e_i\}$ by $\sum_{l > i} u_l \bmod 2$. Each unit square carries an odd number of marks, and each edge lies on two face sides.
- So the face count $p - 2$ is even, which contradicts $p$ being odd.

Both graph families have $p = k^n$ or $p = kmn$ vertices. This number is odd and at least 27.

## Files

- [`PROOF.md`](PROOF.md): the complete proof.
- [`verify.py`](verify.py): standalone checks, run as `python -O -W error verify.py`. It checks:
  - the marking lemma for $d \le 5$;
  - the $\mu$ formulas;
  - the paper's even case $P_3 \square P_3 \square P_4$;
  - that $P_3^3$ and $P_3 \square P_3 \square P_5$ have no spanning quadrangulation;
  - that $\mathrm{sk}(P_3^3) = \mu + 1$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): the preprint.
