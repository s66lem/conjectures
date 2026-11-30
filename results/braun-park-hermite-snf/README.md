# Proof of Braun–Park Conjecture 4.11 (`ELA` 42, 2026)

## Status

- **Conjecture:** Conjecture 4.11 of B. Braun and A. Park, *Smith normal forms of graphical Hermite simplices*, *Electronic Journal of Linear Algebra* **42** (2026), 654–667, DOI [`10.13001/ela.2026.10075`](https://doi.org/10.13001/ela.2026.10075) ([arXiv:2511.03822v2](https://arxiv.org/abs/2511.03822v2)).
- **Outcome:** **Proved for every increasing DAG $G$ on $[n]$ and every prime $p$** (and more generally for every DAG $G$ and every prime power $p^e$, $e \ge 1$). Writing $A_{p,G} = p I_n + \sum_{(i,j) \in E(G)} E_{i,j} \in \mathbb{Z}^{n \times n}$, $B = A_{p,G} \bmod p \in \mathbb{F}_p^{n \times n}$, and $r = \mathrm{rank}_{\mathbb{F}_p}(B)$, the elementary divisors $\alpha_1 \mid \alpha_2 \mid \cdots \mid \alpha_n$ of $A_{p,G}$ satisfy:
  - $\alpha_i = 1$ for all $1 \le i \le r$ (in particular $\alpha_r = 1$ whenever $r \ge 1$), and
  - $p \mid \alpha_i$ (hence $\alpha_i \ge p > 1$) for all $r + 1 \le i \le n$ (in particular $\alpha_{r+1} > 1$, since $r < n$ for every increasing DAG on $n \ge 1$ vertices).
  We also prove the exact prime-divisibility generalization for arbitrary $m \ge 1$ and prime $p \mid m$, and show by an $n = 4, r = 2$ pair of DAGs that while $r$ uniquely determines the count of unit elementary divisors, it does not determine the remaining exponent partition.
- **Lean 4 formalization:** [`lean/Conjectures/BraunParkHermiteSNF.lean`](../../lean/Conjectures/BraunParkHermiteSNF.lean) (Lean 4 `v4.33.1` + Mathlib, standard axioms only). Proves the general modular-rank theorem, the prime-power / DAG theorem, and `braun_park_conjecture_4_11` end-to-end.
- **Python verification:** [`verify.py`](verify.py) (stdlib-only) exhaustively computes exact integer Smith normal forms and $\mathbb{F}_p$-ranks for all $2^{\binom{n}{2}}$ increasing DAGs on $n \le 5$ vertices across primes $p \in \{2, 3, 5, 7\}$, plus prime powers $p^e$ and composite $m$, and verifies the $n = 4, r = 2$ non-uniqueness example.
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Files

- [`PROOF.md`](PROOF.md): Complete self-contained proof.
- [`verify.py`](verify.py): Standalone verifier (`python -O -W error results/braun-park-hermite-snf/verify.py`, printing `ALL CHECKS PASSED`).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): Self-contained preprint.
