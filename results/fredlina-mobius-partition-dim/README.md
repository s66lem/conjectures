# Partition dimension of Möbius ladders and burger graphs (Fredlina–Putri–Baskoro, Problem 1, *EJGTA* 14(2) 2026)

## Status

- **Problem:** Problem 1 of K. Q. Fredlina, P. E. Putri, E. T. Baskoro, *On the dominating partition dimension of Möbius ladders and burger graphs*, *Electronic Journal of Graph Theory and Applications* **14**(2) (2026) 455–469, DOI [`10.5614/ejgta.2026.14.2.13`](https://doi.org/10.5614/ejgta.2026.14.2.13): determine $p(M_n)$ and $p(B(n,1))$, and the $n$ with $\gamma_p = p + 1$.
- **Möbius ladders (settled for every even $n \ge 4$):** $p(M_n) = 4$ for $n \in \{4, 6, 8\}$ and $p(M_n) = 3$ for every even $n \ge 10$. With the paper's theorem $\gamma_p(M_n) = 4$, this gives $\gamma_p(M_n) = p(M_n) + 1$ if and only if $n \ge 10$.
- **Burger graphs $B(n, 1)$:** $p(B(n,1))$ is not determined by $n$. For $n = 4$, the admissible permutations $\sigma_{\min} = (1\,2)$ and $\sigma_{\text{full}} = (1\,2)(3\,4)$ give $p = 4$ and $p = 3$ respectively (at $n = 5$ the values swap; `verify.py`). The value of $p(B(n,1))$ for general admissible $\sigma$ remains open.
- **Lean 4 formalization:** [`lean/Conjectures/FredlinaMobiusPartitionDim.lean`](../../lean/Conjectures/FredlinaMobiusPartitionDim.lean) (Lean 4 `v4.33.1` + Mathlib, standard axioms only, no `native_decide`). Main declarations:
  - `mobiusLadder_dist`: $d(i, j) = \min(c, m + 1 - c)$ on $M_{2m}$, $c$ the cyclic distance, for all $m \ge 2$;
  - `partitionDim_ge_three`, `mobiusLadder_partitionDim_ge_three`: $p \ge 3$ for connected graphs of minimum degree $3$, hence for $M_{2m}$;
  - `mobiusLadder_partitionDim_small`: $p(M_4) = p(M_6) = p(M_8) = 4$;
  - `mobiusLadder_partitionDim_ten`: $p(M_{10}) = 3$;
  - `mobiusLadder_partitionDim_ge_twelve`: $p(M_{2m}) = 3$ for all $m \ge 6$;
  - `fredlina_mobius_partitionDim`: $\forall m \ge 2,\ p(M_{2m}) = 4$ if $m \le 4$, else $3$;
  - `burger_depends_on_permutation`: both permutations are admissible and $p(B(4,1))$ equals $3$ and $4$.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, about 2 s) checks the distance formula, the closed-form tables and both patterns against BFS ($n \le 1600$), the exhaustive small cases, and the burger graphs at $n = 4, 5$.

## Files

- [`PROOF.md`](PROOF.md): self-contained proof.
- [`verify.py`](verify.py): `python -O -W error results/fredlina-mobius-partition-dim/verify.py` prints `ALL CHECKS PASSED`.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Definitions in the formalization

`partitionDim G` is the least `k` such that some surjective `π : V → Fin k` is resolving, where `classDist G π v j` is the infimum of `G.dist v u` over `π u = j` and resolving means `v ↦ (classDist G π v j)_j` is injective. `mobiusLadder n` is the graph on `Fin n` with `i ~ (i + 1) mod n` and `i ~ (i + n/2) mod n`. `burgerGraph n σ` is the graph on `Fin n ⊕ Fin n` (`inl i = v_{i+1}`, `inr i = u_{i+1}`) with the two cycles and the edges `v_i u_{σ(i)}`; `IsBurgerPerm n q σ` is the admissibility condition of the paper's Definition 1.2.
