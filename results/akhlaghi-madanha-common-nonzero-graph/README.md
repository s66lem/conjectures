# Disproof of Akhlaghi–Madanha Conjecture 1 (common non-zero graph)

## Status

- **Conjecture:** Conjecture 1 of Z. Akhlaghi and S. Y. Madanha, *Common non-zero graphs of groups with few edges*, [arXiv:2609.39290v3](https://arxiv.org/abs/2609.39290) (26 Oct 2026); companion paper in *Journal of Algebra* (`S0021869326004771`). Statement: if $G$ is a finite non-abelian group whose common non-zero graph $\Gamma_{\mathrm{nv}}(G)$ is triangle-free, then $\Gamma_{\mathrm{nv}}(G)$ has at most one edge.
  - The vertices of $\Gamma_{\mathrm{nv}}(G)$ are the non-linear irreducible characters of $G$.
  - Distinct $\chi_1, \chi_2$ are adjacent if $\chi_1(g)\chi_2(g) \ne 0$ for some vanishing element $g$, i.e. some $g$ at which an irreducible character is zero.
- **Outcome:** **Disproved.**
  - $S_3 \times S_3$ (order 36) has $\Gamma_{\mathrm{nv}} = 2K_2 \sqcup K_1$: the edges are $\rho\otimes 1 \sim \rho\otimes\mathrm{sgn}$ and $1\otimes\rho \sim \mathrm{sgn}\otimes\rho$, and $\rho\otimes\rho$ is isolated.
  - An infinite family of $2$-groups $G_k$ of order $2^{2k+3}$, built from three alternating forms with distinct radicals, has $\Gamma_{\mathrm{nv}}(G_k) = 3K_2$. The smallest counterexamples have order 32.
  - Among direct products of two strongly $H_1'$-groups, $S_3 \times S_3$ is the only counterexample.
- **Lean 4 formalization:** [`lean/Conjectures/AkhlaghiMadanhaCommonNonZeroGraph.lean`](../../lean/Conjectures/AkhlaghiMadanhaCommonNonZeroGraph.lean) (Lean `v4.33.1` + Mathlib, standard axioms only).
  - Irreducible characters are traces of Mathlib `Representation.IsIrreducible` finite-dimensional complex representations. Vanishing elements and `commonNonZeroGraph` follow the paper's definitions.
  - For $S_3 \times S_3$, the nine outer-tensor representations are built and proved irreducible (`isIrreducible_of_norm_one`, via Maschke). They are proved to be all irreducible characters (`isIrrChar_iff`, via `char_orthonormal` and the column relation).
  - The graph is proved triangle-free with exactly two edges: `cliqueFree_three`, `edgeSet_eq`, `edgeSet_encard`. The final theorem is `akhlaghi_madanha_conjecture_1_false`.
  - **Scope:** Lean covers the $S_3 \times S_3$ counterexample only. The class-2 criterion (Theorem 1), the family $G_k$ (Theorem 2) and the direct-product classification (Theorem 3) are proved in [`PROOF.md`](PROOF.md) and checked computationally in `verify.py`. They are not formalized.
- **Python verification:** [`verify.py`](verify.py) (stdlib only) certifies $\mathrm{Irr}(G)$ and computes $\Gamma_{\mathrm{nv}}$ for:
  - $S_3\times S_3$ and $(C_2\times C_2)\wr C_2$;
  - $G_1, G_2, G_3$ (orders 32, 128, 512).

  It also checks the Theorem 2 form conditions for $k \le 40$.
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)).

## Files

- [`PROOF.md`](PROOF.md): complete proof (Sections 1–4) and the verification scope.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED`.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
