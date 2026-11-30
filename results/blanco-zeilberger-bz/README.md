# Blanco–Zeilberger Conjecture 10.1 (B–Z Constants of Cycle and Path Powers)

**Proved for every integer $k\ge1$.** The self-contained proof of the common limit is formalized end-to-end in Lean 4.33.1 with Mathlib.

## Statement

For a finite connected graph $G$ on $n$ vertices, let $\tau(G)$ be the number of spanning trees of $G$, let $L(T)$ denote the set of leaves (degree-$1$ vertices) of a spanning tree $T$, and define the expected leaf fraction
$$
b(G) = \frac{\sum_{T \in \mathcal{T}(G)} |L(T)|}{n\,\tau(G)}.
$$
For a fixed integer $k \ge 1$, the $k$-th power $G^k$ joins distinct vertices at graph distance at most $k$ in $G$. Let $C_k = \{C_n^k : n \ge 2k+1\}$ and $P_k = \{P_n^k : n \ge k+2\}$. Conjecture 10.1 of Blanco and Zeilberger (*Enumerative Combinatorics and Applications* **6**:3 (2026), #S2R17; Conjecture 10.0.1 in arXiv:2507.03841v3) asserts that the limiting leaf fractions (B–Z constants) of $C_k$ and $P_k$ are equal for all $k \ge 1$.

## Result

For every integer $k \ge 1$, both limits $\lim_{n \to \infty} b(C_n^k)$ and $\lim_{n \to \infty} b(P_n^k)$ exist and share the common value $\beta_k$.

- For $k = 1$, $b(C_n) = b(P_n) = 2/n \to \beta_1 = 0$.
- For $k \ge 2$, using the leaf-count bijection $p_G(v) = \deg_G(v)\,\tau(G - v)/\tau(G)$ and single-edge Kirchhoff deletion $\tau(G - e)/\tau(G) = 1 - R_G(e)$ across $2k - 1$ edges of the star at $v$,
$$
\beta_k = 2k \prod_{r=0}^{2k-2} \bigl(1 - R_r^*(0, u_{r+1})\bigr),
$$
where $R_r^*$ is the monotone infinite-strip effective resistance limit on $\Gamma_k$ with the first $r$ star edges at $0$ deleted. A Dirichlet tail-energy decay estimate ($B_{s+k} \le (1 - 1/K) B_s$ with $K = 1 + k(k+1)/2$) sandwiches $R_{D_{n,r}}$ between finite strips and proves convergence on cycles; uniform interior convergence plus a $2m/n$ boundary-vertex bound yields the same limit on paths. Fourier diagonalization of $C_n^k$ additionally expresses $\beta_k$ as a $(2k-1) \times (2k-1)$ determinant in the integral $r_k(d) = \frac{1}{2\pi}\int_0^{2\pi} \frac{2 - 2\cos(dt)}{\lambda_k(t)}\,dt$.

## Artifacts

- [PROOF.md](PROOF.md) — Complete human-readable proof.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf) — Standalone LaTeX preprint.
- [verify.py](verify.py) — Independent Python verification script (`python -O -W error verify.py`).
- [BlancoZeilbergerBZ.lean](../../lean/Conjectures/BlancoZeilbergerBZ.lean) proves the leaf bijection, Kirchhoff’s formula by Cauchy–Binet, the single-edge deletion identity, and the telescoping formula. The Dirichlet estimates give the common limit on paths and cycles in `BlancoZeilbergerBZ.blanco_zeilberger_conjecture_10_1`. The proof uses only the standard Lean axioms.

The public Lean statements are in the namespace `BlancoZeilbergerBZ`.

| Mathematical statement | Lean declarations |
| --- | --- |
| First powers and leaf counts | `power_one`, `leaf_tree_count`, `leaf_probability_formula` |
| Exact first-power fractions and their limits | `k_one_direct`, `k_one_tendsto` |
| Kirchhoff’s cofactor formula and one-edge deletion | `matrix_tree`, `tau_deleteEdge` |
| Dirichlet minimum, its attainment, and Rayleigh monotonicity | `dirichlet_le`, `exists_voltage`, `rayleigh_mono` |
| Interval convergence, tail-energy decay, and cycle convergence | `lemma_A`, `lemma_B`, `lemma_C` |
| Limits on cycles and paths and their common value | `bz_cycle_tendsto`, `bz_path_tendsto`, `blanco_zeilberger_conjecture_10_1` |

The explicit circulant determinant and integral are derived in the proof and preprint. The Python verifier evaluates them numerically for $k=1,2,3,4$ and compares finite deletion ratios with exact rational voltage solves. The Zenodo DOI is pending.

For a uniformly chosen root, both graph families have the same Benjamini–Schramm limit, the $k$th power of the integer line. Lyons (2005) and Aldous–Lyons (2007) give the local weak convergence context. The argument here compares finite electrical networks directly. [Lyons (2005)](https://doi.org/10.1017/S096354830500684X) · [Aldous–Lyons (2007)](https://doi.org/10.1214/EJP.v12-463)

## Source

- P. Blanco and D. Zeilberger, *Automated Counting of Spanning Trees for Several Infinite Families of Graphs*, Enumerative Combinatorics and Applications **6**:3 (2026), #S2R17. [doi:10.54550/ECA2026V6S3R17](https://doi.org/10.54550/ECA2026V6S3R17) · [arXiv:2507.03841v3](https://arxiv.org/abs/2507.03841v3)
