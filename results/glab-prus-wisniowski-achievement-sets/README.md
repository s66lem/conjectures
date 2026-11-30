# Centers of Distances Rigidity and Extreme Boundary Hausdorff Dimensions of Achievable Cantorvals

This package resolves **Problems 23(i), 23(ii), and 34** of Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets -- current results and open problems* (`arXiv:2512.17285v1`, December 2025).

## Main Results

### Part A — Problem 34 (Disproof via Structural Rigidity & Sharp Positive Contrast)

For $K \subseteq \mathbb{R}$, define its center of distances by
$$\mathcal{C}(K) := \{\alpha \ge 0 : \forall x \in K,\ \exists y \in K,\ |x - y| = \alpha\}.$$

1. **Rigidity Theorem (`centerOfDistances_rigidity`):** Let $K \subseteq \mathbb{R}$ be nonempty and compact, and suppose $[0, r] \subseteq \mathcal{C}(K)$ for some $r > 0$. Then:
   - $K = \bigcup_{i=0}^{N-1} [u_i, v_i]$ is a finite union of pairwise separated closed intervals with $v_i - u_i \ge 2r$ and $v_i < u_{i+1}$.
   - The space of connected components of $\mathcal{C}(K)$ is finite.
2. **Disproof of Problem 34 (`problem34_disproof`):** The set
   $$C := [0, 1] \cup \{2\} \cup \left\{2 + \frac{1}{n + 1} : n \in \mathbb{N}\right\}$$
   is compact with $0 \in C \subseteq [0, \infty)$, yet no compact $K \subseteq \mathbb{R}$ satisfies $\mathcal{C}(K) = C$.
3. **Sharp Positive Contrast (`problem34_positive_contrast`):** If $M > 0$ and $C \subseteq \{0\} \cup [M/2, M]$ is compact with $0, M \in C$, then the compact set
   $$K := C \cup [M, 3M] \cup (4M - C) \cup [100M, 102M] \cup [250M, 252M]$$
   satisfies $\mathcal{C}(K) = C$. Thus touching $0$ is essential for the rigidity obstruction.

### Part B — Problem 23(i) & 23(ii) (Achievable Cantorvals with $\dim_{\mathrm{H}}(\mathrm{Fr}\,E) \in \{1, 0\}$)

For a real series $\mathbf{x} = (x_n)_{n \ge 0}$, define its achievement set
$$E(\mathbf{x}) := \left\{\sum_{n=0}^{\infty} \varepsilon_n x_n : \varepsilon \in \{0, 1\}^{\mathbb{N}}\right\}.$$

1. **Problem 23(i) (`problem23_dim_one`):** There exists an explicit positive summable block series $\mathbf{x}^{(1)}$ (built from binary-plus-odd-shift blocks $(2, 4, \dots, 2^{k+3}, 2^{k+1} + 1) \cdot s_{k+1}$) whose achievement set $E(\mathbf{x}^{(1)})$ is compact, contains a nondegenerate closed interval, has infinitely many pairwise disjoint open gaps separating points of $E(\mathbf{x}^{(1)})$, satisfies $\overline{\mathrm{int}(E(\mathbf{x}^{(1)}))} = E(\mathbf{x}^{(1)})$ (hence is an achievable Cantorval by the Guthrie–Nymann Classification Theorem), and satisfies
   $$\dim_{\mathrm{H}}(\mathrm{Fr}\,E(\mathbf{x}^{(1)})) = 1.$$
   *(Note: A contemporaneous candidate preprint on Metriq PRISM, "An Achievable Cantorval with Full-Dimensional Boundary", also addresses Problem 23(i); our telescoping Moran construction and Lean 4 proof are independent, and Problems 23(ii) and 34 are wholly original.)*
2. **Problem 23(ii) (`problem23_dim_zero`):** There exists an explicit positive summable block series $\mathbf{x}^{(0)}$ (built from generalized Guthrie–Nymann blocks $(3^{m_k}, 2^{m_k}) \cdot s_{k+1}$ with $m_k = 2^{k+2}$) whose achievement set $E(\mathbf{x}^{(0)})$ is compact, contains a nondegenerate closed interval, has infinitely many pairwise disjoint open gaps separating points of $E(\mathbf{x}^{(0)})$, satisfies $\overline{\mathrm{int}(E(\mathbf{x}^{(0)}))} = E(\mathbf{x}^{(0)})$ (hence is an achievable Cantorval by the Guthrie–Nymann Classification Theorem), and satisfies
   $$\dim_{\mathrm{H}}(\mathrm{Fr}\,E(\mathbf{x}^{(0)})) = 0.$$

## Files and Formalization Artifacts

- [PROOF.md](PROOF.md) — Complete, self-contained proof aligned with the Lean 4 formalization.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf) — Publication-ready manuscript.
- [verify.py](verify.py) — Standalone Python 3 standard-library-only verifier (`python -O -W error verify.py`).
- `lean/Conjectures/GlabPrusWisniowskiAchievementSets.lean` — Unconditional Lean 4 formalization in namespace `GlabPrusWisniowskiAchievementSets` (standard axioms `[propext, Classical.choice, Quot.sound]` only):
  - `centerOfDistances`, `problem34Counterexample`
  - `compl_midpoint_mem_of_Icc_subset`, `compl_Icc_subset_of_le_two_r`
  - `compact_eq_biUnion_Icc_of_Icc_subset`, `centerOfDistances_finite_components`
  - `centerOfDistances_rigidity`, `problem34_disproof`, `problem34_positive_contrast`
  - `achievementSet`, `isCompact_achievementSet`, `blockSeries`, `blockSums`, `blockTailSet`
  - `m0`, `len0`, `blockInt0`, `scale0`, `x0`, `problem23_dim_zero`
  - `len1`, `blockInt1`, `scale1`, `x1`, `wingVal`, `moranSet`, `problem23_dim_one`
