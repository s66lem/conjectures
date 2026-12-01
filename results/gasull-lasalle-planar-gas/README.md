# Disproof of LaSalle's planar Condition $\mathrm{C}_2$ and sharpness of period $3$

## Status

- **Problem:** Problem 20 of A. Gasull, *Some open problems in low dimensional dynamical systems*, [arXiv:2012.02524v1](https://arxiv.org/abs/2012.02524v1) (2020; *SeMA J.* **78** (2021), 233–269), originally posed by J. P. LaSalle (1976) (catalog ID `ARXM-30086`): "Let $F:\mathbb{R}^2 \to \mathbb{R}^2$ be a smooth map having a fixed point and such that $\rho(|\mathrm{D}F(x)|) < 1$ for all $x \in \mathbb{R}^2$. Is it true that the fixed point is globally asymptotically stable?"
- **Outcome:** **Disproved unconditionally for both $C^\infty$ and globally real-analytic ($C^\omega$) maps, with exact minimal-period sharpness at period $3$.**
- **Lean 4 formalization:** [`lean/Conjectures/GasullLaSallePlanarGAS.lean`](../../lean/Conjectures/GasullLaSallePlanarGAS.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For a square real matrix $A = (a_{ij})$, let $|A| = (|a_{ij}|)$ denote its entrywise modulus and $\rho(M) := \max \{|\lambda| : \lambda \in \mathbb{C},\ \det(\lambda I - M) = 0\}$ its spectral radius.

**Theorem 1 (Explicit $C^\infty$ disproof of Condition $\mathrm{C}_2$).** Define $\varphi(t) = e^{-1/t}$ for $t > 0$ ($\varphi(t) = 0$ for $t \le 0$), $\eta(t) = \varphi(t)/(\varphi(t) + \varphi(1 - t))$, and $\psi(s) = \int_0^s \eta(t)\,dt$. Then the $C^\infty$ map
$$F(x, y) = \left(\frac{2}{3}\psi(14 - x)\sin\!\left(\frac{\pi y}{18}\right),\ \frac{1}{3}y + 52\,\psi(x - 14)\right)$$
satisfies $F(0, 0) = (0, 0)$, $\sup_{(x,y)\in\mathbb{R}^2} \rho(|\mathrm{D}F(x, y)|) = \frac{2}{3} < 1$ (attained at $(0, 9)$), and has an exact locally hyperbolically attracting integer $3$-periodic orbit $(0, 27) \mapsto (-9, 9) \mapsto (15, 3) \mapsto (0, 27)$ with $\rho(\mathrm{D}(F^3)(0, 27)) = \frac{1}{27} < 1$. Hence $(0, 0)$ is not globally asymptotically stable.

**Theorem 2 (Globally real-analytic $C^\omega$ disproof).** With $\kappa = 100$ and $\psi_\kappa(s) = \frac{1}{\kappa}\ln(1 + e^{\kappa s})$, the single-formula globally real-analytic map
$$F_\kappa(x, y) = \left(\frac{2}{3}\psi_\kappa(9 - x)\sin\!\left(\frac{\pi y}{18}\right),\ \frac{1}{3}y + 26\bigl(\psi_\kappa(x - 9) - \psi_\kappa(-9)\bigr)\right)$$
satisfies $F_\kappa(0, 0) = (0, 0)$, $\rho(|\mathrm{D}F_\kappa(x, y)|) < \frac{3}{4} < 1$ everywhere on $\mathbb{R}^2$, and possesses a locally attracting $3$-periodic orbit disjoint from $(0, 0)$.

**Theorem 3 (Minimal-period sharpness).** Every differentiable map $F : \mathbb{R}^2 \to \mathbb{R}^2$ with $\rho(|\mathrm{D}F(x, y)|) < 1$ everywhere satisfies the coordinatewise contraction property: for all $p \neq q$, there exists $i \in \{1, 2\}$ with $|F_i(p) - F_i(q)| < |p_i - q_i|$. Consequently, $F$ has at most one fixed point, no $2$-periodic orbit, and no $90^\circ$-symmetric $4$-periodic orbit $(r, 0) \mapsto (0, s) \mapsto (-r, 0) \mapsto (0, -s)$. Thus period $3$ is the exact minimal possible period under Condition $\mathrm{C}_2$ in $\mathbb{R}^2$.

## Proof outline

1. **Spectral radius and domination (Lemma 1):** For a nonnegative $2 \times 2$ matrix $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, $\rho(M) = \frac{1}{2}(a + d + \sqrt{(a - d)^2 + 4bc})$, so $\rho(M) = \max(a, d)$ when $bc = 0$ and $\rho(M) < \theta \iff a < \theta,\ d < \theta,\ bc < (\theta - a)(\theta - d)$. For every real $2 \times 2$ matrix $A$, $\rho(A) \le \rho(|A|)$, and $\rho(|A|) < 1$ implies the Jury trace-determinant inequalities $|\mathrm{tr}(A)| < 1 + \det(A)$ and $\det(A) < 1$.
2. **Half-plane triangularization (Theorem 1):** On $x \ge 14$, $\psi(14 - x) = \eta(14 - x) = 0$, making $|\mathrm{D}F|$ lower triangular with diagonal $(0, 1/3)$. On $x < 14$, $\eta(x - 14) = 0$, making $|\mathrm{D}F|$ upper triangular with diagonal at most $(2/3, 1/3)$. The ramp identity $\psi(s) = s - \frac{1}{2}$ for $s \ge 1$ places an exact integer $3$-cycle across both half-planes.
3. **Real-analytic softplus smoothing (Theorem 2):** Setting $z = 1 + e^{-\kappa(x - 9)}$ gives $\psi_\kappa(9 - x)\psi_\kappa'(x - 9) = \frac{1}{\kappa}\frac{\ln z}{z} \le \frac{1}{e\kappa}$, keeping the off-diagonal product below $(3/4 - 2/3)(3/4 - 1/3) = 5/144$ everywhere. Exact rational box propagation $F_\kappa(B_1) \subset B_2$, $F_\kappa(B_2) \subset B_3$, and $F_\kappa(B_3) \subset B_1$ and a weighted $\ell_\infty$ contraction bound $\le 49/200 < 1/4$ for $F_\kappa^3$ on $B_1$ yield a locally attracting $3$-periodic orbit via Banach's Contraction Mapping Theorem.
4. **Planar P-matrix sign preservation (Theorem 3):** For any $p \neq q$, choosing signs $s_1, s_2 \in \{\pm 1\}$ makes $G(x, y) = (x - s_1 F_1(x, y), y - s_2 F_2(x, y))$ have a P-matrix Jacobian everywhere. Minimizing $x + y$ on $E \setminus \{p\}$ (after showing $p$ is isolated in $E$) forces $(q_i - p_i)(G_i(q) - G_i(p)) > 0$ for some $i \in \{1, 2\}$, yielding $|F_i(p) - F_i(q)| < |p_i - q_i|$.

## Lean definitions and theorems

- `absMat`, `specRadNonneg`, `IsComplexEigenvalue`, `jacobianMatrix`, `IsGAS`: core matrix, eigenvalue, Jacobian, and global asymptotic stability definitions on `ℝ × ℝ`.
- `eta`, `psi`, `F_smooth`, `DF_smooth_mat`: explicit $C^\infty$ symmetric ramp and counterexample.
- `psiK`, `psiK'`, `F_analytic`, `DF_analytic_mat`: single-formula globally real-analytic softplus counterexample.
- `IsPMatrix`: $2 \times 2$ P-matrix predicate.

| Theorem | Statement |
|---|---|
| `isComplexEigenvalue_norm_le_specRadNonneg`, `exists_complexEigenvalue_norm_eq_specRadNonneg` | Lemma 1(1): exact spectral radius of a nonnegative $2 \times 2$ matrix. |
| `specRadNonneg_triangular`, `specRadNonneg_lt_iff` | Lemma 1(2)–(3): triangular formula and exact $\rho(M) < \theta$ characterization. |
| `isComplexEigenvalue_norm_le_specRadNonneg_absMat`, `jury_of_specRadNonneg_absMat_lt_one` | Gantmacher domination $\rho(A) \le \rho(|A|)$ and Jury trace-determinant inequalities. |
| `contDiff_F_smooth`, `F_smooth_zero`, `F_smooth_specRad_abs_le`, `F_smooth_specRad_abs_attained`, `F_smooth_eigenvalues_and_jury` | Theorem 1(1)–(3): smoothness, fixed point, global $\rho(|\mathrm{D}F|) \le 2/3$, attainment at $(0, 9)$, complex eigenvalue and Jury bounds. |
| `F_smooth_orbit`, `not_isGAS_F_smooth`, `F_smooth_cycle_jacobian_and_attractivity`, `gasull_problem20_smooth_disproof` | Theorem 1(4)–(5): exact integer $3$-cycle, disproof of GAS, and exact return Jacobian with eigenvalue bound $\rho(\mathrm{D}(F^3)(0, 27)) = 1/27 < 1$ (open-neighborhood local attraction follows as a mathematical corollary). |
| `analyticOnNhd_F_analytic`, `F_analytic_zero`, `F_analytic_specRad_abs_lt`, `F_analytic_exists_attracting_three_cycle`, `gasull_problem20_analytic_disproof` | Theorem 2: globally real-analytic counterexample with $\rho(|\mathrm{D}F_\kappa|) < 3/4$, disproof of GAS, and $3$-cycle with convergence of all orbits starting in the closed trapping box $B_1$ (open-neighborhood attraction follows as a mathematical corollary). |
| `pMatrix_sign_preservation`, `lasalle_C2_coord_contraction`, `lasalle_C2_at_most_one_fixed_point`, `lasalle_C2_no_period_two`, `lasalle_C2_no_symmetric_period_four` | Theorem 3: planar P-matrix sign preservation, coordinatewise contraction, fixed-point uniqueness, and impossibility of $2$-cycles and $90^\circ$-symmetric $4$-cycles. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` verifies exact rational arithmetic for Theorem 1, smooth transition and grid/sample $\rho(|\mathrm{D}F|)$ and Jury checks, exact rational inequalities and 70-digit Decimal $3$-cycle localization (plus grid/sample $\rho$) for Theorem 2, and sample P-matrix dichotomy checks for Theorem 3.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

Checks across the problem ledger, local results, competitor repositories, GitHub, arXiv, and the dynamical systems literature confirmed that while Condition $\mathrm{C}_1$ was disproved for rational planar maps (Szlenk; Cima–Gasull–Mañosas 1999) and Condition $\mathrm{C}_2$ was established for planar polynomial maps (Cima–Gasull–Mañosas 2001), Gasull's Problem 20 ($\mathrm{C}_2$ for general smooth planar maps, *SeMA J.* 2021) remained open.
