# Orders of iterates of superattracting germs need not be linearly recurrent

## Status

- **Problem:** Open Problem (OP6) of M. Abate, *Open problems in local discrete holomorphic dynamics*, Anal. Math. Phys. 1 (2011), 261–287, [arXiv:1107.4876](https://arxiv.org/abs/1107.4876), Section 3.1 (p. 12; catalog ID `ARXM-30050`): "Let $f\in\mathrm{End}(\mathbb{C}^n,O)$ be non-invertible and dominant. Is it true that the sequence $\{c(f^k)\}_{k\in\mathbb{N}}$ satisfies, at least for $k$ large enough, a linear recursion formula with integer coefficients?"
- **Outcome:** **Negative in every dimension $n \ge 3$** ($n = 2$ is affirmative by Gignac–Ruggiero, Indiana Univ. Math. J. 63 (2014)). Explicit monomial and finite polynomial counterexamples; the order sequence is not eventually linearly recurrent over $\mathbb{C}$ along any arithmetic progression. The same construction gives a dominant polynomial monomial map with simple real dominant eigenvalue $3 > \sqrt2 = |\rho_2| = |\rho_3|$ whose projective degrees are not linearly recurrent, contradicting the remark after Theorem D of Favre–Wulcan, Indiana Univ. Math. J. 61 (2012), that $|\rho_1| > |\rho_2|$ suffices.
- **Lean 4 formalization:** [`lean/Conjectures/AbateNonRecurrentAttractionRate.lean`](../../lean/Conjectures/AbateNonRecurrentAttractionRate.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

The order $c(f)$ is the least total degree of a nonzero monomial of a component of $f$; $\deg(f)$ is the largest one. A sequence $(a_k)$ is eventually linearly recurrent over $\mathbb{C}$ if $a_{k+d} + \alpha_{d-1}a_{k+d-1} + \dots + \alpha_0 a_k = 0$ for some $d \ge 1$, $\alpha_i \in \mathbb{C}$ and all large $k$.

For $n \ge 3$:

**Theorem 1.** $f_0(z) = (z_2z_3,\ z_1^2z_2,\ z_2^4z_3,\ z_4^4, \dots, z_n^4)$ is superattracting and dominant, $c(f_0^k) = \min(r_1(k), r_2(k)) \ge 2$ for $k \ge 1$ where $r(k) = A^k\mathbf{1}$, $A = \begin{pmatrix}0&1&1\\2&1&0\\0&4&1\end{pmatrix}$, and for all $q \ge 1$, $r_0 \ge 0$ the sequence $m \mapsto c(f_0^{qm+r_0})$ is not eventually linearly recurrent.

**Theorem 2.** $f(z) = (z_2z_3 + z_1^6,\ z_1^2z_2 + z_2^6,\ z_2^4z_3 + z_3^6,\ z_4^4, \dots, z_n^4)$ is superattracting, dominant, has no zero other than $O$ in the open unit polydisc, satisfies $c(f^k) = c(f_0^k)$ for all $k$, and has the same non-recurrence property.

**Theorem 3.** $g(z) = (z_1z_2^2,\ z_2^2z_3^2,\ z_1z_3,\ z_4, \dots, z_n)$ is dominant, its exponent block $B$ has $\chi_B(t) = (t-3)(t^2-t+2)$ (non-real roots of modulus $\sqrt2$), $\deg(g^k) = \max(s_1(k), s_2(k))$ with $s(k) = B^k\mathbf{1}$, and $m \mapsto \deg(g^{qm+r_0})$ is not eventually linearly recurrent.

## Proof outline

1. **Exact orders.** With natural coefficients there is no cancellation, so orders and degrees of iterates follow the row-sum recursions of $A$ and $B$. Linear invariant cones (e.g. $r_2 + r_3 \le 6r_1$, $2r_1 \le 5r_2$, $4r_2 \le 5r_3$, $r_1 \le r_3$) show which components realize the minimum or maximum and that the perturbation $z_i^6$ in $f$ never lowers an order.
2. **Closed form.** $d(k) = r_1(k) - r_2(k)$ satisfies $d_{k+2} = -d_{k+1} - 2d_k$, $d_0 = 0$, $d_1 = -1$, so $|d(k)| = K(\sqrt2)^k|\sin(k\theta)|$ with $\cos\theta = -\sqrt2/4$; $d(k)$ is odd for $k \ge 1$, hence $\sin(k\theta) \ne 0$ and $\theta/\pi \notin \mathbb{Q}$. Likewise for $B$ with $\cos\theta = \sqrt2/4$.
3. **Reduction.** $c(f_0^k) = \tfrac12(r_1 + r_2) - \tfrac12|d(k)|$. Cayley–Hamilton for $A^q$ annihilates $r_1 + r_2$ along $k = qm + r_0$; combined with a putative recurrence for $c$ this gives a relation $\sum_s w_s|\sin((m+\ell_s)\alpha+\varphi)| = 0$ for all large $m$ whose largest shift has nonzero weight.
4. **Contradiction.** Dirichlet approximation makes $\{m\alpha + \varphi \bmod \pi : m \ge M\}$ dense, so the relation holds for all real arguments. At the zero of the top-shift term all other terms are differentiable, forcing $|\sin|$ to be differentiable at $0$, which it is not.

## Lean definitions and theorems

- `polyComp`, `polyIter`: composition and iteration of polynomial maps `σ → MvPolynomial σ R`.
- `order`, `projDegree`: infimum/supremum of monomial total degrees over all components.
- `jacobian`, `IsDominant`, `IsSuperattracting`, `IsFiniteGerm`, `EventuallyLinearRecurrent`.
- `f0`, `fFin`, `g`: the three maps in dimension `e + 3`, polymorphic in the coefficient semiring.

| Theorem | Statement |
|---|---|
| `abate_OP6_monomial` | Theorem 1 for every `n ≥ 3` (monomial components, superattracting, dominant, non-recurrent along all progressions). |
| `abate_OP6_disproved` | Theorem 2 for every `n ≥ 3` (adds `IsFiniteGerm`). |
| `favre_wulcan_refuted` | Theorem 3 for every `n ≥ 3`: monomial witness with exponent matrix `B ⊕ I_{n-3}`, spectral data of `B`, dominance, and non-recurrent projective degrees. |
| `f0_order_iter`, `fFin_order_iter`, `g_projDegree_iter` | Exact order/degree formulas for all iterates. |
| `spectrum_A`, `spectrum_B` | Characteristic polynomials; subdominant roots non-real of modulus `√2 < 3`. |
| `irrational_θA`, `irrational_θB` | `θ/π` is irrational for both rotation angles. |
| `no_abs_sin_relation` | Density + non-differentiability criterion. |
| `not_elr_of_decomp` | Recurrent part plus nonzero multiple of `Kλᵐ|sin(mα+φ)|` is not eventually recurrent. |
| `abs_sin_not_linearRecurrent` | `Rρ^k|sin(kθ+ψ)|` (for `R > 0`, `ρ > 0`) along `k = qm + r₀` is not eventually recurrent when `θ/π ∉ ℚ`. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the characteristic polynomials, invariant cones and the left-eigenvector identity for $k \le 200$, the recurrences, parity and closed forms of $d_A, d_B$, orders/degrees of explicit iterates for $k \le 3$, the Jacobian block determinants, the two remaining zero-set residuals ($z_1^2 = -z_2^5$, $z_3 = z_2^{14}$) across all 66 roots of $z_2^{66} = -1$ on $|z_2| = 1$ (yielding 132 boundary zeros in total, two choices of $z_1$ per root) for $f$, full Hankel ranks of the order/degree sequences (including progressions), and a Cesàro estimate of the Fourier coefficient of $|\sin|$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
