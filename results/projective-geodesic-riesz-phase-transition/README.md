# Exact Geodesic Riesz Energy Phase Transition on All Compact Projective Spaces

This package proves the exact phase transition threshold for the geodesic Riesz energy on every compact projective space $\mathbb{F}\mathrm{P}^d$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$ with $d \ge 2$, and the Cayley plane $\mathbb{O}\mathrm{P}^2$), settling the open critical-exponent problem of Bilyk–Grabner (`arXiv:2410.22104`, §6 & Table 1), the related remarks of Bilyk–Matzke–Nathe (`arXiv:2409.16508`, Remark 1.2), and Peter Grabner's Question 5.1 (`arXiv:2504.04845v1`, §5) for canonical geodesic distances.

## Main Result

Let $\Omega = \mathbb{F}\mathrm{P}^d$ with base dimension $m = \dim_{\mathbb{R}}\mathbb{F} \in \{1, 2, 4, 8\}$, projective dimension $d \ge 2$ ($d = 2$ for $\mathbb{O}$), and real dimension $D = md$. Equip $\Omega$ with its canonical Riemannian geodesic distance $\theta \in [0, \pi/2]$ and invariant probability measure $\sigma$. Set
$$\alpha = \frac{D}{2} - 1, \qquad \beta = \frac{m}{2} - 1, \qquad s_c(\mathbb{F}\mathrm{P}^d) = \alpha - \beta - 1 = \frac{D - m}{2} - 1 = \frac{m(d - 1)}{2} - 1.$$
For $s \in (-1, D)$, define the geodesic Riesz kernel
$$K_s(\theta) = \begin{cases} \mathrm{sgn}(s)\,\theta^{-s} & (s \neq 0), \\ -\log\theta & (s = 0), \end{cases}$$
and its unnormalized degree-$n$ Jacobi–Fourier coefficient ($t = \cos(2\theta)$)
$$c_n(\alpha, \beta, K_s) = \int_{-1}^{1} K_s\!\left(\frac{\arccos t}{2}\right) P_n^{(\alpha,\beta)}(t)\,(1 - t)^{\alpha}(1 + t)^{\beta}\,dt.$$

**Theorem (Main Theorem).** Let $(\alpha, \beta)$ be the Jacobi parameters of any compact projective space $\mathbb{F}\mathrm{P}^d$, or more generally any real pair satisfying either $(\alpha, \beta) \in \{(0, -1/2), (1/2, -1/2), (1, 0)\}$ or $\beta \ge -1/2$ and $s_c := \alpha - \beta - 1 \ge 1/2$. Set $D := 2\alpha + 2$. Then:
1. *(Unconditional odd-degree positivity)* $c_n(\alpha, \beta, K_s) > 0$ for all $s \in (-1, D)$ and all odd $n \ge 1$.
2. *(Sufficiency and strict positivity)* $c_n(\alpha, \beta, K_s) > 0$ for all $s \in [s_c, D)$ and all $n \ge 1$.
3. *(Necessity)* For every $s \in (-1, s_c)$, there exists $N_0 \in \mathbb{N}$ such that $c_n(\alpha, \beta, K_s) < 0$ for every even $n \ge N_0$.

### Resolution of Bilyk–Grabner Table 1 and Exact Critical Exponents

| Space $\mathbb{F}\mathrm{P}^d$ | Real dim $D$ | Jacobi $(\alpha, \beta)$ | Exact $s_c$ | $-\log\theta$ ($s = 0$, Table 1) |
| :--- | :--- | :--- | :--- | :--- |
| $\mathbb{R}\mathrm{P}^2$ | $2$ | $(0, -1/2)$ | $-1/2$ | Strictly positive ($c_n > 0$ all $n \ge 1$) |
| $\mathbb{R}\mathrm{P}^3$ | $3$ | $(1/2, -1/2)$ | $0$ | **Strictly positive** ($c_n > 0$ all $n \ge 1$, settles open entry) |
| $\mathbb{R}\mathrm{P}^d$ ($d \ge 4$) | $d$ | $(d/2 - 1, -1/2)$ | $(d - 3)/2 \ge 1/2$ | Fails ($c_n < 0$ for large even $n$) |
| $\mathbb{C}\mathrm{P}^2$ | $4$ | $(1, 0)$ | $0$ | **Strictly positive** ($c_n > 0$ all $n \ge 1$, settles open entry) |
| $\mathbb{C}\mathrm{P}^d$ ($d \ge 3$) | $2d$ | $(d - 1, 0)$ | $d - 2 \ge 1$ | Fails ($c_n < 0$ for large even $n$) |
| $\mathbb{H}\mathrm{P}^d$ ($d \ge 2$) | $4d$ | $(2d - 1, 1)$ | $2d - 3 \ge 1$ | Fails ($c_n < 0$ for large even $n$) |
| $\mathbb{O}\mathrm{P}^2$ | $16$ | $(7, 3)$ | $3$ | Fails ($c_n < 0$ for large even $n$) |

### Scope Note (Potential-Theory Bridge)

The Lean 4 formalization proves the complete, unconditional analytic theorem on the exact Bochner integrals $c_n(\alpha, \beta, K_s)$ with zero axioms beyond `[propext, Classical.choice, Quot.sound]`. Passing from $c_n(\alpha, \beta, K_s) > 0$ (all $n \ge 1$) to unique $I_s$-minimization by the uniform probability measure $\sigma$ on $\mathbb{F}\mathrm{P}^d$ — and from the existence of negative $c_n$ on $(-1, s_c)$ (plus the negative-exponent interval theorem for $s \in (-2, -1]$) to failure of conditional positive definiteness on $(-2, s_c)$ — uses the standard potential-theory characterization on compact two-point homogeneous spaces proved in Bilyk–Grabner (`arXiv:2410.22104`, §3, Theorems 3.1, 3.3, 4.1, and 5.1). Under that bridge, $S(\mathbb{F}\mathrm{P}^d) = [s_c(\mathbb{F}\mathrm{P}^d), D)$ with unique minimization throughout $[s_c, D)$.

## Files and Formalization Artifacts

- [PROOF.md](PROOF.md) — Complete, self-contained purely analytic proof aligned lemma-by-lemma with Lean 4.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf) — Publication-ready manuscript.
- [verify.py](verify.py) — Standalone Python 3 standard-library-only verification script (`python -O -W error verify.py`).
- `lean/Conjectures/ProjectiveGeodesicRieszPhaseTransition.lean` — Complete Lean 4 formalization in namespace `ProjectiveGeodesicRieszPhaseTransition`:
  - `jacobiPoly`, `rieszKernel`, `jacobiCoeff`, `ProjSpace`
  - `jacobiPoly_orthogonal`
  - `odd_coeff_pos`
  - `suff_coeff_pos`
  - `nec_coeff_neg`
  - `projective_riesz_phase_transition`
  - `table1_RP3_pos`, `table1_CP2_pos`, `table1_higher_neg`
