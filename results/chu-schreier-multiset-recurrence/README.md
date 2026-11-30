# Recurrence for Schreier-type multisets (Chu–Geng–King–Miller–Tresch–Vasseur, Problem 2)

## Status

- **Problem:** Problem 2 of H. V. Chu, Y. Geng, J. King, S. J. Miller, G. Tresch, Z. L. Vasseur, *Linear recurrences from counting Schreier-type multisets*, *INTEGERS* **26** (2026), #A53, Section 5: "For $(s, p, q) \in \mathbb{N}^3$, find the recurrence for $(|A^{(s)}_{p,q,n}|)_{n=1}^\infty$."
- **Outcome:** **Resolved** for all $s, p, q \ge 1$. An explicit integer recurrence of order $q + ps$, given by a determinant, holds from $n = q + ps$ on.
- **Lean 4 formalization:** [`lean/Conjectures/ChuSchreierMultisetRecurrence.lean`](../../lean/Conjectures/ChuSchreierMultisetRecurrence.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

$A^{(s)}_{p,q,n}$ is the set of sub-multisets $F$ of $\{1^s, 2^s, \dots, (n-1)^s, n\}$ with $n \in F$ and $q\min F \ge p|F|$. Let $a_n = |A^{(s)}_{p,q,n}|$ (so $a_0 = 0$).

Let $C$ be the $q \times q$ companion matrix of $x^q - y^p$ over $\mathbb{Z}[y]$ ($Ce_j = e_{j+1}$ for $j + 1 < q$, $Ce_{q-1} = y^p e_0$), and
$$D_{s,p,q}(y) = \det\big(I - y(I + C + \dots + C^s)\big).$$

**Theorem.** For all $s, p, q \ge 1$: $\deg D = q + ps$, $D(0) = 1$, the leading coefficient of $D$ is $\pm 1$, and
$$\sum_{k=0}^{q+ps} [y^k]D_{s,p,q}(y)\, a_{n-k} = 0 \qquad \text{for all } n \ge q + ps.$$
In particular the recurrence holds for $n \ge q + ps + \lceil p/q\rceil$.

Special cases:

| Case | $D$ | Source of the recurrence |
|---|---|---|
| $q = 1$ | $1 - \sum_{i=0}^{s} y^{1+ip}$ | the paper's Theorem 1 |
| $s = 1$ | $(1-y)^q - y^{p+q}$ | Beanland et al., arXiv:2506.14312 (paper's ref. [2]) |
| $(2,1,3)$ | $1 - 3y + 3y^2 - 4y^3 + 2y^4 - y^5$ | conjectured in Section 5, now proved |
| $(2,1,5)$ | $1 - 5y + 10y^2 - 10y^3 + 4y^5 - y^6 - y^7$ | conjectured in Section 5, now proved |
| $(2,1,2)$ | $(1-y)(1 - y - 2y^2 - y^3)$ | Section 5; first difference only (see below) |
| $(2,1,4)$ | $(1-y)(1 - 3y + 3y^2 - 3y^3 - 2y^4 - y^5)$ | Section 5; first difference only |
| $(2,3,2)$ | $(1-y)(1 - y - 2y^4 - y^5 - y^6 - y^7)$ | Section 5; first difference only |

For the last three, the theorem gives the first difference of the printed recurrence. $D(1) = 0$ exactly when $\gcd(s, q) > 1$, and numerically $D/(1-y)$ then already annihilates $(a_n)$. This sharpening is checked, not proved.

## Proof idea

Count the slack family $G(n, j)$: sub-multisets with $n \in F$ and $p(|F| + j) \le qx$ for all $x \in F$, so $a_n = G(n, 0)$. Removing the copies of $n - 1$ gives $G(n+1, j) = \sum_{i \le s} G(n, j+i) + [n + 1 = \lceil p(1+j)/q\rceil]$. Shifting all elements down by $p$ gives $G(n, j+q) = G(n-p, j)$. The generating functions $g_j$, $j < q$, then satisfy $(I - yS(C))^{\mathsf T} g = (y^{\lceil p(1+j)/q\rceil})_j$. Cramer's rule gives $D\sum a_n y^n = Q$ with $Q \in \mathbb{Z}[y]$. After $y = t^q$ and conjugation by $\mathrm{diag}(t^{pr})$, $C$ becomes $t^p$ times a cyclic permutation matrix. Weighted degree bounds then give $\deg Q < q + ps$, $\deg D = q + ps$ and leading coefficient $\pm 1$. See [`PROOF.md`](PROOF.md).

## Lean definitions

- `ground s n = s • (Finset.Ico 1 n).val + {n}` is the multiset $\{1^s, \dots, (n-1)^s, n\}$. `minF F = sInf {x | x ∈ F}`.
- `A s p q n` is the `Finset` of sub-multisets `F` of `ground s n` (from `(ground s n).powerset.toFinset`) with `n ∈ F` and `p * card F ≤ q * minF F`. `a s p q n = (A s p q n).card`.
- `compC p q` is the companion matrix (`1` on the subdiagonal, `X ^ p` in the top-right corner). `Kmat s p q = 1 - X • ∑ i ∈ range (s+1), compC p q ^ i` and `D s p q = (Kmat s p q).det`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `compC_pow_self` | `compC p q ^ q = X ^ p • 1`. |
| `D_coeff_zero` | `(D s p q).coeff 0 = 1`. |
| `D_natDegree`, `D_degree` | `natDegree (D s p q) = q + p * s`, `degree (D s p q) = q + p * s`. |
| `D_leadingCoeff_abs_one` | `|(D s p q).leadingCoeff| = 1`. |
| `schreier_multiset_recurrence_of_le` | for `q + p * s ≤ n`: `∑ k ∈ range (q + p*s + 1), (D s p q).coeff k * a s p q (n - k) = 0`. |
| `schreier_multiset_recurrence` | the same for `q + p * s + (p + q - 1) / q ≤ n`, with `1 ≤ s`, `1 ≤ p`, `1 ≤ q`. |
| `D_q_eq_one`, `recurrence_q_eq_one` | `D s p 1 = 1 - ∑ i ∈ range (s+1), X ^ (1 + p*i)` and `a n = ∑ i, a (n - (1 + p*i))` for `n ≥ 1 + p*s`. |
| `D_s_eq_one` | `D 1 p q = (1 - X) ^ q - X ^ (p + q)`. |
| `D_2_1_3`, `D_2_1_5` | explicit `D` for $(2,1,3)$, $(2,1,5)$. |
| `recurrence_2_1_3`, `recurrence_2_1_5` | the conjectured recurrences of Section 5, for `n ≥ 5` and `n ≥ 7`. |
| `D_2_1_2`, `D_2_1_4`, `D_2_3_2` | `D = (1 - X) * C_conj` for the other three data sets. |

Supporting results: `a_eq_G`, `G_succ`, `G_shift`, `G_shift_mul` (combinatorics), `mulVec_gps`, `D_mul_gps`, `sum_antidiagonal_eq_coeff_Q` (generating function and Cramer's rule), `entry_identity`, `expand_D`, `natDegree_det_le_weighted`, `coeff_det_of_natDegree_le`, `natDegree_Q_lt` (degrees).

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about a second. It checks the slack-family recursions against brute-force multiset counts ($s \le 3$, $p, q \le 4$, $n \le 7$). It checks the degree, constant term, leading coefficient and the recurrence from $n = q + ps$ for $s \le 5$, $p \le 6$, $q \le 5$. It also checks the $q = 1$ and $s = 1$ closed forms, the five printed data sets of Section 5 against $D$, and the observed $D/(1-y)$ sharpening.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior work

- The paper proves the case $q = 1$ (Theorem 1). The case $s = 1$ (sets, general $p, q$) is due to Beanland et al. (arXiv:2506.14312), cited as [2] in the paper.
- The single case $(s,p,q) = (2,1,2)$, the paper's first conjectured recurrence, was proved by trureturing (issue #9284, PR #9326).
- Ledger, Zenodo, arXiv and GitHub code searches (2026-11-29) found no treatment of general $(s, p, q)$. `facebookresearch/atlas-lean` lists only the paper's Theorems 1–3 ($q = 1$).
