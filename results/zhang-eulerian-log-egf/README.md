# Linear coefficient of the logarithmic Eulerian EGF (Zhang, CDM 21(1), Conjecture 3.1)

## Status

- **Problem:** Conjecture 3.1 of R. Zhang, *The logarithm of the exponential generating function of Eulerian polynomials*, *Contributions to Discrete Mathematics* **21**(1) (2026), 49–59: "For any $n \ge 0$ we have $E_n^{A,1} = u_1(n+1)$."
- **Outcome:** **Proved** for all $n \ge 0$. Both sides equal $B_{n+2} - 2B_{n+1} - nB_n$.
- **Lean 4 formalization:** [`lean/Conjectures/ZhangEulerianLogEGF.lean`](../../lean/Conjectures/ZhangEulerianLogEGF.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

$A_n(y) = \sum_{\sigma \in S_n} y^{\mathrm{des}(\sigma)}$ is the Eulerian polynomial, and $E_n^A(y) = \sum_k E_n^{A,k} y^k$ is defined by
$$\sum_{n \ge 0} E_n^A(y)\frac{x^n}{n!} = \exp\Big(\sum_{n \ge 1} A_n(y)\frac{x^n}{n!}\Big).$$
$u_1(n)$ is the number of permutations of length $n$ with exactly one occurrence of the dashed pattern $12\text{-}3$ (a factor $\sigma_i\sigma_{i+1}$ and a later letter $\sigma_j$ with $\sigma_i < \sigma_{i+1} < \sigma_j$), and $B_n$ is the $n$th Bell number.

**Theorem.** For all $n \ge 0$, $E_n^{A,1} = u_1(n+1) = B_{n+2} - 2B_{n+1} - nB_n$. The first values are $0, 0, 1, 7, 39, 211, 1168$.

As a corollary, $u_1(n) = B_{n+1} - 2B_n - (n-1)B_{n-1}$ for $n \ge 1$.

The proof uses the exponential generating functions $\Phi = \exp(e^x - 1)$ and $W = \Phi\,(e^{2x} - e^x - xe^x)$. Using $A_{n,0} = 1$ and $A_{n,1} = 2^n - n - 1$, the generating function of $E_n^{A,1}$ satisfies $Y' = e^x Y + \Phi h'$. The Claesson–Mansour recurrence for $u_1$ (Theorem 4 of arXiv:math/0110036) turns into $U' = (1 + e^x)U + (e^x - 1)e^x\Phi$. $W$ satisfies both equations, and all three series vanish at $0$. Uniqueness for first-order linear equations gives $Y = W = U$. Finally $W = \Phi'' - 2\Phi' - x\Phi'$.

## Lean definitions

- `des w` counts descents of a word `w : List ℕ`. `words n` is the `Finset` of permutations of `List.range n`, i.e. the one-line words of $S_n$.
- `eulerianPoly n = ∑ w ∈ words n, X ^ des w : ℚ[X]`.
- `logSeries = egf (fun n => if n = 0 then 0 else eulerianPoly n)`, `EAseries = (PowerSeries.exp ℚ[X]).subst logSeries`, `EA n = n! • coeff n EAseries`, `EA1 n = (EA n).coeff 1`. Here `egf f = ∑ f n • Xⁿ / n!`.
- Bell numbers are Mathlib's `Nat.bell`.
- `u1` is defined by the Claesson–Mansour recurrence $u_1(0) = u_1(1) = 0$, $u_1(n+2) = 2u_1(n+1) + \sum_{k<n}\binom{n}{k}(u_1(k+1) + B_{k+1})$. `u1Count n` counts the words in `words n` with exactly one occurrence of $12\text{-}3$. Their agreement for all $n$ is Claesson–Mansour's Theorem 4, which is cited rather than formalized. `u1Count_eq_u1_small` checks it for $n \le 5$.

## Lean theorems

| Theorem | Statement |
|---|---|
| `card_des_zero`, `card_des_one` | $\#\{\sigma \in S_n : \mathrm{des}\,\sigma = 0\} = 1$ and $\#\{\sigma : \mathrm{des}\,\sigma = 1\} + n + 1 = 2^n$. |
| `ode_unique` | $Y' = PY + Q$, $Z' = PZ + Q$, $Y(0) = Z(0)$ imply $Y = Z$ over $\mathbb{Q}[[x]]$. |
| `EA1_eq_bell` | `EA1 n = bell (n+2) - 2 * bell (n+1) - n * bell n`. |
| `u1_succ_eq_bell` | `u1 (n+1) = bell (n+2) - 2 * bell (n+1) - n * bell n`. |
| `zhang_conjecture_3_1` | `EA1 n = u1 (n + 1)`. |

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in a few seconds. It checks the closed forms and the conjecture for $n \le 60$ in exact arithmetic, $A_{n,0}$ and $A_{n,1}$ by brute force for $n \le 8$, and the Claesson–Mansour recurrence against brute-force counts of $12\text{-}3$ for $n \le 9$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

Ledger, README, Zenodo, arXiv-keyword and competitor-repository searches found no resolution. Claesson and Mansour give only a recurrence and an ordinary generating function for $u_1$, not this identity. The open-problem listing at symmetricfunctions.com does not include Zhang's conjectures.
