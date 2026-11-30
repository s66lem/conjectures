# The $(\ell, r)$-Lah Polynomials Are Real-Rooted: Tankosič's Conjecture 10

**Problem:** Conjecture 10 of A. Žigon Tankosič, *The $(\ell, r)$-Lah Numbers*, Journal of Integer
Sequences **26** (2023), Article 23.2.6
([JIS](https://cs.uwaterloo.ca/journals/JIS/VOL26/Tankosic/tank2.html)).

**Status:** **Proved.** For all $\ell \ge 1$ and $n \ge r \ge 0$, every root of
$P_n^{\ell,r}$ is real and $\le 0$. Formalized in Lean 4 with standard axioms only.

## Problem

The $(\ell, r)$-Lah number $\langle n, k\rangle_r^{(\ell)}$ counts ordered $\ell$-tuples of
partitions of $[n]$ into $k$ nonempty lists, with $1, \dots, r$ in distinct lists and all $\ell$
partitions having the same set of block leaders. Theorem 4 of the paper gives
$\langle n,k\rangle = (n+k-1)^{\ell}\langle n-1,k\rangle + \langle n-1,k-1\rangle$ for $n > r$,
with $\langle r,r\rangle = 1$ and $\langle n,k\rangle = 0$ unless $r \le k \le n$.

> **Conjecture 10.** All the roots of the polynomials
> $P_n^{\ell,r}(x) = \sum_{k=0}^n \langle n,k\rangle_r^{(\ell)} x^k$ are real and non-positive.

> **Conjecture 9.** For $n \ge k \ge r \ge 1$, the sequence
> $(\langle n,k\rangle_r^{(\ell)})_{k=0}^n$ is strictly log-concave.

Conjecture 9 was already proved by U. Shankar, *Log-concavity of rows of triangular arrays
satisfying a certain super-recurrence*, arXiv:2508.12467 (Electron. J. Combin. **33**(3) (2026),
P3.43, Corollary 3.7). That paper does not address the roots of $P_n^{\ell,r}$. Only Conjecture 10 is
claimed here as new; Conjecture 9 also follows from it by Newton's inequalities.

## Result

**Theorem.** For $\ell \ge 1$ and $n \ge r \ge 0$, $P_n^{\ell,r}$ is nonzero, splits over
$\mathbb{R}$, and all its roots are $\le 0$.

Proof outline ([PROOF.md](PROOF.md)), with $\theta = x\,d/dx$ and $D = d/dx$:

1. $R_n = x^n P_n$ satisfies $R_{n+1} = x(x + \theta^{\ell})R_n$ and $R_r = x^{2r}$.
2. Conjugating by $E : x^m \mapsto x^m/(m!)^{\ell-1}$ gives $R_n = E H_n$, where
   $H_{n+1} = (\theta^{\ell-1}x)^2(1+D)H_n$.
3. $p \mapsto \beta p + p'$ preserves real-rootedness for every real $\beta$ (Rolle's theorem for
   $e^{\beta x}p(x)$ and multiplicity counting). So $x\cdot$, $\theta$ and $1 + D$ preserve it, and
   so does $E_1 : x^m \mapsto x^m/m!$, because $N!\,E_1 p = \tilde p(D)\,x^N$ for the reversal
   $\tilde p$ of $p$, $N = \deg p$. Hence $H_n$ and then $R_n = E_1^{\ell-1}H_n$ are real-rooted.
4. The coefficients are nonnegative, so there are no positive roots.

## Lean 4

[`TankosicLrLahRealRoots.lean`](../../lean/Conjectures/TankosicLrLahRealRoots.lean),
namespace `TankosicLrLahRealRoots`.

`lrLah l r n k` is defined by the recurrence of Theorem 4, and
`lahPoly l r n = ∑ k ∈ range (n+1), C (lrLah l r n k) * X ^ k` in `ℝ[X]`. Real-rootedness is
Mathlib's `Polynomial.Splits` over `ℝ`, which is equivalent to `roots.card = natDegree`
(`splits_iff_card_roots`).

| Theorem | Statement |
|---|---|
| `lrLah_example3` | `lrLah 2 2 4 3 = 52` (Example 3 of the paper) |
| `lrLah_classical` | `lrLah 1 1 6 3 = 1200` (classical Lah number) |
| `xpow_mul_lahPoly_succ` | `X^(n+1) P_{n+1} = X (X (X^n P_n) + θ^[l] (X^n P_n))` for `r ≤ n` |
| `Eop_conjStep` | `E (θ^e X)^2 (1+D) h = X (X (E h) + θ^[e+1] (E h))` |
| `Eop_hSeq` | `E H_j = X^(r+j) P_{r+j}` |
| `splits_shift` | `p.Splits → (C β * p + derivative p).Splits` for every real `β` |
| `opD_splits` | `s.Splits → q.Splits → (s(D) q).Splits` |
| `opD_reverse_X_pow` | `(reverse p)(D) X^N = C N! * E₁ p` with `N = natDegree p` |
| `E1_splits` | `p.Splits → (E₁ p).Splits` |
| `roots_nonpos_of_coeff_nonneg` | nonzero, coefficients `≥ 0` ⇒ every root `≤ 0` |
| `complex_roots_of_splits` | splits, roots `≤ 0` ⇒ every complex root `z` has `z.im = 0 ∧ z.re ≤ 0` |
| `tankosic_conjecture_10` | `1 ≤ l → r ≤ n →` `P ≠ 0 ∧ P.Splits ∧ P.roots.card = P.natDegree ∧ (∀ a ∈ P.roots, a ≤ 0) ∧ ∀ z : ℂ, aeval z P = 0 → z.im = 0 ∧ z.re ≤ 0` |

The analytic input is Mathlib's Rolle theorem `exists_deriv_eq_zero`. Conjecture 9 is not
formalized.

## Verification

`python -O -W error verify.py` (stdlib only, exact arithmetic, about 2 s) checks Example 3, the
operator recurrence and the conjugation identity for $\ell \le 5$, $r \le 4$, $n \le 16$, exact
real non-positive rootedness of $P_n$ and $H_n$ by Sturm sequences for $\ell \le 4$, $n \le 14$,
strict log-concavity, and the lemmas of step 3 on random inputs.
