# Matrix Waring Problem with $\mathrm{GL}(2, \mathbb{F}_p)$ Coefficients: All Odd Primes

**Problem:** Question 1 of S. Datta, S. Ghosh, A. Maji, A. Manik, *Matrix Waring Problem in finite
fields with coefficients from GL(2, F_p)*, [arXiv:2611.16651v1](https://arxiv.org/abs/2611.16651)
(Nov 2026).

**Status:** **Resolved in uniform form for every odd prime.** Formalized in Lean 4 with standard
axioms only.

## Question (verbatim)

> **Question 1.** For a fixed positive integer k and fixed invertible 2 × 2 matrices A and B over
> F_p, can a given 2 × 2 matrix C with coefficients in F_p be expressed as AX^k+BY^k=C? where X and
> Y are invertible 2 × 2 matrices over F_p.

The paper's main theorem answers yes for all $B$ and $C$ (with $A = I$) when $\gcd(k, p-1) = 1$ and
$p$ is sufficiently large. Its proof uses non-abelian Gauss sums and gives no explicit bound on $p$.

## Result

**Theorem.** Let $p$ be an odd prime and $k \ge 1$. Every $C \in M_2(\mathbb{F}_p)$ can be written
as $A X^k + B Y^k$ with $X, Y \in \mathrm{GL}_2(\mathbb{F}_p)$, for all
$A, B \in \mathrm{GL}_2(\mathbb{F}_p)$, if and only if $\gcd(k, p-1) = 1$.

- Sufficiency holds for every odd $p$. This removes the "sufficiently large $p$" hypothesis. The
  proof is elementary: it uses no character sums.
- Necessity: if $\gcd(k, p-1) > 1$, take $A = I$, $B = \mathrm{diag}(g, 1)$ with $g$ not a $k$-th
  power in $\mathbb{F}_p^\times$, and $C = 0$. Determinants rule out a solution.

**Scope.** The question is stated for fixed $k, A, B, C$. Read pointwise, some triples fail for
trivial reasons once $\gcd(k, p-1) > 1$. For example, if $k$ is a multiple of the exponent of
$\mathrm{GL}_2(\mathbb{F}_p)$, then $X^k = Y^k = I$ and only $C = A + B$ is reachable. This result
settles the uniform form (all $A, B, C$), which is the form of the paper's theorem. It does not
classify the reachable $C$ for individual $(A, B)$ when $\gcd(k, p-1) > 1$.

Proof outline ([PROOF.md](PROOF.md)): let $T$ be the invertible matrices that are scalar or have two
distinct eigenvalues in $\mathbb{F}_p$. Every element of $T$ is a $k$-th power when
$\gcd(k, p-1) = 1$. Conjugation and scaling reduce $B$ to $I$ or a companion matrix. For $p \ge 11$,
an explicit $D$ with $BD = \begin{pmatrix} 0 & e \\ 1 & 0 \end{pmatrix}$ and a count of at most 9
excluded parameter values give $C = N_1 + B N_2$ with $N_1, N_2 \in T$. For $p = 3, 5, 7$, short
certificate lists (at most 11 matrices per class of $B$) are checked by the Lean kernel. For
$p = 3$ the set $T$ is replaced by the cubes $\{Z : Z^{16} = I\}$.

## Lean 4

[`DattaMatrixWaringGL2.lean`](../../lean/Conjectures/DattaMatrixWaringGL2.lean), namespace
`DattaMatrixWaringGL2`. Objects: `Matrix (Fin 2) (Fin 2) (ZMod p)` and `GL (Fin 2) (ZMod p)`.

| Theorem | Statement |
|---|---|
| `waring_gl2_iff` | `p` prime, `p ≠ 2`, `0 < k`: (∀ A B C, ∃ X Y, `A * X^k + B * Y^k = C`) ↔ `Nat.Coprime k (p - 1)` |
| `waring_gl2_necessity` | the solvability property for all `A, B, C` implies `Nat.Coprime k (p - 1)` |
| `waring_gl2_sufficient_ge_eleven` | sufficiency for `11 ≤ p` |
| `waring_gl2_sufficient_small` | sufficiency for `p = 3 ∨ p = 5 ∨ p = 7` |

In the statements the coercions carry an explicit target,
`(↑(X ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p))`; a bare `↑(X ^ k)` after a matrix factor does not
elaborate as a matrix product in the pinned Mathlib.

The finite checks for $p \le 7$ (`check3`, `check5`, `check7`, `norm3`, `norm5`, `norm7`) use
`decide +kernel`; no `native_decide`. All declarations depend only on
`[propext, Classical.choice, Quot.sound]`.

## Files

- [PROOF.md](PROOF.md): self-contained proof and Lean theorem map.
- [verify.py](verify.py): standalone checks (`python -O -W error verify.py`, about 6 s). It runs an
  exhaustive check for $p \le 7$ over all distinct $k$-th power sets, the necessity counterexample,
  the small-prime sets used in Lean, the companion form, and the $p \ge 11$ construction for
  $p \le 31$.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.
