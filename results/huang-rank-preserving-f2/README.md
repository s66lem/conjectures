# Rank-Raising Rank-$k$ Preservers over $\mathbb{F}_2$: All Shapes Except Square $(k+1) \times (k+1)$, $k \ge 4$

**Problem:** §7.4, Open Question 1 of Huajun Huang, *Linear rank-k nonincreasing and preserving maps*,
[arXiv:2611.31807v1](https://arxiv.org/abs/2611.31807) (24 Nov 2026).

**Status:** **Resolved for every shape except one.** For $k \ge 2$, $m, n \ge k$, $p, q \ge k+1$,
the "for which $m, n$" part is answered for every $(m, n, k)$ except the square shape
$m = n = k+1$ with $k \ge 4$, which remains open. The square shape is settled for $k = 2, 3$.
The classification of such maps up to equivalence (the second part of the question) is not
addressed. Formalized in Lean 4 with standard axioms only.

## Question (verbatim, §7.4 item 1)

> Exceptional rank-k preservers over F2. Fix k ≥ 2 and p, q ≥ k + 1. For which source dimensions
> m, n ≥ k does there exist a linear rank-k preserver ϕ : Mm,n(F2) → Mp,q(F2) such that
> rank ϕ(X) > k for some X of rank less than k? Example 3.6 gives such a map for m = n = k and every
> such target by adjoining zero rows and columns to the output. Classify these maps up to source and
> target equivalence, beginning with the minimal case Mk(F2) → Mk+1(F2).

## Result

Let $k \ge 2$, $m, n \ge k$, $p, q \ge k+1$, and $(m, n) \ne (k+1, k+1)$ when $k \ge 4$. Such a map
exists **if and only if** $(m, n) \in \{(k, k), (k, k+1), (k+1, k)\}$.

| Shape | Answer | How |
|---|---|---|
| $(k, k)$, $(k, k+1)$, $(k+1, k)$ | exists, every $p, q \ge k+1$ | $X \mapsto [u \mapsto r_k(X)\,u + r_1(X)\,u^2]$ on $\mathrm{GF}(2^{k+1})$, padded |
| $\max(m, n) \ge k+2$ | none, any $p, q$ | degree $< n$ polynomials vanishing on rank $k$ vanish everywhere |
| $(3, 3)$, $k = 2$; $(4, 4)$, $k = 3$ | none, any $p, q$ | explicit $(k+2)$-dimensional flats |
| $(k+1, k+1)$, $k \ge 4$ | **open** | would follow from an isolating $(k+2)$-flat at rank $k-1$ |

The key tool (Theorem 2): a polynomial over $\mathbb{F}_2$ of total degree $< n$ in the entries of a
$k \times n$ matrix ($k \le n$) that vanishes on every rank-$k$ matrix vanishes identically. A
$(k+1)$-minor of an exceptional map would be such a polynomial when $n \ge k+2$.

## Lean 4

[`HuangRankPreservingF2.lean`](../../lean/Conjectures/HuangRankPreservingF2.lean), namespace
`HuangRankPreservingF2`. Definitions over `ZMod 2` with Mathlib's `Matrix.rank`:
`PreservesRankK`, `RaisesSomeLowRank`, `HasRankRaisingPreserver`.

| Theorem | Statement |
|---|---|
| `exists_k_k_succ`, `exists_k_succ_k`, `exists_k_k` | `HasRankRaisingPreserver` for $(k, k+1)$, $(k+1, k)$, $(k, k)$, all $k \ge 2$, $p, q \ge k+1$ |
| `f2_poly_vanishing_full_rank` | Theorem 2 for `MvPolynomial (Fin k × Fin n) (ZMod 2)` with `totalDegree < n` |
| `no_preserver_of_max_ge_k_add_two` | `¬ HasRankRaisingPreserver m n p q k` for $m, n \ge k$, $\max(m,n) \ge k+2$, all $p, q$ |
| `no_preserver_square_two`, `no_preserver_square_three` | `¬ HasRankRaisingPreserver 3 3 p q 2`, `¬ HasRankRaisingPreserver 4 4 p q 3`, all $p, q$ |
| `huang_open_question_1_resolved_cases` | the iff above, with hypothesis `¬ (m = k + 1 ∧ n = k + 1 ∧ 4 ≤ k)` |

Build and axiom check (Tincan): `lake env lean Conjectures/HuangRankPreservingF2.lean` returns 0 with
no messages; all 61 theorems depend only on `[propext, Classical.choice, Quot.sound]`. No
`native_decide`; the explicit rank checks in Part 3 use `decide` on kernel sizes.

## Files

- [PROOF.md](PROOF.md): self-contained proof.
- [verify.py](verify.py): standalone checks (`python -O -W error verify.py`, about 3 s): Lemma L,
  the construction, the vanishing flat and its recursion, the five explicit square flats, and
  interpolation dimensions on $M_{2,3}$, $M_{2,4}$, $M_3$.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.
