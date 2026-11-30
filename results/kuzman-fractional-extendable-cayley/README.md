# Fractional 2-extendable but not $2\tfrac12$-extendable Abelian Cayley graphs (Kuzman–Šparl Question 21)

**Problem:** Question 21 of B. Kuzman, P. Šparl, *On the fractional matching extendability of Cayley
graphs of Abelian groups*, Electron. J. Combin. **32(3)** (2025) #P3.9,
[doi:10.37236/13360](https://doi.org/10.37236/13360), [arXiv:2409.01729](https://arxiv.org/abs/2409.01729).

**Status:** **Resolved.** Yes, and the smallest $t$ is $t = 2$. The example
$\Gamma_{13} = \mathrm{Circ}(13; \{\pm2, \pm3\})$ is formalized in Lean 4 with standard axioms only.

## Question

> Does there exist a positive integer $t \ge 2$ and a connected Cayley graph $\Gamma$ of an Abelian
> group of odd order, such that $\Gamma$ is fractional $t$-extendable, but is not
> $t\tfrac12$-extendable? If so, what is the smallest $t$ for which such a graph exists?

## Result

Let $\Gamma_n = \mathrm{Circ}(n; \{\pm2, \pm3\}) = \mathrm{Cay}(\mathbb{Z}_n; \{\pm2, \pm3\})$.

1. For every $n \ge 8$, $\Gamma_n$ is not $2\tfrac12$-extendable. Delete $0$ and take the 2-matching
   $\{\{-1,1\},\{4,6\}\}$; then vertices $2$ and $3$ can only be matched to $5$.
2. $\Gamma_{13}$ is connected and fractional 2-extendable. Translations reduce the check to the 76
   two-matchings through $0$, and each has a permutation certificate moving every vertex along an edge.
3. Hence $\Gamma_{13}$ answers Question 21 with $t = 2$, the least value the question allows.
4. Using Theorem 19 of the paper together with triangle, 4-cycle and 5-cycle invariants, $\Gamma_n$ is
   an example for every odd $n \ge 13$, $n \ne 15$. Order 13 is minimal: no connected Abelian Cayley
   graph of order 7, 9 or 11 is an example (all 63 checked).

**Scope:** Question 21 is resolved. The companion Question 20 (even order, fractional
$t$-extendable but not $t$-extendable) remains open. The paper rules out $t \le 2$, and a search found
no $t = 3$ example of order at most 14.

**Unconditional vs conditional.** In Lean, the $n = 13$ answer to Question 21 and the failure of
$2\tfrac12$-extendability for all $n \ge 8$ are unconditional. The infinite family (item 4) relies on
the paper's Theorem 19 and is proved in [PROOF.md](PROOF.md). Of its invariants, only triangle-freeness
is formalized; `verify.py` also checks fractional 2-extendability directly for odd $13 \le n \le 61$,
$n \ne 15$.

## Lean 4

[`KuzmanFractionalExtendableCayley.lean`](../../lean/Conjectures/KuzmanFractionalExtendableCayley.lean),
namespace `KuzmanFractionalExtendableCayley`.

Definitions:
- `circ n D : SimpleGraph (ZMod n)` and `cayleyGraph S hS h0` on an `AddCommGroup`.
- `IsTMatching G M t`.
- `IsFPM G f` with `f : Sym2 V → ℚ`, nonnegative, supported on `G.edgeSet`, with `∑ w, f s(v, w) = 1`;
  and `HasFPM G`.
- `IsFracTExtendable G t`: the paper's primary definition, in which every $t$-matching extends to an
  FPM equal to $1$ on it.
- `IsTExtendable G t`: perfect matchings as `G.Subgraph` with `IsPerfectMatching`.
- `IsTHalfExtendable G t`: `G - v` is `G.induce {w | w ≠ v}`.

| Theorem | Statement |
|---|---|
| `circ_isCayley` | `circ n D = cayleyGraph (↑D ∪ -↑D) _ _` when `0 ∉ D` |
| `extend_of_hasFPM_induce` | `IsTMatching G M t → HasFPM (G.induce {v \| ∀ e ∈ M, v ∉ e}) → ∃ f, IsFPM G f ∧ ∀ e ∈ M, f e = 1` |
| `isFracTExtendable_of_induce` | the same reformulation for all $t$-matchings |
| `hasFPM_of_adj_perm` | `(∀ w, G.Adj w (σ w)) → HasFPM G` for `σ : Equiv.Perm V` |
| `circ23_connected` | `(circ n {2, 3}).Connected` for odd `n ≥ 3` |
| `circ23_not_twoHalfExtendable` | `¬ IsTHalfExtendable (circ n {2, 3}) 2` for all `n ≥ 8` |
| `circ13_fracTwoExtendable` | `IsFracTExtendable (circ 13 {2, 3}) 2` |
| `kuzman_sparl_question_21` | `∃ n (_ : NeZero n) D, Odd n ∧ (circ n D is a Cayley graph of ZMod n) ∧ (circ n D).Connected ∧ IsFracTExtendable (circ n D) 2 ∧ ¬ IsTHalfExtendable (circ n D) 2` |
| `circ23_triangleFree` | `(circ n {2, 3}).CliqueFree 3` for `n ≥ 10` |

Build and axiom check (Tincan): `lake env lean Conjectures/KuzmanFractionalExtendableCayley.lean` returns
0 with no messages. All 29 theorems depend on at most `[propext, Classical.choice, Quot.sound]`. No
`native_decide`. The 76 certificates are checked with `decide +kernel` (`certs_adj`, `certs_inj`,
`cert_ok`).

## Files

- [PROOF.md](PROOF.md): self-contained proof and Lean map.
- [verify.py](verify.py): standalone checks (`python -O -W error verify.py`, about 1 s).
  - The witness of item 1 for odd $9 \le n \le 79$.
  - Fractional 2-extendability for odd $13 \le n \le 61$, $n \ne 15$, and its failure for
    $n \in \{7, 9, 11, 15\}$.
  - The cycle invariants for $n \le 41$.
  - Minimality over all 63 connected Abelian Cayley graphs of order 7, 9, 11.
  - The 76 Lean certificates.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.
