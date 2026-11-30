# S-magic constants of K(n,r) × C₄ and K(n,r) □ C₄

**Source.** M. Almeida, *On S-magic labeling of graph products*, Bull. Inst. Combin. Appl. **106** (2026) 59–81.

> **Problem 2.8.** For n ≥ 2 and r ≥ 2, determine M(K(n,r) × C₄).
>
> **Problem 2.15.** For r ≥ 2 and n ≥ 3 odd, determine M(K(n,r)□C₄).

M(G) is the set of all constants k for which G has an injective labeling with positive integers whose open
neighbourhood sums all equal k (Def. 1.1). The paper's Theorem 2.14 settles even n for the Cartesian product.

## Result

**Theorem A (Problem 2.8).** For n ≥ 1 and r ≥ 2,
M(K(n,r) × C₄) = {(r−1)a : a ≥ n(4rn+1)}.

**Theorem B (Problem 2.15).** For r ≥ 2 and odd n ≥ 3,
M(K(n,r) □ C₄) = {h(n(r−1)+2) : h ≥ h_min}, where h_min = 2nr+1 if r is even and h_min = 2nr+2 if r is odd.

Proof outline:
* For Theorem A, the weight equations force all 2r parity blocks to have one common sum a.
* For Theorem B, they force every C₄-antipodal pair to sum to 2h and every row to sum to nh. Two counting
  arguments then give the lower bound: the 2nr smaller pair elements are distinct values in [1, h−1], and their
  total is even, which excludes h = 2nr+1 for odd r.
* The constructions use explicit Skolem sequences (order 4s), O'Keefe's hooked Skolem sequences (order 4k+2) for
  n = 3, two explicit tables for n = 5, and 4-block padding n → n+4.

Full proof: [PROOF.md](PROOF.md). Paper: [paper.pdf](paper.pdf).

## Lean 4

File: [`lean/Conjectures/AlmeidaSMagicProducts.lean`](../../lean/Conjectures/AlmeidaSMagicProducts.lean)
(namespace `AlmeidaSMagicProducts`). It uses only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) and has no `native_decide` and no external hypotheses. The Skolem and hooked Skolem sequences are
defined in closed form, and their properties are proved by `omega`.

| Statement | Lean |
|---|---|
| Definitions | `IsSMagicLabeling`, `SMagicConstants`, `completeMultipartite`, `cycle4`, `directProd`, `cartesianProd` |
| Theorem A | `almeida_problem_2_8` |
| Theorem B | `almeida_problem_2_15` |
| Reduction and lower bounds | `direct_nec`, `cart_nec` |
| Constructions | `direct_suff`, `cart_suff`, `good3_even`, `good3_odd`, `good5_even`, `good5_odd`, `good_pad`, `good_all` |

## Verification

`python -O -W error verify.py` (stdlib only, about 1 s) checks the following and prints `ALL CHECKS PASSED`:
* both reductions, by exact rational rank on small cases;
* the closed-form Skolem and hooked Skolem sequences for s, k = 1..50;
* the balanced families for odd n ≤ 15 and r ≤ 40;
* 35 explicit labelings of the actual graphs;
* that h_min − 1 is infeasible for three small cases.
