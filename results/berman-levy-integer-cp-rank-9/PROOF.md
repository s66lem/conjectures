# Proof: the integer cp-rank of a 2 × 2 matrix is at most 9

Source: A. Berman, E. Levy, *11 can be reduced to 10*, Electron. J. Linear Algebra 41 (2025)
588–594, arXiv:2506.19868, Section 5. Background: T. Laffey, H. Šmigoc, *The integer cp-rank of
2 × 2 matrices*, Spec. Matrices 7 (2019) 272–275, who proved the bound 11 and asked whether it can
be lowered to 9 or 10.

All vectors and matrices have nonnegative integer entries. For `u, v ∈ ℕ^r` write `u·v` for the
dot product and `|u|² = u·u`.

## Statements

- **Conjecture 5.1.** Every 2 × 2 integer doubly nonnegative matrix `A = [[a, b], [b, c]]`
  (`b² ≤ ac`) equals `B Bᵀ` for a nonnegative integer `2 × 9` matrix `B`.
- **Conjecture 5.2.** For `a > b ≥ 0` there are `u, v ∈ ℕ⁵` with `|u|² = a`, `u·v = b`, `|v|² ≤ b`.
- **Conjecture 5.3.** For `a > b ≥ 0` there are `u, v ∈ ℕ⁵` with `v ≤ u` entrywise, `|u|² = a`,
  `u·v = b`.

**Theorem.** Assume the "if" direction of Legendre's three-square theorem (`L3`: every `n` not of
the form `4^e(8k+7)` is a sum of three squares). Then Conjectures 5.3, 5.2 and 5.1 hold, and
`[[8, 1], [1, 8]]` has integer cp-rank exactly 9. The paper's own argument also uses `L3`.

Lean: `lean/Conjectures/BermanLevyIntegerCPRank9.lean`. `L3` is the hypothesis
`hLeg : LegendreThreeSquares`, because Mathlib does not contain the three-square theorem. The steps
`5.3 ⇒ 5.2 ⇒ 5.1` and sharpness use only Lagrange's four-square theorem (`Nat.sum_four_squares`).

## 1. Conjecture 5.3 implies 5.2

If `v ≤ u` then `v_i² ≤ u_i v_i`, so `|v|² ≤ u·v = b`. (`conj53_implies_conj52`)

## 2. Conjecture 5.2 implies 5.1

Write `A ↔ (u, v)` for row vectors with `|u|² = a`, `u·v = b`, `|v|² = c`. This is equivalent to
`B Bᵀ = A` with rows `u, v` (`hasIntCPFactor2_iff`, stated with the literal matrix product).

Induct on `b`.

- `b > c`: then `c > 0`, and `b² ≤ ac` gives `2b ≤ a + c`. The matrix
  `A' = [[a + c − 2b, b − c], [b − c, c]]` has nonnegative entries and
  `(b − c)² ≤ (a + c − 2b)c ⇔ b² ≤ ac`. A factor `(u', v')` of `A'` gives the factor
  `(u' + v', v')` of `A` with the same number of columns (`vec9_upper`).
- `b > a`: symmetric, with `(u', u' + v')`.
- `b ≤ a`, `b ≤ c`: if `b = 0`, put Lagrange representations of `a` and `c` on disjoint column
  sets (8 columns). If `b < a`, Conjecture 5.2 gives `u, v ∈ ℕ⁵` with `|v|² ≤ b ≤ c`; let
  `w ∈ ℕ⁴` with `|w|² = c − |v|²` (Lagrange), and take rows `(u, 0⁴)` and `(v, w)`. If `b = a < c`,
  apply this to `[[c, b], [b, a]]` and swap the rows. If `a = b = c`, take `u = v` a Lagrange
  representation of `a`.

(`vec9_of_dnn`, `conj52_implies_conj51`)

## 3. Sharpness

`[[8, 1], [1, 8]]` has the 9-column factor with rows `(1,2,1,1,1,0,0,0,0)` and
`(1,0,0,0,0,2,1,1,1)`. Suppose it had 8 columns. Since `u·v = 1`, exactly one column `i₀` has
`u_{i₀} v_{i₀} = 1`, so `u_{i₀} = v_{i₀} = 1`, and every other column has `u_i = 0` or `v_i = 0`.
The other columns carry `Σ u_i² = 7` and `Σ v_i² = 7`. A sum of squares equal to 7 has at least four
nonzero terms (each nonzero square is 1 or 4, and at most one 4 fits). The supports of `u` and `v`
outside `i₀` are disjoint subsets of 7 columns with at least 4 elements each, a contradiction.
(`sharpness_eight_one_eight`)

## 4. Conjecture 5.3

**Reductions.** `b = 0`: `v = 0`. Complement: if `(u, v)` works for `(a, b)` then `(u, u − v)`
works for `(a, a − b)` (`conj53_compl`). So assume `1 ≤ b` and `2b ≤ a`.

**Residues.** Let `good(x)` mean `x mod 8 ∈ {1,2,3,5,6}` or `x mod 32 ∈ {4,8,12,20,24}`. Such an `x`
is never `4^e(8k+7)`: `e = 0` gives `x ≡ 7 (mod 8)`, `e = 1` gives `x ≡ 28 (mod 32)`, and `e ≥ 2`
gives `x ≡ 0 (mod 16)`. So `good(x)` implies that `x` is a sum of three squares under `L3`
(`not_form_of_good`).

**Pair lemma.** If `b = v₁t + v₂s` with `v₁ ≤ t`, `v₂ ≤ s`, `t² + s² ≤ a` and
`good(a − t² − s²)`, write `a − t² − s² = x² + y² + z²`. Then `u = (t, s, x, y, z)`,
`v = (v₁, v₂, 0, 0, 0)` work (`conj53_of_pair`). **Divisor lemma.** If `b = ct` with `c ≤ t` and
`t² ≤ a`, take `u = (t, Lagrange(a − t²))`, `v = (c, 0, 0, 0, 0)` (`conj53_of_div`).

**Triple lemma.** Let `T(t) = t² + (t+1)²`. Then `T(t+4) − T(t+2) = 8t + 28` and
`T(t+4) − T(t) = 16t + 40`. For every `N` and `t`, one of `N`, `N + 8t + 28`, `N + 16t + 40` is
`good`: this depends only on `N mod 32` and `t mod 4`, and the 128 cases are checked
(`cover_triple`). Hence if `b` lies in `R(t+4, t+5)`, `R(t+2, t+3)` and `R(t, t+1)`, where
`R(t, s) = {v₁t + v₂s : v₁ ≤ t, v₂ ≤ s}`, and `T(t+4) ≤ a`, then Conjecture 5.3 holds for `(a, b)`
(`conj53_of_triple`).

**Parametrisation.** Every `b` is uniquely `(n+1)n + k` with `0 ≤ k ≤ 2n + 1` (`exists_nk`).

- `k = 0`: `b = n(n+1)`, divisor lemma with `t = n + 1`, since `(n+1)² ≤ 2b ≤ a` for `n ≥ 1`.
- **Witnesses** (`memR_of`). Let `n = t + j`, `e ∈ {0, 1, 2}`, and
  `v₂ = j(j+1) + k − et`, `v₁ = t + 2j + 1 + e − v₂`. Then
  `v₁t + v₂(t+1) = (t + j + 1)(t + j) + k = b`, and the witness is valid when
  `et ≤ j(j+1) + k ≤ et + t + 1` and `2j + 1 + e + et ≤ j(j+1) + k`. Also
  `T(t) ≤ 2b` when `j + k ≥ 1` (`T_le`).
- **Generic case `n ≥ 40`** (`generic`, with `q = n − 5 ≥ 35`). Use the triple with indices
  `j = 0, 2, 4` (`t = n, n−2, n−4`) or `j = 1, 3, 5` (`t = n−1, n−3, n−5`) and shifts `e` given by
  ten ranges of `k`:

  | `k` range | `j` | `(e₀, e₁, e₂)` |
  |---|---|---|
  | `[1, q−18]` | 0, 2, 4 | 0, 0, 0 |
  | `[q−17, q−10]` | 1, 3, 5 | 0, 0, 1 |
  | `[q−9, q−2]` | 0, 2, 4 | 0, 0, 1 |
  | `[q−1, q+2]` | 1, 3, 5 | 0, 1, 1 |
  | `[q+3, q+6]` | 0, 2, 4 | 0, 1, 1 |
  | `[q+7, 2q−17]` | 0, 2, 4 | 1, 1, 1 |
  | `[2q−16, 2q−8]` | 1, 3, 5 | 1, 1, 2 |
  | `[2q−7, 2q+1]` | 0, 2, 4 | 1, 1, 2 |
  | `[2q+2, 2q+6]` | 1, 3, 5 | 1, 2, 2 |
  | `[2q+7, 2q+11]` | 0, 2, 4 | 1, 2, 2 |

  All validity conditions are linear in `(q, k)`; in Lean each zone is closed by `omega`.
- **Small case `b ≤ 1639`** (`n ≤ 39`). A certificate per `b`, checked by `decide +kernel`
  (`table1_ok` … `table14_ok`, soundness `certOK_sound`, `chunkOK_sound`):
  - 529 values: divisor `t` with `t | b` and `b ≤ t² ≤ 2b`;
  - 1102 values: a list of pairs `(t, s, v₁, v₂)` with `t² + s² ≤ 2b` whose values
    `t² + s² mod 32` make `a − t² − s²` good for every residue of `a` mod 32;
  - 8 values `b ∈ {3, 5, 7, 11, 14, 21, 23, 29}`: pairs with `t² + s² ≤ X_b` cover all `a ≥ X_b`
    (`X_b = 10, 17, 29, 53, 29, 49, 53, 65`), plus 79 explicit `(u, v)` for `2b ≤ a < X_b`.

This proves Conjecture 5.3, hence 5.2 and 5.1. ∎

## Checks

- `verify.py` (stdlib only, about 20 s) rechecks the residue facts, `cover_triple`, the witness
  algebra and the ten zones for `35 ≤ q < 1200`, regenerates and checks the certificate table and
  the table in the Lean file, brute-forces Conjecture 5.3 for `a ≤ 400`, shows by exhaustive search
  that `[[8, 1], [1, 8]]` has no 8-column factor, and builds explicit 2 × 9 factors for all 30 317
  DNN matrices with entries at most 40.
- Lean: the file uses only the standard axioms `propext`, `Classical.choice`, `Quot.sound`; the
  three-square theorem enters only as the hypothesis `hLeg`.
