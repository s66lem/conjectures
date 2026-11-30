# Proof: S-magic constants of K(n,r) × C₄ and K(n,r) □ C₄

Source: M. Almeida, *On S-magic labeling of graph products*, Bull. Inst. Combin. Appl. **106** (2026) 59–81,
Problems 2.8 and 2.15.

## Definitions

A graph G = (V, E) is *S-magic* with constant k if some injective l : V → ℤ_{>0} has Σ_{u ∈ N(v)} l(u) = k for
every v. M(G) is the set of all such k. K(n,r) has vertices x_{i,p} (i < n, p < r), and two vertices are adjacent
iff their parts p differ. C₄ is the cycle on ℤ₄. In G × C₄, (u,a) ~ (v,b) iff u ~ v and a ~ b. In G □ C₄,
(u,a) ~ (v,b) iff (u ~ v and a = b) or (u = v and a ~ b).

## Theorem A (Problem 2.8)

For n ≥ 1 and r ≥ 2, M(K(n,r) × C₄) = {(r−1)a : a ≥ n(4rn+1)}.

For p < r and ε ∈ {0,1}, write B(p,ε) = Σ_i (l(x_{i,p},ε) + l(x_{i,p},ε+2)) (block sums). The vertex (x_{i,p},m) has
neighbourhood {(x_{j,q}, m±1) : q ≠ p}, so its weight is Σ_{q≠p} B(q, m+1 mod 2).

*Necessity.* Fix ε and compare the weights at two parts p, p₀: k + B(p,ε) = Σ_q B(q,ε) = k + B(p₀,ε). So
B(p,ε) = β_ε for every p, and k = (r−1)β_ε. Since r ≥ 2, β₀ = β₁ =: a. The 4rn labels are distinct positive
integers, so their sum 2ra is at least 4rn(4rn+1)/2, which gives a ≥ n(4rn+1).

*Sufficiency.* Fix a bijection e : {0..r−1} × {0,1} → {0..2r−1} and put t(x_{i,p},m) = e(p, m mod 2) + 2r·i
(a bijection of each parity class onto {0..2rn−1}). For m ∈ {0,1} let l = t+1. For m ∈ {2,3} let
l = 4rn − t + E·[i = 0], where E = a − n(4rn+1). Each antipodal pair sums to 4rn+1+E·[i=0], so every block sums to
n(4rn+1)+E = a. The labels are distinct and positive: the small labels are 1..2rn, and the large labels are
2rn+1..4rn, with the 2r labels for i = 0 (the largest ones) shifted up by E.

## Theorem B (Problem 2.15)

For r ≥ 2 and odd n ≥ 3, M(K(n,r) □ C₄) = {h(n(r−1)+2) : h ≥ h_min}, where h_min = 2nr+1 for even r and
h_min = 2nr+2 for odd r.

### Step 1: reduction

Let S(p,m) = Σ_i l(x_{i,p},m) and T(m) = Σ_p S(p,m). The weight of (x_{i,p},m) is

  k = T(m) − S(p,m) + l(x_{i,p},m+1) + l(x_{i,p},m+3).   (E)

1. Compare (E) at m and at m+2 (same i, p): S(p,m) + T(m+2) = S(p,m+2) + T(m). Summing over p gives
   (r−1)(T(m) − T(m+2)) = 0. So T(m) = T(m+2), and then S(p,m) = S(p,m+2).
2. Summing (E) over i gives n·k + n·S(p,m) = n·T(m) + 2S(p,m+1).
   With x_p = S(p,0) and y_p = S(p,1), take differences against a fixed part p₀:
   n(x_p − x_{p₀}) = 2(y_p − y_{p₀}) and n(y_p − y_{p₀}) = 2(x_p − x_{p₀}). Hence (n²−4)(x_p − x_{p₀}) = 0.
   Since n ≥ 3, all x_p are equal and all y_p are equal.
3. Then (n(r−1) − 2)(x − y) = 0, and n(r−1) ≥ 3, so x = y. Every row sum is S(p,m) = x.
4. By (E), every antipodal pair has sum P = k + x − rx, and n·P = 2x. Since n is odd, P = 2h is even, x = nh, and
   k = (r−1)nh + 2h = h(n(r−1)+2).

So every pair {(x_{i,p},b),(x_{i,p},b+2)} sums to 2h, and every row (p,m) sums to nh.

### Step 2: lower bound

Let φ(i,p,b) be the smaller label of the pair {(x_{i,p},b),(x_{i,p},b+2)} (b ∈ {0,1}). The two labels are distinct
and sum to 2h, so 1 ≤ φ < h, and φ is injective on the 2nr pairs. Hence 2nr ≤ h − 1.

Parity: l(x_{i,p},b) + φ(i,p,b) is 2φ or 2h, so it is even. Summing over i gives Σ_i φ(i,p,b) ≡ nh (mod 2). Summing
over (p,b) then shows that Σ φ is even. If r is odd and h = 2nr+1, then φ is a bijection onto {1..2nr}, so
Σ φ = nr(2nr+1). This number is odd, since n, r and 2nr+1 are all odd. That is a contradiction, so h ≥ 2nr+2.

### Step 3: constructions

A *balanced* n-set is a list of n signed values ±v whose signed sum is 0. Suppose there are 2r balanced n-sets
whose 2nr values are distinct and lie in [1, B] with B < h. Assign them to the 2r pairs (p, b). Put
l(x_{i,p},m) = h ± v_i for m ∈ {b, b+2}, with the sign of the i-th entry used for m = b and the opposite sign for
m = b+2. Then every pair sums to 2h, every row sums to nh, and the labels are distinct and positive. By Step 1 this
labeling is S-magic with constant h(n(r−1)+2). So it suffices to build such sets with B = h_min − 1, that is,
B = 2nr (r even) and B = 2nr+1 (r odd).

**n = 3.** A triple {d, a+m, a+d+m} with signs (+,+,−) is balanced. Let m = 2r. Suppose a Skolem-type sequence gives
pairs (a_d, a_d+d), d = 1..m, with all 2m positions distinct and in [1, L]. Then the m triples have distinct values
in [1, m+L].

* r = 2s even: L = 2m = 8s gives B = 6r. The pairs (a_d, a_d + d) for the Skolem sequence of order 4s are:

  | d | a_d |
  |---|---|
  | even | 4s + (4s+2−d)/2 − 1 |
  | 1 | s |
  | 2s−1 | 2s |
  | 4s−1 | 2s+1 |
  | odd, 2s+1 ≤ d ≤ 4s−3 | (4s−1−d)/2 |
  | odd, 3 ≤ d ≤ 2s−3 | s + (2s−1−d)/2 + 1 |

  The positions tile [1, 8s]. Earlier rows take precedence: for s = 1, d = 1 = 2s−1 uses the second row.

* r = 2k+1 odd (k ≥ 1): use O'Keefe's hooked Skolem sequence of order 4k+2 (Math. Scand. 9 (1961) 80–82; table
  reproduced in Blackburn–Etzion, arXiv:2001.09103, Fig. 1). The pairs are
  (j, 4k+2−j) for j = 1..2k; (2k+1, 6k+2); (4k+2, 6k+3); (4k+3, 8k+5); (4k+3+j, 8k+4−j) and
  (5k+2+j, 7k+3−j) for j = 1..k−1; and (7k+3, 7k+4). Indexed by d:

  | d | a_d |
  |---|---|
  | 4k+2 | 4k+3 |
  | even, d ≤ 4k | (4k+2−d)/2 |
  | 1 | 7k+3 |
  | 2k+1 | 4k+2 |
  | 4k+1 | 2k+1 |
  | odd, 2k+3 ≤ d ≤ 4k−1 | 4k+3 + (4k+1−d)/2 |
  | odd, 3 ≤ d ≤ 2k−1 | 5k+2 + (2k+1−d)/2 |

  The positions tile [1, 8k+3] ∪ {8k+5}, so L = 2m+1 and B = 6r+1.

In both cases the four needed facts (positivity, a_d + d ≤ L, and the three kinds of distinctness) are linear
statements with division by 2. Lean proves each of them by `omega` after splitting the cases.

**n = 5, r = 2u even** (j = 0..u−1; each row lists one balanced set as positive part | negative part):

| t | positive | negative |
|---|---|---|
| 0 | 2j+1, 10u+j+1, 15u−j | 12u+j+1, 13u+j+1 |
| 1 | 2j+2, 18u+j+1 | 4u+j+1, 5u+j+1, 9u+j+1 |
| 2 | 2u+2j+1, 11u+j+1, 18u−j | 15u+j+1, 16u+j+1 |
| 3 | 2u+2j+2, 19u+j+1 | 6u+j+1, 7u+j+1, 8u+j+1 |

These tile [1, 20u] = [1, 10r].

**n = 5, r odd** (j = 0..r−1):

| t | positive | negative |
|---|---|---|
| 0 | 3r+2j+2, 7r+j+2 | j+1, 2r+j+1, 8r+j+2 |
| 1 | 3r+2j+3, 9r+j+2 | r+j+1, 5r+j+2, 6r+j+2 |

These cover [1, 10r+1] \ {3r+1}.

**Padding.** {y, y+3} against {y+1, y+2} is balanced. Given a family for n with values in [1, B], append to group
number g (g < 2r) the block starting at y = B + 4g + 1. This gives a family for n+4 with values in [1, B+8r], and
B + 8r = h_min(n+4, r) − 1. Every odd n ≥ 3 is 3 or 5 plus a multiple of 4, which proves Theorem B. ∎

## Lean theorem map

File: [`lean/Conjectures/AlmeidaSMagicProducts.lean`](../../lean/Conjectures/AlmeidaSMagicProducts.lean).

| Statement | Lean |
|---|---|
| Def. 1.1, graphs | `IsSMagicLabeling`, `SMagicConstants`, `completeMultipartite`, `cycle4`, `directProd`, `cartesianProd` |
| Theorem A, necessity / sufficiency | `direct_nec`, `direct_suff` |
| Theorem A | `almeida_problem_2_8` |
| Step 1 + Step 2 | `cart_nec` |
| Balanced sets ⇒ labeling | `cart_suff` |
| n = 3 builder, Skolem, hooked Skolem | `good3`, `askol`, `ahook`, `good3_even`, `good3_odd` |
| n = 5 tables (injectivity by surjectivity + counting) | `v5e`, `v5o`, `v5e_surj`, `v5o_surj`, `inj_of_surj`, `good5_even`, `good5_odd` |
| Padding, all odd n | `good_pad`, `good_all` |
| Theorem B | `almeida_problem_2_15` |
