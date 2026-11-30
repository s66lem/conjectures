# Proof: μ_s(2C₄ ∪ Cₙ) = 1 for n ≡ 0, 4 (mod 16), n > 4

Source: A. A. G. Ngurah, R. Simanjuntak, E. T. Baskoro, *On (super) edge-magic deficiency of some classes
of graphs*, Electron. J. Graph Theory Appl. 13(1) (2025) 43–56, doi:10.5614/ejgta.2025.13.1.4, §3, p. 50.

## Definitions

A graph G of order p and size q is *super edge-magic total* (SEMT) if there is a bijection
ϕ : V ∪ E → {1, …, p + q} with ϕ(V) = {1, …, p} and ϕ(u) + ϕ(uv) + ϕ(v) constant over all edges uv.

**Lemma 1.1** (Figueroa-Centeno et al.). G is SEMT if and only if there is a bijection
f : V → {1, …, p} such that {f(u) + f(v) : uv ∈ E} is a set of q consecutive integers.

The *super edge-magic deficiency* μ_s(G) is the least k ≥ 0 such that G ∪ kK₁ is SEMT, and +∞ if no
such k exists.

## Theorem

For every n ≡ 0, 4 (mod 16) with n > 4, μ_s(2C₄ ∪ Cₙ) = 1.

Write H = 2C₄ ∪ Cₙ. Then p = q = n + 8.

## Lower bound: H is not SEMT for even n

**Lemma (parity).** If G is 2-regular of order p ≥ 1 and SEMT, then p is odd.

*Proof.* Here q = p. Take f as in Lemma 1.1, with edge sums s, s + 1, …, s + p − 1. Each vertex lies on two
edges, so the sum of all edge sums is 2(1 + … + p) = p(p + 1). Hence ps + p(p − 1)/2 = p(p + 1), so
2s = p + 3 and p is odd. ∎

For even n, H is 2-regular of even order n + 8, so H = H ∪ 0K₁ is not SEMT and μ_s(H) ≥ 1.

## Upper bound: H ∪ K₁ is SEMT

By Lemma 1.1 it suffices to find a bijection f : V(H ∪ K₁) → {1, …, n + 9} whose n + 8 edge sums are
consecutive.

### Grid construction

Let K = n/2 (even) and X = K/2 + 3. Name the vertices u₁u₂u₃u₄ and v₁v₂v₃v₄ (the 4-cycles),
w₁ … wₙ (the n-cycle, edges wᵢwᵢ₊₁ and wₙw₁) and z (the isolated vertex). Fix γ₀, …, γ_{K−1} and set
ρ₀ = 3, ρⱼ = j + 5 for 1 ≤ j ≤ K − 1.

| vertex | label |
|---|---|
| u₁, u₂, u₃, u₄ | 1, K + 5, 2, K + 7 |
| v₁, v₂, v₃, v₄ | 4, K + 6, 5, K + 8 |
| w₂ⱼ₊₁ (0 ≤ j < K) | γⱼ + K + 4 |
| w₂ⱼ₊₂ (0 ≤ j < K) | ρⱼ |
| z | X + K + 4 |

Call a label r ≤ K + 4 a *row* and a label c + K + 4 with c ≥ 1 a *column* c. Every edge joins a row r to a
column c and has sum r + c + K + 4; call r + c its *diagonal*. The 4-cycles use rows {1, 2, 4, 5}, columns
{1, 2, 3, 4}, and diagonals {2, 3, 4, 5} (u) and {6, 7, 8, 9} (v). The rows of Cₙ are {3} ∪ {6, …, K + 4}.
Its edges are (ρⱼ, γⱼ) and (ρⱼ, γⱼ₊₁) with the index of γ taken mod K. Hence f is a bijection onto
{1, …, 2K + 9} and the edge sums are the consecutive integers K + 6, …, 3K + 13 provided that

* **(C)** {γ₀, …, γ_{K−1}} ⊇ {5, …, K + 5} \ {X}, and
* **(D)** the 2K diagonals ρⱼ + γⱼ and ρⱼ + γⱼ₊₁ cover {10, …, 2K + 9}.

Only covering is needed: (C) gives 2K + 9 = |V(H ∪ K₁)| distinct labels, so the labels are a bijection, and
(D) together with the eight 4-cycle diagonals gives 2K + 8 = |E| distinct sums, so each sum occurs once.

### Family Z: n = 16R + 32 (R ≥ 0), K = 8R + 16, X = 4R + 11

* γ₀, γ₁, γ₂ = 7, 8, 6;
* block t (0 ≤ t < R), positions 3 + 4t, …, 6 + 4t: 4t + 10, 4t + 11, 4t + 12, 4t + 5;
* positions 4R + 3, …, 4R + 8: 4R + 12, 4R + 9, 4R + 14, 4R + 5, 4R + 10, 4R + 13;
* positions j ≥ 4R + 9: γⱼ = j + 6.

(C): the values 4t + 5 (t < R) and 4R + 5 are the values ≡ 1 (mod 4) in [5, 4R + 5]. The blocks give the
values ≢ 1 (mod 4) in [10, 4R + 8]. Together with 6, 7, 8, the values 4R + 9, 4R + 10, 4R + 12, 4R + 13,
4R + 14 and the tail [4R + 15, 8R + 21], this is [5, 8R + 21] \ {4R + 11}.

(D), by rows:

* row 3 gives 10, 11; row 6 gives 14, 12; row 7 gives 13 and 7 + γ₃.
* Block t (rows 8 + 4t, …, 11 + 4t) gives {8t + 18, 8t + 19}, {8t + 20, 8t + 21}, {8t + 22, 8t + 15},
  {8t + 16, link}. The link 8t + 17 into block t comes from row 7 (t = 0) or block t − 1. So block t covers
  [8t + 15, 8t + 22], and the link out of the last block (or out of row 7 if R = 0) is 8R + 19.
* Rows 4R + 8, …, 4R + 13 give {8R + 20, 8R + 17}, {8R + 18, 8R + 23}, {8R + 24, 8R + 15},
  {8R + 16, 8R + 21}, {8R + 22, 8R + 25}, {8R + 26, 8R + 28}.
* Rows 4R + 14 + i (0 ≤ i ≤ 4R + 5) give 8R + 29 + 2i and 8R + 30 + 2i. The last row 8R + 20 gives
  16R + 41 = 2K + 9 and, through the closing edge to γ₀ = 7, also 8R + 27.

Together these cover [10, 16R + 41].

### Family F: n = 16R + 36 (R ≥ 0), K = 8R + 18, X = 4R + 12

* block t (0 ≤ t ≤ R), positions 4t, …, 4t + 3: 4t + 7, 4t + 8, 4t + 9, fₜ, where f₀ = 5 and fₜ = 4t + 2 for
  t ≥ 1;
* positions 4R + 4, …, 4R + 9: 4R + 13, 4R + 10, 4R + 15, 4R + 6, 4R + 11, 4R + 14;
* positions j ≥ 4R + 10: γⱼ = j + 6.

(C): the blocks give the values ≢ 2 (mod 4) in [7, 4R + 9]; the fₜ give 5 and the values ≡ 2 (mod 4) in
[6, 4R + 2]. With 4R + 6, 4R + 10, 4R + 11, 4R + 13, 4R + 14, 4R + 15 and the tail [4R + 16, 8R + 23], this
is [5, 8R + 23] \ {4R + 12}.

(D):

* Block 0 (rows 3, 6, 7, 8) gives {10, 11}, {14, 15}, {16, 12}, {13, link}.
* Block t ≥ 1 (rows 4t + 5, …, 4t + 8) gives {8t + 12, 8t + 13}, {8t + 14, 8t + 15}, {8t + 16, 8t + 9},
  {8t + 10, link}. The link 8t + 11 into block t comes from block t − 1. So block 0 covers [10, 16], block t
  covers [8t + 9, 8t + 16], and the link out of block R is 8R + 21.
* Rows 4R + 9, …, 4R + 14 give {8R + 22, 8R + 19}, {8R + 20, 8R + 25}, {8R + 26, 8R + 17},
  {8R + 18, 8R + 23}, {8R + 24, 8R + 27}, {8R + 28, 8R + 30}.
* Rows 4R + 15 + i (0 ≤ i ≤ 4R + 6) give 8R + 31 + 2i and 8R + 32 + 2i. The last row 8R + 22 gives
  16R + 45 = 2K + 9 and, through the closing edge, 8R + 29.

Together these cover [10, 16R + 45].

### Small cases

* n = 20 (K = 10): the grid construction with γ = (11, 7, 5, 10, 13, 6, 9, 12, 14, 15).
* n = 16: the cycles labeled in order u = (3, 21, 14, 20), v = (17, 19, 11, 8),
  w = (24, 5, 22, 10, 23, 15, 1, 25, 6, 9, 12, 16, 2, 18, 4, 13), and z = 7. The edge sums are 15, …, 38.

Every n ≡ 0, 4 (mod 16) with n > 4 is 16, 20, 16R + 32 or 16R + 36. So H ∪ K₁ is SEMT, and μ_s(H) = 1. ∎

With Theorem 3.3 of the paper, μ_s(2C₄ ∪ Cₙ) for n ≥ 4 is 0 for odd n, 1 for n ≡ 0 (mod 4) and +∞ for
n ≡ 2 (mod 4).

## Lean theorem map

File: `lean/Conjectures/NgurahSuperEdgeMagicDeficiency.lean`, namespace `NgurahSuperEdgeMagicDeficiency`.

| Statement | Lean |
|---|---|
| SEMT, `G ∪ kK₁`, μ_s, 2C₄ ∪ Cₙ | `IsSEMT`, `addIsolated`, `semd`, `twoC4UnionCn` |
| Lemma 1.1 | `isSEMT_iff` |
| Parity lemma | `two_regular_semt_odd_card` |
| H not SEMT, μ_s(H) ≥ 1 | `twoC4UnionCn_not_semt_even`, `one_le_semd_twoC4UnionCn` |
| Covering criterion | `isSEMT_of_cover` |
| Grid construction, (C), (D) | `grid_semt_of_valid`, `GridC`, `GridD` |
| Families Z and F | `familyZ_semt`, `familyF_semt` (via `gridC_Z`, `gridD_Z`, `gridC_F`, `gridD_F`) |
| n = 16, n = 20 | `semt_16`, `semt_20` |
| H ∪ K₁ SEMT | `twoC4UnionCn_plus_K1_semt` |
| Main theorem | `ngurah_open_problem_1` |

`IsSEMT` uses labels {0, …, p + q − 1}; shifting every label by 1 gives the paper's version and changes the
magic constant by 3.
