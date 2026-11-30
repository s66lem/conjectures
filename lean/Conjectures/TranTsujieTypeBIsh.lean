import Mathlib

/-!
# Tran–Tsujie Conjecture 1.17: type B deleted Shi and Ish arrangements

T. N. Tran and S. Tsujie, *A type B analog of the Ish arrangement*, Algebraic Combinatorics
8(1) (2025) 267–294, doi:10.5802/alco.405, arXiv:2304.12022.

For a digraph `G = ([ℓ], E_G, L_G)` (loops `L_G`, edges `(i, j)` with `i < j`) the paper defines
```
S(G) = Cox(B_ℓ) ∪ { x_i = 1 | i ∈ L_G } ∪ { x_i - x_j = 1 | (i,j) ∈ E_G },
I(G) = Cox(B_ℓ) ∪ { x_i = 1 | i ∈ L_G } ∪ { x_i = ℓ + 2 - j | (i,j) ∈ E_G },
```
and Conjecture 1.17 states `χ_{S(G)}(t) = χ_{I(G)}(t)` for every `G`.

This file proves the conjecture without extra hypotheses.

* Part 1 (`card_complement_S_eq_rook`, `card_complement_I_eq_rook`): for every odd `q ≥ 2ℓ + 1`
  (prime or composite) both complements in `(ℤ/qℤ)^ℓ` have
  `∑_k (-1)^k r_k(G) ∏_{s=k}^{ℓ-1} (q - 1 - 2s)` points, where `r_k(G)` counts `k`-rook
  placements on the board with cells `(i, j)` for edges and `(i, ℓ)` for loops (0-based).
* Part 2 (`finite_field_method`): the characteristic polynomial is defined by Whitney's formula
  over `ℚ`, and for all large primes `p` its value at `p` is the complement count over `ZMod p`.
* `tran_tsujie_conjecture_1_17`: `χ_{S(G)} = χ_{I(G)} = rookPoly G`.

Indices are 0-based: an edge `(i, j)` gives the Ish hyperplane `x_i = ℓ + 1 - j`.

Proof of Part 1. Points are transported to integer vectors `y ∈ [-m, m]^(ℓ+1)` with `q = 2m + 1`
and an extra coordinate `y_ℓ = 0`; the Coxeter complement becomes "all `|y_v|` distinct".
After inclusion–exclusion over the board cells, a non-rook cell set gives no points. For a rook
placement `T` the Ish side fixes `|T|` coordinates to distinct positive values
(`card_ExtCfg`). On the Shi side the cells become edges `y_i = y_j + 1` of vertex-disjoint paths,
which are contracted one by one into integer blocks (`card_Cfg_contract`); the resulting block
placement count is computed by recursion on the largest class `M` (`card_Cfg_empty`).
-/

namespace TranTsujieTypeBIsh

open Finset Polynomial
open scoped Matrix

/-! ## Arrangements, digraphs and rook numbers -/

/-- An integer affine hyperplane `∑ k, a k * x k = c`, stored as `(a, c)`. -/
abbrev AffineHyperplane (ℓ : ℕ) := (Fin ℓ → ℤ) × ℤ

variable {ℓ : ℕ}

/-- The left-hand side `∑ k, a k * x k` of a hyperplane equation at a point over a ring. -/
def evalH {R : Type*} [CommRing R] (H : AffineHyperplane ℓ) (x : Fin ℓ → R) : R :=
  ∑ k, (H.1 k : R) * x k

/-- The point `x` lies on no hyperplane of `𝒜`. -/
abbrev inCompl {R : Type*} [CommRing R] (𝒜 : Finset (AffineHyperplane ℓ)) (x : Fin ℓ → R) :
    Prop :=
  ∀ H ∈ 𝒜, evalH H x ≠ (H.2 : R)

/-- The `i`-th standard basis vector of `ℤ^ℓ`. -/
def unitVec (i : Fin ℓ) : Fin ℓ → ℤ := fun k => if k = i then 1 else 0

/-- A digraph `G = ([ℓ], E_G, L_G)` (Definition 1.15): loops `L` and edges `(i, j)` with
`i < j`. -/
structure Digraph (ℓ : ℕ) where
  /-- The loop set `L_G`. -/
  L : Finset (Fin ℓ)
  /-- The edge set `E_G`. -/
  E : Finset (Fin ℓ × Fin ℓ)
  lt_of_mem : ∀ e ∈ E, e.1 < e.2

/-- The Coxeter arrangement of type `B_ℓ`: `x_i = 0` and `x_i ± x_j = 0` for `i < j`. -/
def coxArr (ℓ : ℕ) : Finset (AffineHyperplane ℓ) :=
  ((univ.image fun i => (unitVec i, (0 : ℤ))) ∪
    ((univ.filter fun ij : Fin ℓ × Fin ℓ => ij.1 < ij.2).image
      fun ij => (unitVec ij.1 + unitVec ij.2, (0 : ℤ)))) ∪
    ((univ.filter fun ij : Fin ℓ × Fin ℓ => ij.1 < ij.2).image
      fun ij => (unitVec ij.1 - unitVec ij.2, (0 : ℤ)))

/-- The type B (deleted) Shi arrangement `S(G)`. -/
def shiArr (G : Digraph ℓ) : Finset (AffineHyperplane ℓ) :=
  (coxArr ℓ ∪ G.L.image fun i => (unitVec i, (1 : ℤ))) ∪
    G.E.image fun e => (unitVec e.1 - unitVec e.2, (1 : ℤ))

/-- The type B Ish arrangement `I(G)`; with 0-based `j` the edge hyperplane is
`x_i = ℓ + 1 - j`. -/
def ishArr (G : Digraph ℓ) : Finset (AffineHyperplane ℓ) :=
  (coxArr ℓ ∪ G.L.image fun i => (unitVec i, (1 : ℤ))) ∪
    G.E.image fun e => (unitVec e.1, (ℓ : ℤ) + 1 - (e.2 : ℕ))

/-- Complement of `S(G)`. -/
abbrev inS {R : Type*} [CommRing R] (G : Digraph ℓ) (x : Fin ℓ → R) : Prop :=
  inCompl (shiArr G) x

/-- Complement of `I(G)`. -/
abbrev inI {R : Type*} [CommRing R] (G : Digraph ℓ) (x : Fin ℓ → R) : Prop :=
  inCompl (ishArr G) x

/-- The rook board of `G` inside `[ℓ] × [ℓ+1]`: cell `(i, j)` for each edge, `(i, ℓ)` for each
loop. -/
def board (G : Digraph ℓ) : Finset (Fin ℓ × Fin (ℓ + 1)) :=
  (G.E.image fun e => (e.1, e.2.castSucc)) ∪ G.L.image fun i => (i, Fin.last ℓ)

/-- A set of cells with pairwise distinct rows and pairwise distinct columns. -/
abbrev IsRookPlacement {α β : Type*} (T : Finset (α × β)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (a.1 = b.1 ∨ a.2 = b.2) → a = b

/-- The rook number `r_k(G)`: the number of `k`-rook placements on `board G`. -/
def rookNum (G : Digraph ℓ) (k : ℕ) : ℕ :=
  ((board G).powerset.filter fun T => T.card = k ∧ IsRookPlacement T).card

/-- The rook formula `∑_k (-1)^k r_k(G) ∏_{s=k}^{ℓ-1} (q - 1 - 2s)` evaluated at `q`. -/
def rookVal (G : Digraph ℓ) (q : ℤ) : ℤ :=
  ∑ k ∈ range (ℓ + 1), (-1 : ℤ) ^ k * (rookNum G k : ℤ) * ∏ s ∈ Ico k ℓ, (q - 1 - 2 * (s : ℤ))

/-- The rook polynomial `∑_k (-1)^k r_k(G) ∏_{s=k}^{ℓ-1} (t - 1 - 2s)`. -/
noncomputable def rookPoly (G : Digraph ℓ) : ℤ[X] :=
  ∑ k ∈ range (ℓ + 1), (-1 : ℤ[X]) ^ k * (rookNum G k : ℤ[X]) *
    ∏ s ∈ Ico k ℓ, (X - C (1 + 2 * (s : ℤ)))

/-- The affine system of a set of hyperplanes has a solution over `ℚ`. -/
def ConsistentQ (S : Finset (AffineHyperplane ℓ)) : Prop :=
  ∃ x : Fin ℓ → ℚ, ∀ H ∈ S, evalH H x = (H.2 : ℚ)

/-- The integer coefficient matrix of a set of hyperplanes. -/
def coeffMat (S : Finset (AffineHyperplane ℓ)) : Matrix S (Fin ℓ) ℤ :=
  Matrix.of fun H k => H.1.1 k

/-- The rank over `ℚ` of the coefficient matrix; `ℓ - rankQ S` is the dimension of `⋂ S`. -/
noncomputable def rankQ (S : Finset (AffineHyperplane ℓ)) : ℕ :=
  ((coeffMat S).map (Int.castRingHom ℚ)).rank

open Classical in
/-- Characteristic polynomial via Whitney's formula:
`χ_𝒜(t) = ∑_{S ⊆ 𝒜, ⋂ S ≠ ∅ over ℚ} (-1)^|S| t^(dim ⋂ S)`. -/
noncomputable def charPoly (𝒜 : Finset (AffineHyperplane ℓ)) : ℤ[X] :=
  ∑ S ∈ 𝒜.powerset.filter ConsistentQ, (-1 : ℤ[X]) ^ S.card * X ^ (ℓ - rankQ S)

/-! ## Inclusion–exclusion -/

theorem card_filter_forall_not {α β : Type*} [DecidableEq β] (Y : Finset α) (B : Finset β)
    (hit : β → α → Prop) [∀ b y, Decidable (hit b y)] :
    ((Y.filter fun y => ∀ b ∈ B, ¬ hit b y).card : ℤ) =
      ∑ T ∈ B.powerset, (-1 : ℤ) ^ T.card * ((Y.filter fun y => ∀ b ∈ T, hit b y).card : ℤ) := by
  simp only [natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (B.powerset.filter fun T => ∀ b ∈ T, hit b y) =
      (B.filter fun b => hit b y).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_iff]
    constructor
    · rintro ⟨h1, h2⟩ b hb
      exact ⟨h1 hb, h2 b hb⟩
    · intro h
      exact ⟨fun b hb => (h hb).1, fun b hb => (h hb).2⟩
  have h2 : ∑ T ∈ B.powerset, (-1 : ℤ) ^ T.card * (if ∀ b ∈ T, hit b y then 1 else 0) =
      ∑ T ∈ (B.filter fun b => hit b y).powerset, (-1 : ℤ) ^ T.card := by
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  rw [h2, sum_powerset_neg_one_pow_card]
  by_cases h : ∀ b ∈ B, ¬ hit b y
  · rw [if_pos h, if_pos (Finset.filter_eq_empty_iff.2 h)]
  · rw [if_neg h, if_neg (mt Finset.filter_eq_empty_iff.1 h)]

theorem card_IE {α β : Type*} [DecidableEq β] (Y : Finset α) (B : Finset β) (C : α → Prop)
    [DecidablePred C] (hit : β → α → Prop) [∀ b y, Decidable (hit b y)] (Q : α → Prop)
    [DecidablePred Q] (hQ : ∀ y, Q y ↔ C y ∧ ∀ b ∈ B, ¬ hit b y) :
    ((Y.filter Q).card : ℤ) = ∑ T ∈ B.powerset,
      (-1 : ℤ) ^ T.card * (((Y.filter C).filter fun y => ∀ b ∈ T, hit b y).card : ℤ) := by
  have hYQ : Y.filter Q = (Y.filter C).filter fun y => ∀ b ∈ B, ¬ hit b y := by
    ext y
    simp only [mem_filter, hQ, and_assoc]
  rw [hYQ]
  exact card_filter_forall_not _ _ _

/-! ## Part 2: the finite field method -/

section LinearAlgebra

variable {m n : Type*}

open Classical in
theorem card_solutions [Fintype m] [Fintype n] {K : Type*} [Field K] [Finite K]
    (A : Matrix m n K) (c : m → K) :
    Nat.card {x : n → K // A *ᵥ x = c} =
      if c ∈ LinearMap.range A.mulVecLin then Nat.card K ^ (Fintype.card n - A.rank) else 0 := by
  split_ifs with hc
  · obtain ⟨x₀, hx₀⟩ := hc
    rw [Matrix.mulVecLin_apply] at hx₀
    let e : {x : n → K // A *ᵥ x = c} ≃ LinearMap.ker A.mulVecLin :=
      { toFun := fun x => ⟨x.1 - x₀, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, x.2, hx₀, sub_self]⟩
        invFun := fun z => ⟨z.1 + x₀, by
          have hz := LinearMap.mem_ker.1 z.2
          rw [Matrix.mulVecLin_apply] at hz
          rw [Matrix.mulVec_add, hz, hx₀, zero_add]⟩
        left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
        right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K)]
    congr 1
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    unfold Matrix.rank
    omega
  · have : IsEmpty {x : n → K // A *ᵥ x = c} :=
      ⟨fun x => hc ⟨x.1, by rw [Matrix.mulVecLin_apply]; exact x.2⟩⟩
    exact Nat.card_of_isEmpty

/-- Augmented matrix `[A | c]`, with the extra column indexed by `none`. -/
def aug {R : Type*} (A : Matrix m n R) (c : m → R) : Matrix m (Option n) R :=
  Matrix.of fun i o => o.elim (c i) (A i)

lemma aug_mulVec [Fintype n] {R : Type*} [CommRing R] (A : Matrix m n R) (c : m → R)
    (w : Option n → R) : aug A c *ᵥ w = w none • c + A *ᵥ fun k => w (some k) := by
  funext i
  simp [aug, Matrix.mulVec, dotProduct, Fintype.sum_option, mul_comm]

lemma aug_map {R S : Type*} (A : Matrix m n R) (c : m → R) (f : R → S) :
    (aug A c).map f = aug (A.map f) (f ∘ c) := by
  ext i o
  cases o <;> rfl

theorem mem_range_iff_rank_aug [Fintype n] {K : Type*} [Field K] (A : Matrix m n K)
    (c : m → K) : c ∈ LinearMap.range A.mulVecLin ↔ (aug A c).rank = A.rank := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range (aug A c).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun o => o.elim 0 v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, aug_mulVec]
    simp
  constructor
  · rintro ⟨v₀, hv₀⟩
    rw [Matrix.mulVecLin_apply] at hv₀
    have hge : LinearMap.range (aug A c).mulVecLin ≤ LinearMap.range A.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      refine ⟨w none • v₀ + fun k => w (some k), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, aug_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, hv₀]
    unfold Matrix.rank
    rw [le_antisymm hge hle]
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq hle h.symm
    have hc : c ∈ LinearMap.range (aug A c).mulVecLin := by
      refine ⟨fun o => o.elim 1 0, ?_⟩
      rw [Matrix.mulVecLin_apply, aug_mulVec]
      simp only [Option.elim, one_smul]
      exact (congrArg (c + ·) (Matrix.mulVec_zero A)).trans (add_zero c)
    rw [heq]
    exact hc

lemma mat_ext_of_mulVec [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    {A A' : Matrix m n K} (h : ∀ v, A *ᵥ v = A' *ᵥ v) : A = A' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

theorem exists_factor [Fintype m] [Fintype n] (A : Matrix m n ℚ) :
    ∃ (B : Matrix m (Fin A.rank) ℚ) (X : Matrix (Fin A.rank) m ℚ) (Y : Matrix n (Fin A.rank) ℚ),
      X * B = 1 ∧ A * Y = B ∧ B * (X * A) = A := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℚ R := Module.finBasisOfFinrankEq ℚ R rfl
  let B : Matrix m (Fin A.rank) ℚ := Matrix.of fun i k => (b k : m → ℚ) i
  have hB : ∀ c : Fin A.rank → ℚ, B *ᵥ c = ((∑ k, c k • b k : R) : m → ℚ) := by
    intro c
    funext i
    simp [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [Matrix.mulVecLin_apply, hB] at hc
    have h0 : (∑ k, c k • b k : R) = 0 := (Submodule.coe_eq_zero).1 hc
    funext k
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c h0 k
  obtain ⟨g, hg⟩ := B.mulVecLin.exists_leftInverse_of_injective hinj
  have hy : ∀ k, ∃ y : n → ℚ, A *ᵥ y = (b k : m → ℚ) := fun k => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (b k).2
    exact ⟨y, by rw [← Matrix.mulVecLin_apply]; exact hy⟩
  choose y hy using hy
  have hXB : LinearMap.toMatrix' g * B = 1 := by
    refine mat_ext_of_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVecLin_apply, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
  refine ⟨B, LinearMap.toMatrix' g, Matrix.of fun j k => y k j, hXB, ?_, ?_⟩
  · ext i k
    rw [Matrix.mul_apply]
    have h := congrFun (hy k) i
    simp only [Matrix.mulVec, dotProduct] at h
    simpa [B] using h
  · refine mat_ext_of_mulVec fun v => ?_
    have hmem : A *ᵥ v ∈ R := LinearMap.mem_range.2 ⟨v, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, A *ᵥ v = B *ᵥ r :=
      ⟨b.repr ⟨_, hmem⟩, by rw [hB, b.sum_repr]⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_mulVec r _ B, hXB,
      Matrix.one_mulVec]

theorem clear_den {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ B' : Matrix α β ℤ, B'.map (Int.castRingHom ℚ) = (d : ℚ) • B := by
  refine ⟨∏ ij : α × β, (B ij.1 ij.2).den,
    Finset.prod_pos fun ij _ => Nat.pos_of_ne_zero (B ij.1 ij.2).den_nz, ?_⟩
  refine ⟨Matrix.of fun i j =>
    (∏ ij ∈ Finset.univ.erase (i, j), ((B ij.1 ij.2).den : ℤ)) * (B i j).num, ?_⟩
  ext i j
  have h := Finset.prod_erase_mul Finset.univ (fun ij : α × β => ((B ij.1 ij.2).den : ℚ))
    (Finset.mem_univ (i, j))
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast,
    Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
  rw [← h, mul_assoc, mul_comm ((B i j).den : ℚ), Rat.mul_den_eq_num]

lemma map_eq_smul {K : Type*} [Field K] {a b c : Type*} [Fintype b] {P : Matrix a b ℤ}
    {Q : Matrix b c ℤ} {R : Matrix a c ℤ} {D : ℕ} (h : P * Q = (D : ℤ) • R) :
    P.map (Int.castRingHom K) * Q.map (Int.castRingHom K) = (D : K) • R.map (Int.castRingHom K) := by
  rw [← Matrix.map_mul, h]
  ext i j
  simp

theorem rank_map_eq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K], (N : K) ≠ 0 →
      (A.map (Int.castRingHom K)).rank = (A.map (Int.castRingHom ℚ)).rank := by
  obtain ⟨B, X, Y, hXB, hAY, hBXA⟩ := exists_factor (A.map (Int.castRingHom ℚ))
  obtain ⟨dB, hdB, B', hB'⟩ := clear_den B
  obtain ⟨dX, hdX, X', hX'⟩ := clear_den X
  obtain ⟨dY, hdY, Y', hY'⟩ := clear_den Y
  have I1 : B' * (X' * A) = (((dB * dX : ℕ) : ℤ)) • A := by
    apply Matrix.map_injective (f := ⇑(Int.castRingHom ℚ)) Int.cast_injective
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, hB', hX']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBXA]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast, Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul]
    ring
  have I2 : X' * (A * Y') = (((dX * dY : ℕ) : ℤ)) • (1 : Matrix (Fin _) (Fin _) ℤ) := by
    apply Matrix.map_injective (f := ⇑(Int.castRingHom ℚ)) Int.cast_injective
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, hX', hY']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAY, hXB]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_one]
      ring
    · simp only [eq_intCast, mul_zero, Int.cast_zero]
  refine ⟨dB * dX * dY, by positivity, fun K _ hN => ?_⟩
  have hD : ((dB * dX : ℕ) : K) ≠ 0 := by
    intro h0; apply hN; push_cast at h0 ⊢; rw [h0, zero_mul]
  have hE : ((dX * dY : ℕ) : K) ≠ 0 := by
    intro h0; apply hN; push_cast at h0 ⊢; rw [mul_assoc, h0, mul_zero]
  have k1 := map_eq_smul (K := K) I1
  have k2 := map_eq_smul (K := K) I2
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at k2
  apply le_antisymm
  · have hA : A.map (Int.castRingHom K) = B'.map (Int.castRingHom K) *
        (((dB * dX : ℕ) : K)⁻¹ • (X' * A).map (Int.castRingHom K)) := by
      rw [Matrix.mul_smul, k1, smul_smul, inv_mul_cancel₀ hD, one_smul]
    rw [hA]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le)
  · have h1 : (1 : Matrix (Fin _) (Fin _) K) =
        (((dX * dY : ℕ) : K)⁻¹ • X'.map (Int.castRingHom K)) *
          (A * Y').map (Int.castRingHom K) := by
      rw [Matrix.smul_mul, k2, smul_smul, inv_mul_cancel₀ hE, one_smul]
    calc (A.map (Int.castRingHom ℚ)).rank = (1 : Matrix (Fin _) (Fin _) K).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ ≤ ((A * Y').map (Int.castRingHom K)).rank := by
          rw [h1]; exact Matrix.rank_mul_le_right _ _
      _ ≤ (A.map (Int.castRingHom K)).rank := by
          rw [Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _

end LinearAlgebra

lemma mulVec_coeffMat {K : Type*} [CommRing K] (S : Finset (AffineHyperplane ℓ))
    (x : Fin ℓ → K) (H : S) :
    ((coeffMat S).map (Int.castRingHom K) *ᵥ x) H = evalH H.1 x := by
  simp [coeffMat, Matrix.mulVec, dotProduct, evalH]

open Classical in
theorem count_subsystem (S : Finset (AffineHyperplane ℓ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [Finite K], (N : K) ≠ 0 →
      Nat.card {x : Fin ℓ → K // ∀ H ∈ S, evalH H x = (H.2 : K)} =
        if ConsistentQ S then Nat.card K ^ (ℓ - rankQ S) else 0 := by
  obtain ⟨N₁, hN₁, h₁⟩ := rank_map_eq (coeffMat S)
  obtain ⟨N₂, hN₂, h₂⟩ := rank_map_eq (aug (coeffMat S) fun H : S => H.1.2)
  refine ⟨N₁ * N₂, by positivity, fun K _ _ hN => ?_⟩
  have hK1 : (N₁ : K) ≠ 0 := fun h0 => hN (by push_cast; rw [h0, zero_mul])
  have hK2 : (N₂ : K) ≠ 0 := fun h0 => hN (by push_cast; rw [h0, mul_zero])
  set AK := (coeffMat S).map (Int.castRingHom K)
  set cK : S → K := fun H => (H.1.2 : K)
  have hsys : ∀ x : Fin ℓ → K, (∀ H ∈ S, evalH H x = (H.2 : K)) ↔ AK *ᵥ x = cK := by
    intro x
    constructor
    · intro h
      funext H
      rw [mulVec_coeffMat]
      exact h H.1 H.2
    · intro h H hH
      have := congrFun h ⟨H, hH⟩
      rw [mulVec_coeffMat] at this
      exact this
  rw [Nat.card_congr (Equiv.subtypeEquivRight hsys), card_solutions, Fintype.card_fin]
  have hrank : AK.rank = rankQ S := h₁ K hK1
  have haugK : aug AK cK = (aug (coeffMat S) fun H : S => H.1.2).map (Int.castRingHom K) := by
    rw [aug_map]; rfl
  have haugQ : aug ((coeffMat S).map (Int.castRingHom ℚ)) (fun H : S => (H.1.2 : ℚ)) =
      (aug (coeffMat S) fun H : S => H.1.2).map (Int.castRingHom ℚ) := by
    rw [aug_map]; rfl
  have hcons : cK ∈ LinearMap.range AK.mulVecLin ↔ ConsistentQ S := by
    rw [mem_range_iff_rank_aug, haugK, h₂ K hK2, hrank, rankQ, ← haugQ,
      ← mem_range_iff_rank_aug]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, fun H hH => ?_⟩
      have := congrFun hx ⟨H, hH⟩
      rw [Matrix.mulVecLin_apply, mulVec_coeffMat] at this
      exact this
    · rintro ⟨x, hx⟩
      refine ⟨x, funext fun H => ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_coeffMat]
      exact hx H.1 H.2
  rw [hrank]
  by_cases h : ConsistentQ S
  · rw [if_pos (hcons.2 h), if_pos h]
  · rw [if_neg (mt hcons.1 h), if_neg h]

/-- **Finite field method** (Athanasiadis): for every finite set of integer affine hyperplanes,
the complement count over `ZMod p` equals `χ_𝒜(p)` for all large primes `p`. -/
theorem finite_field_method (𝒜 : Finset (AffineHyperplane ℓ)) :
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (Nat.card {x : Fin ℓ → ZMod p // inCompl 𝒜 x} : ℤ) = (charPoly 𝒜).eval (p : ℤ) := by
  classical
  choose N hNpos hN using fun S : Finset (AffineHyperplane ℓ) => count_subsystem S
  refine ⟨∑ S ∈ 𝒜.powerset, N S + 1, fun p hp hP => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hNp : ∀ S ∈ 𝒜.powerset, (N S : ZMod p) ≠ 0 := by
    intro S hS h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 := Nat.le_of_dvd (hNpos S) h0
    have h2 : N S ≤ ∑ S ∈ 𝒜.powerset, N S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hS
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_IE univ 𝒜 (fun _ => True) (fun H x => evalH H x = (H.2 : ZMod p))
      (fun x => inCompl 𝒜 x) (fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩),
    filter_true_of_mem (fun _ _ => trivial)]
  unfold charPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hc := hN S (ZMod p) (hNp S hS)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_zmod] at hc
  rw [hc]
  split_ifs <;> simp

/-! ## Part 1: integer model of `(ℤ/qℤ)^ℓ` with `q = 2m + 1` -/

section ZModInt

variable {m : ℕ}

lemma zmod_cast_eq_cast_iff {a b : ℤ} (ha : -(m : ℤ) ≤ a ∧ a ≤ m) (hb : -(m : ℤ) ≤ b ∧ b ≤ m) :
    ((a : ZMod (2 * m + 1)) = (b : ZMod (2 * m + 1))) ↔ a = b := by
  constructor
  · intro h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · rintro rfl; rfl

lemma valMinAbs_bound (x : ZMod (2 * m + 1)) : -(m : ℤ) ≤ x.valMinAbs ∧ x.valMinAbs ≤ m := by
  have h := x.valMinAbs_mem_Ioc
  simp only [Set.mem_Ioc] at h
  push_cast at h
  omega

lemma valMinAbs_intCast_of_bound {a : ℤ} (ha : -(m : ℤ) ≤ a ∧ a ≤ m) :
    ((a : ZMod (2 * m + 1))).valMinAbs = a := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc]
  push_cast
  omega

lemma zmod_eq_intCast_iff (a : ZMod (2 * m + 1)) {w : ℤ} (hw : -(m : ℤ) ≤ w ∧ w ≤ m) :
    a = (w : ZMod (2 * m + 1)) ↔ a.valMinAbs = w := by
  conv_lhs => rw [← ZMod.coe_valMinAbs a]
  exact zmod_cast_eq_cast_iff (valMinAbs_bound a) hw

lemma zmod_eq_one_iff (a : ZMod (2 * m + 1)) (hm : 1 ≤ m) : a = 1 ↔ a.valMinAbs = 1 := by
  have h := zmod_eq_intCast_iff a (w := 1) ⟨by omega, by omega⟩
  rw [Int.cast_one] at h
  exact h

lemma zmod_add_eq_zero_iff (a b : ZMod (2 * m + 1)) :
    a + b = 0 ↔ a.valMinAbs = -b.valMinAbs := by
  have hb := valMinAbs_bound b
  rw [add_eq_zero_iff_eq_neg]
  conv_lhs => rw [← ZMod.coe_valMinAbs b]
  rw [← Int.cast_neg]
  exact zmod_eq_intCast_iff a ⟨by omega, by omega⟩

lemma zmod_sub_eq_zero_iff (a b : ZMod (2 * m + 1)) : a - b = 0 ↔ a.valMinAbs = b.valMinAbs := by
  rw [sub_eq_zero]
  conv_lhs => rw [← ZMod.coe_valMinAbs b]
  exact zmod_eq_intCast_iff a (valMinAbs_bound b)

lemma zmod_sub_eq_one_iff (a b : ZMod (2 * m + 1))
    (h : a.valMinAbs.natAbs ≠ b.valMinAbs.natAbs) :
    a - b = 1 ↔ a.valMinAbs = b.valMinAbs + 1 := by
  have ha := valMinAbs_bound a
  have hb := valMinAbs_bound b
  rw [sub_eq_iff_eq_add']
  conv_lhs => rw [← ZMod.coe_valMinAbs a, ← ZMod.coe_valMinAbs b]
  rw [show ((b.valMinAbs : ℤ) : ZMod (2 * m + 1)) + 1 = ((b.valMinAbs + 1 : ℤ) : ZMod (2 * m + 1))
    by push_cast; ring]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro hd
    by_cases hz : b.valMinAbs + 1 - a.valMinAbs = 2 * m + 1
    · exfalso; apply h; omega
    · have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  · intro he
    rw [he, sub_self]
    exact dvd_zero _

/-- Integer coordinates `y_i = valMinAbs (x_i)`, with an extra coordinate `y_ℓ = 0`. -/
def toInt (x : Fin ℓ → ZMod (2 * m + 1)) : Fin (ℓ + 1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (fun i => (x i).valMinAbs) 0

@[simp] lemma toInt_castSucc (x : Fin ℓ → ZMod (2 * m + 1)) (i : Fin ℓ) :
    toInt x i.castSucc = (x i).valMinAbs := by
  simp [toInt]

@[simp] lemma toInt_last (x : Fin ℓ → ZMod (2 * m + 1)) : toInt x (Fin.last ℓ) = 0 := by
  simp [toInt]

/-- The box `[-M, M]^(n+1)` of integer vectors. -/
noncomputable def box (M n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(M : ℤ)) M

/-- The box with last coordinate `0`. -/
noncomputable def boxY (M n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (box M n).filter fun y => y (Fin.last n) = 0

lemma mem_box {M n : ℕ} {y : Fin (n + 1) → ℤ} :
    y ∈ box M n ↔ ∀ v, -(M : ℤ) ≤ y v ∧ y v ≤ M := by
  simp only [box, Fintype.mem_piFinset, mem_Icc]

lemma mem_boxY {M n : ℕ} {y : Fin (n + 1) → ℤ} :
    y ∈ boxY M n ↔ (∀ v, -(M : ℤ) ≤ y v ∧ y v ≤ M) ∧ y (Fin.last n) = 0 := by
  rw [boxY, mem_filter, mem_box]

theorem card_transfer {P : (Fin ℓ → ZMod (2 * m + 1)) → Prop} [DecidablePred P]
    {Q : (Fin (ℓ + 1) → ℤ) → Prop} [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q (toInt x)) :
    Fintype.card {x // P x} = ((boxY m ℓ).filter Q).card := by
  rw [Fintype.card_subtype]
  have hback : ∀ y ∈ boxY m ℓ,
      toInt (fun i => ((y i.castSucc : ℤ) : ZMod (2 * m + 1))) = y := by
    intro y hy
    rw [mem_boxY] at hy
    funext v
    induction v using Fin.lastCases with
    | last => rw [toInt_last, hy.2]
    | cast i => rw [toInt_castSucc, valMinAbs_intCast_of_bound (hy.1 _)]
  refine Finset.card_nbij' toInt (fun y i => ((y i.castSucc : ℤ) : ZMod (2 * m + 1)))
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_filter] at hx
    rw [Finset.mem_coe, mem_filter, mem_boxY]
    refine ⟨⟨fun v => ?_, toInt_last x⟩, (hPQ x).1 hx.2⟩
    induction v using Fin.lastCases with
    | last => rw [toInt_last]; omega
    | cast i => rw [toInt_castSucc]; exact valMinAbs_bound _
  · intro y hy
    rw [Finset.mem_coe, mem_filter] at hy
    rw [Finset.mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [hPQ, hback y hy.1]
    exact hy.2
  · intro x _
    funext i
    simp [ZMod.coe_valMinAbs]
  · intro y hy
    rw [Finset.mem_coe, mem_filter] at hy
    exact hback y hy.1

end ZModInt

/-! ## Coxeter complement in integer coordinates -/

/-- All `|y_v|` are pairwise distinct. -/
abbrev CoxZ {n : ℕ} (y : Fin (n + 1) → ℤ) : Prop :=
  ∀ u v, u ≠ v → (y u).natAbs ≠ (y v).natAbs

/-- The Shi hyperplane of a board cell, in integer coordinates. -/
abbrev hitS (c : Fin ℓ × Fin (ℓ + 1)) (y : Fin (ℓ + 1) → ℤ) : Prop :=
  y c.1.castSucc = y c.2 + 1

/-- The Ish hyperplane of a board cell, in integer coordinates. -/
abbrev hitI (c : Fin ℓ × Fin (ℓ + 1)) (y : Fin (ℓ + 1) → ℤ) : Prop :=
  y c.1.castSucc = (ℓ : ℤ) + 1 - (c.2 : ℕ)

@[simp] lemma evalH_unitVec {R : Type*} [CommRing R] (i : Fin ℓ) (c : ℤ) (x : Fin ℓ → R) :
    evalH (unitVec i, c) x = x i := by
  simp [evalH, unitVec]

@[simp] lemma evalH_add {R : Type*} [CommRing R] (a b : Fin ℓ → ℤ) (c : ℤ) (x : Fin ℓ → R) :
    evalH (a + b, c) x = evalH (a, c) x + evalH (b, c) x := by
  simp [evalH, add_mul, Finset.sum_add_distrib]

@[simp] lemma evalH_sub {R : Type*} [CommRing R] (a b : Fin ℓ → ℤ) (c : ℤ) (x : Fin ℓ → R) :
    evalH (a - b, c) x = evalH (a, c) x - evalH (b, c) x := by
  simp [evalH, sub_mul, Finset.sum_sub_distrib]

lemma forall_coxArr {R : Type*} [CommRing R] (x : Fin ℓ → R) :
    (∀ H ∈ coxArr ℓ, evalH H x ≠ (H.2 : R)) ↔
      (∀ i, x i ≠ 0) ∧ (∀ i j : Fin ℓ, i < j → x i + x j ≠ 0) ∧
        (∀ i j : Fin ℓ, i < j → x i - x j ≠ 0) := by
  simp only [coxArr, forall_mem_union, forall_mem_image, mem_univ, mem_filter, true_and,
    forall_const, Prod.forall, evalH_unitVec, evalH_add, evalH_sub, Int.cast_zero, and_assoc]

section CoxInt

variable {m : ℕ}

lemma coxZ_toInt_iff (x : Fin ℓ → ZMod (2 * m + 1)) :
    CoxZ (toInt x) ↔ (∀ i, (x i).valMinAbs ≠ 0) ∧
      ∀ i j, i ≠ j → (x i).valMinAbs.natAbs ≠ (x j).valMinAbs.natAbs := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := h i.castSucc (Fin.last ℓ) (Fin.castSucc_lt_last i).ne
      rw [toInt_castSucc, toInt_last] at this
      omega
    · have := h i.castSucc j.castSucc (fun h' => hij (Fin.castSucc_injective _ h'))
      rwa [toInt_castSucc, toInt_castSucc] at this
  · rintro ⟨h0, hne⟩ u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => exact absurd rfl huv
      | cast j =>
        rw [toInt_last, toInt_castSucc]
        have := h0 j
        omega
    | cast i =>
      induction v using Fin.lastCases with
      | last =>
        rw [toInt_last, toInt_castSucc]
        have := h0 i
        omega
      | cast j =>
        rw [toInt_castSucc, toInt_castSucc]
        exact hne i j (fun h' => huv (by rw [h']))

lemma cox_iff (x : Fin ℓ → ZMod (2 * m + 1)) :
    (∀ H ∈ coxArr ℓ, evalH H x ≠ (H.2 : ZMod (2 * m + 1))) ↔ CoxZ (toInt x) := by
  rw [forall_coxArr, coxZ_toInt_iff]
  have e0 : ∀ i, x i ≠ 0 ↔ (x i).valMinAbs ≠ 0 := fun i =>
    not_congr (ZMod.valMinAbs_eq_zero (x i)).symm
  have key : ∀ i j, (x i + x j ≠ 0 ∧ x i - x j ≠ 0) ↔
      (x i).valMinAbs.natAbs ≠ (x j).valMinAbs.natAbs := by
    intro i j
    simp only [Ne, zmod_add_eq_zero_iff, zmod_sub_eq_zero_iff]
    omega
  constructor
  · rintro ⟨h0, hadd, hsub⟩
    refine ⟨fun i => (e0 i).1 (h0 i), fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact (key i j).1 ⟨hadd i j h, hsub i j h⟩
    · exact fun he => (key j i).1 ⟨hadd j i h, hsub j i h⟩ he.symm
  · rintro ⟨h0, hne⟩
    refine ⟨fun i => (e0 i).2 (h0 i), fun i j h => ((key i j).2 (hne i j h.ne)).1,
      fun i j h => ((key i j).2 (hne i j h.ne)).2⟩

theorem inS_iff (G : Digraph ℓ) (x : Fin ℓ → ZMod (2 * m + 1)) (hlm : ℓ ≤ m) :
    inS G x ↔ CoxZ (toInt x) ∧ ∀ c ∈ board G, ¬ hitS c (toInt x) := by
  have hS : inS G x ↔ (∀ H ∈ coxArr ℓ, evalH H x ≠ (H.2 : ZMod (2 * m + 1))) ∧
      (∀ i ∈ G.L, x i ≠ 1) ∧ (∀ e ∈ G.E, x e.1 - x e.2 ≠ 1) := by
    simp only [inS, inCompl, shiArr, forall_mem_union, forall_mem_image, evalH_unitVec,
      evalH_sub, Int.cast_one, and_assoc]
  have hB : (∀ c ∈ board G, ¬ hitS c (toInt x)) ↔
      (∀ i ∈ G.L, ¬ (x i).valMinAbs = 1) ∧
        (∀ e ∈ G.E, ¬ (x e.1).valMinAbs = (x e.2).valMinAbs + 1) := by
    simp only [board, forall_mem_union, forall_mem_image, hitS, toInt_castSucc, toInt_last,
      zero_add]
    exact and_comm
  rw [hS, hB, cox_iff]
  have hm1 : ∀ i : Fin ℓ, 1 ≤ m := fun i => by have := i.isLt; omega
  constructor
  · rintro ⟨hc, hL, hE⟩
    refine ⟨hc, fun i hi h => hL i hi ((zmod_eq_one_iff _ (hm1 i)).2 h),
      fun e he h => hE e he ?_⟩
    have hne : e.1.castSucc ≠ e.2.castSucc :=
      fun h' => (G.lt_of_mem e he).ne (Fin.castSucc_injective _ h')
    have := hc _ _ hne
    rw [toInt_castSucc, toInt_castSucc] at this
    exact (zmod_sub_eq_one_iff _ _ this).2 h
  · rintro ⟨hc, hL, hE⟩
    refine ⟨hc, fun i hi h => hL i hi ((zmod_eq_one_iff _ (hm1 i)).1 h),
      fun e he h => hE e he ?_⟩
    have hne : e.1.castSucc ≠ e.2.castSucc :=
      fun h' => (G.lt_of_mem e he).ne (Fin.castSucc_injective _ h')
    have := hc _ _ hne
    rw [toInt_castSucc, toInt_castSucc] at this
    exact (zmod_sub_eq_one_iff _ _ this).1 h

theorem inI_iff (G : Digraph ℓ) (x : Fin ℓ → ZMod (2 * m + 1)) (hlm : ℓ ≤ m) :
    inI G x ↔ CoxZ (toInt x) ∧ ∀ c ∈ board G, ¬ hitI c (toInt x) := by
  have hS : inI G x ↔ (∀ H ∈ coxArr ℓ, evalH H x ≠ (H.2 : ZMod (2 * m + 1))) ∧
      (∀ i ∈ G.L, x i ≠ 1) ∧
        (∀ e ∈ G.E, x e.1 ≠ (((ℓ : ℤ) + 1 - (e.2 : ℕ) : ℤ) : ZMod (2 * m + 1))) := by
    simp only [inI, inCompl, ishArr, forall_mem_union, forall_mem_image, evalH_unitVec,
      Int.cast_one, and_assoc]
  have hB : (∀ c ∈ board G, ¬ hitI c (toInt x)) ↔
      (∀ i ∈ G.L, ¬ (x i).valMinAbs = 1) ∧
        (∀ e ∈ G.E, ¬ (x e.1).valMinAbs = (ℓ : ℤ) + 1 - (e.2 : ℕ)) := by
    simp only [board, forall_mem_union, forall_mem_image, hitI, toInt_castSucc, Fin.val_castSucc,
      Fin.val_last, add_sub_cancel_left]
    exact and_comm
  rw [hS, hB, cox_iff]
  have hm1 : ∀ i : Fin ℓ, 1 ≤ m := fun i => by have := i.isLt; omega
  have hw : ∀ e ∈ G.E, -(m : ℤ) ≤ (ℓ : ℤ) + 1 - (e.2 : ℕ) ∧ (ℓ : ℤ) + 1 - (e.2 : ℕ) ≤ m := by
    intro e he
    have h1 := G.lt_of_mem e he
    have h2 := e.2.isLt
    rw [Fin.lt_def] at h1
    omega
  constructor
  · rintro ⟨hc, hL, hE⟩
    exact ⟨hc, fun i hi h => hL i hi ((zmod_eq_one_iff _ (hm1 i)).2 h),
      fun e he h => hE e he ((zmod_eq_intCast_iff _ (hw e he)).2 h)⟩
  · rintro ⟨hc, hL, hE⟩
    exact ⟨hc, fun i hi h => hL i hi ((zmod_eq_one_iff _ (hm1 i)).1 h),
      fun e he h => hE e he ((zmod_eq_intCast_iff _ (hw e he)).1 h)⟩

end CoxInt

/-! ## Ish side: coordinates with prescribed values -/

section Ish

variable {n : ℕ}

/-- Points of `[-M, M]^(n+1)` with distinct `|y_v|` that extend the prescription `P`. -/
noncomputable def ExtCfg (M n : ℕ) (P : Finset (Fin (n + 1) × ℤ)) : Finset (Fin (n + 1) → ℤ) :=
  (box M n).filter fun y => CoxZ y ∧ ∀ pr ∈ P, y pr.1 = pr.2

lemma mem_ExtCfg {M : ℕ} {P : Finset (Fin (n + 1) × ℤ)} {y : Fin (n + 1) → ℤ} :
    y ∈ ExtCfg M n P ↔ (∀ v, -(M : ℤ) ≤ y v ∧ y v ≤ M) ∧ CoxZ y ∧ ∀ pr ∈ P, y pr.1 = pr.2 := by
  rw [ExtCfg, mem_filter, mem_box]

/-- A prescription: `y_last = 0`, values in `[-M, M]`, distinct vertices and distinct `|value|`. -/
structure ValidPre (M : ℕ) (P : Finset (Fin (n + 1) × ℤ)) : Prop where
  last_mem : (Fin.last n, (0 : ℤ)) ∈ P
  bound : ∀ pr ∈ P, -(M : ℤ) ≤ pr.2 ∧ pr.2 ≤ M
  inj : ∀ a ∈ P, ∀ b ∈ P, (a.1 = b.1 ∨ a.2.natAbs = b.2.natAbs) → a = b

lemma card_valid (M : ℕ) (A : Finset ℕ) (hA : A ⊆ range (M + 1)) (h0 : 0 ∈ A) :
    ((Icc (-(M : ℤ)) M).filter fun w => w.natAbs ∉ A).card = 2 * (M + 1 - A.card) := by
  rw [card_eq_sum_card_fiberwise (f := fun w : ℤ => w.natAbs)
    (s := (Icc (-(M : ℤ)) M).filter fun w => w.natAbs ∉ A) (t := range (M + 1) \ A)]
  · have h2 : ∀ c ∈ range (M + 1) \ A,
        (((Icc (-(M : ℤ)) M).filter fun w => w.natAbs ∉ A).filter
          fun w => w.natAbs = c).card = 2 := by
      intro c hc
      simp only [mem_sdiff, mem_range] at hc
      have hc0 : c ≠ 0 := fun h => hc.2 (h ▸ h0)
      rw [show (((Icc (-(M : ℤ)) M).filter fun w => w.natAbs ∉ A).filter
          fun w => w.natAbs = c) = {(c : ℤ), -(c : ℤ)} by
        ext w
        simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨_, _⟩, h⟩
          omega
        · rintro (rfl | rfl)
          · exact ⟨⟨⟨by omega, by omega⟩, by simpa using hc.2⟩, by simp⟩
          · exact ⟨⟨⟨by omega, by omega⟩, by simpa using hc.2⟩, by simp⟩]
      exact card_pair_eq_two_iff.2 (by omega)
    rw [sum_congr rfl h2, sum_const, card_sdiff_of_subset hA, card_range, smul_eq_mul, mul_comm]
  · intro w hw
    simp only [Finset.mem_coe, mem_filter, mem_Icc] at hw
    simp only [Finset.mem_coe, mem_sdiff, mem_range]
    exact ⟨by omega, hw.2⟩

lemma validPre_insert {M : ℕ} {P : Finset (Fin (n + 1) × ℤ)} (hV : ValidPre M P)
    {i : Fin (n + 1)} (hi : ∀ pr ∈ P, pr.1 ≠ i) {w : ℤ} (hw : -(M : ℤ) ≤ w ∧ w ≤ M)
    (hwv : ∀ pr ∈ P, w.natAbs ≠ pr.2.natAbs) : ValidPre M (insert (i, w) P) where
  last_mem := mem_insert_of_mem hV.last_mem
  bound := by
    intro pr hpr
    rcases mem_insert.1 hpr with rfl | hpr
    · exact hw
    · exact hV.bound pr hpr
  inj := by
    intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · rfl
    · exfalso
      rcases hab with h | h
      · exact hi b hb h.symm
      · exact hwv b hb h
    · exfalso
      rcases hab with h | h
      · exact hi a ha h
      · exact hwv a ha h.symm
    · exact hV.inj a ha b hb hab

theorem card_ExtCfg (M : ℕ) : ∀ (k : ℕ) (P : Finset (Fin (n + 1) × ℤ)), P.card + k = n + 1 →
    ValidPre M P → (ExtCfg M n P).card = ∏ s ∈ Ico (P.card - 1) n, 2 * (M - s) := by
  intro k
  induction k with
  | zero =>
    intro P hP hV
    have hsurj : ∀ v, ∃ pr ∈ P, pr.1 = v := by
      have himg : P.image Prod.fst = univ := by
        refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
        rw [card_image_of_injOn (fun a ha b hb hab => hV.inj a ha b hb (Or.inl hab)), card_univ,
          Fintype.card_fin]
        omega
      intro v
      have hv : v ∈ P.image Prod.fst := himg ▸ mem_univ v
      obtain ⟨pr, hpr, he⟩ := mem_image.1 hv
      exact ⟨pr, hpr, he⟩
    choose f hfP hf1 using hsurj
    have hcard : P.card - 1 = n := by omega
    rw [hcard, Finset.Ico_self, Finset.prod_empty, Finset.card_eq_one]
    refine ⟨fun v => (f v).2, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · rw [mem_ExtCfg]
      refine ⟨fun v => hV.bound _ (hfP v), fun u v huv h => ?_, fun pr hpr => ?_⟩
      · have := hV.inj _ (hfP u) _ (hfP v) (Or.inr h)
        exact huv (by rw [← hf1 u, ← hf1 v, this])
      · have := hV.inj _ (hfP pr.1) _ hpr (Or.inl (hf1 pr.1))
        show (f pr.1).2 = pr.2
        rw [this]
    · intro y hy
      rw [mem_ExtCfg] at hy
      funext v
      have := hy.2.2 _ (hfP v)
      rw [hf1 v] at this
      exact this
  | succ k ih =>
    intro P hP hV
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), ∀ pr ∈ P, pr.1 ≠ i := by
      by_contra hcon
      have hsub : (univ : Finset (Fin (n + 1))) ⊆ P.image Prod.fst := fun v _ => by
        by_contra hv
        exact hcon ⟨v, fun pr hpr he => hv (mem_image.2 ⟨pr, hpr, he⟩)⟩
      have h1 := card_le_card hsub
      rw [card_univ, Fintype.card_fin] at h1
      have h2 := card_image_le (s := P) (f := Prod.fst)
      omega
    have hP1 : 1 ≤ P.card := card_pos.2 ⟨_, hV.last_mem⟩
    rw [card_eq_sum_card_fiberwise (f := fun y => y i) (s := ExtCfg M n P)
      (t := Icc (-(M : ℤ)) M) (fun y hy => by
        rw [Finset.mem_coe, mem_ExtCfg] at hy
        exact Finset.mem_coe.2 (mem_Icc.2 (hy.1 i)))]
    have hfib : ∀ w ∈ Icc (-(M : ℤ)) M, ((ExtCfg M n P).filter fun y => y i = w).card =
        if ∀ pr ∈ P, w.natAbs ≠ pr.2.natAbs then ∏ s ∈ Ico P.card n, 2 * (M - s) else 0 := by
      intro w hw
      have heq : (ExtCfg M n P).filter (fun y => y i = w) = ExtCfg M n (insert (i, w) P) := by
        ext y
        simp only [mem_filter, mem_ExtCfg, forall_mem_insert]
        tauto
      rw [heq]
      split_ifs with hwv
      · have hnotin : (i, w) ∉ P := fun h => hi _ h rfl
        have hcard : (insert (i, w) P).card = P.card + 1 := card_insert_of_notMem hnotin
        rw [ih _ (by omega) (validPre_insert hV hi (mem_Icc.1 hw) hwv), hcard,
          Nat.add_sub_cancel]
      · obtain ⟨pr, hpr, he⟩ : ∃ pr ∈ P, w.natAbs = pr.2.natAbs := by
          by_contra hcon
          exact hwv fun pr hpr he => hcon ⟨pr, hpr, he⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_ExtCfg] at hy
        obtain ⟨_, hcox, hyP⟩ := hy
        have hyi : y i = w := hyP _ (mem_insert_self _ _)
        have hyp : y pr.1 = pr.2 := hyP pr (mem_insert_of_mem hpr)
        exact hcox i pr.1 (fun h => hi pr hpr h.symm) (by rw [hyi, hyp]; exact he)
    rw [sum_congr rfl hfib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    have hA : ((Icc (-(M : ℤ)) M).filter fun w => ∀ pr ∈ P, w.natAbs ≠ pr.2.natAbs) =
        (Icc (-(M : ℤ)) M).filter fun w => w.natAbs ∉ P.image fun pr => pr.2.natAbs := by
      refine Finset.filter_congr fun w _ => ?_
      constructor
      · intro h hmem
        obtain ⟨pr, hpr, he⟩ := mem_image.1 hmem
        exact h pr hpr he.symm
      · intro h pr hpr he
        exact h (mem_image.2 ⟨pr, hpr, he.symm⟩)
    have hAcard : (P.image fun pr => pr.2.natAbs).card = P.card :=
      card_image_of_injOn (fun a ha b hb hab => hV.inj a ha b hb (Or.inr hab))
    have hAsub : (P.image fun pr => pr.2.natAbs) ⊆ range (M + 1) := by
      intro c hc
      obtain ⟨pr, hpr, rfl⟩ := mem_image.1 hc
      have := hV.bound pr hpr
      rw [mem_range]
      omega
    have hA0 : 0 ∈ P.image fun pr => pr.2.natAbs := mem_image.2 ⟨_, hV.last_mem, rfl⟩
    rw [hA, card_valid M _ hAsub hA0, hAcard,
      prod_eq_prod_Ico_succ_bot (by omega : P.card - 1 < n), show P.card - 1 + 1 = P.card by omega]
    congr 1
    omega

end Ish

/-! ## Shi side: integer blocks -/

section Shi

variable {n : ℕ}

/-- The classes `|y + s|`, `s < p`, of the integer block `[y, y + p - 1]`. -/
def blk (y : ℤ) (p : ℕ) : Finset ℕ := (range p).image fun s : ℕ => (y + (s : ℤ)).natAbs

lemma mem_blk {y : ℤ} {p c : ℕ} : c ∈ blk y p ↔ ∃ s < p, (y + s).natAbs = c := by
  simp [blk]

lemma blk_one (y : ℤ) : blk y 1 = {y.natAbs} := by
  simp [blk]

lemma blk_add (y : ℤ) (p p' : ℕ) : blk y (p + p') = blk y p ∪ blk (y + p) p' := by
  ext c
  simp only [mem_union, mem_blk]
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases h : s < p
    · exact Or.inl ⟨s, h, rfl⟩
    · refine Or.inr ⟨s - p, by omega, ?_⟩
      rw [show y + (p : ℤ) + ((s - p : ℕ) : ℤ) = y + s by omega]
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, by omega, rfl⟩
    · exact ⟨p + s, by omega, by rw [show y + ((p + s : ℕ) : ℤ) = y + p + s by push_cast; ring]⟩

lemma zero_mem_blk {p : ℕ} (hp : 1 ≤ p) : 0 ∈ blk 0 p :=
  mem_blk.2 ⟨0, by omega, by simp⟩

lemma ne_zero_of_disjoint {y : ℤ} {p p₀ : ℕ} (hp₀ : 1 ≤ p₀)
    (hd : Disjoint (blk y p) (blk 0 p₀)) : ∀ s : ℕ, s < p → y + s ≠ 0 := by
  intro s hs h0
  have h1 : 0 ∈ blk y p := mem_blk.2 ⟨s, hs, by rw [h0]; rfl⟩
  exact Finset.disjoint_left.1 hd h1 (zero_mem_blk hp₀)

lemma disjoint_inner {y : ℤ} {p p' : ℕ} (h : y = 0 ∨ ∀ s : ℕ, s < p + p' → y + s ≠ 0) :
    Disjoint (blk y p) (blk (y + p) p') := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  obtain ⟨s, hs, rfl⟩ := mem_blk.1 hc
  obtain ⟨t, ht, he⟩ := mem_blk.1 hc'
  rcases h with rfl | h
  · omega
  · have := h (-y).toNat (by omega)
    omega

/-- Block configurations: vertex `v ∈ V` carries the block `[y_v, y_v + p_v - 1] ⊆ [-M, M]`,
the last vertex has `y = 0`, blocks have pairwise disjoint classes, and each edge `(i, j) ∈ T`
places block `i` directly above block `j`. -/
noncomputable def Cfg (M : ℕ) (V : Finset (Fin (n + 1))) (p : Fin (n + 1) → ℕ)
    (T : Finset (Fin (n + 1) × Fin (n + 1))) : Finset (Fin (n + 1) → ℤ) :=
  (box M n).filter fun y => y (Fin.last n) = 0 ∧ (∀ v, v ∉ V → y v = 0) ∧
    (∀ v ∈ V, y v + p v ≤ M + 1) ∧
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (blk (y u) (p u)) (blk (y v) (p v))) ∧
    (∀ c ∈ T, y c.1 = y c.2 + p c.2)

lemma mem_Cfg {M : ℕ} {V : Finset (Fin (n + 1))} {p : Fin (n + 1) → ℕ}
    {T : Finset (Fin (n + 1) × Fin (n + 1))} {y : Fin (n + 1) → ℤ} :
    y ∈ Cfg M V p T ↔
      (∀ v, -(M : ℤ) ≤ y v ∧ y v ≤ M) ∧ y (Fin.last n) = 0 ∧ (∀ v, v ∉ V → y v = 0) ∧
      (∀ v ∈ V, y v + p v ≤ M + 1) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (blk (y u) (p u)) (blk (y v) (p v))) ∧
      (∀ c ∈ T, y c.1 = y c.2 + p c.2) := by
  rw [Cfg, mem_filter, mem_box]

/-- Block `u` of `y` contains the class `M` (it ends at `M` or starts at `-M`). -/
abbrev topAt (M : ℕ) (p : Fin (n + 1) → ℕ) (u : Fin (n + 1)) (y : Fin (n + 1) → ℤ) : Prop :=
  y u + p u = (M : ℤ) + 1 ∨ y u = -(M : ℤ)

/-- `2^r ∏_{t<r} (M + 1 - S + 1 + t)` if `S ≤ M + 1`, else `0`. -/
def cfgFormula (M S r : ℕ) : ℕ :=
  if S ≤ M + 1 then 2 ^ r * ∏ t ∈ range r, (M + 1 - S + 1 + t) else 0

/-- Invariants of a block configuration problem. -/
structure CfgHyp (V : Finset (Fin (n + 1))) (p : Fin (n + 1) → ℕ)
    (T : Finset (Fin (n + 1) × Fin (n + 1))) : Prop where
  last_mem : Fin.last n ∈ V
  pos : ∀ v ∈ V, 1 ≤ p v
  edge : ∀ c ∈ T, c.1 ∈ V ∧ c.2 ∈ V ∧ c.1 < c.2
  rook : ∀ a ∈ T, ∀ b ∈ T, (a.1 = b.1 ∨ a.2 = b.2) → a = b

lemma prod_identity (f r : ℕ) :
    ∏ t ∈ range (r + 1), (f + 1 + t) =
      ∏ t ∈ range (r + 1), (f + t) + (r + 1) * ∏ t ∈ range r, (f + 1 + t) := by
  rw [prod_range_succ, prod_range_succ' (fun t => f + t)]
  have h : ∏ t ∈ range r, (f + (t + 1)) = ∏ t ∈ range r, (f + 1 + t) :=
    prod_congr rfl fun t _ => by ring
  rw [h]
  ring

lemma formula_rec (M' S r : ℕ) :
    cfgFormula (M' + 1) S (r + 1) = cfgFormula M' S (r + 1) +
      (r + 1) * (if S ≤ M' + 2 then 2 * (2 ^ r * ∏ t ∈ range r, (M' + 2 - S + 1 + t)) else 0) := by
  unfold cfgFormula
  by_cases h : S ≤ M' + 2
  · have h0 : (if S ≤ M' + 1 then 2 ^ (r + 1) * ∏ t ∈ range (r + 1), (M' + 1 - S + 1 + t)
        else 0) = 2 ^ (r + 1) * ∏ t ∈ range (r + 1), (M' + 2 - S + t) := by
      split_ifs with h1
      · congr 1
        exact prod_congr rfl fun t _ => by omega
      · have hS : S = M' + 2 := by omega
        subst hS
        rw [prod_range_succ']
        simp
    rw [if_pos (show S ≤ M' + 1 + 1 by omega), h0, if_pos h,
      show M' + 1 + 1 - S = M' + 2 - S by omega, prod_identity]
    ring
  · rw [if_neg (show ¬ S ≤ M' + 1 + 1 by omega), if_neg (show ¬ S ≤ M' + 1 by omega), if_neg h]
    ring

/-- Contraction of an edge `(i, j)` whose source `i` is minimal. -/
theorem card_Cfg_contract (M : ℕ) {V : Finset (Fin (n + 1))} {p : Fin (n + 1) → ℕ}
    {T : Finset (Fin (n + 1) × Fin (n + 1))} (h : CfgHyp V p T) {i j : Fin (n + 1)}
    (hc : (i, j) ∈ T) (hmin : ∀ c ∈ T, i ≤ c.1) :
    (Cfg M V p T).card =
      (Cfg M (V.erase i) (Function.update p j (p j + p i)) (T.erase (i, j))).card := by
  obtain ⟨hiV, hjV, hij⟩ : i ∈ V ∧ j ∈ V ∧ i < j := h.edge _ hc
  have hil : i ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last j)).ne
  have hji : j ≠ i := hij.ne'
  have hin : ∀ c ∈ T, c.2 ≠ i := by
    intro c hc' he
    have h1 := (h.edge c hc').2.2
    have h2 := hmin c hc'
    rw [he] at h1
    exact absurd h1 (not_lt.2 h2)
  have hoth : ∀ c ∈ T.erase (i, j), c.1 ≠ i ∧ c.2 ≠ i ∧ c.2 ≠ j := by
    intro c hc'
    obtain ⟨hne, hcT⟩ := mem_erase.1 hc'
    exact ⟨fun h1 => hne (h.rook c hcT _ hc (Or.inl h1)), hin c hcT,
      fun h2 => hne (h.rook c hcT _ hc (Or.inr h2))⟩
  set p' := Function.update p j (p j + p i) with hp'
  have hp'j : p' j = p j + p i := by simp [hp']
  have hp'v : ∀ v, v ≠ j → p' v = p v := fun v hv => by simp [hp', hv]
  have hpi := h.pos i hiV
  have hpl := h.pos _ h.last_mem
  refine Finset.card_nbij' (fun y => Function.update y i 0)
    (fun y => Function.update y i (y j + p j)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_coe, mem_Cfg] at hy ⊢
    dsimp only
    obtain ⟨hbox, hlast, hoff, htop, hdisj, hT⟩ := hy
    have hTij : y i = y j + p j := hT _ hc
    refine ⟨fun v => ?_, ?_, fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_,
      fun c hc' => ?_⟩
    · by_cases hvi : v = i
      · rw [hvi]; simp
      · rw [Function.update_of_ne hvi]; exact hbox v
    · rw [Function.update_of_ne hil.symm]; exact hlast
    · by_cases hvi : v = i
      · rw [hvi]; simp
      · rw [Function.update_of_ne hvi]
        exact hoff v (fun hvV => hv (mem_erase.2 ⟨hvi, hvV⟩))
    · obtain ⟨hvi, hvV⟩ := mem_erase.1 hv
      rw [Function.update_of_ne hvi]
      by_cases hvj : v = j
      · rw [hvj, hp'j]
        have := htop i hiV
        push_cast
        omega
      · rw [hp'v v hvj]; exact htop v hvV
    · obtain ⟨hui, huV⟩ := mem_erase.1 hu
      obtain ⟨hvi, hvV⟩ := mem_erase.1 hv
      rw [Function.update_of_ne hui, Function.update_of_ne hvi]
      have key : ∀ w ∈ V, w ≠ i → w ≠ j → Disjoint (blk (y j) (p' j)) (blk (y w) (p w)) := by
        intro w hwV hwi hwj
        rw [hp'j, blk_add, ← hTij, Finset.disjoint_union_left]
        exact ⟨hdisj j hjV w hwV (Ne.symm hwj), hdisj i hiV w hwV (Ne.symm hwi)⟩
      by_cases huj : u = j
      · rw [huj] at huv ⊢
        rw [hp'v v (Ne.symm huv)]
        exact key v hvV hvi (Ne.symm huv)
      · by_cases hvj : v = j
        · rw [hvj] at huv ⊢
          rw [hp'v u huj]
          exact (key u huV hui huj).symm
        · rw [hp'v u huj, hp'v v hvj]
          exact hdisj u huV v hvV huv
    · obtain ⟨h1, h2, h3⟩ := hoth c hc'
      rw [Function.update_of_ne h1, Function.update_of_ne h2, hp'v _ h3]
      exact hT c (mem_of_mem_erase hc')
  · intro y hy
    rw [Finset.mem_coe, mem_Cfg] at hy ⊢
    dsimp only
    obtain ⟨hbox, hlast, hoff, htop, hdisj, hT⟩ := hy
    have hjV' : j ∈ V.erase i := mem_erase.2 ⟨hji, hjV⟩
    have hlV' : Fin.last n ∈ V.erase i := mem_erase.2 ⟨hil.symm, h.last_mem⟩
    have htopj := htop j hjV'
    rw [hp'j] at htopj
    have y'i : Function.update y i (y j + p j) i = y j + p j := Function.update_self _ _ _
    have y'v : ∀ v, v ≠ i → Function.update y i (y j + p j) v = y v :=
      fun v hv => Function.update_of_ne hv _ _
    have hinner : Disjoint (blk (y j) (p j)) (blk (y j + p j) (p i)) := by
      apply disjoint_inner
      by_cases hjl : j = Fin.last n
      · left; rw [hjl]; exact hlast
      · right
        have hd := hdisj j hjV' _ hlV' hjl
        rw [hlast, hp'j, hp'v _ (Ne.symm hjl)] at hd
        exact ne_zero_of_disjoint hpl hd
    let o : Fin (n + 1) → Fin (n + 1) := fun w => if w = i then j else w
    have ho_i : o i = j := if_pos rfl
    have ho_w : ∀ w, w ≠ i → o w = w := fun w hw => if_neg hw
    have hoV : ∀ w ∈ V, o w ∈ V.erase i := by
      intro w hw
      by_cases hwi : w = i
      · rw [hwi, ho_i]; exact hjV'
      · rw [ho_w w hwi]; exact mem_erase.2 ⟨hwi, hw⟩
    have hsub : ∀ w ∈ V, blk (Function.update y i (y j + p j) w) (p w) ⊆
        blk (y (o w)) (p' (o w)) := by
      intro w hw
      by_cases hwi : w = i
      · rw [hwi, ho_i, y'i, hp'j, blk_add]
        exact subset_union_right
      · rw [ho_w w hwi, y'v w hwi]
        by_cases hwj : w = j
        · rw [hwj, hp'j, blk_add]
          exact subset_union_left
        · exact le_of_eq (by rw [hp'v w hwj])
    refine ⟨fun v => ?_, ?_, fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_,
      fun c hc' => ?_⟩
    · by_cases hvi : v = i
      · rw [hvi, y'i]
        have := hbox j
        constructor <;> omega
      · rw [y'v v hvi]; exact hbox v
    · rw [y'v _ hil.symm]; exact hlast
    · have hvi : v ≠ i := fun h' => hv (h' ▸ hiV)
      rw [y'v v hvi]
      exact hoff v (fun h' => hv (mem_of_mem_erase h'))
    · by_cases hvi : v = i
      · rw [hvi, y'i]
        omega
      · rw [y'v v hvi]
        by_cases hvj : v = j
        · rw [hvj]
          push_cast at htopj
          omega
        · rw [← hp'v v hvj]; exact htop v (mem_erase.2 ⟨hvi, hv⟩)
    · by_cases ho : o u = o v
      · have huv' : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
          by_cases hui : u = i
          · by_cases hvi : v = i
            · exact absurd (hui.trans hvi.symm) huv
            · rw [hui, ho_i, ho_w v hvi] at ho
              exact Or.inl ⟨hui, ho.symm⟩
          · by_cases hvi : v = i
            · rw [hvi, ho_i, ho_w u hui] at ho
              exact Or.inr ⟨ho, hvi⟩
            · rw [ho_w u hui, ho_w v hvi] at ho
              exact absurd ho huv
        rcases huv' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · rw [hu', hv', y'i, y'v _ hji]
          exact hinner.symm
        · rw [hu', hv', y'i, y'v _ hji]
          exact hinner
      · exact Disjoint.mono (hsub u hu) (hsub v hv) (hdisj _ (hoV u hu) _ (hoV v hv) ho)
    · by_cases hc0 : c = (i, j)
      · rw [hc0]
        rw [y'i, y'v _ hji]
      · obtain ⟨h1, h2, h3⟩ := hoth c (mem_erase.2 ⟨hc0, hc'⟩)
        rw [y'v _ h1, y'v _ h2, ← hp'v _ h3]
        exact hT c (mem_erase.2 ⟨hc0, hc'⟩)
  · intro y hy
    rw [Finset.mem_coe, mem_Cfg] at hy
    have hTij : y i = y j + p j := hy.2.2.2.2.2 _ hc
    simp only [Function.update_idem, Function.update_of_ne hji]
    rw [← hTij, Function.update_eq_self]
  · intro y hy
    rw [Finset.mem_coe, mem_Cfg] at hy
    have hyi : y i = 0 := hy.2.2.1 i (fun h' => (mem_erase.1 h').1 rfl)
    simp only [Function.update_idem]
    rw [← hyi, Function.update_eq_self]

lemma sum_contract {V : Finset (Fin (n + 1))} {p : Fin (n + 1) → ℕ} {i j : Fin (n + 1)}
    (hi : i ∈ V) (hj : j ∈ V) (hji : j ≠ i) :
    ∑ v ∈ V.erase i, Function.update p j (p j + p i) v = ∑ v ∈ V, p v := by
  have hj' : j ∈ V.erase i := mem_erase.2 ⟨hji, hj⟩
  have hrest : ∑ v ∈ (V.erase i).erase j, Function.update p j (p j + p i) v =
      ∑ v ∈ (V.erase i).erase j, p v :=
    Finset.sum_congr rfl fun v hv => Function.update_of_ne (mem_erase.1 hv).1 _ _
  rw [← Finset.add_sum_erase _ _ hj', hrest, Function.update_self,
    ← Finset.add_sum_erase V p hi, ← Finset.add_sum_erase _ p hj']
  ring

lemma top_mem_blk {y : ℤ} {p M : ℕ} (hp : 1 ≤ p)
    (ht : y + p = (M : ℤ) + 1 ∨ y = -(M : ℤ)) : M ∈ blk y p := by
  rcases ht with ht | ht
  · exact mem_blk.2 ⟨p - 1, by omega, by omega⟩
  · exact mem_blk.2 ⟨0, by omega, by omega⟩

/-- In `Cfg (M'+1)`, the configurations not using class `M'+1` form `Cfg M'`. -/
lemma Cfg_unused {M' : ℕ} {V : Finset (Fin (n + 1))} {p : Fin (n + 1) → ℕ}
    (h : CfgHyp V p ∅) (hpl : p (Fin.last n) ≤ M' + 1) :
    (Cfg (M' + 1) V p ∅).filter (fun y => ¬ ∃ u ∈ V.erase (Fin.last n), topAt (M' + 1) p u y) =
      Cfg M' V p ∅ := by
  ext y
  rw [mem_filter, mem_Cfg, mem_Cfg]
  constructor
  · rintro ⟨⟨hbox, hlast, hoff, htop, hdisj, -⟩, hnot⟩
    have hW : ∀ v ∈ V, v ≠ Fin.last n →
        -(M' : ℤ) ≤ y v ∧ y v + p v ≤ M' + 1 := by
      intro v hv hvl
      have h1 : ¬ (y v + p v = ((M' + 1 : ℕ) : ℤ) + 1 ∨ y v = -((M' + 1 : ℕ) : ℤ)) :=
        fun ht => hnot ⟨v, mem_erase.2 ⟨hvl, hv⟩, ht⟩
      have h2 := htop v hv
      have h3 := hbox v
      have h4 := h.pos v hv
      push_cast at h1 h2 h3
      omega
    refine ⟨fun v => ?_, hlast, hoff, fun v hv => ?_, hdisj, by simp⟩
    · by_cases hv : v ∈ V
      · by_cases hvl : v = Fin.last n
        · rw [hvl, hlast]; omega
        · have := hW v hv hvl
          have := h.pos v hv
          omega
      · rw [hoff v hv]; omega
    · by_cases hvl : v = Fin.last n
      · rw [hvl, hlast]; omega
      · exact (hW v hv hvl).2
  · rintro ⟨hbox, hlast, hoff, htop, hdisj, -⟩
    refine ⟨⟨fun v => ?_, hlast, hoff, fun v hv => ?_, hdisj, by simp⟩, ?_⟩
    · have := hbox v; push_cast; omega
    · have := htop v hv; push_cast; omega
    · rintro ⟨u, hu, hu'⟩
      have h1 := htop u (mem_of_mem_erase hu)
      have h2 := hbox u
      rcases hu' with hu' | hu' <;> push_cast at hu' <;> omega

lemma Pc_empty {M : ℕ} {V : Finset (Fin (n + 1))} {p : Fin (n + 1) → ℕ} (h : CfgHyp V p ∅)
    {u : Fin (n + 1)} (hu : u ∈ V) (hul : u ≠ Fin.last n) (hfit : M + 1 < p u + p (Fin.last n)) :
    (Cfg M V p ∅).filter (topAt M p u) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_filter, mem_Cfg] at hy
  obtain ⟨⟨-, hlast, -, -, hdisj, -⟩, ht⟩ := hy
  have hd := hdisj u hu _ h.last_mem hul
  rw [hlast] at hd
  have hpu := h.pos u hu
  have hpl := h.pos _ h.last_mem
  rcases ht with ht | ht
  · have h1 : (y u + (((-y u).toNat : ℕ) : ℤ)).natAbs ∈ blk (y u) (p u) :=
      mem_blk.2 ⟨(-y u).toNat, by omega, rfl⟩
    have h2 : (y u + (((-y u).toNat : ℕ) : ℤ)).natAbs ∈ blk 0 (p (Fin.last n)) :=
      mem_blk.2 ⟨(y u + (((-y u).toNat : ℕ) : ℤ)).natAbs, by omega, by omega⟩
    exact Finset.disjoint_left.1 hd h1 h2
  · have h1 : (y u + ((min (p u - 1) M : ℕ) : ℤ)).natAbs ∈ blk (y u) (p u) :=
      mem_blk.2 ⟨min (p u - 1) M, by omega, rfl⟩
    have h2 : (y u + ((min (p u - 1) M : ℕ) : ℤ)).natAbs ∈ blk 0 (p (Fin.last n)) :=
      mem_blk.2 ⟨(y u + ((min (p u - 1) M : ℕ) : ℤ)).natAbs, by omega, by omega⟩
    exact Finset.disjoint_left.1 hd h1 h2

/-- Configurations whose block `u` has top class `M`: two choices of sign times the
configurations of the remaining blocks inside `[-(M - p_u), M - p_u]`. -/
lemma card_Pc {M : ℕ} {V : Finset (Fin (n + 1))} {p : Fin (n + 1) → ℕ} (h : CfgHyp V p ∅)
    {u : Fin (n + 1)} (hu : u ∈ V) (hul : u ≠ Fin.last n)
    (hfit : p u + p (Fin.last n) ≤ M + 1) :
    ((Cfg M V p ∅).filter (topAt M p u)).card = 2 * (Cfg (M - p u) (V.erase u) p ∅).card := by
  have hpu := h.pos u hu
  have hpl := h.pos _ h.last_mem
  have hM : p u ≤ M := by omega
  have hcast : ((M - p u : ℕ) : ℤ) = M - p u := by omega
  rw [show 2 * (Cfg (M - p u) (V.erase u) p ∅).card =
      ((univ : Finset Bool) ×ˢ Cfg (M - p u) (V.erase u) p ∅).card by
    rw [card_product, card_univ, Fintype.card_bool]]
  refine Finset.card_nbij' (fun y => (decide (0 < y u), Function.update y u 0))
    (fun by' => Function.update by'.2 u (if by'.1 then (M : ℤ) + 1 - p u else -(M : ℤ)))
    ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_coe, mem_filter, mem_Cfg] at hy
    obtain ⟨⟨hbox, hlast, hoff, htop, hdisj, -⟩, ht⟩ := hy
    rw [Finset.mem_coe, mem_product]
    dsimp only
    refine ⟨mem_univ _, ?_⟩
    rw [mem_Cfg]
    -- every class in `[M + 1 - p_u, M]` belongs to block `u`
    have hU : ∀ c : ℕ, M + 1 - p u ≤ c → c ≤ M → c ∈ blk (y u) (p u) := by
      intro c hc1 hc2
      rcases ht with ht | ht
      · exact mem_blk.2 ⟨c + p u - (M + 1), by omega, by omega⟩
      · exact mem_blk.2 ⟨M - c, by omega, by omega⟩
    have hA : ∀ v ∈ V, v ≠ u → -((M - p u : ℕ) : ℤ) ≤ y v ∧ y v + p v ≤ (M - p u : ℕ) + 1 := by
      intro v hv hvu
      have hd := hdisj u hu v hv (Ne.symm hvu)
      have hpv := h.pos v hv
      have hbv := hbox v
      have htv := htop v hv
      rw [hcast]
      by_cases hy0 : 0 ≤ y v
      · have hmem : (y v + ((p v - 1 : ℕ) : ℤ)).natAbs ∈ blk (y v) (p v) :=
          mem_blk.2 ⟨p v - 1, by omega, rfl⟩
        by_contra hcon
        exact Finset.disjoint_left.1 hd (hU _ (by omega) (by omega)) hmem
      · have hvl : v ≠ Fin.last n := fun h' => hy0 (by rw [h', hlast])
        have hnz : ∀ s : ℕ, s < p v → y v + s ≠ 0 := by
          have hd' := hdisj v hv _ h.last_mem hvl
          rw [hlast] at hd'
          exact ne_zero_of_disjoint hpl hd'
        have hmem : (y v + ((0 : ℕ) : ℤ)).natAbs ∈ blk (y v) (p v) :=
          mem_blk.2 ⟨0, by omega, rfl⟩
        have hlow : -((M : ℤ) - p u) ≤ y v := by
          by_contra hcon
          exact Finset.disjoint_left.1 hd (hU _ (by omega) (by omega)) hmem
        refine ⟨hlow, ?_⟩
        by_contra hcon
        exact hnz (-y v).toNat (by omega) (by omega)
    refine ⟨fun v => ?_, ?_, fun v hv => ?_, fun v hv => ?_, fun a ha b hb hab => ?_, by simp⟩
    · by_cases hvu : v = u
      · rw [hvu]; simp
      · rw [Function.update_of_ne hvu]
        by_cases hv : v ∈ V
        · have := hA v hv hvu
          have := h.pos v hv
          omega
        · rw [hoff v hv]; omega
    · rw [Function.update_of_ne hul.symm]; exact hlast
    · by_cases hvu : v = u
      · rw [hvu]; simp
      · rw [Function.update_of_ne hvu]
        exact hoff v (fun hv' => hv (mem_erase.2 ⟨hvu, hv'⟩))
    · obtain ⟨hvu, hv'⟩ := mem_erase.1 hv
      rw [Function.update_of_ne hvu]
      exact (hA v hv' hvu).2
    · obtain ⟨hau, ha'⟩ := mem_erase.1 ha
      obtain ⟨hbu, hb'⟩ := mem_erase.1 hb
      rw [Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hdisj a ha' b hb' hab
  · rintro ⟨b, y⟩ hy
    rw [Finset.mem_coe, mem_product, mem_Cfg] at hy
    dsimp only at hy
    obtain ⟨-, hbox, hlast, hoff, htop, hdisj, -⟩ := hy
    rw [Finset.mem_coe, mem_filter, mem_Cfg]
    dsimp only
    have hval : -(M : ℤ) ≤ (if b then (M : ℤ) + 1 - p u else -(M : ℤ)) ∧
        (if b then (M : ℤ) + 1 - p u else -(M : ℤ)) + p u ≤ M + 1 := by
      split_ifs <;> constructor <;> omega
    have hyu' : Function.update y u (if b then (M : ℤ) + 1 - p u else -(M : ℤ)) u =
        if b then (M : ℤ) + 1 - p u else -(M : ℤ) := Function.update_self _ _ _
    have hyv' : ∀ v, v ≠ u →
        Function.update y u (if b then (M : ℤ) + 1 - p u else -(M : ℤ)) v = y v :=
      fun v hv => Function.update_of_ne hv _ _
    -- classes of the new block `u` are `≥ M + 1 - p_u`, the others are `≤ M - p_u`
    have hhigh : ∀ c ∈ blk (if b then (M : ℤ) + 1 - p u else -(M : ℤ)) (p u),
        M + 1 - p u ≤ c := by
      intro c hc
      obtain ⟨s, hs, rfl⟩ := mem_blk.1 hc
      split_ifs <;> omega
    have hlowv : ∀ v ∈ V, v ≠ u → ∀ c ∈ blk (y v) (p v), c ≤ M - p u := by
      intro v hv hvu c hc
      obtain ⟨s, hs, rfl⟩ := mem_blk.1 hc
      have h1 := hbox v
      have h2 := htop v (mem_erase.2 ⟨hvu, hv⟩)
      rw [hcast] at h1 h2
      omega
    have hsep : ∀ v ∈ V, v ≠ u → Disjoint
        (blk (if b then (M : ℤ) + 1 - p u else -(M : ℤ)) (p u)) (blk (y v) (p v)) := by
      intro v hv hvu
      rw [Finset.disjoint_left]
      intro c hc hc'
      have := hhigh c hc
      have := hlowv v hv hvu c hc'
      omega
    refine ⟨⟨fun v => ?_, ?_, fun v hv => ?_, fun v hv => ?_, fun a ha c hc hac => ?_, by simp⟩,
      ?_⟩
    · by_cases hvu : v = u
      · rw [hvu, hyu']; constructor <;> split_ifs <;> omega
      · rw [hyv' v hvu]
        have := hbox v
        rw [hcast] at this
        omega
    · rw [hyv' _ hul.symm]; exact hlast
    · have hvu : v ≠ u := fun h' => hv (h' ▸ hu)
      rw [hyv' v hvu]
      exact hoff v (fun h' => hv (mem_of_mem_erase h'))
    · by_cases hvu : v = u
      · rw [hvu, hyu']; exact hval.2
      · rw [hyv' v hvu]
        have := htop v (mem_erase.2 ⟨hvu, hv⟩)
        rw [hcast] at this
        omega
    · by_cases hau : a = u
      · rw [hau] at hac ⊢
        have hcu : c ≠ u := Ne.symm hac
        rw [hyu', hyv' c hcu]
        exact hsep c hc hcu
      · by_cases hcu : c = u
        · rw [hcu]
          rw [hyu', hyv' a hau]
          exact (hsep a ha hau).symm
        · rw [hyv' a hau, hyv' c hcu]
          exact hdisj a (mem_erase.2 ⟨hau, ha⟩) c (mem_erase.2 ⟨hcu, hc⟩) hac
    · dsimp only [topAt]
      rw [hyu']
      cases b
      · right; simp
      · left; simp
  · intro y hy
    rw [Finset.mem_coe, mem_filter] at hy
    have ht := hy.2
    simp only [Function.update_idem]
    rw [Function.update_eq_self_iff]
    rcases ht with ht | ht
    · have hpos : 0 < y u := by omega
      rw [if_pos (decide_eq_true hpos)]
      omega
    · have hneg : ¬ 0 < y u := by omega
      rw [if_neg (show ¬ (decide (0 < y u) = true) by simp [hneg])]
      exact ht.symm
  · rintro ⟨b, y⟩ hy
    rw [Finset.mem_coe, mem_product, mem_Cfg] at hy
    dsimp only at hy
    have hyu : y u = 0 := hy.2.2.2.1 u (fun h' => (mem_erase.1 h').1 rfl)
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
        omega
      · simp only [↓reduceIte, decide_eq_true_eq]
        omega
    · rw [← hyu, Function.update_eq_self]

theorem card_Cfg_empty : ∀ (M : ℕ) (V : Finset (Fin (n + 1))) (p : Fin (n + 1) → ℕ),
    CfgHyp V p ∅ → (Cfg M V p ∅).card = cfgFormula M (∑ v ∈ V, p v) (V.card - 1) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro V p h
    have hpl := h.pos _ h.last_mem
    by_cases hW : V.erase (Fin.last n) = ∅
    · have hV : V = {Fin.last n} := by
        rcases (Finset.erase_eq_empty_iff _ _).1 hW with h' | h'
        · exact absurd (h' ▸ h.last_mem) (Finset.notMem_empty _)
        · exact h'
      subst hV
      rw [card_singleton, sum_singleton]
      unfold cfgFormula
      by_cases hpM : p (Fin.last n) ≤ M + 1
      · rw [if_pos hpM, Nat.sub_self, pow_zero, prod_range_zero, mul_one, card_eq_one]
        refine ⟨fun _ => 0, eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => ?_⟩⟩
        · rw [mem_Cfg]
          refine ⟨fun v => ⟨by omega, by omega⟩, rfl, fun v _ => rfl, fun v hv => ?_,
            fun a ha b hb hab => ?_, by simp⟩
          · rw [mem_singleton] at hv; rw [hv]; omega
          · rw [mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
        · rw [mem_Cfg] at hy
          funext v
          by_cases hv : v = Fin.last n
          · rw [hv]; exact hy.2.1
          · exact hy.2.2.1 v (by rw [mem_singleton]; exact hv)
      · rw [if_neg hpM, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_Cfg] at hy
        have := hy.2.2.2.1 _ (mem_singleton_self _)
        rw [hy.2.1] at this
        omega
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.2 hW
      obtain ⟨hu₀l, hu₀V⟩ := mem_erase.1 hu₀
      have hS2 : p (Fin.last n) + p u₀ ≤ ∑ v ∈ V, p v := by
        rw [← Finset.add_sum_erase V p h.last_mem]
        have := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hu₀
        omega
      have hWcard : (V.erase (Fin.last n)).card = V.card - 1 := card_erase_of_mem h.last_mem
      have hWpos : 0 < (V.erase (Fin.last n)).card := Finset.card_pos.2 ⟨u₀, hu₀⟩
      by_cases hM : M + 1 ≤ p (Fin.last n)
      · have hempty : Cfg M V p ∅ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [mem_Cfg] at hy
          obtain ⟨hbox, hlast, -, -, hdisj, -⟩ := hy
          have hd := hdisj u₀ hu₀V _ h.last_mem hu₀l
          rw [hlast] at hd
          have h1 : (y u₀ + ((0 : ℕ) : ℤ)).natAbs ∈ blk (y u₀) (p u₀) :=
            mem_blk.2 ⟨0, h.pos u₀ hu₀V, rfl⟩
          have h2 : (y u₀ + ((0 : ℕ) : ℤ)).natAbs ∈ blk 0 (p (Fin.last n)) :=
            mem_blk.2 ⟨(y u₀ + ((0 : ℕ) : ℤ)).natAbs, by have := hbox u₀; omega, by omega⟩
          exact Finset.disjoint_left.1 hd h1 h2
        have hpos0 := h.pos u₀ hu₀V
        rw [hempty, card_empty, cfgFormula,
          if_neg (show ¬ (∑ v ∈ V, p v ≤ M + 1) by omega)]
      · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        have hsplit := Finset.card_filter_add_card_filter_not (s := Cfg (M' + 1) V p ∅)
          (fun y => ∃ u ∈ V.erase (Fin.last n), topAt (M' + 1) p u y)
        rw [Cfg_unused (M' := M') h (by omega)] at hsplit
        have hbiU : (Cfg (M' + 1) V p ∅).filter
            (fun y => ∃ u ∈ V.erase (Fin.last n), topAt (M' + 1) p u y) =
            (V.erase (Fin.last n)).biUnion fun u => (Cfg (M' + 1) V p ∅).filter
              (topAt (M' + 1) p u) := by
          ext y
          simp only [mem_filter, mem_biUnion]
          constructor
          · rintro ⟨hy, u, hu, ht⟩; exact ⟨u, hu, hy, ht⟩
          · rintro ⟨u, hu, hy, ht⟩; exact ⟨hy, u, hu, ht⟩
        have hpd : ((V.erase (Fin.last n) : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
            fun u => (Cfg (M' + 1) V p ∅).filter (topAt (M' + 1) p u) := by
          intro u hu v hv huv
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hyu hyv
          rw [mem_filter, mem_Cfg] at hyu hyv
          have hu' := mem_of_mem_erase (Finset.mem_coe.1 hu)
          have hv' := mem_of_mem_erase (Finset.mem_coe.1 hv)
          have h1 := top_mem_blk (h.pos u hu') hyu.2
          have h2 := top_mem_blk (h.pos v hv') hyv.2
          exact Finset.disjoint_left.1 (hyu.1.2.2.2.2.1 u hu' v hv' huv) h1 h2
        rw [hbiU, card_biUnion hpd] at hsplit
        rw [← hsplit, ih M' (by omega) V p h]
        have hterm : ∀ u ∈ V.erase (Fin.last n),
            ((Cfg (M' + 1) V p ∅).filter (topAt (M' + 1) p u)).card =
              if ∑ v ∈ V, p v ≤ M' + 2 then
                2 * (2 ^ (V.card - 1 - 1) * ∏ t ∈ range (V.card - 1 - 1),
                  (M' + 2 - ∑ v ∈ V, p v + 1 + t)) else 0 := by
          intro u hu
          obtain ⟨hul, huV⟩ := mem_erase.1 hu
          have hpu := h.pos u huV
          have hsumu : ∑ v ∈ V.erase u, p v = ∑ v ∈ V, p v - p u := by
            have := Finset.add_sum_erase V p huV
            omega
          have hSu : p u + p (Fin.last n) ≤ ∑ v ∈ V, p v := by
            rw [← Finset.add_sum_erase V p huV]
            have := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
              (mem_erase.2 ⟨hul.symm, h.last_mem⟩)
            omega
          have hcu : (V.erase u).card - 1 = V.card - 1 - 1 := by
            rw [card_erase_of_mem huV]
          by_cases hfit : p u + p (Fin.last n) ≤ M' + 1 + 1
          · have hhyp : CfgHyp (V.erase u) p ∅ :=
              ⟨mem_erase.2 ⟨hul.symm, h.last_mem⟩, fun v hv => h.pos v (mem_of_mem_erase hv),
                fun c hc => absurd hc (Finset.notMem_empty _),
                fun a ha => absurd ha (Finset.notMem_empty _)⟩
            rw [card_Pc h huV hul hfit, ih (M' + 1 - p u) (by omega) _ p hhyp, hsumu, hcu]
            unfold cfgFormula
            by_cases hS : ∑ v ∈ V, p v ≤ M' + 2
            · rw [if_pos (show ∑ v ∈ V, p v - p u ≤ M' + 1 - p u + 1 by omega), if_pos hS]
              congr 2
              exact prod_congr rfl fun t _ => by omega
            · rw [if_neg (show ¬ (∑ v ∈ V, p v - p u ≤ M' + 1 - p u + 1) by omega), if_neg hS]
          · rw [Pc_empty (M := M' + 1) h huV hul (by omega), card_empty,
              if_neg (show ¬ (∑ v ∈ V, p v ≤ M' + 2) by omega)]
        rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_erase_of_mem h.last_mem]
        obtain ⟨r, hr⟩ : ∃ r, V.card - 1 = r + 1 := ⟨V.card - 1 - 1, by omega⟩
        rw [hr, formula_rec, show r + 1 - 1 = r by omega]
        ring

theorem card_Cfg (M : ℕ) : ∀ (k : ℕ) (V : Finset (Fin (n + 1))) (p : Fin (n + 1) → ℕ)
    (T : Finset (Fin (n + 1) × Fin (n + 1))), T.card = k → CfgHyp V p T →
    (Cfg M V p T).card = cfgFormula M (∑ v ∈ V, p v) (V.card - 1 - T.card) := by
  intro k
  induction k with
  | zero =>
    intro V p T hk h
    obtain rfl := Finset.card_eq_zero.1 hk
    rw [card_empty, Nat.sub_zero]
    exact card_Cfg_empty M V p h
  | succ k ih =>
    intro V p T hk h
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨⟨i, j⟩, hc₀, hmin⟩ := T.exists_min_image Prod.fst hne
    replace hmin : ∀ c ∈ T, i ≤ c.1 := hmin
    obtain ⟨hiV, hjV, hij⟩ : i ∈ V ∧ j ∈ V ∧ i < j := h.edge _ hc₀
    have hil : i ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last j)).ne
    have hji : j ≠ i := hij.ne'
    have hin : ∀ c ∈ T, c.2 ≠ i := by
      intro c hc' he
      have h1 := (h.edge c hc').2.2
      have h2 := hmin c hc'
      rw [he] at h1
      exact absurd h1 (not_lt.2 h2)
    have hoth : ∀ c ∈ T.erase (i, j), c.1 ≠ i ∧ c.2 ≠ i ∧ c.2 ≠ j := by
      intro c hc'
      obtain ⟨hne', hcT⟩ := mem_erase.1 hc'
      exact ⟨fun h1 => hne' (h.rook c hcT _ hc₀ (Or.inl h1)), hin c hcT,
        fun h2 => hne' (h.rook c hcT _ hc₀ (Or.inr h2))⟩
    have hhyp : CfgHyp (V.erase i) (Function.update p j (p j + p i)) (T.erase (i, j)) := by
      refine ⟨mem_erase.2 ⟨hil.symm, h.last_mem⟩, fun v hv => ?_, fun c hc => ?_,
        fun a ha b hb hab => h.rook a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab⟩
      · by_cases hvj : v = j
        · rw [hvj, Function.update_self]; have := h.pos _ hjV; omega
        · rw [Function.update_of_ne hvj]; exact h.pos v (mem_of_mem_erase hv)
      · obtain ⟨h1, h2, -⟩ := hoth c hc
        obtain ⟨h4, h5, h6⟩ := h.edge c (mem_of_mem_erase hc)
        exact ⟨mem_erase.2 ⟨h1, h4⟩, mem_erase.2 ⟨h2, h5⟩, h6⟩
    have hT1 := card_pos.2 ⟨_, hc₀⟩
    rw [card_Cfg_contract M h hc₀ hmin,
      ih _ _ _ (by rw [card_erase_of_mem hc₀]; omega) hhyp,
      sum_contract hiV hjV hji, card_erase_of_mem hiV, card_erase_of_mem hc₀]
    congr 1
    omega

end Shi

/-! ## Per-placement counts and the rook formula -/

/-- `∏_{s=k}^{ℓ-1} 2(m - s) = ∏_{s=k}^{ℓ-1} (q - 1 - 2s)` for `q = 2m + 1`. -/
def gval (m ℓ k : ℕ) : ℕ := ∏ s ∈ Ico k ℓ, 2 * (m - s)

lemma board_lt {G : Digraph ℓ} {c : Fin ℓ × Fin (ℓ + 1)} (hc : c ∈ board G) :
    c.1.castSucc < c.2 := by
  simp only [board, mem_union, mem_image] at hc
  rcases hc with ⟨e, he, rfl⟩ | ⟨i, _, rfl⟩
  · exact Fin.castSucc_lt_castSucc_iff.2 (G.lt_of_mem e he)
  · exact Fin.castSucc_lt_last i

lemma card_le_of_rook {T : Finset (Fin ℓ × Fin (ℓ + 1))} (hT : IsRookPlacement T) :
    T.card ≤ ℓ := by
  have := Finset.card_le_card_of_injOn Prod.fst (t := (univ : Finset (Fin ℓ)))
    (fun a _ => Finset.mem_coe.2 (mem_univ _))
    (fun a ha b hb hab => hT a ha b hb (Or.inl hab))
  rwa [card_univ, Fintype.card_fin] at this

lemma gval_eq {m ℓ k : ℕ} (hk : k ≤ ℓ) (hlm : ℓ ≤ m) :
    gval m ℓ k = 2 ^ (ℓ - k) * ∏ t ∈ range (ℓ - k), (m - ℓ + 1 + t) := by
  unfold gval
  rw [prod_Ico_eq_prod_range, prod_mul_distrib, prod_const, card_range]
  congr 1
  rw [← prod_range_reflect (fun t => m - ℓ + 1 + t)]
  exact prod_congr rfl fun t ht => by rw [mem_range] at ht; omega

theorem card_ST {m : ℕ} (G : Digraph ℓ) (hlm : ℓ ≤ m) {T : Finset (Fin ℓ × Fin (ℓ + 1))}
    (hT : T ⊆ board G) (inst : DecidablePred fun y : Fin (ℓ + 1) → ℤ => ∀ c ∈ T, hitS c y) :
    (@Finset.filter _ (fun y => ∀ c ∈ T, hitS c y) inst ((boxY m ℓ).filter CoxZ)).card =
      if IsRookPlacement T then gval m ℓ T.card else 0 := by
  rw [filter_congr_decidable ((boxY m ℓ).filter CoxZ) (fun y => ∀ c ∈ T, hitS c y) inst]
  split_ifs with hR
  · set T' := T.image fun c => (c.1.castSucc, c.2) with hT'
    have hinj : Function.Injective fun c : Fin ℓ × Fin (ℓ + 1) => (c.1.castSucc, c.2) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Fin.castSucc_injective _ hab.1) hab.2
    have hcard : T'.card = T.card := card_image_of_injective _ hinj
    have hhyp : CfgHyp (univ : Finset (Fin (ℓ + 1))) (fun _ => 1) T' := by
      refine ⟨mem_univ _, fun _ _ => le_rfl, fun c hc => ?_, fun a ha b hb hab => ?_⟩
      · obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
        exact ⟨mem_univ _, mem_univ _, board_lt (hT hc')⟩
      · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
        obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
        have : a' = b' := hR a' ha' b' hb' (by
          rcases hab with h | h
          · exact Or.inl (Fin.castSucc_injective _ h)
          · exact Or.inr h)
        rw [this]
    have heq : (((boxY m ℓ).filter CoxZ).filter fun y => ∀ c ∈ T, hitS c y) =
        Cfg m univ (fun _ => 1) T' := by
      ext y
      rw [mem_filter, mem_filter, mem_boxY, mem_Cfg]
      constructor
      · rintro ⟨⟨⟨hbox, hlast⟩, hcox⟩, hTy⟩
        refine ⟨hbox, hlast, fun v hv => absurd (mem_univ v) hv, fun v _ => ?_,
          fun u _ v _ huv => ?_, fun c hc => ?_⟩
        · have := hbox v
          push_cast
          omega
        · rw [blk_one, blk_one, disjoint_singleton]
          exact hcox u v huv
        · obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
          dsimp only
          have := hTy c' hc'
          push_cast
          exact this
      · rintro ⟨hbox, hlast, -, -, hcox, hTy⟩
        refine ⟨⟨⟨hbox, hlast⟩, fun u v huv => ?_⟩, fun c hc => ?_⟩
        · have := hcox u (mem_univ _) v (mem_univ _) huv
          rwa [blk_one, blk_one, disjoint_singleton] at this
        · have := hTy _ (mem_image_of_mem _ hc)
          dsimp only at this
          push_cast at this
          exact this
    rw [heq, card_Cfg m T'.card _ _ T' rfl hhyp, hcard, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, gval_eq (card_le_of_rook hR) hlm, cfgFormula,
      if_pos (show ℓ + 1 ≤ m + 1 by omega), show ℓ + 1 - 1 - T.card = ℓ - T.card by omega,
      show m + 1 - (ℓ + 1) = m - ℓ by omega]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_filter, mem_filter] at hy
    obtain ⟨⟨_, hcox⟩, hTy⟩ := hy
    simp only [IsRookPlacement, not_forall] at hR
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hR
    have h1 : hitS a y := hTy a ha
    have h2 : hitS b y := hTy b hb
    unfold hitS at h1 h2
    rcases hab with h | h
    · have h2' : a.2 ≠ b.2 := fun h' => hne (Prod.ext h h')
      apply hcox a.2 b.2 h2'
      rw [h] at h1
      have : y a.2 = y b.2 := by omega
      rw [this]
    · have h1' : a.1.castSucc ≠ b.1.castSucc :=
        fun h' => hne (Prod.ext (Fin.castSucc_injective _ h') h)
      apply hcox _ _ h1'
      rw [h] at h1
      rw [h1, h2]

theorem card_IT {m : ℕ} (G : Digraph ℓ) (hlm : ℓ ≤ m) {T : Finset (Fin ℓ × Fin (ℓ + 1))}
    (hT : T ⊆ board G) (inst : DecidablePred fun y : Fin (ℓ + 1) → ℤ => ∀ c ∈ T, hitI c y) :
    (@Finset.filter _ (fun y => ∀ c ∈ T, hitI c y) inst ((boxY m ℓ).filter CoxZ)).card =
      if IsRookPlacement T then gval m ℓ T.card else 0 := by
  rw [filter_congr_decidable ((boxY m ℓ).filter CoxZ) (fun y => ∀ c ∈ T, hitI c y) inst]
  split_ifs with hR
  · set φ : Fin ℓ × Fin (ℓ + 1) → Fin (ℓ + 1) × ℤ :=
      fun c => (c.1.castSucc, (ℓ : ℤ) + 1 - (c.2 : ℕ)) with hφ
    set P := insert (Fin.last ℓ, (0 : ℤ)) (T.image φ) with hP
    have hval : ∀ c ∈ T, 1 ≤ (ℓ : ℤ) + 1 - (c.2 : ℕ) ∧ (ℓ : ℤ) + 1 - (c.2 : ℕ) ≤ ℓ := by
      intro c hc
      have h1 := board_lt (hT hc)
      rw [Fin.lt_def, Fin.val_castSucc] at h1
      have h2 := c.2.isLt
      omega
    have hφinj : Set.InjOn φ T := by
      intro a ha b hb hab
      simp only [hφ, Prod.mk.injEq] at hab
      exact Prod.ext (Fin.castSucc_injective _ hab.1) (Fin.ext (by omega))
    have hnot : (Fin.last ℓ, (0 : ℤ)) ∉ T.image φ := by
      intro h'
      obtain ⟨c, _, hc⟩ := mem_image.1 h'
      simp only [hφ, Prod.mk.injEq] at hc
      exact (Fin.castSucc_lt_last c.1).ne hc.1
    have hPcard : P.card = T.card + 1 := by
      rw [hP, card_insert_of_notMem hnot, card_image_of_injOn hφinj]
    have hvalid : ValidPre m P := by
      refine ⟨mem_insert_self _ _, fun pr hpr => ?_, fun a ha b hb hab => ?_⟩
      · rcases mem_insert.1 hpr with rfl | hpr
        · constructor <;> simp
        · obtain ⟨c, hc, rfl⟩ := mem_image.1 hpr
          have := hval c hc
          simp only [hφ]
          omega
      · rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
        · rfl
        · exfalso
          obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
          have := hval c hc
          simp only [hφ] at hab
          rcases hab with h | h
          · exact (Fin.castSucc_lt_last c.1).ne h.symm
          · omega
        · exfalso
          obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
          have := hval c hc
          simp only [hφ] at hab
          rcases hab with h | h
          · exact (Fin.castSucc_lt_last c.1).ne h
          · omega
        · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
          obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
          have h1 := hval a' ha'
          have h2 := hval b' hb'
          have : a' = b' := hR a' ha' b' hb' (by
            simp only [hφ] at hab
            rcases hab with h | h
            · exact Or.inl (Fin.castSucc_injective _ h)
            · exact Or.inr (Fin.ext (by omega)))
          rw [this]
    have heq : (((boxY m ℓ).filter CoxZ).filter fun y => ∀ c ∈ T, hitI c y) = ExtCfg m ℓ P := by
      ext y
      rw [mem_filter, mem_filter, mem_boxY, mem_ExtCfg, hP]
      simp only [forall_mem_insert, forall_mem_image]
      constructor
      · rintro ⟨⟨⟨hb, hl⟩, hc⟩, hT⟩
        exact ⟨hb, hc, hl, fun c hc' => hT c hc'⟩
      · rintro ⟨hb, hc, hl, hT⟩
        exact ⟨⟨⟨hb, hl⟩, hc⟩, fun c hc' => hT hc'⟩
    rw [gval, heq, card_ExtCfg m (ℓ - T.card) P (by have := card_le_of_rook hR; omega) hvalid,
      hPcard, Nat.add_sub_cancel]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_filter, mem_filter] at hy
    obtain ⟨⟨_, hcox⟩, hTy⟩ := hy
    simp only [IsRookPlacement, not_forall] at hR
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hR
    have h1 : hitI a y := hTy a ha
    have h2 : hitI b y := hTy b hb
    unfold hitI at h1 h2
    rcases hab with h | h
    · apply hne
      refine Prod.ext h (Fin.ext ?_)
      rw [h] at h1
      omega
    · have h1' : a.1.castSucc ≠ b.1.castSucc :=
        fun h' => hne (Prod.ext (Fin.castSucc_injective _ h') h)
      apply hcox _ _ h1'
      rw [h1, h2, h]

lemma regroup (G : Digraph ℓ) (g : ℕ → ℕ) :
    ∑ T ∈ (board G).powerset, (-1 : ℤ) ^ T.card *
        (((if IsRookPlacement T then g T.card else 0 : ℕ)) : ℤ) =
      ∑ k ∈ range (ℓ + 1), (-1 : ℤ) ^ k * (rookNum G k : ℤ) * (g k : ℤ) := by
  have h1 : ∑ T ∈ (board G).powerset, (-1 : ℤ) ^ T.card *
      (((if IsRookPlacement T then g T.card else 0 : ℕ)) : ℤ) =
      ∑ T ∈ (board G).powerset.filter IsRookPlacement, (-1 : ℤ) ^ T.card * (g T.card : ℤ) := by
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  rw [h1, ← sum_fiberwise_of_maps_to (s := (board G).powerset.filter IsRookPlacement)
    (g := Finset.card) (t := range (ℓ + 1))
    (fun T hT => mem_range.2 (Nat.lt_succ_of_le (card_le_of_rook (mem_filter.1 hT).2)))
    (fun T => (-1 : ℤ) ^ T.card * (g T.card : ℤ))]
  refine sum_congr rfl fun k _ => ?_
  have hk : ∀ T ∈ ((board G).powerset.filter IsRookPlacement).filter (fun T => T.card = k),
      (-1 : ℤ) ^ T.card * (g T.card : ℤ) = (-1 : ℤ) ^ k * (g k : ℤ) := by
    intro T hT
    rw [(mem_filter.1 hT).2]
  rw [sum_congr rfl hk, sum_const, filter_filter, nsmul_eq_mul, rookNum]
  rw [show ((board G).powerset.filter fun T => IsRookPlacement T ∧ T.card = k) =
      (board G).powerset.filter fun T => T.card = k ∧ IsRookPlacement T from
    filter_congr fun T _ => and_comm]
  ring

lemma rook_sum_eq (G : Digraph ℓ) (m : ℕ) (hlm : ℓ ≤ m) :
    ∑ k ∈ range (ℓ + 1), (-1 : ℤ) ^ k * (rookNum G k : ℤ) * (gval m ℓ k : ℤ) =
      rookVal G ((2 * m + 1 : ℕ) : ℤ) := by
  unfold rookVal gval
  refine sum_congr rfl fun k _ => ?_
  congr 1
  push_cast
  refine prod_congr rfl fun s hs => ?_
  rw [mem_Ico] at hs
  rw [Nat.cast_sub (by omega : s ≤ m)]
  ring

/-! ## Part 1: complement counts over `ℤ/qℤ` -/

/-- The complement of `S(G)` in `(ℤ/qℤ)^ℓ` has the rook-formula size for every odd
`q ≥ 2ℓ + 1`. -/
theorem card_complement_S_eq_rook (G : Digraph ℓ) (q : ℕ) [NeZero q] (hq : Odd q)
    (hℓ : 2 * ℓ + 1 ≤ q) :
    (Fintype.card {x : Fin ℓ → ZMod q // inS G x} : ℤ) = rookVal G q := by
  obtain ⟨m, rfl⟩ := hq
  have hlm : ℓ ≤ m := by omega
  rw [card_transfer (Q := fun y => CoxZ y ∧ ∀ c ∈ board G, ¬ hitS c y)
      (fun x => inS_iff G x hlm),
    card_IE (boxY m ℓ) (board G) CoxZ hitS (fun y => CoxZ y ∧ ∀ c ∈ board G, ¬ hitS c y)
      (fun _ => Iff.rfl)]
  refine (Finset.sum_congr rfl (g := fun T => (-1 : ℤ) ^ T.card *
      (((if IsRookPlacement T then gval m ℓ T.card else 0 : ℕ)) : ℤ)) fun T hT => ?_).trans ?_
  · exact congrArg (fun n : ℕ => (-1 : ℤ) ^ T.card * (n : ℤ))
      (card_ST G hlm (mem_powerset.1 hT) _)
  · rw [regroup, rook_sum_eq G m hlm]

/-- The complement of `I(G)` in `(ℤ/qℤ)^ℓ` has the rook-formula size for every odd
`q ≥ 2ℓ + 1`. -/
theorem card_complement_I_eq_rook (G : Digraph ℓ) (q : ℕ) [NeZero q] (hq : Odd q)
    (hℓ : 2 * ℓ + 1 ≤ q) :
    (Fintype.card {x : Fin ℓ → ZMod q // inI G x} : ℤ) = rookVal G q := by
  obtain ⟨m, rfl⟩ := hq
  have hlm : ℓ ≤ m := by omega
  rw [card_transfer (Q := fun y => CoxZ y ∧ ∀ c ∈ board G, ¬ hitI c y)
      (fun x => inI_iff G x hlm),
    card_IE (boxY m ℓ) (board G) CoxZ hitI (fun y => CoxZ y ∧ ∀ c ∈ board G, ¬ hitI c y)
      (fun _ => Iff.rfl)]
  refine (Finset.sum_congr rfl (g := fun T => (-1 : ℤ) ^ T.card *
      (((if IsRookPlacement T then gval m ℓ T.card else 0 : ℕ)) : ℤ)) fun T hT => ?_).trans ?_
  · exact congrArg (fun n : ℕ => (-1 : ℤ) ^ T.card * (n : ℤ))
      (card_IT G hlm (mem_powerset.1 hT) _)
  · rw [regroup, rook_sum_eq G m hlm]

/-- The two complements have the same size for every odd `q ≥ 2ℓ + 1`. -/
theorem card_complement_S_eq_I (G : Digraph ℓ) (q : ℕ) [NeZero q] (hq : Odd q)
    (hℓ : 2 * ℓ + 1 ≤ q) :
    Fintype.card {x : Fin ℓ → ZMod q // inS G x} =
      Fintype.card {x : Fin ℓ → ZMod q // inI G x} := by
  have h1 := card_complement_S_eq_rook G q hq hℓ
  have h2 := card_complement_I_eq_rook G q hq hℓ
  exact_mod_cast h1.trans h2.symm

/-! ## Part 2 combined: characteristic polynomials -/

lemma eval_rookPoly (G : Digraph ℓ) (z : ℤ) : (rookPoly G).eval z = rookVal G z := by
  simp only [rookPoly, rookVal, eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one,
    eval_natCast, eval_prod, eval_sub, eval_X, eval_C]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  exact prod_congr rfl fun s _ => by ring

theorem charPoly_eq_rookPoly (𝒜 : Finset (AffineHyperplane ℓ)) (G : Digraph ℓ)
    (hcount : ∀ (q : ℕ) [NeZero q], Odd q → 2 * ℓ + 1 ≤ q →
      (Fintype.card {x : Fin ℓ → ZMod q // inCompl 𝒜 x} : ℤ) = rookVal G q) :
    charPoly 𝒜 = rookPoly G := by
  obtain ⟨P₀, hP⟩ := finite_field_method 𝒜
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (P₀ + 2 * ℓ + 3 + b.toNat)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : (p : ℤ) ∈ {z : ℤ | (charPoly 𝒜).eval z = (rookPoly G).eval z} := by
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    show (charPoly 𝒜).eval (p : ℤ) = (rookPoly G).eval (p : ℤ)
    rw [← hP p hp (by omega), eval_rookPoly, Nat.card_eq_fintype_card]
    exact hcount p hodd (by omega)
  have := hb hmem
  omega

/-- **Tran–Tsujie Conjecture 1.17.** For every digraph `G`, the type B Shi arrangement `S(G)` and
the type B Ish arrangement `I(G)` have the same characteristic polynomial, namely
`∑_k (-1)^k r_k(G) ∏_{s=k}^{ℓ-1} (t - 1 - 2s)`. -/
theorem tran_tsujie_conjecture_1_17 (G : Digraph ℓ) :
    charPoly (shiArr G) = charPoly (ishArr G) ∧ charPoly (shiArr G) = rookPoly G := by
  have hS : charPoly (shiArr G) = rookPoly G :=
    charPoly_eq_rookPoly _ G fun q _ hq hℓ => card_complement_S_eq_rook G q hq hℓ
  have hI : charPoly (ishArr G) = rookPoly G :=
    charPoly_eq_rookPoly _ G fun q _ hq hℓ => card_complement_I_eq_rook G q hq hℓ
  exact ⟨hS.trans hI.symm, hS⟩

end TranTsujieTypeBIsh
