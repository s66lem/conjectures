import Mathlib

/-!
# 2-domination of the even bishop's graph

P. A. Burchett, *k-domination and k-tuple total domination for some chessboard graphs*,
Utilitas Math. 124 (2025) 53–81, doi:10.61091/um124-04.

A set `S` of vertices of `G` is *k-dominating* if every vertex outside `S` has at least `k`
neighbours in `S`; `γ_k(G)` is the least size of such a set. `B_n` is the `n × n` bishop's graph:
two distinct squares are adjacent iff they share a diagonal or an antidiagonal.

Conjecture 5.1 of the paper: `γ_2(B_n) = 2n` for every even `n`. This file proves it for every
even `n ≥ 2` (`burchett_conjecture_5_1`).

Proof outline (`n = 2m`).

* Upper bound (`bishop_twoDom_upper_bound`): the two border columns `j = 0` and `j = 2m - 1`
  (`upperSet m`, `4m` squares). Every other square meets each border column once along its
  diagonal or antidiagonal, and the two hits are distinct.
* Colour classes: adjacent squares have the same colour `(i + j) mod 2`, and
  `flipCol : (i, j) ↦ (i, 2m - 1 - j)` is an automorphism swapping the colours
  (`flipCol_adj`, `isKDom_image_flipCol`). So it suffices to show that a set `T` of white
  (`i + j` even) squares 2-dominating all white squares has `|T| ≥ 2m`
  (`colorClass_twoDom_lower`).
* Counting in one colour class. Write `D(d)`, `A(a)` for the number of squares of `T` on a
  diagonal / antidiagonal. Every white square `v` satisfies `D(diag v) + A(anti v) ≥ 2`
  (`star`). In the line-graph model of the white class (diagonals and antidiagonals as the two
  sides of a bipartite graph `H`, squares as edges) the squares
  `M₁ = {(0,0)} ∪ {(2t,0), (2m-1-2t, 2m-1) : 1 ≤ t ≤ m-1}` and
  `M₂ = {(2m-1,2m-1)} ∪ {(2m-1, 2m-1-2t), (0,2t) : 1 ≤ t ≤ m-1}` are two matchings of size
  `2m - 1`, covering all diagonals and all antidiagonals but one outer antidiagonal. Summing the
  inequality over them, together with `Σ D = Σ A = |T|` (`diag_sum`, `anti_sum`), shows that
  `|T| ≤ 2m - 1` would force `|T| = 2m - 1` and `D(2t) = D(-2t)` for the paired diagonals,
  making `|T| = D(0) + Σ (D(2t) + D(-2t))` even: a contradiction.
-/

namespace BurchettBishopTwoDomination

open Finset

/-- The `n × n` bishop's graph: distinct squares on a common diagonal or antidiagonal. -/
def bishopGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj p q := p ≠ q ∧ ((p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 ∨ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (bishopGraph n).Adj := fun p q =>
  inferInstanceAs
    (Decidable (p ≠ q ∧ ((p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 ∨ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2)))

section KDom

variable {V : Type*}

/-- `S` is `k`-dominating: every vertex outside `S` has at least `k` neighbours in `S`. -/
def IsKDom (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop :=
  ∀ v ∉ S, k ≤ (S.filter (G.Adj v)).card

/-- The `k`-domination number `γ_k(G)`. -/
noncomputable def kDomNum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset V, IsKDom G k S ∧ S.card = c}

theorem isKDom_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsKDom G k Finset.univ :=
  fun v hv => absurd (Finset.mem_univ v) hv

theorem kDomSizes_nonempty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    {c : ℕ | ∃ S : Finset V, IsKDom G k S ∧ S.card = c}.Nonempty :=
  ⟨_, Finset.univ, isKDom_univ G k, rfl⟩

end KDom

theorem adj_iff {n : ℕ} (p q : Fin n × Fin n) :
    (bishopGraph n).Adj p q ↔
      p ≠ q ∧ ((p.1 : ℕ) + q.2 = q.1 + p.2 ∨ (p.1 : ℕ) + p.2 = q.1 + q.2) := by
  change (p ≠ q ∧ ((p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 ∨ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2)) ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-! ### Colour classes and the colour-swapping reflection -/

/-- The squares of `S` of colour `0`, i.e. with `i + j` even. -/
def col0 {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  S.filter (fun p => ((p.1 : ℕ) + p.2) % 2 = 0)

theorem col0_color {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∀ p ∈ col0 S, ((p.1 : ℕ) + p.2) % 2 = 0 :=
  fun _ hp => (mem_filter.1 hp).2

/-- The reflection `(i, j) ↦ (i, n - 1 - j)`. -/
def flipCol {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n := (p.1, Fin.rev p.2)

theorem flipCol_flipCol {n : ℕ} (p : Fin n × Fin n) : flipCol (flipCol p) = p := by
  simp [flipCol]

theorem flipCol_injective {n : ℕ} : Function.Injective (flipCol (n := n)) :=
  fun a b h => by rw [← flipCol_flipCol a, h, flipCol_flipCol]

/-- The reflection is an automorphism of `B_n`. -/
theorem flipCol_adj {n : ℕ} (p q : Fin n × Fin n) :
    (bishopGraph n).Adj (flipCol p) (flipCol q) ↔ (bishopGraph n).Adj p q := by
  rw [adj_iff, adj_iff]
  have hp := p.2.isLt
  have hq := q.2.isLt
  have hinj : flipCol p ≠ flipCol q ↔ p ≠ q :=
    ⟨fun h e => h (congrArg flipCol e), fun h e => h (flipCol_injective e)⟩
  rw [hinj]
  simp only [flipCol, Fin.val_rev]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem isKDom_image_flipCol {n k : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsKDom (bishopGraph n) k S) : IsKDom (bishopGraph n) k (S.image flipCol) := by
  intro v hv
  have hv' : flipCol v ∉ S := fun h => hv (mem_image.2 ⟨flipCol v, h, flipCol_flipCol v⟩)
  calc k ≤ (S.filter ((bishopGraph n).Adj (flipCol v))).card := hS _ hv'
    _ = ((S.filter ((bishopGraph n).Adj (flipCol v))).image flipCol).card :=
        (card_image_of_injective _ flipCol_injective).symm
    _ ≤ ((S.image flipCol).filter ((bishopGraph n).Adj v)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        rw [mem_filter] at hp ⊢
        refine ⟨mem_image.2 ⟨p, hp.1, rfl⟩, ?_⟩
        have h := (flipCol_adj (flipCol v) p).2 hp.2
        rwa [flipCol_flipCol] at h

/-- Adjacent squares have the same colour, so the colour-0 part of a 2-dominating set
2-dominates the colour-0 class. -/
theorem col0_twoDom {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : IsKDom (bishopGraph n) 2 S) :
    ∀ v : Fin n × Fin n, ((v.1 : ℕ) + v.2) % 2 = 0 → v ∉ col0 S →
      2 ≤ ((col0 S).filter ((bishopGraph n).Adj v)).card := by
  intro v hv hvS
  have hvS' : v ∉ S := fun h => hvS (mem_filter.2 ⟨h, hv⟩)
  refine (hS v hvS').trans (card_le_card ?_)
  intro p hp
  rw [mem_filter] at hp ⊢
  obtain ⟨hpS, hadj⟩ := hp
  refine ⟨mem_filter.2 ⟨hpS, ?_⟩, hadj⟩
  obtain ⟨-, h⟩ := (adj_iff v p).1 hadj
  omega

/-! ### Counting in one colour class -/

/-- Number of squares of `T` on the diagonal `i + (2k+1) - j = d`. -/
def dCount {n : ℕ} (k : ℕ) (T : Finset (Fin n × Fin n)) (d : ℕ) : ℕ :=
  (T.filter (fun p => (p.1 : ℕ) + (2 * k + 1) - p.2 = d)).card

/-- Number of squares of `T` on the antidiagonal `i + j = a`. -/
def aCount {n : ℕ} (T : Finset (Fin n × Fin n)) (a : ℕ) : ℕ :=
  (T.filter (fun p => (p.1 : ℕ) + p.2 = a)).card

theorem card_filter_or_split {α : Type*} [DecidableEq α] (s : Finset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hR : ∀ p ∈ s, (R p ↔ P p ∨ Q p)) (hPQ : ∀ p ∈ s, ¬ (P p ∧ Q p)) :
    (s.filter R).card = (s.filter P).card + (s.filter Q).card := by
  rw [← card_union_of_disjoint (disjoint_filter.2 fun p hp h1 h2 => hPQ p hp ⟨h1, h2⟩)]
  congr 1
  ext p
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hp, hr⟩
    rcases (hR p hp).1 hr with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, (hR p hp).2 (Or.inl h)⟩
    · exact ⟨hp, (hR p hp).2 (Or.inr h)⟩

/-- `D(diag v) + A(anti v) ≥ 2` for every colour-0 square `v`. -/
theorem star (k : ℕ) (T : Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1))))
    (hT : ∀ v : Fin (2 * (k + 1)) × Fin (2 * (k + 1)), ((v.1 : ℕ) + v.2) % 2 = 0 → v ∉ T →
      2 ≤ (T.filter ((bishopGraph (2 * (k + 1))).Adj v)).card)
    (v : Fin (2 * (k + 1)) × Fin (2 * (k + 1))) (hv : ((v.1 : ℕ) + v.2) % 2 = 0) :
    2 ≤ dCount k T ((v.1 : ℕ) + (2 * k + 1) - v.2) + aCount T ((v.1 : ℕ) + v.2) := by
  simp only [dCount, aCount]
  by_cases hvT : v ∈ T
  · have h1 : 0 < (T.filter (fun p => (p.1 : ℕ) + (2 * k + 1) - p.2 =
        (v.1 : ℕ) + (2 * k + 1) - v.2)).card := card_pos.2 ⟨v, mem_filter.2 ⟨hvT, rfl⟩⟩
    have h2 : 0 < (T.filter (fun p => (p.1 : ℕ) + p.2 = (v.1 : ℕ) + v.2)).card :=
      card_pos.2 ⟨v, mem_filter.2 ⟨hvT, rfl⟩⟩
    omega
  · refine (hT v hv hvT).trans ((card_le_card ?_).trans (card_union_le _ _))
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpT, hadj⟩ := hp
    obtain ⟨-, h⟩ := (adj_iff v p).1 hadj
    have := p.2.isLt
    have := v.2.isLt
    rw [mem_union, mem_filter, mem_filter]
    rcases h with h | h
    · exact Or.inl ⟨hpT, by omega⟩
    · exact Or.inr ⟨hpT, by omega⟩

/-- `|T| = D(0) + Σ_{t=1}^{k} (D(2t) + D(-2t))` for a colour-0 set `T`. -/
theorem diag_sum (k : ℕ) (T : Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1))))
    (hTC : ∀ p ∈ T, ((p.1 : ℕ) + p.2) % 2 = 0) :
    T.card = ∑ t ∈ range k, (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) +
      dCount k T (2 * k + 1) := by
  have h1 : T.card = ∑ t ∈ range (k + 1),
      (T.filter (fun p => ((p.1 : ℕ) - p.2 + (p.2 - p.1)) / 2 = t)).card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    intro p _
    have := p.1.isLt
    have := p.2.isLt
    rw [mem_range]
    omega
  rw [h1, sum_range_succ']
  simp only [dCount]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    apply card_filter_or_split
    · intro p hp
      have hc := hTC p hp
      have := p.1.isLt
      have := p.2.isLt
      constructor <;> intro h <;> omega
    · intro p _ h
      omega
  · congr 1
    apply filter_congr
    intro p hp
    have hc := hTC p hp
    have := p.1.isLt
    have := p.2.isLt
    constructor <;> intro h <;> omega

/-- `|T| = A(0) + A(4k+2) + Σ_{t=1}^{k} (A(2t) + A(4k+2-2t))` for a colour-0 set `T`. -/
theorem anti_sum (k : ℕ) (T : Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1))))
    (hTC : ∀ p ∈ T, ((p.1 : ℕ) + p.2) % 2 = 0) :
    T.card = ∑ t ∈ range k, (aCount T (2 * t + 2) + aCount T (4 * k - 2 * t)) +
      (aCount T 0 + aCount T (4 * k + 2)) := by
  have h1 : T.card = ∑ t ∈ range (k + 1), (T.filter (fun p =>
      k - ((p.1 : ℕ) + p.2 - (2 * k + 1) + (2 * k + 1 - (p.1 + p.2))) / 2 = t)).card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    intro p _
    rw [mem_range]
    omega
  rw [h1, sum_range_succ']
  simp only [aCount]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    apply card_filter_or_split
    · intro p hp
      have hc := hTC p hp
      have := p.1.isLt
      have := p.2.isLt
      constructor <;> intro h <;> omega
    · intro p _ h
      omega
  · apply card_filter_or_split
    · intro p hp
      have hc := hTC p hp
      have := p.1.isLt
      have := p.2.isLt
      constructor <;> intro h <;> omega
    · intro p _ h
      omega

theorem colorClass_twoDom_lower_aux (k : ℕ) (T : Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1))))
    (hTC : ∀ p ∈ T, ((p.1 : ℕ) + p.2) % 2 = 0)
    (hT : ∀ v : Fin (2 * (k + 1)) × Fin (2 * (k + 1)), ((v.1 : ℕ) + v.2) % 2 = 0 → v ∉ T →
      2 ≤ (T.filter ((bishopGraph (2 * (k + 1))).Adj v)).card) :
    2 * (k + 1) ≤ T.card := by
  have hstar : ∀ i j d a, i < 2 * (k + 1) → j < 2 * (k + 1) → (i + j) % 2 = 0 →
      i + (2 * k + 1) - j = d → i + j = a → 2 ≤ dCount k T d + aCount T a := by
    intro i j d a hi hj hc hd ha
    subst hd ha
    exact star k T hT (⟨i, hi⟩, ⟨j, hj⟩) hc
  -- Per pair `t + 1`: the squares `(2t+2, 0)`, `(2k-1-2t, 2k+1)` of `M₁` and
  -- `(2k+1, 2k-1-2t)`, `(0, 2t+2)` of `M₂`.
  have hper : ∀ t ∈ range k,
      4 + (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) % 2 ≤
        (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) +
          (aCount T (2 * t + 2) + aCount T (4 * k - 2 * t)) := by
    intro t ht
    rw [mem_range] at ht
    have h1 := hstar (2 * t + 2) 0 (2 * k + 3 + 2 * t) (2 * t + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := hstar (2 * k - 1 - 2 * t) (2 * k + 1) (2 * k - 1 - 2 * t) (4 * k - 2 * t)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 := hstar (2 * k + 1) (2 * k - 1 - 2 * t) (2 * k + 3 + 2 * t) (4 * k - 2 * t)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4 := hstar 0 (2 * t + 2) (2 * k - 1 - 2 * t) (2 * t + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  -- The centre squares `(0, 0) ∈ M₁` and `(2k+1, 2k+1) ∈ M₂`.
  have c1 := hstar 0 0 (2 * k + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have c2 := hstar (2 * k + 1) (2 * k + 1) (2 * k + 1) (4 * k + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hD := diag_sum k T hTC
  have hA := anti_sum k T hTC
  have hsum := sum_le_sum hper
  have e1 : ∑ t ∈ range k,
      (4 + (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) % 2) =
        4 * k + ∑ t ∈ range k,
          (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) % 2 := by
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul]
    omega
  have e2 : ∑ t ∈ range k,
      ((dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) +
        (aCount T (2 * t + 2) + aCount T (4 * k - 2 * t))) =
      ∑ t ∈ range k, (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) +
        ∑ t ∈ range k, (aCount T (2 * t + 2) + aCount T (4 * k - 2 * t)) :=
    sum_add_distrib
  have hmod : (∑ t ∈ range k,
      (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t))) % 2 =
      (∑ t ∈ range k,
        (dCount k T (2 * k + 3 + 2 * t) + dCount k T (2 * k - 1 - 2 * t)) % 2) % 2 :=
    sum_nat_mod _ _ _
  omega

/-- A set `T` of colour-0 squares of `B_{2m}` that 2-dominates the colour-0 class has at
least `2m` squares. -/
theorem colorClass_twoDom_lower (m : ℕ) (hm : 1 ≤ m) (T : Finset (Fin (2 * m) × Fin (2 * m)))
    (hTC : ∀ p ∈ T, ((p.1 : ℕ) + p.2) % 2 = 0)
    (hT : ∀ v : Fin (2 * m) × Fin (2 * m), ((v.1 : ℕ) + v.2) % 2 = 0 → v ∉ T →
      2 ≤ (T.filter ((bishopGraph (2 * m)).Adj v)).card) :
    2 * m ≤ T.card := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact colorClass_twoDom_lower_aux k T hTC hT

/-! ### Main results -/

theorem bishop_twoDom_lower_bound (m : ℕ) (hm : 1 ≤ m) (S : Finset (Fin (2 * m) × Fin (2 * m)))
    (hS : IsKDom (bishopGraph (2 * m)) 2 S) : 4 * m ≤ S.card := by
  have h0 := colorClass_twoDom_lower m hm (col0 S) (col0_color S) (col0_twoDom hS)
  have h1 := colorClass_twoDom_lower m hm (col0 (S.image flipCol)) (col0_color _)
    (col0_twoDom (isKDom_image_flipCol hS))
  have h2 : (col0 (S.image flipCol)).card ≤
      (S.filter (fun p => ¬ ((p.1 : ℕ) + p.2) % 2 = 0)).card := by
    calc (col0 (S.image flipCol)).card
        ≤ ((S.filter (fun p => ¬ ((p.1 : ℕ) + p.2) % 2 = 0)).image flipCol).card := by
          apply card_le_card
          intro x hx
          obtain ⟨hxS, hc⟩ := mem_filter.1 hx
          obtain ⟨p, hpS, rfl⟩ := mem_image.1 hxS
          refine mem_image.2 ⟨p, mem_filter.2 ⟨hpS, ?_⟩, rfl⟩
          have := p.2.isLt
          simp only [flipCol, Fin.val_rev] at hc
          omega
      _ ≤ _ := card_image_le
  have h3 : (col0 S).card + (S.filter (fun p => ¬ ((p.1 : ℕ) + p.2) % 2 = 0)).card = S.card :=
    card_filter_add_card_filter_not _
  omega

/-- The two border columns. -/
def upperSet (m : ℕ) : Finset (Fin (2 * m) × Fin (2 * m)) :=
  Finset.univ ×ˢ Finset.univ.filter (fun j : Fin (2 * m) => (j : ℕ) = 0 ∨ (j : ℕ) + 1 = 2 * m)

theorem mem_upperSet {m : ℕ} (p : Fin (2 * m) × Fin (2 * m)) :
    p ∈ upperSet m ↔ ((p.2 : ℕ) = 0 ∨ (p.2 : ℕ) + 1 = 2 * m) := by
  simp only [upperSet, mem_product, mem_univ, mem_filter, true_and]

theorem upperSet_card (m : ℕ) (hm : 1 ≤ m) : (upperSet m).card = 4 * m := by
  have h : Finset.univ.filter (fun j : Fin (2 * m) => (j : ℕ) = 0 ∨ (j : ℕ) + 1 = 2 * m) =
      {⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    constructor <;> intro h <;> omega
  rw [upperSet, card_product, card_univ, Fintype.card_fin, h,
    card_pair (Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 2 * m - 1; omega))]
  ring

theorem upperSet_isKDom (m : ℕ) (hm : 1 ≤ m) : IsKDom (bishopGraph (2 * m)) 2 (upperSet m) := by
  intro v hv
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  have hv' := (mem_upperSet v).not.1 hv
  obtain ⟨d, hdU, hdl⟩ : ∃ d ∈ upperSet m, (d.1 : ℕ) + v.2 = v.1 + d.2 := by
    by_cases h : (v.2 : ℕ) ≤ v.1
    · exact ⟨(⟨v.1 - v.2, by omega⟩, ⟨0, by omega⟩), (mem_upperSet _).2 (Or.inl rfl),
        by show (v.1 : ℕ) - v.2 + v.2 = v.1 + 0; omega⟩
    · exact ⟨(⟨v.1 + (2 * m - 1) - v.2, by omega⟩, ⟨2 * m - 1, by omega⟩),
        (mem_upperSet _).2 (Or.inr (by show 2 * m - 1 + 1 = 2 * m; omega)),
        by show (v.1 : ℕ) + (2 * m - 1) - v.2 + v.2 = v.1 + (2 * m - 1); omega⟩
  obtain ⟨a, haU, hal⟩ : ∃ a ∈ upperSet m, (a.1 : ℕ) + a.2 = v.1 + v.2 := by
    by_cases h : (v.1 : ℕ) + v.2 ≤ 2 * m - 1
    · exact ⟨(⟨v.1 + v.2, by omega⟩, ⟨0, by omega⟩), (mem_upperSet _).2 (Or.inl rfl),
        by show (v.1 : ℕ) + v.2 + 0 = v.1 + v.2; omega⟩
    · exact ⟨(⟨v.1 + v.2 - (2 * m - 1), by omega⟩, ⟨2 * m - 1, by omega⟩),
        (mem_upperSet _).2 (Or.inr (by show 2 * m - 1 + 1 = 2 * m; omega)),
        by show (v.1 : ℕ) + v.2 - (2 * m - 1) + (2 * m - 1) = v.1 + v.2; omega⟩
  have hdv : d ≠ v := fun h => hv (h ▸ hdU)
  have hav : a ≠ v := fun h => hv (h ▸ haU)
  have hda : d ≠ a := by
    rintro rfl
    exact hdv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hdA : d ∈ (upperSet m).filter ((bishopGraph (2 * m)).Adj v) :=
    mem_filter.2 ⟨hdU, (adj_iff v d).2 ⟨hdv.symm, Or.inl (by omega)⟩⟩
  have haA : a ∈ (upperSet m).filter ((bishopGraph (2 * m)).Adj v) :=
    mem_filter.2 ⟨haU, (adj_iff v a).2 ⟨hav.symm, Or.inr (by omega)⟩⟩
  have := Finset.one_lt_card.2 ⟨d, hdA, a, haA, hda⟩
  omega

theorem bishop_twoDom_upper_bound (m : ℕ) (hm : 1 ≤ m) :
    IsKDom (bishopGraph (2 * m)) 2 (upperSet m) ∧ (upperSet m).card = 4 * m :=
  ⟨upperSet_isKDom m hm, upperSet_card m hm⟩

/-- **Burchett, Conjecture 5.1.** `γ_2(B_n) = 2n` for every even `n ≥ 2`. -/
theorem burchett_conjecture_5_1 (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    kDomNum (bishopGraph n) 2 = 2 * n := by
  obtain ⟨r, hr⟩ := heven
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨r, by omega⟩
  have hm : 1 ≤ m := by omega
  unfold kDomNum
  apply le_antisymm
  · exact Nat.sInf_le ⟨upperSet m, upperSet_isKDom m hm, by rw [upperSet_card m hm]; ring⟩
  · apply le_csInf (kDomSizes_nonempty _ _)
    rintro c ⟨S, hS, rfl⟩
    have := bishop_twoDom_lower_bound m hm S hS
    omega

end BurchettBishopTwoDomination
