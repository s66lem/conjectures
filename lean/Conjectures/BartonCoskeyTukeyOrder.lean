import Mathlib

/-!
# Minimum order of finite relations with `δ(A) = δ(A⊥) = n`

R. Barton, S. Coskey, P. Ellis, *Tukey morphisms between finite relations*,
Art Discrete Appl. Math. 9 (2026) #P3.08 (arXiv:2302.02772).

* A binary relation is `A = (A⁻, A⁺, A)` with `A ⊆ A⁻ × A⁺` (here `BinRel`, finite sides).
* Definition 1.1: `Y ⊆ A⁺` is dominating if every `a ∈ A⁻` has `y ∈ Y` with `a A y`; `δ(A)` is the
  least size of a dominating family, and `∞` if there is none (`domNum`, valued in `ℕ∞`).
* `A⊥ = (A⁺, A⁻, ¬Ǎ)`, where `y ¬Ǎ x` iff not `x A y` (`dual`).
* §5: the order of `A` is `max (|A⁻|, |A⁺|)` (`order`).
* Theorem 6.1: `Cₙ` (`canon n`) is the 2-ladder for `n = 2` and the block matrix of Figure 8
  for `n + 1`; `|Cₙ±| = n!` and `δ(Cₙ) = δ(Cₙ⊥) = n`.

**Question 6.2.** Is there a relation of order `< n!` with `δ(A) = δ(A⊥) = n`?
**Question 6.3.** If `A` has order `≤ n!`, `δ(A) = δ(A⊥) = n` and `A ≅ A⊥`, is `A ≅ Cₙ`?

Results:
* `no_subfactorial_le_three`: for `1 ≤ n ≤ 3` every such relation has order `≥ n!`.
* `block_lift`, `block_lift_selfDual`: the Figure 8 construction applied to any relation `M` with
  `δ(M) = δ(M⊥) = n` gives `δ = δ⊥ = n + 1`, multiplies the order by `n + 1` and keeps
  self-duality.
* `P19_domNum`, `P19_dual_domNum`: the Paley relation on `ZMod 19` has `δ = δ⊥ = 4`.
* `barton_question_6_2_iff`: for `n ≥ 1` the answer to Question 6.2 is yes iff `n ≥ 4`, with
  order `19 · n! / 24` (`paley_tower`).
* `Q20_selfDual`, `barton_question_6_3_false`: a self-dual circulant on `ZMod 20` with
  `δ = δ⊥ = 4`, lifted to self-dual relations of order `20 · n! / 24 < n!` for every `n ≥ 4`;
  these are not isomorphic to `Cₙ`.
-/

namespace BartonCoskeyTukeyOrder

open Nat

/-- A finite binary relation `(A⁻, A⁺, A)`. -/
structure BinRel where
  Neg : Type
  Pos : Type
  [finNeg : Fintype Neg]
  [finPos : Fintype Pos]
  rel : Neg → Pos → Prop

attribute [instance] BinRel.finNeg BinRel.finPos

/-- `Y ⊆ A⁺` is an `A`-dominating family. -/
def Dominating (A : BinRel) (Y : Finset A.Pos) : Prop :=
  ∀ a : A.Neg, ∃ y ∈ Y, A.rel a y

open Classical in
/-- The dominating number `δ(A)`: the least size of a dominating family, `⊤` if there is none. -/
noncomputable def domNum (A : BinRel) : ℕ∞ :=
  if h : ∃ k, ∃ Y : Finset A.Pos, Y.card = k ∧ Dominating A Y then (Nat.find h : ℕ∞) else ⊤

/-- The dual relation `A⊥ = (A⁺, A⁻, ¬Ǎ)`: `y A⊥ x` iff not `x A y`. -/
def dual (A : BinRel) : BinRel where
  Neg := A.Pos
  Pos := A.Neg
  rel y x := ¬ A.rel x y

/-- The order `max (|A⁻|, |A⁺|)`. -/
def order (A : BinRel) : ℕ := max (Fintype.card A.Neg) (Fintype.card A.Pos)

/-- Isomorphism of relations: bijections of both sides preserving the relation. -/
def Iso (A B : BinRel) : Prop :=
  ∃ (f : A.Neg ≃ B.Neg) (g : A.Pos ≃ B.Pos), ∀ x y, A.rel x y ↔ B.rel (f x) (g y)

/-- `A` is isomorphic to `A⊥`. -/
def IsSelfDual (A : BinRel) : Prop := Iso A (dual A)

/-! ## Basic facts about `δ` -/

theorem domNum_eq_iff (A : BinRel) (n : ℕ) :
    domNum A = n ↔ (∃ Y : Finset A.Pos, Y.card = n ∧ Dominating A Y) ∧
      ∀ Y : Finset A.Pos, Dominating A Y → n ≤ Y.card := by
  classical
  unfold domNum
  split_ifs with h
  · rw [ENat.natCast_inj, Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun Y hY => ?_⟩
      by_contra hlt
      exact h2 _ (not_le.mp hlt) ⟨Y, rfl, hY⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun m hm hex => ?_⟩
      obtain ⟨Y, hYc, hY⟩ := hex
      have := h2 Y hY
      omega
  · constructor
    · intro htop
      exact absurd htop.symm (ENat.natCast_ne_top n)
    · rintro ⟨⟨Y, hc, hY⟩, _⟩
      exact (h ⟨n, Y, hc, hY⟩).elim

theorem domNum_eq_of {A : BinRel} {n : ℕ} (Y : Finset A.Pos) (hYc : Y.card ≤ n)
    (hY : Dominating A Y) (hlb : ∀ Y : Finset A.Pos, Y.card < n → ¬ Dominating A Y) :
    domNum A = n := by
  rw [domNum_eq_iff]
  refine ⟨⟨Y, ?_, hY⟩, fun Z hZ => ?_⟩
  · by_contra hne
    exact hlb Y (lt_of_le_of_ne hYc hne) hY
  · by_contra hlt
    exact hlb Z (not_le.mp hlt) hZ

theorem lb_of_domNum_eq {A : BinRel} {n : ℕ} (h : domNum A = n) :
    ∀ Y : Finset A.Pos, Y.card < n → ¬ Dominating A Y := by
  intro Y hY hdom
  have := ((domNum_eq_iff A n).mp h).2 Y hdom
  omega

theorem exists_of_domNum_eq {A : BinRel} {n : ℕ} (h : domNum A = n) :
    ∃ Y : Finset A.Pos, Y.card = n ∧ Dominating A Y :=
  ((domNum_eq_iff A n).mp h).1

theorem card_pos_ge {A : BinRel} {n : ℕ} (h : domNum A = n) : n ≤ Fintype.card A.Pos := by
  obtain ⟨Y, hYc, -⟩ := exists_of_domNum_eq h
  rw [← hYc]
  exact Finset.card_le_univ Y

theorem not_dominating_iff (A : BinRel) (Y : Finset A.Pos) :
    ¬ Dominating A Y ↔ ∃ x : A.Neg, ∀ y ∈ Y, ¬ A.rel x y := by
  unfold Dominating
  constructor
  · intro h
    push Not at h
    exact h
  · rintro ⟨x, hx⟩ h
    obtain ⟨y, hy, hr⟩ := h x
    exact hx y hy hr

theorem not_dominating_dual_iff (A : BinRel) (X : Finset A.Neg) :
    ¬ Dominating (dual A) X ↔ ∃ y : A.Pos, ∀ x ∈ X, A.rel x y := by
  unfold Dominating
  constructor
  · intro h
    push Not at h
    obtain ⟨y, hy⟩ := h
    refine ⟨y, fun x hx => ?_⟩
    by_contra hc
    exact hy x hx hc
  · rintro ⟨y, hy⟩ h
    obtain ⟨x, hx, hr⟩ := h y
    exact hr (hy x hx)

theorem domNum_of_iso {A B : BinRel} (h : Iso A B) {n : ℕ} (hA : domNum A = n) :
    domNum B = n := by
  classical
  obtain ⟨f, g, hfg⟩ := h
  obtain ⟨Y, hYc, hY⟩ := exists_of_domNum_eq hA
  have lb := lb_of_domNum_eq hA
  refine domNum_eq_of (Y.map g.toEmbedding) (le_of_eq (by rw [Finset.card_map, hYc])) ?_ ?_
  · intro b
    obtain ⟨y, hy, hr⟩ := hY (f.symm b)
    refine ⟨g y, Finset.mem_map_of_mem _ hy, ?_⟩
    have := (hfg (f.symm b) y).1 hr
    rwa [Equiv.apply_symm_apply] at this
  · intro Z hZ hdom
    apply lb (Z.map g.symm.toEmbedding) (by rwa [Finset.card_map])
    intro a
    obtain ⟨z, hz, hr⟩ := hdom (f a)
    refine ⟨g.symm z, Finset.mem_map_of_mem _ hz, ?_⟩
    rw [hfg, Equiv.apply_symm_apply]
    exact hr

theorem order_of_iso {A B : BinRel} (h : Iso A B) : order A = order B := by
  obtain ⟨f, g, -⟩ := h
  unfold order
  rw [Fintype.card_congr f, Fintype.card_congr g]

/-! ## The block lift (Figure 8) -/

/-- Figure 8 with `n + 1` block rows and columns: block `(b, c)` is `J` if `c = b`, `O` if
`c = b + 1` (mod `n + 1`), and a copy of `A` otherwise. -/
def lift (n : ℕ) (A : BinRel) : BinRel where
  Neg := Fin (n + 1) × A.Neg
  Pos := Fin (n + 1) × A.Pos
  rel p q := q.1 = p.1 ∨ (q.1 ≠ p.1 + 1 ∧ A.rel p.2 q.2)

theorem fin_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (n + 1)) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact one_ne_zero

open Fin.NatCast in
/-- A nonempty proper subset of `Fin (n + 1)` has an element `c` with `c - 1` outside it. -/
theorem exists_mem_sub_one_not_mem {n : ℕ} (S : Finset (Fin (n + 1))) (hne : S.Nonempty)
    (hcard : S.card < n + 1) : ∃ c ∈ S, c - 1 ∉ S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := hne
  have hall : ∀ k : ℕ, c - (k : Fin (n + 1)) ∈ S := by
    intro k
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      have := hcon _ ih
      rwa [Nat.cast_succ, ← sub_sub]
  have huniv : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro d
    have := hall (c - d).val
    rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  exact lt_irrefl _ hcard

theorem lift_oneCol {n : ℕ} {A : BinRel} (hP : Nonempty A.Pos)
    (h : ∀ X : Finset A.Neg, X.card < n → ∃ y, ∀ x ∈ X, A.rel x y) :
    ∀ X : Finset (lift n A).Neg, X.card < n + 1 →
      ∃ q : (lift n A).Pos, ∀ p ∈ X, (lift n A).rel p q := by
  classical
  intro X hX
  rcases X.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨y⟩ := hP
    exact ⟨((0 : Fin (n + 1)), y), by simp⟩
  · obtain ⟨c, hcS, hc1⟩ := exists_mem_sub_one_not_mem (X.image Prod.fst) (hne.image _)
      (lt_of_le_of_lt Finset.card_image_le hX)
    obtain ⟨⟨b0, x0⟩, hb0X, hb0c⟩ := Finset.mem_image.mp hcS
    have hcard : ((X.filter (fun p => p.1 ≠ c)).image Prod.snd).card < n := by
      have h1 : ((X.filter (fun p => p.1 ≠ c)).image Prod.snd).card ≤
          (X.filter (fun p => p.1 ≠ c)).card := Finset.card_image_le
      have h2 : (X.filter (fun p => p.1 ≠ c)).card < X.card := by
        apply Finset.card_lt_card
        exact Finset.filter_ssubset.mpr ⟨(b0, x0), hb0X, fun hne => hne hb0c⟩
      omega
    obtain ⟨y, hy⟩ := h _ hcard
    refine ⟨(c, y), ?_⟩
    rintro ⟨b, x⟩ hbx
    show c = b ∨ (c ≠ b + 1 ∧ A.rel x y)
    by_cases hb : b = c
    · exact Or.inl hb.symm
    · right
      refine ⟨?_, hy x ?_⟩
      · intro hcb
        apply hc1
        rw [hcb, add_sub_cancel_right]
        exact Finset.mem_image.mpr ⟨(b, x), hbx, rfl⟩
      · exact Finset.mem_image.mpr ⟨(b, x), Finset.mem_filter.mpr ⟨hbx, hb⟩, rfl⟩

theorem lift_zeroRow {n : ℕ} {A : BinRel} (hN : Nonempty A.Neg)
    (h : ∀ Y : Finset A.Pos, Y.card < n → ∃ x, ∀ y ∈ Y, ¬ A.rel x y) :
    ∀ Y : Finset (lift n A).Pos, Y.card < n + 1 →
      ∃ p : (lift n A).Neg, ∀ q ∈ Y, ¬ (lift n A).rel p q := by
  classical
  intro Y hY
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨x⟩ := hN
    exact ⟨((0 : Fin (n + 1)), x), by simp⟩
  · obtain ⟨c, hcT, hc1⟩ := exists_mem_sub_one_not_mem (Y.image Prod.fst) (hne.image _)
      (lt_of_le_of_lt Finset.card_image_le hY)
    obtain ⟨⟨c0, y0⟩, hc0Y, hc0c⟩ := Finset.mem_image.mp hcT
    have hcard : ((Y.filter (fun q => q.1 ≠ c)).image Prod.snd).card < n := by
      have h1 : ((Y.filter (fun q => q.1 ≠ c)).image Prod.snd).card ≤
          (Y.filter (fun q => q.1 ≠ c)).card := Finset.card_image_le
      have h2 : (Y.filter (fun q => q.1 ≠ c)).card < Y.card := by
        apply Finset.card_lt_card
        exact Finset.filter_ssubset.mpr ⟨(c0, y0), hc0Y, fun hne => hne hc0c⟩
      omega
    obtain ⟨x, hx⟩ := h _ hcard
    refine ⟨(c - 1, x), ?_⟩
    rintro ⟨c', y⟩ hcy
    show ¬ (c' = c - 1 ∨ (c' ≠ c - 1 + 1 ∧ A.rel x y))
    rintro (h1 | ⟨h2, h3⟩)
    · apply hc1
      rw [← h1]
      exact Finset.mem_image.mpr ⟨(c', y), hcy, rfl⟩
    · rw [sub_add_cancel] at h2
      exact hx y (Finset.mem_image.mpr ⟨(c', y), Finset.mem_filter.mpr ⟨hcy, h2⟩, rfl⟩) h3

/-- `c ↦ (c, z)`. -/
def blockEmb (n : ℕ) {α : Type} (z : α) : Fin (n + 1) ↪ Fin (n + 1) × α :=
  ⟨fun c => (c, z), fun _ _ h => congrArg Prod.fst h⟩

theorem card_blockEmb (n : ℕ) {α : Type} (z : α) :
    (Finset.univ.map (blockEmb n z)).card = n + 1 := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem lift_dominating {n : ℕ} {A : BinRel} (y0 : A.Pos) :
    Dominating (lift n A) (Finset.univ.map (blockEmb n y0)) := by
  rintro ⟨b, x⟩
  exact ⟨(b, y0), Finset.mem_map_of_mem _ (Finset.mem_univ b), Or.inl rfl⟩

theorem lift_dual_dominating {n : ℕ} {A : BinRel} (hn : 1 ≤ n) (x0 : A.Neg) :
    Dominating (dual (lift n A)) (Finset.univ.map (blockEmb n x0)) := by
  rintro ⟨c, y⟩
  refine ⟨(c - 1, x0), Finset.mem_map_of_mem _ (Finset.mem_univ (c - 1)), ?_⟩
  show ¬ (c = c - 1 ∨ (c ≠ c - 1 + 1 ∧ A.rel x0 y))
  rintro (h1 | ⟨h2, -⟩)
  · exact fin_one_ne_zero hn (sub_eq_self.mp h1.symm)
  · exact h2 (sub_add_cancel c 1).symm

theorem order_lift (n : ℕ) (A : BinRel) : order (lift n A) = (n + 1) * order A := by
  show max (Fintype.card (Fin (n + 1) × A.Neg)) (Fintype.card (Fin (n + 1) × A.Pos)) =
    (n + 1) * max (Fintype.card A.Neg) (Fintype.card A.Pos)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rcases le_total (Fintype.card A.Neg) (Fintype.card A.Pos) with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul le_rfl h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul le_rfl h)]

/-- The block lift raises `δ` and `δ⊥` from `n` to `n + 1` and multiplies the order by
`n + 1`. -/
theorem block_lift {n : ℕ} {A : BinRel} (hn : 1 ≤ n) (hA : domNum A = n)
    (hAd : domNum (dual A) = n) :
    domNum (lift n A) = ((n + 1 : ℕ) : ℕ∞) ∧ domNum (dual (lift n A)) = ((n + 1 : ℕ) : ℕ∞) ∧
      order (lift n A) = (n + 1) * order A := by
  classical
  have lb := lb_of_domNum_eq hA
  have lbd := lb_of_domNum_eq hAd
  obtain ⟨x0, -⟩ := (not_dominating_iff A ∅).mp (lb ∅ (by rw [Finset.card_empty]; omega))
  obtain ⟨y0, -⟩ := (not_dominating_dual_iff A ∅).mp (lbd ∅ (by rw [Finset.card_empty]; omega))
  have hrow : ∀ Y : Finset A.Pos, Y.card < n → ∃ x, ∀ y ∈ Y, ¬ A.rel x y :=
    fun Y hY => (not_dominating_iff A Y).mp (lb Y hY)
  have hcol : ∀ X : Finset A.Neg, X.card < n → ∃ y, ∀ x ∈ X, A.rel x y :=
    fun X hX => (not_dominating_dual_iff A X).mp (lbd X hX)
  refine ⟨?_, ?_, order_lift n A⟩
  · refine domNum_eq_of (A := lift n A) _ (le_of_eq (card_blockEmb n y0))
      (lift_dominating y0) ?_
    intro Y hY
    exact (not_dominating_iff (lift n A) Y).mpr (lift_zeroRow ⟨x0⟩ hrow Y hY)
  · refine domNum_eq_of (A := dual (lift n A)) _ (le_of_eq (card_blockEmb n x0))
      (lift_dual_dominating hn x0) ?_
    intro X hX
    exact (not_dominating_dual_iff (lift n A) X).mpr (lift_oneCol ⟨y0⟩ hcol X hX)

/-- The block lift of a self-dual relation is self-dual. -/
theorem block_lift_selfDual {n : ℕ} {A : BinRel} (hn : 1 ≤ n) (h : IsSelfDual A) :
    IsSelfDual (lift n A) := by
  obtain ⟨e₁, e₂, he₁e₂⟩ := h
  refine ⟨Equiv.prodCongr (Equiv.refl _) e₁, Equiv.prodCongr (Equiv.subRight 1) e₂, ?_⟩
  rintro ⟨b, x⟩ ⟨c, y⟩
  show (c = b ∨ (c ≠ b + 1 ∧ A.rel x y)) ↔
    ¬ (b = c - 1 ∨ (b ≠ c - 1 + 1 ∧ A.rel (e₂ y) (e₁ x)))
  have key : ¬ A.rel (e₂ y) (e₁ x) ↔ A.rel x y := (he₁e₂ x y).symm
  have hne : c - 1 ≠ c := fun e => fin_one_ne_zero hn (sub_eq_self.mp e)
  rw [sub_add_cancel]
  by_cases hcb : c = b
  · subst hcb
    constructor
    · rintro - (e | ⟨e, -⟩)
      · exact hne e.symm
      · exact e rfl
    · intro _
      exact Or.inl rfl
  · by_cases hcb1 : c = b + 1
    · have hb : b = c - 1 := by rw [hcb1, add_sub_cancel_right]
      constructor
      · rintro (e | ⟨e, -⟩)
        · exact absurd e hcb
        · exact absurd hcb1 e
      · intro e
        exact (e (Or.inl hb)).elim
    · have hb : b ≠ c - 1 := fun e => hcb1 (by rw [e, sub_add_cancel])
      constructor
      · rintro (e | ⟨-, e⟩)
        · exact absurd e hcb
        · rintro (e' | ⟨-, e'⟩)
          · exact hb e'
          · exact key.mpr e e'
      · intro e
        refine Or.inr ⟨hcb1, key.mp ?_⟩
        intro e'
        exact e (Or.inr ⟨fun e'' => hcb e''.symm, e'⟩)

/-! ## The canonical relations `Cₙ` (Theorem 6.1) -/

/-- The 2-ladder: the identity relation on `Fin 2`. -/
def ladder2 : BinRel where
  Neg := Fin 2
  Pos := Fin 2
  rel x y := x = y

/-- `Cₙ` from the proof of Theorem 6.1: `C₂` is the 2-ladder and `Cₙ₊₁` is Figure 8 applied
to `Cₙ`. Values below `2` are set to the 2-ladder and not used. -/
def canon : ℕ → BinRel
  | 0 => ladder2
  | 1 => ladder2
  | 2 => ladder2
  | n + 3 => lift (n + 2) (canon (n + 2))

theorem ladder2_spec :
    order ladder2 = 2 ∧ domNum ladder2 = (2 : ℕ) ∧ domNum (dual ladder2) = (2 : ℕ) ∧
      IsSelfDual ladder2 := by
  have hord : order ladder2 = 2 := by
    show max (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2
    rw [Fintype.card_fin, max_self]
  refine ⟨hord, ?_, ?_, ?_⟩
  · refine domNum_eq_of (A := ladder2) (Finset.univ : Finset (Fin 2)) (by decide +kernel)
      (fun x => ⟨x, Finset.mem_univ _, rfl⟩) ?_
    have h : ∀ Y : Finset (Fin 2), Y.card < 2 → ¬ ∀ x : Fin 2, ∃ y ∈ Y, x = y := by decide +kernel
    exact h
  · refine domNum_eq_of (A := dual ladder2) (Finset.univ : Finset (Fin 2)) (by decide +kernel) ?_ ?_
    · have h : ∀ y : Fin 2, ∃ x ∈ (Finset.univ : Finset (Fin 2)), ¬ x = y := by decide +kernel
      exact h
    · have h : ∀ X : Finset (Fin 2), X.card < 2 → ¬ ∀ y : Fin 2, ∃ x ∈ X, ¬ x = y := by
        decide +kernel
      exact h
  · refine ⟨Equiv.refl (Fin 2), (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2), ?_⟩
    have h : ∀ x y : Fin 2, x = y ↔ ¬ (Equiv.swap (0 : Fin 2) 1 y = x) := by decide +kernel
    exact h

/-- Theorem 6.1 of the paper: `|Cₙ±| = n!`, `δ(Cₙ) = δ(Cₙ⊥) = n`, and `Cₙ ≅ Cₙ⊥`. -/
theorem canon_spec (n : ℕ) (hn : 2 ≤ n) :
    order (canon n) = n ! ∧ domNum (canon n) = n ∧ domNum (dual (canon n)) = n ∧
      IsSelfDual (canon n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => exact ladder2_spec
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨l1, l2, l3⟩ := block_lift (n := k + 2) (by omega) h2 h3
    refine ⟨?_, l1, l2, block_lift_selfDual (by omega) h4⟩
    show order (lift (k + 2) (canon (k + 2))) = (k + 2 + 1)!
    rw [l3, h1]
    exact (Nat.factorial_succ (k + 2)).symm

/-! ## `n ≤ 3` -/

open Classical in
/-- The row `{y | x A y}`. -/
noncomputable def rowSet (A : BinRel) (x : A.Neg) : Finset A.Pos :=
  Finset.univ.filter (fun y => A.rel x y)

theorem mem_rowSet {A : BinRel} {x : A.Neg} {y : A.Pos} : y ∈ rowSet A x ↔ A.rel x y := by
  simp [rowSet]

/-- `δ(A) = δ(A⊥) = 3` forces order at least `6`. -/
theorem order_ge_six (A : BinRel) (hA : domNum A = (3 : ℕ)) (hAd : domNum (dual A) = (3 : ℕ)) :
    6 ≤ order A := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨hN, hP⟩ := max_lt_iff.mp hlt
  have hP3 := card_pos_ge hA
  have lb := lb_of_domNum_eq hA
  have lbd := lb_of_domNum_eq hAd
  have inter : ∀ x x' : A.Neg, ∃ y, A.rel x y ∧ A.rel x' y := by
    intro x x'
    obtain ⟨y, hy⟩ := (not_dominating_dual_iff A {x, x'}).mp
      (lbd {x, x'} (lt_of_le_of_lt Finset.card_le_two (by norm_num)))
    exact ⟨y, hy x (by simp), hy x' (by simp)⟩
  have big : ∀ x, 3 ≤ (rowSet A x).card := by
    intro x
    by_contra h
    push Not at h
    obtain ⟨x', hx'⟩ := (not_dominating_iff A (rowSet A x)).mp (lb _ h)
    obtain ⟨y, h1, h2⟩ := inter x x'
    exact hx' y (mem_rowSet.mpr h1) h2
  obtain ⟨x0, -⟩ := (not_dominating_iff A ∅).mp (lb ∅ (by rw [Finset.card_empty]; omega))
  have : Nonempty A.Neg := ⟨x0⟩
  have disj : ∀ Y : Finset A.Pos, Y.card = 2 → ∃ x, ∀ y ∈ Y, ¬ A.rel x y :=
    fun Y hY => (not_dominating_iff A Y).mp (lb Y (by omega))
  choose! r hr using disj
  have hR : ∀ Y : Finset A.Pos, Y.card = 2 → rowSet A (r Y) = Yᶜ := by
    intro Y hY
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_compl]
      intro hyY
      exact hr Y hY y hyY (mem_rowSet.mp hy)
    · rw [Finset.card_compl, hY]
      have := big (r Y)
      omega
  have hS2 : (Finset.univ.powersetCard 2 : Finset (Finset A.Pos)).card =
      Nat.choose (Fintype.card A.Pos) 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hpos : 0 < (Finset.univ.powersetCard 2 : Finset (Finset A.Pos)).card := by
    rw [hS2]
    exact Nat.choose_pos (by omega)
  obtain ⟨Y0, hY0⟩ := Finset.card_pos.mp hpos
  have hY0c : Y0.card = 2 := (Finset.mem_powersetCard.mp hY0).2
  have h5 : Fintype.card A.Pos = 5 := by
    have h1 := big (r Y0)
    rw [hR Y0 hY0c, Finset.card_compl, hY0c] at h1
    omega
  have hinj : (Finset.univ.powersetCard 2 : Finset (Finset A.Pos)).card ≤
      (Finset.univ : Finset A.Neg).card := by
    apply Finset.card_le_card_of_injOn r
    · intro Y _
      simp
    · intro Y1 hY1 Y2 hY2 heq
      have c1 : Y1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hY1)).2
      have c2 : Y2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hY2)).2
      apply compl_injective
      rw [← hR Y1 c1, ← hR Y2 c2, heq]
  rw [hS2, h5, Finset.card_univ] at hinj
  have h10 : Nat.choose 5 2 = 10 := by decide +kernel
  omega

/-- Question 6.2 has a negative answer for `1 ≤ n ≤ 3`. -/
theorem no_subfactorial_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (A : BinRel)
    (hA : domNum A = n) (hAd : domNum (dual A) = n) : n ! ≤ order A := by
  have hP : Fintype.card A.Pos ≤ order A := le_max_right _ _
  have hc := card_pos_ge hA
  interval_cases n
  · show 1 ≤ order A
    omega
  · show 2 ≤ order A
    omega
  · exact order_ge_six A hA hAd

/-! ## Paley relation on `ZMod 19` -/

/-- The nonzero squares mod 19. -/
def QR19 : Finset (ZMod 19) := {1, 4, 5, 6, 7, 9, 11, 16, 17}

theorem QR19_spec (q : ZMod 19) : q ∈ QR19 ↔ q ≠ 0 ∧ IsSquare q := by
  have h : ∀ q : ZMod 19, q ∈ QR19 ↔ q ≠ 0 ∧ ∃ r : ZMod 19, q = r * r := by decide +kernel
  exact h q

/-- The Paley relation: `x A y` iff `y - x` is a nonzero square mod 19. -/
def P19 : BinRel where
  Neg := ZMod 19
  Pos := ZMod 19
  rel x y := y - x ∈ QR19

theorem P19_rel_iff (x y : ZMod 19) : P19.rel x y ↔ y - x ≠ 0 ∧ IsSquare (y - x) :=
  QR19_spec (y - x)

theorem QR19_zero : (0 : ZMod 19) ∉ QR19 := by decide +kernel

theorem QR19_one : (1 : ZMod 19) ∈ QR19 := by decide +kernel

theorem QR19_mul : ∀ a b : ZMod 19, a ∈ QR19 → b ∈ QR19 → a * b ∈ QR19 := by decide +kernel

theorem QR19_neg : ∀ a : ZMod 19, a ∈ QR19 → -a ∉ QR19 := by decide +kernel

theorem QR19_dich : ∀ a : ZMod 19, a ≠ 0 → a ∈ QR19 ∨ -a ∈ QR19 := by decide +kernel

theorem ZMod19_inv : ∀ d : ZMod 19, d ≠ 0 → ∃ e : ZMod 19, d * e = 1 := by decide +kernel

/-- Witnesses for the normalized triples `{0, 1, c}` (17 cases `c = 2, …, 18`, plus the
degenerate `c = 0, 1`). -/
theorem paley_base : ∀ c : ZMod 19, ∃ w : ZMod 19, w ∈ QR19 ∧ w - 1 ∈ QR19 ∧ w - c ∈ QR19 := by
  decide +kernel

/-- Affine reduction: if `b - a` is a nonzero square, `x ↦ a + (b - a) x` maps `{0, 1, c'}` to
`{a, b, c}` and multiplies differences by a square. -/
theorem paley_key (a b c : ZMod 19) (hab : b - a ∈ QR19) :
    ∃ w, w - a ∈ QR19 ∧ w - b ∈ QR19 ∧ w - c ∈ QR19 := by
  have hd : b - a ≠ 0 := fun h => QR19_zero (h ▸ hab)
  obtain ⟨e, he⟩ := ZMod19_inv (b - a) hd
  obtain ⟨w, h1, h2, h3⟩ := paley_base ((c - a) * e)
  refine ⟨a + (b - a) * w, ?_, ?_, ?_⟩
  · have : a + (b - a) * w - a = (b - a) * w := by ring
    rw [this]
    exact QR19_mul _ _ hab h1
  · have : a + (b - a) * w - b = (b - a) * (w - 1) := by ring
    rw [this]
    exact QR19_mul _ _ hab h2
  · have : a + (b - a) * w - c = (b - a) * (w - (c - a) * e) := by
      linear_combination (c - a) * he
    rw [this]
    exact QR19_mul _ _ hab h3

/-- Every three points of `ZMod 19` have a common out-neighbour in the Paley tournament. -/
theorem paley_S3 (a b c : ZMod 19) : ∃ w, w - a ∈ QR19 ∧ w - b ∈ QR19 ∧ w - c ∈ QR19 := by
  by_cases hab : b - a = 0
  · rw [sub_eq_zero.mp hab]
    obtain ⟨w, h1, -, h3⟩ := paley_key a (a + 1) c (by rw [add_sub_cancel_left]; exact QR19_one)
    exact ⟨w, h1, h1, h3⟩
  · rcases QR19_dich _ hab with h | h
    · exact paley_key a b c h
    · rw [neg_sub] at h
      obtain ⟨w, h1, h2, h3⟩ := paley_key b a c h
      exact ⟨w, h2, h1, h3⟩

theorem cover3 {α : Type} [DecidableEq α] (d : α) (Y : Finset α) (h : Y.card ≤ 3) :
    ∃ a b c : α, ∀ y ∈ Y, y = a ∨ y = b ∨ y = c := by
  obtain ⟨k, hk⟩ : ∃ k, Y.card = k := ⟨_, rfl⟩
  rw [hk] at h
  interval_cases k
  · rw [Finset.card_eq_zero] at hk
    subst hk
    exact ⟨d, d, d, by simp⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
    exact ⟨a, a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp hk
    refine ⟨a, b, b, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.mp hk
    refine ⟨a, b, c, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))

theorem P19_dom : ∀ x : ZMod 19, ∃ y ∈ ({0, 1, 2, 4} : Finset (ZMod 19)), y - x ∈ QR19 := by
  decide +kernel

theorem P19_dual_dom :
    ∀ y : ZMod 19, ∃ x ∈ ({0, 1, 2, 4} : Finset (ZMod 19)), ¬ (y - x ∈ QR19) := by
  decide +kernel

theorem paley_zeroRow (Y : Finset (ZMod 19)) (hY : Y.card < 4) :
    ∃ x : ZMod 19, ∀ y ∈ Y, ¬ (y - x ∈ QR19) := by
  obtain ⟨a, b, c, habc⟩ := cover3 (0 : ZMod 19) Y (by omega)
  obtain ⟨w, h1, h2, h3⟩ := paley_S3 a b c
  have hneg : ∀ v : ZMod 19, w - v ∈ QR19 → ¬ (v - w ∈ QR19) := by
    intro v hv
    have := QR19_neg _ hv
    rwa [neg_sub] at this
  refine ⟨w, fun y hy => ?_⟩
  rcases habc y hy with e | e | e <;> rw [e]
  · exact hneg _ h1
  · exact hneg _ h2
  · exact hneg _ h3

theorem paley_oneCol (X : Finset (ZMod 19)) (hX : X.card < 4) :
    ∃ y : ZMod 19, ∀ x ∈ X, y - x ∈ QR19 := by
  obtain ⟨a, b, c, habc⟩ := cover3 (0 : ZMod 19) X (by omega)
  obtain ⟨w, h1, h2, h3⟩ := paley_S3 a b c
  refine ⟨w, fun x hx => ?_⟩
  rcases habc x hx with e | e | e <;> rw [e]
  · exact h1
  · exact h2
  · exact h3

theorem P19_domNum : domNum P19 = (4 : ℕ) := by
  refine domNum_eq_of (A := P19) ({0, 1, 2, 4} : Finset (ZMod 19)) (by decide +kernel)
    P19_dom ?_
  intro Y hY
  exact (not_dominating_iff P19 Y).mpr (paley_zeroRow Y hY)

theorem P19_dual_domNum : domNum (dual P19) = (4 : ℕ) := by
  refine domNum_eq_of (A := dual P19) ({0, 1, 2, 4} : Finset (ZMod 19)) (by decide +kernel)
    P19_dual_dom ?_
  intro X hX
  exact (not_dominating_dual_iff P19 X).mpr (paley_oneCol X hX)

theorem P19_order : order P19 = 19 := by
  show max (Fintype.card (ZMod 19)) (Fintype.card (ZMod 19)) = 19
  rw [ZMod.card, max_self]

/-! ## Iterated lifts -/

/-- `tower A k` is `A` lifted `k` times, starting from `δ = 4`. -/
def tower (A : BinRel) : ℕ → BinRel
  | 0 => A
  | k + 1 => lift (k + 4) (tower A k)

theorem tower_spec (A : BinRel) (hA : domNum A = (4 : ℕ)) (hAd : domNum (dual A) = (4 : ℕ))
    (k : ℕ) :
    domNum (tower A k) = ((k + 4 : ℕ) : ℕ∞) ∧ domNum (dual (tower A k)) = ((k + 4 : ℕ) : ℕ∞) ∧
      order (tower A k) * 24 = order A * (k + 4)! := by
  induction k with
  | zero => exact ⟨hA, hAd, by rw [show (0 + 4)! = 24 from rfl]; rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨l1, l2, l3⟩ := block_lift (n := k + 4) (by omega) h1 h2
    refine ⟨l1, l2, ?_⟩
    calc order (tower A (k + 1)) * 24 = (k + 5) * (order (tower A k) * 24) := by
          show order (lift (k + 4) (tower A k)) * 24 = _
          rw [l3]
          ring
      _ = (k + 5) * (order A * (k + 4)!) := by rw [h3]
      _ = order A * (k + 1 + 4)! := by
          rw [show (k + 1 + 4)! = (k + 4 + 1) * (k + 4)! from Nat.factorial_succ (k + 4)]
          ring

theorem tower_selfDual (A : BinRel) (h : IsSelfDual A) (k : ℕ) : IsSelfDual (tower A k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact block_lift_selfDual (n := k + 4) (by omega) ih

/-- For every `n ≥ 4` there is a relation of order `19 · n! / 24` with `δ = δ⊥ = n`. -/
theorem paley_tower (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : BinRel, order A * 24 = 19 * n ! ∧ domNum A = n ∧ domNum (dual A) = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨h1, h2, h3⟩ := tower_spec P19 P19_domNum P19_dual_domNum k
  exact ⟨tower P19 k, by rw [h3, P19_order], h1, h2⟩

/-- **Question 6.2.** For `n ≥ 1` there is a relation of order `< n!` with `δ(A) = δ(A⊥) = n`
if and only if `n ≥ 4`. -/
theorem barton_question_6_2_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ A : BinRel, order A < n ! ∧ domNum A = n ∧ domNum (dual A) = n) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨A, hord, hA, hAd⟩
    by_contra h
    have := no_subfactorial_le_three hn (by omega) A hA hAd
    omega
  · intro h4
    obtain ⟨A, hord, hA, hAd⟩ := paley_tower n h4
    have := Nat.factorial_pos n
    exact ⟨A, by omega, hA, hAd⟩

/-! ## Self-dual circulant on `ZMod 20` -/

def D20 : Finset (ZMod 20) := {1, 2, 5, 9, 10, 12, 13, 14, 15, 19}

/-- The complement of `D20` is `3 · D20 + 1`. -/
theorem D20_compl : ∀ z : ZMod 20, z ∉ D20 ↔ ∃ d ∈ D20, z = 3 * d + 1 := by decide +kernel

/-- The circulant relation `x A y` iff `y - x ∈ D20`. -/
def Q20 : BinRel where
  Neg := ZMod 20
  Pos := ZMod 20
  rel x y := y - x ∈ D20

theorem Q20_base : ∀ b c : ZMod 20,
    ∃ w : ZMod 20, ¬ (0 - w ∈ D20) ∧ ¬ (b - w ∈ D20) ∧ ¬ (c - w ∈ D20) := by
  decide +kernel

theorem Q20_dom : ∀ x : ZMod 20, ∃ y ∈ ({0, 1, 2, 3} : Finset (ZMod 20)), y - x ∈ D20 := by
  decide +kernel

theorem Q20_zeroRow (Y : Finset (ZMod 20)) (hY : Y.card < 4) :
    ∃ x : ZMod 20, ∀ y ∈ Y, ¬ (y - x ∈ D20) := by
  obtain ⟨a, b, c, habc⟩ := cover3 (0 : ZMod 20) Y (by omega)
  obtain ⟨w, h1, h2, h3⟩ := Q20_base (b - a) (c - a)
  refine ⟨w + a, fun y hy => ?_⟩
  rcases habc y hy with e | e | e <;> rw [e]
  · rwa [show a - (w + a) = 0 - w by ring]
  · rwa [show b - (w + a) = b - a - w by ring]
  · rwa [show c - (w + a) = c - a - w by ring]

theorem Q20_domNum : domNum Q20 = (4 : ℕ) := by
  refine domNum_eq_of (A := Q20) ({0, 1, 2, 3} : Finset (ZMod 20)) (by decide +kernel)
    Q20_dom ?_
  intro Y hY
  exact (not_dominating_iff Q20 Y).mpr (Q20_zeroRow Y hY)

/-- `x ↦ -7x` on `ZMod 20`. -/
def Q20f : ZMod 20 ≃ ZMod 20 where
  toFun x := -7 * x
  invFun x := -3 * x
  left_inv := by
    intro x
    revert x
    decide +kernel
  right_inv := by
    intro x
    revert x
    decide +kernel

/-- `y ↦ -7y + 7` on `ZMod 20`. -/
def Q20g : ZMod 20 ≃ ZMod 20 where
  toFun y := -7 * y + 7
  invFun x := -3 * x + 1
  left_inv := by
    intro x
    revert x
    decide +kernel
  right_inv := by
    intro x
    revert x
    decide +kernel

/-- `Q20 ≅ Q20⊥` via `x ↦ -7x` on `A⁻` and `y ↦ -7y + 7` on `A⁺`. -/
theorem Q20_selfDual : IsSelfDual Q20 := by
  refine ⟨Q20f, Q20g, ?_⟩
  have h : ∀ x y : ZMod 20, y - x ∈ D20 ↔ ¬ ((-7 * x) - (-7 * y + 7) ∈ D20) := by
    decide +kernel
  exact h

theorem Q20_dual_domNum : domNum (dual Q20) = (4 : ℕ) :=
  domNum_of_iso Q20_selfDual Q20_domNum

theorem Q20_order : order Q20 = 20 := by
  show max (Fintype.card (ZMod 20)) (Fintype.card (ZMod 20)) = 20
  rw [ZMod.card, max_self]

/-- For every `n ≥ 4` there is a self-dual relation of order `20 · n! / 24` with
`δ = δ⊥ = n`. -/
theorem selfDual_tower (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : BinRel, order A * 24 = 20 * n ! ∧ domNum A = n ∧ domNum (dual A) = n ∧
      IsSelfDual A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨h1, h2, h3⟩ := tower_spec Q20 Q20_domNum Q20_dual_domNum k
  exact ⟨tower Q20 k, by rw [h3, Q20_order], h1, h2, tower_selfDual Q20 Q20_selfDual k⟩

/-- **Question 6.3.** For every `n ≥ 4` there is a self-dual relation of order `< n!` with
`δ(A) = δ(A⊥) = n` that is not isomorphic to `Cₙ`. -/
theorem barton_question_6_3_false (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : BinRel, order A < n ! ∧ domNum A = n ∧ domNum (dual A) = n ∧ IsSelfDual A ∧
      ¬ Iso A (canon n) := by
  obtain ⟨A, hord, hA, hAd, hsd⟩ := selfDual_tower n hn
  have hpos := Nat.factorial_pos n
  have hlt : order A < n ! := by omega
  refine ⟨A, hlt, hA, hAd, hsd, fun hiso => ?_⟩
  have h1 := order_of_iso hiso
  rw [(canon_spec n (by omega)).1] at h1
  omega

/-- **Question 6.3**, as stated: the implication fails for every `n ≥ 4`. -/
theorem barton_question_6_3_negative (n : ℕ) (hn : 4 ≤ n) :
    ¬ ∀ A : BinRel, order A ≤ n ! → domNum A = n → domNum (dual A) = n → IsSelfDual A →
      Iso A (canon n) := by
  intro h
  obtain ⟨A, hord, hA, hAd, hsd, hni⟩ := barton_question_6_3_false n hn
  exact hni (h A hord.le hA hAd hsd)

end BartonCoskeyTukeyOrder
