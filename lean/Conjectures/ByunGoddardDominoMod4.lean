import Mathlib

/-!
# One-hole domino tilings of odd rectangles modulo 4

Byun and Goddard (*Bull. Inst. Combin. Appl.* 107 (2026), 32–43, `arXiv:2502.05918`),
Conjecture 2: for odd `r, c` and an even white hole `h`, the number `a(r, c; h)` of domino tilings
of the `r × c` board minus `h` is a multiple of `4`, except sometimes when `r ≡ c ≡ 3 (mod 4)`.

Coordinates are `1`-indexed; white is the majority colour (`row + col` even) and an even white
cell has both coordinates even.

* `byun_goddard_conjecture_2`: `a(r, c; (2i, 2j)) ≡ 2 (mod 4)` iff `r ≡ c ≡ 3 (mod 4)`, `i, j` odd
  and `gcd(r + 1, c + 1) = 4`.
* `four_dvd_tilingCount`: the conjecture as stated.
* `theorem_A`: `a(r, c; (2i, 2j)) ≡ 2 a((r-1)/2, (c-1)/2; (i, j)) (mod 4)`.
* `spanningTreeCount_grid_odd_iff`: `P_p □ P_q` has an odd number of spanning trees iff
  `gcd(p, q) = 1`.

The proof splits tilings by the black cells matched to even white cells (Temperley), reads
parities of permanents as determinants over `ZMod 2`, and treats even cuts of `P_p □ P_q` by
reflection unfolding.
-/

open Finset

noncomputable section

namespace ByunGoddard

section Generic

theorem card_zmod_two_fixed {γ : Type*} [Fintype γ] [DecidableEq γ] (ι : γ → γ)
    (hι : ∀ x, ι (ι x) = x) :
    (Fintype.card γ : ZMod 2) = (Fintype.card {x // ι x = x} : ZMod 2) := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset γ)) (fun x => ι x = x)
  have h2 : ((univ.filter (fun x => ¬ ι x = x)).card : ZMod 2) = 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_involution (fun x _ => ι x) ?_ ?_ ?_ ?_
    · intro a _; decide
    · intro a ha _; exact (mem_filter.1 ha).2
    · intro a ha
      simp only [mem_filter, mem_univ, true_and, hι] at ha ⊢
      exact fun h => ha h.symm
    · intro a _; exact hι a
  rw [Fintype.card_subtype, ← card_univ, ← h1, Nat.cast_add, h2, add_zero]

theorem perm_sum_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ι → ZMod 2) :
    ∑ σ : Equiv.Perm ι, ∏ i, c i (σ i) = (Matrix.of fun a b => c b a).det := by
  rw [Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem perm_sum_ne_zero_iff_row {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ι → ZMod 2) :
    ∑ σ : Equiv.Perm ι, ∏ i, c i (σ i) ≠ 0 ↔
      ∀ x : ι → ZMod 2, (∀ i, ∑ j, c i j * x j = 0) → x = 0 := by
  rw [perm_sum_eq_det, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  push Not
  constructor
  · intro h x hx
    by_contra hne
    apply h x hne
    funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hx b]
    exact sum_congr rfl fun a _ => mul_comm _ _
  · intro h v hv hvM
    apply hv (h v fun i => ?_)
    have := congrFun hvM i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl fun a _ => mul_comm _ _

theorem perm_sum_ne_zero_iff_col {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ι → ZMod 2) :
    ∑ σ : Equiv.Perm ι, ∏ i, c i (σ i) ≠ 0 ↔
      ∀ y : ι → ZMod 2, (∀ j, ∑ i, y i * c i j = 0) → y = 0 := by
  rw [perm_sum_eq_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · intro h y hy
    by_contra hne
    apply h y hne
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hy a]
    exact sum_congr rfl fun b _ => mul_comm _ _
  · intro h v hv hvM
    apply hv (h v fun j => ?_)
    have := congrFun hvM j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl fun b _ => mul_comm _ _

theorem odd_iff_cast_ne_zero (n : ℕ) : Odd n ↔ (n : ZMod 2) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Number of bijections from `X` onto `D` along `R`, recorded as injective maps into an ambient
finite set `Y ⊇ D` whose image is `D`. -/
def cnt (X : Finset α) (Y : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (D : Finset β) : ℕ :=
  Fintype.card {g : X → Y // Function.Injective g ∧ (∀ x : X, R x (g x)) ∧
    univ.image (fun x : X => (g x : β)) = D}

variable (R : α → β → Prop) [∀ a b, Decidable (R a b)]

theorem cnt_eq_zero_of_card_ne {X : Finset α} {Y D : Finset β} (h : X.card ≠ D.card) :
    cnt X Y R D = 0 := by
  rw [cnt, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨g, hinj, _, himg⟩ => h ?_⟩
  rw [← himg, card_image_of_injective _ (show Function.Injective (fun x : X => (g x : β)) from
    fun a b hab => hinj (Subtype.ext hab)), card_univ, Fintype.card_coe]

theorem card_eq_of_cnt_ne_zero {X : Finset α} {Y D : Finset β} (h : cnt X Y R D ≠ 0) :
    X.card = D.card := by
  by_contra h'
  exact h (cnt_eq_zero_of_card_ne R h')

theorem cnt_cast_eq_perm_sum (X : Finset α) (Y D : Finset β) (hD : D ⊆ Y) (e : X ≃ D) :
    (cnt X Y R D : ZMod 2) =
      ∑ σ : Equiv.Perm X, ∏ i : X, (if R i (e (σ i) : β) then (1 : ZMod 2) else 0) := by
  have hprod : ∀ σ : Equiv.Perm X, ∏ i : X, (if R i (e (σ i) : β) then (1 : ZMod 2) else 0) =
      if ∀ i : X, R i (e (σ i) : β) then 1 else 0 := by
    intro σ
    split_ifs with h
    · exact prod_eq_one fun i _ => if_pos (h i)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [hprod]
  rw [sum_boole, ← Fintype.card_subtype]
  congr 1
  refine Fintype.card_congr
    { toFun := fun g => ⟨Equiv.ofBijective (fun i => e.symm ⟨g.1 i, ?_⟩) ?_, ?_⟩
      invFun := fun σ => ⟨fun i => ⟨e (σ.1 i), hD (e (σ.1 i)).2⟩, ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h1 : (g.1 i : β) ∈ univ.image (fun x : X => (g.1 x : β)) :=
      mem_image_of_mem _ (mem_univ i)
    rw [g.2.2.2] at h1; exact h1
  · refine Finite.injective_iff_bijective.1 fun a b hab => g.2.1 ?_
    have := congrArg Subtype.val (e.symm.injective hab)
    exact Subtype.ext this
  · intro i
    simpa using g.2.2.1 i
  · intro a b hab
    have := congrArg Subtype.val hab
    simp only at this
    exact σ.1.injective (e.injective (Subtype.ext this))
  · intro i; exact σ.2 i
  · ext d
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e (σ.1 i)).2
    · intro hd
      refine ⟨σ.1.symm (e.symm ⟨d, hd⟩), ?_⟩
      simp
  · intro g
    apply Subtype.ext
    funext i
    apply Subtype.ext
    simp
  · intro σ
    apply Subtype.ext
    ext i
    simp

theorem cnt_odd_iff_vertex (X : Finset α) (Y D : Finset β) (hD : D ⊆ Y) (hc : X.card = D.card) :
    Odd (cnt X Y R D) ↔ ∀ z : α → ZMod 2,
      (∀ d ∈ D, ∑ x ∈ X.filter (fun x => R x d), z x = 0) → ∀ x ∈ X, z x = 0 := by
  have e : X ≃ D := Fintype.equivOfCardEq (by simpa using hc)
  rw [odd_iff_cast_ne_zero, cnt_cast_eq_perm_sum R X Y D hD e]
  refine (perm_sum_ne_zero_iff_col
    (fun i j : X => if R i (e j : β) then (1 : ZMod 2) else 0)).trans ?_
  have key : ∀ (z : α → ZMod 2) (j : X),
      ∑ i : X, z i * (if R i (e j : β) then (1 : ZMod 2) else 0) =
        ∑ x ∈ X.filter (fun x => R x (e j : β)), z x := by
    intro z j
    rw [sum_filter, ← sum_coe_sort X]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  constructor
  · intro h z hz x hx
    have := h (fun i => z i) fun j => by rw [key]; exact hz _ (e j).2
    exact congrFun this ⟨x, hx⟩
  · intro h y hy
    let z : α → ZMod 2 := fun x => if hx : x ∈ X then y ⟨x, hx⟩ else 0
    have hz : ∀ x ∈ X, z x = 0 := by
      refine h z fun d hd => ?_
      have := hy (e.symm ⟨d, hd⟩)
      simp only [Equiv.apply_symm_apply] at this
      rw [← this, sum_filter, ← sum_coe_sort X]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : R (i : α) d <;> simp [hi, z]
    funext i
    have := hz i i.2
    simpa [z] using this

theorem cnt_odd_iff_edge (X : Finset α) (Y D : Finset β) (hD : D ⊆ Y) (hc : X.card = D.card) :
    Odd (cnt X Y R D) ↔ ∀ w : β → ZMod 2,
      (∀ x ∈ X, ∑ d ∈ D.filter (fun d => R x d), w d = 0) → ∀ d ∈ D, w d = 0 := by
  have e : X ≃ D := Fintype.equivOfCardEq (by simpa using hc)
  rw [odd_iff_cast_ne_zero, cnt_cast_eq_perm_sum R X Y D hD e]
  refine (perm_sum_ne_zero_iff_row
    (fun i j : X => if R i (e j : β) then (1 : ZMod 2) else 0)).trans ?_
  have key : ∀ (w : β → ZMod 2) (i : X),
      ∑ j : X, (if R i (e j : β) then (1 : ZMod 2) else 0) * w (e j) =
        ∑ d ∈ D.filter (fun d => R i d), w d := by
    intro w i
    rw [sum_filter, ← sum_coe_sort D]
    rw [← Equiv.sum_comp e (fun d : D => if R i (d : β) then w d else 0)]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  constructor
  · intro h w hw d hd
    have := h (fun j => w (e j)) fun i => by rw [key]; exact hw _ i.2
    have h2 := congrFun this (e.symm ⟨d, hd⟩)
    simpa using h2
  · intro h x hx
    let w : β → ZMod 2 := fun d => if hd : d ∈ D then x (e.symm ⟨d, hd⟩) else 0
    have hw : ∀ d ∈ D, w d = 0 := by
      refine h w fun a ha => ?_
      have := hx ⟨a, ha⟩
      rw [← this, sum_filter, ← sum_coe_sort D,
        ← Equiv.sum_comp e (fun d : D => if R a (d : β) then w d else 0)]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : R a (e j : β) <;> simp [hj, w]
    funext j
    have := hw (e j) (e j).2
    simpa [w] using this

theorem cnt_ne_zero_of_erase {X : Finset α} {Y D : Finset β} {u : α} {b : β} (hu : u ∈ X)
    (hb : b ∈ D) (hD : D ⊆ Y) (hR : R u b) (h : cnt (X.erase u) Y R (D.erase b) ≠ 0) :
    cnt X Y R D ≠ 0 := by
  rw [cnt, Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff] at h ⊢
  obtain ⟨⟨g, hinj, hR', himg⟩⟩ := h
  have hgD : ∀ x, (g x : β) ∈ D.erase b := fun x => by
    rw [← himg]; exact mem_image_of_mem _ (mem_univ x)
  let f : X → Y := fun x => if hx : (x : α) = u then ⟨b, hD hb⟩ else
    g ⟨x, mem_erase.2 ⟨hx, x.2⟩⟩
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · intro x y hxy
    simp only [f] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      have := hgD ⟨y, mem_erase.2 ⟨h2, y.2⟩⟩
      rw [← hxy] at this
      simp at this
    · exfalso
      have := hgD ⟨x, mem_erase.2 ⟨h1, x.2⟩⟩
      rw [hxy] at this
      simp at this
    · have := hinj hxy
      exact Subtype.ext (Subtype.mk.inj this)
  · intro x
    simp only [f]
    split_ifs with h1
    · rw [h1]; exact hR
    · exact hR' ⟨x, mem_erase.2 ⟨h1, x.2⟩⟩
  · ext d
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      simp only [f]
      split_ifs with h1
      · exact hb
      · exact mem_of_mem_erase (hgD _)
    · intro hd
      by_cases hdb : d = b
      · exact ⟨⟨u, hu⟩, by simp [f, hdb]⟩
      · have : d ∈ D.erase b := mem_erase.2 ⟨hdb, hd⟩
        rw [← himg] at this
        obtain ⟨x, -, hx⟩ := mem_image.1 this
        refine ⟨⟨x, mem_of_mem_erase x.2⟩, ?_⟩
        have hxu : (x : α) ≠ u := (mem_erase.1 x.2).1
        simp only [f, hxu, dite_false]
        exact hx

/-- Decomposition of bijections from a disjoint union according to the image of the first part. -/
theorem cnt_union (X₁ X₂ : Finset α) (Y : Finset β) (hdisj : Disjoint X₁ X₂) :
    cnt (X₁ ∪ X₂) Y R Y = ∑ D ∈ Y.powerset, cnt X₁ Y R D * cnt X₂ Y R (Y \ D) := by
  classical
  set A := {f : (X₁ ∪ X₂ : Finset α) → Y // Function.Injective f ∧
    (∀ x : (X₁ ∪ X₂ : Finset α), R x (f x)) ∧
    univ.image (fun x : (X₁ ∪ X₂ : Finset α) => (f x : β)) = Y}
  let img : A → Finset β := fun f =>
    univ.image (fun x : X₁ => (f.1 ⟨x, mem_union_left _ x.2⟩ : β))
  have himgY : ∀ f : A, img f ∈ Y.powerset := fun f => by
    rw [mem_powerset]; intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact (f.1 _).2
  rw [cnt, ← card_univ, card_eq_sum_card_fiberwise (f := img) (t := Y.powerset)
    (fun f _ => himgY f)]
  refine sum_congr rfl fun D _ => ?_
  rw [← Fintype.card_subtype, cnt, cnt, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun f => (⟨fun x => f.1.1 ⟨x, mem_union_left _ x.2⟩, ?_, ?_, ?_⟩,
        ⟨fun x => f.1.1 ⟨x, mem_union_right _ x.2⟩, ?_, ?_, ?_⟩)
      invFun := fun g => ⟨⟨fun w => if h : (w : α) ∈ X₁ then g.1.1 ⟨w, h⟩ else
          g.2.1 ⟨w, (mem_union.1 w.2).resolve_left h⟩, ?_, ?_, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  -- toFun, first component
  · intro a b hab
    have := f.1.2.1 hab
    exact Subtype.ext (Subtype.mk.inj this)
  · intro x; exact f.1.2.2.1 ⟨x, mem_union_left _ x.2⟩
  · exact f.2
  -- toFun, second component
  · intro a b hab
    have := f.1.2.1 hab
    exact Subtype.ext (Subtype.mk.inj this)
  · intro x; exact f.1.2.2.1 ⟨x, mem_union_right _ x.2⟩
  · have hD' : ∀ y ∈ D, y ∈ img f.1 := fun y hy => by rw [f.2]; exact hy
    ext y
    simp only [mem_image, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(f.1.1 _).2, fun hy => ?_⟩
      obtain ⟨x', -, hx'⟩ := mem_image.1 (hD' _ hy)
      have := f.1.2.1 (Subtype.ext hx')
      have h1 : (x' : α) = x := congrArg Subtype.val this
      exact disjoint_left.1 hdisj (h1 ▸ x'.2) x.2
    · rintro ⟨hy, hyD⟩
      have : y ∈ univ.image (fun x => (f.1.1 x : β)) := by rw [f.1.2.2.2]; exact hy
      obtain ⟨w, -, hw⟩ := mem_image.1 this
      have hw2 : (w : α) ∉ X₁ := by
        intro hw1
        apply hyD
        rw [← f.2]
        exact mem_image.2 ⟨⟨w, hw1⟩, mem_univ _, by simpa using hw⟩
      exact ⟨⟨w, (mem_union.1 w.2).resolve_left hw2⟩, by simpa using hw⟩
  -- invFun
  · have hmem1 : ∀ x : X₁, (g.1.1 x : β) ∈ D := fun x => by
      have h1 : (g.1.1 x : β) ∈ univ.image (fun y : X₁ => (g.1.1 y : β)) :=
        mem_image_of_mem _ (mem_univ x)
      rw [g.1.2.2.2] at h1; exact h1
    have hmem2 : ∀ x : X₂, (g.2.1 x : β) ∈ Y \ D := fun x => by
      have h1 : (g.2.1 x : β) ∈ univ.image (fun y : X₂ => (g.2.1 y : β)) :=
        mem_image_of_mem _ (mem_univ x)
      rw [g.2.2.2.2] at h1; exact h1
    intro a b hab
    simp only at hab
    split_ifs at hab with h1 h2 h2
    · have := g.1.2.1 hab
      exact Subtype.ext (Subtype.mk.inj this)
    · exfalso
      have h3 := hmem2 ⟨b, (mem_union.1 b.2).resolve_left h2⟩
      rw [← hab] at h3
      exact (mem_sdiff.1 h3).2 (hmem1 _)
    · exfalso
      have h3 := hmem2 ⟨a, (mem_union.1 a.2).resolve_left h1⟩
      rw [hab] at h3
      exact (mem_sdiff.1 h3).2 (hmem1 _)
    · have := g.2.2.1 hab
      exact Subtype.ext (Subtype.mk.inj this)
  · intro w
    simp only
    split_ifs with h1
    · exact g.1.2.2.1 ⟨w, h1⟩
    · exact g.2.2.2.1 ⟨w, (mem_union.1 w.2).resolve_left h1⟩
  · ext y
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      split_ifs <;> exact Subtype.mem _
    · intro hy
      by_cases hyD : y ∈ D
      · rw [← g.1.2.2.2] at hyD
        obtain ⟨x, -, hx⟩ := mem_image.1 hyD
        exact ⟨⟨x, mem_union_left _ x.2⟩, by simp [x.2, hx]⟩
      · have : y ∈ Y \ D := mem_sdiff.2 ⟨hy, hyD⟩
        rw [← g.2.2.2.2] at this
        obtain ⟨x, -, hx⟩ := mem_image.1 this
        have hx1 : (x : α) ∉ X₁ := fun h => disjoint_left.1 hdisj h x.2
        exact ⟨⟨x, mem_union_right _ x.2⟩, by simp [hx1, hx]⟩
  · show img _ = D
    refine Eq.trans ?_ g.1.2.2.2
    simp [img]
  · intro f
    apply Subtype.ext; apply Subtype.ext
    funext w
    simp only
    split_ifs <;> rfl
  · intro g
    have hx1 : ∀ x : X₂, (x : α) ∉ X₁ := fun x h => disjoint_left.1 hdisj h x.2
    ext x
    · simp
    · simp [hx1]

/-- `∑_D cnt U Y R D` counts the injections `U → Y` along `R`. -/
theorem sum_cnt_eq_card_inj (U : Finset α) (Y : Finset β) :
    ∑ D ∈ Y.powerset, cnt U Y R D =
      Fintype.card {g : U → Y // Function.Injective g ∧ ∀ u : U, R u (g u)} := by
  classical
  rw [Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun g : U → Y => univ.image (fun x : U => (g x : β)))
    (t := Y.powerset)]
  · refine sum_congr rfl fun D _ => ?_
    rw [cnt, Fintype.card_subtype, filter_filter]
    congr 1
    ext g
    simp [and_assoc]
  · intro g _
    rw [Finset.mem_coe, mem_powerset]
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact (g x).2

/-- The permanent-type sum `∑_σ ∏_u #{y ∈ Y : R u y ∧ R (σ u) y}`. -/
def Qsum (U : Finset α) (Y : Finset β) : ℕ :=
  ∑ σ : Equiv.Perm U, ∏ u : U, Fintype.card {y : Y // R u y ∧ R (σ u) y}

omit [DecidableEq β] in
theorem Qsum_eq_card_pairs (U : Finset α) (Y : Finset β) :
    Qsum R U Y = Fintype.card {p : Equiv.Perm U × (U → Y) //
      ∀ u : U, R u (p.2 u) ∧ R (p.1 u) (p.2 u)} := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (σ : Equiv.Perm U) (g : U → Y) => ∀ u : U, R u (g u) ∧ R (σ u) (g u))),
    Fintype.card_sigma, Qsum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi
    (p := fun (u : U) (y : Y) => R u y ∧ R (σ u) y)), Fintype.card_pi]

theorem card_zmod_two_fixed' {γ : Type*} [DecidableEq γ] (s : Finset γ) (ι : γ → γ)
    (hmem : ∀ x ∈ s, ι x ∈ s) (hι : ∀ x ∈ s, ι (ι x) = x) :
    (s.card : ZMod 2) = ((s.filter (fun x => ι x = x)).card : ZMod 2) := by
  have h1 := card_filter_add_card_filter_not (s := s) (fun x => ι x = x)
  have h2 : ((s.filter (fun x => ¬ ι x = x)).card : ZMod 2) = 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_involution (fun x _ => ι x) ?_ ?_ ?_ ?_
    · intro a _; decide
    · intro a ha _; exact (mem_filter.1 ha).2
    · intro a ha
      obtain ⟨has, hne⟩ := mem_filter.1 ha
      refine mem_filter.2 ⟨hmem a has, fun h => hne ?_⟩
      rw [hι a has] at h
      exact h.symm
    · intro a ha; exact hι a (mem_filter.1 ha).1
  rw [← h1, Nat.cast_add, h2, add_zero]

/-- Combinatorial Cauchy–Binet modulo 2. -/
theorem sum_cnt_zmod_eq_Qsum (U : Finset α) (Y : Finset β) :
    ((∑ D ∈ Y.powerset, cnt U Y R D : ℕ) : ZMod 2) = (Qsum R U Y : ZMod 2) := by
  classical
  rw [sum_cnt_eq_card_inj, Qsum_eq_card_pairs, Fintype.card_subtype, Fintype.card_subtype]
  have hni : ∀ g : U → Y, ¬ Function.Injective g → ∃ ab : U × U, g ab.1 = g ab.2 ∧ ab.1 ≠ ab.2 :=
    fun g hg => by
      rw [Function.not_injective_iff] at hg
      obtain ⟨a, b, h1, h2⟩ := hg
      exact ⟨(a, b), h1, h2⟩
  let ι : Equiv.Perm U × (U → Y) → Equiv.Perm U × (U → Y) := fun x =>
    if hg : Function.Injective x.2 then (x.1⁻¹, x.2 ∘ ⇑x.1⁻¹)
    else (x.1 * Equiv.swap (hni x.2 hg).choose.1 (hni x.2 hg).choose.2, x.2)
  have hιi : ∀ x : Equiv.Perm U × (U → Y), Function.Injective x.2 →
      ι x = (x.1⁻¹, x.2 ∘ ⇑x.1⁻¹) := fun x hg => dif_pos hg
  have hιn : ∀ (x : Equiv.Perm U × (U → Y)) (hg : ¬ Function.Injective x.2),
      ι x = (x.1 * Equiv.swap (hni x.2 hg).choose.1 (hni x.2 hg).choose.2, x.2) :=
    fun x hg => dif_neg hg
  set P : Equiv.Perm U × (U → Y) → Prop := fun x => ∀ u : U, R u (x.2 u) ∧ R (x.1 u) (x.2 u)
    with hP
  have hmem : ∀ x ∈ univ.filter P, ι x ∈ univ.filter P := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, hP] at hx ⊢
    by_cases hg : Function.Injective x.2
    · rw [hιi x hg]
      intro u
      have h := hx (x.1⁻¹ u)
      refine ⟨?_, h.1⟩
      simpa using h.2
    · rw [hιn x hg]
      obtain ⟨h1, -⟩ := (hni x.2 hg).choose_spec
      intro u
      refine ⟨(hx u).1, ?_⟩
      show R (x.1 (Equiv.swap (hni x.2 hg).choose.1 (hni x.2 hg).choose.2 u)) (x.2 u)
      rcases eq_or_ne u (hni x.2 hg).choose.1 with hu | hu
      · rw [hu, Equiv.swap_apply_left, h1]; exact (hx _).2
      rcases eq_or_ne u (hni x.2 hg).choose.2 with hu' | hu'
      · rw [hu', Equiv.swap_apply_right, ← h1]; exact (hx _).2
      · rw [Equiv.swap_apply_of_ne_of_ne hu hu']; exact (hx u).2
  have hinv : ∀ x ∈ univ.filter P, ι (ι x) = x := by
    intro x _
    by_cases hg : Function.Injective x.2
    · have hg' : Function.Injective (x.2 ∘ ⇑x.1⁻¹) := hg.comp (Equiv.injective _)
      rw [hιi x hg, hιi (x.1⁻¹, x.2 ∘ ⇑x.1⁻¹) hg']
      refine Prod.ext (inv_inv _) (funext fun u => ?_)
      simp
    · rw [hιn x hg, hιn (x.1 * Equiv.swap (hni x.2 hg).choose.1 (hni x.2 hg).choose.2, x.2) hg]
      refine Prod.ext ?_ rfl
      simp [mul_assoc]
  have hfix : ∀ x : Equiv.Perm U × (U → Y), ι x = x ↔ x.1 = 1 ∧ Function.Injective x.2 := by
    intro x
    by_cases hg : Function.Injective x.2
    · rw [hιi x hg]
      constructor
      · intro h
        have h2 := congrArg Prod.snd h
        have h1 : x.1⁻¹ = 1 := by
          refine Equiv.ext fun u => ?_
          have := congrFun h2 u
          simp only [Function.comp_apply] at this
          rw [Equiv.Perm.one_apply]
          exact hg this
        exact ⟨inv_eq_one.1 h1, hg⟩
      · rintro ⟨h1, -⟩
        obtain ⟨σ, g⟩ := x
        simp only at h1
        subst h1
        simp
    · rw [hιn x hg]
      constructor
      · intro h
        exfalso
        have h2 := congrArg Prod.fst h
        simp only at h2
        have hs : Equiv.swap (hni x.2 hg).choose.1 (hni x.2 hg).choose.2 = 1 :=
          mul_left_cancel (h2.trans (mul_one x.1).symm)
        exact (hni x.2 hg).choose_spec.2 (Equiv.swap_eq_one_iff.1 hs)
      · rintro ⟨-, h⟩
        exact absurd h hg
  rw [card_zmod_two_fixed' _ ι hmem hinv]
  congr 1
  apply card_nbij' (fun g => ((1 : Equiv.Perm U), g)) Prod.snd
  · intro g hg
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨fun u => ⟨hg.2 u, hg.2 u⟩, (hfix _).2 ⟨rfl, hg.1⟩⟩
  · intro x hx
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨((hfix x).1 hx.2).2, fun u => (hx.1 u).1⟩
  · intro g _; rfl
  · intro x hx
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
    exact Prod.ext ((hfix x).1 hx.2).1.symm rfl

/-- Perfect matchings of `S` along a symmetric relation, as partner maps. -/
def pmR {γ : Type*} [DecidableEq γ] (S : Finset γ) (A : γ → γ → Prop) [DecidableRel A] : ℕ :=
  Fintype.card {f : S → S // ∀ x : S, A x (f x) ∧ f (f x) = x}

theorem perm_count_zmod_eq_pmR {γ : Type*} [DecidableEq γ] (S : Finset γ) (A : γ → γ → Prop)
    [DecidableRel A] (hsymm : ∀ x y, A x y → A y x) :
    (Fintype.card {σ : Equiv.Perm S // ∀ x : S, A x (σ x)} : ZMod 2) = (pmR S A : ZMod 2) := by
  let ι : {σ : Equiv.Perm S // ∀ x : S, A x (σ x)} → {σ : Equiv.Perm S // ∀ x : S, A x (σ x)} :=
    fun σ => ⟨σ.1⁻¹, fun x => hsymm _ _ (by simpa using σ.2 (σ.1⁻¹ x))⟩
  have hι : ∀ σ, ι (ι σ) = σ := fun σ => Subtype.ext (inv_inv _)
  rw [card_zmod_two_fixed ι hι, pmR]
  congr 1
  refine Fintype.card_congr
    { toFun := fun σ => ⟨σ.1.1, fun x => ⟨σ.1.2 x, ?_⟩⟩
      invFun := fun f => ⟨⟨⟨f.1, f.1, fun x => (f.2 x).2, fun x => (f.2 x).2⟩,
        fun x => (f.2 x).1⟩, ?_⟩
      left_inv := fun σ => by apply Subtype.ext; apply Subtype.ext; ext x; rfl
      right_inv := fun f => rfl }
  · have h := congrArg (fun τ : {σ : Equiv.Perm S // ∀ x : S, A x (σ x)} => τ.1 (σ.1.1 x)) σ.2
    simp only [ι] at h
    rw [← h]
    simp
  · exact Subtype.ext (Equiv.ext fun x => rfl)

theorem pmR_even {γ : Type*} [DecidableEq γ] (S : Finset γ) (A : γ → γ → Prop) [DecidableRel A]
    (hirr : ∀ x, ¬ A x x) (h : pmR S A ≠ 0) : Even S.card := by
  rw [pmR, Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff] at h
  obtain ⟨⟨f, hf⟩⟩ := h
  have := card_zmod_two_fixed f fun x => (hf x).2
  have h0 : Fintype.card {x : S // f x = x} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨x, hx⟩ => hirr x (by simpa [hx] using (hf x).1)⟩
  rw [h0, Fintype.card_coe, Nat.cast_zero, ZMod.natCast_eq_zero_iff_even] at this
  exact this

theorem cnt_full_eq (X : Finset α) (Y : Finset β) :
    cnt X Y R Y = Fintype.card {e : X ≃ Y // ∀ x : X, R x (e x)} := by
  have hsurj : ∀ g : {g : X → Y // Function.Injective g ∧ (∀ x : X, R x (g x)) ∧
      univ.image (fun x : X => (g x : β)) = Y}, Function.Surjective g.1 := by
    intro g y
    have : (y : β) ∈ univ.image (fun x => (g.1 x : β)) := by rw [g.2.2.2]; exact y.2
    obtain ⟨x, -, hx⟩ := mem_image.1 this
    exact ⟨x, Subtype.ext hx⟩
  refine Fintype.card_congr
    { toFun := fun g => ⟨Equiv.ofBijective g.1 ⟨g.2.1, hsurj g⟩, g.2.2.1⟩
      invFun := fun e => ⟨e.1, e.1.injective, e.2, ?_⟩
      left_inv := fun g => rfl
      right_inv := fun e => Subtype.ext (Equiv.ext fun x => rfl) }
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; exact (e.1 x).2
  · intro hy; exact ⟨e.1.symm ⟨y, hy⟩, by simp⟩

/-- Perfect matchings of a two-coloured set correspond to bijections from one colour class
onto the other. -/
theorem pmR_eq_cnt {γ : Type*} [DecidableEq γ] (S : Finset γ) (A : γ → γ → Prop) [DecidableRel A]
    (col : γ → Bool) (hsymm : ∀ x y, A x y → A y x) (hcol : ∀ x y, A x y → col x ≠ col y) :
    pmR S A = cnt (S.filter (fun x => col x = true)) (S.filter (fun x => col x = false)) A
      (S.filter (fun x => col x = false)) := by
  classical
  rw [cnt_full_eq, pmR]
  set W := S.filter (fun x => col x = true) with hWdef
  set B := S.filter (fun x => col x = false) with hBdef
  have hWS : ∀ x : W, (x : γ) ∈ S := fun x => (mem_filter.1 x.2).1
  have hBS : ∀ x : B, (x : γ) ∈ S := fun x => (mem_filter.1 x.2).1
  have hW : ∀ x : W, col x = true := fun x => (mem_filter.1 x.2).2
  have hB : ∀ x : B, col x = false := fun x => (mem_filter.1 x.2).2
  have flip1 : ∀ (f : {f : S → S // ∀ x : S, A x (f x) ∧ f (f x) = x}) (x : S), col x = true →
      col (f.1 x : γ) = false := by
    intro f x hx
    have := hcol _ _ (f.2 x).1
    rw [hx] at this
    simpa using this
  have flip2 : ∀ (f : {f : S → S // ∀ x : S, A x (f x) ∧ f (f x) = x}) (x : S), col x = false →
      col (f.1 x : γ) = true := by
    intro f x hx
    have := hcol _ _ (f.2 x).1
    rw [hx] at this
    simpa using this
  let F : (W ≃ B) → S → S := fun e x =>
    if hx : col x = true then ⟨e ⟨x, mem_filter.2 ⟨x.2, hx⟩⟩, hBS _⟩
    else ⟨e.symm ⟨x, mem_filter.2 ⟨x.2, by simpa using hx⟩⟩, hWS _⟩
  have hF1 : ∀ (e : W ≃ B) (x : S) (hx : col x = true),
      F e x = ⟨e ⟨x, mem_filter.2 ⟨x.2, hx⟩⟩, hBS _⟩ := fun e x hx => dif_pos hx
  have hF2 : ∀ (e : W ≃ B) (x : S) (hx : col x = false),
      F e x = ⟨e.symm ⟨x, mem_filter.2 ⟨x.2, hx⟩⟩, hWS _⟩ := fun e x hx =>
    dif_neg (by rw [hx]; decide)
  have hFF : ∀ (e : W ≃ B) (x : S), F e (F e x) = x := by
    intro e x
    by_cases hx : col x = true
    · rw [hF1 e x hx, hF2 e ⟨e ⟨x, mem_filter.2 ⟨x.2, hx⟩⟩, hBS _⟩ (hB _)]
      apply Subtype.ext
      simp
    · have hx' : col x = false := by simpa using hx
      rw [hF2 e x hx', hF1 e ⟨e.symm ⟨x, mem_filter.2 ⟨x.2, hx'⟩⟩, hWS _⟩ (hW _)]
      apply Subtype.ext
      simp
  have hFA : ∀ (e : {e : W ≃ B // ∀ x : W, A x (e x)}) (x : S), A x (F e.1 x) := by
    intro e x
    by_cases hx : col x = true
    · rw [hF1 e.1 x hx]
      exact e.2 ⟨x, mem_filter.2 ⟨x.2, hx⟩⟩
    · have hx' : col x = false := by simpa using hx
      rw [hF2 e.1 x hx']
      have := e.2 (e.1.symm ⟨x, mem_filter.2 ⟨x.2, hx'⟩⟩)
      rw [Equiv.apply_symm_apply] at this
      exact hsymm _ _ this
  refine Fintype.card_congr
    { toFun := fun f => ⟨⟨fun w => ⟨f.1 ⟨w, hWS w⟩, mem_filter.2 ⟨(f.1 _).2, flip1 f _ (hW w)⟩⟩,
          fun b => ⟨f.1 ⟨b, hBS b⟩, mem_filter.2 ⟨(f.1 _).2, flip2 f _ (hB b)⟩⟩,
          fun w => by simp [(f.2 ⟨w, hWS w⟩).2], fun b => by simp [(f.2 ⟨b, hBS b⟩).2]⟩,
        fun w => (f.2 ⟨w, hWS w⟩).1⟩
      invFun := fun e => ⟨F e.1, fun x => ⟨hFA e x, hFF e.1 x⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext x
    by_cases hx : col x = true
    · exact (hF1 _ x hx).trans rfl
    · exact (hF2 _ x (by simpa using hx)).trans rfl
  · intro e
    apply Subtype.ext
    refine Equiv.ext fun w => Subtype.ext ?_
    exact (congrArg Subtype.val (hF1 e.1 ⟨w, hWS w⟩ (hW w))).trans rfl

end Generic

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ## Grid geometry -/

abbrev Cell := ℤ × ℤ

/-- Orthogonal adjacency of unit cells of `ℤ²`. -/
def adj (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) ∨ (x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ y.1 = x.1 + 1))

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

theorem adj_symm {x y : Cell} (h : adj x y) : adj y x := by unfold adj at *; omega

theorem adj_irrefl (x : Cell) : ¬ adj x x := by unfold adj; omega

theorem z2_add_eq_zero {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  revert a b; decide

theorem z2_two : (2 : ZMod 2) = 0 := rfl

def N4 (y : Cell) : Finset Cell :=
  {(y.1 + 1, y.2), (y.1 - 1, y.2), (y.1, y.2 + 1), (y.1, y.2 - 1)}

theorem filter_adj (X : Finset Cell) (y : Cell) :
    X.filter (fun x => adj x y) = (N4 y).filter (· ∈ X) := by
  ext ⟨a, b⟩
  simp only [mem_filter, N4, mem_insert, mem_singleton, Prod.mk.injEq]
  unfold adj
  constructor
  · rintro ⟨hx, h⟩; exact ⟨by simp only at h; omega, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨hx, by simp only; omega⟩

theorem sum_N4 {M : Type*} [AddCommMonoid M] (y : Cell) (f : Cell → M) :
    ∑ x ∈ N4 y, f x = f (y.1 + 1, y.2) + f (y.1 - 1, y.2) + f (y.1, y.2 + 1) + f (y.1, y.2 - 1) := by
  unfold N4
  rw [sum_insert, sum_insert, sum_insert, sum_singleton]
  · abel
  · simp only [mem_singleton, Prod.mk.injEq]; omega
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega

theorem sum_filter_adj {M : Type*} [AddCommMonoid M] (X : Finset Cell) (y : Cell) (f : Cell → M) :
    ∑ x ∈ X.filter (fun x => adj x y), f x =
      (if (y.1 + 1, y.2) ∈ X then f (y.1 + 1, y.2) else 0) +
      (if (y.1 - 1, y.2) ∈ X then f (y.1 - 1, y.2) else 0) +
      (if (y.1, y.2 + 1) ∈ X then f (y.1, y.2 + 1) else 0) +
      (if (y.1, y.2 - 1) ∈ X then f (y.1, y.2 - 1) else 0) := by
  rw [filter_adj, sum_filter, sum_N4]

theorem sum_filter_adj' {M : Type*} [AddCommMonoid M] (X : Finset Cell) (y : Cell) (f : Cell → M) :
    ∑ x ∈ X.filter (fun x => adj y x), f x =
      (if (y.1 + 1, y.2) ∈ X then f (y.1 + 1, y.2) else 0) +
      (if (y.1 - 1, y.2) ∈ X then f (y.1 - 1, y.2) else 0) +
      (if (y.1, y.2 + 1) ∈ X then f (y.1, y.2 + 1) else 0) +
      (if (y.1, y.2 - 1) ∈ X then f (y.1, y.2 - 1) else 0) := by
  rw [← sum_filter_adj]
  congr 1
  exact filter_congr fun x _ => ⟨adj_symm, adj_symm⟩

/-! ## The odd board `(2p-1) × (2q-1)` and its colour classes -/

/-- The `r × c` board, rows and columns indexed from `1`. -/
noncomputable def board (r c : ℤ) : Finset Cell := Icc 1 r ×ˢ Icc 1 c

theorem mem_board {r c : ℤ} {x : Cell} : x ∈ board r c ↔ 1 ≤ x.1 ∧ x.1 ≤ r ∧ 1 ≤ x.2 ∧ x.2 ≤ c := by
  simp [board, mem_product, mem_Icc, and_assoc]

noncomputable def Wo (p q : ℤ) : Finset Cell := (board (2 * p - 1) (2 * q - 1)).filter
  (fun x => x.1 % 2 = 1 ∧ x.2 % 2 = 1)
noncomputable def We (p q : ℤ) : Finset Cell := (board (2 * p - 1) (2 * q - 1)).filter
  (fun x => x.1 % 2 = 0 ∧ x.2 % 2 = 0)
noncomputable def Bk (p q : ℤ) : Finset Cell := (board (2 * p - 1) (2 * q - 1)).filter
  (fun x => (x.1 + x.2) % 2 = 1)

theorem mem_Wo {p q : ℤ} {x : Cell} : x ∈ Wo p q ↔ 1 ≤ x.1 ∧ x.1 ≤ 2 * p - 1 ∧ 1 ≤ x.2 ∧
    x.2 ≤ 2 * q - 1 ∧ x.1 % 2 = 1 ∧ x.2 % 2 = 1 := by
  simp [Wo, mem_filter, mem_board, and_assoc]

theorem mem_We {p q : ℤ} {x : Cell} : x ∈ We p q ↔ 1 ≤ x.1 ∧ x.1 ≤ 2 * p - 1 ∧ 1 ≤ x.2 ∧
    x.2 ≤ 2 * q - 1 ∧ x.1 % 2 = 0 ∧ x.2 % 2 = 0 := by
  simp [We, mem_filter, mem_board, and_assoc]

theorem mem_Bk {p q : ℤ} {x : Cell} : x ∈ Bk p q ↔ 1 ≤ x.1 ∧ x.1 ≤ 2 * p - 1 ∧ 1 ≤ x.2 ∧
    x.2 ≤ 2 * q - 1 ∧ (x.1 + x.2) % 2 = 1 := by
  simp [Bk, mem_filter, mem_board, and_assoc]

noncomputable def oddI (n : ℤ) : Finset ℤ := (Icc 1 (2 * n - 1)).filter (fun a => a % 2 = 1)
noncomputable def evenI (n : ℤ) : Finset ℤ := (Icc 1 (2 * n - 1)).filter (fun a => a % 2 = 0)

theorem card_oddI {n : ℤ} (hn : 0 ≤ n) : ((oddI n).card : ℤ) = n := by
  have : oddI n = (Icc 1 n).image (fun a => 2 * a - 1) := by
    ext x
    simp only [oddI, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨(x + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
  rw [this, card_image_of_injective _ (fun a b h => by omega), Int.card_Icc]
  omega

theorem card_evenI {n : ℤ} (hn : 1 ≤ n) : ((evenI n).card : ℤ) = n - 1 := by
  have : evenI n = (Icc 1 (n - 1)).image (fun a => 2 * a) := by
    ext x
    simp only [evenI, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
  rw [this, card_image_of_injective _ (fun a b h => by omega), Int.card_Icc]
  omega

theorem card_Wo {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) : ((Wo p q).card : ℤ) = p * q := by
  have : Wo p q = oddI p ×ˢ oddI q := by
    ext ⟨a, b⟩
    simp only [mem_Wo, mem_product, oddI, mem_filter, mem_Icc]
    constructor <;> intro h <;> omega
  rw [this, card_product]; push_cast
  rw [card_oddI (by omega), card_oddI (by omega)]

theorem card_We {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((We p q).card : ℤ) = (p - 1) * (q - 1) := by
  have : We p q = evenI p ×ˢ evenI q := by
    ext ⟨a, b⟩
    simp only [mem_We, mem_product, evenI, mem_filter, mem_Icc]
    constructor <;> intro h <;> omega
  rw [this, card_product]; push_cast
  rw [card_evenI hp, card_evenI hq]

theorem card_Bk {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((Bk p q).card : ℤ) = p * (q - 1) + (p - 1) * q := by
  have : Bk p q = oddI p ×ˢ evenI q ∪ evenI p ×ˢ oddI q := by
    ext ⟨a, b⟩
    simp only [mem_Bk, mem_union, mem_product, oddI, evenI, mem_filter, mem_Icc]
    constructor <;> intro h <;> omega
  rw [this, card_union_of_disjoint]
  · rw [card_product, card_product]; push_cast
    rw [card_oddI (by omega), card_oddI (by omega), card_evenI hp, card_evenI hq]
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, oddI, evenI, mem_filter] at h1 h2
    omega

theorem card_identity {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (Wo p q).card + (We p q).card = (Bk p q).card + 1 := by
  have h1 := card_Wo hp hq
  have h2 := card_We hp hq
  have h3 := card_Bk hp hq
  have : ((Wo p q).card : ℤ) + (We p q).card = (Bk p q).card + 1 := by rw [h1, h2, h3]; ring
  exact_mod_cast this

/-! ### Primal ends `e1, e2` and dual ends `d1, d2` of a black cell -/

def e1 (b : Cell) : Cell := if b.1 % 2 = 1 then (b.1, b.2 - 1) else (b.1 - 1, b.2)
def e2 (b : Cell) : Cell := if b.1 % 2 = 1 then (b.1, b.2 + 1) else (b.1 + 1, b.2)
def d1 (b : Cell) : Cell := if b.1 % 2 = 1 then (b.1 - 1, b.2) else (b.1, b.2 - 1)
def d2 (b : Cell) : Cell := if b.1 % 2 = 1 then (b.1 + 1, b.2) else (b.1, b.2 + 1)

theorem e1_ne_e2 (b : Cell) : e1 b ≠ e2 b := by
  obtain ⟨b1, b2⟩ := b
  unfold e1 e2; split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem adj_e1 (b : Cell) : adj (e1 b) b := by
  obtain ⟨b1, b2⟩ := b
  unfold e1
  split_ifs
  · show adj (b1, b2 - 1) (b1, b2)
    unfold adj; exact Or.inl ⟨rfl, Or.inr (by show b2 = b2 - 1 + 1; ring)⟩
  · show adj (b1 - 1, b2) (b1, b2)
    unfold adj; exact Or.inr ⟨rfl, Or.inr (by show b1 = b1 - 1 + 1; ring)⟩

theorem adj_e2 (b : Cell) : adj (e2 b) b := by
  obtain ⟨b1, b2⟩ := b
  unfold e2
  split_ifs
  · show adj (b1, b2 + 1) (b1, b2)
    unfold adj; exact Or.inl ⟨rfl, Or.inl rfl⟩
  · show adj (b1 + 1, b2) (b1, b2)
    unfold adj; exact Or.inr ⟨rfl, Or.inl rfl⟩

section Ends

variable {p q : ℤ} {b : Cell} (hb : b ∈ Bk p q)
include hb

theorem e1_mem : e1 b ∈ Wo p q := by
  rw [mem_Bk] at hb; unfold e1; split_ifs <;> rw [mem_Wo] <;> simp only <;> omega

theorem e2_mem : e2 b ∈ Wo p q := by
  rw [mem_Bk] at hb; unfold e2; split_ifs <;> rw [mem_Wo] <;> simp only <;> omega

theorem Wo_adj_iff {x : Cell} (hx : x ∈ Wo p q) : adj x b ↔ x = e1 b ∨ x = e2 b := by
  rw [mem_Bk] at hb; rw [mem_Wo] at hx
  obtain ⟨x1, x2⟩ := x
  unfold adj e1 e2
  split_ifs <;> simp only [Prod.mk.injEq] at * <;> omega

theorem sum_Wo_adj {M : Type*} [AddCommMonoid M] (f : Cell → M) :
    ∑ x ∈ (Wo p q).filter (fun x => adj x b), f x = f (e1 b) + f (e2 b) := by
  have : (Wo p q).filter (fun x => adj x b) = {e1 b, e2 b} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, h⟩; exact (Wo_adj_iff hb hx).1 h
    · rintro (rfl | rfl)
      · exact ⟨e1_mem hb, adj_e1 b⟩
      · exact ⟨e2_mem hb, adj_e2 b⟩
  rw [this, sum_pair (e1_ne_e2 b)]

/-- Neighbours of a black cell inside a set of even-even cells sit on the dual axis. -/
theorem sum_adj_even {M : Type*} [AddCommMonoid M] (X : Finset Cell) (hX : X ⊆ We p q)
    (f : Cell → M) :
    ∑ x ∈ X.filter (fun x => adj x b), f x =
      (if d1 b ∈ X then f (d1 b) else 0) + (if d2 b ∈ X then f (d2 b) else 0) := by
  rw [mem_Bk] at hb
  have hn : ∀ c : Cell, c ∈ X → c.1 % 2 = 0 ∧ c.2 % 2 = 0 := fun c hc => by
    have := hX hc; rw [mem_We] at this; omega
  rw [sum_filter_adj]
  unfold d1 d2
  by_cases h : b.1 % 2 = 1
  · rw [if_pos h, if_pos h,
      if_neg (show (b.1, b.2 + 1) ∉ X from fun hc => by have := hn _ hc; simp only at this; omega),
      if_neg (show (b.1, b.2 - 1) ∉ X from fun hc => by have := hn _ hc; simp only at this; omega)]
    simp only [add_zero]; exact add_comm _ _
  · rw [if_neg h, if_neg h,
      if_neg (show (b.1 + 1, b.2) ∉ X from fun hc => by have := hn _ hc; simp only at this; omega),
      if_neg (show (b.1 - 1, b.2) ∉ X from fun hc => by have := hn _ hc; simp only at this; omega)]
    simp only [zero_add]; exact add_comm _ _

end Ends

/-! ### Face parity -/

/-- Around an even-even cell the primal edges form a 4-cycle, so every cut crosses it evenly. -/
theorem face_even {p q : ℤ} {x : Cell} (hx : x ∈ We p q) (f : Cell → ZMod 2) :
    ∑ b ∈ (Bk p q).filter (fun b => adj x b), (f (e1 b) + f (e2 b)) = 0 := by
  rw [mem_We] at hx
  obtain ⟨x1, x2⟩ := x
  simp only at hx
  rw [sum_filter_adj']
  simp only
  rw [if_pos (by rw [mem_Bk]; simp only; omega), if_pos (by rw [mem_Bk]; simp only; omega),
    if_pos (by rw [mem_Bk]; simp only; omega), if_pos (by rw [mem_Bk]; simp only; omega)]
  have c1 : (x1 + 1) % 2 = 1 := by omega
  have c2 : (x1 - 1) % 2 = 1 := by omega
  have c3 : ¬ x1 % 2 = 1 := by omega
  simp only [e1, e2, c1, c2, c3, if_true, if_false]
  linear_combination (f (x1 + 1, x2 - 1) + f (x1 + 1, x2 + 1) + f (x1 - 1, x2 - 1) +
    f (x1 - 1, x2 + 1)) * z2_two

/-- Around an odd-odd cell the dual edges form a closed walk, so every dual cut crosses it evenly. -/
theorem face_odd {p q : ℤ} {x : Cell} (hx : x ∈ Wo p q) (g : Cell → ZMod 2)
    (hg : ∀ c, c ∉ We p q → g c = 0) :
    ∑ b ∈ (Bk p q).filter (fun b => adj x b), (g (d1 b) + g (d2 b)) = 0 := by
  rw [mem_Wo] at hx
  obtain ⟨x1, x2⟩ := x
  simp only at hx
  rw [sum_filter_adj']
  simp only
  have c1 : ¬ (x1 + 1) % 2 = 1 := by omega
  have c2 : ¬ (x1 - 1) % 2 = 1 := by omega
  have c3 : x1 % 2 = 1 := by omega
  simp only [d1, d2, c1, c2, c3, if_true, if_false]
  have t1 : (if (x1 + 1, x2) ∈ Bk p q then g (x1 + 1, x2 - 1) + g (x1 + 1, x2 + 1) else 0) =
      g (x1 + 1, x2 - 1) + g (x1 + 1, x2 + 1) := by
    split_ifs with h
    · rfl
    · rw [mem_Bk] at h; simp only at h
      rw [hg _ (by rw [mem_We]; simp only; omega), hg _ (by rw [mem_We]; simp only; omega)]; simp
  have t2 : (if (x1 - 1, x2) ∈ Bk p q then g (x1 - 1, x2 - 1) + g (x1 - 1, x2 + 1) else 0) =
      g (x1 - 1, x2 - 1) + g (x1 - 1, x2 + 1) := by
    split_ifs with h
    · rfl
    · rw [mem_Bk] at h; simp only at h
      rw [hg _ (by rw [mem_We]; simp only; omega), hg _ (by rw [mem_We]; simp only; omega)]; simp
  have t3 : (if (x1, x2 + 1) ∈ Bk p q then g (x1 - 1, x2 + 1) + g (x1 + 1, x2 + 1) else 0) =
      g (x1 - 1, x2 + 1) + g (x1 + 1, x2 + 1) := by
    split_ifs with h
    · rfl
    · rw [mem_Bk] at h; simp only at h
      rw [hg _ (by rw [mem_We]; simp only; omega), hg _ (by rw [mem_We]; simp only; omega)]; simp
  have t4 : (if (x1, x2 - 1) ∈ Bk p q then g (x1 - 1, x2 - 1) + g (x1 + 1, x2 - 1) else 0) =
      g (x1 - 1, x2 - 1) + g (x1 + 1, x2 - 1) := by
    split_ifs with h
    · rfl
    · rw [mem_Bk] at h; simp only at h
      rw [hg _ (by rw [mem_We]; simp only; omega), hg _ (by rw [mem_We]; simp only; omega)]; simp
  rw [t1, t2, t3, t4]
  linear_combination (g (x1 + 1, x2 - 1) + g (x1 + 1, x2 + 1) + g (x1 - 1, x2 - 1) +
    g (x1 - 1, x2 + 1)) * z2_two

/-! ### Connectivity of the primal and dual grids -/

theorem primal_conn {p q : ℤ} (hq : 1 ≤ q) (z : Cell → ZMod 2) (h : ∀ b ∈ Bk p q, z (e1 b) = z (e2 b)) :
    ∀ x ∈ Wo p q, z x = z (1, 1) := by
  have row : ∀ a : ℤ, 1 ≤ a → a ≤ p → z (2 * a - 1, 1) = z (1, 1) := by
    intro a ha
    induction a, ha using Int.leInduction with
    | base => intro _; norm_num
    | succ n hn ih =>
      intro hle
      have hb : (2 * n, (1 : ℤ)) ∈ Bk p q := by rw [mem_Bk]; simp only; omega
      have := h _ hb
      simp only [e1, e2, show ¬ (2 * n) % 2 = 1 by omega, if_false] at this
      rw [← ih (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by ring, ← this]
  have col : ∀ a c : ℤ, 1 ≤ a → a ≤ p → 1 ≤ c → c ≤ q → z (2 * a - 1, 2 * c - 1) = z (1, 1) := by
    intro a c ha1 ha2 hc
    induction c, hc using Int.leInduction with
    | base => intro _; simpa using row a ha1 ha2
    | succ n hn ih =>
      intro hle
      have hb : (2 * a - 1, 2 * n) ∈ Bk p q := by rw [mem_Bk]; simp only; omega
      have := h _ hb
      simp only [e1, e2, show (2 * a - 1) % 2 = 1 by omega, if_true] at this
      rw [← ih (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by ring, ← this]
  intro x hx
  rw [mem_Wo] at hx
  have := col ((x.1 + 1) / 2) ((x.2 + 1) / 2) (by omega) (by omega) (by omega) (by omega)
  rw [← this]; congr 1; ext <;> simp only <;> omega

theorem dual_conn {p q : ℤ} (z : Cell → ZMod 2)
    (h : ∀ b ∈ Bk p q, (if d1 b ∈ We p q then z (d1 b) else 0) +
      (if d2 b ∈ We p q then z (d2 b) else 0) = 0) :
    ∀ x ∈ We p q, z x = 0 := by
  have key : ∀ c : ℤ, 1 ≤ c → c ≤ q - 1 → ∀ a : ℤ, 1 ≤ a → a ≤ p - 1 → z (2 * a, 2 * c) = 0 := by
    intro c hc1 hc2 a ha
    induction a, ha using Int.leInduction with
    | base =>
      intro _
      have hb : ((1 : ℤ), 2 * c) ∈ Bk p q := by rw [mem_Bk]; simp only; omega
      have := h _ hb
      simp only [d1, d2, show (1 : ℤ) % 2 = 1 by norm_num, if_true] at this
      rw [if_neg (by rw [mem_We]; simp only; omega), if_pos (by rw [mem_We]; simp only; omega),
        zero_add] at this
      simpa using this
    | succ n hn ih =>
      intro hle
      have hb : (2 * n + 1, 2 * c) ∈ Bk p q := by rw [mem_Bk]; simp only; omega
      have := h _ hb
      simp only [d1, d2, show (2 * n + 1) % 2 = 1 by omega, if_true] at this
      rw [if_pos (by rw [mem_We]; simp only; omega), if_pos (by rw [mem_We]; simp only; omega)]
        at this
      rw [show 2 * n + 1 - 1 = 2 * n by ring, ih (by omega), zero_add] at this
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; exact this
  intro x hx
  rw [mem_We] at hx
  have := key (x.2 / 2) (by omega) (by omega) (x.1 / 2) (by omega) (by omega)
  rw [← this]; congr 1; ext <;> simp only <;> omega

/-! ## Orientations of a connected primal edge set -/

theorem sum_erase_update {M : Type*} [AddCommMonoid M] (s : Finset α) (u : α) (z : α → M) :
    ∑ x ∈ s.erase u, z x = ∑ x ∈ s, Function.update z u 0 x := by
  by_cases hu : u ∈ s
  · rw [← add_sum_erase s _ hu, Function.update_self, zero_add]
    exact sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  · rw [Finset.erase_eq_self.2 hu]
    exact sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (by rintro rfl; exact hu hx)]

/-- The primal end of the black cell `b` opposite to `x`. -/
def oth (b x : Cell) : Cell := if e1 b = x then e2 b else e1 b

theorem oth_props {p q : ℤ} {b x : Cell} (hb : b ∈ Bk p q) (hx : x ∈ Wo p q) (hxb : adj x b) :
    oth b x ∈ Wo p q ∧ adj (oth b x) b ∧ oth b x ≠ x ∧
      ∀ y ∈ Wo p q, adj y b → y = x ∨ y = oth b x := by
  have h := (Wo_adj_iff hb hx).1 hxb
  have hne := e1_ne_e2 b
  unfold oth
  rcases h with rfl | rfl
  · simp only [if_true]
    exact ⟨e2_mem hb, adj_e2 b, hne.symm, fun y hy hyb => (Wo_adj_iff hb hy).1 hyb⟩
  · simp only [hne, if_false]
    exact ⟨e1_mem hb, adj_e1 b, hne, fun y hy hyb => ((Wo_adj_iff hb hy).1 hyb).symm⟩

theorem cnt_Wo_le_two {p q : ℤ} (F : Finset Cell) (hF : F ⊆ Bk p q)
    (hconn : ∀ z : Cell → ZMod 2, (∀ b ∈ F, z (e1 b) = z (e2 b)) →
      ∀ x ∈ Wo p q, z x = z (1, 1)) :
    cnt (Wo p q) (Bk p q) adj F ≤ 2 := by
  classical
  rw [cnt]
  set S := {g : (Wo p q) → (Bk p q) // Function.Injective g ∧ (∀ x : Wo p q, adj x (g x)) ∧
    univ.image (fun x : Wo p q => (g x : Cell)) = F}
  by_cases hS : IsEmpty S
  · rw [Fintype.card_eq_zero_iff.2 hS]; norm_num
  rw [not_isEmpty_iff] at hS
  obtain ⟨g₀⟩ := hS
  let G : S → Cell → Cell := fun g x => if hx : x ∈ Wo p q then (g.1 ⟨x, hx⟩ : Cell) else x
  have hG : ∀ (g : S) x (hx : x ∈ Wo p q), G g x = (g.1 ⟨x, hx⟩ : Cell) :=
    fun g x hx => dif_pos hx
  have hGmem : ∀ (g : S), ∀ x ∈ Wo p q, G g x ∈ F := fun g x hx => by
    have h1 : (g.1 ⟨x, hx⟩ : Cell) ∈ univ.image (fun y : Wo p q => (g.1 y : Cell)) :=
      mem_image_of_mem _ (mem_univ _)
    rw [g.2.2.2] at h1
    rw [hG g x hx]; exact h1
  have hGB : ∀ (g : S), ∀ x ∈ Wo p q, G g x ∈ Bk p q := fun g x hx => hF (hGmem g x hx)
  have hGadj : ∀ (g : S), ∀ x ∈ Wo p q, adj x (G g x) := fun g x hx => by
    rw [hG g x hx]; exact g.2.2.1 ⟨x, hx⟩
  have hGinj : ∀ (g : S), ∀ x ∈ Wo p q, ∀ y ∈ Wo p q, G g x = G g y → x = y := by
    intro g x hx y hy hxy
    rw [hG g x hx, hG g y hy] at hxy
    have := g.2.1 (Subtype.ext hxy)
    exact congrArg Subtype.val this
  have hGsurj : ∀ (g : S), ∀ b ∈ F, ∃ x ∈ Wo p q, G g x = b := by
    intro g b hb
    rw [← g.2.2.2] at hb
    obtain ⟨x, -, hx⟩ := mem_image.1 hb
    exact ⟨x, x.2, by rw [hG g x x.2]; exact hx⟩
  let s : Cell → Cell := fun x => oth (G g₀ x) x
  have hs : ∀ x ∈ Wo p q, s x ∈ Wo p q ∧ adj (s x) (G g₀ x) ∧ s x ≠ x ∧
      ∀ y ∈ Wo p q, adj y (G g₀ x) → y = x ∨ y = s x :=
    fun x hx => oth_props (hGB g₀ x hx) hx (hGadj g₀ x hx)
  let T : S → Finset Cell := fun g => (Wo p q).filter (fun x => G g x ≠ G g₀ x)
  have memT : ∀ g x, x ∈ T g ↔ x ∈ Wo p q ∧ G g x ≠ G g₀ x := fun g x => mem_filter
  have P1 : ∀ g, ∀ x ∈ T g, s x ∈ T g := by
    intro g x hx
    rw [memT] at hx ⊢
    obtain ⟨hxW, hne⟩ := hx
    obtain ⟨hsW, -, hsx, hsall⟩ := hs x hxW
    refine ⟨hsW, fun heq => ?_⟩
    obtain ⟨w, hw, hwb⟩ := hGsurj g (G g₀ x) (hGmem g₀ x hxW)
    have hwadj : adj w (G g₀ x) := hwb ▸ hGadj g w hw
    rcases hsall w hw hwadj with rfl | rfl
    · exact hne hwb
    · exact hsx (hGinj g₀ _ hsW x hxW (heq.symm.trans hwb))
  have P2' : ∀ g, ∀ x ∈ T g, ∀ u ∈ Wo p q, G g₀ u = G g x → u ∈ T g ∧ s u = x := by
    intro g x hx u hu hub
    rw [memT] at hx
    obtain ⟨hxW, hne⟩ := hx
    have hux : u ≠ x := fun h => hne (h ▸ hub).symm
    obtain ⟨-, -, -, hsall⟩ := hs u hu
    have hxadj : adj x (G g₀ u) := hub ▸ hGadj g x hxW
    refine ⟨(memT g u).2 ⟨hu, fun h => hux (hGinj g u hu x hxW (h.trans hub))⟩, ?_⟩
    rcases hsall x hxW hxadj with h | h
    · exact absurd h.symm hux
    · exact h.symm
  have P2 : ∀ g, ∀ x ∈ T g, ∃ u ∈ T g, s u = x := by
    intro g x hx
    have hxW := ((memT g x).1 hx).1
    obtain ⟨u, hu, hub⟩ := hGsurj g₀ (G g x) (hGmem g x hxW)
    exact ⟨u, (P2' g x hx u hu hub).1, (P2' g x hx u hu hub).2⟩
  have hsinj : ∀ g, ∀ u ∈ T g, ∀ u' ∈ T g, s u = s u' → u = u' := by
    intro g u hu u' hu' h
    exact Finset.inj_on_of_surj_on_of_card_le (s := T g) (t := T g) (fun a _ => s a)
      (fun a ha => P1 g a ha) (fun b hb => by
        obtain ⟨a, ha, hab⟩ := P2 g b hb; exact ⟨a, ha, hab⟩) le_rfl hu hu' h
  have P3 : ∀ g g', T g = T g' → g = g' := by
    intro g g' hT
    have hval : ∀ x ∈ Wo p q, G g x = G g' x := by
      intro x hxW
      by_cases hxT : x ∈ T g
      · have hxT' : x ∈ T g' := hT ▸ hxT
        obtain ⟨u, hu, hub⟩ := hGsurj g₀ (G g x) (hGmem g x hxW)
        obtain ⟨u', hu', hub'⟩ := hGsurj g₀ (G g' x) (hGmem g' x hxW)
        have h1 := P2' g x hxT u hu hub
        have h2 := P2' g' x hxT' u' hu' hub'
        rw [← hT] at h2
        have := hsinj g u h1.1 u' h2.1 (h1.2.trans h2.2.symm)
        rw [← hub, ← hub', this]
      · have hxT' : x ∉ T g' := hT ▸ hxT
        rw [memT] at hxT hxT'
        push Not at hxT hxT'
        rw [hxT hxW, hxT' hxW]
    apply Subtype.ext
    funext x
    apply Subtype.ext
    have := hval x x.2
    rwa [hG g x x.2, hG g' x x.2] at this
  have Pc : ∀ g g', (T g).Nonempty → (T g').Nonempty → T g ⊆ T g' := by
    intro g g' hne hne'
    have hB : ∀ c ∈ Wo p q, ((∃ k : ℕ, s^[k] c ∈ T g') ↔ (∃ k : ℕ, s^[k] (s c) ∈ T g')) := by
      intro c _
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact ⟨0, P1 g' c hk⟩
        | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    let z : Cell → ZMod 2 := fun c => if ∃ k : ℕ, s^[k] c ∈ T g' then 1 else 0
    have hz : ∀ b ∈ F, z (e1 b) = z (e2 b) := by
      intro b hb
      have hbB := hF hb
      obtain ⟨w, hw, hwb⟩ := hGsurj g₀ b hb
      have hwadj : adj w b := hwb ▸ hGadj g₀ w hw
      have hsw : s w = oth b w := by simp only [s, hwb]
      rcases (Wo_adj_iff hbB hw).1 hwadj with rfl | rfl
      · have : s (e1 b) = e2 b := by rw [hsw]; simp [oth]
        simp only [z, hB _ hw, this]
      · have : s (e2 b) = e1 b := by rw [hsw]; simp [oth, e1_ne_e2 b]
        simp only [z, hB _ hw, this]
    have hall := hconn z hz
    obtain ⟨t, ht⟩ := hne'
    have htW := ((memT g' t).1 ht).1
    have hz1 : z (1, 1) = 1 := by
      rw [← hall t htW]; simp only [z]; rw [if_pos ⟨0, ht⟩]
    have hbasin : ∀ c ∈ Wo p q, ∃ k : ℕ, s^[k] c ∈ T g' := by
      intro c hc
      have := hall c hc
      rw [hz1] at this
      by_contra hcon
      simp only [z, if_neg hcon] at this
      exact zero_ne_one this
    have hclosed : ∀ m : ℕ, ∀ c ∈ T g', s^[m] c ∈ T g' := by
      intro m
      induction m with
      | zero => intro c hc; exact hc
      | succ m ih => intro c hc; rw [Function.iterate_succ_apply']; exact P1 g' _ (ih c hc)
    have hiter : ∀ n : ℕ, ∀ x ∈ T g, ∃ u ∈ T g, s^[n] u = x := by
      intro n
      induction n with
      | zero => intro x hx; exact ⟨x, hx, rfl⟩
      | succ n ih =>
        intro x hx
        obtain ⟨u, hu, hux⟩ := ih x hx
        obtain ⟨u', hu', hu'u⟩ := P2 g u hu
        exact ⟨u', hu', by rw [Function.iterate_succ_apply, hu'u, hux]⟩
    let kf : Cell → ℕ := fun c => if hc : c ∈ Wo p q then (hbasin c hc).choose else 0
    have hkf : ∀ c ∈ Wo p q, s^[kf c] c ∈ T g' := by
      intro c hc
      simp only [kf, dif_pos hc]
      exact (hbasin c hc).choose_spec
    intro x hx
    obtain ⟨u, hu, hux⟩ := hiter ((T g).sup kf) x hx
    have huW := ((memT g u).1 hu).1
    have hle : kf u ≤ (T g).sup kf := le_sup hu
    rw [← hux, show (T g).sup kf = ((T g).sup kf - kf u) + kf u by omega,
      Function.iterate_add_apply]
    exact hclosed _ _ (hkf u huW)
  have hTinj : Function.Injective T := fun g g' h => P3 g g' h
  rw [← card_univ, ← card_image_of_injective univ hTinj]
  by_cases hex : ∃ g₁ : S, (T g₁).Nonempty
  · obtain ⟨g₁, hg₁⟩ := hex
    calc (univ.image T).card ≤ ({∅, T g₁} : Finset (Finset Cell)).card := by
          apply card_le_card
          intro t ht
          obtain ⟨g, -, rfl⟩ := mem_image.1 ht
          rcases (T g).eq_empty_or_nonempty with h | h
          · rw [h]; exact mem_insert_self _ _
          · rw [subset_antisymm (Pc g g₁ h hg₁) (Pc g₁ g hg₁ h)]
            exact mem_insert_of_mem (mem_singleton_self _)
      _ ≤ 2 := card_insert_le _ _
  · simp only [not_exists] at hex
    calc (univ.image T).card ≤ ({∅} : Finset (Finset Cell)).card := by
          apply card_le_card
          intro t ht
          obtain ⟨g, -, rfl⟩ := mem_image.1 ht
          rw [Finset.not_nonempty_iff_eq_empty.1 (hex g)]
          exact mem_singleton_self _
      _ ≤ 2 := by simp

theorem cnt_Wo_even {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (F : Finset Cell) (hF : F ⊆ Bk p q) :
    Even (cnt (Wo p q) (Bk p q) adj F) := by
  by_cases hc : (Wo p q).card = F.card
  · rw [← Nat.not_odd_iff_even, cnt_odd_iff_vertex adj _ _ _ hF hc]
    intro h
    have h11 : ((1 : ℤ), (1 : ℤ)) ∈ Wo p q := by rw [mem_Wo]; simp only; omega
    have := h (fun _ => 1) (fun d hd => by rw [sum_Wo_adj (hF hd)]; rfl) _ h11
    exact one_ne_zero this
  · rw [cnt_eq_zero_of_card_ne adj hc]; exact ⟨0, rfl⟩

theorem cnt_Wo_eq_two {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (F : Finset Cell) (hF : F ⊆ Bk p q)
    (hcard : (Wo p q).card = F.card)
    (hconn : ∀ z : Cell → ZMod 2, (∀ b ∈ F, z (e1 b) = z (e2 b)) →
      ∀ x ∈ Wo p q, z x = z (1, 1)) :
    cnt (Wo p q) (Bk p q) adj F = 2 := by
  have heven := cnt_Wo_even hp hq F hF
  have hpos : cnt (Wo p q) (Bk p q) adj F ≠ 0 := by
    have hnot : ¬ Odd (cnt (Wo p q) (Bk p q) adj F) := Nat.not_odd_iff_even.2 heven
    rw [cnt_odd_iff_edge adj _ _ _ hF hcard] at hnot
    push Not at hnot
    obtain ⟨w, hw, b₀, hb₀, hwb₀⟩ := hnot
    have hb₀B := hF hb₀
    have hu : e1 b₀ ∈ Wo p q := e1_mem hb₀B
    apply cnt_ne_zero_of_erase adj hu hb₀ hF (adj_e1 b₀)
    have hc' : ((Wo p q).erase (e1 b₀)).card = (F.erase b₀).card := by
      rw [card_erase_of_mem hu, card_erase_of_mem hb₀, hcard]
    have hodd : Odd (cnt ((Wo p q).erase (e1 b₀)) (Bk p q) adj (F.erase b₀)) := by
      rw [cnt_odd_iff_vertex adj _ _ _ ((erase_subset _ _).trans hF) hc']
      intro z hz
      set zt := Function.update z (e1 b₀) 0 with hzt
      have hsum : ∀ d ∈ Bk p q, ∑ x ∈ ((Wo p q).erase (e1 b₀)).filter (fun x => adj x d), z x =
          zt (e1 d) + zt (e2 d) := by
        intro d hd
        rw [filter_erase, sum_erase_update, sum_Wo_adj hd]
      have hloc : ∀ d ∈ F, zt (e1 d) = zt (e2 d) := by
        intro d hd
        by_cases hdb : d = b₀
        · have hdc : ∑ d ∈ F, w d * (zt (e1 d) + zt (e2 d)) = 0 := by
            have : ∑ d ∈ F, w d * (zt (e1 d) + zt (e2 d)) =
                ∑ x ∈ Wo p q, zt x * ∑ d ∈ F.filter (fun d => adj x d), w d := by
              rw [show ∑ d ∈ F, w d * (zt (e1 d) + zt (e2 d)) =
                  ∑ d ∈ F, w d * ∑ x ∈ (Wo p q).filter (fun x => adj x d), zt x from
                sum_congr rfl fun d hd => by rw [sum_Wo_adj (hF hd)]]
              simp_rw [mul_sum, sum_filter]
              rw [sum_comm]
              refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
              split_ifs <;> ring
            rw [this]
            exact sum_eq_zero fun x hx => by rw [hw x hx, mul_zero]
          rw [← add_sum_erase F _ hd] at hdc
          rw [sum_eq_zero (fun d' hd' => ?_), add_zero] at hdc
          · have hw1 : w d = 1 := by
              rw [hdb]
              revert hwb₀; generalize w b₀ = a; revert a; decide
            rw [hw1, one_mul, z2_add_eq_zero] at hdc
            exact hdc
          · have hd'F : d' ∈ F.erase b₀ := by rw [← hdb]; exact hd'
            have := hz d' hd'F
            rw [hsum d' (hF (mem_of_mem_erase hd'))] at this
            rw [this, mul_zero]
        · have := hz d (mem_erase.2 ⟨hdb, hd⟩)
          rw [hsum d (hF hd)] at this
          exact z2_add_eq_zero.1 this
      have hall := hconn zt hloc
      intro x hx
      have hx' := mem_of_mem_erase hx
      have hxu : x ≠ e1 b₀ := ne_of_mem_erase hx
      have h1 : zt (1, 1) = 0 := by rw [← hall (e1 b₀) hu]; simp [zt]
      have := hall x hx'
      rw [h1] at this
      rwa [hzt, Function.update_of_ne hxu] at this
    exact hodd.pos.ne'
  have hle := cnt_Wo_le_two F hF hconn
  obtain ⟨k, hk⟩ := heven
  omega

/-- If the dual edge set `D` has an odd number of rooted orientations, its primal complement
is connected. -/
theorem primal_conn_of_dual_odd {p q : ℤ} (hq : 1 ≤ q) (U D : Finset Cell) (hU : U ⊆ We p q)
    (hD : D ⊆ Bk p q) (hodd : Odd (cnt U (Bk p q) adj D)) :
    ∀ z : Cell → ZMod 2, (∀ b ∈ Bk p q \ D, z (e1 b) = z (e2 b)) →
      ∀ x ∈ Wo p q, z x = z (1, 1) := by
  intro z hz
  have hc := card_eq_of_cnt_ne_zero adj hodd.pos.ne'
  rw [cnt_odd_iff_edge adj _ _ _ hD hc] at hodd
  have hw := hodd (fun d => z (e1 d) + z (e2 d)) (fun x hx => by
    rw [sum_subset (filter_subset_filter _ hD)]
    · exact face_even (hU hx) z
    · intro d hd hdD
      have hdB := (mem_filter.1 hd).1
      have hdD' : d ∉ D := fun h => hdD (mem_filter.2 ⟨h, (mem_filter.1 hd).2⟩)
      exact z2_add_eq_zero.2 (hz d (mem_sdiff.2 ⟨hdB, hdD'⟩)))
  refine primal_conn hq z fun b hb => ?_
  by_cases hbD : b ∈ D
  · exact z2_add_eq_zero.1 (hw b hbD)
  · exact hz b (mem_sdiff.2 ⟨hb, hbD⟩)


/-! ## Theorem A: even white hole -/

/-- Colour of a cell: `true` for the majority colour of an odd board (corners included). -/
def white (x : Cell) : Bool := decide ((x.1 + x.2) % 2 = 0)

theorem white_ne {x y : Cell} (h : adj x y) : white x ≠ white y := by
  unfold white adj at *
  by_cases hx : (x.1 + x.2) % 2 = 0 <;> by_cases hy : (y.1 + y.2) % 2 = 0 <;> simp [hx, hy] <;> omega

theorem pmR_board_eq_cnt (S : Finset Cell) :
    pmR S adj = cnt (S.filter (fun x => white x = true)) (S.filter (fun x => white x = false)) adj
      (S.filter (fun x => white x = false)) :=
  pmR_eq_cnt S adj white (fun _ _ h => adj_symm h) (fun _ _ h => white_ne h)

theorem split_even_hole {p q : ℤ} {h : Cell} (hh : h ∈ We p q) :
    ((board (2 * p - 1) (2 * q - 1)).erase h).filter (fun x => white x = true) =
      (We p q).erase h ∪ Wo p q ∧
    ((board (2 * p - 1) (2 * q - 1)).erase h).filter (fun x => white x = false) = Bk p q := by
  rw [mem_We] at hh
  constructor
  · ext x
    simp only [mem_filter, mem_erase, mem_union, mem_We, mem_Wo, mem_board, white,
      decide_eq_true_eq, ne_eq, Prod.ext_iff]
    constructor <;> intro hx <;> omega
  · ext x
    simp only [mem_filter, mem_erase, mem_Bk, mem_board, white, decide_eq_false_iff_not, ne_eq,
      Prod.ext_iff]
    constructor <;> intro hx <;> omega

theorem thmA_zmod4 {p q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) {h : Cell} (hh : h ∈ We p q) :
    (pmR ((board (2 * p - 1) (2 * q - 1)).erase h) adj : ZMod 4) =
      2 * ((∑ D ∈ (Bk p q).powerset, cnt ((We p q).erase h) (Bk p q) adj D : ℕ) : ZMod 4) := by
  obtain ⟨hs1, hs2⟩ := split_even_hole hh
  have hdisj : Disjoint ((We p q).erase h) (Wo p q) := by
    rw [disjoint_left]
    intro x hx hx'
    have h1 := (mem_erase.1 hx).2
    rw [mem_We] at h1; rw [mem_Wo] at hx'
    omega
  rw [pmR_board_eq_cnt, hs1, hs2, cnt_union adj _ _ _ hdisj]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun D hD => ?_
  have hDB : D ⊆ Bk p q := mem_powerset.1 hD
  by_cases hodd : Odd (cnt ((We p q).erase h) (Bk p q) adj D)
  · have hc := card_eq_of_cnt_ne_zero adj hodd.pos.ne'
    have hcard : (Wo p q).card = (Bk p q \ D).card := by
      rw [card_sdiff_of_subset hDB, ← hc, card_erase_of_mem hh]
      have := card_identity (show 1 ≤ p by omega) (show 1 ≤ q by omega)
      have : 1 ≤ (We p q).card := card_pos.2 ⟨h, hh⟩
      omega
    have h2 := cnt_Wo_eq_two (show 1 ≤ p by omega) (show 1 ≤ q by omega) (Bk p q \ D)
      sdiff_subset hcard (primal_conn_of_dual_odd (show 1 ≤ q by omega) _ D
        ((erase_subset _ _).trans (fun x hx => hx)) hDB hodd)
    rw [h2]; push_cast; ring
  · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.1 hodd
    obtain ⟨b, hb⟩ := cnt_Wo_even (show 1 ≤ p by omega) (show 1 ≤ q by omega) (Bk p q \ D)
      sdiff_subset
    rw [ha, hb]; push_cast
    have h4 : (4 : ZMod 4) = 0 := rfl
    linear_combination ((a : ZMod 4) * b - a) * h4

/-- Distance-two adjacency: neighbouring faces of the primal grid. -/
def adj2 (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 = y.2 + 2 ∨ y.2 = x.2 + 2)) ∨ (x.2 = y.2 ∧ (x.1 = y.1 + 2 ∨ y.1 = x.1 + 2))

instance : DecidableRel adj2 := fun x y => by unfold adj2; infer_instance

theorem card_subtype_eq_filter {γ : Type*} [DecidableEq γ] (Y : Finset γ) (P : γ → Prop)
    [DecidablePred P] : Fintype.card {y : Y // P y} = (Y.filter P).card := by
  rw [← Fintype.card_coe (Y.filter P)]
  exact Fintype.card_congr
    { toFun := fun y => ⟨y.1.1, mem_filter.2 ⟨y.1.2, y.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_filter.1 y.2).1⟩, (mem_filter.1 y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_N4 (y : Cell) : (N4 y).card = 4 := by
  rw [card_eq_sum_ones, sum_N4]

theorem common_black_even {p q : ℤ} {u v : Cell} (hu : u ∈ We p q) (hv : v ∈ We p q) :
    (((Bk p q).filter (fun y => adj u y ∧ adj v y)).card : ZMod 2) = if adj2 u v then 1 else 0 := by
  rw [mem_We] at hu hv
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only at hu hv
  by_cases h2 : adj2 (u1, u2) (v1, v2)
  · rw [if_pos h2]
    have : (Bk p q).filter (fun y => adj (u1, u2) y ∧ adj (v1, v2) y) =
        {((u1 + v1) / 2, (u2 + v2) / 2)} := by
      ext ⟨b1, b2⟩
      simp only [adj2] at h2
      rw [mem_filter, mem_singleton, mem_Bk]
      simp only [adj, Prod.mk.injEq]
      constructor <;> intro h <;> omega
    rw [this, card_singleton, Nat.cast_one]
  · rw [if_neg h2]
    by_cases he : u1 = v1 ∧ u2 = v2
    · obtain ⟨rfl, rfl⟩ := he
      have : (Bk p q).filter (fun y => adj (u1, u2) y ∧ adj (u1, u2) y) = N4 (u1, u2) := by
        ext ⟨b1, b2⟩
        rw [mem_filter, mem_Bk]
        simp only [adj, N4, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor <;> intro h <;> omega
      rw [this, card_N4]
      rfl
    · have : (Bk p q).filter (fun y => adj (u1, u2) y ∧ adj (v1, v2) y) = ∅ := by
        ext ⟨b1, b2⟩
        simp only [adj2] at h2
        rw [mem_filter, mem_Bk]
        simp only [adj, Finset.notMem_empty, iff_false]
        intro h1
        omega
      rw [this, card_empty, Nat.cast_zero]

theorem Qsum_even_hole {p q : ℤ} {h : Cell} :
    (Qsum adj ((We p q).erase h) (Bk p q) : ZMod 2) = (pmR ((We p q).erase h) adj2 : ZMod 2) := by
  have hsymm : ∀ x y, adj2 x y → adj2 y x := fun x y hxy => by unfold adj2 at *; omega
  rw [← perm_count_zmod_eq_pmR _ adj2 hsymm, Qsum]
  push_cast
  have hc : ∀ (σ : Equiv.Perm ((We p q).erase h)),
      ∏ u : ((We p q).erase h), ((Fintype.card {y : Bk p q // adj u y ∧ adj (σ u) y} : ℕ) : ZMod 2) =
        if ∀ u : ((We p q).erase h), adj2 u (σ u) then 1 else 0 := by
    intro σ
    have hcu : ∀ u : ((We p q).erase h),
        ((Fintype.card {y : Bk p q // adj u y ∧ adj (σ u) y} : ℕ) : ZMod 2) =
          if adj2 u (σ u) then 1 else 0 := by
      intro u
      rw [card_subtype_eq_filter (Bk p q) (fun y => adj u y ∧ adj (σ u) y)]
      exact common_black_even (mem_of_mem_erase u.2) (mem_of_mem_erase (σ u).2)
    simp_rw [hcu]
    split_ifs with hall
    · exact prod_eq_one fun u _ => if_pos (hall u)
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      exact prod_eq_zero (mem_univ u) (if_neg hu)
  simp_rw [hc]
  rw [sum_boole, Fintype.card_subtype]

theorem pmR_congr {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (S : Finset γ) (S' : Finset δ)
    (A : γ → γ → Prop) (A' : δ → δ → Prop) [DecidableRel A] [DecidableRel A'] (e : S ≃ S')
    (he : ∀ x y : S, A' (e x) (e y) ↔ A x y) : pmR S A = pmR S' A' := by
  rw [pmR, pmR]
  refine Fintype.card_congr
    { toFun := fun f => ⟨fun y => e (f.1 (e.symm y)), fun y => ⟨?_, ?_⟩⟩
      invFun := fun f => ⟨fun x => e.symm (f.1 (e x)), fun x => ⟨?_, ?_⟩⟩
      left_inv := fun f => by apply Subtype.ext; funext x; simp
      right_inv := fun f => by apply Subtype.ext; funext y; simp }
  · have := (he (e.symm y) (f.1 (e.symm y))).2 (f.2 _).1
    simpa using this
  · simp [(f.2 _).2]
  · have := (he x (e.symm (f.1 (e x)))).1 (by simpa using (f.2 (e x)).1)
    exact this
  · simp [(f.2 _).2]

/-- The faces of the `(2p-1) × (2q-1)` board around the hole form the `(p-1) × (q-1)` board. -/
theorem pmR_faces {p q : ℤ} {h : Cell} (hh : h ∈ We p q) :
    pmR ((We p q).erase h) adj2 = pmR ((board (p - 1) (q - 1)).erase (h.1 / 2, h.2 / 2)) adj := by
  rw [mem_We] at hh
  symm
  refine pmR_congr _ _ adj adj2
    { toFun := fun x => ⟨(2 * x.1.1, 2 * x.1.2), ?_⟩
      invFun := fun y => ⟨(y.1.1 / 2, y.1.2 / 2), ?_⟩
      left_inv := fun x => ?_
      right_inv := fun y => ?_ } ?_
  · have := x.2
    simp only [mem_erase, mem_board, ne_eq, Prod.ext_iff] at this
    simp only [mem_erase, mem_We, ne_eq, Prod.ext_iff]
    omega
  · have := y.2
    simp only [mem_erase, mem_We, ne_eq, Prod.ext_iff] at this
    simp only [mem_erase, mem_board, ne_eq, Prod.ext_iff]
    omega
  · exact Subtype.ext (Prod.ext (by show 2 * x.1.1 / 2 = x.1.1; omega)
      (by show 2 * x.1.2 / 2 = x.1.2; omega))
  · have := y.2
    simp only [mem_erase, mem_We, ne_eq, Prod.ext_iff] at this
    exact Subtype.ext (Prod.ext (by show 2 * (y.1.1 / 2) = y.1.1; omega)
      (by show 2 * (y.1.2 / 2) = y.1.2; omega))
  · intro x y
    show adj2 (2 * x.1.1, 2 * x.1.2) (2 * y.1.1, 2 * y.1.2) ↔ adj x y
    simp only [adj, adj2]
    constructor <;> intro h <;> omega

/-- **Theorem A.** For an even white hole, `a(r, c; h) ≡ 2 · PM(G') (mod 4)` where `G'` is the
`(p-1) × (q-1)` board with the hole `(h₁/2, h₂/2)`. -/
theorem thmA {p q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) {h : Cell} (hh : h ∈ We p q) :
    pmR ((board (2 * p - 1) (2 * q - 1)).erase h) adj % 4 =
      2 * pmR ((board (p - 1) (q - 1)).erase (h.1 / 2, h.2 / 2)) adj % 4 := by
  have h4 := thmA_zmod4 hp hq hh
  have h2 := sum_cnt_zmod_eq_Qsum adj ((We p q).erase h) (Bk p q)
  rw [Qsum_even_hole, pmR_faces hh] at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have h4' : ((pmR ((board (2 * p - 1) (2 * q - 1)).erase h) adj : ℕ) : ZMod 4) =
      ((2 * ∑ D ∈ (Bk p q).powerset, cnt ((We p q).erase h) (Bk p q) adj D : ℕ) : ZMod 4) := by
    rw [h4]; push_cast; ring
  rw [ZMod.natCast_eq_natCast_iff'] at h4'
  omega

/-! ## Reflections of `ℤ` -/

/-- Reflection of `ℤ` onto `{0, …, p-1}` with period `2p`: `…, 1, 0, 0, 1, …, p-1, p-1, …`. -/
def psi (p k : ℤ) : ℤ := if k % (2 * p) < p then k % (2 * p) else 2 * p - 1 - k % (2 * p)

section Psi

variable {p : ℤ} (hp : 0 < p)
include hp

theorem psi_range (k : ℤ) : 0 ≤ psi p k ∧ psi p k < p := by
  have h1 := Int.emod_nonneg k (show 2 * p ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos k (show 0 < 2 * p by omega)
  unfold psi; split_ifs <;> omega

theorem psi_of_lt {k : ℤ} (h0 : 0 ≤ k) (h1 : k < p) : psi p k = k := by
  have : k % (2 * p) = k := Int.emod_eq_of_lt h0 (by omega)
  unfold psi; rw [this, if_pos h1]

omit hp in
theorem psi_add_mul (k m : ℤ) : psi p (k + 2 * p * m) = psi p k := by
  unfold psi; rw [Int.add_mul_emod_self_left]

omit hp in
theorem psi_add (k : ℤ) : psi p (k + 2 * p) = psi p k := by
  simpa using psi_add_mul (p := p) k 1

theorem psi_neg (k : ℤ) : psi p (-1 - k) = psi p k := by
  have h1 := Int.emod_nonneg k (show 2 * p ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos k (show 0 < 2 * p by omega)
  have h3 := Int.emod_add_mul_ediv k (2 * p)
  have h4 : -1 - k = (2 * p - 1 - k % (2 * p)) + 2 * p * (-(k / (2 * p)) - 1) := by linarith
  have h5 : (-1 - k) % (2 * p) = 2 * p - 1 - k % (2 * p) := by
    rw [h4, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold psi; rw [h5]; split_ifs <;> omega

theorem psi_succ {u : ℤ} (h0 : 0 ≤ u) (h1 : u < p) :
    psi p (u + 1) = if u + 1 < p then u + 1 else u := by
  split_ifs with h
  · exact psi_of_lt hp (by omega) h
  · have hu : u + 1 = p := by omega
    have : (u + 1) % (2 * p) = u + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    unfold psi; rw [this, if_neg (by omega)]; omega

theorem psi_pred {u : ℤ} (h0 : 0 ≤ u) (h1 : u < p) :
    psi p (u - 1) = if 1 ≤ u then u - 1 else u := by
  split_ifs with h
  · exact psi_of_lt hp (by omega) (by omega)
  · have hu : u = 0 := by omega
    subst hu
    have := psi_neg hp 0
    simp only [sub_zero] at this
    rw [show (0 : ℤ) - 1 = -1 by norm_num, this, psi_of_lt hp le_rfl hp]

theorem psi_nbr (k : ℤ) :
    (psi p (k + 1) = psi p (psi p k + 1) ∧ psi p (k - 1) = psi p (psi p k - 1)) ∨
    (psi p (k + 1) = psi p (psi p k - 1) ∧ psi p (k - 1) = psi p (psi p k + 1)) := by
  have h1 := Int.emod_nonneg k (show 2 * p ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos k (show 0 < 2 * p by omega)
  have h3 := Int.emod_add_mul_ediv k (2 * p)
  set t := k % (2 * p)
  set m := k / (2 * p)
  have hk1 : k + 1 = (t + 1) + 2 * p * m := by linarith
  have hk2 : k - 1 = (t - 1) + 2 * p * m := by linarith
  rw [hk1, hk2, psi_add_mul, psi_add_mul]
  by_cases ht : t < p
  · left
    have : psi p k = t := by unfold psi; rw [if_pos ht]
    rw [this]; exact ⟨rfl, rfl⟩
  · right
    have : psi p k = 2 * p - 1 - t := by unfold psi; rw [if_neg ht]
    rw [this]
    constructor
    · rw [← psi_neg hp (t + 1), show -1 - (t + 1) = (2 * p - 1 - t - 1) + 2 * p * (-1) by ring,
        psi_add_mul]
    · rw [← psi_neg hp (t - 1), show -1 - (t - 1) = (2 * p - 1 - t + 1) + 2 * p * (-1) by ring,
        psi_add_mul]

end Psi

theorem psi_psi {d p : ℤ} (hd : 0 < d) (hp : 0 < p) (hdp : d ∣ p) (k : ℤ) :
    psi d (psi p k) = psi d k := by
  obtain ⟨n, rfl⟩ := hdp
  have h3 := Int.emod_add_mul_ediv k (2 * (d * n))
  set t := k % (2 * (d * n))
  set m := k / (2 * (d * n))
  have hk : k = t + 2 * d * (n * m) := by linarith
  have hpk : psi d k = psi d t := by rw [hk, psi_add_mul]
  have hin : psi (d * n) k = t ∨ psi (d * n) k = 2 * (d * n) - 1 - t := by
    unfold psi
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hin with h | h
  · rw [h, hpk]
  · rw [h, show 2 * (d * n) - 1 - t = (-1 - t) + 2 * d * n by ring, psi_add_mul, psi_neg hd, hpk]

/-- The even-cut condition on `P_p □ P_q`, vertices `(i, j)` with `0 ≤ i < p`, `0 ≤ j < q`:
clamped neighbours contribute `y v + y v = 0`, so only genuine neighbours matter. -/
def ECond (p q : ℤ) (y : ℤ → ℤ → ZMod 2) : Prop :=
  ∀ i j, 0 ≤ i → i < p → 0 ≤ j → j < q →
    y (psi p (i + 1)) j + y (psi p (i - 1)) j + y i (psi q (j + 1)) + y i (psi q (j - 1)) = 0

/-- Every even cut of `P_p □ P_q` is constant. -/
def ECT (p q : ℤ) : Prop :=
  ∀ y, ECond p q y → ∀ i j, 0 ≤ i → i < p → 0 ≤ j → j < q → y i j = y 0 0

theorem ECond_add_const {p q : ℤ} {y : ℤ → ℤ → ZMod 2} (h : ECond p q y) (c : ZMod 2) :
    ECond p q (fun i j => y i j + c) := by
  intro i j h1 h2 h3 h4
  have := h i j h1 h2 h3 h4
  have h22 : (2 : ZMod 2) = 0 := rfl
  linear_combination this + 2 * c * h22

theorem shift_diag {X : ℤ → ℤ → ZMod 2} (hX : ∀ i j, X (i + 1) (j + 1) = X i j) :
    ∀ i j, X i j = X (i - j) 0 := by
  have hn : ∀ n : ℕ, ∀ i j, X (i + n) (j + n) = X i j := by
    intro n
    induction n with
    | zero => intro i j; simp
    | succ n ih =>
      intro i j
      have := hX (i + n) (j + n)
      push_cast
      rw [← ih i j, ← this]; ring_nf
  intro i j
  rcases le_or_gt 0 j with hj | hj
  · have := hn j.toNat (i - j) 0
    rw [Int.toNat_of_nonneg hj] at this
    simpa using this
  · have := hn (-j).toNat i j
    rw [Int.toNat_of_nonneg (by omega)] at this
    rw [← this]; ring_nf

theorem gcd_one_ECT {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (hpq : Int.gcd p q = 1) : ECT p q := by
  intro y hy
  have h22 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨X, hXdef⟩ : ∃ X : ℤ → ℤ → ZMod 2, ∀ i j, X i j = y (psi p i) (psi q j) :=
    ⟨_, fun _ _ => rfl⟩
  -- the unfolded function satisfies the even-cut equation on all of `ℤ²`
  have hX : ∀ i j, X (i + 1) j + X (i - 1) j + X i (j + 1) + X i (j - 1) = 0 := by
    intro i j
    have hi := psi_range hp i
    have hj := psi_range hq j
    have hE := hy (psi p i) (psi q j) hi.1 hi.2 hj.1 hj.2
    simp only [hXdef]
    rcases psi_nbr hp i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases psi_nbr hq j with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    · rw [a1, a2, b1, b2]; linear_combination hE
  have hXp : ∀ i j, X (i + 2 * p) j = X i j := fun i j => by simp only [hXdef, psi_add]
  have hXq : ∀ i j, X i (j + 2 * q) = X i j := fun i j => by simp only [hXdef, psi_add]
  have hXr : ∀ i j, X (-1 - i) j = X i j := fun i j => by simp only [hXdef, psi_neg hp]
  have hXr' : ∀ i j, X i (-1 - j) = X i j := fun i j => by simp only [hXdef, psi_neg hq]
  have hXpn : ∀ n i j : ℤ, X (i + 2 * p * n) j = X i j := by
    intro n i j
    have h := ((show Function.Periodic (fun i => X i j) (2 * p) from fun i => hXp i j).int_mul n) i
    simp only [Int.cast_id] at h
    rw [show 2 * p * n = n * (2 * p) by ring]; exact h
  have hXqn : ∀ n i j : ℤ, X i (j + 2 * q * n) = X i j := by
    intro n i j
    have h := ((show Function.Periodic (fun j => X i j) (2 * q) from fun j => hXq i j).int_mul n) j
    simp only [Int.cast_id] at h
    rw [show 2 * q * n = n * (2 * q) by ring]; exact h
  obtain ⟨F, hFdef⟩ : ∃ F : ℤ → ℤ → ZMod 2, ∀ i j, F i j = X (i + 1) j + X i (j + 1) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ∀ i j, F (i + 1) (j + 1) = F i j := by
    intro i j
    rw [hFdef, hFdef]
    have := hX (i + 1) (j + 1)
    simp only [add_sub_cancel_right] at this
    linear_combination this - (X i (j + 1) + X (i + 1) j) * h22
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℤ → ZMod 2, ∀ k, φ k = F k 0 := ⟨_, fun _ => rfl⟩
  have hFφ : ∀ i j, F i j = φ (i - j) := by
    intro i j; rw [hφdef]; exact shift_diag hF i j
  have hφp : Function.Periodic φ (2 * p) := by
    intro k
    rw [hφdef, hφdef, hFdef, hFdef, show k + 2 * p + 1 = (k + 1) + 2 * p by ring, hXp, hXp]
  have hq0 : ∀ i, X i (2 * q) = X i 0 := fun i => by simpa using hXq i 0
  have hq1 : ∀ i, X i (2 * q + 1) = X i 1 := fun i => by
    rw [show 2 * q + 1 = 1 + 2 * q by ring]; exact hXq i 1
  have hφq : Function.Periodic φ (2 * q) := by
    intro k
    have h1 := hFφ (k + 2 * q) (2 * q)
    rw [add_sub_cancel_right] at h1
    rw [← h1, hφdef, hFdef, hFdef, hq0, hq1, zero_add]
  have hbez : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
    have := Int.gcd_eq_gcd_ab p q
    rw [hpq] at this; push_cast at this; linarith
  set a := Int.gcdA p q
  set b := Int.gcdB p q
  have h2ab : (2 : ℤ) = a * (2 * p) + b * (2 * q) := by linear_combination (-2 : ℤ) * hbez
  have hφ2 : Function.Periodic φ 2 := by
    have := (hφp.int_mul a).add_period (hφq.int_mul b)
    simp only [Int.cast_id] at this
    rw [h2ab]; exact this
  have hφmod : ∀ k, φ k = φ (k % 2) := by
    intro k
    have := (hφ2.int_mul (k / 2)) (k % 2)
    simp only [Int.cast_id] at this
    rw [← this]; congr 1; omega
  have hG : ∀ i j, X (i + 1) (j + 1) = X i j + φ (-2 - i - j) := by
    intro i j
    have h1 := hFφ (-2 - i) j
    have h2 : F (-2 - i) j = X i j + X (i + 1) (j + 1) := by
      rw [hFdef, show -2 - i + 1 = -1 - i by ring, hXr, show -2 - i = -1 - (i + 1) by ring, hXr]
    have := h2.symm.trans h1
    linear_combination this - X i j * h22
  have hφ0 : φ 0 = 0 := by
    have h1 := hG (-1) (-1)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, show (-2 : ℤ) - -1 - -1 = 0 by norm_num] at h1
    have h2 : X (-1) (-1) = X 0 0 := by
      have := hXr 0 (-1); have h' := hXr' 0 0
      simp only [sub_zero] at this h'
      rw [this, h']
    rw [h2] at h1
    linear_combination -h1
  have hdiag1 : ∀ k : ℤ, X (k + 1) (k + 2) = X k (k + 1) + φ 1 := by
    intro k
    rw [show k + 2 = (k + 1) + 1 by ring, hG k (k + 1), hφmod (-2 - k - (k + 1))]
    congr 2; omega
  have hdiagk : ∀ k : ℤ, X k (k + 1) = X 0 1 + (k : ZMod 2) * φ 1 := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, hdiag1, ih]; push_cast; ring
    | pred n ih =>
      have := hdiag1 (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -n by ring, show -(n : ℤ) - 1 + 2 = -n + 1 by ring, ih] at this
      rw [show -(n : ℤ) - 1 + 1 = -n by ring]
      push_cast at this ⊢
      linear_combination -this
  have hφ1 : φ 1 = 0 := by
    have hsym : X (2 * p * (-a) - 1) (2 * p * (-a) - 1 + 1) = X 0 1 := by
      rw [show 2 * p * (-a) - 1 + 1 = (-1 - 1) + 2 * q * b by linear_combination (-2 : ℤ) * hbez,
        hXqn, hXr', show 2 * p * (-a) - 1 = (-1 - 0) + 2 * p * (-a) by ring, hXpn, hXr]
    rw [hdiagk] at hsym
    have hodd : ((2 * p * (-a) - 1 : ℤ) : ZMod 2) = 1 := by
      rw [show (2 * p * (-a) - 1 : ℤ) = 2 * (-(p * a) - 1) + 1 by ring]
      push_cast; rw [h22]; ring
    rw [hodd, one_mul] at hsym
    linear_combination hsym
  have hφz : ∀ k, φ k = 0 := by
    intro k
    rw [hφmod]
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h]
    · exact hφ0
    · exact hφ1
  have hXd : ∀ i j, X (i + 1) (j + 1) = X i j := fun i j => by rw [hG, hφz, add_zero]
  have hXY := shift_diag hXd
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℤ → ZMod 2, ∀ k, Y k = X k 0 := ⟨_, fun _ => rfl⟩
  have hYp : Function.Periodic Y (2 * p) := fun k => by rw [hYdef, hYdef, hXp]
  have hYq : Function.Periodic Y (2 * q) := by
    intro k
    have := hXY (k + 2 * q) (2 * q)
    rw [hq0, add_sub_cancel_right] at this
    rw [hYdef, hYdef, this]
  have hY2 : Function.Periodic Y 2 := by
    have := (hYp.int_mul a).add_period (hYq.int_mul b)
    simp only [Int.cast_id] at this
    rw [h2ab]; exact this
  have hYmod : ∀ k, Y k = Y (k % 2) := by
    intro k
    have := (hY2.int_mul (k / 2)) (k % 2)
    simp only [Int.cast_id] at this
    rw [← this]; congr 1; omega
  -- in the box, `y` is a checkerboard
  have hyv : ∀ i j, 0 ≤ i → i < p → 0 ≤ j → j < q → y i j = Y ((i - j) % 2) := by
    intro i j h1 h2 h3 h4
    have : y i j = X i j := by rw [hXdef, psi_of_lt hp h1 h2, psi_of_lt hq h3 h4]
    rw [this, hXY, ← hYdef, hYmod]
  have hev : ∀ i j, 0 ≤ i → i < p → 0 ≤ j → j < q → (i - j) % 2 = 0 → y i j = Y 0 := by
    intro i j h1 h2 h3 h4 h5; rw [hyv i j h1 h2 h3 h4, h5]
  have hod : ∀ i j, 0 ≤ i → i < p → 0 ≤ j → j < q → (i - j) % 2 = 1 → y i j = Y 1 := by
    intro i j h1 h2 h3 h4 h5; rw [hyv i j h1 h2 h3 h4, h5]
  have h00 : y 0 0 = Y 0 := hev 0 0 le_rfl hp le_rfl hq (by norm_num)
  -- a vertex of odd degree forces the two colours to agree
  have hY10 : p = 1 ∧ q = 1 ∨ Y 1 = Y 0 := by
    have hcase : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ 2 ≤ q) ∨ (2 ≤ p ∧ q = 1) ∨ (2 ≤ p ∧ 3 ≤ q) ∨
        (3 ≤ p ∧ q = 2) ∨ (p = 2 ∧ q = 2) := by omega
    rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      subst h1
      have hE := hy 0 0 le_rfl one_pos le_rfl hq
      have e1 : psi 1 (0 + 1) = 0 := by rw [psi_succ one_pos le_rfl one_pos]; norm_num
      have e2 : psi 1 (0 - 1) = 0 := by rw [psi_pred one_pos le_rfl one_pos]; norm_num
      have e3 : psi q (0 + 1) = 1 := by rw [psi_succ hq le_rfl hq, if_pos (by omega)]; norm_num
      have e4 : psi q (0 - 1) = 0 := by rw [psi_pred hq le_rfl hq]; norm_num
      rw [e1, e2, e3, e4, hod 0 1 le_rfl one_pos zero_le_one (by omega) (by norm_num), h00] at hE
      linear_combination hE - 2 * Y 0 * h22
    · right
      subst h2
      have hE := hy 0 0 le_rfl hp le_rfl one_pos
      have e1 : psi p (0 + 1) = 1 := by rw [psi_succ hp le_rfl hp, if_pos (by omega)]; norm_num
      have e2 : psi p (0 - 1) = 0 := by rw [psi_pred hp le_rfl hp]; norm_num
      have e3 : psi 1 (0 + 1) = 0 := by rw [psi_succ one_pos le_rfl one_pos]; norm_num
      have e4 : psi 1 (0 - 1) = 0 := by rw [psi_pred one_pos le_rfl one_pos]; norm_num
      rw [e1, e2, e3, e4, hod 1 0 zero_le_one (by omega) le_rfl one_pos (by norm_num), h00] at hE
      linear_combination hE - 2 * Y 0 * h22
    · right
      have hE := hy 0 1 le_rfl hp zero_le_one (by omega)
      have e1 : psi p (0 + 1) = 1 := by rw [psi_succ hp le_rfl hp, if_pos (by omega)]; norm_num
      have e2 : psi p (0 - 1) = 0 := by rw [psi_pred hp le_rfl hp]; norm_num
      have e3 : psi q (1 + 1) = 2 := psi_of_lt hq (by norm_num) (by omega)
      have e4 : psi q (1 - 1) = 0 := by rw [psi_pred hq zero_le_one (by omega)]; norm_num
      rw [e1, e2, e3, e4, hev 1 1 zero_le_one (by omega) zero_le_one (by omega) (by norm_num),
        hod 0 1 le_rfl hp zero_le_one (by omega) (by norm_num),
        hev 0 2 le_rfl hp (by norm_num) (by omega) (by norm_num), h00] at hE
      linear_combination hE - 2 * Y 0 * h22
    · right
      subst h2
      have hE := hy 1 0 zero_le_one (by omega) le_rfl hq
      have e1 : psi p (1 + 1) = 2 := psi_of_lt hp (by norm_num) (by omega)
      have e2 : psi p (1 - 1) = 0 := by rw [psi_pred hp zero_le_one (by omega)]; norm_num
      have e3 : psi 2 (0 + 1) = 1 := psi_of_lt (by norm_num) (by norm_num) (by norm_num)
      have e4 : psi 2 (0 - 1) = 0 := by rw [psi_pred (by norm_num) le_rfl (by norm_num)]; norm_num
      rw [e1, e2, e3, e4, hev 2 0 (by norm_num) (by omega) le_rfl (by norm_num) (by norm_num),
        hev 1 1 zero_le_one (by omega) zero_le_one (by norm_num) (by norm_num),
        hod 1 0 zero_le_one (by omega) le_rfl (by norm_num) (by norm_num), h00] at hE
      linear_combination hE - 2 * Y 0 * h22
    · subst h1; subst h2; norm_num at hpq
  intro i j h1 h2 h3 h4
  rw [h00]
  rcases hY10 with ⟨rfl, rfl⟩ | hY
  · have : i = 0 := by omega
    have : j = 0 := by omega
    subst i; subst j; exact h00
  · rcases Int.emod_two_eq_zero_or_one (i - j) with h | h
    · exact hev i j h1 h2 h3 h4 h
    · rw [hod i j h1 h2 h3 h4 h, hY]

theorem ind_sum_even (d u v : ℤ) (hu0 : 0 ≤ u) (hu1 : u < d) (hv0 : 0 ≤ v) (hv1 : v < d) :
    ((if (if u + 1 < d then u + 1 else u) = v then 1 else 0 : ZMod 2) +
      (if (if 1 ≤ u then u - 1 else u) = v then 1 else 0) +
      (if u = (if v + 1 < d then v + 1 else v) then 1 else 0) +
      (if u = (if 1 ≤ v then v - 1 else v) then 1 else 0)) = 0 := by
  split_ifs <;> first | (exfalso; omega) | decide

theorem ECT_gcd_one {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (h : ECT p q) : Int.gcd p q = 1 := by
  by_contra hne
  set d : ℤ := (Int.gcd p q : ℤ) with hd
  have hd0 : 0 < d := by
    have := Int.gcd_pos_of_ne_zero_left q (show p ≠ 0 by omega)
    omega
  have hd2 : 2 ≤ d := by
    have : d ≠ 1 := by intro h1; apply hne; omega
    omega
  have hdp : d ∣ p := Int.gcd_dvd_left p q
  have hdq : d ∣ q := Int.gcd_dvd_right p q
  have hq2 : 2 ≤ q := by
    obtain ⟨n, hn⟩ := hdq
    rcases lt_trichotomy n 0 with h1 | h1 | h1
    · nlinarith
    · subst h1; omega
    · nlinarith
  set y : ℤ → ℤ → ZMod 2 := fun i j => if psi d i = psi d j then 1 else 0 with hydef
  have hEC : ECond p q y := by
    intro i j h1 h2 h3 h4
    simp only [hydef]
    rw [psi_psi hd0 hp hdp, psi_psi hd0 hp hdp, psi_psi hd0 hq hdq, psi_psi hd0 hq hdq]
    have hu := psi_range hd0 i
    have hv := psi_range hd0 j
    have hs := ind_sum_even d (psi d i) (psi d j) hu.1 hu.2 hv.1 hv.2
    rw [← psi_succ hd0 hu.1 hu.2, ← psi_pred hd0 hu.1 hu.2, ← psi_succ hd0 hv.1 hv.2,
      ← psi_pred hd0 hv.1 hv.2] at hs
    rcases psi_nbr hd0 i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases psi_nbr hd0 j with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    · rw [a1, a2, b1, b2]; linear_combination hs
  have := h y hEC 0 1 le_rfl hp zero_le_one (by omega)
  simp only [hydef] at this
  rw [psi_of_lt hd0 le_rfl hd0, psi_of_lt hd0 zero_le_one (by omega)] at this
  simp at this

theorem ECT_iff {p q : ℤ} (hp : 0 < p) (hq : 0 < q) : ECT p q ↔ Int.gcd p q = 1 :=
  ⟨ECT_gcd_one hp hq, gcd_one_ECT hp hq⟩


/-! ## Odd white hole: parity equals the even-cut criterion on `P_p □ P_q` -/

theorem split_odd_hole {p q : ℤ} {h : Cell} (hh : h ∈ Wo p q) :
    ((board (2 * p - 1) (2 * q - 1)).erase h).filter (fun x => white x = true) =
      We p q ∪ (Wo p q).erase h ∧
    ((board (2 * p - 1) (2 * q - 1)).erase h).filter (fun x => white x = false) = Bk p q := by
  rw [mem_Wo] at hh
  constructor
  · ext x
    simp only [mem_filter, mem_erase, mem_union, mem_We, mem_Wo, mem_board, white,
      decide_eq_true_eq, ne_eq, Prod.ext_iff]
    constructor <;> intro hx <;> omega
  · ext x
    simp only [mem_filter, mem_erase, mem_Bk, mem_board, white, decide_eq_false_iff_not, ne_eq,
      Prod.ext_iff]
    constructor <;> intro hx <;> omega

/-- A primal spanning tree (odd number of rooted orientations) has a dual complement with an odd
number of rooted orientations. -/
theorem dual_odd_of_primal_odd {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : Cell} (hh : h ∈ Wo p q)
    (F : Finset Cell) (hF : F ⊆ Bk p q) (hodd : Odd (cnt ((Wo p q).erase h) (Bk p q) adj F)) :
    Odd (cnt (We p q) (Bk p q) adj (Bk p q \ F)) := by
  have hc := card_eq_of_cnt_ne_zero adj hodd.pos.ne'
  have hcard : (We p q).card = (Bk p q \ F).card := by
    rw [card_sdiff_of_subset hF, ← hc, card_erase_of_mem hh]
    have := card_identity hp hq
    have : 1 ≤ (Wo p q).card := card_pos.2 ⟨h, hh⟩
    omega
  rw [cnt_odd_iff_edge adj _ _ _ hF hc] at hodd
  rw [cnt_odd_iff_vertex adj _ _ _ sdiff_subset hcard]
  intro z hz
  set g : Cell → ZMod 2 := fun c => if c ∈ We p q then z c else 0 with hgdef
  have hg0 : ∀ c, c ∉ We p q → g c = 0 := fun c hc => by simp [hgdef, hc]
  have hwdef : ∀ d ∈ Bk p q, ∑ x ∈ (We p q).filter (fun x => adj x d), z x = g (d1 d) + g (d2 d) :=
    fun d hd => by rw [sum_adj_even hd (We p q) subset_rfl]
  have hw := hodd (fun d => g (d1 d) + g (d2 d)) (fun x hx => by
    rw [sum_subset (filter_subset_filter _ hF)]
    · exact face_odd (mem_of_mem_erase hx) g hg0
    · intro d hd hdF
      have hdB := (mem_filter.1 hd).1
      have hdF' : d ∉ F := fun h' => hdF (mem_filter.2 ⟨h', (mem_filter.1 hd).2⟩)
      rw [← hwdef d hdB]
      exact hz d (mem_sdiff.2 ⟨hdB, hdF'⟩))
  refine dual_conn z fun b hb => ?_
  by_cases hbF : b ∈ F
  · exact hw b hbF
  · rw [← hwdef b hb]; exact hz b (mem_sdiff.2 ⟨hb, hbF⟩)

theorem pmR_odd_hole_zmod {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : Cell} (hh : h ∈ Wo p q) :
    (pmR ((board (2 * p - 1) (2 * q - 1)).erase h) adj : ZMod 2) =
      (Qsum adj ((Wo p q).erase h) (Bk p q) : ZMod 2) := by
  obtain ⟨hs1, hs2⟩ := split_odd_hole hh
  have hdisj : Disjoint (We p q) ((Wo p q).erase h) := by
    rw [disjoint_left]
    intro x hx hx'
    have h1 := (mem_erase.1 hx').2
    rw [mem_We] at hx; rw [mem_Wo] at h1
    omega
  rw [pmR_board_eq_cnt, hs1, hs2, cnt_union adj _ _ _ hdisj, ← sum_cnt_zmod_eq_Qsum]
  push_cast
  have hre : ∑ D ∈ (Bk p q).powerset, (cnt ((Wo p q).erase h) (Bk p q) adj (Bk p q \ D) : ZMod 2) =
      ∑ F ∈ (Bk p q).powerset, (cnt ((Wo p q).erase h) (Bk p q) adj F : ZMod 2) := by
    refine sum_nbij' (fun D => Bk p q \ D) (fun F => Bk p q \ F) ?_ ?_ ?_ ?_ ?_
    · intro D _; exact mem_powerset.2 sdiff_subset
    · intro F _; exact mem_powerset.2 sdiff_subset
    · intro D hD; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hD)
    · intro F hF; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hF)
    · intro D _; rfl
  rw [← hre]
  refine sum_congr rfl fun D hD => ?_
  have hDB : D ⊆ Bk p q := mem_powerset.1 hD
  by_cases hodd : Odd (cnt ((Wo p q).erase h) (Bk p q) adj (Bk p q \ D))
  · have h1 := dual_odd_of_primal_odd hp hq hh _ sdiff_subset hodd
    rw [Finset.sdiff_sdiff_eq_self hDB] at h1
    rw [(ZMod.natCast_eq_one_iff_odd).2 h1, one_mul]
  · rw [(ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 hodd), mul_zero]

/-- Even-cut functional of `z` at the primal vertex `u`. -/
def ECat (p q : ℤ) (z : Cell → ZMod 2) (u : Cell) : ZMod 2 :=
  ∑ b ∈ (Bk p q).filter (fun b => adj u b), (z (e1 b) + z (e2 b))

theorem ECat_handshake {p q : ℤ} (z : Cell → ZMod 2) : ∑ u ∈ Wo p q, ECat p q z u = 0 := by
  unfold ECat
  have : ∑ u ∈ Wo p q, ∑ b ∈ (Bk p q).filter (fun b => adj u b), (z (e1 b) + z (e2 b)) =
      ∑ b ∈ Bk p q, ∑ u ∈ (Wo p q).filter (fun u => adj u b), (z (e1 b) + z (e2 b)) := by
    simp_rw [sum_filter]
    exact sum_comm
  rw [this]
  refine sum_eq_zero fun b hb => ?_
  rw [sum_Wo_adj hb (fun _ => z (e1 b) + z (e2 b))]
  linear_combination (z (e1 b) + z (e2 b)) * z2_two

theorem ECat_congr {p q : ℤ} {z z' : Cell → ZMod 2} (hzz : ∀ c ∈ Wo p q, z c = z' c) (u : Cell) :
    ECat p q z u = ECat p q z' u := by
  unfold ECat
  refine sum_congr rfl fun b hb => ?_
  have hbB := (mem_filter.1 hb).1
  rw [hzz _ (e1_mem hbB), hzz _ (e2_mem hbB)]

section Terms

variable {p q : ℤ} {i j : ℤ} (z : Cell → ZMod 2)

theorem term_R (hp : 1 ≤ p) (hi0 : 0 ≤ i) (hi1 : i < p) (hj0 : 0 ≤ j) (hj1 : j < q) : (if (2 * i + 1 + 1, 2 * j + 1) ∈ Bk p q then
      z (e1 (2 * i + 1 + 1, 2 * j + 1)) + z (e2 (2 * i + 1 + 1, 2 * j + 1)) else 0) =
    z (2 * i + 1, 2 * j + 1) + z (2 * psi p (i + 1) + 1, 2 * j + 1) := by
  rw [psi_succ (by omega) hi0 hi1]
  have c : ¬ (2 * i + 1 + 1) % 2 = 1 := by omega
  split_ifs with hb hlt hlt
  · simp only [e1, e2, c, if_false]; ring_nf
  · exfalso; rw [mem_Bk] at hb; simp only at hb; omega
  · exfalso; apply hb; rw [mem_Bk]; simp only; omega
  · exact (z2_add_eq_zero.2 rfl).symm

theorem term_L (hp : 1 ≤ p) (hi0 : 0 ≤ i) (hi1 : i < p) (hj0 : 0 ≤ j) (hj1 : j < q) : (if (2 * i + 1 - 1, 2 * j + 1) ∈ Bk p q then
      z (e1 (2 * i + 1 - 1, 2 * j + 1)) + z (e2 (2 * i + 1 - 1, 2 * j + 1)) else 0) =
    z (2 * psi p (i - 1) + 1, 2 * j + 1) + z (2 * i + 1, 2 * j + 1) := by
  rw [psi_pred (by omega) hi0 hi1]
  have c : ¬ (2 * i + 1 - 1) % 2 = 1 := by omega
  split_ifs with hb hlt hlt
  · simp only [e1, e2, c, if_false]; ring_nf
  · exfalso; rw [mem_Bk] at hb; simp only at hb; omega
  · exfalso; apply hb; rw [mem_Bk]; simp only; omega
  · exact (z2_add_eq_zero.2 rfl).symm

theorem term_U (hq : 1 ≤ q) (hi0 : 0 ≤ i) (hi1 : i < p) (hj0 : 0 ≤ j) (hj1 : j < q) : (if (2 * i + 1, 2 * j + 1 + 1) ∈ Bk p q then
      z (e1 (2 * i + 1, 2 * j + 1 + 1)) + z (e2 (2 * i + 1, 2 * j + 1 + 1)) else 0) =
    z (2 * i + 1, 2 * j + 1) + z (2 * i + 1, 2 * psi q (j + 1) + 1) := by
  rw [psi_succ (by omega) hj0 hj1]
  have c : (2 * i + 1) % 2 = 1 := by omega
  split_ifs with hb hlt hlt
  · simp only [e1, e2, c, if_true]; ring_nf
  · exfalso; rw [mem_Bk] at hb; simp only at hb; omega
  · exfalso; apply hb; rw [mem_Bk]; simp only; omega
  · exact (z2_add_eq_zero.2 rfl).symm

theorem term_D (hq : 1 ≤ q) (hi0 : 0 ≤ i) (hi1 : i < p) (hj0 : 0 ≤ j) (hj1 : j < q) : (if (2 * i + 1, 2 * j + 1 - 1) ∈ Bk p q then
      z (e1 (2 * i + 1, 2 * j + 1 - 1)) + z (e2 (2 * i + 1, 2 * j + 1 - 1)) else 0) =
    z (2 * i + 1, 2 * psi q (j - 1) + 1) + z (2 * i + 1, 2 * j + 1) := by
  rw [psi_pred (by omega) hj0 hj1]
  have c : (2 * i + 1) % 2 = 1 := by omega
  split_ifs with hb hlt hlt
  · simp only [e1, e2, c, if_true]; ring_nf
  · exfalso; rw [mem_Bk] at hb; simp only at hb; omega
  · exfalso; apply hb; rw [mem_Bk]; simp only; omega
  · exact (z2_add_eq_zero.2 rfl).symm

theorem ECat_eq (hp : 1 ≤ p) (hq : 1 ≤ q) (hi0 : 0 ≤ i) (hi1 : i < p) (hj0 : 0 ≤ j)
    (hj1 : j < q) : ECat p q z (2 * i + 1, 2 * j + 1) =
    z (2 * psi p (i + 1) + 1, 2 * j + 1) + z (2 * psi p (i - 1) + 1, 2 * j + 1) +
      z (2 * i + 1, 2 * psi q (j + 1) + 1) + z (2 * i + 1, 2 * psi q (j - 1) + 1) := by
  unfold ECat
  rw [sum_filter_adj']
  simp only
  rw [term_R z hp hi0 hi1 hj0 hj1, term_L z hp hi0 hi1 hj0 hj1, term_U z hq hi0 hi1 hj0 hj1,
    term_D z hq hi0 hi1 hj0 hj1]
  linear_combination 2 * z (2 * i + 1, 2 * j + 1) * z2_two

end Terms

theorem Qsum_row {p q : ℤ} {h : Cell} (x : ((Wo p q).erase h) → ZMod 2)
    (i : ((Wo p q).erase h)) :
    ∑ j : ((Wo p q).erase h),
        ((Fintype.card {y : Bk p q // adj i y ∧ adj j y} : ℕ) : ZMod 2) * x j =
      ECat p q (fun c => if hc : c ∈ (Wo p q).erase h then x ⟨c, hc⟩ else 0) i := by
  set zt : Cell → ZMod 2 := fun c => if hc : c ∈ (Wo p q).erase h then x ⟨c, hc⟩ else 0
    with hzt
  have hc : ∀ j : ((Wo p q).erase h),
      ((Fintype.card {y : Bk p q // adj i y ∧ adj j y} : ℕ) : ZMod 2) =
        ∑ b ∈ Bk p q, if adj i b ∧ adj j b then 1 else 0 := by
    intro j
    rw [card_subtype_eq_filter (Bk p q) (fun y => adj i y ∧ adj j y), card_filter]
    push_cast; rfl
  simp_rw [hc, sum_mul]
  rw [sum_comm]
  unfold ECat
  rw [sum_filter]
  refine sum_congr rfl fun b hb => ?_
  have hbB := hb
  by_cases hib : adj (i : Cell) b
  · rw [if_pos hib]
    have h1 : ∑ j : ((Wo p q).erase h), (if adj (i : Cell) b ∧ adj (j : Cell) b then (1 : ZMod 2)
        else 0) * x j = ∑ c ∈ ((Wo p q).erase h).filter (fun c => adj c b), zt c := by
      rw [sum_filter, ← sum_coe_sort ((Wo p q).erase h)]
      refine sum_congr rfl fun j _ => ?_
      simp only [hib, true_and, hzt, j.2, dite_true]
      split_ifs <;> simp
    rw [h1, filter_erase, sum_erase _ (by simp [hzt]), sum_Wo_adj hbB]
  · rw [if_neg hib]
    exact sum_eq_zero fun j _ => by simp [hib]

theorem KT_iff_ECT {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : Cell} (hh : h ∈ Wo p q) :
    (∀ z : Cell → ZMod 2, z h = 0 → (∀ u ∈ (Wo p q).erase h, ECat p q z u = 0) →
      ∀ u ∈ Wo p q, z u = 0) ↔ ECT p q := by
  have hcell : ∀ c : Cell, c ∈ Wo p q → c = (2 * ((c.1 - 1) / 2) + 1, 2 * ((c.2 - 1) / 2) + 1) := by
    intro c hc; rw [mem_Wo] at hc; ext <;> simp only <;> omega
  have hhW := hh
  rw [mem_Wo] at hhW
  constructor
  · intro hKT y hy a b ha0 ha1 hb0 hb1
    set c₀ := y ((h.1 - 1) / 2) ((h.2 - 1) / 2)
    set z : Cell → ZMod 2 := fun c => y ((c.1 - 1) / 2) ((c.2 - 1) / 2) + c₀ with hzdef
    have hzval : ∀ a b : ℤ, z (2 * a + 1, 2 * b + 1) = y a b + c₀ := by
      intro a b
      simp only [hzdef]
      rw [show (2 * a + 1 - 1) / 2 = a by omega, show (2 * b + 1 - 1) / 2 = b by omega]
    have hy' := ECond_add_const hy c₀
    have hEC : ∀ u ∈ Wo p q, ECat p q z u = 0 := by
      intro u hu
      have hu' := hu; rw [mem_Wo] at hu'
      rw [hcell u hu, ECat_eq z hp hq (by omega) (by omega) (by omega) (by omega)]
      simp only [hzval]
      exact hy' _ _ (by omega) (by omega) (by omega) (by omega)
    have hzh : z h = 0 := by
      simp only [hzdef]; exact z2_add_eq_zero.2 rfl
    have hall := hKT z hzh (fun u hu => hEC u (mem_of_mem_erase hu))
    have h1 := hall _ (show (2 * a + 1, 2 * b + 1) ∈ Wo p q by rw [mem_Wo]; simp only; omega)
    have h2 := hall _ (show (2 * 0 + 1, 2 * 0 + 1) ∈ Wo p q by rw [mem_Wo]; simp only; omega)
    rw [hzval] at h1 h2
    rw [z2_add_eq_zero.1 h1, z2_add_eq_zero.1 h2]
  · intro hECT z hzh hz u hu
    have hzhEC : ECat p q z h = 0 := by
      have := ECat_handshake (p := p) (q := q) z
      rw [← add_sum_erase _ _ hh, sum_eq_zero hz, add_zero] at this
      exact this
    have hEC : ∀ u ∈ Wo p q, ECat p q z u = 0 := fun u hu => by
      by_cases huh : u = h
      · rw [huh]; exact hzhEC
      · exact hz u (mem_erase.2 ⟨huh, hu⟩)
    set y : ℤ → ℤ → ZMod 2 := fun a b => z (2 * a + 1, 2 * b + 1) with hydef
    have hy : ECond p q y := by
      intro a b ha0 ha1 hb0 hb1
      have := hEC (2 * a + 1, 2 * b + 1) (by rw [mem_Wo]; simp only; omega)
      rw [ECat_eq z hp hq ha0 ha1 hb0 hb1] at this
      exact this
    have hu' := hu; rw [mem_Wo] at hu'
    have h1 := hECT y hy ((u.1 - 1) / 2) ((u.2 - 1) / 2) (by omega) (by omega) (by omega)
      (by omega)
    have h2 := hECT y hy ((h.1 - 1) / 2) ((h.2 - 1) / 2) (by omega) (by omega) (by omega)
      (by omega)
    simp only [hydef] at h1 h2
    rw [← hcell u hu] at h1
    rw [← hcell h hh, hzh] at h2
    rw [h1, ← h2]

/-- **Lemma 2(b) + Kirchhoff mod 2.** The rooted primal permanent is odd exactly when every
even cut of `P_p □ P_q` is constant. -/
theorem Qsum_odd_iff_ECT {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : Cell} (hh : h ∈ Wo p q) :
    (Qsum adj ((Wo p q).erase h) (Bk p q) : ZMod 2) ≠ 0 ↔ ECT p q := by
  rw [← KT_iff_ECT hp hq hh, Qsum]
  push_cast
  rw [perm_sum_ne_zero_iff_row (fun u v : ((Wo p q).erase h) =>
    ((Fintype.card {y : Bk p q // adj u y ∧ adj v y} : ℕ) : ZMod 2))]
  constructor
  · intro hker z hzh hz u hu
    have hx := hker (fun j => z j) (fun i => by
      rw [Qsum_row, ECat_congr (z' := z) (fun c hc => ?_)]
      · exact hz i i.2
      · by_cases hch : c = h
        · subst hch
          simp only [mem_erase, ne_eq, not_true_eq_false, false_and, dite_false]
          exact hzh.symm
        · simp [mem_erase, hch, hc])
    by_cases huh : u = h
    · rw [huh]; exact hzh
    · exact congrFun hx ⟨u, mem_erase.2 ⟨huh, hu⟩⟩
  · intro hKT x hx
    set zt : Cell → ZMod 2 := fun c => if hc : c ∈ (Wo p q).erase h then x ⟨c, hc⟩ else 0
      with hzt
    have h0 := hKT zt (by simp [hzt]) (fun u hu => by
      have := hx ⟨u, hu⟩
      rw [Qsum_row] at this
      exact this)
    funext j
    have := h0 j (mem_of_mem_erase j.2)
    rw [hzt] at this
    dsimp only at this
    rw [dif_pos j.2] at this
    exact this

/-! ## Theorem B -/

theorem card_board {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) : ((board m n).card : ℤ) = m * n := by
  rw [board, card_product, Int.card_Icc, Int.card_Icc]
  push_cast
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  ring

theorem pmR_zero_of_even_area {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : (m * n) % 2 = 0)
    {h : Cell} (hh : h ∈ board m n) : pmR ((board m n).erase h) adj = 0 := by
  by_contra hne
  have hev := pmR_even _ adj adj_irrefl hne
  rw [card_erase_of_mem hh] at hev
  have hc := card_board (by omega : 0 ≤ m) (by omega : 0 ≤ n)
  obtain ⟨k, hk⟩ := hev
  have hpos : 1 ≤ (board m n).card := card_pos.2 ⟨h, hh⟩
  have h1 : ((board m n).card : ℤ) = 2 * k + 1 := by omega
  rw [hc] at h1
  generalize m * n = N at h1 hmn
  omega

theorem pmR_black_hole {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : Cell} (hh : h ∈ Bk p q) :
    pmR ((board (2 * p - 1) (2 * q - 1)).erase h) adj = 0 := by
  rw [pmR_board_eq_cnt]
  apply cnt_eq_zero_of_card_ne
  have hhB := hh
  rw [mem_Bk] at hhB
  have hW : ((board (2 * p - 1) (2 * q - 1)).erase h).filter (fun x => white x = true) =
      Wo p q ∪ We p q := by
    ext x
    simp only [mem_filter, mem_erase, mem_union, mem_We, mem_Wo, mem_board, white,
      decide_eq_true_eq, ne_eq, Prod.ext_iff]
    constructor <;> intro hx <;> omega
  have hB : ((board (2 * p - 1) (2 * q - 1)).erase h).filter (fun x => white x = false) =
      (Bk p q).erase h := by
    ext x
    simp only [mem_filter, mem_erase, mem_Bk, mem_board, white, decide_eq_false_iff_not, ne_eq,
      Prod.ext_iff]
    constructor <;> intro hx <;> omega
  have hdisj : Disjoint (Wo p q) (We p q) := by
    rw [disjoint_left]; intro x h1 h2; rw [mem_Wo] at h1; rw [mem_We] at h2; omega
  rw [hW, hB, card_union_of_disjoint hdisj, card_erase_of_mem hh]
  have := card_identity hp hq
  have : 1 ≤ (Bk p q).card := card_pos.2 ⟨h, hh⟩
  omega

theorem thmB_int {p q i j : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hi : 1 ≤ i) (hi' : i ≤ p - 1)
    (hj : 1 ≤ j) (hj' : j ≤ q - 1) :
    pmR ((board (2 * p - 1) (2 * q - 1)).erase (2 * i, 2 * j)) adj % 4 = 2 ↔
      p % 2 = 0 ∧ q % 2 = 0 ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ Int.gcd (p / 2) (q / 2) = 1 := by
  have hh : ((2 * i, 2 * j) : Cell) ∈ We p q := by rw [mem_We]; simp only; omega
  rw [thmA hp hq hh]
  simp only [show (2 * i) / 2 = i by omega, show (2 * j) / 2 = j by omega]
  have key : pmR ((board (p - 1) (q - 1)).erase (i, j)) adj % 2 = 1 ↔
      p % 2 = 0 ∧ q % 2 = 0 ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ Int.gcd (p / 2) (q / 2) = 1 := by
    by_cases hpq : p % 2 = 0 ∧ q % 2 = 0
    · obtain ⟨hp2, hq2⟩ := hpq
      have hp' : 1 ≤ p / 2 := by omega
      have hq' : 1 ≤ q / 2 := by omega
      have hbd : board (p - 1) (q - 1) = board (2 * (p / 2) - 1) (2 * (q / 2) - 1) := by
        congr 1 <;> omega
      rw [hbd]
      rcases (by omega : (i % 2 = 1 ∧ j % 2 = 1) ∨ (i % 2 = 0 ∧ j % 2 = 0) ∨ ((i + j) % 2 = 1))
        with ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩ | hij
      · have hW : ((i, j) : Cell) ∈ Wo (p / 2) (q / 2) := by rw [mem_Wo]; simp only; omega
        rw [← ECT_iff (by omega : (0 : ℤ) < p / 2) (by omega : (0 : ℤ) < q / 2),
          ← Qsum_odd_iff_ECT hp' hq' hW, ← pmR_odd_hole_zmod hp' hq' hW, ← Nat.odd_iff,
          odd_iff_cast_ne_zero]
        simp [hp2, hq2, hi2, hj2]
      · have hWe : ((i, j) : Cell) ∈ We (p / 2) (q / 2) := by rw [mem_We]; simp only; omega
        have := thmA (by omega : 2 ≤ p / 2) (by omega : 2 ≤ q / 2) hWe
        constructor
        · intro h1; omega
        · rintro ⟨-, -, h3, -⟩; omega
      · have hB : ((i, j) : Cell) ∈ Bk (p / 2) (q / 2) := by rw [mem_Bk]; simp only; omega
        rw [pmR_black_hole hp' hq' hB]
        constructor
        · intro h1; norm_num at h1
        · rintro ⟨-, -, h3, h4, -⟩; omega
    · have hz : pmR ((board (p - 1) (q - 1)).erase (i, j)) adj = 0 := by
        apply pmR_zero_of_even_area (by omega) (by omega)
        · rcases (by omega : p % 2 = 1 ∨ q % 2 = 1) with h1 | h1
          · have : (p - 1) % 2 = 0 := by omega
            rw [Int.mul_emod, this, zero_mul, Int.zero_emod]
          · have : (q - 1) % 2 = 0 := by omega
            rw [Int.mul_emod, this, mul_zero, Int.zero_emod]
        · rw [mem_board]; simp only; omega
      rw [hz]
      constructor
      · intro h1; norm_num at h1
      · rintro ⟨h1, h2, -⟩; exact absurd ⟨h1, h2⟩ hpq
  constructor
  · intro h; apply key.1; omega
  · intro h; have := key.2 h; omega

/-- `a(r, c; h)`: the number of domino tilings of the `r × c` board (rows `1..r`, columns
`1..c`) with the single cell `h` removed, i.e. the number of perfect matchings of the grid graph
on the remaining cells, each recorded by its partner map. -/
noncomputable def tilingCount (r c : ℕ) (h : ℤ × ℤ) : ℕ := pmR ((board r c).erase h) adj

theorem gcd_cond (a b : ℕ) (ha : (2 * a + 1) % 4 = 3) (hb : (2 * b + 1) % 4 = 3) :
    Int.gcd (((a : ℤ) + 1) / 2) (((b : ℤ) + 1) / 2) = 1 ↔
      Nat.gcd (2 * a + 1 + 1) (2 * b + 1 + 1) = 4 := by
  have e1 : ((a : ℤ) + 1) / 2 = (((a + 1) / 2 : ℕ) : ℤ) := by omega
  have e2 : ((b : ℤ) + 1) / 2 = (((b + 1) / 2 : ℕ) : ℤ) := by omega
  have f1 : 2 * a + 1 + 1 = 4 * ((a + 1) / 2) := by omega
  have f2 : 2 * b + 1 + 1 = 4 * ((b + 1) / 2) := by omega
  rw [e1, e2, Int.gcd_natCast_natCast, f1, f2, Nat.gcd_mul_left]
  omega

/-- **Theorem A** (user form): for an odd board and an even white hole `(2i, 2j)`,
`a(r, c; (2i, 2j)) ≡ 2 · a((r-1)/2, (c-1)/2; (i, j)) (mod 4)`. -/
theorem theorem_A (r c i j : ℕ) (hr : Odd r) (hc : Odd c) (hi : 1 ≤ i) (hir : 2 * i < r)
    (hj : 1 ≤ j) (hjc : 2 * j < c) :
    tilingCount r c (2 * (i : ℤ), 2 * (j : ℤ)) % 4 =
      2 * tilingCount ((r - 1) / 2) ((c - 1) / 2) (i, j) % 4 := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hc
  have hh : ((2 * (i : ℤ), 2 * (j : ℤ)) : Cell) ∈ We ((a : ℤ) + 1) ((b : ℤ) + 1) := by
    rw [mem_We]; simp only; omega
  have := thmA (by omega : (2 : ℤ) ≤ (a : ℤ) + 1) (by omega : (2 : ℤ) ≤ (b : ℤ) + 1) hh
  unfold tilingCount
  have e1 : (((2 * a + 1 : ℕ) : ℤ)) = 2 * ((a : ℤ) + 1) - 1 := by push_cast; ring
  have e2 : (((2 * b + 1 : ℕ) : ℤ)) = 2 * ((b : ℤ) + 1) - 1 := by push_cast; ring
  have e3 : ((((2 * a + 1 - 1) / 2 : ℕ)) : ℤ) = (a : ℤ) + 1 - 1 := by omega
  have e4 : ((((2 * b + 1 - 1) / 2 : ℕ)) : ℤ) = (b : ℤ) + 1 - 1 := by omega
  rw [e1, e2, e3, e4]
  simp only [show 2 * (i : ℤ) / 2 = i by omega, show 2 * (j : ℤ) / 2 = j by omega] at this
  exact this

/-- **Byun–Goddard Conjecture 2, with the exceptions identified.** For odd `r, c` and an even
white hole `h = (2i, 2j)`, `a(r, c; h) ≡ 2 (mod 4)` exactly when `r ≡ c ≡ 3 (mod 4)`, `i` and `j`
are odd, and `gcd(r + 1, c + 1) = 4`. -/
theorem byun_goddard_conjecture_2 (r c i j : ℕ) (hr : Odd r) (hc : Odd c) (hi : 1 ≤ i)
    (hir : 2 * i < r) (hj : 1 ≤ j) (hjc : 2 * j < c) :
    tilingCount r c (2 * (i : ℤ), 2 * (j : ℤ)) % 4 = 2 ↔
      r % 4 = 3 ∧ c % 4 = 3 ∧ Odd i ∧ Odd j ∧ Nat.gcd (r + 1) (c + 1) = 4 := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hc
  have h := thmB_int (p := (a : ℤ) + 1) (q := (b : ℤ) + 1) (i := i) (j := j) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 : (((2 * a + 1 : ℕ) : ℤ)) = 2 * ((a : ℤ) + 1) - 1 := by push_cast; ring
  have e2 : (((2 * b + 1 : ℕ) : ℤ)) = 2 * ((b : ℤ) + 1) - 1 := by push_cast; ring
  unfold tilingCount
  rw [e1, e2, h]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have ha : (2 * a + 1) % 4 = 3 := by omega
    have hb : (2 * b + 1) % 4 = 3 := by omega
    exact ⟨ha, hb, Nat.odd_iff.2 (by omega), Nat.odd_iff.2 (by omega), (gcd_cond a b ha hb).1 h5⟩
  · rintro ⟨ha, hb, hi2, hj2, hg⟩
    have hi2' := Nat.odd_iff.1 hi2
    have hj2' := Nat.odd_iff.1 hj2
    exact ⟨by omega, by omega, by omega, by omega, (gcd_cond a b ha hb).2 hg⟩

/-- In every case `a(r, c; h)` is `0` or `2` modulo `4`. -/
theorem tilingCount_mod_four (r c i j : ℕ) (hr : Odd r) (hc : Odd c) (hi : 1 ≤ i)
    (hir : 2 * i < r) (hj : 1 ≤ j) (hjc : 2 * j < c) :
    tilingCount r c (2 * (i : ℤ), 2 * (j : ℤ)) % 4 = 0 ∨
      tilingCount r c (2 * (i : ℤ), 2 * (j : ℤ)) % 4 = 2 := by
  rw [theorem_A r c i j hr hc hi hir hj hjc]
  omega

/-- Conjecture 2 as stated: unless `r ≡ c ≡ 3 (mod 4)`, `4 ∣ a(r, c; h)`. -/
theorem four_dvd_tilingCount (r c i j : ℕ) (hr : Odd r) (hc : Odd c) (hi : 1 ≤ i)
    (hir : 2 * i < r) (hj : 1 ≤ j) (hjc : 2 * j < c) (hrc : ¬ (r % 4 = 3 ∧ c % 4 = 3)) :
    4 ∣ tilingCount r c (2 * (i : ℤ), 2 * (j : ℤ)) := by
  have h1 := tilingCount_mod_four r c i j hr hc hi hir hj hjc
  have h2 := byun_goddard_conjecture_2 r c i j hr hc hi hir hj hjc
  have : ¬ tilingCount r c (2 * (i : ℤ), 2 * (j : ℤ)) % 4 = 2 := fun h =>
    hrc ⟨(h2.1 h).1, (h2.1 h).2.1⟩
  omega

/-! ## Theorem C: parity of the number of spanning trees of `P_p □ P_q` -/

section SpanningTrees

open SimpleGraph

/-- Number of spanning trees of a finite simple graph `G`: edge subsets `T ⊆ E(G)` such that
`(V, T)` is a tree. -/
noncomputable def spanningTreeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter
    (fun T : Finset (Sym2 V) => (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsTree)).card

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_filter_mem_sym2 (v₀ a b : V) (hab : a ≠ b) (z : V → ZMod 2) :
    ∑ x ∈ (univ.erase v₀).filter (fun x => x ∈ s(a, b)), z x =
      Function.update z v₀ 0 a + Function.update z v₀ 0 b := by
  have : (univ.erase v₀).filter (fun x => x ∈ s(a, b)) = ({a, b} : Finset V).erase v₀ := by
    ext x
    simp only [mem_filter, mem_erase, mem_univ, and_true, Sym2.mem_iff, mem_insert,
      mem_singleton]
  rw [this, sum_erase_update, sum_pair hab]

theorem connected_iff_kernel (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (T : Finset (Sym2 V))
    (hT : T ⊆ G.edgeFinset) :
    (fromEdgeSet (T : Set (Sym2 V))).Connected ↔ ∀ z : V → ZMod 2,
      (∀ d ∈ T, ∑ x ∈ (univ.erase v₀).filter (fun x => x ∈ d), z x = 0) →
        ∀ x ∈ univ.erase v₀, z x = 0 := by
  have hnd : ∀ a b : V, s(a, b) ∈ T → a ≠ b := by
    intro a b h hab
    subst hab
    have := mem_edgeFinset.1 (hT h)
    exact G.irrefl (G.mem_edgeSet.1 this)
  constructor
  · intro hconn z hz x hx
    set zt := Function.update z v₀ 0 with hzt
    have hedge : ∀ a b, (fromEdgeSet (T : Set (Sym2 V))).Adj a b → zt a = zt b := by
      intro a b hab
      rw [fromEdgeSet_adj] at hab
      have := hz _ hab.1
      rw [sum_filter_mem_sym2 v₀ a b hab.2] at this
      exact z2_add_eq_zero.1 this
    have hwalk : ∀ {u v : V} (w : (fromEdgeSet (T : Set (Sym2 V))).Walk u v), zt u = zt v := by
      intro u v w
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hedge _ _ h).trans ih
    obtain ⟨w⟩ := hconn.preconnected v₀ x
    have h1 := hwalk w
    have hxv : x ≠ v₀ := (mem_erase.1 hx).1
    rw [hzt, Function.update_self, Function.update_of_ne hxv] at h1
    exact h1.symm
  · intro hker
    rw [connected_iff_exists_forall_reachable]
    refine ⟨v₀, fun w => ?_⟩
    by_contra hw
    let z : V → ZMod 2 := fun x => if (fromEdgeSet (T : Set (Sym2 V))).Reachable v₀ x then 0 else 1
    have hz0 : z v₀ = 0 := by simp [z]
    have hz : ∀ d ∈ T, ∑ x ∈ (univ.erase v₀).filter (fun x => x ∈ d), z x = 0 := by
      intro d hd
      induction d using Sym2.ind with
      | h a b =>
        have hab := hnd a b hd
        rw [sum_filter_mem_sym2 v₀ a b hab]
        have hupd : Function.update z v₀ 0 = z := by
          funext x
          by_cases hx : x = v₀
          · subst hx; rw [Function.update_self, hz0]
          · rw [Function.update_of_ne hx]
        rw [hupd]
        have hadj : (fromEdgeSet (T : Set (Sym2 V))).Adj a b := by
          rw [fromEdgeSet_adj]; exact ⟨hd, hab⟩
        have hiff : (fromEdgeSet (T : Set (Sym2 V))).Reachable v₀ a ↔
            (fromEdgeSet (T : Set (Sym2 V))).Reachable v₀ b :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        simp only [z, hiff]
        exact z2_add_eq_zero.2 rfl
    have hwv : w ≠ v₀ := fun h => hw (h ▸ Reachable.refl _)
    have := hker z hz w (mem_erase.2 ⟨hwv, mem_univ _⟩)
    simp only [z, if_neg hw] at this
    exact one_ne_zero this

theorem tree_iff_cnt_odd (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (T : Finset (Sym2 V))
    (hT : T ⊆ G.edgeFinset) :
    (fromEdgeSet (T : Set (Sym2 V))).IsTree ↔
      Odd (cnt (univ.erase v₀) G.edgeFinset (fun v e => v ∈ e) T) := by
  have hE : Nat.card (fromEdgeSet (T : Set (Sym2 V))).edgeSet = T.card := by
    rw [edgeSet_fromEdgeSet]
    have : (T : Set (Sym2 V)) \ Sym2.diagSet = (T : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
      intro he
      exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hT he))
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hU : (univ.erase v₀).card + 1 = Fintype.card V := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    have := Fintype.card_pos_iff.2 ⟨v₀⟩
    omega
  rw [isTree_iff_connected_and_card, hE, Nat.card_eq_fintype_card]
  by_cases hc : (univ.erase v₀).card = T.card
  · rw [cnt_odd_iff_vertex _ _ _ _ hT hc, ← connected_iff_kernel G v₀ T hT]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  · rw [cnt_eq_zero_of_card_ne _ hc]
    simp only [Nat.not_odd_zero, iff_false, not_and]
    intro _ h
    omega

theorem spanningTreeCount_zmod (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (spanningTreeCount G : ZMod 2) =
      (Qsum (fun (v : V) (e : Sym2 V) => v ∈ e) (univ.erase v₀) G.edgeFinset : ZMod 2) := by
  classical
  rw [← sum_cnt_zmod_eq_Qsum, spanningTreeCount, card_filter]
  push_cast
  refine sum_congr rfl fun T hT => ?_
  have hTE := mem_powerset.1 hT
  by_cases hodd : Odd (cnt (univ.erase v₀) G.edgeFinset (fun v e => v ∈ e) T)
  · rw [if_pos ((tree_iff_cnt_odd G v₀ T hTE).2 hodd), (ZMod.natCast_eq_one_iff_odd).2 hodd]
  · rw [if_neg (fun h => hodd ((tree_iff_cnt_odd G v₀ T hTE).1 h)),
      (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 hodd)]

end SpanningTrees

omit [DecidableEq β] in
theorem Qsum_congr {α' β' : Type*} [DecidableEq α'] [DecidableEq β'] (R : α → β → Prop)
    (R' : α' → β' → Prop) [∀ a b, Decidable (R a b)] [∀ a b, Decidable (R' a b)]
    (U : Finset α) (Y : Finset β) (U' : Finset α') (Y' : Finset β') (φ : U ≃ U')
    (hc : ∀ u v : U, Fintype.card {y : Y // R u y ∧ R v y} =
      Fintype.card {y : Y' // R' (φ u) y ∧ R' (φ v) y}) :
    Qsum R U Y = Qsum R' U' Y' := by
  unfold Qsum
  refine Fintype.sum_equiv (Equiv.permCongr φ) _ _ fun σ => ?_
  refine Fintype.prod_equiv φ _ _ fun u => ?_
  rw [hc]
  simp [Equiv.permCongr_apply]

section GridModel

open SimpleGraph

variable {p q : ℕ}

/-- The vertex `(a, b)` of `P_p □ P_q` sits at the odd-odd cell `(2a+1, 2b+1)`. -/
def gcell (v : Fin p × Fin q) : Cell := (2 * ((v.1 : ℕ) : ℤ) + 1, 2 * ((v.2 : ℕ) : ℤ) + 1)

/-- Midpoint cell of an edge of `P_p □ P_q`. -/
def gmid : Sym2 (Fin p × Fin q) → Cell :=
  Sym2.lift ⟨fun u v => (((u.1 : ℕ) : ℤ) + ((v.1 : ℕ) : ℤ) + 1, ((u.2 : ℕ) : ℤ) + ((v.2 : ℕ) : ℤ) + 1),
    fun u v => by ext <;> simp only <;> ring⟩

theorem grid_adj (u v : Fin p × Fin q) :
    (pathGraph p □ pathGraph q).Adj u v ↔
      ((u.2 : ℕ) = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) ∨
      ((u.1 : ℕ) = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) := by
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj, Fin.ext_iff, Fin.ext_iff]
  tauto

theorem gcell_mem (v : Fin p × Fin q) : gcell v ∈ Wo (p : ℤ) (q : ℤ) := by
  rw [mem_Wo]; simp only [gcell]
  have h1 := v.1.isLt; have h2 := v.2.isLt
  omega

theorem gcell_inj {u v : Fin p × Fin q} (h : gcell u = gcell v) : u = v := by
  simp only [gcell, Prod.mk.injEq] at h
  ext <;> omega

theorem gcell_surj {c : Cell} (hc : c ∈ Wo (p : ℤ) (q : ℤ)) : ∃ v : Fin p × Fin q, gcell v = c := by
  rw [mem_Wo] at hc
  refine ⟨(⟨((c.1 - 1) / 2).toNat, by omega⟩, ⟨((c.2 - 1) / 2).toNat, by omega⟩), ?_⟩
  simp only [gcell]
  ext <;> simp only <;> omega

theorem gmid_ends {u v : Fin p × Fin q} (h : (pathGraph p □ pathGraph q).Adj u v) :
    gmid s(u, v) ∈ Bk (p : ℤ) (q : ℤ) ∧
      ((gcell u = e1 (gmid s(u, v)) ∧ gcell v = e2 (gmid s(u, v))) ∨
        (gcell u = e2 (gmid s(u, v)) ∧ gcell v = e1 (gmid s(u, v)))) := by
  rw [grid_adj] at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := u
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := v
  simp only at h
  have hm : gmid s(((⟨a, ha⟩ : Fin p), (⟨b, hb⟩ : Fin q)), ((⟨c, hc⟩ : Fin p), (⟨d, hd⟩ : Fin q))) =
      ((a : ℤ) + c + 1, (b : ℤ) + d + 1) := rfl
  have hu : gcell ((⟨a, ha⟩ : Fin p), (⟨b, hb⟩ : Fin q)) = (2 * (a : ℤ) + 1, 2 * (b : ℤ) + 1) := rfl
  have hv : gcell ((⟨c, hc⟩ : Fin p), (⟨d, hd⟩ : Fin q)) = (2 * (c : ℤ) + 1, 2 * (d : ℤ) + 1) := rfl
  rw [hm, hu, hv]
  have hB : ((a : ℤ) + c + 1, (b : ℤ) + d + 1) ∈ Bk (p : ℤ) (q : ℤ) := by
    rw [mem_Bk]; simp only; omega
  refine ⟨hB, ?_⟩
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hpar : ¬ ((a : ℤ) + c + 1) % 2 = 1 := by omega
    left
    simp only [e1, e2, hpar, if_false, Prod.mk.injEq]
    omega
  · have hpar : ¬ ((a : ℤ) + c + 1) % 2 = 1 := by omega
    right
    simp only [e1, e2, hpar, if_false, Prod.mk.injEq]
    omega
  · have hpar : ((a : ℤ) + c + 1) % 2 = 1 := by omega
    left
    simp only [e1, e2, hpar, if_true, Prod.mk.injEq]
    omega
  · have hpar : ((a : ℤ) + c + 1) % 2 = 1 := by omega
    right
    simp only [e1, e2, hpar, if_true, Prod.mk.injEq]
    omega

theorem card_common_edge [DecidableRel (pathGraph p □ pathGraph q).Adj] (u v : Fin p × Fin q) :
    Fintype.card {e : (pathGraph p □ pathGraph q).edgeFinset // u ∈ (e : Sym2 _) ∧ v ∈ (e : Sym2 _)} =
      Fintype.card {b : Bk (p : ℤ) (q : ℤ) // adj (gcell u) b ∧ adj (gcell v) b} := by
  rw [card_subtype_eq_filter _ (fun e : Sym2 (Fin p × Fin q) => u ∈ e ∧ v ∈ e),
    card_subtype_eq_filter _ (fun b : Cell => adj (gcell u) b ∧ adj (gcell v) b)]
  apply card_nbij gmid
  · intro e he
    rw [Finset.mem_coe, mem_filter] at he
    obtain ⟨heE, hu, hv⟩ := he
    rw [Finset.mem_coe, mem_filter]
    induction e using Sym2.ind with
    | h a b =>
      have hab : (pathGraph p □ pathGraph q).Adj a b := by simpa using heE
      obtain ⟨hmB, hends⟩ := gmid_ends hab
      have key : ∀ w, w ∈ s(a, b) → adj (gcell w) (gmid s(a, b)) := by
        intro w hw
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]; exact adj_e1 _
        · rw [h1]; exact adj_e2 _
        · rw [h2]; exact adj_e2 _
        · rw [h2]; exact adj_e1 _
      exact ⟨hmB, key u hu, key v hv⟩
  · intro e he e' he' hee'
    rw [Finset.mem_coe, mem_filter] at he he'
    induction e using Sym2.ind with
    | h a b =>
    induction e' using Sym2.ind with
    | h a' b' =>
      have hab : (pathGraph p □ pathGraph q).Adj a b := by simpa using he.1
      have hab' : (pathGraph p □ pathGraph q).Adj a' b' := by simpa using he'.1
      obtain ⟨-, h1⟩ := gmid_ends hab
      obtain ⟨-, h2⟩ := gmid_ends hab'
      rw [hee'] at h1
      rw [Sym2.eq_iff]
      rcases h1 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases h2 with ⟨y1, y2⟩ | ⟨y1, y2⟩
      · exact Or.inl ⟨gcell_inj (x1.trans y1.symm), gcell_inj (x2.trans y2.symm)⟩
      · exact Or.inr ⟨gcell_inj (x1.trans y2.symm), gcell_inj (x2.trans y1.symm)⟩
      · exact Or.inr ⟨gcell_inj (x1.trans y2.symm), gcell_inj (x2.trans y1.symm)⟩
      · exact Or.inl ⟨gcell_inj (x1.trans y1.symm), gcell_inj (x2.trans y2.symm)⟩
  · intro b hb
    rw [Finset.mem_coe, mem_filter] at hb
    obtain ⟨hbB, hu, hv⟩ := hb
    obtain ⟨a', ha'⟩ := gcell_surj (e1_mem hbB)
    obtain ⟨b', hb'⟩ := gcell_surj (e2_mem hbB)
    have hmem : ∀ w, adj (gcell w) b → w ∈ s(a', b') := by
      intro w hw
      rw [Sym2.mem_iff]
      rcases (Wo_adj_iff hbB (gcell_mem w)).1 hw with h | h
      · exact Or.inl (gcell_inj (h.trans ha'.symm))
      · exact Or.inr (gcell_inj (h.trans hb'.symm))
    obtain ⟨b1, b2⟩ := b
    have hbB' := hbB
    rw [mem_Bk] at hbB'
    simp only at hbB'
    have hga : gcell a' = (2 * ((a'.1 : ℕ) : ℤ) + 1, 2 * ((a'.2 : ℕ) : ℤ) + 1) := rfl
    have hgb : gcell b' = (2 * ((b'.1 : ℕ) : ℤ) + 1, 2 * ((b'.2 : ℕ) : ℤ) + 1) := rfl
    have hmd : gmid s(a', b') = (((a'.1 : ℕ) : ℤ) + ((b'.1 : ℕ) : ℤ) + 1,
        ((a'.2 : ℕ) : ℤ) + ((b'.2 : ℕ) : ℤ) + 1) := rfl
    rw [hga] at ha'
    rw [hgb] at hb'
    have hadj : (pathGraph p □ pathGraph q).Adj a' b' := by
      rw [grid_adj]
      by_cases hpar : b1 % 2 = 1
      · simp only [e1, e2, hpar, if_true, Prod.mk.injEq] at ha' hb'
        omega
      · simp only [e1, e2, hpar, if_false, Prod.mk.injEq] at ha' hb'
        omega
    have hmid : gmid s(a', b') = (b1, b2) := by
      rw [hmd]
      by_cases hpar : b1 % 2 = 1
      · simp only [e1, e2, hpar, if_true, Prod.mk.injEq] at ha' hb' ⊢
        omega
      · simp only [e1, e2, hpar, if_false, Prod.mk.injEq] at ha' hb' ⊢
        omega
    refine ⟨s(a', b'), ?_, hmid⟩
    rw [Finset.mem_coe, mem_filter]
    exact ⟨by simpa using hadj, hmem u hu, hmem v hv⟩

theorem gcell_ne_corner (hp : 0 < p) (hq : 0 < q) (v : Fin p × Fin q)
    (hv : v ≠ (⟨0, hp⟩, ⟨0, hq⟩)) : gcell v ≠ (1, 1) := by
  intro h
  apply hv
  apply gcell_inj
  rw [h]
  rfl

theorem gcell_mem_erase (hp : 0 < p) (hq : 0 < q)
    (v : (univ.erase ((⟨0, hp⟩, ⟨0, hq⟩) : Fin p × Fin q))) :
    gcell (v : Fin p × Fin q) ∈ (Wo (p : ℤ) (q : ℤ)).erase (1, 1) :=
  mem_erase.2 ⟨gcell_ne_corner hp hq _ (mem_erase.1 v.2).1, gcell_mem _⟩

/-- The corner-deleted vertex set of `P_p □ P_q` as odd-odd cells other than `(1, 1)`. -/
def gphi (hp : 0 < p) (hq : 0 < q) :
    (univ.erase ((⟨0, hp⟩, ⟨0, hq⟩) : Fin p × Fin q)) ≃ ((Wo (p : ℤ) (q : ℤ)).erase (1, 1)) :=
  Equiv.ofBijective (fun v => ⟨gcell (v : Fin p × Fin q), gcell_mem_erase hp hq v⟩)
    ⟨fun v w h => Subtype.ext (gcell_inj (Subtype.mk.inj h)), fun c => by
      obtain ⟨v, hv⟩ := gcell_surj (mem_of_mem_erase c.2)
      have hv0 : v ≠ (⟨0, hp⟩, ⟨0, hq⟩) := by
        intro h
        apply (mem_erase.1 c.2).1
        rw [← hv, h]
        rfl
      exact ⟨⟨v, mem_erase.2 ⟨hv0, mem_univ _⟩⟩, Subtype.ext hv⟩⟩

theorem gphi_apply (hp : 0 < p) (hq : 0 < q)
    (v : (univ.erase ((⟨0, hp⟩, ⟨0, hq⟩) : Fin p × Fin q))) :
    ((gphi hp hq v : ((Wo (p : ℤ) (q : ℤ)).erase (1, 1))) : Cell) = gcell (v : Fin p × Fin q) := rfl

/-- `P_p □ P_q` with its corner removed matches the odd-odd cells of the `(2p-1) × (2q-1)` board
with `(1, 1)` removed, incidence for incidence. -/
theorem Qsum_grid [DecidableRel (pathGraph p □ pathGraph q).Adj] (hp : 0 < p) (hq : 0 < q) :
    Qsum (fun (v : Fin p × Fin q) (e : Sym2 (Fin p × Fin q)) => v ∈ e)
        (univ.erase (⟨0, hp⟩, ⟨0, hq⟩)) (pathGraph p □ pathGraph q).edgeFinset =
      Qsum adj ((Wo (p : ℤ) (q : ℤ)).erase (1, 1)) (Bk (p : ℤ) (q : ℤ)) := by
  refine Qsum_congr (fun (v : Fin p × Fin q) (e : Sym2 (Fin p × Fin q)) => v ∈ e) adj
    (univ.erase (⟨0, hp⟩, ⟨0, hq⟩)) (pathGraph p □ pathGraph q).edgeFinset
    ((Wo (p : ℤ) (q : ℤ)).erase (1, 1)) (Bk (p : ℤ) (q : ℤ)) (gphi hp hq) fun u v => ?_
  rw [gphi_apply, gphi_apply]
  exact card_common_edge (u : Fin p × Fin q) (v : Fin p × Fin q)

/-- **Theorem C.** The number of spanning trees of the grid `P_p □ P_q` is odd iff
`gcd(p, q) = 1`. -/
theorem spanningTreeCount_grid_odd_iff (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    [DecidableRel (pathGraph p □ pathGraph q).Adj] :
    Odd (spanningTreeCount (pathGraph p □ pathGraph q)) ↔ Nat.gcd p q = 1 := by
  have h11 : ((1 : ℤ), (1 : ℤ)) ∈ Wo (p : ℤ) (q : ℤ) := by rw [mem_Wo]; simp only; omega
  rw [odd_iff_cast_ne_zero, spanningTreeCount_zmod _ (⟨0, hp⟩, ⟨0, hq⟩), Qsum_grid hp hq,
    Qsum_odd_iff_ECT (by omega) (by omega) h11, ECT_iff (by omega) (by omega),
    Int.gcd_natCast_natCast]

end GridModel

end ByunGoddard
