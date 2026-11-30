import Mathlib

/-!
# Tukey morphisms from a finite relation to its dual

R. Barton, S. Coskey, P. Ellis, *Tukey morphisms between finite relations*,
Art Discrete Appl. Math. 9 (2026) #P3.08 (arXiv:2302.02772).

Definitions (§1):
* A binary relation is `A = (A⁻, A⁺, A)` with `A ⊆ A⁻ × A⁺` (`FinRel`, finite sides).
* A morphism `A → B` is a pair `φ⁻ : B⁻ → A⁻`, `φ⁺ : A⁺ → B⁺` with
  `φ⁻(b) A a → b B φ⁺(a)` (`TukeyMorphism`, `HasTukeyMorphism`).
* `A⊥ = (A⁺, A⁻, ¬Ǎ)`, where `c A⊥ r` iff not `r A c` (`dual`).
* `Y ⊆ A⁺` is dominating if every `x ∈ A⁻` has `y ∈ Y` with `x A y` (`IsDominating`);
  `δ(A)` is the least size of a dominating set (`domNum`, an `sInf` over `ℕ`; every relation
  evaluated below is shown to have a dominating set).

**Question 5.1.** If `δ(A) ≥ δ(A⊥)`, is it necessarily the case that `A → A⊥`?

Results:
* `no_morphism_to_dual_of_row_majority`: if every row of `A` is related to more than half of
  `A⁺`, there is no morphism `A → A⊥`.
* `coFano_domNum`, `coFano_dual_domNum`, `coFano_no_morphism_to_dual`,
  `barton_coskey_ellis_question_5_1_false`: the co-Fano relation (lines versus points of
  `PG(2,2)`, related iff the point is off the line) has `δ = δ⊥ = 3` and no morphism to its dual.
* `familyA_domNum`, `familyA_dual_domNum`, `familyA_no_morphism_to_dual`: for every `k ≥ 3`,
  the relation between `(k-1)`-subsets `Z` of `[(k-1)² + 1]` and points `c`, with `Z A c` iff
  `c ∉ Z`, has `δ = δ⊥ = k` and no morphism to its dual.
* `morphism_to_dual_of_dual_domNum_le_two`: if `δ(A⊥) ≤ 2` then `A → A⊥`.
-/

namespace BartonCoskeyTukeyDual

/-- A finite binary relation `(A⁻, A⁺, A)`. -/
structure FinRel where
  Aminus : Type
  Aplus : Type
  [finMinus : Fintype Aminus]
  [finPlus : Fintype Aplus]
  R : Aminus → Aplus → Prop

attribute [instance] FinRel.finMinus FinRel.finPlus

/-- A morphism `A → B`: `φm : B⁻ → A⁻` and `φp : A⁺ → B⁺` with `φm b A a → b B φp a`. -/
structure TukeyMorphism (A B : FinRel) where
  φm : B.Aminus → A.Aminus
  φp : A.Aplus → B.Aplus
  map_rel : ∀ b a, A.R (φm b) a → B.R b (φp a)

/-- There is a morphism `A → B`. -/
def HasTukeyMorphism (A B : FinRel) : Prop := Nonempty (TukeyMorphism A B)

/-- The dual `A⊥ = (A⁺, A⁻, ¬Ǎ)`. -/
abbrev dual (A : FinRel) : FinRel where
  Aminus := A.Aplus
  Aplus := A.Aminus
  R c r := ¬ A.R r c

/-- `Y ⊆ A⁺` dominates `A⁻`. -/
def IsDominating (A : FinRel) (Y : Finset A.Aplus) : Prop :=
  ∀ x : A.Aminus, ∃ y ∈ Y, A.R x y

/-- The dominating number `δ(A)`. -/
noncomputable def domNum (A : FinRel) : ℕ :=
  sInf {k : ℕ | ∃ Y : Finset A.Aplus, IsDominating A Y ∧ Y.card = k}

/-! ## Basic facts -/

theorem domNum_spec {A : FinRel} (hY : ∃ Y, IsDominating A Y) :
    ∃ Y, IsDominating A Y ∧ Y.card = domNum A := by
  obtain ⟨Y, hY⟩ := hY
  exact Nat.sInf_mem (s := {k : ℕ | ∃ Y : Finset A.Aplus, IsDominating A Y ∧ Y.card = k})
    ⟨Y.card, Y, hY, rfl⟩

theorem domNum_eq_of {A : FinRel} {n : ℕ} (h1 : ∃ Y, IsDominating A Y ∧ Y.card ≤ n)
    (h2 : ∀ Y, IsDominating A Y → n ≤ Y.card) : domNum A = n := by
  obtain ⟨Y, hY, hYn⟩ := h1
  obtain ⟨Z, hZ, hZc⟩ := domNum_spec (A := A) ⟨Y, hY⟩
  have hle : domNum A ≤ Y.card := Nat.sInf_le ⟨Y, hY, rfl⟩
  have := h2 Z hZ
  omega

/-- A morphism `A → A⊥` is a pair `f, g : A⁺ → A⁻` with `f b A a → ¬ g a A b`. -/
theorem hasTukeyMorphism_dual_iff (A : FinRel) :
    HasTukeyMorphism A (dual A) ↔
      ∃ f g : A.Aplus → A.Aminus, ∀ a b, A.R (f b) a → ¬ A.R (g a) b :=
  ⟨fun ⟨⟨f, g, h⟩⟩ => ⟨f, g, fun a b hab => h b a hab⟩,
    fun ⟨f, g, h⟩ => ⟨⟨f, g, fun b a hab => h a b hab⟩⟩⟩

/-- A set of size at most two lies in some pair. -/
theorem exists_subset_pair {α : Type} [DecidableEq α] [Inhabited α] (Y : Finset α)
    (h : Y.card ≤ 2) : ∃ p q : α, Y ⊆ {p, q} := by
  obtain h0 | h1 | h2 : Y.card = 0 ∨ Y.card = 1 ∨ Y.card = 2 := by omega
  · rw [Finset.card_eq_zero] at h0
    exact ⟨default, default, by simp [h0]⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
    exact ⟨a, b, le_refl _⟩

/-! ## The counting obstruction -/

/-- If every `r ∈ A⁻` is related to more than half of `A⁺`, there is no morphism `A → A⊥`.
The pairs `(a, b)` with `f b A a` and those with `g a A b` are disjoint, yet each family has
more than `|A⁺|² / 2` members. -/
theorem no_morphism_to_dual_of_row_majority (A : FinRel) [Nonempty A.Aminus]
    [DecidableRel A.R]
    (h : ∀ r : A.Aminus, Fintype.card A.Aplus < 2 * (Finset.univ.filter (A.R r)).card) :
    ¬ HasTukeyMorphism A (dual A) := by
  rw [hasTukeyMorphism_dual_iff]
  rintro ⟨f, g, hfg⟩
  have hm : 0 < Fintype.card A.Aplus := by
    obtain ⟨r⟩ := ‹Nonempty A.Aminus›
    have h1 := h r
    have h2 : (Finset.univ.filter (A.R r)).card ≤ Fintype.card A.Aplus :=
      Finset.card_le_univ _
    omega
  have : Nonempty A.Aplus := Fintype.card_pos_iff.mp hm
  have key : ∀ a b : A.Aplus,
      ((if A.R (f b) a then 1 else 0) + (if A.R (g a) b then 1 else 0) : ℕ) ≤ 1 := by
    intro a b
    by_cases h1 : A.R (f b) a
    · have h2 := hfg a b h1
      simp [h1, h2]
    · by_cases h2 : A.R (g a) b <;> simp [h1, h2]
  have e1 : ∑ b, (Finset.univ.filter (A.R (f b))).card =
      ∑ a, ∑ b, (if A.R (f b) a then 1 else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.card_filter]
  have e2 : ∑ a, (Finset.univ.filter (A.R (g a))).card =
      ∑ a, ∑ b, (if A.R (g a) b then 1 else 0) := by
    simp only [Finset.card_filter]
  have hsum : ∑ b, (Finset.univ.filter (A.R (f b))).card +
      ∑ a, (Finset.univ.filter (A.R (g a))).card ≤
        Fintype.card A.Aplus * Fintype.card A.Aplus := by
    rw [e1, e2, ← Finset.sum_add_distrib]
    calc ∑ a, ((∑ b, if A.R (f b) a then 1 else 0) + ∑ b, if A.R (g a) b then 1 else 0)
        = ∑ a, ∑ b, ((if A.R (f b) a then 1 else 0) + if A.R (g a) b then 1 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _a : A.Aplus, ∑ _b : A.Aplus, 1 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
      _ = Fintype.card A.Aplus * Fintype.card A.Aplus := by simp
  have hf : Fintype.card A.Aplus * Fintype.card A.Aplus <
      2 * ∑ b, (Finset.univ.filter (A.R (f b))).card := by
    rw [Finset.mul_sum]
    calc Fintype.card A.Aplus * Fintype.card A.Aplus
        = ∑ _b : A.Aplus, Fintype.card A.Aplus := by simp
      _ < ∑ b, 2 * (Finset.univ.filter (A.R (f b))).card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => h (f b)
  have hg : Fintype.card A.Aplus * Fintype.card A.Aplus <
      2 * ∑ a, (Finset.univ.filter (A.R (g a))).card := by
    rw [Finset.mul_sum]
    calc Fintype.card A.Aplus * Fintype.card A.Aplus
        = ∑ _a : A.Aplus, Fintype.card A.Aplus := by simp
      _ < ∑ a, 2 * (Finset.univ.filter (A.R (g a))).card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h (g a)
  omega

/-! ## The sharp threshold `δ(A⊥) ≤ 2` -/

/-- If `A⊥` has a dominating set and `δ(A⊥) ≤ 2`, then `A → A⊥`. With `Y` a dominating set of
at most two rows, `f b ∈ Y` is a row unrelated to `b`, and `g a ∈ Y` is the row of `Y` other
than `f a` (or `f a` itself if there is none). -/
theorem morphism_to_dual_of_dual_domNum_le_two (A : FinRel)
    (hY : ∃ Y, IsDominating (dual A) Y) (h2 : domNum (dual A) ≤ 2) :
    HasTukeyMorphism A (dual A) := by
  classical
  obtain ⟨Y, hYd, hYc⟩ := domNum_spec hY
  have hcard : Y.card ≤ 2 := by omega
  have hYd' : ∀ x : A.Aplus, ∃ y ∈ Y, ¬ A.R y x := hYd
  choose f hfY hf using hYd'
  have hg : ∀ a : A.Aplus, ∃ y : A.Aminus, ∀ z ∈ Y, z ≠ f a → y = z := by
    intro a
    by_cases hex : ∃ z ∈ Y, z ≠ f a
    · obtain ⟨z, hz, hza⟩ := hex
      refine ⟨z, fun w hw hwa => ?_⟩
      by_contra hne
      have : 2 < Y.card :=
        Finset.two_lt_card.mpr ⟨f a, hfY a, z, hz, w, hw, hza.symm, hwa.symm, hne⟩
      omega
    · exact ⟨f a, fun z hz hza => absurd ⟨z, hz, hza⟩ hex⟩
  choose g hg using hg
  rw [hasTukeyMorphism_dual_iff]
  refine ⟨f, g, fun a b hab => ?_⟩
  have hne : f b ≠ f a := fun he => hf a (he ▸ hab)
  rw [hg a (f b) (hfY b) hne]
  exact hf b

/-! ## The co-Fano relation -/

/-- The lines `{i, i + 1, i + 3}` of the Fano plane on `Fin 7`. -/
def fanoLine (i : Fin 7) : Finset (Fin 7) := {i, i + 1, i + 3}

/-- The co-Fano relation: line `ℓ` is related to point `p` iff `p ∉ ℓ`. -/
abbrev coFano : FinRel where
  Aminus := Fin 7
  Aplus := Fin 7
  R l p := p ∉ fanoLine l

instance : DecidableRel coFano.R := fun l p => inferInstanceAs (Decidable (p ∉ fanoLine l))

theorem fano_pair : ∀ p q : Fin 7, ∃ l : Fin 7, p ∈ fanoLine l ∧ q ∈ fanoLine l := by
  decide

theorem fano_two_lines : ∀ l₁ l₂ : Fin 7, ∃ p : Fin 7, p ∉ fanoLine l₁ ∧ p ∉ fanoLine l₂ := by
  decide

theorem fano_triangle : ∀ l : Fin 7, ∃ y ∈ ({0, 1, 2} : Finset (Fin 7)), y ∉ fanoLine l := by
  decide

theorem fano_pencil : ∀ p : Fin 7, ∃ l ∈ ({0, 4, 6} : Finset (Fin 7)), ¬ p ∉ fanoLine l := by
  decide

theorem fano_majority :
    ∀ l : Fin 7, Fintype.card (Fin 7) < 2 * (Finset.univ.filter fun p : Fin 7 => p ∉ fanoLine l).card := by
  decide

theorem coFano_domNum : domNum coFano = 3 := by
  refine domNum_eq_of ⟨({0, 1, 2} : Finset (Fin 7)), fano_triangle, by decide⟩ ?_
  intro Y hY
  by_contra hlt
  obtain ⟨p, q, hpq⟩ := exists_subset_pair Y (by omega)
  obtain ⟨l, hp, hq⟩ := fano_pair p q
  obtain ⟨y, hy, hyl⟩ := hY l
  have hy' := hpq hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with h | h <;> rw [h] at hyl
  · exact hyl hp
  · exact hyl hq

theorem coFano_dual_domNum : domNum (dual coFano) = 3 := by
  refine domNum_eq_of ⟨({0, 4, 6} : Finset (Fin 7)), fano_pencil, by decide⟩ ?_
  intro Y hY
  by_contra hlt
  obtain ⟨l₁, l₂, hsub⟩ := exists_subset_pair Y (by omega)
  obtain ⟨p, h1, h2⟩ := fano_two_lines l₁ l₂
  obtain ⟨l, hl, hpl⟩ := hY p
  have hl' := hsub hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
  rcases hl' with h | h <;> rw [h] at hpl
  · exact hpl h1
  · exact hpl h2

theorem coFano_no_morphism_to_dual : ¬ HasTukeyMorphism coFano (dual coFano) :=
  no_morphism_to_dual_of_row_majority coFano fano_majority

/-- Question 5.1 has a negative answer: the co-Fano relation has dominating sets on both sides,
`δ(A⊥) ≤ δ(A)`, and no morphism `A → A⊥`. -/
theorem barton_coskey_ellis_question_5_1_false :
    ∃ A : FinRel, (∃ Y, IsDominating A Y) ∧ (∃ Y, IsDominating (dual A) Y) ∧
      domNum (dual A) ≤ domNum A ∧ ¬ HasTukeyMorphism A (dual A) :=
  ⟨coFano, ⟨_, fano_triangle⟩, ⟨_, fano_pencil⟩,
    by rw [coFano_domNum, coFano_dual_domNum], coFano_no_morphism_to_dual⟩

/-! ## The family `A_k` -/

/-- Rows: the `j`-subsets `Z` of `Fin n`; columns: `Fin n`; `Z` is related to `c` iff `c ∉ Z`. -/
abbrev subsetRel (n j : ℕ) : FinRel where
  Aminus := {Z : Finset (Fin n) // Z.card = j}
  Aplus := Fin n
  R Z c := c ∉ Z.val

instance (n j : ℕ) : DecidableRel (subsetRel n j).R :=
  fun Z c => inferInstanceAs (Decidable (c ∉ Z.val))

/-- `A_k = subsetRel ((k - 1)² + 1) (k - 1)`. -/
abbrev familyA (k : ℕ) : FinRel := subsetRel ((k - 1) ^ 2 + 1) (k - 1)

theorem subsetRel_domNum (n j : ℕ) (h : j < n) : domNum (subsetRel n j) = j + 1 := by
  refine domNum_eq_of ?_ ?_
  · obtain ⟨Y, -, hY⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := j + 1) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    refine ⟨Y, fun Z => Finset.not_subset.mp fun hsub => ?_, hY.le⟩
    have := Finset.card_le_card hsub
    rw [hY, Z.property] at this
    omega
  · intro Y hY
    by_contra hlt
    obtain ⟨Z, hYZ, -, hZ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Y)
      (n := j) (by omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨y, hy, hyZ⟩ := hY ⟨Z, hZ⟩
    exact hyZ (hYZ hy)

/-- `t` sets of size `j` cover any set of size at most `t * j`. -/
theorem cover_exists {α : Type} [Fintype α] [DecidableEq α] (j : ℕ)
    (hj : j ≤ Fintype.card α) : ∀ (t : ℕ) (S : Finset α), S.card ≤ t * j →
      ∃ F : Finset {Z : Finset α // Z.card = j}, F.card ≤ t ∧ ∀ c ∈ S, ∃ Z ∈ F, c ∈ Z.val := by
  intro t
  induction t with
  | zero =>
    intro S hS
    refine ⟨∅, by simp, fun c hc => ?_⟩
    have h0 : S.card = 0 := by simpa using hS
    rw [Finset.card_eq_zero] at h0
    subst h0
    simp at hc
  | succ t ih =>
    intro S hS
    obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := min j S.card)
      (min_le_right _ _)
    obtain ⟨Z, hBZ, -, hZ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B)
      (n := j) (by rw [hB]; exact min_le_left _ _) (by rwa [Finset.card_univ])
    have hrest : (S \ B).card ≤ t * j := by
      have h1 := Finset.card_sdiff_add_card_eq_card hBS
      rw [add_one_mul] at hS
      omega
    obtain ⟨F, hF, hcov⟩ := ih (S \ B) hrest
    refine ⟨insert ⟨Z, hZ⟩ F, (Finset.card_insert_le _ _).trans (by omega), fun c hc => ?_⟩
    by_cases hcB : c ∈ B
    · exact ⟨⟨Z, hZ⟩, Finset.mem_insert_self _ _, hBZ hcB⟩
    · obtain ⟨W, hW, hcW⟩ := hcov c (Finset.mem_sdiff.mpr ⟨hc, hcB⟩)
      exact ⟨W, Finset.mem_insert_of_mem hW, hcW⟩

theorem subsetRel_dual_domNum (n j t : ℕ) (hj : j ≤ n) (ht1 : t * j < n)
    (ht2 : n ≤ t * j + j) : domNum (dual (subsetRel n j)) = t + 1 := by
  refine domNum_eq_of ?_ ?_
  · obtain ⟨F, hF, hcov⟩ := cover_exists (α := Fin n) j (by rwa [Fintype.card_fin]) (t + 1)
      Finset.univ (by rw [Finset.card_univ, Fintype.card_fin, add_one_mul]; exact ht2)
    refine ⟨F, fun c => ?_, hF⟩
    obtain ⟨Z, hZ, hcZ⟩ := hcov c (Finset.mem_univ c)
    exact ⟨Z, hZ, not_not.mpr hcZ⟩
  · intro F hF
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ F.biUnion (fun Z => Z.val) := by
      intro c _
      obtain ⟨Z, hZ, hc⟩ := hF c
      exact Finset.mem_biUnion.mpr ⟨Z, hZ, not_not.mp hc⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := F) (t := fun Z => Z.val)
    have h3 : ∑ Z ∈ F, (Z.val).card = F.card * j := by
      rw [Finset.sum_congr rfl (fun Z _ => Z.property), Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h5 : n ≤ F.card * j := h1.trans (h2.trans h3.le)
    by_contra hlt
    have h4 := Nat.mul_le_mul_right j (show F.card ≤ t by omega)
    omega

theorem subsetRel_no_morphism_to_dual (n j : ℕ) (h : 2 * j < n) :
    ¬ HasTukeyMorphism (subsetRel n j) (dual (subsetRel n j)) := by
  have : Nonempty (subsetRel n j).Aminus := by
    obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := j) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨Z, hZ⟩⟩
  apply no_morphism_to_dual_of_row_majority
  intro Z
  have e : (Finset.univ.filter fun c : Fin n => c ∉ Z.val) = Z.valᶜ := by
    ext
    simp
  show Fintype.card (Fin n) < 2 * (Finset.univ.filter fun c : Fin n => c ∉ Z.val).card
  rw [e, Finset.card_compl, Fintype.card_fin, Z.property]
  omega

theorem two_mul_lt_sq_add_one (j : ℕ) (hj : 2 ≤ j) : 2 * j < j ^ 2 + 1 := by
  nlinarith

theorem familyA_domNum (k : ℕ) (hk : 3 ≤ k) : domNum (familyA k) = k := by
  have := two_mul_lt_sq_add_one (k - 1) (by omega)
  exact (subsetRel_domNum ((k - 1) ^ 2 + 1) (k - 1) (by omega)).trans (by omega)

theorem familyA_dual_domNum (k : ℕ) (hk : 3 ≤ k) : domNum (dual (familyA k)) = k := by
  have := two_mul_lt_sq_add_one (k - 1) (by omega)
  have hsq : (k - 1) ^ 2 = (k - 1) * (k - 1) := sq _
  exact (subsetRel_dual_domNum ((k - 1) ^ 2 + 1) (k - 1) (k - 1) (by omega) (by omega) (by omega)).trans
    (by omega)

theorem familyA_no_morphism_to_dual (k : ℕ) (hk : 3 ≤ k) :
    ¬ HasTukeyMorphism (familyA k) (dual (familyA k)) :=
  subsetRel_no_morphism_to_dual _ _ (two_mul_lt_sq_add_one (k - 1) (by omega))

/-- Question 5.1 fails at every level `δ(A) = δ(A⊥) = k ≥ 3`, and holds whenever `δ(A⊥) ≤ 2`. -/
theorem barton_coskey_ellis_question_5_1_threshold :
    (∀ k, 3 ≤ k → ∃ A : FinRel, domNum A = k ∧ domNum (dual A) = k ∧
      ¬ HasTukeyMorphism A (dual A)) ∧
    (∀ A : FinRel, (∃ Y, IsDominating (dual A) Y) → domNum (dual A) ≤ 2 →
      HasTukeyMorphism A (dual A)) :=
  ⟨fun k hk => ⟨familyA k, familyA_domNum k hk, familyA_dual_domNum k hk,
    familyA_no_morphism_to_dual k hk⟩, morphism_to_dual_of_dual_domNum_le_two⟩

end BartonCoskeyTukeyDual
