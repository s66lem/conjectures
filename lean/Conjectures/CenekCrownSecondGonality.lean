import Mathlib

/-!
# Second gonality of crown graphs

Cenek, Ferguson, Gebre, Marcussen, Meintjes, Morrison, Ostermeyer and Ramakrishna
(*Bounds on higher graph gonality*, Australas. J. Combin. 96(3) (2026), 395–411, p. 403)
conjecture that the second gonality of every crown graph `Cr_{2n}` equals their upper bound
`|V| - α₂ = 2n - 2`.

This file uses Baker–Norine chip-firing: divisors are `V → ℤ`, linear equivalence subtracts
a Laplacian image, and `rank D ≥ r` means that `D - E` is equivalent to an effective divisor
for every effective `E` of degree `r`.

Main results:
* `gon2_crown_eq`: `gon₂(Cr_{2n}) = 2n - 2` for `n ≥ 4`;
* `gon2_crown_eq_bound`: the same value is `2n - α₂(Cr_{2n})`;
* `gon2_crown_three`: `gon₂(Cr_6) = 3`, so the conjecture fails for `n = 3` (`Cr_6 = C_6`).

Proof outline:
* upper bound: `(n-1)u₀ + (n-1)w₀` has rank `≥ 2`, via explicit firing vectors;
* certificate lemma: if `D - E ~ F ≥ 0`, the argmax set of the firing vector is a nonempty
  set `S` with `outdeg_S v ≤ (D - E) v` on `S` (`exists_legal_of_linEquiv`);
* lower bound for `n ≥ 5`: a `Σ D²`-minimal equivalent divisor has no vertex with `≥ n - 1`
  chips and no edge with both ends `≥ n - 2`; two zeros on one side give a debt that no
  legal set survives (cut counting);
* `n = 4`: after normalization and sorting the columns with an automorphism, a kernel
  computation (`decide +kernel`) over sorted column codes finds a certificate for each case.
-/

namespace CenekCrownSecondGonality

open Finset

/-! ## Divisors, Laplacian, rank -/

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A divisor on `V`. -/
abbrev Divisor (V : Type*) := V → ℤ

/-- `D` is effective. -/
def IsEffective (D : Divisor V) : Prop := ∀ v, 0 ≤ D v

/-- The degree of a divisor. -/
def deg (D : Divisor V) : ℤ := ∑ v, D v

/-- The divisor of one chip at `a`. -/
def pt (a : V) : Divisor V := fun v => if v = a then 1 else 0

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph Laplacian. -/
def laplacian (f : V → ℤ) (v : V) : ℤ := ∑ u ∈ G.neighborFinset v, (f v - f u)

/-- Linear equivalence: `D₂ = D₁ - L f` for some firing vector `f`. -/
def LinEquiv (D₁ D₂ : Divisor V) : Prop := ∃ f : V → ℤ, ∀ v, D₂ v = D₁ v - laplacian G f v

/-- Baker–Norine rank at least `r` (for `r ≥ 0`). -/
def HasRankGe (D : Divisor V) (r : ℕ) : Prop :=
  ∀ E : Divisor V, IsEffective E → deg E = r → ∃ D', LinEquiv G (D - E) D' ∧ IsEffective D'

/-- The second divisorial gonality. -/
noncomputable def gon2 : ℕ :=
  sInf {d : ℕ | ∃ D : Divisor V, IsEffective D ∧ deg D = d ∧ HasRankGe G D 2}

/-- Pairwise distance `> 2`. -/
def IsTwoIndep (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v ∧ Disjoint (G.neighborFinset u) (G.neighborFinset v)

/-- The 2-independence number `α₂`. -/
noncomputable def alpha2 : ℕ := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsTwoIndep G S}

/-- Number of neighbours of `v` outside `S`. -/
def outdeg (S : Finset V) (v : V) : ℕ := (univ.filter fun u => G.Adj v u ∧ u ∉ S).card

omit [DecidableEq V] in
theorem laplacian_eq (f : V → ℤ) (v : V) :
    laplacian G f v = ∑ u, if G.Adj v u then f v - f u else 0 := by
  rw [laplacian, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]

omit [DecidableEq V] in
theorem laplacian_add (f g : V → ℤ) (v : V) :
    laplacian G (f + g) v = laplacian G f v + laplacian G g v := by
  simp only [laplacian, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
theorem laplacian_sub (f g : V → ℤ) (v : V) :
    laplacian G (f - g) v = laplacian G f v - laplacian G g v := by
  simp only [laplacian, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
theorem laplacian_zero (v : V) : laplacian G 0 v = 0 := by simp [laplacian]

omit [DecidableEq V] in
theorem sum_laplacian (f : V → ℤ) : ∑ v, laplacian G f v = 0 := by
  simp only [laplacian_eq]
  have hsplit : ∀ v u, (if G.Adj v u then f v - f u else 0) =
      (if G.Adj v u then f v else 0) - (if G.Adj v u then f u else 0) := by
    intro v u; split_ifs <;> simp
  have hswap : ∑ v, ∑ u, (if G.Adj v u then f u else 0) =
      ∑ v, ∑ u, (if G.Adj v u then f v else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      if_congr (G.adj_comm u v) rfl rfl
  simp only [hsplit, Finset.sum_sub_distrib, hswap, sub_self]

omit [DecidableEq V] in
theorem deg_sub (D E : Divisor V) : deg (D - E) = deg D - deg E := by
  simp [deg, Finset.sum_sub_distrib]

omit [DecidableEq V] in
theorem deg_add (D E : Divisor V) : deg (D + E) = deg D + deg E := by
  simp [deg, Finset.sum_add_distrib]

theorem deg_pt (a : V) : deg (pt a) = 1 := by simp [deg, pt]

omit [DecidableEq V] in
theorem deg_of_linEquiv {D₁ D₂ : Divisor V} (h : LinEquiv G D₁ D₂) : deg D₂ = deg D₁ := by
  obtain ⟨f, hf⟩ := h
  simp only [deg, hf, Finset.sum_sub_distrib, sum_laplacian, sub_zero]

omit [DecidableEq V] in
theorem LinEquiv.refl (D : Divisor V) : LinEquiv G D D := ⟨0, fun v => by simp [laplacian_zero]⟩

omit [DecidableEq V] in
theorem LinEquiv.symm {D₁ D₂ : Divisor V} (h : LinEquiv G D₁ D₂) : LinEquiv G D₂ D₁ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨0 - f, fun v => ?_⟩
  rw [laplacian_sub, laplacian_zero, hf]; ring

omit [DecidableEq V] in
theorem LinEquiv.trans {D₁ D₂ D₃ : Divisor V} (h₁ : LinEquiv G D₁ D₂) (h₂ : LinEquiv G D₂ D₃) :
    LinEquiv G D₁ D₃ := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f + g, fun v => by rw [laplacian_add, hg, hf]; ring⟩

omit [Fintype V] in
theorem pt_nonneg (a v : V) : 0 ≤ pt a v := by unfold pt; split_ifs <;> norm_num

omit [Fintype V] in
theorem isEffective_pt_add_pt (x y : V) : IsEffective (pt x + pt y) := fun v => by
  have := pt_nonneg x v; have := pt_nonneg y v; simp only [Pi.add_apply]; omega

theorem deg_pt_add_pt (x y : V) : deg (pt x + pt y) = 2 := by
  rw [deg_add, deg_pt, deg_pt]; norm_num

omit [DecidableEq V] in
theorem eq_zero_of_deg_zero {F : Divisor V} (hF : IsEffective F) (h : deg F = 0) (v : V) :
    F v = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hF u)).1 h v (mem_univ v)

theorem exists_pt_of_deg_pos {E : Divisor V} (hE : IsEffective E) (h : 0 < deg E) :
    ∃ x, IsEffective (E - pt x) := by
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℤ)) (g := E)
    (by simpa [deg] using h)
  have hx' : 0 < E x := hx
  refine ⟨x, fun v => ?_⟩
  simp only [Pi.sub_apply, pt]
  split_ifs with hv
  · rw [hv]; omega
  · simpa using hE v

/-- An effective divisor of degree 2 is a sum of two chips. -/
theorem eq_pt_add_pt {E : Divisor V} (hE : IsEffective E) (h : deg E = 2) :
    ∃ x y, E = pt x + pt y := by
  obtain ⟨x, hx⟩ := exists_pt_of_deg_pos hE (by omega)
  have h1 : deg (E - pt x) = 1 := by rw [deg_sub, deg_pt, h]; norm_num
  obtain ⟨y, hy⟩ := exists_pt_of_deg_pos hx (by omega)
  have h0 : deg (E - pt x - pt y) = 0 := by rw [deg_sub, deg_pt, h1]; norm_num
  refine ⟨x, y, funext fun v => ?_⟩
  have := eq_zero_of_deg_zero hy h0 v
  simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
  omega

/-- Rank at least 2 from a firing vector for every two-chip debt. -/
theorem hasRankGe_two_of {D : Divisor V}
    (h : ∀ x y, ∃ f : V → ℤ, ∀ v, 0 ≤ D v - pt x v - pt y v - laplacian G f v) :
    HasRankGe G D 2 := by
  intro E hE hdeg
  obtain ⟨x, y, rfl⟩ := eq_pt_add_pt hE (by exact_mod_cast hdeg)
  obtain ⟨f, hf⟩ := h x y
  refine ⟨fun v => D v - pt x v - pt y v - laplacian G f v, ⟨f, fun v => ?_⟩, hf⟩
  simp only [Pi.sub_apply, Pi.add_apply]; ring

omit [DecidableEq V] in
theorem HasRankGe.of_linEquiv {D D₂ : Divisor V} {r : ℕ} (h : HasRankGe G D r)
    (he : LinEquiv G D D₂) : HasRankGe G D₂ r := by
  intro E hE hdeg
  obtain ⟨D', ⟨f, hf⟩, hD'⟩ := h E hE hdeg
  obtain ⟨g, hg⟩ := he
  refine ⟨D', ⟨f - g, fun v => ?_⟩, hD'⟩
  rw [hf, laplacian_sub]; simp only [Pi.sub_apply, hg]; ring

omit [DecidableEq V] in
theorem HasRankGe.mono {D P : Divisor V} {r : ℕ} (h : HasRankGe G D r) (hP : IsEffective P) :
    HasRankGe G (D + P) r := by
  intro E hE hdeg
  obtain ⟨D', ⟨f, hf⟩, hD'⟩ := h E hE hdeg
  refine ⟨D' + P, ⟨f, fun v => ?_⟩, fun v => ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply] at hf ⊢; rw [hf]; ring
  · simp only [Pi.add_apply]; linarith [hD' v, hP v]

theorem two_le_deg_of_hasRankGe [Nonempty V] {D : Divisor V} (h : HasRankGe G D 2) :
    2 ≤ deg D := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨D', hl, hD'⟩ := h (pt v + pt v) (isEffective_pt_add_pt v v)
    (by exact_mod_cast deg_pt_add_pt v v)
  have h1 := deg_of_linEquiv G hl
  rw [deg_sub, deg_pt_add_pt] at h1
  have : 0 ≤ deg D' := Finset.sum_nonneg fun u _ => hD' u
  omega

/-! ### Invariance under automorphisms -/

omit [DecidableEq V] in
theorem laplacian_comp_iso (φ : G ≃g G) (f : V → ℤ) (v : V) :
    laplacian G (f ∘ φ) v = laplacian G f (φ v) := by
  rw [laplacian_eq, laplacian_eq]
  exact Fintype.sum_equiv φ.toEquiv _ _ fun u => by
    simp only [Function.comp_apply]
    exact if_congr φ.map_adj_iff.symm rfl rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem deg_comp_iso (φ : G ≃g G) (E : Divisor V) : deg (E ∘ φ) = deg E := by
  simpa [deg] using Equiv.sum_comp φ.toEquiv E

omit [DecidableEq V] in
theorem HasRankGe.comp_iso (φ : G ≃g G) {D : Divisor V} {r : ℕ} (h : HasRankGe G D r) :
    HasRankGe G (D ∘ φ) r := by
  intro E hE hdeg
  have hdeg' : deg (E ∘ φ.symm) = r := by rw [deg_comp_iso G φ.symm]; exact hdeg
  obtain ⟨D', ⟨f, hf⟩, hD'⟩ := h (E ∘ φ.symm) (fun v => hE _) hdeg'
  refine ⟨D' ∘ φ, ⟨f ∘ φ, fun v => ?_⟩, fun v => hD' _⟩
  simp only [Function.comp_apply, Pi.sub_apply, laplacian_comp_iso, hf,
    RelIso.symm_apply_apply]

omit [DecidableEq V] in
theorem hasRankGe_comp_iso_iff (φ : G ≃g G) {D : Divisor V} {r : ℕ} :
    HasRankGe G (D ∘ φ) r ↔ HasRankGe G D r := by
  refine ⟨fun h => ?_, HasRankGe.comp_iso G φ⟩
  have := HasRankGe.comp_iso G φ.symm h
  have e : (D ∘ φ) ∘ φ.symm = D := funext fun v => by simp
  rwa [e] at this

/-! ### Certificate lemma -/

/-- If `F` is equivalent to an effective divisor, the argmax set of the firing vector is a
nonempty set `S` with `outdeg_S v ≤ F v` for all `v ∈ S`. -/
theorem exists_legal_of_linEquiv [Nonempty V] {F F' : Divisor V} (h : LinEquiv G F F')
    (hF' : IsEffective F') :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, (outdeg G S v : ℤ) ≤ F v := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ f univ_nonempty
  refine ⟨univ.filter fun v => f v = f m, ⟨m, by simp⟩, fun v hv => ?_⟩
  simp only [mem_filter, mem_univ, true_and] at hv
  have key : (outdeg G (univ.filter fun v => f v = f m) v : ℤ) ≤ laplacian G f v := by
    rw [laplacian_eq, outdeg, card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    have hu := hm u (mem_univ u)
    simp only [mem_filter, mem_univ, true_and]
    by_cases hadj : G.Adj v u
    · by_cases hfu : f u = f m
      · rw [if_neg (fun h => h.2 hfu), if_pos hadj]; omega
      · rw [if_pos ⟨hadj, hfu⟩, if_pos hadj]; push_cast; omega
    · simp [hadj]
  have := hf v
  have := hF' v
  omega

/-- Certificate lemma: if every nonempty set has a vertex with `F v < outdeg_S v`, then `F`
is not equivalent to an effective divisor. -/
theorem not_linEquiv_eff_of_no_legal [Nonempty V] {F : Divisor V}
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, F v < outdeg G S v) :
    ¬ ∃ F', LinEquiv G F F' ∧ IsEffective F' := by
  rintro ⟨F', hl, hF'⟩
  obtain ⟨S, hS, hleg⟩ := exists_legal_of_linEquiv G hl hF'
  obtain ⟨v, hv, hlt⟩ := h S hS
  have := hleg v hv
  omega

/-- Multi-source Dhar certificate for rank `< 2`. -/
theorem rank_lt_two_of_no_legal_set [Nonempty V] {D E : Divisor V} (hE : IsEffective E)
    (hdeg : deg E = 2) (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, D v - E v < outdeg G S v) :
    ¬ HasRankGe G D 2 := fun hr =>
  not_linEquiv_eff_of_no_legal G h (hr E hE (by exact_mod_cast hdeg))

/-- One round of removing vertices that cannot belong to a legal set. -/
def pruneStep (F : Divisor V) (W : Finset V) : Finset V :=
  W.filter fun v => (outdeg G W v : ℤ) ≤ F v

theorem outdeg_anti {S W : Finset V} (h : S ⊆ W) (v : V) : outdeg G W v ≤ outdeg G S v :=
  card_le_card fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨hu.1, fun h' => hu.2 (h h')⟩

theorem subset_prune_iter {F : Divisor V} {S : Finset V}
    (hS : ∀ v ∈ S, (outdeg G S v : ℤ) ≤ F v) (k : ℕ) : S ⊆ (pruneStep G F)^[k] univ := by
  induction k with
  | zero => exact subset_univ S
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun v hv => mem_filter.2
      ⟨ih hv, le_trans (by exact_mod_cast outdeg_anti G ih v) (hS v hv)⟩

theorem not_linEquiv_eff_of_prune [Nonempty V] {F : Divisor V} (k : ℕ)
    (hk : ∀ v, v ∉ (pruneStep G F)^[k] univ) : ¬ ∃ F', LinEquiv G F F' ∧ IsEffective F' := by
  rintro ⟨F', hl, hF'⟩
  obtain ⟨S, ⟨v, hv⟩, hS⟩ := exists_legal_of_linEquiv G hl hF'
  exact hk v (subset_prune_iter G hS k hv)

/-! ### Potential decrease under firing -/

theorem phi_fire (D h : Divisor V) (S : Finset V) (c : ℤ) (hD : IsEffective D)
    (hsum : ∑ w, h w = 0) (hin : ∀ w ∈ S, h w = -c) (hout : ∀ w ∉ S, h w = 0 ∨ h w = 1) :
    ∑ w, (D w + h w) ^ 2 ≤
      ∑ w, D w ^ 2 - 2 * (c + 1) * ∑ w ∈ S, D w + S.card * (c ^ 2 + c) + 2 * deg D := by
  have hpt : ∀ w, (D w + h w) ^ 2 ≤
      D w ^ 2 + (2 * D w + h w + if w ∈ S then -2 * (c + 1) * D w + (c ^ 2 + c) else 0) := by
    intro w
    split_ifs with hw
    · rw [hin w hw]; exact le_of_eq (by ring)
    · rcases hout w hw with h0 | h1
      · rw [h0]; nlinarith [hD w]
      · rw [h1]; nlinarith [hD w]
  have := Finset.sum_le_sum fun w (_ : w ∈ univ) => hpt w
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at this
  simp only [deg]
  linarith

end General

/-! ## Crown graphs -/

/-- The crown graph `Cr_{2n}`: `(s₁, i₁) ~ (s₂, i₂)` iff `s₁ ≠ s₂` and `i₁ ≠ i₂`. -/
def crownGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) where
  Adj a b := a.1 ≠ b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (crownGraph n).Adj := fun a b =>
  inferInstanceAs (Decidable (a.1 ≠ b.1 ∧ a.2 ≠ b.2))

@[simp] theorem crown_adj {n : ℕ} {a b : Fin 2 × Fin n} :
    (crownGraph n).Adj a b ↔ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := Iff.rfl

variable {n : ℕ}

theorem fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp

theorem ne_one_sub : ∀ s : Fin 2, s ≠ 1 - s := by decide

theorem one_sub_one_sub : ∀ s : Fin 2, 1 - (1 - s) = s := by decide

theorem eq_one_sub_of_ne : ∀ {s t : Fin 2}, t ≠ s → t = 1 - s := by decide

theorem sum_ne_fin (i : Fin n) (g : Fin n → ℤ) :
    ∑ j, (if i ≠ j then g j else 0) = ∑ j, g j - g i := by
  rw [← Finset.sum_filter, Finset.filter_ne, Finset.sum_erase_eq_sub (mem_univ i)]

theorem sum_split (F : Fin 2 × Fin n → ℤ) (s : Fin 2) :
    ∑ v, F v = ∑ i, F (s, i) + ∑ i, F (1 - s, i) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases fin2_cases s with rfl | rfl
  · simp
  · simp only [sub_self]; ring

theorem crown_laplacian (f : Fin 2 × Fin n → ℤ) (s : Fin 2) (i : Fin n) :
    laplacian (crownGraph n) f (s, i) =
      ((n : ℤ) - 1) * f (s, i) - (∑ j, f (1 - s, j) - f (1 - s, i)) := by
  rw [laplacian_eq, sum_split _ s]
  have h1 : ∑ j : Fin n, (if (crownGraph n).Adj (s, i) (s, j) then f (s, i) - f (s, j) else 0)
      = 0 := Finset.sum_eq_zero fun j _ => by simp
  have h2 : ∑ j : Fin n, (if (crownGraph n).Adj (s, i) (1 - s, j)
      then f (s, i) - f (1 - s, j) else 0) =
      ∑ j, (if i ≠ j then f (s, i) - f (1 - s, j) else 0) :=
    Finset.sum_congr rfl fun j _ => if_congr (and_iff_right (ne_one_sub s)) rfl rfl
  rw [h1, h2, sum_ne_fin, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sum_pt_side (a : Fin 2 × Fin n) (t : Fin 2) :
    ∑ j, pt a (t, j) = if a.1 = t then 1 else 0 := by
  obtain ⟨as, ai⟩ := a
  by_cases h : as = t
  · subst h; simp [pt]
  · simp only [pt, Prod.mk.injEq, if_neg h]
    exact Finset.sum_eq_zero fun j _ => if_neg fun hh => h hh.1.symm

theorem crown_lap_pt (a : Fin 2 × Fin n) (v : Fin 2 × Fin n) :
    laplacian (crownGraph n) (pt a) v =
      (if v = a then (n : ℤ) - 1 else 0) - (if (crownGraph n).Adj v a then 1 else 0) := by
  obtain ⟨s, i⟩ := v
  obtain ⟨as, ai⟩ := a
  rw [crown_laplacian, sum_pt_side]
  simp only [pt, Prod.mk.injEq, crown_adj]
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases as with rfl | rfl <;>
    simp <;> (try split_ifs) <;> omega

/-- `outdeg` in the crown graph. -/
theorem crown_outdeg (S : Finset (Fin 2 × Fin n)) (s : Fin 2) (i : Fin n) :
    (outdeg (crownGraph n) S (s, i) : ℤ) =
      (n : ℤ) - 1 - ∑ j, (if (1 - s, j) ∈ S then 1 else 0) +
        (if (1 - s, i) ∈ S then 1 else 0) := by
  rw [outdeg, card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, sum_split _ s]
  have h1 : ∑ j : Fin n, (if (crownGraph n).Adj (s, i) (s, j) ∧ (s, j) ∉ S then
      ((1 : ℕ) : ℤ) else 0) = 0 := Finset.sum_eq_zero fun j _ => by simp
  have h2 : ∑ j : Fin n, (if (crownGraph n).Adj (s, i) (1 - s, j) ∧ (1 - s, j) ∉ S then
      ((1 : ℕ) : ℤ) else 0) =
      ∑ j, (if i ≠ j then (1 - if (1 - s, j) ∈ S then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hm : (1 - s, j) ∈ S <;> simp [hij, hm, ne_one_sub s]
  rw [h1, h2, sum_ne_fin, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The 2-independence number -/

theorem alpha2_crown_eq_two (hn : 3 ≤ n) : alpha2 (crownGraph n) = 2 := by
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset (Fin 2 × Fin n), S.card = k ∧
      IsTwoIndep (crownGraph n) S} :=
    ⟨Fintype.card (Fin 2 × Fin n), fun k ⟨S, hS, _⟩ => hS ▸ card_le_univ S⟩
  apply le_antisymm
  · refine csSup_le ⟨0, ∅, rfl, by simp [IsTwoIndep]⟩ ?_
    rintro k ⟨S, rfl, hS⟩
    have := Finset.card_le_card_of_injOn (s := S) (t := (univ : Finset (Fin 2))) Prod.fst
      (fun _ _ => mem_univ _) ?_
    · simpa using this
    intro u hu v hv huv
    by_contra hne
    obtain ⟨-, hdis⟩ := hS u hu v hv hne
    obtain ⟨k, hku, hkv⟩ : ∃ k : Fin n, k ≠ u.2 ∧ k ≠ v.2 := by
      by_contra hc
      push Not at hc
      have hsub : (univ : Finset (Fin n)) ⊆ {u.2, v.2} := fun k _ => by
        rcases eq_or_ne k u.2 with h | h
        · simp [h]
        · simp [hc k h]
      have h1 := card_le_card hsub
      have h2 := Finset.card_le_two (a := u.2) (b := v.2)
      simp only [card_univ, Fintype.card_fin] at h1
      omega
    have h1 : (1 - u.1, k) ∈ (crownGraph n).neighborFinset u := by
      simp only [SimpleGraph.mem_neighborFinset, crown_adj]
      exact ⟨ne_one_sub u.1, hku.symm⟩
    have h2 : (1 - u.1, k) ∈ (crownGraph n).neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset, crown_adj]
      refine ⟨?_, hkv.symm⟩
      have huv' : u.1 = v.1 := huv
      rw [← huv']
      exact ne_one_sub u.1
    exact Finset.disjoint_left.1 hdis h1 h2
  · obtain o : Fin n := ⟨0, by omega⟩
    refine le_csSup hbdd ⟨{(0, o), (1, o)}, Finset.card_pair (by simp), ?_⟩
    have key : ∀ a b : Fin 2 × Fin n, a.2 = o → b.2 = o → a.1 ≠ b.1 →
        ¬ (crownGraph n).Adj a b ∧
          Disjoint ((crownGraph n).neighborFinset a) ((crownGraph n).neighborFinset b) := by
      intro a b ha hb hab
      refine ⟨fun h => h.2 (ha.trans hb.symm), Finset.disjoint_left.2 fun z h1 h2 => ?_⟩
      simp only [SimpleGraph.mem_neighborFinset, crown_adj] at h1 h2
      omega
    intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact key _ _ rfl rfl (by simp)
    · exact key _ _ rfl rfl (by simp)
    · exact absurd rfl huv

/-! ### Upper bound -/

/-- `(n-1)u_o + (n-1)w_o`. -/
def crownA (n : ℕ) (o : Fin n) : Fin 2 × Fin n → ℤ :=
  fun v => if v.2 = o then (n : ℤ) - 1 else 0

theorem deg_crownA (o : Fin n) : deg (crownA n o) = 2 * ((n : ℤ) - 1) := by
  rw [deg, sum_split _ 0]
  simp only [crownA, Finset.sum_ite_eq', mem_univ, if_true]
  ring

theorem isEffective_crownA (hn : 1 ≤ n) (o : Fin n) : IsEffective (crownA n o) := fun v => by
  unfold crownA; split_ifs <;> omega

/-- Firing-vector check for a two-chip debt with `x.2 = o` or `y.2 ≠ o`. -/
theorem crownA_aux (hn : 3 ≤ n) (o : Fin n) (x y : Fin 2 × Fin n) (hxy : x.2 = o ∨ y.2 ≠ o) :
    ∃ f : Fin 2 × Fin n → ℤ, ∀ v,
      0 ≤ crownA n o v - pt x v - pt y v - laplacian (crownGraph n) f v := by
  obtain ⟨sx, ix⟩ := x
  obtain ⟨sy, iy⟩ := y
  simp only at hxy
  by_cases hx : ix = o
  · subst hx
    by_cases hy : iy = ix
    · subst hy
      refine ⟨0, fun ⟨s, i⟩ => ?_⟩
      rw [laplacian_zero]
      simp only [crownA, pt, Prod.mk.injEq]
      split_ifs <;> omega
    · by_cases hs : sx = sy
      · subst hs
        refine ⟨pt (1 - sx, ix), fun ⟨s, i⟩ => ?_⟩
        rw [crown_lap_pt]
        simp only [crownA, pt, Prod.mk.injEq, crown_adj]
        rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases sx with rfl | rfl <;>
          simp <;> (try split_ifs) <;> omega
      · refine ⟨pt (sy, ix) - pt (sy, iy), fun ⟨s, i⟩ => ?_⟩
        rw [laplacian_sub, crown_lap_pt, crown_lap_pt]
        simp only [crownA, pt, Prod.mk.injEq, crown_adj]
        rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases sx with rfl | rfl <;>
          rcases fin2_cases sy with rfl | rfl <;> simp at hs ⊢ <;> (try split_ifs) <;> omega
  · have hy : iy ≠ o := by tauto
    by_cases hxy' : sx = sy ∧ ix = iy
    · obtain ⟨rfl, rfl⟩ := hxy'
      refine ⟨pt (sx, o) - pt (sx, ix), fun ⟨s, i⟩ => ?_⟩
      rw [laplacian_sub, crown_lap_pt, crown_lap_pt]
      simp only [crownA, pt, Prod.mk.injEq, crown_adj]
      rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases sx with rfl | rfl <;>
        simp <;> (try split_ifs) <;> omega
    · refine ⟨pt (0, o) + pt (1, o), fun ⟨s, i⟩ => ?_⟩
      rw [laplacian_add, crown_lap_pt, crown_lap_pt]
      simp only [crownA, pt, Prod.mk.injEq, crown_adj]
      rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases sx with rfl | rfl <;>
        rcases fin2_cases sy with rfl | rfl <;> simp at hxy' ⊢ <;> (try split_ifs) <;> omega

theorem crownA_rank (hn : 3 ≤ n) (o : Fin n) : HasRankGe (crownGraph n) (crownA n o) 2 := by
  refine hasRankGe_two_of _ fun x y => ?_
  by_cases h : x.2 = o ∨ y.2 ≠ o
  · exact crownA_aux hn o x y h
  · obtain ⟨f, hf⟩ := crownA_aux hn o y x (by tauto)
    exact ⟨f, fun v => by have := hf v; linarith⟩

theorem mem_gon2_set_crownA (hn : 3 ≤ n) :
    2 * n - 2 ∈ {d : ℕ | ∃ D : Divisor (Fin 2 × Fin n), IsEffective D ∧ deg D = d ∧
      HasRankGe (crownGraph n) D 2} := by
  refine ⟨crownA n ⟨0, by omega⟩, isEffective_crownA (by omega) _, ?_, crownA_rank hn _⟩
  rw [deg_crownA, Nat.cast_sub (by omega : 2 ≤ 2 * n)]
  push_cast
  ring

theorem gon2_crown_le (hn : 3 ≤ n) : gon2 (crownGraph n) ≤ 2 * n - 2 :=
  Nat.sInf_le (mem_gon2_set_crownA hn)

/-! ### Normalization -/

/-- No vertex with `≥ n - 1` chips and no edge with both ends `≥ n - 2`. -/
def IsNormalized (n : ℕ) (D : Fin 2 × Fin n → ℤ) : Prop :=
  (∀ v, D v ≤ (n : ℤ) - 2) ∧
    ∀ a b, (crownGraph n).Adj a b → ¬ ((n : ℤ) - 2 ≤ D a ∧ (n : ℤ) - 2 ≤ D b)

theorem exists_normalized_equiv (hn : 4 ≤ n) {D : Fin 2 × Fin n → ℤ} (hD : IsEffective D)
    (hdeg : deg D ≤ 2 * n - 3) :
    ∃ D', LinEquiv (crownGraph n) D D' ∧ IsEffective D' ∧ deg D' = deg D ∧
      IsNormalized n D' := by
  classical
  have hn' : (4 : ℤ) ≤ n := by exact_mod_cast hn
  have hex : ∃ k : ℕ, ∃ D', LinEquiv (crownGraph n) D D' ∧ IsEffective D' ∧
      ∑ v, D' v ^ 2 = k :=
    ⟨(∑ v, D v ^ 2).toNat, D, LinEquiv.refl _ D, hD,
      (Int.toNat_of_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _)).symm⟩
  obtain ⟨D', hlin, heff, hk⟩ := Nat.find_spec hex
  have hmin : ∀ D'', LinEquiv (crownGraph n) D D'' → IsEffective D'' →
      ∑ v, D' v ^ 2 ≤ ∑ v, D'' v ^ 2 := by
    intro D'' h1 h2
    have h0 : 0 ≤ ∑ v, D'' v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    have := Nat.find_min' hex ⟨D'', h1, h2, (Int.toNat_of_nonneg h0).symm⟩
    have := Int.toNat_of_nonneg h0
    rw [hk]
    omega
  have hdeg' : deg D' = deg D := deg_of_linEquiv _ hlin
  refine ⟨D', hlin, heff, hdeg', ?_, ?_⟩
  · -- a vertex with `≥ n - 1` chips can fire
    intro v
    by_contra hv
    push Not at hv
    obtain ⟨h, hh⟩ : ∃ h : Fin 2 × Fin n → ℤ, ∀ w, h w = - laplacian (crownGraph n) (pt v) w :=
      ⟨_, fun _ => rfl⟩
    have hval : ∀ w, h w = -(if w = v then (n : ℤ) - 1 else 0) +
        (if (crownGraph n).Adj w v then 1 else 0) := by
      intro w; rw [hh, crown_lap_pt]; ring
    have hin : ∀ w ∈ ({v} : Finset _), h w = -((n : ℤ) - 1) := by
      intro w hw; rw [mem_singleton] at hw; subst hw; rw [hval]; simp
    have hout : ∀ w ∉ ({v} : Finset _), h w = 0 ∨ h w = 1 := by
      intro w hw; rw [mem_singleton] at hw; rw [hval, if_neg hw]; split_ifs <;> simp
    have hsum : ∑ w, h w = 0 := by
      simp only [hh, Finset.sum_neg_distrib, sum_laplacian, neg_zero]
    obtain ⟨D1, hD1⟩ : ∃ D1 : Fin 2 × Fin n → ℤ, ∀ w, D1 w = D' w + h w := ⟨_, fun _ => rfl⟩
    have hle := phi_fire D' h {v} ((n : ℤ) - 1) heff hsum hin hout
    simp only [Finset.sum_singleton, card_singleton, Nat.cast_one, one_mul, ← hD1] at hle
    have heff1 : IsEffective D1 := by
      intro w; rw [hD1, hval]
      by_cases h1 : w = v
      · rw [if_pos h1, h1, if_neg ((crownGraph n).irrefl)]; linarith
      · rw [if_neg h1]; split_ifs <;> linarith [heff w]
    have hlin1 : LinEquiv (crownGraph n) D D1 :=
      hlin.trans _ ⟨pt v, fun w => by rw [hD1, hh]; ring⟩
    have := hmin _ hlin1 heff1
    nlinarith [mul_le_mul_of_nonneg_left (show (n : ℤ) - 1 ≤ D' v by linarith)
      (show (0 : ℤ) ≤ n by linarith), mul_nonneg (show (0 : ℤ) ≤ n - 4 by linarith)
      (show (0 : ℤ) ≤ n - 1 by linarith)]
  · -- an edge with both ends `≥ n - 2` can fire
    intro a b hab hge
    obtain ⟨ha, hb⟩ := hge
    obtain ⟨sa, ia⟩ := a
    obtain ⟨sb, ib⟩ := b
    simp only [crown_adj] at hab
    have hne : (sa, ia) ≠ (sb, ib) := fun h => hab.1 (congrArg Prod.fst h)
    obtain ⟨h, hh⟩ : ∃ h : Fin 2 × Fin n → ℤ,
        ∀ w, h w = - laplacian (crownGraph n) (pt (sa, ia) + pt (sb, ib)) w := ⟨_, fun _ => rfl⟩
    have hval : ∀ w, h w = -(if w = (sa, ia) then (n : ℤ) - 1 else 0) +
        (if (crownGraph n).Adj w (sa, ia) then 1 else 0) -
        (if w = (sb, ib) then (n : ℤ) - 1 else 0) +
        (if (crownGraph n).Adj w (sb, ib) then 1 else 0) := by
      intro w; rw [hh, laplacian_add, crown_lap_pt, crown_lap_pt]; ring
    have hin : ∀ w ∈ ({(sa, ia), (sb, ib)} : Finset _), h w = -((n : ℤ) - 2) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> rw [hval] <;>
        simp [hab.1, hab.2, hab.1.symm, hab.2.symm] <;> ring
    have hout : ∀ w ∉ ({(sa, ia), (sb, ib)} : Finset _), h w = 0 ∨ h w = 1 := by
      intro w hw
      simp only [mem_insert, mem_singleton, not_or] at hw
      rw [hval, if_neg hw.1, if_neg hw.2]
      obtain ⟨s, i⟩ := w
      simp only [crown_adj]
      rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases sa with rfl | rfl <;>
        rcases fin2_cases sb with rfl | rfl <;> simp at hab ⊢ <;> omega
    have hsum : ∑ w, h w = 0 := by
      simp only [hh, Finset.sum_neg_distrib, sum_laplacian, neg_zero]
    obtain ⟨D1, hD1⟩ : ∃ D1 : Fin 2 × Fin n → ℤ, ∀ w, D1 w = D' w + h w := ⟨_, fun _ => rfl⟩
    have hle := phi_fire D' h _ ((n : ℤ) - 2) heff hsum hin hout
    rw [Finset.sum_pair hne, Finset.card_pair hne] at hle
    simp only [← hD1] at hle
    have heff1 : IsEffective D1 := by
      intro w
      rw [hD1]
      by_cases hw : w ∈ ({(sa, ia), (sb, ib)} : Finset _)
      · rw [hin w hw]
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> linarith
      · rcases hout w hw with h0 | h1 <;> linarith [heff w]
    have hlin1 : LinEquiv (crownGraph n) D D1 :=
      hlin.trans _ ⟨pt (sa, ia) + pt (sb, ib), fun w => by rw [hD1, hh]; ring⟩
    have := hmin _ hlin1 heff1
    push_cast at hle
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (n : ℤ) - 4 ≤ D' (sa, ia) + D' (sb, ib) by
      linarith) (show (0 : ℤ) ≤ n - 1 by linarith), mul_nonneg (show (0 : ℤ) ≤ n - 4 by linarith)
      (show (0 : ℤ) ≤ n - 1 by linarith)]

/-! ### Lower bound for `n ≥ 5` -/

theorem gap23 (x : ℤ) : 0 ≤ (x - 2) * (x - 3) := by
  rcases le_or_gt x 2 with h | h <;> nlinarith

theorem crown_arith (n a b m : ℤ) (hn : 5 ≤ n) (ha : 1 ≤ a) (ha' : a ≤ n - 2) (hb : 1 ≤ b)
    (hb' : b ≤ n) (hm : 0 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hm' : a + b - n ≤ m)
    (h : a * (n - 1 - b) + b * (n - 1 - a) + 2 * m ≤ 2 * n - 3) : a = 1 ∧ b = 1 ∧ m = 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · have hb1 : b ≤ 1 := by nlinarith
    have hb2 : b = 1 := by omega
    subst hb2
    omega
  rcases eq_or_lt_of_le hb with rfl | hb2
  · exfalso
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ a - 2 by omega) (show (0 : ℤ) ≤ n - 3 by omega)]
  exfalso
  rcases le_or_gt (a + b) n with hs | hs
  · nlinarith [gap23 a, gap23 b, mul_nonneg (show (0 : ℤ) ≤ n - a - b by omega)
      (show (0 : ℤ) ≤ a + b - 4 by omega)]
  rcases le_or_gt b (n - 2) with hb3 | hb3
  · nlinarith [gap23 (n - a), gap23 (n - b), mul_nonneg (show (0 : ℤ) ≤ a + b - n by omega)
      (show (0 : ℤ) ≤ 2 * n - a - b - 4 by omega)]
  rcases (show b = n ∨ b = n - 1 by omega) with hbn | hbn <;> rw [hbn] at h hm' <;>
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ n - 1 by omega) (show (0 : ℤ) ≤ n - 2 - a by omega),
      mul_nonneg (show (0 : ℤ) ≤ n - 3 by omega) (show (0 : ℤ) ≤ n - 2 - a by omega)]

/-- Two zeros on the same side. -/
theorem exists_same_side_zeros {D : Fin 2 × Fin n → ℤ} (hD : IsEffective D)
    (hdeg : deg D = 2 * n - 3) :
    ∃ s : Fin 2, ∃ i j : Fin n, i ≠ j ∧ D (s, i) = 0 ∧ D (s, j) = 0 := by
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 × Fin n)))
    (fun v => D v = 0)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have hnz : (((univ : Finset (Fin 2 × Fin n)).filter fun v => ¬ D v = 0).card : ℤ) ≤ deg D := by
    rw [card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, deg]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hD v
    split_ifs with h <;> push_cast <;> omega
  have hZ : 2 < ((univ : Finset (Fin 2 × Fin n)).filter fun v => D v = 0).card := by omega
  obtain ⟨x, hx, y, hy, hxy, hs⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (univ : Finset (Fin 2))) (f := Prod.fst) (by simpa using hZ) (fun _ _ => mem_univ _)
  simp only [mem_filter, mem_univ, true_and] at hx hy
  obtain ⟨sx, ix⟩ := x
  obtain ⟨sy, iy⟩ := y
  simp only at hs
  subst hs
  exact ⟨sx, ix, iy, fun h => hxy (by rw [h]), hx, hy⟩

theorem not_rank_two_of_normalized (hn : 5 ≤ n) {D : Fin 2 × Fin n → ℤ} (hD : IsEffective D)
    (hdeg : deg D = 2 * n - 3) (hN : IsNormalized n D) : ¬ HasRankGe (crownGraph n) D 2 := by
  intro hr
  obtain ⟨s, ix, iy, hxy, hx0, hy0⟩ := exists_same_side_zeros hD hdeg
  have : Nonempty (Fin 2 × Fin n) := ⟨(s, ix)⟩
  obtain ⟨D', hl, hD'⟩ := hr _ (isEffective_pt_add_pt (s, ix) (s, iy))
    (by exact_mod_cast deg_pt_add_pt (s, ix) (s, iy))
  obtain ⟨S, hSne, hleg⟩ := exists_legal_of_linEquiv _ hl hD'
  simp only [Pi.sub_apply, Pi.add_apply] at hleg
  have hne : (s, ix) ≠ (s, iy) := fun h => hxy (congrArg Prod.snd h)
  -- the debt vertices are outside `S`
  have hxS : (s, ix) ∉ S := fun h => by
    have := hleg _ h
    rw [hx0, show pt (s, ix) (s, ix) = 1 from if_pos rfl,
      show pt (s, iy) (s, ix) = 0 from if_neg hne] at this
    omega
  have hyS : (s, iy) ∉ S := fun h => by
    have := hleg _ h
    rw [hy0, show pt (s, iy) (s, iy) = 1 from if_pos rfl,
      show pt (s, ix) (s, iy) = 0 from if_neg hne.symm] at this
    omega
  have hleg' : ∀ v ∈ S, (outdeg (crownGraph n) S v : ℤ) ≤ D v := fun v hv => by
    have := hleg v hv
    rw [show pt (s, ix) v = 0 from if_neg fun (h : v = (s, ix)) => hxS (h ▸ hv),
      show pt (s, iy) v = 0 from if_neg fun (h : v = (s, iy)) => hyS (h ▸ hv)] at this
    linarith
  obtain ⟨o, ho⟩ : ∃ o : Fin 2, o = 1 - s := ⟨_, rfl⟩
  have hos : 1 - o = s := by rw [ho, one_sub_one_sub]
  have hso : s ≠ o := ho ▸ ne_one_sub s
  obtain ⟨I, hI⟩ : ∃ I : Fin 2 → Fin n → ℤ, ∀ t i, I t i = if (t, i) ∈ S then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, ∑ i, I s i = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ∑ i, I o i = b := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, ∑ i, I s i * I o i = m := ⟨_, rfl⟩
  have hI01 : ∀ t i, 0 ≤ I t i ∧ I t i ≤ 1 := fun t i => by
    rw [hI]; split_ifs <;> norm_num
  have haS : ∑ i, (if (s, i) ∈ S then (1 : ℤ) else 0) = a := by rw [← ha]; simp only [hI]
  have hbS : ∑ i, (if (o, i) ∈ S then (1 : ℤ) else 0) = b := by rw [← hb]; simp only [hI]
  have hout_s : ∀ i, (outdeg (crownGraph n) S (s, i) : ℤ) = n - 1 - b + I o i := fun i => by
    rw [crown_outdeg, ← ho, hbS, hI]
  have hout_o : ∀ i, (outdeg (crownGraph n) S (o, i) : ℤ) = n - 1 - a + I s i := fun i => by
    rw [crown_outdeg, hos, haS, hI]
  have hmemle : ∀ t i, (t, i) ∈ S → 1 ≤ ∑ j, I t j := fun t i h => by
    have : I t i ≤ ∑ j, I t j :=
      Finset.single_le_sum (f := I t) (fun j _ => (hI01 t j).1) (mem_univ i)
    rw [hI, if_pos h] at this
    exact this
  have exists_of_pos : ∀ t, 1 ≤ ∑ j, I t j → ∃ i, (t, i) ∈ S := by
    intro t ht
    by_contra hc
    push Not at hc
    have : ∑ j, I t j = 0 := Finset.sum_eq_zero fun i _ => by rw [hI, if_neg (hc i)]
    omega
  have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg fun i _ => (hI01 s i).1
  have hb0 : 0 ≤ b := hb ▸ Finset.sum_nonneg fun i _ => (hI01 o i).1
  obtain ⟨⟨vs, vi⟩, hv⟩ := hSne
  -- both sides of `S` are nonempty
  have ha1 : 1 ≤ a := by
    by_contra hlt
    by_cases hvs : vs = s
    · subst hvs; have := hmemle _ _ hv; omega
    · have hvo : vs = o := ho ▸ eq_one_sub_of_ne hvs
      subst hvo
      have hsv : (s, vi) ∉ S := fun h => by have := hmemle _ _ h; omega
      have := hleg' _ hv
      rw [hout_o, hI, if_neg hsv] at this
      linarith [hN.1 (vs, vi)]
  have hb1 : 1 ≤ b := by
    by_contra hlt
    obtain ⟨i, hi⟩ := exists_of_pos s (by omega)
    have hoi : (o, i) ∉ S := fun h => by have := hmemle _ _ h; omega
    have := hleg' _ hi
    rw [hout_s, hI, if_neg hoi] at this
    linarith [hN.1 (s, i)]
  -- `a ≤ n - 2`
  have ha2 : a ≤ n - 2 := by
    have hle : ∀ i, I s i ≤ 1 - (if i = ix then 1 else 0) - (if i = iy then 1 else 0) := by
      intro i
      by_cases h1 : i = ix
      · subst h1; rw [hI, if_neg hxS, if_pos rfl, if_neg hxy]; norm_num
      · by_cases h2 : i = iy
        · subst h2; rw [hI, if_neg hyS, if_neg h1, if_pos rfl]; norm_num
        · rw [if_neg h1, if_neg h2]; linarith [(hI01 s i).2]
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hle i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', mem_univ, if_true, ha] at this
    linarith
  have hbn : b ≤ n := by
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) => (hI01 o i).2
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hb] at this
    exact this
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hI01 s i).1 (hI01 o i).1
  have hma : m ≤ a := by
    rw [← hm, ← ha]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hI01 s i, hI01 o i]
  have hmb : m ≤ b := by
    rw [← hm, ← hb]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hI01 s i, hI01 o i]
  have hm' : a + b - n ≤ m := by
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
      (show I s i + I o i - 1 ≤ I s i * I o i by nlinarith [hI01 s i, hI01 o i])
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hm] at this
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    linarith
  -- the cut inequality
  have hcut : a * (n - 1 - b) + b * (n - 1 - a) + 2 * m ≤ 2 * n - 3 := by
    have h1 : ∀ i, I s i * (n - 1 - b + I o i) ≤ D (s, i) := fun i => by
      by_cases hi : (s, i) ∈ S
      · rw [hI s i, if_pos hi, one_mul, ← hout_s i]; exact hleg' _ hi
      · rw [hI s i, if_neg hi, zero_mul]; exact hD _
    have h2 : ∀ i, I o i * (n - 1 - a + I s i) ≤ D (o, i) := fun i => by
      by_cases hi : (o, i) ∈ S
      · rw [hI o i, if_pos hi, one_mul, ← hout_o i]; exact hleg' _ hi
      · rw [hI o i, if_neg hi, zero_mul]; exact hD _
    have s1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => h1 i
    have s2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => h2 i
    have hsplit := sum_split D s
    rw [← ho] at hsplit
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at s1 s2
    have e : ∑ i, I o i * I s i = m := by
      rw [← hm]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [ha, hm] at s1
    rw [hb, e] at s2
    rw [deg] at hdeg
    linarith
  obtain ⟨rfl, rfl, hm00⟩ := crown_arith n a b m (by exact_mod_cast hn) ha1 ha2 hb1 hbn hm0
    hma hmb hm' hcut
  -- `S` is an edge whose ends both carry `≥ n - 2` chips
  obtain ⟨i, hi⟩ := exists_of_pos s (by omega)
  obtain ⟨j, hj⟩ := exists_of_pos o (by omega)
  have hpair : ∀ k, I s k = 1 → I o k = 1 → False := fun k h1 h2 => by
    have : I s k * I o k ≤ ∑ l, I s l * I o l :=
      Finset.single_le_sum (f := fun l => I s l * I o l)
        (fun l _ => mul_nonneg (hI01 s l).1 (hI01 o l).1) (mem_univ k)
    rw [hm, h1, h2, hm00] at this
    norm_num at this
  have hIoi : I o i = 0 := by
    rw [hI, if_neg]
    intro h
    exact hpair i (by rw [hI, if_pos hi]) (by rw [hI, if_pos h])
  have hIsj : I s j = 0 := by
    rw [hI, if_neg]
    intro h
    exact hpair j (by rw [hI, if_pos h]) (by rw [hI, if_pos hj])
  have hij : i ≠ j := by
    rintro rfl
    rw [hI, if_pos hj] at hIoi
    exact one_ne_zero hIoi
  have e1 := hleg' _ hi
  have e2 := hleg' _ hj
  rw [hout_s i, hIoi] at e1
  rw [hout_o j, hIsj] at e2
  exact hN.2 (s, i) (o, j) ⟨hso, hij⟩ ⟨by linarith, by linarith⟩

/-! ### The cube `n = 4` -/

/-- Permuting the index set is an automorphism. -/
def permIso (σ : Equiv.Perm (Fin n)) : crownGraph n ≃g crownGraph n where
  toEquiv := Equiv.prodCongr (Equiv.refl _) σ
  map_rel_iff' := by
    intro a b
    simp [σ.injective.ne_iff]

/-- Column code `3 D(0,i) + D(1,i)`. -/
def colCode (D : Fin 2 × Fin 4 → ℤ) (i : Fin 4) : ℕ := 3 * (D (0, i)).toNat + (D (1, i)).toNat

/-- Decode four column codes. -/
def decode (c : Fin 4 → ℕ) (v : Fin 2 × Fin 4) : ℤ :=
  if v.1 = 0 then ((c v.2 / 3 : ℕ) : ℤ) else ((c v.2 % 3 : ℕ) : ℤ)

/-- The certificate condition for one column-code vector on `Cr_8`. -/
def CubeGood (c : Fin 4 → ℕ) : Prop :=
  deg (decode c) = 5 →
    (∀ a b, (crownGraph 4).Adj a b → ¬ (2 ≤ decode c a ∧ 2 ≤ decode c b)) →
    (∀ v, v ∉ (pruneStep (crownGraph 4) (decode c - (pt (0, 0) + pt (0, 2))))^[8] univ) ∨
    (∀ v, v ∉ (pruneStep (crownGraph 4) (decode c - (pt (0, 0) + pt (1, 2))))^[8] univ)

instance (c : Fin 4 → ℕ) : Decidable (CubeGood c) := by delta CubeGood; infer_instance

/-- Kernel computation over all column codes below 9. -/
theorem cube_table_bool : ((List.range 9).all fun c0 => (List.range 9).all fun c1 =>
    (List.range 9).all fun c2 => (List.range 9).all fun c3 =>
      decide (c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → CubeGood ![c0, c1, c2, c3])) = true := by
  decide +kernel

/-- Every sorted normalized degree-5 divisor on `Cr_8` has a two-chip debt `(0,0) + (0,2)` or
`(0,0) + (1,2)` that pruning eliminates. -/
theorem cube_table : ∀ c0 : ℕ, c0 < 9 → ∀ c1 : ℕ, c1 < 9 → ∀ c2 : ℕ, c2 < 9 →
    ∀ c3 : ℕ, c3 < 9 → c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → CubeGood ![c0, c1, c2, c3] := by
  have h := cube_table_bool
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

theorem not_rank_two_cube {D : Fin 2 × Fin 4 → ℤ} (hD : IsEffective D) (hdeg : deg D = 5)
    (hN : IsNormalized 4 D) : ¬ HasRankGe (crownGraph 4) D 2 := by
  intro hr
  have e4 : ((4 : ℕ) : ℤ) - 2 = 2 := by norm_num
  set σ := Tuple.sort (colCode D)
  set D'' := D ∘ permIso σ with hD''
  have hr'' : HasRankGe (crownGraph 4) D'' 2 := hr.comp_iso _ (permIso σ)
  have hval : ∀ v, 0 ≤ D'' v ∧ D'' v ≤ 2 := fun v =>
    ⟨hD _, by have := hN.1 (permIso σ v); rw [e4] at this; exact this⟩
  have hmono : Monotone (colCode D ∘ σ) := Tuple.monotone_sort _
  have hcol : ∀ i, colCode D (σ i) = colCode D'' i := fun i => rfl
  have hvec : ![colCode D'' 0, colCode D'' 1, colCode D'' 2, colCode D'' 3] = colCode D'' := by
    ext i; fin_cases i <;> rfl
  have hdec : decode (colCode D'') = D'' := by
    ext ⟨s, i⟩
    have h0 := hval (0, i)
    have h1 := hval (1, i)
    have e0 := Int.toNat_of_nonneg h0.1
    have e1 := Int.toNat_of_nonneg h1.1
    simp only [decode, colCode]
    generalize (D'' (0, i)).toNat = x at e0 ⊢
    generalize (D'' (1, i)).toNat = y at e1 ⊢
    rcases fin2_cases s with rfl | rfl <;> simp <;> omega
  have hlt : ∀ i, colCode D'' i < 9 := fun i => by
    have h0 := hval (0, i)
    have h1 := hval (1, i)
    have e0 := Int.toNat_of_nonneg h0.1
    have e1 := Int.toNat_of_nonneg h1.1
    simp only [colCode]; omega
  have hle : ∀ i j : Fin 4, i ≤ j → colCode D'' i ≤ colCode D'' j := fun i j hij => by
    rw [← hcol, ← hcol]; exact hmono hij
  have hdeg'' : deg D'' = 5 := by rw [hD'', deg_comp_iso]; exact hdeg
  have hadj : ∀ a b, (crownGraph 4).Adj a b → ¬ (2 ≤ D'' a ∧ 2 ≤ D'' b) := by
    intro a b hab
    have := hN.2 (permIso σ a) (permIso σ b) ((permIso σ).map_adj_iff.2 hab)
    rw [e4] at this
    exact this
  have key := cube_table _ (hlt 0) _ (hlt 1) _ (hlt 2) _ (hlt 3) (hle 0 1 (by decide))
    (hle 1 2 (by decide)) (hle 2 3 (by decide)) (by rw [hvec, hdec]; exact hdeg'')
    (by rw [hvec, hdec]; exact hadj)
  rw [hvec, hdec] at key
  rcases key with h | h
  · exact not_linEquiv_eff_of_prune _ 8 h
      (hr'' _ (isEffective_pt_add_pt _ _) (by exact_mod_cast deg_pt_add_pt ((0, 0) : Fin 2 × Fin 4) (0, 2)))
  · exact not_linEquiv_eff_of_prune _ 8 h
      (hr'' _ (isEffective_pt_add_pt _ _) (by exact_mod_cast deg_pt_add_pt ((0, 0) : Fin 2 × Fin 4) (1, 2)))

/-! ### Main theorems -/

/-- No effective divisor of degree `2n - 3` has rank `≥ 2` (`n ≥ 4`). -/
theorem not_rank_two_deg (hn : 4 ≤ n) {D : Fin 2 × Fin n → ℤ} (hD : IsEffective D)
    (hdeg : deg D = 2 * n - 3) : ¬ HasRankGe (crownGraph n) D 2 := by
  intro hr
  obtain ⟨D', hl, hD', hdeg', hN⟩ := exists_normalized_equiv hn hD (by omega)
  have hr' := hr.of_linEquiv _ hl
  rcases eq_or_lt_of_le hn with rfl | h5
  · exact not_rank_two_cube hD' (by rw [hdeg', hdeg]; norm_num) hN hr'
  · exact not_rank_two_of_normalized h5 hD' (by rw [hdeg', hdeg]) hN hr'

theorem gon2_crown_ge_of_four_le (hn : 4 ≤ n) : 2 * n - 2 ≤ gon2 (crownGraph n) := by
  refine le_csInf ⟨_, mem_gon2_set_crownA (by omega)⟩ ?_
  rintro d ⟨D, hD, hdeg, hr⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d + k + 3 = 2 * n := ⟨2 * n - 3 - d, by omega⟩
  have hk' : (d : ℤ) + k + 3 = 2 * n := by exact_mod_cast hk
  obtain v : Fin 2 × Fin n := (0, ⟨0, by omega⟩)
  have hP : IsEffective fun w => (k : ℤ) * pt v w :=
    fun w => mul_nonneg (by positivity) (pt_nonneg v w)
  have hdegP : deg (D + fun w => (k : ℤ) * pt v w) = 2 * n - 3 := by
    rw [deg_add, hdeg]
    have h1 : deg (fun w => (k : ℤ) * pt v w) = k := by
      rw [deg, ← Finset.mul_sum]
      have := deg_pt v
      rw [deg] at this
      rw [this, mul_one]
    rw [h1]
    linarith
  exact not_rank_two_deg hn (fun w => add_nonneg (hD w) (hP w)) hdegP (hr.mono _ hP)

theorem gon2_crown_ge_of_five_le (hn : 5 ≤ n) : 2 * n - 2 ≤ gon2 (crownGraph n) :=
  gon2_crown_ge_of_four_le (by omega)

theorem gon2_crown_four : gon2 (crownGraph 4) = 6 :=
  le_antisymm (gon2_crown_le (n := 4) (by norm_num)) (gon2_crown_ge_of_four_le (n := 4) (by norm_num))

/-- **Main theorem.** `gon₂(Cr_{2n}) = 2n - 2` for all `n ≥ 4`. -/
theorem gon2_crown_eq (hn : 4 ≤ n) : gon2 (crownGraph n) = 2 * n - 2 :=
  le_antisymm (gon2_crown_le (by omega)) (gon2_crown_ge_of_four_le hn)

/-- The paper's bound `|V| - α₂` is attained for `n ≥ 4`. -/
theorem gon2_crown_eq_bound (hn : 4 ≤ n) :
    gon2 (crownGraph n) = 2 * n - alpha2 (crownGraph n) := by
  rw [gon2_crown_eq hn, alpha2_crown_eq_two (by omega)]

/-! ### The exception `n = 3` -/

/-- One chip on each vertex of side `0`. -/
def crownD3 : Fin 2 × Fin 3 → ℤ := fun v => if v.1 = 0 then 1 else 0

/-- Firing vectors for `crownD3` minus a two-chip debt, indexed by `6 * enc3 x + enc3 y`. -/
def table3 : List (List ℤ) :=
  [[0,2,2,2,1,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,1,0,1,1],[0,1,1,1,0,0],[0,1,1,1,0,0],
   [0,0,0,0,0,0],[2,0,2,1,2,1],[0,0,0,0,0,0],[1,0,1,0,1,0],[1,1,1,1,0,1],[1,0,1,0,1,0],
   [0,0,0,0,0,0],[0,0,0,0,0,0],[2,2,0,1,1,2],[1,1,0,0,0,1],[1,1,0,0,0,1],[1,1,1,1,1,0],
   [1,1,1,0,1,1],[1,0,1,0,1,0],[1,1,0,0,0,1],[1,1,1,0,1,1],[1,1,0,0,0,1],[1,0,1,0,1,0],
   [0,1,1,1,0,0],[1,1,1,1,0,1],[1,1,0,0,0,1],[1,1,0,0,0,1],[1,1,1,1,0,1],[0,1,1,1,0,0],
   [0,1,1,1,0,0],[1,0,1,0,1,0],[1,1,1,1,1,0],[1,0,1,0,1,0],[0,1,1,1,0,0],[1,1,1,1,1,0]]

/-- Index `3s + i` of a vertex of `Cr_6`. -/
def enc3 (v : Fin 2 × Fin 3) : ℕ := 3 * v.1.val + v.2.val

/-- The firing vector for the debt `x + y`. -/
def fire3 (x y v : Fin 2 × Fin 3) : ℤ := (table3.getD (6 * enc3 x + enc3 y) []).getD (enc3 v) 0

theorem crownD3_check : ∀ x y v : Fin 2 × Fin 3,
    0 ≤ crownD3 v - pt x v - pt y v - laplacian (crownGraph 3) (fire3 x y) v := by
  have h : ∀ x y v : Fin 2 × Fin 3, 0 ≤ crownD3 v - pt x v - pt y v -
      ∑ u, (if (crownGraph 3).Adj v u then fire3 x y v - fire3 x y u else 0) := by
    decide +kernel
  intro x y v
  rw [laplacian_eq]
  exact h x y v

theorem crownD3_rank : HasRankGe (crownGraph 3) crownD3 2 :=
  hasRankGe_two_of _ fun x y => ⟨fire3 x y, crownD3_check x y⟩

theorem prune_three :
    ∀ v, v ∉ (pruneStep (crownGraph 3) (pt (1, 1) - pt (0, 0)))^[6] univ := by
  decide +kernel

theorem mem_gon2_set_three :
    3 ∈ {d : ℕ | ∃ D : Divisor (Fin 2 × Fin 3), IsEffective D ∧ deg D = d ∧
      HasRankGe (crownGraph 3) D 2} :=
  ⟨crownD3, fun v => by unfold crownD3; split_ifs <;> norm_num, by decide +kernel,
    crownD3_rank⟩

/-- `gon₂(Cr_6) = 3 < 4 = 2·3 - 2`: the conjecture fails for `n = 3`. -/
theorem gon2_crown_three : gon2 (crownGraph 3) = 3 := by
  apply le_antisymm (Nat.sInf_le mem_gon2_set_three)
  refine le_csInf ⟨3, mem_gon2_set_three⟩ ?_
  rintro d ⟨D, hD, hdeg, hr⟩
  have h2 := two_le_deg_of_hasRankGe _ hr
  by_contra hlt
  have hd : deg D = 2 := by omega
  obtain ⟨F1, ⟨f, hf⟩, hF1⟩ := hr _ (isEffective_pt_add_pt (0, 0) (0, 0))
    (by exact_mod_cast deg_pt_add_pt ((0, 0) : Fin 2 × Fin 3) (0, 0))
  obtain ⟨F2, ⟨g, hg⟩, hF2⟩ := hr _ (isEffective_pt_add_pt (0, 0) (1, 1))
    (by exact_mod_cast deg_pt_add_pt ((0, 0) : Fin 2 × Fin 3) (1, 1))
  have z1 := eq_zero_of_deg_zero hF1 (by
    rw [deg_of_linEquiv _ ⟨f, hf⟩, deg_sub, deg_pt_add_pt, hd]; norm_num)
  have z2 := eq_zero_of_deg_zero hF2 (by
    rw [deg_of_linEquiv _ ⟨g, hg⟩, deg_sub, deg_pt_add_pt, hd]; norm_num)
  refine not_linEquiv_eff_of_prune (crownGraph 3) 6 prune_three
    ⟨0, ⟨f - g, fun v => ?_⟩, fun v => le_refl _⟩
  have e1 := hf v
  have e2 := hg v
  rw [z1] at e1
  rw [z2] at e2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
  rw [laplacian_sub]
  linarith

theorem gon2_crown_three_lt : gon2 (crownGraph 3) < 2 * 3 - 2 := by
  rw [gon2_crown_three]; norm_num


end CenekCrownSecondGonality
