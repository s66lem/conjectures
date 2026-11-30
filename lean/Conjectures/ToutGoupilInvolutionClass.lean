import Mathlib

/-!
# Tout–Goupil–Al-Ayyoub Conjecture 4.1

O. Tout, A. Goupil, I. Al-Ayyoub, *Explicit expression for the product of the classes of
fixed-point free involutions*, Discrete Math. Lett. **16** (2025) 100–107,
doi:10.47443/dml.2025.140, Conjecture 4.1 (eq. (14), p. 107).

For `λ = (1^a, 2^{2b}) ⊢ a + 4b` the diagonal structure coefficient `c^λ_{λλ}` is, by eq. (4),
the number of `p` of cycle type `λ` such that `p⁻¹ σ` has cycle type `λ`, for a fixed `σ` of
type `λ`. We prove the exact value
`c^λ_{λλ} = ∑_{r ≤ min(b, ⌊a/2⌋)} (2b-1)‼ 2^{b-r} C(a,2r) C(b,r) C(2r,r)`
for all `a, b`, and deduce that the conjectured value (14) is correct exactly when
`a ≤ 7 ∨ b ≤ 3`; the smallest counterexample is `(a, b) = (8, 4)`.

The count works on `Fin a ⊕ (Fin (2b) × Bool)` with `σ` = identity on `Fin a` and the flip of
the `Bool` coordinate. Involutions commuting with `σ` are exactly the maps
`liftPerm q π E : inl x ↦ inl (q x), inr (j, t) ↦ inr (π j, t xor [j ∈ E])` with `q`, `π`
involutions and `E` a `π`-invariant set.
-/

open Equiv Finset

namespace ToutGoupilInvolutionClass

section General

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Number of fixed points of a permutation. -/
def fixCard (p : Perm α) : ℕ := #(univ.filter fun x => p x = x)

/-- `p` has cycle type `(1^a, 2^{2b})`: an involution with `a` fixed points and `4b` moved
points. -/
def IsInvolutionClass (a b : ℕ) (p : Perm α) : Prop :=
  p * p = 1 ∧ (univ.filter fun x => p x = x).card = a ∧
    (univ.filter fun x => p x ≠ x).card = 4 * b

instance (a b : ℕ) : DecidablePred (IsInvolutionClass (α := α) a b) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The structure coefficient of eq. (4) at a given `σ`. -/
def coeffAt (a b : ℕ) (σ : Perm α) : ℕ :=
  #(univ.filter fun p : Perm α => IsInvolutionClass a b p ∧ IsInvolutionClass a b (p⁻¹ * σ))

/-- For involutions, `(pσ)² = 1` iff `p` and `σ` commute. -/
theorem involution_prod_comm {G : Type*} [Group G] {p σ : G} (hp : p * p = 1)
    (hσ : σ * σ = 1) : (p * σ) * (p * σ) = 1 ↔ p * σ = σ * p := by
  have hp' : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp
  have hσ' : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  constructor
  · intro h
    have h1 := inv_eq_of_mul_eq_one_right h
    rw [mul_inv_rev, hp', hσ'] at h1
    exact h1.symm
  · intro h
    rw [show p * σ * (p * σ) = p * (σ * p) * σ by simp only [mul_assoc], ← h,
      show p * (p * σ) * σ = (p * p) * (σ * σ) by simp only [mul_assoc], hp, hσ, one_mul]

omit [Fintype α] [DecidableEq α] in
theorem apply_apply_of_mul_self {p : Perm α} (h : p * p = 1) (x : α) : p (p x) = x := by
  rw [← Perm.mul_apply, h, Perm.one_apply]

theorem fixCard_add_moved (p : Perm α) :
    fixCard p + #(univ.filter fun x => p x ≠ x) = Fintype.card α := by
  unfold fixCard
  simpa using card_filter_add_card_filter_not (s := univ) (fun x => p x = x)

theorem isInvolutionClass_iff_of_card {a b : ℕ} (h : Fintype.card α = a + 4 * b) (p : Perm α) :
    IsInvolutionClass a b p ↔ p * p = 1 ∧ fixCard p = a := by
  have hc := fixCard_add_moved p
  unfold fixCard at hc
  unfold IsInvolutionClass fixCard
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, by omega⟩

theorem IsInvolutionClass.card_eq {a b : ℕ} {p : Perm α} (h : IsInvolutionClass a b p) :
    Fintype.card α = a + 4 * b := by
  have hc := fixCard_add_moved p
  unfold fixCard at hc
  obtain ⟨-, h2, h3⟩ := h
  omega

/-! ### Odd double factorials and involution counts -/

/-- `oddDoubleFact r = 1 · 3 · 5 ⋯ (2r - 1)`. -/
def oddDoubleFact (r : ℕ) : ℕ := ∏ k ∈ range r, (2 * k + 1)

theorem oddDoubleFact_pos (r : ℕ) : 0 < oddDoubleFact r :=
  prod_pos fun _ _ => by omega

theorem factorial_two_mul (r : ℕ) :
    (2 * r).factorial = 2 ^ r * r.factorial * oddDoubleFact r := by
  induction r with
  | zero => simp [oddDoubleFact]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, Nat.factorial_succ (2 * r + 1),
      Nat.factorial_succ (2 * r), ih, Nat.factorial_succ r]
    simp only [oddDoubleFact, prod_range_succ]
    ring

theorem oddDoubleFact_eq (r : ℕ) : oddDoubleFact r = Nat.doubleFactorial (2 * r - 1) := by
  induction r with
  | zero => simp [oddDoubleFact]
  | succ r ih =>
    have h : oddDoubleFact (r + 1) = oddDoubleFact r * (2 * r + 1) := prod_range_succ _ _
    rw [h, ih]
    rcases r with _ | r
    · rfl
    · rw [show 2 * (r + 1 + 1) - 1 = 2 * r + 1 + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
      ring

/-- `(2b)! / (2 · b!) = 2^{b-1} (2b-1)‼` for `b ≥ 1` (the prefactor of eq. (14)). -/
theorem two_mul_factorial_div (b : ℕ) (hb : 1 ≤ b) :
    (2 * b).factorial / (2 * b.factorial) = 2 ^ (b - 1) * oddDoubleFact b := by
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [factorial_two_mul, Nat.add_sub_cancel, pow_succ]
  ring

theorem prefactor_eq (b : ℕ) (hb : 1 ≤ b) :
    (2 * b).factorial / (2 * b.factorial) = 2 ^ (b - 1) * Nat.doubleFactorial (2 * b - 1) := by
  rw [two_mul_factorial_div b hb, oddDoubleFact_eq]

theorem mul_self_and_fixCard_iff (q : Perm α) (r : ℕ) :
    (q * q = 1 ∧ fixCard q + 2 * r = Fintype.card α) ↔
      q.cycleType = Multiset.replicate r 2 := by
  have hcard := fixCard_add_moved q
  have hsum : q.cycleType.sum = #(univ.filter fun x => q x ≠ x) := q.sum_cycleType
  have hsq : q * q = 1 ↔ ∀ k ∈ q.cycleType, k = 2 := by
    rw [← sq, ← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, Multiset.lcm_dvd]
    refine forall₂_congr fun k hk => ?_
    have h2 := Perm.two_le_of_mem_cycleType hk
    exact ⟨fun hd => le_antisymm (Nat.le_of_dvd two_pos hd) h2, fun h => h ▸ dvd_rfl⟩
  rw [hsq]
  constructor
  · rintro ⟨h2, hfix⟩
    obtain ⟨k, hk⟩ : ∃ k, q.cycleType = Multiset.replicate k 2 :=
      ⟨_, Multiset.eq_replicate_card.mpr h2⟩
    rw [hk, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hk]
    congr 1
    omega
  · intro h
    refine ⟨fun k hk => Multiset.eq_of_mem_replicate (h ▸ hk), ?_⟩
    rw [h, Multiset.sum_replicate, smul_eq_mul] at hsum
    omega

/-- The number of involutions of an `n`-set with exactly `r` transpositions
(`n - 2r` fixed points) is `C(n, 2r) (2r - 1)‼`. -/
theorem involution_count (r : ℕ) :
    #(univ.filter fun q : Perm α => q * q = 1 ∧ fixCard q + 2 * r = Fintype.card α) =
      (Fintype.card α).choose (2 * r) * oddDoubleFact r := by
  rw [Finset.filter_congr (fun q _ => mul_self_and_fixCard_iff q r), Perm.card_of_cycleType]
  have hc : ∀ x ∈ Multiset.replicate r 2, 2 ≤ x := fun x hx =>
    (Multiset.eq_of_mem_replicate hx).ge
  have hs : (Multiset.replicate r 2).sum = 2 * r := by
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hp : (Multiset.replicate r 2).prod = 2 ^ r := Multiset.prod_replicate r 2
  have hf : ∏ n ∈ (Multiset.replicate r 2).toFinset,
      ((Multiset.replicate r 2).count n).factorial = r.factorial := by
    rw [Finset.prod_subset (s₂ := {2}) ?_ ?_, prod_singleton, Multiset.count_replicate_self]
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [mem_singleton]
      exact Multiset.eq_of_mem_replicate hx
    · intro x _ hx
      rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hx
      rw [hx]
      rfl
  rw [hs, hp, hf]
  by_cases hle : 2 * r ≤ Fintype.card α
  · rw [if_pos ⟨hle, hc⟩]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    have h1 := Nat.choose_mul_factorial_mul_factorial hle
    rw [factorial_two_mul] at h1
    rw [← h1]
    ring
  · rw [if_neg (fun h => hle h.1), Nat.choose_eq_zero_of_lt (by omega), zero_mul]

theorem involution_count_fin (n r : ℕ) :
    #(univ.filter fun q : Perm (Fin n) => q * q = 1 ∧ fixCard q + 2 * r = n) =
      n.choose (2 * r) * oddDoubleFact r := by
  simpa only [Fintype.card_fin] using involution_count (α := Fin n) r

/-! ### Transport along equivalences -/

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem permCongr_one' (e : α ≃ β) : e.permCongr (1 : Perm α) = 1 :=
  Equiv.permCongr_refl e

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem permCongr_inv' (e : α ≃ β) (p : Perm α) : (e.permCongr p)⁻¹ = e.permCongr p⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← Equiv.permCongr_mul, mul_inv_cancel, permCongr_one'])

omit [Fintype α] [DecidableEq α] in
theorem permCongr_eq_conj (τ : Perm α) (σ : Perm α) : τ.permCongr σ = τ * σ * τ⁻¹ := by
  ext x
  simp [Perm.mul_apply, Perm.inv_def]

theorem isInvolutionClass_permCongr {a b : ℕ} (e : α ≃ β) (p : Perm α) :
    IsInvolutionClass a b (e.permCongr p) ↔ IsInvolutionClass a b p := by
  have h1 : e.permCongr p * e.permCongr p = 1 ↔ p * p = 1 := by
    rw [← Equiv.permCongr_mul, ← permCongr_one' e, (e.permCongr).injective.eq_iff]
  have h2 : (univ.filter fun y => e.permCongr p y = y).card =
      (univ.filter fun x => p x = x).card :=
    card_equiv e.symm fun y => by simp [← Equiv.eq_symm_apply]
  have h3 : (univ.filter fun y => e.permCongr p y ≠ y).card =
      (univ.filter fun x => p x ≠ x).card :=
    card_equiv e.symm fun y => by simp [← Equiv.eq_symm_apply]
  unfold IsInvolutionClass
  rw [h1, h2, h3]

theorem coeffAt_permCongr {a b : ℕ} (e : α ≃ β) (σ : Perm α) :
    coeffAt a b (e.permCongr σ) = coeffAt a b σ := by
  unfold coeffAt
  symm
  apply card_equiv e.permCongr
  intro p
  simp only [mem_filter, mem_univ, true_and]
  rw [permCongr_inv', ← Equiv.permCongr_mul, isInvolutionClass_permCongr,
    isInvolutionClass_permCongr]

theorem coeffAt_conj {a b : ℕ} (τ σ : Perm α) : coeffAt a b (τ * σ * τ⁻¹) = coeffAt a b σ := by
  rw [← permCongr_eq_conj, coeffAt_permCongr]

theorem isInvolutionClass_iff_cycleType {a b : ℕ} (h : Fintype.card α = a + 4 * b)
    (p : Perm α) : IsInvolutionClass a b p ↔ p.cycleType = Multiset.replicate (2 * b) 2 := by
  rw [isInvolutionClass_iff_of_card h, ← mul_self_and_fixCard_iff, h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

end General

/-! ### The block decomposition -/

section Block

variable {a n : ℕ}

/-- `(j, t) ↦ (π j, t xor [j ∈ E])`. -/
def blockPerm (π : Perm (Fin n)) (E : Finset (Fin n)) : Perm (Fin n × Bool) where
  toFun x := (π x.1, xor x.2 (decide (x.1 ∈ E)))
  invFun y := (π⁻¹ y.1, xor y.2 (decide (π⁻¹ y.1 ∈ E)))
  left_inv x := by
    obtain ⟨j, t⟩ := x
    simp
  right_inv y := by
    obtain ⟨k, t⟩ := y
    simp

/-- The permutations of `Fin a ⊕ (Fin n × Bool)` commuting with `sigma0`. -/
def liftPerm (q : Perm (Fin a)) (π : Perm (Fin n)) (E : Finset (Fin n)) :
    Perm (Fin a ⊕ (Fin n × Bool)) :=
  Perm.sumCongr q (blockPerm π E)

@[simp] theorem liftPerm_inl (q : Perm (Fin a)) (π : Perm (Fin n)) (E : Finset (Fin n))
    (x : Fin a) : liftPerm q π E (Sum.inl x) = Sum.inl (q x) := rfl

@[simp] theorem liftPerm_inr (q : Perm (Fin a)) (π : Perm (Fin n)) (E : Finset (Fin n))
    (y : Fin n × Bool) :
    liftPerm q π E (Sum.inr y) = Sum.inr (π y.1, xor y.2 (decide (y.1 ∈ E))) := rfl

/-- The model involution of type `(1^a, 2^{n/2})`: fixes `Fin a`, flips the `Bool` coordinate. -/
def sigma0 (a n : ℕ) : Perm (Fin a ⊕ (Fin n × Bool)) := liftPerm 1 1 univ

theorem liftPerm_mul_sigma0 (q : Perm (Fin a)) (π : Perm (Fin n)) (E : Finset (Fin n)) :
    liftPerm q π E * sigma0 a n = liftPerm q π Eᶜ := by
  ext x
  rcases x with x | ⟨j, t⟩
  · simp [sigma0, Perm.mul_apply]
  · cases t <;> by_cases h : j ∈ E <;> simp [sigma0, Perm.mul_apply, h]

theorem liftPerm_mul_self_iff {q : Perm (Fin a)} {π : Perm (Fin n)} {E : Finset (Fin n)} :
    liftPerm q π E * liftPerm q π E = 1 ↔
      q * q = 1 ∧ π * π = 1 ∧ ∀ j, (π j ∈ E ↔ j ∈ E) := by
  constructor
  · intro h
    have hx : ∀ x, liftPerm q π E (liftPerm q π E x) = x := fun x => by
      rw [← Perm.mul_apply, h, Perm.one_apply]
    refine ⟨Perm.ext fun x => ?_, Perm.ext fun j => ?_, fun j => ?_⟩
    · simpa [Perm.mul_apply] using hx (Sum.inl x)
    · have h1 := hx (Sum.inr (j, false))
      simp only [liftPerm_inr, Sum.inr.injEq, Prod.mk.injEq] at h1
      simpa [Perm.mul_apply] using h1.1
    · have h1 := hx (Sum.inr (j, false))
      by_cases h2 : j ∈ E <;> by_cases h3 : π j ∈ E <;> simp [h2, h3] at h1 ⊢
  · rintro ⟨hq, hπ, hE⟩
    ext x
    rcases x with x | ⟨j, t⟩
    · simp [Perm.mul_apply, apply_apply_of_mul_self hq]
    · cases t <;> by_cases h2 : j ∈ E <;>
        simp [Perm.mul_apply, apply_apply_of_mul_self hπ, hE j, h2]

theorem liftPerm_injective :
    Function.Injective
      (fun x : Perm (Fin a) × Perm (Fin n) × Finset (Fin n) => liftPerm x.1 x.2.1 x.2.2) := by
  rintro ⟨q, π, E⟩ ⟨q', π', E'⟩ h
  have hx : ∀ x, liftPerm q π E x = liftPerm q' π' E' x := fun x =>
    congrArg (fun f : Perm (Fin a ⊕ (Fin n × Bool)) => f x) h
  have key : ∀ j, π j = π' j ∧ (j ∈ E ↔ j ∈ E') := fun j => by
    simpa using hx (Sum.inr (j, false))
  refine Prod.ext (Perm.ext fun x => ?_) (Prod.ext (Perm.ext fun j => (key j).1)
    (Finset.ext fun j => (key j).2))
  simpa using hx (Sum.inl x)

theorem exists_liftPerm_of_commute (p : Perm (Fin a ⊕ (Fin n × Bool)))
    (h : p * sigma0 a n = sigma0 a n * p) : ∃ q π E, p = liftPerm q π E := by
  have hc : ∀ x, p (sigma0 a n x) = sigma0 a n (p x) := fun x => by
    rw [← Perm.mul_apply, h, Perm.mul_apply]
  have hmaps : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨x, rfl⟩
    have h1 := hc (Sum.inl x)
    simp only [sigma0, liftPerm_inl, Perm.one_apply] at h1
    rcases hpx : p (Sum.inl x) with y | ⟨j, t⟩
    · exact ⟨y, rfl⟩
    · rw [hpx] at h1
      cases t <;> simp at h1
  obtain ⟨⟨q, w⟩, hqw⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  rw [Perm.sumCongrHom_apply] at hqw
  subst hqw
  have hw : ∀ j, w (j, true) = ((w (j, false)).1, !(w (j, false)).2) := fun j => by
    simpa [sigma0] using hc (Sum.inr (j, false))
  have hinj : Function.Injective fun j => (w (j, false)).1 := by
    intro j k hjk
    simp only at hjk
    rcases hj : w (j, false) with ⟨j1, c⟩
    rcases hk : w (k, false) with ⟨k1, d⟩
    rw [hj, hk] at hjk
    simp only at hjk
    subst hjk
    have hwk := hw k
    rw [hk] at hwk
    by_cases hcd : c = d
    · subst hcd
      simpa using w.injective (hj.trans hk.symm)
    · have h1 : w (k, true) = w (j, false) := by
        rw [hwk, hj, Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        cases c <;> cases d <;> simp at hcd ⊢
      simpa using w.injective h1
  refine ⟨q, Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),
    univ.filter fun j => (w (j, false)).2 = true, ?_⟩
  ext x
  rcases x with x | ⟨j, t⟩
  · rfl
  · cases t
    · simp
    · simp [hw]

theorem fixCard_liftPerm (q : Perm (Fin a)) (π : Perm (Fin n)) (E : Finset (Fin n)) :
    fixCard (liftPerm q π E) = fixCard q + 2 * #(univ.filter fun j => π j = j ∧ j ∉ E) := by
  unfold fixCard
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
    mul_sum]
  congr 1
  · simp
  · refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    by_cases h1 : π j = j <;> by_cases h2 : j ∈ E <;> simp [h1, h2]

theorem sigma0_mul_self : sigma0 a n * sigma0 a n = 1 :=
  liftPerm_mul_self_iff.mpr ⟨by simp, by simp, by simp⟩

theorem card_alpha0 (a b : ℕ) : Fintype.card (Fin a ⊕ (Fin (2 * b) × Bool)) = a + 4 * b := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem sigma0_isInvolutionClass (a b : ℕ) : IsInvolutionClass a b (sigma0 a (2 * b)) := by
  rw [isInvolutionClass_iff_of_card (card_alpha0 a b)]
  refine ⟨sigma0_mul_self, ?_⟩
  rw [sigma0, fixCard_liftPerm]
  simp [fixCard]

/-! ### Counting the data `(q, π, E)` -/

/-- Fixed points of `π` outside `E`. -/
def uCount (π : Perm (Fin n)) (E : Finset (Fin n)) : ℕ := #(univ.filter fun j => π j = j ∧ j ∉ E)

/-- Fixed points of `π` inside `E`. -/
def vCount (π : Perm (Fin n)) (E : Finset (Fin n)) : ℕ := #(univ.filter fun j => π j = j ∧ j ∈ E)

theorem uCount_compl (π : Perm (Fin n)) (E : Finset (Fin n)) : uCount π Eᶜ = vCount π E := by
  simp [uCount, vCount]

theorem uCount_add_vCount (π : Perm (Fin n)) (E : Finset (Fin n)) :
    uCount π E + vCount π E = fixCard π := by
  have h := card_filter_add_card_filter_not (s := univ.filter fun j => π j = j) (fun j => j ∈ E)
  rw [filter_filter, filter_filter] at h
  unfold uCount vCount fixCard
  omega

theorem vCount_eq (π : Perm (Fin n)) (E : Finset (Fin n)) :
    vCount π E = #(E.filter fun j => π j = j) := by
  unfold vCount
  congr 1
  ext j
  simp [and_comm]

/-- Admissible data `(q, π, E)`. -/
def dataSet (a n : ℕ) : Finset (Perm (Fin a) × Perm (Fin n) × Finset (Fin n)) :=
  univ.filter fun x => x.1 * x.1 = 1 ∧ x.2.1 * x.2.1 = 1 ∧ (∀ j, x.2.1 j ∈ x.2.2 ↔ j ∈ x.2.2) ∧
    fixCard x.1 + 2 * uCount x.2.1 x.2.2 = a ∧ fixCard x.1 + 2 * vCount x.2.1 x.2.2 = a

theorem coeffAt_sigma0 (a b : ℕ) : coeffAt a b (sigma0 a (2 * b)) = #(dataSet a (2 * b)) := by
  unfold coeffAt
  rw [← card_image_of_injective _ liftPerm_injective]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_image, dataSet, Prod.exists,
    isInvolutionClass_iff_of_card (card_alpha0 a b)]
  constructor
  · rintro ⟨⟨hp, hfp⟩, hσ, hfσ⟩
    have hinv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp
    rw [hinv] at hσ hfσ
    have hcomm := (involution_prod_comm hp sigma0_mul_self).mp hσ
    obtain ⟨q, π, E, rfl⟩ := exists_liftPerm_of_commute p hcomm
    obtain ⟨hq, hπ, hE⟩ := liftPerm_mul_self_iff.mp hp
    rw [liftPerm_mul_sigma0, fixCard_liftPerm] at hfσ
    rw [fixCard_liftPerm] at hfp
    exact ⟨q, π, E, ⟨hq, hπ, hE, hfp, by rwa [← uCount_compl]⟩, rfl⟩
  · rintro ⟨q, π, E, ⟨hq, hπ, hE, hu, hv⟩, rfl⟩
    have hp := liftPerm_mul_self_iff.mpr ⟨hq, hπ, hE⟩
    rw [inv_eq_of_mul_eq_one_right hp, liftPerm_mul_sigma0, fixCard_liftPerm, fixCard_liftPerm]
    refine ⟨⟨hp, hu⟩, liftPerm_mul_self_iff.mpr ⟨hq, hπ, fun j => by simp [hE j]⟩, ?_⟩
    change fixCard q + 2 * uCount π Eᶜ = a
    rwa [uCount_compl]

/-- Involutions of `Fin a` with `r` transpositions. -/
def Qset (a r : ℕ) : Finset (Perm (Fin a)) := univ.filter fun q => q * q = 1 ∧ fixCard q + 2 * r = a

/-- Block data with `r` fixed blocks carrying the identity and `r` carrying the swap. -/
def Pset (n r : ℕ) : Finset (Perm (Fin n) × Finset (Fin n)) := univ.filter fun y =>
  y.1 * y.1 = 1 ∧ (∀ j, y.1 j ∈ y.2 ↔ j ∈ y.2) ∧ uCount y.1 y.2 = r ∧ vCount y.1 y.2 = r

theorem card_dataSet (a b : ℕ) :
    #(dataSet a (2 * b)) = ∑ r ∈ range (b + 1), #(Qset a r) * #(Pset (2 * b) r) := by
  rw [card_eq_sum_card_fiberwise (f := fun x => vCount x.2.1 x.2.2) (t := range (b + 1))]
  · refine sum_congr rfl fun r _ => ?_
    rw [← card_product]
    congr 1
    ext ⟨q, π, E⟩
    simp only [dataSet, Qset, Pset, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      exact ⟨⟨h1, by omega⟩, h2, h3, by omega, h6⟩
    · rintro ⟨⟨h1, h4⟩, h2, h3, h5, h6⟩
      exact ⟨⟨h1, h2, h3, by omega, by omega⟩, h6⟩
  · intro x hx
    rw [mem_coe, dataSet, mem_filter] at hx
    obtain ⟨-, -, -, -, h4, h5⟩ := hx
    rw [mem_coe, mem_range]
    change vCount x.2.1 x.2.2 < b + 1
    have h1 := uCount_add_vCount x.2.1 x.2.2
    have h2 : fixCard x.2.1 ≤ 2 * b := (card_filter_le _ _).trans (by simp)
    omega

theorem card_Qset (a r : ℕ) : #(Qset a r) = a.choose (2 * r) * oddDoubleFact r :=
  involution_count_fin a r

theorem two_mul_card_lt_add_fixCard (π : Perm (Fin n)) (hπ : π * π = 1) :
    2 * #(univ.filter fun j : Fin n => j < π j) + fixCard π = n := by
  have hpp := apply_apply_of_mul_self hπ
  have hmov := fixCard_add_moved π
  rw [Fintype.card_fin] at hmov
  have hsplit : (univ.filter fun x => π x ≠ x) =
      (univ.filter fun j : Fin n => j < π j) ∪ (univ.filter fun j : Fin n => j < π j).image π := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr ⟨π j, by rwa [hpp], hpp j⟩
      · exact Or.inl h
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact h.ne'
      · rw [hpp]
        exact hk.ne
  have hdisj : Disjoint (univ.filter fun j : Fin n => j < π j)
      ((univ.filter fun j : Fin n => j < π j).image π) := by
    rw [disjoint_left]
    intro j hj hj'
    simp only [mem_filter, mem_univ, true_and, mem_image] at hj hj'
    obtain ⟨k, hk, rfl⟩ := hj'
    rw [hpp] at hj
    exact lt_asymm hk hj
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ π.injective] at hmov
  omega

/-- For an involution `π` with `2r` fixed points, the `π`-invariant sets meeting the fixed set
in exactly `r` points are counted by `C(2r, r) 2^{#{j < π j}}`. -/
theorem card_invariant (π : Perm (Fin n)) (hπ : π * π = 1) (r : ℕ) (hfix : fixCard π = 2 * r) :
    #(univ.filter fun E : Finset (Fin n) =>
        (∀ j, π j ∈ E ↔ j ∈ E) ∧ uCount π E = r ∧ vCount π E = r) =
      (2 * r).choose r * 2 ^ #(univ.filter fun j : Fin n => j < π j) := by
  have hpp := apply_apply_of_mul_self hπ
  set Fx := univ.filter fun j : Fin n => π j = j with hFx
  set M := univ.filter fun j : Fin n => j < π j with hM
  have hFxc : #Fx = 2 * r := hfix
  have himg : ∀ (B : Finset (Fin n)) (y : Fin n), y ∈ B.image π ↔ π y ∈ B := by
    intro B y
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [hpp]
    · intro h
      exact ⟨π y, h, hpp y⟩
  have hWfix : ∀ A B : Finset (Fin n), A ⊆ Fx → B ⊆ M →
      (A ∪ B ∪ B.image π).filter (fun j => π j = j) = A := by
    intro A B hA hB
    ext j
    simp only [mem_filter, mem_union, himg]
    constructor
    · rintro ⟨(hj | hj) | hj, he⟩
      · exact hj
      · have := hB hj
        simp only [hM, mem_filter, mem_univ, true_and, he] at this
        exact absurd this (lt_irrefl _)
      · have := hB hj
        simp only [hM, mem_filter, mem_univ, true_and, he] at this
        exact absurd this (lt_irrefl _)
    · intro hj
      have := hA hj
      simp only [hFx, mem_filter, mem_univ, true_and] at this
      exact ⟨Or.inl (Or.inl hj), this⟩
  rw [← card_powerset M, ← hFxc, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun E => (E.filter fun j => π j = j, E.filter fun j => j < π j))
    (fun AB => AB.1 ∪ AB.2 ∪ AB.2.image π) ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_coe, mem_filter] at hE
    rw [mem_coe, mem_product, mem_powersetCard, mem_powerset]
    refine ⟨⟨fun j hj => ?_, by rw [← vCount_eq]; exact hE.2.2.2⟩, fun j hj => ?_⟩
    · simp only [mem_filter] at hj
      simp only [hFx, mem_filter, mem_univ, true_and]
      exact hj.2
    · simp only [mem_filter] at hj
      simp only [hM, mem_filter, mem_univ, true_and]
      exact hj.2
  · rintro ⟨A, B⟩ hAB
    rw [mem_coe, mem_product, mem_powersetCard, mem_powerset] at hAB
    dsimp only at hAB
    obtain ⟨⟨hA, hAc⟩, hB⟩ := hAB
    have hA' : ∀ x ∈ A, π x = x := fun x hx => by
      have := hA hx
      simp only [hFx, mem_filter, mem_univ, true_and] at this
      exact this
    have hB' : ∀ x ∈ B, x < π x := fun x hx => by
      have := hB hx
      simp only [hM, mem_filter, mem_univ, true_and] at this
      exact this
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun j => ?_, ?_, ?_⟩
    · have hAiff : π j ∈ A ↔ j ∈ A := ⟨fun h => by
        have e := hA' _ h
        rw [hpp] at e
        rwa [← e] at h, fun h => by rwa [hA' j h]⟩
      simp only [mem_union, himg, hpp, hAiff]
      tauto
    · have hsd : (univ.filter fun j => π j = j ∧ j ∉ A ∪ B ∪ B.image π) = Fx \ A := by
        ext j
        simp only [hFx, mem_filter, mem_univ, true_and, mem_union, himg, mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h => h2 (Or.inl (Or.inl h))⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rintro ((h | h) | h)
          · exact h2 h
          · have := hB' j h
            rw [h1] at this
            exact lt_irrefl _ this
          · have := hB' _ h
            rw [hpp, h1] at this
            exact lt_irrefl _ this
      unfold uCount
      rw [hsd, card_sdiff_of_subset hA, hFxc, hAc]
      omega
    · rw [vCount_eq, hWfix A B hA hB, hAc]
  · intro E hE
    rw [mem_coe, mem_filter] at hE
    ext j
    simp only [mem_union, mem_filter, himg, hpp, hE.2.1 j]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
    · intro hj
      rcases lt_trichotomy j (π j) with h | h | h
      · exact Or.inl (Or.inr ⟨hj, h⟩)
      · exact Or.inl (Or.inl ⟨hj, h.symm⟩)
      · exact Or.inr ⟨hj, h⟩
  · rintro ⟨A, B⟩ hAB
    rw [mem_coe, mem_product, mem_powersetCard, mem_powerset] at hAB
    dsimp only at hAB
    obtain ⟨⟨hA, -⟩, hB⟩ := hAB
    refine Prod.ext (hWfix A B hA hB) ?_
    ext j
    simp only [mem_filter, mem_union, himg]
    constructor
    · rintro ⟨(hj | hj) | hj, hlt⟩
      · have := hA hj
        simp only [hFx, mem_filter, mem_univ, true_and] at this
        rw [this] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact hj
      · have := hB hj
        simp only [hM, mem_filter, mem_univ, true_and, hpp] at this
        exact absurd hlt (lt_asymm this)
    · intro hj
      have := hB hj
      simp only [hM, mem_filter, mem_univ, true_and] at this
      exact ⟨Or.inl (Or.inr hj), this⟩

theorem card_filter_prod {A B : Type*} [Fintype A] [Fintype B] (c : A → B → Prop)
    [∀ x y, Decidable (c x y)] :
    #(univ.filter fun y : A × B => c y.1 y.2) = ∑ x, #(univ.filter fun y => c x y) := by
  simp only [card_filter]
  exact Fintype.sum_prod_type _

theorem card_Pset (b r : ℕ) (hr : r ≤ b) :
    #(Pset (2 * b) r) =
      (2 * b).choose (2 * (b - r)) * oddDoubleFact (b - r) * ((2 * r).choose r * 2 ^ (b - r)) := by
  have key : ∀ π : Perm (Fin (2 * b)),
      #(univ.filter fun E : Finset (Fin (2 * b)) =>
          π * π = 1 ∧ (∀ j, π j ∈ E ↔ j ∈ E) ∧ uCount π E = r ∧ vCount π E = r) =
        if π * π = 1 ∧ fixCard π + 2 * (b - r) = 2 * b then (2 * r).choose r * 2 ^ (b - r)
        else 0 := by
    intro π
    split_ifs with h
    · have hfix : fixCard π = 2 * r := by omega
      have hM := two_mul_card_lt_add_fixCard π h.1
      have hMc : #(univ.filter fun j : Fin (2 * b) => j < π j) = b - r := by omega
      rw [← hMc, ← card_invariant π h.1 r hfix]
      congr 1
      ext E
      simp [h.1]
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro E - ⟨h1, -, hu, hv⟩
      apply h
      have := uCount_add_vCount π E
      exact ⟨h1, by omega⟩
  have h1 : #(Pset (2 * b) r) = ∑ π : Perm (Fin (2 * b)),
      #(univ.filter fun E : Finset (Fin (2 * b)) =>
          π * π = 1 ∧ (∀ j, π j ∈ E ↔ j ∈ E) ∧ uCount π E = r ∧ vCount π E = r) :=
    card_filter_prod (fun (π : Perm (Fin (2 * b))) (E : Finset (Fin (2 * b))) =>
      π * π = 1 ∧ (∀ j, π j ∈ E ↔ j ∈ E) ∧ uCount π E = r ∧ vCount π E = r)
  rw [h1, sum_congr rfl fun π _ => key π, ← sum_filter, sum_const, smul_eq_mul,
    involution_count_fin]

theorem odd_choose_identity (b r : ℕ) (hr : r ≤ b) :
    oddDoubleFact r * (2 * b).choose (2 * (b - r)) * oddDoubleFact (b - r) =
      oddDoubleFact b * b.choose r := by
  have hpos : 0 < 2 ^ b * r.factorial * (b - r).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := factorial_two_mul r
  have h2 := factorial_two_mul (b - r)
  have h3 := factorial_two_mul b
  have h4 := Nat.choose_mul_factorial_mul_factorial (show 2 * (b - r) ≤ 2 * b by omega)
  have h5 := Nat.choose_mul_factorial_mul_factorial hr
  rw [show 2 * b - 2 * (b - r) = 2 * r by omega] at h4
  have hpow : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by
    rw [← pow_add]
    congr 1
    omega
  calc oddDoubleFact r * (2 * b).choose (2 * (b - r)) * oddDoubleFact (b - r) *
        (2 ^ b * r.factorial * (b - r).factorial)
      = (2 * b).choose (2 * (b - r)) * (2 ^ (b - r) * (b - r).factorial * oddDoubleFact (b - r)) *
          (2 ^ r * r.factorial * oddDoubleFact r) := by rw [hpow]; ring
    _ = (2 * b).factorial := by rw [← h1, ← h2, h4]
    _ = oddDoubleFact b * b.choose r * (2 ^ b * r.factorial * (b - r).factorial) := by
        rw [h3, ← h5]
        ring

theorem card_dataSet_formula (a b : ℕ) :
    #(dataSet a (2 * b)) = ∑ r ∈ range (b + 1),
      oddDoubleFact b * 2 ^ (b - r) * (a.choose (2 * r) * b.choose r * (2 * r).choose r) := by
  rw [card_dataSet]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [card_Qset, card_Pset b r hr']
  calc a.choose (2 * r) * oddDoubleFact r *
        ((2 * b).choose (2 * (b - r)) * oddDoubleFact (b - r) * ((2 * r).choose r * 2 ^ (b - r)))
      = (oddDoubleFact r * (2 * b).choose (2 * (b - r)) * oddDoubleFact (b - r)) *
          (a.choose (2 * r) * (2 * r).choose r * 2 ^ (b - r)) := by ring
    _ = (oddDoubleFact b * b.choose r) * (a.choose (2 * r) * (2 * r).choose r * 2 ^ (b - r)) := by
        rw [odd_choose_identity b r hr']
    _ = _ := by ring

end Block

/-! ### The structure coefficient on `S_{a+4b}` -/

/-- `Fin a ⊕ (Fin (2b) × Bool) ≃ Fin (a + 4b)`. -/
def canonEquiv (a b : ℕ) : Fin a ⊕ (Fin (2 * b) × Bool) ≃ Fin (a + 4 * b) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by ring))))).trans finSumFinEquiv

/-- A fixed involution of cycle type `(1^a, 2^{2b})` in `S_{a+4b}`. -/
def canonSigma (a b : ℕ) : Perm (Fin (a + 4 * b)) := (canonEquiv a b).permCongr (sigma0 a (2 * b))

/-- The diagonal structure coefficient `c^{(1^a,2^{2b})}_{(1^a,2^{2b})(1^a,2^{2b})}` of eq. (4). -/
def structCoeff (a b : ℕ) : ℕ :=
  #(univ.filter fun p : Perm (Fin (a + 4 * b)) =>
    IsInvolutionClass a b p ∧ IsInvolutionClass a b (p⁻¹ * canonSigma a b))

/-- The right-hand side of Conjecture 4.1, eq. (14). -/
def conjecturedCoeff (a b : ℕ) : ℕ :=
  ((2 * b).factorial / (2 * b.factorial)) *
    (2 + a * (a - 1) * b + ∑ i ∈ Finset.Icc 2 (a / 2), a.choose (2 * i) * b.choose i * (2 * i - 1))

theorem canonSigma_isInvolutionClass (a b : ℕ) : IsInvolutionClass a b (canonSigma a b) :=
  (isInvolutionClass_permCongr _ _).mpr (sigma0_isInvolutionClass a b)

/-- `IsInvolutionClass a b` is exactly the conjugacy class of `canonSigma a b`. -/
theorem isInvolutionClass_iff_isConj (a b : ℕ) (p : Perm (Fin (a + 4 * b))) :
    IsInvolutionClass a b p ↔ IsConj (canonSigma a b) p := by
  have hcard : Fintype.card (Fin (a + 4 * b)) = a + 4 * b := Fintype.card_fin _
  rw [Perm.isConj_iff_cycleType_eq,
    (isInvolutionClass_iff_cycleType hcard _).mp (canonSigma_isInvolutionClass a b),
    isInvolutionClass_iff_cycleType hcard]
  exact eq_comm

theorem structCoeff_eq_coeffAt (a b : ℕ) : structCoeff a b = coeffAt a b (canonSigma a b) := rfl

/-- The coefficient does not depend on the choice of `σ` of type `(1^a, 2^{2b})`, on any
finite type. -/
theorem coeffAt_eq_structCoeff {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (σ : Perm α) (hσ : IsInvolutionClass a b σ) : coeffAt a b σ = structCoeff a b := by
  let e : α ≃ Fin (a + 4 * b) := Fintype.equivFinOfCardEq hσ.card_eq
  rw [← coeffAt_permCongr e σ]
  have h1 : IsInvolutionClass a b (e.permCongr σ) := (isInvolutionClass_permCongr e σ).mpr hσ
  obtain ⟨τ, hτ⟩ := isConj_iff.mp ((isInvolutionClass_iff_isConj a b _).mp h1)
  rw [← hτ, coeffAt_conj]
  rfl

theorem structCoeff_eq_sum (a b : ℕ) : structCoeff a b = ∑ r ∈ range (b + 1),
    oddDoubleFact b * 2 ^ (b - r) * (a.choose (2 * r) * b.choose r * (2 * r).choose r) := by
  rw [structCoeff_eq_coeffAt, canonSigma, coeffAt_permCongr, coeffAt_sigma0, card_dataSet_formula]

/-- Exact value of the diagonal structure coefficient, for all `a, b`. -/
theorem structCoeff_formula (a b : ℕ) :
    structCoeff a b = ∑ r ∈ range (min b (a / 2) + 1),
      Nat.doubleFactorial (2 * b - 1) * 2 ^ (b - r) * (a.choose (2 * r) * b.choose r * (2 * r).choose r) := by
  rw [structCoeff_eq_sum, ← oddDoubleFact_eq]
  symm
  apply sum_subset
  · intro r
    simp only [mem_range]
    omega
  · intro r hr1 hr
    simp only [mem_range, not_lt] at hr1 hr
    rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * r)]
    simp

/-- Cleared-denominator form `2^b c = ((2b)!/b!) ∑ 2^{b-r} C(a,2r) C(b,r) C(2r,r)`, i.e.
`c = ((2b)!/b!) ∑ C(a,2r) C(b,r) C(2r,r) / 2^r`. -/
theorem structCoeff_formula_factorial (a b : ℕ) :
    2 ^ b * structCoeff a b = (2 * b).factorial / b.factorial *
      ∑ r ∈ range (min b (a / 2) + 1), 2 ^ (b - r) * (a.choose (2 * r) * b.choose r * (2 * r).choose r) := by
  have h : (2 * b).factorial / b.factorial = 2 ^ b * oddDoubleFact b := by
    apply Nat.div_eq_of_eq_mul_left (Nat.factorial_pos b)
    rw [factorial_two_mul]
    ring
  rw [h, structCoeff_formula, ← oddDoubleFact_eq, mul_sum, mul_sum]
  exact sum_congr rfl fun r _ => by ring

/-! ### Comparison with eq. (14) -/

theorem central_binom_two : (2 * 2).choose 2 = (2 * 2 - 1) * 2 ^ (2 - 1) := by decide

theorem central_binom_three : (2 * 3).choose 3 = (2 * 3 - 1) * 2 ^ (3 - 1) := by decide

/-- `C(2i, i) > (2i - 1) 2^{i-1}` for `i ≥ 4`. -/
theorem central_binom_gt (i : ℕ) (hi : 4 ≤ i) : (2 * i - 1) * 2 ^ (i - 1) < (2 * i).choose i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
  rw [show 2 * (k + 4) - 1 = 2 * k + 7 by omega, show k + 4 - 1 = k + 3 by omega,
    ← Nat.centralBinom_eq_two_mul_choose]
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec := Nat.succ_mul_centralBinom_succ (k + 4)
    rw [show k + 1 + 4 = k + 4 + 1 by ring]
    by_contra hc
    have h1 := Nat.mul_le_mul_left (k + 4 + 1) (not_lt.mp hc)
    rw [hrec] at h1
    have h2 : (2 * k + 9) * (2 * Nat.centralBinom (k + 4)) ≤
        (2 * k + 9) * (2 * ((k + 5) * 2 ^ (k + 3))) := by
      have : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by rw [pow_succ]; ring
      rw [this] at h1
      nlinarith
    have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
    have h5 : Nat.centralBinom (k + 4) ≤ (k + 5) * 2 ^ (k + 3) := by omega
    have h4 : (k + 5) * 2 ^ (k + 3) ≤ (2 * k + 7) * 2 ^ (k + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- The bracket coefficient of eq. (14) as a function of the summation index. -/
def gcoef (i : ℕ) : ℕ := if i < 2 then (2 * i).choose i else (2 * i - 1) * 2 ^ (i - 1)

theorem gcoef_le_and (i : ℕ) :
    gcoef i ≤ (2 * i).choose i ∧ (gcoef i = (2 * i).choose i ↔ i < 4) := by
  unfold gcoef
  split_ifs with h
  · exact ⟨le_rfl, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · by_cases h4 : i < 4
    · have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · have := central_binom_gt i (by omega)
      exact ⟨this.le, ⟨fun e => absurd e this.ne, fun h' => absurd h' h4⟩⟩

/-- Summand of the exact value. -/
def tTerm (a b i : ℕ) : ℕ :=
  oddDoubleFact b * 2 ^ (b - i) * (a.choose (2 * i) * b.choose i * (2 * i).choose i)

/-- Summand of eq. (14), written over the same denominator. -/
def sTerm (a b i : ℕ) : ℕ :=
  oddDoubleFact b * 2 ^ (b - i) * (a.choose (2 * i) * b.choose i * gcoef i)

theorem structCoeff_eq_range (a b : ℕ) : structCoeff a b = ∑ i ∈ range (a + 2), tTerm a b i := by
  rw [structCoeff_formula, ← oddDoubleFact_eq]
  apply sum_subset
  · intro i
    simp only [mem_range]
    omega
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    show tTerm a b i = 0
    rcases le_or_gt i b with h | h
    · rw [tTerm, Nat.choose_eq_zero_of_lt (by omega : a < 2 * i)]
      simp
    · rw [tTerm, Nat.choose_eq_zero_of_lt h]
      simp

theorem conjecturedCoeff_eq_range (a b : ℕ) (hb : 1 ≤ b) :
    conjecturedCoeff a b = ∑ i ∈ range (a + 2), sTerm a b i := by
  have hK := two_mul_factorial_div b hb
  have hIcc : ∑ i ∈ Icc 2 (a / 2), a.choose (2 * i) * b.choose i * (2 * i - 1) =
      ∑ k ∈ range a, a.choose (2 * (2 + k)) * b.choose (2 + k) * (2 * (2 + k) - 1) := by
    have e1 : ∑ k ∈ range a, a.choose (2 * (2 + k)) * b.choose (2 + k) * (2 * (2 + k) - 1) =
        ∑ i ∈ Ico 2 (a + 2), a.choose (2 * i) * b.choose i * (2 * i - 1) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    rw [e1]
    apply sum_subset
    · intro i
      simp only [mem_Icc, mem_Ico]
      omega
    · intro i hi hi'
      simp only [mem_Icc, mem_Ico] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * i)]
      simp
  have hs0 : sTerm a b 0 = 2 ^ (b - 1) * oddDoubleFact b * 2 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp [sTerm, gcoef, pow_succ]
    ring
  have hs1 : sTerm a b 1 = 2 ^ (b - 1) * oddDoubleFact b * (a * (a - 1) * b) := by
    have h2 : a.choose 2 * 2 = a * (a - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd]
    have g1 : gcoef 1 = 2 := by decide
    rw [sTerm, g1, Nat.choose_one_right, show 2 * 1 = 2 from rfl, ← h2]
    ring
  have hsk : ∀ k, sTerm a b (k + 1 + 1) = 2 ^ (b - 1) * oddDoubleFact b *
      (a.choose (2 * (2 + k)) * b.choose (2 + k) * (2 * (2 + k) - 1)) := by
    intro k
    have hg : gcoef (k + 1 + 1) = (2 * (k + 1 + 1) - 1) * 2 ^ (k + 1) := by
      rw [gcoef, if_neg (by omega)]
      rfl
    rw [sTerm, hg, show 2 + k = k + 1 + 1 by ring]
    by_cases hkb : k + 1 + 1 ≤ b
    · have : 2 ^ (b - 1) = 2 ^ (b - (k + 1 + 1)) * 2 ^ (k + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [this]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : b < k + 1 + 1)]
      simp
  unfold conjecturedCoeff
  rw [hK, hIcc, show a + 2 = a + 1 + 1 from rfl, sum_range_succ', sum_range_succ', zero_add, hs0,
    hs1, sum_congr rfl fun k _ => hsk k, ← mul_sum]
  ring

theorem sTerm_le (a b i : ℕ) : sTerm a b i ≤ tTerm a b i :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (gcoef_le_and i).1)

theorem sTerm_eq_iff (a b i : ℕ) : sTerm a b i = tTerm a b i ↔ ¬ (4 ≤ i ∧ i ≤ b ∧ 2 * i ≤ a) := by
  unfold sTerm tTerm
  have hO : oddDoubleFact b * 2 ^ (b - i) ≠ 0 := by
    have := oddDoubleFact_pos b
    positivity
  rw [mul_right_inj' hO]
  by_cases hX : 2 * i ≤ a ∧ i ≤ b
  · have hX0 : a.choose (2 * i) * b.choose i ≠ 0 :=
      Nat.mul_ne_zero (Nat.choose_pos hX.1).ne' (Nat.choose_pos hX.2).ne'
    rw [mul_right_inj' hX0, (gcoef_le_and i).2]
    constructor <;> intro h <;> omega
  · have h0 : a.choose (2 * i) * b.choose i = 0 := by
      rcases not_and_or.mp hX with h | h
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * i), zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : b < i), mul_zero]
    rw [h0, zero_mul, zero_mul]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- Conjecture 4.1 holds exactly when `a ≤ 7` or `b ≤ 3`. -/
theorem conjecture_4_1_iff (a b : ℕ) (hb : 1 ≤ b) :
    structCoeff a b = conjecturedCoeff a b ↔ a ≤ 7 ∨ b ≤ 3 := by
  rw [structCoeff_eq_range, conjecturedCoeff_eq_range a b hb, eq_comm,
    sum_eq_sum_iff_of_le (fun i _ => sTerm_le a b i)]
  simp only [mem_range, sTerm_eq_iff]
  constructor
  · intro h
    by_contra hc
    exact h 4 (by omega) ⟨le_rfl, by omega, by omega⟩
  · intro h i _ hi
    omega

/-- Eq. (14) undercounts exactly when `a ≥ 8` and `b ≥ 4`. -/
theorem conjecture_4_1_lt_iff (a b : ℕ) (hb : 1 ≤ b) :
    conjecturedCoeff a b < structCoeff a b ↔ 8 ≤ a ∧ 4 ≤ b := by
  have hle : conjecturedCoeff a b ≤ structCoeff a b := by
    rw [structCoeff_eq_range, conjecturedCoeff_eq_range a b hb]
    exact sum_le_sum fun i _ => sTerm_le a b i
  rw [lt_iff_le_and_ne, ne_comm, Ne, conjecture_4_1_iff a b hb]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    exact ⟨hle, by omega⟩

theorem smallest_counterexample : structCoeff 8 4 = 1725990 ∧ conjecturedCoeff 8 4 = 1724520 := by
  refine ⟨?_, by decide⟩
  rw [structCoeff_formula]
  decide

theorem conjecture_4_1_false : ¬ ∀ a b : ℕ, 1 ≤ b → structCoeff a b = conjecturedCoeff a b := by
  intro h
  have := h 8 4 (by norm_num)
  rw [smallest_counterexample.1, smallest_counterexample.2] at this
  exact absurd this (by norm_num)

end ToutGoupilInvolutionClass
