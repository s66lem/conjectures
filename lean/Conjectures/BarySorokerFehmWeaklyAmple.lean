import Mathlib

/-!
# Bary-Soroker and Fehm, Question IV in characteristic three

## Scope

This file proves the polynomial and valuation computations for the obstruction curve,
the square-class argument over the rational function field, the quadratic fixed-field
calculation, and the passage of field and point properties through a tower.
The strictness criteria use actual affine curves and algebra homomorphisms as points.
The geometric realization of their hypotheses, including the product-map lemma,
genus bounds, and descent of curves, is proved in the companion paper.
-/

namespace BarySorokerFehmWeaklyAmple

noncomputable section

open Polynomial IntermediateField
open scoped TensorProduct

universe u

section Obstruction

variable {F : Type u} [Field F]

/-- The polynomial on the affine chart of the obstruction. -/
def obstruction (F : Type u) [Field F] (m : ℕ) : F[X] :=
  X ^ (6 * m + 1) + 1

theorem obstruction_degree (m : ℕ) :
    (obstruction F m).natDegree = 6 * m + 1 := by
  simpa [obstruction] using (natDegree_X_pow_add_C (R := F) (n := 6 * m + 1) (r := 1))

theorem obstruction_derivative [CharP F 3] (m : ℕ) :
    derivative (obstruction F m) = X ^ (6 * m) := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h6 : (6 : F) = 0 := by linear_combination 2 * h3
  simp [obstruction, Nat.cast_mul, h6]

theorem obstruction_separable [CharP F 3] (m : ℕ) :
    (obstruction F m).Separable := by
  rw [Polynomial.separable_def', obstruction_derivative]
  refine ⟨1, -X, ?_⟩
  simp only [one_mul, obstruction, pow_succ, neg_mul]
  ring

theorem obstruction_squarefree [CharP F 3] (m : ℕ) :
    Squarefree (obstruction F m) :=
  (obstruction_separable (F := F) m).squarefree

/-- The opposite of the order at infinity of the branch polynomial is odd. -/
theorem obstruction_intDegree (m : ℕ) :
    (algebraMap F[X] (RatFunc F) (obstruction F m)).intDegree = (6 * m + 1 : ℕ) := by
  rw [RatFunc.intDegree_polynomial, obstruction_degree]

theorem obstruction_not_square (m : ℕ) (z : RatFunc F) :
    z ^ 2 ≠ algebraMap F[X] (RatFunc F) (obstruction F m) := by
  intro hz
  have hdeg := obstruction_intDegree (F := F) m
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz
    rw [← hz, RatFunc.intDegree_zero] at hdeg
    omega
  rw [← hz, pow_two, RatFunc.intDegree_mul hz0 hz0] at hdeg
  omega

/-- Equation on the second chart, with coordinates (u,v). -/
def infinityEquation (m : ℕ) (u v : F) : F :=
  v ^ 2 - (u + u ^ (6 * m + 2))

theorem infinity_point (m : ℕ) : infinityEquation m (0 : F) 0 = 0 := by
  simp [infinityEquation, zero_pow (by omega : 6 * m + 2 ≠ 0)]

theorem infinity_simple (m : ℕ) :
    (derivative (X + X ^ (6 * m + 2) : F[X])).eval 0 = 1 := by
  simp

theorem obstruction_branch_count (m : ℕ) :
    (2 : ℤ) * (3 * m) - 2 = -4 + ((6 * m + 1 : ℕ) + 1 : ℤ) := by omega

end Obstruction

section Quadratic

variable {F : Type u} [Field F]

/-- The polynomial for a square root of a specified element. -/
def quadratic (q : F) : F[X] :=
  X ^ 2 - C q

theorem quadratic_irreducible {q : F} (hq : ∀ x : F, x ^ 2 ≠ q) :
    Irreducible (quadratic q) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [quadratic]
  · intro x hx
    apply hq x
    simpa [Polynomial.IsRoot, quadratic, sub_eq_zero] using hx

theorem quadratic_root (q : F) :
    (AdjoinRoot.root (quadratic q)) ^ 2 = algebraMap F (AdjoinRoot (quadratic q)) q := by
  have h := AdjoinRoot.eval₂_root (quadratic q)
  change (X ^ 2 - C q).eval₂ (AdjoinRoot.of (quadratic q))
    (AdjoinRoot.root (quadratic q)) = 0 at h
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
    AdjoinRoot.algebraMap_eq] using h

theorem quadratic_finrank (q : F) : Module.finrank F (AdjoinRoot (quadratic q)) = 2 := by
  change Module.finrank F (F[X] ⧸ Ideal.span {quadratic q}) = 2
  rw [finrank_quotient_span_eq_natDegree]
  simp [quadratic]

theorem obstruction_quadratic_irreducible (m : ℕ) :
    Irreducible (quadratic (algebraMap F[X] (RatFunc F) (obstruction F m))) :=
  quadratic_irreducible (obstruction_not_square m)

variable {M : Type u} [Field M] [Algebra F M]

/-- The intermediate field fixed by a specified automorphism. -/
def fixedStep (τ : M ≃ₐ[F] M) : IntermediateField F M where
  __ := τ.toRingEquiv.toRingHom.eqLocusField (RingHom.id M)
  algebraMap_mem' := τ.commutes

theorem mem_fixed_step (τ : M ≃ₐ[F] M) (x : M) :
    x ∈ fixedStep τ ↔ τ x = x := Iff.rfl

/-- Decomposition into the invariant and anti-invariant parts of an element. -/
theorem fixed_step_decomposition (τ : M ≃ₐ[F] M) (hτ : Function.Involutive τ)
    (r : M) (hr : τ r = -r) (hr0 : r ≠ 0) (h2 : (2 : M) ≠ 0) (x : M) :
    ∃ a b : fixedStep τ, x = (a : M) + (b : M) * r := by
  have htwo : τ (2 : M) = 2 := by rw [show (2 : M) = 1 + 1 by ring, map_add, map_one]
  refine ⟨⟨(x + τ x) / 2, ?_⟩, ⟨(x - τ x) / (2 * r), ?_⟩, ?_⟩
  · rw [mem_fixed_step]
    simp only [map_div₀, map_add, htwo]
    rw [show τ (τ x) = x from hτ x, add_comm (τ x) x]
  · rw [mem_fixed_step]
    simp only [map_div₀, map_sub, map_mul, htwo, hr, mul_neg, div_neg]
    rw [show τ (τ x) = x from hτ x, ← neg_div, neg_sub]
  · change x = (x + τ x) / 2 + (x - τ x) / (2 * r) * r
    field_simp
    ring

theorem fixed_step_nonsquare (τ : M ≃ₐ[F] M) (r : M) (hr : τ r = -r)
    (hr0 : r ≠ 0) (h2 : (2 : M) ≠ 0) (q : fixedStep τ) (hq : (q : M) = r ^ 2)
    (a : fixedStep τ) : a ^ 2 ≠ q := by
  intro ha
  have hs : (a : M) ^ 2 = r ^ 2 := by
    rw [← hq, ← ha]
    rfl
  have hf : τ (a : M) = (a : M) := (mem_fixed_step τ _).1 a.property
  have hfix : τ r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rwa [h] at hf
    · rw [h, map_neg, neg_inj] at hf
      exact hf
  have hz : (2 : M) * r = 0 := by
    calc
      (2 : M) * r = τ r + r := by rw [hfix, two_mul]
      _ = 0 := by rw [hr, neg_add_cancel]
  exact (mul_ne_zero h2 hr0) hz

/-- The fixed-field extension is exactly the quadratic extension obtained by adjoining the root. -/
theorem fixed_step_quadratic (τ : M ≃ₐ[F] M) (hτ : Function.Involutive τ)
    (r : M) (hr : τ r = -r) (hr0 : r ≠ 0) (h2 : (2 : M) ≠ 0)
    (q : fixedStep τ) (hq : (q : M) = r ^ 2) :
    Module.finrank (fixedStep τ) M = 2 := by
  let : Fact (Irreducible (quadratic q)) :=
    ⟨quadratic_irreducible (fixed_step_nonsquare τ r hr hr0 h2 q hq)⟩
  have he : (quadratic q).eval₂ (algebraMap (fixedStep τ) M) r = 0 := by
    simpa [quadratic, sub_eq_zero] using hq.symm
  let f := AdjoinRoot.liftAlgHom (quadratic q) (Algebra.ofId (fixedStep τ) M) r he
  have hroot : f (AdjoinRoot.root (quadratic q)) = r := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a, b, hx⟩ := fixed_step_decomposition τ hτ r hr hr0 h2 x
    refine ⟨algebraMap _ _ a + algebraMap _ _ b * AdjoinRoot.root (quadratic q), ?_⟩
    rw [map_add, map_mul, hroot, f.commutes, f.commutes]
    exact hx.symm
  rw [← (AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩).toLinearEquiv.finrank_eq]
  exact quadratic_finrank q

/-- For a fixed scalar, taking a square in the quadratic field either already works in
the fixed field or works after multiplying the scalar by the quadratic class. -/
theorem square_in_fixed_step (τ : M ≃ₐ[F] M) (r : M) (hr : τ r = -r)
    {q c : fixedStep τ} (hq : (q : M) = r ^ 2) {x : M} (hx : x ^ 2 = (c : M)) :
    (∃ a : fixedStep τ, a ^ 2 = c) ∨ (∃ a : fixedStep τ, a ^ 2 = c * q) := by
  have he : (τ x) ^ 2 = x ^ 2 := by
    rw [← map_pow, hx, (mem_fixed_step τ _).mp c.property]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact Or.inl ⟨⟨x, (mem_fixed_step τ x).mpr h⟩, Subtype.ext hx⟩
  · have hf : x * r ∈ fixedStep τ := by rw [mem_fixed_step]; simp [h, hr]
    exact Or.inr ⟨⟨x * r, hf⟩, Subtype.ext (by
      change (x * r) ^ 2 = (c : M) * (q : M)
      rw [mul_pow, hx, hq])⟩

end Quadratic

section SquareClasses

variable {F : Type u} [Field F]

/-- A polynomial with valuation one at a prime remains nonsquare in the fraction field. -/
theorem prime_factor_not_square {p f : F[X]} (hp : Prime p) (hd : p ∣ f)
    (hd2 : ¬ p ^ 2 ∣ f) (z : RatFunc F) :
    z ^ 2 ≠ algebraMap F[X] (RatFunc F) f := by
  intro hz
  have hd0 := z.denom_ne_zero
  have hpoly : z.num ^ 2 = f * z.denom ^ 2 := by
    apply RatFunc.algebraMap_injective F
    simp only [map_mul, map_pow]
    apply (div_eq_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hd0))).mp
    rw [← div_pow, z.num_div_denom, hz]
  have hpn : p ∣ z.num := by
    have : p ∣ z.num ^ 2 := hpoly ▸ dvd_mul_of_dvd_left hd _
    exact hp.dvd_of_dvd_pow this
  have hpd : ¬ p ∣ z.denom := fun h =>
    hp.not_isUnit (z.isCoprime_num_denom.isUnit_of_dvd' hpn h)
  have hpn2 : p ^ 2 ∣ z.num ^ 2 := pow_dvd_pow_of_dvd hpn 2
  rw [hpoly] at hpn2
  obtain ⟨g, rfl⟩ := hd
  have hcancel : p ∣ g * z.denom ^ 2 := by
    apply (mul_dvd_mul_iff_left hp.ne_zero).mp
    simpa [pow_two, mul_assoc] using hpn2
  rcases hp.dvd_mul.mp hcancel with hg | hden
  · exact hd2 (by simpa [pow_two] using mul_dvd_mul_left p hg)
  · exact hpd (hp.dvd_of_dvd_pow hden)

/-- Distinct monic irreducibles give independent classes modulo squares. -/
theorem product_irreducibles_not_square {ι : Type u} (p : ι → F[X])
    (hi : Function.Injective p) (hm : ∀ i, (p i).Monic) (hp : ∀ i, Irreducible (p i))
    (s : Finset ι) (hs : s.Nonempty) (z : RatFunc F) :
    z ^ 2 ≠ algebraMap F[X] (RatFunc F) (∏ i ∈ s, p i) := by
  classical
  obtain ⟨i, hiS⟩ := hs
  have hprime : Prime (p i) := (hp i).prime
  rw [← Finset.mul_prod_erase s p hiS]
  apply prime_factor_not_square hprime (dvd_mul_right _ _)
  intro h
  have hdiv : p i ∣ ∏ j ∈ s.erase i, p j := by
    apply (mul_dvd_mul_iff_left hprime.ne_zero).mp
    simpa [pow_two] using h
  obtain ⟨j, hj, hijdvd⟩ := (hprime.dvd_finsetProd_iff p).mp hdiv
  have he := eq_of_monic_of_associated (hm i) (hm j)
    ((hp i).dvd_irreducible_iff_associated (hp j) |>.mp hijdvd)
  exact (Finset.mem_erase.mp hj).1 (hi he).symm

theorem fresh_monic_irreducible (s : Finset F[X]) (hs : ∀ p ∈ s, p ≠ 0) :
    ∃ q : F[X], q.Monic ∧ Irreducible q ∧ q ∉ s := by
  let P : F[X] := ∏ p ∈ s, p
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
  have hdeg : (P * X + 1).natDegree = P.natDegree + 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_mul_X hP]
    simp [natDegree_mul_X hP]
  have hunit : ¬ IsUnit (P * X + 1) := by
    intro h
    have hzero := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨q, hmon, hq, hdiv⟩ := (P * X + 1).exists_monic_irreducible_factor hunit
  refine ⟨q, hmon, hq, fun hmem => hq.not_isUnit (isUnit_of_dvd_one ?_)⟩
  have hProd : q ∣ P := Finset.dvd_prod_of_mem id hmem
  have hdiff := dvd_sub hdiv (dvd_mul_of_dvd_left hProd (X : F[X]))
  simpa using hdiff

theorem exists_independent_tags (F : Type u) [Field F] :
    ∃ p : ℕ → F[X], Function.Injective p ∧ ∀ i, (p i).Monic ∧ Irreducible (p i) := by
  classical
  let S : Set F[X] := {p | p.Monic ∧ Irreducible p}
  have hi : S.Infinite := by
    intro hf
    obtain ⟨q, hmon, hq, hn⟩ := fresh_monic_irreducible hf.toFinset
      (fun p hp => (hf.mem_toFinset.mp hp).1.ne_zero)
    exact hn (hf.mem_toFinset.mpr ⟨hmon, hq⟩)
  have : Infinite S := Set.infinite_coe_iff.mpr hi
  let p := Infinite.natEmbedding S
  exact ⟨fun i => (p i : F[X]), Subtype.val_injective.comp p.injective, fun i => (p i).property⟩

theorem square_descends {M : Type u} [Field M] [Algebra F M]
    (h : algebraicClosure F M = ⊥) (q : F) {z : M} (hz : z ^ 2 = algebraMap F M q) :
    ∃ a : F, a ^ 2 = q := by
  have ha : IsIntegral F z := ⟨quadratic q, monic_X_pow_sub_C q (by decide), by
    simpa [quadratic, aeval_def, sub_eq_zero] using hz⟩
  have hzbot : z ∈ (⊥ : IntermediateField F M) := h ▸ mem_algebraicClosure_iff'.2 ha
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hzbot
  exact ⟨a, (algebraMap F M).injective (by rw [map_pow, ha, hz])⟩

theorem product_irreducibles_not_square_in_extension {ι M : Type u} [Field M]
    [Algebra (RatFunc F) M] (hc : algebraicClosure (RatFunc F) M = ⊥) (p : ι → F[X])
    (hi : Function.Injective p) (hm : ∀ i, (p i).Monic) (hp : ∀ i, Irreducible (p i))
    (s : Finset ι) (hs : s.Nonempty) (z : M) :
    z ^ 2 ≠ algebraMap (RatFunc F) M (algebraMap F[X] (RatFunc F) (∏ i ∈ s, p i)) := by
  intro hz
  obtain ⟨a, ha⟩ := square_descends hc _ hz
  exact product_irreducibles_not_square p hi hm hp s hs a ha

end SquareClasses

section Tower

variable {F M : Type u} [Field F] [Field M] [Algebra F M]

theorem mem_tower_limit {S : ℕ → IntermediateField F M} (hS : Monotone S) {x : M} :
    x ∈ iSup S ↔ ∃ n, x ∈ S n := by
  change x ∈ (↑(iSup S) : Set M) ↔ _
  rw [IntermediateField.coe_iSup_of_directed hS.directed_le, Set.mem_iUnion]
  rfl

/-- Relative algebraic closedness persists under the increasing union of stages. -/
theorem tower_limit_constants {S : ℕ → IntermediateField F M} (hS : Monotone S)
    (hc : ∀ n, algebraicClosure F (S n) = ⊥) :
    algebraicClosure F (iSup S : IntermediateField F M) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨n, hn⟩ := (mem_tower_limit hS).mp x.property
  have hm : (x : M) ∈ algebraicClosure F M :=
    (map_mem_algebraicClosure_iff (IntermediateField.val _)).mpr hx
  have hnalg : (⟨(x : M), hn⟩ : S n) ∈ algebraicClosure F (S n) :=
    (map_mem_algebraicClosure_iff (IntermediateField.val _)).mp hm
  rw [hc n] at hnalg
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hnalg
  have ha' : algebraMap F M a = (x : M) := congrArg Subtype.val ha
  exact IntermediateField.mem_bot.mpr ⟨a, Subtype.ext ha'⟩

/-- A fair schedule in which the ground field for a curve is available when used. -/
def schedule (n : ℕ) : ℕ × ℕ :=
  n.unpair.1.unpair

theorem schedule_available (n : ℕ) : (schedule n).1 ≤ n :=
  (Nat.unpair_left_le n.unpair.1).trans (Nat.unpair_left_le n)

theorem schedule_cofinal (i j N : ℕ) :
    ∃ n, N ≤ n ∧ schedule n = (i, j) := by
  exact ⟨Nat.pair (Nat.pair i j) N, Nat.right_le_pair _ _, by simp [schedule, Nat.unpair_pair]⟩

end Tower

section Regularity

variable {F M : Type u} [Field F] [Field M] [Algebra F M]

/-- Field extensions with integral tensor product after any extension of constants. -/
def RegularExtension (F M : Type u) [Field F] [Field M] [Algebra F M] : Prop :=
  ∀ (E : Type u) [Field E] [Algebra F E], IsDomain (M ⊗[F] E)

theorem subextension_regular (h : RegularExtension F M) (S : IntermediateField F M) :
    RegularExtension F S := by
  intro E _ _
  let : IsDomain (M ⊗[F] E) := h E
  let φ : S ⊗[F] E →ₐ[F] M ⊗[F] E :=
    Algebra.TensorProduct.map S.val (AlgHom.id F E)
  have hφ : Function.Injective φ :=
    TensorProduct.map_injective_of_flat_flat S.val.toLinearMap (LinearMap.id)
      S.val.injective Function.injective_id
  exact Function.Injective.isDomain φ.toRingHom hφ

theorem regular_comp {L : Type u} [Field L] [Algebra F L] [Algebra L M]
    [IsScalarTower F L M] (hL : RegularExtension F L) (hM : RegularExtension L M) :
    RegularExtension F M := by
  intro E _ _
  let D := L ⊗[F] E
  let : IsDomain D := hL E
  let D' := FractionRing D
  let : IsDomain (M ⊗[L] D') := hM D'
  let e := Algebra.TensorProduct.cancelBaseChange F L M M E
  let f : M ⊗[L] D →ₐ[L] M ⊗[L] D' :=
    Algebra.TensorProduct.map (AlgHom.id L M) (IsScalarTower.toAlgHom L D D')
  have hf : Function.Injective f :=
    TensorProduct.map_injective_of_flat_flat LinearMap.id
      (IsScalarTower.toAlgHom L D D').toLinearMap Function.injective_id
      (IsFractionRing.injective D D')
  exact Function.Injective.isDomain (f.toRingHom.comp e.symm.toRingHom)
    (hf.comp e.symm.injective)

theorem finite_base_change_is_field {E : Type u} [Field E] [Algebra F E]
    [FiniteDimensional F E] (hM : RegularExtension F M) : IsField (M ⊗[F] E) := by
  let : IsDomain (M ⊗[F] E) := hM E
  exact Algebra.TensorProduct.isField_of_isAlgebraic F M E (Or.inr inferInstance)

private def tensorInclusion {S T : IntermediateField F M} (h : S ≤ T)
    (E : Type u) [Field E] [Algebra F E] : S ⊗[F] E →ₐ[F] T ⊗[F] E :=
  Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id F E)

private theorem tensor_inclusion_trans {S T U : IntermediateField F M}
    (h : S ≤ T) (k : T ≤ U) (E : Type u) [Field E] [Algebra F E] (a : S ⊗[F] E) :
    tensorInclusion k E (tensorInclusion h E a) = tensorInclusion (h.trans k) E a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem tensor_stage (S : ℕ → IntermediateField F M) (hS : Monotone S)
    {E : Type u} [Field E] [Algebra F E] (x : (iSup S : IntermediateField F M) ⊗[F] E) :
    ∃ n, x ∈ Set.range (tensorInclusion (le_iSup S n) E) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, map_zero _⟩
  | tmul a b =>
    obtain ⟨n, ha⟩ := (mem_tower_limit hS).mp a.property
    exact ⟨n, ⟨a, ha⟩ ⊗ₜ[F] b, rfl⟩
  | add x y hx hy =>
    obtain ⟨i, a, rfl⟩ := hx
    obtain ⟨j, b, rfl⟩ := hy
    refine ⟨max i j, tensorInclusion (hS (le_max_left i j)) E a +
      tensorInclusion (hS (le_max_right i j)) E b, ?_⟩
    rw [map_add, tensor_inclusion_trans, tensor_inclusion_trans]

theorem tower_limit_regular {S : ℕ → IntermediateField F M} (hS : Monotone S)
    (hreg : ∀ n, RegularExtension F (S n)) :
    RegularExtension F (iSup S : IntermediateField F M) := by
  intro E _ _
  apply (isDomain_iff_noZeroDivisors_and_nontrivial (α := (iSup S : IntermediateField F M) ⊗[F] E)).2
  refine ⟨⟨?_⟩, Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    F (iSup S : IntermediateField F M) E (algebraMap F _).injective (algebraMap F E).injective⟩
  intro x y hxy
  obtain ⟨i, a, ha⟩ := tensor_stage S hS x
  obtain ⟨j, b, hb⟩ := tensor_stage S hS y
  let n := max i j
  let φ := tensorInclusion (le_iSup S n) E
  let a' := tensorInclusion (hS (le_max_left i j)) E a
  let b' := tensorInclusion (hS (le_max_right i j)) E b
  have ha' : φ a' = x := by
    exact (tensor_inclusion_trans _ _ E a).trans ha
  have hb' : φ b' = y := by
    exact (tensor_inclusion_trans _ _ E b).trans hb
  have hinj : Function.Injective φ :=
    TensorProduct.map_injective_of_flat_flat
      (IntermediateField.inclusion (le_iSup S n)).toLinearMap LinearMap.id
      (IntermediateField.inclusion (le_iSup S n)).injective Function.injective_id
  have hzero : a' * b' = 0 := hinj (by rw [map_mul, map_zero, ha', hb', hxy])
  have hnod := ((isDomain_iff_noZeroDivisors_and_nontrivial
    (α := S (max i j) ⊗[F] E)).1 (hreg (max i j) E)).1
  rcases hnod.eq_zero_or_eq_zero_of_mul_eq_zero hzero with h | h
  · left
    rw [← ha', h, map_zero]
  · right
    rw [← hb', h, map_zero]

end Regularity

section Points

variable {F : Type u} [Field F]

/-- The coordinate algebra of a geometrically integral affine curve. -/
structure AffineCurve (F : Type u) [Field F] where
  coord : Type u
  [ring : CommRing coord]
  [algebra : Algebra F coord]
  [finiteType : Algebra.FiniteType F coord]
  dimension : ringKrullDim coord = 1
  geometricallyIntegral : ∀ (E : Type u) [Field E] [Algebra F E],
    IsDomain (coord ⊗[F] E)

attribute [instance] AffineCurve.ring AffineCurve.algebra AffineCurve.finiteType

/-- The usual smooth affine curve criterion for ampleness. -/
def Ample (F : Type u) [Field F] : Prop :=
  ∀ C : AffineCurve F, Algebra.Smooth F C.coord →
    Nonempty (C.coord →ₐ[F] F) → Infinite (C.coord →ₐ[F] F)

def VirtuallyAmple (F : Type u) [Field F] : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra F E), FiniteDimensional F E ∧ Ample E

def WeaklyAmple (F : Type u) [Field F] : Prop :=
  ∀ C : AffineCurve F, ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
    FiniteDimensional F E ∧ Infinite (C.coord →ₐ[F] E)

theorem ample_is_virtually_ample : Ample F → VirtuallyAmple F :=
  fun h => ⟨F, inferInstance, inferInstance, inferInstance, h⟩

variable {A M : Type u} [CommRing A] [Field M] [Algebra F A] [Algebra F M]

/-- Points over a stage, embedded in the points over the ambient field. -/
def pointsIn (S : IntermediateField F M) : Set (A →ₐ[F] M) :=
  Set.range fun p : A →ₐ[F] S => S.val.comp p

theorem mem_points_in (S : IntermediateField F M) (p : A →ₐ[F] M) :
    p ∈ pointsIn S ↔ ∀ a, p a ∈ S := by
  constructor
  · rintro ⟨q, rfl⟩ a
    exact (q a).property
  · intro h
    exact ⟨p.codRestrict S.toSubalgebra h, by ext a; rfl⟩

/-- The projection of a product from its generic point acquires a new point on the
first curve over the product function field. -/
theorem product_projection_new_point (C D : AffineCurve F) [Nontrivial D.coord]
    [IsDomain (C.coord ⊗[F] D.coord)] :
    ∃ p : C.coord →ₐ[F] FractionRing (C.coord ⊗[F] D.coord),
      p ∉ pointsIn (⊥ : IntermediateField F (FractionRing (C.coord ⊗[F] D.coord))) := by
  let T := C.coord ⊗[F] D.coord
  let M := FractionRing T
  let p : C.coord →ₐ[F] M :=
    (IsScalarTower.toAlgHom F T M).comp Algebra.TensorProduct.includeLeft
  refine ⟨p, ?_⟩
  have hi : Function.Injective p := (IsFractionRing.injective T M).comp
    (Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F D.coord).injective)
  intro h
  have hs : Function.Surjective (algebraMap F C.coord) := by
    intro a
    obtain ⟨t, ht⟩ := IntermediateField.mem_bot.mp ((mem_points_in _ p).mp h a)
    exact ⟨t, hi ((p.commutes t).trans ht)⟩
  have hd := ringKrullDim_le_of_surjective (algebraMap F C.coord) hs
  rw [C.dimension, ringKrullDim_eq_zero_of_field F] at hd
  exact (not_le_of_gt (zero_lt_one : (0 : WithBot ℕ∞) < 1)) hd

theorem points_in_mono {S T : IntermediateField F M} (h : S ≤ T) :
    (pointsIn S : Set (A →ₐ[F] M)) ⊆ pointsIn T :=
  fun p hp => (mem_points_in T p).mpr fun a => h ((mem_points_in S p).mp hp a)

/-- Invariance under a swap descends a point that factors through either projection
once the intersection of the projection fields consists of the quadratic constants. -/
theorem invariant_point_descends (τ : M ≃ₐ[F] M) (S T L : IntermediateField F M)
    (hST : S ⊓ T = L) (hconstants : L ⊓ fixedStep τ = ⊥)
    (hswap : ∀ x : M, x ∈ S ↔ τ x ∈ T)
    (p : A →ₐ[F] M) (hp : p ∈ pointsIn (fixedStep τ))
    (hfactor : p ∈ pointsIn S ∨ p ∈ pointsIn T) :
    p ∈ pointsIn (⊥ : IntermediateField F M) := by
  apply (mem_points_in _ p).mpr
  intro a
  have hf : p a ∈ fixedStep τ := (mem_points_in _ p).mp hp a
  have he := (mem_fixed_step τ _).mp hf
  have hb : p a ∈ S ↔ p a ∈ T := by simpa only [he] using hswap (p a)
  have hs : p a ∈ S := hfactor.elim
    (fun h => (mem_points_in _ p).mp h a) (fun h => hb.mpr ((mem_points_in _ p).mp h a))
  have hl : p a ∈ L := hST ▸ IntermediateField.mem_inf.mpr ⟨hs, hb.mp hs⟩
  exact hconstants ▸ IntermediateField.mem_inf.mpr ⟨hl, hf⟩

theorem point_descends [Algebra.FiniteType F A] {S : ℕ → IntermediateField F M}
    (hS : Monotone S) (hcover : iSup S = ⊤) (p : A →ₐ[F] M) :
    ∃ n, p ∈ pointsIn (S n) := by
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.out (R := F) (A := A))
  have hb (a : A) : ∃ n, p a ∈ S n :=
    (mem_tower_limit hS).mp (by rw [hcover]; trivial)
  choose index hindex using hb
  refine ⟨G.sup index, (mem_points_in _ p).mpr ?_⟩
  intro a
  have hle : Algebra.adjoin F (G : Set A) ≤ (S (G.sup index)).toSubalgebra.comap p :=
    Algebra.adjoin_le fun g hg => hS (Finset.le_sup (f := index) hg) (hindex g)
  exact hle (by rw [hG]; trivial)

theorem infinitely_many_points_of_acquisition {S : ℕ → IntermediateField F M}
    (hS : Monotone S) (hnew : ∀ N, ∃ n ≥ N,
      ∃ p : A →ₐ[F] M, p ∈ pointsIn (S (n + 1)) ∧ p ∉ pointsIn (S n)) :
    Infinite (A →ₐ[F] M) := by
  classical
  choose n hn p hp hf using hnew
  let stages : ℕ → ℕ := Nat.rec (n 0) fun _ prev => n (prev + 1)
  have hstep (i : ℕ) : stages i + 1 ≤ stages (i + 1) := hn (stages i + 1)
  have hmono : StrictMono stages := strictMono_nat_of_lt_succ fun i => hstep i
  have hpoints (i : ℕ) : ∃ q : A →ₐ[F] M,
      q ∈ pointsIn (S (stages i + 1)) ∧ q ∉ pointsIn (S (stages i)) := by
    cases i with
    | zero => exact ⟨p 0, hp 0, hf 0⟩
    | succ j => exact ⟨p (stages j + 1), hp _, hf _⟩
  choose q hq hq' using hpoints
  apply Infinite.of_injective q
  apply Function.Injective.of_lt_imp_ne
  intro i j hij he
  have hle : stages i + 1 ≤ stages j := Nat.succ_le_of_lt (hmono hij)
  exact hq' j (he ▸ points_in_mono (hS hle) (hq i))

theorem finite_points_of_stabilization [Algebra.FiniteType F A]
    {S : ℕ → IntermediateField F M} (hS : Monotone S) (hcover : iSup S = ⊤)
    (N : ℕ) (hfinite : (pointsIn (S N) : Set (A →ₐ[F] M)).Finite)
    (hstep : ∀ n ≥ N, (pointsIn (S (n + 1)) : Set (A →ₐ[F] M)) ⊆ pointsIn (S n)) :
    Finite (A →ₐ[F] M) := by
  apply Set.finite_univ_iff.mp
  apply hfinite.subset
  intro p _
  obtain ⟨n, hn⟩ := point_descends hS hcover p
  have hdown (k : ℕ) : (pointsIn (S (N + k)) : Set (A →ₐ[F] M)) ⊆ pointsIn (S N) := by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact (hstep (N + k) (by omega)).trans ih
  exact hdown n (points_in_mono (hS (by omega : n ≤ N + n)) hn)

private def baseChangePoints {B K E D C : Type u} [Field B] [Field K] [Field E]
    [CommRing D] [CommRing C] [Algebra B K] [Algebra B E] [Algebra K E]
    [IsScalarTower B K E] [Algebra B D] [Algebra K C]
    (iso : (K ⊗[B] D) ≃ₐ[K] C) : (D →ₐ[B] E) ≃ (C →ₐ[K] E) :=
  (Algebra.TensorProduct.liftEquivRight B K D E).trans
    { toFun := fun p => p.comp iso.symm.toAlgHom
      invFun := fun p => p.comp iso.toAlgHom
      left_inv := fun p => by
        apply AlgHom.ext
        intro x
        change p (iso.symm (iso x)) = p x
        rw [iso.symm_apply_apply]
      right_inv := fun p => by
        apply AlgHom.ext
        intro x
        change p (iso (iso.symm x)) = p x
        rw [iso.apply_symm_apply] }

/-- Tower data for each affine curve, after descent to a field of definition. -/
def QuadraticPointTowers (F : Type u) [Field F] : Prop :=
  ∀ C : AffineCurve F, ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
    Module.finrank F E = 2 ∧ ∃ (B : Subfield F) (D : AffineCurve B),
    Nonempty ((F ⊗[B] D.coord) ≃ₐ[F] C.coord) ∧
    ∃ (S : ℕ → IntermediateField B E), Monotone S ∧
      ∀ N, ∃ n ≥ N, ∃ p : D.coord →ₐ[B] E,
        p ∈ pointsIn (S (n + 1)) ∧ p ∉ pointsIn (S n)

theorem weakly_ample_of_quadratic_towers (h : QuadraticPointTowers F) :
    WeaklyAmple F := by
  intro C
  obtain ⟨E, _, _, hd, B, D, ⟨iso⟩, S, hS, hnew⟩ := h C
  have hfd : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  refine ⟨E, ‹Field E›, ‹Algebra F E›, hfd, ?_⟩
  have : Infinite (D.coord →ₐ[B] E) := infinitely_many_points_of_acquisition hS hnew
  exact Infinite.of_injective _ (baseChangePoints iso).injective

theorem not_ample_of_finite_points (C : AffineCurve F) (hs : Algebra.Smooth F C.coord)
    (hp : Nonempty (C.coord →ₐ[F] F)) (hf : Finite (C.coord →ₐ[F] F)) :
    ¬ Ample F := fun h => (h C hs hp).not_finite hf

/-- A smooth obstruction whose point set becomes stationary at a finite stage. -/
def StabilizedPointObstruction (F : Type u) [Field F] : Prop :=
  ∃ (B : Subfield F) (D : AffineCurve B) (C : AffineCurve F),
    Nonempty ((F ⊗[B] D.coord) ≃ₐ[F] C.coord) ∧ Algebra.Smooth F C.coord ∧
    ∃ S : ℕ → IntermediateField B F, Monotone S ∧ iSup S = ⊤ ∧
      ∃ N, (pointsIn (S N) : Set (D.coord →ₐ[B] F)).Nonempty ∧
        (pointsIn (S N) : Set (D.coord →ₐ[B] F)).Finite ∧
        ∀ n ≥ N, (pointsIn (S (n + 1)) : Set (D.coord →ₐ[B] F)) ⊆ pointsIn (S n)

theorem not_ample_of_stabilized_points (h : StabilizedPointObstruction F) : ¬ Ample F := by
  obtain ⟨B, D, C, ⟨iso⟩, hs, S, hS, hcover, N, ⟨p, _⟩, hf, hstep⟩ := h
  have : Finite (D.coord →ₐ[B] F) := finite_points_of_stabilization hS hcover N hf hstep
  let e : (D.coord →ₐ[B] F) ≃ (C.coord →ₐ[F] F) := baseChangePoints iso
  exact not_ample_of_finite_points C hs ⟨e p⟩ (Finite.of_equiv _ e)

/-- A smooth affine open over a finite extension, with a point over that extension.
The morphism into the base-changed curve supplies injectivity on points. -/
def SmoothPointsAfterFiniteExtension : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] (C : AffineCurve K),
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : Algebra L E)
      (_ : IsScalarTower K L E), FiniteDimensional L E ∧
      ∃ (D : AffineCurve E) (_ : Algebra K D.coord) (_ : IsScalarTower K E D.coord)
        (j : C.coord →ₐ[K] D.coord),
        Algebra.Smooth E D.coord ∧ Nonempty (D.coord →ₐ[E] E) ∧
        Function.Injective (fun p : D.coord →ₐ[E] E => (p.restrictScalars K).comp j)

theorem virtually_ample_is_weakly_ample
    (permanence : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L],
      FiniteDimensional K L → Ample K → Ample L)
    (smoothPoints : SmoothPointsAfterFiniteExtension.{u}) (h : VirtuallyAmple F) :
    WeaklyAmple F := by
  intro C
  obtain ⟨L, _, _, hL, ha⟩ := h
  obtain ⟨E, _, _, _, _, hE, D, _, _, _, hs, hp, hj⟩ := smoothPoints F L C
  have : Infinite (D.coord →ₐ[E] E) := permanence L E hE ha D hs hp
  exact ⟨E, ‹Field E›, ‹Algebra F E›, FiniteDimensional.trans F L E,
    Infinite.of_injective _ hj⟩

/-- Both strict inclusions follow from the tower conclusions and permanence of ampleness.
The paper constructs the geometric input for the two towers. -/
theorem strict_inclusions
    (permanence : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L],
      FiniteDimensional K L → Ample K → Ample L)
    (smoothPoints : SmoothPointsAfterFiniteExtension.{u})
    (K V : Type u) [Field K] [Field V] [CharP K 3] [CharP V 3]
    (hK : QuadraticPointTowers K)
    (hV : ∃ (L : Type u) (_ : Field L) (_ : Algebra V L), Module.finrank V L = 2 ∧ Ample L)
    (hKV : ∀ (E : Type u) [Field E] [Algebra K E], FiniteDimensional K E →
      StabilizedPointObstruction E)
    (hVA : StabilizedPointObstruction V) :
    (∀ (F : Type u) [Field F], Ample F → VirtuallyAmple F) ∧
    (∀ (F : Type u) [Field F], VirtuallyAmple F → WeaklyAmple F) ∧
    (CharP V 3 ∧ VirtuallyAmple V ∧ ¬ Ample V) ∧
    (CharP K 3 ∧ WeaklyAmple K ∧ ¬ VirtuallyAmple K) := by
  obtain ⟨L, _, _, hd, hL⟩ := hV
  have hfin : FiniteDimensional V L := Module.finite_of_finrank_pos (by omega)
  have hv : VirtuallyAmple V := ⟨L, ‹Field L›, ‹Algebra V L›, hfin, hL⟩
  refine ⟨fun _ _ h => ample_is_virtually_ample h, ?_,
    ⟨inferInstance, hv, not_ample_of_stabilized_points hVA⟩,
    ⟨inferInstance, weakly_ample_of_quadratic_towers hK, ?_⟩⟩
  · intro F _
    exact virtually_ample_is_weakly_ample permanence smoothPoints
  · rintro ⟨E, _, _, hf, ha⟩
    exact not_ample_of_stabilized_points (hKV E hf) ha

end Points

end

end BarySorokerFehmWeaklyAmple
