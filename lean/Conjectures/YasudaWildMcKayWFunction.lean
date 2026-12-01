import Mathlib

/-!
# The two definitions of the `w`-function in the wild McKay correspondence

T. Yasuda, *Open problems in the wild McKay correspondence and related fields*
(arXiv:2107.07073v1), Section 7, Problem 7.3, asks whether the weight function
`w^WY(M) = codim((V_k)^{H_0}) - v_V(M)` of Wood-Yasuda (arXiv:1309.2879) coincides with the
modified weight `w^Yas(M) = dim η_k^{-1}(o) - v_V(M)` of Yasuda (arXiv:1412.5260, Def. 8.2).
The answer is no. On the component of the special fibre of the untwisting space belonging to a
geometric connected component `Spec L` of `Spec M`, the map `η_k` is the `k`-linear map
`y ↦ Σ_j y_j ψ̄_j`, where `ψ_j` is an `O_K`-basis of the tuning module `Ξ_L` and `ψ̄_j` its
reduction modulo `m_L`; its image lies in `(V_k)^{H_0}`. Hence the discrepancy
`Δ = w^Yas - w^WY` equals `dim (V_k)^{H_0} - dim im(Ξ_L → (V_k)^{H_0}) ≥ 0`.

Formalized here:

* Part 1 (discrepancy formula): `wYas`, `wWY`, `discrepancy_eq_finrank_quotient`,
  `discrepancy_nonneg`, `discrepancy_le_finrank_fixed`, `discrepancy_eq_zero_iff`. For a linear
  map `f : Y → W` between spaces of equal dimension with range inside a subspace `F`,
  `wYas (dim ker f) v - wWY (dim W) (dim F) v = dim (F / range f)`.
* Part 2 (lifting criterion, Theorem 1(2)): `invariant_lift_of_normal_complement`. If
  `H = P C` with `P` normal, `|C|` invertible, and an `H`-equivariant map lifts `P`-invariants,
  then it lifts `H`-invariants (averaging over `C`).
* Part 3 (valuation criterion): `val_sum_eq_inf`, `nonneg_val_sum_iff` (a sum of elements with
  pairwise distinct valuations has valuation equal to the minimum, so it is integral iff every
  term is), `injOn_of_distinct_residues`, `artinSchreier_residues_injOn`.
* Part 4 (the sign representation over `Q_2`): computations in the order `ℤ[√2]` and
  `ℤ[√-1]`. `antiInvariant_iff`, `red2`, `red2_eq_zero_iff`, `ker_red2`, `residueField2`
  (`ℤ[√2]/(√2) ≅ F_2`), `red2_antiInvariant`, `etaRed_eq_zero_of_antiInvariant`,
  `signFixed_eq_top`, `familyA_ramified_delta` (`Δ = n` for every tuning basis when `√2` is a
  uniformizer), `redI`, `etaRed_unit`, `unitBasis_antiInvariant`, `familyA_unit_delta`
  (`Δ = 0` for `ℤ[√-1]`, where the anti-invariant `√-1` is a unit), `massSums`, `familyA_weights`.
* Part 5 (the `(Z/2)^2` example over `F_4[[t]]`): `trans3`, `trans3_mul`, `trans3_zero`,
  `trans3_det`, `trans3_injective`, `rho_sq`, `rho_comm`, `rho_distinct`, `trans3_fixed_iff`,
  `fixedG_iff`, `fixedG_domain`, `e3_fixed_residue`, `e3_not_lifted`, `cyclic_lift`,
  `xi_bc_iff`, `xi_bc_reduce`, `thm4_valuation_bounds`, `thm4_residues`, `thm4_weights`.
* Part 6 (equal-characteristic unipotent family): `dShift`, `dShift_eq_zero_iff`,
  `dShift_val_pos`, `familyC_block_delta`, `artinSchreier_equivariance`.
* Part 7 (cyclotomic representation, Theorem 5): `cyc`, `cyc_mulVec_last`, `cyc_mulVec_lt`,
  `cyc_fixed_iff`, `cyc_fixed_charZero`, `cyc_fixed_charP`, `trace_unit_iff`,
  `trace_threshold`, `jump_dvd_iff`, `hensel_binomial_bound`, `plateau_val`.

Not formalized (proved in `paper.tex`): the construction of the untwisting space and the
identification of `η_k` on each reduced component with `y ↦ Σ y_j ψ̄_j` (Yasuda, Def. 6.3 and
proof of Lemma 8.3 in arXiv:1412.5260); invariance under unramified base change; the long exact
cohomology sequence identifying the cokernel with `ker(H^1(H_0, m_L^n) → H^1(H_0, O_L^n))`;
completeness properties of `w^Yas`; lengths of `O_L`-modules and `v_V`; completion of `ℤ[√d]`
at `(√d)` or `(1+√-1)`; the Artin-Schreier fields and their valuations (only the resulting
integrality conditions are formalized); Smith normal form and the existence of arbitrarily deep
`P`-extensions (Shafarevich, Herbrand) in Theorem 3; Hilbert's different formula, local class
field theory and Hensel's lemma in Theorem 5 (only the resulting arithmetic is formalized).
-/

namespace YasudaWildMcKayWFunction

open Module Matrix

noncomputable section

/-! ## Part 1. The discrepancy formula -/

/-- Wood-Yasuda weight `codim (V_k)^{H_0} - v`. -/
def wWY (n dimFixed : ℕ) (v : ℚ) : ℚ := (n : ℚ) - (dimFixed : ℚ) - v

/-- Yasuda's modified weight `dim η_k^{-1}(o) - v`. -/
def wYas (dimFiber : ℕ) (v : ℚ) : ℚ := (dimFiber : ℚ) - v

section Discrepancy

variable {k : Type*} [Field k] {W Y : Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

/-- Theorem 1(1): with `f = η_k` on one reduced component (so `dim ker f = dim η_k^{-1}(o)`)
and `F = (V_k)^{H_0}`, the discrepancy is the dimension of the cokernel of `range f → F`. -/
theorem discrepancy_eq_finrank_quotient (f : Y →ₗ[k] W) (hdim : finrank k Y = finrank k W)
    (F : Submodule k W) (hF : LinearMap.range f ≤ F) (v : ℚ) :
    wYas (finrank k (LinearMap.ker f)) v - wWY (finrank k W) (finrank k F) v =
      (finrank k (F ⧸ (LinearMap.range f).comap F.subtype) : ℚ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := ((LinearMap.range f).comap F.subtype).finrank_quotient_add_finrank
  have h3 : finrank k ((LinearMap.range f).comap F.subtype) = finrank k (LinearMap.range f) :=
    (Submodule.comapSubtypeEquivOfLe hF).finrank_eq
  have e1 : (finrank k (LinearMap.range f) : ℚ) + finrank k (LinearMap.ker f) =
      finrank k W := by
    exact_mod_cast h1.trans hdim
  have e2 : (finrank k (F ⧸ (LinearMap.range f).comap F.subtype) : ℚ) +
      finrank k (LinearMap.range f) = finrank k F := by
    rw [← h3]
    exact_mod_cast h2
  unfold wYas wWY
  linarith

theorem discrepancy_nonneg (f : Y →ₗ[k] W) (hdim : finrank k Y = finrank k W)
    (F : Submodule k W) (hF : LinearMap.range f ≤ F) (v : ℚ) :
    0 ≤ wYas (finrank k (LinearMap.ker f)) v - wWY (finrank k W) (finrank k F) v := by
  rw [discrepancy_eq_finrank_quotient f hdim F hF v]
  positivity

theorem discrepancy_le_finrank_fixed (f : Y →ₗ[k] W) (hdim : finrank k Y = finrank k W)
    (F : Submodule k W) (hF : LinearMap.range f ≤ F) (v : ℚ) :
    wYas (finrank k (LinearMap.ker f)) v - wWY (finrank k W) (finrank k F) v ≤ finrank k F := by
  rw [discrepancy_eq_finrank_quotient f hdim F hF v]
  have h2 := ((LinearMap.range f).comap F.subtype).finrank_quotient_add_finrank
  exact_mod_cast (by omega : finrank k (F ⧸ (LinearMap.range f).comap F.subtype) ≤ finrank k F)

/-- The two weights agree iff every vector of `(V_k)^{H_0}` is the reduction of an element of
the tuning module. -/
theorem discrepancy_eq_zero_iff (f : Y →ₗ[k] W) (hdim : finrank k Y = finrank k W)
    (F : Submodule k W) (hF : LinearMap.range f ≤ F) (v : ℚ) :
    wYas (finrank k (LinearMap.ker f)) v - wWY (finrank k W) (finrank k F) v = 0 ↔
      LinearMap.range f = F := by
  rw [discrepancy_eq_finrank_quotient f hdim F hF v, Nat.cast_eq_zero]
  have h2 := ((LinearMap.range f).comap F.subtype).finrank_quotient_add_finrank
  have h3 : finrank k ((LinearMap.range f).comap F.subtype) = finrank k (LinearMap.range f) :=
    (Submodule.comapSubtypeEquivOfLe hF).finrank_eq
  constructor
  · intro h0
    exact Submodule.eq_of_le_of_finrank_eq hF (by omega)
  · intro h
    have : finrank k (LinearMap.range f) = finrank k F := by rw [h]
    omega

end Discrepancy

/-! ## Part 2. The lifting criterion -/

section Averaging

variable {R A B H : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [Group H]

/-- Theorem 1(2): if `H = P C` with `P` normal and `|C|` invertible, an `H`-equivariant map
that lifts `P`-invariants also lifts `H`-invariants. -/
theorem invariant_lift_of_normal_complement (ρA : Representation R H A)
    (ρB : Representation R H B) (π : A →ₗ[R] B) (hπ : ∀ h a, π (ρA h a) = ρB h (π a))
    (P C : Subgroup H) (hP : P.Normal) [Fintype C]
    (hPC : ∀ h : H, ∃ p ∈ P, ∃ c ∈ C, h = p * c)
    (hC : IsUnit (Fintype.card C : R))
    (hlift : ∀ b : B, (∀ p ∈ P, ρB p b = b) → ∃ a : A, (∀ p ∈ P, ρA p a = a) ∧ π a = b)
    (b : B) (hb : ∀ h : H, ρB h b = b) :
    ∃ a : A, (∀ h : H, ρA h a = a) ∧ π a = b := by
  obtain ⟨a, haP, hab⟩ := hlift b (fun p _ => hb p)
  obtain ⟨u, hu⟩ := hC
  have hcomp : ∀ x y : H, ∀ z : A, ρA (x * y) z = ρA x (ρA y z) := by
    intro x y z
    rw [map_mul]
    rfl
  have hterm : ∀ p ∈ P, ∀ c : C, ρA p (ρA (c : H) a) = ρA (c : H) a := by
    intro p hp c
    have hmem : (c : H)⁻¹ * p * (c : H) ∈ P := by
      have := hP.conj_mem p hp (c : H)⁻¹
      simpa using this
    calc ρA p (ρA (c : H) a) = ρA (p * c) a := (hcomp _ _ _).symm
      _ = ρA ((c : H) * ((c : H)⁻¹ * p * c)) a := by
          rw [show p * (c : H) = (c : H) * ((c : H)⁻¹ * p * c) by group]
      _ = ρA (c : H) (ρA ((c : H)⁻¹ * p * c) a) := hcomp _ _ _
      _ = ρA (c : H) a := by rw [haP _ hmem]
  have hsP : ∀ p ∈ P, ρA p (∑ c : C, ρA (c : H) a) = ∑ c : C, ρA (c : H) a := by
    intro p hp
    rw [map_sum]
    exact Finset.sum_congr rfl (fun c _ => hterm p hp c)
  have hsC : ∀ c0 : C, ρA (c0 : H) (∑ c : C, ρA (c : H) a) = ∑ c : C, ρA (c : H) a := by
    intro c0
    rw [map_sum]
    have hc : ∀ c : C, ρA (c0 : H) (ρA (c : H) a) = ρA ((c0 * c : C) : H) a := by
      intro c
      rw [Subgroup.coe_mul, hcomp]
    simp_rw [hc]
    exact Fintype.sum_equiv (Equiv.mulLeft c0) _ _ (fun c => rfl)
  refine ⟨(↑u⁻¹ : R) • ∑ c : C, ρA (c : H) a, ?_, ?_⟩
  · intro h
    obtain ⟨p, hp, c, hc, rfl⟩ := hPC h
    rw [hcomp, map_smul, map_smul, (hsC ⟨c, hc⟩ : ρA c _ = _), hsP p hp]
  · rw [map_smul, map_sum]
    have hc : ∀ c : C, π (ρA (c : H) a) = b := fun c => by rw [hπ, hab, hb]
    simp_rw [hc]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu,
      Units.inv_mul, one_smul]

end Averaging

/-! ## Part 3. The valuation criterion -/

section Valuation

variable {L ι : Type*} [Ring L]

/-- A finite sum of elements with pairwise distinct valuations has valuation equal to the
minimum of the valuations of its terms. -/
theorem val_sum_eq_inf [DecidableEq ι] (v : AddValuation L (WithTop ℤ)) (x : ι → L)
    (s : Finset ι) (hs : Set.InjOn (fun i => v (x i)) s) :
    v (∑ i ∈ s, x i) = s.inf (fun i => v (x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : Set.InjOn (fun i => v (x i)) (s : Set ι) :=
      hs.mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have ih' := ih hs'
    rw [Finset.sum_insert ha, Finset.inf_insert]
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      simp
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf s h (fun i => v (x i))
      have hne : v (x a) ≠ v (∑ i ∈ s, x i) := by
        rw [ih', hjeq]
        intro heq
        have haj : a = j := hs (by simp) (by simp [hj]) heq
        exact ha (haj ▸ hj)
      rw [AddValuation.map_add_of_distinct_val v hne, ih']

/-- Integrality criterion: under the same hypothesis, the sum is integral iff each term is. -/
theorem nonneg_val_sum_iff [DecidableEq ι] (v : AddValuation L (WithTop ℤ)) (x : ι → L)
    (s : Finset ι) (hs : Set.InjOn (fun i => v (x i)) s) :
    0 ≤ v (∑ i ∈ s, x i) ↔ ∀ i ∈ s, 0 ≤ v (x i) := by
  rw [val_sum_eq_inf v x s hs, Finset.le_inf_iff]

end Valuation

/-- If `v(c_i) ∈ Nℤ` and the `v(e_i)` are distinct modulo `N`, then the `v(c_i e_i)` are
pairwise distinct. -/
theorem injOn_of_distinct_residues {ι : Type*} (N : ℤ) (a b : ι → ℤ) (s : Set ι)
    (hb : Set.InjOn (fun i => b i % N) s) : Set.InjOn (fun i => N * a i + b i) s := by
  intro i hi j hj h
  apply hb hi hj
  have h' : N * a i + b i = N * a j + b j := h
  have : b i = b j + N * (a j - a i) := by linarith
  show b i % N = b j % N
  rw [this, Int.add_mul_emod_self_left]

/-- For a prime `p ∤ m`, the valuations `-j m` (`0 ≤ j < p`) of `1, z, ..., z^{p-1}` in an
Artin-Schreier extension of conductor exponent `m` are distinct modulo `p`. -/
theorem artinSchreier_residues_injOn (p : ℕ) (hp : p.Prime) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Set.InjOn (fun j : ℕ => ((j : ℤ) * m) % p) (Set.Iio p) := by
  intro i hi j hj h
  simp only [Set.mem_Iio] at hi hj
  have h' : Int.ModEq p ((i : ℤ) * m) ((j : ℤ) * m) := h
  have hd : (p : ℤ) ∣ ((j : ℤ) - i) * m := by
    rw [sub_mul]
    exact h'.dvd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd hd with h1 | h1
  · have h0 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  · exact absurd h1 hm

/-! ## Part 4. The sign representation over `Q_2` -/

/-- Anti-invariants of the conjugation `√d ↦ -√d` are exactly the purely irrational elements. -/
theorem antiInvariant_iff {d : ℤ} (z : Zsqrtd d) : star z = -z ↔ z.re = 0 := by
  constructor
  · intro h
    have := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_star, Zsqrtd.re_neg] at this
    omega
  · intro h
    ext <;> simp [h]

/-- Reduction `ℤ[√2] → F_2` modulo the prime `(√2)`. -/
def red2 : Zsqrtd 2 →+* ZMod 2 where
  toFun z := (z.re : ZMod 2)
  map_one' := by simp
  map_mul' z w := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [Zsqrtd.re_mul]
    push_cast
    linear_combination ((z.im : ZMod 2) * (w.im : ZMod 2)) * h2
  map_zero' := by simp
  map_add' z w := by simp

theorem red2_apply (z : Zsqrtd 2) : red2 z = (z.re : ZMod 2) := rfl

theorem red2_eq_zero_iff (z : Zsqrtd 2) : red2 z = 0 ↔ ∃ w, z = Zsqrtd.sqrtd * w := by
  rw [red2_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨z.im, c⟩, ?_⟩
    ext <;> simp [hc]
  · rintro ⟨w, rfl⟩
    exact ⟨w.im, by simp⟩

theorem red2_surjective : Function.Surjective red2 := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(n : Zsqrtd 2), by simp⟩

/-- The maximal ideal over `2` is `(√2)`. -/
theorem ker_red2 : RingHom.ker red2 = Ideal.span {Zsqrtd.sqrtd} := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton', red2_eq_zero_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, mul_comm _ _⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, mul_comm _ _⟩

/-- The residue ring `ℤ[√2]/(√2)` is `F_2`; in particular `(√2)` has colength one. -/
def residueField2 : (Zsqrtd 2 ⧸ Ideal.span {Zsqrtd.sqrtd}) ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq ker_red2.symm).trans (RingHom.quotientKerEquivOfSurjective red2_surjective)

/-- Every element of the tuning module of `σ = -1` lies in the maximal ideal. -/
theorem red2_antiInvariant (z : Zsqrtd 2) (h : star z = -z) : red2 z = 0 := by
  rw [red2_apply, (antiInvariant_iff z).mp h, Int.cast_zero]

/-- The map `η_k` on the reduced component: `y ↦ Σ_j y_j ψ̄_j`, for `ψ_j ∈ S^n` and a reduction
`r : S → F_2`. -/
def etaRed {S : Type*} [CommRing S] (r : S →+* ZMod 2) {n : ℕ} (ψ : Fin n → Fin n → S) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun y i := ∑ j, y j * r (ψ j i)
  map_add' y z := by
    funext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

theorem etaRed_eq_zero_of_antiInvariant {n : ℕ} (ψ : Fin n → Fin n → Zsqrtd 2)
    (hψ : ∀ j i, star (ψ j i) = -ψ j i) : etaRed red2 ψ = 0 := by
  apply LinearMap.ext
  intro y
  funext i
  show ∑ j, y j * red2 (ψ j i) = 0
  simp [red2_antiInvariant _ (hψ _ _)]

/-- The fixed space of `σ = -1` on `F_2^n`. -/
def signFixed (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker ((-1 : Module.End (ZMod 2) (Fin n → ZMod 2)) - 1)

/-- Modulo `2`, `-1 = 1`, so the whole special fibre is fixed and `codim (V_k)^G = 0`. -/
theorem signFixed_eq_top (n : ℕ) : signFixed n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [signFixed, LinearMap.mem_ker]
  funext i
  have key : ∀ a : ZMod 2, -a - a = 0 := by decide
  exact key (x i)

/-- Family A, `d ∈ {2, -2, 6, -6}`: for every basis of the tuning module (whose entries are
anti-invariant), `Δ = n`. -/
theorem familyA_ramified_delta (n : ℕ) (ψ : Fin n → Fin n → Zsqrtd 2)
    (hψ : ∀ j i, star (ψ j i) = -ψ j i) (v : ℚ) :
    wYas (finrank (ZMod 2) (LinearMap.ker (etaRed red2 ψ))) v -
      wWY n (finrank (ZMod 2) (signFixed n)) v = n := by
  rw [etaRed_eq_zero_of_antiInvariant ψ hψ, LinearMap.ker_zero, signFixed_eq_top, finrank_top,
    Module.finrank_fin_fun]
  unfold wYas wWY
  ring

/-- Reduction `ℤ[√-1] → F_2` modulo the prime `(1 + √-1)`. -/
def redI : Zsqrtd (-1) →+* ZMod 2 where
  toFun z := ((z.re + z.im : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' z w := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    linear_combination (-((z.im : ZMod 2) * (w.im : ZMod 2))) * h2
  map_zero' := by simp
  map_add' z w := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add]
    push_cast
    ring

theorem redI_sqrtd : redI Zsqrtd.sqrtd = 1 := by
  show (((Zsqrtd.sqrtd : Zsqrtd (-1)).re + (Zsqrtd.sqrtd : Zsqrtd (-1)).im : ℤ) : ZMod 2) = 1
  simp

/-- The tuning module of `σ = -1` for `ℤ[√-1]` has the basis `√-1 e_j`. -/
theorem unitBasis_antiInvariant (n : ℕ) (j i : Fin n) :
    star ((fun j i : Fin n => if j = i then (Zsqrtd.sqrtd : Zsqrtd (-1)) else 0) j i) =
      -((fun j i : Fin n => if j = i then (Zsqrtd.sqrtd : Zsqrtd (-1)) else 0) j i) := by
  simp only
  split_ifs
  · rw [antiInvariant_iff]
    simp
  · simp

theorem etaRed_unit (n : ℕ) :
    etaRed redI (fun j i : Fin n => if j = i then (Zsqrtd.sqrtd : Zsqrtd (-1)) else 0) =
      LinearMap.id := by
  apply LinearMap.ext
  intro y
  funext i
  show ∑ j, y j * redI (if j = i then Zsqrtd.sqrtd else 0) = y i
  have h : ∀ j, y j * redI (if j = i then Zsqrtd.sqrtd else 0) = if j = i then y j else 0 := by
    intro j
    split_ifs <;> simp [redI_sqrtd]
  simp [h]

/-- Family A, `d ∈ {-1, 3}`: the anti-invariant `√-1` is a unit and `Δ = 0`. -/
theorem familyA_unit_delta (n : ℕ) (v : ℚ) :
    wYas (finrank (ZMod 2) (LinearMap.ker
        (etaRed redI (fun j i : Fin n => if j = i then (Zsqrtd.sqrtd : Zsqrtd (-1)) else 0)))) v -
      wWY n (finrank (ZMod 2) (signFixed n)) v = 0 := by
  rw [etaRed_unit, LinearMap.ker_id, signFixed_eq_top, finrank_bot, finrank_top,
    Module.finrank_fin_fun]
  unfold wYas wWY
  push_cast
  ring

/-- Weights of the `n = 2` sign representation on the jump-2 algebras (`v = 1`). -/
theorem familyA_weights : wYas 2 1 = 1 ∧ wWY 2 2 1 = -1 := by
  unfold wYas wWY
  norm_num

/-- Mass sums over the eight quadratic étale `Q_2`-algebras for `n = 2`
(each with automorphism group of order `2`): `6` for `w^Yas` and `3` for `w^WY`. -/
theorem massSums :
    (1 / 2 : ℚ) * (1 * 2 ^ (0 : ℤ) + 1 * 2 ^ (0 : ℤ) + 2 * 2 ^ (0 : ℤ) + 4 * 2 ^ (1 : ℤ)) = 6 ∧
      (1 / 2 : ℚ) * (1 * 2 ^ (0 : ℤ) + 1 * 2 ^ (0 : ℤ) + 2 * 2 ^ (0 : ℤ) + 4 * 2 ^ (-1 : ℤ)) = 3 := by
  norm_num

/-! ## Part 5. The `(Z/2)^2` example over `F_4[[t]]` -/

section Klein

variable {R : Type*} [CommRing R]

/-- The unipotent matrix `[[1, u, c], [0, 1, 0], [0, 0, 1]]`. -/
def trans3 (u c : R) : Matrix (Fin 3) (Fin 3) R := !![1, u, c; 0, 1, 0; 0, 0, 1]

theorem trans3_mul (u c u' c' : R) : trans3 u c * trans3 u' c' = trans3 (u + u') (c + c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trans3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem trans3_zero : trans3 (0 : R) 0 = 1 := by
  rw [trans3, Matrix.one_fin_three]

theorem trans3_det (u c : R) : (trans3 u c).det = 1 := by
  simp [trans3, Matrix.det_fin_three]

theorem trans3_injective (u c u' c' : R) (h : trans3 u c = trans3 u' c') : u = u' := by
  have := congrFun (congrFun h 0) 1
  simpa [trans3] using this

/-- `ρ(σ_1) = trans3 1 0` and `ρ(σ_2) = trans3 ω t` are involutions in characteristic `2`. -/
theorem rho_sq (ω t : R) (h2 : (2 : R) = 0) :
    trans3 (1 : R) 0 * trans3 1 0 = 1 ∧ trans3 ω t * trans3 ω t = 1 := by
  rw [trans3_mul, trans3_mul, ← trans3_zero]
  constructor
  · congr 1
    · linear_combination h2
    · ring
  · congr 1
    · linear_combination ω * h2
    · linear_combination t * h2

theorem rho_comm (ω t : R) :
    trans3 (1 : R) 0 * trans3 ω t = trans3 ω t * trans3 1 0 ∧
      trans3 (1 : R) 0 * trans3 ω t = trans3 (1 + ω) t := by
  rw [trans3_mul, trans3_mul]
  constructor
  · congr 1 <;> ring
  · congr 1
    ring

/-- The four matrices `1, ρ(σ_1), ρ(σ_2), ρ(σ_1 σ_2)` are pairwise distinct, so `ρ` is faithful. -/
theorem rho_distinct [Nontrivial R] (ω : R) (h2 : (2 : R) = 0) (hω : ω ^ 2 + ω + 1 = 0) :
    let S : Fin 4 → R := ![0, 1, ω, 1 + ω]
    Function.Injective S := by
  intro S
  have h0 : ω ≠ 0 := by
    intro h
    rw [h] at hω
    simp at hω
  have h1 : ω ≠ 1 := by
    intro h
    rw [h] at hω
    exact one_ne_zero (by linear_combination hω - h2)
  have h3 : 1 + ω ≠ 0 := by
    intro h
    have hω' : ω = -1 := by linear_combination h
    rw [hω'] at hω
    exact one_ne_zero (by linear_combination hω)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [S] at hij ⊢
  all_goals first
    | exact absurd hij.symm h0 | exact absurd hij h0
    | exact absurd hij.symm h1 | exact absurd hij h1
    | exact absurd hij.symm h3 | exact absurd hij h3

theorem trans3_fixed_iff (u c : R) (x : Fin 3 → R) :
    trans3 u c *ᵥ x = x ↔ u * x 1 + c * x 2 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [trans3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    linear_combination h0
  · intro h
    funext i
    fin_cases i
    · simp [trans3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination h
    all_goals simp [trans3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `V(O_K)^G`: fixed by `ρ(σ_1)` and `ρ(σ_2)` iff `x_1 = 0` and `t x_2 = 0`. -/
theorem fixedG_iff (ω t : R) (x : Fin 3 → R) :
    (trans3 1 0 *ᵥ x = x ∧ trans3 ω t *ᵥ x = x) ↔ x 1 = 0 ∧ t * x 2 = 0 := by
  rw [trans3_fixed_iff, trans3_fixed_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hx1 : x 1 = 0 := by linear_combination h1
    refine ⟨hx1, ?_⟩
    rw [hx1] at h2
    linear_combination h2
  · rintro ⟨h1, h2⟩
    rw [h1]
    constructor
    · ring
    · linear_combination h2

/-- Over the domain `O_K` with `t ≠ 0`: `V(O_K)^G = O_K e_1`. -/
theorem fixedG_domain [IsDomain R] (ω t : R) (ht : t ≠ 0) (x : Fin 3 → R) :
    (trans3 1 0 *ᵥ x = x ∧ trans3 ω t *ᵥ x = x) ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [fixedG_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (mul_eq_zero.mp h2).resolve_left ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, mul_zero]⟩

/-- On the special fibre (`t = 0`), `e_3` is `G`-fixed. -/
theorem e3_fixed_residue {k : Type*} [Field k] (ω' : k) :
    trans3 (1 : k) 0 *ᵥ ![0, 0, 1] = ![0, 0, 1] ∧ trans3 ω' 0 *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
  rw [fixedG_iff]
  simp

/-- ... but `e_3` is not the reduction of any element of `V(O_K)^G`. -/
theorem e3_not_lifted [IsDomain R] {k : Type*} [Field k] (φ : R →+* k) (ω t : R) (ht : t ≠ 0)
    (x : Fin 3 → R) (hx : trans3 1 0 *ᵥ x = x ∧ trans3 ω t *ᵥ x = x) :
    (fun i => φ (x i)) ≠ ![0, 0, 1] := by
  intro h
  have h2 := ((fixedG_domain ω t ht x).mp hx).2
  have := congrFun h 2
  simp [h2] at this

/-- For each nontrivial `g` (`ρ(g) = trans3 u c` with `u ∈ {1, ω, 1 + ω}` a unit and
`c ∈ t O_K`), every fixed vector of `ρ̄(g)` lifts to a fixed vector of `ρ(g)`. -/
theorem cyclic_lift {k : Type*} [Field k] (φ : R →+* k) (hφ : Function.Surjective φ) (u c : R)
    (hu : IsUnit u) (hc : φ c = 0) (y : Fin 3 → k) (hy : trans3 (φ u) (φ c) *ᵥ y = y) :
    ∃ x : Fin 3 → R, trans3 u c *ᵥ x = x ∧ (fun i => φ (x i)) = y := by
  obtain ⟨U, rfl⟩ := hu
  have hy1 : y 1 = 0 := by
    have hh := (trans3_fixed_iff _ _ _).mp hy
    rw [hc, zero_mul, add_zero] at hh
    have hu' : φ (↑U⁻¹ : R) * φ (U : R) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    calc y 1 = (φ (↑U⁻¹ : R) * φ (U : R)) * y 1 := by rw [hu', one_mul]
      _ = φ (↑U⁻¹ : R) * (φ (U : R) * y 1) := by ring
      _ = 0 := by rw [hh, mul_zero]
  obtain ⟨a0, ha0⟩ := hφ (y 0)
  obtain ⟨a2, ha2⟩ := hφ (y 2)
  refine ⟨![a0, -((↑U⁻¹ : R) * c * a2), a2], ?_, ?_⟩
  · rw [trans3_fixed_iff]
    show (U : R) * (-((↑U⁻¹ : R) * c * a2)) + c * a2 = 0
    linear_combination (-(c * a2)) * (Units.mul_inv U)
  · funext i
    fin_cases i
    · simp [ha0]
    · simp [hc, hy1]
    · simp [ha2]

/-- The equivariance and integrality conditions on `(b, c)` for `L = K(z_1, z_2)` (from the
valuation criterion with the basis `1, z_1, u, z_1 u` of valuations `0, -10, -5, -15`) cut out
the module spanned by `(t^2, t(ω + t))` and `(0, t^3)`. -/
theorem xi_bc_iff [IsDomain R] (ω t : R) (h2 : (2 : R) = 0) (ht : t ≠ 0) (b c : R) :
    (t ^ 3 ∣ ω * b + t * c ∧ t ^ 4 ∣ t * b + (ω * b + t * c)) ↔
      ∃ B C : R, b = t ^ 2 * B ∧ c = t * (ω + t) * B + t ^ 3 * C := by
  constructor
  · rintro ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
    have hb : b = t ^ 2 * (t * Y - X) := by
      apply mul_left_cancel₀ ht
      linear_combination hY - hX
    refine ⟨t * Y - X, -Y, hb, ?_⟩
    apply mul_left_cancel₀ ht
    linear_combination hX - ω * hb + (t ^ 3 * X - ω * t ^ 3 * Y + ω * t ^ 2 * X) * h2
  · rintro ⟨B, C, rfl, rfl⟩
    exact ⟨⟨B + t * C, by linear_combination (ω * t ^ 2 * B) * h2⟩,
      ⟨C, by linear_combination (t ^ 3 * B + ω * t ^ 2 * B) * h2⟩⟩

/-- Consequently the second and third coordinates of every element of `Ξ_L` vanish modulo `t`,
so `im(Ξ_L → (V_k)^G) = k e_1` while `e_3 ∈ (V_k)^G`: `Δ = 1`. -/
theorem xi_bc_reduce [IsDomain R] (ω t : R) (h2 : (2 : R) = 0) (ht : t ≠ 0) (b c : R)
    (h : t ^ 3 ∣ ω * b + t * c ∧ t ^ 4 ∣ t * b + (ω * b + t * c)) : t ∣ b ∧ t ∣ c := by
  obtain ⟨B, C, rfl, rfl⟩ := (xi_bc_iff ω t h2 ht b c).mp h
  exact ⟨⟨t * B, by ring⟩, ⟨(ω + t) * B + t ^ 2 * C, by ring⟩⟩

end Klein

/-- Integrality of `c_1 z_1`, `c_2 u`, `c_3 z_1 u` (`v_L(c) = 4 v_K(c)`). -/
theorem thm4_valuation_bounds (a : ℤ) :
    (0 ≤ 4 * a - 10 ↔ 3 ≤ a) ∧ (0 ≤ 4 * a - 5 ↔ 2 ≤ a) ∧ (0 ≤ 4 * a - 15 ↔ 4 ≤ a) := by
  omega

/-- The valuations `0, -10, -5, -15` are distinct modulo `4`. -/
theorem thm4_residues :
    Function.Injective (fun i : Fin 4 => (![0, -10, -5, -15] : Fin 4 → ℤ) i % 4) := by
  decide

/-- With `v_V(L) = v_L(t^5)/4 = 5`, `codim (V_k)^G = 1` and `dim η_k^{-1}(o) = 2`. -/
theorem thm4_weights : wWY 3 2 5 = -4 ∧ wYas 2 5 = -3 ∧ wYas 2 5 - wWY 3 2 5 = 1 := by
  unfold wWY wYas
  norm_num

/-! ## Part 6. The equal-characteristic unipotent family -/

/-- `d(m, s) = max(0, ⌈m/p⌉ - s)`. -/
def dShift (p m s : ℕ) : ℕ := (m + p - 1) / p - s

theorem dShift_eq_zero_iff (p m s : ℕ) (hp : 0 < p) (hm : ¬ p ∣ m) :
    dShift p m s = 0 ↔ m < p * s := by
  unfold dShift
  have hdm := Nat.div_add_mod (m + p - 1) p
  have hr := Nat.mod_lt (m + p - 1) hp
  have hne : m ≠ p * s := fun h => hm ⟨s, h⟩
  set q := (m + p - 1) / p
  set r := (m + p - 1) % p
  constructor
  · intro h
    have hqs : q ≤ s := by omega
    have := Nat.mul_le_mul_left p hqs
    omega
  · intro h
    by_contra hc
    have hqs : s + 1 ≤ q := by omega
    have h1 := Nat.mul_le_mul_left p hqs
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

/-- `v_L(t^{s + d} z) = p (s + d) - m ≥ 1`: the first coordinate of `φ_2` is in `m_L`. -/
theorem dShift_val_pos (p m s : ℕ) (hp : 0 < p) (hm : ¬ p ∣ m) :
    m < p * (s + dShift p m s) := by
  unfold dShift
  have hdm := Nat.div_add_mod (m + p - 1) p
  have hr := Nat.mod_lt (m + p - 1) hp
  set q := (m + p - 1) / p
  set r := (m + p - 1) % p
  have hneq : m ≠ p * q := fun h => hm ⟨q, h⟩
  rcases le_or_gt q s with h | h
  · have hd : q - s = 0 := by omega
    rw [hd, Nat.add_zero]
    have := Nat.mul_le_mul_left p h
    have hnes : m ≠ p * s := fun h => hm ⟨s, h⟩
    omega
  · have hd : s + (q - s) = q := by omega
    rw [hd]
    omega

/-- Per `2 × 2` block, `im(Ξ_{L_m} → k^2)` has dimension `1 + [d = 0]`, so `Δ = [m > p s]`. -/
theorem familyC_block_delta (p m s : ℕ) (hp : 0 < p) (hm : ¬ p ∣ m) :
    (2 : ℤ) - (1 + if dShift p m s = 0 then 1 else 0) = if m < p * s then 0 else 1 := by
  by_cases h : m < p * s
  · have hd : dShift p m s = 0 := (dShift_eq_zero_iff p m s hp hm).mpr h
    simp [hd, h]
  · have hd : dShift p m s ≠ 0 := fun h' => h ((dShift_eq_zero_iff p m s hp hm).mp h')
    simp [hd, h]

/-- With `σ(z) = z + 1` and `σ` fixing `t` and `b`, `a = a_0 + t^s b z` solves
`σ(a) = a + t^s b`. -/
theorem artinSchreier_equivariance {L : Type*} [CommRing L] (σ : L →+* L) (z t b a0 : L) (s : ℕ)
    (hz : σ z = z + 1) (ht : σ t = t) (hb : σ b = b) (ha0 : σ a0 = a0) :
    σ (a0 + t ^ s * b * z) = (a0 + t ^ s * b * z) + t ^ s * b := by
  rw [map_add, map_mul, map_mul, map_pow, hz, ht, hb, ha0]
  ring

/-! ## Part 7. The cyclotomic representation -/

section Cyclotomic

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The transpose companion matrix of `1 + x + ... + x^{m+1}` (size `m + 1 = p - 1`). -/
def cyc : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => if i.val = m then -1 else if j.val = i.val + 1 then 1 else 0

variable {R m}

theorem cyc_mulVec_last (x : Fin (m + 1) → R) : (cyc R m *ᵥ x) (Fin.last m) = -∑ j, x j := by
  simp [cyc, Matrix.mulVec, dotProduct]

theorem cyc_mulVec_lt (x : Fin (m + 1) → R) (i : Fin (m + 1)) (hi : i.val < m) :
    (cyc R m *ᵥ x) i = x ⟨i.val + 1, by omega⟩ := by
  simp only [cyc, Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg (Nat.ne_of_lt hi)]
  rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
  · simp
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h
    exact hj (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Fixed vectors of the companion matrix over any commutative ring: constant vectors `c`
with `(m + 2) c = 0`. -/
theorem cyc_fixed_iff (x : Fin (m + 1) → R) :
    cyc R m *ᵥ x = x ↔ ∃ c : R, (∀ i, x i = c) ∧ ((m + 2 : ℕ) : R) * c = 0 := by
  constructor
  · intro h
    have hstep : ∀ j (hj : j < m), x ⟨j + 1, by omega⟩ = x ⟨j, by omega⟩ := by
      intro j hj
      have := congrFun h ⟨j, by omega⟩
      rw [cyc_mulVec_lt x ⟨j, by omega⟩ hj] at this
      exact this
    have hall : ∀ j (hj : j ≤ m), x ⟨j, by omega⟩ = x ⟨0, by omega⟩ := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih => intro hj; rw [hstep j (by omega), ih (by omega)]
    have hconst : ∀ i, x i = x ⟨0, by omega⟩ := fun i => by
      simpa using hall i.val (Nat.le_of_lt_succ i.isLt)
    refine ⟨x ⟨0, by omega⟩, hconst, ?_⟩
    have hlast := congrFun h (Fin.last m)
    rw [cyc_mulVec_last] at hlast
    have hsum : ∑ j, x j = ((m + 1 : ℕ) : R) * x ⟨0, by omega⟩ := by
      rw [Finset.sum_congr rfl (fun j _ => hconst j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, hconst (Fin.last m)] at hlast
    push_cast at hlast ⊢
    linear_combination -hlast
  · rintro ⟨c, hc, hmc⟩
    funext i
    by_cases hi : i.val < m
    · rw [cyc_mulVec_lt x i hi, hc, hc]
    · have hil : i = Fin.last m := Fin.ext (by simp; omega)
      subst hil
      rw [cyc_mulVec_last, Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      push_cast at hmc ⊢
      linear_combination -hmc

/-- In characteristic zero, `V(O_K)^G = 0`. -/
theorem cyc_fixed_charZero [IsDomain R] [CharZero R] (x : Fin (m + 1) → R) :
    cyc R m *ᵥ x = x ↔ x = 0 := by
  rw [cyc_fixed_iff]
  constructor
  · rintro ⟨c, hc, hmc⟩
    have hne : ((m + 2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : c = 0 := (mul_eq_zero.mp hmc).resolve_left hne
    funext i
    simp [hc i, hc0]
  · intro hx
    exact ⟨0, fun i => by simp [hx], by simp⟩

/-- In characteristic `p = m + 2`, `(V_k)^G = k (1, ..., 1)`. -/
theorem cyc_fixed_charP [CharP R (m + 2)] (x : Fin (m + 1) → R) :
    cyc R m *ᵥ x = x ↔ ∃ c : R, ∀ i, x i = c := by
  rw [cyc_fixed_iff]
  constructor
  · rintro ⟨c, hc, _⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, by rw [CharP.cast_eq_zero, zero_mul]⟩

end Cyclotomic

/-- Theorem 5(1), trace step: a unit of trace zero exists iff `p ∈ Tr(m_L)`. Hypotheses: `Tr`
is `O_K`-linear with `Tr(u) = p u` on `O_K`, `O_L = O_K + m_L`, and elements of `O_K` whose image
is not in `m_L` are units. -/
theorem trace_unit_iff {OK OL : Type*} [CommRing OK] [CommRing OL] [Algebra OK OL]
    (Tr : OL →ₗ[OK] OK) (p : OK) (hTr : ∀ u, Tr (algebraMap OK OL u) = p * u)
    (mL : Ideal OL) (hm : mL ≠ ⊤) (hunit : ∀ u : OK, algebraMap OK OL u ∉ mL → IsUnit u)
    (hdec : ∀ f : OL, ∃ u : OK, f - algebraMap OK OL u ∈ mL) :
    (∃ f, f ∉ mL ∧ Tr f = 0) ↔ ∃ y ∈ mL, Tr y = p := by
  constructor
  · rintro ⟨f, hf, hTf⟩
    obtain ⟨u, hu⟩ := hdec f
    have hum : algebraMap OK OL u ∉ mL := by
      intro h
      apply hf
      have := mL.add_mem hu h
      simpa using this
    obtain ⟨U, rfl⟩ := hunit u hum
    refine ⟨algebraMap OK OL (-(↑U⁻¹ : OK)) * (f - algebraMap OK OL U), mL.mul_mem_left _ hu, ?_⟩
    rw [← Algebra.smul_def, map_smul, map_sub, hTf, hTr, smul_eq_mul]
    linear_combination p * (Units.inv_mul U)
  · rintro ⟨y, hy, hTy⟩
    refine ⟨1 - y, ?_, ?_⟩
    · intro h
      apply hm
      rw [Ideal.eq_top_iff_one]
      have := mL.add_mem h hy
      simpa using this
    · rw [map_sub, hTy, ← map_one (algebraMap OK OL), hTr, mul_one, sub_self]

/-- Theorem 5(1), threshold: with `Tr(m_L) = p_K^{⌊(d+1)/p⌋}`, `d = (p-1)(t+1)` and `e = v_K(p)`,
`p ∈ Tr(m_L)` iff `(p - 1) t < p e`. -/
theorem trace_threshold (p t e : ℕ) (hp : 2 ≤ p) :
    ((p - 1) * (t + 1) + 1) / p ≤ e ↔ (p - 1) * t < p * e := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul (by omega)]
  constructor <;> intro h <;> nlinarith

/-- Theorem 5(2): the jump `t = p e/(p - 1)` is an integer iff `(p - 1) ∣ e`. -/
theorem jump_dvd_iff (p e : ℕ) (hp : 2 ≤ p) :
    (∃ t, (p - 1) * t = p * e) ↔ (p - 1) ∣ e := by
  constructor
  · rintro ⟨t, ht⟩
    have hcop : Nat.Coprime (p - 1) p := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.coprime_self_add_right]
      exact Nat.coprime_one_right q
    exact hcop.dvd_of_dvd_mul_left ⟨t, ht.symm⟩
  · rintro ⟨e1, rfl⟩
    exact ⟨p * e1, by ring⟩

/-- Hensel step: for `2 ≤ j ≤ p - 1` and `e = (p - 1) e_1`, `v(C(p,j) ϖ^{j e_1}) ≥ e + j e_1 > p e_1`. -/
theorem hensel_binomial_bound (p j e1 : ℕ) (hp : 1 ≤ p) (hj : 2 ≤ j) (he1 : 1 ≤ e1) :
    p * e1 < (p - 1) * e1 + j * e1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

/-- Theorem 3(1): `|P| a_i + v_L(w_i) ≥ M + 1` with `M ≥ |P| a_max` forces `v_L(w_i) ≥ 1`. -/
theorem plateau_val (N a amax M w : ℤ) (ha : a ≤ amax) (hN : 0 ≤ N) (hM : N * amax ≤ M)
    (h : M + 1 ≤ N * a + w) : 1 ≤ w := by
  nlinarith [mul_le_mul_of_nonneg_left ha hN]

end

end YasudaWildMcKayWFunction
