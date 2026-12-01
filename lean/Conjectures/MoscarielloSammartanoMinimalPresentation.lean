import Mathlib

/-!
# Resolution of Moscariello–Sammartano Problem 6 / Conjecture 5.3

This file formalizes a complete proof of Problem 6 of
A. Moscariello and A. Sammartano, *Open problems on relations of numerical semigroups*
(`arXiv:2406.00790v3`, catalog ID `ARXM-30032`), equivalently Conjecture 5.3 of
A. Moscariello and A. Sammartano, *On minimal presentations of numerical monoids*,
*Bull. Lond. Math. Soc.* 57 (2025), 878–894 (`arXiv:2405.19810`).

## Main Results

For every integer `e ≥ 2`, define the explicit constants
- `cConst e = (2 ^ e / Nat.choose (2 * e) e) ^ (1 / e)`,
- `deltaConst e = (1 - cConst e) ^ e`,
- `thetaConst e = (1 - deltaConst e) ^ ((e - 1) / e) + (1 + deltaConst e) ^ ((e - 1) / e) - 1`,
- `thresholdR0 e = ⌊36 * e ^ 2 * (3 * e + 2) / (1 - cConst e) ^ (2 * e)⌋₊ + 1`.

We prove:
1. `thetaConst_le` and `thetaConst_lt_one`:
   `thetaConst e ≤ 1 - ((e - 1) / e ^ 2) * deltaConst e ^ 2 < 1`.
2. `limsup_T_div_D_le`:
   `Filter.limsup (fun m => (T e m : ℝ) / (D e m : ℝ)) Filter.atTop ≤ thetaConst e`.
3. `type_lt_D_of_ge_threshold` and `T_lt_D_of_ge_threshold`:
   For every `m ≥ Nat.choose (e + thresholdR0 e) e`, every numerical semigroup `Γ` with
   `edim Γ = e + 1` and `mult Γ = m` satisfies `type Γ < D e m`, hence `T e m < D e m`.
4. `moscariello_sammartano_conj_5_3`:
   For every fixed `e ≥ 3`, `∃ M, ∀ m ≥ M, T e m < D e m`.
-/

namespace MoscarielloSammartanoMinimalPresentation

open scoped BigOperators
open Finset Filter

/-! ### Section 1: Numerical Semigroups -/

/-- A numerical semigroup is a cofinite additive submonoid of `ℕ`. -/
structure NumericalSemigroup where
  carrier : AddSubmonoid ℕ
  cofinite : (carrier : Set ℕ)ᶜ.Finite

namespace NumericalSemigroup

instance : SetLike NumericalSemigroup ℕ where
  coe Γ := Γ.carrier
  coe_injective Γ₁ Γ₂ h := by
    cases Γ₁; cases Γ₂; congr; exact SetLike.coe_injective h

@[simp] lemma mem_carrier {Γ : NumericalSemigroup} {x : ℕ} : x ∈ Γ.carrier ↔ x ∈ Γ := Iff.rfl

lemma zero_mem (Γ : NumericalSemigroup) : (0 : ℕ) ∈ Γ := Γ.carrier.zero_mem

lemma add_mem {Γ : NumericalSemigroup} {a b : ℕ} (ha : a ∈ Γ) (hb : b ∈ Γ) : a + b ∈ Γ :=
  Γ.carrier.add_mem ha hb

/-- Every numerical semigroup contains all sufficiently large natural numbers. -/
lemma exists_forall_ge_mem (Γ : NumericalSemigroup) : ∃ N : ℕ, ∀ n ≥ N, n ∈ Γ := by
  by_cases h : ((Γ : Set ℕ)ᶜ).Nonempty
  · obtain ⟨M, hM⟩ := Γ.cofinite.bddAbove
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra hnot
    have hle : n ≤ M := hM hnot
    omega
  · refine ⟨0, fun n _ => ?_⟩
    by_contra hnot
    exact h ⟨n, hnot⟩

/-- The set of positive elements of a numerical semigroup is nonempty. -/
lemma pos_nonempty (Γ : NumericalSemigroup) : {x : ℕ | x ∈ Γ ∧ 0 < x}.Nonempty := by
  obtain ⟨N, hN⟩ := Γ.exists_forall_ge_mem
  exact ⟨N + 1, hN (N + 1) (Nat.le_succ N), Nat.succ_pos N⟩

/-- The multiplicity of `Γ`: its smallest positive element. -/
noncomputable def mult (Γ : NumericalSemigroup) : ℕ :=
  sInf {x : ℕ | x ∈ Γ ∧ 0 < x}

lemma mult_mem (Γ : NumericalSemigroup) : Γ.mult ∈ Γ :=
  (Nat.sInf_mem Γ.pos_nonempty).1

lemma mult_pos (Γ : NumericalSemigroup) : 0 < Γ.mult :=
  (Nat.sInf_mem Γ.pos_nonempty).2

lemma mult_le {Γ : NumericalSemigroup} {x : ℕ} (hx : x ∈ Γ) (hpos : 0 < x) : Γ.mult ≤ x :=
  Nat.sInf_le ⟨hx, hpos⟩

/-- The Apéry set of `Γ` with respect to its multiplicity `m`:
`{ w ∈ Γ | w - m ∉ Γ }`, phrased as `∀ x ∈ Γ, x + m ≠ w`. -/
def aperySet (Γ : NumericalSemigroup) : Set ℕ :=
  {w : ℕ | w ∈ Γ ∧ ∀ x ∈ Γ, x + Γ.mult ≠ w}

lemma zero_mem_aperySet (Γ : NumericalSemigroup) : 0 ∈ Γ.aperySet := by
  refine ⟨Γ.zero_mem, fun x _ hx => ?_⟩
  have := Γ.mult_pos
  omega

/-- Every residue class modulo `m = mult Γ` meets `Γ`, and its least element in `Γ`
lies in `aperySet Γ`. -/
lemma exists_unique_aperySet_mod (Γ : NumericalSemigroup) (r : ZMod Γ.mult) :
    ∃! w : ℕ, w ∈ Γ.aperySet ∧ (w : ZMod Γ.mult) = r := by
  have hm : 0 < Γ.mult := Γ.mult_pos
  have : NeZero Γ.mult := ⟨hm.ne'⟩
  obtain ⟨N, hN⟩ := Γ.exists_forall_ge_mem
  let S : Set ℕ := {x : ℕ | x ∈ Γ ∧ (x : ZMod Γ.mult) = r}
  have hS : S.Nonempty := by
    refine ⟨r.val + N * Γ.mult, hN _ ?_, ?_⟩
    · nlinarith [hm]
    · simp
  let w := sInf S
  have hwS : w ∈ S := Nat.sInf_mem hS
  have hw_ap : w ∈ Γ.aperySet := by
    refine ⟨hwS.1, fun x hx hxw => ?_⟩
    have hxS : x ∈ S := by
      refine ⟨hx, ?_⟩
      have hcast : ((x + Γ.mult : ℕ) : ZMod Γ.mult) = r := by simpa [hxw] using hwS.2
      simpa using hcast
    have hle : w ≤ x := Nat.sInf_le hxS
    omega
  refine ⟨w, ⟨hw_ap, hwS.2⟩, fun y ⟨hy_ap, hy_r⟩ => ?_⟩
  have hwy : w ≤ y := Nat.sInf_le ⟨hy_ap.1, hy_r⟩
  by_contra hne
  have hlt : w < y := lt_of_le_of_ne hwy (Ne.symm hne)
  have hmod : (w : ZMod Γ.mult) = (y : ZMod Γ.mult) := hwS.2.trans hy_r.symm
  have hdvd : Γ.mult ∣ (y - w) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hwy]
    exact sub_eq_zero.mpr hmod.symm
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hxmem : w + (k - 1) * Γ.mult ∈ Γ := by
    have hmul : (k - 1) * Γ.mult ∈ Γ := by
      rw [← smul_eq_mul]; exact Γ.carrier.nsmul_mem Γ.mult_mem (k - 1)
    exact Γ.add_mem hwS.1 hmul
  have heq : w + (k - 1) * Γ.mult + Γ.mult = y := by
    have h1 : (k - 1) * Γ.mult + Γ.mult = k * Γ.mult := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.succ_mul]
    have h3 : Γ.mult * k = k * Γ.mult := Nat.mul_comm _ _
    omega
  exact hy_ap.2 _ hxmem heq

/-- The Apéry set is finite and has cardinality `mult Γ`. -/
lemma aperySet_finite (Γ : NumericalSemigroup) : Γ.aperySet.Finite := by
  have hm : 0 < Γ.mult := Γ.mult_pos
  have : NeZero Γ.mult := ⟨hm.ne'⟩
  refine Set.Finite.of_finite_image (f := fun w : ℕ => (w : ZMod Γ.mult)) (Set.toFinite _) ?_
  intro a ha b hb hab
  obtain ⟨w, _, huniq⟩ := Γ.exists_unique_aperySet_mod (a : ZMod Γ.mult)
  exact (huniq a ⟨ha, rfl⟩).trans (huniq b ⟨hb, hab.symm⟩).symm

lemma ncard_aperySet (Γ : NumericalSemigroup) : Γ.aperySet.ncard = Γ.mult := by
  have hm : 0 < Γ.mult := Γ.mult_pos
  have : NeZero Γ.mult := ⟨hm.ne'⟩
  have hbij : Set.BijOn (fun w : ℕ => (w : ZMod Γ.mult)) Γ.aperySet Set.univ := by
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨w, _, huniq⟩ := Γ.exists_unique_aperySet_mod (a : ZMod Γ.mult)
      exact (huniq a ⟨ha, rfl⟩).trans (huniq b ⟨hb, hab.symm⟩).symm
    · intro r _
      obtain ⟨w, ⟨hw, hwr⟩, _⟩ := Γ.exists_unique_aperySet_mod r
      exact ⟨w, hw, hwr⟩
  rw [← hbij.injOn.ncard_image, hbij.image_eq, Set.ncard_univ, Nat.card_zmod]

/-- The minimal generating set of `Γ`: positive elements not expressible as a sum of two
positive elements of `Γ`. -/
def minGens (Γ : NumericalSemigroup) : Set ℕ :=
  {g : ℕ | g ∈ Γ ∧ 0 < g ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, 0 < a → 0 < b → a + b ≠ g}

lemma mult_mem_minGens (Γ : NumericalSemigroup) : Γ.mult ∈ Γ.minGens := by
  refine ⟨Γ.mult_mem, Γ.mult_pos, fun a ha b hb ha0 hb0 hab => ?_⟩
  have h1 := Γ.mult_le ha ha0
  have h2 := Γ.mult_le hb hb0
  omega

lemma minGens_subset_aperySet_insert (Γ : NumericalSemigroup) :
    Γ.minGens ⊆ insert Γ.mult Γ.aperySet := by
  intro g hg
  by_cases hgm : g = Γ.mult
  · exact Or.inl hgm
  · refine Or.inr ⟨hg.1, fun x hx hxm => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; exact hgm (by omega)
    · exact hg.2.2 x hx Γ.mult Γ.mult_mem (Nat.pos_of_ne_zero hx0) Γ.mult_pos hxm

lemma minGens_finite (Γ : NumericalSemigroup) : Γ.minGens.Finite :=
  (Γ.aperySet_finite.insert Γ.mult).subset Γ.minGens_subset_aperySet_insert

/-- Every element of `Γ` lies in the additive submonoid generated by `minGens Γ`. -/
lemma closure_minGens (Γ : NumericalSemigroup) : AddSubmonoid.closure Γ.minGens = Γ.carrier := by
  apply le_antisymm
  · exact AddSubmonoid.closure_le.mpr (fun g hg => hg.1)
  · intro x hx
    induction x using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn0 : n = 0
      · subst hn0; exact AddSubmonoid.zero_mem _
      · by_cases hmin : n ∈ Γ.minGens
        · exact AddSubmonoid.subset_closure hmin
        · have hnot : ¬ (∀ a ∈ Γ, ∀ b ∈ Γ, 0 < a → 0 < b → a + b ≠ n) := by
            intro hall
            exact hmin ⟨hx, Nat.pos_of_ne_zero hn0, hall⟩
          push Not at hnot
          obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hnot
          have ha' : a ∈ AddSubmonoid.closure Γ.minGens := ih a (by omega) ha
          have hb' : b ∈ AddSubmonoid.closure Γ.minGens := ih b (by omega) hb
          rw [← hab]
          exact AddSubmonoid.add_mem _ ha' hb'

/-- `minGens Γ` is contained in every generating set of `Γ`. -/
lemma minGens_subset_of_closure_eq {Γ : NumericalSemigroup} {S : Set ℕ}
    (hS : AddSubmonoid.closure S = Γ.carrier) : Γ.minGens ⊆ S := by
  intro g hg
  have hgcl : g ∈ AddSubmonoid.closure S := hS.symm ▸ hg.1
  refine AddSubmonoid.closure_induction
    (motive := fun x _ => x ∈ Γ.minGens → x ∈ S)
    (fun s hs _ => hs)
    (fun h0 => by exfalso; exact (Nat.lt_irrefl 0) h0.2.1)
    (fun x y hx hy ihx ihy hxy => ?_) hgcl hg
  have hxΓ : x ∈ Γ := by rw [← mem_carrier, ← hS]; exact hx
  have hyΓ : y ∈ Γ := by rw [← mem_carrier, ← hS]; exact hy
  by_cases hx0 : x = 0
  · subst hx0; simpa using ihy (by simpa using hxy)
  · by_cases hy0 : y = 0
    · subst hy0; simpa using ihx (by simpa using hxy)
    · exfalso
      exact hxy.2.2 x hxΓ y hyΓ (Nat.pos_of_ne_zero hx0) (Nat.pos_of_ne_zero hy0) rfl

/-- The embedding dimension of `Γ`: the cardinality of its minimal generating set. -/
noncomputable def edim (Γ : NumericalSemigroup) : ℕ :=
  Γ.minGens.ncard

lemma edim_le_mult (Γ : NumericalSemigroup) : Γ.edim ≤ Γ.mult := by
  have hsub : Γ.minGens \ {Γ.mult} ⊆ Γ.aperySet \ {0} := by
    intro g ⟨hg, hgm⟩
    refine ⟨?_, fun hg0 => by have := hg.2.1; simp_all⟩
    rcases Γ.minGens_subset_aperySet_insert hg with h | h
    · exact absurd h hgm
    · exact h
  have h1 : (Γ.minGens \ {Γ.mult}).ncard ≤ (Γ.aperySet \ {0}).ncard :=
    Set.ncard_le_ncard hsub (Γ.aperySet_finite.sdiff)
  have h2 : (Γ.minGens \ {Γ.mult}).ncard + 1 = Γ.minGens.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem Γ.mult_mem_minGens]
    have hpos : 0 < Γ.minGens.ncard :=
      (Set.ncard_pos Γ.minGens_finite).mpr ⟨Γ.mult, Γ.mult_mem_minGens⟩
    omega
  have h3 : (Γ.aperySet \ {0}).ncard + 1 = Γ.aperySet.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem Γ.zero_mem_aperySet]
    have hpos : 0 < Γ.aperySet.ncard :=
      (Set.ncard_pos Γ.aperySet_finite).mpr ⟨0, Γ.zero_mem_aperySet⟩
    omega
  have h4 := Γ.ncard_aperySet
  unfold edim
  omega

/-- The set of pseudo-Frobenius numbers of `Γ`, following the verbatim `ℤ \ Γ` definition
from Moscariello–Sammartano (`arXiv:2406.00790v3`): integers `p ∉ Γ` such that
`p + γ ∈ Γ` for all `γ ∈ Γ \ {0}`. -/
def pseudoFrobenius (Γ : NumericalSemigroup) : Set ℤ :=
  {p : ℤ | (∀ n ∈ Γ, (n : ℤ) ≠ p) ∧
    ∀ γ ∈ Γ, 0 < γ → ∃ n ∈ Γ, (n : ℤ) = p + (γ : ℤ)}

/-- When `edim Γ ≥ 2`, every pseudo-Frobenius number is strictly positive, so the `ℤ \ Γ`
and `ℕ \ Γ` definitions agree identically. -/
lemma pseudoFrobenius_pos {Γ : NumericalSemigroup} (he : 2 ≤ Γ.edim)
    {p : ℤ} (hp : p ∈ Γ.pseudoFrobenius) : 0 < p := by
  have hpne0 : p ≠ 0 := fun h0 => hp.1 0 Γ.zero_mem (by simp [h0])
  by_contra hle
  have hneg : p < 0 := lt_of_le_of_ne (not_lt.mp hle) hpne0
  obtain ⟨n, hnΓ, hneq⟩ := hp.2 Γ.mult Γ.mult_mem Γ.mult_pos
  have hn0 : n = 0 := by
    by_contra hne0
    have hmle : Γ.mult ≤ n := Γ.mult_le hnΓ (Nat.pos_of_ne_zero hne0)
    omega
  have hpm : p = -(Γ.mult : ℤ) := by omega
  have hother : (Γ.minGens \ {Γ.mult}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hcard : Γ.minGens.ncard ≤ 1 := by
      calc Γ.minGens.ncard ≤ ({Γ.mult} : Set ℕ).ncard :=
            Set.ncard_le_ncard hemp (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    unfold edim at he
    omega
  obtain ⟨g, hg, hgm⟩ := hother
  have hlt : Γ.mult < g := lt_of_le_of_ne (Γ.mult_le hg.1 hg.2.1) (Ne.symm hgm)
  obtain ⟨k, hkΓ, hkeq⟩ := hp.2 g hg.1 hg.2.1
  have hkpos : 0 < k := by omega
  have hsum : k + Γ.mult = g := by omega
  exact hg.2.2 k hkΓ Γ.mult Γ.mult_mem hkpos Γ.mult_pos hsum

/-- For `edim Γ ≥ 2`, `p ↦ (p + m).toNat` maps `pseudoFrobenius Γ` injectively into
`aperySet Γ \ {0}`. -/
lemma pseudoFrobenius_add_mult_mem_aperySet {Γ : NumericalSemigroup} (he : 2 ≤ Γ.edim)
    {p : ℤ} (hp : p ∈ Γ.pseudoFrobenius) :
    (p + (Γ.mult : ℤ)).toNat ∈ Γ.aperySet \ {0} := by
  have hppos : 0 < p := Γ.pseudoFrobenius_pos he hp
  obtain ⟨w, hwΓ, hweq⟩ := hp.2 Γ.mult Γ.mult_mem Γ.mult_pos
  have hw_toNat : (p + (Γ.mult : ℤ)).toNat = w := by omega
  rw [hw_toNat]
  refine ⟨⟨hwΓ, fun x hx hxm => ?_⟩, ?_⟩
  · exact hp.1 x hx (by omega)
  · intro hw0; subst hw0; omega

lemma pseudoFrobenius_finite (Γ : NumericalSemigroup) : Γ.pseudoFrobenius.Finite := by
  by_cases he : 2 ≤ Γ.edim
  · refine Set.Finite.of_finite_image (f := fun p : ℤ => (p + (Γ.mult : ℤ)).toNat)
      (Γ.aperySet_finite.subset (fun w hw => ?_)) ?_
    · rcases hw with ⟨p, hp, rfl⟩
      exact (Γ.pseudoFrobenius_add_mult_mem_aperySet he hp).1
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := Γ.pseudoFrobenius_pos he hp₁
      have h2 := Γ.pseudoFrobenius_pos he hp₂
      have h' : (p₁ + (Γ.mult : ℤ)).toNat = (p₂ + (Γ.mult : ℤ)).toNat := h
      omega
  · have hsub : Γ.pseudoFrobenius ⊆ {-(1 : ℤ)} := by
      intro p hp
      have hm1 : Γ.mult = 1 := by
        by_contra hne
        have hm2 : 2 ≤ Γ.mult := by have := Γ.mult_pos; omega
        obtain ⟨N, hN⟩ := Γ.exists_forall_ge_mem
        have hdiff : (Γ.minGens \ {Γ.mult}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          have hcl : Γ.carrier = AddSubmonoid.closure {Γ.mult} := by
            rw [← Γ.closure_minGens]
            have : Γ.minGens = {Γ.mult} := Set.Subset.antisymm hemp
              (Set.singleton_subset_iff.mpr Γ.mult_mem_minGens)
            rw [this]
          have hN1 : N * Γ.mult + 1 ∈ Γ := hN _ (by nlinarith)
          have hmem : N * Γ.mult + 1 ∈ AddSubmonoid.closure {Γ.mult} := hcl ▸ hN1
          have hdvd : Γ.mult ∣ (N * Γ.mult + 1) := by
            refine AddSubmonoid.closure_induction
              (motive := fun x _ => Γ.mult ∣ x)
              (fun s hs => by simp_all)
              (dvd_zero _)
              (fun _ _ _ _ ha hb => dvd_add ha hb) hmem
          have h1dvd : Γ.mult ∣ 1 := (Nat.dvd_add_right (dvd_mul_left Γ.mult N)).mp hdvd
          have := Nat.le_of_dvd Nat.one_pos h1dvd
          omega
        obtain ⟨g, hg, hgm⟩ := hdiff
        have hcard : 2 ≤ Γ.minGens.ncard := by
          calc 2 = ({Γ.mult, g} : Set ℕ).ncard := (Set.ncard_pair (Ne.symm hgm)).symm
            _ ≤ Γ.minGens.ncard := Set.ncard_le_ncard
              (Set.pair_subset Γ.mult_mem_minGens hg) Γ.minGens_finite
        exact he hcard
      have hall : ∀ n : ℕ, n ∈ Γ := fun n => by
        have h := Γ.carrier.nsmul_mem Γ.mult_mem n
        rw [hm1, smul_eq_mul, mul_one] at h
        exact h
      have hneg : p < 0 := by
        by_contra hge
        exact hp.1 p.toNat (hall _) (by omega)
      obtain ⟨n, _, hneq⟩ := hp.2 1 (hall 1) Nat.one_pos
      show p = -1
      omega
    exact (Set.finite_singleton _).subset hsub

/-- The type `t(Γ)` of a numerical semigroup `Γ`: the number of pseudo-Frobenius numbers. -/
noncomputable def type (Γ : NumericalSemigroup) : ℕ :=
  Γ.pseudoFrobenius.ncard

/-- For `edim Γ ≥ 2`, `type Γ ≤ mult Γ - 1`. -/
lemma type_le_mult_sub_one {Γ : NumericalSemigroup} (he : 2 ≤ Γ.edim) :
    Γ.type ≤ Γ.mult - 1 := by
  have h1 : Γ.pseudoFrobenius.ncard ≤ (Γ.aperySet \ {0}).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun p : ℤ => (p + (Γ.mult : ℤ)).toNat)
      (fun p hp => Γ.pseudoFrobenius_add_mult_mem_aperySet he hp) ?_
      (Γ.aperySet_finite.sdiff)
    intro p₁ hp₁ p₂ hp₂ h
    have hpos₁ := Γ.pseudoFrobenius_pos he hp₁
    have hpos₂ := Γ.pseudoFrobenius_pos he hp₂
    have h' : (p₁ + (Γ.mult : ℤ)).toNat = (p₂ + (Γ.mult : ℤ)).toNat := h
    omega
  rw [Set.ncard_sdiff_singleton_of_mem Γ.zero_mem_aperySet,
      Γ.ncard_aperySet] at h1
  exact h1

/-- Concrete witness semigroup `⟨m, m + 1, ..., m + e⟩` showing that for every `1 ≤ e < m`,
there exists a numerical semigroup with `edim Γ = e + 1` and `mult Γ = m`. -/
lemma exists_with_edim_mult {e m : ℕ} (he : 1 ≤ e) (hem : e < m) :
    ∃ Γ : NumericalSemigroup, Γ.edim = e + 1 ∧ Γ.mult = m := by
  let S : Set ℕ := Set.Icc m (m + e)
  let C : AddSubmonoid ℕ := AddSubmonoid.closure S
  have hC_ge : ∀ x ∈ C, x = 0 ∨ m ≤ x := by
    intro x hx
    refine AddSubmonoid.closure_induction
      (motive := fun y _ => y = 0 ∨ m ≤ y)
      (fun s hs => Or.inr hs.1)
      (Or.inl rfl)
      (fun a b _ _ ha hb => by rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega) hx
  have hm_mem : m ∈ C := AddSubmonoid.subset_closure ⟨le_rfl, by omega⟩
  have hm1_mem : m + 1 ∈ C := AddSubmonoid.subset_closure ⟨by omega, by omega⟩
  have hcofin : (C : Set ℕ)ᶜ.Finite := by
    refine (Set.finite_Iio (m * m)).subset ?_
    intro n hn
    by_contra hge
    simp only [Set.mem_Iio, not_lt] at hge
    have hq : m ≤ n / m := by
      have hmpos : 0 < m := by omega
      exact (Nat.le_div_iff_mul_le hmpos).mpr hge
    have hr : n % m < m := Nat.mod_lt n (by omega)
    have h1 : (n / m - n % m) * m ∈ C := by
      simpa [smul_eq_mul] using C.nsmul_mem hm_mem (n / m - n % m)
    have h2 : (n % m) * (m + 1) ∈ C := by
      simpa [smul_eq_mul] using C.nsmul_mem hm1_mem (n % m)
    have hsum : (n / m - n % m) * m + (n % m) * (m + 1) = n := by
      have hdiv := Nat.div_add_mod n m
      have hsub : n / m - n % m + n % m = n / m := Nat.sub_add_cancel (by omega)
      nlinarith
    exact hn (hsum ▸ C.add_mem h1 h2)
  let Γ : NumericalSemigroup := ⟨C, hcofin⟩
  have hmult : Γ.mult = m := by
    apply le_antisymm
    · exact Γ.mult_le hm_mem (by omega)
    · rcases hC_ge Γ.mult Γ.mult_mem with h0 | hle
      · exfalso; exact Γ.mult_pos.ne' h0
      · exact hle
  have hmin : Γ.minGens = S := by
    apply Set.Subset.antisymm
    · exact Γ.minGens_subset_of_closure_eq rfl
    · intro g hg
      have hg1 : m ≤ g := hg.1
      refine ⟨AddSubmonoid.subset_closure hg, by omega, fun a ha b hb ha0 hb0 hab => ?_⟩
      have ha' : m ≤ a := (hC_ge a ha).resolve_left (Nat.pos_iff_ne_zero.mp ha0)
      have hb' : m ≤ b := (hC_ge b hb).resolve_left (Nat.pos_iff_ne_zero.mp hb0)
      have hgle : g ≤ m + e := hg.2
      omega
  refine ⟨Γ, ?_, hmult⟩
  unfold edim
  rw [hmin]
  change (Set.Icc m (m + e)).ncard = e + 1
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

end NumericalSemigroup

/-! ### Section 2: Macaulay Binomial Representation, `D e m`, and `T e m` -/

/-- The `d`-th Macaulay binomial expansion of `n`, returning pairs `(n_k, k)` with
`n_d > n_{d-1} > ... > n_j ≥ j ≥ 1` and `∑ choose n_k k = n`. -/
def macaulayExpand : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | _, 0 => []
  | n + 1, d + 1 =>
    let a := Nat.findGreatest (fun k => Nat.choose k (d + 1) ≤ n + 1) (n + 1 + (d + 1))
    (a, d + 1) :: macaulayExpand (n + 1 - Nat.choose a (d + 1)) d

/-- The Macaulay lower-shadow operator `n_{⟨d⟩} = ∑ choose (n_k - 1) k`. -/
def macaulayLower (n d : ℕ) : ℕ :=
  ((macaulayExpand n d).map (fun p => Nat.choose (p.1 - 1) p.2)).sum

/-- Helper: `n < choose (n + d) d` for all `n ≥ 0` and `d ≥ 1`. -/
lemma lt_choose_add (n d : ℕ) (hd : 1 ≤ d) : n < Nat.choose (n + d) d := by
  have h1 : n + 1 = Nat.choose (n + 1) 1 := (Nat.choose_one_right (n + 1)).symm
  have h2 : Nat.choose (n + 1) 1 ≤ Nat.choose (n + d) d := by
    have hsym1 : Nat.choose (n + 1) 1 = Nat.choose (n + 1) n := Nat.choose_symm_add.symm
    have hsym2 : Nat.choose (n + d) d = Nat.choose (n + d) n := Nat.choose_symm_add.symm

    rw [hsym1, hsym2]
    exact Nat.choose_le_choose n (by omega)
  omega

/-- Strict monotonicity of `k ↦ choose k d` for `k ≥ d ≥ 1`. -/
lemma choose_lt_choose_succ {k d : ℕ} (hd : 1 ≤ d) (hk : d ≤ k) :
    Nat.choose k d < Nat.choose (k + 1) d := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [Nat.choose_succ_succ']
    have hpos : 0 < Nat.choose k d' := Nat.choose_pos (by omega)
    omega

/-- Predicate characterizing a canonical `d`-th Macaulay binomial representation of `n`. -/
def IsMacaulayRep : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | 0, _, l => l = []
  | _ + 1, 0, _ => False
  | n + 1, d + 1, l =>
    ∃ a t, l = (a, d + 1) :: t ∧ d + 1 ≤ a ∧ Nat.choose a (d + 1) ≤ n + 1 ∧
      IsMacaulayRep (n + 1 - Nat.choose a (d + 1)) d t ∧
      ∀ p ∈ t, p.1 < a

lemma isMacaulayRep_sum : ∀ {d n : ℕ} {l : List (ℕ × ℕ)},
    IsMacaulayRep n d l → (l.map (fun p => Nat.choose p.1 p.2)).sum = n := by
  intro d
  induction d with
  | zero =>
    intro n l h
    cases n with
    | zero => simp [IsMacaulayRep] at h; simp [h]
    | succ n' => exact False.elim h
  | succ d' ih =>
    intro n l h
    cases n with
    | zero => simp [IsMacaulayRep] at h; simp [h]
    | succ n' =>
      rcases h with ⟨a, t, rfl, _, hle, ht, _⟩
      simp only [List.map_cons, List.sum_cons, ih ht]
      omega

lemma isMacaulayRep_lt_choose : ∀ {d n a : ℕ} {l : List (ℕ × ℕ)},
    IsMacaulayRep n d l → d ≤ a → (∀ p ∈ l, p.1 < a) → n < Nat.choose a d := by
  intro d
  induction d with
  | zero =>
    intro n a l h _ _
    cases n with
    | zero => simp
    | succ n' => exact False.elim h
  | succ d' ih =>
    intro n a l h hda hall
    cases n with
    | zero => exact Nat.choose_pos hda
    | succ n' =>
      rcases h with ⟨b, t, rfl, hdb, hle, ht, htb⟩
      have hba : b < a := hall (b, d' + 1) (by simp)
      have hrem : n' + 1 - Nat.choose b (d' + 1) < Nat.choose b d' :=
        ih ht (by omega) htb
      have hsum : n' + 1 < Nat.choose (b + 1) (d' + 1) := by
        rw [Nat.choose_succ_succ']
        omega
      exact lt_of_lt_of_le hsum (Nat.choose_le_choose (d' + 1) (by omega))

/-- Existence: `macaulayExpand n d` is a valid `d`-th Macaulay representation whenever `d ≥ 1`
(or `n = 0`). -/
lemma macaulayExpand_isMacaulayRep : ∀ (d n : ℕ), (n = 0 ∨ 1 ≤ d) →
    IsMacaulayRep n d (macaulayExpand n d) := by
  intro d
  induction d with
  | zero =>
    intro n h
    rcases h with rfl | h1
    · simp [IsMacaulayRep, macaulayExpand]
    · omega
  | succ d' ih =>
    intro n _
    cases n with
    | zero => simp [IsMacaulayRep, macaulayExpand]
    | succ n' =>
      let P : ℕ → Prop := fun k => Nat.choose k (d' + 1) ≤ n' + 1
      let bound := n' + 1 + (d' + 1)
      let a := Nat.findGreatest P bound
      have hge : d' + 1 ≤ a := Nat.le_findGreatest (P := P) (n := bound) (by omega) (by
        show Nat.choose (d' + 1) (d' + 1) ≤ n' + 1
        rw [Nat.choose_self]; omega)
      have hPa : Nat.choose a (d' + 1) ≤ n' + 1 :=
        Nat.findGreatest_spec (P := P) (n := bound) (m := d' + 1) (by omega) (by
          show Nat.choose (d' + 1) (d' + 1) ≤ n' + 1
          rw [Nat.choose_self]; omega)
      have hbound_gt : n' + 1 < Nat.choose bound (d' + 1) := lt_choose_add (n' + 1) (d' + 1) (by omega)
      have ha_lt_bound : a < bound := by
        have hle_b : a ≤ bound := Nat.findGreatest_le bound
        by_contra hnot
        have heq : a = bound := by omega
        rw [heq] at hPa
        omega
      have hlt_succ : n' + 1 < Nat.choose (a + 1) (d' + 1) := by
        by_contra hnot
        push Not at hnot
        have hle := Nat.le_findGreatest (m := a + 1) (n := bound) (P := P) (by omega) hnot
        omega
      have hrem_lt : n' + 1 - Nat.choose a (d' + 1) < Nat.choose a d' := by
        rw [Nat.choose_succ_succ'] at hlt_succ
        omega
      have hrem_cond : n' + 1 - Nat.choose a (d' + 1) = 0 ∨ 1 ≤ d' := by
        cases d' with
        | zero =>
          left
          simp only [Nat.choose_zero_right] at hrem_lt
          omega
        | succ d'' => right; omega
      have htail := ih (n' + 1 - Nat.choose a (d' + 1)) hrem_cond
      refine ⟨a, macaulayExpand (n' + 1 - Nat.choose a (d' + 1)) d', rfl, hge, hPa, htail, ?_⟩
      intro p hp
      cases hd' : d' with
      | zero =>
        subst hd'
        have hr0 : n' + 1 - Nat.choose a 1 = 0 := by
          simp only [Nat.choose_zero_right, zero_add] at hrem_lt ⊢; omega
        rw [hr0] at hp
        simp [macaulayExpand] at hp
      | succ d'' =>
        subst hd'
        cases hr : n' + 1 - Nat.choose a (d'' + 2) with
        | zero =>
          rw [hr] at hp
          simp [macaulayExpand] at hp
        | succ r' =>
          rw [hr] at htail hp hrem_lt
          rcases htail with ⟨b, t, hteq, hdb, hble, _, htb⟩
          have hba : b < a := by
            by_contra hge_ba
            push Not at hge_ba
            have h1 : Nat.choose a (d'' + 1) ≤ Nat.choose b (d'' + 1) :=
              Nat.choose_le_choose _ hge_ba
            omega
          rw [hteq] at hp
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact hba
          · exact lt_trans (htb p hpt) hba

/-- Uniqueness of the `d`-th Macaulay binomial representation. -/
lemma isMacaulayRep_unique : ∀ {d n : ℕ} {l : List (ℕ × ℕ)},
    IsMacaulayRep n d l → l = macaulayExpand n d := by
  intro d
  induction d with
  | zero =>
    intro n l h
    cases n with
    | zero => simp [IsMacaulayRep] at h; simp [h, macaulayExpand]
    | succ n' => exact False.elim h
  | succ d' ih =>
    intro n l h
    cases n with
    | zero => simp [IsMacaulayRep] at h; simp [h, macaulayExpand]
    | succ n' =>
      rcases h with ⟨a, t, rfl, hda, hle, ht, hta⟩
      have hexp := macaulayExpand_isMacaulayRep (d' + 1) (n' + 1) (Or.inr (by omega))
      rcases hexp with ⟨a', t', heq', hda', hle', ht', hta'⟩
      have ha_eq : a = a' := by
        have h1 : n' + 1 < Nat.choose (a + 1) (d' + 1) := by
          rw [Nat.choose_succ_succ']
          have := isMacaulayRep_lt_choose ht (by omega) hta
          omega
        have h2 : n' + 1 < Nat.choose (a' + 1) (d' + 1) := by
          rw [Nat.choose_succ_succ']
          have := isMacaulayRep_lt_choose ht' (by omega) hta'
          omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : Nat.choose (a + 1) (d' + 1) ≤ Nat.choose a' (d' + 1) :=
            Nat.choose_le_choose _ (by omega)
          omega
        · have : Nat.choose (a' + 1) (d' + 1) ≤ Nat.choose a (d' + 1) :=
            Nat.choose_le_choose _ (by omega)
          omega
      subst ha_eq
      rw [heq']
      congr 1
      exact (ih ht).trans (ih ht').symm

/-- For `e, m : ℕ`, `macaulayBaseRank e m` is the unique `R` (when `1 ≤ e`, `1 ≤ m`)
such that `choose (e + R) R ≤ m < choose (e + R + 1) (R + 1)`. -/
def macaulayBaseRank (e m : ℕ) : ℕ :=
  Nat.findGreatest (fun k => Nat.choose (e + k) k ≤ m) m

/-- The Moscariello–Sammartano rank `r` with `choose (e + r - 1) (r - 1) ≤ m < choose (e + r) r`. -/
def macaulayRank (e m : ℕ) : ℕ :=
  macaulayBaseRank e m + 1

/-- The Moscariello–Sammartano upper bound `D(e, m) = C(e + r - 2, r - 1) + s_{⟨r⟩}`. -/
def D (e m : ℕ) : ℕ :=
  let r := macaulayRank e m
  let s := m - Nat.choose (e + r - 1) (r - 1)
  Nat.choose (e + r - 2) (r - 1) + macaulayLower s r

/-- The extremal type `T(e, m) = sup { t(Γ) | edim(Γ) = e + 1, mult(Γ) = m }`. -/
noncomputable def T (e m : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ Γ : NumericalSemigroup, Γ.edim = e + 1 ∧ Γ.mult = m ∧ Γ.type = t}

lemma macaulayBaseRank_spec {e m : ℕ} (he : 1 ≤ e) (hm : e < m) :
    1 ≤ macaulayBaseRank e m ∧
    Nat.choose (e + macaulayBaseRank e m) e ≤ m ∧
    m < Nat.choose (e + macaulayBaseRank e m + 1) e := by
  let P : ℕ → Prop := fun k => Nat.choose (e + k) k ≤ m
  let R := macaulayBaseRank e m
  have hRdef : R = Nat.findGreatest P m := rfl
  have h1 : 1 ≤ R := Nat.le_findGreatest (P := P) (n := m) (by omega) (by
    show Nat.choose (e + 1) 1 ≤ m
    rw [Nat.choose_one_right]; omega)
  have hPR : Nat.choose (e + R) R ≤ m :=
    Nat.findGreatest_spec (P := P) (n := m) (m := 1) (by omega) (by
      show Nat.choose (e + 1) 1 ≤ m
      rw [Nat.choose_one_right]; omega)
  have hm_lt : m < Nat.choose (e + m) m := by
    rw [Nat.add_comm e m]
    have hsym : Nat.choose (m + e) m = Nat.choose (m + e) e := Nat.choose_symm_add
    rw [hsym]
    exact lt_choose_add m e he
  have hR_lt_m : R < m := by
    have hle := Nat.findGreatest_le (P := P) m
    by_contra hnot
    have heq : R = m := by omega
    rw [heq] at hPR
    omega
  have hlt : m < Nat.choose (e + (R + 1)) (R + 1) := by
    by_contra hnot
    push Not at hnot
    have hle := Nat.le_findGreatest (m := R + 1) (n := m) (P := P) (by omega) hnot
    omega
  have hsym1 : Nat.choose (e + R) R = Nat.choose (e + R) e := Nat.choose_symm_add.symm
  have hsym2 : Nat.choose (e + (R + 1)) (R + 1) = Nat.choose (e + R + 1) e := by
    rw [show e + (R + 1) = e + R + 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  exact ⟨h1, hsym1 ▸ hPR, hsym2 ▸ hlt⟩

lemma macaulayBaseRank_ge_of_choose_le {e m R₀ : ℕ} (_he : 1 ≤ e) (hR₀ : R₀ ≤ m)
    (hle : Nat.choose (e + R₀) e ≤ m) : R₀ ≤ macaulayBaseRank e m := by
  have hsym : Nat.choose (e + R₀) R₀ = Nat.choose (e + R₀) e := Nat.choose_symm_add.symm
  exact Nat.le_findGreatest hR₀ (hsym ▸ hle)

lemma macaulayBaseRank_ge_of_choose_le' {e m R₀ : ℕ} (he : 1 ≤ e)
    (hle : Nat.choose (e + R₀) e ≤ m) : R₀ ≤ macaulayBaseRank e m := by
  have hR₀m : R₀ ≤ m := by
    have := lt_choose_add R₀ e he
    rw [Nat.add_comm R₀ e] at this
    omega
  exact macaulayBaseRank_ge_of_choose_le he hR₀m hle

lemma D_ge_choose {e m : ℕ} (he : 2 ≤ e) (hm : e < m) :
    Nat.choose (e + macaulayBaseRank e m - 1) (e - 1) ≤ D e m := by
  unfold D macaulayRank
  dsimp only
  set R := macaulayBaseRank e m
  have hR : 1 ≤ R := (macaulayBaseRank_spec (by omega) hm).1
  have h1 : e + (R + 1) - 2 = e + R - 1 := by omega
  have h2 : R + 1 - 1 = R := by omega
  rw [h1, h2]
  have hsym : Nat.choose (e + R - 1) R = Nat.choose (e + R - 1) (e - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym]
  exact Nat.le_add_right _ _

lemma type_le_T {e m : ℕ} (he : 1 ≤ e) (hm : e < m) {Γ : NumericalSemigroup}
    (hedim : Γ.edim = e + 1) (hmult : Γ.mult = m) : Γ.type ≤ T e m := by
  unfold T
  refine le_csSup ?_ ⟨Γ, hedim, hmult, rfl⟩
  refine ⟨m - 1, ?_⟩
  rintro t ⟨Γ', hed', hm', rfl⟩
  have h := Γ'.type_le_mult_sub_one (by omega)
  omega

lemma T_le_of_forall {e m B : ℕ} (he : 1 ≤ e) (hm : e < m)
    (hB : ∀ Γ : NumericalSemigroup, Γ.edim = e + 1 → Γ.mult = m → Γ.type ≤ B) :
    T e m ≤ B := by
  unfold T
  obtain ⟨Γ₀, h1, h2⟩ := NumericalSemigroup.exists_with_edim_mult he hm
  refine csSup_le ⟨Γ₀.type, Γ₀, h1, h2, rfl⟩ ?_
  rintro t ⟨Γ, hed, hmu, rfl⟩
  exact hB Γ hed hmu

lemma T_lt_of_forall {e m B : ℕ} (he : 1 ≤ e) (hm : e < m)
    (hB : ∀ Γ : NumericalSemigroup, Γ.edim = e + 1 → Γ.mult = m → Γ.type < B) :
    T e m < B := by
  have hle : T e m ≤ B - 1 := T_le_of_forall he hm (fun Γ hed hmu => by
    have := hB Γ hed hmu; omega)
  obtain ⟨Γ₀, h1, h2⟩ := NumericalSemigroup.exists_with_edim_mult he hm
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hB Γ₀ h1 h2)
  omega

/-! ### Section 3: Discrete Simplex, Stars-and-Bars, and Binomial Bounds -/

/-- The discrete `e`-simplex `Δ_k = { α : Fin e → ℕ | ∑ i, α i ≤ k }`. -/
def simplex (e k : ℕ) : Finset (Fin e → ℕ) :=
  (Fintype.piFinset (fun _ : Fin e => Finset.range (k + 1))).filter (fun α => ∑ i, α i ≤ k)

/-- The `d`-th homogeneous layer `{ α : Fin e → ℕ | ∑ i, α i = d }`. -/
def simplexLayer (e d : ℕ) : Finset (Fin e → ℕ) :=
  (simplex e d).filter (fun α => ∑ i, α i = d)

/-- The positive `e`-simplex `{ α : Fin e → ℕ | (∀ i, 0 < α i) ∧ ∑ i, α i ≤ k }`. -/
def posSimplex (e k : ℕ) : Finset (Fin e → ℕ) :=
  (simplex e k).filter (fun α => ∀ i, 0 < α i)

lemma mem_simplex {e k : ℕ} {α : Fin e → ℕ} :
    α ∈ simplex e k ↔ ∑ i, α i ≤ k := by
  simp only [simplex, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hi : α i ≤ ∑ j, α j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega

lemma mem_simplexLayer {e d : ℕ} {α : Fin e → ℕ} :
    α ∈ simplexLayer e d ↔ ∑ i, α i = d := by
  simp only [simplexLayer, mem_filter, mem_simplex]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨le_of_eq h, h⟩

lemma mem_posSimplex {e k : ℕ} {α : Fin e → ℕ} :
    α ∈ posSimplex e k ↔ (∀ i, 0 < α i) ∧ ∑ i, α i ≤ k := by
  simp only [posSimplex, mem_filter, mem_simplex, and_comm]

lemma sum_range_choose_add (e k : ℕ) :
    ∑ b ∈ Finset.range (k + 1), Nat.choose (e + b) e = Nat.choose (e + 1 + k) (e + 1) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : e + 1 + (k' + 1) = (e + (k' + 1)) + 1 := by omega
    have h2 : e + 1 + k' = e + (k' + 1) := by omega
    rw [h1, h2, Nat.choose_succ_succ']
    omega

/-- Stars-and-bars: `|Δ_k| = choose (e + k) e`. -/
lemma card_simplex (e k : ℕ) : (simplex e k).card = Nat.choose (e + k) e := by
  induction e generalizing k with
  | zero =>
    have h1 : simplex 0 k = {Fin.elim0} := by
      ext α
      simp [mem_simplex, Subsingleton.elim α Fin.elim0]
    rw [h1]; simp
  | succ e' ih =>
    let T := (Finset.range (k + 1)).sigma (fun a => simplex e' (k - a))
    have hcard : (simplex (e' + 1) k).card = T.card := by
      refine Finset.card_bij (fun α _ => (⟨α 0, Fin.tail α⟩ : Σ _ : ℕ, Fin e' → ℕ)) ?_ ?_ ?_
      · intro α hα
        rw [mem_simplex] at hα
        rw [Fin.sum_univ_succ] at hα
        simp only [T, mem_sigma, mem_range, mem_simplex, Fin.tail]
        exact ⟨by omega, by omega⟩
      · intro α₁ _ α₂ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        funext i
        refine Fin.cases ?_ ?_ i
        · exact h.1
        · intro j; exact congrFun h.2 j
      · intro ⟨a, β⟩ h
        simp only [T, mem_sigma, mem_range, mem_simplex] at h
        refine ⟨Fin.cons a β, ?_, ?_⟩
        · rw [mem_simplex, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · simp [Fin.tail_cons]
    rw [hcard, Finset.card_sigma]
    simp_rw [ih]
    have href : ∑ a ∈ Finset.range (k + 1), Nat.choose (e' + (k - a)) e' =
        ∑ b ∈ Finset.range (k + 1), Nat.choose (e' + b) e' := by
      simpa using Finset.sum_range_reflect (fun b => Nat.choose (e' + b) e') (k + 1)
    rw [href, sum_range_choose_add]

lemma card_simplexLayer {e : ℕ} (he : 1 ≤ e) (d : ℕ) :
    (simplexLayer e d).card = Nat.choose (e + d - 1) d := by
  cases d with
  | zero =>
    have h : simplexLayer e 0 = {0} := by
      ext α
      simp only [mem_simplexLayer, mem_singleton]
      constructor
      · intro hsum
        funext i
        have := single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (mem_univ i)
        show α i = 0
        omega

      · rintro rfl; simp
    rw [h]; simp
  | succ d' =>
    have hunion : simplex e (d' + 1) = simplex e d' ∪ simplexLayer e (d' + 1) := by
      ext α
      simp only [mem_union, mem_simplex, mem_simplexLayer]
      omega
    have hdisj : Disjoint (simplex e d') (simplexLayer e (d' + 1)) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      rw [mem_simplex] at h1
      rw [mem_simplexLayer] at h2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, card_simplex, card_simplex] at hcard
    have hpas : Nat.choose (e + (d' + 1)) e =
        Nat.choose (e + d') (e - 1) + Nat.choose (e + d') e := by
      cases e with
      | zero => omega
      | succ e' =>
        have h1 : e' + 1 + (d' + 1) = (e' + 1 + d') + 1 := by omega
        rw [h1, Nat.choose_succ_succ']
        simp
    have hsym : Nat.choose (e + d') (e - 1) = Nat.choose (e + (d' + 1) - 1) (d' + 1) := by
      have hsub : e + d' - (e - 1) = d' + 1 := by omega
      have h1 : e + (d' + 1) - 1 = e + d' := by omega
      rw [h1, ← hsub]
      exact (Nat.choose_symm (by omega)).symm
    omega

lemma card_posSimplex (e k : ℕ) : (posSimplex e k).card = Nat.choose k e := by
  by_cases hke : k < e
  · have hemp : posSimplex e k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      rw [mem_posSimplex] at hα
      have hsum : e ≤ ∑ i : Fin e, α i := by
        calc e = ∑ _i : Fin e, (1 : ℕ) := by simp
          _ ≤ ∑ i : Fin e, α i := Finset.sum_le_sum (fun i _ => hα.1 i)
      omega
    rw [hemp, card_empty, Nat.choose_eq_zero_of_lt hke]
  · push Not at hke
    have hbij : (posSimplex e k).card = (simplex e (k - e)).card := by
      refine Finset.card_bij (fun α _ i => α i - 1) ?_ ?_ ?_
      · intro α hα
        rw [mem_posSimplex] at hα
        rw [mem_simplex]
        have hsum : ∑ i : Fin e, (α i - 1) + e = ∑ i : Fin e, α i := by
          have : ∑ i : Fin e, (α i - 1 + 1) = ∑ i : Fin e, α i :=
            Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hα.1 i))
          simpa [Finset.sum_add_distrib] using this
        omega
      · intro α₁ h₁ α₂ h₂ heq
        rw [mem_posSimplex] at h₁ h₂
        funext i
        have hi := congrFun heq i
        have := h₁.1 i
        have := h₂.1 i
        omega
      · intro β hβ
        rw [mem_simplex] at hβ
        refine ⟨fun i => β i + 1, ?_, ?_⟩
        · rw [mem_posSimplex]
          refine ⟨fun i => Nat.succ_pos _, ?_⟩
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          omega
        · funext i; simp
    rw [hbij, card_simplex, Nat.add_sub_of_le hke]

/-- Elementary binomial lower bound: `(k + 1)^d ≤ d! * choose (d + k) d`. -/
lemma pow_le_factorial_mul_choose (d k : ℕ) :
    (k + 1) ^ d ≤ d.factorial * Nat.choose (d + k) d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc (k + 1) ^ d = ∏ _i ∈ Finset.range d, (k + 1) := by simp
    _ ≤ ∏ i ∈ Finset.range d, (d + k - i) := by
      refine Finset.prod_le_prod' (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      omega

lemma pow_le_factorial_mul_choose' (d k : ℕ) :
    k ^ d ≤ d.factorial * Nat.choose (d + k) d :=
  le_trans (Nat.pow_le_pow_left (Nat.le_succ k) d) (pow_le_factorial_mul_choose d k)

/-- Elementary binomial upper bound: `d! * choose (d + k) d ≤ (k + d)^d`. -/
lemma factorial_mul_choose_le_pow (d k : ℕ) :
    d.factorial * Nat.choose (d + k) d ≤ (k + d) ^ d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc ∏ i ∈ Finset.range d, (d + k - i)
      ≤ ∏ _i ∈ Finset.range d, (k + d) := by
        refine Finset.prod_le_prod' (fun i _ => ?_); omega
    _ = (k + d) ^ d := by simp

/-! ### Section 4: Lemma 1 (Reduction to a Lattice-Packing Order Ideal) -/

/-- Order ideal (downward-closed finite subset) in `ℕ^e`. -/
def IsOrderIdeal {e : ℕ} (A : Finset (Fin e → ℕ)) : Prop :=
  ∀ α ∈ A, ∀ β : Fin e → ℕ, (∀ i, β i ≤ α i) → β ∈ A

/-- Maximal elements of `A ⊆ ℕ^e`. -/
def maxElements {e : ℕ} (A : Finset (Fin e → ℕ)) : Finset (Fin e → ℕ) :=
  A.filter (fun α => ∀ i : Fin e, α + Pi.single i 1 ∉ A)

/-- Strict lexicographic order on `Fin e → ℕ`. -/
def lexLT {e : ℕ} (a b : Fin e → ℕ) : Prop :=
  ∃ i : Fin e, (∀ j : Fin e, j < i → a j = b j) ∧ a i < b i

lemma lexLT_irrefl {e : ℕ} (a : Fin e → ℕ) : ¬ lexLT a a := by
  rintro ⟨i, _, hi⟩
  exact Nat.lt_irrefl _ hi

lemma lexLT_wf (e : ℕ) : WellFounded (@lexLT e) := by
  induction e with
  | zero =>
    refine ⟨fun a => Acc.intro a (fun b hb => ?_)⟩
    rcases hb with ⟨i, _⟩
    exact Fin.elim0 i
  | succ e' ih =>
    have hsub : Subrelation (@lexLT (e' + 1))
        (InvImage (Prod.Lex (· < ·) (@lexLT e')) (fun a => (a 0, Fin.tail a))) := by
      intro a b ⟨i, heq, hlt⟩
      refine Fin.cases ?_ ?_ i heq hlt
      · intro _ h0
        exact Prod.Lex.left _ _ h0
      · intro j hj hltj
        have h0 : a 0 = b 0 := hj 0 (Fin.succ_pos j)
        rw [InvImage, h0]
        refine Prod.Lex.right (b 0) ⟨j, ?_, hltj⟩
        intro k hk
        exact hj k.succ (Fin.succ_lt_succ_iff.mpr hk)
    exact Subrelation.wf hsub (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf ih))

lemma lexLT_add_right {e : ℕ} {a b : Fin e → ℕ} (c : Fin e → ℕ) (h : lexLT a b) :
    lexLT (a + c) (b + c) := by
  rcases h with ⟨i, heq, hlt⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [heq j hj]
  · simp [hlt]

lemma lexLT_total {e : ℕ} {a b : Fin e → ℕ} (hne : a ≠ b) : lexLT a b ∨ lexLT b a := by
  have hex : ∃ i : Fin e, a i ≠ b i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let S : Finset (Fin e) := Finset.univ.filter (fun i => a i ≠ b i)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let i := S.min' hSne
  have hiS : i ∈ S := Finset.min'_mem S hSne
  have hine : a i ≠ b i := (mem_filter.mp hiS).2
  have hlt_eq : ∀ j : Fin e, j < i → a j = b j := by
    intro j hj
    by_contra hne'
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ j, hne'⟩
    have hle := Finset.min'_le S j hjS
    exact not_le_of_gt hj hle
  rcases lt_or_gt_of_ne hine with h1 | h2
  · exact Or.inl ⟨i, hlt_eq, h1⟩
  · exact Or.inr ⟨i, fun j hj => (hlt_eq j hj).symm, h2⟩

/-- **Lemma 1 (Reduction to a Lattice-Packing Order Ideal):**
For every numerical semigroup `Γ` with `edim Γ = e + 1` (`e ≥ 2`) and `mult Γ = m`, there exist
a subgroup `L ≤ (Fin e → ℤ)` of index `m` and a finite nonempty order ideal `A ⊆ ℕ^e` of
cardinality `m` such that `0 ∈ A`, `(A - A) ∩ L = {0}`, and `Γ.type ≤ (maxElements A).card`. -/
lemma lex_order_ideal_of_semigroup {e m : ℕ} (he : 2 ≤ e) (Γ : NumericalSemigroup)
    (hedim : Γ.edim = e + 1) (hmult : Γ.mult = m) :
    ∃ (L : AddSubgroup (Fin e → ℤ)) (A : Finset (Fin e → ℕ)),
      L.index = m ∧
      A.card = m ∧
      (0 : Fin e → ℕ) ∈ A ∧
      IsOrderIdeal A ∧
      (∀ α ∈ A, ∀ β ∈ A, (fun i => (α i : ℤ) - (β i : ℤ)) ∈ L → α = β) ∧
      Γ.type ≤ (maxElements A).card := by
  classical
  have hm_pos : 0 < m := hmult ▸ Γ.mult_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  -- Enumerate the `e` non-multiplicity minimal generators `g : Fin e → ℕ`.
  let otherFin : Finset ℕ := (Γ.minGens_finite.toFinset).erase m
  have hother_card : otherFin.card = e := by
    have hmem : m ∈ Γ.minGens_finite.toFinset := by
      rw [Set.Finite.mem_toFinset, ← hmult]; exact Γ.mult_mem_minGens
    have hcard : Γ.minGens_finite.toFinset.card = e + 1 := by
      rw [← Set.ncard_eq_toFinset_card _ Γ.minGens_finite]
      exact hedim
    rw [Finset.card_erase_of_mem hmem, hcard]
    omega
  let gEmb : Fin e ↪o ℕ := otherFin.orderEmbOfFin hother_card
  let g : Fin e → ℕ := fun i => gEmb i
  have hg_mem : ∀ i : Fin e, g i ∈ Γ.minGens := fun i => by
    have h1 : g i ∈ otherFin := Finset.orderEmbOfFin_mem otherFin hother_card i
    exact (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase h1)
  have hg_gt : ∀ i : Fin e, m < g i := fun i => by
    have h1 : g i ∈ otherFin := Finset.orderEmbOfFin_mem otherFin hother_card i
    have hne : g i ≠ m := Finset.ne_of_mem_erase h1
    have hle : m ≤ g i := hmult ▸ Γ.mult_le (hg_mem i).1 (hg_mem i).2.1
    omega
  -- Every `w ∈ Γ` can be written as `a₀ * m + ∑ i, α i * g i`.
  have hgen : ∀ w ∈ Γ, ∃ (a₀ : ℕ) (α : Fin e → ℕ), a₀ * m + ∑ i, α i * g i = w := by
    intro w hw
    have hwcl : w ∈ AddSubmonoid.closure Γ.minGens := Γ.closure_minGens.symm ▸ hw
    refine AddSubmonoid.closure_induction
      (motive := fun x _ => ∃ (a₀ : ℕ) (α : Fin e → ℕ), a₀ * m + ∑ i, α i * g i = x)
      ?_ ?_ ?_ hwcl
    · intro s hs
      by_cases hsm : s = m
      · refine ⟨1, 0, ?_⟩; simp [hsm]
      · have hsother : s ∈ otherFin := Finset.mem_erase.mpr ⟨hsm, (Set.Finite.mem_toFinset _).mpr hs⟩
        have hrange : s ∈ Set.range g := by
          have : Set.range gEmb = (otherFin : Set ℕ) := Finset.range_orderEmbOfFin otherFin hother_card
          rw [this]; exact hsother
        obtain ⟨i, hi⟩ := hrange
        refine ⟨0, Pi.single i 1, ?_⟩
        rw [← hi]
        simp [Pi.single_apply]
    · exact ⟨0, 0, by simp⟩
    · rintro x y _ _ ⟨a₁, α₁, h₁⟩ ⟨a₂, α₂, h₂⟩
      refine ⟨a₁ + a₂, α₁ + α₂, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      omega
  -- Define the homomorphism `φ : (Fin e → ℤ) →+ ZMod m` and lattice `L = φ.ker`.
  let φ : (Fin e → ℤ) →+ ZMod m :=
    { toFun := fun v => ∑ i : Fin e, (v i : ZMod m) * (g i : ZMod m)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
  let L : AddSubgroup (Fin e → ℤ) := φ.ker
  -- `φ` is surjective because `Γ` contains consecutive integers `N` and `N + 1`.
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨N, hN⟩ := Γ.exists_forall_ge_mem
    obtain ⟨a₁, α₁, h₁⟩ := hgen N (hN N le_rfl)
    obtain ⟨a₂, α₂, h₂⟩ := hgen (N + 1) (hN (N + 1) (Nat.le_succ N))
    let c : Fin e → ℤ := fun i => (α₂ i : ℤ) - (α₁ i : ℤ)
    have hφc : φ c = 1 := by
      have hcast1 : ((a₁ * m + ∑ i, α₁ i * g i : ℕ) : ZMod m) = (N : ZMod m) := by rw [h₁]
      have hcast2 : ((a₂ * m + ∑ i, α₂ i * g i : ℕ) : ZMod m) = ((N + 1 : ℕ) : ZMod m) := by rw [h₂]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, ZMod.natCast_self, mul_zero,
        zero_add, Nat.cast_one] at hcast1 hcast2
      show ∑ i : Fin e, (((α₂ i : ℤ) - (α₁ i : ℤ) : ℤ) : ZMod m) * (g i : ZMod m) = 1
      simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, hcast1, hcast2]
      ring
    intro r
    refine ⟨r.val • c, ?_⟩
    rw [map_nsmul, hφc, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hL_index : L.index = m := by
    rw [AddSubgroup.index_eq_card]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv).trans
      (Nat.card_zmod m)

  -- For every `w ∈ Γ.aperySet`, `F w = { α | ∑ i, α i * g i = w }` is nonempty.
  let F : ℕ → Set (Fin e → ℕ) := fun w => {α : Fin e → ℕ | ∑ i, α i * g i = w}
  have hF_ne : ∀ w ∈ Γ.aperySet, (F w).Nonempty := by
    intro w hw
    obtain ⟨a₀, α, hα⟩ := hgen w hw.1
    have ha0 : a₀ = 0 := by
      by_contra hne
      have hpos : 0 < a₀ := Nat.pos_of_ne_zero hne
      have hxmem : (a₀ - 1) * m + ∑ i, α i * g i ∈ Γ := by
        have h1 : (a₀ - 1) * m ∈ Γ := by
          simpa [smul_eq_mul, hmult] using Γ.carrier.nsmul_mem Γ.mult_mem (a₀ - 1)
        have h2 : ∑ i, α i * g i ∈ Γ :=
          Γ.carrier.sum_mem (fun i _ => by
            simpa [smul_eq_mul] using Γ.carrier.nsmul_mem (hg_mem i).1 (α i))
        exact Γ.add_mem h1 h2
      have hsum : (a₀ - 1) * m + ∑ i, α i * g i + Γ.mult = w := by
        rw [hmult]
        have : (a₀ - 1) * m + m = a₀ * m := by
          cases a₀ with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        omega
      exact hw.2 _ hxmem hsum
    subst ha0
    exact ⟨α, show ∑ i, α i * g i = w by simpa using hα⟩
  -- Define `u(w)` as the lex-minimal factorization of `w` using `WellFounded.min`.
  let u : ℕ → (Fin e → ℕ) := fun w =>
    if h : (F w).Nonempty then (lexLT_wf e).min (F w) h else 0
  have hu_mem : ∀ w ∈ Γ.aperySet, ∑ i, u w i * g i = w := by
    intro w hw
    have hne := hF_ne w hw
    simp only [u, dif_pos hne]
    exact (lexLT_wf e).min_mem (F w) hne
  have hu_min : ∀ w ∈ Γ.aperySet, ∀ α : Fin e → ℕ, ∑ i, α i * g i = w → ¬ lexLT α (u w) := by
    intro w hw α hα
    have hne := hF_ne w hw
    simp only [u, dif_pos hne]
    exact (lexLT_wf e).not_lt_min (F w) (show α ∈ F w from hα)
  have hu_eq : ∀ w ∈ Γ.aperySet, ∀ α : Fin e → ℕ, ∑ i, α i * g i = w →
      (∀ β : Fin e → ℕ, ∑ i, β i * g i = w → ¬ lexLT β α) → α = u w := by
    intro w hw α hα hmin
    by_contra hne
    rcases lexLT_total hne with h1 | h2
    · exact hu_min w hw α hα h1
    · exact hmin (u w) (hu_mem w hw) h2
  -- Define `A = image u (aperySet Γ)`.
  let apFin : Finset ℕ := Γ.aperySet_finite.toFinset
  let A : Finset (Fin e → ℕ) := apFin.image u
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injOn]
    · change Γ.aperySet_finite.toFinset.card = m
      rw [← Set.ncard_eq_toFinset_card _ Γ.aperySet_finite, Γ.ncard_aperySet, hmult]
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hw₁ hw₂
      rw [← hu_mem w₁ hw₁, ← hu_mem w₂ hw₂, heq]
  have hzero_A : (0 : Fin e → ℕ) ∈ A := by
    have hu0 : u 0 = 0 := by
      symm
      apply hu_eq 0 Γ.zero_mem_aperySet 0 (by simp)
      intro β _ ⟨i, _, hlt⟩
      exact Nat.not_lt_zero _ hlt
    rw [← hu0]
    exact Finset.mem_image_of_mem u ((Set.Finite.mem_toFinset _).mpr Γ.zero_mem_aperySet)
  -- `A` is an order ideal.
  have hA_ideal : IsOrderIdeal A := by
    intro α hα β hβα
    rw [Finset.mem_image] at hα
    obtain ⟨w, hw_fin, rfl⟩ := hα
    have hw : w ∈ Γ.aperySet := (Set.Finite.mem_toFinset _).mp hw_fin
    let γ : Fin e → ℕ := fun i => u w i - β i
    have hβγ : β + γ = u w := by
      funext i; simp only [Pi.add_apply, γ]; exact Nat.add_sub_of_le (hβα i)
    let w' : ℕ := ∑ i, β i * g i
    have hw'_mem : w' ∈ Γ :=
      Γ.carrier.sum_mem (fun i _ => by
        simpa [smul_eq_mul] using Γ.carrier.nsmul_mem (hg_mem i).1 (β i))
    have hγ_mem : ∑ i, γ i * g i ∈ Γ :=
      Γ.carrier.sum_mem (fun i _ => by
        simpa [smul_eq_mul] using Γ.carrier.nsmul_mem (hg_mem i).1 (γ i))
    have hsum_eq : w' + ∑ i, γ i * g i = w := by
      have : ∑ i, (β i + γ i) * g i = w := by
        simpa [← hβγ] using hu_mem w hw
      simpa [add_mul, Finset.sum_add_distrib, w'] using this
    have hw'_ap : w' ∈ Γ.aperySet := by
      refine ⟨hw'_mem, fun x hx hxm => ?_⟩
      have hx' : x + ∑ i, γ i * g i ∈ Γ := Γ.add_mem hx hγ_mem
      exact hw.2 _ hx' (by omega)
    have hβ_eq : β = u w' := by
      apply hu_eq w' hw'_ap β rfl
      intro β' hβ' hlt
      have hα' : ∑ i, (β' + γ) i * g i = w := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hβ', hsum_eq]
      have hlt' : lexLT (β' + γ) (u w) := hβγ ▸ lexLT_add_right γ hlt
      exact hu_min w hw (β' + γ) hα' hlt'
    rw [hβ_eq]
    exact Finset.mem_image_of_mem u ((Set.Finite.mem_toFinset _).mpr hw'_ap)
  -- Lattice packing `(A - A) ∩ L = {0}`.
  have hpack : ∀ α ∈ A, ∀ β ∈ A, (fun i => (α i : ℤ) - (β i : ℤ)) ∈ L → α = β := by
    intro α hα β hβ hdiff
    rw [Finset.mem_image] at hα hβ
    obtain ⟨w₁, hw₁_fin, rfl⟩ := hα
    obtain ⟨w₂, hw₂_fin, rfl⟩ := hβ
    have hw₁ : w₁ ∈ Γ.aperySet := (Set.Finite.mem_toFinset _).mp hw₁_fin
    have hw₂ : w₂ ∈ Γ.aperySet := (Set.Finite.mem_toFinset _).mp hw₂_fin
    have hφ0 : φ (fun i => (u w₁ i : ℤ) - (u w₂ i : ℤ)) = 0 := hdiff
    have hmod : (w₁ : ZMod m) = (w₂ : ZMod m) := by
      have h1 : (w₁ : ZMod m) = ∑ i, (u w₁ i : ZMod m) * (g i : ZMod m) := by
        have := congrArg (Nat.cast : ℕ → ZMod m) (hu_mem w₁ hw₁)
        push_cast at this
        exact this.symm
      have h2 : (w₂ : ZMod m) = ∑ i, (u w₂ i : ZMod m) * (g i : ZMod m) := by
        have := congrArg (Nat.cast : ℕ → ZMod m) (hu_mem w₂ hw₂)
        push_cast at this
        exact this.symm
      rw [h1, h2]
      apply sub_eq_zero.mp
      simpa [φ, sub_mul, Finset.sum_sub_distrib] using hφ0
    have hw_eq : w₁ = w₂ := by
      subst hmult
      obtain ⟨w, _, huniq⟩ := Γ.exists_unique_aperySet_mod (w₁ : ZMod Γ.mult)
      exact (huniq w₁ ⟨hw₁, rfl⟩).trans (huniq w₂ ⟨hw₂, hmod.symm⟩).symm
    rw [hw_eq]
  -- `Γ.type ≤ (maxElements A).card`.
  have htype : Γ.type ≤ (maxElements A).card := by
    have he2 : 2 ≤ Γ.edim := by omega
    have hcard_le : Γ.pseudoFrobenius.ncard ≤ ((maxElements A : Set (Fin e → ℕ))).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun p : ℤ => u (p + (Γ.mult : ℤ)).toNat)
        ?_ ?_ (Finset.finite_toSet _)
      · intro p hp
        have hw : (p + (Γ.mult : ℤ)).toNat ∈ Γ.aperySet :=
          (Γ.pseudoFrobenius_add_mult_mem_aperySet he2 hp).1
        set w := (p + (Γ.mult : ℤ)).toNat
        have hppos : 0 < p := Γ.pseudoFrobenius_pos he2 hp
        have hw_eq : (w : ℤ) = p + (Γ.mult : ℤ) := by omega
        rw [Finset.mem_coe, maxElements, Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem u ((Set.Finite.mem_toFinset _).mpr hw), fun i hmem => ?_⟩
        rw [Finset.mem_image] at hmem
        obtain ⟨w', hw'_fin, hw'_eq⟩ := hmem
        have hw' : w' ∈ Γ.aperySet := (Set.Finite.mem_toFinset _).mp hw'_fin
        have hw'_val : w' = w + g i := by
          rw [← hu_mem w' hw', hw'_eq]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu_mem w hw]
          simp [Pi.single_apply]
        obtain ⟨n, hnΓ, hneq⟩ := hp.2 (g i) (hg_mem i).1 (hg_mem i).2.1
        have hn_sum : n + Γ.mult = w' := by omega
        exact hw'.2 n hnΓ hn_sum
      · intro p₁ hp₁ p₂ hp₂ heq
        have hw₁ := (Γ.pseudoFrobenius_add_mult_mem_aperySet he2 hp₁).1
        have hw₂ := (Γ.pseudoFrobenius_add_mult_mem_aperySet he2 hp₂).1
        have hpos₁ := Γ.pseudoFrobenius_pos he2 hp₁
        have hpos₂ := Γ.pseudoFrobenius_pos he2 hp₂
        have hw_eq : (p₁ + (Γ.mult : ℤ)).toNat = (p₂ + (Γ.mult : ℤ)).toNat := by
          have heq' : u (p₁ + (Γ.mult : ℤ)).toNat = u (p₂ + (Γ.mult : ℤ)).toNat := heq
          rw [← hu_mem _ hw₁, ← hu_mem _ hw₂, heq']
        omega
    rwa [Set.ncard_coe_finset] at hcard_le
  exact ⟨L, A, hL_index, hA_card, hzero_A, hA_ideal, hpack, htype⟩

/-! ### Section 5: Lemma 2 (Double-Counting Lower-Shadow and Weighted-Sum Bound) -/

/-- The `d`-th degree layer of `A ⊆ ℕ^e`. -/
def layer {e : ℕ} (A : Finset (Fin e → ℕ)) (d : ℕ) : Finset (Fin e → ℕ) :=
  A.filter (fun α => ∑ i, α i = d)

/-- The lower shadow of a subset `S ⊆ ℕ^e`. -/
def lowerShadow {e : ℕ} (S : Finset (Fin e → ℕ)) : Finset (Fin e → ℕ) :=
  S.biUnion (fun α => (Finset.univ.filter (fun j : Fin e => 0 < α j)).image
    (fun j => α - Pi.single j 1))

/-- Weight `w_d = (e - 1) / (e + d - 1)` for `d ∈ ℕ`. -/
noncomputable def weight (e d : ℕ) : ℝ :=
  ((e : ℝ) - 1) / ((e : ℝ) + (d : ℝ) - 1)

lemma weight_zero {e : ℕ} (he : 2 ≤ e) : weight e 0 = 1 := by
  unfold weight
  have h : (e : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ e := by exact_mod_cast he
    linarith
  simp [div_self h]

lemma weight_pos {e : ℕ} (he : 2 ≤ e) (d : ℕ) : 0 < weight e d := by
  unfold weight
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  apply div_pos <;> linarith

lemma weight_antitone {e : ℕ} (he : 2 ≤ e) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    weight e d₂ ≤ weight e d₁ := by
  unfold weight
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hd : (d₁ : ℝ) ≤ d₂ := by exact_mod_cast h
  have h1 : 0 < (e : ℝ) + d₁ - 1 := by linarith
  have h2 : (e : ℝ) + d₁ - 1 ≤ (e : ℝ) + d₂ - 1 := by linarith
  exact div_le_div_of_nonneg_left (by linarith) h1 h2

lemma sub_single_add_single {e : ℕ} {α : Fin e → ℕ} {j : Fin e} (hj : 0 < α j) :
    α - Pi.single j 1 + Pi.single j 1 = α := by
  funext i
  by_cases hi : i = j
  · subst hi; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [Pi.single_eq_of_ne hi]

lemma add_single_sub_single {e : ℕ} (β : Fin e → ℕ) (j : Fin e) :
    β + Pi.single j 1 - Pi.single j 1 = β := by
  funext i
  by_cases hi : i = j
  · subst hi; simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]; omega
  · simp [Pi.single_eq_of_ne hi]

lemma sum_sub_single {e : ℕ} {α : Fin e → ℕ} {j : Fin e} (hj : 0 < α j) :
    ∑ i, (α - (Pi.single j 1 : Fin e → ℕ)) i + 1 = ∑ i, α i := by
  have h := congrArg (fun f : Fin e → ℕ => ∑ i, f i) (sub_single_add_single hj)
  simpa [Finset.sum_add_distrib] using h

/-- **Lemma 2a (Double-Counting Lower-Shadow Bound):**
For any `S ⊆ { α : Fin e → ℕ | ∑ i, α i = d }`, `d * |S| ≤ (e + d - 1) * |∂S|`. -/
lemma double_counting_shadow_bound {e d : ℕ} (S : Finset (Fin e → ℕ))
    (hS : ∀ α ∈ S, ∑ i, α i = d) :
    d * S.card ≤ (e + d - 1) * (lowerShadow S).card := by
  cases d with
  | zero => simp
  | succ d' =>
    let LHS := S.sigma (fun α => Finset.univ.filter (fun j : Fin e => 0 < α j))
    let RHS := (lowerShadow S).sigma (fun β => Finset.univ.filter (fun j : Fin e => β + Pi.single j 1 ∈ S))
    have hsum_lhs : (d' + 1) * S.card = ∑ p ∈ LHS, p.1 p.2 := by
      rw [Finset.sum_sigma]
      have hinner : ∀ α ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin e => 0 < α j), α j = d' + 1 := by
        intro α hα
        rw [← hS α hα]
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)
        simp only [mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hj
        exact hj
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
    have hbij : ∑ p ∈ LHS, p.1 p.2 = ∑ q ∈ RHS, (q.1 q.2 + 1) := by
      refine Finset.sum_nbij'
        (fun p => ⟨p.1 - Pi.single p.2 1, p.2⟩)
        (fun q => ⟨q.1 + Pi.single q.2 1, q.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro ⟨α, j⟩ hp
        simp only [LHS, mem_sigma, mem_filter, mem_univ, true_and] at hp
        simp only [RHS, mem_sigma, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨α, hp.1, Finset.mem_image.mpr
            ⟨j, mem_filter.mpr ⟨mem_univ j, hp.2⟩, rfl⟩⟩
        · rw [sub_single_add_single hp.2]; exact hp.1
      · intro ⟨β, j⟩ hq
        simp only [RHS, mem_sigma, mem_filter, mem_univ, true_and] at hq
        simp only [LHS, mem_sigma, mem_filter, mem_univ, true_and]
        exact ⟨hq.2, by simp⟩
      · intro ⟨α, j⟩ hp
        simp only [LHS, mem_sigma, mem_filter, mem_univ, true_and] at hp
        ext1
        · exact sub_single_add_single hp.2
        · rfl
      · intro ⟨β, j⟩ _
        ext1
        · exact add_single_sub_single β j
        · rfl
      · intro ⟨α, j⟩ hp
        simp only [LHS, mem_sigma, mem_filter, mem_univ, true_and] at hp
        have := hp.2
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
    have hsum_rhs : ∑ q ∈ RHS, (q.1 q.2 + 1) ≤ (e + (d' + 1) - 1) * (lowerShadow S).card := by
      rw [Finset.sum_sigma]
      calc ∑ β ∈ lowerShadow S,
            ∑ j ∈ Finset.univ.filter (fun j : Fin e => β + Pi.single j 1 ∈ S), (β j + 1)
          ≤ ∑ β ∈ lowerShadow S, ∑ j : Fin e, (β j + 1) := by
            refine Finset.sum_le_sum (fun β _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = ∑ β ∈ lowerShadow S, (e + d') := by
            refine Finset.sum_congr rfl (fun β hβ => ?_)
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
            rw [lowerShadow, Finset.mem_biUnion] at hβ
            obtain ⟨α, hαS, hmem⟩ := hβ
            rw [Finset.mem_image] at hmem
            obtain ⟨j, hj, rfl⟩ := hmem
            have hjpos : 0 < α j := (mem_filter.mp hj).2
            have hsum := sum_sub_single hjpos
            have hαd := hS α hαS
            omega
        _ = (e + (d' + 1) - 1) * (lowerShadow S).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
    omega

/-- **Lemma 2b (Weighted-Sum Bound on Maximal Elements):**
For any finite nonempty order ideal `A ⊆ ℕ^e` (`e ≥ 2`) with maximum degree `≤ Dmax`,
`|Max(A)| ≤ ∑_{d=0}^{Dmax} w_d |A_d| = 1 + ∑_{d=1}^{Dmax} ((e - 1)/(e + d - 1)) |A_d|`. -/
lemma max_card_le_weighted_sum {e : ℕ} (he : 2 ≤ e) (A : Finset (Fin e → ℕ))
    (_hne : A.Nonempty) (hA : IsOrderIdeal A) (Dmax : ℕ) (hD : ∀ α ∈ A, ∑ i, α i ≤ Dmax) :
    ((maxElements A).card : ℝ) ≤ ∑ d ∈ Finset.range (Dmax + 1), weight e d * ((layer A d).card : ℝ) := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  -- Partition `maxElements A` by degree.
  have hpart : (maxElements A).card = ∑ d ∈ Finset.range (Dmax + 1), (layer A d ∩ maxElements A).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext α
      simp only [mem_biUnion, mem_range, mem_inter, layer, mem_filter]
      constructor
      · intro hα
        have hαA : α ∈ A := (mem_filter.mp hα).1
        exact ⟨∑ i, α i, Nat.lt_succ_of_le (hD α hαA), ⟨hαA, rfl⟩, hα⟩
      · rintro ⟨_, _, _, hα⟩; exact hα
    · intro d₁ _ d₂ _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro α h1 h2
      have hd1 : ∑ i, α i = d₁ := (mem_filter.mp (mem_inter.mp h1).1).2
      have hd2 : ∑ i, α i = d₂ := (mem_filter.mp (mem_inter.mp h2).1).2
      exact hne' (hd1.symm.trans hd2)
  -- For each `d`, `lowerShadow (layer A (d + 1)) ⊆ layer A d \ maxElements A`.
  have hstep : ∀ d : ℕ, ((layer A d ∩ maxElements A).card : ℝ) ≤
      ((layer A d).card : ℝ) - ((d + 1 : ℕ) : ℝ) / ((e : ℝ) + (d : ℝ)) * ((layer A (d + 1)).card : ℝ) := by
    intro d
    have hsub : lowerShadow (layer A (d + 1)) ⊆ layer A d \ maxElements A := by
      intro β hβ
      rw [lowerShadow, Finset.mem_biUnion] at hβ
      obtain ⟨α, hα, hmem⟩ := hβ
      rw [Finset.mem_image] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      have hjpos : 0 < α j := (mem_filter.mp hj).2
      have hαA : α ∈ A := (mem_filter.mp hα).1
      have hαd : ∑ i, α i = d + 1 := (mem_filter.mp hα).2
      have hβA : α - Pi.single j 1 ∈ A := hA α hαA _ (fun i => Nat.sub_le _ _)
      have hβd : ∑ i, (α - (Pi.single j 1 : Fin e → ℕ)) i = d := by
        have := sum_sub_single hjpos; omega
      rw [Finset.mem_sdiff, layer, mem_filter]
      refine ⟨⟨hβA, hβd⟩, fun hmax => ?_⟩
      have hnot := (mem_filter.mp hmax).2 j
      rw [sub_single_add_single hjpos] at hnot
      exact hnot hαA
    have hcard_disj : (layer A d ∩ maxElements A).card + (lowerShadow (layer A (d + 1))).card ≤
        (layer A d).card := by
      have h1 : (lowerShadow (layer A (d + 1))).card ≤ (layer A d \ maxElements A).card :=
        Finset.card_le_card hsub
      have h2 := Finset.card_sdiff_add_card_inter (layer A d) (maxElements A)
      omega
    have hdc := double_counting_shadow_bound (layer A (d + 1)) (fun α hα => (mem_filter.mp hα).2)
    have hdc' : (((d + 1 : ℕ) : ℝ)) * ((layer A (d + 1)).card : ℝ) ≤
        ((e : ℝ) + (d : ℝ)) * ((lowerShadow (layer A (d + 1))).card : ℝ) := by
      have hcast : (((d + 1) * (layer A (d + 1)).card : ℕ) : ℝ) ≤
          (((e + (d + 1) - 1) * (lowerShadow (layer A (d + 1))).card : ℕ) : ℝ) := by
        exact_mod_cast hdc
      have heq : ((e + (d + 1) - 1 : ℕ) : ℝ) = (e : ℝ) + (d : ℝ) := by
        have : e + (d + 1) - 1 = e + d := by omega
        rw [this]; push_cast; ring
      simpa [Nat.cast_mul, heq] using hcast
    have hden : 0 < (e : ℝ) + (d : ℝ) := by positivity
    have hsh : ((d + 1 : ℕ) : ℝ) / ((e : ℝ) + (d : ℝ)) * ((layer A (d + 1)).card : ℝ) ≤
        ((lowerShadow (layer A (d + 1))).card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      linarith
    have hcard' : ((layer A d ∩ maxElements A).card : ℝ) +
        ((lowerShadow (layer A (d + 1))).card : ℝ) ≤ ((layer A d).card : ℝ) := by
      exact_mod_cast hcard_disj
    linarith
  -- Sum over `d = 0..Dmax` and telescope.
  have htop : (layer A (Dmax + 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro α hα
    have h1 := hD α (mem_filter.mp hα).1
    have h2 := (mem_filter.mp hα).2
    omega
  let f : ℕ → ℝ := fun d => ((d : ℝ) / ((e : ℝ) + (d : ℝ) - 1)) * ((layer A d).card : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfTop : f (Dmax + 1) = 0 := by simp [f, htop]
  have hsum_eq : ∑ d ∈ Finset.range (Dmax + 1),
      (((layer A d).card : ℝ) - f (d + 1)) =
      ∑ d ∈ Finset.range (Dmax + 1), weight e d * ((layer A d).card : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ d ∈ Finset.range (Dmax + 1), f (d + 1) =
        ∑ d ∈ Finset.range (Dmax + 1), f d := by
      have h1 := Finset.sum_range_succ' f (Dmax + 1)
      have h2 := Finset.sum_range_succ f (Dmax + 1)
      linarith [hf0, hfTop]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    unfold f weight
    have hden : (e : ℝ) + (d : ℝ) - 1 ≠ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    field_simp [hden]
    ring
  rw [hpart, Nat.cast_sum]
  calc ∑ d ∈ Finset.range (Dmax + 1), ((layer A d ∩ maxElements A).card : ℝ)
      ≤ ∑ d ∈ Finset.range (Dmax + 1), (((layer A d).card : ℝ) - f (d + 1)) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        have hs := hstep d
        unfold f
        have h1 : (e : ℝ) + ((d + 1 : ℕ) : ℝ) - 1 = (e : ℝ) + (d : ℝ) := by push_cast; ring
        rw [h1]
        exact hs
    _ = ∑ d ∈ Finset.range (Dmax + 1), weight e d * ((layer A d).card : ℝ) := hsum_eq

lemma layer_zero_card {e : ℕ} {A : Finset (Fin e → ℕ)} (hne : A.Nonempty) (hA : IsOrderIdeal A) :
    (layer A 0).card = 1 := by
  obtain ⟨α₀, hα₀⟩ := hne
  have h0A : (0 : Fin e → ℕ) ∈ A := hA α₀ hα₀ 0 (fun _ => Nat.zero_le _)
  have hset : layer A 0 = {0} := by
    ext α
    simp only [layer, mem_filter, mem_singleton]
    constructor
    · intro ⟨_, hsum⟩
      funext i
      have := single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (mem_univ i)
      show α i = 0
      omega
    · rintro rfl; exact ⟨h0A, by simp⟩
  rw [hset]; simp

/-! ### Section 6: Lemma 3 (Signed Difference Box Counting & Short Lattice Vector) -/

/-- Positive `ℓ¹`-norm `‖z⁺‖₁`. -/
def posNorm {e : ℕ} (z : Fin e → ℤ) : ℕ :=
  ∑ i : Fin e, (z i).toNat

/-- Negative `ℓ¹`-norm `‖z⁻‖₁`. -/
def negNorm {e : ℕ} (z : Fin e → ℤ) : ℕ :=
  ∑ i : Fin e, (-z i).toNat

/-- The discrete signed difference box `Q_N = { z ∈ ℤ^e | ‖z⁺‖₁ ≤ N ∧ ‖z⁻‖₁ ≤ N }`. -/
noncomputable def signedBox (e N : ℕ) : Finset (Fin e → ℤ) :=
  (Fintype.piFinset (fun _ : Fin e => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun z => posNorm z ≤ N ∧ negNorm z ≤ N)

lemma mem_signedBox {e N : ℕ} {z : Fin e → ℤ} :
    z ∈ signedBox e N ↔ posNorm z ≤ N ∧ negNorm z ≤ N := by
  simp only [signedBox, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro ⟨hp, hn⟩
    refine ⟨fun i => ?_, hp, hn⟩
    have h1 : (z i).toNat ≤ posNorm z := single_le_sum (f := fun i => (z i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : (-z i).toNat ≤ negNorm z := single_le_sum (f := fun i => (-z i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega

/-- Helper: cardinality of positive tuples indexed by a `k`-element finset `S` with sum `≤ N`. -/
lemma card_posTuples_on {e : ℕ} (S : Finset (Fin e)) (N : ℕ) :
    ((Fintype.piFinset (fun _ : S => Finset.range (N + 1))).filter
      (fun f => (∀ i : S, 0 < f i) ∧ ∑ i : S, f i ≤ N)).card = Nat.choose N S.card := by
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [← card_posSimplex S.card N]
  refine Finset.card_bij (fun f _ j => f (eqv j)) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hf
    rw [mem_posSimplex]
    refine ⟨fun j => hf.2.1 (eqv j), ?_⟩
    rw [Fintype.sum_equiv eqv (fun j => f (eqv j)) f (fun _ => rfl)]
    exact hf.2.2
  · intro f₁ _ f₂ _ h
    funext i
    have := congrFun h (eqv.symm i)
    simpa using this
  · intro α hα
    rw [mem_posSimplex] at hα
    refine ⟨fun i => α (eqv.symm i), ?_, ?_⟩
    · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i => ?_, fun i => hα.1 _, ?_⟩
      · have hi : α (eqv.symm i) ≤ ∑ j, α j :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
        omega
      · rw [Fintype.sum_equiv eqv.symm (fun i => α (eqv.symm i)) α (fun _ => rfl)]
        exact hα.2
    · funext j; simp

/-- Helper: cardinality of nonnegative tuples indexed by a `k`-element finset `S` with sum `≤ N`. -/
lemma card_nonnegTuples_on {e : ℕ} (S : Finset (Fin e)) (N : ℕ) :
    ((Fintype.piFinset (fun _ : S => Finset.range (N + 1))).filter
      (fun f => ∑ i : S, f i ≤ N)).card = Nat.choose (N + S.card) S.card := by
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [Nat.add_comm N S.card, ← card_simplex S.card N]
  refine Finset.card_bij (fun f _ j => f (eqv j)) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hf
    rw [mem_simplex]
    rw [Fintype.sum_equiv eqv (fun j => f (eqv j)) f (fun _ => rfl)]
    exact hf.2
  · intro f₁ _ f₂ _ h
    funext i
    have := congrFun h (eqv.symm i)
    simpa using this
  · intro α hα
    rw [mem_simplex] at hα
    refine ⟨fun i => α (eqv.symm i), ?_, ?_⟩
    · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i => ?_, ?_⟩
      · have hi : α (eqv.symm i) ≤ ∑ j, α j :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
        omega
      · rw [Fintype.sum_equiv eqv.symm (fun i => α (eqv.symm i)) α (fun _ => rfl)]
        exact hα
    · funext j; simp

/-- **Lemma 3(1) (Exact Signed-Box Counting Formula):**
`|Q_N| = ∑_{k=0}^e C(e, k) * C(N, k) * C(N + e - k, e - k)`. -/
lemma card_signedBox_eq (e N : ℕ) :
    (signedBox e N).card =
      ∑ k ∈ Finset.range (e + 1),
        Nat.choose e k * Nat.choose N k * Nat.choose (N + e - k) (e - k) := by
  classical
  -- Partition `signedBox e N` by the positive support `S(z) = { i | 0 < z i }`.
  let fiber : Finset (Fin e) → Finset (Fin e → ℤ) :=
    fun S => (signedBox e N).filter (fun z => Finset.univ.filter (fun i => 0 < z i) = S)
  have hpart : (signedBox e N).card = ∑ S : Finset (Fin e), (fiber S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion, mem_univ, true_and, fiber, mem_filter]
      exact ⟨fun hz => ⟨Finset.univ.filter (fun i => 0 < z i), hz, rfl⟩,
        fun ⟨_, hz, _⟩ => hz⟩
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfiber : ∀ S : Finset (Fin e),
      (fiber S).card = Nat.choose N S.card * Nat.choose (N + e - S.card) (e - S.card) := by
    intro S
    let P₁ := (Fintype.piFinset (fun _ : S => Finset.range (N + 1))).filter
      (fun f => (∀ i : S, 0 < f i) ∧ ∑ i : S, f i ≤ N)
    let P₂ := (Fintype.piFinset (fun _ : ↥(Sᶜ : Finset (Fin e)) => Finset.range (N + 1))).filter
      (fun g => ∑ i : ↥(Sᶜ : Finset (Fin e)), g i ≤ N)
    have hbij : (fiber S).card = (P₁ ×ˢ P₂).card := by
      refine Finset.card_bij
        (fun z _ => (fun i : S => (z i.1).toNat, fun j : ↥(Sᶜ : Finset (Fin e)) => (-z j.1).toNat)) ?_ ?_ ?_
      · intro z hz
        simp only [fiber, mem_filter, mem_signedBox] at hz
        rcases hz with ⟨⟨hp, hn⟩, hS⟩
        have hpos_iff : ∀ i : Fin e, 0 < z i ↔ i ∈ S := fun i => by
          rw [← hS]; simp
        rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · simp only [P₁, mem_filter, Fintype.mem_piFinset, mem_range]
          refine ⟨fun i => ?_, fun i => ?_, ?_⟩
          · have : (z i.1).toNat ≤ posNorm z :=
              single_le_sum (f := fun i => (z i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i.1)
            omega
          · have hi := (hpos_iff i.1).mpr i.2; omega
          · calc ∑ i : S, (z i.1).toNat = ∑ i ∈ S, (z i).toNat :=
                Finset.sum_coe_sort S (fun i => (z i).toNat)
              _ ≤ ∑ i : Fin e, (z i).toNat :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ S)
              _ ≤ N := hp
        · simp only [P₂, mem_filter, Fintype.mem_piFinset, mem_range]
          refine ⟨fun j => ?_, ?_⟩
          · have : (-z j.1).toNat ≤ negNorm z :=
              single_le_sum (f := fun i => (-z i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ j.1)
            omega
          · calc ∑ j : ↥(Sᶜ : Finset (Fin e)), (-z j.1).toNat = ∑ j ∈ Sᶜ, (-z j).toNat :=
                Finset.sum_coe_sort Sᶜ (fun j => (-z j).toNat)
              _ ≤ ∑ j : Fin e, (-z j).toNat :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ Sᶜ)
              _ ≤ N := hn
      · intro z₁ h₁ z₂ h₂ heq
        simp only [fiber, mem_filter] at h₁ h₂
        have hpos1 : ∀ i, 0 < z₁ i ↔ i ∈ S := fun i => by rw [← h₁.2]; simp
        have hpos2 : ∀ i, 0 < z₂ i ↔ i ∈ S := fun i => by rw [← h₂.2]; simp
        simp only [Prod.mk.injEq] at heq
        funext i
        by_cases hi : i ∈ S
        · have h1 := (hpos1 i).mpr hi
          have h2 := (hpos2 i).mpr hi
          have h3 : (z₁ i).toNat = (z₂ i).toNat := congrFun heq.1 ⟨i, hi⟩
          omega
        · have h1 : ¬ 0 < z₁ i := fun h => hi ((hpos1 i).mp h)
          have h2 : ¬ 0 < z₂ i := fun h => hi ((hpos2 i).mp h)
          have h3 : (-z₁ i).toNat = (-z₂ i).toNat := congrFun heq.2 ⟨i, Finset.mem_compl.mpr hi⟩
          omega
      · intro ⟨f, g⟩ hfg
        rw [Finset.mem_product] at hfg
        rcases hfg with ⟨hf, hg⟩
        simp only [P₁, mem_filter, Fintype.mem_piFinset, mem_range] at hf
        simp only [P₂, mem_filter, Fintype.mem_piFinset, mem_range] at hg
        let z : Fin e → ℤ := fun i =>
          if hi : i ∈ S then (f ⟨i, hi⟩ : ℤ) else -(g ⟨i, Finset.mem_compl.mpr hi⟩ : ℤ)
        refine ⟨z, ?_, ?_⟩
        · simp only [fiber, mem_filter, mem_signedBox]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · unfold posNorm
            calc ∑ i : Fin e, (z i).toNat
                = ∑ i ∈ S, (z i).toNat + ∑ i ∈ Sᶜ, (z i).toNat :=
                  (Finset.sum_add_sum_compl S _).symm
              _ = ∑ i : S, f i + 0 := by
                  congr 1
                  · rw [← Finset.sum_coe_sort S]
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    simp [z, i.2]
                  · refine Finset.sum_eq_zero (fun i hi => ?_)
                    have hnot : i ∉ S := Finset.mem_compl.mp hi
                    simp [z, hnot]
              _ ≤ N := by simpa using hf.2.2
          · unfold negNorm
            calc ∑ i : Fin e, (-z i).toNat
                = ∑ i ∈ S, (-z i).toNat + ∑ i ∈ Sᶜ, (-z i).toNat :=
                  (Finset.sum_add_sum_compl S _).symm
              _ = 0 + ∑ j : ↥(Sᶜ : Finset (Fin e)), g j := by
                  congr 1
                  · refine Finset.sum_eq_zero (fun i hi => ?_)
                    simp [z, hi]
                  · rw [← Finset.sum_coe_sort Sᶜ]
                    refine Finset.sum_congr rfl (fun j _ => ?_)
                    have hnot : j.1 ∉ S := Finset.mem_compl.mp j.2
                    simp [z, hnot]
              _ ≤ N := by simpa using hg.2
          · ext i
            simp only [mem_filter, mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp only [z, dif_pos hi, hi, iff_true]
              have := hf.2.1 ⟨i, hi⟩; omega
            · simp only [z, dif_neg hi, hi, iff_false]; omega
        · ext ⟨i, hi⟩
          · simp [z, hi]
          · have hnot : i ∉ S := Finset.mem_compl.mp hi
            simp [z, hnot]
    rw [hbij, Finset.card_product, card_posTuples_on, card_nonnegTuples_on]
    have hcomp : Sᶜ.card = e - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hadd : N + (e - S.card) = N + e - S.card := by
      have : S.card ≤ e := by simpa using Finset.card_le_univ S
      omega
    rw [hcomp, hadd]
  rw [hpart]
  simp_rw [hfiber]
  -- Group subsets `S : Finset (Fin e)` by cardinality `k ∈ range (e + 1)`.
  have hgroup :
      ∑ S : Finset (Fin e), Nat.choose N S.card * Nat.choose (N + e - S.card) (e - S.card) =
      ∑ k ∈ Finset.range (e + 1),
        ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin e)),
          Nat.choose N k * Nat.choose (N + e - k) (e - k) := by
    have huniv : (Finset.univ : Finset (Finset (Fin e))) =
        (Finset.range (e + 1)).biUnion (fun k => Finset.powersetCard k Finset.univ) := by
      ext S
      simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and, true_iff]
      exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun S hS => ?_))
      rw [(Finset.mem_powersetCard.mp hS).2]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hgroup]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Lemma 3(2) (Signed-Box Lower Bound):**
For all `N ≥ e`, `choose (2 * e) e * (N - e + 1) ^ e ≤ e! * |Q_N|`. -/
lemma card_signedBox_ge (e N : ℕ) (hN : e ≤ N) :
    Nat.choose (2 * e) e * (N - e + 1) ^ e ≤ e.factorial * (signedBox e N).card := by
  rw [card_signedBox_eq, Finset.mul_sum]
  have hvand : Nat.choose (2 * e) e = ∑ k ∈ Finset.range (e + 1), (Nat.choose e k) ^ 2 := by
    simpa [two_mul] using (Nat.sum_range_choose_sq e).symm
  rw [hvand, Finset.sum_mul]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : e.factorial = Nat.choose e k * k.factorial * (e - k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hke
    omega
  have h1 : (N - e + 1) ^ k ≤ k.factorial * Nat.choose N k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (N - e + 1) ^ k = ∏ _i ∈ Finset.range k, (N - e + 1) := by simp
      _ ≤ ∏ i ∈ Finset.range k, (N - i) := by
        refine Finset.prod_le_prod' (fun i hi => ?_)
        rw [Finset.mem_range] at hi; omega
  have h2 : (N - e + 1) ^ (e - k) ≤ (e - k).factorial * Nat.choose (N + e - k) (e - k) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (N - e + 1) ^ (e - k) = ∏ _i ∈ Finset.range (e - k), (N - e + 1) := by simp
      _ ≤ ∏ i ∈ Finset.range (e - k), (N + e - k - i) := by
        refine Finset.prod_le_prod' (fun i hi => ?_)
        rw [Finset.mem_range] at hi; omega
  have hpow : (N - e + 1) ^ e = (N - e + 1) ^ k * (N - e + 1) ^ (e - k) := by
    rw [← pow_add, Nat.add_sub_of_le hke]
  calc (Nat.choose e k) ^ 2 * (N - e + 1) ^ e
      = (Nat.choose e k) ^ 2 * ((N - e + 1) ^ k * (N - e + 1) ^ (e - k)) := by rw [hpow]
    _ ≤ (Nat.choose e k) ^ 2 * ((k.factorial * Nat.choose N k) *
          ((e - k).factorial * Nat.choose (N + e - k) (e - k))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (Nat.choose e k * k.factorial * (e - k).factorial) *
          (Nat.choose e k * Nat.choose N k * Nat.choose (N + e - k) (e - k)) := by ring
    _ = e.factorial * (Nat.choose e k * Nat.choose N k * Nat.choose (N + e - k) (e - k)) := by
        rw [← hfac]

/-- Central binomial lower bound `2 * 3^(e - 1) ≤ choose (2 * e) e` for `e ≥ 1`. -/
lemma two_mul_three_pow_le_centralBinom {e : ℕ} (he : 1 ≤ e) :
    2 * 3 ^ (e - 1) ≤ Nat.choose (2 * e) e := by
  induction e with
  | zero => omega
  | succ e' ih =>
    cases e' with
    | zero => decide
    | succ k =>
      have ih' := ih (by omega)
      have hrec : (k + 2) * Nat.choose (2 * (k + 2)) (k + 2) =
          2 * (2 * (k + 1) + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
        have h1 := Nat.add_one_mul_choose_eq (2 * k + 3) (k + 1)
        have h2 := Nat.choose_mul_succ_eq (2 * k + 2) (k + 1)
        have h3 : 2 * (k + 2) = (2 * k + 3) + 1 := by omega
        have h4 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h3, h4]
        have hX : Nat.choose (2 * k + 3 + 1) (k + 2) * (k + 2) =
            (2 * k + 3 + 1) * Nat.choose (2 * k + 3) (k + 1) := by rw [h1]
        have hY : Nat.choose (2 * k + 3) (k + 1) * (k + 2) =
            Nat.choose (2 * k + 2) (k + 1) * (2 * k + 3) := by
          rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega,
            show 2 * k + 3 - (k + 1) = k + 2 by omega] at h2
          exact h2.symm
        apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 2 by omega)
        calc (k + 2) * ((k + 2) * Nat.choose (2 * k + 3 + 1) (k + 2))
            = (k + 2) * (Nat.choose (2 * k + 3 + 1) (k + 2) * (k + 2)) := by ring
          _ = (k + 2) * ((2 * k + 3 + 1) * Nat.choose (2 * k + 3) (k + 1)) := by rw [hX]
          _ = (2 * k + 3 + 1) * (Nat.choose (2 * k + 3) (k + 1) * (k + 2)) := by ring
          _ = (2 * k + 3 + 1) * (Nat.choose (2 * k + 2) (k + 1) * (2 * k + 3)) := by rw [hY]
          _ = (k + 2) * (2 * (2 * k + 2 + 1) * Nat.choose (2 * k + 2) (k + 1)) := by ring
      have h3 : 3 * (k + 2) ≤ 2 * (2 * (k + 1) + 1) := by omega
      have hmul : (k + 2) * (2 * 3 ^ (k + 1)) ≤ (k + 2) * Nat.choose (2 * (k + 2)) (k + 2) := by
        calc (k + 2) * (2 * 3 ^ (k + 1))
            = 3 * (k + 2) * (2 * 3 ^ k) := by ring
          _ ≤ 2 * (2 * (k + 1) + 1) * Nat.choose (2 * (k + 1)) (k + 1) :=
              Nat.mul_le_mul h3 ih'
          _ = (k + 2) * Nat.choose (2 * (k + 2)) (k + 2) := hrec.symm
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos _)

/-- The explicit geometric constant `c_e = (2^e / choose (2*e) e)^(1/e)`. -/
noncomputable def cConst (e : ℕ) : ℝ :=
  ((2 : ℝ) ^ e / (Nat.choose (2 * e) e : ℝ)) ^ ((1 : ℝ) / (e : ℝ))

lemma cConst_pos {e : ℕ} (he : 1 ≤ e) : 0 < cConst e := by
  unfold cConst
  have hpos : 0 < (Nat.choose (2 * e) e : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : e ≤ 2 * e)
  exact Real.rpow_pos_of_pos (div_pos (pow_pos (by norm_num) e) hpos) _

lemma cConst_pow {e : ℕ} (he : 1 ≤ e) :
    (cConst e) ^ e = (2 : ℝ) ^ e / (Nat.choose (2 * e) e : ℝ) := by
  unfold cConst
  have hpos : 0 ≤ (2 : ℝ) ^ e / (Nat.choose (2 * e) e : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  rw [one_div_mul_cancel he0, Real.rpow_one]

lemma cConst_le {e : ℕ} (he : 2 ≤ e) :
    cConst e ≤ ((2 : ℝ) / 3) ^ (((e : ℝ) - 1) / (e : ℝ)) := by
  unfold cConst
  have hcb : (2 : ℝ) * 3 ^ (e - 1) ≤ (Nat.choose (2 * e) e : ℝ) := by
    exact_mod_cast two_mul_three_pow_le_centralBinom (by omega)
  have hcb_pos : 0 < (Nat.choose (2 * e) e : ℝ) := by
    have : (0 : ℝ) < 2 * 3 ^ (e - 1) := by positivity
    linarith
  have hfrac : (2 : ℝ) ^ e / (Nat.choose (2 * e) e : ℝ) ≤ ((2 : ℝ) / 3) ^ (e - 1) := by
    rw [div_le_iff₀ hcb_pos]
    have hpow2 : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
      cases e with
      | zero => omega
      | succ e' => simp [pow_succ']
    rw [div_pow, hpow2]
    have h3pos : (0 : ℝ) < 3 ^ (e - 1) := by positivity
    have h1 : (2 : ℝ) ^ (e - 1) / 3 ^ (e - 1) * (2 * 3 ^ (e - 1)) = 2 * 2 ^ (e - 1) := by
      field_simp [h3pos.ne']
    nlinarith [hcb, h1, show (0 : ℝ) ≤ (2 : ℝ) ^ (e - 1) / 3 ^ (e - 1) by positivity]
  have h1 := Real.rpow_le_rpow (by positivity) hfrac (show (0 : ℝ) ≤ 1 / (e : ℝ) by positivity)
  have h2 : (((2 : ℝ) / 3) ^ (e - 1)) ^ ((1 : ℝ) / (e : ℝ)) =
      ((2 : ℝ) / 3) ^ (((e : ℝ) - 1) / (e : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    have : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  exact h2 ▸ h1

lemma cConst_lt_one {e : ℕ} (he : 2 ≤ e) : cConst e < 1 := by
  refine lt_of_le_of_lt (cConst_le he) ?_
  have hexp : 0 < ((e : ℝ) - 1) / (e : ℝ) := by
    have : (2 : ℝ) ≤ e := by exact_mod_cast he
    apply div_pos <;> linarith
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hexp

/-- **Lemma 3(3) (Short Lattice Vector via Signed-Box Pigeonhole):**
For any `e ≥ 2`, `m ≥ 1`, and subgroup `L ≤ (Fin e → ℤ)` of index `m`, there exists
`v ∈ L \ {0}` such that `M = max ‖v⁺‖₁ ‖v⁻‖₁` satisfies
`1 ≤ M ≤ c_e * (e! * m)^(1/e) + 2*e`. -/
lemma exists_short_lattice_vector {e m : ℕ} (he : 2 ≤ e) (hm : 1 ≤ m)
    (L : AddSubgroup (Fin e → ℤ)) (hidx : L.index = m) :
    ∃ v ∈ L, v ≠ 0 ∧
      1 ≤ max (posNorm v) (negNorm v) ∧
      (max (posNorm v) (negNorm v) : ℝ) ≤
        cConst e * ((e.factorial * m : ℕ) : ℝ) ^ ((1 : ℝ) / (e : ℝ)) + 2 * (e : ℝ) := by
  let X : ℝ := ((e.factorial * m : ℕ) : ℝ) / (Nat.choose (2 * e) e : ℝ)
  have hXpos : 0 < X := by
    have h1 : 0 < (e.factorial * m : ℕ) := Nat.mul_pos (Nat.factorial_pos e) hm
    have h2 : 0 < Nat.choose (2 * e) e := Nat.choose_pos (by omega)
    exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  let N : ℕ := Nat.floor (X ^ ((1 : ℝ) / (e : ℝ))) + e
  have hNe : e ≤ N := Nat.le_add_left e _
  have hN_gt : X ^ ((1 : ℝ) / (e : ℝ)) < ((N - e + 1 : ℕ) : ℝ) := by
    have h1 : N - e + 1 = Nat.floor (X ^ ((1 : ℝ) / (e : ℝ))) + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpow_gt : X < ((N - e + 1 : ℕ) : ℝ) ^ e := by
    have h1 := pow_lt_pow_left₀ hN_gt (by positivity) (by omega : e ≠ 0)
    have h2 : (X ^ ((1 : ℝ) / (e : ℝ))) ^ e = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
      rw [one_div_mul_cancel he0, Real.rpow_one]
    rwa [h2] at h1
  have hQ_gt : m < (signedBox e N).card := by
    have hcb_pos : (0 : ℝ) < (Nat.choose (2 * e) e : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : e ≤ 2 * e)
    have hmul : ((e.factorial * m : ℕ) : ℝ) <
        (Nat.choose (2 * e) e : ℝ) * ((N - e + 1 : ℕ) : ℝ) ^ e := by
      unfold X at hpow_gt
      rw [div_lt_iff₀ hcb_pos] at hpow_gt
      linarith
    have hmul_nat : e.factorial * m < Nat.choose (2 * e) e * (N - e + 1) ^ e := by
      exact_mod_cast hmul
    have hge := card_signedBox_ge e N hNe
    have hfac_lt : e.factorial * m < e.factorial * (signedBox e N).card :=
      lt_of_lt_of_le hmul_nat hge
    exact Nat.lt_of_mul_lt_mul_left hfac_lt
  -- Apply pigeonhole on `signedBox e N → (Fin e → ℤ) ⧸ L`.
  have hfin : Finite ((Fin e → ℤ) ⧸ L) := by
    apply Nat.finite_of_card_ne_zero
    unfold AddSubgroup.index at hidx
    omega
  let : Fintype ((Fin e → ℤ) ⧸ L) := Fintype.ofFinite _
  have hcard_quot : Fintype.card ((Fin e → ℤ) ⧸ L) = m := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have hlt_card : (Finset.univ : Finset ((Fin e → ℤ) ⧸ L)).card < (signedBox e N).card := by
    rw [Finset.card_univ, hcard_quot]; exact hQ_gt
  obtain ⟨z₁, hz₁, z₂, hz₂, hne, hqeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
      (f := (QuotientAddGroup.mk : (Fin e → ℤ) → (Fin e → ℤ) ⧸ L))
      (fun _ _ => Finset.mem_univ _)
  let v : Fin e → ℤ := z₁ - z₂
  have hvL : v ∈ L := by
    have h := QuotientAddGroup.eq.mp hqeq
    have : -z₁ + z₂ ∈ L := h
    have hneg := L.neg_mem this
    convert hneg using 1
    funext i; simp [v]; ring
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
  have hpos_le : posNorm v ≤ 2 * N := by
    rw [mem_signedBox] at hz₁ hz₂
    have hpt : ∀ i : Fin e, (v i).toNat ≤ (z₁ i).toNat + (-z₂ i).toNat := by
      intro i; simp only [v, Pi.sub_apply]; omega
    calc posNorm v = ∑ i, (v i).toNat := rfl
      _ ≤ ∑ i, ((z₁ i).toNat + (-z₂ i).toNat) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = posNorm z₁ + negNorm z₂ := Finset.sum_add_distrib
      _ ≤ N + N := Nat.add_le_add hz₁.1 hz₂.2
      _ = 2 * N := by omega
  have hneg_le : negNorm v ≤ 2 * N := by
    rw [mem_signedBox] at hz₁ hz₂
    have hpt : ∀ i : Fin e, (-v i).toNat ≤ (-z₁ i).toNat + (z₂ i).toNat := by
      intro i; simp only [v, Pi.sub_apply]; omega
    calc negNorm v = ∑ i, (-v i).toNat := rfl
      _ ≤ ∑ i, ((-z₁ i).toNat + (z₂ i).toNat) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = negNorm z₁ + posNorm z₂ := Finset.sum_add_distrib
      _ ≤ N + N := Nat.add_le_add hz₁.2 hz₂.1
      _ = 2 * N := by omega
  have hM_pos : 1 ≤ max (posNorm v) (negNorm v) := by
    by_contra hlt1
    have h0 : posNorm v = 0 ∧ negNorm v = 0 := by omega
    apply hv0
    funext i
    have h1 : (v i).toNat ≤ posNorm v := single_le_sum (f := fun i => (v i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : (-v i).toNat ≤ negNorm v := single_le_sum (f := fun i => (-v i).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    show v i = 0
    omega
  have hM_le : (max (posNorm v) (negNorm v) : ℝ) ≤
      cConst e * ((e.factorial * m : ℕ) : ℝ) ^ ((1 : ℝ) / (e : ℝ)) + 2 * (e : ℝ) := by
    have h1 : (max (posNorm v) (negNorm v) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast max_le hpos_le hneg_le
    have h2 : (N : ℝ) ≤ X ^ ((1 : ℝ) / (e : ℝ)) + (e : ℝ) := by
      simp only [N, Nat.cast_add]
      linarith [Nat.floor_le (show (0 : ℝ) ≤ X ^ ((1 : ℝ) / (e : ℝ)) by positivity)]
    have h3 : 2 * X ^ ((1 : ℝ) / (e : ℝ)) =
        cConst e * ((e.factorial * m : ℕ) : ℝ) ^ ((1 : ℝ) / (e : ℝ)) := by
      unfold cConst X
      have hcb_pos : (0 : ℝ) ≤ (Nat.choose (2 * e) e : ℝ) := Nat.cast_nonneg _
      have hfm_pos : (0 : ℝ) ≤ ((e.factorial * m : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2eq : (2 : ℝ) = ((2 : ℝ) ^ e) ^ ((1 : ℝ) / (e : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        rw [mul_one_div_cancel he0, Real.rpow_one]
      conv_lhs => rw [h2eq]
      rw [← Real.mul_rpow (by positivity) hXpos.le,
          ← Real.mul_rpow (by positivity) hfm_pos]
      congr 1
      ring
    linarith
  exact ⟨v, hvL, hv0, hM_pos, hM_le⟩

/-! ### Section 7: Lemma 4 (Injection Exclusion Inside `Δ_R`) -/

/-- **Lemma 4 (Injection Exclusion Inside `Δ_R`):**
If `(A - A) ∩ L = {0}` and `v ∈ L \ {0}` has `M = max ‖v⁺‖₁ ‖v⁻‖₁ ≤ R`, then
`|A ∩ Δ_R| ≤ choose (e + R) e - choose (e + R - M) e`. -/
lemma card_inter_simplex_le {e R : ℕ} (L : AddSubgroup (Fin e → ℤ))
    (A : Finset (Fin e → ℕ))
    (hpack : ∀ α ∈ A, ∀ β ∈ A, (fun i => (α i : ℤ) - (β i : ℤ)) ∈ L → α = β)
    {v : Fin e → ℤ} (hvL : v ∈ L) (hv0 : v ≠ 0)
    (hMR : max (posNorm v) (negNorm v) ≤ R) :
    (A ∩ simplex e R).card ≤
      Nat.choose (e + R) e - Nat.choose (e + R - max (posNorm v) (negNorm v)) e := by
  classical
  set M := max (posNorm v) (negNorm v)
  let T : Finset (Fin e → ℕ) :=
    (simplex e R).filter (fun α => ∃ β ∈ simplex e R, ∀ i, (β i : ℤ) = (α i : ℤ) + v i)
  let U : Finset (Fin e → ℕ) := simplex e R \ T
  -- Step 1: `Δ_{R - M}` injects into `T` via `u ↦ u + v⁻`.
  have hT_ge : (simplex e (R - M)).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun u i => u i + (-v i).toNat) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, mem_simplex] at hu
      simp only [Finset.mem_coe, T, mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_simplex, Finset.sum_add_distrib]
        have hneg : negNorm v ≤ M := le_max_right _ _
        unfold negNorm at hneg
        omega
      · refine ⟨fun i => u i + (v i).toNat, ?_, ?_⟩
        · rw [mem_simplex, Finset.sum_add_distrib]
          have hpos : posNorm v ≤ M := le_max_left _ _
          unfold posNorm at hpos
          omega
        · intro i; beta_reduce; omega
    · intro u₁ _ u₂ _ h
      funext i
      have hi : u₁ i + (-v i).toNat = u₂ i + (-v i).toNat := congrFun h i
      omega
  -- Step 2: `A ∩ Δ_R` injects into `U` by sliding maximally along `v`.
  let canStep (α : Fin e → ℕ) (k : ℕ) : Prop :=
    ∃ β ∈ simplex e R, ∀ i, (β i : ℤ) = (α i : ℤ) + (k : ℤ) * v i
  let kMax (α : Fin e → ℕ) : ℕ := Nat.findGreatest (canStep α) (R + 1)
  let ψ (α : Fin e → ℕ) : Fin e → ℕ := fun i => ((α i : ℤ) + (kMax α : ℤ) * v i).toNat
  have hnot_top : ∀ α ∈ simplex e R, ¬ canStep α (R + 1) := by
    intro α hα ⟨β, hβ, hβeq⟩
    rw [mem_simplex] at hα hβ
    have hex : ∃ j : Fin e, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    obtain ⟨j, hj⟩ := hex
    have hαj : α j ≤ R := le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)) hα
    have hβj : β j ≤ R := le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)) hβ
    have hjeq := hβeq j
    have hαj' : (α j : ℤ) ≤ R := by exact_mod_cast hαj
    have hβj' : (β j : ℤ) ≤ R := by exact_mod_cast hβj
    have hα0 : (0 : ℤ) ≤ α j := by positivity
    have hβ0 : (0 : ℤ) ≤ β j := by positivity
    have hR0 : (0 : ℤ) ≤ R := by positivity
    push_cast at hjeq
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have hv1 : v j ≤ -1 := by omega
      nlinarith [mul_nonneg hR0 (show (0 : ℤ) ≤ -1 - v j by linarith)]
    · have hv1 : 1 ≤ v j := by omega
      nlinarith [mul_nonneg hR0 (show (0 : ℤ) ≤ v j - 1 by linarith)]
  have hψ_spec : ∀ α ∈ simplex e R,
      ψ α ∈ U ∧ ∀ i, ((ψ α i : ℤ) = (α i : ℤ) + (kMax α : ℤ) * v i) := by
    intro α hα
    have hk : kMax α = Nat.findGreatest (canStep α) (R + 1) := rfl
    have h0 : canStep α 0 := ⟨α, hα, fun i => by simp⟩
    have hspec : canStep α (kMax α) :=
      Nat.findGreatest_spec (m := 0) (Nat.zero_le _) h0
    rcases hspec with ⟨β, hβ, hβeq⟩
    have hψβ : ψ α = β := by
      funext i
      simp only [ψ]
      have := hβeq i
      omega
    have hk_lt : kMax α < R + 1 := by
      have hle := Nat.findGreatest_le (P := canStep α) (R + 1)
      by_contra hge
      have heq : kMax α = R + 1 := by omega
      exact hnot_top α hα (heq ▸ ⟨β, hβ, hβeq⟩)
    have hnot_succ : ¬ canStep α (kMax α + 1) := by
      intro hsucc
      have hle := Nat.le_findGreatest (m := kMax α + 1) (n := R + 1) (P := canStep α)
        (by omega) hsucc
      omega
    refine ⟨?_, fun i => hψβ.symm ▸ hβeq i⟩
    simp only [U, Finset.mem_sdiff]
    rw [hψβ]
    refine ⟨hβ, fun hT => ?_⟩
    simp only [T, mem_filter] at hT
    rcases hT.2 with ⟨γ, hγ, hγeq⟩
    apply hnot_succ
    refine ⟨γ, hγ, fun i => ?_⟩
    have h1 := hγeq i
    have h2 := hβeq i
    push_cast
    linarith
  have hA_le_U : (A ∩ simplex e R).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn ψ ?_ ?_
    · intro α hα
      exact Finset.mem_coe.mpr (hψ_spec α (mem_inter.mp hα).2).1
    · intro α₁ h₁ α₂ h₂ heq
      rw [Finset.mem_coe, mem_inter] at h₁ h₂
      have hs1 := (hψ_spec α₁ h₁.2).2
      have hs2 := (hψ_spec α₂ h₂.2).2
      have hdiff : (fun i => (α₁ i : ℤ) - (α₂ i : ℤ)) =
          ((kMax α₂ : ℤ) - (kMax α₁ : ℤ)) • v := by
        funext i
        have h1i := hs1 i
        have h2i := hs2 i
        have h3i : ψ α₁ i = ψ α₂ i := congrFun heq i
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      have hmemL : (fun i => (α₁ i : ℤ) - (α₂ i : ℤ)) ∈ L := by
        rw [hdiff]
        exact L.zsmul_mem hvL _
      exact hpack α₁ h₁.1 α₂ h₂.1 hmemL
  have hU_card : U.card = (simplex e R).card - T.card := by
    rw [Finset.card_sdiff]
    have hsub : T ⊆ simplex e R := Finset.filter_subset _ _
    rw [Finset.inter_eq_left.mpr hsub]
  rw [card_simplex] at hT_ge
  rw [card_simplex] at hU_card
  have hsub : e + (R - M) = e + R - M := by omega
  rw [hsub] at hT_ge
  omega

/-! ### Section 8: Lemma 5 (Telescoping Identity & Master Corollary) -/

/-- Exact telescoping identity:
`∑_{d=0}^k w_d * choose (e + d - 1) d = choose (e + k - 1) (e - 1)`. -/
lemma weighted_sum_simplex_eq {e : ℕ} (he : 2 ≤ e) (k : ℕ) :
    ∑ d ∈ Finset.range (k + 1), weight e d * (Nat.choose (e + d - 1) d : ℝ) =
      (Nat.choose (e + k - 1) (e - 1) : ℝ) := by
  induction k with
  | zero =>
    simp [weight_zero he]
  | succ k' ih =>
    rw [Finset.sum_range_succ, ih]
    unfold weight
    have h1 : e + (k' + 1) - 1 = e + k' := by omega
    have h2 : (e : ℝ) + ((k' + 1 : ℕ) : ℝ) - 1 = (e : ℝ) + (k' : ℝ) := by push_cast; ring
    rw [h1, h2]
    have hsym : Nat.choose (e + k') (k' + 1) = Nat.choose (e + k') (e - 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hsym]
    -- Use `(e - 1) * choose (e + k') (e - 1) = (e + k') * choose (e + k' - 1) (e - 2)`.
    have hmul_nat : (e - 1) * Nat.choose (e + k') (e - 1) =
        (e + k') * Nat.choose (e + k' - 1) (e - 2) := by
      cases e with
      | zero => omega
      | succ e' =>
        cases e' with
        | zero => omega
        | succ e'' =>
          have ha : e'' + 2 + k' = (e'' + k' + 1) + 1 := by omega
          have hb : e'' + 2 - 1 = e'' + 1 := by omega
          have hc : e'' + 2 - 2 = e'' := by omega
          have hd : e'' + 2 + k' - 1 = e'' + k' + 1 := by omega
          rw [hd, ha, hb, hc]
          have := Nat.add_one_mul_choose_eq (e'' + k' + 1) e''
          linarith
    have hmul_real : ((e : ℝ) - 1) * (Nat.choose (e + k') (e - 1) : ℝ) =
        ((e : ℝ) + (k' : ℝ)) * (Nat.choose (e + k' - 1) (e - 2) : ℝ) := by
      have hcast : (((e - 1) * Nat.choose (e + k') (e - 1) : ℕ) : ℝ) =
          (((e + k') * Nat.choose (e + k' - 1) (e - 2) : ℕ) : ℝ) := by
        exact_mod_cast hmul_nat
      have he1 : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simpa [Nat.cast_mul, Nat.cast_add, he1] using hcast
    have hden : (e : ℝ) + (k' : ℝ) ≠ 0 := by positivity
    have hterm : ((e : ℝ) - 1) / ((e : ℝ) + (k' : ℝ)) * (Nat.choose (e + k') (e - 1) : ℝ) =
        (Nat.choose (e + k' - 1) (e - 2) : ℝ) := by
      rw [div_mul_eq_mul_div, hmul_real, mul_div_cancel_left₀ _ hden]
    rw [hterm]
    -- Pascal's identity: `choose (e + k' - 1) (e - 1) + choose (e + k' - 1) (e - 2) = choose (e + k') (e - 1)`.
    have hpas : Nat.choose (e + k' - 1) (e - 1) + Nat.choose (e + k' - 1) (e - 2) =
        Nat.choose (e + k') (e - 1) := by
      cases e with
      | zero => omega
      | succ e' =>
        cases e' with
        | zero => omega
        | succ e'' =>
          have h1' : e'' + 2 + k' - 1 = e'' + k' + 1 := by omega
          have h2' : e'' + 2 + k' = (e'' + k' + 1) + 1 := by omega
          have h3' : e'' + 2 - 1 = e'' + 1 := by omega
          have h4' : e'' + 2 - 2 = e'' := by omega
          rw [h1', h2', h3', h4']
          have key := Nat.choose_succ_succ' (e'' + k' + 1) e''
          omega
    exact_mod_cast hpas

lemma sum_layer_simplex_card {e : ℕ} (he : 1 ≤ e) (k : ℕ) :
    ∑ d ∈ Finset.range (k + 1), Nat.choose (e + d - 1) d = Nat.choose (e + k) e := by
  have h : (simplex e k).card = ∑ d ∈ Finset.range (k + 1), (simplexLayer e d).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext α
      simp only [mem_simplex, mem_biUnion, mem_range, mem_simplexLayer]
      exact ⟨fun h => ⟨∑ i, α i, Nat.lt_succ_of_le h, rfl⟩, fun ⟨d, hd, hsum⟩ => by omega⟩
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro α h1 h2
      rw [mem_simplexLayer] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [card_simplex] at h
  simp_rw [card_simplexLayer he] at h
  exact h.symm

/-- **Lemma 5 (Exact Discrete Rearrangement — Master Corollary):**
Given a finite nonempty order ideal `A ⊆ ℕ^e` (`e ≥ 2`) with `|A| = m` and
`|A ∩ Δ_R| ≤ |Δ_R| - Δ'`, for any `a ≤ R ≤ b` with `|Δ_a| ≥ |Δ_R| - Δ'` and `|Δ_b| ≥ m + Δ'`,
`|Max(A)| ≤ choose (e + a - 1) (e - 1) + choose (e + b - 1) (e - 1) - choose (e + R - 1) (e - 1)`. -/
lemma master_corollary {e m R a b : ℕ} (he : 2 ≤ e) (A : Finset (Fin e → ℕ))
    (hne : A.Nonempty) (hA : IsOrderIdeal A) (hcard : A.card = m) (Δ' : ℝ)
    (hmiss : ((A ∩ simplex e R).card : ℝ) ≤ (Nat.choose (e + R) e : ℝ) - Δ')
    (haR : a ≤ R) (hRb : R ≤ b)
    (ha : (Nat.choose (e + R) e : ℝ) - Δ' ≤ (Nat.choose (e + a) e : ℝ))
    (hb : (m : ℝ) + Δ' ≤ (Nat.choose (e + b) e : ℝ)) :
    ((maxElements A).card : ℝ) ≤
      (Nat.choose (e + a - 1) (e - 1) : ℝ) +
      (Nat.choose (e + b - 1) (e - 1) : ℝ) -
      (Nat.choose (e + R - 1) (e - 1) : ℝ) := by
  let Dmax := max b (A.sup (fun α => ∑ i, α i))
  have hD : ∀ α ∈ A, ∑ i, α i ≤ Dmax := fun α hα =>
    le_trans (Finset.le_sup (f := fun α => ∑ i, α i) hα) (le_max_right _ _)
  have hbD : b ≤ Dmax := le_max_left _ _
  have hRD : R ≤ Dmax := le_trans hRb hbD
  let h : ℕ → ℝ := fun d => ((layer A d).card : ℝ)
  let c : ℕ → ℝ := fun d => (Nat.choose (e + d - 1) d : ℝ)
  have hh_le_c : ∀ d, h d ≤ c d := by
    intro d
    have hsub : layer A d ⊆ simplexLayer e d := by
      intro α hα
      rw [mem_simplexLayer]
      exact (mem_filter.mp hα).2
    have := Finset.card_le_card hsub
    rw [card_simplexLayer (by omega)] at this
    show ((layer A d).card : ℝ) ≤ (Nat.choose (e + d - 1) d : ℝ)
    exact_mod_cast this
  have hH_eq : ∑ d ∈ Finset.range (R + 1), h d = ((A ∩ simplex e R).card : ℝ) := by
    have hnat : (A ∩ simplex e R).card = ∑ d ∈ Finset.range (R + 1), (layer A d).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext α
        simp only [mem_inter, mem_simplex, mem_biUnion, mem_range, layer, mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨∑ i, α i, Nat.lt_succ_of_le h2, h1, rfl⟩,
          fun ⟨d, hd, h1, h2⟩ => ⟨h1, by omega⟩⟩
      · intro d₁ _ d₂ _ hne'
        rw [Function.onFun, Finset.disjoint_left]
        intro α h1 h2
        exact hne' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hnat, Nat.cast_sum]
  have hM_eq : ∑ d ∈ Finset.range (Dmax + 1), h d = (m : ℝ) := by
    have hnat : A.card = ∑ d ∈ Finset.range (Dmax + 1), (layer A d).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext α
        simp only [mem_biUnion, mem_range, layer, mem_filter]
        exact ⟨fun h1 => ⟨∑ i, α i, Nat.lt_succ_of_le (hD α h1), h1, rfl⟩,
          fun ⟨_, _, h1, _⟩ => h1⟩
      · intro d₁ _ d₂ _ hne'
        rw [Function.onFun, Finset.disjoint_left]
        intro α h1 h2
        exact hne' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← hcard, hnat, Nat.cast_sum]
  have hsum_c : ∀ k, ∑ d ∈ Finset.range (k + 1), c d = (Nat.choose (e + k) e : ℝ) := by
    intro k
    have := sum_layer_simplex_card (e := e) (by omega) k
    show ∑ d ∈ Finset.range (k + 1), (Nat.choose (e + d - 1) d : ℝ) = _
    exact_mod_cast this
  -- Split `∑_{d=0}^{Dmax} w_d h_d` at `R`.
  have hsplit_all :
      ∑ d ∈ Finset.range (Dmax + 1), weight e d * h d =
      ∑ d ∈ Finset.range (R + 1), weight e d * h d +
      ∑ d ∈ Finset.Ico (R + 1) (Dmax + 1), weight e d * h d :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  -- Part 1: degrees `0 ≤ d ≤ R`.
  have hpart1 :
      ∑ d ∈ Finset.range (R + 1), weight e d * h d -
      ∑ d ∈ Finset.range (a + 1), weight e d * c d ≤
      weight e a * (((A ∩ simplex e R).card : ℝ) - (Nat.choose (e + a) e : ℝ)) := by
    have hs1 : ∑ d ∈ Finset.range (R + 1), weight e d * h d =
        ∑ d ∈ Finset.range (a + 1), weight e d * h d +
        ∑ d ∈ Finset.Ico (a + 1) (R + 1), weight e d * h d :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hle1 : ∑ d ∈ Finset.range (a + 1), weight e d * (h d - c d) ≤
        ∑ d ∈ Finset.range (a + 1), weight e a * (h d - c d) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hda : d ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hw := weight_antitone he hda
      have hhc := hh_le_c d
      nlinarith
    have hle2 : ∑ d ∈ Finset.Ico (a + 1) (R + 1), weight e d * h d ≤
        ∑ d ∈ Finset.Ico (a + 1) (R + 1), weight e a * h d := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have had : a ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
      have hw := weight_antitone he had
      have hpos : 0 ≤ h d := Nat.cast_nonneg _
      nlinarith
    have hcombine :
        ∑ d ∈ Finset.range (a + 1), (h d - c d) +
        ∑ d ∈ Finset.Ico (a + 1) (R + 1), h d =
        ((A ∩ simplex e R).card : ℝ) - (Nat.choose (e + a) e : ℝ) := by
      rw [Finset.sum_sub_distrib, ← hsum_c a, ← hH_eq]
      have := Finset.sum_range_add_sum_Ico h (by omega : a + 1 ≤ R + 1)
      linarith
    rw [hs1]
    have hsub1 : ∑ d ∈ Finset.range (a + 1), weight e d * h d -
        ∑ d ∈ Finset.range (a + 1), weight e d * c d =
        ∑ d ∈ Finset.range (a + 1), weight e d * (h d - c d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [← Finset.mul_sum] at hle1 hle2
    have hmul := congrArg (fun t => weight e a * t) hcombine
    simp only [mul_add] at hmul
    linarith
  -- Part 2: degrees `R + 1 ≤ d ≤ Dmax`.
  have hpart2 :
      ∑ d ∈ Finset.Ico (R + 1) (Dmax + 1), weight e d * h d -
      ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * c d ≤
      weight e b * ((m : ℝ) - ((A ∩ simplex e R).card : ℝ) -
        ((Nat.choose (e + b) e : ℝ) - (Nat.choose (e + R) e : ℝ))) := by
    have hs2 : ∑ d ∈ Finset.Ico (R + 1) (Dmax + 1), weight e d * h d =
        ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * h d +
        ∑ d ∈ Finset.Ico (b + 1) (Dmax + 1), weight e d * h d :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hle1 : ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * (h d - c d) ≤
        ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e b * (h d - c d) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hdb : d ≤ b := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hd).2
      have hw := weight_antitone he hdb
      have hhc := hh_le_c d
      nlinarith
    have hle2 : ∑ d ∈ Finset.Ico (b + 1) (Dmax + 1), weight e d * h d ≤
        ∑ d ∈ Finset.Ico (b + 1) (Dmax + 1), weight e b * h d := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hbd : b ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
      have hw := weight_antitone he hbd
      have hpos : 0 ≤ h d := Nat.cast_nonneg _
      nlinarith
    have hsum_h_tail :
        ∑ d ∈ Finset.Ico (R + 1) (Dmax + 1), h d = (m : ℝ) - ((A ∩ simplex e R).card : ℝ) := by
      have := Finset.sum_range_add_sum_Ico h (by omega : R + 1 ≤ Dmax + 1)
      linarith [hH_eq, hM_eq]
    have hsum_c_mid :
        ∑ d ∈ Finset.Ico (R + 1) (b + 1), c d =
        (Nat.choose (e + b) e : ℝ) - (Nat.choose (e + R) e : ℝ) := by
      have := Finset.sum_range_add_sum_Ico c (by omega : R + 1 ≤ b + 1)
      linarith [hsum_c R, hsum_c b]
    have hcombine :
        ∑ d ∈ Finset.Ico (R + 1) (b + 1), (h d - c d) +
        ∑ d ∈ Finset.Ico (b + 1) (Dmax + 1), h d =
        (m : ℝ) - ((A ∩ simplex e R).card : ℝ) -
        ((Nat.choose (e + b) e : ℝ) - (Nat.choose (e + R) e : ℝ)) := by
      rw [Finset.sum_sub_distrib, hsum_c_mid]
      have := Finset.sum_Ico_consecutive h (by omega : R + 1 ≤ b + 1) (by omega : b + 1 ≤ Dmax + 1)
      linarith
    rw [hs2]
    have hsub2 : ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * h d -
        ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * c d =
        ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * (h d - c d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [← Finset.mul_sum] at hle1 hle2
    have hmul := congrArg (fun t => weight e b * t) hcombine
    simp only [mul_add] at hmul
    linarith
  -- Combine with Lemma 2 and the telescoping identity.
  have hL2 := max_card_le_weighted_sum he A hne hA Dmax hD
  have htela := weighted_sum_simplex_eq he a
  have htelb := weighted_sum_simplex_eq he b
  have htelR := weighted_sum_simplex_eq he R
  have hIco_tel : ∑ d ∈ Finset.Ico (R + 1) (b + 1), weight e d * c d =
      (Nat.choose (e + b - 1) (e - 1) : ℝ) - (Nat.choose (e + R - 1) (e - 1) : ℝ) := by
    have := Finset.sum_range_add_sum_Ico (fun d => weight e d * c d) (by omega : R + 1 ≤ b + 1)
    linarith
  have hwab : weight e b ≤ weight e a := weight_antitone he (le_trans haR hRb)
  have hwa_pos : 0 < weight e a := weight_pos he a
  have hwb_pos : 0 < weight e b := weight_pos he b
  have hterm1 : (weight e a - weight e b) * ((A ∩ simplex e R).card : ℝ) ≤
      (weight e a - weight e b) * ((Nat.choose (e + R) e : ℝ) - Δ') :=
    mul_le_mul_of_nonneg_left hmiss (sub_nonneg.mpr hwab)
  have hterm2 : weight e a * ((Nat.choose (e + R) e : ℝ) - Δ' - (Nat.choose (e + a) e : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hwa_pos.le (by linarith)
  have hterm3 : weight e b * ((m : ℝ) + Δ' - (Nat.choose (e + b) e : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hwb_pos.le (by linarith)
  linarith

/-! ### Section 9: Lemma 6 (Elementary Concavity Gap) -/

/-- **Lemma 6 (Elementary Concavity Gap):**
For every integer `e ≥ 2` and every real `δ ∈ [0, 1)`,
`(1 - δ)^((e - 1)/e) + (1 + δ)^((e - 1)/e) ≤ 2 - ((e - 1) / e^2) * δ^2`. -/
lemma concavity_gap {e : ℕ} (he : 2 ≤ e) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) ^ (((e : ℝ) - 1) / (e : ℝ)) + (1 + δ) ^ (((e : ℝ) - 1) / (e : ℝ)) ≤
      2 - (((e : ℝ) - 1) / ((e : ℝ) ^ 2)) * δ ^ 2 := by
  let α : ℝ := ((e : ℝ) - 1) / (e : ℝ)
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hα0 : 0 < α := by unfold α; apply div_pos <;> linarith
  have hα1 : α < 1 := by unfold α; rw [div_lt_one (by linarith)]; linarith
  have hcoef : α * (1 - α) = ((e : ℝ) - 1) / ((e : ℝ) ^ 2) := by
    unfold α
    have he0 : (e : ℝ) ≠ 0 := by linarith
    field_simp [he0]
    ring
  let g : ℝ → ℝ := fun u => (1 + u) ^ α + (1 - u) ^ α + α * (1 - α) * u ^ 2
  let g' : ℝ → ℝ := fun u =>
    α * (1 + u) ^ (α - 1) - α * (1 - u) ^ (α - 1) + 2 * α * (1 - α) * u
  let g'' : ℝ → ℝ := fun u =>
    α * (α - 1) * (1 + u) ^ (α - 2) + α * (α - 1) * (1 - u) ^ (α - 2) + 2 * α * (1 - α)
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g (g' u) u := by
    intro u hu
    have hpos1 : 0 < 1 + u := by linarith [hu.1]
    have hpos2 : 0 < 1 - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun x => (1 + x) ^ α) (1 * α * (1 + u) ^ (α - 1)) u := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      exact hlin.rpow_const (Or.inl hpos1.ne')
    have d2 : HasDerivAt (fun x => (1 - x) ^ α) (-1 * α * (1 - u) ^ (α - 1)) u := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      exact hlin.rpow_const (Or.inl hpos2.ne')
    have d3 : HasDerivAt (fun x : ℝ => α * (1 - α) * x ^ 2) (α * (1 - α) * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (α * (1 - α))
    exact ((d1.add d2).add d3).congr_deriv (by
      show _ = α * (1 + u) ^ (α - 1) - α * (1 - u) ^ (α - 1) + 2 * α * (1 - α) * u
      ring)
  have hg'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g' (g'' u) u := by
    intro u hu
    have hpos1 : 0 < 1 + u := by linarith [hu.1]
    have hpos2 : 0 < 1 - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun x => α * (1 + x) ^ (α - 1))
        (α * (1 * (α - 1) * (1 + u) ^ ((α - 1) - 1))) u := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      exact (hlin.rpow_const (Or.inl hpos1.ne')).const_mul α
    have d2 : HasDerivAt (fun x => α * (1 - x) ^ (α - 1))
        (α * (-1 * (α - 1) * (1 - u) ^ ((α - 1) - 1))) u := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      exact (hlin.rpow_const (Or.inl hpos2.ne')).const_mul α
    have d3 : HasDerivAt (fun x : ℝ => 2 * α * (1 - α) * x) (2 * α * (1 - α) * 1) u :=
      (hasDerivAt_id u).const_mul (2 * α * (1 - α))
    exact ((d1.sub d2).add d3).congr_deriv (by
      show _ = α * (α - 1) * (1 + u) ^ (α - 2) + α * (α - 1) * (1 - u) ^ (α - 2) +
        2 * α * (1 - α)
      rw [show α - 1 - 1 = α - 2 by ring]
      ring)
  -- AM–GM shows `g''(u) ≤ 0` on `[0, δ]`.
  have hg''_nonpos : ∀ u ∈ Set.Icc (0 : ℝ) δ, g'' u ≤ 0 := by
    intro u hu
    have hpos1 : 0 < 1 + u := by linarith [hu.1]
    have hpos2 : 0 < 1 - u := by linarith [hu.2]
    let x := (1 + u) ^ ((α - 2) / 2)
    let y := (1 - u) ^ ((α - 2) / 2)
    have hx2 : x ^ 2 = (1 + u) ^ (α - 2) := by
      simp only [x, ← Real.rpow_natCast, ← Real.rpow_mul hpos1.le]
      congr 1; ring
    have hy2 : y ^ 2 = (1 - u) ^ (α - 2) := by
      simp only [y, ← Real.rpow_natCast, ← Real.rpow_mul hpos2.le]
      congr 1; ring
    have hxy : x * y = (1 - u ^ 2) ^ ((α - 2) / 2) := by
      simp only [x, y, ← Real.mul_rpow hpos1.le hpos2.le]
      congr 1; ring
    have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1u2_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
    have hge1 : 1 ≤ (1 - u ^ 2) ^ ((α - 2) / 2) := by
      calc (1 : ℝ) = (1 : ℝ) ^ ((α - 2) / 2) := (Real.one_rpow _).symm
        _ ≤ (1 - u ^ 2) ^ ((α - 2) / 2) :=
            Real.rpow_le_rpow_of_nonpos h1u2_pos h1u2_le (by linarith)
    have hamgm : 2 ≤ (1 + u) ^ (α - 2) + (1 - u) ^ (α - 2) := by
      have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
      nlinarith [hx2, hy2, hxy, hge1]
    have hfac : 0 < α * (1 - α) := mul_pos hα0 (sub_pos.mpr hα1)
    unfold g''
    nlinarith
  have hg'_anti : AntitoneOn g' (Set.Icc 0 δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) ?_ ?_ ?_
    · exact fun u hu => (hg'_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have huIcc : u ∈ Set.Icc 0 δ := interior_subset hu
      rw [(hg'_deriv u huIcc).deriv]
      exact hg''_nonpos u huIcc
  have hg'_nonpos : ∀ u ∈ Set.Icc (0 : ℝ) δ, g' u ≤ 0 := by
    intro u hu
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ0⟩
    have h := hg'_anti h0mem hu hu.1
    have hg'0 : g' 0 = 0 := by simp [g']
    linarith
  have hg_anti : AntitoneOn g (Set.Icc 0 δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) ?_ ?_ ?_
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have huIcc : u ∈ Set.Icc 0 δ := interior_subset hu
      rw [(hg_deriv u huIcc).deriv]
      exact hg'_nonpos u huIcc
  have hle := hg_anti ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  have hg0 : g 0 = 2 := by simp [g]; norm_num
  have hgd : g δ = (1 + δ) ^ α + (1 - δ) ^ α + (((e : ℝ) - 1) / ((e : ℝ) ^ 2)) * δ ^ 2 := by
    simp [g, hcoef]
  linarith

/-! ### Section 10: Main Theorem (Asymptotic Gap, Explicit Threshold, and Conjecture 5.3) -/

/-- Explicit constants `δ_e = (1 - c_e)^e`, `θ_e`, and effective threshold `R_0(e)`. -/
noncomputable def deltaConst (e : ℕ) : ℝ :=
  (1 - cConst e) ^ e

noncomputable def thetaConst (e : ℕ) : ℝ :=
  (1 - deltaConst e) ^ (((e : ℝ) - 1) / (e : ℝ)) +
  (1 + deltaConst e) ^ (((e : ℝ) - 1) / (e : ℝ)) - 1

noncomputable def thresholdR0 (e : ℕ) : ℕ :=
  Nat.floor (36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e)) + 1

lemma deltaConst_pos {e : ℕ} (he : 2 ≤ e) : 0 < deltaConst e := by
  unfold deltaConst
  exact pow_pos (sub_pos.mpr (cConst_lt_one he)) e

lemma deltaConst_lt_one {e : ℕ} (he : 2 ≤ e) : deltaConst e < 1 := by
  unfold deltaConst
  have h1 : 0 < 1 - cConst e := sub_pos.mpr (cConst_lt_one he)
  have h2 : 1 - cConst e < 1 := by linarith [cConst_pos (e := e) (by omega)]
  exact pow_lt_one₀ h1.le h2 (by omega)

lemma thetaConst_le {e : ℕ} (he : 2 ≤ e) :
    thetaConst e ≤ 1 - (((e : ℝ) - 1) / ((e : ℝ) ^ 2)) * (deltaConst e) ^ 2 := by
  unfold thetaConst
  have h := concavity_gap he (deltaConst_pos he).le (deltaConst_lt_one he)
  linarith

lemma thetaConst_lt_one {e : ℕ} (he : 2 ≤ e) : thetaConst e < 1 := by
  refine lt_of_le_of_lt (thetaConst_le he) ?_
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hδ : 0 < deltaConst e := deltaConst_pos he
  have hpos : 0 < (((e : ℝ) - 1) / ((e : ℝ) ^ 2)) * (deltaConst e) ^ 2 :=
    mul_pos (div_pos (by linarith) (by positivity)) (by positivity)
  linarith

/-- Core uniform ratio bound `(5)`: whenever `R = macaulayBaseRank e m` satisfies `(C1)` and `(C2)`
for a chosen `δ ∈ (0, δ_e)`, every numerical semigroup `Γ` with `edim Γ = e + 1` and `mult Γ = m`
satisfies the explicit ratio bound. -/
lemma uniform_ratio_bound {e m : ℕ} (he : 2 ≤ e) (hm : e < m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδlt : δ < deltaConst e)
    (hC1 : (1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ))) * (macaulayBaseRank e m : ℝ) ≥
      3 * (e : ℝ) + 1 + δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ))
    (hC2 : (1 - (1 - δ) ^ ((1 : ℝ) / (e : ℝ))) * (macaulayBaseRank e m : ℝ) ≥ (e : ℝ) + 1)
    (Γ : NumericalSemigroup) (hedim : Γ.edim = e + 1) (hmult : Γ.mult = m) :
    (Γ.type : ℝ) / (D e m : ℝ) ≤
      ((1 - δ) ^ ((1 : ℝ) / (e : ℝ)) + 2 * (e : ℝ) / (macaulayBaseRank e m : ℝ)) ^ (e - 1) +
      ((1 + δ) ^ ((1 : ℝ) / (e : ℝ)) + (3 * (e : ℝ) + 2) / (macaulayBaseRank e m : ℝ)) ^ (e - 1) - 1 := by
  set R := macaulayBaseRank e m
  have ⟨hR1, hRle, hRlt⟩ := macaulayBaseRank_spec (by omega) hm
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hδ1 : δ < 1 := lt_trans hδlt (deltaConst_lt_one he)
  have he0 : (e : ℝ) ≠ 0 := by linarith
  -- Apply Lemma 1 and Lemma 3.
  obtain ⟨L, A, hLidx, hAcard, h0A, hAideal, hpack, htype_le⟩ :=
    lex_order_ideal_of_semigroup he Γ hedim hmult
  obtain ⟨v, hvL, hv0, hM1, hMle⟩ :=
    exists_short_lattice_vector he (by omega : 1 ≤ m) L hLidx
  set M := max (posNorm v) (negNorm v)
  -- Bound `M < c_e * R + 3*e + 1`.
  have hM_bound : (M : ℝ) < cConst e * (R : ℝ) + 3 * (e : ℝ) + 1 := by
    have hfm_lt : ((e.factorial * m : ℕ) : ℝ) < ((R + e + 1 : ℕ) : ℝ) ^ e := by
      have h1 : e.factorial * m < e.factorial * Nat.choose (e + R + 1) e :=
        Nat.mul_lt_mul_of_pos_left hRlt (Nat.factorial_pos e)
      have h2 : e.factorial * Nat.choose (e + (R + 1)) e ≤ (R + 1 + e) ^ e :=
        factorial_mul_choose_le_pow e (R + 1)
      have h3 : e.factorial * m < (R + e + 1) ^ e := by
        have ha : e + R + 1 = e + (R + 1) := by omega
        have hb : R + 1 + e = R + e + 1 := by omega
        rw [ha] at h1
        rw [hb] at h2
        exact lt_of_lt_of_le h1 h2
      exact_mod_cast h3
    have hrpow_lt : ((e.factorial * m : ℕ) : ℝ) ^ ((1 : ℝ) / (e : ℝ)) <
        (R : ℝ) + (e : ℝ) + 1 := by
      have h1 := Real.rpow_lt_rpow (by positivity) hfm_lt (show (0 : ℝ) < 1 / (e : ℝ) by positivity)
      have h2 : (((R + e + 1 : ℕ) : ℝ) ^ e) ^ ((1 : ℝ) / (e : ℝ)) = (R : ℝ) + (e : ℝ) + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        simp only [mul_one_div_cancel he0, Real.rpow_one, Nat.cast_add, Nat.cast_one]
      linarith
    have hce_pos : 0 < cConst e := cConst_pos (by omega)
    have hce_lt : cConst e < 1 := cConst_lt_one he
    have hmul : cConst e * ((e.factorial * m : ℕ) : ℝ) ^ ((1 : ℝ) / (e : ℝ)) <
        cConst e * ((R : ℝ) + (e : ℝ) + 1) := mul_lt_mul_of_pos_left hrpow_lt hce_pos
    have hce1 : cConst e * ((e : ℝ) + 1) ≤ (e : ℝ) + 1 :=
      mul_le_of_le_one_left (by positivity) hce_lt.le
    have hMcast : ((M : ℕ) : ℝ) = max (posNorm v : ℝ) (negNorm v : ℝ) := Nat.cast_max _ _
    linarith
  -- Verify `R - M > δ^(1/e) * (R + e) > 0`.
  have hRM_gt : δ ^ ((1 : ℝ) / (e : ℝ)) * ((R : ℝ) + (e : ℝ)) < (R : ℝ) - (M : ℝ) := by
    linarith
  have hRM_pos : (0 : ℝ) < (R : ℝ) - (M : ℝ) := by
    have : 0 < δ ^ ((1 : ℝ) / (e : ℝ)) * ((R : ℝ) + (e : ℝ)) := by positivity
    linarith
  have hMR : M ≤ R := by
    have : (M : ℝ) < (R : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  -- Apply Lemma 4 and verify `Δ' = δ * |Δ_R| ≤ Δ_miss`.
  let Δ' : ℝ := δ * (Nat.choose (e + R) e : ℝ)
  have hL4 := card_inter_simplex_le (R := R) L A hpack hvL hv0 hMR
  have hmiss : ((A ∩ simplex e R).card : ℝ) ≤ (Nat.choose (e + R) e : ℝ) - Δ' := by
    have h1 : (Nat.choose (e + R - M) e : ℝ) ≥ Δ' := by
      have hfac_pos : (0 : ℝ) < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
      have hlow : (((R - M : ℕ) : ℝ)) ^ e ≤ (e.factorial : ℝ) * (Nat.choose (e + (R - M)) e : ℝ) := by
        exact_mod_cast pow_le_factorial_mul_choose' e (R - M)
      have hsub_eq : e + (R - M) = e + R - M := by omega
      rw [hsub_eq] at hlow
      have hcast_sub : ((R - M : ℕ) : ℝ) = (R : ℝ) - (M : ℝ) := Nat.cast_sub hMR
      rw [hcast_sub] at hlow
      have hpow : δ * ((R : ℝ) + (e : ℝ)) ^ e ≤ ((R : ℝ) - (M : ℝ)) ^ e := by
        have h1' := pow_le_pow_left₀ (by positivity) hRM_gt.le e
        rw [mul_pow] at h1'
        have hδpow : (δ ^ ((1 : ℝ) / (e : ℝ))) ^ e = δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
          rw [one_div_mul_cancel he0, Real.rpow_one]
        rwa [hδpow] at h1'
      have hup : (e.factorial : ℝ) * (Nat.choose (e + R) e : ℝ) ≤ ((R : ℝ) + (e : ℝ)) ^ e := by
        exact_mod_cast factorial_mul_choose_le_pow e R
      have hchain : (e.factorial : ℝ) * Δ' ≤ (e.factorial : ℝ) * (Nat.choose (e + R - M) e : ℝ) := by
        unfold Δ'
        linarith [mul_le_mul_of_nonneg_left hup hδ0.le]
      exact le_of_mul_le_mul_left hchain hfac_pos
    have hle_choose : Nat.choose (e + R - M) e ≤ Nat.choose (e + R) e :=
      Nat.choose_le_choose e (by omega)
    have hL4' : ((A ∩ simplex e R).card : ℝ) ≤
        (Nat.choose (e + R) e : ℝ) - (Nat.choose (e + R - M) e : ℝ) := by
      have : ((A ∩ simplex e R).card : ℝ) ≤
          ((Nat.choose (e + R) e - Nat.choose (e + R - M) e : ℕ) : ℝ) := by
        exact_mod_cast hL4
      rwa [Nat.cast_sub hle_choose] at this
    linarith
  -- Define `a` and `b`.
  set A₀ : ℝ := (1 - δ) ^ ((1 : ℝ) / (e : ℝ))
  set B₀ : ℝ := (1 + δ) ^ ((1 : ℝ) / (e : ℝ))
  have hA₀_pos : 0 < A₀ := Real.rpow_pos_of_pos (by linarith) _
  have hA₀_lt : A₀ < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  have hB₀_gt : 1 < B₀ := Real.one_lt_rpow (by linarith) (by positivity)
  have hB₀_lt : B₀ < 2 := by
    have h1 : 1 + δ < 2 := by linarith
    have h2 : B₀ < (2 : ℝ) ^ ((1 : ℝ) / (e : ℝ)) :=
      Real.rpow_lt_rpow (by linarith) h1 (by positivity)
    have h3 : (2 : ℝ) ^ ((1 : ℝ) / (e : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / (e : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by linarith)]; linarith)
        _ = 2 := Real.rpow_one 2
    linarith
  let a : ℕ := Nat.ceil (A₀ * ((R : ℝ) + (e : ℝ)))
  let b : ℕ := Nat.ceil (B₀ * ((R : ℝ) + (e : ℝ) + 1))
  have ha_ge : A₀ * ((R : ℝ) + (e : ℝ)) ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < A₀ * ((R : ℝ) + (e : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb_ge : B₀ * ((R : ℝ) + (e : ℝ) + 1) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_lt : (b : ℝ) < B₀ * ((R : ℝ) + (e : ℝ) + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA₀e : A₀ * (e : ℝ) ≤ (e : ℝ) := mul_le_of_le_one_left (by positivity) hA₀_lt.le
  have hB₀e : B₀ * (e : ℝ) ≤ 2 * (e : ℝ) := mul_le_mul_of_nonneg_right hB₀_lt.le (by positivity)
  have haR : a ≤ R := by
    have h1 : (a : ℝ) < (R : ℝ) := by linarith [ha_lt, hA₀e, hC2]
    exact le_of_lt (by exact_mod_cast h1)
  have hRb : R ≤ b := by
    have h1 : (R : ℝ) ≤ (b : ℝ) := by
      have := le_mul_of_one_le_left (show (0 : ℝ) ≤ (R : ℝ) + (e : ℝ) + 1 by positivity) hB₀_gt.le
      linarith
    exact_mod_cast h1
  -- Verify `|Δ_a| ≥ |Δ_R| - Δ'` and `|Δ_b| ≥ m + Δ'`.
  have hΔa : (Nat.choose (e + R) e : ℝ) - Δ' ≤ (Nat.choose (e + a) e : ℝ) := by
    have hfac_pos : (0 : ℝ) < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
    have h1 : ((a : ℝ)) ^ e ≤ (e.factorial : ℝ) * (Nat.choose (e + a) e : ℝ) := by
      exact_mod_cast pow_le_factorial_mul_choose' e a
    have h2 : (1 - δ) * ((R : ℝ) + (e : ℝ)) ^ e ≤ (a : ℝ) ^ e := by
      have hp := pow_le_pow_left₀ (by positivity) ha_ge e
      rw [mul_pow] at hp
      have hAp : A₀ ^ e = 1 - δ := by
        simp only [A₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 - δ by linarith)]
        rw [one_div_mul_cancel he0, Real.rpow_one]
      rwa [hAp] at hp
    have h3 : (e.factorial : ℝ) * (Nat.choose (e + R) e : ℝ) ≤ ((R : ℝ) + (e : ℝ)) ^ e := by
      exact_mod_cast factorial_mul_choose_le_pow e R
    have hmul : (e.factorial : ℝ) * ((Nat.choose (e + R) e : ℝ) - Δ') ≤
        (e.factorial : ℝ) * (Nat.choose (e + a) e : ℝ) := by
      unfold Δ'
      linarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 - δ by linarith)]
    exact le_of_mul_le_mul_left hmul hfac_pos
  have hΔb : (m : ℝ) + Δ' ≤ (Nat.choose (e + b) e : ℝ) := by
    have hfac_pos : (0 : ℝ) < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
    have h1 : ((b : ℝ)) ^ e ≤ (e.factorial : ℝ) * (Nat.choose (e + b) e : ℝ) := by
      exact_mod_cast pow_le_factorial_mul_choose' e b
    have h2 : (1 + δ) * ((R : ℝ) + (e : ℝ) + 1) ^ e ≤ (b : ℝ) ^ e := by
      have hp := pow_le_pow_left₀ (by positivity) hb_ge e
      rw [mul_pow] at hp
      have hBp : B₀ ^ e = 1 + δ := by
        simp only [B₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 + δ by linarith)]
        rw [one_div_mul_cancel he0, Real.rpow_one]
      rwa [hBp] at hp
    have h3 : (e.factorial : ℝ) * (Nat.choose (e + R + 1) e : ℝ) ≤ ((R : ℝ) + (e : ℝ) + 1) ^ e := by
      have := factorial_mul_choose_le_pow e (R + 1)
      have ha' : e + (R + 1) = e + R + 1 := by omega
      have hb' : R + 1 + e = R + e + 1 := by omega
      rw [ha', hb'] at this
      have hcast : ((e.factorial * Nat.choose (e + R + 1) e : ℕ) : ℝ) ≤ (((R + e + 1) ^ e : ℕ) : ℝ) := by
        exact_mod_cast this
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcast
    have h4 : (e.factorial : ℝ) * (Nat.choose (e + R) e : ℝ) ≤ ((R : ℝ) + (e : ℝ) + 1) ^ e := by
      have hle' : (e.factorial : ℝ) * (Nat.choose (e + R) e : ℝ) ≤ ((R : ℝ) + (e : ℝ)) ^ e := by
        exact_mod_cast factorial_mul_choose_le_pow e R
      have hle'' : ((R : ℝ) + (e : ℝ)) ^ e ≤ ((R : ℝ) + (e : ℝ) + 1) ^ e :=
        pow_le_pow_left₀ (by positivity) (by linarith) e
      linarith
    have hm_lt : (m : ℝ) < (Nat.choose (e + R + 1) e : ℝ) := by exact_mod_cast hRlt
    have hmul : (e.factorial : ℝ) * ((m : ℝ) + Δ') ≤
        (e.factorial : ℝ) * (Nat.choose (e + b) e : ℝ) := by
      unfold Δ'
      linarith [mul_le_mul_of_nonneg_left hm_lt.le hfac_pos.le,
        mul_le_mul_of_nonneg_left h4 hδ0.le, mul_le_mul_of_nonneg_left h3 hδ0.le]
    exact le_of_mul_le_mul_left hmul hfac_pos
  -- Apply Lemma 5 (Master Corollary).
  have hMC := master_corollary he A ⟨0, h0A⟩ hAideal hAcard Δ' hmiss haR hRb hΔa hΔb
  have htype_MC : (Γ.type : ℝ) ≤
      (Nat.choose (e + a - 1) (e - 1) : ℝ) +
      (Nat.choose (e + b - 1) (e - 1) : ℝ) -
      (Nat.choose (e + R - 1) (e - 1) : ℝ) :=
    le_trans (by exact_mod_cast htype_le) hMC
  -- Divide by `D e m ≥ choose (e + R - 1) (e - 1) ≥ R^(e-1) / (e-1)!`.
  have hDge : (Nat.choose (e + R - 1) (e - 1) : ℝ) ≤ (D e m : ℝ) := by
    exact_mod_cast D_ge_choose he hm
  have hchR_pos : (0 : ℝ) < (Nat.choose (e + R - 1) (e - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : e - 1 ≤ e + R - 1)
  have hDpos : (0 : ℝ) < (D e m : ℝ) := lt_of_lt_of_le hchR_pos hDge
  have hstep1 : (Γ.type : ℝ) / (D e m : ℝ) ≤
      ((Nat.choose (e + a - 1) (e - 1) : ℝ) + (Nat.choose (e + b - 1) (e - 1) : ℝ)) /
        (Nat.choose (e + R - 1) (e - 1) : ℝ) - 1 := by
    have hnonneg : 0 ≤ (Nat.choose (e + a - 1) (e - 1) : ℝ) +
        (Nat.choose (e + b - 1) (e - 1) : ℝ) - (Nat.choose (e + R - 1) (e - 1) : ℝ) :=
      le_trans (Nat.cast_nonneg _) htype_MC
    calc (Γ.type : ℝ) / (D e m : ℝ)
        ≤ ((Nat.choose (e + a - 1) (e - 1) : ℝ) + (Nat.choose (e + b - 1) (e - 1) : ℝ) -
            (Nat.choose (e + R - 1) (e - 1) : ℝ)) / (D e m : ℝ) :=
          div_le_div_of_nonneg_right htype_MC hDpos.le
      _ ≤ ((Nat.choose (e + a - 1) (e - 1) : ℝ) + (Nat.choose (e + b - 1) (e - 1) : ℝ) -
            (Nat.choose (e + R - 1) (e - 1) : ℝ)) / (Nat.choose (e + R - 1) (e - 1) : ℝ) :=
          div_le_div_of_nonneg_left hnonneg hchR_pos hDge
      _ = ((Nat.choose (e + a - 1) (e - 1) : ℝ) + (Nat.choose (e + b - 1) (e - 1) : ℝ)) /
            (Nat.choose (e + R - 1) (e - 1) : ℝ) - 1 := by
          rw [sub_div, div_self hchR_pos.ne']
  -- Bound the two binomial ratios via `(2)`.
  have hfac1_pos : (0 : ℝ) < ((e - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (e - 1)
  have hR_low : (R : ℝ) ^ (e - 1) ≤ ((e - 1).factorial : ℝ) * (Nat.choose (e + R - 1) (e - 1) : ℝ) := by
    have := pow_le_factorial_mul_choose' (e - 1) R
    have hsub : e - 1 + R = e + R - 1 := by omega
    rw [hsub] at this
    exact_mod_cast this
  have ha_up : ((e - 1).factorial : ℝ) * (Nat.choose (e + a - 1) (e - 1) : ℝ) ≤
      (A₀ * (R : ℝ) + 2 * (e : ℝ)) ^ (e - 1) := by
    have h1 := factorial_mul_choose_le_pow (e - 1) a
    have hsub : e - 1 + a = e + a - 1 := by omega
    rw [hsub] at h1
    have h1' : ((e - 1).factorial : ℝ) * (Nat.choose (e + a - 1) (e - 1) : ℝ) ≤
        ((a : ℝ) + (e : ℝ) - 1) ^ (e - 1) := by
      have hcast : (((e - 1).factorial * Nat.choose (e + a - 1) (e - 1) : ℕ) : ℝ) ≤
          (((a + (e - 1)) ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have he1 : ((a + (e - 1) : ℕ) : ℝ) = (a : ℝ) + (e : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; simp; ring
      simpa [Nat.cast_mul, Nat.cast_pow, he1] using hcast
    have h2 : (a : ℝ) + (e : ℝ) - 1 ≤ A₀ * (R : ℝ) + 2 * (e : ℝ) := by linarith [ha_lt, hA₀e]
    exact le_trans h1' (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) h2 (e - 1))
  have hb_up : ((e - 1).factorial : ℝ) * (Nat.choose (e + b - 1) (e - 1) : ℝ) ≤
      (B₀ * (R : ℝ) + 3 * (e : ℝ) + 2) ^ (e - 1) := by
    have h1 := factorial_mul_choose_le_pow (e - 1) b
    have hsub : e - 1 + b = e + b - 1 := by omega
    rw [hsub] at h1
    have h1' : ((e - 1).factorial : ℝ) * (Nat.choose (e + b - 1) (e - 1) : ℝ) ≤
        ((b : ℝ) + (e : ℝ) - 1) ^ (e - 1) := by
      have hcast : (((e - 1).factorial * Nat.choose (e + b - 1) (e - 1) : ℕ) : ℝ) ≤
          (((b + (e - 1)) ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have he1 : ((b + (e - 1) : ℕ) : ℝ) = (b : ℝ) + (e : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; simp; ring
      simpa [Nat.cast_mul, Nat.cast_pow, he1] using hcast
    have h2 : (b : ℝ) + (e : ℝ) - 1 ≤ B₀ * (R : ℝ) + 3 * (e : ℝ) + 2 := by linarith [hb_lt, hB₀e]
    exact le_trans h1' (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) h2 (e - 1))
  have hrat_a : (Nat.choose (e + a - 1) (e - 1) : ℝ) / (Nat.choose (e + R - 1) (e - 1) : ℝ) ≤
      (A₀ + 2 * (e : ℝ) / (R : ℝ)) ^ (e - 1) := by
    have h1 : (A₀ + 2 * (e : ℝ) / (R : ℝ)) ^ (e - 1) =
        (A₀ * (R : ℝ) + 2 * (e : ℝ)) ^ (e - 1) / (R : ℝ) ^ (e - 1) := by
      rw [← div_pow, add_div, mul_div_cancel_right₀ _ hRpos.ne']
    rw [h1, div_le_div_iff₀ hchR_pos (pow_pos hRpos _)]
    have hmul : ((e - 1).factorial : ℝ) *
        ((Nat.choose (e + a - 1) (e - 1) : ℝ) * (R : ℝ) ^ (e - 1)) ≤
        ((e - 1).factorial : ℝ) *
        ((A₀ * (R : ℝ) + 2 * (e : ℝ)) ^ (e - 1) * (Nat.choose (e + R - 1) (e - 1) : ℝ)) := by
      have hprod := mul_le_mul ha_up hR_low (by positivity) (by positivity)
      linarith
    exact le_of_mul_le_mul_left hmul hfac1_pos
  have hrat_b : (Nat.choose (e + b - 1) (e - 1) : ℝ) / (Nat.choose (e + R - 1) (e - 1) : ℝ) ≤
      (B₀ + (3 * (e : ℝ) + 2) / (R : ℝ)) ^ (e - 1) := by
    have h1 : (B₀ + (3 * (e : ℝ) + 2) / (R : ℝ)) ^ (e - 1) =
        (B₀ * (R : ℝ) + 3 * (e : ℝ) + 2) ^ (e - 1) / (R : ℝ) ^ (e - 1) := by
      rw [← div_pow]
      congr 1
      field_simp [hRpos.ne']
      ring
    rw [h1, div_le_div_iff₀ hchR_pos (pow_pos hRpos _)]
    have hmul : ((e - 1).factorial : ℝ) *
        ((Nat.choose (e + b - 1) (e - 1) : ℝ) * (R : ℝ) ^ (e - 1)) ≤
        ((e - 1).factorial : ℝ) *
        ((B₀ * (R : ℝ) + 3 * (e : ℝ) + 2) ^ (e - 1) * (Nat.choose (e + R - 1) (e - 1) : ℝ)) := by
      have hprod := mul_le_mul hb_up hR_low (by positivity) (by positivity)
      linarith
    exact le_of_mul_le_mul_left hmul hfac1_pos
  rw [add_div] at hstep1
  linarith

/-- Uniform ratio bound for `T(e, m) / D(e, m)`. -/
lemma uniform_ratio_bound_T {e m : ℕ} (he : 2 ≤ e) (hm : e < m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδlt : δ < deltaConst e)
    (hC1 : (1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ))) * (macaulayBaseRank e m : ℝ) ≥
      3 * (e : ℝ) + 1 + δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ))
    (hC2 : (1 - (1 - δ) ^ ((1 : ℝ) / (e : ℝ))) * (macaulayBaseRank e m : ℝ) ≥ (e : ℝ) + 1) :
    (T e m : ℝ) / (D e m : ℝ) ≤
      ((1 - δ) ^ ((1 : ℝ) / (e : ℝ)) + 2 * (e : ℝ) / (macaulayBaseRank e m : ℝ)) ^ (e - 1) +
      ((1 + δ) ^ ((1 : ℝ) / (e : ℝ)) + (3 * (e : ℝ) + 2) / (macaulayBaseRank e m : ℝ)) ^ (e - 1) - 1 := by
  set RHS :=
    ((1 - δ) ^ ((1 : ℝ) / (e : ℝ)) + 2 * (e : ℝ) / (macaulayBaseRank e m : ℝ)) ^ (e - 1) +
    ((1 + δ) ^ ((1 : ℝ) / (e : ℝ)) + (3 * (e : ℝ) + 2) / (macaulayBaseRank e m : ℝ)) ^ (e - 1) - 1
  have hDpos : (0 : ℝ) < (D e m : ℝ) := by
    have hR := (macaulayBaseRank_spec (by omega) hm).1
    have h1 : 0 < Nat.choose (e + macaulayBaseRank e m - 1) (e - 1) :=
      Nat.choose_pos (by omega)
    have h2 := D_ge_choose he hm
    exact_mod_cast lt_of_lt_of_le h1 h2
  rw [div_le_iff₀ hDpos]
  -- `T e m` is attained by some numerical semigroup `Γ` (since it is the `sSup` of a bounded nonempty set of `ℕ`).
  have hne : {t : ℕ | ∃ Γ : NumericalSemigroup, Γ.edim = e + 1 ∧ Γ.mult = m ∧ Γ.type = t}.Nonempty := by
    obtain ⟨Γ₀, h1, h2⟩ := NumericalSemigroup.exists_with_edim_mult (by omega) hm
    exact ⟨Γ₀.type, Γ₀, h1, h2, rfl⟩
  have hbdd : BddAbove {t : ℕ | ∃ Γ : NumericalSemigroup, Γ.edim = e + 1 ∧ Γ.mult = m ∧ Γ.type = t} := by
    refine ⟨m - 1, ?_⟩
    rintro t ⟨Γ', hed', hm', rfl⟩
    have := Γ'.type_le_mult_sub_one (by omega)
    omega
  have hmem : T e m ∈ {t : ℕ | ∃ Γ : NumericalSemigroup, Γ.edim = e + 1 ∧ Γ.mult = m ∧ Γ.type = t} :=
    Nat.sSup_mem hne hbdd
  obtain ⟨Γ, hed, hmu, hteq⟩ := hmem
  rw [← hteq]
  exact (div_le_iff₀ hDpos).mp (uniform_ratio_bound he hm hδ0 hδlt hC1 hC2 Γ hed hmu)

lemma threshold_R_gt {e R : ℕ} (he : 2 ≤ e) (hR : thresholdR0 e ≤ R) {δ : ℝ}
    (hδdef : δ = 1 / 2 * deltaConst e) :
    36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e) < (R : ℝ) ∧
    9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2 < (R : ℝ) := by
  have h1ce_pos : 0 < 1 - cConst e := sub_pos.mpr (cConst_lt_one he)
  have hR_gt_1 : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e) < (R : ℝ) := by
    have h1 : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e) <
        (thresholdR0 e : ℝ) := by
      unfold thresholdR0
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 : (thresholdR0 e : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  refine ⟨hR_gt_1, ?_⟩
  have hδsq : δ ^ 2 = (1 / 4 : ℝ) * (1 - cConst e) ^ (2 * e) := by
    rw [hδdef, deltaConst, mul_pow, ← pow_mul, mul_comm e 2]
    norm_num
  rw [hδsq]
  have hpos : 0 < (1 - cConst e) ^ (2 * e) := pow_pos h1ce_pos _
  have heq : 9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / ((1 / 4 : ℝ) * (1 - cConst e) ^ (2 * e)) =
      36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e) := by
    field_simp [hpos.ne']
    ring
  linarith

lemma threshold_C1 {e : ℕ} (he : 2 ≤ e) {R δ : ℝ} (hδdef : δ = 1 / 2 * deltaConst e)
    (hR_gt_1 : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e) < R) :
    (1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ))) * R ≥
      3 * (e : ℝ) + 1 + δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ) := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have hce_lt : cConst e < 1 := cConst_lt_one he
  have h1ce_pos : 0 < 1 - cConst e := sub_pos.mpr hce_lt
  have h1ce_lt : 1 - cConst e < 1 := by linarith [cConst_pos (e := e) (by omega)]
  have hδ0 : 0 < δ := by rw [hδdef]; exact mul_pos (by norm_num) (deltaConst_pos he)
  have hδ1 : δ < 1 := by rw [hδdef]; linarith [deltaConst_lt_one he, deltaConst_pos he]
  have hbern1 : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (e : ℝ))) ^ e := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * (e : ℝ)))) (by
      have : 1 / (2 * (e : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) e
    rw [← sub_eq_add_neg] at h
    have heq : 1 + (e : ℝ) * -(1 / (2 * (e : ℝ))) = 1 / 2 := by field_simp [he0]; ring
    linarith [h, heq]
  have h2inv : ((1 / 2 : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) ≤ 1 - 1 / (2 * (e : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hbern1 (show (0 : ℝ) ≤ 1 / (e : ℝ) by positivity)
    have hnonneg : 0 ≤ 1 - 1 / (2 * (e : ℝ)) := by
      have : 1 / (2 * (e : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h2 : ((1 - 1 / (2 * (e : ℝ))) ^ e) ^ ((1 : ℝ) / (e : ℝ)) = 1 - 1 / (2 * (e : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, mul_one_div_cancel he0, Real.rpow_one]
    linarith
  have hδroot : δ ^ ((1 : ℝ) / (e : ℝ)) =
      ((1 / 2 : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) * (1 - cConst e) := by
    rw [hδdef, deltaConst, Real.mul_rpow (by norm_num) (pow_nonneg h1ce_pos.le e)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1ce_pos.le, mul_one_div_cancel he0, Real.rpow_one]
  have hgap1 : (1 - cConst e) / (2 * (e : ℝ)) ≤ 1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ)) := by
    rw [hδroot]
    have h1 := mul_le_mul_of_nonneg_right h2inv h1ce_pos.le
    have hid : (1 - 1 / (2 * (e : ℝ))) * (1 - cConst e) =
        1 - cConst e - (1 - cConst e) / (2 * (e : ℝ)) := by ring
    linarith
  have hpow_le : (1 - cConst e) ^ (2 * e) ≤ 1 - cConst e := by
    have h1 : (1 - cConst e) ^ (2 * e) ≤ (1 - cConst e) ^ 1 :=
      pow_le_pow_of_le_one h1ce_pos.le h1ce_lt.le (by omega)
    simpa using h1
  have hR_gt_lin : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) < R := by
    have h1 : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ≤
        36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) ^ (2 * e) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos h1ce_pos _) hpow_le
    linarith
  have hδroot_lt : δ ^ ((1 : ℝ) / (e : ℝ)) < 1 := Real.rpow_lt_one hδ0.le hδ1 (by positivity)
  have hcoef : 0 ≤ (1 - cConst e) / (2 * (e : ℝ)) := div_nonneg h1ce_pos.le (by positivity)
  have hprod1 : 18 * (e : ℝ) * (3 * (e : ℝ) + 2) ≤ ((1 - cConst e) / (2 * (e : ℝ))) * R := by
    have h1 : ((1 - cConst e) / (2 * (e : ℝ))) *
        (36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e)) =
        18 * (e : ℝ) * (3 * (e : ℝ) + 2) := by
      field_simp [he0, h1ce_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left hR_gt_lin.le hcoef
    linarith
  have hR0 : (0 : ℝ) ≤ R := by
    have : 0 < 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / (1 - cConst e) :=
      div_pos (by positivity) h1ce_pos
    linarith
  have hprod2 := mul_le_mul_of_nonneg_right hgap1 hR0
  have hδe : δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ) ≤ (e : ℝ) :=
    mul_le_of_le_one_left (by positivity) hδroot_lt.le
  linarith [sq_nonneg (e : ℝ)]

lemma threshold_C2 {e : ℕ} (he : 2 ≤ e) {R δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hR_gt_δ : 9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2 < R) :
    (1 - (1 - δ) ^ ((1 : ℝ) / (e : ℝ))) * R ≥ (e : ℝ) + 1 := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have hbern2 : 1 - δ ≤ (1 - δ / (e : ℝ)) ^ e := by
    have h := one_add_mul_le_pow (a := -(δ / (e : ℝ))) (by
      have : δ / (e : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) e
    rw [← sub_eq_add_neg] at h
    have heq : 1 + (e : ℝ) * -(δ / (e : ℝ)) = 1 - δ := by field_simp [he0]; ring
    linarith [h, heq]
  have hA₀_le : (1 - δ) ^ ((1 : ℝ) / (e : ℝ)) ≤ 1 - δ / (e : ℝ) := by
    have h1 := Real.rpow_le_rpow (by linarith) hbern2 (show (0 : ℝ) ≤ 1 / (e : ℝ) by positivity)
    have hnonneg : 0 ≤ 1 - δ / (e : ℝ) := by
      have : δ / (e : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h2 : ((1 - δ / (e : ℝ)) ^ e) ^ ((1 : ℝ) / (e : ℝ)) = 1 - δ / (e : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, mul_one_div_cancel he0, Real.rpow_one]
    linarith
  have hgap2 : δ / (e : ℝ) ≤ 1 - (1 - δ) ^ ((1 : ℝ) / (e : ℝ)) := by linarith
  have hR0 : (0 : ℝ) ≤ R := by
    have : 0 < 9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2 := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_right hgap2 hR0
  have h2 : (δ / (e : ℝ)) * (9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2) =
      9 * (e : ℝ) * (3 * (e : ℝ) + 2) / δ := by
    field_simp [he0, hδ0.ne']
  have h3 : 18 * (e : ℝ) * (3 * (e : ℝ) + 2) < 9 * (e : ℝ) * (3 * (e : ℝ) + 2) / δ := by
    rw [lt_div_iff₀ hδ0]
    have hX : 0 < 9 * (e : ℝ) * (3 * (e : ℝ) + 2) := by positivity
    linarith [mul_lt_mul_of_pos_left hδhalf hX]
  have h4 := mul_lt_mul_of_pos_left hR_gt_δ (show 0 < δ / (e : ℝ) by positivity)
  linarith [sq_nonneg (e : ℝ)]

/-- `(X + C)^(n+1) - X^(n+1) ≤ (n+1) * C * (X + C)^n` for `X, C ≥ 0`. -/
lemma pow_add_sub_pow_le {X C : ℝ} (hX : 0 ≤ X) (hC : 0 ≤ C) (n : ℕ) :
    (X + C) ^ (n + 1) - X ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * C * (X + C) ^ n := by
  induction n with
  | zero =>
    have h : (X + C) ^ (0 + 1) - X ^ (0 + 1) = ((0 + 1 : ℕ) : ℝ) * C * (X + C) ^ 0 := by
      push_cast; ring
    exact h.le
  | succ n ih =>
    have h1 : X ^ (n + 1) ≤ (X + C) ^ (n + 1) := pow_le_pow_left₀ hX (by linarith) _
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ X + C by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hC
    have e1 : (X + C) ^ (n + 1 + 1) - X ^ (n + 1 + 1) =
        (X + C) * ((X + C) ^ (n + 1) - X ^ (n + 1)) + C * X ^ (n + 1) := by ring
    have e2 : ((n + 1 + 1 : ℕ) : ℝ) * C * (X + C) ^ (n + 1) =
        (X + C) * (((n + 1 : ℕ) : ℝ) * C * (X + C) ^ n) + C * (X + C) ^ (n + 1) := by
      push_cast; ring
    rw [e1, e2]
    linarith

/-- Final estimate: the explicit ratio bound is `< 1` once `R > 9 e² (3e + 2) / δ²`. -/
lemma ratio_lt_one_aux {e : ℕ} (he : 2 ≤ e) {δ Rr t : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hR_gt_δ : 9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2 < Rr)
    (hrat : t ≤ ((1 - δ) ^ ((1 : ℝ) / (e : ℝ)) + 2 * (e : ℝ) / Rr) ^ (e - 1) +
      ((1 + δ) ^ ((1 : ℝ) / (e : ℝ)) + (3 * (e : ℝ) + 2) / Rr) ^ (e - 1) - 1) :
    t < 1 := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have hδ1 : δ < 1 := by linarith
  set A₀ : ℝ := (1 - δ) ^ ((1 : ℝ) / (e : ℝ))
  set B₀ : ℝ := (1 + δ) ^ ((1 : ℝ) / (e : ℝ))
  have hX : 0 < (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) := by positivity
  have hRpos : (0 : ℝ) < Rr := by
    have : 0 < 9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2 := by positivity
    linarith
  set C : ℝ := (3 * (e : ℝ) + 2) / Rr with hCdef
  have hCpos : 0 < C := div_pos (by linarith) hRpos
  have hδsq : δ ^ 2 < 1 / 4 := by
    have := mul_lt_mul'' hδhalf hδhalf hδ0.le hδ0.le
    nlinarith [this]
  have hRbig : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) < Rr := by
    have h1 : 36 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) <
        9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) / δ ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hδ0 2)]
      linarith [mul_lt_mul_of_pos_left hδsq hX]
    linarith
  have hClt : C < 1 / (e : ℝ) := by
    rw [hCdef, div_lt_div_iff₀ hRpos (by linarith)]
    have h1 := mul_nonneg (show 0 ≤ (e : ℝ) * (3 * (e : ℝ) + 2) by positivity)
      (show (0 : ℝ) ≤ 36 * (e : ℝ) - 1 by linarith)
    nlinarith [h1]
  have hexp3 : (1 + 1 / (e : ℝ)) ^ e < 3 := by
    have h1 : (1 + 1 / (e : ℝ)) ^ e ≤ (Real.exp (1 / (e : ℝ))) ^ e :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (e : ℝ))]) e
    have h2 : (Real.exp (1 / (e : ℝ))) ^ e = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [he0]
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hk : e - 1 = e - 2 + 1 := by omega
  have hkcast : ((e - 2 + 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
    rw [← hk, Nat.cast_sub (by omega)]; simp
  have hpow_diff : ∀ X : ℝ, 0 ≤ X →
      (X + C) ^ (e - 1) - X ^ (e - 1) ≤ ((e : ℝ) - 1) * C * (X + C) ^ (e - 2) := by
    intro X hX0
    rw [hk, ← hkcast]
    exact pow_add_sub_pow_le hX0 hCpos.le (e - 2)
  have hA₀_pos : 0 < A₀ := Real.rpow_pos_of_pos (by linarith) _
  have hA₀_lt : A₀ < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  have hB₀_gt : 1 < B₀ := Real.one_lt_rpow (by linarith) (by positivity)
  have h1e_ge1 : (1 : ℝ) ≤ 1 + 1 / (e : ℝ) := by
    linarith [show (0 : ℝ) < 1 / (e : ℝ) by positivity]
  have hpow_1e_le : (1 + 1 / (e : ℝ)) ^ (e - 2) < 3 := by
    have h1 : (1 + 1 / (e : ℝ)) ^ (e - 2) ≤ (1 + 1 / (e : ℝ)) ^ e :=
      pow_le_pow_right₀ h1e_ge1 (by omega)
    linarith
  have hAC_lt : (A₀ + C) ^ (e - 2) < 3 := by
    have h1 : (A₀ + C) ^ (e - 2) ≤ (1 + 1 / (e : ℝ)) ^ (e - 2) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (e - 2)
    linarith
  have hBC_lt : (B₀ + C) ^ (e - 2) < 6 := by
    have hBC_le : B₀ + C ≤ B₀ * (1 + 1 / (e : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hB₀_gt.le (show (0 : ℝ) ≤ 1 / (e : ℝ) by positivity)
      linarith
    have h1 : (B₀ + C) ^ (e - 2) ≤ (B₀ * (1 + 1 / (e : ℝ))) ^ (e - 2) :=
      pow_le_pow_left₀ (by linarith) hBC_le (e - 2)
    rw [mul_pow] at h1
    have hB_pow : B₀ ^ (e - 2) ≤ 1 + δ := by
      have hBe : B₀ ^ e = 1 + δ := by
        simp only [B₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 + δ by linarith)]
        rw [one_div_mul_cancel he0, Real.rpow_one]
      have hle' : B₀ ^ (e - 2) ≤ B₀ ^ e := pow_le_pow_right₀ hB₀_gt.le (by omega)
      linarith
    have hB_lt2 : B₀ ^ (e - 2) < 2 := by linarith
    have h2 := mul_lt_mul'' hB_lt2 hpow_1e_le (by positivity) (by positivity)
    linarith
  have hpos_coef : 0 < ((e : ℝ) - 1) * C := mul_pos (by linarith) hCpos
  have hA_diff : (A₀ + 2 * (e : ℝ) / Rr) ^ (e - 1) < A₀ ^ (e - 1) + 3 * ((e : ℝ) - 1) * C := by
    have h1 : (A₀ + 2 * (e : ℝ) / Rr) ^ (e - 1) ≤ (A₀ + C) ^ (e - 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (e - 1)
      have : 2 * (e : ℝ) / Rr ≤ C := div_le_div_of_nonneg_right (by linarith) hRpos.le
      linarith
    have h2 := hpow_diff A₀ hA₀_pos.le
    have h3 := mul_lt_mul_of_pos_left hAC_lt hpos_coef
    linarith
  have hB_diff : (B₀ + C) ^ (e - 1) < B₀ ^ (e - 1) + 6 * ((e : ℝ) - 1) * C := by
    have h2 := hpow_diff B₀ (by linarith)
    have h3 := mul_lt_mul_of_pos_left hBC_lt hpos_coef
    linarith
  have hA_rpow : A₀ ^ (e - 1) = (1 - δ) ^ (((e : ℝ) - 1) / (e : ℝ)) := by
    simp only [A₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 - δ by linarith)]
    congr 1
    have : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have hB_rpow : B₀ ^ (e - 1) = (1 + δ) ^ (((e : ℝ) - 1) / (e : ℝ)) := by
    simp only [B₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 + δ by linarith)]
    congr 1
    have : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have hgap := concavity_gap he hδ0.le hδ1
  have herr_lt : 9 * ((e : ℝ) - 1) * C < (((e : ℝ) - 1) / ((e : ℝ) ^ 2)) * δ ^ 2 := by
    rw [hCdef]
    have h1 : 9 * (e : ℝ) ^ 2 * (3 * (e : ℝ) + 2) < Rr * δ ^ 2 :=
      (div_lt_iff₀ (pow_pos hδ0 2)).mp hR_gt_δ
    have h2 : 9 * (3 * (e : ℝ) + 2) / Rr < δ ^ 2 / ((e : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ hRpos (pow_pos (by linarith) 2)]
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 (show 0 < (e : ℝ) - 1 by linarith)
    have hid1 : ((e : ℝ) - 1) * (9 * (3 * (e : ℝ) + 2) / Rr) =
        9 * ((e : ℝ) - 1) * ((3 * (e : ℝ) + 2) / Rr) := by ring
    have hid2 : ((e : ℝ) - 1) * (δ ^ 2 / (e : ℝ) ^ 2) =
        (((e : ℝ) - 1) / ((e : ℝ) ^ 2)) * δ ^ 2 := by ring
    linarith
  linarith [hrat, hA_diff, hB_diff, hA_rpow, hB_rpow, hgap, herr_lt]

/-- **Main Theorem, Part 2 (Explicit Effective Threshold):**
For every `e ≥ 2` and every `m ≥ choose (e + thresholdR0 e) e`, every numerical semigroup `Γ`
with `edim Γ = e + 1` and `mult Γ = m` satisfies `type Γ < D e m`. -/
theorem type_lt_D_of_ge_threshold {e m : ℕ} (he : 2 ≤ e)
    (hm : Nat.choose (e + thresholdR0 e) e ≤ m)
    (Γ : NumericalSemigroup) (hedim : Γ.edim = e + 1) (hmult : Γ.mult = m) :
    Γ.type < D e m := by
  have hR_ge_R0 : thresholdR0 e ≤ macaulayBaseRank e m :=
    macaulayBaseRank_ge_of_choose_le' (by omega) hm
  have hm_gt_e : e < m := by
    have hR0_ge1 : 1 ≤ thresholdR0 e := Nat.succ_le_succ (Nat.zero_le _)
    have h1 : Nat.choose (e + 1) e = e + 1 := by
      rw [Nat.choose_symm_add, Nat.choose_one_right]
    have h2 : Nat.choose (e + 1) e ≤ Nat.choose (e + thresholdR0 e) e :=
      Nat.choose_le_choose e (by omega)
    omega
  have hδ0 : 0 < (1 / 2 : ℝ) * deltaConst e := mul_pos (by norm_num) (deltaConst_pos he)
  have hδlt : (1 / 2 : ℝ) * deltaConst e < deltaConst e := by linarith [deltaConst_pos he]
  have hδhalf : (1 / 2 : ℝ) * deltaConst e < 1 / 2 := by linarith [deltaConst_lt_one he]
  obtain ⟨hR_gt_1, hR_gt_δ⟩ := threshold_R_gt he hR_ge_R0 rfl
  have hC1 := threshold_C1 he rfl hR_gt_1
  have hC2 := threshold_C2 he hδ0 hδhalf hR_gt_δ
  have hrat := uniform_ratio_bound he hm_gt_e hδ0 hδlt hC1 hC2 Γ hedim hmult
  have hlt_one := ratio_lt_one_aux he hδ0 hδhalf hR_gt_δ hrat
  have hDpos : (0 : ℝ) < (D e m : ℝ) := by
    have hR := (macaulayBaseRank_spec (by omega) hm_gt_e).1
    have h1 : 0 < Nat.choose (e + macaulayBaseRank e m - 1) (e - 1) := Nat.choose_pos (by omega)
    exact_mod_cast lt_of_lt_of_le h1 (D_ge_choose he hm_gt_e)
  have hlt_real : (Γ.type : ℝ) < (D e m : ℝ) := (div_lt_one hDpos).mp hlt_one
  exact_mod_cast hlt_real

/-- Effective threshold for `T(e, m)`: for all `e ≥ 2` and `m ≥ choose (e + R_0(e)) e`,
`T(e, m) < D(e, m)`. -/
theorem T_lt_D_of_ge_threshold {e m : ℕ} (he : 2 ≤ e)
    (hm : Nat.choose (e + thresholdR0 e) e ≤ m) :
    T e m < D e m := by
  have hm_gt_e : e < m := by
    have hR0_ge1 : 1 ≤ thresholdR0 e := Nat.succ_le_succ (Nat.zero_le _)
    have h1 : Nat.choose (e + 1) e = e + 1 := by
      rw [Nat.choose_symm_add, Nat.choose_one_right]
    have h2 : Nat.choose (e + 1) e ≤ Nat.choose (e + thresholdR0 e) e :=
      Nat.choose_le_choose e (by omega)
    omega
  exact T_lt_of_forall (by omega) hm_gt_e
    (fun Γ hed hmu => type_lt_D_of_ge_threshold he hm Γ hed hmu)

/-- **Main Theorem, Part 1 (Strict Asymptotic Constant-Factor Gap):**
For every fixed `e ≥ 2`, `limsup_{m → ∞} T(e, m) / D(e, m) ≤ θ_e < 1`. -/
theorem limsup_T_div_D_le {e : ℕ} (he : 2 ≤ e) :
    Filter.limsup (fun m : ℕ => (T e m : ℝ) / (D e m : ℝ)) Filter.atTop ≤ thetaConst e := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have hδe_pos : 0 < deltaConst e := deltaConst_pos he
  have hδe_lt1 : deltaConst e < 1 := deltaConst_lt_one he
  -- First, show that for every `δ ∈ (0, δ_e)`, `limsup ≤ (1 - δ)^((e-1)/e) + (1 + δ)^((e-1)/e) - 1`.
  have hlim_for_delta : ∀ δ : ℝ, 0 < δ → δ < deltaConst e →
      Filter.limsup (fun m : ℕ => (T e m : ℝ) / (D e m : ℝ)) Filter.atTop ≤
        (1 - δ) ^ (((e : ℝ) - 1) / (e : ℝ)) + (1 + δ) ^ (((e : ℝ) - 1) / (e : ℝ)) - 1 := by
    intro δ hδ0 hδlt
    have hδ1 : δ < 1 := lt_trans hδlt hδe_lt1
    set A₀ : ℝ := (1 - δ) ^ ((1 : ℝ) / (e : ℝ))
    set B₀ : ℝ := (1 + δ) ^ ((1 : ℝ) / (e : ℝ))
    have hgap1_pos : 0 < 1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ)) := by
      have h1 : δ ^ ((1 : ℝ) / (e : ℝ)) < (deltaConst e) ^ ((1 : ℝ) / (e : ℝ)) :=
        Real.rpow_lt_rpow hδ0.le hδlt (by positivity)
      have h2 : (deltaConst e) ^ ((1 : ℝ) / (e : ℝ)) = 1 - cConst e := by
        unfold deltaConst
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr (cConst_lt_one he).le),
          mul_one_div_cancel he0, Real.rpow_one]
      linarith
    have hgap2_pos : 0 < 1 - A₀ := by
      have : A₀ < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
      linarith
    -- For any `η > 0`, show `T e m / D e m ≤ A₀^(e-1) + B₀^(e-1) - 1 + η` eventually.
    have hle_plus : ∀ η : ℝ, 0 < η →
        Filter.limsup (fun m : ℕ => (T e m : ℝ) / (D e m : ℝ)) Filter.atTop ≤
          A₀ ^ (e - 1) + B₀ ^ (e - 1) - 1 + η := by
      intro η hη
      -- Define continuous function `F(t) = (A₀ + 2*e*t)^(e-1) + (B₀ + (3*e+2)*t)^(e-1) - 1`.
      let F : ℝ → ℝ := fun t =>
        (A₀ + 2 * (e : ℝ) * t) ^ (e - 1) + (B₀ + (3 * (e : ℝ) + 2) * t) ^ (e - 1) - 1
      have hF_cont : ContinuousAt F 0 := by fun_prop
      have hF0 : F 0 = A₀ ^ (e - 1) + B₀ ^ (e - 1) - 1 := by simp [F]
      have hF_lt : ∀ᶠ t in nhds (0 : ℝ), F t < A₀ ^ (e - 1) + B₀ ^ (e - 1) - 1 + η := by
        have hopen : IsOpen {y : ℝ | y < A₀ ^ (e - 1) + B₀ ^ (e - 1) - 1 + η} := isOpen_Iio
        exact hF_cont.preimage_mem_nhds (hopen.mem_nhds (by simp [hF0, hη]))
      rw [Metric.eventually_nhds_iff] at hF_lt
      obtain ⟨ε, hεpos, hε⟩ := hF_lt
      -- Choose `R₁` large enough so `(C1)`, `(C2)`, and `1 / R₁ < ε` all hold.
      let R₁ : ℕ := max (max (Nat.ceil ((3 * (e : ℝ) + 1 + δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ)) /
          (1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ)))))
        (Nat.ceil (((e : ℝ) + 1) / (1 - A₀))))
        (Nat.floor (1 / ε) + 1)
      let M₁ : ℕ := max (e + 1) (Nat.choose (e + R₁) e)
      refine Filter.limsup_le_of_le ?_ ?_
      · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun m => by positivity)
      · rw [Filter.eventually_atTop]
        refine ⟨M₁, fun m hm => ?_⟩
        have hm_gt_e : e < m := lt_of_lt_of_le (Nat.lt_succ_self e) (le_trans (le_max_left _ _) hm)
        have hR_ge : R₁ ≤ macaulayBaseRank e m :=
          macaulayBaseRank_ge_of_choose_le' (by omega) (le_trans (le_max_right _ _) hm)
        set R := macaulayBaseRank e m
        have hR_ge_R₁ : (R₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
        have hC1 : (1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ))) * (R : ℝ) ≥
            3 * (e : ℝ) + 1 + δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ) := by
          have h1 : (3 * (e : ℝ) + 1 + δ ^ ((1 : ℝ) / (e : ℝ)) * (e : ℝ)) /
              (1 - cConst e - δ ^ ((1 : ℝ) / (e : ℝ))) ≤ (R : ℝ) := by
            refine le_trans (Nat.le_ceil _) (le_trans ?_ hR_ge_R₁)
            exact Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _))
          exact (div_le_iff₀ hgap1_pos).mp h1 |>.trans_eq (mul_comm _ _)
        have hC2 : (1 - A₀) * (R : ℝ) ≥ (e : ℝ) + 1 := by
          have h1 : ((e : ℝ) + 1) / (1 - A₀) ≤ (R : ℝ) := by
            refine le_trans (Nat.le_ceil _) (le_trans ?_ hR_ge_R₁)
            exact Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _))
          exact (div_le_iff₀ hgap2_pos).mp h1 |>.trans_eq (mul_comm _ _)
        have hrat := uniform_ratio_bound_T he hm_gt_e hδ0 hδlt hC1 hC2
        have hRpos : (0 : ℝ) < R := by
          have h1 : 1 / ε < (R₁ : ℝ) := by
            calc 1 / ε < (Nat.floor (1 / ε) + 1 : ℕ) := by
                  push_cast; exact Nat.lt_floor_add_one _
              _ ≤ (R₁ : ℝ) := by exact_mod_cast le_max_right _ _
          have : 0 < 1 / ε := by positivity
          linarith
        have hinv_lt : 1 / (R : ℝ) < ε := by
          have h1 : 1 / ε < (R : ℝ) := by
            calc 1 / ε < ((Nat.floor (1 / ε) + 1 : ℕ) : ℝ) := by
                  push_cast; exact Nat.lt_floor_add_one _
              _ ≤ (R₁ : ℝ) := by exact_mod_cast le_max_right _ _
              _ ≤ (R : ℝ) := hR_ge_R₁
          rw [div_lt_iff₀ hRpos]
          have := (div_lt_iff₀ hεpos).mp h1
          linarith
        have hdist : dist (1 / (R : ℝ)) 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
          exact hinv_lt
        have hF_eval : F (1 / (R : ℝ)) =
            (A₀ + 2 * (e : ℝ) / (R : ℝ)) ^ (e - 1) +
            (B₀ + (3 * (e : ℝ) + 2) / (R : ℝ)) ^ (e - 1) - 1 := by
          simp only [F, mul_one_div]
        have hlt := hε hdist
        linarith
    have hA_rpow : A₀ ^ (e - 1) = (1 - δ) ^ (((e : ℝ) - 1) / (e : ℝ)) := by
      simp only [A₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 - δ by linarith)]
      congr 1
      have : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    have hB_rpow : B₀ ^ (e - 1) = (1 + δ) ^ (((e : ℝ) - 1) / (e : ℝ)) := by
      simp only [B₀, ← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 + δ by linarith)]
      congr 1
      have : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    rw [← hA_rpow, ← hB_rpow]
    exact le_of_forall_pos_le_add hle_plus
  -- Let `δ ↑ δ_e` using continuity of `φ(t) = (1 - t)^((e-1)/e) + (1 + t)^((e-1)/e) - 1` at `δ_e`.
  let φ : ℝ → ℝ := fun t =>
    (1 - t) ^ (((e : ℝ) - 1) / (e : ℝ)) + (1 + t) ^ (((e : ℝ) - 1) / (e : ℝ)) - 1
  have hφ_cont : ContinuousAt φ (deltaConst e) := by
    have h1 : 1 - deltaConst e ≠ 0 := by linarith
    have h2 : 1 + deltaConst e ≠ 0 := by linarith
    unfold φ
    exact (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1)).add
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2))).sub continuousAt_const
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  have hopen : IsOpen {y : ℝ | y < thetaConst e + η} := isOpen_Iio
  have hnhds : ∀ᶠ t in nhds (deltaConst e), φ t < thetaConst e + η :=
    hφ_cont.preimage_mem_nhds (hopen.mem_nhds (by change φ (deltaConst e) < thetaConst e + η; unfold φ thetaConst; linarith))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hrpos, hr⟩ := hnhds
  let δ : ℝ := deltaConst e - min (r / 2) (deltaConst e / 2)
  have hδ0 : 0 < δ := by
    have : min (r / 2) (deltaConst e / 2) ≤ deltaConst e / 2 := min_le_right _ _
    linarith
  have hδlt : δ < deltaConst e := by
    have : 0 < min (r / 2) (deltaConst e / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hdist : dist δ (deltaConst e) < r := by
    rw [Real.dist_eq]
    have hsub : δ - deltaConst e = -min (r / 2) (deltaConst e / 2) := by simp [δ]
    rw [hsub, abs_neg, abs_of_pos (lt_min (by linarith) (by linarith))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact le_trans (hlim_for_delta δ hδ0 hδlt) (le_of_lt (hr hdist))

/-- **Unconditional Resolution of Moscariello–Sammartano Problem 6 (`ARXM-30032`) /
Conjecture 5.3 (`BLMS` 2025):**
For each fixed value of `e ≥ 3`, we have `T(e, m) < D(e, m)` for all sufficiently large `m`. -/
theorem moscariello_sammartano_conj_5_3 (e : ℕ) (he : 3 ≤ e) :
    ∃ M : ℕ, ∀ m ≥ M, T e m < D e m :=
  ⟨Nat.choose (e + thresholdR0 e) e, fun _ hm => T_lt_D_of_ge_threshold (by omega) hm⟩

end MoscarielloSammartanoMinimalPresentation
