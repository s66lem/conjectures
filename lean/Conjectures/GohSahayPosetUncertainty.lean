import Mathlib

/-!
# Uncertainty principles for incidence algebras: Goh's Conjecture 4.3 and Sahay's §6 speculation

M. K. Goh, *An uncertainty principle for Möbius inversion on posets*, Contributions to Discrete
Mathematics 21(1) (2026), 142–148 (arXiv:2302.02466). A. Sahay, *A note on the Möbius uncertainty
principle for posets*, arXiv:2603.01018.

Conventions (Goh). For incidence functions `α β : P → P → K` on a locally finite poset with a bottom
element, `transform α g y = ∑_{x ≤ y} α x y * g x`. The poset *adheres to the uncertainty principle
with respect to `(α, β)`* (`AdheresUP`) if `α` and `β` are mutually inverse (`IsInversePair`) and no
pair `f = transform α g`, `g = transform β f` with `f, g` not both zero has both supports finite.
`rowSupport α x = {y | α x y ≠ 0}`.

Main results.

* `goh_conjecture_4_3_false_chain`: on `(ℕ, ≤)` the Toeplitz kernels of `(1 + 2t)/(1 - t)` and
  `(1 - t)/(1 + 2t)` are inverse, all their rows have infinite support, and `g = δ₀ - δ₁` gives
  `f = δ₀ + 2δ₁`. Hence `goh_conjecture_4_3_false : ¬ GohConjecture43`.
* `goh_conjecture_4_3_false_divisibility`: the same on the divisibility lattice of positive
  integers, with `α(x, y) = a(y / x)` for the multiplicative (`pk_mul`) function `a` supported on
  powers of two.
* `chain_up_iff_irrational`: on `(ℕ, ≤)`, the Toeplitz kernel of a power series `a` satisfies the
  uncertainty principle iff `a` is not a quotient of polynomials (any commutative ring).
* `moebius_up_iff_inf_upper_covers`: a locally finite join-semilattice with `⊥` has the Möbius
  uncertainty property M iff every element has infinitely many upper covers.
* `sahay_conjecture_false`: Sahay's closing speculation (reduced property R iff `μ` is not finitely
  supported on types) fails on the blown-up chain `0̂ < A₁ < A₂ < ⋯` with `|Aᵢ| = c ≥ 2`, typed by
  length plus one. `blown_mu` gives `μ` in closed form, `blown_propertyG_not_propertyM` shows the same
  poset has all Möbius rows infinite but fails property M.
-/

open Finset

noncomputable section

namespace GohSahayPosetUncertainty

/-! ## Incidence functions -/

section General

variable {K P : Type*} [CommRing K] [PartialOrder P] [LocallyFiniteOrder P]

/-- Convolution in the incidence algebra: `(α * β)(x, y) = ∑_{x ≤ z ≤ y} α(x, z) β(z, y)`. -/
def conv (α β : P → P → K) (x y : P) : K := ∑ z ∈ Icc x y, α x z * β z y

/-- The identity `δ` of the incidence algebra. -/
def delta [DecidableEq P] (x y : P) : K := if x = y then 1 else 0

/-- `α` vanishes off comparable pairs, i.e. lies in the incidence algebra. -/
def IsIncidence (α : P → P → K) : Prop := ∀ x y, ¬ x ≤ y → α x y = 0

/-- `α * β = δ` and `β * α = δ`. -/
def IsInversePair [DecidableEq P] (α β : P → P → K) : Prop :=
  conv α β = delta ∧ conv β α = delta

/-- The support of the row of `α` at `x`. -/
def rowSupport (α : P → P → K) (x : P) : Set P := {y | α x y ≠ 0}

variable [OrderBot P]

/-- Goh's transform `f(y) = ∑_{x ≤ y} α(x, y) g(x)`. -/
def transform (α : P → P → K) (g : P → K) (y : P) : K := ∑ x ∈ Icc ⊥ y, α x y * g x

/-- Goh's definition: `P` adheres to the uncertainty principle with respect to `(α, β)`. -/
def AdheresUP [DecidableEq P] (α β : P → P → K) : Prop :=
  IsInversePair α β ∧ ∀ f g : P → K, (f ≠ 0 ∨ g ≠ 0) → f = transform α g → g = transform β f →
    ¬ ((Function.support f).Finite ∧ (Function.support g).Finite)

/-- One-kernel form: no nonzero finitely supported `g` has finitely supported `transform α g`. -/
def SatisfiesUP (α : P → P → K) : Prop :=
  ∀ g : P → K, g ≠ 0 → (Function.support g).Finite → ¬ (Function.support (transform α g)).Finite

theorem transform_transform [DecidableEq P] {α β : P → P → K} (h : conv α β = delta)
    (g : P → K) : transform β (transform α g) = g := by
  funext y
  simp only [transform, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Icc ⊥ y) (s' := fun w => Icc w y)]
  · calc ∑ w ∈ Icc ⊥ y, ∑ x ∈ Icc w y, β x y * (α w x * g w)
        = ∑ w ∈ Icc ⊥ y, g w * (delta w y : K) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← congrFun (congrFun h w) y, conv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = g y := by simp [delta]
  · intro x w
    simp only [Finset.mem_Icc, bot_le, true_and]
    constructor
    · rintro ⟨hxy, hwx⟩
      exact ⟨⟨hwx, hxy⟩, hwx.trans hxy⟩
    · rintro ⟨⟨hwx, hxy⟩, _⟩
      exact ⟨hxy, hwx⟩

theorem not_adheresUP_of_finite [DecidableEq P] {α β : P → P → K} (g : P → K) (hg : g ≠ 0)
    (hgfin : (Function.support g).Finite) (hffin : (Function.support (transform α g)).Finite) :
    ¬ AdheresUP α β := by
  rintro ⟨hinv, hup⟩
  exact hup _ g (Or.inr hg) rfl (transform_transform hinv.1 g).symm ⟨hffin, hgfin⟩

/-- For an inverse pair, Goh's two-sided definition is the one-kernel uncertainty principle. -/
theorem adheresUP_iff_satisfiesUP [DecidableEq P] {α β : P → P → K} (h : IsInversePair α β) :
    AdheresUP α β ↔ SatisfiesUP α := by
  refine ⟨fun hA g hg hgf hff => not_adheresUP_of_finite g hg hgf hff hA, fun hS => ⟨h, ?_⟩⟩
  intro f g hfg hf _ hfin
  subst hf
  have hg : g ≠ 0 := by
    rintro rfl
    rcases hfg with h1 | h1
    · exact h1 (funext fun y => by simp [transform])
    · exact h1 rfl
  exact hS g hg hfin.2 hfin.1

end General

/-- Goh, Conjecture 4.3: for a locally finite join-semilattice with bottom element and inverse
incidence functions `α, β`, the uncertainty principle holds iff all rows of `α` and `β` have
infinite support. -/
def GohConjecture43 : Prop :=
  ∀ (P : Type) [SemilatticeSup P] [OrderBot P] [LocallyFiniteOrder P] [DecidableEq P]
    (α β : P → P → ℂ), IsIncidence α → IsIncidence β → IsInversePair α β →
    (AdheresUP α β ↔ ∀ x, (rowSupport α x).Infinite ∧ (rowSupport β x).Infinite)

/-- Sahay's property M (Goh's uncertainty principle for `(μ, ζ)`): no nonzero finitely supported
`f` has finitely supported `g(y) = ∑_{x ≤ y} f(x)`. -/
def PropertyM (K P : Type*) [CommRing K] [PartialOrder P] [LocallyFiniteOrder P] [OrderBot P] :
    Prop :=
  ∀ f : P → K, f ≠ 0 → (Function.support f).Finite →
    ¬ (Function.support fun y => ∑ x ∈ Icc ⊥ y, f x).Finite

/-! ## The chain `(ℕ, ≤)` -/

section Chain

open PowerSeries

variable {K : Type*} [CommRing K]

/-- The shift-invariant (Toeplitz) kernel of a power series: `α(x, y) = [t^{y-x}] a`. -/
def toep (a : PowerSeries K) (x y : ℕ) : K := if x ≤ y then coeff (y - x) a else 0

theorem sum_Icc_eq_antidiagonal (x y : ℕ) (hxy : x ≤ y) (F : ℕ → ℕ → K) :
    ∑ z ∈ Icc x y, F (z - x) (y - z) = ∑ p ∈ antidiagonal (y - x), F p.1 p.2 := by
  refine Finset.sum_nbij' (fun z => (z - x, y - z)) (fun p => x + p.1) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_Icc] at hz
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 (show z - x + (y - z) = y - x by omega)
  · intro p hp
    have hp : p.1 + p.2 = y - x := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [Finset.mem_Icc]
    omega
  · intro z hz
    simp only [Finset.mem_Icc] at hz
    show x + (z - x) = z
    omega
  · rintro ⟨p1, p2⟩ hp
    have hp : p1 + p2 = y - x := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [Prod.mk.injEq]
    constructor <;> omega
  · intro z _
    rfl

theorem conv_toep (a b : PowerSeries K) : conv (toep a) (toep b) = toep (a * b) := by
  funext x y
  by_cases hxy : x ≤ y
  · have h := sum_Icc_eq_antidiagonal x y hxy (fun i j => coeff i a * coeff j b)
    rw [conv, toep, if_pos hxy, coeff_mul, ← h]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_Icc] at hz
    rw [toep, toep, if_pos hz.1, if_pos hz.2]
  · rw [conv, Finset.Icc_eq_empty hxy, Finset.sum_empty, toep, if_neg hxy]

theorem toep_one : toep (1 : PowerSeries K) = delta := by
  funext x y
  simp only [toep, delta, coeff_one]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem isInversePair_toep {a b : PowerSeries K} (h : a * b = 1) :
    IsInversePair (toep a) (toep b) :=
  ⟨by rw [conv_toep, h, toep_one], by rw [conv_toep, mul_comm, h, toep_one]⟩

theorem isIncidence_toep (a : PowerSeries K) : IsIncidence (toep a) := fun x y h => by
  rw [toep, if_neg h]

theorem transform_toep (a : PowerSeries K) (g : ℕ → K) (y : ℕ) :
    transform (toep a) g y = coeff y (PowerSeries.mk g * a) := by
  have h := sum_Icc_eq_antidiagonal 0 y (Nat.zero_le y) (fun i j => g i * coeff j a)
  simp only [Nat.sub_zero] at h
  rw [coeff_mul, transform, show (⊥ : ℕ) = 0 from rfl]
  simp only [coeff_mk]
  rw [← h]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_Icc] at hx
  rw [toep, if_pos hx.2, mul_comm]

theorem rowSupport_toep_infinite {a : PowerSeries K} (h : ∀ n, coeff n a ≠ 0) (x : ℕ) :
    (rowSupport (toep a) x).Infinite :=
  (Set.Ici_infinite x).mono fun y hy => by
    show toep a x y ≠ 0
    simp only [toep, if_pos (Set.mem_Ici.1 hy)]
    exact h _

/-- `a` is a quotient of polynomials: `q * a = p` with `q ≠ 0`. -/
def IsRationalSeries (a : PowerSeries K) : Prop :=
  ∃ p q : Polynomial K, q ≠ 0 ∧ (q : PowerSeries K) * a = p

/-- The polynomial with coefficient function `g`. -/
def polyOf (g : ℕ → K) (hg : (Function.support g).Finite) : Polynomial K :=
  ∑ n ∈ hg.toFinset, Polynomial.monomial n (g n)

theorem coeff_polyOf (g : ℕ → K) (hg : (Function.support g).Finite) (m : ℕ) :
    (polyOf g hg).coeff m = g m := by
  rw [polyOf, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : g m = 0
  · rw [h]
    split_ifs <;> rfl
  · rw [if_pos ((Set.Finite.mem_toFinset hg).2 h)]

theorem coe_polyOf (g : ℕ → K) (hg : (Function.support g).Finite) :
    (polyOf g hg : PowerSeries K) = PowerSeries.mk g := by
  ext n
  rw [Polynomial.coeff_coe, coeff_polyOf, coeff_mk]

theorem polyOf_ne_zero {g : ℕ → K} (hg : (Function.support g).Finite) (hg0 : g ≠ 0) :
    polyOf g hg ≠ 0 := fun h0 => hg0 (funext fun n => by
  rw [← coeff_polyOf g hg n, h0, Polynomial.coeff_zero]
  rfl)

theorem mk_polynomial_coeff (q : Polynomial K) : PowerSeries.mk (fun n => q.coeff n) = (q : PowerSeries K) := by
  ext n
  rw [coeff_mk, Polynomial.coeff_coe]

/-- On `(ℕ, ≤)`, a shift-invariant kernel satisfies the uncertainty principle iff its generating
series is not rational. -/
theorem chain_up_iff_irrational (a : PowerSeries K) :
    SatisfiesUP (toep a) ↔ ¬ IsRationalSeries a := by
  constructor
  · rintro hUP ⟨p, q, hq, hqa⟩
    have hsupp : (Function.support fun n => q.coeff n).Finite :=
      q.support.finite_toSet.subset fun n hn => Polynomial.mem_support_iff.2 hn
    refine hUP (fun n => q.coeff n) (fun h0 => hq ?_) hsupp ?_
    · ext n
      rw [Polynomial.coeff_zero]
      exact congrFun h0 n
    · have h : transform (toep a) (fun n => q.coeff n) = fun n => p.coeff n := by
        funext y
        rw [transform_toep, mk_polynomial_coeff, hqa, Polynomial.coeff_coe]
      rw [h]
      exact p.support.finite_toSet.subset fun n hn => Polynomial.mem_support_iff.2 hn
  · intro hirr g hg0 hgfin hffin
    apply hirr
    refine ⟨polyOf _ hffin, polyOf g hgfin, polyOf_ne_zero hgfin hg0, ?_⟩
    rw [coe_polyOf, coe_polyOf]
    ext n
    rw [coeff_mk, transform_toep]

/-- `(1 + 2t)/(1 - t)`. -/
def aChain : PowerSeries ℂ := (1 + (2 : ℂ) • X) * PowerSeries.mk 1

/-- `(1 - t)/(1 + 2t)`. -/
def bChain : PowerSeries ℂ := (1 - X) * PowerSeries.mk fun n => (-2 : ℂ) ^ n

theorem one_add_two_X_mul_geom : (1 + (2 : ℂ) • X) * PowerSeries.mk (fun n => (-2 : ℂ) ^ n) = 1 := by
  ext n
  rw [add_mul, one_mul, smul_mul_assoc, map_add, coeff_smul, coeff_mk, coeff_one]
  rcases n with _ | n
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_mk]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, smul_eq_mul]
    ring

theorem aChain_mul_bChain : aChain * bChain = 1 := by
  rw [aChain, bChain, show ∀ u v w z : PowerSeries ℂ, (u * v) * (w * z) = (v * w) * (u * z) from
    fun _ _ _ _ => by ring, mk_one_mul_one_sub_eq_one, one_add_two_X_mul_geom, one_mul]

theorem coeff_aChain (n : ℕ) : coeff n aChain = if n = 0 then 1 else 3 := by
  rw [aChain, add_mul, one_mul, smul_mul_assoc, map_add, coeff_smul, coeff_mk]
  rcases n with _ | n
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_mk]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, smul_eq_mul, Pi.one_apply]
    norm_num

theorem coeff_bChain (n : ℕ) : coeff n bChain = if n = 0 then 1 else -3 * (-2) ^ (n - 1) := by
  rw [bChain, sub_mul, one_mul, map_sub, coeff_mk]
  rcases n with _ | n
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_mk]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

theorem coeff_aChain_ne_zero (n : ℕ) : coeff n aChain ≠ 0 := by
  rw [coeff_aChain]
  split_ifs <;> norm_num

theorem coeff_bChain_ne_zero (n : ℕ) : coeff n bChain ≠ 0 := by
  rw [coeff_bChain]
  split_ifs
  · exact one_ne_zero
  · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

/-- `g = δ₀ - δ₁`. -/
def gChain : ℕ → ℂ := fun n => if n = 0 then 1 else if n = 1 then -1 else 0

/-- `f = δ₀ + 2δ₁`. -/
def fChain : ℕ → ℂ := fun n => if n = 0 then 1 else if n = 1 then 2 else 0

theorem mk_gChain : PowerSeries.mk gChain = 1 - X := by
  ext n
  rw [coeff_mk, map_sub, coeff_one, coeff_X, gChain]
  rcases n with _ | _ | n <;> simp

theorem transform_chain : transform (toep aChain) gChain = fChain := by
  funext y
  rw [transform_toep, mk_gChain, aChain,
    show ∀ u : PowerSeries ℂ, (1 - X) * (u * PowerSeries.mk 1) = u * (PowerSeries.mk 1 * (1 - X)) from fun _ => by ring,
    mk_one_mul_one_sub_eq_one, mul_one, map_add, coeff_one, coeff_smul, coeff_X, fChain]
  rcases y with _ | _ | y <;> simp

theorem support_finite_of_le_one {f : ℕ → ℂ} (h : ∀ n, 1 < n → f n = 0) :
    (Function.support f).Finite :=
  (Set.finite_Iic 1).subset fun n hn => by
    rw [Set.mem_Iic]
    by_contra h'
    exact hn (h n (by omega))

/-- Goh's Conjecture 4.3 fails on the chain `(ℕ, ≤)`. -/
theorem goh_conjecture_4_3_false_chain :
    IsIncidence (toep aChain) ∧ IsIncidence (toep bChain) ∧
    IsInversePair (toep aChain) (toep bChain) ∧
    (∀ x, (rowSupport (toep aChain) x).Infinite ∧ (rowSupport (toep bChain) x).Infinite) ∧
    transform (toep aChain) gChain = fChain ∧ transform (toep bChain) fChain = gChain ∧
    gChain ≠ 0 ∧ (Function.support fChain).Finite ∧ (Function.support gChain).Finite ∧
    ¬ AdheresUP (toep aChain) (toep bChain) := by
  have hinv := isInversePair_toep aChain_mul_bChain
  have hg0 : gChain ≠ 0 := fun h => by
    have := congrFun h 0
    simp [gChain] at this
  have hffin : (Function.support fChain).Finite :=
    support_finite_of_le_one fun n hn => by
      rw [fChain, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
  have hgfin : (Function.support gChain).Finite :=
    support_finite_of_le_one fun n hn => by
      rw [gChain, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
  refine ⟨isIncidence_toep _, isIncidence_toep _, hinv,
    fun x => ⟨rowSupport_toep_infinite coeff_aChain_ne_zero x,
      rowSupport_toep_infinite coeff_bChain_ne_zero x⟩, transform_chain, ?_, hg0, hffin, hgfin,
    not_adheresUP_of_finite gChain hg0 hgfin (transform_chain ▸ hffin)⟩
  rw [← transform_chain]
  exact transform_transform hinv.1 gChain

theorem goh_conjecture_4_3_false : ¬ GohConjecture43 := by
  intro h
  obtain ⟨hα, hβ, hinv, hrows, -, -, -, -, -, hnot⟩ := goh_conjecture_4_3_false_chain
  exact hnot ((h ℕ (toep aChain) (toep bChain) hα hβ hinv).2 hrows)

end Chain

/-! ## The divisibility lattice -/

section Divisibility

open PowerSeries

/-- The positive integers ordered by divisibility. -/
@[ext] structure DivPNat where
  val : ℕ
  pos : 0 < val
deriving DecidableEq

namespace DivPNat

instance : SemilatticeSup DivPNat where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := Nat.dvd_trans
  le_antisymm _ _ h1 h2 := DivPNat.ext (Nat.dvd_antisymm h1 h2)
  sup a b := ⟨Nat.lcm a.val b.val, Nat.lcm_pos a.pos b.pos⟩
  le_sup_left a b := Nat.dvd_lcm_left a.val b.val
  le_sup_right a b := Nat.dvd_lcm_right a.val b.val
  sup_le _ _ _ := Nat.lcm_dvd

theorem le_iff {a b : DivPNat} : a ≤ b ↔ a.val ∣ b.val := Iff.rfl

instance : OrderBot DivPNat where
  bot := ⟨1, Nat.one_pos⟩
  bot_le a := one_dvd a.val

theorem bot_val : (⊥ : DivPNat).val = 1 := rfl

instance : DecidableLE DivPNat := fun a b => inferInstanceAs (Decidable (a.val ∣ b.val))

/-- `[a, b]` as a finset. -/
def finsetIcc (a b : DivPNat) : Finset DivPNat :=
  ((Nat.divisors b.val).attach.image
    fun d => (⟨d.1, Nat.pos_of_mem_divisors d.2⟩ : DivPNat)).filter (a ≤ ·)

theorem mem_finsetIcc (a b x : DivPNat) : x ∈ finsetIcc a b ↔ a ≤ x ∧ x ≤ b := by
  rw [finsetIcc, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨d, -, rfl⟩, hax⟩
    exact ⟨hax, (Nat.mem_divisors.1 d.2).1⟩
  · rintro ⟨hax, hxb⟩
    exact ⟨⟨⟨x.val, Nat.mem_divisors.2 ⟨hxb, b.pos.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩, hax⟩

instance : LocallyFiniteOrder DivPNat :=
  LocallyFiniteOrder.ofIcc DivPNat finsetIcc mem_finsetIcc

end DivPNat

open DivPNat

/-- The arithmetic function `a(2^m) = A m`, `a(n) = 0` if `n` is not a power of two. -/
def pk (A : ℕ → ℂ) (n : ℕ) : ℂ := if n = 2 ^ Nat.log 2 n then A (Nat.log 2 n) else 0

theorem pk_pow (A : ℕ → ℂ) (m : ℕ) : pk A (2 ^ m) = A m := by
  rw [pk, Nat.log_pow (by norm_num), if_pos rfl]

theorem pk_of_not (A : ℕ → ℂ) {n : ℕ} (h : ∀ m, n ≠ 2 ^ m) : pk A n = 0 := by
  rw [pk, if_neg (h _)]

/-- `pk A` is multiplicative when `A 0 = 1`. -/
theorem pk_mul {A : ℕ → ℂ} (h0 : A 0 = 1) {m n : ℕ} (hmn : Nat.Coprime m n) :
    pk A (m * n) = pk A m * pk A n := by
  by_cases h : ∃ k, m * n = 2 ^ k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro n hk)
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left (2 ^ i) hk)
    rw [← pow_add, pk_pow, pk_pow, pk_pow]
    rcases i with _ | i
    · rw [h0, one_mul, zero_add]
    · rcases j with _ | j
      · rw [h0, mul_one, add_zero]
      · exfalso
        have h2 : 2 ∣ Nat.gcd (2 ^ (i + 1)) (2 ^ (j + 1)) :=
          Nat.dvd_gcd (dvd_pow_self 2 (Nat.succ_ne_zero i)) (dvd_pow_self 2 (Nat.succ_ne_zero j))
        rw [Nat.Coprime.gcd_eq_one hmn] at h2
        have := Nat.le_of_dvd Nat.one_pos h2
        omega
  · simp only [not_exists] at h
    rw [pk_of_not _ h]
    by_cases hm : ∃ i, m = 2 ^ i
    · by_cases hn : ∃ j, n = 2 ^ j
      · obtain ⟨i, rfl⟩ := hm
        obtain ⟨j, rfl⟩ := hn
        exact absurd (pow_add 2 i j).symm (h _)
      · simp only [not_exists] at hn
        rw [pk_of_not _ hn, mul_zero]
    · simp only [not_exists] at hm
      rw [pk_of_not _ hm, zero_mul]

/-- The multiplicative kernel `α(x, y) = a(y / x)` with `a = pk A`. -/
def divKernel (A : ℕ → ℂ) (x y : DivPNat) : ℂ := if x ≤ y then pk A (y.val / x.val) else 0

theorem sum_divisors_pk (A B : ℕ → ℂ) (n : ℕ) :
    ∑ d ∈ Nat.divisors n, pk A d * pk B (n / d) =
      pk (fun m => ∑ i ∈ range (m + 1), A i * B (m - i)) n := by
  by_cases hn : ∃ m, n = 2 ^ m
  · obtain ⟨m, rfl⟩ := hn
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map, pk_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    simp only [Function.Embedding.coeFn_mk]
    rw [Nat.pow_div hi' (by norm_num), pk_pow, pk_pow]
  · simp only [not_exists] at hn
    rw [pk_of_not _ hn]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    by_cases h1 : ∃ i, d = 2 ^ i
    · by_cases h2 : ∃ j, n / d = 2 ^ j
      · obtain ⟨i, hi⟩ := h1
        obtain ⟨j, hj⟩ := h2
        exact absurd (by rw [← Nat.mul_div_cancel' hdn, hj, hi, ← pow_add] : n = 2 ^ (i + j))
          (hn _)
      · simp only [not_exists] at h2
        rw [pk_of_not _ h2, mul_zero]
    · simp only [not_exists] at h1
      rw [pk_of_not _ h1, zero_mul]

theorem conv_divKernel (A B : ℕ → ℂ) :
    conv (divKernel A) (divKernel B) =
      divKernel (fun m => ∑ i ∈ range (m + 1), A i * B (m - i)) := by
  funext x y
  by_cases hxy : x ≤ y
  · rw [conv, divKernel, if_pos hxy, ← sum_divisors_pk]
    obtain ⟨n, hn⟩ := le_iff.1 hxy
    have hq : y.val / x.val = n := by rw [hn, Nat.mul_div_cancel_left n x.pos]
    rw [hq]
    refine Finset.sum_nbij' (fun z => z.val / x.val)
      (fun d => ⟨x.val * max d 1, Nat.mul_pos x.pos (Nat.lt_of_lt_of_le Nat.one_pos
        (le_max_right d 1))⟩) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_Icc] at hz
      obtain ⟨e, he⟩ := le_iff.1 hz.1
      obtain ⟨f, hf⟩ := le_iff.1 hz.2
      rw [Nat.mem_divisors, he, Nat.mul_div_cancel_left e x.pos]
      refine ⟨⟨f, ?_⟩, ?_⟩
      · apply Nat.eq_of_mul_eq_mul_left x.pos
        rw [← hn, hf, he, mul_assoc]
      · rintro rfl
        rw [mul_zero] at hn
        exact y.pos.ne' hn
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hd0 : max d 1 = d := max_eq_left (Nat.pos_of_ne_zero (by
        rintro rfl
        exact hd.2 (Nat.eq_zero_of_zero_dvd hd.1)))
      obtain ⟨f, hf⟩ := hd.1
      rw [Finset.mem_Icc]
      refine ⟨le_iff.2 (dvd_mul_right _ _), le_iff.2 (Dvd.intro f ?_)⟩
      show x.val * max d 1 * f = y.val
      rw [hd0, hn, hf, mul_assoc]
    · intro z hz
      rw [Finset.mem_Icc] at hz
      obtain ⟨e, he⟩ := le_iff.1 hz.1
      have he0 : 0 < e := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [mul_zero] at he
        exact z.pos.ne' he)
      apply DivPNat.ext
      show x.val * max (z.val / x.val) 1 = z.val
      rw [he, Nat.mul_div_cancel_left e x.pos, max_eq_left (by omega)]
    · intro d hd
      rw [Nat.mem_divisors] at hd
      show x.val * max d 1 / x.val = d
      rw [Nat.mul_div_cancel_left _ x.pos, max_eq_left]
      exact Nat.pos_of_ne_zero (by
        rintro rfl
        exact hd.2 (Nat.eq_zero_of_zero_dvd hd.1))
    · intro z hz
      rw [Finset.mem_Icc] at hz
      obtain ⟨e, he⟩ := le_iff.1 hz.1
      obtain ⟨f, hf⟩ := le_iff.1 hz.2
      have hze : z.val / x.val = e := by rw [he, Nat.mul_div_cancel_left e x.pos]
      have hne : n = e * f := Nat.eq_of_mul_eq_mul_left x.pos (by rw [← hn, hf, he, mul_assoc])
      have he0 : 0 < e := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [mul_zero] at he
        exact z.pos.ne' he)
      rw [divKernel, divKernel, if_pos hz.1, if_pos hz.2, hze, hne,
        Nat.mul_div_cancel_left f he0, hf, Nat.mul_div_cancel_left f z.pos]
  · rw [conv, Finset.Icc_eq_empty hxy, Finset.sum_empty, divKernel, if_neg hxy]

theorem divKernel_eq_delta {C : ℕ → ℂ} (hC : ∀ m, C m = if m = 0 then 1 else 0) :
    divKernel C = delta := by
  funext x y
  rw [divKernel, delta]
  by_cases hxy : x ≤ y
  · rw [if_pos hxy]
    obtain ⟨n, hn⟩ := le_iff.1 hxy
    have hq : y.val / x.val = n := by rw [hn, Nat.mul_div_cancel_left n x.pos]
    rw [hq]
    by_cases hn2 : ∃ m, n = 2 ^ m
    · obtain ⟨m, rfl⟩ := hn2
      rw [pk_pow, hC]
      by_cases hm : m = 0
      · subst hm
        have hxy' : x = y := DivPNat.ext (by rw [hn, pow_zero, mul_one])
        rw [if_pos rfl, if_pos hxy']
      · rw [if_neg hm, if_neg]
        rintro rfl
        have h1 : x.val * 2 ^ m = x.val * 2 ^ 0 := by rw [pow_zero, mul_one]; exact hn.symm
        exact hm (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left x.pos h1))
    · simp only [not_exists] at hn2
      rw [pk_of_not _ hn2, if_neg]
      rintro rfl
      apply hn2 0
      rw [pow_zero]
      exact Nat.eq_of_mul_eq_mul_left x.pos (show x.val * n = x.val * 1 by
        rw [mul_one]
        exact hn.symm)
  · rw [if_neg hxy, if_neg]
    rintro rfl
    exact hxy le_rfl

theorem sum_range_coeff (a b : PowerSeries ℂ) (m : ℕ) :
    ∑ i ∈ range (m + 1), coeff i a * coeff (m - i) b = coeff m (a * b) := by
  rw [coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b) m).symm

theorem isInversePair_divKernel {a b : PowerSeries ℂ} (h : a * b = 1) :
    IsInversePair (divKernel fun m => coeff m a) (divKernel fun m => coeff m b) := by
  constructor
  · rw [conv_divKernel]
    exact divKernel_eq_delta fun m => by
      rw [sum_range_coeff, h, coeff_one]
  · rw [conv_divKernel]
    exact divKernel_eq_delta fun m => by
      rw [sum_range_coeff, mul_comm, h, coeff_one]

theorem isIncidence_divKernel (A : ℕ → ℂ) : IsIncidence (divKernel A) := fun x y h => by
  rw [divKernel, if_neg h]

theorem rowSupport_divKernel_infinite {A : ℕ → ℂ} (h : ∀ m, A m ≠ 0) (x : DivPNat) :
    (rowSupport (divKernel A) x).Infinite := by
  let e : ℕ → DivPNat := fun m => ⟨x.val * 2 ^ m, Nat.mul_pos x.pos (pow_pos two_pos m)⟩
  have he : Function.Injective e := fun m k hmk => by
    have h1 : x.val * 2 ^ m = x.val * 2 ^ k := congrArg DivPNat.val hmk
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left x.pos h1)
  refine (Set.infinite_range_of_injective he).mono ?_
  rintro _ ⟨m, rfl⟩
  show divKernel A x (e m) ≠ 0
  rw [divKernel, if_pos (le_iff.2 (dvd_mul_right _ _))]
  show pk A (x.val * 2 ^ m / x.val) ≠ 0
  rw [Nat.mul_div_cancel_left _ x.pos, pk_pow]
  exact h m

/-- The coefficients `1, 3, 3, …` of `(1 + 2t)/(1 - t)`. -/
def Achain (m : ℕ) : ℂ := coeff m aChain

/-- `α(x, y) = a(y / x)` with `a(2^k) = 3` for `k ≥ 1`, `a(1) = 1`, `a = 0` elsewhere. -/
def aDiv : DivPNat → DivPNat → ℂ := divKernel Achain

/-- The inverse kernel, `β(x, x·2^k) = -3(-2)^{k-1}` for `k ≥ 1`. -/
def bDiv : DivPNat → DivPNat → ℂ := divKernel fun m => coeff m bChain

/-- The element `2`. -/
def twoD : DivPNat := ⟨2, two_pos⟩

/-- `g = δ₁ - δ₂`. -/
def gDiv (x : DivPNat) : ℂ := (if x = ⊥ then 1 else 0) - (if x = twoD then 1 else 0)

/-- `f = δ₁ + 2δ₂`. -/
def fDiv (y : DivPNat) : ℂ := if y.val = 1 then 1 else if y.val = 2 then 2 else 0

theorem achain_mul : ∀ {m n : ℕ}, Nat.Coprime m n → pk Achain (m * n) = pk Achain m * pk Achain n :=
  fun hmn => pk_mul (by rw [Achain, coeff_aChain, if_pos rfl]) hmn

theorem transform_div : transform aDiv gDiv = fDiv := by
  funext y
  have hA : ∀ m, Achain m = if m = 0 then 1 else 3 := coeff_aChain
  have hbot : aDiv ⊥ y = pk Achain y.val := by
    rw [aDiv, divKernel, if_pos bot_le, bot_val, Nat.div_one]
  have htwo : aDiv twoD y = if 2 ∣ y.val then pk Achain (y.val / 2) else 0 := by
    rw [aDiv, divKernel]
    rfl
  have ht : transform aDiv gDiv y =
      (if (⊥ : DivPNat) ≤ y then aDiv ⊥ y else 0) - (if twoD ≤ y then aDiv twoD y else 0) := by
    simp only [transform, gDiv, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_Icc, bot_le, true_and, le_refl]
  rw [ht, if_pos bot_le, hbot, htwo, fDiv]
  by_cases h2 : 2 ∣ y.val
  · rw [if_pos (le_iff.2 h2), if_pos h2]
    obtain ⟨w, hw⟩ := h2
    rw [hw, Nat.mul_div_cancel_left w two_pos]
    by_cases hp : ∃ k, w = 2 ^ k
    · obtain ⟨k, rfl⟩ := hp
      rw [← pow_succ', pk_pow, pk_pow, hA, hA]
      rcases k with _ | k
      · norm_num
      · have h4 : 4 ≤ 2 ^ (k + 1 + 1) := by
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ k + 1 + 1 by omega)
          simpa using this
        rw [if_neg (show k + 1 + 1 ≠ 0 by omega), if_neg (show k + 1 ≠ 0 by omega),
          if_neg (show 2 ^ (k + 1 + 1) ≠ 1 by omega), if_neg (show 2 ^ (k + 1 + 1) ≠ 2 by omega)]
        norm_num
    · simp only [not_exists] at hp
      have hp2 : ∀ j, 2 * w ≠ 2 ^ j := by
        intro j hj
        rcases j with _ | j
        · rw [pow_zero] at hj
          omega
        · rw [pow_succ'] at hj
          exact hp j (by omega)
      rw [pk_of_not _ hp2, pk_of_not _ hp, sub_zero, if_neg (show 2 * w ≠ 1 by omega),
        if_neg (show 2 * w ≠ 2 from fun h => hp 0 (by rw [pow_zero]; omega))]
  · rw [if_neg (fun h : twoD ≤ y => h2 (le_iff.1 h)), sub_zero]
    by_cases hp : ∃ m, y.val = 2 ^ m
    · obtain ⟨m, hm⟩ := hp
      rcases m with _ | m
      · rw [hm, pk_pow, hA, if_pos rfl, pow_zero, if_pos rfl]
      · exact (h2 (Dvd.intro (2 ^ m) (by rw [hm, pow_succ']))).elim
    · simp only [not_exists] at hp
      rw [pk_of_not _ hp, if_neg (show y.val ≠ 1 from fun h => hp 0 (by rw [h, pow_zero])),
        if_neg (show y.val ≠ 2 from fun h => h2 ⟨1, by rw [h]⟩)]

theorem support_subset_bot_two {f : DivPNat → ℂ} (h : ∀ y, y ≠ ⊥ → y ≠ twoD → f y = 0) :
    (Function.support f).Finite :=
  (({⊥, twoD} : Finset DivPNat).finite_toSet).subset fun y hy => by
    by_contra hni
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hni
    exact hy (h y hni.1 hni.2)

/-- Goh's Conjecture 4.3 fails on the divisibility lattice with multiplicative kernels. -/
theorem goh_conjecture_4_3_false_divisibility :
    IsIncidence aDiv ∧ IsIncidence bDiv ∧ IsInversePair aDiv bDiv ∧
    (∀ x, (rowSupport aDiv x).Infinite ∧ (rowSupport bDiv x).Infinite) ∧
    transform aDiv gDiv = fDiv ∧ transform bDiv fDiv = gDiv ∧ gDiv ≠ 0 ∧
    (Function.support fDiv).Finite ∧ (Function.support gDiv).Finite ∧
    ¬ AdheresUP aDiv bDiv := by
  have hinv : IsInversePair aDiv bDiv := isInversePair_divKernel aChain_mul_bChain
  have hbt : (⊥ : DivPNat) ≠ twoD := fun h => by
    have := congrArg DivPNat.val h
    simp [bot_val, twoD] at this
  have hg0 : gDiv ≠ 0 := fun h => by
    have := congrFun h ⊥
    simp [gDiv, hbt] at this
  have hffin : (Function.support fDiv).Finite := support_subset_bot_two fun y h1 h2 => by
    rw [fDiv, if_neg (fun h : y.val = 1 => h1 (DivPNat.ext (by rw [h, bot_val]))),
      if_neg (fun h : y.val = 2 => h2 (DivPNat.ext (by rw [h]; rfl)))]
  have hgfin : (Function.support gDiv).Finite := support_subset_bot_two fun y h1 h2 => by
    rw [gDiv, if_neg h1, if_neg h2, sub_zero]
  refine ⟨isIncidence_divKernel _, isIncidence_divKernel _, hinv,
    fun x => ⟨rowSupport_divKernel_infinite coeff_aChain_ne_zero x,
      rowSupport_divKernel_infinite coeff_bChain_ne_zero x⟩, transform_div, ?_, hg0, hffin,
    hgfin, not_adheresUP_of_finite gDiv hg0 hgfin (transform_div ▸ hffin)⟩
  rw [← transform_div]
  exact transform_transform hinv.1 gDiv

end Divisibility

/-! ## Möbius uncertainty on join-semilattices -/

theorem sum_powerset_neg_one {K α : Type*} [CommRing K] [DecidableEq α] (s : Finset α) :
    ∑ I ∈ s.powerset, (-1 : K) ^ I.card = if s = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → K) (Finset.sum_powerset_neg_one_pow_card (x := s))
  rw [Int.cast_sum] at h
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [h]
  split_ifs <;> simp

section Covers

variable {K P : Type*} [CommRing K] [SemilatticeSup P] [OrderBot P] [LocallyFiniteOrder P]
  [DecidableEq P]

/-- Inclusion–exclusion over a finite set `C` of upper covers of `x`. -/
def incExc (x : P) (C : Finset P) (y : P) : K :=
  ∑ I ∈ C.powerset, if x ⊔ I.sup id = y then (-1 : K) ^ I.card else 0

/-- A locally finite join-semilattice with `⊥` has property M iff every element has infinitely
many upper covers. -/
theorem moebius_up_iff_inf_upper_covers [Nontrivial K] :
    PropertyM K P ↔ ∀ x : P, {z | x ⋖ z}.Infinite := by
  classical
  constructor
  · intro hM x
    by_contra hinf
    have hfin : {z | x ⋖ z}.Finite := Set.not_infinite.1 hinf
    set C := hfin.toFinset with hC
    have hmemC : ∀ c, c ∈ C ↔ x ⋖ c := fun c => by
      rw [hC, Set.Finite.mem_toFinset]
      rfl
    have hg : ∀ y, ∑ w ∈ Icc ⊥ y, (incExc x C w : K) = if y = x then 1 else 0 := by
      intro y
      simp only [incExc]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_Icc, bot_le, true_and]
      by_cases hxy : x ≤ y
      · have key : ∀ I ∈ C.powerset, (x ⊔ I.sup id ≤ y ↔ I ∈ (C.filter (· ≤ y)).powerset) := by
          intro I hI
          rw [Finset.mem_powerset] at hI
          rw [sup_le_iff, Finset.sup_le_iff, Finset.mem_powerset]
          constructor
          · rintro ⟨-, h⟩ c hc
            exact Finset.mem_filter.2 ⟨hI hc, h c hc⟩
          · intro h
            exact ⟨hxy, fun c hc => (Finset.mem_filter.1 (h hc)).2⟩
        rw [Finset.sum_congr rfl (fun I hI => if_congr (key I hI) rfl rfl), Finset.sum_ite_mem,
          Finset.inter_eq_right.2 (Finset.powerset_mono.2 (Finset.filter_subset _ _)),
          sum_powerset_neg_one]
        by_cases hyx : y = x
        · rw [hyx, if_pos rfl, if_pos (Finset.filter_eq_empty_iff.2 fun c hc hcx =>
            absurd (lt_of_lt_of_le ((hmemC c).1 hc).lt hcx) (lt_irrefl x))]
        · obtain ⟨c, hc, hcy⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne hxy (Ne.symm hyx))
          rw [if_neg hyx, if_neg (Finset.nonempty_iff_ne_empty.1
            ⟨c, Finset.mem_filter.2 ⟨(hmemC c).2 hc, hcy⟩⟩)]
      · rw [if_neg (fun h : y = x => hxy (h ▸ le_refl x)), Finset.sum_eq_zero]
        intro I _
        rw [if_neg (fun h : x ⊔ I.sup id ≤ y => hxy (le_sup_left.trans h))]
    have hfsupp : (Function.support (incExc x C : P → K)).Finite := by
      refine ((C.powerset.image fun I => x ⊔ I.sup id).finite_toSet).subset fun y hy => ?_
      by_contra hni
      apply hy
      refine Finset.sum_eq_zero fun I hI => if_neg fun h => hni ?_
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨I, hI, h⟩)
    have hf0 : (incExc x C : P → K) ≠ 0 := by
      intro h
      have hgx := hg x
      rw [if_pos rfl, h] at hgx
      simp at hgx
    refine hM _ hf0 hfsupp ((Set.finite_singleton x).subset fun y hy => ?_)
    simp only [Function.mem_support, ne_eq] at hy
    rw [hg] at hy
    by_contra hyx
    exact hy (if_neg hyx)
  · intro hcov f hf0 hfin hgfin
    obtain ⟨u, hu⟩ := hfin.exists_minimal (Function.support_nonempty_iff.2 hf0)
    set S := hfin.toFinset with hS
    have hgS : ∀ y, ∑ w ∈ Icc ⊥ y, f w = ∑ w ∈ S.filter (· ≤ y), f w := by
      intro y
      symm
      refine Finset.sum_subset (fun w hw => ?_) (fun w hw hw' => ?_)
      · rw [Finset.mem_filter] at hw
        exact Finset.mem_Icc.2 ⟨bot_le, hw.2⟩
      · by_contra hfw
        apply hw'
        rw [Finset.mem_filter, hS, Set.Finite.mem_toFinset]
        exact ⟨hfw, (Finset.mem_Icc.1 hw).2⟩
    have hgu : ∑ w ∈ Icc ⊥ u, f w = f u := by
      rw [hgS]
      have h1 : S.filter (· ≤ u) = {u} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton, hS, Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨hw, hwu⟩
          exact le_antisymm hwu (hu.2 hw hwu)
        · rintro rfl
          exact ⟨hu.1, le_rfl⟩
      rw [h1, Finset.sum_singleton]
    have hfu : f u ≠ 0 := hu.1
    set m := u ⊔ S.sup id with hm
    have hD : ({z | u ⋖ z} \ (↑(Icc ⊥ m) : Set P)).Infinite :=
      (hcov u).sdiff (Finset.finite_toSet _)
    refine hD.mono (fun z hz => ?_) hgfin
    obtain ⟨hz, hzm⟩ := hz
    have hz : u ⋖ z := hz
    have hzm' : ¬ z ≤ m := fun h => hzm (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨bot_le, h⟩))
    have hfilt : S.filter (· ≤ z) = S.filter (· ≤ u) := by
      ext w
      simp only [Finset.mem_filter]
      refine and_congr_right fun hw => ⟨fun hwz => ?_, fun hwu => hwu.trans hz.le⟩
      by_contra hwu
      have h1 : u < w ⊔ u := lt_of_le_of_ne le_sup_right (fun h => hwu (by
        rw [h]
        exact le_sup_left))
      have h2 : w ⊔ u ≤ z := sup_le hwz hz.le
      have h3 : w ⊔ u = z := h2.lt_or_eq.resolve_left (hz.2 h1)
      apply hzm'
      rw [← h3, hm]
      exact sup_le ((Finset.le_sup (f := id) hw).trans le_sup_right) le_sup_left
    show ∑ x ∈ Icc ⊥ z, f x ≠ 0
    rw [hgS z, hfilt, ← hgS u, hgu]
    exact hfu

end Covers

/-! ## Reduced incidence algebras (Sahay) -/

section Reduced

variable {K P : Type*} [CommRing K] [PartialOrder P] [LocallyFiniteOrder P]

/-- `f` depends only on the type of the interval and vanishes off intervals. -/
def TypeDep (t : P → P → ℕ) (f : P → P → K) : Prop :=
  ∃ F : ℕ → K, F 0 = 0 ∧ ∀ x y, f x y = F (t x y)

/-- Sahay's typing: type `0` exactly off intervals, and type-dependent functions are closed under
convolution. -/
def IsTyping (K : Type*) [CommRing K] (t : P → P → ℕ) : Prop :=
  (∀ x y, t x y = 0 ↔ ¬ x ≤ y) ∧
    ∀ f₁ f₂ : P → P → K, TypeDep t f₁ → TypeDep t f₂ → TypeDep t (conv f₁ f₂)

/-- The support of `f` viewed as a function of the type. -/
def suppR (t : P → P → ℕ) (f : P → P → K) : Set ℕ :=
  {n | ∃ x y, x ≤ y ∧ t x y = n ∧ f x y ≠ 0}

/-- `(ζ * f)(x, y) = ∑_{x ≤ z ≤ y} f(z, y)`. -/
def zetaMul (f : P → P → K) (x y : P) : K := ∑ z ∈ Icc x y, f z y

/-- Sahay's reduced Möbius uncertainty property R. -/
def PropertyR (K : Type*) [CommRing K] (t : P → P → ℕ) : Prop :=
  ∀ f : P → P → K, TypeDep t f → f ≠ 0 → ¬ ((suppR t f).Finite ∧ (suppR t (zetaMul f)).Finite)

end Reduced

/-- Sahay's speculation (arXiv:2603.01018, end of §6): a locally finite poset with `0̂` and a
surjective typing has property R iff the Möbius function is not finitely supported on types. -/
def SahayConjecture (K : Type*) [Field K] : Prop :=
  ∀ (P : Type) [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [DecidableEq P]
    (t : P → P → ℕ), IsTyping K t → (∀ n, 0 < n → ∃ x y, t x y = n) →
    (PropertyR K t ↔ ¬ (suppR t fun x y => IncidenceAlgebra.mu K x y).Finite)

/-! ## The blown-up chain `0̂ < A₁ < A₂ < ⋯`, `|Aᵢ| = c` -/

section Blown

/-- `zero` is `0̂`; `elt i j` is the `j`-th element of the antichain `A_{i+1}`. -/
inductive Blown (c : ℕ) where
  | zero : Blown c
  | elt : ℕ → Fin c → Blown c
deriving DecidableEq

namespace Blown

variable {c : ℕ}

/-- The level: `0̂` has level `0`, elements of `Aᵢ` have level `i`. -/
def lev : Blown c → ℕ
  | zero => 0
  | elt i _ => i + 1

@[simp] theorem lev_zero : lev (zero : Blown c) = 0 := rfl

@[simp] theorem lev_elt (i : ℕ) (j : Fin c) : lev (elt i j) = i + 1 := rfl

/-- `x < y` iff `lev x < lev y`. -/
def Le (x y : Blown c) : Prop := x = y ∨ lev x < lev y

instance : PartialOrder (Blown c) where
  le := Le
  le_refl _ := Or.inl rfl
  le_trans x y z (h1 : Le x y) (h2 : Le y z) := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (h1.trans h2)
  le_antisymm x y (h1 : Le x y) (h2 : Le y x) := by
    rcases h1 with h | h1
    · exact h
    · rcases h2 with h | h2
      · exact h.symm
      · exact absurd (h1.trans h2) (lt_irrefl _)

theorem le_iff {x y : Blown c} : x ≤ y ↔ x = y ∨ lev x < lev y := Iff.rfl

theorem lt_iff {x y : Blown c} : x < y ↔ lev x < lev y := by
  rw [lt_iff_le_and_ne, le_iff]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact absurd h hne
    · exact h
  · intro h
    exact ⟨Or.inr h, by rintro rfl; exact lt_irrefl _ h⟩

theorem lev_le_of_le {x y : Blown c} (h : x ≤ y) : lev x ≤ lev y := by
  rcases le_iff.1 h with rfl | h
  · exact le_rfl
  · exact h.le

theorem eq_of_le_of_lev_eq {x y : Blown c} (h : x ≤ y) (hl : lev x = lev y) : x = y :=
  (le_iff.1 h).resolve_right (by omega)

instance : OrderBot (Blown c) where
  bot := zero
  bot_le x := by
    cases x with
    | zero => exact le_iff.2 (Or.inl rfl)
    | elt i j => exact le_iff.2 (Or.inr (Nat.succ_pos i))

theorem lev_bot : lev (⊥ : Blown c) = 0 := rfl

instance : DecidableLE (Blown c) := fun x y => inferInstanceAs (Decidable (x = y ∨ lev x < lev y))

/-- All elements of level at most `lev y`. -/
def below (y : Blown c) : Finset (Blown c) :=
  insert zero ((range (lev y) ×ˢ (univ : Finset (Fin c))).image fun p => elt p.1 p.2)

theorem mem_below {y z : Blown c} (h : lev z ≤ lev y) : z ∈ below y := by
  cases z with
  | zero => exact Finset.mem_insert_self _ _
  | elt i j =>
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, j), ?_, rfl⟩)
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    simp only [lev_elt] at h
    omega

instance : LocallyFiniteOrder (Blown c) :=
  LocallyFiniteOrder.ofIcc (Blown c) (fun x y => (below y).filter fun z => x ≤ z ∧ z ≤ y)
    fun x y z => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_below (lev_le_of_le h.2), h⟩⟩

/-- Number of elements of `[x, y]` at height `d` above `x`, for an interval of length `n`. -/
def wt (c n d : ℕ) : ℕ := if d = 0 ∨ d = n then 1 else c

theorem card_level {x y : Blown c} (hxy : x ≤ y) {d : ℕ} (hd : d ≤ lev y - lev x) :
    ((Finset.Icc x y).filter fun z => lev z - lev x = d).card = wt c (lev y - lev x) d := by
  have hl := lev_le_of_le hxy
  unfold wt
  by_cases h0 : d = 0
  · rw [if_pos (Or.inl h0), Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxz, -⟩, hz⟩
      exact (eq_of_le_of_lev_eq hxz (by have := lev_le_of_le hxz; omega)).symm
    · rintro rfl
      exact ⟨⟨le_rfl, hxy⟩, by omega⟩
  · by_cases hn : d = lev y - lev x
    · rw [if_pos (Or.inr hn), Finset.card_eq_one]
      refine ⟨y, ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxz, hzy⟩, hz⟩
        exact eq_of_le_of_lev_eq hzy
          (by have := lev_le_of_le hxz; have := lev_le_of_le hzy; omega)
      · rintro rfl
        exact ⟨⟨hxy, le_rfl⟩, by omega⟩
    · rw [if_neg (by omega : ¬ (d = 0 ∨ d = lev y - lev x))]
      have hset : (Finset.Icc x y).filter (fun z => lev z - lev x = d) =
          (univ : Finset (Fin c)).image fun j => elt (lev x + d - 1) j := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hxz, hzy⟩, hz⟩
          cases z with
          | zero =>
            simp only [lev_zero] at hz
            omega
          | elt i j =>
            refine ⟨j, ?_⟩
            have h1 : lev x ≤ i + 1 := lev_le_of_le hxz
            simp only [lev_elt] at hz
            congr 1
            omega
        · rintro ⟨j, rfl⟩
          refine ⟨⟨le_iff.2 (Or.inr ?_), le_iff.2 (Or.inr ?_)⟩, ?_⟩ <;> simp only [lev_elt] <;> omega
      rw [hset, Finset.card_image_of_injective _ (fun j k h => (Blown.elt.inj h).2),
        Finset.card_univ, Fintype.card_fin]

theorem sum_Icc_lev {K : Type*} [CommRing K] {x y : Blown c} (hxy : x ≤ y) (F : ℕ → K) :
    ∑ z ∈ Finset.Icc x y, F (lev z - lev x) =
      ∑ d ∈ range (lev y - lev x + 1), (wt c (lev y - lev x) d : K) * F d := by
  have h : ∀ z ∈ Finset.Icc x y, lev z - lev x ∈ range (lev y - lev x + 1) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [Finset.mem_range]
    have := lev_le_of_le hz.2
    omega
  refine (Finset.sum_fiberwise_of_maps_to' (g := fun z => lev z - lev x) h F).symm.trans ?_
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [Finset.sum_const, card_level hxy (by omega), nsmul_eq_mul]

/-- The typing `t(x, y) = lev y - lev x + 1` on intervals. -/
def btype (x y : Blown c) : ℕ := if x ≤ y then lev y - lev x + 1 else 0

theorem btype_typing (K : Type*) [CommRing K] : IsTyping K (btype (c := c)) := by
  refine ⟨fun x y => ?_, ?_⟩
  · unfold btype
    split_ifs with h <;> simp [h]
  · rintro f₁ f₂ ⟨F₁, -, h₁⟩ ⟨F₂, -, h₂⟩
    refine ⟨fun n => if n = 0 then 0 else
      ∑ d ∈ range n, (wt c (n - 1) d : K) * (F₁ (d + 1) * F₂ (n - 1 - d + 1)), if_pos rfl,
      fun x y => ?_⟩
    beta_reduce
    by_cases hxy : x ≤ y
    · have hb : btype x y = lev y - lev x + 1 := if_pos hxy
      rw [hb, if_neg (Nat.add_one_ne_zero _), Nat.add_sub_cancel, conv,
        ← sum_Icc_lev hxy (fun d => F₁ (d + 1) * F₂ (lev y - lev x - d + 1))]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_Icc] at hz
      have l1 := lev_le_of_le hz.1
      have l2 := lev_le_of_le hz.2
      rw [h₁, h₂, btype, btype, if_pos hz.1, if_pos hz.2,
        show lev y - lev z = lev y - lev x - (lev z - lev x) by omega]
    · rw [conv, Finset.Icc_eq_empty hxy, Finset.sum_empty, btype, if_neg hxy, if_pos rfl]

/-- The closed form of `μ` on intervals of length `d`. -/
def muB (c : ℕ) (K : Type*) [CommRing K] (d : ℕ) : K :=
  if d = 0 then 1 else -(1 - (c : K)) ^ (d - 1)

theorem sum_wt_muB (K : Type*) [CommRing K] (n : ℕ) :
    ∑ d ∈ range (n + 1), (wt c n d : K) * muB c K d = if n = 0 then 1 else 0 := by
  rcases n with _ | k
  · simp [wt, muB]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', if_neg (Nat.add_one_ne_zero k)]
    have hmid : ∀ i ∈ range k,
        (wt c (k + 1) (i + 1) : K) * muB c K (i + 1) = -(c : K) * (1 - c) ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [wt, if_neg (show ¬ (i + 1 = 0 ∨ i + 1 = k + 1) by omega), muB,
        if_neg (show i + 1 ≠ 0 by omega), Nat.add_sub_cancel]
      ring
    have h0 : (wt c (k + 1) 0 : K) * muB c K 0 = 1 := by simp [wt, muB]
    have h1 : (wt c (k + 1) (k + 1) : K) * muB c K (k + 1) = -(1 - (c : K)) ^ k := by
      simp [wt, muB]
    rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum, h0, h1]
    linear_combination (geom_sum_mul (1 - (c : K)) k)

/-- The Möbius function of the blown-up chain: `μ(x, y) = -(1 - c)^{n-1}` for length `n ≥ 1`. -/
theorem blown_mu (K : Type*) [CommRing K] (x : Blown c) :
    ∀ N, ∀ y : Blown c, lev y = N → x ≤ y →
      IncidenceAlgebra.mu K x y = muB c K (lev y - lev x) := by
  intro N
  refine Nat.strong_induction_on N fun N ih => ?_
  intro y hN hxy
  rw [IncidenceAlgebra.mu_apply]
  by_cases hxy' : x = y
  · subst hxy'
    rw [if_pos rfl, Nat.sub_self, muB, if_pos rfl]
  · rw [if_neg hxy']
    have hlt : lev x < lev y := (le_iff.1 hxy).resolve_left hxy'
    have hIco : ∀ z ∈ Finset.Ico x y,
        IncidenceAlgebra.mu K x z = muB c K (lev z - lev x) := fun z hz => by
      rw [Finset.mem_Ico] at hz
      exact ih (lev z) (by rw [← hN]; exact lt_iff.1 hz.2) z rfl hz.1
    rw [Finset.sum_congr rfl hIco]
    have hsum := sum_Icc_lev hxy (muB c K)
    rw [sum_wt_muB, if_neg (show lev y - lev x ≠ 0 by omega), ← Finset.Ico_insert_right hxy,
      Finset.sum_insert Finset.right_notMem_Ico] at hsum
    linear_combination -hsum

theorem muB_ne_zero (K : Type*) [Field K] [CharZero K] (hc : 2 ≤ c) (d : ℕ) : muB c K d ≠ 0 := by
  rw [muB]
  split_ifs
  · exact one_ne_zero
  · refine neg_ne_zero.2 (pow_ne_zero _ (sub_ne_zero.2 ?_))
    norm_cast
    omega

/-- A point of level `k`. -/
def pt (hc : 0 < c) : ℕ → Blown c
  | 0 => zero
  | k + 1 => elt k ⟨0, hc⟩

theorem lev_pt (hc : 0 < c) (k : ℕ) : lev (pt hc k) = k := by
  cases k <;> rfl

theorem blown_mu_ne_zero (K : Type*) [Field K] [CharZero K] (hc : 2 ≤ c) {x y : Blown c}
    (hxy : x ≤ y) : IncidenceAlgebra.mu K x y ≠ 0 := by
  rw [blown_mu K x _ y rfl hxy]
  exact muB_ne_zero K hc _

/-- The witness `f(t) = c·[t = 1] - [t = 2]` on types. -/
def FR (c : ℕ) (K : Type*) [CommRing K] (n : ℕ) : K :=
  if n = 1 then (c : K) else if n = 2 then -1 else 0

/-- `f = c·δ - (indicator of length-one intervals)` in the reduced incidence algebra. -/
def fR (c : ℕ) (K : Type*) [CommRing K] (x y : Blown c) : K := FR c K (btype x y)

theorem zetaMul_fR_eq_zero (K : Type*) [CommRing K] {x y : Blown c} (hxy : x ≤ y)
    (hn : 2 ≤ lev y - lev x) : zetaMul (fR c K) x y = 0 := by
  have hz : ∀ z ∈ Finset.Icc x y, fR c K z y = FR c K (lev y - lev x - (lev z - lev x) + 1) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    have l1 := lev_le_of_le hz.1
    have l2 := lev_le_of_le hz.2
    rw [fR, btype, if_pos hz.2, show lev y - lev z = lev y - lev x - (lev z - lev x) by omega]
  rw [zetaMul, Finset.sum_congr rfl hz, sum_Icc_lev hxy (fun d => FR c K (lev y - lev x - d + 1))]
  obtain ⟨k, hk⟩ : ∃ k, lev y - lev x = k + 2 := ⟨lev y - lev x - 2, by omega⟩
  rw [hk, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ d ∈ range (k + 1), (wt c (k + 2) d : K) * FR c K (k + 2 - d + 1) = 0 :=
    Finset.sum_eq_zero fun d hd => by
      rw [Finset.mem_range] at hd
      rw [FR, if_neg (show k + 2 - d + 1 ≠ 1 by omega), if_neg (show k + 2 - d + 1 ≠ 2 by omega),
        mul_zero]
  rw [hzero, show k + 2 - (k + 1) + 1 = 2 by omega, show k + 2 - (k + 2) + 1 = 1 by omega, wt, wt,
    if_neg (show ¬ (k + 1 = 0 ∨ k + 1 = k + 2) by omega), if_pos (Or.inr rfl)]
  simp [FR]

theorem suppR_subset (t : Blown c → Blown c → ℕ) {K : Type*} [CommRing K]
    {f : Blown c → Blown c → K} (h : ∀ x y, x ≤ y → f x y ≠ 0 → t x y ≤ 2) :
    (suppR t f).Finite :=
  (Set.finite_Iic 2).subset fun _ ⟨x, y, hxy, htn, hf⟩ => htn ▸ h x y hxy hf

/-- The blown-up chain with `c ≥ 2` refutes Sahay's speculation. -/
theorem blown_sahay_counterexample (K : Type*) [Field K] [CharZero K] (hc : 2 ≤ c) :
    IsTyping K (btype (c := c)) ∧ (∀ n, 0 < n → ∃ x y : Blown c, btype x y = n) ∧
    ¬ (suppR btype fun x y : Blown c => IncidenceAlgebra.mu K x y).Finite ∧
    TypeDep btype (fR c K) ∧ fR c K ≠ 0 ∧ (suppR btype (fR c K)).Finite ∧
    (suppR btype (zetaMul (fR c K))).Finite ∧ ¬ PropertyR K (btype (c := c)) := by
  have hc0 : 0 < c := by omega
  have hbt : ∀ k, btype (⊥ : Blown c) (pt hc0 k) = k + 1 := fun k => by
    rw [btype, if_pos bot_le, lev_pt, lev_bot, Nat.sub_zero]
  have hsurj : ∀ n, 0 < n → ∃ x y : Blown c, btype x y = n := fun n hn =>
    ⟨⊥, pt hc0 (n - 1), by rw [hbt]; omega⟩
  have hmu : ¬ (suppR btype fun x y : Blown c => IncidenceAlgebra.mu K x y).Finite := by
    refine ((Set.Ici_infinite 1).mono fun n hn => ?_)
    refine ⟨⊥, pt hc0 (n - 1), bot_le, by rw [hbt]; exact Nat.sub_add_cancel hn,
      blown_mu_ne_zero K hc bot_le⟩
  have htd : TypeDep btype (fR c K) := ⟨FR c K, by simp [FR], fun _ _ => rfl⟩
  have hf0 : fR c K ≠ 0 := fun h => by
    have h1 := congrFun (congrFun h ⊥) ⊥
    simp only [fR, btype, if_pos le_rfl, Nat.sub_self, zero_add, FR, Pi.zero_apply] at h1
    exact (Nat.cast_ne_zero.2 (by omega : c ≠ 0)) h1
  have hfin : (suppR btype (fR c K)).Finite := suppR_subset _ fun x y _ hf => by
    by_contra h
    exact hf (by rw [fR, FR, if_neg (show btype x y ≠ 1 by omega),
      if_neg (show btype x y ≠ 2 by omega)])
  have hgfin : (suppR btype (zetaMul (fR c K))).Finite := suppR_subset _ fun x y hxy hg => by
    rw [btype, if_pos hxy]
    by_contra h
    exact hg (zetaMul_fR_eq_zero K hxy (by omega))
  exact ⟨btype_typing K, hsurj, hmu, htd, hf0, hfin, hgfin, fun hR => hR _ htd hf0 ⟨hfin, hgfin⟩⟩

/-- The values `c, -1, 0, 0, …` by level. -/
def GM (c : ℕ) (K : Type*) [CommRing K] (d : ℕ) : K :=
  if d = 0 then (c : K) else if d = 1 then -1 else 0

/-- `f = c·δ_{0̂} - 1_{A₁}`, a function on the poset. -/
def fM (c : ℕ) (K : Type*) [CommRing K] (y : Blown c) : K := GM c K (lev y)

/-- The same poset has every Möbius row infinite (property G) but fails property M. -/
theorem blown_propertyG_not_propertyM (K : Type*) [Field K] [CharZero K] (hc : 2 ≤ c) :
    (∀ x : Blown c, (rowSupport (fun a b => IncidenceAlgebra.mu K a b) x).Infinite) ∧
    ¬ PropertyM K (Blown c) := by
  have hc0 : 0 < c := by omega
  refine ⟨fun x => ?_, fun hM => ?_⟩
  · have hinj : Function.Injective fun k => pt hc0 (lev x + 1 + k) := fun k l h => by
      have := congrArg lev h
      simp only [lev_pt] at this
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    exact blown_mu_ne_zero K hc (le_iff.2 (Or.inr (by rw [lev_pt]; omega)))
  · have hlow : ∀ z : Blown c, lev z ≤ 1 → z ∈ below (pt hc0 1) := fun z hz =>
      mem_below (by rw [lev_pt]; exact hz)
    have hfin : (Function.support (fM c K)).Finite :=
      (below (pt hc0 1)).finite_toSet.subset fun z hz => by
        by_contra h
        exact hz (by rw [fM, GM, if_neg (fun h' : lev z = 0 => h (hlow z (by omega))),
          if_neg (fun h' : lev z = 1 => h (hlow z (by omega)))])
    have hf0 : fM c K ≠ 0 := fun h => by
      have h1 := congrFun h ⊥
      simp only [fM, GM, lev_bot, Pi.zero_apply] at h1
      exact (Nat.cast_ne_zero.2 (by omega : c ≠ 0)) h1
    refine hM _ hf0 hfin ((below (pt hc0 1)).finite_toSet.subset fun y hy => ?_)
    by_contra hyb
    have hy2 : 2 ≤ lev y := by
      by_contra h
      exact hyb (hlow y (by omega))
    apply hy
    show ∑ w ∈ Icc ⊥ y, fM c K w = 0
    have hw : ∀ w ∈ Icc (⊥ : Blown c) y, fM c K w = GM c K (lev w - lev (⊥ : Blown c)) :=
      fun w _ => by rw [lev_bot, Nat.sub_zero]; rfl
    rw [Finset.sum_congr rfl hw, sum_Icc_lev bot_le (GM c K), lev_bot, Nat.sub_zero]
    obtain ⟨k, hk⟩ : ∃ k, lev y = k + 2 := ⟨lev y - 2, by omega⟩
    rw [hk, Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : ∑ i ∈ range (k + 1), (wt c (k + 2) (i + 1 + 1) : K) * GM c K (i + 1 + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [GM, if_neg (show i + 1 + 1 ≠ 0 by omega), if_neg (show i + 1 + 1 ≠ 1 by omega), mul_zero]
    rw [hzero, wt, wt, if_neg (show ¬ (0 + 1 = 0 ∨ 0 + 1 = k + 2) by omega), if_pos (Or.inl rfl)]
    simp [GM]

end Blown

open Blown in
/-- Sahay's speculation fails (over any field of characteristic zero). -/
theorem sahay_conjecture_false (K : Type*) [Field K] [CharZero K] : ¬ SahayConjecture K := by
  intro h
  obtain ⟨ht, hsurj, hmu, -, -, -, -, hR⟩ := blown_sahay_counterexample (c := 2) K le_rfl
  exact hR ((h (Blown 2) btype ht hsurj).2 hmu)

end Blown

end GohSahayPosetUncertainty
