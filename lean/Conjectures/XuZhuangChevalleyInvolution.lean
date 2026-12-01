import Mathlib

/-!
# Xu–Zhuang Problem 30(3): no graded Chevalley involution on `(W ⊕ W*)/Γ_{p,d}`

Problem 30(3) of C. Xu and Z. Zhuang, *Open problems in K-stability of Fano varieties*
(arXiv:2601.15576v2, Section 3.1) asks for a graded Chevalley involution on the coordinate
ring `R` of every conical symplectic singularity, compatible with the Chevalley involution
`C` of `R_r = Lie(G_R)`.

For `X = (W ⊕ W*)/Γ` with `W` faithful, irreducible and not self-dual, `R_r` is spanned by
`h = ⟨ξ, w⟩`, `C(h) = -h`, and (by the geometric argument written out in `paper.tex`) a graded
automorphism compatible with `C` lifts to a linear map `A` of `V = W ⊕ W*` normalizing `ρ_V(Γ)`
and inverting the torus `T̃ = {diag(t·I_W, t⁻¹·I_{W*})}`. This file formalizes the
group-theoretic and linear-algebraic part:

* `Gamma hr` is the metacyclic group `ℤ/p ⋊_{r₀} ℤ/d²`, where `hr : orderOf r₀ = d`.
* `rhoW` is the explicit `d`-dimensional monomial representation over any field `K`
  containing a primitive `p`-th root `ζ` and a primitive `d²`-th root `ξ`;
  `rhoWdual g = (rhoW g⁻¹)ᵀ` is the dual and `rhoV = rhoW ⊕ rhoWdual`.
* `aut_fixes_z`: every automorphism of `Γ_{p,d}` fixes the central element `z = b^d`.
* `rhoW_injective`, `rhoW_irreducible`, `commutant_W`: `W` is faithful and irreducible with
  scalar commutant; `no_aut_twist_dual`: `Hom_Γ(W*, W^α) = 0` for every `α ∈ Aut Γ` (`d ≥ 3`);
  `char_obstruction` is the character form over `ℂ`.
* `rhoV_symplectic`, `rhoV_no_pseudoreflection`, `commutant_V`, `centralizer_symplectic`,
  `invariant_forms`, `symmetric_invariant_forms`: the linear algebra of `V`.
* `lift_gives_aut` and `no_T_inverting_lift`: no linear map normalizing `ρ_V(Γ)` inverts `T̃`.
* Instances `Γ_{7,3}` (order 63, `ρ_V(Γ) ∩ ℂ*·I = {I}`) and `Γ_{5,4}` (order 80,
  `ρ_V(Γ) ∩ ℂ*·I = {±I}`).
* Positive contrast: `abelian_inversion_twist`, `kleinian_An_lift`, `sl2_self_dual`.

The reduction from graded automorphisms of `R` to linear lifts (universal cover of the smooth
locus, Hartogs extension, volume minimizer) is proved in `paper.tex`, not in this file.
-/

open scoped Matrix

namespace XuZhuangChevalleyInvolution

/-! ## Arithmetic helpers -/

lemma pow_val_add {M : Type*} [Monoid M] {n : ℕ} [NeZero n] (x : M) (hx : x ^ n = 1)
    (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

lemma pow_val_natCast {M : Type*} [Monoid M] {n : ℕ} (x : M) (hx : x ^ n = 1) (m : ℕ) :
    x ^ (m : ZMod n).val = x ^ m := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

lemma pow_val_nsmul {M : Type*} [Monoid M] {n : ℕ} [NeZero n] (x : M) (hx : x ^ n = 1)
    (a : ZMod n) (k : ℕ) : x ^ (k • a).val = (x ^ a.val) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, pow_val_add x hx, ih, pow_succ]

lemma castDown_natCast {d : ℕ} (n : ℕ) : (((n : ZMod (d ^ 2)).val : ℕ) : ZMod d) = (n : ZMod d) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n (dvd_pow_self d two_ne_zero)

lemma castDown_add {d : ℕ} [NeZero d] (a b : ZMod (d ^ 2)) :
    (((a + b).val : ℕ) : ZMod d) = (a.val : ZMod d) + (b.val : ZMod d) := by
  rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self d two_ne_zero)

lemma castDown_one {d : ℕ} : ((((1 : ZMod (d ^ 2))).val : ℕ) : ZMod d) = 1 := by
  have h := castDown_natCast (d := d) 1
  simp only [Nat.cast_one] at h
  exact h

lemma mulVec_single_one' {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (j : n) : M *ᵥ Pi.single j 1 = fun i => M i j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-! ## The metacyclic group `Γ_{p,d} = ℤ/p ⋊_{r₀} ℤ/d²` -/

/-- A prime is nonzero; needed for `Fintype (ZMod p)` and `ZMod.val` lemmas. -/
instance neZero_of_fact_prime {p : ℕ} [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

section Group

variable {p d : ℕ} [Fact p.Prime] [NeZero d] {r0 : (ZMod p)ˣ}

omit [NeZero d] in
lemma r0_pow_d (hr : orderOf r0 = d) : r0 ^ d = 1 := by
  rw [← hr]; exact pow_orderOf_eq_one r0

omit [NeZero d] in
lemma r0_pow_dsq (hr : orderOf r0 = d) : r0 ^ (d ^ 2) = 1 := by
  rw [sq, pow_mul, r0_pow_d hr, one_pow]

omit [NeZero d] in
lemma rho_pow_d (hr : orderOf r0 = d) : (r0 : ZMod p) ^ d = 1 := by
  rw [← Units.val_pow_eq_pow_val, r0_pow_d hr, Units.val_one]

omit [NeZero d] in
lemma rho_pow_dsq (hr : orderOf r0 = d) : (r0 : ZMod p) ^ (d ^ 2) = 1 := by
  rw [← Units.val_pow_eq_pow_val, r0_pow_dsq hr, Units.val_one]

omit [NeZero d] in
lemma rho_ne_one (hr : orderOf r0 = d) (hd : 2 ≤ d) : (r0 : ZMod p) ≠ 1 := by
  intro h
  have h1 : r0 = 1 := Units.ext (by rw [h, Units.val_one])
  rw [h1, orderOf_one] at hr
  omega

/-- Powers `r₀^j` and `r₀^k` with `j, k ∈ ℤ/d` agree only if `j = k`. -/
lemma rho_pow_inj (hr : orderOf r0 = d) {j k : ZMod d}
    (h : (r0 : ZMod p) ^ j.val = (r0 : ZMod p) ^ k.val) : j = k := by
  have hu : r0 ^ j.val = r0 ^ k.val := Units.ext (by rw [Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, h])
  have hm : j.val ≡ k.val [MOD orderOf r0] := pow_eq_pow_iff_modEq.mp hu
  rw [hr] at hm
  have hm' : j.val % d = k.val % d := hm
  rw [Nat.mod_eq_of_lt (ZMod.val_lt j), Nat.mod_eq_of_lt (ZMod.val_lt k)] at hm'
  exact ZMod.val_injective d hm'

lemma coprime_p_dsq (hr : orderOf r0 = d) : Nat.Coprime p (d ^ 2) := by
  have hp : p.Prime := Fact.out
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdvd : d ∣ p - 1 := by rw [← hr, ← ZMod.card_units p]; exact orderOf_dvd_card
  have h2 := hp.two_le
  have hdle : d ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hcop : Nat.Coprime p d :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by have := Nat.le_of_dvd hdpos h; omega)
  exact Nat.Coprime.pow_right 2 hcop

/-- The homomorphism `ℤ/d² → (ℤ/p)ˣ`, `j ↦ r₀^j`. -/
def twistU (hr : orderOf r0 = d) : Multiplicative (ZMod (d ^ 2)) →* (ZMod p)ˣ where
  toFun j := r0 ^ (Multiplicative.toAdd j).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul]
    exact pow_val_add r0 (r0_pow_dsq hr) _ _

/-- Multiplication by a unit, as an automorphism of `Multiplicative (ZMod p)`. -/
def scaleAut (c : (ZMod p)ˣ) : MulAut (Multiplicative (ZMod p)) where
  toFun x := Multiplicative.ofAdd ((c : ZMod p) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((c⁻¹ : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x)
  left_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc, Units.inv_mul, one_mul, ofAdd_toAdd]
  right_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul, ofAdd_toAdd]
  map_mul' x y := by simp only [toAdd_mul, mul_add, ofAdd_add]

/-- The action of `(ℤ/p)ˣ` on `ℤ/p` by multiplication. -/
def unitsAct : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) where
  toFun := scaleAut
  map_one' := by
    ext x
    show Multiplicative.ofAdd (((1 : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x) = x
    rw [Units.val_one, one_mul]
    rfl
  map_mul' c c' := by
    ext x
    show Multiplicative.ofAdd (((c * c' : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x) =
      Multiplicative.ofAdd ((c : ZMod p) * ((c' : ZMod p) * Multiplicative.toAdd x))
    rw [Units.val_mul, mul_assoc]

/-- The twisting homomorphism `ℤ/d² → Aut(ℤ/p)`, `j ↦ (x ↦ r₀^j x)`. -/
def twist (hr : orderOf r0 = d) : Multiplicative (ZMod (d ^ 2)) →* MulAut (Multiplicative (ZMod p)) :=
  unitsAct.comp (twistU hr)

/-- The metacyclic group `Γ_{p,d} = ℤ/p ⋊_{r₀} ℤ/d²` of order `p d²`. -/
abbrev Gamma (hr : orderOf r0 = d) : Type :=
  Multiplicative (ZMod p) ⋊[twist hr] Multiplicative (ZMod (d ^ 2))

variable (hr : orderOf r0 = d)

lemma toAdd_twist (g : Multiplicative (ZMod (d ^ 2))) (n : Multiplicative (ZMod p)) :
    Multiplicative.toAdd (twist hr g n) =
      (r0 : ZMod p) ^ (Multiplicative.toAdd g).val * Multiplicative.toAdd n := by
  show ((r0 ^ (Multiplicative.toAdd g).val : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd n = _
  rw [Units.val_pow_eq_pow_val]

/-- The `ℤ/p` coordinate of `x = a^i b^j`, namely `i`. -/
def lft (x : Gamma hr) : ZMod p := Multiplicative.toAdd x.left

/-- The `ℤ/d²` coordinate of `x = a^i b^j`, namely `j`. -/
def rgt (x : Gamma hr) : ZMod (d ^ 2) := Multiplicative.toAdd x.right

variable {hr}

@[simp] lemma lft_mul (x y : Gamma hr) :
    lft hr (x * y) = lft hr x + (r0 : ZMod p) ^ (rgt hr x).val * lft hr y := by
  simp [lft, rgt, SemidirectProduct.mul_left, toAdd_twist]

@[simp] lemma rgt_mul (x y : Gamma hr) : rgt hr (x * y) = rgt hr x + rgt hr y := by
  simp [rgt, SemidirectProduct.mul_right]

@[simp] lemma lft_one : lft hr (1 : Gamma hr) = 0 := rfl

@[simp] lemma rgt_one : rgt hr (1 : Gamma hr) = 0 := rfl

@[simp] lemma lft_inl (n : Multiplicative (ZMod p)) :
    lft hr (SemidirectProduct.inl n : Gamma hr) = Multiplicative.toAdd n := rfl

@[simp] lemma rgt_inl (n : Multiplicative (ZMod p)) :
    rgt hr (SemidirectProduct.inl n : Gamma hr) = 0 := rfl

@[simp] lemma lft_inr (g : Multiplicative (ZMod (d ^ 2))) :
    lft hr (SemidirectProduct.inr g : Gamma hr) = 0 := rfl

@[simp] lemma rgt_inr (g : Multiplicative (ZMod (d ^ 2))) :
    rgt hr (SemidirectProduct.inr g : Gamma hr) = Multiplicative.toAdd g := rfl

lemma ext' {x y : Gamma hr} (h1 : lft hr x = lft hr y) (h2 : rgt hr x = rgt hr y) : x = y :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective h1) (Multiplicative.toAdd.injective h2)

lemma rgt_pow (x : Gamma hr) (k : ℕ) : rgt hr (x ^ k) = k • rgt hr x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ x k, rgt_mul, ih, succ_nsmul]

lemma lft_pow (x : Gamma hr) (k : ℕ) :
    lft hr (x ^ k) =
      (∑ t ∈ Finset.range k, ((r0 : ZMod p) ^ (rgt hr x).val) ^ t) * lft hr x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x k, lft_mul, ih, rgt_pow, pow_val_nsmul _ (rho_pow_dsq hr), Finset.sum_range_succ]
    ring

lemma pow_of_rgt_zero {x : Gamma hr} (h : rgt hr x = 0) (k : ℕ) :
    lft hr (x ^ k) = (k : ZMod p) * lft hr x ∧ rgt hr (x ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x k, lft_mul, rgt_mul, ih.1, ih.2, h, ZMod.val_zero, pow_zero]
    push_cast
    constructor <;> ring

variable (hr)

/-- The generator `a = (1, 0)` of the normal subgroup `ℤ/p`. -/
def ga : Gamma hr := SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- The generator `b = (0, 1)` of `ℤ/d²`. -/
def gb : Gamma hr := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The central element `z = b^d = (0, d)`. -/
def gz : Gamma hr := SemidirectProduct.inr (Multiplicative.ofAdd (d : ZMod (d ^ 2)))

variable {hr}

@[simp] lemma lft_ga : lft hr (ga hr) = 1 := rfl
@[simp] lemma rgt_ga : rgt hr (ga hr) = 0 := rfl
@[simp] lemma lft_gb : lft hr (gb hr) = 0 := rfl
@[simp] lemma rgt_gb : rgt hr (gb hr) = 1 := rfl
@[simp] lemma lft_gz : lft hr (gz hr) = 0 := rfl
@[simp] lemma rgt_gz : rgt hr (gz hr) = (d : ZMod (d ^ 2)) := rfl

omit [NeZero d] in
lemma rho_pow_val_one (hr : orderOf r0 = d) : (r0 : ZMod p) ^ (1 : ZMod (d ^ 2)).val = r0 := by
  have h := pow_val_natCast (r0 : ZMod p) (rho_pow_dsq hr) 1
  simp only [Nat.cast_one, pow_one] at h
  exact h

lemma ga_pow_p : ga hr ^ p = 1 := by
  obtain ⟨h1, h2⟩ := pow_of_rgt_zero (rgt_ga (hr := hr)) p
  exact ext' (by rw [h1, lft_ga, lft_one, mul_one, ZMod.natCast_self]) (by rw [h2, rgt_one])

/-- The defining relation `b a = a^{r₀} b`. -/
lemma gb_mul_ga : gb hr * ga hr = ga hr ^ (r0 : ZMod p).val * gb hr := by
  obtain ⟨h1, h2⟩ := pow_of_rgt_zero (rgt_ga (hr := hr)) (r0 : ZMod p).val
  apply ext'
  · rw [lft_mul, lft_mul, h1, h2, lft_gb, lft_ga, rgt_gb, rho_pow_val_one hr, ZMod.natCast_zmod_val]
    simp
  · rw [rgt_mul, rgt_mul, h2, rgt_gb, rgt_ga]
    simp

lemma gz_eq_gb_pow : gz hr = gb hr ^ d := by
  apply ext'
  · rw [lft_pow, lft_gb, lft_gz, mul_zero]
  · rw [rgt_pow, rgt_gb, rgt_gz, nsmul_eq_mul, mul_one]

lemma gz_comm (x : Gamma hr) : gz hr * x = x * gz hr := by
  apply ext'
  · rw [lft_mul, lft_mul, lft_gz, rgt_gz, pow_val_natCast _ (rho_pow_dsq hr), rho_pow_d hr]
    ring
  · rw [rgt_mul, rgt_mul, add_comm]

/-- **Theorem 2, group part.** Every automorphism of `Γ_{p,d}` fixes the central element
`z = b^d`. Any `α` maps `a` to an element of order `p`, hence into `ℤ/p`; applying `α` to
`b a = a^{r₀} b` forces `α(b) = a^j b^s` with `r₀^s = r₀`, i.e. `s ≡ 1 (mod d)`; then
`α(b)^d = b^{ds} = b^d` because `1 + r₀ + ⋯ + r₀^{d-1} = 0` in `ℤ/p`. -/
theorem aut_fixes_z (hd : 3 ≤ d) (α : MulAut (Gamma hr)) : α (gz hr) = gz hr := by
  have hρd := rho_pow_d hr
  have hρ1 := rho_ne_one hr (by omega)
  have hcop := coprime_p_dsq hr
  have hAp : α (ga hr) ^ p = 1 := by rw [← map_pow, ga_pow_p, map_one]
  have hrA : rgt hr (α (ga hr)) = 0 := by
    have h := congrArg (rgt hr) hAp
    rw [rgt_pow, rgt_one, nsmul_eq_mul] at h
    exact ((ZMod.isUnit_iff_coprime p (d ^ 2)).mpr hcop).mul_right_eq_zero.mp h
  have hlA : lft hr (α (ga hr)) ≠ 0 := by
    intro h
    have h1 : α (ga hr) = 1 := ext' (by rw [h, lft_one]) (by rw [hrA, rgt_one])
    have h2 : ga hr = 1 := by
      have := congrArg α.symm h1
      rwa [MulEquiv.symm_apply_apply, map_one] at this
    have h3 := congrArg (lft hr) h2
    rw [lft_ga, lft_one] at h3
    exact one_ne_zero h3
  have hrel : α (gb hr) * α (ga hr) = α (ga hr) ^ (r0 : ZMod p).val * α (gb hr) := by
    rw [← map_pow, ← map_mul, ← map_mul, gb_mul_ga]
  have key : (r0 : ZMod p) ^ (rgt hr (α (gb hr))).val = r0 := by
    have hl := congrArg (lft hr) hrel
    obtain ⟨hk1, hk2⟩ := pow_of_rgt_zero hrA (r0 : ZMod p).val
    rw [lft_mul, lft_mul, hk1, hk2, ZMod.val_zero, pow_zero, one_mul,
      ZMod.natCast_zmod_val] at hl
    have h0 : ((r0 : ZMod p) ^ (rgt hr (α (gb hr))).val - r0) * lft hr (α (ga hr)) = 0 := by
      linear_combination hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hlA)
  have hunits : r0 ^ (rgt hr (α (gb hr))).val = r0 ^ 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, key, pow_one])
  have hmod : (rgt hr (α (gb hr))).val ≡ 1 [MOD orderOf r0] := pow_eq_pow_iff_modEq.mp hunits
  rw [hr] at hmod
  have hmod' : (rgt hr (α (gb hr))).val % d = 1 % d := hmod
  rw [Nat.mod_eq_of_lt (show 1 < d by omega)] at hmod'
  obtain ⟨q, hq⟩ : ∃ q, (rgt hr (α (gb hr))).val = d * q + 1 :=
    ⟨(rgt hr (α (gb hr))).val / d, by
      have h := Nat.div_add_mod (rgt hr (α (gb hr))).val d
      rw [hmod'] at h
      exact h.symm⟩
  have hgeom : ∑ t ∈ Finset.range d, (r0 : ZMod p) ^ t = 0 := by
    have h := geom_sum_mul (r0 : ZMod p) d
    rw [hρd, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hρ1)
  calc α (gz hr) = α (gb hr) ^ d := by rw [gz_eq_gb_pow, map_pow]
    _ = gz hr := by
      apply ext'
      · rw [lft_pow, key, hgeom, zero_mul, lft_gz]
      · rw [rgt_pow, rgt_gz, ← ZMod.natCast_zmod_val (rgt hr (α (gb hr))), hq, nsmul_eq_mul]
        push_cast
        have h0 : ((d : ZMod (d ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        linear_combination (q : ZMod (d ^ 2)) * h0

/-- The map `Γ_{p,d} → ℤ/p × ℤ/d²`, `a^i b^j ↦ (i, j)`, is a bijection. -/
def toProd : Gamma hr ≃ ZMod p × ZMod (d ^ 2) where
  toFun x := (lft hr x, rgt hr x)
  invFun q := ⟨Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_Gamma : Nat.card (Gamma hr) = p * d ^ 2 := by
  rw [Nat.card_congr toProd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

instance : Finite (Gamma hr) := Finite.of_equiv _ toProd.symm

end Group

/-! ## The representations `W`, `W*` and `V = W ⊕ W*` -/

section Rep

variable {p d : ℕ} [Fact p.Prime] [NeZero d] {r0 : (ZMod p)ˣ}
variable (hr : orderOf r0 = d) {K : Type*} [Field K]

/-- The matrix of `a^i b^j` on `W = K^{ℤ/d}`: entry `(r, c)` is `ζ^{i r₀^r} ξ^j` when
`c = r + j (mod d)` and `0` otherwise. -/
def rhoWfun (ζ ξ : K) (x : Gamma hr) : Matrix (ZMod d) (ZMod d) K :=
  Matrix.of fun r c =>
    if c = r + ((rgt hr x).val : ZMod d) then
      ζ ^ (lft hr x * (r0 : ZMod p) ^ r.val).val * ξ ^ (rgt hr x).val
    else 0

variable {hr}

lemma rhoWfun_apply (ζ ξ : K) (x : Gamma hr) (r c : ZMod d) :
    rhoWfun hr ζ ξ x r c =
      if c = r + ((rgt hr x).val : ZMod d) then
        ζ ^ (lft hr x * (r0 : ZMod p) ^ r.val).val * ξ ^ (rgt hr x).val
      else 0 := rfl

variable (hr)
variable {ζ ξ : K} (hζ : IsPrimitiveRoot ζ p) (hξ : IsPrimitiveRoot ξ (d ^ 2))

/-- The `d`-dimensional representation `ρ_W : Γ_{p,d} → GL_d(K)`. -/
def rhoW (hζ : IsPrimitiveRoot ζ p) (hξ : IsPrimitiveRoot ξ (d ^ 2)) :
    Gamma hr →* Matrix (ZMod d) (ZMod d) K where
  toFun := rhoWfun hr ζ ξ
  map_one' := by
    ext r c
    rw [rhoWfun_apply, lft_one, rgt_one, ZMod.val_zero, Nat.cast_zero, add_zero, zero_mul,
      ZMod.val_zero, pow_zero, pow_zero, mul_one, Matrix.one_apply]
    by_cases h : r = c
    · subst h; simp
    · simp [h, Ne.symm h]
  map_mul' x y := by
    have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
    have hξ1 : ξ ^ (d ^ 2) = 1 := hξ.pow_eq_one
    have hρd := rho_pow_d hr
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (r + ((rgt hr x).val : ZMod d))]
    · rw [rhoWfun_apply, rhoWfun_apply, rhoWfun_apply, if_pos rfl, rgt_mul, castDown_add,
        lft_mul, ← add_assoc]
      split_ifs with h
      · have hs : (r0 : ZMod p) ^ (r + ((rgt hr x).val : ZMod d)).val =
            (r0 : ZMod p) ^ r.val * (r0 : ZMod p) ^ (rgt hr x).val := by
          rw [pow_val_add _ hρd, pow_val_natCast _ hρd]
        have he : (lft hr x + (r0 : ZMod p) ^ (rgt hr x).val * lft hr y) * (r0 : ZMod p) ^ r.val
            = lft hr x * (r0 : ZMod p) ^ r.val +
              lft hr y * ((r0 : ZMod p) ^ r.val * (r0 : ZMod p) ^ (rgt hr x).val) := by ring
        rw [hs, he, pow_val_add ζ hζ1, pow_val_add ξ hξ1]
        ring
      · rw [mul_zero]
    · intro s _ hs
      rw [rhoWfun_apply, if_neg hs, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

variable {hr hζ hξ}

lemma rhoW_apply (x : Gamma hr) (r c : ZMod d) :
    rhoW hr hζ hξ x r c =
      if c = r + ((rgt hr x).val : ZMod d) then
        ζ ^ (lft hr x * (r0 : ZMod p) ^ r.val).val * ξ ^ (rgt hr x).val
      else 0 := rfl

variable (hr hζ hξ)

/-- The dual representation `ρ_{W*}(g) = ρ_W(g⁻¹)ᵀ`. -/
def rhoWdual (hζ : IsPrimitiveRoot ζ p) (hξ : IsPrimitiveRoot ξ (d ^ 2)) :
    Gamma hr →* Matrix (ZMod d) (ZMod d) K where
  toFun x := (rhoW hr hζ hξ x⁻¹)ᵀ
  map_one' := by simp
  map_mul' x y := by rw [mul_inv_rev, map_mul, Matrix.transpose_mul]

/-- The symplectic representation `ρ_V = ρ_W ⊕ ρ_{W*}` on `V = W ⊕ W*`. -/
def rhoV (hζ : IsPrimitiveRoot ζ p) (hξ : IsPrimitiveRoot ξ (d ^ 2)) :
    Gamma hr →* Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K where
  toFun x := Matrix.fromBlocks (rhoW hr hζ hξ x) 0 0 (rhoWdual hr hζ hξ x)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' x y := by simp [Matrix.fromBlocks_multiply]

variable (d K)

/-- The canonical symplectic form `ω((w₁,ξ₁),(w₂,ξ₂)) = ξ₂(w₁) - ξ₁(w₂)` on `V = W ⊕ W*`. -/
def omegaForm : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K := Matrix.fromBlocks 0 1 (-1) 0

/-- The bilinear form polarizing the quadratic Hamiltonian `h(w, ξ) = ⟨ξ, w⟩`. -/
def hForm : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K := Matrix.fromBlocks 0 1 1 0

/-- The torus `T̃(t) = diag(t·I_W, t⁻¹·I_{W*})`. -/
def Ttilde (t : K) : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K :=
  Matrix.diagonal (Sum.elim (fun _ => t) (fun _ => t⁻¹))

variable {d K hr hζ hξ}

lemma rhoWdual_apply (x : Gamma hr) : rhoWdual hr hζ hξ x = (rhoW hr hζ hξ x⁻¹)ᵀ := rfl

lemma rhoV_apply (x : Gamma hr) :
    rhoV hr hζ hξ x = Matrix.fromBlocks (rhoW hr hζ hξ x) 0 0 (rhoWdual hr hζ hξ x) := rfl

omit [NeZero d] in
lemma Ttilde_eq (t : K) :
    Ttilde d K t = Matrix.fromBlocks (t • (1 : Matrix (ZMod d) (ZMod d) K)) 0 0 (t⁻¹ • 1) := by
  rw [Ttilde, ← Matrix.fromBlocks_diagonal]
  congr 1 <;> ext i j <;> simp [Matrix.diagonal_apply, Matrix.one_apply]

lemma rhoW_inl (t : ZMod p) :
    rhoW hr hζ hξ (SemidirectProduct.inl (Multiplicative.ofAdd t)) =
      Matrix.diagonal (fun r => ζ ^ (t * (r0 : ZMod p) ^ r.val).val) := by
  ext r c
  rw [rhoW_apply, lft_inl, rgt_inl, toAdd_ofAdd, ZMod.val_zero, Nat.cast_zero, add_zero,
    pow_zero, mul_one, Matrix.diagonal_apply]
  by_cases h : r = c
  · subst h; simp
  · simp [h, Ne.symm h]

lemma rhoW_inr_apply (s : ZMod (d ^ 2)) (r c : ZMod d) :
    rhoW hr hζ hξ (SemidirectProduct.inr (Multiplicative.ofAdd s)) r c =
      if c = r + (s.val : ZMod d) then ξ ^ s.val else 0 := by
  rw [rhoW_apply, lft_inr, rgt_inr, toAdd_ofAdd, zero_mul, ZMod.val_zero, pow_zero, one_mul]

lemma rhoW_inr_mul (s : ZMod (d ^ 2)) (X : Matrix (ZMod d) (ZMod d) K) (r c : ZMod d) :
    (rhoW hr hζ hξ (SemidirectProduct.inr (Multiplicative.ofAdd s)) * X) r c =
      ξ ^ s.val * X (r + (s.val : ZMod d)) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (r + (s.val : ZMod d))]
  · rw [rhoW_inr_apply, if_pos rfl]
  · intro b _ hb
    rw [rhoW_inr_apply, if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_rhoW_inr (s : ZMod (d ^ 2)) (X : Matrix (ZMod d) (ZMod d) K) (r c : ZMod d) :
    (X * rhoW hr hζ hξ (SemidirectProduct.inr (Multiplicative.ofAdd s))) r c =
      X r (c - (s.val : ZMod d)) * ξ ^ s.val := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c - (s.val : ZMod d))]
  · rw [rhoW_inr_apply, if_pos (sub_add_cancel _ _).symm]
  · intro b _ hb
    rw [rhoW_inr_apply, if_neg (fun h => hb (by rw [h, add_sub_cancel_right])), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rhoW_inr_single (s : ZMod (d ^ 2)) (k : ZMod d) :
    rhoW hr hζ hξ (SemidirectProduct.inr (Multiplicative.ofAdd s)) *ᵥ Pi.single k 1 =
      ξ ^ s.val • Pi.single (k - (s.val : ZMod d)) 1 := by
  rw [mulVec_single_one']
  ext r
  rw [rhoW_inr_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : k = r + (s.val : ZMod d)
  · rw [if_pos h, if_pos (by rw [h, add_sub_cancel_right]), mul_one]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, sub_add_cancel])), mul_zero]

/-- `ρ_W(z) = ω·I` with `ω = ξ^d` a primitive `d`-th root of unity. -/
lemma rhoW_gz : rhoW hr hζ hξ (gz hr) = (ξ ^ d) • (1 : Matrix (ZMod d) (ZMod d) K) := by
  ext r c
  rw [rhoW_apply, lft_gz, rgt_gz, castDown_natCast, ZMod.natCast_self, add_zero, zero_mul,
    ZMod.val_zero, pow_zero, one_mul, pow_val_natCast ξ hξ.pow_eq_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : r = c
  · subst h; simp
  · simp [h, Ne.symm h]

lemma omega_ne_zero (hξ : IsPrimitiveRoot ξ (d ^ 2)) : ξ ^ d ≠ 0 :=
  pow_ne_zero _ (hξ.ne_zero (pow_ne_zero 2 (NeZero.ne d)))

lemma omega_sq_ne_one (hξ : IsPrimitiveRoot ξ (d ^ 2)) (hd : 3 ≤ d) : (ξ ^ d) ^ 2 ≠ 1 := by
  have hdpos : d ≠ 0 := NeZero.ne d
  have hω : IsPrimitiveRoot (ξ ^ d) d := by
    have h := hξ.pow_of_dvd hdpos (dvd_pow_self d two_ne_zero)
    have hdd : d ^ 2 / d = d := by rw [sq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hdpos)]
    rwa [hdd] at h
  intro h
  have := Nat.le_of_dvd two_pos ((hω.pow_eq_one_iff_dvd 2).mp h)
  omega

lemma omega_ne_inv (hξ : IsPrimitiveRoot ξ (d ^ 2)) (hd : 3 ≤ d) : ξ ^ d ≠ (ξ ^ d)⁻¹ := by
  intro h
  apply omega_sq_ne_one hξ hd
  rw [sq]
  nth_rewrite 2 [h]
  exact mul_inv_cancel₀ (omega_ne_zero hξ)

lemma rhoW_gz_inv :
    rhoW hr hζ hξ (gz hr)⁻¹ = (ξ ^ d)⁻¹ • (1 : Matrix (ZMod d) (ZMod d) K) := by
  have h := map_mul (rhoW hr hζ hξ) (gz hr)⁻¹ (gz hr)
  rw [inv_mul_cancel, map_one, rhoW_gz, Matrix.mul_smul, Matrix.mul_one] at h
  calc rhoW hr hζ hξ (gz hr)⁻¹ = (ξ ^ d)⁻¹ • ((ξ ^ d) • rhoW hr hζ hξ (gz hr)⁻¹) := by
        rw [smul_smul, inv_mul_cancel₀ (omega_ne_zero hξ), one_smul]
    _ = (ξ ^ d)⁻¹ • 1 := by rw [← h]

lemma rhoWdual_gz :
    rhoWdual hr hζ hξ (gz hr) = (ξ ^ d)⁻¹ • (1 : Matrix (ZMod d) (ZMod d) K) := by
  rw [rhoWdual_apply, rhoW_gz_inv, Matrix.transpose_smul, Matrix.transpose_one]

/-- `ρ_V(z) = T̃(ω)`: the center of `Γ_{p,d}` lies in the torus `T̃`. -/
lemma rhoV_gz : rhoV hr hζ hξ (gz hr) = Ttilde d K (ξ ^ d) := by
  rw [rhoV_apply, rhoW_gz, rhoWdual_gz, Ttilde_eq]

lemma smul_cancel {n : Type*} [Fintype n] {a b : K} (hab : a ≠ b) {M : Matrix n n K}
    (h : a • M = b • M) : M = 0 := by
  have h2 : (a - b) • M = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

/-! ### Faithfulness and irreducibility of `W` -/

lemma rhoW_eq_one (hd : 2 ≤ d) {x : Gamma hr} (h : rhoW hr hζ hξ x = 1) : x = 1 := by
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (pow_ne_zero 2 (NeZero.ne d))
  have e0 := congrFun (congrFun h 0) 0
  rw [rhoW_apply, Matrix.one_apply_eq] at e0
  have hj : ((rgt hr x).val : ZMod d) = 0 := by
    by_contra hj
    rw [if_neg (by rw [zero_add]; exact Ne.symm hj)] at e0
    exact zero_ne_one e0
  have e1 := congrFun (congrFun h 1) 1
  rw [rhoW_apply, Matrix.one_apply_eq, hj, add_zero, if_pos rfl] at e1
  rw [hj, add_zero, if_pos rfl] at e0
  have hv1 : (1 : ZMod d).val = 1 := by
    have h1 : ((1 : ℕ) : ZMod d) = 1 := Nat.cast_one
    rw [← h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hv1, pow_one] at e1
  rw [ZMod.val_zero, pow_zero, mul_one] at e0
  have hξv : ξ ^ (rgt hr x).val ≠ 0 := pow_ne_zero _ hξ0
  have hζeq : ζ ^ (lft hr x).val = ζ ^ (lft hr x * (r0 : ZMod p)).val :=
    mul_right_cancel₀ hξv (e0.trans e1.symm)
  have hval := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hζeq
  have hl : lft hr x * ((r0 : ZMod p) - 1) = 0 := by
    have := ZMod.val_injective p hval
    linear_combination -this
  have hl0 : lft hr x = 0 :=
    (mul_eq_zero.mp hl).resolve_right (sub_ne_zero.mpr (rho_ne_one hr hd))
  rw [hl0, ZMod.val_zero, pow_zero, one_mul] at e0
  have hd2 := (hξ.pow_eq_one_iff_dvd _).mp e0
  have hr0 : (rgt hr x).val = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (ZMod.val_lt _)
  exact ext' (by rw [hl0, lft_one]) (by rw [(ZMod.val_eq_zero _).mp hr0, rgt_one])

/-- `ρ_W` is faithful. -/
theorem rhoW_injective (hd : 2 ≤ d) : Function.Injective (rhoW hr hζ hξ) := by
  intro x y h
  have h1 : rhoW hr hζ hξ (x * y⁻¹) = 1 := by
    rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.mp (rhoW_eq_one hd h1)

/-- `ρ_V` is faithful. -/
theorem rhoV_injective (hd : 2 ≤ d) : Function.Injective (rhoV hr hζ hξ) := by
  intro x y h
  apply rhoW_injective (hr := hr) (hζ := hζ) (hξ := hξ) hd
  have := congrArg Matrix.toBlocks₁₁ h
  rwa [rhoV_apply, rhoV_apply, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₁] at this

lemma sum_pow_val_mul_eq_zero (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) (hc : c ≠ 0) :
    ∑ t : ZMod p, ζ ^ (t * c).val = 0 := by
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have hshift : (∑ t : ZMod p, ζ ^ (t * c).val) * ζ ^ c.val = ∑ t : ZMod p, ζ ^ (t * c).val := by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun t => by
      show _ = ζ ^ ((t + 1) * c).val
      rw [add_mul, one_mul, pow_val_add ζ hζ1])
  have hne : ζ ^ c.val ≠ 1 := by
    intro h
    rw [hζ.pow_eq_one_iff_dvd] at h
    exact hc ((ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt c)))
  have h0 : (∑ t : ZMod p, ζ ^ (t * c).val) * (ζ ^ c.val - 1) = 0 := by
    rw [mul_sub, mul_one, hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)

/-- `ρ_W` is irreducible: every `Γ`-stable subspace of `W` is `0` or `W`. The averaging
operator `Σ_t ζ^{-t r₀^k} ρ_W(a^t)` projects onto the line `K e_k`, and `ρ_W(b)` permutes the
coordinate lines transitively. -/
theorem rhoW_irreducible (U : Submodule K (ZMod d → K))
    (hU : ∀ g : Gamma hr, ∀ v ∈ U, rhoW hr hζ hξ g *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff U).mp hbot
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    exact hv0 (funext fun k => by_contra fun hk => h ⟨k, hk⟩)
  have := hζ.neZero'
  have hp0 : (p : K) ≠ 0 := NeZero.ne _
  have hproj : (∑ t : ZMod p, ζ ^ (-(t * (r0 : ZMod p) ^ k.val)).val •
      (rhoW hr hζ hξ (SemidirectProduct.inl (Multiplicative.ofAdd t)) *ᵥ v)) =
      ((p : K) * v k) • Pi.single k 1 := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, rhoW_inl, Matrix.mulVec_diagonal]
    have hterm : ∀ t : ZMod p, ζ ^ (-(t * (r0 : ZMod p) ^ k.val)).val *
        (ζ ^ (t * (r0 : ZMod p) ^ j.val).val * v j) =
        ζ ^ (t * ((r0 : ZMod p) ^ j.val - (r0 : ZMod p) ^ k.val)).val * v j := by
      intro t
      rw [← mul_assoc, ← pow_val_add ζ hζ1]
      congr 3
      ring
    simp only [hterm, ← Finset.sum_mul]
    by_cases hjk : j = k
    · subst hjk
      simp [Finset.card_univ, ZMod.card]
    · have hc : (r0 : ZMod p) ^ j.val - (r0 : ZMod p) ^ k.val ≠ 0 :=
        sub_ne_zero.mpr (fun e => hjk (rho_pow_inj hr e))
      rw [sum_pow_val_mul_eq_zero hζ _ hc, zero_mul, Pi.single_eq_of_ne hjk, mul_zero]
  have hek : Pi.single k (1 : K) ∈ U := by
    have hmem : ((p : K) * v k) • Pi.single k (1 : K) ∈ U := by
      rw [← hproj]
      exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (hU _ v hv))
    have hne : (p : K) * v k ≠ 0 := mul_ne_zero hp0 hk
    have h2 := Submodule.smul_mem U ((p : K) * v k)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  have hall : ∀ m, Pi.single m (1 : K) ∈ U := by
    intro m
    have h1 := hU (SemidirectProduct.inr (Multiplicative.ofAdd (((k - m).val : ℕ) : ZMod (d ^ 2))))
      _ hek
    rw [rhoW_inr_single, castDown_natCast, ZMod.natCast_zmod_val, sub_sub_cancel] at h1
    have hξs : ξ ^ ((((k - m).val : ℕ) : ZMod (d ^ 2))).val ≠ 0 :=
      pow_ne_zero _ (hξ.ne_zero (pow_ne_zero 2 (NeZero.ne d)))
    have h2 := Submodule.smul_mem U (ξ ^ ((((k - m).val : ℕ) : ZMod (d ^ 2))).val)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hξs, one_smul] at h2
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ m, w m • Pi.single m (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (hall m))

/-- Schur's lemma for `W`: the commutant of `ρ_W(Γ)` is `K · I`. -/
theorem commutant_W (X : Matrix (ZMod d) (ZMod d) K)
    (hX : ∀ g : Gamma hr, rhoW hr hζ hξ g * X = X * rhoW hr hζ hξ g) : ∃ c : K, X = c • 1 := by
  have hoff : ∀ r c, r ≠ c → X r c = 0 := by
    intro r c hrc
    have h := congrFun (congrFun (hX (ga hr)) r) c
    rw [ga, rhoW_inl, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hne : ζ ^ (1 * (r0 : ZMod p) ^ r.val).val ≠ ζ ^ (1 * (r0 : ZMod p) ^ c.val).val := by
      intro e
      apply hrc
      have hv := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e
      have := ZMod.val_injective p hv
      rw [one_mul, one_mul] at this
      exact rho_pow_inj hr this
    have h0 : X r c * (ζ ^ (1 * (r0 : ZMod p) ^ r.val).val -
        ζ ^ (1 * (r0 : ZMod p) ^ c.val).val) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)
  have hξ1 : ξ ^ (1 : ZMod (d ^ 2)).val ≠ 0 :=
    pow_ne_zero _ (hξ.ne_zero (pow_ne_zero 2 (NeZero.ne d)))
  have hstep : ∀ r, X (r + 1) (r + 1) = X r r := by
    intro r
    have h := congrFun (congrFun (hX (gb hr)) r) (r + 1)
    rw [gb, rhoW_inr_mul, mul_rhoW_inr, castDown_one, add_sub_cancel_right, mul_comm] at h
    exact mul_right_cancel₀ hξ1 h
  have hdiag : ∀ n : ℕ, X (n : ZMod d) (n : ZMod d) = X 0 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  refine ⟨X 0 0, ?_⟩
  ext r c
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : r = c
  · subst h
    rw [if_pos rfl, mul_one, ← ZMod.natCast_zmod_val r, hdiag]
  · rw [if_neg h, mul_zero, hoff r c h]

/-! ### The obstruction -/

/-- **Theorem 2, representation part.** For `d ≥ 3` and every automorphism `α` of `Γ_{p,d}`,
there is no nonzero `Γ`-equivariant map `W* → W^α`; in particular `W^α ≇ W*`. -/
theorem no_aut_twist_dual (hd : 3 ≤ d) (α : MulAut (Gamma hr)) (M : Matrix (ZMod d) (ZMod d) K)
    (hM : ∀ g, rhoW hr hζ hξ (α g) * M = M * rhoWdual hr hζ hξ g) : M = 0 := by
  have h := hM (gz hr)
  rw [aut_fixes_z hd, rhoW_gz, rhoWdual_gz, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at h
  exact smul_cancel (omega_ne_inv hξ hd) h

/-- `W^α ≇ W*` for every `α ∈ Aut(Γ_{p,d})`, `d ≥ 3`. -/
theorem not_twist_iso_dual (hd : 3 ≤ d) :
    ¬ ∃ (α : MulAut (Gamma hr)) (M : Matrix (ZMod d) (ZMod d) K),
      M ≠ 0 ∧ ∀ g, rhoW hr hζ hξ (α g) * M = M * rhoWdual hr hζ hξ g := by
  rintro ⟨α, M, hM0, hM⟩
  exact hM0 (no_aut_twist_dual hd α M hM)

/-- `W` is not self-dual for `d ≥ 3`. -/
theorem not_self_dual (hd : 3 ≤ d) :
    ¬ ∃ M : Matrix (ZMod d) (ZMod d) K, M ≠ 0 ∧ ∀ g, rhoW hr hζ hξ g * M = M * rhoWdual hr hζ hξ g := by
  rintro ⟨M, hM0, hM⟩
  exact hM0 (no_aut_twist_dual hd (MulEquiv.refl _) M (fun g => hM g))

/-! ### Linear algebra of `V = W ⊕ W*` -/

lemma rhoW_transpose_mul_dual (g : Gamma hr) :
    (rhoW hr hζ hξ g)ᵀ * rhoWdual hr hζ hξ g = 1 := by
  rw [rhoWdual_apply, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one,
    Matrix.transpose_one]

lemma rhoW_mul_dual_transpose (g : Gamma hr) :
    rhoW hr hζ hξ g * (rhoWdual hr hζ hξ g)ᵀ = 1 := by
  rw [rhoWdual_apply, Matrix.transpose_transpose, ← map_mul, mul_inv_cancel, map_one]

lemma dual_transpose_mul_rhoW (g : Gamma hr) :
    (rhoWdual hr hζ hξ g)ᵀ * rhoW hr hζ hξ g = 1 := by
  rw [rhoWdual_apply, Matrix.transpose_transpose, ← map_mul, inv_mul_cancel, map_one]

lemma dual_mul_rhoW_transpose (g : Gamma hr) :
    rhoWdual hr hζ hξ g * (rhoW hr hζ hξ g)ᵀ = 1 := by
  rw [rhoWdual_apply, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one,
    Matrix.transpose_one]

/-- `ρ_V` preserves the canonical symplectic form `ω`. -/
theorem rhoV_symplectic (g : Gamma hr) :
    (rhoV hr hζ hξ g)ᵀ * omegaForm d K * rhoV hr hζ hξ g = omegaForm d K := by
  rw [rhoV_apply, omegaForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [rhoW_transpose_mul_dual, dual_transpose_mul_rhoW]

/-- `ρ_V(Γ)` lies in Mathlib's symplectic group `Sp(V)`. -/
theorem rhoV_mem_symplecticGroup (g : Gamma hr) :
    rhoV hr hζ hξ g ∈ Matrix.symplecticGroup (ZMod d) K := by
  rw [SymplecticGroup.mem_iff, rhoV_apply, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [rhoW_mul_dual_transpose, dual_mul_rhoW_transpose]

/-- `ρ_V(Γ)` contains no pseudoreflections: for `g ≠ 1`, `ρ_V(g) - I` has rank at least `2`,
so the fixed space of `ρ_V(g)` has codimension at least `2`. -/
theorem rhoV_no_pseudoreflection (hd : 2 ≤ d) (g : Gamma hr) (hg : g ≠ 1) :
    2 ≤ (rhoV hr hζ hξ g - 1).rank := by
  have hW : rhoW hr hζ hξ g ≠ 1 := fun h => hg (rhoW_eq_one hd h)
  have hWd : rhoWdual hr hζ hξ g ≠ 1 := by
    intro h
    apply hg
    have h1 : rhoW hr hζ hξ g⁻¹ = 1 := by
      have := congrArg Matrix.transpose h
      rwa [rhoWdual_apply, Matrix.transpose_transpose, Matrix.transpose_one] at this
    exact inv_eq_one.mp (rhoW_eq_one hd h1)
  obtain ⟨r, c, hrc⟩ : ∃ r c, (rhoW hr hζ hξ g - 1) r c ≠ 0 := by
    by_contra h
    exact hW (sub_eq_zero.mp (Matrix.ext fun r c => by_contra fun hrc => h ⟨r, c, hrc⟩))
  obtain ⟨r', c', hrc'⟩ : ∃ r c, (rhoWdual hr hζ hξ g - 1) r c ≠ 0 := by
    by_contra h
    exact hWd (sub_eq_zero.mp (Matrix.ext fun r c => by_contra fun hrc => h ⟨r, c, hrc⟩))
  have hM1 : ∀ i j, (rhoV hr hζ hξ g - 1) (Sum.inl i) (Sum.inl j) = (rhoW hr hζ hξ g - 1) i j := by
    intro i j; simp [rhoV_apply, Matrix.one_apply]
  have hM2 : ∀ i j, (rhoV hr hζ hξ g - 1) (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j; simp [rhoV_apply]
  have hM3 : ∀ i j, (rhoV hr hζ hξ g - 1) (Sum.inl i) (Sum.inr j) = 0 := by
    intro i j; simp [rhoV_apply]
  have hM4 : ∀ i j, (rhoV hr hζ hξ g - 1) (Sum.inr i) (Sum.inr j) =
      (rhoWdual hr hζ hξ g - 1) i j := by
    intro i j; simp [rhoV_apply, Matrix.one_apply]
  set M := rhoV hr hζ hξ g - 1 with hMdef
  let v : Fin 2 → (ZMod d ⊕ ZMod d → K) := ![fun i => M i (Sum.inl c), fun i => M i (Sum.inr c')]
  have hli : LinearIndependent K v := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 := congrFun hst (Sum.inl r)
    have e2 := congrFun hst (Sum.inr r')
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
    rw [hM1, hM3, mul_zero, add_zero] at e1
    rw [hM2, hM4, mul_zero, zero_add] at e2
    exact ⟨(mul_eq_zero.mp e1).resolve_right hrc, (mul_eq_zero.mp e2).resolve_right hrc'⟩
  have hspan : Submodule.span K (Set.range v) ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨Pi.single (Sum.inl c) 1, by rw [Matrix.mulVecLin_apply, mulVec_single_one']; rfl⟩
    · exact ⟨Pi.single (Sum.inr c') 1, by rw [Matrix.mulVecLin_apply, mulVec_single_one']; rfl⟩
  calc 2 = Module.finrank K (Submodule.span K (Set.range v)) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ Module.finrank K (LinearMap.range M.mulVecLin) := Submodule.finrank_mono hspan
    _ = M.rank := rfl

/-- `End_Γ(V) = {diag(λ·I_W, μ·I_{W*})}` (for `d ≥ 3`). -/
theorem commutant_V (hd : 3 ≤ d) (X : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K)
    (hX : ∀ g : Gamma hr, rhoV hr hζ hξ g * X = X * rhoV hr hζ hξ g) :
    ∃ a b : K, X = Matrix.fromBlocks (a • 1) 0 0 (b • 1) := by
  rw [← Matrix.fromBlocks_toBlocks X] at hX ⊢
  have hblk : ∀ g : Gamma hr,
      rhoW hr hζ hξ g * X.toBlocks₁₁ = X.toBlocks₁₁ * rhoW hr hζ hξ g ∧
      rhoW hr hζ hξ g * X.toBlocks₁₂ = X.toBlocks₁₂ * rhoWdual hr hζ hξ g ∧
      rhoWdual hr hζ hξ g * X.toBlocks₂₁ = X.toBlocks₂₁ * rhoW hr hζ hξ g ∧
      rhoWdual hr hζ hξ g * X.toBlocks₂₂ = X.toBlocks₂₂ * rhoWdual hr hζ hξ g := by
    intro g
    have h := hX g
    rw [rhoV_apply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h
    exact Matrix.fromBlocks_inj.mp h
  obtain ⟨a, ha⟩ := commutant_W X.toBlocks₁₁ (fun g => (hblk g).1)
  obtain ⟨b, hb⟩ := commutant_W (X.toBlocks₂₂)ᵀ (fun g => by
    have h := congrArg Matrix.transpose (hblk g⁻¹).2.2.2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, rhoWdual_apply, Matrix.transpose_transpose,
      inv_inv] at h
    exact h.symm)
  have h12 : X.toBlocks₁₂ = 0 := by
    have h := (hblk (gz hr)).2.1
    rw [rhoW_gz, rhoWdual_gz, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h
    exact smul_cancel (omega_ne_inv hξ hd) h
  have h21 : X.toBlocks₂₁ = 0 := by
    have h := (hblk (gz hr)).2.2.1
    rw [rhoW_gz, rhoWdual_gz, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h
    exact smul_cancel (fun e => omega_ne_inv hξ hd e.symm) h
  refine ⟨a, b, ?_⟩
  rw [ha, h12, h21]
  have hb' : X.toBlocks₂₂ = b • 1 := by
    rw [← Matrix.transpose_transpose X.toBlocks₂₂, hb, Matrix.transpose_smul, Matrix.transpose_one]
  rw [hb']

lemma Ttilde_symplectic {t : K} (ht : t ≠ 0) :
    (Ttilde d K t)ᵀ * omegaForm d K * Ttilde d K t = omegaForm d K := by
  rw [Ttilde_eq, omegaForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [smul_smul, inv_mul_cancel₀ ht, mul_inv_cancel₀ ht]

lemma Ttilde_commutes (t : K) (g : Gamma hr) :
    Ttilde d K t * rhoV hr hζ hξ g = rhoV hr hζ hξ g * Ttilde d K t := by
  rw [Ttilde_eq, rhoV_apply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- `Z_{Sp(V)}(Γ) = T̃`: the elements of `Sp(V)` commuting with `ρ_V(Γ)` are exactly the
`T̃(t)`, `t ≠ 0` (for `d ≥ 3`). -/
theorem centralizer_symplectic (hd : 3 ≤ d) (X : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K) :
    ((∀ g : Gamma hr, rhoV hr hζ hξ g * X = X * rhoV hr hζ hξ g) ∧
      Xᵀ * omegaForm d K * X = omegaForm d K) ↔ ∃ t : K, t ≠ 0 ∧ X = Ttilde d K t := by
  constructor
  · rintro ⟨hX, hsp⟩
    obtain ⟨a, b, rfl⟩ := commutant_V hd X hX
    rw [omegaForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hsp
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] at hsp
    have h12 := (Matrix.fromBlocks_inj.mp hsp).2.1
    have hab : a * b = 1 := by
      have := congrFun (congrFun h12 0) 0
      simpa [smul_smul, mul_comm] using this
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
    refine ⟨a, ha, ?_⟩
    rw [Ttilde_eq, eq_inv_of_mul_eq_one_right hab]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun g => (Ttilde_commutes t g).symm, Ttilde_symplectic ht⟩

/-- `Γ`-invariant bilinear forms on `V` are spanned by the two off-diagonal pairings
(for `d ≥ 3`). -/
theorem invariant_forms (hd : 3 ≤ d) (Q : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K)
    (hQ : ∀ g : Gamma hr, (rhoV hr hζ hξ g)ᵀ * Q * rhoV hr hζ hξ g = Q) :
    ∃ a b : K, Q = Matrix.fromBlocks 0 (a • 1) (b • 1) 0 := by
  rw [← Matrix.fromBlocks_toBlocks Q] at hQ ⊢
  have hblk : ∀ g : Gamma hr,
      (rhoW hr hζ hξ g)ᵀ * Q.toBlocks₁₁ * rhoW hr hζ hξ g = Q.toBlocks₁₁ ∧
      (rhoW hr hζ hξ g)ᵀ * Q.toBlocks₁₂ * rhoWdual hr hζ hξ g = Q.toBlocks₁₂ ∧
      (rhoWdual hr hζ hξ g)ᵀ * Q.toBlocks₂₁ * rhoW hr hζ hξ g = Q.toBlocks₂₁ ∧
      (rhoWdual hr hζ hξ g)ᵀ * Q.toBlocks₂₂ * rhoWdual hr hζ hξ g = Q.toBlocks₂₂ := by
    intro g
    have h := hQ g
    rw [rhoV_apply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at h
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero] at h
    exact Matrix.fromBlocks_inj.mp h
  have hω2 := omega_sq_ne_one hξ hd
  have hω0 := omega_ne_zero hξ (d := d)
  have h11 : Q.toBlocks₁₁ = 0 := by
    have h := (hblk (gz hr)).1
    rw [rhoW_gz, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h
    apply smul_cancel (a := ξ ^ d * ξ ^ d) (b := 1) (by rw [← sq]; exact hω2)
    rw [h, one_smul]
  have h22 : Q.toBlocks₂₂ = 0 := by
    have h := (hblk (gz hr)).2.2.2
    rw [rhoWdual_gz, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h
    apply smul_cancel (a := (ξ ^ d)⁻¹ * (ξ ^ d)⁻¹) (b := 1) _
    · rw [h, one_smul]
    · rw [← mul_inv, ← sq]
      intro e
      exact hω2 (inv_eq_one.mp e)
  obtain ⟨a, ha⟩ := commutant_W (Q.toBlocks₁₂)ᵀ (fun g => by
    have h := congrArg Matrix.transpose (hblk g).2.1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      rhoWdual_apply, Matrix.transpose_transpose] at h
    calc rhoW hr hζ hξ g * (Q.toBlocks₁₂)ᵀ
        = rhoW hr hζ hξ g * (rhoW hr hζ hξ g⁻¹ * ((Q.toBlocks₁₂)ᵀ * rhoW hr hζ hξ g)) := by
          rw [h]
      _ = (Q.toBlocks₁₂)ᵀ * rhoW hr hζ hξ g := by
        rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul])
  obtain ⟨b, hb⟩ := commutant_W Q.toBlocks₂₁ (fun g => by
    have h := (hblk g).2.2.1
    rw [rhoWdual_apply, Matrix.transpose_transpose] at h
    calc rhoW hr hζ hξ g * Q.toBlocks₂₁
        = rhoW hr hζ hξ g * (rhoW hr hζ hξ g⁻¹ * (Q.toBlocks₂₁ * rhoW hr hζ hξ g)) := by
          (try simp only [Matrix.mul_assoc] at h); rw [h]
      _ = Q.toBlocks₂₁ * rhoW hr hζ hξ g := by
        rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul])
  refine ⟨a, b, ?_⟩
  have ha' : Q.toBlocks₁₂ = a • 1 := by
    rw [← Matrix.transpose_transpose Q.toBlocks₁₂, ha, Matrix.transpose_smul, Matrix.transpose_one]
  rw [h11, h22, ha', hb]

/-- `(Sym² V*)^Γ = K · h`: the symmetric `Γ`-invariant bilinear forms on `V` are exactly the
multiples of the form of `h(w, ξ) = ⟨ξ, w⟩` (for `d ≥ 3`). -/
theorem symmetric_invariant_forms (hd : 3 ≤ d)
    (Q : Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K) :
    ((∀ g : Gamma hr, (rhoV hr hζ hξ g)ᵀ * Q * rhoV hr hζ hξ g = Q) ∧ Qᵀ = Q) ↔
      ∃ c : K, Q = c • hForm d K := by
  constructor
  · rintro ⟨hQ, hsym⟩
    obtain ⟨a, b, rfl⟩ := invariant_forms hd Q hQ
    rw [Matrix.fromBlocks_transpose] at hsym
    simp only [Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one] at hsym
    have hab := (Matrix.fromBlocks_inj.mp hsym).2.1
    have hba : b = a := by
      have := congrFun (congrFun hab 0) 0
      simpa using this
    refine ⟨a, ?_⟩
    rw [hba, hForm, Matrix.fromBlocks_smul, smul_zero]
  · rintro ⟨c, rfl⟩
    refine ⟨fun g => ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, hForm, rhoV_apply, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [rhoW_transpose_mul_dual, dual_transpose_mul_rhoW]
    · rw [Matrix.transpose_smul, hForm, Matrix.fromBlocks_transpose]
      simp

/-- Any invertible `A` normalizing `ρ_V(Γ)` induces an automorphism `α` of `Γ` with
`A ρ_V(g) = ρ_V(α g) A`. -/
theorem lift_gives_aut (hd : 2 ≤ d) (A : (Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K)ˣ)
    (hA : ∀ g : Gamma hr, ∃ g', A.val * rhoV hr hζ hξ g = rhoV hr hζ hξ g' * A.val) :
    ∃ α : MulAut (Gamma hr), ∀ g, A.val * rhoV hr hζ hξ g = rhoV hr hζ hξ (α g) * A.val := by
  choose f hf using hA
  have hinj := rhoV_injective (hr := hr) (hζ := hζ) (hξ := hξ) hd
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    apply hinj
    apply (Units.mul_left_inj A).mp
    rw [← hf, map_mul, map_mul, ← mul_assoc, hf x, mul_assoc, hf y, ← mul_assoc]
  have finj : Function.Injective f := by
    intro x y h
    apply hinj
    apply (Units.mul_right_inj A).mp
    rw [hf, hf, h]
  let φ : Gamma hr →* Gamma hr := MonoidHom.mk' f hmul
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp finj
  exact ⟨MulEquiv.ofBijective φ hbij, fun g => hf g⟩

/-- **Theorem 1 + Theorem 2, linear form.** For `d ≥ 3` no invertible linear map of
`V = W ⊕ W*` normalizes `ρ_V(Γ_{p,d})` and inverts the torus `T̃`. -/
theorem no_T_inverting_lift (hd : 3 ≤ d) :
    ¬ ∃ A : (Matrix (ZMod d ⊕ ZMod d) (ZMod d ⊕ ZMod d) K)ˣ,
      (∀ g : Gamma hr, ∃ g', A.val * rhoV hr hζ hξ g = rhoV hr hζ hξ g' * A.val) ∧
      (∀ t : K, t ≠ 0 → A.val * Ttilde d K t = Ttilde d K t⁻¹ * A.val) := by
  rintro ⟨A, hN, hT⟩
  obtain ⟨α, hα⟩ := lift_gives_aut (by omega) A hN
  have hω0 := omega_ne_zero hξ (d := d)
  have hωi := omega_ne_inv hξ hd
  have hT' := hT (ξ ^ d) hω0
  have h11 : ∀ i j, A.val (Sum.inl i) (Sum.inl j) = 0 := by
    intro i j
    have h := congrFun (congrFun hT' (Sum.inl i)) (Sum.inl j)
    rw [Ttilde, Ttilde, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    simp only [Sum.elim_inl] at h
    have h0 : A.val (Sum.inl i) (Sum.inl j) * (ξ ^ d - (ξ ^ d)⁻¹) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hωi)
  let M : Matrix (ZMod d) (ZMod d) K := fun i j => A.val (Sum.inl i) (Sum.inr j)
  have hM : ∀ g, rhoW hr hζ hξ (α g) * M = M * rhoWdual hr hζ hξ g := by
    intro g
    ext r c
    have h := congrFun (congrFun (hα g) (Sum.inl r)) (Sum.inr c)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoV_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, h11, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
      add_zero] at h
    simp only [M]
    exact h.symm
  have hM0 := no_aut_twist_dual hd α M hM
  have hrow : ∀ s, A.val (Sum.inl 0) s = 0 := by
    intro s
    cases s with
    | inl j => exact h11 0 j
    | inr j => exact congrFun (congrFun hM0 0) j
  have hone := congrFun (congrFun A.mul_inv (Sum.inl 0)) (Sum.inl 0)
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hone
  simp [hrow] at hone

/-- For every `α ∈ Aut(Γ_{p,d})`, `d ≥ 3`, the twisted character `χ_W ∘ α` differs from
`conj ∘ χ_W = χ_{W*}` at `z`. -/
theorem char_obstruction {ζc ξc : ℂ} (hζc : IsPrimitiveRoot ζc p) (hξc : IsPrimitiveRoot ξc (d ^ 2))
    (hd : 3 ≤ d) (α : MulAut (Gamma hr)) :
    Matrix.trace (rhoW hr hζc hξc (α (gz hr))) ≠
      starRingEnd ℂ (Matrix.trace (rhoW hr hζc hξc (gz hr))) := by
  rw [aut_fixes_z hd, rhoW_gz, Matrix.trace_smul, Matrix.trace_one, ZMod.card, smul_eq_mul,
    map_mul, map_natCast]
  have hn : ‖ξc ^ d‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := d) (by
      rw [← pow_mul, ← sq]; exact hξc.pow_eq_one) (NeZero.ne d)
  have hconj : starRingEnd ℂ (ξc ^ d) = (ξc ^ d)⁻¹ := by
    have hω0 : ξc ^ d ≠ 0 := omega_ne_zero hξc
    have h1 : ξc ^ d * starRingEnd ℂ (ξc ^ d) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      norm_num
    exact eq_inv_of_mul_eq_one_right h1
  rw [hconj]
  intro h
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact omega_ne_inv hξc hd (mul_left_cancel₀ hd0 (by rw [mul_comm, h, mul_comm]))

/-- Scalars in `ρ_V(Γ)` square to the identity: `ρ_V(g) = c·I` forces `g² = 1`. -/
theorem scalar_sq_eq_one (hd : 2 ≤ d) (g : Gamma hr) (c : K)
    (h : rhoV hr hζ hξ g = c • 1) : g ^ 2 = 1 := by
  have h1 : rhoW hr hζ hξ g = c • 1 := by
    have := congrArg Matrix.toBlocks₁₁ h
    rwa [rhoV_apply, Matrix.toBlocks_fromBlocks₁₁, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.toBlocks_fromBlocks₁₁] at this
  have h2 : rhoWdual hr hζ hξ g = c • 1 := by
    have := congrArg Matrix.toBlocks₂₂ h
    rwa [rhoV_apply, Matrix.toBlocks_fromBlocks₂₂, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.toBlocks_fromBlocks₂₂] at this
  have h3 : rhoW hr hζ hξ g⁻¹ = c • 1 := by
    have := congrArg Matrix.transpose h2
    rwa [rhoWdual_apply, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_one] at this
  have h4 : rhoW hr hζ hξ (g ^ 2) = 1 := by
    have e : rhoW hr hζ hξ g * rhoW hr hζ hξ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [sq g, map_mul, h1]
    rw [h1, h3] at e
    exact e
  exact rhoW_eq_one hd h4

end Rep

/-! ## The minimal counterexamples `Γ_{7,3}` (weight `r = 2`) and `Γ_{5,4}` (weight `r = 1`) -/

section Instances

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `r₀ = 2 ∈ (ℤ/7)ˣ`, of order `3`. -/
def r073 : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

/-- `r₀ = 2 ∈ (ℤ/5)ˣ`, of order `4`. -/
def r054 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

lemma r073_val : ((r073 : (ZMod 7)ˣ) : ZMod 7) = 2 := rfl

lemma r054_val : ((r054 : (ZMod 5)ˣ) : ZMod 5) = 2 := rfl

theorem hr73 : orderOf r073 = 3 := by
  apply orderOf_eq_prime
  · exact Units.ext (by rw [Units.val_pow_eq_pow_val, r073_val, Units.val_one]; decide)
  · intro h
    have := congrArg Units.val h
    rw [r073_val, Units.val_one] at this
    exact absurd this (by decide)

theorem hr54 : orderOf r054 = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by rw [Units.val_pow_eq_pow_val, r054_val, Units.val_one]; decide), ?_⟩
  intro m hm hm0 h
  have := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, r054_val, Units.val_one] at this
  interval_cases m <;> exact absurd this (by decide)

/-- `ζ₇ = e^{2πi/7}`. -/
noncomputable def ζ7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))
/-- `ζ₅ = e^{2πi/5}`. -/
noncomputable def ζ5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
/-- `ξ = e^{2πi/9}`. -/
noncomputable def ξ9 : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((3 ^ 2 : ℕ) : ℂ))
/-- `ξ = e^{2πi/16}`. -/
noncomputable def ξ16 : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((4 ^ 2 : ℕ) : ℂ))

theorem prim_zeta7 : IsPrimitiveRoot ζ7 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
theorem prim_zeta5 : IsPrimitiveRoot ζ5 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
theorem prim_xi9 : IsPrimitiveRoot ξ9 (3 ^ 2) := Complex.isPrimitiveRoot_exp (3 ^ 2) (by norm_num)
theorem prim_xi16 : IsPrimitiveRoot ξ16 (4 ^ 2) := Complex.isPrimitiveRoot_exp (4 ^ 2) (by norm_num)

/-- `|Γ_{7,3}| = 63`, `dim_ℂ V = 6`. -/
theorem gamma73_card : Nat.card (Gamma hr73) = 63 ∧ Fintype.card (ZMod 3 ⊕ ZMod 3) = 6 := by
  rw [card_Gamma]; simp

/-- `|Γ_{5,4}| = 80`, `dim_ℂ V = 8`. -/
theorem gamma54_card : Nat.card (Gamma hr54) = 80 ∧ Fintype.card (ZMod 4 ⊕ ZMod 4) = 8 := by
  rw [card_Gamma]; simp

theorem gamma73_aut_fixes_z (α : MulAut (Gamma hr73)) : α (gz hr73) = gz hr73 :=
  aut_fixes_z (by norm_num) α

theorem gamma54_aut_fixes_z (α : MulAut (Gamma hr54)) : α (gz hr54) = gz hr54 :=
  aut_fixes_z (by norm_num) α

/-- `ρ_W` on `Γ_{7,3}` is faithful, irreducible, and `W^α ≇ W*` for all `α`. -/
theorem gamma73_W :
    Function.Injective (rhoW hr73 prim_zeta7 prim_xi9) ∧
    (∀ U : Submodule ℂ (ZMod 3 → ℂ),
      (∀ g, ∀ v ∈ U, rhoW hr73 prim_zeta7 prim_xi9 g *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ¬ ∃ (α : MulAut (Gamma hr73)) (M : Matrix (ZMod 3) (ZMod 3) ℂ),
      M ≠ 0 ∧ ∀ g, rhoW hr73 prim_zeta7 prim_xi9 (α g) * M = M * rhoWdual hr73 prim_zeta7 prim_xi9 g :=
  ⟨rhoW_injective (by norm_num), rhoW_irreducible, not_twist_iso_dual (by norm_num)⟩

/-- `ρ_W` on `Γ_{5,4}` is faithful, irreducible, and `W^α ≇ W*` for all `α`. -/
theorem gamma54_W :
    Function.Injective (rhoW hr54 prim_zeta5 prim_xi16) ∧
    (∀ U : Submodule ℂ (ZMod 4 → ℂ),
      (∀ g, ∀ v ∈ U, rhoW hr54 prim_zeta5 prim_xi16 g *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ¬ ∃ (α : MulAut (Gamma hr54)) (M : Matrix (ZMod 4) (ZMod 4) ℂ),
      M ≠ 0 ∧ ∀ g, rhoW hr54 prim_zeta5 prim_xi16 (α g) * M = M * rhoWdual hr54 prim_zeta5 prim_xi16 g :=
  ⟨rhoW_injective (by norm_num), rhoW_irreducible, not_twist_iso_dual (by norm_num)⟩

/-- No linear lift for `Γ_{7,3}` (complex dimension 6). -/
theorem gamma73_no_T_inverting_lift :
    ¬ ∃ A : (Matrix (ZMod 3 ⊕ ZMod 3) (ZMod 3 ⊕ ZMod 3) ℂ)ˣ,
      (∀ g, ∃ g', A.val * rhoV hr73 prim_zeta7 prim_xi9 g = rhoV hr73 prim_zeta7 prim_xi9 g' * A.val) ∧
      (∀ t : ℂ, t ≠ 0 → A.val * Ttilde 3 ℂ t = Ttilde 3 ℂ t⁻¹ * A.val) :=
  no_T_inverting_lift (by norm_num)

/-- No linear lift for `Γ_{5,4}` (complex dimension 8). -/
theorem gamma54_no_T_inverting_lift :
    ¬ ∃ A : (Matrix (ZMod 4 ⊕ ZMod 4) (ZMod 4 ⊕ ZMod 4) ℂ)ˣ,
      (∀ g, ∃ g', A.val * rhoV hr54 prim_zeta5 prim_xi16 g = rhoV hr54 prim_zeta5 prim_xi16 g' * A.val) ∧
      (∀ t : ℂ, t ≠ 0 → A.val * Ttilde 4 ℂ t = Ttilde 4 ℂ t⁻¹ * A.val) :=
  no_T_inverting_lift (by norm_num)

lemma sq_coords {p d : ℕ} [Fact p.Prime] [NeZero d] {r0 : (ZMod p)ˣ}
    {hr : orderOf r0 = d} (g : Gamma hr) :
    lft hr (g ^ 2) = lft hr g + (r0 : ZMod p) ^ (rgt hr g).val * lft hr g ∧
      rgt hr (g ^ 2) = rgt hr g + rgt hr g := by
  rw [sq g, lft_mul, rgt_mul]; exact ⟨rfl, rfl⟩

/-- `k = 1` for `Γ_{7,3}`: the only scalar in `ρ_V(Γ_{7,3})` is `I`, so `-I ∉ ρ_V(Γ_{7,3})`
and the symplectic weight is `r = 2`. -/
theorem gamma73_scalars (g : Gamma hr73) (c : ℂ) (h : rhoV hr73 prim_zeta7 prim_xi9 g = c • 1) : g = 1 := by
  have h2 := scalar_sq_eq_one (by norm_num) g c h
  obtain ⟨hl, hr⟩ := sq_coords g
  rw [h2, lft_one] at hl
  rw [h2, rgt_one] at hr
  have hr0 : rgt hr73 g = 0 := by
    have key : ∀ x : ZMod (3 ^ 2), 0 = x + x → x = 0 := by decide
    exact key _ hr
  rw [hr0, ZMod.val_zero, pow_zero, one_mul] at hl
  have hl0 : lft hr73 g = 0 := by
    have key : ∀ x : ZMod 7, 0 = x + x → x = 0 := by decide
    exact key _ hl
  exact ext' (by rw [hl0, lft_one]) (by rw [hr0, rgt_one])

theorem gamma73_neg_one_not_mem (g : Gamma hr73) : rhoV hr73 prim_zeta7 prim_xi9 g ≠ -1 := by
  intro h
  have hg := gamma73_scalars g (-1) (by rw [h, neg_one_smul])
  rw [hg, map_one] at h
  have := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp at this
  norm_num at this

lemma xi16_pow_eight : ξ16 ^ 8 = -1 := by
  have h := prim_xi16.pow_of_dvd (p := 8) (by norm_num) (by norm_num)
  norm_num at h
  exact h.eq_neg_one_of_two_right

/-- `ρ_V(z²) = -I` for `Γ_{5,4}`. -/
theorem gamma54_rhoV_gz_sq : rhoV hr54 prim_zeta5 prim_xi16 (gz hr54 ^ 2) = -1 := by
  rw [map_pow, rhoV_gz, Ttilde, Matrix.diagonal_pow]
  have hω : (ξ16 ^ 4) ^ 2 = -1 := by rw [← pow_mul]; exact xi16_pow_eight
  ext i j
  rw [Matrix.diagonal_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    cases i with
    | inl _ => simp [hω]
    | inr _ => simp [inv_pow, hω]
  · simp [hij]

/-- `k = 2` for `Γ_{5,4}`: `ρ_V(Γ_{5,4}) ∩ ℂ*·I = {I, -I}`, attained exactly at `g = 1` and
`g = z²`; the symplectic weight is `r = 1`. -/
theorem gamma54_scalars :
    {g : Gamma hr54 | ∃ c : ℂ, rhoV hr54 prim_zeta5 prim_xi16 g = c • 1} = {1, gz hr54 ^ 2} ∧
      ({1, gz hr54 ^ 2} : Set (Gamma hr54)).ncard = 2 := by
  have hz2 : gz hr54 ^ 2 ≠ 1 := by
    intro h
    have := congrArg (rgt hr54) h
    rw [(sq_coords _).2, rgt_gz, rgt_one] at this
    exact absurd this (by decide)
  refine ⟨?_, Set.ncard_pair (Ne.symm hz2)⟩
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, h⟩
    have h2 := scalar_sq_eq_one (by norm_num) g c h
    obtain ⟨hl, hr⟩ := sq_coords g
    rw [h2, lft_one] at hl
    rw [h2, rgt_one] at hr
    have hcases : rgt hr54 g = 0 ∨ rgt hr54 g = 8 := by
      have key : ∀ x : ZMod (4 ^ 2), 0 = x + x → x = 0 ∨ x = 8 := by decide
      exact key _ hr
    have hρ : ∀ x : ZMod (4 ^ 2), x = 0 ∨ x = 8 → ((r054 : ZMod 5)) ^ x.val = 1 := by
      rw [r054_val]; decide
    rw [hρ _ hcases, one_mul] at hl
    have hl0 : lft hr54 g = 0 := by
      have key : ∀ x : ZMod 5, 0 = x + x → x = 0 := by decide
      exact key _ hl
    rcases hcases with h0 | h8
    · left; exact ext' (by rw [hl0, lft_one]) (by rw [h0, rgt_one])
    · right
      apply ext'
      · rw [hl0, (sq_coords _).1, lft_gz, mul_zero, add_zero]
      · rw [h8, (sq_coords _).2, rgt_gz]; decide
  · rintro (rfl | rfl)
    · exact ⟨1, by rw [map_one, one_smul]⟩
    · exact ⟨-1, by rw [gamma54_rhoV_gz_sq, neg_one_smul]⟩

end Instances

/-! ## Positive contrast in low dimension -/

section Positive

variable {K : Type*} [Field K]

/-- For abelian `Γ` acting diagonally through characters, inversion `α(g) = g⁻¹` is an
automorphism with `ρ(α g) = ρ_{W*}(g) = ρ(g⁻¹)ᵀ`, so `W^α = W*` exactly. This covers the
Kleinian `A_n` surfaces and every abelian symplectic quotient `(W ⊕ W*)/Γ`. -/
theorem abelian_inversion_twist {G : Type*} [CommGroup G] {n : Type*} [Fintype n] [DecidableEq n]
    (χ : n → G →* Kˣ) (g : G) :
    Matrix.diagonal (fun i => ((χ i (MulEquiv.inv G g) : Kˣ) : K)) =
      (Matrix.diagonal (fun i => ((χ i g⁻¹ : Kˣ) : K)))ᵀ := by
  rw [Matrix.diagonal_transpose]
  rfl

/-- Kleinian `A_n`: the swap `(x, y) ↦ (y, x)` normalizes `{diag(t, t⁻¹)}` and inverts it. -/
theorem kleinian_An_lift (t : K) :
    !![(0 : K), 1; 1, 0] * !![t, 0; 0, t⁻¹] = !![t⁻¹, 0; 0, t] * !![(0 : K), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In dimension 2, `J Bᵀ = A J` for `A ∈ SL₂` with inverse `B`: every representation into
`SL₂(K)` is self-dual (`W* ≅ W` via `J`, with `α = id`). -/
theorem sl2_self_dual (A B : Matrix (Fin 2) (Fin 2) K) (hAB : A * B = 1) (hdet : A.det = 1) :
    !![(0 : K), 1; -1, 0] * Bᵀ = A * !![(0 : K), 1; -1, 0] := by
  have hB : B = A.adjugate := by
    calc B = (A.adjugate * A) * B := by
          rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
      _ = A.adjugate := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
  rw [hB, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Positive

end XuZhuangChevalleyInvolution
