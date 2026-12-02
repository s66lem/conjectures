import Mathlib

/-!
# Kourovka Notebook Problem 14.3 (R. Zh. Aleev)

Problem 14.3 asks whether every central unit of the integral group ring of a finite group is
the product of a central element of the group and a symmetric central unit, where `w` is
symmetric if it is fixed by the canonical antiinvolution `∑ a_g g ↦ ∑ a_g g⁻¹`.

This file gives a negative answer. It constructs

* the group `H` of order `64` with centre `{1, z_H}`, the class `C` of `g_H` (size `4`) and its
  class sum `Cg ∈ ℤ[H]`;
* the group `G1 = C₂₅₇ ⋊ Q₂₅₇` of order `131584` with centre `{1, z}`;
* the central product `Gc = (G1 × H) / ⟨(z, z_H)⟩` of order `4210688`, whose centre is
  `{1, zG}` (`center_iff`);
* explicit `uu = Phi U0 + Phi U1 · Psi Cg` and `vv` in `ℤ[Gc]` with `uu * vv = vv * uu = 1`,
  `uu` central, `star uu = single zG 1 * uu`;

and proves `kourovka_14_3_counterexample`.

## Method

`U0, U1, V0, V1 ∈ ℤ[G1]` lie in the commutative subring spanned by `e k q = w k · qm q`, where
`w 0 = 1`, `w (k+1)` is the sum of the elements `a^r` with `r` in the `k`-th coset of the index-`4`
subgroup of `(ZMod 257)ˣ`, and `qm q` runs over the abelian subgroup `⟨x^16, p0⟩ ≅ C₁₆ × C₂`.
`w k * w k' = ∑ m, N k k' m • w m` (`w_mul`) is checked by counting at one representative per
orbit of the subgroup of fourth powers. Then `E c * E d = E (conv c d)` (`E_mul`), and the identities
`U0 V0 - 4 U1 V1 = 1`, `U0 V1 + U1 V0 = 0` reduce to identities between integer tables on
`Fin 5 × (ZMod 16 × ZMod 2)`, checked by `decide +kernel`.

Mathlib has no `Star` instance on `MonoidAlgebra`; `instStarMonoidAlgebra` defines the canonical
antiinvolution (`star_coeff`: the coefficient of `star f` at `g` is that of `f` at `g⁻¹`).
-/

namespace Kourovka143CentralUnits

open MonoidAlgebra

/-! ## The canonical antiinvolution -/

section Star

variable {M : Type*} [Group M]

/-- The canonical antiinvolution `∑ a_g g ↦ ∑ a_g g⁻¹` of `ℤ[M]`. -/
noncomputable instance instStarMonoidAlgebra : Star (MonoidAlgebra ℤ M) :=
  ⟨fun f => MonoidAlgebra.mapDomain (fun g : M => g⁻¹) f⟩

theorem star_def (f : MonoidAlgebra ℤ M) :
    star f = MonoidAlgebra.mapDomain (fun g : M => g⁻¹) f := rfl

theorem star_coeff (f : MonoidAlgebra ℤ M) (g : M) : (star f).coeff g = f.coeff g⁻¹ := by
  have h := Finsupp.mapDomain_apply (inv_injective (G := M)) f.coeff g⁻¹
  show (Finsupp.mapDomain (fun g : M => g⁻¹) f.coeff) g = f.coeff g⁻¹
  simpa using h

theorem cstar_single (g : M) (r : ℤ) :
    star (single g r : MonoidAlgebra ℤ M) = single g⁻¹ r :=
  mapDomain_single

theorem cstar_add (f f' : MonoidAlgebra ℤ M) : star (f + f') = star f + star f' :=
  mapDomain_add _ _ _

theorem cstar_zero : star (0 : MonoidAlgebra ℤ M) = 0 :=
  mapDomain_zero _

/-- `star` as an additive map. -/
noncomputable def starHom : MonoidAlgebra ℤ M →+ MonoidAlgebra ℤ M where
  toFun := star
  map_zero' := cstar_zero
  map_add' := cstar_add

theorem cstar_mul (f f' : MonoidAlgebra ℤ M) : star (f * f') = star f' * star f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp [cstar_zero]
  | add a b ha hb => rw [add_mul, cstar_add, ha, hb, cstar_add, mul_add]
  | single g r =>
    induction f' using MonoidAlgebra.induction_linear with
    | zero => simp [cstar_zero]
    | add a b ha hb => rw [mul_add, cstar_add, ha, hb, cstar_add, add_mul]
    | single h s =>
      rw [single_mul_single, cstar_single, cstar_single, cstar_single, single_mul_single,
        mul_inv_rev, mul_comm r s]

theorem cstar_one : star (1 : MonoidAlgebra ℤ M) = 1 := by
  rw [one_def, cstar_single, inv_one]

/-- If `w` is central with `star w = w`, then `star (g w) = g⁻² (g w)` (`g ∈ M` arbitrary). -/
theorem star_of_factor (g : M) (w : MonoidAlgebra ℤ M) (hw : w ∈ Subring.center _)
    (hs : star w = w) :
    star (single g 1 * w) = single (g⁻¹ * g⁻¹) 1 * (single g 1 * w) := by
  rw [cstar_mul, hs, cstar_single, ← mul_assoc, single_mul_single, mul_assoc, inv_mul_cancel,
    mul_one, mul_one]
  exact (Subring.mem_center_iff.1 hw _).symm

/-- An element commuting with every `single g 1` commutes with everything. -/
theorem commute_of_single (X : MonoidAlgebra ℤ M) (h : ∀ g : M, Commute X (single g 1))
    (f : MonoidAlgebra ℤ M) : Commute X f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right X
  | add a b ha hb => exact ha.add_right hb
  | single g r =>
    have : (single g r : MonoidAlgebra ℤ M) = r • single g 1 := by
      rw [smul_single', mul_one]
    rw [this]
    exact (h g).smul_right r

theorem mem_center_of_single (X : MonoidAlgebra ℤ M) (h : ∀ g : M, Commute X (single g 1)) :
    X ∈ Subring.center (MonoidAlgebra ℤ M) :=
  Subring.mem_center_iff.2 fun f => (commute_of_single X h f).symm

end Star

/-! ## Lists of group elements in `ℤ[M]` -/

section Lists

variable {M : Type*} [Group M]

theorem single_mul_one_one (g h : M) :
    (single (g * h) (1 : ℤ) : MonoidAlgebra ℤ M) = single g 1 * single h 1 := by
  rw [single_mul_single, mul_one]

theorem single_pow_one (g : M) (n : ℕ) :
    (single (g ^ n) (1 : ℤ) : MonoidAlgebra ℤ M) = single g 1 ^ n := by
  rw [single_pow, one_pow]

/-- `∑_{g ∈ L} g` in `ℤ[M]`. -/
noncomputable def lsum (L : List M) : MonoidAlgebra ℤ M := (L.map fun g => single g (1 : ℤ)).sum

theorem lsum_nil : lsum ([] : List M) = 0 := rfl

theorem lsum_cons (g : M) (L : List M) : lsum (g :: L) = single g 1 + lsum L := by
  simp [lsum]

theorem lsum_append (L L' : List M) : lsum (L ++ L') = lsum L + lsum L' := by
  simp [lsum]

theorem lsum_perm {L L' : List M} (h : L.Perm L') : lsum L = lsum L' :=
  (h.map _).sum_eq

theorem single_mul_lsum (g : M) (L : List M) :
    single g 1 * lsum L = lsum (L.map (g * ·)) := by
  induction L with
  | nil => simp [lsum]
  | cons h L ih => rw [lsum_cons, mul_add, ih, single_mul_single, one_mul, List.map_cons, lsum_cons]

theorem lsum_mul_single (g : M) (L : List M) :
    lsum L * single g 1 = lsum (L.map (· * g)) := by
  induction L with
  | nil => simp [lsum]
  | cons h L ih => rw [lsum_cons, add_mul, ih, single_mul_single, one_mul, List.map_cons, lsum_cons]

theorem lsum_mul_lsum (L L' : List M) :
    lsum L * lsum L' = lsum (L.flatMap fun h => L'.map (h * ·)) := by
  induction L with
  | nil => simp [lsum]
  | cons h L ih =>
    rw [lsum_cons, add_mul, ih, single_mul_lsum, List.flatMap_cons, lsum_append]

theorem cstar_lsum (L : List M) : star (lsum L) = lsum (L.map (·⁻¹)) := by
  induction L with
  | nil => simp [lsum, cstar_zero]
  | cons h L ih => rw [lsum_cons, cstar_add, ih, cstar_single, List.map_cons, lsum_cons]

end Lists

/-! ## Arithmetic helpers -/

/-- `128 t ∈ ZMod 256` for `t ∈ ZMod 2`. -/
def h128 (t : ZMod 2) : ZMod 256 := 128 * (t.val : ZMod 256)

theorem h128_add (a b : ZMod 2) : h128 (a + b) = h128 a + h128 b := by
  revert a b; decide

theorem h128_mul_h128 (a b : ZMod 2) : h128 a * h128 b = 0 := by
  revert a b; decide

theorem h128_zero : h128 0 = 0 := by decide

theorem h128_mul_128 (a : ZMod 2) : h128 a * 128 = 0 := by
  revert a; decide

theorem h128_eq_zero (a : ZMod 2) (h : h128 a = 0) : a = 0 := by
  revert a; decide

theorem h128_mul_cases (a : ZMod 2) (x : ZMod 256) : h128 a * x = 0 ∨ h128 a * x = 128 := by
  revert a x; decide +kernel

theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t; decide

/-- `9 ^ s ∈ ZMod 257`; `9 = 3²` has order `128`. -/
def ep (s : ZMod 256) : ZMod 257 := 9 ^ s.val

theorem nine_pow_256 : (9 : ZMod 257) ^ 256 = 1 := by decide +kernel

theorem ep_add (a b : ZMod 256) : ep (a + b) = ep a * ep b := by
  unfold ep
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 256, pow_add, pow_mul, nine_pow_256,
    one_pow, mul_one]

theorem ep_zero : ep 0 = 1 := by simp [ep]

theorem ep_128 : ep 128 = 1 := by decide +kernel

theorem ep_one : ep 1 = 9 := by decide +kernel

theorem ep_h128_mul (a : ZMod 2) (x : ZMod 256) : ep (h128 a * x) = 1 := by
  rcases h128_mul_cases a x with h | h <;> rw [h]
  · exact ep_zero
  · exact ep_128

theorem ep_h128 (a : ZMod 2) : ep (h128 a) = 1 := by
  simpa using ep_h128_mul a 1

theorem ep_eq_one (s : ZMod 256) (h : ep s = 1) : s = 0 ∨ s = 128 := by
  revert s; decide +kernel

theorem eq_nine_mul (r : ZMod 257) (h : r = 9 * r) : r = 0 := by
  revert r; decide +kernel

/-! ## The group `G1 = C₂₅₇ ⋊ Q₂₅₇`

`⟨r, s, t⟩` stands for `a^r x^s p0^t`, with `x a x⁻¹ = a⁹`, `p0 a = a p0`, `x^256 = 1`,
`p0² = x^128`, `p0 x p0⁻¹ = x^129`. -/

/-- Elements `a^r x^s p0^t` of `G1`. -/
@[ext] structure G1 where
  /-- exponent of `a` -/
  r : ZMod 257
  /-- exponent of `x` -/
  s : ZMod 256
  /-- exponent of `p0` -/
  t : ZMod 2
  deriving DecidableEq

section G1Group

instance instMulG1 : Mul G1 :=
  ⟨fun g h => ⟨g.r + ep g.s * h.r, g.s + h.s + h128 g.t * h.s + h128 (g.t * h.t), g.t + h.t⟩⟩

instance instOneG1 : One G1 := ⟨⟨0, 0, 0⟩⟩

/-- `x`-exponent of `g⁻¹`. -/
def G1_invS (g : G1) : ZMod 256 := -g.s - h128 g.t * g.s - h128 (g.t * g.t)

instance instInvG1 : Inv G1 := ⟨fun g => ⟨-(ep (G1_invS g) * g.r), G1_invS g, g.t⟩⟩

@[simp] theorem G1_mul_r (g h : G1) : (g * h).r = g.r + ep g.s * h.r := rfl
@[simp] theorem G1_mul_s (g h : G1) :
    (g * h).s = g.s + h.s + h128 g.t * h.s + h128 (g.t * h.t) := rfl
@[simp] theorem G1_mul_t (g h : G1) : (g * h).t = g.t + h.t := rfl
@[simp] theorem G1_one_r : (1 : G1).r = 0 := rfl
@[simp] theorem G1_one_s : (1 : G1).s = 0 := rfl
@[simp] theorem G1_one_t : (1 : G1).t = 0 := rfl
@[simp] theorem G1_inv_r (g : G1) : g⁻¹.r = -(ep (G1_invS g) * g.r) := rfl
@[simp] theorem G1_inv_s (g : G1) : g⁻¹.s = G1_invS g := rfl
@[simp] theorem G1_inv_t (g : G1) : g⁻¹.t = g.t := rfl

theorem G1_mul_assoc (a b c : G1) : a * b * c = a * (b * c) := by
  ext
  · simp only [G1_mul_r, G1_mul_s, ep_add, ep_h128_mul, ep_h128]
    ring
  · simp only [G1_mul_s, G1_mul_t, add_mul, mul_add, h128_add]
    linear_combination (-c.s) * h128_mul_h128 a.t b.t - h128_mul_h128 a.t (b.t * c.t)
  · simp only [G1_mul_t]
    ring

theorem G1_one_mul (a : G1) : 1 * a = a := by
  ext <;> simp [ep_zero, h128_zero]

theorem G1_inv_mul_cancel (a : G1) : a⁻¹ * a = 1 := by
  ext
  · simp
  · simp [G1_invS]
    ring
  · simp [zmod2_add_self]

instance instGroupG1 : Group G1 := Group.ofLeftAxioms G1_mul_assoc G1_one_mul G1_inv_mul_cancel

/-- `G1 ≃ ZMod 257 × ZMod 256 × ZMod 2`. -/
def G1_equivProd : G1 ≃ ZMod 257 × ZMod 256 × ZMod 2 where
  toFun g := (g.r, g.s, g.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeG1 : Fintype G1 := Fintype.ofEquiv _ G1_equivProd.symm

end G1Group

theorem card_G1 : Fintype.card G1 = 131584 := by
  rw [Fintype.card_congr G1_equivProd]
  simp [Fintype.card_prod, ZMod.card]

/-- The generator `a` of `C₂₅₇`. -/
def a1 : G1 := ⟨1, 0, 0⟩
/-- The generator `x` of order `256`. -/
def x1 : G1 := ⟨0, 1, 0⟩
/-- The generator `p0`, `p0² = z`. -/
def p0 : G1 := ⟨0, 0, 1⟩
/-- The central involution `z = x^128`. -/
def z1 : G1 := ⟨0, 128, 0⟩

theorem z1_mul_z1 : z1 * z1 = 1 := by
  decide +kernel

theorem z1_comm (g : G1) : z1 * g = g * z1 := by
  ext
  · simp [z1, ep_128]
  · simp [z1, h128_zero, h128_mul_128]
    ring
  · simp [z1]

theorem z1_ne_one : z1 ≠ 1 := by decide

/-- `Z(G1) = {1, z}`: commuting with `a` and `x` forces `g ∈ {1, z}`. -/
theorem G1_center (g : G1) (ha : g * a1 = a1 * g) (hx : g * x1 = x1 * g) : g = 1 ∨ g = z1 := by
  have h1 := congrArg G1.r ha
  have h2 := congrArg G1.r hx
  have h3 := congrArg G1.s hx
  simp [a1, x1, ep_zero, ep_one, h128_zero] at h1 h2 h3
  have hs : ep g.s = 1 := by linear_combination h1
  have hr : g.r = 9 * g.r := h2
  have ht : h128 g.t = 0 := by linear_combination h3
  have hr0 := eq_nine_mul _ hr
  have ht0 := h128_eq_zero _ ht
  rcases ep_eq_one _ hs with h | h
  · left
    ext
    · exact hr0
    · exact h
    · exact ht0
  · right
    ext
    · exact hr0
    · exact h
    · exact ht0

theorem G1_center_iff (g : G1) : g ∈ Subgroup.center G1 ↔ g = 1 ∨ g = z1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    exact G1_center g (hg a1).symm (hg x1).symm
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.2 fun h => (z1_comm h).symm

/-! ## The group `H` of order `64`

`⟨a, b, c, d, e⟩` stands for `g^a u^b v^c y^d w^e` in `(C₄ × C₂ × C₂) ⋊ (C₂ × C₂)`, with
`z_H = g²` and `g^y = g u`, `v^y = v z_H`, `g^w = g v`, `u^w = u z_H`. -/

/-- Reduction `ZMod 4 → ZMod 2`. -/
def pi4 (a : ZMod 4) : ZMod 2 := (a.val : ZMod 2)
/-- `x ↦ 2x`, `ZMod 2 → ZMod 4`. -/
def h2 (x : ZMod 2) : ZMod 4 := 2 * (x.val : ZMod 4)

theorem pi4_add (a b : ZMod 4) : pi4 (a + b) = pi4 a + pi4 b := by revert a b; decide
theorem pi4_h2 (x : ZMod 2) : pi4 (h2 x) = 0 := by revert x; decide
theorem h2_add (x y : ZMod 2) : h2 (x + y) = h2 x + h2 y := by revert x y; decide
theorem h2_zero : h2 0 = 0 := by decide
theorem pi4_zero : pi4 0 = 0 := by decide

/-- Elements `g^a u^b v^c y^d w^e` of `H`. -/
@[ext] structure H where
  /-- exponent of `g_H` -/
  a : ZMod 4
  /-- exponent of `u_H` -/
  b : ZMod 2
  /-- exponent of `v_H` -/
  c : ZMod 2
  /-- exponent of `y_H` -/
  d : ZMod 2
  /-- exponent of `w_H` -/
  e : ZMod 2
  deriving DecidableEq

section HGroup

instance instMulH : Mul H :=
  ⟨fun x y => ⟨x.a + y.a + h2 (x.e * y.b + x.d * y.c + x.d * x.e * pi4 y.a),
    x.b + y.b + x.d * pi4 y.a, x.c + y.c + x.e * pi4 y.a, x.d + y.d, x.e + y.e⟩⟩

instance instOneH : One H := ⟨⟨0, 0, 0, 0, 0⟩⟩

instance instInvH : Inv H :=
  ⟨fun x => ⟨-x.a - h2 (x.e * x.b + x.d * x.c + x.d * x.e * pi4 x.a), -x.b - x.d * pi4 x.a,
    -x.c - x.e * pi4 x.a, x.d, x.e⟩⟩

@[simp] theorem H_mul_a (x y : H) :
    (x * y).a = x.a + y.a + h2 (x.e * y.b + x.d * y.c + x.d * x.e * pi4 y.a) := rfl
@[simp] theorem H_mul_b (x y : H) : (x * y).b = x.b + y.b + x.d * pi4 y.a := rfl
@[simp] theorem H_mul_c (x y : H) : (x * y).c = x.c + y.c + x.e * pi4 y.a := rfl
@[simp] theorem H_mul_d (x y : H) : (x * y).d = x.d + y.d := rfl
@[simp] theorem H_mul_e (x y : H) : (x * y).e = x.e + y.e := rfl

theorem H_mul_assoc (x y z : H) : x * y * z = x * (y * z) := by
  ext
  · simp only [H_mul_a, H_mul_b, H_mul_c, H_mul_d, H_mul_e, pi4_add, pi4_h2, add_zero]
    have key : (x.e * y.b + x.d * y.c + x.d * x.e * pi4 y.a) +
        ((x.e + y.e) * z.b + (x.d + y.d) * z.c + (x.d + y.d) * (x.e + y.e) * pi4 z.a) =
        (y.e * z.b + y.d * z.c + y.d * y.e * pi4 z.a) +
        (x.e * (y.b + z.b + y.d * pi4 z.a) + x.d * (y.c + z.c + y.e * pi4 z.a) +
          x.d * x.e * (pi4 y.a + pi4 z.a)) := by ring
    linear_combination congrArg h2 key -
      h2_add (x.e * y.b + x.d * y.c + x.d * x.e * pi4 y.a)
        ((x.e + y.e) * z.b + (x.d + y.d) * z.c + (x.d + y.d) * (x.e + y.e) * pi4 z.a) +
      h2_add (y.e * z.b + y.d * z.c + y.d * y.e * pi4 z.a)
        (x.e * (y.b + z.b + y.d * pi4 z.a) + x.d * (y.c + z.c + y.e * pi4 z.a) +
          x.d * x.e * (pi4 y.a + pi4 z.a))
  · simp only [H_mul_b, H_mul_a, H_mul_d, pi4_add, pi4_h2, add_zero]
    ring
  · simp only [H_mul_c, H_mul_a, H_mul_e, pi4_add, pi4_h2, add_zero]
    ring
  · simp only [H_mul_d]; ring
  · simp only [H_mul_e]; ring

theorem H_one_mul (x : H) : 1 * x = x := by
  ext <;> simp [show (1 : H) = ⟨0, 0, 0, 0, 0⟩ from rfl, h2_zero]

theorem H_inv_mul_cancel (x : H) : x⁻¹ * x = 1 := by
  ext
  · simp only [H_mul_a, show x⁻¹ = ⟨-x.a - h2 (x.e * x.b + x.d * x.c + x.d * x.e * pi4 x.a),
      -x.b - x.d * pi4 x.a, -x.c - x.e * pi4 x.a, x.d, x.e⟩ from rfl]
    show _ = (0 : ZMod 4)
    ring
  · simp only [H_mul_b, show x⁻¹ = ⟨-x.a - h2 (x.e * x.b + x.d * x.c + x.d * x.e * pi4 x.a),
      -x.b - x.d * pi4 x.a, -x.c - x.e * pi4 x.a, x.d, x.e⟩ from rfl]
    show _ = (0 : ZMod 2)
    ring
  · simp only [H_mul_c, show x⁻¹ = ⟨-x.a - h2 (x.e * x.b + x.d * x.c + x.d * x.e * pi4 x.a),
      -x.b - x.d * pi4 x.a, -x.c - x.e * pi4 x.a, x.d, x.e⟩ from rfl]
    show _ = (0 : ZMod 2)
    ring
  · exact zmod2_add_self x.d
  · exact zmod2_add_self x.e

instance instGroupH : Group H := Group.ofLeftAxioms H_mul_assoc H_one_mul H_inv_mul_cancel

/-- `H ≃ ZMod 4 × (ZMod 2)⁴`. -/
def H_equivProd : H ≃ ZMod 4 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b, x.c, x.d, x.e)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeH : Fintype H := Fintype.ofEquiv _ H_equivProd.symm

end HGroup

theorem card_H : Fintype.card H = 64 := by
  rw [Fintype.card_congr H_equivProd]
  simp [Fintype.card_prod, ZMod.card]

/-- `g_H`, of order `4`. -/
def gH : H := ⟨1, 0, 0, 0, 0⟩
/-- `u_H`. -/
def uH : H := ⟨0, 1, 0, 0, 0⟩
/-- `v_H`. -/
def vH : H := ⟨0, 0, 1, 0, 0⟩
/-- `z_H = g_H²`, the central involution of `H`. -/
def zH : H := ⟨2, 0, 0, 0, 0⟩

theorem gH_sq : gH * gH = zH := by decide
theorem zH_mul_zH : zH * zH = 1 := by decide
theorem zH_ne_one : zH ≠ 1 := by decide
theorem zH_comm (h : H) : zH * h = h * zH := by revert h; decide

/-- `Z(H) = {1, z_H}`. -/
theorem H_center (h : H) (hc : ∀ h' : H, h * h' = h' * h) : h = 1 ∨ h = zH := by
  revert h; decide +kernel

theorem H_center_iff (h : H) : h ∈ Subgroup.center H ↔ h = 1 ∨ h = zH := by
  constructor
  · intro hh
    exact H_center h fun h' => ((Subgroup.mem_center_iff.1 hh) h').symm
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.2 fun h => (zH_comm h).symm

/-- The conjugacy class of `g_H`: `{g, g u, g v, z g u v}`. -/
def Tl : List H := [⟨1, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0⟩, ⟨3, 1, 1, 0, 0⟩]

theorem Tl_eq_class (h : H) : h ∈ Tl ↔ ∃ y : H, y * gH * y⁻¹ = h := by
  revert h; decide +kernel

theorem Tl_disjoint (h : H) (hh : h ∈ Tl) : h ≠ 1 ∧ h ≠ zH ∧ zH * h ∉ Tl := by
  revert h; decide

/-- `Ĉ_{g_H} ∈ ℤ[H]`. -/
noncomputable def Cg : MonoidAlgebra ℤ H := lsum Tl

theorem Tl_conj (y : H) : (Tl.map (y * ·)).Perm (Tl.map (· * y)) := by
  revert y; decide +kernel

theorem Cg_commute (f : MonoidAlgebra ℤ H) : Commute Cg f := by
  refine commute_of_single Cg (fun y => ?_) f
  show lsum Tl * single y 1 = single y 1 * lsum Tl
  rw [lsum_mul_single, single_mul_lsum]
  exact (lsum_perm (Tl_conj y)).symm

theorem Cg_mem_center : Cg ∈ Subring.center (MonoidAlgebra ℤ H) :=
  Subring.mem_center_iff.2 fun f => (Cg_commute f).symm

theorem Tl_inv : (Tl.map (·⁻¹)).Perm (Tl.map (zH * ·)) := by decide

theorem Cg_star : star Cg = single zH 1 * Cg := by
  rw [Cg, cstar_lsum, single_mul_lsum]
  exact lsum_perm Tl_inv

/-- The elements `u, v, uv` (each twice) whose `z_H`-pairs make up `Ĉ² - 4 z_H`. -/
def Lp : List H := [⟨0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩,
  ⟨0, 1, 1, 0, 0⟩, ⟨0, 1, 1, 0, 0⟩]

/-- `Ĉ² = 4 z_H + ∑_{g ∈ Lp} (z_H g + g)`. -/
def Lr : List H := [zH, zH, zH, zH] ++ Lp.flatMap fun g => [zH * g, g]

theorem Tl_sq : (Tl.flatMap fun h => Tl.map (h * ·)).Perm Lr := by decide +kernel

theorem Cg_sq : Cg * Cg = lsum Lr := by
  rw [Cg, lsum_mul_lsum]
  exact lsum_perm Tl_sq

theorem lsum_pairs (L : List H) :
    lsum (L.flatMap fun g => [zH * g, g]) =
      (1 + single zH 1) * lsum L := by
  induction L with
  | nil => simp [lsum]
  | cons g L ih =>
    have hs : (single (zH * g) 1 : MonoidAlgebra ℤ H) = single zH 1 * single g 1 := by
      rw [single_mul_single, mul_one]
    rw [List.flatMap_cons, lsum_append, ih, lsum_cons, lsum_cons, lsum_cons, lsum_nil, hs]
    noncomm_ring

/-- `(1 - z_H) Ĉ² = -4 (1 - z_H)` in `ℤ[H]`. -/
theorem Cg_sq_identity : (1 - single zH 1) * (Cg * Cg) = (-4 : ℤ) • (1 - single zH 1) := by
  have hz : (single zH 1 : MonoidAlgebra ℤ H) * single zH 1 = 1 := by
    rw [single_mul_single, zH_mul_zH, mul_one]; rfl
  have h1 : (1 - single zH 1) * (1 + single zH 1) = (0 : MonoidAlgebra ℤ H) := by
    rw [mul_add, mul_one, sub_mul, one_mul, hz]; abel
  have h2 : (1 - single zH 1) * single zH 1 = -(1 - single zH 1 : MonoidAlgebra ℤ H) := by
    rw [sub_mul, one_mul, hz]; abel
  rw [Cg_sq, Lr, lsum_append, lsum_pairs]
  simp only [lsum_cons, lsum_nil, add_zero]
  rw [mul_add, ← mul_assoc, h1, zero_mul, add_zero]
  simp only [mul_add, h2]
  abel

/-- `star Ĉ = z_H Ĉ`, `Ĉ` central, and `(1 - z_H) Ĉ² = -4(1 - z_H)`. -/
theorem H_class_sum_identities :
    Cg ∈ Subring.center (MonoidAlgebra ℤ H) ∧ star Cg = single zH 1 * Cg ∧
      (1 - single zH 1) * (Cg * Cg) = (-4 : ℤ) • (1 - single zH 1) :=
  ⟨Cg_mem_center, Cg_star, Cg_sq_identity⟩

/-! ## The commutative subring of `ℤ[G1]` carrying `U0, U1, V0, V1` -/

instance fact_prime_257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- Index of the coset of `r` modulo fourth powers: `0` for `r = 0`, then `H₀, H₁, H₂, H₃`
(`H_k = 3^k'·⟨3⁴⟩` with `k' = 0, 2, 1, 3`), read off from `r^64 ∈ {1, -1, 3^64, 3^192}`. -/
def cls (r : ZMod 257) : Fin 5 :=
  if r = 0 then 0 else if r ^ 64 = 1 then 1 else if r ^ 64 = 256 then 2
  else if r ^ 64 = 241 then 3 else 4

/-- `cls` through natural-number arithmetic (fast in the kernel). -/
def clsN (r : ZMod 257) : Fin 5 :=
  if r.val = 0 then 0 else if r.val ^ 64 % 257 = 1 then 1 else if r.val ^ 64 % 257 = 256 then 2
  else if r.val ^ 64 % 257 = 241 then 3 else 4

theorem cls_eq_clsN : cls = clsN := by
  funext r; revert r; decide +kernel

theorem cls_eq_zero (r : ZMod 257) : cls r = 0 ↔ r = 0 := by
  unfold cls; split_ifs <;> simp_all

theorem cls_mul_of_pow (m r : ZMod 257) (hm : m ^ 64 = 1) : cls (m * r) = cls r := by
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hp : (m * r) ^ 64 = r ^ 64 := by rw [mul_pow, hm, one_mul]
  unfold cls
  rw [hp]
  simp only [mul_eq_zero, hm0, false_or]

theorem cls_neg (r : ZMod 257) : cls (-r) = cls r := by
  simpa using cls_mul_of_pow (-1) r (by decide)

/-- The swap `H₀ ↔ H₁`, `H₂ ↔ H₃` induced by `r ↦ 9 r`. -/
def sigF (k : Fin 5) : Fin 5 := ![0, 2, 1, 4, 3] k

theorem cls_nine (r : ZMod 257) : cls (9 * r) = sigF (cls r) := by
  rw [cls_eq_clsN]; revert r; decide +kernel

theorem cls_200 (r : ZMod 257) : cls (200 * r) = sigF (cls r) := by
  rw [cls_eq_clsN]; revert r; decide +kernel

theorem sigF_inj (a b : Fin 5) : sigF a = sigF b → a = b := by revert a b; decide

/-- The coset `S k = {r | cls r = k}`. -/
def S (k : Fin 5) : Finset (ZMod 257) := Finset.univ.filter fun r => cls r = k

theorem mem_S (k : Fin 5) (r : ZMod 257) : r ∈ S k ↔ cls r = k := by simp [S]

theorem S_zero : S 0 = {0} := by
  ext r; simp [mem_S, cls_eq_zero]

/-- Structure constants of the ring spanned by `w 0, …, w 4`
(the cyclotomic numbers of order `4` for `p = 257`). -/
def N : Fin 5 → Fin 5 → Fin 5 → ℤ := ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0], ![64, 15, 16, 20, 12], ![0, 16, 16, 16, 16], ![0, 20, 16, 12, 16], ![0, 12, 16, 16, 20]], ![![0, 0, 1, 0, 0], ![0, 16, 16, 16, 16], ![64, 16, 15, 12, 20], ![0, 16, 12, 20, 16], ![0, 16, 20, 16, 12]], ![![0, 0, 0, 1, 0], ![0, 20, 16, 12, 16], ![0, 16, 12, 20, 16], ![64, 12, 20, 15, 16], ![0, 16, 16, 16, 16]], ![![0, 0, 0, 0, 1], ![0, 12, 16, 16, 20], ![0, 16, 20, 16, 12], ![0, 16, 16, 16, 16], ![64, 20, 12, 16, 15]]]

/-- Orbit representatives `0, 1, 9, 3, 27`. -/
def rep (i : Fin 5) : ZMod 257 := ![0, 1, 9, 3, 27] i
/-- Inverses of the representatives (`0 ↦ 0`). -/
def repInv (i : Fin 5) : ZMod 257 := ![0, 1, 200, 86, 238] i

/-- Number of `r` with `cls r = k` and `cls (c - r) = k'`. -/
def cnt (k k' : Fin 5) (c : ZMod 257) : ℕ :=
  (Finset.univ.filter fun r => cls r = k ∧ cls (c - r) = k').card

theorem cnt_rep (k k' i : Fin 5) : (cnt k k' (rep i) : ℤ) = N k k' i := by
  unfold cnt; rw [cls_eq_clsN]; revert k k' i; decide +kernel

theorem cnt_mul (k k' : Fin 5) (m c : ZMod 257) (hm : m ^ 64 = 1) :
    cnt k k' (m * c) = cnt k k' c := by
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hmi : m⁻¹ ^ 64 = 1 := by rw [inv_pow, hm, inv_one]
  unfold cnt
  symm
  refine Finset.card_nbij' (m * ·) (m⁻¹ * ·) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    rw [cls_mul_of_pow _ _ hm, ← mul_sub, cls_mul_of_pow _ _ hm]
    exact hr
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    rw [cls_mul_of_pow _ _ hmi, ← cls_mul_of_pow _ (c - m⁻¹ * r) hm, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hm0, one_mul]
    exact hr
  · intro r _; simp [← mul_assoc, inv_mul_cancel₀ hm0]
  · intro r _; simp [← mul_assoc, mul_inv_cancel₀ hm0]

theorem rep_decomp (c : ZMod 257) (hc : c ≠ 0) :
    (c * repInv (cls c)) ^ 64 = 1 ∧ c = c * repInv (cls c) * rep (cls c) := by
  rw [cls_eq_clsN]; revert c; decide +kernel

theorem cls_rep (i : Fin 5) : cls (rep i) = i := by
  rw [cls_eq_clsN]; revert i; decide

theorem cnt_eq (k k' : Fin 5) (c : ZMod 257) : (cnt k k' c : ℤ) = N k k' (cls c) := by
  by_cases hc : c = 0
  · subst hc
    have : (0 : ZMod 257) = rep 0 := rfl
    rw [this, cnt_rep, cls_rep]
  · obtain ⟨hm, he⟩ := rep_decomp c hc
    have h1 : cnt k k' c = cnt k k' (rep (cls c)) := by
      conv_lhs => rw [he]
      exact cnt_mul k k' _ _ hm
    rw [h1, cnt_rep]

/-! ### Elements of `G1` -/

/-- `a^r`. -/
def ar (r : ZMod 257) : G1 := ⟨r, 0, 0⟩

/-- The abelian group `C₁₆ × C₂`, embedded as `⟨x^16, x^64 p0⟩` by `qm`. -/
abbrev A := ZMod 16 × ZMod 2

/-- `x`-exponent of `qm q`. -/
def sq (q : A) : ZMod 256 := 16 * (q.1.val : ZMod 256) + 64 * (q.2.val : ZMod 256)

/-- `qm (j, t) = x^(16 j + 64 t) p0^t`. -/
def qm (q : A) : G1 := ⟨0, sq q, q.2⟩

theorem ar_mul_ar (r r' : ZMod 257) : ar r * ar r' = ar (r + r') := by
  ext <;> simp [ar, ep_zero, h128_zero]

theorem ar_zero : ar 0 = 1 := rfl

theorem ar_inv (r : ZMod 257) : (ar r)⁻¹ = ar (-r) := by
  rw [inv_eq_iff_mul_eq_one, ar_mul_ar, add_neg_cancel, ar_zero]

theorem sq_add (q q' : A) :
    sq (q + q') = sq q + sq q' + h128 q.2 * sq q' + h128 (q.2 * q'.2) := by
  revert q q'; decide +kernel

theorem qm_add (q q' : A) : qm (q + q') = qm q * qm q' := by
  ext
  · simp [qm]
  · simp [qm, sq_add]
  · simp [qm]

theorem qm_zero : qm 0 = 1 := by decide

theorem qm_neg (q : A) : (qm q)⁻¹ = qm (-q) := by
  rw [inv_eq_iff_mul_eq_one, ← qm_add, add_neg_cancel, qm_zero]

theorem qm_ar (q : A) (r : ZMod 257) : qm q * ar r = ar (ep (sq q) * r) * qm q := by
  ext <;> simp [qm, ar, ep_zero, h128_zero]

theorem ar_qm (r : ZMod 257) (q : A) : ar r * qm q = ⟨r, sq q, q.2⟩ := by
  ext <;> simp [qm, ar, ep_zero, h128_zero]

theorem ep_sq_pow (q : A) : ep (sq q) ^ 64 = 1 := by
  revert q; decide +kernel

theorem ep_sq_neg (q : A) : ep (sq q) * ep (sq (-q)) = 1 := by
  revert q; decide +kernel

theorem x1_ar (r : ZMod 257) : x1 * ar r = ar (9 * r) * x1 := by
  ext <;> simp [x1, ar, ep_zero, ep_one, h128_zero]

/-- `x qm(q) x⁻¹ = qm(xq q)`, `xq (j, t) = (j + 8 t, t)`. -/
def xqF (q : A) : A := (q.1 + 8 * (q.2.val : ZMod 16), q.2)

theorem x1_qm (q : A) : x1 * qm q = qm (xqF q) * x1 := by
  revert q; decide +kernel

/-- `z = qm (8, 0)`. -/
def zq : A := (8, 0)

theorem z1_eq : z1 = qm zq := by decide

theorem p0_eq : p0 = qm (12, 1) := by decide

/-! ### The basis elements `w k`, `e k q` and the linear map `E` -/

/-- `w k = ∑_{r ∈ S k} a^r`. -/
noncomputable def w (k : Fin 5) : MonoidAlgebra ℤ G1 := ∑ r ∈ S k, single (ar r) 1

/-- `e k q = w k · qm q`. -/
noncomputable def e (k : Fin 5) (q : A) : MonoidAlgebra ℤ G1 := w k * single (qm q) 1

/-- `E c = ∑_{k, q} c k q • e k q`. -/
noncomputable def E (c : Fin 5 → A → ℤ) : MonoidAlgebra ℤ G1 := ∑ k, ∑ q, c k q • e k q

/-- Multiplication on `Fin 5 → A → ℤ` matching `E`. -/
def conv (c d : Fin 5 → A → ℤ) : Fin 5 → A → ℤ :=
  fun m Q => ∑ k, ∑ k', ∑ q, c k q * d k' (Q - q) * N k k' m

theorem sum_S_reindex {X : Type*} [AddCommMonoid X] (k k' : Fin 5) (m m' : ZMod 257)
    (h1 : m' * m = 1) (h2 : m * m' = 1) (hk : ∀ r, cls (m * r) = k' ↔ cls r = k)
    (f : ZMod 257 → X) : ∑ r ∈ S k, f (m * r) = ∑ r ∈ S k', f r := by
  refine Finset.sum_nbij' (m * ·) (m' * ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr; rw [mem_S] at hr ⊢; exact (hk r).2 hr
  · intro r hr
    rw [mem_S] at hr ⊢
    rw [← hk, ← mul_assoc, h2, one_mul]; exact hr
  · intro r _; simp [← mul_assoc, h1]
  · intro r _; simp [← mul_assoc, h2]

theorem single_mul_w (g : G1) (k : Fin 5) :
    single g 1 * w k = ∑ r ∈ S k, single (g * ar r) (1 : ℤ) := by
  rw [w, Finset.mul_sum]
  simp [single_mul_single]

theorem w_mul_single (g : G1) (k : Fin 5) :
    w k * single g 1 = ∑ r ∈ S k, single (ar r * g) (1 : ℤ) := by
  rw [w, Finset.sum_mul]
  simp [single_mul_single]

theorem qm_comm_w (q : A) (k : Fin 5) :
    single (qm q) 1 * w k = w k * single (qm q) 1 := by
  rw [single_mul_w, w_mul_single]
  simp_rw [qm_ar]
  exact sum_S_reindex k k _ _ (by rw [mul_comm]; exact ep_sq_neg q) (ep_sq_neg q)
    (fun r => by rw [cls_mul_of_pow _ _ (ep_sq_pow q)]) (fun r => single (ar r * qm q) 1)

theorem x1_comm_w (k : Fin 5) : single x1 1 * w k = w (sigF k) * single x1 1 := by
  rw [single_mul_w, w_mul_single]
  simp_rw [x1_ar]
  refine sum_S_reindex k (sigF k) 9 200 (by decide) (by decide) (fun r => ?_)
    (fun r => single (ar r * x1) 1)
  rw [cls_nine]
  exact ⟨sigF_inj _ _, fun h => by rw [h]⟩

theorem w_mul (k k' : Fin 5) : w k * w k' = ∑ m, N k k' m • w m := by
  have lhs : w k * w k' = ∑ r ∈ S k, ∑ r' ∈ S k', single (ar (r + r')) (1 : ℤ) := by
    rw [w, w, Finset.sum_mul_sum]
    simp [single_mul_single, ar_mul_ar]
  -- both sides equal `∑_c N k k' (cls c) • a^c`
  have inner : ∀ r, ∑ r' ∈ S k', single (ar (r + r')) (1 : ℤ) =
      ∑ c, if cls (c - r) = k' then (single (ar c) (1 : ℤ) : MonoidAlgebra ℤ G1) else 0 := by
    intro r
    rw [S, Finset.sum_filter]
    exact Fintype.sum_equiv (Equiv.addLeft r) _ _ fun r' => by simp
  have h1 : ∀ c, (cnt k k' c : ℤ) • (single (ar c) (1 : ℤ) : MonoidAlgebra ℤ G1) =
      ∑ r ∈ S k, if cls (c - r) = k' then single (ar c) 1 else 0 := by
    intro c
    rw [natCast_zsmul, cnt, ← Finset.sum_const, Finset.sum_filter, S, Finset.sum_filter]
    simp only [ite_and]
  have count : ∑ r ∈ S k, ∑ r' ∈ S k', single (ar (r + r')) (1 : ℤ) =
      ∑ c, (cnt k k' c : ℤ) • (single (ar c) (1 : ℤ) : MonoidAlgebra ℤ G1) :=
    calc ∑ r ∈ S k, ∑ r' ∈ S k', single (ar (r + r')) (1 : ℤ)
        = ∑ r ∈ S k, ∑ c, if cls (c - r) = k' then
            (single (ar c) (1 : ℤ) : MonoidAlgebra ℤ G1) else 0 :=
          Finset.sum_congr rfl fun r _ => inner r
      _ = ∑ c, ∑ r ∈ S k, if cls (c - r) = k' then
            (single (ar c) (1 : ℤ) : MonoidAlgebra ℤ G1) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ => (h1 c).symm
  have rhs : ∑ m, N k k' m • w m = ∑ c, N k k' (cls c) • single (ar c) (1 : ℤ) := by
    simp_rw [w, Finset.smul_sum]
    rw [← Finset.sum_fiberwise Finset.univ cls (fun c => N k k' (cls c) • single (ar c) (1 : ℤ))]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(mem_S m c).1 hc]
  rw [lhs, count, rhs]
  simp_rw [cnt_eq]

theorem e_mul (k k' : Fin 5) (q q' : A) :
    e k q * e k' q' = ∑ m, N k k' m • e m (q + q') := by
  rw [e, e, mul_assoc, ← mul_assoc (single (qm q) 1), qm_comm_w, mul_assoc, single_mul_single,
    one_mul, ← qm_add, ← mul_assoc, w_mul, Finset.sum_mul]
  simp only [e, smul_mul_assoc]

theorem sum_perm5 {X : Type*} [AddCommMonoid X] (f : Fin 5 → A → Fin 5 → A → Fin 5 → X) :
    (∑ k, ∑ q, ∑ k', ∑ Q, ∑ m, f k q k' Q m) = ∑ m, ∑ Q, ∑ k, ∑ k', ∑ q, f k q k' Q m := by
  have hL : (∑ k, ∑ q, ∑ k', ∑ Q, ∑ m, f k q k' Q m) =
      ∑ x : Fin 5 × A × Fin 5 × A × Fin 5, f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hR : (∑ m, ∑ Q, ∑ k, ∑ k', ∑ q, f k q k' Q m) =
      ∑ y : Fin 5 × A × Fin 5 × Fin 5 × A, f y.2.2.1 y.2.2.2.2 y.2.2.2.1 y.2.1 y.1 := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR]
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2, x.2.2.2.1, x.1, x.2.2.1, x.2.1)
      invFun := fun y => (y.2.2.1, y.2.2.2.2, y.2.2.2.1, y.2.1, y.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem E_mul (c d : Fin 5 → A → ℤ) : E c * E d = E (conv c d) := by
  let F : Fin 5 → A → Fin 5 → A → Fin 5 → MonoidAlgebra ℤ G1 :=
    fun k q k' Q m => (c k q * d k' (Q - q) * N k k' m) • e m Q
  have step1 : E c * E d = ∑ k, ∑ q, ∑ k', ∑ Q, ∑ m, F k q k' Q m := by
    rw [E, E, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft q) _ _ fun q' => ?_
    simp only [F, Equiv.coe_addLeft, add_sub_cancel_left]
    rw [smul_mul_smul_comm, e_mul, Finset.smul_sum]
    simp only [smul_smul]
  rw [step1, sum_perm5 F, E]
  simp only [conv, Finset.sum_smul, F]

/-! ### Linearity, shifts, `star` and centrality for `E` -/

theorem E_add (c d : Fin 5 → A → ℤ) : E (c + d) = E c + E d := by
  simp only [E, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem E_smul (n : ℤ) (c : Fin 5 → A → ℤ) : E (n • c) = n • E c := by
  simp only [E, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem E_sub (c d : Fin 5 → A → ℤ) : E (c - d) = E c - E d := by
  simp only [E, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem E_zero : E 0 = 0 := by simp [E]

/-- The unit of the model ring. -/
def delta : Fin 5 → A → ℤ := fun k q => if k = 0 ∧ q = 0 then 1 else 0

theorem w_zero : w 0 = 1 := by
  rw [w, S_zero, Finset.sum_singleton, ar_zero]; rfl

theorem E_delta : E delta = 1 := by
  have : E delta = e 0 0 := by
    rw [E, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp [delta]
    · intro q _ hq; simp [delta, hq]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [delta, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [this, e, w_zero, qm_zero, one_mul]; rfl

theorem single_qm_mul_e (q₀ q : A) (k : Fin 5) :
    single (qm q₀) 1 * e k q = e k (q₀ + q) := by
  rw [e, ← mul_assoc, qm_comm_w, mul_assoc, single_mul_single, one_mul, ← qm_add, e]

theorem e_mul_single_qm (q₀ q : A) (k : Fin 5) :
    e k q * single (qm q₀) 1 = e k (q + q₀) := by
  rw [e, mul_assoc, single_mul_single, one_mul, ← qm_add, e]

theorem single_qm_mul_E (q₀ : A) (c : Fin 5 → A → ℤ) :
    single (qm q₀) 1 * E c = E fun k q => c k (q - q₀) := by
  rw [E, E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft q₀) _ _ fun q => ?_
  rw [mul_smul_comm, single_qm_mul_e]
  simp

theorem E_mul_single_qm (q₀ : A) (c : Fin 5 → A → ℤ) :
    E c * single (qm q₀) 1 = E fun k q => c k (q - q₀) := by
  rw [E, E, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight q₀) _ _ fun q => ?_
  rw [smul_mul_assoc, e_mul_single_qm]
  simp

theorem cstar_w (k : Fin 5) : star (w k) = w k := by
  show starHom (w k) = w k
  rw [w, map_sum]
  show ∑ r ∈ S k, star (single (ar r) (1 : ℤ)) = _
  simp_rw [cstar_single, ar_inv]
  have := sum_S_reindex k k (-1) (-1) (by decide) (by decide)
    (fun r => by rw [neg_one_mul, cls_neg]) (fun r => (single (ar r) (1 : ℤ) : MonoidAlgebra ℤ G1))
  simpa using this

theorem cstar_e (k : Fin 5) (q : A) : star (e k q) = e k (-q) := by
  rw [e, cstar_mul, cstar_single, cstar_w, qm_neg, qm_comm_w]; rfl

theorem cstar_E (c : Fin 5 → A → ℤ) : star (E c) = E fun k q => c k (-q) := by
  show starHom (E c) = _
  rw [E, E, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg A) _ _ fun q => ?_
  rw [map_zsmul]
  show c k q • star (e k q) = _
  rw [cstar_e]
  simp

theorem x1_mul_e (k : Fin 5) (q : A) :
    single x1 1 * e k q = e (sigF k) (xqF q) * single x1 1 := by
  rw [e, ← mul_assoc, x1_comm_w, mul_assoc, ← single_mul_one_one, x1_qm, single_mul_one_one,
    ← mul_assoc]; rfl

/-- `sigF` as an involution. -/
def sigE : Fin 5 ≃ Fin 5 := ⟨sigF, sigF, by decide, by decide⟩
/-- `xqF` as an involution. -/
def xqE : A ≃ A := ⟨xqF, xqF, by decide, by decide⟩

theorem x1_comm_E (c : Fin 5 → A → ℤ) (hc : ∀ k q, c (sigF k) (xqF q) = c k q) :
    Commute (single x1 1) (E c) := by
  show single x1 1 * E c = E c * single x1 1
  have h1 : single x1 1 * E c = (∑ k, ∑ q, c k q • e (sigF k) (xqF q)) * single x1 1 := by
    rw [E, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_smul_comm, x1_mul_e, smul_mul_assoc]
  have h2 : (∑ k, ∑ q, c k q • e (sigF k) (xqF q)) = E c := by
    rw [E]
    refine Fintype.sum_equiv sigE _ _ fun k => ?_
    refine Fintype.sum_equiv xqE _ _ fun q => ?_
    show c k q • e (sigF k) (xqF q) = c (sigF k) (xqF q) • e (sigF k) (xqF q)
    rw [hc]
  rw [h1, h2]

/-- `Â = ∑_r a^r`. -/
noncomputable def Ahat : MonoidAlgebra ℤ G1 := ∑ r, single (ar r) 1

theorem sum_w : ∑ k, w k = Ahat := by
  rw [Ahat, ← Finset.sum_fiberwise Finset.univ cls]
  rfl

theorem single_ar_mul_Ahat (c : ZMod 257) : single (ar c) 1 * Ahat = Ahat := by
  rw [Ahat, Finset.mul_sum]
  simp_rw [single_mul_single, ar_mul_ar, one_mul]
  exact Fintype.sum_equiv (Equiv.addLeft c) _ _ fun _ => rfl

theorem Ahat_mul_single_ar (c : ZMod 257) : Ahat * single (ar c) 1 = Ahat := by
  rw [Ahat, Finset.sum_mul]
  simp_rw [single_mul_single, ar_mul_ar, one_mul]
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

theorem a1_eq : a1 = ar 1 := rfl

theorem a1_comm_e (k : Fin 5) (q : A) (hep : ep (sq q) = 1) :
    Commute (single a1 1) (e k q) := by
  show single a1 1 * (w k * single (qm q) 1) = (w k * single (qm q) 1) * single a1 1
  have hw : single a1 1 * w k = w k * single a1 1 := by
    rw [single_mul_w, w_mul_single]
    simp_rw [a1_eq, ar_mul_ar, add_comm (1 : ZMod 257)]
  have hq : single (qm q) 1 * single a1 1 = single a1 1 * (single (qm q) 1 : MonoidAlgebra ℤ G1) := by
    simp only [single_mul_single, a1_eq, qm_ar, hep, mul_one]
  rw [← mul_assoc, hw, mul_assoc, mul_assoc, hq]

theorem a1_comm_slice (c : Fin 5 → A → ℤ) (q : A)
    (hq : sq q = 0 ∨ sq q = 128 ∨ ∀ k, c k q = c 0 q) :
    Commute (single a1 1) (∑ k, c k q • e k q) := by
  rcases hq with h | h | h
  · have hep : ep (sq q) = 1 := by rw [h]; exact ep_zero
    exact Commute.sum_right _ _ _ fun k _ => (a1_comm_e k q hep).smul_right _
  · have hep : ep (sq q) = 1 := by rw [h]; exact ep_128
    exact Commute.sum_right _ _ _ fun k _ => (a1_comm_e k q hep).smul_right _
  · have hs : ∑ k, c k q • e k q = c 0 q • (Ahat * single (qm q) 1) := by
      rw [← sum_w, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [h k]; rfl
    rw [hs]
    refine Commute.smul_right ?_ _
    show single a1 1 * (Ahat * single (qm q) 1) = (Ahat * single (qm q) 1) * single a1 1
    rw [← mul_assoc, a1_eq, single_ar_mul_Ahat, mul_assoc, ← single_mul_one_one, qm_ar,
      single_mul_one_one, ← mul_assoc, Ahat_mul_single_ar]

theorem a1_comm_E (c : Fin 5 → A → ℤ)
    (hc : ∀ q, sq q = 0 ∨ sq q = 128 ∨ ∀ k, c k q = c 0 q) :
    Commute (single a1 1) (E c) := by
  rw [E, Finset.sum_comm]
  exact Commute.sum_right _ _ _ fun q _ => a1_comm_slice c q (hc q)

theorem qm_comm_E (q₀ : A) (c : Fin 5 → A → ℤ) : Commute (single (qm q₀) 1) (E c) := by
  show single (qm q₀) 1 * E c = E c * single (qm q₀) 1
  rw [single_qm_mul_E, E_mul_single_qm]

theorem a1_pow (n : ℕ) : a1 ^ n = ar n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, a1_eq, ar_mul_ar]; push_cast; rfl

theorem x1_pow (n : ℕ) : x1 ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [x1, h128_zero]

theorem G1_decomp (g : G1) :
    g = a1 ^ g.r.val * x1 ^ g.s.val * qm (if g.t = 0 then 0 else 12, g.t) := by
  rw [a1_pow, x1_pow]
  have ht : ∀ t : ZMod 2, sq (if t = 0 then 0 else 12, t) = 0 := by decide
  ext
  · simp [ar, qm, ep_zero]
  · simp [ar, qm, ht, h128_zero]
  · simp [ar, qm]

theorem central_of_E (c : Fin 5 → A → ℤ) (hx : ∀ k q, c (sigF k) (xqF q) = c k q)
    (ha : ∀ q, sq q = 0 ∨ sq q = 128 ∨ ∀ k, c k q = c 0 q) (f : MonoidAlgebra ℤ G1) :
    Commute f (E c) := by
  refine (commute_of_single (E c) (fun g => ?_) f).symm
  refine Commute.symm ?_
  rw [G1_decomp g, single_mul_one_one, single_mul_one_one, single_pow_one, single_pow_one]
  exact ((Commute.pow_left (a1_comm_E c ha) _).mul_left
    (Commute.pow_left (x1_comm_E c hx) _)).mul_left (qm_comm_E _ c)

/-! ### The four slices `U0, U1, V0, V1`

Table entry `t k t₂ j` is the coefficient of `a^r x^(16 j + 64 t₂) p0^t₂` for `cls r = k`
(`G1_coeff_E`). -/

/-- Coefficients of `U0`. -/
def tU0 : Fin 5 → Fin 2 → Fin 16 → ℤ := ![
    ![![-1529751019487274935296, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, 3059502038974549870337, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, -1529751019487274935296, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504, 0, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504],
      ![0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0]],
    ![![-1529751019487274935176, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, 3059502038974549870337, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, -1529751019487274935176, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504, 0, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504],
      ![0, 0, 0, 0, -974501, 0, 0, 0, 0, 0, 0, 0, 974516, 0, 0, 0]],
    ![![-1529751019487274935176, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, 3059502038974549870337, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, -1529751019487274935176, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504, 0, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504],
      ![0, 0, 0, 0, 974516, 0, 0, 0, 0, 0, 0, 0, -974501, 0, 0, 0]],
    ![![-1529751019487274935160, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, 3059502038974549870337, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, -1529751019487274935160, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504, 0, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504],
      ![0, 0, 0, 0, -1037325, 0, 0, 0, 0, 0, 0, 0, 1037308, 0, 0, 0]],
    ![![-1529751019487274935160, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, 3059502038974549870337, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, -1529751019487274935160, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504, 0, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504],
      ![0, 0, 0, 0, 1037308, 0, 0, 0, 0, 0, 0, 0, -1037325, 0, 0, 0]]]
/-- Coefficients of `U1`. -/
def tU1 : Fin 5 → Fin 2 → Fin 16 → ℤ := ![
    ![![-764875509743643149568, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, 764875509743643149568, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![-764875509743637801206, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, 764875509743637801206, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![-764875509743637801206, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, 764875509743637801206, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![-764875509743637089572, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, 764875509743637089572, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![-764875509743637089572, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, 764875509743637089572, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]
/-- Coefficients of `V0`. -/
def tV0 : Fin 5 → Fin 2 → Fin 16 → ℤ := ![
    ![![-1529751019487274935296, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, 0, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, -1529751019487274935296, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504, 3059502038974549870337, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504],
      ![0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0]],
    ![![-1529751019487274935160, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, 0, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, -1529751019487274935160, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504, 3059502038974549870337, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504],
      ![0, 0, 0, 0, 141780308, 0, 0, 0, 0, 0, 0, 0, -141780325, 0, 0, 0]],
    ![![-1529751019487274935160, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, 0, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, -1529751019487274935160, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504, 3059502038974549870337, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504],
      ![0, 0, 0, 0, -141780325, 0, 0, 0, 0, 0, 0, 0, 141780308, 0, 0, 0]],
    ![![-1529751019487274935176, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, 0, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, -1529751019487274935176, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504, 3059502038974549870337, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504],
      ![0, 0, 0, 0, -133195684, 0, 0, 0, 0, 0, 0, 0, 133195699, 0, 0, 0]],
    ![![-1529751019487274935176, 1081697319406486515504, 1081697319406486515504, -1081697319406486515504, 0, -1081697319406486515504, 1081697319406486515504, 1081697319406486515504, -1529751019487274935176, 1081697319406486515504, -1081697319406486515504, -1081697319406486515504, 3059502038974549870337, -1081697319406486515504, -1081697319406486515504, 1081697319406486515504],
      ![0, 0, 0, 0, 133195699, 0, 0, 0, 0, 0, 0, 0, -133195684, 0, 0, 0]]]
/-- Coefficients of `V1`. -/
def tV1 : Fin 5 → Fin 2 → Fin 16 → ℤ := ![
    ![![764875509744414080768, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, -764875509744414080768, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![764875509743585800906, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, -764875509743585800906, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![764875509743585800906, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, -764875509743585800906, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![764875509743683066972, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, -764875509743683066972, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![764875509743683066972, 0, -540848659703243257752, 0, 0, 0, 540848659703243257752, 0, -764875509743683066972, 0, 540848659703243257752, 0, 0, 0, -540848659703243257752, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

/-- A table as a function on `Fin 5 × A`. -/
def ofT (t : Fin 5 → Fin 2 → Fin 16 → ℤ) : Fin 5 → A → ℤ := fun k q => t k q.2 q.1

/-- `U0 ∈ ℤ[G1]`. -/
noncomputable def U0 : MonoidAlgebra ℤ G1 := E (ofT tU0)
/-- `U1 ∈ ℤ[G1]`. -/
noncomputable def U1 : MonoidAlgebra ℤ G1 := E (ofT tU1)
/-- `V0 ∈ ℤ[G1]`. -/
noncomputable def V0 : MonoidAlgebra ℤ G1 := E (ofT tV0)
/-- `V1 ∈ ℤ[G1]`. -/
noncomputable def V1 : MonoidAlgebra ℤ G1 := E (ofT tV1)

theorem model_prod0 : conv (ofT tU0) (ofT tV0) - (4 : ℤ) • conv (ofT tU1) (ofT tV1) = delta := by
  funext m Q; revert m Q; decide +kernel

theorem model_prod1 : conv (ofT tU0) (ofT tV1) + conv (ofT tU1) (ofT tV0) = 0 := by
  funext m Q; revert m Q; decide +kernel

theorem model_x (t : Fin 5 → Fin 2 → Fin 16 → ℤ) (ht : ∀ k q, ofT t (sigF k) (xqF q) = ofT t k q)
    (ha : ∀ q, sq q = 0 ∨ sq q = 128 ∨ ∀ k, ofT t k q = ofT t 0 q) (f : MonoidAlgebra ℤ G1) :
    Commute f (E (ofT t)) := central_of_E _ ht ha f

theorem U0_central (f : MonoidAlgebra ℤ G1) : Commute f U0 :=
  model_x _ (by decide +kernel) (by decide +kernel) f
theorem U1_central (f : MonoidAlgebra ℤ G1) : Commute f U1 :=
  model_x _ (by decide +kernel) (by decide +kernel) f
theorem V0_central (f : MonoidAlgebra ℤ G1) : Commute f V0 :=
  model_x _ (by decide +kernel) (by decide +kernel) f
theorem V1_central (f : MonoidAlgebra ℤ G1) : Commute f V1 :=
  model_x _ (by decide +kernel) (by decide +kernel) f

/-- `U0 V0 - 4 U1 V1 = 1` in `ℤ[G1]`. -/
theorem U_prod0 : U0 * V0 - (4 : ℤ) • (U1 * V1) = 1 := by
  rw [U0, U1, V0, V1, E_mul, E_mul, ← E_smul, ← E_sub, model_prod0, E_delta]

/-- `U0 V1 + U1 V0 = 0` in `ℤ[G1]`. -/
theorem U_prod1 : U0 * V1 + U1 * V0 = 0 := by
  rw [U0, U1, V0, V1, E_mul, E_mul, ← E_add, model_prod1, E_zero]

theorem slice_star_z (t : Fin 5 → Fin 2 → Fin 16 → ℤ)
    (ht : (fun k q => ofT t k (-q)) = fun k q => ofT t k (q - zq)) :
    star (E (ofT t)) = single z1 1 * E (ofT t) := by
  rw [cstar_E, z1_eq, single_qm_mul_E, ht]

theorem slice_star (t : Fin 5 → Fin 2 → Fin 16 → ℤ)
    (ht : (fun k q => ofT t k (-q)) = ofT t) : star (E (ofT t)) = E (ofT t) := by
  rw [cstar_E, ht]

theorem slice_odd (t : Fin 5 → Fin 2 → Fin 16 → ℤ)
    (ht : (ofT t + fun k q => ofT t k (q - zq)) = 0) :
    E (ofT t) * (1 + single z1 1) = 0 := by
  rw [mul_add, mul_one, z1_eq, E_mul_single_qm, ← E_add, ht, E_zero]

theorem U0_star : star U0 = single z1 1 * U0 :=
  slice_star_z _ (by funext k q; revert k q; decide +kernel)
theorem V0_star : star V0 = single z1 1 * V0 :=
  slice_star_z _ (by funext k q; revert k q; decide +kernel)
theorem U1_star : star U1 = U1 :=
  slice_star _ (by funext k q; revert k q; decide +kernel)
theorem V1_star : star V1 = V1 :=
  slice_star _ (by funext k q; revert k q; decide +kernel)
theorem U1_odd : U1 * (1 + single z1 1) = 0 :=
  slice_odd _ (by funext k q; revert k q; decide +kernel)
theorem V1_odd : V1 * (1 + single z1 1) = 0 :=
  slice_odd _ (by funext k q; revert k q; decide +kernel)

/-- Coefficient of `E c` at `a^r · qm q`. -/
theorem G1_coeff_E (c : Fin 5 → A → ℤ) (r : ZMod 257) (q : A) :
    (E c).coeff (ar r * qm q) = c (cls r) q := by
  have hinj : ∀ q₁ q₂ : A, sq q₁ = sq q₂ → q₁.2 = q₂.2 → q₁ = q₂ := by decide +kernel
  have key : ∀ (q' : A) (r' : ZMod 257),
      (single (ar r' * qm q') (1 : ℤ) : MonoidAlgebra ℤ G1).coeff (ar r * qm q) =
        if r' = r ∧ q' = q then 1 else 0 := by
    intro q' r'
    rw [coeff_single, Finsupp.single_apply, ar_qm, ar_qm]
    by_cases h : r' = r ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [if_neg h, if_neg]
      intro he
      have h1 := congrArg G1.r he
      have h2 := congrArg G1.s he
      have h3 := congrArg G1.t he
      exact h ⟨h1, hinj _ _ h2 h3⟩
  have inner : ∀ (k : Fin 5) (q' : A),
      ∑ r' ∈ S k, (if r' = r ∧ q' = q then (1 : ℤ) else 0) =
        if k = cls r ∧ q' = q then 1 else 0 := by
    intro k q'
    by_cases hq : q' = q
    · simp only [hq, and_true]
      rw [Finset.sum_ite_eq' (S k) r (fun _ => (1 : ℤ))]
      simp only [mem_S, eq_comm]
    · simp [hq]
  simp only [E, e, w, Finset.sum_mul, ← single_mul_one_one, coeff_sum, Finsupp.finsetSum_apply,
    coeff_smul, Finsupp.smul_apply, key, smul_eq_mul, inner, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (cls r)
    (fun k _ hk => Finset.sum_eq_zero fun q' _ => if_neg fun h => hk h.1) (by simp)]
  rw [Finset.sum_eq_single q (fun q' _ hq => if_neg fun h => hq h.2) (by simp)]
  simp

/-- `U0` has coefficient `(1 + X)/514 = 3059502038974549870337` at `x^64` and `0` at
`x^192 = (x^64)⁻¹ = z x^64`. -/
theorem U0_coeff_witness :
    U0.coeff (x1 ^ 64) = 3059502038974549870337 ∧ U0.coeff (x1 ^ 64)⁻¹ = 0 := by
  have h64 : x1 ^ 64 = ar 0 * qm (4, 0) := by decide +kernel
  have h192 : (x1 ^ 64)⁻¹ = ar 0 * qm (12, 0) := by decide +kernel
  rw [h192, h64, U0, G1_coeff_E, G1_coeff_E]
  decide +kernel

/-! ### Arithmetic ingredients

The tables are integral because of the identities below. With `a ↦ ζ₂₅₇`, `w (k+1)` maps to the
Gauss period `η_k` and `1 = -(η₀ + η₁ + η₂ + η₃)`, so `l4mul` (built from `N`) is the
multiplication of the quartic subfield `L₄ ⊂ ℚ(ζ₂₅₇)` in the basis `η₀, …, η₃`. -/

/-- `(1 + √2)^64 = X + Y √2`: the rational part. -/
def pellX : ℤ := 1572584048032918633353217
/-- `(1 + √2)^64 = X + Y √2`: the coefficient of `√2`. -/
def pellY : ℤ := 1111984844349868137938112

theorem pell_pow : (⟨1, 1⟩ : ℤ√2) ^ 64 = ⟨pellX, pellY⟩ := by decide +kernel

theorem pell_identities :
    pellX ^ 2 - 2 * pellY ^ 2 = 1 ∧ pellX % 257 = 256 ∧ pellY % 257 = 0 ∧
      pellX % 64 = 1 ∧ pellY % 64 = 0 := by decide +kernel

/-- `(16 + √257)² = 513 + 32 √257` has norm `1`. -/
theorem sqrt257_unit : (16 : ℤ) ^ 2 - 257 = -1 ∧ (513 : ℤ) ^ 2 - 257 * 32 ^ 2 = 1 := by
  decide +kernel

/-- Multiplication in `L₄` in the Gauss-period basis. -/
def l4mul (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun k => ∑ i, ∑ j, x i * y j * (N i.succ j.succ k.succ - N i.succ j.succ 0)

/-- `ε = u₃ σ(u₃)⁻¹` in the basis `η₀, …, η₃`. -/
def epsC : Fin 4 → ℤ := ![23342465, 19444431, 26314617, 22165351]
/-- `ε⁻¹` in the basis `η₀, …, η₃`. -/
def epsInvC : Fin 4 → ℤ := ![3596680081, 3029558815, 2657663801, 3190446567]

theorem eps_mul_epsInv : l4mul epsC epsInvC = fun _ => -1 := by
  funext k; revert k; decide +kernel

theorem eps_congruences :
    (epsC 0 + epsC 1) % 8 = 0 ∧ (epsC 2 + epsC 3) % 8 = 0 ∧ (epsC 0 - epsC 1) / 2 % 2 = 1 ∧
      (epsC 2 - epsC 3) / 2 % 2 = 1 ∧ (epsC 0 + epsC 1 + epsC 2 + epsC 3) % 257 = 253 := by
  decide +kernel

/-- Sample table entries in closed form: `U0` at `x^64` and `x^16`, `U1` at `1` and `x^32`. -/
theorem table_closed_forms :
    tU0 0 0 4 = (1 + pellX) / 514 ∧ tU0 0 0 1 = -pellY / 1028 ∧
      tU1 0 0 0 = ((1 - pellX) / 2 - 64 * (epsC 0 + epsC 1 + epsC 2 + epsC 3)) / 1028 ∧
      tU1 0 0 2 = -pellY / 2056 := by
  decide +kernel

/-! ## The central product `Gc = (G1 × H) / ⟨(z, z_H)⟩` -/

/-- `(z, z_H)`. -/
def zz : G1 × H := (z1, zH)

theorem zz_mul_zz : zz * zz = 1 := Prod.ext z1_mul_z1 zH_mul_zH

theorem zz_comm (p : G1 × H) : zz * p = p * zz := Prod.ext (z1_comm p.1) (zH_comm p.2)

theorem zz_inv : zz⁻¹ = zz := inv_eq_of_mul_eq_one_right zz_mul_zz

theorem z1_inv : z1⁻¹ = z1 := inv_eq_of_mul_eq_one_right z1_mul_z1

/-- The central subgroup `⟨(z, z_H)⟩ = {1, (z, z_H)}`. -/
def Nsub : Subgroup (G1 × H) where
  carrier := {p | p = 1 ∨ p = zz}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · left; simp
    · right; simp
    · right; simp
    · left; exact zz_mul_zz
  inv_mem' := by
    rintro x (rfl | rfl)
    · left; simp
    · right; exact zz_inv

theorem mem_Nsub (p : G1 × H) : p ∈ Nsub ↔ p = 1 ∨ p = zz := Iff.rfl

instance Nsub_normal : Nsub.Normal :=
  ⟨fun n hn g => by
    rcases hn with rfl | rfl
    · left; simp
    · right; rw [← zz_comm g, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- The central product `G1 *_{C₂} H`. -/
abbrev Gc : Type := (G1 × H) ⧸ Nsub

instance instFiniteGc : Finite Gc := Finite.of_surjective _ (QuotientGroup.mk_surjective (s := Nsub))

noncomputable instance instFintypeGc : Fintype Gc := Fintype.ofFinite Gc

theorem card_Nsub : Nat.card Nsub = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨1, Or.inl rfl⟩, ⟨zz, Or.inr rfl⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : Nsub => (p : G1 × H).1) h
    exact z1_ne_one (by simpa [zz] using this.symm)
  · ext ⟨p, hp⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hp with rfl | rfl
    · left; rfl
    · right; rfl

/-- `|Gc| = 257 · 2¹⁴ = 4210688`. -/
theorem card_Gc : Nat.card Gc = 4210688 := by
  have h1 : Nat.card (G1 × H) = 8421376 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_G1, card_H]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Nsub
  rw [h1, card_Nsub] at h
  show Nat.card ((G1 × H) ⧸ Nsub) = 4210688
  omega

/-- `G1 → Gc`. -/
def phi : G1 →* Gc := (QuotientGroup.mk' Nsub).comp (MonoidHom.inl G1 H)
/-- `H → Gc`. -/
def psi : H →* Gc := (QuotientGroup.mk' Nsub).comp (MonoidHom.inr G1 H)

theorem phi_mul_psi (g : G1) (h : H) : phi g * psi h = ((g, h) : G1 × H) := by
  simp only [phi, psi, MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.inl_apply,
    MonoidHom.inr_apply, ← QuotientGroup.mk_mul, Prod.mk_mul_mk, mul_one, one_mul]

theorem phi_psi_comm (g : G1) (h : H) : phi g * psi h = psi h * phi g := by
  simp only [phi, psi, MonoidHom.comp_apply, ← map_mul]
  congr 1
  ext <;> simp

theorem phi_z1 : phi z1 = psi zH := by
  simp only [phi, psi, MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.inl_apply,
    MonoidHom.inr_apply]
  rw [QuotientGroup.eq]
  right
  simp [zz, z1_inv]

theorem phi_injective : Function.Injective phi := by
  refine (injective_iff_map_eq_one phi).2 fun g hg => ?_
  simp only [phi, MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.inl_apply,
    QuotientGroup.eq_one_iff] at hg
  rcases hg with h | h
  · exact congrArg Prod.fst h
  · exact absurd (congrArg Prod.snd h).symm zH_ne_one

theorem psi_injective : Function.Injective psi := by
  refine (injective_iff_map_eq_one psi).2 fun h hh => ?_
  simp only [psi, MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.inr_apply,
    QuotientGroup.eq_one_iff] at hh
  rcases hh with h' | h'
  · exact congrArg Prod.snd h'
  · exact absurd (congrArg Prod.fst h').symm z1_ne_one

theorem Gc_decomp (x : Gc) : ∃ g h, x = phi g * psi h := by
  obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g, h, (phi_mul_psi g h).symm⟩

/-- The central involution `z ∈ Gc`. -/
def zG : Gc := phi z1

theorem zG_ne_one : zG ≠ 1 := fun h => z1_ne_one (phi_injective (by rw [map_one]; exact h))

theorem zG_mul_zG : zG * zG = 1 := by rw [zG, ← map_mul, z1_mul_z1, map_one]

/-- `Z(Gc) = {1, z}`. -/
theorem Gc_center_iff (x : Gc) : x ∈ Subgroup.center Gc ↔ x = 1 ∨ x = zG := by
  constructor
  · intro hx
    rw [Subgroup.mem_center_iff] at hx
    obtain ⟨g, h, rfl⟩ := Gc_decomp x
    have hG : ∀ c : G1, c * g = g * c := by
      intro c
      have e := hx (phi c)
      rw [← mul_assoc, ← map_mul, mul_assoc, ← phi_psi_comm, ← mul_assoc, ← map_mul] at e
      exact phi_injective (mul_right_cancel e)
    have hH : ∀ c : H, h * c = c * h := by
      intro c
      have e := hx (psi c)
      rw [← mul_assoc, ← phi_psi_comm, mul_assoc, ← map_mul, mul_assoc, ← map_mul] at e
      exact (psi_injective (mul_left_cancel e)).symm
    rcases G1_center g (hG a1).symm (hG x1).symm with rfl | rfl <;>
      rcases H_center h hH with rfl | rfl
    · left; simp
    · right; rw [map_one, one_mul, zG, phi_z1]
    · right; rw [map_one, mul_one]; rfl
    · left; rw [← phi_z1, ← map_mul, z1_mul_z1, map_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · refine Subgroup.mem_center_iff.2 fun y => ?_
      obtain ⟨g, h, rfl⟩ := Gc_decomp y
      rw [zG, mul_assoc, ← phi_psi_comm z1 h, ← mul_assoc, ← map_mul, ← z1_comm, map_mul, mul_assoc]

/-! ## Group rings -/

/-- `ℤ[G1] → ℤ[Gc]`. -/
noncomputable def Phi : MonoidAlgebra ℤ G1 →+* MonoidAlgebra ℤ Gc :=
  MonoidAlgebra.mapDomainRingHom ℤ phi
/-- `ℤ[H] → ℤ[Gc]`. -/
noncomputable def Psi : MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ Gc :=
  MonoidAlgebra.mapDomainRingHom ℤ psi

theorem Phi_single (g : G1) (r : ℤ) : Phi (single g r) = single (phi g) r := mapDomain_single
theorem Psi_single (h : H) (r : ℤ) : Psi (single h r) = single (psi h) r := mapDomain_single

theorem cstar_map {M M' : Type*} [Group M] [Group M'] (f : M →* M') (x : MonoidAlgebra ℤ M) :
    star (MonoidAlgebra.mapDomainRingHom ℤ f x) = MonoidAlgebra.mapDomainRingHom ℤ f (star x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [cstar_zero]
  | add a b ha hb => rw [map_add, cstar_add, ha, hb, cstar_add, map_add]
  | single g r =>
    simp only [MonoidAlgebra.mapDomainRingHom_apply, mapDomain_single, cstar_single, map_inv]

theorem Phi_Psi_comm (f : MonoidAlgebra ℤ G1) (f' : MonoidAlgebra ℤ H) : Commute (Phi f) (Psi f') := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | single g r =>
    induction f' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | single h s =>
      rw [Phi_single, Psi_single]
      exact single_commute_single (phi_psi_comm g h) (Commute.all r s)

theorem Psi_zH : Psi (single zH 1) = Phi (single z1 1) := by rw [Phi_single, Psi_single, phi_z1]

theorem PhiW_Cg_sq (W : MonoidAlgebra ℤ G1) (hW : W * (1 + single z1 1) = 0) :
    Phi W * Psi (Cg * Cg) = (-4 : ℤ) • Phi W := by
  have hWz : Phi W * Phi (single z1 1) = -Phi W := by
    rw [← map_mul, ← map_neg]
    congr 1
    rw [mul_add, mul_one] at hW
    exact eq_neg_of_add_eq_zero_right hW
  have h1 : Phi W * (1 + Phi (single z1 1)) = 0 := by
    rw [← map_one Phi, ← map_add, ← map_mul, hW, map_zero]
  rw [Cg_sq, Lr, lsum_append, lsum_pairs]
  simp only [lsum_cons, lsum_nil, add_zero, map_add, map_mul, map_one, Psi_zH]
  rw [mul_add, ← mul_assoc (Phi W), h1, zero_mul, add_zero]
  simp only [mul_add, hWz]
  abel

/-! ## The counterexample -/

/-- `u = Phi U0 + Phi U1 · Psi Ĉ`. -/
noncomputable def uu : MonoidAlgebra ℤ Gc := Phi U0 + Phi U1 * Psi Cg
/-- `v = Phi V0 + Phi V1 · Psi Ĉ`. -/
noncomputable def vv : MonoidAlgebra ℤ Gc := Phi V0 + Phi V1 * Psi Cg

theorem central_of_slices (P Q : MonoidAlgebra ℤ G1) (hP : ∀ f, Commute f P)
    (hQ : ∀ f, Commute f Q) : Phi P + Phi Q * Psi Cg ∈ Subring.center (MonoidAlgebra ℤ Gc) := by
  refine mem_center_of_single _ fun y => ?_
  obtain ⟨g, h, rfl⟩ := Gc_decomp y
  have hs : (single (phi g * psi h) 1 : MonoidAlgebra ℤ Gc) = Phi (single g 1) * Psi (single h 1) := by
    rw [Phi_single, Psi_single, single_mul_single, mul_one]
  rw [hs]
  refine Commute.mul_right ?_ ?_
  · exact ((hP _).symm.map Phi).add_left
      (((hQ _).symm.map Phi).mul_left (Phi_Psi_comm (single g 1) Cg).symm)
  · exact (Phi_Psi_comm P _).add_left ((Phi_Psi_comm Q _).mul_left ((Cg_commute _).map Psi))

theorem uu_mem_center : uu ∈ Subring.center (MonoidAlgebra ℤ Gc) :=
  central_of_slices U0 U1 U0_central U1_central

theorem vv_mem_center : vv ∈ Subring.center (MonoidAlgebra ℤ Gc) :=
  central_of_slices V0 V1 V0_central V1_central

/-- `u v = 1` in `ℤ[Gc]`. -/
theorem uu_mul_vv : uu * vv = 1 := by
  have c1 : Psi Cg * Phi V0 = Phi V0 * Psi Cg := (Phi_Psi_comm V0 Cg).symm.eq
  have c2 : Psi Cg * Phi V1 = Phi V1 * Psi Cg := (Phi_Psi_comm V1 Cg).symm.eq
  have hW : (U1 * V1) * (1 + single z1 1) = 0 := by rw [mul_assoc, V1_odd, mul_zero]
  have expand : uu * vv = Phi (U0 * V0) + Phi (U0 * V1 + U1 * V0) * Psi Cg +
      Phi (U1 * V1) * Psi (Cg * Cg) := by
    simp only [uu, vv, map_mul, map_add]
    rw [add_mul, mul_add, mul_add, mul_assoc (Phi U1) (Psi Cg) (Phi V0), c1,
      mul_assoc (Phi U1) (Psi Cg) (Phi V1 * Psi Cg), ← mul_assoc (Psi Cg) (Phi V1), c2]
    noncomm_ring
  have h4 : U0 * V0 + (-4 : ℤ) • (U1 * V1) = 1 := by
    rw [neg_smul, ← sub_eq_add_neg, U_prod0]
  rw [expand, U_prod1, map_zero, zero_mul, add_zero, PhiW_Cg_sq _ hW, ← map_zsmul, ← map_add, h4,
    map_one]

theorem vv_mul_uu : vv * uu = 1 := by
  rw [Subring.mem_center_iff.1 uu_mem_center vv, uu_mul_vv]

/-- `u` as a unit of `ℤ[Gc]`. -/
noncomputable def uUnit : (MonoidAlgebra ℤ Gc)ˣ := ⟨uu, vv, uu_mul_vv, vv_mul_uu⟩

/-- `u* = z u`. -/
theorem uu_star : star uu = single zG 1 * uu := by
  have hz : (single zG 1 : MonoidAlgebra ℤ Gc) = Phi (single z1 1) := by rw [Phi_single]; rfl
  have hz' : (single zG 1 : MonoidAlgebra ℤ Gc) = Psi (single zH 1) := by rw [hz, Psi_zH]
  rw [uu, cstar_add, cstar_mul]
  rw [show star (Phi U0) = Phi (star U0) from cstar_map phi U0,
    show star (Phi U1) = Phi (star U1) from cstar_map phi U1,
    show star (Psi Cg) = Psi (star Cg) from cstar_map psi Cg, U0_star, U1_star, Cg_star, map_mul,
    map_mul, ← hz, ← hz', mul_add, mul_assoc, (Phi_Psi_comm U1 Cg).symm.eq]

/-- Neither `u` nor `z u` is symmetric. -/
theorem uu_not_symmetric : star uu ≠ uu ∧ star (single zG 1 * uu) ≠ single zG 1 * uu := by
  have cancel : ∀ g : Gc, single g 1 * uu = uu → g = 1 := by
    intro g hg
    have := congrArg (· * vv) hg
    simp only [mul_assoc, uu_mul_vv, mul_one] at this
    exact (single_left_inj one_ne_zero).1 this
  constructor
  · intro h
    rw [uu_star] at h
    exact zG_ne_one (cancel _ h)
  · intro h
    rw [cstar_mul, uu_star, cstar_single, mul_assoc,
      ← Subring.mem_center_iff.1 uu_mem_center (single zG⁻¹ 1), ← mul_assoc, single_mul_single,
      mul_inv_cancel, mul_one, ← one_def, one_mul] at h
    exact zG_ne_one (cancel _ h.symm)

/-- No factorization `u = g w` with `g ∈ Z(Gc)` and `w` a symmetric central unit. -/
theorem uu_not_factor (g : Gc) (hg : g ∈ Subgroup.center Gc) (w : (MonoidAlgebra ℤ Gc)ˣ)
    (hw : w.1 ∈ Subring.center (MonoidAlgebra ℤ Gc)) (hs : star w.1 = w.1) :
    uu ≠ single g 1 * w.1 := by
  intro h
  have h1 := star_of_factor g w.1 hw hs
  rw [← h, uu_star] at h1
  have h2 : (single zG 1 : MonoidAlgebra ℤ Gc) = single (g⁻¹ * g⁻¹) 1 := by
    have := congrArg (· * vv) h1
    simpa only [mul_assoc, uu_mul_vv, mul_one] using this
  rw [single_left_inj one_ne_zero] at h2
  rcases (Gc_center_iff g).1 hg with rfl | rfl
  · rw [inv_one, mul_one] at h2
    exact zG_ne_one h2
  · rw [← mul_inv_rev, zG_mul_zG, inv_one] at h2
    exact zG_ne_one h2

/-- **Kourovka Notebook Problem 14.3 has a negative answer.** There is a finite group `G` and a
central unit `u` of `ℤ[G]` such that `u ≠ g w` for every `g ∈ Z(G)` and every central unit
`w` with `w* = w`. -/
theorem kourovka_14_3_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (u : (MonoidAlgebra ℤ G)ˣ),
      u.1 ∈ Subring.center (MonoidAlgebra ℤ G) ∧
      ∀ g : G, g ∈ Subgroup.center G → ∀ w : (MonoidAlgebra ℤ G)ˣ,
        w.1 ∈ Subring.center (MonoidAlgebra ℤ G) → star w.1 = w.1 → u.1 ≠ single g 1 * w.1 :=
  ⟨Gc, inferInstance, inferInstance, uUnit, uu_mem_center, uu_not_factor⟩

end Kourovka143CentralUnits
