import Mathlib

/-!
# Disproof of Neher's Conjecture (C) via a Rank-2 Hermitian Jordan Pair

This file formalizes an unconditional disproof of Conjecture (C) from Section 3.2(a) of
Erhard Neher, *Steinberg groups for Jordan pairs — an introduction with open problems*,
arXiv:1901.01313v1 (2019).

Conjecture (C) asserts that for a Jordan pair `V` over a field `F` equipped with a fully
idempotent division grading `R` of rank `2 ≤ rank R ≤ 4`, if the Steinberg group
`St(V, R)` is not centrally closed, then `dim_F V_α = 1` for every `α ∈ R₁`.

We construct the explicit counterexample `V = H₂(𝔽₄, *)` over `F = 𝔽₂` equipped with its
standard fully idempotent `C₂^her`-division grading `R = (V_{2ε₁}, V_{ε₁+ε₂}, V_{2ε₂})`:
1. `V` is a special Jordan pair over `𝔽₂` with exact centroid `Γ(V) ≅ 𝔽₂`.
2. `R` is a fully idempotent `C₂^her`-division grading of `V` with `dim_{𝔽₂}(V_{ε₁+ε₂}) = 2 ≠ 1`.
3. The Steinberg group `St(V, R)` defined by Neher's relations `(St1)`–`(St3)` is perfect.
4. There is an explicit surjective group homomorphism `π : St(V, R) ↠ PSp₄(𝔽₃)` constructed
   from explicit `4 × 4` symplectic matrices over `𝔽₃`, satisfying all Steinberg relations.
5. The pullback of the central extension `1 → {±I₄} → Sp₄(𝔽₃) → PSp₄(𝔽₃) → 1` along `π`
   is a nontrivial non-splitting central extension of `St(V, R)` (obstructed by the
   commutator `[B₀, B₁] = -I₄ ≠ I₄` in `Sp₄(𝔽₃)`). Hence `St(V, R)` is not centrally closed.
-/

open scoped Matrix commutatorElement

namespace NeherSteinbergJordanPair

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-! ## Section 1: The finite field `𝔽₄` with Frobenius involution -/

/-- Elements of the finite field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`. -/
inductive F4 : Type
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq, Repr

namespace F4

/-- Addition on `𝔽₄` (characteristic 2). -/
def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, omega => omega2
  | one, omega2 => omega
  | omega, one => omega2
  | omega, omega => zero
  | omega, omega2 => one
  | omega2, one => omega
  | omega2, omega => one
  | omega2, omega2 => zero

/-- Multiplication on `𝔽₄` with `ω² = ω + 1`. -/
def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omega2
  | omega, omega2 => one
  | omega2, omega => one
  | omega2, omega2 => omega

/-- Multiplicative inverse on `𝔽₄` (with `0⁻¹ = 0`). -/
def inv : F4 → F4
  | zero => zero
  | one => one
  | omega => omega2
  | omega2 => omega

/-- Frobenius involution `a ↦ a²` on `𝔽₄`. -/
def conj : F4 → F4
  | zero => zero
  | one => one
  | omega => omega2
  | omega2 => omega

/-- Bijection between `F4` and `Fin 4`. -/
def equivFin4 : F4 ≃ Fin 4 where
  toFun
    | zero => 0
    | one => 1
    | omega => 2
    | omega2 => 3
  invFun
    | 0 => zero
    | 1 => one
    | 2 => omega
    | 3 => omega2
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype F4 := Fintype.ofEquiv (Fin 4) equivFin4.symm

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Inv F4 := ⟨inv⟩

instance : Field F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

lemma card_F4 : Fintype.card F4 = 4 := by decide

lemma conj_conj (x : F4) : conj (conj x) = x := by cases x <;> rfl

lemma conj_eq_sq (x : F4) : conj x = x * x := by cases x <;> rfl

lemma conj_add (x y : F4) : conj (x + y) = conj x + conj y := by
  cases x <;> cases y <;> rfl

lemma conj_mul (x y : F4) : conj (x * y) = conj x * conj y := by
  cases x <;> cases y <;> rfl

/-- Canonical embedding `𝔽₂ ↪ 𝔽₄`. -/
def ofF2 : ZMod 2 →+* F4 where
  toFun a := if a = 0 then zero else one
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

lemma ofF2_injective : Function.Injective ofF2 := by decide

lemma conj_ofF2 (a : ZMod 2) : conj (ofF2 a) = ofF2 a := by fin_cases a <;> rfl

lemma conj_fixed_iff (x : F4) : conj x = x ↔ ∃ a : ZMod 2, ofF2 a = x := by
  cases x
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩
  · exact ⟨by decide, fun ⟨a, ha⟩ => by fin_cases a <;> cases ha⟩
  · exact ⟨by decide, fun ⟨a, ha⟩ => by fin_cases a <;> cases ha⟩

/-- Trace `x + x*` takes values in `𝔽₂`. -/
def traceF2 : F4 → ZMod 2
  | zero => 0
  | one => 0
  | omega => 1
  | omega2 => 1

/-- Norm `x * x*` takes values in `𝔽₂`. -/
def normF2 : F4 → ZMod 2
  | zero => 0
  | one => 1
  | omega => 1
  | omega2 => 1

lemma ofF2_traceF2 (x : F4) : ofF2 (traceF2 x) = x + conj x := by cases x <;> rfl

lemma ofF2_normF2 (x : F4) : ofF2 (normF2 x) = x * conj x := by cases x <;> rfl

lemma add_self_eq_zero (x : F4) : x + x = 0 := by cases x <;> rfl

end F4

/-! ## Section 2: The Hermitian matrix Jordan pair `V = H₂(𝔽₄, *)` over `𝔽₂` -/

/-- A `2 × 2` Hermitian matrix `[[a, b], [b*, c]]` over `(𝔽₄, *)` with `a, c ∈ 𝔽₂`, `b ∈ 𝔽₄`. -/
@[ext]
structure H2F4 : Type where
  a : ZMod 2
  c : ZMod 2
  b : F4
  deriving DecidableEq, Repr

namespace H2F4

/-- Equivalence with `ZMod 2 × ZMod 2 × F4`. -/
def equivProd : H2F4 ≃ ZMod 2 × ZMod 2 × F4 where
  toFun u := (u.a, u.c, u.b)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype H2F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2 × F4) equivProd.symm

instance : Zero H2F4 := ⟨⟨0, 0, 0⟩⟩
instance : Add H2F4 := ⟨fun u v => ⟨u.a + v.a, u.c + v.c, u.b + v.b⟩⟩
instance : Neg H2F4 := ⟨id⟩
instance : Sub H2F4 := ⟨fun u v => ⟨u.a + v.a, u.c + v.c, u.b + v.b⟩⟩

instance : AddCommGroup H2F4 where
  add_assoc u v w :=
    H2F4.ext (add_assoc u.a v.a w.a) (add_assoc u.c v.c w.c) (add_assoc u.b v.b w.b)
  zero_add u := H2F4.ext (zero_add u.a) (zero_add u.c) (zero_add u.b)
  add_zero u := H2F4.ext (add_zero u.a) (add_zero u.c) (add_zero u.b)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u :=
    H2F4.ext (zmod2_add_self u.a) (zmod2_add_self u.c) (F4.add_self_eq_zero u.b)
  add_comm u v := H2F4.ext (add_comm u.a v.a) (add_comm u.c v.c) (add_comm u.b v.b)
  sub_eq_add_neg _ _ := rfl

instance : SMul (ZMod 2) H2F4 :=
  ⟨fun r u => ⟨r * u.a, r * u.c, F4.ofF2 r * u.b⟩⟩

instance : Module (ZMod 2) H2F4 where
  one_smul u := by
    ext
    · change (1 : ZMod 2) * u.a = u.a; simp
    · change (1 : ZMod 2) * u.c = u.c; simp
    · change F4.ofF2 1 * u.b = u.b; simp
  mul_smul r s u := by
    ext
    · change (r * s) * u.a = r * (s * u.a); ring
    · change (r * s) * u.c = r * (s * u.c); ring
    · change F4.ofF2 (r * s) * u.b = F4.ofF2 r * (F4.ofF2 s * u.b)
      rw [map_mul, mul_assoc]
  smul_zero r := by
    ext
    · change r * 0 = 0; simp
    · change r * 0 = 0; simp
    · change F4.ofF2 r * 0 = 0; simp
  smul_add r u v := by
    ext
    · change r * (u.a + v.a) = r * u.a + r * v.a; ring
    · change r * (u.c + v.c) = r * u.c + r * v.c; ring
    · change F4.ofF2 r * (u.b + v.b) = F4.ofF2 r * u.b + F4.ofF2 r * v.b; ring
  add_smul r s u := by
    ext
    · change (r + s) * u.a = r * u.a + s * u.a; ring
    · change (r + s) * u.c = r * u.c + s * u.c; ring
    · change F4.ofF2 (r + s) * u.b = F4.ofF2 r * u.b + F4.ofF2 s * u.b
      rw [map_add, add_mul]
  zero_smul u := by
    ext
    · change (0 : ZMod 2) * u.a = 0; simp
    · change (0 : ZMod 2) * u.c = 0; simp
    · change F4.ofF2 0 * u.b = 0; simp

lemma neg_eq_self (u : H2F4) : -u = u := rfl

lemma add_self_zero (u : H2F4) : u + u = 0 := by
  have := neg_add_cancel u
  rwa [neg_eq_self] at this

/-- Embedding of `H2F4` into `2 × 2` matrices over `𝔽₄`. -/
def toMat2 (u : H2F4) : Matrix (Fin 2) (Fin 2) F4 :=
  !![F4.ofF2 u.a, u.b; F4.conj u.b, F4.ofF2 u.c]

lemma toMat2_injective : Function.Injective toMat2 := by
  intro u v h
  have h00 : F4.ofF2 u.a = F4.ofF2 v.a := congr_fun (congr_fun h 0) 0
  have h11 : F4.ofF2 u.c = F4.ofF2 v.c := congr_fun (congr_fun h 1) 1
  have h01 : u.b = v.b := congr_fun (congr_fun h 0) 1
  exact H2F4.ext (F4.ofF2_injective h00) (F4.ofF2_injective h11) h01

lemma toMat2_zero : toMat2 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma toMat2_add (u v : H2F4) : toMat2 (u + v) = toMat2 u + toMat2 v := by
  ext i j
  fin_cases i <;> fin_cases j
  · change F4.ofF2 (u.a + v.a) = F4.ofF2 u.a + F4.ofF2 v.a; exact map_add F4.ofF2 _ _
  · rfl
  · exact F4.conj_add u.b v.b
  · change F4.ofF2 (u.c + v.c) = F4.ofF2 u.c + F4.ofF2 v.c; exact map_add F4.ofF2 _ _

lemma toMat2_hermitian (u : H2F4) :
    Matrix.map (toMat2 u)ᵀ F4.conj = toMat2 u := by
  rcases u with ⟨a, c, b⟩
  revert a c b
  decide

/-- Quadratic Jordan pair operation `Q(x) y = x y x`. -/
def Q (x y : H2F4) : H2F4 where
  a := x.a * y.a + F4.traceF2 (F4.ofF2 x.a * y.b * F4.conj x.b) + F4.normF2 x.b * y.c
  c := F4.normF2 x.b * y.a + F4.traceF2 (F4.ofF2 x.c * F4.conj y.b * x.b) + x.c * y.c
  b := F4.ofF2 (x.a * y.a) * x.b + x.b * F4.conj y.b * x.b +
       F4.ofF2 x.a * y.b * F4.ofF2 x.c + x.b * F4.ofF2 (y.c * x.c)

/-- Trilinear Jordan pair product `{x, y, z} = x y z + z y x`. -/
def T (x y z : H2F4) : H2F4 :=
  Q (x + z) y + Q x y + Q z y

lemma toMat2_Q (x y : H2F4) : toMat2 (Q x y) = toMat2 x * toMat2 y * toMat2 x := by
  rcases x with ⟨xa, xc, xb⟩
  rcases y with ⟨ya, yc, yb⟩
  rcases zmod2_cases xa with rfl | rfl <;> rcases zmod2_cases xc with rfl | rfl <;>
    rcases zmod2_cases ya with rfl | rfl <;> rcases zmod2_cases yc with rfl | rfl <;>
    revert xb yb <;> decide

lemma mat2_add_self (M : Matrix (Fin 2) (Fin 2) F4) : M + M = 0 := by
  ext i j; exact F4.add_self_eq_zero (M i j)

lemma toMat2_T (x y z : H2F4) :
    toMat2 (T x y z) = toMat2 x * toMat2 y * toMat2 z + toMat2 z * toMat2 y * toMat2 x := by
  unfold T
  rw [toMat2_add, toMat2_add, toMat2_Q, toMat2_Q, toMat2_Q, toMat2_add]
  set X := toMat2 x
  set Y := toMat2 y
  set Z := toMat2 z
  have h1 : (X + Z) * Y * (X + Z) = X * Y * X + X * Y * Z + Z * Y * X + Z * Y * Z := by
    simp only [add_mul, mul_add]
    abel
  rw [h1]
  have hX : X * Y * X + X * Y * X = 0 := mat2_add_self _
  have hZ : Z * Y * Z + Z * Y * Z = 0 := mat2_add_self _
  calc X * Y * X + X * Y * Z + Z * Y * X + Z * Y * Z + X * Y * X + Z * Y * Z
      = (X * Y * X + X * Y * X) + (X * Y * Z + Z * Y * X) + (Z * Y * Z + Z * Y * Z) := by abel
    _ = X * Y * Z + Z * Y * X := by rw [hX, hZ, zero_add, add_zero]

/-- Linearization identity `Q(x + z) y - Q(x) y - Q(z) y = {x, y, z}`. -/
lemma Q_linearization (x y z : H2F4) : Q (x + z) y - Q x y - Q z y = T x y z := rfl

/-- Jordan pair identity (JP1): `{x, y, Q(x) z} = Q(x) {y, x, z}`. -/
theorem jordan_pair_JP1 (x y z : H2F4) : T x y (Q x z) = Q x (T y x z) := by
  apply toMat2_injective
  rw [toMat2_T, toMat2_Q, toMat2_Q, toMat2_T]
  simp only [mul_add, add_mul, mul_assoc]

/-- Jordan pair identity (JP2): `{Q(x) y, y, z} = {x, Q(y) x, z}`. -/
theorem jordan_pair_JP2 (x y z : H2F4) : T (Q x y) y z = T x (Q y x) z := by
  apply toMat2_injective
  rw [toMat2_T, toMat2_Q, toMat2_T, toMat2_Q]
  simp only [mul_assoc]

/-- Jordan pair identity (JP3): `Q(Q(x) y) z = Q(x) Q(y) Q(x) z`. -/
theorem jordan_pair_JP3 (x y z : H2F4) : Q (Q x y) z = Q x (Q y (Q x z)) := by
  apply toMat2_injective
  rw [toMat2_Q, toMat2_Q, toMat2_Q, toMat2_Q, toMat2_Q]
  simp only [mul_assoc]

lemma Q_add_right (x y z : H2F4) : Q x (y + z) = Q x y + Q x z := by
  apply toMat2_injective
  rw [toMat2_Q, toMat2_add, toMat2_add, toMat2_Q, toMat2_Q]
  simp only [mul_add, add_mul]

lemma T_add_right (x y z₁ z₂ : H2F4) : T x y (z₁ + z₂) = T x y z₁ + T x y z₂ := by
  apply toMat2_injective
  rw [toMat2_T, toMat2_add, toMat2_add, toMat2_T, toMat2_T]
  simp only [mul_add, add_mul]
  abel

lemma Q_zero_left (y : H2F4) : Q 0 y = 0 := by
  apply toMat2_injective; simp [toMat2_Q, toMat2_zero]

lemma Q_zero_right (x : H2F4) : Q x 0 = 0 := by
  apply toMat2_injective; simp [toMat2_Q, toMat2_zero]

lemma T_zero_left (y z : H2F4) : T 0 y z = 0 := by
  apply toMat2_injective; simp [toMat2_T, toMat2_zero]

lemma T_zero_mid (x z : H2F4) : T x 0 z = 0 := by
  apply toMat2_injective; simp [toMat2_T, toMat2_zero]

lemma T_zero_right (x y : H2F4) : T x y 0 = 0 := by
  apply toMat2_injective; simp [toMat2_T, toMat2_zero]

/-- Standard `𝔽₂`-basis elements of `V = H₂(𝔽₄, *)`. -/
def h11 : H2F4 := ⟨1, 0, 0⟩
def h22 : H2F4 := ⟨0, 1, 0⟩
def h12 (b : F4) : H2F4 := ⟨0, 0, b⟩
def h12_1 : H2F4 := h12 F4.one
def h12_w : H2F4 := h12 F4.omega
def h12_w2 : H2F4 := h12 F4.omega2

lemma decomp_basis (u : H2F4) :
    u = u.a • h11 + u.c • h22 +
      (match u.b with
        | .zero => 0
        | .one => h12_1
        | .omega => h12_w
        | .omega2 => h12_1 + h12_w) := by
  rcases u with ⟨a, c, b⟩
  fin_cases a <;> fin_cases c <;> cases b <;> rfl

lemma decomp3 (u : H2F4) : u = (u.a • h11 + u.c • h22) + h12 u.b := by
  revert u; decide

lemma card_H2F4 : Fintype.card H2F4 = 16 := by decide

end H2F4

/-! ## Section 2b: Strict Jordan Pair Identities Under Arbitrary Scalar Extensions -/

/-- Scalar extension `𝔽₄ ⊗_{𝔽₂} R ≅ R[ω]/(ω² - ω - 1)` for any commutative `𝔽₂`-algebra `R`. -/
@[ext]
structure F4Ext (R : Type*) where
  c0 : R
  c1 : R

namespace F4Ext

variable {R : Type*} [CommRing R]

instance : Zero (F4Ext R) := ⟨⟨0, 0⟩⟩
instance : One (F4Ext R) := ⟨⟨1, 0⟩⟩
instance : Add (F4Ext R) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg (F4Ext R) := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩
instance : Sub (F4Ext R) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
instance : Mul (F4Ext R) :=
  ⟨fun x y => ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1⟩⟩

@[simp] lemma zero_c0 : (0 : F4Ext R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : F4Ext R).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : F4Ext R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : F4Ext R).c1 = 0 := rfl
@[simp] lemma add_c0 (x y : F4Ext R) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : F4Ext R) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma neg_c0 (x : F4Ext R) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : F4Ext R) : (-x).c1 = -x.c1 := rfl
@[simp] lemma sub_c0 (x y : F4Ext R) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : F4Ext R) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma mul_c0 (x y : F4Ext R) : (x * y).c0 = x.c0 * y.c0 + x.c1 * y.c1 := rfl
@[simp] lemma mul_c1 (x y : F4Ext R) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1 := rfl

instance : CommRing (F4Ext R) where
  add_assoc a b c := by apply F4Ext.ext <;> simp only [add_c0, add_c1] <;> ring
  zero_add a := by apply F4Ext.ext <;> simp only [add_c0, add_c1, zero_c0, zero_c1] <;> ring
  add_zero a := by apply F4Ext.ext <;> simp only [add_c0, add_c1, zero_c0, zero_c1] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    apply F4Ext.ext <;> simp only [add_c0, add_c1, neg_c0, neg_c1, zero_c0, zero_c1] <;> ring
  add_comm a b := by apply F4Ext.ext <;> simp only [add_c0, add_c1] <;> ring
  left_distrib a b c := by
    apply F4Ext.ext <;> simp only [mul_c0, mul_c1, add_c0, add_c1] <;> ring
  right_distrib a b c := by
    apply F4Ext.ext <;> simp only [mul_c0, mul_c1, add_c0, add_c1] <;> ring
  zero_mul a := by
    apply F4Ext.ext <;> simp only [mul_c0, mul_c1, zero_c0, zero_c1] <;> ring
  mul_zero a := by
    apply F4Ext.ext <;> simp only [mul_c0, mul_c1, zero_c0, zero_c1] <;> ring
  mul_assoc a b c := by apply F4Ext.ext <;> simp only [mul_c0, mul_c1] <;> ring
  one_mul a := by
    apply F4Ext.ext <;> simp only [mul_c0, mul_c1, one_c0, one_c1] <;> ring
  mul_one a := by
    apply F4Ext.ext <;> simp only [mul_c0, mul_c1, one_c0, one_c1] <;> ring
  mul_comm a b := by apply F4Ext.ext <;> simp only [mul_c0, mul_c1] <;> ring
  sub_eq_add_neg a b := by
    apply F4Ext.ext <;> simp only [sub_c0, sub_c1, add_c0, add_c1, neg_c0, neg_c1] <;> ring

def ofR (r : R) : F4Ext R := ⟨r, 0⟩
def conj (x : F4Ext R) : F4Ext R := ⟨x.c0 + x.c1, x.c1⟩
def traceR (x : F4Ext R) : R := x.c1
def normR (x : F4Ext R) : R := x.c0 * x.c0 + x.c0 * x.c1 + x.c1 * x.c1

lemma ofR_injective : Function.Injective (ofR (R := R)) := by
  intro r s h; exact congr_arg F4Ext.c0 h

lemma two_eq_zero_of_alg [Algebra (ZMod 2) R] : (2 : R) = 0 := by
  have h : algebraMap (ZMod 2) R (1 + 1) = algebraMap (ZMod 2) R 0 := by
    congr 1
  rw [map_add, map_one, map_zero] at h
  calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 0 := h

lemma add_self_eq_zero [Algebra (ZMod 2) R] (x : F4Ext R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := two_eq_zero_of_alg
  ext
  · change x.c0 + x.c0 = 0
    calc x.c0 + x.c0 = 2 * x.c0 := by ring
      _ = 0 := by rw [h2, zero_mul]
  · change x.c1 + x.c1 = 0
    calc x.c1 + x.c1 = 2 * x.c1 := by ring
      _ = 0 := by rw [h2, zero_mul]

end F4Ext

/-- Scalar extension `H₂(𝔽₄ ⊗_{𝔽₂} R, *)` for any commutative `𝔽₂`-algebra `R`. -/
@[ext]
structure H2Ext (R : Type*) where
  a : R
  c : R
  b : F4Ext R

namespace H2Ext

variable {R : Type*} [CommRing R]

instance : Zero (H2Ext R) := ⟨⟨0, 0, 0⟩⟩
instance : Add (H2Ext R) := ⟨fun x y => ⟨x.a + y.a, x.c + y.c, x.b + y.b⟩⟩
instance : Neg (H2Ext R) := ⟨fun x => ⟨-x.a, -x.c, -x.b⟩⟩
instance : Sub (H2Ext R) := ⟨fun x y => ⟨x.a - y.a, x.c - y.c, x.b - y.b⟩⟩

lemma add_a (x y : H2Ext R) : (x + y).a = x.a + y.a := rfl
lemma add_c (x y : H2Ext R) : (x + y).c = x.c + y.c := rfl
lemma add_b (x y : H2Ext R) : (x + y).b = x.b + y.b := rfl
lemma sub_a (x y : H2Ext R) : (x - y).a = x.a - y.a := rfl
lemma sub_c (x y : H2Ext R) : (x - y).c = x.c - y.c := rfl
lemma sub_b (x y : H2Ext R) : (x - y).b = x.b - y.b := rfl

def toMat2Ext (u : H2Ext R) : Matrix (Fin 2) (Fin 2) (F4Ext R)
  | 0, 0 => F4Ext.ofR u.a
  | 0, 1 => u.b
  | 1, 0 => F4Ext.conj u.b
  | 1, 1 => F4Ext.ofR u.c

lemma toMat2Ext_injective : Function.Injective (toMat2Ext (R := R)) := by
  intro u v h
  have h00 : F4Ext.ofR u.a = F4Ext.ofR v.a := congr_fun (congr_fun h 0) 0
  have h11 : F4Ext.ofR u.c = F4Ext.ofR v.c := congr_fun (congr_fun h 1) 1
  have h01 : u.b = v.b := congr_fun (congr_fun h 0) 1
  exact H2Ext.ext (F4Ext.ofR_injective h00) (F4Ext.ofR_injective h11) h01

/-- Quadratic map `Q_R(x) y` on the scalar extension `H₂(𝔽₄ ⊗_{𝔽₂} R, *)` (unsimplified polynomial form). -/
def QExt (x y : H2Ext R) : H2Ext R where
  a := x.a * x.a * y.a + F4Ext.traceR (F4Ext.ofR x.a * y.b * F4Ext.conj x.b) + F4Ext.normR x.b * y.c
  c := F4Ext.normR x.b * y.a + F4Ext.traceR (F4Ext.ofR x.c * F4Ext.conj y.b * x.b) + x.c * x.c * y.c
  b := F4Ext.ofR (x.a * y.a) * x.b + x.b * F4Ext.conj y.b * x.b +
       F4Ext.ofR x.a * y.b * F4Ext.ofR x.c + x.b * F4Ext.ofR (y.c * x.c)

/-- Trilinear product `{x, y, z}_R = Q_R(x + z) y - Q_R(x) y - Q_R(z) y`. -/
def TExt (x y z : H2Ext R) : H2Ext R :=
  QExt (x + z) y - QExt x y - QExt z y

lemma toMat2Ext_add (u v : H2Ext R) :
    toMat2Ext (u + v) = toMat2Ext u + toMat2Ext v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (apply F4Ext.ext <;>
      simp only [Matrix.add_apply, toMat2Ext, F4Ext.ofR, F4Ext.conj,
        add_a, add_c, add_b, F4Ext.add_c0, F4Ext.add_c1] <;>
      ring)

lemma toMat2Ext_sub (u v : H2Ext R) :
    toMat2Ext (u - v) = toMat2Ext u - toMat2Ext v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (apply F4Ext.ext <;>
      simp only [Matrix.sub_apply, toMat2Ext, F4Ext.ofR, F4Ext.conj,
        sub_a, sub_c, sub_b, F4Ext.sub_c0, F4Ext.sub_c1] <;>
      ring)

lemma toMat2Ext_QExt [Algebra (ZMod 2) R] (x y : H2Ext R) :
    toMat2Ext (QExt x y) = toMat2Ext x * toMat2Ext y * toMat2Ext x := by
  have h2 : (2 : R) = 0 := F4Ext.two_eq_zero_of_alg
  rcases x with ⟨xa, xc, ⟨xb0, xb1⟩⟩
  rcases y with ⟨ya, yc, ⟨yb0, yb1⟩⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · apply F4Ext.ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, toMat2Ext, QExt,
        F4Ext.ofR, F4Ext.conj, F4Ext.traceR, F4Ext.normR,
        F4Ext.add_c0, F4Ext.add_c1, F4Ext.mul_c0, F4Ext.mul_c1]
    · linear_combination (-xa * xb0 * yb0) * h2
    · linear_combination
        (-(xb1 ^ 2 * yc + xb0 * xb1 * yc + 2 * xa * xb1 * yb1 + xa * xb1 * yb0 +
          xa * xb0 * yb1)) * h2
  · apply F4Ext.ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, toMat2Ext, QExt,
        F4Ext.ofR, F4Ext.conj, F4Ext.traceR, F4Ext.normR,
        F4Ext.add_c0, F4Ext.add_c1, F4Ext.mul_c0, F4Ext.mul_c1] <;>
      ring
  · apply F4Ext.ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, toMat2Ext, QExt,
        F4Ext.ofR, F4Ext.conj, F4Ext.traceR, F4Ext.normR,
        F4Ext.add_c0, F4Ext.add_c1, F4Ext.mul_c0, F4Ext.mul_c1]
    · linear_combination (xb1 ^ 2 * yb1 + 2 * xb0 * xb1 * yb1 + xb0 ^ 2 * yb1) * h2
    · linear_combination (-(xb1 ^ 2 * yb1 + xb1 ^ 2 * yb0)) * h2
  · apply F4Ext.ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, toMat2Ext, QExt,
        F4Ext.ofR, F4Ext.conj, F4Ext.traceR, F4Ext.normR,
        F4Ext.add_c0, F4Ext.add_c1, F4Ext.mul_c0, F4Ext.mul_c1]
    · linear_combination (-xc * xb0 * yb0) * h2
    · linear_combination
        (-(xb1 ^ 2 * ya + xb0 * xb1 * ya + 2 * xc * xb1 * yb1 + xc * xb1 * yb0 +
          xc * xb0 * yb1)) * h2

lemma toMat2Ext_TExt [Algebra (ZMod 2) R] (x y z : H2Ext R) :
    toMat2Ext (TExt x y z) =
      toMat2Ext x * toMat2Ext y * toMat2Ext z + toMat2Ext z * toMat2Ext y * toMat2Ext x := by
  unfold TExt
  rw [toMat2Ext_sub, toMat2Ext_sub, toMat2Ext_QExt, toMat2Ext_QExt, toMat2Ext_QExt, toMat2Ext_add]
  simp only [add_mul, mul_add]
  abel

/-- Strict Jordan pair identity (JP1) over every commutative `𝔽₂`-algebra scalar extension `R`. -/
theorem jordan_pair_JP1_ext [Algebra (ZMod 2) R] (x y z : H2Ext R) :
    TExt x y (QExt x z) = QExt x (TExt y x z) := by
  apply toMat2Ext_injective
  rw [toMat2Ext_TExt, toMat2Ext_QExt, toMat2Ext_QExt, toMat2Ext_TExt]
  simp only [mul_add, add_mul, mul_assoc]

/-- Strict Jordan pair identity (JP2) over every commutative `𝔽₂`-algebra scalar extension `R`. -/
theorem jordan_pair_JP2_ext [Algebra (ZMod 2) R] (x y z : H2Ext R) :
    TExt (QExt x y) y z = TExt x (QExt y x) z := by
  apply toMat2Ext_injective
  rw [toMat2Ext_TExt, toMat2Ext_QExt, toMat2Ext_TExt, toMat2Ext_QExt]
  simp only [mul_assoc]

/-- Strict Jordan pair identity (JP3) over every commutative `𝔽₂`-algebra scalar extension `R`. -/
theorem jordan_pair_JP3_ext [Algebra (ZMod 2) R] (x y z : H2Ext R) :
    QExt (QExt x y) z = QExt x (QExt y (QExt x z)) := by
  apply toMat2Ext_injective
  rw [toMat2Ext_QExt, toMat2Ext_QExt, toMat2Ext_QExt, toMat2Ext_QExt, toMat2Ext_QExt]
  simp only [mul_assoc]

/-- Canonical identification `𝔽₄ ⊗_{𝔽₂} 𝔽₂ ≃ 𝔽₄`. -/
def f4OfExt (x : F4Ext (ZMod 2)) : F4 :=
  F4.ofF2 x.c0 + F4.ofF2 x.c1 * F4.omega

/-- Canonical identification `H₂(𝔽₄ ⊗_{𝔽₂} 𝔽₂, *) → H₂(𝔽₄, *)`. -/
def toH2F4 (u : H2Ext (ZMod 2)) : H2F4 :=
  ⟨u.a, u.c, f4OfExt u.b⟩

/-- `H2Ext (ZMod 2)` recovers `H2F4` with identical quadratic and trilinear operations. -/
theorem toH2F4_QExt (x y : H2Ext (ZMod 2)) :
    toH2F4 (QExt x y) = H2F4.Q (toH2F4 x) (toH2F4 y) := by
  rcases x with ⟨xa, xc, ⟨xb0, xb1⟩⟩
  rcases y with ⟨ya, yc, ⟨yb0, yb1⟩⟩
  fin_cases xa <;> fin_cases xc <;> fin_cases xb0 <;> fin_cases xb1 <;>
    fin_cases ya <;> fin_cases yc <;> fin_cases yb0 <;> fin_cases yb1 <;> rfl

theorem toH2F4_TExt (x y z : H2Ext (ZMod 2)) :
    toH2F4 (TExt x y z) = H2F4.T (toH2F4 x) (toH2F4 y) (toH2F4 z) := by
  have hadd : ∀ u v : H2Ext (ZMod 2), toH2F4 (u + v) = toH2F4 u + toH2F4 v := by
    intro ⟨ua, uc, ⟨ub0, ub1⟩⟩ ⟨va, vc, ⟨vb0, vb1⟩⟩
    fin_cases ua <;> fin_cases uc <;> fin_cases ub0 <;> fin_cases ub1 <;>
      fin_cases va <;> fin_cases vc <;> fin_cases vb0 <;> fin_cases vb1 <;> rfl
  have hsub : ∀ u v : H2Ext (ZMod 2), toH2F4 (u - v) = toH2F4 u + toH2F4 v := by
    intro ⟨ua, uc, ⟨ub0, ub1⟩⟩ ⟨va, vc, ⟨vb0, vb1⟩⟩
    fin_cases ua <;> fin_cases uc <;> fin_cases ub0 <;> fin_cases ub1 <;>
      fin_cases va <;> fin_cases vc <;> fin_cases vb0 <;> fin_cases vb1 <;> rfl
  unfold TExt H2F4.T
  rw [hsub, hsub, toH2F4_QExt, toH2F4_QExt, toH2F4_QExt, hadd]

end H2Ext

/-! ## Section 3: Exact Centroid `Γ(V) ≅ 𝔽₂` -/

/-- Element of the centroid `Γ(V)` of the Jordan pair `V = H₂(𝔽₄, *)`
(pairs of additive endomorphisms commuting with `Q` and `{·,·,·}`). -/
@[ext]
structure Centroid : Type where
  tPlus : H2F4 →+ H2F4
  tMinus : H2F4 →+ H2F4
  q_plus : ∀ x y, tPlus (H2F4.Q x y) = H2F4.Q x (tMinus y)
  q_minus : ∀ x y, tMinus (H2F4.Q x y) = H2F4.Q x (tPlus y)
  tril_plus_left : ∀ x y z, tPlus (H2F4.T x y z) = H2F4.T (tPlus x) y z
  tril_plus_mid : ∀ x y z, tPlus (H2F4.T x y z) = H2F4.T x (tMinus y) z
  tril_plus_right : ∀ x y z, tPlus (H2F4.T x y z) = H2F4.T x y (tPlus z)
  tril_minus_left : ∀ x y z, tMinus (H2F4.T x y z) = H2F4.T (tMinus x) y z
  tril_minus_mid : ∀ x y z, tMinus (H2F4.T x y z) = H2F4.T x (tPlus y) z
  tril_minus_right : ∀ x y z, tMinus (H2F4.T x y z) = H2F4.T x y (tMinus z)

/-- Scalar multiplication by `λ ∈ 𝔽₂` as an element of the centroid `Γ(V)`. -/
def Centroid.ofScalar (lam : ZMod 2) : Centroid where
  tPlus :=
    { toFun := fun x => lam • x
      map_zero' := smul_zero lam
      map_add' := smul_add lam }
  tMinus :=
    { toFun := fun x => lam • x
      map_zero' := smul_zero lam
      map_add' := smul_add lam }
  q_plus x y := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.Q_zero_right]
    · simp
  q_minus x y := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.Q_zero_right]
    · simp
  tril_plus_left x y z := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.T_zero_left]
    · simp
  tril_plus_mid x y z := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.T_zero_mid]
    · simp
  tril_plus_right x y z := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.T_zero_right]
    · simp
  tril_minus_left x y z := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.T_zero_left]
    · simp
  tril_minus_mid x y z := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.T_zero_mid]
    · simp
  tril_minus_right x y z := by
    rcases zmod2_cases lam with rfl | rfl
    · simp [H2F4.T_zero_right]
    · simp

/-- Exact centroid theorem (Lemma 1): `Γ(V) = 𝔽₂`. Every centroid element is scalar
multiplication by a unique `λ ∈ 𝔽₂`. -/
theorem centroid_eq_F2 (c : Centroid) :
    ∃! lam : ZMod 2, c = Centroid.ofScalar lam := by
  have hQ11 : ∀ u : H2F4, H2F4.Q H2F4.h11 u = u.a • H2F4.h11 := by decide
  have hT11 : ∀ b : F4, H2F4.T H2F4.h11 H2F4.h11 (H2F4.h12 b) = H2F4.h12 b := by decide
  have hQ12 : H2F4.Q H2F4.h12_1 H2F4.h11 = H2F4.h22 := by decide
  have hQl : ∀ l : ZMod 2, H2F4.Q H2F4.h11 (l • H2F4.h11) = l • H2F4.h11 := by decide
  have hTl : ∀ (l : ZMod 2) (b : F4),
      H2F4.T (l • H2F4.h11) H2F4.h11 (H2F4.h12 b) = l • H2F4.h12 b := by decide
  have hQ12l : ∀ l : ZMod 2, H2F4.Q H2F4.h12_1 (l • H2F4.h11) = l • H2F4.h22 := by decide
  have h1 : H2F4.Q H2F4.h11 H2F4.h11 = H2F4.h11 := by decide
  obtain ⟨lam, hlam⟩ : ∃ l : ZMod 2, (c.tMinus H2F4.h11).a = l := ⟨_, rfl⟩
  have hp11 : c.tPlus H2F4.h11 = lam • H2F4.h11 :=
    calc c.tPlus H2F4.h11 = c.tPlus (H2F4.Q H2F4.h11 H2F4.h11) := by rw [h1]
      _ = H2F4.Q H2F4.h11 (c.tMinus H2F4.h11) := c.q_plus _ _
      _ = lam • H2F4.h11 := by rw [hQ11, hlam]
  have hm11 : c.tMinus H2F4.h11 = lam • H2F4.h11 :=
    calc c.tMinus H2F4.h11 = c.tMinus (H2F4.Q H2F4.h11 H2F4.h11) := by rw [h1]
      _ = H2F4.Q H2F4.h11 (c.tPlus H2F4.h11) := c.q_minus _ _
      _ = lam • H2F4.h11 := by rw [hp11, hQl]
  have hp12 : ∀ b : F4, c.tPlus (H2F4.h12 b) = lam • H2F4.h12 b := fun b =>
    calc c.tPlus (H2F4.h12 b) = c.tPlus (H2F4.T H2F4.h11 H2F4.h11 (H2F4.h12 b)) := by rw [hT11 b]
      _ = H2F4.T (c.tPlus H2F4.h11) H2F4.h11 (H2F4.h12 b) := c.tril_plus_left _ _ _
      _ = lam • H2F4.h12 b := by rw [hp11, hTl]
  have hm12 : ∀ b : F4, c.tMinus (H2F4.h12 b) = lam • H2F4.h12 b := fun b =>
    calc c.tMinus (H2F4.h12 b) = c.tMinus (H2F4.T H2F4.h11 H2F4.h11 (H2F4.h12 b)) := by rw [hT11 b]
      _ = H2F4.T (c.tMinus H2F4.h11) H2F4.h11 (H2F4.h12 b) := c.tril_minus_left _ _ _
      _ = lam • H2F4.h12 b := by rw [hm11, hTl]
  have hp22 : c.tPlus H2F4.h22 = lam • H2F4.h22 :=
    calc c.tPlus H2F4.h22 = c.tPlus (H2F4.Q H2F4.h12_1 H2F4.h11) := by rw [hQ12]
      _ = H2F4.Q H2F4.h12_1 (c.tMinus H2F4.h11) := c.q_plus _ _
      _ = lam • H2F4.h22 := by rw [hm11, hQ12l]
  have hm22 : c.tMinus H2F4.h22 = lam • H2F4.h22 :=
    calc c.tMinus H2F4.h22 = c.tMinus (H2F4.Q H2F4.h12_1 H2F4.h11) := by rw [hQ12]
      _ = H2F4.Q H2F4.h12_1 (c.tPlus H2F4.h11) := c.q_minus _ _
      _ = lam • H2F4.h22 := by rw [hp11, hQ12l]
  have hdecomp : ∀ u : H2F4, u = u.a • H2F4.h11 + u.c • H2F4.h22 + H2F4.h12 u.b := by
    decide
  have hAll : ∀ (f : H2F4 →+ H2F4),
      f H2F4.h11 = lam • H2F4.h11 →
      f H2F4.h22 = lam • H2F4.h22 →
      (∀ b, f (H2F4.h12 b) = lam • H2F4.h12 b) →
      ∀ u, f u = lam • u := by
    intro f hf11 hf22 hf12 u
    have hsm : ∀ (r : ZMod 2) (v : H2F4), f v = lam • v → f (r • v) = lam • (r • v) := by
      intro r v hv
      rcases zmod2_cases r with rfl | rfl
      · simp
      · simpa using hv
    rw [hdecomp u, map_add, map_add, hf12, hsm _ _ hf11, hsm _ _ hf22, smul_add, smul_add]
  refine ⟨lam, ?_, ?_⟩
  · apply Centroid.ext
    · exact AddMonoidHom.ext fun u => hAll c.tPlus hp11 hp22 hp12 u
    · exact AddMonoidHom.ext fun u => hAll c.tMinus hm11 hm22 hm12 u
  · intro mu hmu
    have heq : mu • H2F4.h11 = lam • H2F4.h11 := by
      have h := hp11
      rw [hmu] at h
      exact h
    have key : ∀ m l : ZMod 2, m • H2F4.h11 = l • H2F4.h11 → m = l := by decide
    exact key mu lam heq

/-- Explicit equivalence `Centroid ≃ ZMod 2`. -/
def centroidEquivF2 : Centroid ≃ ZMod 2 where
  toFun c := (c.tMinus H2F4.h11).a
  invFun := Centroid.ofScalar
  left_inv c := by
    obtain ⟨lam, hc, _⟩ := centroid_eq_F2 c
    subst hc
    fin_cases lam <;> rfl
  right_inv lam := by fin_cases lam <;> rfl

/-! ## Section 4: Fully Idempotent `C₂^her`-Division Grading and Root-Space Dimensions -/

/-- The `1`-part `R₁ = {2ε₁, ε₁ + ε₂, 2ε₂}` of the `3`-graded root system `C₂^her`. -/
inductive Root1 : Type
  | twoE1
  | e1PlusE2
  | twoE2
  deriving DecidableEq, Repr

namespace Root1

def equivFin3 : Root1 ≃ Fin 3 where
  toFun
    | twoE1 => 0
    | e1PlusE2 => 1
    | twoE2 => 2
  invFun
    | 0 => twoE1
    | 1 => e1PlusE2
    | 2 => twoE2
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Root1 := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Root vectors in `ℤ × ℤ`. -/
def vec : Root1 → ℤ × ℤ
  | twoE1 => (2, 0)
  | e1PlusE2 => (1, 1)
  | twoE2 => (0, 2)

/-- Coroot vectors `α^∨` in `ℤ × ℤ` for `C₂`. -/
def coroot : Root1 → ℤ × ℤ
  | twoE1 => (1, 0)
  | e1PlusE2 => (1, 1)
  | twoE2 => (0, 1)

/-- Standard Euclidean inner product on `ℤ × ℤ`. -/
def dot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

/-- Orthogonality of roots in `R₁`. -/
def perp (α β : Root1) : Prop := dot (vec α) (vec β) = 0

instance : DecidableRel perp := fun α β => inferInstanceAs (Decidable (dot (vec α) (vec β) = 0))

/-- Cartan pairing `⟨β, α^∨⟩`. -/
def cartanPairing (β α : Root1) : ℕ :=
  (dot (vec β) (coroot α)).toNat

/-- Lookup of a weight vector in `R₁`. -/
def ofVec? : ℤ × ℤ → Option Root1
  | (2, 0) => some twoE1
  | (1, 1) => some e1PlusE2
  | (0, 2) => some twoE2
  | _ => none

end Root1

/-- The `C₂^her` root spaces `V_α ⊆ H2F4` as `𝔽₂`-submodules. -/
def VRoot : Root1 → Submodule (ZMod 2) H2F4
  | .twoE1 =>
    { carrier := {u | u.c = 0 ∧ u.b = 0}
      add_mem' := fun {u v} hu hv => by
        obtain ⟨h1, h2⟩ := hu
        obtain ⟨h3, h4⟩ := hv
        exact ⟨show u.c + v.c = 0 by simp [h1, h3], show u.b + v.b = 0 by simp [h2, h4]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r {u} hu => by
        obtain ⟨h1, h2⟩ := hu
        exact ⟨show r * u.c = 0 by simp [h1], show F4.ofF2 r * u.b = 0 by simp [h2]⟩ }
  | .e1PlusE2 =>
    { carrier := {u | u.a = 0 ∧ u.c = 0}
      add_mem' := fun {u v} hu hv => by
        obtain ⟨h1, h2⟩ := hu
        obtain ⟨h3, h4⟩ := hv
        exact ⟨show u.a + v.a = 0 by simp [h1, h3], show u.c + v.c = 0 by simp [h2, h4]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r {u} hu => by
        obtain ⟨h1, h2⟩ := hu
        exact ⟨show r * u.a = 0 by simp [h1], show r * u.c = 0 by simp [h2]⟩ }
  | .twoE2 =>
    { carrier := {u | u.a = 0 ∧ u.b = 0}
      add_mem' := fun {u v} hu hv => by
        obtain ⟨h1, h2⟩ := hu
        obtain ⟨h3, h4⟩ := hv
        exact ⟨show u.a + v.a = 0 by simp [h1, h3], show u.b + v.b = 0 by simp [h2, h4]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r {u} hu => by
        obtain ⟨h1, h2⟩ := hu
        exact ⟨show r * u.a = 0 by simp [h1], show F4.ofF2 r * u.b = 0 by simp [h2]⟩ }

lemma mem_twoE1 {u : H2F4} : u ∈ VRoot .twoE1 ↔ u.c = 0 ∧ u.b = 0 := Iff.rfl

lemma mem_e12 {u : H2F4} : u ∈ VRoot .e1PlusE2 ↔ u.a = 0 ∧ u.c = 0 := Iff.rfl

lemma mem_twoE2 {u : H2F4} : u ∈ VRoot .twoE2 ↔ u.a = 0 ∧ u.b = 0 := Iff.rfl

lemma exists_of_mem_twoE1 {u : H2F4} (h : u ∈ VRoot .twoE1) : ∃ a : ZMod 2, u = ⟨a, 0, 0⟩ :=
  ⟨u.a, H2F4.ext rfl (mem_twoE1.1 h).1 (mem_twoE1.1 h).2⟩

lemma exists_of_mem_e12 {u : H2F4} (h : u ∈ VRoot .e1PlusE2) : ∃ b : F4, u = ⟨0, 0, b⟩ :=
  ⟨u.b, H2F4.ext (mem_e12.1 h).1 (mem_e12.1 h).2 rfl⟩

lemma exists_of_mem_twoE2 {u : H2F4} (h : u ∈ VRoot .twoE2) : ∃ c : ZMod 2, u = ⟨0, c, 0⟩ :=
  ⟨u.c, H2F4.ext (mem_twoE2.1 h).1 rfl (mem_twoE2.1 h).2⟩

instance (α : Root1) : DecidablePred (· ∈ VRoot α) := fun u =>
  match α with
  | .twoE1 => decidable_of_iff (u.c = 0 ∧ u.b = 0) mem_twoE1.symm
  | .e1PlusE2 => decidable_of_iff (u.a = 0 ∧ u.c = 0) mem_e12.symm
  | .twoE2 => decidable_of_iff (u.a = 0 ∧ u.b = 0) mem_twoE2.symm

/-- Direct sum decomposition `V = V_{2ε₁} ⊕ V_{ε₁+ε₂} ⊕ V_{2ε₂}`. -/
theorem root_direct_sum (u : H2F4) :
    ∃! t : VRoot .twoE1 × VRoot .e1PlusE2 × VRoot .twoE2,
      u = t.1.1 + t.2.1.1 + t.2.2.1 := by
  have key : ∀ (a c : ZMod 2) (b : F4),
      (⟨a, 0, 0⟩ + ⟨0, 0, b⟩ + ⟨0, c, 0⟩ : H2F4) = ⟨a, c, b⟩ := by decide
  refine ⟨(⟨⟨u.a, 0, 0⟩, mem_twoE1.2 ⟨rfl, rfl⟩⟩, ⟨⟨0, 0, u.b⟩, mem_e12.2 ⟨rfl, rfl⟩⟩,
    ⟨⟨0, u.c, 0⟩, mem_twoE2.2 ⟨rfl, rfl⟩⟩), (key u.a u.c u.b).symm, ?_⟩
  rintro ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ hu
  obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 h1
  obtain ⟨q, rfl⟩ := exists_of_mem_e12 h2
  obtain ⟨r, rfl⟩ := exists_of_mem_twoE2 h3
  have hu' : u = ⟨p, r, q⟩ := hu.trans (key p r q)
  subst hu'
  rfl

/-- Root grading condition `(RG1)` for `Q`: `Q(V_α) V_β ⊆ V_{2α - β}`. -/
theorem root_grading_RG1_Q (α β : Root1) (x y : H2F4)
    (hx : x ∈ VRoot α) (hy : y ∈ VRoot β) :
    match Root1.ofVec? (2 * (Root1.vec α).1 - (Root1.vec β).1,
                        2 * (Root1.vec α).2 - (Root1.vec β).2) with
    | some γ => H2F4.Q x y ∈ VRoot γ
    | none => H2F4.Q x y = 0 := by
  cases α <;> cases β <;>
    first
    | show H2F4.Q x y = 0
    | show H2F4.Q x y ∈ VRoot .twoE1
    | show H2F4.Q x y ∈ VRoot .e1PlusE2
    | show H2F4.Q x y ∈ VRoot .twoE2
  all_goals
    first
    | obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hx
    | obtain ⟨p, rfl⟩ := exists_of_mem_e12 hx
    | obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hx
  all_goals
    first
    | obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hy
    | obtain ⟨q, rfl⟩ := exists_of_mem_e12 hy
    | obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hy
  all_goals (clear hx hy; revert p q; decide)

/-- Root grading condition `(RG1)` for `{·,·,·}`: `{V_α, V_β, V_γ} ⊆ V_{α - β + γ}`. -/
theorem root_grading_RG1_T (α β γ : Root1) (x y z : H2F4)
    (hx : x ∈ VRoot α) (hy : y ∈ VRoot β) (hz : z ∈ VRoot γ) :
    match Root1.ofVec? ((Root1.vec α).1 - (Root1.vec β).1 + (Root1.vec γ).1,
                        (Root1.vec α).2 - (Root1.vec β).2 + (Root1.vec γ).2) with
    | some δ => H2F4.T x y z ∈ VRoot δ
    | none => H2F4.T x y z = 0 := by
  cases α <;> cases β <;> cases γ <;>
    first
    | show H2F4.T x y z = 0
    | show H2F4.T x y z ∈ VRoot .twoE1
    | show H2F4.T x y z ∈ VRoot .e1PlusE2
    | show H2F4.T x y z ∈ VRoot .twoE2
  all_goals
    first
    | obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hx
    | obtain ⟨p, rfl⟩ := exists_of_mem_e12 hx
    | obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hx
  all_goals
    first
    | obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hy
    | obtain ⟨q, rfl⟩ := exists_of_mem_e12 hy
    | obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hy
  all_goals
    first
    | obtain ⟨r, rfl⟩ := exists_of_mem_twoE1 hz
    | obtain ⟨r, rfl⟩ := exists_of_mem_e12 hz
    | obtain ⟨r, rfl⟩ := exists_of_mem_twoE2 hz
  all_goals (clear hx hy hz; revert p q r; decide)

/-- Root grading condition `(RG2)`: `{V_α, V_β, V} = 0` whenever `α ⊥ β`. -/
theorem root_grading_RG2 (α β : Root1) (hperp : α.perp β) (x y z : H2F4)
    (hx : x ∈ VRoot α) (hy : y ∈ VRoot β) :
    H2F4.T x y z = 0 := by
  cases α <;> cases β <;> try exact absurd hperp (by decide)
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hx
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hy
    rcases z with ⟨za, zc, zb⟩
    clear hx hy hperp
    revert p q za zc zb
    decide
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hx
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hy
    rcases z with ⟨za, zc, zb⟩
    clear hx hy hperp
    revert p q za zc zb
    decide

/-- Nonzero idempotents `e_α ∈ V_α` for `α ∈ R₁`. -/
def eRoot : Root1 → H2F4
  | .twoE1 => H2F4.h11
  | .e1PlusE2 => H2F4.h12_1
  | .twoE2 => H2F4.h22

lemma eRoot_mem (α : Root1) : eRoot α ∈ VRoot α := by cases α <;> decide

lemma eRoot_ne_zero (α : Root1) : eRoot α ≠ 0 := by cases α <;> decide

lemma eRoot_idempotent (α : Root1) : H2F4.Q (eRoot α) (eRoot α) = eRoot α := by
  cases α <;> decide

/-- Peirce spaces `V_k(e)` of a Jordan pair idempotent `e = (e, e)` (Neher Section 2.4(c)). -/
def peirceSpace (e : H2F4) : ℕ → Set H2F4
  | 2 => {x | H2F4.Q e (H2F4.Q e x) = x}
  | 1 => {x | H2F4.T e e x = x}
  | 0 => {x | H2F4.Q e x = 0 ∧ H2F4.T e e x = 0}
  | _ => ∅

lemma forall_root1 (P : Root1 → Prop) : (∀ α, P α) ↔ P .twoE1 ∧ P .e1PlusE2 ∧ P .twoE2 :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ α => by cases α <;> assumption⟩

/-- Full idempotency (Neher Eq. (2.6.2)): `V_β = ⋂_{α ∈ R₁} V_{⟨β, α^∨⟩}(e_α)`. -/
theorem fully_idempotent (β : Root1) (x : H2F4) :
    x ∈ VRoot β ↔ ∀ α : Root1, x ∈ peirceSpace (eRoot α) (Root1.cartanPairing β α) := by
  refine Iff.trans ?_ (forall_root1 _).symm
  cases β
  · show x ∈ VRoot .twoE1 ↔
      H2F4.Q H2F4.h11 (H2F4.Q H2F4.h11 x) = x ∧
      H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h12_1 x) = x ∧
      (H2F4.Q H2F4.h22 x = 0 ∧ H2F4.T H2F4.h22 H2F4.h22 x = 0)
    revert x; decide
  · show x ∈ VRoot .e1PlusE2 ↔
      H2F4.T H2F4.h11 H2F4.h11 x = x ∧
      H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h12_1 x) = x ∧
      H2F4.T H2F4.h22 H2F4.h22 x = x
    revert x; decide
  · show x ∈ VRoot .twoE2 ↔
      (H2F4.Q H2F4.h11 x = 0 ∧ H2F4.T H2F4.h11 H2F4.h11 x = 0) ∧
      H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h12_1 x) = x ∧
      H2F4.Q H2F4.h22 (H2F4.Q H2F4.h22 x) = x
    revert x; decide

/-- Division grading: for every `α ∈ R₁` and every nonzero `x ∈ V_α`,
the restriction `Q(x)|_{V_α} : V_α → V_α` is bijective (in fact an involution). -/
theorem division_grading (α : Root1) (x : H2F4) (hx : x ∈ VRoot α) (hne : x ≠ 0) :
    (∀ y ∈ VRoot α, H2F4.Q x y ∈ VRoot α) ∧
    (∀ y ∈ VRoot α, H2F4.Q x (H2F4.Q x y) = y) := by
  cases α
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hx
    clear hx
    constructor <;> intro y hy <;> obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hy <;> clear hy <;>
      revert p q <;> decide
  · obtain ⟨p, rfl⟩ := exists_of_mem_e12 hx
    clear hx
    constructor <;> intro y hy <;> obtain ⟨q, rfl⟩ := exists_of_mem_e12 hy <;> clear hy <;>
      revert p q <;> decide
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hx
    clear hx
    constructor <;> intro y hy <;> obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hy <;> clear hy <;>
      revert p q <;> decide

/-- Coordinates of `b ∈ 𝔽₄` in the `𝔽₂`-basis `(1, ω)`. -/
def f4ToVec : F4 → (Fin 2 → ZMod 2)
  | .zero => ![0, 0]
  | .one => ![1, 0]
  | .omega => ![0, 1]
  | .omega2 => ![1, 1]

lemma f4ToVec_add : ∀ b₁ b₂ : F4, f4ToVec (b₁ + b₂) = f4ToVec b₁ + f4ToVec b₂ := by decide

lemma f4ToVec_smul : ∀ (r : ZMod 2) (b : F4), f4ToVec (F4.ofF2 r * b) = r • f4ToVec b := by
  decide

lemma f4ToVec_inv : ∀ b : F4, F4.ofF2 (f4ToVec b 0) + F4.ofF2 (f4ToVec b 1) * F4.omega = b := by
  decide

lemma f4ToVec_ofF2 : ∀ a b : ZMod 2, f4ToVec (F4.ofF2 a + F4.ofF2 b * F4.omega) = ![a, b] := by
  decide

/-- Explicit `𝔽₂`-linear equivalence `V_{ε₁+ε₂} ≃ₗ[𝔽₂] (Fin 2 → 𝔽₂)`. -/
def shortRootEquiv : VRoot .e1PlusE2 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun u := f4ToVec u.1.b
  invFun v := ⟨⟨0, 0, F4.ofF2 (v 0) + F4.ofF2 (v 1) * F4.omega⟩, mem_e12.2 ⟨rfl, rfl⟩⟩
  map_add' x y := f4ToVec_add x.1.b y.1.b
  map_smul' r x := f4ToVec_smul r x.1.b
  left_inv u :=
    Subtype.ext (H2F4.ext (mem_e12.1 u.2).1.symm (mem_e12.1 u.2).2.symm (f4ToVec_inv u.1.b))
  right_inv v := by
    change f4ToVec (F4.ofF2 (v 0) + F4.ofF2 (v 1) * F4.omega) = v
    rw [f4ToVec_ofF2]
    funext i
    fin_cases i <;> rfl

/-- The short root space has `dim_{𝔽₂}(V_{ε₁+ε₂}) = 2`. -/
theorem finrank_short_root : Module.finrank (ZMod 2) (VRoot .e1PlusE2) = 2 := by
  rw [shortRootEquiv.finrank_eq, Module.finrank_fin_fun]

theorem finrank_short_root_ne_one : Module.finrank (ZMod 2) (VRoot .e1PlusE2) ≠ 1 := by
  rw [finrank_short_root]; decide

/-! ## Section 5: Faithful Steinberg Group `St(V, R)` and Perfection -/

/-- Generators of `St(V, R)`: `Sum.inl u` represents `x₊(u)` and `Sum.inr v` represents `x₋(v)`. -/
abbrev StGen := H2F4 ⊕ H2F4

/-- Free group word `x₊(u)`. -/
def xpW (u : H2F4) : FreeGroup StGen := FreeGroup.of (Sum.inl u)

/-- Free group word `x₋(v)`. -/
def xmW (v : H2F4) : FreeGroup StGen := FreeGroup.of (Sum.inr v)

/-- Neher's element `b(u, v) = x₋(v + Q_v u)⁻¹ x₊(u) x₋(v) x₊(u + Q_u v)⁻¹` in the free group. -/
def bW (u v : H2F4) : FreeGroup StGen :=
  (xmW (v + H2F4.Q v u))⁻¹ * xpW u * xmW v * (xpW (u + H2F4.Q u v))⁻¹

/-- Neher's defining relations `(St1)`, `(St2)`, `(St3)` (Section 2.7 of arXiv:1901.01313v1).
Note that `⁅g, h⁆ = g * h * g⁻¹ * h⁻¹` matches Neher's commutator `((g, h))`. -/
inductive StRel : FreeGroup StGen → Prop
  | st1_plus (u u' : H2F4) :
      StRel ((xpW (u + u'))⁻¹ * (xpW u * xpW u'))
  | st1_minus (v v' : H2F4) :
      StRel ((xmW (v + v'))⁻¹ * (xmW v * xmW v'))
  | st2 (α β : Root1) (hperp : α.perp β) (u v : H2F4)
      (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) :
      StRel ⁅xpW u, xmW v⁆
  | st3_plus (α β : Root1) (hne : α ≠ β) (u v : H2F4)
      (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) (z : H2F4) :
      StRel (⁅bW u v, xpW z⁆ * (xpW (-H2F4.T u v z + H2F4.Q u (H2F4.Q v z)))⁻¹)
  | st3_minus (α β : Root1) (hne : α ≠ β) (u v : H2F4)
      (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) (y : H2F4) :
      StRel (⁅(bW u v)⁻¹, xmW y⁆ * (xmW (-H2F4.T v u y + H2F4.Q v (H2F4.Q u y)))⁻¹)

/-- The Steinberg group `St(V, R)` of `V = H₂(𝔽₄, *)` with its `C₂^her`-grading `R`. -/
abbrev StH2F4 : Type := PresentedGroup {w : FreeGroup StGen | StRel w}

/-- Canonical quotient map from the free group to `StH2F4`. -/
def mkSt : FreeGroup StGen →* StH2F4 := PresentedGroup.mk _

/-- Generator `x₊(u)` in `StH2F4`. -/
def xp (u : H2F4) : StH2F4 := mkSt (xpW u)

/-- Generator `x₋(v)` in `StH2F4`. -/
def xm (v : H2F4) : StH2F4 := mkSt (xmW v)

/-- Element `b(u, v)` in `StH2F4`. -/
def bEl (u v : H2F4) : StH2F4 := mkSt (bW u v)

lemma mkSt_eq_one_of_rel {w : FreeGroup StGen} (hw : StRel w) : mkSt w = 1 :=
  (QuotientGroup.eq_one_iff (N := Subgroup.normalClosure {w : FreeGroup StGen | StRel w}) w).mpr
    (Subgroup.subset_normalClosure hw)

lemma xp_add (u u' : H2F4) : xp (u + u') = xp u * xp u' := by
  have h := mkSt_eq_one_of_rel (StRel.st1_plus u u')
  simp only [map_mul, map_inv] at h
  exact eq_of_inv_mul_eq_one h

lemma xm_add (v v' : H2F4) : xm (v + v') = xm v * xm v' := by
  have h := mkSt_eq_one_of_rel (StRel.st1_minus v v')
  simp only [map_mul, map_inv] at h
  exact eq_of_inv_mul_eq_one h

lemma xp_comm (u u' : H2F4) : xp u * xp u' = xp u' * xp u := by
  rw [← xp_add, add_comm, xp_add]

lemma st3_plus_eq (α β : Root1) (hne : α ≠ β) (u v : H2F4)
    (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) (z : H2F4) :
    ⁅bEl u v, xp z⁆ = xp (-H2F4.T u v z + H2F4.Q u (H2F4.Q v z)) := by
  have h := mkSt_eq_one_of_rel (StRel.st3_plus α β hne u v hu hv z)
  simp only [map_mul, map_inv, map_commutatorElement] at h
  exact eq_of_mul_inv_eq_one h

lemma st3_minus_eq (α β : Root1) (hne : α ≠ β) (u v : H2F4)
    (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) (y : H2F4) :
    ⁅(bEl u v)⁻¹, xm y⁆ = xm (-H2F4.T v u y + H2F4.Q v (H2F4.Q u y)) := by
  have h := mkSt_eq_one_of_rel (StRel.st3_minus α β hne u v hu hv y)
  simp only [map_mul, map_inv, map_commutatorElement] at h
  exact eq_of_mul_inv_eq_one h

/-- Perfection of `St(V, R)` (Lemma 3): `St(V, R) = [St(V, R), St(V, R)]`. -/
theorem StH2F4_perfect : commutator StH2F4 = ⊤ := by
  rw [eq_top_iff]
  have hcomm : ∀ a b : StH2F4, ⁅a, b⁆ ∈ commutator StH2F4 := fun a b =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have hp_sum : ∀ u v : H2F4, xp u ∈ commutator StH2F4 → xp v ∈ commutator StH2F4 →
      xp (u + v) ∈ commutator StH2F4 := fun u v hu hv => by
    rw [xp_add]; exact Subgroup.mul_mem _ hu hv
  have hm_sum : ∀ u v : H2F4, xm u ∈ commutator StH2F4 → xm v ∈ commutator StH2F4 →
      xm (u + v) ∈ commutator StH2F4 := fun u v hu hv => by
    rw [xm_add]; exact Subgroup.mul_mem _ hu hv
  have hval : ∀ b : F4, b ≠ 0 →
      -H2F4.T H2F4.h11 (H2F4.h12 b) H2F4.h22 + H2F4.Q H2F4.h11 (H2F4.Q (H2F4.h12 b) H2F4.h22) =
        H2F4.h12 b + H2F4.h11 := by decide
  have hval2 : -H2F4.T H2F4.h22 H2F4.h12_1 H2F4.h11 +
      H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_1 H2F4.h11) = H2F4.h12_1 + H2F4.h22 := by decide
  have e1 : (H2F4.h12 .one + H2F4.h11) + (H2F4.h12 .omega + H2F4.h11) = H2F4.h12_w2 := by
    decide
  have e2 : (H2F4.h12 .one + H2F4.h11) + (H2F4.h12 .omega2 + H2F4.h11) = H2F4.h12_w := by
    decide
  have e3 : (H2F4.h12 .omega + H2F4.h11) + (H2F4.h12 .omega2 + H2F4.h11) = H2F4.h12_1 := by
    decide
  have e4 : (H2F4.h12 .one + H2F4.h11) + H2F4.h12_1 = H2F4.h11 := by decide
  have e5 : (H2F4.h12_1 + H2F4.h22) + H2F4.h12_1 = H2F4.h22 := by decide
  have e6 : H2F4.h11 + H2F4.h11 = 0 := by decide
  have e7 : H2F4.h12_1 + H2F4.h12_w = H2F4.h12_w2 := by decide
  have hdec : ∀ (P : H2F4 → Prop), P 0 → P H2F4.h11 → P H2F4.h22 → P H2F4.h12_1 →
      P H2F4.h12_w → P H2F4.h12_w2 → (∀ u v, P u → P v → P (u + v)) → ∀ u, P u := by
    intro P h0 h11 h22 h1 hw hw2 hadd u
    rw [H2F4.decomp3 u]
    refine hadd _ _ (hadd _ _ ?_ ?_) ?_
    · rcases zmod2_cases u.a with h | h <;> rw [h]
      · rw [zero_smul]; exact h0
      · rw [one_smul]; exact h11
    · rcases zmod2_cases u.c with h | h <;> rw [h]
      · rw [zero_smul]; exact h0
      · rw [one_smul]; exact h22
    · cases u.b
      · exact h0
      · exact h1
      · exact hw
      · exact hw2
  -- Step 1: x₊(u) ∈ [G, G] for all u
  have h_xp_mix : ∀ b : F4, b ≠ 0 → xp (H2F4.h12 b + H2F4.h11) ∈ commutator StH2F4 := by
    intro b hb
    rw [← hval b hb, ← st3_plus_eq .twoE1 .e1PlusE2 (by decide) H2F4.h11 (H2F4.h12 b)
      (mem_twoE1.2 ⟨rfl, rfl⟩) (mem_e12.2 ⟨rfl, rfl⟩) H2F4.h22]
    exact hcomm _ _
  have hp_w2 : xp H2F4.h12_w2 ∈ commutator StH2F4 := by
    rw [← e1]; exact hp_sum _ _ (h_xp_mix .one (by decide)) (h_xp_mix .omega (by decide))
  have hp_w : xp H2F4.h12_w ∈ commutator StH2F4 := by
    rw [← e2]; exact hp_sum _ _ (h_xp_mix .one (by decide)) (h_xp_mix .omega2 (by decide))
  have hp_1 : xp H2F4.h12_1 ∈ commutator StH2F4 := by
    rw [← e3]; exact hp_sum _ _ (h_xp_mix .omega (by decide)) (h_xp_mix .omega2 (by decide))
  have hp_11 : xp H2F4.h11 ∈ commutator StH2F4 := by
    rw [← e4]; exact hp_sum _ _ (h_xp_mix .one (by decide)) hp_1
  have hp_22_mix : xp (H2F4.h12_1 + H2F4.h22) ∈ commutator StH2F4 := by
    rw [← hval2, ← st3_plus_eq .twoE2 .e1PlusE2 (by decide) H2F4.h22 H2F4.h12_1
      (mem_twoE2.2 ⟨rfl, rfl⟩) (mem_e12.2 ⟨rfl, rfl⟩) H2F4.h11]
    exact hcomm _ _
  have hp_22 : xp H2F4.h22 ∈ commutator StH2F4 := by
    rw [← e5]; exact hp_sum _ _ hp_22_mix hp_1
  have hp_zero : xp 0 ∈ commutator StH2F4 := by
    rw [← e6]; exact hp_sum _ _ hp_11 hp_11
  have hp_all : ∀ u : H2F4, xp u ∈ commutator StH2F4 :=
    hdec (fun u => xp u ∈ commutator StH2F4) hp_zero hp_11 hp_22 hp_1 hp_w hp_w2 hp_sum
  -- Step 2: x₋(v) ∈ [G, G] for all v
  have h_xm_mix : ∀ b : F4, b ≠ 0 → xm (H2F4.h12 b + H2F4.h11) ∈ commutator StH2F4 := by
    intro b hb
    rw [← hval b hb, ← st3_minus_eq .e1PlusE2 .twoE1 (by decide) (H2F4.h12 b) H2F4.h11
      (mem_e12.2 ⟨rfl, rfl⟩) (mem_twoE1.2 ⟨rfl, rfl⟩) H2F4.h22]
    exact hcomm _ _
  have hm_w : xm H2F4.h12_w ∈ commutator StH2F4 := by
    rw [← e2]; exact hm_sum _ _ (h_xm_mix .one (by decide)) (h_xm_mix .omega2 (by decide))
  have hm_1 : xm H2F4.h12_1 ∈ commutator StH2F4 := by
    rw [← e3]; exact hm_sum _ _ (h_xm_mix .omega (by decide)) (h_xm_mix .omega2 (by decide))
  have hm_w2 : xm H2F4.h12_w2 ∈ commutator StH2F4 := by
    rw [← e7]; exact hm_sum _ _ hm_1 hm_w
  have hm_11 : xm H2F4.h11 ∈ commutator StH2F4 := by
    rw [← e4]; exact hm_sum _ _ (h_xm_mix .one (by decide)) hm_1
  have hm_22_mix : xm (H2F4.h12_1 + H2F4.h22) ∈ commutator StH2F4 := by
    rw [← hval2, ← st3_minus_eq .e1PlusE2 .twoE2 (by decide) H2F4.h12_1 H2F4.h22
      (mem_e12.2 ⟨rfl, rfl⟩) (mem_twoE2.2 ⟨rfl, rfl⟩) H2F4.h11]
    exact hcomm _ _
  have hm_22 : xm H2F4.h22 ∈ commutator StH2F4 := by
    rw [← e5]; exact hm_sum _ _ hm_22_mix hm_1
  have hm_zero : xm 0 ∈ commutator StH2F4 := by
    rw [← e6]; exact hm_sum _ _ hm_11 hm_11
  have hm_all : ∀ v : H2F4, xm v ∈ commutator StH2F4 :=
    hdec (fun v => xm v ∈ commutator StH2F4) hm_zero hm_11 hm_22 hm_1 hm_w hm_w2 hm_sum
  -- Step 3: every element of StH2F4 is a product of generators x₊(u), x₋(v) and inverses
  rintro g -
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
  induction w using FreeGroup.induction_on with
  | C1 => exact Subgroup.one_mem _
  | of x =>
    cases x with
    | inl u => exact hp_all u
    | inr v => exact hm_all v
  | inv_of x hx =>
    rw [map_inv]
    exact Subgroup.inv_mem _ hx
  | mul w1 w2 hw1 hw2 =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hw1 hw2

/-! ## Section 6: Symplectic Group `Sp₄(𝔽₃)` and Projective Quotient `PSp₄(𝔽₃)` -/

/-- Standard symplectic form `Ω = I₂ ⊗ J₂` on `𝔽₃⁴`. -/
def Ω : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![0, 1, 0, 0;
     2, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 2, 0]

lemma Ω_transpose : Ωᵀ = -Ω := by decide

lemma Ω_sq : Ω * Ω = -1 := by decide

/-- The finite symplectic group `Sp₄(𝔽₃) = {M ∈ Mat₄(𝔽₃) | Mᵀ Ω M = Ω}`. -/
@[ext]
structure Sp4F3 : Type where
  mat : Matrix (Fin 4) (Fin 4) (ZMod 3)
  isSymp : matᵀ * Ω * mat = Ω

namespace Sp4F3

instance : DecidableEq Sp4F3 := fun A B =>
  decidable_of_iff (A.mat = B.mat) ⟨Sp4F3.ext, fun h => h ▸ rfl⟩

lemma mul_isSymp (A B : Sp4F3) : (A.mat * B.mat)ᵀ * Ω * (A.mat * B.mat) = Ω := by
  calc (A.mat * B.mat)ᵀ * Ω * (A.mat * B.mat)
      = B.matᵀ * (A.matᵀ * Ω * A.mat) * B.mat := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = B.matᵀ * Ω * B.mat := by rw [A.isSymp]
    _ = Ω := B.isSymp

lemma left_inv_mat (A : Sp4F3) : (-Ω * A.matᵀ * Ω) * A.mat = 1 := by
  calc (-Ω * A.matᵀ * Ω) * A.mat
      = -(Ω * (A.matᵀ * Ω * A.mat)) := by simp only [neg_mul, Matrix.mul_assoc]
    _ = -(Ω * Ω) := by rw [A.isSymp]
    _ = 1 := by rw [Ω_sq, neg_neg]

lemma right_inv_mat (A : Sp4F3) : A.mat * (-Ω * A.matᵀ * Ω) = 1 :=
  mul_eq_one_comm.mp (left_inv_mat A)

lemma inv_isSymp (A : Sp4F3) : (-Ω * A.matᵀ * Ω)ᵀ * Ω * (-Ω * A.matᵀ * Ω) = Ω := by
  have hR : A.mat * (-Ω * A.matᵀ * Ω) = 1 := right_inv_mat A
  have hRT : (-Ω * A.matᵀ * Ω)ᵀ * A.matᵀ = 1 := by
    rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  calc (-Ω * A.matᵀ * Ω)ᵀ * Ω * (-Ω * A.matᵀ * Ω)
      = (-Ω * A.matᵀ * Ω)ᵀ * (A.matᵀ * Ω * A.mat) * (-Ω * A.matᵀ * Ω) := by rw [A.isSymp]
    _ = ((-Ω * A.matᵀ * Ω)ᵀ * A.matᵀ) * Ω * (A.mat * (-Ω * A.matᵀ * Ω)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * Ω * 1 := by rw [hRT, hR]
    _ = Ω := by simp

instance : Group Sp4F3 where
  one := ⟨1, by simp⟩
  mul A B := ⟨A.mat * B.mat, mul_isSymp A B⟩
  inv A := ⟨-Ω * A.matᵀ * Ω, inv_isSymp A⟩
  mul_assoc A B C := Sp4F3.ext (Matrix.mul_assoc _ _ _)
  one_mul A := Sp4F3.ext (Matrix.one_mul _)
  mul_one A := Sp4F3.ext (Matrix.mul_one _)
  inv_mul_cancel A := Sp4F3.ext (left_inv_mat A)

@[simp] lemma one_mat : (1 : Sp4F3).mat = 1 := rfl
@[simp] lemma mul_mat (A B : Sp4F3) : (A * B).mat = A.mat * B.mat := rfl
@[simp] lemma inv_mat (A : Sp4F3) : A⁻¹.mat = -Ω * A.matᵀ * Ω := rfl

/-- Central involution `-I₄ ∈ Sp₄(𝔽₃)`. -/
def negOne : Sp4F3 := ⟨-1, by simp⟩

@[simp] lemma negOne_mat : negOne.mat = -1 := rfl

lemma negOne_ne_one : negOne ≠ 1 := by
  intro h
  have h00 : (-1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) 0 0 = (1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) 0 0 :=
    congr_fun (congr_fun (congr_arg Sp4F3.mat h) 0) 0
  revert h00; decide

lemma negOne_sq : negOne * negOne = 1 := Sp4F3.ext (by simp)

lemma negOne_mul_comm (A : Sp4F3) : negOne * A = A * negOne := Sp4F3.ext (by simp)

lemma negOne_mem_center : negOne ∈ Subgroup.center Sp4F3 := by
  rw [Subgroup.mem_center_iff]
  intro g; exact (negOne_mul_comm g).symm

/-- The central subgroup `{I₄, -I₄} ≤ Z(Sp₄(𝔽₃))`. -/
def centerZ2 : Subgroup Sp4F3 where
  carrier := {A | A = 1 ∨ A = negOne}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul negOne)
    · exact Or.inr (mul_one negOne)
    · exact Or.inl negOne_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · refine Or.inr ?_
      exact inv_eq_of_mul_eq_one_right negOne_sq

lemma centerZ2_le_center : centerZ2 ≤ Subgroup.center Sp4F3 := by
  rintro x (rfl | rfl)
  · exact Subgroup.one_mem _
  · exact negOne_mem_center

instance centerZ2_normal : centerZ2.Normal :=
  ⟨fun n hn g => by
    have hc := Subgroup.mem_center_iff.mp (centerZ2_le_center hn) g
    rw [hc, mul_inv_cancel_right]
    exact hn⟩

instance : DecidablePred (· ∈ centerZ2) := fun A =>
  decidable_of_iff (A = 1 ∨ A = negOne) Iff.rfl

end Sp4F3

/-- Projective symplectic group `PSp₄(𝔽₃) = Sp₄(𝔽₃) / {±I₄}`. -/
abbrev PSp4F3 : Type := Sp4F3 ⧸ Sp4F3.centerZ2

/-- Canonical projection `q : Sp₄(𝔽₃) ↠ PSp₄(𝔽₃)`. -/
abbrev qProj : Sp4F3 →* PSp4F3 := QuotientGroup.mk' Sp4F3.centerZ2

lemma qProj_eq_iff (A B : Sp4F3) : qProj A = qProj B ↔ A = B ∨ A = Sp4F3.negOne * B := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  change A⁻¹ * B = 1 ∨ A⁻¹ * B = Sp4F3.negOne ↔ A = B ∨ A = Sp4F3.negOne * B
  constructor
  · rintro (h | h)
    · left; exact inv_mul_eq_one.mp h
    · right
      have h1 : B = A * Sp4F3.negOne := inv_mul_eq_iff_eq_mul.mp h
      calc A = A * (Sp4F3.negOne * Sp4F3.negOne) := by rw [Sp4F3.negOne_sq, mul_one]
        _ = (A * Sp4F3.negOne) * Sp4F3.negOne := by rw [mul_assoc]
        _ = B * Sp4F3.negOne := by rw [← h1]
        _ = Sp4F3.negOne * B := (Sp4F3.negOne_mul_comm B).symm
  · rintro (rfl | rfl)
    · left; exact inv_mul_cancel A
    · right
      calc (Sp4F3.negOne * B)⁻¹ * B = B⁻¹ * Sp4F3.negOne⁻¹ * B := by rw [mul_inv_rev]
        _ = B⁻¹ * Sp4F3.negOne * B := by
            rw [inv_eq_of_mul_eq_one_right Sp4F3.negOne_sq]
        _ = Sp4F3.negOne := by rw [mul_assoc, Sp4F3.negOne_mul_comm B, inv_mul_cancel_left]

lemma qProj_eq_of_neg (A B : Sp4F3) (h : A = Sp4F3.negOne * B) : qProj A = qProj B :=
  (qProj_eq_iff A B).mpr (Or.inr h)

lemma qProj_negOne_mul (A : Sp4F3) : qProj (Sp4F3.negOne * A) = qProj A :=
  qProj_eq_of_neg _ _ rfl

/-! ## Section 7: Explicit Homomorphism `π : St(V, R) ↠ PSp₄(𝔽₃)` -/

/-- Helper to construct elements of `Sp₄(𝔽₃)` from concrete `4 × 4` matrices. -/
def mkSp4 (M : Matrix (Fin 4) (Fin 4) (ZMod 3)) (h : Mᵀ * Ω * M = Ω) : Sp4F3 := ⟨M, h⟩

/-- Basis lift `B₀ = R₁ ⊗ I₂ ∈ Sp₄(𝔽₃)` for `x₊(h₁₁(1))`. -/
def B0 : Sp4F3 :=
  mkSp4 !![1, 0, 0, 0;
           0, 1, 0, 0;
           0, 0, 2, 0;
           0, 0, 0, 2] (by decide)

/-- Basis lift `B₁ = R₂ ⊗ I₂ ∈ Sp₄(𝔽₃)` for `x₊(h₂₂(1))`. -/
def B1 : Sp4F3 :=
  mkSp4 !![0, 0, 1, 0;
           0, 0, 0, 1;
           1, 0, 0, 0;
           0, 1, 0, 0] (by decide)

/-- Basis lift `B₂ = I₂ ⊗ I_q ∈ Sp₄(𝔽₃)` for `x₊(h₁₂(1))`. -/
def B2 : Sp4F3 :=
  mkSp4 !![0, 2, 0, 0;
           1, 0, 0, 0;
           0, 0, 0, 2;
           0, 0, 1, 0] (by decide)

/-- Basis lift `B₃ = I₂ ⊗ J_q ∈ Sp₄(𝔽₃)` for `x₊(h₁₂(ω))`. -/
def B3 : Sp4F3 :=
  mkSp4 !![1, 1, 0, 0;
           1, 2, 0, 0;
           0, 0, 1, 1;
           0, 0, 1, 2] (by decide)

/-- Unipotent conjugator `W = I₄ + N ∈ Sp₄(𝔽₃)` relating `x₊` and `x₋`. -/
def WMat : Sp4F3 :=
  mkSp4 !![1, 1, 0, 2;
           0, 1, 0, 0;
           0, 2, 1, 2;
           0, 0, 0, 1] (by decide)

/-- Lift `Ê₊(u) ∈ Sp₄(𝔽₃)` of `x₊(u)`. -/
def Ep (u : H2F4) : Sp4F3 :=
  (if u.a = 0 then 1 else B0) *
  (if u.c = 0 then 1 else B1) *
  (match u.b with
    | .zero => 1
    | .one => B2
    | .omega => B3
    | .omega2 => B2 * B3)

/-- Lift `Ê₋(v) = W Ê₊(v) W⁻¹ ∈ Sp₄(𝔽₃)` of `x₋(v)`. -/
def Em (v : H2F4) : Sp4F3 := WMat * Ep v * WMat⁻¹

-- Fundamental square and commutation relations on B₀, B₁, B₂, B₃ in Sp₄(𝔽₃):
lemma B0_sq : B0 * B0 = 1 := by decide
lemma B1_sq : B1 * B1 = 1 := by decide
lemma B2_sq : B2 * B2 = Sp4F3.negOne := by decide
lemma B3_sq : B3 * B3 = Sp4F3.negOne := by decide
lemma B0_B1 : B0 * B1 = Sp4F3.negOne * (B1 * B0) := by decide
lemma B0_B2 : B0 * B2 = B2 * B0 := by decide
lemma B0_B3 : B0 * B3 = B3 * B0 := by decide
lemma B1_B2 : B1 * B2 = B2 * B1 := by decide
lemma B1_B3 : B1 * B3 = B3 * B1 := by decide
lemma B2_B3 : B2 * B3 = Sp4F3.negOne * (B3 * B2) := by decide

/-- Crucial commutator obstruction in `Sp₄(𝔽₃)`: `[B₀, B₁] = -I₄`. -/
theorem comm_B0_B1 : ⁅B0, B1⁆ = Sp4F3.negOne := by
  have h0 : B0⁻¹ = B0 := inv_eq_of_mul_eq_one_right B0_sq
  have h1 : B1⁻¹ = B1 := inv_eq_of_mul_eq_one_right B1_sq
  rw [commutatorElement_def, h0, h1, B0_B1]
  calc Sp4F3.negOne * (B1 * B0) * B0 * B1
      = Sp4F3.negOne * (B1 * (B0 * B0) * B1) := by simp only [mul_assoc]
    _ = Sp4F3.negOne := by rw [B0_sq, mul_one, B1_sq, mul_one]

/-- The three commuting factors of the lift `Ê₊`. -/
def EpA (a : ZMod 2) : Sp4F3 := if a = 0 then 1 else B0

def EpC (c : ZMod 2) : Sp4F3 := if c = 0 then 1 else B1

def EpB : F4 → Sp4F3
  | .zero => 1
  | .one => B2
  | .omega => B3
  | .omega2 => B2 * B3

lemma Ep_eq (u : H2F4) : Ep u = EpA u.a * EpC u.c * EpB u.b := by
  rcases u with ⟨a, c, b⟩
  cases b <;> rfl

lemma q_mul_eq {A B C : Sp4F3} (h : A * B = C ∨ A * B = Sp4F3.negOne * C) :
    qProj A * qProj B = qProj C := by
  rw [← map_mul]
  exact (qProj_eq_iff _ _).2 h

lemma q_comm {A B : Sp4F3} (h : A * B = B * A ∨ A * B = Sp4F3.negOne * (B * A)) :
    qProj A * qProj B = qProj B * qProj A := by
  rw [q_mul_eq h, map_mul]

lemma group_reorder {G : Type*} [Group G] (A₁ A₂ C₁ C₂ B₁ B₂ : G)
    (h₁ : A₂ * C₁ = C₁ * A₂) (h₂ : A₂ * B₁ = B₁ * A₂) (h₃ : C₂ * B₁ = B₁ * C₂) :
    A₁ * A₂ * (C₁ * C₂) * (B₁ * B₂) = A₁ * C₁ * B₁ * (A₂ * C₂ * B₂) :=
  calc A₁ * A₂ * (C₁ * C₂) * (B₁ * B₂)
      = A₁ * (A₂ * C₁) * (C₂ * B₁) * B₂ := by simp only [mul_assoc]
    _ = A₁ * (C₁ * A₂) * (B₁ * C₂) * B₂ := by rw [h₁, h₃]
    _ = A₁ * C₁ * (A₂ * B₁) * C₂ * B₂ := by simp only [mul_assoc]
    _ = A₁ * C₁ * (B₁ * A₂) * C₂ * B₂ := by rw [h₂]
    _ = A₁ * C₁ * B₁ * (A₂ * C₂ * B₂) := by simp only [mul_assoc]

/-- Verification of `(St1)` for `q ∘ Ê₊`. -/
lemma qEp_add (u v : H2F4) : qProj (Ep (u + v)) = qProj (Ep u) * qProj (Ep v) := by
  have hA : ∀ a₁ a₂ : ZMod 2, qProj (EpA a₁) * qProj (EpA a₂) = qProj (EpA (a₁ + a₂)) :=
    fun a₁ a₂ => q_mul_eq (by revert a₁ a₂; decide)
  have hC : ∀ c₁ c₂ : ZMod 2, qProj (EpC c₁) * qProj (EpC c₂) = qProj (EpC (c₁ + c₂)) :=
    fun c₁ c₂ => q_mul_eq (by revert c₁ c₂; decide)
  have hB : ∀ b₁ b₂ : F4, qProj (EpB b₁) * qProj (EpB b₂) = qProj (EpB (b₁ + b₂)) :=
    fun b₁ b₂ => q_mul_eq (by revert b₁ b₂; decide)
  have hAC : ∀ a c : ZMod 2, qProj (EpA a) * qProj (EpC c) = qProj (EpC c) * qProj (EpA a) :=
    fun a c => q_comm (by revert a c; decide)
  have hAB : ∀ (a : ZMod 2) (b : F4),
      qProj (EpA a) * qProj (EpB b) = qProj (EpB b) * qProj (EpA a) :=
    fun a b => q_comm (by revert a b; decide)
  have hCB : ∀ (c : ZMod 2) (b : F4),
      qProj (EpC c) * qProj (EpB b) = qProj (EpB b) * qProj (EpC c) :=
    fun c b => q_comm (by revert c b; decide)
  rw [Ep_eq, Ep_eq, Ep_eq]
  change qProj (EpA (u.a + v.a) * EpC (u.c + v.c) * EpB (u.b + v.b)) = _
  simp only [map_mul]
  rw [← hA, ← hC, ← hB]
  exact group_reorder _ _ _ _ _ _ (hAC v.a u.c) (hAB v.a u.b) (hCB v.c u.b)

/-- Verification of `(St1)` for `q ∘ Ê₋`. -/
lemma qEm_add (u v : H2F4) : qProj (Em (u + v)) = qProj (Em u) * qProj (Em v) := by
  unfold Em
  simp only [map_mul, map_inv, qEp_add]
  group

lemma qEp_zero : qProj (Ep 0) = 1 := by
  have h : Ep 0 = 1 := by decide
  rw [h, map_one]

lemma qEm_zero : qProj (Em 0) = 1 := by
  unfold Em
  have h : Ep 0 = 1 := by decide
  rw [h, mul_one, mul_inv_cancel, map_one]

/-- Explicit matrix forms of `Ê₋` on the four basis elements. -/
def Bm0 : Sp4F3 :=
  mkSp4 !![1, 0, 0, 2;
           0, 1, 0, 0;
           0, 1, 2, 0;
           0, 0, 0, 2] (by decide)

def Bm1 : Sp4F3 :=
  mkSp4 !![0, 0, 1, 2;
           0, 0, 0, 1;
           1, 1, 0, 0;
           0, 1, 0, 0] (by decide)

def Bm2 : Sp4F3 :=
  mkSp4 !![1, 0, 2, 0;
           1, 2, 0, 1;
           2, 0, 2, 0;
           0, 1, 1, 1] (by decide)

def Bm3 : Sp4F3 :=
  mkSp4 !![2, 0, 2, 2;
           1, 1, 0, 1;
           2, 2, 0, 1;
           0, 1, 1, 0] (by decide)

lemma Em_h11 : Em H2F4.h11 = Bm0 := by decide
lemma Em_h22 : Em H2F4.h22 = Bm1 := by decide
lemma Em_h12_1 : Em H2F4.h12_1 = Bm2 := by decide
lemma Em_h12_w : Em H2F4.h12_w = Bm3 := by decide

lemma Ep_h11 : Ep H2F4.h11 = B0 := by decide
lemma Ep_h22 : Ep H2F4.h22 = B1 := by decide
lemma Ep_h12_1 : Ep H2F4.h12_1 = B2 := by decide
lemma Ep_h12_w : Ep H2F4.h12_w = B3 := by decide

/-- Verification of `(St2)` in `Sp₄(𝔽₃)` modulo `{±I₄}`. -/
lemma st2_B0_Bm1 : B0 * Bm1 = Sp4F3.negOne * (Bm1 * B0) := by decide

lemma st2_B1_Bm0 : B1 * Bm0 = Sp4F3.negOne * (Bm0 * B1) := by decide

lemma q_st2 (α β : Root1) (hperp : α.perp β) (u v : H2F4)
    (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) :
    ⁅qProj (Ep u), qProj (Em v)⁆ = 1 := by
  have key : ∀ p q : ZMod 2,
      qProj (Ep ⟨p, 0, 0⟩) * qProj (Em ⟨0, q, 0⟩) =
        qProj (Em ⟨0, q, 0⟩) * qProj (Ep ⟨p, 0, 0⟩) ∧
      qProj (Ep ⟨0, p, 0⟩) * qProj (Em ⟨q, 0, 0⟩) =
        qProj (Em ⟨q, 0, 0⟩) * qProj (Ep ⟨0, p, 0⟩) :=
    fun p q => ⟨q_comm (by revert p q; decide), q_comm (by revert p q; decide)⟩
  rw [commutatorElement_def]
  cases α <;> cases β <;> try exact absurd hperp (by decide)
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hv
    rw [(key p q).1]
    group
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hv
    rw [(key p q).2]
    group

/-- The six projective elements `b(u, v)` arising in `(St3)` for non-orthogonal `α ≠ β`. -/
def bMat0 : Sp4F3 :=
  mkSp4 !![1, 1, 0, 0;
           1, 2, 0, 0;
           0, 0, 2, 1;
           0, 0, 1, 1] (by decide)

def bMat1 : Sp4F3 :=
  mkSp4 !![2, 1, 0, 0;
           1, 1, 0, 0;
           0, 0, 0, 2;
           0, 0, 1, 0] (by decide)

def bMat2 : Sp4F3 :=
  mkSp4 !![0, 2, 0, 0;
           1, 0, 0, 0;
           0, 0, 1, 1;
           0, 0, 1, 2] (by decide)

def bMat3 : Sp4F3 :=
  mkSp4 !![0, 2, 1, 0;
           2, 0, 0, 2;
           1, 0, 0, 2;
           0, 2, 2, 0] (by decide)

def bMat4 : Sp4F3 :=
  mkSp4 !![2, 0, 1, 1;
           2, 1, 0, 2;
           1, 1, 2, 0;
           0, 2, 2, 1] (by decide)

def bMat5 : Sp4F3 :=
  mkSp4 !![1, 0, 1, 2;
           2, 2, 0, 2;
           1, 2, 1, 0;
           0, 2, 2, 2] (by decide)

/-- Image of the free-group word `bW u v` in `PSp₄(𝔽₃)`. -/
def qb (u v : H2F4) : PSp4F3 :=
  (qProj (Em (v + H2F4.Q v u)))⁻¹ * qProj (Ep u) * qProj (Em v) *
    (qProj (Ep (u + H2F4.Q u v)))⁻¹

lemma qb_eq_of_mul (u v : H2F4) (M : Sp4F3)
    (h : Ep u * Em v = Em (v + H2F4.Q v u) * M * Ep (u + H2F4.Q u v) ∨
         Ep u * Em v = Sp4F3.negOne * (Em (v + H2F4.Q v u) * M * Ep (u + H2F4.Q u v))) :
    qb u v = qProj M := by
  have hq : qProj (Ep u) * qProj (Em v) =
      qProj (Em (v + H2F4.Q v u)) * qProj M * qProj (Ep (u + H2F4.Q u v)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    rcases h with h1 | h2
    · rw [h1]
    · rw [h2, qProj_negOne_mul]
  unfold qb
  rw [mul_assoc (qProj (Em (v + H2F4.Q v u)))⁻¹, hq]
  group

-- 12 non-orthogonal root pairs (u, v) reduce to the 6 matrices bMat0 .. bMat5 in PSp₄(𝔽₃):
lemma qb_h11_1 : qb H2F4.h11 H2F4.h12_1 = qProj bMat0 :=
  qb_eq_of_mul _ _ _ (Or.inl (by decide))

lemma qb_1_h22 : qb H2F4.h12_1 H2F4.h22 = qProj bMat0 :=
  qb_eq_of_mul _ _ _ (Or.inr (by decide))

lemma qb_h11_w : qb H2F4.h11 H2F4.h12_w = qProj bMat1 :=
  qb_eq_of_mul _ _ _ (Or.inl (by decide))

lemma qb_w_h22 : qb H2F4.h12_w H2F4.h22 = qProj bMat1 :=
  qb_eq_of_mul _ _ _ (Or.inr (by decide))

lemma qb_h11_w2 : qb H2F4.h11 H2F4.h12_w2 = qProj bMat2 :=
  qb_eq_of_mul _ _ _ (Or.inl (by decide))

lemma qb_w2_h22 : qb H2F4.h12_w2 H2F4.h22 = qProj bMat2 :=
  qb_eq_of_mul _ _ _ (Or.inr (by decide))

lemma qb_h22_1 : qb H2F4.h22 H2F4.h12_1 = qProj bMat3 :=
  qb_eq_of_mul _ _ _ (Or.inl (by decide))

lemma qb_1_h11 : qb H2F4.h12_1 H2F4.h11 = qProj bMat3 :=
  qb_eq_of_mul _ _ _ (Or.inr (by decide))

lemma qb_h22_w : qb H2F4.h22 H2F4.h12_w = qProj bMat4 :=
  qb_eq_of_mul _ _ _ (Or.inl (by decide))

lemma qb_w_h11 : qb H2F4.h12_w H2F4.h11 = qProj bMat4 :=
  qb_eq_of_mul _ _ _ (Or.inr (by decide))

lemma qb_h22_w2 : qb H2F4.h22 H2F4.h12_w2 = qProj bMat5 :=
  qb_eq_of_mul _ _ _ (Or.inl (by decide))

lemma qb_w2_h11 : qb H2F4.h12_w2 H2F4.h11 = qProj bMat5 :=
  qb_eq_of_mul _ _ _ (Or.inr (by decide))

/-- Basis-reduction lemma for `(St3)`: because `φ : (H2F4, +) → PSp4F3` and `L : (H2F4, +) → (H2F4, +)`
are additive homomorphisms, the commutator identity `⁅b, φ z⁆ = φ (L z)` holds for all `z : H2F4`
whenever `b * φ g * b⁻¹ = φ (L g + g)` holds on the four basis elements. -/
lemma st3_basis_reduction (φ : H2F4 → PSp4F3)
    (hφ_zero : φ 0 = 1) (hφ_add : ∀ x y, φ (x + y) = φ x * φ y)
    (b : PSp4F3) (L : H2F4 → H2F4) (hL_add : ∀ x y, L (x + y) = L x + L y)
    (h11 : b * φ H2F4.h11 * b⁻¹ = φ (L H2F4.h11 + H2F4.h11))
    (h22 : b * φ H2F4.h22 * b⁻¹ = φ (L H2F4.h22 + H2F4.h22))
    (h12_1 : b * φ H2F4.h12_1 * b⁻¹ = φ (L H2F4.h12_1 + H2F4.h12_1))
    (h12_w : b * φ H2F4.h12_w * b⁻¹ = φ (L H2F4.h12_w + H2F4.h12_w))
    (z : H2F4) : ⁅b, φ z⁆ = φ (L z) := by
  have hL0 : L 0 = 0 := by
    have h := hL_add 0 0
    rw [add_zero] at h
    have h2 : L 0 + L 0 = 0 := H2F4.add_self_zero (L 0)
    rw [← h] at h2
    exact h2
  have hconj : ∀ x : H2F4, b * φ x * b⁻¹ = φ (L x + x) := by
    have hmul : ∀ x y, b * φ x * b⁻¹ = φ (L x + x) → b * φ y * b⁻¹ = φ (L y + y) →
        b * φ (x + y) * b⁻¹ = φ (L (x + y) + (x + y)) := by
      intro x y hx hy
      have hLHS : b * φ (x + y) * b⁻¹ = (b * φ x * b⁻¹) * (b * φ y * b⁻¹) := by
        rw [hφ_add]; group
      rw [hLHS, hx, hy, ← hφ_add, hL_add]
      congr 1; abel
    have h0 : b * φ 0 * b⁻¹ = φ (L 0 + 0) := by
      rw [hL0, add_zero, hφ_zero, mul_one, mul_inv_cancel]
    intro x
    rw [H2F4.decomp3 x]
    apply hmul
    · apply hmul
      · rcases zmod2_cases x.a with h | h <;> rw [h]
        · rw [zero_smul]; exact h0
        · rw [one_smul]; exact h11
      · rcases zmod2_cases x.c with h | h <;> rw [h]
        · rw [zero_smul]; exact h0
        · rw [one_smul]; exact h22
    · cases x.b
      · exact h0
      · exact h12_1
      · exact h12_w
      · exact hmul _ _ h12_1 h12_w
  rw [commutatorElement_def, hconj z, hφ_add, mul_inv_cancel_right]

lemma conj_eq_of_mul (M A C : Sp4F3) (h : M * A = C * M ∨ M * A = Sp4F3.negOne * (C * M)) :
    qProj M * qProj A * (qProj M)⁻¹ = qProj C := by
  have hq : qProj M * qProj A = qProj C * qProj M := by
    rw [← map_mul, ← map_mul]
    rcases h with h1 | h2
    · rw [h1]
    · rw [h2, qProj_negOne_mul]
  rw [hq, mul_inv_cancel_right]

lemma inv_conj_eq_of_mul (M A C : Sp4F3) (h : A * M = M * C ∨ A * M = Sp4F3.negOne * (M * C)) :
    (qProj M)⁻¹ * qProj A * ((qProj M)⁻¹)⁻¹ = qProj C := by
  have hq : qProj A * qProj M = qProj M * qProj C := by
    rw [← map_mul, ← map_mul]
    rcases h with h1 | h2
    · rw [h1]
    · rw [h2, qProj_negOne_mul]
  rw [inv_inv, mul_assoc, hq, inv_mul_cancel_left]

lemma st3_linear (u v : H2F4) (x y : H2F4) :
    (-H2F4.T u v (x + y) + H2F4.Q u (H2F4.Q v (x + y))) =
    (-H2F4.T u v x + H2F4.Q u (H2F4.Q v x)) + (-H2F4.T u v y + H2F4.Q u (H2F4.Q v y)) := by
  simp only [H2F4.neg_eq_self, H2F4.T_add_right, H2F4.Q_add_right]
  abel

-- Helper for checking the 6 groups of (St3+):
lemma q_st3_plus_b0 (z : H2F4) :
    ⁅qProj bMat0, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h11 H2F4.h12_1 z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_1 z))) :=
  st3_basis_reduction (fun x => qProj (Ep x)) qEp_zero qEp_add (qProj bMat0)
    (fun x => -H2F4.T H2F4.h11 H2F4.h12_1 x + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_1 x))
    (st3_linear _ _)
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide))) z

lemma q_st3_plus_b1 (z : H2F4) :
    ⁅qProj bMat1, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h11 H2F4.h12_w z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_w z))) :=
  st3_basis_reduction (fun x => qProj (Ep x)) qEp_zero qEp_add (qProj bMat1)
    (fun x => -H2F4.T H2F4.h11 H2F4.h12_w x + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_w x))
    (st3_linear _ _)
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide))) z

lemma q_st3_plus_b2 (z : H2F4) :
    ⁅qProj bMat2, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h11 H2F4.h12_w2 z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_w2 z))) :=
  st3_basis_reduction (fun x => qProj (Ep x)) qEp_zero qEp_add (qProj bMat2)
    (fun x => -H2F4.T H2F4.h11 H2F4.h12_w2 x + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_w2 x))
    (st3_linear _ _)
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide))) z

lemma q_st3_plus_b3 (z : H2F4) :
    ⁅qProj bMat3, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h22 H2F4.h12_1 z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_1 z))) :=
  st3_basis_reduction (fun x => qProj (Ep x)) qEp_zero qEp_add (qProj bMat3)
    (fun x => -H2F4.T H2F4.h22 H2F4.h12_1 x + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_1 x))
    (st3_linear _ _)
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide))) z

lemma q_st3_plus_b4 (z : H2F4) :
    ⁅qProj bMat4, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h22 H2F4.h12_w z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_w z))) :=
  st3_basis_reduction (fun x => qProj (Ep x)) qEp_zero qEp_add (qProj bMat4)
    (fun x => -H2F4.T H2F4.h22 H2F4.h12_w x + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_w x))
    (st3_linear _ _)
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide))) z

lemma q_st3_plus_b5 (z : H2F4) :
    ⁅qProj bMat5, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h22 H2F4.h12_w2 z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_w2 z))) :=
  st3_basis_reduction (fun x => qProj (Ep x)) qEp_zero qEp_add (qProj bMat5)
    (fun x => -H2F4.T H2F4.h22 H2F4.h12_w2 x + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_w2 x))
    (st3_linear _ _)
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (conj_eq_of_mul _ _ _ (Or.inl (by decide))) z

-- Helper for checking the 6 groups of (St3-):
lemma q_st3_minus_b0 (y : H2F4) :
    ⁅(qProj bMat0)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h12_1 H2F4.h11 y + H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h11 y))) :=
  st3_basis_reduction (fun x => qProj (Em x)) qEm_zero qEm_add (qProj bMat0)⁻¹
    (fun x => -H2F4.T H2F4.h12_1 H2F4.h11 x + H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h11 x))
    (st3_linear _ _)
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide))) y

lemma q_st3_minus_b1 (y : H2F4) :
    ⁅(qProj bMat1)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h12_w H2F4.h11 y + H2F4.Q H2F4.h12_w (H2F4.Q H2F4.h11 y))) :=
  st3_basis_reduction (fun x => qProj (Em x)) qEm_zero qEm_add (qProj bMat1)⁻¹
    (fun x => -H2F4.T H2F4.h12_w H2F4.h11 x + H2F4.Q H2F4.h12_w (H2F4.Q H2F4.h11 x))
    (st3_linear _ _)
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide))) y

lemma q_st3_minus_b2 (y : H2F4) :
    ⁅(qProj bMat2)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h12_w2 H2F4.h11 y + H2F4.Q H2F4.h12_w2 (H2F4.Q H2F4.h11 y))) :=
  st3_basis_reduction (fun x => qProj (Em x)) qEm_zero qEm_add (qProj bMat2)⁻¹
    (fun x => -H2F4.T H2F4.h12_w2 H2F4.h11 x + H2F4.Q H2F4.h12_w2 (H2F4.Q H2F4.h11 x))
    (st3_linear _ _)
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide))) y

lemma q_st3_minus_b3 (y : H2F4) :
    ⁅(qProj bMat3)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h12_1 H2F4.h22 y + H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h22 y))) :=
  st3_basis_reduction (fun x => qProj (Em x)) qEm_zero qEm_add (qProj bMat3)⁻¹
    (fun x => -H2F4.T H2F4.h12_1 H2F4.h22 x + H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h22 x))
    (st3_linear _ _)
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide))) y

lemma q_st3_minus_b4 (y : H2F4) :
    ⁅(qProj bMat4)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h12_w H2F4.h22 y + H2F4.Q H2F4.h12_w (H2F4.Q H2F4.h22 y))) :=
  st3_basis_reduction (fun x => qProj (Em x)) qEm_zero qEm_add (qProj bMat4)⁻¹
    (fun x => -H2F4.T H2F4.h12_w H2F4.h22 x + H2F4.Q H2F4.h12_w (H2F4.Q H2F4.h22 x))
    (st3_linear _ _)
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide))) y

lemma q_st3_minus_b5 (y : H2F4) :
    ⁅(qProj bMat5)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h12_w2 H2F4.h22 y + H2F4.Q H2F4.h12_w2 (H2F4.Q H2F4.h22 y))) :=
  st3_basis_reduction (fun x => qProj (Em x)) qEm_zero qEm_add (qProj bMat5)⁻¹
    (fun x => -H2F4.T H2F4.h12_w2 H2F4.h22 x + H2F4.Q H2F4.h12_w2 (H2F4.Q H2F4.h22 x))
    (st3_linear _ _)
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inr (by decide)))
    (inv_conj_eq_of_mul _ _ _ (Or.inl (by decide))) y

-- Coincidence of the linear operators L for each paired (u, v) sharing the same bMat:
lemma pair_op_eq_0 (z : H2F4) :
    -H2F4.T H2F4.h12_1 H2F4.h22 z + H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h22 z) =
    -H2F4.T H2F4.h11 H2F4.h12_1 z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_1 z) := by
  revert z; decide

lemma pair_op_eq_1 (z : H2F4) :
    -H2F4.T H2F4.h12_w H2F4.h22 z + H2F4.Q H2F4.h12_w (H2F4.Q H2F4.h22 z) =
    -H2F4.T H2F4.h11 H2F4.h12_w z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_w z) := by
  revert z; decide

lemma pair_op_eq_2 (z : H2F4) :
    -H2F4.T H2F4.h12_w2 H2F4.h22 z + H2F4.Q H2F4.h12_w2 (H2F4.Q H2F4.h22 z) =
    -H2F4.T H2F4.h11 H2F4.h12_w2 z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h12_w2 z) := by
  revert z; decide

lemma pair_op_eq_3 (z : H2F4) :
    -H2F4.T H2F4.h12_1 H2F4.h11 z + H2F4.Q H2F4.h12_1 (H2F4.Q H2F4.h11 z) =
    -H2F4.T H2F4.h22 H2F4.h12_1 z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_1 z) := by
  revert z; decide

lemma pair_op_eq_4 (z : H2F4) :
    -H2F4.T H2F4.h12_w H2F4.h11 z + H2F4.Q H2F4.h12_w (H2F4.Q H2F4.h11 z) =
    -H2F4.T H2F4.h22 H2F4.h12_w z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_w z) := by
  revert z; decide

lemma pair_op_eq_5 (z : H2F4) :
    -H2F4.T H2F4.h12_w2 H2F4.h11 z + H2F4.Q H2F4.h12_w2 (H2F4.Q H2F4.h11 z) =
    -H2F4.T H2F4.h22 H2F4.h12_w2 z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h12_w2 z) := by
  revert z; decide

lemma qb_zero_left (v : H2F4) : qb 0 v = 1 := by
  unfold qb
  rw [H2F4.Q_zero_right, add_zero, H2F4.Q_zero_left, add_zero, qEp_zero]
  group

lemma qb_zero_right (u : H2F4) : qb u 0 = 1 := by
  unfold qb
  rw [H2F4.Q_zero_left, add_zero, H2F4.Q_zero_right, add_zero, qEm_zero]
  group

lemma qb_h11_h22 : qb H2F4.h11 H2F4.h22 = 1 := by
  have hc : qProj (Ep H2F4.h11) * qProj (Em H2F4.h22) =
      qProj (Em H2F4.h22) * qProj (Ep H2F4.h11) := q_comm (by decide)
  have hq1 : H2F4.h22 + H2F4.Q H2F4.h22 H2F4.h11 = H2F4.h22 := by decide
  have hq2 : H2F4.h11 + H2F4.Q H2F4.h11 H2F4.h22 = H2F4.h11 := by decide
  unfold qb
  rw [hq1, hq2, mul_assoc _ (qProj (Ep H2F4.h11)), hc]
  group

lemma qb_h22_h11 : qb H2F4.h22 H2F4.h11 = 1 := by
  have hc : qProj (Ep H2F4.h22) * qProj (Em H2F4.h11) =
      qProj (Em H2F4.h11) * qProj (Ep H2F4.h22) := q_comm (by decide)
  have hq1 : H2F4.h11 + H2F4.Q H2F4.h11 H2F4.h22 = H2F4.h11 := by decide
  have hq2 : H2F4.h22 + H2F4.Q H2F4.h22 H2F4.h11 = H2F4.h22 := by decide
  unfold qb
  rw [hq1, hq2, mul_assoc _ (qProj (Ep H2F4.h22)), hc]
  group

lemma orth_op_12 (z : H2F4) :
    -H2F4.T H2F4.h11 H2F4.h22 z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h22 z) = 0 := by
  revert z; decide

lemma orth_op_21 (z : H2F4) :
    -H2F4.T H2F4.h22 H2F4.h11 z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h11 z) = 0 := by
  revert z; decide

/-- Complete verification of `(St3+)` in `PSp₄(𝔽₃)`. -/
lemma q_st3_plus (α β : Root1) (hne : α ≠ β) (u v : H2F4)
    (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) (z : H2F4) :
    ⁅qb u v, qProj (Ep z)⁆ = qProj (Ep (-H2F4.T u v z + H2F4.Q u (H2F4.Q v z))) := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [qb_zero_left, H2F4.T_zero_left, H2F4.Q_zero_left, H2F4.neg_eq_self, add_zero, qEp_zero]
    exact commutatorElement_one_left _
  by_cases hv0 : v = 0
  · subst hv0
    rw [qb_zero_right, H2F4.T_zero_mid, H2F4.Q_zero_left, H2F4.Q_zero_right,
      H2F4.neg_eq_self, add_zero, qEp_zero]
    exact commutatorElement_one_left _
  cases α <;> cases β
  · exact absurd rfl hne
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_e12 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    cases q
    · exact absurd rfl hv0
    · have h := q_st3_plus_b0 z; rw [← qb_h11_1] at h; exact h
    · have h := q_st3_plus_b1 z; rw [← qb_h11_w] at h; exact h
    · have h := q_st3_plus_b2 z; rw [← qb_h11_w2] at h; exact h
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    change ⁅qb H2F4.h11 H2F4.h22, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h11 H2F4.h22 z + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h22 z)))
    rw [qb_h11_h22, orth_op_12, qEp_zero]
    exact commutatorElement_one_left _
  · obtain ⟨p, rfl⟩ := exists_of_mem_e12 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hv
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    cases p
    · exact absurd rfl hu0
    · have h := q_st3_plus_b3 z; rw [← qb_1_h11, ← pair_op_eq_3] at h; exact h
    · have h := q_st3_plus_b4 z; rw [← qb_w_h11, ← pair_op_eq_4] at h; exact h
    · have h := q_st3_plus_b5 z; rw [← qb_w2_h11, ← pair_op_eq_5] at h; exact h
  · exact absurd rfl hne
  · obtain ⟨p, rfl⟩ := exists_of_mem_e12 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hv
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    cases p
    · exact absurd rfl hu0
    · have h := q_st3_plus_b0 z; rw [← qb_1_h22, ← pair_op_eq_0] at h; exact h
    · have h := q_st3_plus_b1 z; rw [← qb_w_h22, ← pair_op_eq_1] at h; exact h
    · have h := q_st3_plus_b2 z; rw [← qb_w2_h22, ← pair_op_eq_2] at h; exact h
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    change ⁅qb H2F4.h22 H2F4.h11, qProj (Ep z)⁆ =
      qProj (Ep (-H2F4.T H2F4.h22 H2F4.h11 z + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h11 z)))
    rw [qb_h22_h11, orth_op_21, qEp_zero]
    exact commutatorElement_one_left _
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_e12 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    cases q
    · exact absurd rfl hv0
    · have h := q_st3_plus_b3 z; rw [← qb_h22_1] at h; exact h
    · have h := q_st3_plus_b4 z; rw [← qb_h22_w] at h; exact h
    · have h := q_st3_plus_b5 z; rw [← qb_h22_w2] at h; exact h
  · exact absurd rfl hne

/-- Complete verification of `(St3-)` in `PSp₄(𝔽₃)`. -/
lemma q_st3_minus (α β : Root1) (hne : α ≠ β) (u v : H2F4)
    (hu : u ∈ VRoot α) (hv : v ∈ VRoot β) (y : H2F4) :
    ⁅(qb u v)⁻¹, qProj (Em y)⁆ = qProj (Em (-H2F4.T v u y + H2F4.Q v (H2F4.Q u y))) := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [qb_zero_left, inv_one, H2F4.T_zero_mid, H2F4.Q_zero_left, H2F4.Q_zero_right,
      H2F4.neg_eq_self, add_zero, qEm_zero]
    exact commutatorElement_one_left _
  by_cases hv0 : v = 0
  · subst hv0
    rw [qb_zero_right, inv_one, H2F4.T_zero_left, H2F4.Q_zero_left,
      H2F4.neg_eq_self, add_zero, qEm_zero]
    exact commutatorElement_one_left _
  cases α <;> cases β
  · exact absurd rfl hne
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_e12 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    cases q
    · exact absurd rfl hv0
    · have h := q_st3_minus_b0 y; rw [← qb_h11_1] at h; exact h
    · have h := q_st3_minus_b1 y; rw [← qb_h11_w] at h; exact h
    · have h := q_st3_minus_b2 y; rw [← qb_h11_w2] at h; exact h
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE1 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    change ⁅(qb H2F4.h11 H2F4.h22)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h22 H2F4.h11 y + H2F4.Q H2F4.h22 (H2F4.Q H2F4.h11 y)))
    rw [qb_h11_h22, inv_one, orth_op_21, qEm_zero]
    exact commutatorElement_one_left _
  · obtain ⟨p, rfl⟩ := exists_of_mem_e12 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hv
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    cases p
    · exact absurd rfl hu0
    · have h := q_st3_minus_b3 y; rw [← qb_1_h11, pair_op_eq_0] at h; exact h
    · have h := q_st3_minus_b4 y; rw [← qb_w_h11, pair_op_eq_1] at h; exact h
    · have h := q_st3_minus_b5 y; rw [← qb_w2_h11, pair_op_eq_2] at h; exact h
  · exact absurd rfl hne
  · obtain ⟨p, rfl⟩ := exists_of_mem_e12 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE2 hv
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    cases p
    · exact absurd rfl hu0
    · have h := q_st3_minus_b0 y; rw [← qb_1_h22, pair_op_eq_3] at h; exact h
    · have h := q_st3_minus_b1 y; rw [← qb_w_h22, pair_op_eq_4] at h; exact h
    · have h := q_st3_minus_b2 y; rw [← qb_w2_h22, pair_op_eq_5] at h; exact h
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_twoE1 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    rcases zmod2_cases q with rfl | rfl
    · exact absurd rfl hv0
    change ⁅(qb H2F4.h22 H2F4.h11)⁻¹, qProj (Em y)⁆ =
      qProj (Em (-H2F4.T H2F4.h11 H2F4.h22 y + H2F4.Q H2F4.h11 (H2F4.Q H2F4.h22 y)))
    rw [qb_h22_h11, inv_one, orth_op_12, qEm_zero]
    exact commutatorElement_one_left _
  · obtain ⟨p, rfl⟩ := exists_of_mem_twoE2 hu
    obtain ⟨q, rfl⟩ := exists_of_mem_e12 hv
    rcases zmod2_cases p with rfl | rfl
    · exact absurd rfl hu0
    cases q
    · exact absurd rfl hv0
    · have h := q_st3_minus_b3 y; rw [← qb_h22_1] at h; exact h
    · have h := q_st3_minus_b4 y; rw [← qb_h22_w] at h; exact h
    · have h := q_st3_minus_b5 y; rw [← qb_h22_w2] at h; exact h
  · exact absurd rfl hne

/-- The explicit group homomorphism `π : St(V, R) → PSp₄(𝔽₃)`. -/
def pi : StH2F4 →* PSp4F3 :=
  PresentedGroup.toGroup (f := Sum.elim (fun u => qProj (Ep u)) (fun v => qProj (Em v))) <| by
    intro w hw
    change StRel w at hw
    induction hw with
    | st1_plus u u' =>
      simp only [xpW, map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
      rw [qEp_add, inv_mul_cancel]
    | st1_minus v v' =>
      simp only [xmW, map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr]
      rw [qEm_add, inv_mul_cancel]
    | st2 α β hperp u v hu hv =>
      simp only [xpW, xmW, map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      exact q_st2 α β hperp u v hu hv
    | st3_plus α β hne u v hu hv z =>
      simp only [bW, xpW, xmW, map_mul, map_inv, map_commutatorElement,
        FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      change ⁅qb u v, qProj (Ep z)⁆ *
        (qProj (Ep (-H2F4.T u v z + H2F4.Q u (H2F4.Q v z))))⁻¹ = 1
      rw [q_st3_plus α β hne u v hu hv z, mul_inv_cancel]
    | st3_minus α β hne u v hu hv y =>
      simp only [bW, xpW, xmW, map_mul, map_inv, map_commutatorElement,
        FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      change ⁅(qb u v)⁻¹, qProj (Em y)⁆ *
        (qProj (Em (-H2F4.T v u y + H2F4.Q v (H2F4.Q u y))))⁻¹ = 1
      rw [q_st3_minus α β hne u v hu hv y, mul_inv_cancel]

@[simp] lemma pi_xp (u : H2F4) : pi (xp u) = qProj (Ep u) :=
  PresentedGroup.toGroup.of _

@[simp] lemma pi_xm (v : H2F4) : pi (xm v) = qProj (Em v) :=
  PresentedGroup.toGroup.of _

/-! ### Surjectivity of `π : St(V, R) ↠ PSp₄(𝔽₃)` via Symplectic Transvections -/

/-- Alternating bilinear pairing `ω(x, y) = xᵀ Ω y` on `𝔽₃⁴`. -/
def sympForm (x y : Fin 4 → ZMod 3) : ZMod 3 :=
  dotProduct x (Ω.mulVec y)

lemma sympForm_eq (x y : Fin 4 → ZMod 3) :
    sympForm x y = x 0 * y 1 + 2 * (x 1 * y 0) + x 2 * y 3 + 2 * (x 3 * y 2) := by
  simp only [sympForm, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Ω, Matrix.of_apply,
    Matrix.cons_val]
  ring

lemma zmod3_three : (3 : ZMod 3) = 0 := by decide

lemma zmod3_eq_zero_of_two_mul {a : ZMod 3} (h : 2 * a = 0) : a = 0 := by
  revert h; revert a; decide

lemma zmod3_two_mul_ne_zero {a : ZMod 3} (h : a ≠ 0) : 2 * a ≠ 0 := by
  revert h; revert a; decide

lemma sympForm_alt (x : Fin 4 → ZMod 3) : sympForm x x = 0 := by
  rw [sympForm_eq]
  linear_combination (x 0 * x 1 + x 2 * x 3) * zmod3_three

lemma sympForm_skew (x y : Fin 4 → ZMod 3) : sympForm x y = -sympForm y x := by
  rw [sympForm_eq, sympForm_eq]
  linear_combination (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2) * zmod3_three

lemma sympForm_add_left (x y z : Fin 4 → ZMod 3) :
    sympForm (x + y) z = sympForm x z + sympForm y z := by
  simp only [sympForm_eq, Pi.add_apply]; ring

lemma sympForm_add_right (x y z : Fin 4 → ZMod 3) :
    sympForm x (y + z) = sympForm x y + sympForm x z := by
  simp only [sympForm_eq, Pi.add_apply]; ring

lemma sympForm_sub_right (x y z : Fin 4 → ZMod 3) :
    sympForm x (y - z) = sympForm x y - sympForm x z := by
  simp only [sympForm_eq, Pi.sub_apply]; ring

lemma sympForm_smul_left (c : ZMod 3) (x y : Fin 4 → ZMod 3) :
    sympForm (c • x) y = c * sympForm x y := by
  simp only [sympForm_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma sympForm_smul_right (c : ZMod 3) (x y : Fin 4 → ZMod 3) :
    sympForm x (c • y) = c * sympForm x y := by
  simp only [sympForm_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma dotProduct_mulVec_left (A : Matrix (Fin 4) (Fin 4) (ZMod 3)) (x w : Fin 4 → ZMod 3) :
    (A *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [← Matrix.vecMul_transpose A x, Matrix.dotProduct_mulVec]

lemma sympForm_mulVec (A : Matrix (Fin 4) (Fin 4) (ZMod 3)) (x y : Fin 4 → ZMod 3) :
    sympForm (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * Ω * A) *ᵥ y) := by
  unfold sympForm
  rw [dotProduct_mulVec_left]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma single_mulVec_apply (A : Matrix (Fin 4) (Fin 4) (ZMod 3)) (i j : Fin 4) :
    Pi.single i 1 ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  rw [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

lemma sympForm_preserve (M : Sp4F3) (x y : Fin 4 → ZMod 3) :
    sympForm (M.mat *ᵥ x) (M.mat *ᵥ y) = sympForm x y := by
  rw [sympForm_mulVec, M.isSymp]
  rfl

lemma mul_mulVec (g M : Sp4F3) (x : Fin 4 → ZMod 3) :
    (g * M).mat *ᵥ x = g.mat *ᵥ (M.mat *ᵥ x) := by
  rw [Sp4F3.mul_mat, Matrix.mulVec_mulVec]

lemma mat_ext_of_mulVec {A B : Matrix (Fin 4) (Fin 4) (ZMod 3)}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  have hij := congr_fun (h (Pi.single j 1)) i
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.col_apply] at hij

/-- Matrix of the symplectic transvection `T_{v, c}(x) = x + c · ω(x, v) · v`. -/
def transvMat (v : Fin 4 → ZMod 3) (c : ZMod 3) : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  1 + Matrix.of fun i j => c * v i * (Ω.mulVec v j)

lemma transvMat_mulVec (v : Fin 4 → ZMod 3) (c : ZMod 3) (x : Fin 4 → ZMod 3) :
    (transvMat v c) *ᵥ x = x + (c * sympForm x v) • v := by
  rw [transvMat, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sympForm, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  ring

lemma transvMat_isSymp (v : Fin 4 → ZMod 3) (c : ZMod 3) :
    (transvMat v c)ᵀ * Ω * (transvMat v c) = Ω := by
  have hform : ∀ x y : Fin 4 → ZMod 3,
      sympForm ((transvMat v c) *ᵥ x) ((transvMat v c) *ᵥ y) = sympForm x y := by
    intro x y
    rw [transvMat_mulVec, transvMat_mulVec]
    simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right,
      sympForm_alt]
    rw [sympForm_skew v y]
    ring
  ext i j
  have h := hform (Pi.single i 1) (Pi.single j 1)
  rw [sympForm_mulVec, sympForm, single_mulVec_apply, single_mulVec_apply] at h
  exact h

/-- Symplectic transvection `T_{v, c} ∈ Sp₄(𝔽₃)`. -/
def transv (v : Fin 4 → ZMod 3) (c : ZMod 3) : Sp4F3 :=
  ⟨transvMat v c, transvMat_isSymp v c⟩

lemma transv_mulVec (v : Fin 4 → ZMod 3) (c : ZMod 3) (x : Fin 4 → ZMod 3) :
    (transv v c).mat *ᵥ x = x + (c * sympForm x v) • v :=
  transvMat_mulVec v c x

lemma transv_mulVec_of_orth {v x : Fin 4 → ZMod 3} (c : ZMod 3) (h : sympForm x v = 0) :
    (transv v c).mat *ᵥ x = x := by
  rw [transv_mulVec, h, mul_zero, zero_smul, add_zero]

lemma transv_zero (v : Fin 4 → ZMod 3) : transv v 0 = 1 := by
  apply Sp4F3.ext
  apply mat_ext_of_mulVec
  intro x
  rw [transv_mulVec, zero_mul, zero_smul, add_zero, Sp4F3.one_mat, Matrix.one_mulVec]

lemma transv_add (v : Fin 4 → ZMod 3) (c₁ c₂ : ZMod 3) :
    transv v (c₁ + c₂) = transv v c₁ * transv v c₂ := by
  apply Sp4F3.ext
  apply mat_ext_of_mulVec
  intro x
  rw [Sp4F3.mul_mat, ← Matrix.mulVec_mulVec, transv_mulVec, transv_mulVec, transv_mulVec,
    sympForm_add_left, sympForm_smul_left, sympForm_alt]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma transv_neg (v : Fin 4 → ZMod 3) (c : ZMod 3) : transv (-v) c = transv v c := by
  apply Sp4F3.ext
  apply mat_ext_of_mulVec
  intro x
  rw [transv_mulVec, transv_mulVec]
  funext k
  simp only [sympForm_eq, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma conj_transv (g : Sp4F3) (v : Fin 4 → ZMod 3) (c : ZMod 3) :
    g * transv v c * g⁻¹ = transv (g.mat *ᵥ v) c := by
  have hinv : ∀ x, g.mat *ᵥ (g⁻¹.mat *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, ← Sp4F3.mul_mat, mul_inv_cancel, Sp4F3.one_mat,
      Matrix.one_mulVec]
  apply Sp4F3.ext
  apply mat_ext_of_mulVec
  intro x
  rw [mul_mulVec, mul_mulVec, transv_mulVec, transv_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, hinv, ← sympForm_preserve g (g⁻¹.mat *ᵥ x) v, hinv]

/-- Standard basis vectors of `𝔽₃⁴`. -/
def stdE (k : Fin 4) : Fin 4 → ZMod 3 := Pi.single k 1

lemma sympForm_stdE_01 : sympForm (stdE 0) (stdE 1) = 1 := by decide
lemma sympForm_stdE_23 : sympForm (stdE 2) (stdE 3) = 1 := by decide
lemma sympForm_stdE_02 : sympForm (stdE 0) (stdE 2) = 0 := by decide
lemma sympForm_stdE_03 : sympForm (stdE 0) (stdE 3) = 0 := by decide
lemma sympForm_stdE_12 : sympForm (stdE 1) (stdE 2) = 0 := by decide
lemma sympForm_stdE_13 : sympForm (stdE 1) (stdE 3) = 0 := by decide

lemma sympForm_e0_left (v : Fin 4 → ZMod 3) : sympForm (stdE 0) v = v 1 := by
  rw [sympForm_eq]; simp [stdE]
lemma sympForm_e1_left (v : Fin 4 → ZMod 3) : sympForm (stdE 1) v = 2 * v 0 := by
  rw [sympForm_eq]; simp [stdE]
lemma sympForm_e2_left (v : Fin 4 → ZMod 3) : sympForm (stdE 2) v = v 3 := by
  rw [sympForm_eq]; simp [stdE]
lemma sympForm_e0_right (u : Fin 4 → ZMod 3) : sympForm u (stdE 0) = 2 * u 1 := by
  rw [sympForm_eq]; simp [stdE]
lemma sympForm_e1_right (u : Fin 4 → ZMod 3) : sympForm u (stdE 1) = u 0 := by
  rw [sympForm_eq]; simp [stdE]
lemma sympForm_e2_right (u : Fin 4 → ZMod 3) : sympForm u (stdE 2) = 2 * u 3 := by
  rw [sympForm_eq]; simp [stdE]
lemma sympForm_e3_right (u : Fin 4 → ZMod 3) : sympForm u (stdE 3) = u 2 := by
  rw [sympForm_eq]; simp [stdE]

lemma sympForm_zero_left (y : Fin 4 → ZMod 3) : sympForm 0 y = 0 := by
  simp [sympForm]

lemma ne_zero_of_sympForm {x y : Fin 4 → ZMod 3} (h : sympForm x y = 1) : x ≠ 0 := by
  rintro rfl
  rw [sympForm_zero_left] at h
  exact zero_ne_one h

/-- Transvection moving `u` to `v` when `ω(u, v) ≠ 0`. -/
lemma transv_move_ne_zero {u v : Fin 4 → ZMod 3} (h : sympForm u v ≠ 0) :
    (transv (v - u) (sympForm u v)⁻¹).mat *ᵥ u = v := by
  rw [transv_mulVec, sympForm_sub_right, sympForm_alt, sub_zero, inv_mul_cancel₀ h, one_smul]
  abel

lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide

section Generation

variable (H : Subgroup Sp4F3) (hT : ∀ v : Fin 4 → ZMod 3, ∀ c : ZMod 3, transv v c ∈ H)
include hT

/-- Every nonzero vector is moved to `e₀` by at most two transvections. -/
lemma exists_move_e0 (u : Fin 4 → ZMod 3) (hu : u ≠ 0) :
    ∃ g ∈ H, g.mat *ᵥ u = stdE 0 := by
  by_cases h0 : sympForm u (stdE 0) ≠ 0
  · exact ⟨transv (stdE 0 - u) (sympForm u (stdE 0))⁻¹, hT _ _, transv_move_ne_zero h0⟩
  push Not at h0
  have hu1 : u 1 = 0 := by
    rw [sympForm_e0_right] at h0
    exact zmod3_eq_zero_of_two_mul h0
  have hexz : ∃ z : Fin 4 → ZMod 3, sympForm u z ≠ 0 ∧ sympForm z (stdE 0) ≠ 0 := by
    by_cases hu0 : u 0 ≠ 0
    · refine ⟨stdE 1, ?_, by decide⟩
      rwa [sympForm_e1_right]
    push Not at hu0
    by_cases hu2 : u 2 ≠ 0
    · refine ⟨stdE 1 + stdE 3, ?_, by decide⟩
      rwa [sympForm_add_right, sympForm_e1_right, sympForm_e3_right, hu0, zero_add]
    push Not at hu2
    have hu3 : u 3 ≠ 0 := by
      intro hu3
      apply hu
      funext i
      fin_cases i <;> assumption
    refine ⟨stdE 1 + stdE 2, ?_, by decide⟩
    rw [sympForm_add_right, sympForm_e1_right, sympForm_e2_right, hu0, zero_add]
    exact zmod3_two_mul_ne_zero hu3
  obtain ⟨z, huz, hze⟩ := hexz
  refine ⟨transv (stdE 0 - z) (sympForm z (stdE 0))⁻¹ * transv (z - u) (sympForm u z)⁻¹,
    H.mul_mem (hT _ _) (hT _ _), ?_⟩
  rw [mul_mulVec, transv_move_ne_zero huz, transv_move_ne_zero hze]

/-- Step 2: fixing `e₀`, also move the image of `e₁` back to `e₁`. -/
lemma exists_fix_e01 (M : Sp4F3) (h0 : M.mat *ᵥ stdE 0 = stdE 0) :
    ∃ g ∈ H, (g * M).mat *ᵥ stdE 0 = stdE 0 ∧ (g * M).mat *ᵥ stdE 1 = stdE 1 := by
  obtain ⟨v1, hv1⟩ : ∃ v, M.mat *ᵥ stdE 1 = v := ⟨_, rfl⟩
  have hv1_0 : sympForm (stdE 0) v1 = 1 := by
    rw [← hv1, ← h0, sympForm_preserve, sympForm_stdE_01]
  by_cases hve : sympForm v1 (stdE 1) ≠ 0
  · refine ⟨transv (stdE 1 - v1) (sympForm v1 (stdE 1))⁻¹, hT _ _, ?_, ?_⟩
    · rw [mul_mulVec, h0, transv_mulVec_of_orth]
      rw [sympForm_sub_right, sympForm_stdE_01, hv1_0, sub_self]
    · rw [mul_mulVec, hv1, transv_move_ne_zero hve]
  push Not at hve
  have hw0 : sympForm (stdE 0) (stdE 1 + stdE 0) = 1 := by decide
  have hw1 : sympForm (stdE 1 + stdE 0) (stdE 1) ≠ 0 := by decide
  have hvw : sympForm v1 (stdE 1 + stdE 0) ≠ 0 := by
    rw [sympForm_add_right, hve, zero_add, sympForm_skew, hv1_0]
    decide
  refine ⟨transv (stdE 1 - (stdE 1 + stdE 0)) (sympForm (stdE 1 + stdE 0) (stdE 1))⁻¹ *
      transv ((stdE 1 + stdE 0) - v1) (sympForm v1 (stdE 1 + stdE 0))⁻¹,
    H.mul_mem (hT _ _) (hT _ _), ?_, ?_⟩
  · have hA : (transv ((stdE 1 + stdE 0) - v1) (sympForm v1 (stdE 1 + stdE 0))⁻¹).mat *ᵥ
        stdE 0 = stdE 0 :=
      transv_mulVec_of_orth _ (by rw [sympForm_sub_right, hw0, hv1_0, sub_self])
    have hB : (transv (stdE 1 - (stdE 1 + stdE 0)) (sympForm (stdE 1 + stdE 0) (stdE 1))⁻¹).mat *ᵥ
        stdE 0 = stdE 0 :=
      transv_mulVec_of_orth _ (by decide)
    rw [mul_mulVec, h0, mul_mulVec, hA, hB]
  · rw [mul_mulVec, hv1, mul_mulVec, transv_move_ne_zero hvw, transv_move_ne_zero hw1]

/-- Step 3: fixing `e₀, e₁`, also move the image of `e₂` back to `e₂`. -/
lemma exists_fix_e012 (M : Sp4F3) (h0 : M.mat *ᵥ stdE 0 = stdE 0)
    (h1 : M.mat *ᵥ stdE 1 = stdE 1) :
    ∃ g ∈ H, (g * M).mat *ᵥ stdE 0 = stdE 0 ∧ (g * M).mat *ᵥ stdE 1 = stdE 1 ∧
      (g * M).mat *ᵥ stdE 2 = stdE 2 := by
  obtain ⟨v2, hv2⟩ : ∃ v, M.mat *ᵥ stdE 2 = v := ⟨_, rfl⟩
  have hv2_0 : sympForm (stdE 0) v2 = 0 := by
    rw [← hv2, ← h0, sympForm_preserve, sympForm_stdE_02]
  have hv2_1 : sympForm (stdE 1) v2 = 0 := by
    rw [← hv2, ← h1, sympForm_preserve, sympForm_stdE_12]
  have hv2_ne : v2 ≠ 0 := by
    apply ne_zero_of_sympForm (y := M.mat *ᵥ stdE 3)
    rw [← hv2, sympForm_preserve, sympForm_stdE_23]
  have hc1 : v2 1 = 0 := by rwa [sympForm_e0_left] at hv2_0
  have hc0 : v2 0 = 0 := by
    rw [sympForm_e1_left] at hv2_1
    exact zmod3_eq_zero_of_two_mul hv2_1
  by_cases hve : sympForm v2 (stdE 2) ≠ 0
  · refine ⟨transv (stdE 2 - v2) (sympForm v2 (stdE 2))⁻¹, hT _ _, ?_, ?_, ?_⟩
    · rw [mul_mulVec, h0, transv_mulVec_of_orth]
      rw [sympForm_sub_right, sympForm_stdE_02, hv2_0, sub_self]
    · rw [mul_mulVec, h1, transv_mulVec_of_orth]
      rw [sympForm_sub_right, sympForm_stdE_12, hv2_1, sub_self]
    · rw [mul_mulVec, hv2, transv_move_ne_zero hve]
  push Not at hve
  have hc3 : v2 3 = 0 := by
    rw [sympForm_e2_right] at hve
    exact zmod3_eq_zero_of_two_mul hve
  have hc2 : v2 2 ≠ 0 := by
    intro hc2
    apply hv2_ne
    funext i
    fin_cases i <;> assumption
  have hv2_e3 : sympForm v2 (stdE 3) ≠ 0 := by rwa [sympForm_e3_right]
  have he3_e2 : sympForm (stdE 3) (stdE 2) ≠ 0 := by decide
  refine ⟨transv (stdE 2 - stdE 3) (sympForm (stdE 3) (stdE 2))⁻¹ *
      transv (stdE 3 - v2) (sympForm v2 (stdE 3))⁻¹,
    H.mul_mem (hT _ _) (hT _ _), ?_, ?_, ?_⟩
  · have hA : (transv (stdE 3 - v2) (sympForm v2 (stdE 3))⁻¹).mat *ᵥ stdE 0 = stdE 0 :=
      transv_mulVec_of_orth _ (by rw [sympForm_sub_right, sympForm_stdE_03, hv2_0, sub_self])
    have hB : (transv (stdE 2 - stdE 3) (sympForm (stdE 3) (stdE 2))⁻¹).mat *ᵥ stdE 0 =
        stdE 0 :=
      transv_mulVec_of_orth _ (by decide)
    rw [mul_mulVec, h0, mul_mulVec, hA, hB]
  · have hA : (transv (stdE 3 - v2) (sympForm v2 (stdE 3))⁻¹).mat *ᵥ stdE 1 = stdE 1 :=
      transv_mulVec_of_orth _ (by rw [sympForm_sub_right, sympForm_stdE_13, hv2_1, sub_self])
    have hB : (transv (stdE 2 - stdE 3) (sympForm (stdE 3) (stdE 2))⁻¹).mat *ᵥ stdE 1 =
        stdE 1 :=
      transv_mulVec_of_orth _ (by decide)
    rw [mul_mulVec, h1, mul_mulVec, hA, hB]
  · rw [mul_mulVec, hv2, mul_mulVec, transv_move_ne_zero hv2_e3, transv_move_ne_zero he3_e2]

/-- Step 4: an element fixing `e₀, e₁, e₂` is a transvection along `e₂` up to `H`. -/
lemma exists_inv_of_fix_e012 (M : Sp4F3) (h0 : M.mat *ᵥ stdE 0 = stdE 0)
    (h1 : M.mat *ᵥ stdE 1 = stdE 1) (h2 : M.mat *ᵥ stdE 2 = stdE 2) :
    ∃ g ∈ H, g * M = 1 := by
  obtain ⟨v3, hv3⟩ : ∃ v, M.mat *ᵥ stdE 3 = v := ⟨_, rfl⟩
  have hv3_0 : sympForm (stdE 0) v3 = 0 := by
    rw [← hv3, ← h0, sympForm_preserve, sympForm_stdE_03]
  have hv3_1 : sympForm (stdE 1) v3 = 0 := by
    rw [← hv3, ← h1, sympForm_preserve, sympForm_stdE_13]
  have hv3_2 : sympForm (stdE 2) v3 = 1 := by
    rw [← hv3, ← h2, sympForm_preserve, sympForm_stdE_23]
  have hc1 : v3 1 = 0 := by rwa [sympForm_e0_left] at hv3_0
  have hc0 : v3 0 = 0 := by
    rw [sympForm_e1_left] at hv3_1
    exact zmod3_eq_zero_of_two_mul hv3_1
  have hc3 : v3 3 = 1 := by rwa [sympForm_e2_left] at hv3_2
  refine ⟨transv (stdE 2) (v3 2), hT _ _, Sp4F3.ext ?_⟩
  rw [Sp4F3.one_mat]
  apply mat_ext_of_mulVec
  intro x
  have hx : x = x 0 • stdE 0 + x 1 • stdE 1 + x 2 • stdE 2 + x 3 • stdE 3 := by
    funext i
    fin_cases i <;> simp [stdE]
  have hfix : ∀ k : Fin 4, (transv (stdE 2) (v3 2) * M).mat *ᵥ stdE k = stdE k := by
    intro k
    rw [mul_mulVec]
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · rw [h0, transv_mulVec_of_orth _ sympForm_stdE_02]
    · rw [h1, transv_mulVec_of_orth _ sympForm_stdE_12]
    · rw [h2, transv_mulVec_of_orth _ (sympForm_alt _)]
    · rw [hv3, transv_mulVec, sympForm_skew, hv3_2]
      funext i
      fin_cases i <;> simp [stdE, hc0, hc1, hc3]
  rw [hx]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hfix, Matrix.one_mulVec]

end Generation

/-- Any subgroup of `Sp₄(𝔽₃)` containing all symplectic transvections is the whole group. -/
theorem sp4_generated_by_transvections (H : Subgroup Sp4F3)
    (hT : ∀ v : Fin 4 → ZMod 3, ∀ c : ZMod 3, transv v c ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hne : M.mat *ᵥ stdE 0 ≠ 0 := by
    apply ne_zero_of_sympForm (y := M.mat *ᵥ stdE 1)
    rw [sympForm_preserve, sympForm_stdE_01]
  obtain ⟨g1, hg1, h1⟩ := exists_move_e0 H hT _ hne
  obtain ⟨g2, hg2, h20, h21⟩ := exists_fix_e01 H hT (g1 * M) (by rw [mul_mulVec, h1])
  obtain ⟨g3, hg3, h30, h31, h32⟩ := exists_fix_e012 H hT (g2 * (g1 * M)) h20 h21
  obtain ⟨g4, hg4, h4⟩ := exists_inv_of_fix_e012 H hT (g3 * (g2 * (g1 * M))) h30 h31 h32
  have hprod : (g4 * g3 * g2 * g1) * M = 1 := by simpa only [mul_assoc] using h4
  rw [eq_inv_of_mul_eq_one_right hprod]
  exact H.inv_mem (H.mul_mem (H.mul_mem (H.mul_mem hg4 hg3) hg2) hg1)

/-- The 8 basis lifts in `Sp₄(𝔽₃)` corresponding to `x₊` and `x₋` on the basis of `V`. -/
def genSp4 : Fin 8 → Sp4F3
  | 0 => B0
  | 1 => B1
  | 2 => B2
  | 3 => B3
  | 4 => Bm0
  | 5 => Bm1
  | 6 => Bm2
  | 7 => Bm3

lemma genSp4_mem_comap (k : Fin 8) : genSp4 k ∈ pi.range.comap qProj := by
  fin_cases k
  · exact ⟨xp H2F4.h11, by rw [pi_xp, Ep_h11]; rfl⟩
  · exact ⟨xp H2F4.h22, by rw [pi_xp, Ep_h22]; rfl⟩
  · exact ⟨xp H2F4.h12_1, by rw [pi_xp, Ep_h12_1]; rfl⟩
  · exact ⟨xp H2F4.h12_w, by rw [pi_xp, Ep_h12_w]; rfl⟩
  · exact ⟨xm H2F4.h11, by rw [pi_xm, Em_h11]; rfl⟩
  · exact ⟨xm H2F4.h22, by rw [pi_xm, Em_h22]; rfl⟩
  · exact ⟨xm H2F4.h12_1, by rw [pi_xm, Em_h12_1]; rfl⟩
  · exact ⟨xm H2F4.h12_w, by rw [pi_xm, Em_h12_w]; rfl⟩

/-- Base vector `v₀ = (0, 1, 0, 1)` of our explicit transvection in `q⁻¹(Im π)`. -/
def v0 : Fin 4 → ZMod 3 := ![0, 1, 0, 1]

/-- Explicit 6-generator identity realizing `-T_{v₀, 1}` in `q⁻¹(Im π)`. -/
lemma transv_v0_mem : transv v0 1 ∈ pi.range.comap qProj := by
  have hword : B0 * Bm2 * B1 * Bm3 * B2 * Bm3 = Sp4F3.negOne * transv v0 1 := by decide
  have hmem : B0 * Bm2 * B1 * Bm3 * B2 * Bm3 ∈ pi.range.comap qProj :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (genSp4_mem_comap 0) (genSp4_mem_comap 6)) (genSp4_mem_comap 1))
      (genSp4_mem_comap 7)) (genSp4_mem_comap 2)) (genSp4_mem_comap 7)
  rw [hword] at hmem
  rw [Subgroup.mem_comap, ← qProj_negOne_mul]
  exact hmem

/-- Fast coordinate action of the 8 basis generators on `𝔽₃⁴` as 4-tuples. -/
def applyGenTuple : Fin 8 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 →
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
  | 0, (a, b, c, d) => (a, b, 2 * c, 2 * d)
  | 1, (a, b, c, d) => (c, d, a, b)
  | 2, (a, b, c, d) => (2 * b, a, 2 * d, c)
  | 3, (a, b, c, d) => (a + b, a + 2 * b, c + d, c + 2 * d)
  | 4, (a, b, c, d) => (a + 2 * d, b, b + 2 * c, 2 * d)
  | 5, (a, b, c, d) => (c + 2 * d, d, a + b, b)
  | 6, (a, b, c, d) => (a + 2 * c, a + 2 * b + d, 2 * a + 2 * c, b + c + d)
  | 7, (a, b, c, d) => (2 * a + 2 * c + 2 * d, a + b + d, 2 * a + 2 * b + d, b + c)

/-- Convert a 4-tuple over `𝔽₃` to `Fin 4 → ZMod 3`. -/
def tupleToVec (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2]

lemma applyGenTuple_eq (k : Fin 8) (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    tupleToVec (applyGenTuple k t) = (genSp4 k).mat *ᵥ tupleToVec t := by
  rcases t with ⟨a, b, c, d⟩
  fin_cases k <;> funext i <;> fin_cases i <;>
    simp [applyGenTuple, tupleToVec, genSp4, B0, B1, B2, B3, Bm0, Bm1, Bm2, Bm3, mkSp4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Product of a word of generator indices in `Sp₄(𝔽₃)`. -/
def wordProd : List (Fin 8) → Sp4F3
  | [] => 1
  | k :: ks => genSp4 k * wordProd ks

/-- Fast tuple action of a word of generator indices. -/
def applyWordTuple : List (Fin 8) → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 →
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
  | [], t => t
  | k :: ks, t => applyGenTuple k (applyWordTuple ks t)

lemma wordProd_mem (w : List (Fin 8)) : wordProd w ∈ pi.range.comap qProj := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons k ks ih => exact Subgroup.mul_mem _ (genSp4_mem_comap k) ih

lemma applyWordTuple_eq (w : List (Fin 8)) (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    tupleToVec (applyWordTuple w t) = (wordProd w).mat *ᵥ tupleToVec t := by
  induction w with
  | nil => rw [applyWordTuple, wordProd, Sp4F3.one_mat, Matrix.one_mulVec]
  | cons k ks ih => rw [applyWordTuple, wordProd, mul_mulVec, applyGenTuple_eq, ih]

/-- Explicit depth `≤ 3` words in `{genSp4 0, ..., genSp4 7}` mapping `v₀ = (0, 1, 0, 1)`
onto the 40 canonical projective representatives of `𝔽₃⁴`. -/
def orbitWordCanon : Fin 3 → Fin 3 → Fin 3 → Fin 3 → List (Fin 8)
  | 0, 0, 0, 1 => [6]
  | 0, 0, 1, 0 => [2, 6]
  | 0, 0, 1, 1 => [7, 4, 0]
  | 0, 0, 1, 2 => [3, 6]
  | 0, 1, 0, 0 => [6, 0]
  | 0, 1, 0, 1 => []
  | 0, 1, 0, 2 => [0]
  | 0, 1, 1, 0 => [6, 4, 0]
  | 0, 1, 1, 1 => [6, 2]
  | 0, 1, 1, 2 => [6, 3]
  | 0, 1, 2, 0 => [3, 5]
  | 0, 1, 2, 1 => [5, 4, 0]
  | 0, 1, 2, 2 => [1, 7]
  | 1, 0, 0, 0 => [2, 6, 0]
  | 1, 0, 0, 1 => [6, 4]
  | 1, 0, 0, 2 => [3, 7, 2]
  | 1, 0, 1, 0 => [2]
  | 1, 0, 1, 1 => [7, 0]
  | 1, 0, 1, 2 => [3, 7]
  | 1, 0, 2, 0 => [2, 0]
  | 1, 0, 2, 1 => [3, 5, 3]
  | 1, 0, 2, 2 => [0, 7, 0]
  | 1, 1, 0, 0 => [7, 4, 3]
  | 1, 1, 0, 1 => [5, 3]
  | 1, 1, 0, 2 => [7]
  | 1, 1, 1, 0 => [7, 3]
  | 1, 1, 1, 1 => [4, 0]
  | 1, 1, 1, 2 => [2, 5]
  | 1, 1, 2, 0 => [3, 7, 0]
  | 1, 1, 2, 1 => [7, 2]
  | 1, 1, 2, 2 => [4, 3]
  | 1, 2, 0, 0 => [6, 5]
  | 1, 2, 0, 1 => [6, 2, 0]
  | 1, 2, 0, 2 => [7, 6, 2]
  | 1, 2, 1, 0 => [2, 5, 3]
  | 1, 2, 1, 1 => [5, 0]
  | 1, 2, 1, 2 => [3]
  | 1, 2, 2, 0 => [7, 6]
  | 1, 2, 2, 1 => [4]
  | 1, 2, 2, 2 => [5]
  | _, _, _, _ => []

/-- Canonicalize a tuple in `𝔽₃⁴` so its first nonzero coordinate is `1`, then look up its word. -/
def orbitWord (a b c d : ZMod 3) : List (Fin 8) :=
  if a = 2 ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) then
    orbitWordCanon (-a) (-b) (-c) (-d)
  else orbitWordCanon a b c d

lemma orbitWord_hits : ∀ a b c d : ZMod 3,
    (a, b, c, d) ≠ (0, 0, 0, 0) →
    applyWordTuple (orbitWord a b c d) (0, 1, 0, 1) = (a, b, c, d) ∨
    applyWordTuple (orbitWord a b c d) (0, 1, 0, 1) = (-a, -b, -c, -d) := by
  decide

lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide

/-- Surjectivity of `π : St(V, R) ↠ PSp₄(𝔽₃)` (Lemma 4). -/
theorem pi_surjective : Function.Surjective pi := by
  have hT_all : ∀ v : Fin 4 → ZMod 3, ∀ c : ZMod 3, transv v c ∈ pi.range.comap qProj := by
    intro v c
    by_cases hv : v = 0
    · subst hv
      have h1 : transv 0 c = 1 := by
        apply Sp4F3.ext
        apply mat_ext_of_mulVec
        intro x
        rw [transv_mulVec, smul_zero, add_zero, Sp4F3.one_mat, Matrix.one_mulVec]
      rw [h1]
      exact Subgroup.one_mem _
    have hne : (v 0, v 1, v 2, v 3) ≠ (0, 0, 0, 0) := by
      intro h
      apply hv
      funext i
      fin_cases i
      · exact congr_arg Prod.fst h
      · exact congr_arg (fun p => p.2.1) h
      · exact congr_arg (fun p => p.2.2.1) h
      · exact congr_arg (fun p => p.2.2.2) h
    obtain ⟨w, hw⟩ : ∃ w, orbitWord (v 0) (v 1) (v 2) (v 3) = w := ⟨_, rfl⟩
    have hhit := orbitWord_hits (v 0) (v 1) (v 2) (v 3) hne
    rw [hw] at hhit
    have hg : wordProd w ∈ pi.range.comap qProj := wordProd_mem w
    have heq := applyWordTuple_eq w (0, 1, 0, 1)
    have hv0 : tupleToVec (0, 1, 0, 1) = v0 := rfl
    rw [hv0] at heq
    have hvec : (wordProd w).mat *ᵥ v0 = v ∨ (wordProd w).mat *ᵥ v0 = -v := by
      rcases hhit with h1 | h2
      · left
        rw [← heq, h1]
        funext i
        fin_cases i <;> rfl
      · right
        rw [← heq, h2]
        funext i
        fin_cases i <;> rfl
    have htv1 : transv v 1 ∈ pi.range.comap qProj := by
      have hconj : wordProd w * transv v0 1 * (wordProd w)⁻¹ ∈ pi.range.comap qProj :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hg transv_v0_mem) (Subgroup.inv_mem _ hg)
      rw [conj_transv] at hconj
      rcases hvec with h1 | h2
      · rwa [h1] at hconj
      · rwa [h2, transv_neg] at hconj
    rcases zmod3_cases c with rfl | rfl | rfl
    · rw [transv_zero]; exact Subgroup.one_mem _
    · exact htv1
    · have h2 : (2 : ZMod 3) = 1 + 1 := by decide
      rw [h2, transv_add]
      exact Subgroup.mul_mem _ htv1 htv1
  have hH_top : pi.range.comap qProj = ⊤ := sp4_generated_by_transvections _ hT_all
  intro y
  obtain ⟨M, rfl⟩ := QuotientGroup.mk'_surjective Sp4F3.centerZ2 y
  have hM : M ∈ pi.range.comap qProj := by rw [hH_top]; exact Subgroup.mem_top M
  exact hM

/-! ## Section 8: Pullback Central Extension, Non-Splitting, and Disproof of Conjecture (C) -/

/-- A surjective group homomorphism `p : E →* G` is a central extension if `ker p ≤ Z(E)`
(Neher Section 1.4). -/
structure IsCentralExtension {E G : Type*} [Group E] [Group G] (p : E →* G) : Prop where
  surjective : Function.Surjective p
  ker_le_center : p.ker ≤ Subgroup.center E

/-- A group `G` is centrally closed if every central extension `p : E →* G` splits uniquely
(Neher Section 1.4). -/
def CentrallyClosed (G : Type) [Group G] : Prop :=
  ∀ (E : Type) [Group E] (p : E →* G), IsCentralExtension p →
    ∃! s : G →* E, p.comp s = MonoidHom.id G

/-- Pullback (fiber product) `E = {(g, M) ∈ St(V, R) × Sp₄(𝔽₃) | π(g) = q(M)}` as a subgroup. -/
def pullbackSubgroup : Subgroup (StH2F4 × Sp4F3) :=
  MonoidHom.eqLocus (pi.comp (MonoidHom.fst StH2F4 Sp4F3))
    (qProj.comp (MonoidHom.snd StH2F4 Sp4F3))

/-- The pullback central extension group `E`. -/
abbrev PullbackExt : Type := pullbackSubgroup

/-- First projection `p₁ : E →* St(V, R)`. -/
def p1 : PullbackExt →* StH2F4 :=
  (MonoidHom.fst StH2F4 Sp4F3).comp pullbackSubgroup.subtype

/-- Second projection `p₂ : E →* Sp₄(𝔽₃)`. -/
def p2 : PullbackExt →* Sp4F3 :=
  (MonoidHom.snd StH2F4 Sp4F3).comp pullbackSubgroup.subtype

lemma p1_p2_compat (e : PullbackExt) : pi (p1 e) = qProj (p2 e) := e.2

/-- Lemma 5 (Part 1): `p₁ : E →* St(V, R)` is a central extension of `St(V, R)`. -/
theorem pullback_isCentralExtension : IsCentralExtension p1 where
  surjective g := by
    obtain ⟨M, hM⟩ := QuotientGroup.mk'_surjective Sp4F3.centerZ2 (pi g)
    exact ⟨⟨(g, M), hM.symm⟩, rfl⟩
  ker_le_center := by
    intro e he
    rw [Subgroup.mem_center_iff]
    intro x
    have he1 : e.1.1 = 1 := he
    have he2 : e.1.2 ∈ Sp4F3.centerZ2 := by
      have h2 : pi e.1.1 = qProj e.1.2 := e.2
      have hq : qProj e.1.2 = 1 := by rw [← h2, he1, map_one]
      exact (QuotientGroup.eq_one_iff e.1.2).mp hq
    have hcomm2 : x.1.2 * e.1.2 = e.1.2 * x.1.2 :=
      (Subgroup.mem_center_iff.mp (Sp4F3.centerZ2_le_center he2)) x.1.2
    apply Subtype.ext
    apply Prod.ext
    · change x.1.1 * e.1.1 = e.1.1 * x.1.1
      rw [he1, mul_one, one_mul]
    · exact hcomm2

/-- The pullback central extension has a nontrivial central element `(1, -I₄)` in `ker p₁`. -/
theorem pullback_ker_nontrivial : ∃ k : PullbackExt, k ∈ p1.ker ∧ k ≠ 1 := by
  have hmem : (1, Sp4F3.negOne) ∈ pullbackSubgroup := by
    change pi 1 = qProj Sp4F3.negOne
    rw [map_one, ← mul_one Sp4F3.negOne, qProj_negOne_mul, map_one]
  refine ⟨⟨(1, Sp4F3.negOne), hmem⟩, MonoidHom.mem_ker.2 rfl, ?_⟩
  intro h
  have h2 : Sp4F3.negOne = 1 := congr_arg (fun e : PullbackExt => e.1.2) h
  exact Sp4F3.negOne_ne_one h2

/-- Non-splitting obstruction: `p₁ : E →* St(V, R)` has NO splitting homomorphism. -/
theorem pullback_not_split : ¬ ∃ s : StH2F4 →* PullbackExt, p1.comp s = MonoidHom.id StH2F4 := by
  rintro ⟨s, hs⟩
  let piTilde : StH2F4 →* Sp4F3 := p2.comp s
  have hlift : ∀ g : StH2F4, qProj (piTilde g) = pi g := by
    intro g
    have h1 : p1 (s g) = g := congr_fun (congr_arg DFunLike.coe hs) g
    calc qProj (piTilde g) = qProj (p2 (s g)) := rfl
      _ = pi (p1 (s g)) := (p1_p2_compat (s g)).symm
      _ = pi g := by rw [h1]
  -- By (St1), x₊(h₁₁(1)) and x₊(h₂₂(1)) commute in St(V, R), hence their lifts commute in Sp₄(𝔽₃)
  have hcomm_st : ⁅xp H2F4.h11, xp H2F4.h22⁆ = 1 := by
    rw [commutatorElement_def, xp_comm H2F4.h11 H2F4.h22]; group
  have hcomm_tilde : ⁅piTilde (xp H2F4.h11), piTilde (xp H2F4.h22)⁆ = 1 := by
    rw [← map_commutatorElement, hcomm_st, map_one]
  -- Yet piTilde(x₊(h₁₁(1))) = ±B₀ and piTilde(x₊(h₂₂(1))) = ±B₁, so their commutator is [B₀, B₁] = -I₄
  have hA : piTilde (xp H2F4.h11) = B0 ∨ piTilde (xp H2F4.h11) = Sp4F3.negOne * B0 := by
    rw [← qProj_eq_iff, hlift, pi_xp, Ep_h11]
  have hB : piTilde (xp H2F4.h22) = B1 ∨ piTilde (xp H2F4.h22) = Sp4F3.negOne * B1 := by
    rw [← qProj_eq_iff, hlift, pi_xp, Ep_h22]
  have hcomm_neg_left : ∀ X Y : Sp4F3, ⁅Sp4F3.negOne * X, Y⁆ = ⁅X, Y⁆ := by
    intro X Y
    have hinv : Sp4F3.negOne⁻¹ = Sp4F3.negOne := inv_eq_of_mul_eq_one_right Sp4F3.negOne_sq
    simp only [commutatorElement_def, mul_inv_rev, hinv]
    calc Sp4F3.negOne * X * Y * (X⁻¹ * Sp4F3.negOne) * Y⁻¹
        = Sp4F3.negOne * (X * Y * X⁻¹) * Sp4F3.negOne * Y⁻¹ := by simp only [mul_assoc]
      _ = Sp4F3.negOne * (Sp4F3.negOne * (X * Y * X⁻¹)) * Y⁻¹ := by
          rw [mul_assoc Sp4F3.negOne, ← Sp4F3.negOne_mul_comm (X * Y * X⁻¹)]
      _ = (Sp4F3.negOne * Sp4F3.negOne) * (X * Y * X⁻¹) * Y⁻¹ := by simp only [mul_assoc]
      _ = X * Y * X⁻¹ * Y⁻¹ := by rw [Sp4F3.negOne_sq, one_mul]
  have hcomm_neg_right : ∀ X Y : Sp4F3, ⁅X, Sp4F3.negOne * Y⁆ = ⁅X, Y⁆ := by
    intro X Y
    have hinv : Sp4F3.negOne⁻¹ = Sp4F3.negOne := inv_eq_of_mul_eq_one_right Sp4F3.negOne_sq
    simp only [commutatorElement_def, mul_inv_rev, hinv]
    calc X * (Sp4F3.negOne * Y) * X⁻¹ * (Y⁻¹ * Sp4F3.negOne)
        = (Sp4F3.negOne * X) * Y * X⁻¹ * Y⁻¹ * Sp4F3.negOne := by
          rw [← mul_assoc, Sp4F3.negOne_mul_comm X]; simp only [mul_assoc]
      _ = Sp4F3.negOne * (X * Y * X⁻¹ * Y⁻¹) * Sp4F3.negOne := by simp only [mul_assoc]
      _ = Sp4F3.negOne * (Sp4F3.negOne * (X * Y * X⁻¹ * Y⁻¹)) := by
          rw [mul_assoc, ← Sp4F3.negOne_mul_comm (X * Y * X⁻¹ * Y⁻¹)]
      _ = (Sp4F3.negOne * Sp4F3.negOne) * (X * Y * X⁻¹ * Y⁻¹) := by simp only [mul_assoc]
      _ = X * Y * X⁻¹ * Y⁻¹ := by rw [Sp4F3.negOne_sq, one_mul]
  have hcomm_val : ⁅piTilde (xp H2F4.h11), piTilde (xp H2F4.h22)⁆ = Sp4F3.negOne := by
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB]
    · exact comm_B0_B1
    · rw [hcomm_neg_right]; exact comm_B0_B1
    · rw [hcomm_neg_left]; exact comm_B0_B1
    · rw [hcomm_neg_left, hcomm_neg_right]; exact comm_B0_B1
  rw [hcomm_val] at hcomm_tilde
  exact Sp4F3.negOne_ne_one hcomm_tilde

/-- `St(V, R)` is not centrally closed. -/
theorem StH2F4_not_centrallyClosed : ¬ CentrallyClosed StH2F4 := by
  intro hcc
  obtain ⟨s, hs, _⟩ := hcc PullbackExt p1 pullback_isCentralExtension
  exact pullback_not_split ⟨s, hs⟩

/-- Master Theorem (Unconditional Disproof of Neher's Conjecture (C), arXiv:1901.01313v1 §3.2(a)):
For the rank-2 Hermitian matrix Jordan pair `V = H₂(𝔽₄, *)` over `F = 𝔽₂`:
1. The exact centroid is `Γ(V) = 𝔽₂`.
2. `R = (V_{2ε₁}, V_{ε₁+ε₂}, V_{2ε₂})` is a fully idempotent `C₂^her`-division grading with
   `dim_{𝔽₂}(V_{ε₁+ε₂}) = 2 ≠ 1`.
3. `St(V, R)` is perfect.
4. `π : St(V, R) ↠ PSp₄(𝔽₃)` is a surjective group homomorphism.
5. `St(V, R)` has a nontrivial non-splitting central extension and is NOT centrally closed. -/
theorem neher_conjecture_C_false :
    (∀ c : Centroid, ∃! lam : ZMod 2, c = Centroid.ofScalar lam) ∧
    (Module.finrank (ZMod 2) (VRoot .e1PlusE2) = 2 ∧
     Module.finrank (ZMod 2) (VRoot .e1PlusE2) ≠ 1) ∧
    (∀ β : Root1, ∀ x : H2F4,
      x ∈ VRoot β ↔ ∀ α : Root1, x ∈ peirceSpace (eRoot α) (Root1.cartanPairing β α)) ∧
    (∀ α : Root1, ∀ x : H2F4, x ∈ VRoot α → x ≠ 0 →
      (∀ y ∈ VRoot α, H2F4.Q x y ∈ VRoot α) ∧
      (∀ y ∈ VRoot α, H2F4.Q x (H2F4.Q x y) = y)) ∧
    (commutator StH2F4 = ⊤) ∧
    (Function.Surjective pi) ∧
    (¬ CentrallyClosed StH2F4) :=
  ⟨centroid_eq_F2,
   ⟨finrank_short_root, finrank_short_root_ne_one⟩,
   fully_idempotent,
   division_grading,
   StH2F4_perfect,
   pi_surjective,
   StH2F4_not_centrallyClosed⟩

end NeherSteinbergJordanPair
