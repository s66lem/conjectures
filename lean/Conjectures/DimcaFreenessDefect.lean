import Mathlib

/-!
# Dimca's Conjecture 3.8 fails in degree 7

A. Dimca, *On free curves and related open problems*, arXiv:2312.07591v2,
Conjecture 3.8 (`conj1G`): for a reduced plane curve `C : f = 0`, the freeness defect `ν(C)`
is determined by `deg C` and the list of analytic types of the singularities of `C`.

We take
* `f₁ = z (x³ - x y² + z³) (x³ - x y² + 2 z³)`,
* `f₂ = x y z (x³ z + y³ x + z³ y)` (Klein quartic plus its flex triangle),

and prove in Lean:
* both are homogeneous of degree 7 and squarefree; their factors are smooth and pairwise
  non-associated;
* the affine cone over each singular locus is the union of three explicit lines
  (`Sing C₁ = {(0:1:0), (1:1:0), (1:-1:0)}`, `Sing C₂ = {(1:0:0), (0:1:0), (0:0:1)}`);
* at each of these six points, in an affine chart transverse to the point, the local equation
  is contact equivalent to `D₈ : u (w² - u⁶) = 0` through a polynomial coordinate change with
  nonzero Jacobian determinant at the origin and a polynomial unit;
* `mdr f₁ = 2` and `mdr f₂ = 4`, with `D₀(f)_q` the space of degree-`q` Jacobian syzygies.

The freeness defect `ν` is defined from the saturation of the Jacobian ideal, as in Section 2 of
the paper. Its values are obtained from Dimca's Theorem 2.3 (`thmN`), which enters only as an
explicit hypothesis `DimcaThm23`; it is not proved here. With any common total Tjurina number `τ`
the theorem gives `ν(C₁) = 28 - τ` and `ν(C₂) = 27 - τ`, so `ν(C₁) ≠ ν(C₂)`.
-/

open MvPolynomial

namespace DimcaFreenessDefect

noncomputable section

/-- `S = ℂ[x, y, z]` with `x = X 0`, `y = X 1`, `z = X 2`. -/
abbrev S := MvPolynomial (Fin 3) ℂ

/-- Coordinates `(s, t) = (X 0, X 1)` on an affine chart of `ℙ²`. -/
abbrev S2 := MvPolynomial (Fin 2) ℂ

/-! ## Exponent vectors -/

/-- Unfolds `mk` and evaluates `Finsupp.single`. -/
syntax "mk_simp" : tactic

/-- The exponent vector of `x^a y^b z^c`. -/
def mk (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

macro_rules
  | `(tactic| mk_simp) => `(tactic| simp [mk, Finsupp.single_apply])

@[simp] lemma mk_apply_zero (a b c : ℕ) : mk a b c 0 = a := by
  mk_simp

@[simp] lemma mk_apply_one (a b c : ℕ) : mk a b c 1 = b := by
  mk_simp

@[simp] lemma mk_apply_two (a b c : ℕ) : mk a b c 2 = c := by
  mk_simp

lemma ext3 {d e : Fin 3 →₀ ℕ} (h0 : d 0 = e 0) (h1 : d 1 = e 1) (h2 : d 2 = e 2) : d = e := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

lemma eq_mk (d : Fin 3 →₀ ℕ) : d = mk (d 0) (d 1) (d 2) :=
  ext3 (mk_apply_zero _ _ _).symm (mk_apply_one _ _ _).symm (mk_apply_two _ _ _).symm

lemma mk_le_mk {a b c a' b' c' : ℕ} : mk a b c ≤ mk a' b' c' ↔ a ≤ a' ∧ b ≤ b' ∧ c ≤ c' := by
  constructor
  · intro h
    have h0 := Finsupp.le_def.1 h 0
    have h1 := Finsupp.le_def.1 h 1
    have h2 := Finsupp.le_def.1 h 2
    rw [mk_apply_zero, mk_apply_zero] at h0
    rw [mk_apply_one, mk_apply_one] at h1
    rw [mk_apply_two, mk_apply_two] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    rw [Finsupp.le_def]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

lemma mk_sub_mk (a b c a' b' c' : ℕ) :
    mk a' b' c' - mk a b c = mk (a' - a) (b' - b) (c' - c) :=
  ext3 (by simp) (by simp) (by simp)

lemma degree_mk (a b c : ℕ) : (mk a b c).degree = a + b + c := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, mk_apply_zero, mk_apply_one, mk_apply_two]

lemma monomial_mk (a b c : ℕ) (r : ℂ) :
    (monomial (mk a b c) r : S) = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  simp only [mk, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one]

lemma monomial_mk_mem (a b c : ℕ) (r : ℂ) :
    (monomial (mk a b c) r : S) ∈ homogeneousSubmodule (Fin 3) ℂ (a + b + c) :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial r (degree_mk a b c))

/-- Coefficient of `x^{a'} y^{b'} z^{c'}` in `p · x^a y^b z^c`. -/
lemma coeff_mul_mon_mk (p : S) (a b c a' b' c' : ℕ) (r : ℂ) :
    coeff (mk a' b' c') (p * monomial (mk a b c) r) =
      if a ≤ a' then if b ≤ b' then if c ≤ c' then
        coeff (mk (a' - a) (b' - b) (c' - c)) p * r else 0 else 0 else 0 := by
  rw [coeff_mul_monomial', mk_sub_mk]
  by_cases h : a ≤ a' ∧ b ≤ b' ∧ c ≤ c'
  · rw [if_pos (mk_le_mk.2 h), if_pos h.1, if_pos h.2.1, if_pos h.2.2]
  · rw [if_neg (fun h' => h (mk_le_mk.1 h'))]
    split_ifs with h1 h2 h3
    · exact absurd ⟨h1, h2, h3⟩ h
    all_goals rfl

/-- A form of degree `q` all of whose degree-`q` coefficients vanish is zero. -/
lemma homog_zero {p : S} {q : ℕ} (hp : p ∈ homogeneousSubmodule (Fin 3) ℂ q)
    (h : ∀ a b c : ℕ, a + b + c = q → coeff (mk a b c) p = 0) : p = 0 := by
  ext d
  rw [coeff_zero, eq_mk d]
  by_cases hd : d 0 + d 1 + d 2 = q
  · exact h _ _ _ hd
  · exact ((mem_homogeneousSubmodule q p).1 hp).coeff_eq_zero (by rw [degree_mk]; exact hd)

/-- Coefficient extraction from a syzygy equation written in monomial form. -/
syntax "coeff_extract" " at " ident : tactic
macro_rules
  | `(tactic| coeff_extract at $h:ident) =>
    `(tactic| simp only [mul_add, coeff_add, coeff_mul_mon_mk, coeff_zero, Nat.reduceLeDiff,
        Nat.reduceSub, ↓reduceIte] at $h:ident)

/-! ## Derivatives of variables and numerals -/

lemma pd_X00 : pderiv 0 (X 0 : S) = 1 := pderiv_X_self 0
lemma pd_X11 : pderiv 1 (X 1 : S) = 1 := pderiv_X_self 1
lemma pd_X22 : pderiv 2 (X 2 : S) = 1 := pderiv_X_self 2
lemma pd_X01 : pderiv 0 (X 1 : S) = 0 := pderiv_X_of_ne (by decide)
lemma pd_X02 : pderiv 0 (X 2 : S) = 0 := pderiv_X_of_ne (by decide)
lemma pd_X10 : pderiv 1 (X 0 : S) = 0 := pderiv_X_of_ne (by decide)
lemma pd_X12 : pderiv 1 (X 2 : S) = 0 := pderiv_X_of_ne (by decide)
lemma pd_X20 : pderiv 2 (X 0 : S) = 0 := pderiv_X_of_ne (by decide)
lemma pd_X21 : pderiv 2 (X 1 : S) = 0 := pderiv_X_of_ne (by decide)
lemma pd2_X00 : pderiv 0 (X 0 : S2) = 1 := pderiv_X_self 0
lemma pd2_X11 : pderiv 1 (X 1 : S2) = 1 := pderiv_X_self 1
lemma pd2_X01 : pderiv 0 (X 1 : S2) = 0 := pderiv_X_of_ne (by decide)
lemma pd2_X10 : pderiv 1 (X 0 : S2) = 0 := pderiv_X_of_ne (by decide)

lemma pd_two (i : Fin 3) : pderiv i (2 : S) = 0 := by
  simpa using (pderiv i).map_natCast 2
lemma pd2_two (i : Fin 2) : pderiv i (2 : S2) = 0 := by
  simpa using (pderiv i).map_natCast 2
lemma pd2_three (i : Fin 2) : pderiv i (3 : S2) = 0 := by
  simpa using (pderiv i).map_natCast 3
lemma pd2_four (i : Fin 2) : pderiv i (4 : S2) = 0 := by
  simpa using (pderiv i).map_natCast 4

/-- Expands derivatives of explicit polynomials by the Leibniz rule. -/
syntax "pd_simp" (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| pd_simp $[$loc]?) =>
    `(tactic| simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
        pd_two, pd2_two, pd2_three, pd2_four, pderiv_one, Nat.reduceSub, pd_X00, pd_X11, pd_X22, pd_X01, pd_X02, pd_X10, pd_X12, pd_X20,
        pd_X21, pd2_X00, pd2_X11, pd2_X01, pd2_X10, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.cast_one, mul_zero, mul_one, zero_add, add_zero, smul_zero] $[$loc]?)

/-- Pushes evaluation through an explicit polynomial. -/
syntax "ev_simp" (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ev_simp $[$loc]?) =>
    `(tactic| simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
        map_zero, eval_X] $[$loc]?)

/-- Evaluates explicit vectors `c • ![a, b, c]`. -/
syntax "vec_simp" : tactic
macro_rules
  | `(tactic| vec_simp) =>
    `(tactic| simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])

/-- Evaluates `aeval` at an explicit chart `![u, v, w]`. -/
syntax "chart_simp" : tactic
macro_rules
  | `(tactic| chart_simp) =>
    `(tactic| simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
        aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons])

/-- Evaluates an explicit vector of monomials in `X`-form. -/
syntax "rho_simp" : tactic
macro_rules
  | `(tactic| rho_simp) =>
    `(tactic| simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, monomial_mk, map_neg, map_ofNat, map_one])

/-! ## The two curves -/

/-- `K₁ = x³ - x y² + z³`. -/
def K₁ : S := X 0 ^ 3 - X 0 * X 1 ^ 2 + X 2 ^ 3

/-- `K₂ = x³ - x y² + 2 z³`. -/
def K₂ : S := X 0 ^ 3 - X 0 * X 1 ^ 2 + 2 * X 2 ^ 3

/-- `f₁ = z K₁ K₂`. -/
def f₁ : S := X 2 * K₁ * K₂

/-- The Klein quartic `Q₄ = x³ z + y³ x + z³ y`. -/
def Q₄ : S := X 0 ^ 3 * X 2 + X 1 ^ 3 * X 0 + X 2 ^ 3 * X 1

/-- `f₂ = x y z Q₄`. -/
def f₂ : S := X 0 * X 1 * X 2 * Q₄

lemma f₁_mon : f₁ = monomial (mk 6 0 1) 1 + monomial (mk 4 2 1) (-2) + monomial (mk 3 0 4) 3 +
    monomial (mk 2 4 1) 1 + monomial (mk 1 2 4) (-3) + monomial (mk 0 0 7) 2 := by
  simp only [f₁, K₁, K₂, monomial_mk, map_one, map_neg, map_ofNat]
  ring

lemma f₂_mon : f₂ = monomial (mk 4 1 2) 1 + monomial (mk 2 4 1) 1 + monomial (mk 1 2 4) 1 := by
  simp only [f₂, Q₄, monomial_mk, map_one]
  ring

theorem f₁_isHomogeneous : f₁.IsHomogeneous 7 := by
  rw [f₁_mon, ← mem_homogeneousSubmodule]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;> exact monomial_mk_mem _ _ _ _

theorem f₂_isHomogeneous : f₂.IsHomogeneous 7 := by
  rw [f₂_mon, ← mem_homogeneousSubmodule]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;> exact monomial_mk_mem _ _ _ _

/-! ## Jacobian derivatives -/

lemma pd_f₁_0 : pderiv 0 f₁ = (3 * X 0 ^ 2 - X 1 ^ 2) * X 2 *
    (2 * (X 0 ^ 3 - X 0 * X 1 ^ 2) + 3 * X 2 ^ 3) := by
  simp only [f₁, K₁, K₂]; pd_simp; ring

lemma pd_f₁_1 : pderiv 1 f₁ = -(2 * X 0 * X 1) * X 2 *
    (2 * (X 0 ^ 3 - X 0 * X 1 ^ 2) + 3 * X 2 ^ 3) := by
  simp only [f₁, K₁, K₂]; pd_simp; ring

lemma pd_f₁_2 : pderiv 2 f₁ = (X 0 ^ 3 - X 0 * X 1 ^ 2) ^ 2 +
    12 * X 2 ^ 3 * (X 0 ^ 3 - X 0 * X 1 ^ 2) + 14 * X 2 ^ 6 := by
  simp only [f₁, K₁, K₂]; pd_simp; ring

lemma pd_f₂_0 : pderiv 0 f₂ =
    4 * X 0 ^ 3 * X 1 * X 2 ^ 2 + 2 * X 0 * X 1 ^ 4 * X 2 + X 1 ^ 2 * X 2 ^ 4 := by
  simp only [f₂, Q₄]; pd_simp; ring

lemma pd_f₂_1 : pderiv 1 f₂ =
    X 0 ^ 4 * X 2 ^ 2 + 4 * X 0 ^ 2 * X 1 ^ 3 * X 2 + 2 * X 0 * X 1 * X 2 ^ 4 := by
  simp only [f₂, Q₄]; pd_simp; ring

lemma pd_f₂_2 : pderiv 2 f₂ =
    2 * X 0 ^ 4 * X 1 * X 2 + X 0 ^ 2 * X 1 ^ 4 + 4 * X 0 * X 1 ^ 2 * X 2 ^ 3 := by
  simp only [f₂, Q₄]; pd_simp; ring

lemma pd_f₁_0m : pderiv 0 f₁ = monomial (mk 5 0 1) (6 : ℂ) + monomial (mk 3 2 1) (-8 : ℂ) +
    monomial (mk 2 0 4) (9 : ℂ) + monomial (mk 1 4 1) (2 : ℂ) + monomial (mk 0 2 4) (-3 : ℂ) := by
  rw [pd_f₁_0]; simp only [monomial_mk, map_neg, map_ofNat]; ring

lemma pd_f₁_1m : pderiv 1 f₁ = monomial (mk 4 1 1) (-4 : ℂ) + monomial (mk 2 3 1) (4 : ℂ) +
    monomial (mk 1 1 4) (-6 : ℂ) := by
  rw [pd_f₁_1]; simp only [monomial_mk, map_neg, map_ofNat]; ring

lemma pd_f₁_2m : pderiv 2 f₁ = monomial (mk 6 0 0) (1 : ℂ) + monomial (mk 4 2 0) (-2 : ℂ) +
    monomial (mk 3 0 3) (12 : ℂ) + monomial (mk 2 4 0) (1 : ℂ) + monomial (mk 1 2 3) (-12 : ℂ) +
    monomial (mk 0 0 6) (14 : ℂ) := by
  rw [pd_f₁_2]; simp only [monomial_mk, map_one, map_neg, map_ofNat]; ring

lemma pd_f₂_0m : pderiv 0 f₂ = monomial (mk 3 1 2) (4 : ℂ) + monomial (mk 1 4 1) (2 : ℂ) +
    monomial (mk 0 2 4) (1 : ℂ) := by
  rw [pd_f₂_0]; simp only [monomial_mk, map_one, map_ofNat]; ring

lemma pd_f₂_1m : pderiv 1 f₂ = monomial (mk 4 0 2) (1 : ℂ) + monomial (mk 2 3 1) (4 : ℂ) +
    monomial (mk 1 1 4) (2 : ℂ) := by
  rw [pd_f₂_1]; simp only [monomial_mk, map_one, map_ofNat]; ring

lemma pd_f₂_2m : pderiv 2 f₂ = monomial (mk 4 1 1) (2 : ℂ) + monomial (mk 2 4 0) (1 : ℂ) +
    monomial (mk 1 2 3) (4 : ℂ) := by
  rw [pd_f₂_2]; simp only [monomial_mk, map_one, map_ofNat]; ring

/-! ## Jacobian syzygies and `mdr` (Section 2 of the paper) -/

/-- `D₀(f)_q`: triples `ρ = (a, b, c)` of forms of degree `q` with `a f_x + b f_y + c f_z = 0`. -/
def D0 (f : S) (q : ℕ) : Submodule ℂ (Fin 3 → S) where
  carrier := {ρ | (∀ i, ρ i ∈ homogeneousSubmodule (Fin 3) ℂ q) ∧
    ρ 0 * pderiv 0 f + ρ 1 * pderiv 1 f + ρ 2 * pderiv 2 f = 0}
  add_mem' := by
    rintro ρ σ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => Submodule.add_mem _ (h1 i) (h3 i), ?_⟩
    simp only [Pi.add_apply]
    linear_combination h2 + h4
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, by simp⟩
  smul_mem' := by
    rintro c ρ ⟨h1, h2⟩
    refine ⟨fun i => Submodule.smul_mem _ c (h1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_C_mul]
    linear_combination C c * h2

/-- `mdr(f) = min {q : D₀(f)_q ≠ 0}`, the minimal degree of a Jacobian relation. -/
def mdr (f : S) : ℕ := sInf {q : ℕ | D0 f q ≠ ⊥}

/-- Enumerates the exponent triples of total degree 0. -/
lemma triples_0 {P : ℕ → ℕ → ℕ → Prop} (h000 : P 0 0 0) :
    ∀ a b c : ℕ, a + b + c = 0 → P a b c := by
  intro a b c h
  have : (a = 0 ∧ b = 0 ∧ c = 0) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩
  exacts [h000]

/-- Enumerates the exponent triples of total degree 1. -/
lemma triples_1 {P : ℕ → ℕ → ℕ → Prop} (h100 : P 1 0 0) (h010 : P 0 1 0) (h001 : P 0 0 1) :
    ∀ a b c : ℕ, a + b + c = 1 → P a b c := by
  intro a b c h
  have : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [h100, h010, h001]

/-- Enumerates the exponent triples of total degree 2. -/
lemma triples_2 {P : ℕ → ℕ → ℕ → Prop} (h200 : P 2 0 0) (h110 : P 1 1 0) (h101 : P 1 0 1) (h020 : P 0 2 0) (h011 : P 0 1 1) (h002 : P 0 0 2) :
    ∀ a b c : ℕ, a + b + c = 2 → P a b c := by
  intro a b c h
  have : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 2) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [h200, h110, h101, h020, h011, h002]

/-- Enumerates the exponent triples of total degree 3. -/
lemma triples_3 {P : ℕ → ℕ → ℕ → Prop} (h300 : P 3 0 0) (h210 : P 2 1 0) (h201 : P 2 0 1) (h120 : P 1 2 0) (h111 : P 1 1 1) (h102 : P 1 0 2) (h030 : P 0 3 0) (h021 : P 0 2 1) (h012 : P 0 1 2) (h003 : P 0 0 3) :
    ∀ a b c : ℕ, a + b + c = 3 → P a b c := by
  intro a b c h
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c = 3 - a - b := by omega
  interval_cases a <;> interval_cases b <;> first | omega | (subst hc; assumption)

lemma D0_f₁_0_c0 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₁ + ρ 1 * pderiv 1 f₁ + ρ 2 * pderiv 2 f₁ = 0) :
    ∀ a b c : ℕ, a + b + c = 0 → coeff (mk a b c) (ρ 0) = 0 := by
  rw [pd_f₁_0m, pd_f₁_1m, pd_f₁_2m] at hsyz
  have e1 := congrArg (coeff (mk 5 0 1)) hsyz
  coeff_extract at e1
  have z000 : coeff (mk 0 0 0) (ρ 0) = 0 := by
    linear_combination (1 / 6) * e1
  exact triples_0 z000

lemma D0_f₁_0_c1 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₁ + ρ 1 * pderiv 1 f₁ + ρ 2 * pderiv 2 f₁ = 0) :
    ∀ a b c : ℕ, a + b + c = 0 → coeff (mk a b c) (ρ 1) = 0 := by
  rw [pd_f₁_0m, pd_f₁_1m, pd_f₁_2m] at hsyz
  have e2 := congrArg (coeff (mk 4 1 1)) hsyz
  coeff_extract at e2
  have z000 : coeff (mk 0 0 0) (ρ 1) = 0 := by
    linear_combination (-1 / 4) * e2
  exact triples_0 z000

lemma D0_f₁_0_c2 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₁ + ρ 1 * pderiv 1 f₁ + ρ 2 * pderiv 2 f₁ = 0) :
    ∀ a b c : ℕ, a + b + c = 0 → coeff (mk a b c) (ρ 2) = 0 := by
  rw [pd_f₁_0m, pd_f₁_1m, pd_f₁_2m] at hsyz
  have e0 := congrArg (coeff (mk 6 0 0)) hsyz
  coeff_extract at e0
  have z000 : coeff (mk 0 0 0) (ρ 2) = 0 := by
    linear_combination (1) * e0
  exact triples_0 z000

theorem D0_f₁_0 : D0 f₁ 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro ρ ⟨hhom, hsyz⟩
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact homog_zero (hhom 0) (D0_f₁_0_c0 ρ hsyz)
  · exact homog_zero (hhom 1) (D0_f₁_0_c1 ρ hsyz)
  · exact homog_zero (hhom 2) (D0_f₁_0_c2 ρ hsyz)

lemma D0_f₁_1_c0 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₁ + ρ 1 * pderiv 1 f₁ + ρ 2 * pderiv 2 f₁ = 0) :
    ∀ a b c : ℕ, a + b + c = 1 → coeff (mk a b c) (ρ 0) = 0 := by
  rw [pd_f₁_0m, pd_f₁_1m, pd_f₁_2m] at hsyz
  have e2 := congrArg (coeff (mk 6 0 1)) hsyz
  coeff_extract at e2
  have e3 := congrArg (coeff (mk 5 1 1)) hsyz
  coeff_extract at e3
  have e4 := congrArg (coeff (mk 5 0 2)) hsyz
  coeff_extract at e4
  have e7 := congrArg (coeff (mk 3 3 1)) hsyz
  coeff_extract at e7
  have e8 := congrArg (coeff (mk 3 0 4)) hsyz
  coeff_extract at e8
  have z100 : coeff (mk 1 0 0) (ρ 0) = 0 := by
    linear_combination (4 / 21) * e2 + (-1 / 63) * e8
  have z010 : coeff (mk 0 1 0) (ρ 0) = 0 := by
    linear_combination (-1 / 2) * e3 + (-1 / 2) * e7
  have z001 : coeff (mk 0 0 1) (ρ 0) = 0 := by
    linear_combination (1 / 6) * e4
  exact triples_1 z100 z010 z001

lemma D0_f₁_1_c1 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₁ + ρ 1 * pderiv 1 f₁ + ρ 2 * pderiv 2 f₁ = 0) :
    ∀ a b c : ℕ, a + b + c = 1 → coeff (mk a b c) (ρ 1) = 0 := by
  rw [pd_f₁_0m, pd_f₁_1m, pd_f₁_2m] at hsyz
  have e2 := congrArg (coeff (mk 6 0 1)) hsyz
  coeff_extract at e2
  have e3 := congrArg (coeff (mk 5 1 1)) hsyz
  coeff_extract at e3
  have e5 := congrArg (coeff (mk 4 2 1)) hsyz
  coeff_extract at e5
  have e6 := congrArg (coeff (mk 4 1 2)) hsyz
  coeff_extract at e6
  have e7 := congrArg (coeff (mk 3 3 1)) hsyz
  coeff_extract at e7
  have e8 := congrArg (coeff (mk 3 0 4)) hsyz
  coeff_extract at e8
  have z100 : coeff (mk 1 0 0) (ρ 1) = 0 := by
    linear_combination (-1) * e3 + (-3 / 4) * e7
  have z010 : coeff (mk 0 1 0) (ρ 1) = 0 := by
    linear_combination (-13 / 42) * e2 + (-1 / 4) * e5 + (-1 / 63) * e8
  have z001 : coeff (mk 0 0 1) (ρ 1) = 0 := by
    linear_combination (-1 / 4) * e6
  exact triples_1 z100 z010 z001

lemma D0_f₁_1_c2 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₁ + ρ 1 * pderiv 1 f₁ + ρ 2 * pderiv 2 f₁ = 0) :
    ∀ a b c : ℕ, a + b + c = 1 → coeff (mk a b c) (ρ 2) = 0 := by
  rw [pd_f₁_0m, pd_f₁_1m, pd_f₁_2m] at hsyz
  have e0 := congrArg (coeff (mk 7 0 0)) hsyz
  coeff_extract at e0
  have e1 := congrArg (coeff (mk 6 1 0)) hsyz
  coeff_extract at e1
  have e2 := congrArg (coeff (mk 6 0 1)) hsyz
  coeff_extract at e2
  have e8 := congrArg (coeff (mk 3 0 4)) hsyz
  coeff_extract at e8
  have z100 : coeff (mk 1 0 0) (ρ 2) = 0 := by
    linear_combination (1) * e0
  have z010 : coeff (mk 0 1 0) (ρ 2) = 0 := by
    linear_combination (1) * e1
  have z001 : coeff (mk 0 0 1) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e2 + (2 / 21) * e8
  exact triples_1 z100 z010 z001

theorem D0_f₁_1 : D0 f₁ 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro ρ ⟨hhom, hsyz⟩
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact homog_zero (hhom 0) (D0_f₁_1_c0 ρ hsyz)
  · exact homog_zero (hhom 1) (D0_f₁_1_c1 ρ hsyz)
  · exact homog_zero (hhom 2) (D0_f₁_1_c2 ρ hsyz)

lemma D0_f₂_0_c0 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 0 → coeff (mk a b c) (ρ 0) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e2 := congrArg (coeff (mk 3 1 2)) hsyz
  coeff_extract at e2
  have z000 : coeff (mk 0 0 0) (ρ 0) = 0 := by
    linear_combination (1 / 4) * e2
  exact triples_0 z000

lemma D0_f₂_0_c1 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 0 → coeff (mk a b c) (ρ 1) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e1 := congrArg (coeff (mk 4 0 2)) hsyz
  coeff_extract at e1
  have z000 : coeff (mk 0 0 0) (ρ 1) = 0 := by
    linear_combination (1) * e1
  exact triples_0 z000

lemma D0_f₂_0_c2 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 0 → coeff (mk a b c) (ρ 2) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 4 1 1)) hsyz
  coeff_extract at e0
  have z000 : coeff (mk 0 0 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e0
  exact triples_0 z000

theorem D0_f₂_0 : D0 f₂ 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro ρ ⟨hhom, hsyz⟩
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact homog_zero (hhom 0) (D0_f₂_0_c0 ρ hsyz)
  · exact homog_zero (hhom 1) (D0_f₂_0_c1 ρ hsyz)
  · exact homog_zero (hhom 2) (D0_f₂_0_c2 ρ hsyz)

lemma D0_f₂_1_c0 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 1 → coeff (mk a b c) (ρ 0) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e3 := congrArg (coeff (mk 4 1 2)) hsyz
  coeff_extract at e3
  have e5 := congrArg (coeff (mk 3 2 2)) hsyz
  coeff_extract at e5
  have e6 := congrArg (coeff (mk 3 1 3)) hsyz
  coeff_extract at e6
  have e8 := congrArg (coeff (mk 1 2 4)) hsyz
  coeff_extract at e8
  have z100 : coeff (mk 1 0 0) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e3 + (-1 / 7) * e8
  have z010 : coeff (mk 0 1 0) (ρ 0) = 0 := by
    linear_combination (1 / 4) * e5
  have z001 : coeff (mk 0 0 1) (ρ 0) = 0 := by
    linear_combination (1 / 4) * e6
  exact triples_1 z100 z010 z001

lemma D0_f₂_1_c1 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 1 → coeff (mk a b c) (ρ 1) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e1 := congrArg (coeff (mk 5 0 2)) hsyz
  coeff_extract at e1
  have e3 := congrArg (coeff (mk 4 1 2)) hsyz
  coeff_extract at e3
  have e4 := congrArg (coeff (mk 4 0 3)) hsyz
  coeff_extract at e4
  have e7 := congrArg (coeff (mk 2 4 1)) hsyz
  coeff_extract at e7
  have z100 : coeff (mk 1 0 0) (ρ 1) = 0 := by
    linear_combination (1) * e1
  have z010 : coeff (mk 0 1 0) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e3 + (2 / 7) * e7
  have z001 : coeff (mk 0 0 1) (ρ 1) = 0 := by
    linear_combination (1) * e4
  exact triples_1 z100 z010 z001

lemma D0_f₂_1_c2 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 1 → coeff (mk a b c) (ρ 2) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 5 1 1)) hsyz
  coeff_extract at e0
  have e2 := congrArg (coeff (mk 4 2 1)) hsyz
  coeff_extract at e2
  have e7 := congrArg (coeff (mk 2 4 1)) hsyz
  coeff_extract at e7
  have e8 := congrArg (coeff (mk 1 2 4)) hsyz
  coeff_extract at e8
  have z100 : coeff (mk 1 0 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e0
  have z010 : coeff (mk 0 1 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e2
  have z001 : coeff (mk 0 0 1) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e7 + (2 / 7) * e8
  exact triples_1 z100 z010 z001

theorem D0_f₂_1 : D0 f₂ 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro ρ ⟨hhom, hsyz⟩
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact homog_zero (hhom 0) (D0_f₂_1_c0 ρ hsyz)
  · exact homog_zero (hhom 1) (D0_f₂_1_c1 ρ hsyz)
  · exact homog_zero (hhom 2) (D0_f₂_1_c2 ρ hsyz)

lemma D0_f₂_2_c0 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 2 → coeff (mk a b c) (ρ 0) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 6 1 1)) hsyz
  coeff_extract at e0
  have e1 := congrArg (coeff (mk 6 0 2)) hsyz
  coeff_extract at e1
  have e3 := congrArg (coeff (mk 5 1 2)) hsyz
  coeff_extract at e3
  have e4 := congrArg (coeff (mk 5 0 3)) hsyz
  coeff_extract at e4
  have e6 := congrArg (coeff (mk 4 2 2)) hsyz
  coeff_extract at e6
  have e7 := congrArg (coeff (mk 4 1 3)) hsyz
  coeff_extract at e7
  have e10 := congrArg (coeff (mk 3 3 2)) hsyz
  coeff_extract at e10
  have e11 := congrArg (coeff (mk 3 2 3)) hsyz
  coeff_extract at e11
  have e12 := congrArg (coeff (mk 3 1 4)) hsyz
  coeff_extract at e12
  have e15 := congrArg (coeff (mk 2 2 4)) hsyz
  coeff_extract at e15
  have e16 := congrArg (coeff (mk 1 3 4)) hsyz
  coeff_extract at e16
  have e17 := congrArg (coeff (mk 1 2 5)) hsyz
  coeff_extract at e17
  have z200 : coeff (mk 2 0 0) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e3 + (-1 / 7) * e15
  have z110 : coeff (mk 1 1 0) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e6 + (-1 / 7) * e16
  have z101 : coeff (mk 1 0 1) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e7 + (-1 / 7) * e17
  have z020 : coeff (mk 0 2 0) (ρ 0) = 0 := by
    linear_combination (-1) * e4 + (1 / 4) * e10
  have z011 : coeff (mk 0 1 1) (ρ 0) = 0 := by
    linear_combination (-1 / 2) * e0 + (1 / 4) * e11
  have z002 : coeff (mk 0 0 2) (ρ 0) = 0 := by
    linear_combination (-1 / 2) * e1 + (1 / 4) * e12
  exact triples_2 z200 z110 z101 z020 z011 z002

lemma D0_f₂_2_c1 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 2 → coeff (mk a b c) (ρ 1) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e1 := congrArg (coeff (mk 6 0 2)) hsyz
  coeff_extract at e1
  have e3 := congrArg (coeff (mk 5 1 2)) hsyz
  coeff_extract at e3
  have e4 := congrArg (coeff (mk 5 0 3)) hsyz
  coeff_extract at e4
  have e6 := congrArg (coeff (mk 4 2 2)) hsyz
  coeff_extract at e6
  have e7 := congrArg (coeff (mk 4 1 3)) hsyz
  coeff_extract at e7
  have e8 := congrArg (coeff (mk 4 0 4)) hsyz
  coeff_extract at e8
  have e9 := congrArg (coeff (mk 3 4 1)) hsyz
  coeff_extract at e9
  have e13 := congrArg (coeff (mk 2 5 1)) hsyz
  coeff_extract at e13
  have e14 := congrArg (coeff (mk 2 4 2)) hsyz
  coeff_extract at e14
  have z200 : coeff (mk 2 0 0) (ρ 1) = 0 := by
    linear_combination (1) * e1
  have z110 : coeff (mk 1 1 0) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e3 + (2 / 7) * e9
  have z101 : coeff (mk 1 0 1) (ρ 1) = 0 := by
    linear_combination (1) * e4
  have z020 : coeff (mk 0 2 0) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e6 + (2 / 7) * e13
  have z011 : coeff (mk 0 1 1) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e7 + (2 / 7) * e14
  have z002 : coeff (mk 0 0 2) (ρ 1) = 0 := by
    linear_combination (1) * e8
  exact triples_2 z200 z110 z101 z020 z011 z002

lemma D0_f₂_2_c2 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 2 → coeff (mk a b c) (ρ 2) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 6 1 1)) hsyz
  coeff_extract at e0
  have e1 := congrArg (coeff (mk 6 0 2)) hsyz
  coeff_extract at e1
  have e2 := congrArg (coeff (mk 5 2 1)) hsyz
  coeff_extract at e2
  have e5 := congrArg (coeff (mk 4 3 1)) hsyz
  coeff_extract at e5
  have e9 := congrArg (coeff (mk 3 4 1)) hsyz
  coeff_extract at e9
  have e13 := congrArg (coeff (mk 2 5 1)) hsyz
  coeff_extract at e13
  have e14 := congrArg (coeff (mk 2 4 2)) hsyz
  coeff_extract at e14
  have e15 := congrArg (coeff (mk 2 2 4)) hsyz
  coeff_extract at e15
  have e16 := congrArg (coeff (mk 1 3 4)) hsyz
  coeff_extract at e16
  have e17 := congrArg (coeff (mk 1 2 5)) hsyz
  coeff_extract at e17
  have z200 : coeff (mk 2 0 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e0
  have z110 : coeff (mk 1 1 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e2
  have z101 : coeff (mk 1 0 1) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e9 + (2 / 7) * e15
  have z020 : coeff (mk 0 2 0) (ρ 2) = 0 := by
    linear_combination (-2) * e1 + (1 / 2) * e5
  have z011 : coeff (mk 0 1 1) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e13 + (2 / 7) * e16
  have z002 : coeff (mk 0 0 2) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e14 + (2 / 7) * e17
  exact triples_2 z200 z110 z101 z020 z011 z002

theorem D0_f₂_2 : D0 f₂ 2 = ⊥ := by
  rw [eq_bot_iff]
  rintro ρ ⟨hhom, hsyz⟩
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact homog_zero (hhom 0) (D0_f₂_2_c0 ρ hsyz)
  · exact homog_zero (hhom 1) (D0_f₂_2_c1 ρ hsyz)
  · exact homog_zero (hhom 2) (D0_f₂_2_c2 ρ hsyz)

lemma D0_f₂_3_c0 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 3 → coeff (mk a b c) (ρ 0) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 7 1 1)) hsyz
  coeff_extract at e0
  have e1 := congrArg (coeff (mk 7 0 2)) hsyz
  coeff_extract at e1
  have e2 := congrArg (coeff (mk 6 2 1)) hsyz
  coeff_extract at e2
  have e3 := congrArg (coeff (mk 6 1 2)) hsyz
  coeff_extract at e3
  have e4 := congrArg (coeff (mk 6 0 3)) hsyz
  coeff_extract at e4
  have e6 := congrArg (coeff (mk 5 2 2)) hsyz
  coeff_extract at e6
  have e7 := congrArg (coeff (mk 5 1 3)) hsyz
  coeff_extract at e7
  have e8 := congrArg (coeff (mk 5 0 4)) hsyz
  coeff_extract at e8
  have e10 := congrArg (coeff (mk 4 3 2)) hsyz
  coeff_extract at e10
  have e11 := congrArg (coeff (mk 4 2 3)) hsyz
  coeff_extract at e11
  have e12 := congrArg (coeff (mk 4 1 4)) hsyz
  coeff_extract at e12
  have e13 := congrArg (coeff (mk 4 0 5)) hsyz
  coeff_extract at e13
  have e16 := congrArg (coeff (mk 3 3 3)) hsyz
  coeff_extract at e16
  have e17 := congrArg (coeff (mk 3 2 4)) hsyz
  coeff_extract at e17
  have e18 := congrArg (coeff (mk 3 1 5)) hsyz
  coeff_extract at e18
  have e19 := congrArg (coeff (mk 2 7 0)) hsyz
  coeff_extract at e19
  have e23 := congrArg (coeff (mk 2 3 4)) hsyz
  coeff_extract at e23
  have e24 := congrArg (coeff (mk 2 2 5)) hsyz
  coeff_extract at e24
  have e25 := congrArg (coeff (mk 1 7 1)) hsyz
  coeff_extract at e25
  have e26 := congrArg (coeff (mk 1 5 3)) hsyz
  coeff_extract at e26
  have e27 := congrArg (coeff (mk 1 4 4)) hsyz
  coeff_extract at e27
  have e28 := congrArg (coeff (mk 1 3 5)) hsyz
  coeff_extract at e28
  have e29 := congrArg (coeff (mk 1 2 6)) hsyz
  coeff_extract at e29
  have z300 : coeff (mk 3 0 0) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e3 + (-1 / 7) * e17 + (-8 / 7) * e19 + (2 / 7) * e26
  have z210 : coeff (mk 2 1 0) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e6 + (4 / 7) * e13 + (-1 / 7) * e23
  have z201 : coeff (mk 2 0 1) (ρ 0) = 0 := by
    linear_combination (2 / 7) * e7 + (-1 / 7) * e24
  have z120 : coeff (mk 1 2 0) (ρ 0) = 0 := by
    linear_combination (-9 / 7) * e4 + (2 / 7) * e10 + (1 / 14) * e18 + (-1 / 7) * e27
  have z111 : coeff (mk 1 1 1) (ρ 0) = 0 := by
    linear_combination (-4 / 7) * e0 + (2 / 7) * e11 + (-1 / 7) * e28
  have z102 : coeff (mk 1 0 2) (ρ 0) = 0 := by
    linear_combination (-4 / 7) * e1 + (2 / 7) * e12 + (-1 / 7) * e29
  have z030 : coeff (mk 0 3 0) (ρ 0) = 0 := by
    linear_combination (1 / 2) * e25
  have z021 : coeff (mk 0 2 1) (ρ 0) = 0 := by
    linear_combination (-1 / 2) * e2 + (-1) * e8 + (1 / 4) * e16
  have z012 : coeff (mk 0 1 2) (ρ 0) = 0 := by
    linear_combination (-2) * e19 + (1 / 2) * e26
  have z003 : coeff (mk 0 0 3) (ρ 0) = 0 := by
    linear_combination (-1 / 2) * e4 + (1 / 4) * e18
  exact triples_3 z300 z210 z201 z120 z111 z102 z030 z021 z012 z003

lemma D0_f₂_3_c1 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 3 → coeff (mk a b c) (ρ 1) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 7 1 1)) hsyz
  coeff_extract at e0
  have e1 := congrArg (coeff (mk 7 0 2)) hsyz
  coeff_extract at e1
  have e3 := congrArg (coeff (mk 6 1 2)) hsyz
  coeff_extract at e3
  have e4 := congrArg (coeff (mk 6 0 3)) hsyz
  coeff_extract at e4
  have e5 := congrArg (coeff (mk 5 3 1)) hsyz
  coeff_extract at e5
  have e6 := congrArg (coeff (mk 5 2 2)) hsyz
  coeff_extract at e6
  have e7 := congrArg (coeff (mk 5 1 3)) hsyz
  coeff_extract at e7
  have e8 := congrArg (coeff (mk 5 0 4)) hsyz
  coeff_extract at e8
  have e9 := congrArg (coeff (mk 4 4 1)) hsyz
  coeff_extract at e9
  have e10 := congrArg (coeff (mk 4 3 2)) hsyz
  coeff_extract at e10
  have e11 := congrArg (coeff (mk 4 2 3)) hsyz
  coeff_extract at e11
  have e12 := congrArg (coeff (mk 4 1 4)) hsyz
  coeff_extract at e12
  have e13 := congrArg (coeff (mk 4 0 5)) hsyz
  coeff_extract at e13
  have e14 := congrArg (coeff (mk 3 5 1)) hsyz
  coeff_extract at e14
  have e15 := congrArg (coeff (mk 3 4 2)) hsyz
  coeff_extract at e15
  have e19 := congrArg (coeff (mk 2 7 0)) hsyz
  coeff_extract at e19
  have e20 := congrArg (coeff (mk 2 6 1)) hsyz
  coeff_extract at e20
  have e21 := congrArg (coeff (mk 2 5 2)) hsyz
  coeff_extract at e21
  have e22 := congrArg (coeff (mk 2 4 3)) hsyz
  coeff_extract at e22
  have e25 := congrArg (coeff (mk 1 7 1)) hsyz
  coeff_extract at e25
  have z300 : coeff (mk 3 0 0) (ρ 1) = 0 := by
    linear_combination (1) * e1
  have z210 : coeff (mk 2 1 0) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e3 + (2 / 7) * e9 + (-4 / 7) * e19
  have z201 : coeff (mk 2 0 1) (ρ 1) = 0 := by
    linear_combination (1) * e4
  have z120 : coeff (mk 1 2 0) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e6 + (2 / 7) * e14
  have z111 : coeff (mk 1 1 1) (ρ 1) = 0 := by
    linear_combination (-1 / 7) * e7 + (2 / 7) * e15 + (-4 / 7) * e25
  have z102 : coeff (mk 1 0 2) (ρ 1) = 0 := by
    linear_combination (1) * e8
  have z030 : coeff (mk 0 3 0) (ρ 1) = 0 := by
    linear_combination (4 / 7) * e4 + (-1 / 7) * e10 + (2 / 7) * e20
  have z021 : coeff (mk 0 2 1) (ρ 1) = 0 := by
    linear_combination (2 / 7) * e0 + (-1 / 7) * e11 + (2 / 7) * e21
  have z012 : coeff (mk 0 1 2) (ρ 1) = 0 := by
    linear_combination (18 / 7) * e1 + (-4 / 7) * e5 + (-1 / 7) * e12 + (2 / 7) * e22
  have z003 : coeff (mk 0 0 3) (ρ 1) = 0 := by
    linear_combination (1) * e13
  exact triples_3 z300 z210 z201 z120 z111 z102 z030 z021 z012 z003

lemma D0_f₂_3_c2 (ρ : Fin 3 → S)
    (hsyz : ρ 0 * pderiv 0 f₂ + ρ 1 * pderiv 1 f₂ + ρ 2 * pderiv 2 f₂ = 0) :
    ∀ a b c : ℕ, a + b + c = 3 → coeff (mk a b c) (ρ 2) = 0 := by
  rw [pd_f₂_0m, pd_f₂_1m, pd_f₂_2m] at hsyz
  have e0 := congrArg (coeff (mk 7 1 1)) hsyz
  coeff_extract at e0
  have e1 := congrArg (coeff (mk 7 0 2)) hsyz
  coeff_extract at e1
  have e2 := congrArg (coeff (mk 6 2 1)) hsyz
  coeff_extract at e2
  have e4 := congrArg (coeff (mk 6 0 3)) hsyz
  coeff_extract at e4
  have e5 := congrArg (coeff (mk 5 3 1)) hsyz
  coeff_extract at e5
  have e9 := congrArg (coeff (mk 4 4 1)) hsyz
  coeff_extract at e9
  have e13 := congrArg (coeff (mk 4 0 5)) hsyz
  coeff_extract at e13
  have e14 := congrArg (coeff (mk 3 5 1)) hsyz
  coeff_extract at e14
  have e15 := congrArg (coeff (mk 3 4 2)) hsyz
  coeff_extract at e15
  have e17 := congrArg (coeff (mk 3 2 4)) hsyz
  coeff_extract at e17
  have e18 := congrArg (coeff (mk 3 1 5)) hsyz
  coeff_extract at e18
  have e19 := congrArg (coeff (mk 2 7 0)) hsyz
  coeff_extract at e19
  have e20 := congrArg (coeff (mk 2 6 1)) hsyz
  coeff_extract at e20
  have e21 := congrArg (coeff (mk 2 5 2)) hsyz
  coeff_extract at e21
  have e22 := congrArg (coeff (mk 2 4 3)) hsyz
  coeff_extract at e22
  have e23 := congrArg (coeff (mk 2 3 4)) hsyz
  coeff_extract at e23
  have e24 := congrArg (coeff (mk 2 2 5)) hsyz
  coeff_extract at e24
  have e25 := congrArg (coeff (mk 1 7 1)) hsyz
  coeff_extract at e25
  have e26 := congrArg (coeff (mk 1 5 3)) hsyz
  coeff_extract at e26
  have e27 := congrArg (coeff (mk 1 4 4)) hsyz
  coeff_extract at e27
  have e28 := congrArg (coeff (mk 1 3 5)) hsyz
  coeff_extract at e28
  have e29 := congrArg (coeff (mk 1 2 6)) hsyz
  coeff_extract at e29
  have z300 : coeff (mk 3 0 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e0
  have z210 : coeff (mk 2 1 0) (ρ 2) = 0 := by
    linear_combination (1 / 2) * e2
  have z201 : coeff (mk 2 0 1) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e9 + (2 / 7) * e17 + (18 / 7) * e19 + (-4 / 7) * e26
  have z120 : coeff (mk 1 2 0) (ρ 2) = 0 := by
    linear_combination (-2) * e1 + (1 / 2) * e5
  have z111 : coeff (mk 1 1 1) (ρ 2) = 0 := by
    linear_combination (-8 / 7) * e13 + (-1 / 7) * e14 + (2 / 7) * e23
  have z102 : coeff (mk 1 0 2) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e15 + (2 / 7) * e24 + (2 / 7) * e25
  have z030 : coeff (mk 0 3 0) (ρ 2) = 0 := by
    linear_combination (1) * e19
  have z021 : coeff (mk 0 2 1) (ρ 2) = 0 := by
    linear_combination (2 / 7) * e4 + (-1 / 7) * e18 + (-1 / 7) * e20 + (2 / 7) * e27
  have z012 : coeff (mk 0 1 2) (ρ 2) = 0 := by
    linear_combination (-1 / 7) * e21 + (2 / 7) * e28
  have z003 : coeff (mk 0 0 3) (ρ 2) = 0 := by
    linear_combination (-8 / 7) * e1 + (2 / 7) * e5 + (-1 / 7) * e22 + (2 / 7) * e29
  exact triples_3 z300 z210 z201 z120 z111 z102 z030 z021 z012 z003

theorem D0_f₂_3 : D0 f₂ 3 = ⊥ := by
  rw [eq_bot_iff]
  rintro ρ ⟨hhom, hsyz⟩
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact homog_zero (hhom 0) (D0_f₂_3_c0 ρ hsyz)
  · exact homog_zero (hhom 1) (D0_f₂_3_c1 ρ hsyz)
  · exact homog_zero (hhom 2) (D0_f₂_3_c2 ρ hsyz)


/-- The degree-2 syzygy `ρ₁ = (2 x y, 3 x² - y², 0)` of `f₁`. -/
def ρ₁ : Fin 3 → S :=
  ![monomial (mk 1 1 0) 2, monomial (mk 2 0 0) 3 + monomial (mk 0 2 0) (-1), 0]

/-- The degree-4 syzygy `ρ₂ = (-x⁴ - 2 x y z², y² z², 2 x³ z)` of `f₂`. -/
def ρ₂ : Fin 3 → S :=
  ![monomial (mk 4 0 0) (-1) + monomial (mk 1 1 2) (-2), monomial (mk 0 2 2) 1,
    monomial (mk 3 0 1) 2]

theorem ρ₁_mem : ρ₁ ∈ D0 f₁ 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact monomial_mk_mem 1 1 0 2
    · exact Submodule.add_mem _ (monomial_mk_mem 2 0 0 3) (monomial_mk_mem 0 2 0 (-1))
    · exact Submodule.zero_mem _
  · rw [pd_f₁_0, pd_f₁_1, pd_f₁_2]
    simp only [ρ₁]
    rho_simp
    ring

theorem ρ₂_mem : ρ₂ ∈ D0 f₂ 4 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact Submodule.add_mem _ (monomial_mk_mem 4 0 0 (-1)) (monomial_mk_mem 1 1 2 (-2))
    · exact monomial_mk_mem 0 2 2 1
    · exact monomial_mk_mem 3 0 1 2
  · rw [pd_f₂_0, pd_f₂_1, pd_f₂_2]
    simp only [ρ₂]
    rho_simp
    ring

theorem D0_f₁_2_ne : D0 f₁ 2 ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨ρ₁, ρ₁_mem, fun h => ?_⟩
  have := congrArg (fun ρ : Fin 3 → S => eval ![1, 0, 0] (ρ 1)) h
  norm_num [ρ₁, monomial_mk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this

theorem D0_f₂_4_ne : D0 f₂ 4 ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨ρ₂, ρ₂_mem, fun h => ?_⟩
  have := congrArg (fun ρ : Fin 3 → S => eval ![1, 1, 1] (ρ 1)) h
  norm_num [ρ₂, monomial_mk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this

/-- `mdr(f₁) = 2`. -/
theorem mdr_f₁ : mdr f₁ = 2 := by
  apply le_antisymm (Nat.sInf_le D0_f₁_2_ne)
  refine le_csInf ⟨2, D0_f₁_2_ne⟩ fun q (hq : D0 f₁ q ≠ ⊥) => ?_
  rcases Nat.lt_or_ge q 2 with hlt | hge
  swap
  · exact hge
  interval_cases q
  · exact absurd D0_f₁_0 hq
  · exact absurd D0_f₁_1 hq

/-- `mdr(f₂) = 4`. -/
theorem mdr_f₂ : mdr f₂ = 4 := by
  apply le_antisymm (Nat.sInf_le D0_f₂_4_ne)
  refine le_csInf ⟨4, D0_f₂_4_ne⟩ fun q (hq : D0 f₂ q ≠ ⊥) => ?_
  rcases Nat.lt_or_ge q 4 with hlt | hge
  swap
  · exact hge
  interval_cases q
  · exact absurd D0_f₂_0 hq
  · exact absurd D0_f₂_1 hq
  · exact absurd D0_f₂_2 hq
  · exact absurd D0_f₂_3 hq

/-! ## Singular loci -/

/-- `p ∈ ℂ³` lies on the affine cone over the singular locus of `f = 0`. -/
def IsSingCone (f : S) (p : Fin 3 → ℂ) : Prop :=
  eval p f = 0 ∧ eval p (pderiv 0 f) = 0 ∧ eval p (pderiv 1 f) = 0 ∧ eval p (pderiv 2 f) = 0

/-- `g = 0` is a smooth curve: the gradient of `g` vanishes on `g = 0` only at the origin. -/
def IsSmoothCurve (g : S) : Prop := ∀ p : Fin 3 → ℂ, IsSingCone g p → p = 0

/-- `(0 : 1 : 0)`. -/
def p₁ : Fin 3 → ℂ := ![0, 1, 0]
/-- `(1 : 1 : 0)`. -/
def p₂ : Fin 3 → ℂ := ![1, 1, 0]
/-- `(1 : -1 : 0)`. -/
def p₃ : Fin 3 → ℂ := ![1, -1, 0]
/-- `(1 : 0 : 0)`. -/
def q₁ : Fin 3 → ℂ := ![1, 0, 0]
/-- `(0 : 1 : 0)`. -/
def q₂ : Fin 3 → ℂ := ![0, 1, 0]
/-- `(0 : 0 : 1)`. -/
def q₃ : Fin 3 → ℂ := ![0, 0, 1]

lemma vext {p q : Fin 3 → ℂ} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  exacts [h0, h1, h2]

lemma ev_f₁ (p : Fin 3 → ℂ) : eval p f₁ =
    p 2 * (p 0 ^ 3 - p 0 * p 1 ^ 2 + p 2 ^ 3) * (p 0 ^ 3 - p 0 * p 1 ^ 2 + 2 * p 2 ^ 3) := by
  simp only [f₁, K₁, K₂]; ev_simp

lemma ev_f₁_0 (p : Fin 3 → ℂ) : eval p (pderiv 0 f₁) = (3 * p 0 ^ 2 - p 1 ^ 2) * p 2 *
    (2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3) := by
  rw [pd_f₁_0]; ev_simp

lemma ev_f₁_1 (p : Fin 3 → ℂ) : eval p (pderiv 1 f₁) = -(2 * p 0 * p 1) * p 2 *
    (2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3) := by
  rw [pd_f₁_1]; ev_simp

lemma ev_f₁_2 (p : Fin 3 → ℂ) : eval p (pderiv 2 f₁) = (p 0 ^ 3 - p 0 * p 1 ^ 2) ^ 2 +
    12 * p 2 ^ 3 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 14 * p 2 ^ 6 := by
  rw [pd_f₁_2]; ev_simp

lemma ev_f₂ (p : Fin 3 → ℂ) : eval p f₂ =
    p 0 * p 1 * p 2 * (p 0 ^ 3 * p 2 + p 1 ^ 3 * p 0 + p 2 ^ 3 * p 1) := by
  simp only [f₂, Q₄]; ev_simp

lemma ev_f₂_0 (p : Fin 3 → ℂ) : eval p (pderiv 0 f₂) =
    4 * p 0 ^ 3 * p 1 * p 2 ^ 2 + 2 * p 0 * p 1 ^ 4 * p 2 + p 1 ^ 2 * p 2 ^ 4 := by
  rw [pd_f₂_0]; ev_simp

lemma ev_f₂_1 (p : Fin 3 → ℂ) : eval p (pderiv 1 f₂) =
    p 0 ^ 4 * p 2 ^ 2 + 4 * p 0 ^ 2 * p 1 ^ 3 * p 2 + 2 * p 0 * p 1 * p 2 ^ 4 := by
  rw [pd_f₂_1]; ev_simp

lemma ev_f₂_2 (p : Fin 3 → ℂ) : eval p (pderiv 2 f₂) =
    2 * p 0 ^ 4 * p 1 * p 2 + p 0 ^ 2 * p 1 ^ 4 + 4 * p 0 * p 1 ^ 2 * p 2 ^ 3 := by
  rw [pd_f₂_2]; ev_simp

lemma sq_zero {a : ℂ} (h : a ^ 2 = 0) : a = 0 := pow_eq_zero_iff (by norm_num) |>.1 h

/-- The affine cone over `Sing(C₁)` is the union of the lines through `(0:1:0)`, `(1:1:0)`,
`(1:-1:0)`. -/
theorem sing_f₁ (p : Fin 3 → ℂ) :
    IsSingCone f₁ p ↔ ∃ c : ℂ, p = c • p₁ ∨ p = c • p₂ ∨ p = c • p₃ := by
  constructor
  · rintro ⟨-, hx, hy, hz⟩
    rw [ev_f₁_0] at hx
    rw [ev_f₁_1] at hy
    rw [ev_f₁_2] at hz
    by_cases hc : p 2 = 0
    · rw [hc] at hz
      have hu : p 0 ^ 3 - p 0 * p 1 ^ 2 = 0 := sq_zero (by linear_combination hz)
      have hu' : p 0 * ((p 0 - p 1) * (p 0 + p 1)) = 0 := by linear_combination hu
      rcases mul_eq_zero.1 hu' with h | h
      · refine ⟨p 1, Or.inl (vext ?_ ?_ ?_)⟩ <;> simp only [p₁] <;> vec_simp
        · rw [h]; ring
        · ring
        · rw [hc]; ring
      · rcases mul_eq_zero.1 h with h | h
        · refine ⟨p 0, Or.inr (Or.inl (vext ?_ ?_ ?_))⟩ <;> simp only [p₂] <;> vec_simp
          · ring
          · linear_combination -h
          · rw [hc]; ring
        · refine ⟨p 0, Or.inr (Or.inr (vext ?_ ?_ ?_))⟩ <;> simp only [p₃] <;> vec_simp
          · ring
          · linear_combination h
          · rw [hc]; ring
    · exfalso
      have hc6 : p 2 ^ 6 ≠ 0 := pow_ne_zero 6 hc
      by_cases hP : 2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3 = 0
      · apply hc6
        linear_combination (-4 / 7) * hz +
          (1 / 7) * (2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3 + 18 * p 2 ^ 3) * hP
      · have hcP : p 2 * (2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3) ≠ 0 := mul_ne_zero hc hP
        have h1 : 3 * p 0 ^ 2 - p 1 ^ 2 = 0 := by
          have : (3 * p 0 ^ 2 - p 1 ^ 2) *
              (p 2 * (2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3)) = 0 := by
            linear_combination hx
          exact (mul_eq_zero.1 this).resolve_right hcP
        have h2 : p 0 * p 1 = 0 := by
          have : (p 0 * p 1) * (p 2 * (2 * (p 0 ^ 3 - p 0 * p 1 ^ 2) + 3 * p 2 ^ 3)) = 0 := by
            linear_combination (-1 / 2) * hy
          exact (mul_eq_zero.1 this).resolve_right hcP
        have ha : p 0 = 0 := by
          rcases mul_eq_zero.1 h2 with h | h
          · exact h
          · exact sq_zero (by linear_combination h1 / 3 + p 1 * h / 3)
        have hb : p 1 = 0 := sq_zero (by linear_combination -h1 + 3 * p 0 * ha)
        apply hc6
        rw [ha, hb] at hz
        linear_combination hz / 14
  · rintro ⟨c, h | h | h⟩ <;> subst h <;> unfold IsSingCone <;>
      rw [ev_f₁, ev_f₁_0, ev_f₁_1, ev_f₁_2] <;> simp only [p₁, p₂, p₃] <;> vec_simp <;>
      exact ⟨by ring, by ring, by ring, by ring⟩

/-- The affine cone over `Sing(C₂)` is the union of the three coordinate axes. -/
theorem sing_f₂ (p : Fin 3 → ℂ) :
    IsSingCone f₂ p ↔ ∃ c : ℂ, p = c • q₁ ∨ p = c • q₂ ∨ p = c • q₃ := by
  constructor
  · rintro ⟨h, hx, hy, hz⟩
    rw [ev_f₂] at h
    rw [ev_f₂_0] at hx
    rw [ev_f₂_1] at hy
    rw [ev_f₂_2] at hz
    by_cases ha : p 0 = 0
    · rw [ha] at hx
      have hbc : p 1 * p 2 ^ 2 = 0 := sq_zero (by linear_combination hx)
      rcases mul_eq_zero.1 hbc with hb | hc
      · refine ⟨p 2, Or.inr (Or.inr (vext ?_ ?_ ?_))⟩ <;> simp only [q₃] <;> vec_simp
        · rw [ha]; ring
        · rw [hb]; ring
        · ring
      · have hc' : p 2 = 0 := sq_zero hc
        refine ⟨p 1, Or.inr (Or.inl (vext ?_ ?_ ?_))⟩ <;> simp only [q₂] <;> vec_simp
        · rw [ha]; ring
        · ring
        · rw [hc']; ring
    · by_cases hb : p 1 = 0
      · rw [hb] at hy
        have h1 : p 0 ^ 2 * p 2 = 0 := sq_zero (by linear_combination hy)
        have hc : p 2 = 0 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 ha)
        refine ⟨p 0, Or.inl (vext ?_ ?_ ?_)⟩ <;> simp only [q₁] <;> vec_simp
        · ring
        · rw [hb]; ring
        · rw [hc]; ring
      · exfalso
        by_cases hc : p 2 = 0
        · rw [hc] at hz
          have h1 : p 0 * p 1 ^ 2 = 0 := sq_zero (by linear_combination hz)
          exact mul_ne_zero ha (pow_ne_zero 2 hb) h1
        · have habc : p 0 * p 1 * p 2 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
          have hQ : p 0 ^ 3 * p 2 + p 1 ^ 3 * p 0 + p 2 ^ 3 * p 1 = 0 :=
            (mul_eq_zero.1 h).resolve_left habc
          have hQx : 3 * p 0 ^ 2 * p 2 + p 1 ^ 3 = 0 := by
            have : p 0 * p 1 * p 2 * (3 * p 0 ^ 2 * p 2 + p 1 ^ 3) = 0 := by
              linear_combination hx - p 1 * p 2 * hQ
            exact (mul_eq_zero.1 this).resolve_left habc
          have hQy : 3 * p 1 ^ 2 * p 0 + p 2 ^ 3 = 0 := by
            have : p 0 * p 1 * p 2 * (3 * p 1 ^ 2 * p 0 + p 2 ^ 3) = 0 := by
              linear_combination hy - p 2 * p 0 * hQ
            exact (mul_eq_zero.1 this).resolve_left habc
          have hQz : 3 * p 2 ^ 2 * p 1 + p 0 ^ 3 = 0 := by
            have : p 0 * p 1 * p 2 * (3 * p 2 ^ 2 * p 1 + p 0 ^ 3) = 0 := by
              linear_combination hz - p 0 * p 1 * hQ
            exact (mul_eq_zero.1 this).resolve_left habc
          apply pow_ne_zero 3 habc
          linear_combination (1 / 28) * (p 2 ^ 3 * p 0 ^ 3 * hQx +
            p 0 ^ 3 * (p 1 ^ 3 - (3 * p 0 ^ 2 * p 2 + p 1 ^ 3)) * hQy +
            (p 1 ^ 3 - (3 * p 0 ^ 2 * p 2 + p 1 ^ 3)) *
              (p 2 ^ 3 - (3 * p 1 ^ 2 * p 0 + p 2 ^ 3)) * hQz)
  · rintro ⟨c, h | h | h⟩ <;> subst h <;> unfold IsSingCone <;>
      rw [ev_f₂, ev_f₂_0, ev_f₂_1, ev_f₂_2] <;> simp only [q₁, q₂, q₃] <;> vec_simp <;>
      exact ⟨by ring, by ring, by ring, by ring⟩

/-! ## Reducedness -/

lemma eval_eq_zero_of_dvd {q P : S} {p : Fin 3 → ℂ} (h : q ∣ P) (hq : eval p q = 0) :
    eval p P = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, hq, zero_mul]

lemma dvd_pderiv_of_sq_dvd {g f : S} (h : g * g ∣ f) (i : Fin 3) : g ∣ pderiv i f := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨2 * pderiv i g * r + g * pderiv i r, by
    simp only [Derivation.leibniz, smul_eq_mul]; ring⟩

/-- If `g² ∣ f`, every irreducible factor `q` of `g` divides `f` and its gradient, so its zero
locus lies in the cone over `Sing(f = 0)`; the Nullstellensatz then bounds `q`. -/
lemma sq_factor_setup {f g : S} (hf : f ≠ 0) (hg : g * g ∣ f) (hu : ¬IsUnit g) :
    ∃ q : S, Irreducible q ∧ Prime q ∧ q ∣ f ∧ (∀ i, q ∣ pderiv i f) ∧
      ∀ p ∈ zeroLocus ℂ (Ideal.span {q}), IsSingCone f p := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf (by simpa using hg)
  obtain ⟨q, hq, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hu hg0
  have hqf : q ∣ f := hqg.trans ((dvd_mul_right g g).trans hg)
  have hqd : ∀ i, q ∣ pderiv i f := fun i => hqg.trans (dvd_pderiv_of_sq_dvd hg i)
  refine ⟨q, hq, UniqueFactorizationMonoid.irreducible_iff_prime.1 hq, hqf, hqd, ?_⟩
  intro p hp
  rw [mem_zeroLocus_iff] at hp
  have hq0 : eval p q = 0 := by simpa using hp q (Ideal.mem_span_singleton_self q)
  exact ⟨eval_eq_zero_of_dvd hqf hq0, eval_eq_zero_of_dvd (hqd 0) hq0,
    eval_eq_zero_of_dvd (hqd 1) hq0, eval_eq_zero_of_dvd (hqd 2) hq0⟩

lemma f₁_ne_zero : f₁ ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0, 1]) h
  rw [ev_f₁] at this
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this

lemma f₂_ne_zero : f₂ ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 1, 1]) h
  rw [ev_f₂] at this
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this

/-- `f₁` is squarefree, i.e. `C₁` is reduced. -/
theorem f₁_squarefree : Squarefree f₁ := by
  intro g hg
  by_contra hu
  obtain ⟨q, hq, hqp, -, hqd, hzero⟩ := sq_factor_setup f₁_ne_zero hg hu
  have hrad : (X 2 : S) ∈ (Ideal.span {q}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro p hp
    obtain ⟨c, h | h | h⟩ := (sing_f₁ p).1 (hzero p hp) <;> subst h <;>
      simp [p₁, p₂, p₃]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hrad
  rw [Ideal.mem_span_singleton] at hn
  have hzq := hq.associated_of_dvd X_prime.irreducible (hqp.dvd_of_dvd_pow hn)
  obtain ⟨r, hr⟩ := hzq.symm.dvd.trans (hqd 2)
  have := congrArg (eval ![1, 0, 0]) hr
  rw [ev_f₁_2] at this
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this

/-- `f₂` is squarefree, i.e. `C₂` is reduced. -/
theorem f₂_squarefree : Squarefree f₂ := by
  intro g hg
  by_contra hu
  obtain ⟨q, hq, hqp, -, hqd, hzero⟩ := sq_factor_setup f₂_ne_zero hg hu
  have hrad : (X 0 * X 1 : S) ∈ (Ideal.span {q}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro p hp
    obtain ⟨c, h | h | h⟩ := (sing_f₂ p).1 (hzero p hp) <;> subst h <;>
      simp [q₁, q₂, q₃]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hrad
  rw [Ideal.mem_span_singleton] at hn
  rcases hqp.dvd_or_dvd (hqp.dvd_of_dvd_pow hn) with h0 | h1
  · obtain ⟨r, hr⟩ :=
      (hq.associated_of_dvd X_prime.irreducible h0).symm.dvd.trans (hqd 0)
    have := congrArg (eval ![0, 1, 1]) hr
    rw [ev_f₂_0] at this
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  · obtain ⟨r, hr⟩ :=
      (hq.associated_of_dvd X_prime.irreducible h1).symm.dvd.trans (hqd 1)
    have := congrArg (eval ![1, 0, 1]) hr
    rw [ev_f₂_1] at this
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this

/-! ## The components are smooth and pairwise distinct -/

lemma not_associated_of_eval {a b : S} (p : Fin 3 → ℂ) (ha : eval p a = 0)
    (hb : eval p b ≠ 0) : ¬Associated a b := by
  rintro ⟨u, rfl⟩
  exact hb (by rw [map_mul, ha, zero_mul])

theorem smooth_X (i : Fin 3) : IsSmoothCurve (X i) := by
  rintro p ⟨-, h0, h1, h2⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [pd_X00, map_one] at h0; exact absurd h0 one_ne_zero
  · rw [pd_X11, map_one] at h1; exact absurd h1 one_ne_zero
  · rw [pd_X22, map_one] at h2; exact absurd h2 one_ne_zero

theorem smooth_K₁ : IsSmoothCurve K₁ := by
  rintro p ⟨-, h0, h1, h2⟩
  simp only [K₁] at h0 h1 h2
  pd_simp at h0 h1 h2
  ev_simp at h0 h1 h2
  have ha : p 0 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
    (by linear_combination (2 * p 0 * h0 - p 1 * h1) / 6)
  have hb : p 1 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
    (by linear_combination (-2 * p 1 * h0 - 3 * p 0 * h1) / 2)
  have hc : p 2 = 0 := sq_zero (by linear_combination h2 / 3)
  exact vext (by simpa using ha) (by simpa using hb) (by simpa using hc)

theorem smooth_K₂ : IsSmoothCurve K₂ := by
  rintro p ⟨-, h0, h1, h2⟩
  simp only [K₂] at h0 h1 h2
  pd_simp at h0 h1 h2
  ev_simp at h0 h1 h2
  have ha : p 0 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
    (by linear_combination (2 * p 0 * h0 - p 1 * h1) / 6)
  have hb : p 1 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
    (by linear_combination (-2 * p 1 * h0 - 3 * p 0 * h1) / 2)
  have hc : p 2 = 0 := sq_zero (by linear_combination h2 / 6)
  exact vext (by simpa using ha) (by simpa using hb) (by simpa using hc)

theorem smooth_Q₄ : IsSmoothCurve Q₄ := by
  rintro p ⟨-, h0, h1, h2⟩
  simp only [Q₄] at h0 h1 h2
  pd_simp at h0 h1 h2
  ev_simp at h0 h1 h2
  have hx : 3 * p 0 ^ 2 * p 2 + p 1 ^ 3 = 0 := by linear_combination h0
  have hy : 3 * p 1 ^ 2 * p 0 + p 2 ^ 3 = 0 := by linear_combination h1
  have hz : 3 * p 2 ^ 2 * p 1 + p 0 ^ 3 = 0 := by linear_combination h2
  have h28 : (p 0 * p 1 * p 2) ^ 3 = 0 := by
    linear_combination (1 / 28) * (p 2 ^ 3 * p 0 ^ 3 * hx +
      p 0 ^ 3 * (p 1 ^ 3 - (3 * p 0 ^ 2 * p 2 + p 1 ^ 3)) * hy +
      (p 1 ^ 3 - (3 * p 0 ^ 2 * p 2 + p 1 ^ 3)) *
        (p 2 ^ 3 - (3 * p 1 ^ 2 * p 0 + p 2 ^ 3)) * hz)
  have cube : ∀ a : ℂ, a ^ 3 = 0 → a = 0 := fun a h => pow_eq_zero_iff (by norm_num) |>.1 h
  have habc := cube _ h28
  rcases mul_eq_zero.1 habc with hab | hc
  · rcases mul_eq_zero.1 hab with ha | hb
    · have hb : p 1 = 0 := cube _ (by rw [ha] at hx; linear_combination hx)
      have hc : p 2 = 0 := cube _ (by rw [hb] at hy; linear_combination hy)
      exact vext (by simpa using ha) (by simpa using hb) (by simpa using hc)
    · have hc : p 2 = 0 := cube _ (by rw [hb] at hy; linear_combination hy)
      have ha : p 0 = 0 := cube _ (by rw [hc] at hz; linear_combination hz)
      exact vext (by simpa using ha) (by simpa using hb) (by simpa using hc)
  · have ha : p 0 = 0 := cube _ (by rw [hc] at hz; linear_combination hz)
    have hb : p 1 = 0 := cube _ (by rw [ha] at hx; linear_combination hx)
    exact vext (by simpa using ha) (by simpa using hb) (by simpa using hc)

/-- `C₁ = L ∪ K₁ ∪ K₂` with smooth, pairwise distinct components. -/
theorem components_f₁ :
    f₁ = X 2 * K₁ * K₂ ∧ IsSmoothCurve (X 2) ∧ IsSmoothCurve K₁ ∧ IsSmoothCurve K₂ ∧
      ¬Associated (X 2) K₁ ∧ ¬Associated (X 2) K₂ ∧ ¬Associated K₁ K₂ := by
  refine ⟨rfl, smooth_X 2, smooth_K₁, smooth_K₂, ?_, ?_, ?_⟩
  · exact not_associated_of_eval ![1, 0, 0] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [K₁, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![1, 0, 0] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [K₂, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![1, 0, -1] (by norm_num [K₁, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [K₂, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])

/-- `C₂ = L_x ∪ L_y ∪ L_z ∪ Q₄` with smooth, pairwise distinct components. -/
theorem components_f₂ :
    f₂ = X 0 * X 1 * X 2 * Q₄ ∧ IsSmoothCurve (X 0) ∧ IsSmoothCurve (X 1) ∧
      IsSmoothCurve (X 2) ∧ IsSmoothCurve Q₄ ∧ ¬Associated (X 0 : S) (X 1) ∧
      ¬Associated (X 0 : S) (X 2) ∧ ¬Associated (X 1 : S) (X 2) ∧ ¬Associated (X 0) Q₄ ∧
      ¬Associated (X 1) Q₄ ∧ ¬Associated (X 2) Q₄ := by
  refine ⟨rfl, smooth_X 0, smooth_X 1, smooth_X 2, smooth_Q₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_associated_of_eval ![0, 1, 0] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![0, 0, 1] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![1, 0, 1] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![0, 1, 1] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [Q₄, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![1, 0, 1] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [Q₄, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
  · exact not_associated_of_eval ![1, 1, 0] (by norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]) (by norm_num [Q₄, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])

/-! ## `D₈` normal forms -/

/-- Jacobian determinant at the origin of the polynomial map `(U, W) : ℂ² → ℂ²`. -/
def jac0 (U W : S2) : ℂ :=
  eval 0 (pderiv 0 U) * eval 0 (pderiv 1 W) - eval 0 (pderiv 1 U) * eval 0 (pderiv 0 W)

/-- The germ of `F = 0` at `0 ∈ ℂ²` is contact equivalent to `D₈ : u (w² - u⁶) = 0`:
`E · F = U (W² - U⁶)` with `(U, W)` a polynomial coordinate change fixing `0` whose Jacobian
determinant at `0` is nonzero, and `E` a polynomial with `E(0) ≠ 0` (a unit of `𝒪_{ℂ²,0}`). -/
def IsD8Germ (F : S2) : Prop :=
  ∃ U W E : S2, eval 0 U = 0 ∧ eval 0 W = 0 ∧ jac0 U W ≠ 0 ∧ eval 0 E ≠ 0 ∧
    E * F = U * (W ^ 2 - U ^ 6)

/-- The affine map `(s, t) ↦ P + s v + t w` from `ℂ²` to `ℂ³`. -/
def affChart (P v w : Fin 3 → ℂ) : Fin 3 → S2 :=
  fun i => C (P i) + C (v i) * X 0 + C (w i) * X 1

/-- `[P] ∈ ℙ²` is a `D₈` point of `f = 0`: for an affine chart `(s, t) ↦ P + s v + t w` with
`det (P, v, w) ≠ 0` (a local chart of `ℙ²` centred at `[P]`), the local equation
`f (P + s v + t w)` defines a `D₈` germ. -/
def HasD8At (f : S) (P : Fin 3 → ℂ) : Prop :=
  ∃ v w : Fin 3 → ℂ, Matrix.det (Matrix.of ![P, v, w]) ≠ 0 ∧
    IsD8Germ (aeval (affChart P v w) f)

lemma d8_C₁ {F W : S2} (hF : 4 * F = X 1 * (W ^ 2 - X 1 ^ 6)) (hW : eval 0 W = 0)
    (hjac : eval 0 (pderiv 0 W) ≠ 0) : IsD8Germ F := by
  refine ⟨X 1, W, 4, by simp, hW, ?_, by rw [map_ofNat]; norm_num, hF⟩
  simpa [jac0, pd2_X01, pd2_X11] using hjac

theorem d8_p₁ : HasD8At f₁ p₁ := by
  refine ⟨![1, 0, 0], ![0, 0, 1], by simp [Matrix.det_fin_three, p₁], ?_⟩
  have hc : affChart p₁ ![1, 0, 0] ![0, 0, 1] = ![X 0, 1, X 1] := by
    funext i; fin_cases i <;> simp [affChart, p₁]
  rw [hc]
  refine d8_C₁ (W := 2 * X 0 ^ 3 - 2 * X 0 + 3 * X 1 ^ 3) ?_ (by ev_simp; norm_num) ?_
  · simp only [f₁, K₁, K₂]; chart_simp; ring
  · rw [show pderiv 0 (2 * X 0 ^ 3 - 2 * X 0 + 3 * X 1 ^ 3 : S2) = 6 * X 0 ^ 2 - 2 by pd_simp; ring]
    ev_simp
    norm_num

theorem d8_p₂ : HasD8At f₁ p₂ := by
  refine ⟨![0, 1, 0], ![0, 0, 1], by simp [Matrix.det_fin_three, p₂], ?_⟩
  have hc : affChart p₂ ![0, 1, 0] ![0, 0, 1] = ![1, 1 + X 0, X 1] := by
    funext i; fin_cases i <;> simp [affChart, p₂]
  rw [hc]
  refine d8_C₁ (W := -4 * X 0 - 2 * X 0 ^ 2 + 3 * X 1 ^ 3) ?_ (by ev_simp; norm_num) ?_
  · simp only [f₁, K₁, K₂]; chart_simp; ring
  · rw [show pderiv 0 (-4 * X 0 - 2 * X 0 ^ 2 + 3 * X 1 ^ 3 : S2) = -4 - 4 * X 0 by pd_simp; ring]
    ev_simp
    norm_num

theorem d8_p₃ : HasD8At f₁ p₃ := by
  refine ⟨![0, 1, 0], ![0, 0, 1], by simp [Matrix.det_fin_three, p₃], ?_⟩
  have hc : affChart p₃ ![0, 1, 0] ![0, 0, 1] = ![1, -1 + X 0, X 1] := by
    funext i; fin_cases i <;> simp [affChart, p₃]
  rw [hc]
  refine d8_C₁ (W := 4 * X 0 - 2 * X 0 ^ 2 + 3 * X 1 ^ 3) ?_ (by ev_simp; norm_num) ?_
  · simp only [f₁, K₁, K₂]; chart_simp; ring
  · rw [show pderiv 0 (4 * X 0 - 2 * X 0 ^ 2 + 3 * X 1 ^ 3 : S2) = 4 - 4 * X 0 by pd_simp; ring]
    ev_simp
    norm_num

/-- The common local equation of `C₂` at its three singular points. -/
lemma d8_C₂ : IsD8Germ (X 0 ^ 4 * X 1 + X 0 ^ 2 * X 1 ^ 4 + X 0 * X 1 ^ 2) := by
  refine ⟨X 0, 2 * (1 + X 0 * X 1 ^ 2) * X 1 + X 0 ^ 3, 4 * (1 + X 0 * X 1 ^ 2),
    by simp, by ev_simp; norm_num, ?_, by ev_simp; norm_num, by ring⟩
  rw [jac0, pd2_X00, pd2_X10, show pderiv 1 (2 * (1 + X 0 * X 1 ^ 2) * X 1 + X 0 ^ 3 : S2) =
    2 + 6 * X 0 * X 1 ^ 2 by pd_simp; ring]
  ev_simp
  norm_num

theorem d8_q₁ : HasD8At f₂ q₁ := by
  refine ⟨![0, 1, 0], ![0, 0, 1], by simp [Matrix.det_fin_three, q₁], ?_⟩
  have hc : affChart q₁ ![0, 1, 0] ![0, 0, 1] = ![1, X 0, X 1] := by
    funext i; fin_cases i <;> simp [affChart, q₁]
  rw [hc]
  convert d8_C₂ using 1
  simp only [f₂, Q₄]; chart_simp; ring

theorem d8_q₂ : HasD8At f₂ q₂ := by
  refine ⟨![0, 0, 1], ![1, 0, 0], by simp [Matrix.det_fin_three, q₂], ?_⟩
  have hc : affChart q₂ ![0, 0, 1] ![1, 0, 0] = ![X 1, 1, X 0] := by
    funext i; fin_cases i <;> simp [affChart, q₂]
  rw [hc]
  convert d8_C₂ using 1
  simp only [f₂, Q₄]; chart_simp; ring

theorem d8_q₃ : HasD8At f₂ q₃ := by
  refine ⟨![1, 0, 0], ![0, 1, 0], by simp [Matrix.det_fin_three, q₃], ?_⟩
  have hc : affChart q₃ ![1, 0, 0] ![0, 1, 0] = ![X 0, X 1, 1] := by
    funext i; fin_cases i <;> simp [affChart, q₃]
  rw [hc]
  convert d8_C₂ using 1
  simp only [f₂, Q₄]; chart_simp; ring

/-! ## Freeness defect (Section 2 of the paper) -/

/-- The irrelevant ideal `𝔪 = (x, y, z)`. -/
def irrelevantIdeal : Ideal S := Ideal.span (Set.range X)

/-- The Jacobian ideal `J_f = (f_x, f_y, f_z)`. -/
def jacobianIdeal (f : S) : Ideal S := Ideal.span {pderiv 0 f, pderiv 1 f, pderiv 2 f}

/-- The saturation `I : 𝔪^∞ = ⋃ₙ (I : 𝔪ⁿ)`. -/
def saturation (I : Ideal S) : Ideal S :=
  ⨆ n : ℕ, I.colon ((irrelevantIdeal ^ n : Ideal S) : Set S)

/-- The degree-`k` part `I ∩ S_k` of an ideal, as a `ℂ`-subspace. -/
def degPart (I : Ideal S) (k : ℕ) : Submodule ℂ S :=
  I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 3) ℂ k

/-- `n(f)_k = dim_ℂ N(f)_k`, where `N(f) = I_f / J_f` and `I_f` is the saturation of `J_f`. -/
def jacobianModuleDim (f : S) (k : ℕ) : ℕ :=
  Module.finrank ℂ (degPart (saturation (jacobianIdeal f)) k ⧸
    (degPart (jacobianIdeal f) k).comap (degPart (saturation (jacobianIdeal f)) k).subtype)

/-- The freeness defect `ν(C) = max_k n(f)_k`. -/
def nu (f : S) : ℕ := ⨆ k : ℕ, jacobianModuleDim f k

/-- Dimca's Theorem 2.3 (`thmN`) for a reduced curve `f = 0` of degree `d` whose total Tjurina
number is `τ`, with `r = mdr f`:
`r < d/2 → ν = (d-1)² - r (d-1-r) - τ` and `r ≥ (d-2)/2 → ν = ⌈3 (d-1)² / 4⌉ - τ`.
It is cited from the paper and used here only as a hypothesis. -/
def DimcaThm23 (f : S) (d τ : ℕ) : Prop :=
  (2 * mdr f < d →
    (nu f : ℤ) = ((d : ℤ) - 1) ^ 2 - (mdr f : ℤ) * ((d : ℤ) - 1 - (mdr f : ℤ)) - τ) ∧
  (d ≤ 2 * mdr f + 2 → (nu f : ℤ) = ⌈(3 / 4 : ℚ) * ((d : ℚ) - 1) ^ 2⌉ - τ)

theorem nu_f₁ {τ : ℕ} (h : DimcaThm23 f₁ 7 τ) : (nu f₁ : ℤ) = 28 - τ := by
  rw [h.1 (by norm_num [mdr_f₁]), mdr_f₁]
  norm_num

theorem nu_f₂ {τ : ℕ} (h : DimcaThm23 f₂ 7 τ) : (nu f₂ : ℤ) = 27 - τ := by
  rw [h.2 (by norm_num [mdr_f₂])]
  congr 1
  rw [Int.ceil_eq_iff]
  norm_num

/-- With equal total Tjurina numbers (forced by equal lists of analytic types), Theorem 2.3
separates the freeness defects of `C₁` and `C₂`. -/
theorem nu_ne {τ : ℕ} (h₁ : DimcaThm23 f₁ 7 τ) (h₂ : DimcaThm23 f₂ 7 τ) : nu f₁ ≠ nu f₂ := by
  intro h
  have e₁ := nu_f₁ h₁
  have e₂ := nu_f₂ h₂
  rw [h] at e₁
  omega

/-! ## The counterexample -/

/-- A reduced plane curve of degree 7 whose singular locus consists of exactly three points,
each of type `D₈`. -/
def IsDegSevenThreeD8 (f : S) : Prop :=
  f.IsHomogeneous 7 ∧ Squarefree f ∧
    ∃ P₁ P₂ P₃ : Fin 3 → ℂ,
      crossProduct P₁ P₂ ≠ 0 ∧ crossProduct P₁ P₃ ≠ 0 ∧ crossProduct P₂ P₃ ≠ 0 ∧
      (∀ p, IsSingCone f p ↔ ∃ c : ℂ, p = c • P₁ ∨ p = c • P₂ ∨ p = c • P₃) ∧
      HasD8At f P₁ ∧ HasD8At f P₂ ∧ HasD8At f P₃

lemma cross_ne {P Q : Fin 3 → ℂ} (i : Fin 3) (h : crossProduct P Q i ≠ 0) :
    crossProduct P Q ≠ 0 := fun h' => h (by simp [h'])

theorem f₁_threeD8 : IsDegSevenThreeD8 f₁ := by
  refine ⟨f₁_isHomogeneous, f₁_squarefree, p₁, p₂, p₃, cross_ne 2 ?_, cross_ne 2 ?_,
    cross_ne 2 ?_, sing_f₁, d8_p₁, d8_p₂, d8_p₃⟩ <;>
    norm_num [cross_apply, p₁, p₂, p₃, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem f₂_threeD8 : IsDegSevenThreeD8 f₂ := by
  refine ⟨f₂_isHomogeneous, f₂_squarefree, q₁, q₂, q₃, cross_ne 2 ?_, cross_ne 1 ?_,
    cross_ne 0 ?_, sing_f₂, d8_q₁, d8_q₂, d8_q₃⟩ <;>
    norm_num [cross_apply, q₁, q₂, q₃, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- Conjecture 3.8 of arXiv:2312.07591v2, restricted to reduced degree-7 curves with exactly
three `D₈` points (all such curves have the same degree and the same list of analytic types). -/
def Conj38ThreeD8 : Prop :=
  ∀ f g : S, IsDegSevenThreeD8 f → IsDegSevenThreeD8 g → nu f = nu g

/-- Main theorem. `C₁ : f₁ = 0` and `C₂ : f₂ = 0` are reduced of degree 7, each with exactly three
singular points, all of type `D₈`; `mdr f₁ = 2` and `mdr f₂ = 4`. Given Dimca's Theorem 2.3
for both curves with a common total Tjurina number, `ν(C₁) ≠ ν(C₂)`; with `τ = 24`
(three `D₈` points) `ν(C₁) = 4` and `ν(C₂) = 3`. -/
theorem dimca_conj38_counterexample :
    IsDegSevenThreeD8 f₁ ∧ IsDegSevenThreeD8 f₂ ∧ mdr f₁ = 2 ∧ mdr f₂ = 4 ∧
      (∀ τ : ℕ, DimcaThm23 f₁ 7 τ → DimcaThm23 f₂ 7 τ → nu f₁ ≠ nu f₂) ∧
      (DimcaThm23 f₁ 7 24 → DimcaThm23 f₂ 7 24 → nu f₁ = 4 ∧ nu f₂ = 3) := by
  refine ⟨f₁_threeD8, f₂_threeD8, mdr_f₁, mdr_f₂, fun τ h₁ h₂ => nu_ne h₁ h₂, fun h₁ h₂ => ?_⟩
  have e₁ := nu_f₁ h₁
  have e₂ := nu_f₂ h₂
  constructor <;> omega

/-- Conjecture 3.8 fails, given Dimca's Theorem 2.3 for `C₁` and `C₂`. -/
theorem not_conj38 {τ : ℕ} (h₁ : DimcaThm23 f₁ 7 τ) (h₂ : DimcaThm23 f₂ 7 τ) :
    ¬Conj38ThreeD8 :=
  fun h => nu_ne h₁ h₂ (h f₁ f₂ f₁_threeD8 f₂_threeD8)

end

end DimcaFreenessDefect
