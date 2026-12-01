import Mathlib

/-!
# Disproof of Gasull (2020) Problem 20 / LaSalle's 1976 Planar Condition C₂ (`ARXM-30086`)

This file formalizes the complete unconditional disproof of Problem 20 of
A. Gasull, *Some open problems in low dimensional dynamical systems* (arXiv:2012.02524v1;
SeMA J. 78, 2021, 233–269), originally posed by J. P. LaSalle (1976) as Condition `C₂`:

> Does every smooth map `F : ℝ² → ℝ²` with a fixed point and `ρ(|DF(x)|) < 1` for all `x ∈ ℝ²`
> have its fixed point globally asymptotically stable?

We prove:
1. **Lemma 1 (Spectral radius of nonnegative `2 × 2` matrices, eigenvalue domination, and Jury
   trace-determinant criterion):** Exact formula for `ρ(M)` when `M ≥ 0`, exact characterization
   `ρ(M) < θ ↔ a < θ ∧ d < θ ∧ b * c < (θ - a) * (θ - d)`, Gantmacher domination
   `ρ(A) ≤ ρ(|A|)` for all real `2 × 2` matrices `A`, and Jury inequalities
   `|tr(A)| < 1 + det(A)` and `det(A) < 1`.
2. **Lemma 2 (Explicit `C^∞` symmetric ramp):** Construction of `η, ψ ∈ C^∞(ℝ)` via
   `expNegInvGlue` satisfying `ψ' = η ∈ [0, 1]`, `ψ(s) = 0` for `s ≤ 0`, and
   `ψ(s) = s - 1/2` for `s ≥ 1`.
3. **Theorem 1 (`C^∞` counterexample):** Explicit `F_smooth ∈ C^∞(ℝ², ℝ²)` with `F_smooth(0, 0) = (0, 0)`,
   global uniform bound `ρ(|DF_smooth(p)|) ≤ 2/3 < 1` (attained at `(0, 9)`), explicit integer
   `3`-periodic orbit `(0, 27) ↦ (-9, 9) ↦ (15, 3) ↦ (0, 27)` refuting global asymptotic stability,
   and local hyperbolic attractivity `ρ(D(F_smooth³)(0, 27)) = 1/27 < 1`.
4. **Theorem 2 (Globally real-analytic `C^ω` counterexample):** Single-formula globally real-analytic
   map `F_analytic` (`κ = 100`) with `F_analytic(0, 0) = (0, 0)`, global uniform bound
   `ρ(|DF_analytic(p)|) < 3/4 < 1`, and a locally attracting `3`-periodic orbit in `B₁, B₂, B₃`
   proved via a weighted `ℓ_∞` contraction bound (`< 1/4`) on `B₁`.
5. **Theorem 3 (Minimal-period sharpness):** Every differentiable map `F : ℝ² → ℝ²` satisfying
   `ρ(|DF(p)|) < 1` everywhere satisfies the coordinatewise contraction property
   `∀ p ≠ q, ∃ i, |F_i(p) - F_i(q)| < |p_i - q_i|`, hence has at most one fixed point, no
   `2`-periodic orbit, and no `90°`-symmetric `4`-periodic orbit. Thus period `3` is exact minimal.
-/

open scoped Topology
open Filter Set Matrix

namespace GasullLaSallePlanarGAS

/-! ## Section 1: Core Definitions, Spectral Radius, Eigenvalues, and Jury Criterion -/

/-- Entrywise absolute value of a `2 × 2` real matrix. -/
def absMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => |M i j|

@[simp] lemma absMat_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    absMat M i j = |M i j| := rfl

lemma absMat_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    0 ≤ absMat M i j := abs_nonneg _

/-- Exact spectral radius formula for a nonnegative `2 × 2` real matrix. -/
noncomputable def specRadNonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2

/-- A complex number `z` is an eigenvalue of a real `2 × 2` matrix `M` when it is a root of the
characteristic polynomial of `M` over `ℂ`. -/
def IsComplexEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : Prop :=
  (M.map Complex.ofReal).charpoly.IsRoot z

/-- Continuous linear map `ℝ × ℝ →L[ℝ] ℝ × ℝ` induced by a `2 × 2` real matrix. -/
noncomputable def matCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma matCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matCLM M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  simp [matCLM]

lemma matCLM_comp (M₂ M₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    (matCLM M₂).comp (matCLM M₁) = matCLM (M₂ * M₁) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Jacobian matrix of `F : ℝ × ℝ → ℝ × ℝ` at `p`, extracted from its Fréchet derivative. -/
noncomputable def jacobianMatrix (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ F p (1, 0)).1, (fderiv ℝ F p (0, 1)).1;
     (fderiv ℝ F p (1, 0)).2, (fderiv ℝ F p (0, 1)).2]

lemma jacobianMatrix_eq_of_hasFDerivAt {F : ℝ × ℝ → ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {p : ℝ × ℝ} (hF : HasFDerivAt F (matCLM M) p) :
    jacobianMatrix F p = M := by
  have hf : fderiv ℝ F p = matCLM M := hF.fderiv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobianMatrix, hf]

lemma hasFDerivAt_jacobianMatrix {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    HasFDerivAt F (matCLM (jacobianMatrix F p)) p := by
  have h := hF.hasFDerivAt
  convert h using 1
  ext <;> simp [jacobianMatrix]

/-- Global asymptotic stability (fixed point, Lyapunov stability, and global attractivity) of `p₀`
under `F : ℝ × ℝ → ℝ × ℝ`. -/
def IsGAS (F : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) : Prop :=
  F p₀ = p₀ ∧
    (∀ ε > 0, ∃ δ > 0, ∀ p : ℝ × ℝ, dist p p₀ < δ → ∀ n : ℕ, dist (F^[n] p) p₀ < ε) ∧
    ∀ p : ℝ × ℝ, Tendsto (fun n : ℕ => F^[n] p) atTop (nhds p₀)

lemma isComplexEigenvalue_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    IsComplexEigenvalue M z ↔
      z ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * z + ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) = 0 := by
  unfold IsComplexEigenvalue
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.map_apply]
  push_cast
  rfl

lemma specRadNonneg_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ specRadNonneg M := by
  unfold specRadNonneg
  have h00 := hM 0 0
  have h11 := hM 1 1
  have hsq : 0 ≤ Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) := Real.sqrt_nonneg _
  linarith

lemma max_diag_le_specRadNonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    max (M 0 0) (M 1 1) ≤ specRadNonneg M := by
  unfold specRadNonneg
  have hbc : 0 ≤ 4 * M 0 1 * M 1 0 := by nlinarith [hM 0 1, hM 1 0]
  have habs : |M 0 0 - M 1 1| ≤ Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [max_le_iff]
  constructor
  · linarith [le_abs_self (M 0 0 - M 1 1)]
  · linarith [neg_le_abs (M 0 0 - M 1 1)]

/-- Lemma 1(1a): Every complex eigenvalue of a nonnegative `2 × 2` matrix has modulus at most
`specRadNonneg M`. -/
lemma isComplexEigenvalue_norm_le_specRadNonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {z : ℂ} (hz : IsComplexEigenvalue M z) :
    ‖z‖ ≤ specRadNonneg M := by
  rw [isComplexEigenvalue_iff] at hz
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have ha : 0 ≤ a := hM 0 0
  have hb : 0 ≤ b := hM 0 1
  have hc : 0 ≤ c := hM 1 0
  have hd : 0 ≤ d := hM 1 1
  have hΔ : 0 ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith
  set s := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt hΔ
  set lp : ℝ := (a + d + s) / 2 with hlp
  set lm : ℝ := (a + d - s) / 2 with hlm
  have hfac : (z - (lp : ℂ)) * (z - (lm : ℂ)) = 0 := by
    have hpoly : (z - (lp : ℂ)) * (z - (lm : ℂ)) =
        z ^ 2 - ((a + d : ℝ) : ℂ) * z + ((a * d - b * c : ℝ) : ℂ) := by
      have hreal : lp + lm = a + d := by ring
      have hprod : lp * lm = a * d - b * c := by
        have : lp * lm = ((a + d) ^ 2 - s ^ 2) / 4 := by ring
        rw [this, hs2]
        ring
      push_cast [← hreal, ← hprod]
      ring
    rw [hpoly]
    exact hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hz' : z = (lp : ℂ) := sub_eq_zero.mp h1
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rfl
  · have hz' : z = (lm : ℂ) := sub_eq_zero.mp h2
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_le]
    change -lp ≤ lm ∧ lm ≤ lp
    constructor <;> linarith

/-- Lemma 1(1b): `specRadNonneg M` is attained as the modulus of a real eigenvalue of `M`. -/
lemma exists_complexEigenvalue_norm_eq_specRadNonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    ∃ z : ℂ, IsComplexEigenvalue M z ∧ ‖z‖ = specRadNonneg M := by
  refine ⟨(specRadNonneg M : ℂ), ?_, ?_⟩
  · rw [isComplexEigenvalue_iff]
    set a := M 0 0
    set b := M 0 1
    set c := M 1 0
    set d := M 1 1
    have hΔ : 0 ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [hM 0 1, hM 1 0]
    have hs2 : Real.sqrt ((a - d) ^ 2 + 4 * b * c) ^ 2 = (a - d) ^ 2 + 4 * b * c :=
      Real.sq_sqrt hΔ
    have hreal : specRadNonneg M ^ 2 - (a + d) * specRadNonneg M + (a * d - b * c) = 0 := by
      unfold specRadNonneg
      have h1 : ((a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2) ^ 2 -
          (a + d) * ((a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2) + (a * d - b * c) =
          (Real.sqrt ((a - d) ^ 2 + 4 * b * c) ^ 2 - ((a - d) ^ 2 + 4 * b * c)) / 4 := by ring
      rw [h1, hs2]
      ring
    exact_mod_cast hreal
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (specRadNonneg_nonneg hM)]

/-- Lemma 1(2): For a triangular nonnegative `2 × 2` matrix, `ρ(M) = max(M 0 0, M 1 1)`. -/
lemma specRadNonneg_triangular {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htri : M 0 1 = 0 ∨ M 1 0 = 0) :
    specRadNonneg M = max (M 0 0) (M 1 1) := by
  unfold specRadNonneg
  have hzero : 4 * M 0 1 * M 1 0 = 0 := by
    rcases htri with h | h <;> simp [h]
  rw [hzero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total (M 0 0) (M 1 1) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]
    ring

/-- Lemma 1(3): Exact algebraic characterization of `ρ(M) < θ` for a nonnegative `2 × 2` matrix. -/
lemma specRadNonneg_lt_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {θ : ℝ} (_hθ : 0 < θ) :
    specRadNonneg M < θ ↔
      M 0 0 < θ ∧ M 1 1 < θ ∧ M 0 1 * M 1 0 < (θ - M 0 0) * (θ - M 1 1) := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hΔ : 0 ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [hM 0 1, hM 1 0]
  constructor
  · intro hlt
    have hmax : max a d < θ := lt_of_le_of_lt (max_diag_le_specRadNonneg hM) hlt
    have ha : a < θ := lt_of_le_of_lt (le_max_left a d) hmax
    have hd : d < θ := lt_of_le_of_lt (le_max_right a d) hmax
    have hsq : Real.sqrt ((a - d) ^ 2 + 4 * b * c) < 2 * θ - a - d := by
      unfold specRadNonneg at hlt
      linarith
    have hsq2 : (a - d) ^ 2 + 4 * b * c < (2 * θ - a - d) ^ 2 := by
      have hpos : 0 ≤ Real.sqrt ((a - d) ^ 2 + 4 * b * c) := Real.sqrt_nonneg _
      have := mul_self_lt_mul_self hpos hsq
      rw [← sq, Real.sq_sqrt hΔ, ← sq] at this
      exact this
    exact ⟨ha, hd, by nlinarith⟩
  · rintro ⟨ha, hd, hbc⟩
    unfold specRadNonneg
    have hpos : 0 < 2 * θ - a - d := by linarith
    have hsq2 : (a - d) ^ 2 + 4 * b * c < (2 * θ - a - d) ^ 2 := by nlinarith
    have hsq : Real.sqrt ((a - d) ^ 2 + 4 * b * c) < 2 * θ - a - d := by
      rw [Real.sqrt_lt' hpos]
      exact hsq2
    linarith

/-- Gantmacher spectral-radius domination `ρ(A) ≤ ρ(|A|)` for any real `2 × 2` matrix `A`. -/
lemma isComplexEigenvalue_norm_le_specRadNonneg_absMat (A : Matrix (Fin 2) (Fin 2) ℝ)
    {z : ℂ} (hz : IsComplexEigenvalue A z) :
    ‖z‖ ≤ specRadNonneg (absMat A) := by
  by_contra hgt
  push Not at hgt
  set r := ‖z‖
  have hr_pos : 0 < r := lt_of_le_of_lt (specRadNonneg_nonneg (absMat_nonneg A)) hgt
  have hmax : max |A 0 0| |A 1 1| < r :=
    lt_of_le_of_lt (max_diag_le_specRadNonneg (absMat_nonneg A)) hgt
  have ha : |A 0 0| < r := lt_of_le_of_lt (le_max_left _ _) hmax
  have hd : |A 1 1| < r := lt_of_le_of_lt (le_max_right _ _) hmax
  have hquad : (z - (A 0 0 : ℂ)) * (z - (A 1 1 : ℂ)) = ((A 0 1 * A 1 0 : ℝ) : ℂ) := by
    rw [isComplexEigenvalue_iff] at hz
    push_cast at hz ⊢
    linear_combination hz
  have hnorm_eq : ‖z - (A 0 0 : ℂ)‖ * ‖z - (A 1 1 : ℂ)‖ = |A 0 1| * |A 1 0| := by
    have h1 := congr_arg (fun w : ℂ => ‖w‖) hquad
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hsub1 : r - |A 0 0| ≤ ‖z - (A 0 0 : ℂ)‖ := by
    have h := norm_sub_norm_le z (A 0 0 : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hsub2 : r - |A 1 1| ≤ ‖z - (A 1 1 : ℂ)‖ := by
    have h := norm_sub_norm_le z (A 1 1 : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hmul : (r - |A 0 0|) * (r - |A 1 1|) ≤ |A 0 1| * |A 1 0| := by
    rw [← hnorm_eq]
    exact mul_le_mul hsub1 hsub2 (by linarith) (norm_nonneg _)
  have hlt := (specRadNonneg_lt_iff (absMat_nonneg A) hr_pos).mp hgt
  simp only [absMat_apply] at hlt
  linarith [hlt.2.2]

/-- LaSalle's Condition `C₂` (`ρ(|A|) < 1`) implies the exact Jury trace-determinant inequalities
`|tr(A)| < 1 + det(A)` and `det(A) < 1`. -/
lemma jury_of_specRadNonneg_absMat_lt_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : specRadNonneg (absMat A) < 1) :
    |A.trace| < 1 + A.det ∧ A.det < 1 := by
  have hlt := (specRadNonneg_lt_iff (absMat_nonneg A) one_pos).mp h
  simp only [absMat_apply] at hlt
  rcases hlt with ⟨ha, hd, hbc⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have habs_a : -|A 0 0| ≤ A 0 0 ∧ A 0 0 ≤ |A 0 0| := ⟨neg_abs_le _, le_abs_self _⟩
  have habs_d : -|A 1 1| ≤ A 1 1 ∧ A 1 1 ≤ |A 1 1| := ⟨neg_abs_le _, le_abs_self _⟩
  have hbc_abs : -(|A 0 1| * |A 1 0|) ≤ A 0 1 * A 1 0 ∧ A 0 1 * A 1 0 ≤ |A 0 1| * |A 1 0| := by
    rw [← abs_mul]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  have h1a : 1 - |A 0 0| ≤ 1 - A 0 0 := by linarith [habs_a.2]
  have h1d : 1 - |A 1 1| ≤ 1 - A 1 1 := by linarith [habs_d.2]
  have h2a : 1 - |A 0 0| ≤ 1 + A 0 0 := by linarith [habs_a.1]
  have h2d : 1 - |A 1 1| ≤ 1 + A 1 1 := by linarith [habs_d.1]
  constructor
  · rw [abs_lt]
    constructor
    · have hprod : (1 - |A 0 0|) * (1 - |A 1 1|) ≤ (1 + A 0 0) * (1 + A 1 1) :=
        mul_le_mul h2a h2d (by linarith) (by linarith)
      nlinarith
    · have hprod : (1 - |A 0 0|) * (1 - |A 1 1|) ≤ (1 - A 0 0) * (1 - A 1 1) :=
        mul_le_mul h1a h1d (by linarith) (by linarith)
      nlinarith
  · have had : A 0 0 * A 1 1 ≤ |A 0 0| * |A 1 1| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hnonneg : 0 ≤ |A 0 0| * (1 - |A 1 1|) + |A 1 1| * (1 - |A 0 0|) := by
      nlinarith [abs_nonneg (A 0 0), abs_nonneg (A 1 1)]
    nlinarith

/-! ## Section 2: Lemma 2 — Explicit `C^∞` Symmetric Ramp -/

/-- Smooth symmetric transition function `η : ℝ → ℝ` built from `expNegInvGlue`. -/
noncomputable def eta (t : ℝ) : ℝ :=
  expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))

/-- Smooth ramp `ψ(s) = ∫_0^s η(t) dt`. -/
noncomputable def psi (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, eta t

lemma eta_denom_pos (t : ℝ) :
    0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  rcases lt_or_ge 0 t with ht | ht
  · linarith [expNegInvGlue.pos_of_pos ht, expNegInvGlue.nonneg (1 - t)]
  · have h1 : 0 < 1 - t := by linarith
    linarith [expNegInvGlue.nonneg t, expNegInvGlue.pos_of_pos h1]

lemma contDiff_eta : ContDiff ℝ (⊤ : ℕ∞) eta := by
  unfold eta
  refine ContDiff.div expNegInvGlue.contDiff ?_ (fun t => ne_of_gt (eta_denom_pos t))
  exact expNegInvGlue.contDiff.add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma continuous_eta : Continuous eta := contDiff_eta.continuous

lemma eta_nonneg (t : ℝ) : 0 ≤ eta t :=
  div_nonneg (expNegInvGlue.nonneg t) (le_of_lt (eta_denom_pos t))

lemma eta_le_one (t : ℝ) : eta t ≤ 1 := by
  unfold eta
  rw [div_le_one (eta_denom_pos t)]
  linarith [expNegInvGlue.nonneg (1 - t)]

lemma eta_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : eta t = 0 := by
  unfold eta
  rw [expNegInvGlue.zero_of_nonpos ht, zero_div]

lemma eta_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : eta t = 1 := by
  unfold eta
  have h1 : 1 - t ≤ 0 := by linarith
  rw [expNegInvGlue.zero_of_nonpos h1, add_zero]
  exact div_self (ne_of_gt (expNegInvGlue.pos_of_pos (by linarith)))

lemma eta_one_sub (t : ℝ) : eta (1 - t) = 1 - eta t := by
  unfold eta
  have h1 : 1 - (1 - t) = t := by ring
  rw [h1]
  have hd : expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0 :=
    ne_of_gt (eta_denom_pos t)
  have hd' : expNegInvGlue (1 - t) + expNegInvGlue t ≠ 0 := by
    rw [add_comm]; exact hd
  field_simp [hd, hd']
  ring

lemma hasDerivAt_psi (s : ℝ) : HasDerivAt psi (eta s) s := by
  unfold psi
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_eta.intervalIntegrable 0 s)
    (continuous_eta.stronglyMeasurableAtFilter _ _)
    continuous_eta.continuousAt

lemma contDiff_psi : ContDiff ℝ (⊤ : ℕ∞) psi := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_psi s).differentiableAt, ?_⟩
  have hderiv : deriv psi = eta := funext fun s => (hasDerivAt_psi s).deriv
  rw [hderiv]
  exact contDiff_eta

lemma psi_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : psi s = 0 := by
  unfold psi
  have hcongr : ∫ t in (0 : ℝ)..s, eta t = ∫ _t in (0 : ℝ)..s, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_ge hs] at ht
    exact eta_eq_zero_of_nonpos ht.2
  rw [hcongr, intervalIntegral.integral_zero]

lemma integral_eta_zero_one : ∫ t in (0 : ℝ)..1, eta t = 1 / 2 := by
  have hsub : ∫ t in (0 : ℝ)..1, eta (1 - t) = ∫ t in (0 : ℝ)..1, eta t := by
    rw [intervalIntegral.integral_comp_sub_left eta (1 : ℝ)]
    norm_num
  have hsym : ∫ t in (0 : ℝ)..1, eta (1 - t) = ∫ t in (0 : ℝ)..1, (1 - eta t) :=
    intervalIntegral.integral_congr fun t _ => eta_one_sub t
  have hsplit : ∫ t in (0 : ℝ)..1, (1 - eta t) =
      (∫ _t in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, eta t :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_eta.intervalIntegrable 0 1)
  have hone : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  linarith

lemma psi_eq_sub_half_of_one_le {s : ℝ} (hs : 1 ≤ s) : psi s = s - 1 / 2 := by
  unfold psi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_eta.intervalIntegrable 0 1)
    (continuous_eta.intervalIntegrable 1 s)]
  rw [integral_eta_zero_one]
  have hcongr : ∫ t in (1 : ℝ)..s, eta t = ∫ _t in (1 : ℝ)..s, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    exact eta_eq_one_of_one_le ht.1
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [psi_eq_zero_of_nonpos hs]
  · unfold psi
    exact intervalIntegral.integral_nonneg (le_of_lt hs) fun t _ => eta_nonneg t

/-! ## Section 3: Theorem 1 — Explicit `C^∞` Counterexample to Gasull Problem 20 / LaSalle `C₂` -/

/-- Explicit `C^∞` counterexample `F_smooth : ℝ² → ℝ²` to Gasull Problem 20 / LaSalle `C₂`. -/
noncomputable def F_smooth (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 / 3 : ℝ) * psi (14 - p.1) * Real.sin (Real.pi * p.2 / 18),
   (1 / 3 : ℝ) * p.2 + 52 * psi (p.1 - 14))

/-- Explicit Jacobian matrix of `F_smooth` at `p`. -/
noncomputable def DF_smooth_mat (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(2 / 3 : ℝ) * eta (14 - p.1) * Real.sin (Real.pi * p.2 / 18),
     (Real.pi / 27 : ℝ) * psi (14 - p.1) * Real.cos (Real.pi * p.2 / 18);
     52 * eta (p.1 - 14),
     (1 / 3 : ℝ)]

/-- Theorem 1(1): `F_smooth` is infinitely differentiable on `ℝ²`. -/
theorem contDiff_F_smooth : ContDiff ℝ (⊤ : ℕ∞) F_smooth := by
  unfold F_smooth
  refine ContDiff.prodMk ?_ ?_
  · refine ((contDiff_const.mul (contDiff_psi.comp (contDiff_const.sub contDiff_fst))).mul ?_)
    exact Real.contDiff_sin.comp ((contDiff_const.mul contDiff_snd).div_const 18)
  · exact (contDiff_const.mul contDiff_snd).add
      (contDiff_const.mul (contDiff_psi.comp (contDiff_fst.sub contDiff_const)))

/-- Theorem 1(2): The origin `(0, 0)` is a fixed point of `F_smooth`. -/
theorem F_smooth_zero : F_smooth (0, 0) = (0, 0) := by
  unfold F_smooth
  have h1 : psi (-14) = 0 := psi_eq_zero_of_nonpos (by norm_num)
  ext <;> simp [h1]

lemma hasDerivAt_sin_pi_div (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / 18))
      (Real.cos (Real.pi * t / 18) * (Real.pi / 18)) t := by
  have h := ((hasDerivAt_id' t).const_mul Real.pi).div_const 18
  exact ((Real.hasDerivAt_sin _).comp t h).congr_deriv (by ring)

lemma hasFDerivAt_sin_snd (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Real.sin (Real.pi * q.2 / 18))
      ((Real.cos (Real.pi * p.2 / 18) * (Real.pi / 18)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasDerivAt_sin_pi_div p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  exact h

/-- Exact Fréchet derivative of `F_smooth` at every `p ∈ ℝ²`. -/
theorem hasFDerivAt_F_smooth (p : ℝ × ℝ) :
    HasFDerivAt F_smooth (matCLM (DF_smooth_mat p)) p := by
  have ha : HasFDerivAt (fun q : ℝ × ℝ => psi (14 - q.1))
      (eta (14 - p.1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h := (hasDerivAt_psi (14 - p.1)).comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub (14 : ℝ))
    exact h
  have hb : HasFDerivAt (fun q : ℝ × ℝ => psi (q.1 - 14))
      (eta (p.1 - 14) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := (hasDerivAt_psi (p.1 - 14)).comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (14 : ℝ))
    exact h
  have h1 : HasFDerivAt (fun q : ℝ × ℝ =>
      (2 / 3 : ℝ) * psi (14 - q.1) * Real.sin (Real.pi * q.2 / 18))
      ((-(2 / 3 : ℝ) * eta (14 - p.1) * Real.sin (Real.pi * p.2 / 18)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((Real.pi / 27 : ℝ) * psi (14 - p.1) * Real.cos (Real.pi * p.2 / 18)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((ha.const_mul (2 / 3 : ℝ)).fun_mul (hasFDerivAt_sin_snd p)).congr_fderiv ?_
    module
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 / 3 : ℝ) * q.2 + 52 * psi (q.1 - 14))
      ((52 * eta (p.1 - 14)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (1 / 3 : ℝ)).fun_add
      (hb.const_mul (52 : ℝ))).congr_fderiv ?_
    module
  exact h1.prodMk h2

lemma jacobianMatrix_F_smooth (p : ℝ × ℝ) :
    jacobianMatrix F_smooth p = DF_smooth_mat p :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_F_smooth p)

/-- Theorem 1(3a): Global uniform bound `ρ(|DF_smooth(p)|) ≤ 2/3` for every `p ∈ ℝ²`. -/
theorem F_smooth_specRad_abs_le (p : ℝ × ℝ) :
    specRadNonneg (absMat (jacobianMatrix F_smooth p)) ≤ 2 / 3 := by
  rw [jacobianMatrix_F_smooth]
  rcases le_or_gt 14 p.1 with hx | hx
  · have h14 : 14 - p.1 ≤ 0 := by linarith
    have htri : absMat (DF_smooth_mat p) 0 1 = 0 ∨ absMat (DF_smooth_mat p) 1 0 = 0 := by
      left
      simp [absMat, DF_smooth_mat, psi_eq_zero_of_nonpos h14]
    rw [specRadNonneg_triangular htri]
    simp only [absMat_apply, DF_smooth_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, eta_eq_zero_of_nonpos h14, mul_zero, zero_mul, abs_zero]
    norm_num
  · have h14 : p.1 - 14 ≤ 0 := by linarith
    have htri : absMat (DF_smooth_mat p) 0 1 = 0 ∨ absMat (DF_smooth_mat p) 1 0 = 0 := by
      right
      simp [absMat, DF_smooth_mat, eta_eq_zero_of_nonpos h14]
    rw [specRadNonneg_triangular htri]
    simp only [absMat_apply, DF_smooth_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [max_le_iff]
    refine ⟨?_, by norm_num⟩
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_nonneg (eta_nonneg (14 - p.1))]
    have hη : eta (14 - p.1) ≤ 1 := eta_le_one _
    have hsin : |Real.sin (Real.pi * p.2 / 18)| ≤ 1 := Real.abs_sin_le_one _
    have hprod : eta (14 - p.1) * |Real.sin (Real.pi * p.2 / 18)| ≤ 1 := by
      nlinarith [eta_nonneg (14 - p.1), abs_nonneg (Real.sin (Real.pi * p.2 / 18))]
    nlinarith

/-- Theorem 1(3b): Exact supremum attainment `ρ(|DF_smooth(0, 9)|) = 2/3`. -/
theorem F_smooth_specRad_abs_attained :
    specRadNonneg (absMat (jacobianMatrix F_smooth (0, 9))) = 2 / 3 := by
  rw [jacobianMatrix_F_smooth]
  have htri : absMat (DF_smooth_mat (0, 9)) 0 1 = 0 ∨ absMat (DF_smooth_mat (0, 9)) 1 0 = 0 := by
    right
    simp [absMat, DF_smooth_mat, eta_eq_zero_of_nonpos (by norm_num : (-14 : ℝ) ≤ 0)]
  rw [specRadNonneg_triangular htri]
  simp only [absMat_apply, DF_smooth_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hη : eta (14 - 0) = 1 := eta_eq_one_of_one_le (by norm_num)
  have hsin : Real.sin (Real.pi * 9 / 18) = 1 := by
    have : Real.pi * 9 / 18 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  rw [hη, hsin]
  norm_num

lemma F_smooth_specRad_abs_lt_one (p : ℝ × ℝ) :
    specRadNonneg (absMat (jacobianMatrix F_smooth p)) < 1 :=
  lt_of_le_of_lt (F_smooth_specRad_abs_le p) (by norm_num)

/-- Every complex eigenvalue of `|DF_smooth(p)|` and of `DF_smooth(p)` has modulus `≤ 2/3 < 1`,
and `DF_smooth(p)` satisfies the Jury trace-determinant inequalities everywhere. -/
theorem F_smooth_eigenvalues_and_jury (p : ℝ × ℝ) :
    (∀ z : ℂ, IsComplexEigenvalue (absMat (jacobianMatrix F_smooth p)) z → ‖z‖ ≤ 2 / 3) ∧
    (∀ z : ℂ, IsComplexEigenvalue (jacobianMatrix F_smooth p) z → ‖z‖ ≤ 2 / 3) ∧
    |(jacobianMatrix F_smooth p).trace| < 1 + (jacobianMatrix F_smooth p).det ∧
    (jacobianMatrix F_smooth p).det < 1 := by
  have hle := F_smooth_specRad_abs_le p
  have hlt := F_smooth_specRad_abs_lt_one p
  have hjury := jury_of_specRadNonneg_absMat_lt_one hlt
  refine ⟨?_, ?_, hjury.1, hjury.2⟩
  · intro z hz
    exact le_trans (isComplexEigenvalue_norm_le_specRadNonneg (absMat_nonneg _) hz) hle
  · intro z hz
    exact le_trans (isComplexEigenvalue_norm_le_specRadNonneg_absMat _ hz) hle

/-- Theorem 1(4): Explicit integer `3`-periodic orbit `(0, 27) ↦ (-9, 9) ↦ (15, 3) ↦ (0, 27)`. -/
theorem F_smooth_orbit :
    F_smooth (0, 27) = (-9, 9) ∧
    F_smooth (-9, 9) = (15, 3) ∧
    F_smooth (15, 3) = (0, 27) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold F_smooth
    have h1 : psi (14 - 0) = 27 / 2 := by
      rw [psi_eq_sub_half_of_one_le (by norm_num)]; norm_num
    have h2 : psi (0 - 14) = 0 := psi_eq_zero_of_nonpos (by norm_num)
    have hsin : Real.sin (Real.pi * 27 / 18) = -1 := by
      have : Real.pi * 27 / 18 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    refine Prod.ext ?_ ?_
    · show (2 / 3 : ℝ) * psi (14 - 0) * Real.sin (Real.pi * 27 / 18) = -9
      rw [h1, hsin]; norm_num
    · show (1 / 3 : ℝ) * 27 + 52 * psi (0 - 14) = 9
      rw [h2]; norm_num
  · unfold F_smooth
    have h1 : psi (14 - (-9)) = 45 / 2 := by
      rw [psi_eq_sub_half_of_one_le (by norm_num)]; norm_num
    have h2 : psi (-9 - 14) = 0 := psi_eq_zero_of_nonpos (by norm_num)
    have hsin : Real.sin (Real.pi * 9 / 18) = 1 := by
      have : Real.pi * 9 / 18 = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
    refine Prod.ext ?_ ?_
    · show (2 / 3 : ℝ) * psi (14 - -9) * Real.sin (Real.pi * 9 / 18) = 15
      rw [h1, hsin]; norm_num
    · show (1 / 3 : ℝ) * 9 + 52 * psi (-9 - 14) = 3
      rw [h2]; norm_num
  · unfold F_smooth
    have h1 : psi (14 - 15) = 0 := psi_eq_zero_of_nonpos (by norm_num)
    have h2 : psi (15 - 14) = 1 / 2 := by
      rw [psi_eq_sub_half_of_one_le (by norm_num)]; norm_num
    refine Prod.ext ?_ ?_
    · show (2 / 3 : ℝ) * psi (14 - 15) * Real.sin (Real.pi * 3 / 18) = 0
      rw [h1]; ring
    · show (1 / 3 : ℝ) * 3 + 52 * psi (15 - 14) = 27
      rw [h2]; norm_num

lemma F_smooth_iter_three : F_smooth^[3] (0, 27) = (0, 27) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [F_smooth_orbit.1, F_smooth_orbit.2.1, F_smooth_orbit.2.2]

lemma F_smooth_iter_three_mul (k : ℕ) : F_smooth^[3 * k] (0, 27) = (0, 27) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, F_smooth_iter_three, ih]

/-- The origin `(0, 0)` is NOT globally asymptotically stable for `F_smooth`. -/
theorem not_isGAS_F_smooth : ¬ IsGAS F_smooth (0, 0) := by
  intro hgas
  have htend : Tendsto (fun n : ℕ => F_smooth^[n] (0, 27)) atTop (nhds (0, 0)) :=
    hgas.2.2 (0, 27)
  have hsub : Tendsto (fun k : ℕ => F_smooth^[3 * k] (0, 27)) atTop (nhds (0, 0)) :=
    htend.comp (tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_left 3 h)
      fun n => ⟨n, by omega⟩)
  have hconst : (fun k : ℕ => F_smooth^[3 * k] (0, 27)) = fun _ => ((0 : ℝ), (27 : ℝ)) :=
    funext F_smooth_iter_three_mul
  rw [hconst] at hsub
  have heq : ((0 : ℝ), (27 : ℝ)) = (0, 0) := tendsto_nhds_unique tendsto_const_nhds hsub
  have h27 : (27 : ℝ) = 0 := congr_arg Prod.snd heq
  norm_num at h27

/-- Theorem 1(5): Exact Jacobian of `F_smooth^[3]` at `q₁ = (0, 27)` and its local hyperbolic
attractivity `ρ(D(F_smooth³)(0, 27)) = 1/27 < 1`. -/
theorem F_smooth_cycle_jacobian_and_attractivity :
    jacobianMatrix (F_smooth^[3]) (0, 27) = !![(0 : ℝ), 0; -(208 / 9 : ℝ), 1 / 27] ∧
    (∀ z : ℂ, IsComplexEigenvalue (jacobianMatrix (F_smooth^[3]) (0, 27)) z → ‖z‖ ≤ 1 / 27) := by
  have hJ1 : DF_smooth_mat (0, 27) = !![(2 / 3 : ℝ), 0; 0, 1 / 3] := by
    have hη1 : eta (14 - 0) = 1 := eta_eq_one_of_one_le (by norm_num)
    have hη2 : eta (0 - 14) = 0 := eta_eq_zero_of_nonpos (by norm_num)
    have hsin : Real.sin (Real.pi * 27 / 18) = -1 := by
      have : Real.pi * 27 / 18 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    have hcos : Real.cos (Real.pi * 27 / 18) = 0 := by
      have : Real.pi * 27 / 18 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    dsimp only [DF_smooth_mat]
    rw [hη1, hη2, hsin, hcos]
    norm_num
  have hJ2 : DF_smooth_mat (-9, 9) = !![-(2 / 3 : ℝ), 0; 0, 1 / 3] := by
    have hη1 : eta (14 - (-9)) = 1 := eta_eq_one_of_one_le (by norm_num)
    have hη2 : eta (-9 - 14) = 0 := eta_eq_zero_of_nonpos (by norm_num)
    have hsin : Real.sin (Real.pi * 9 / 18) = 1 := by
      have : Real.pi * 9 / 18 = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
    have hcos : Real.cos (Real.pi * 9 / 18) = 0 := by
      have : Real.pi * 9 / 18 = Real.pi / 2 := by ring
      rw [this, Real.cos_pi_div_two]
    dsimp only [DF_smooth_mat]
    rw [hη1, hη2, hsin, hcos]
    norm_num
  have hJ3 : DF_smooth_mat (15, 3) = !![(0 : ℝ), 0; 52, 1 / 3] := by
    have hη1 : eta (14 - 15) = 0 := eta_eq_zero_of_nonpos (by norm_num)
    have hψ1 : psi (14 - 15) = 0 := psi_eq_zero_of_nonpos (by norm_num)
    have hη2 : eta (15 - 14) = 1 := eta_eq_one_of_one_le (by norm_num)
    dsimp only [DF_smooth_mat]
    rw [hη1, hψ1, hη2]
    norm_num
  have hf1 : HasFDerivAt F_smooth (matCLM (DF_smooth_mat (0, 27))) (0, 27) :=
    hasFDerivAt_F_smooth (0, 27)
  have hf2 : HasFDerivAt F_smooth (matCLM (DF_smooth_mat (-9, 9))) (F_smooth (0, 27)) := by
    rw [F_smooth_orbit.1]; exact hasFDerivAt_F_smooth (-9, 9)
  have hf3 : HasFDerivAt F_smooth (matCLM (DF_smooth_mat (15, 3)))
      (F_smooth (F_smooth (0, 27))) := by
    rw [F_smooth_orbit.1, F_smooth_orbit.2.1]; exact hasFDerivAt_F_smooth (15, 3)
  have hf123 : HasFDerivAt (F_smooth^[3])
      (matCLM (DF_smooth_mat (15, 3) * (DF_smooth_mat (-9, 9) * DF_smooth_mat (0, 27)))) (0, 27) := by
    have hcomp := hf3.comp (0, 27) (hf2.comp (0, 27) hf1)
    rw [matCLM_comp, matCLM_comp] at hcomp
    exact hcomp
  have hmat_prod : DF_smooth_mat (15, 3) * (DF_smooth_mat (-9, 9) * DF_smooth_mat (0, 27)) =
      !![(0 : ℝ), 0; -(208 / 9 : ℝ), 1 / 27] := by
    rw [hJ1, hJ2, hJ3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hjac : jacobianMatrix (F_smooth^[3]) (0, 27) = !![(0 : ℝ), 0; -(208 / 9 : ℝ), 1 / 27] := by
    rw [jacobianMatrix_eq_of_hasFDerivAt hf123, hmat_prod]
  refine ⟨hjac, ?_⟩
  intro z hz
  rw [hjac] at hz
  have hle := isComplexEigenvalue_norm_le_specRadNonneg_absMat _ hz
  have hspec : specRadNonneg (absMat !![(0 : ℝ), 0; -(208 / 9 : ℝ), 1 / 27]) = 1 / 27 := by
    rw [specRadNonneg_triangular (Or.inl (by simp [absMat]))]
    simp [absMat]
  linarith

/-- Summary Theorem 1: Unconditional `C^∞` disproof of Gasull (2020) Problem 20 / LaSalle `C₂`. -/
theorem gasull_problem20_smooth_disproof :
    ∃ F : ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      F (0, 0) = (0, 0) ∧
      (∀ p, specRadNonneg (absMat (jacobianMatrix F p)) ≤ 2 / 3) ∧
      (∀ p z, IsComplexEigenvalue (absMat (jacobianMatrix F p)) z → ‖z‖ < 1) ∧
      (∀ p z, IsComplexEigenvalue (jacobianMatrix F p) z → ‖z‖ < 1) ∧
      ¬ IsGAS F (0, 0) := by
  refine ⟨F_smooth, contDiff_F_smooth, F_smooth_zero, F_smooth_specRad_abs_le, ?_, ?_,
    not_isGAS_F_smooth⟩
  · intro p z hz
    exact lt_of_le_of_lt ((F_smooth_eigenvalues_and_jury p).1 z hz) (by norm_num)
  · intro p z hz
    exact lt_of_le_of_lt ((F_smooth_eigenvalues_and_jury p).2.1 z hz) (by norm_num)

/-! ## Section 4: Theorem 2 — Globally Real-Analytic `C^ω` Counterexample (`κ = 100`) -/

/-- Globally real-analytic softplus ramp `ψ_κ(s) = ln(1 + e^{100 s}) / 100`. -/
noncomputable def psiK (s : ℝ) : ℝ :=
  Real.log (1 + Real.exp (100 * s)) / 100

/-- Derivative `ψ_κ'(s) = e^{100 s} / (1 + e^{100 s})`. -/
noncomputable def psiK' (s : ℝ) : ℝ :=
  Real.exp (100 * s) / (1 + Real.exp (100 * s))

/-- Single-formula globally real-analytic counterexample `F_analytic : ℝ² → ℝ²`. -/
noncomputable def F_analytic (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 / 3 : ℝ) * psiK (9 - p.1) * Real.sin (Real.pi * p.2 / 18),
   (1 / 3 : ℝ) * p.2 + 26 * (psiK (p.1 - 9) - psiK (-9)))

/-- Explicit Jacobian matrix of `F_analytic` at `p`. -/
noncomputable def DF_analytic_mat (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(2 / 3 : ℝ) * psiK' (9 - p.1) * Real.sin (Real.pi * p.2 / 18),
     (Real.pi / 27 : ℝ) * psiK (9 - p.1) * Real.cos (Real.pi * p.2 / 18);
     26 * psiK' (p.1 - 9),
     (1 / 3 : ℝ)]

lemma psiK_pos (s : ℝ) : 0 < psiK s := by
  unfold psiK
  apply div_pos
  · exact Real.log_pos (by linarith [Real.exp_pos (100 * s)])
  · norm_num

lemma psiK'_pos (s : ℝ) : 0 < psiK' s :=
  div_pos (Real.exp_pos _) (by linarith [Real.exp_pos (100 * s)])

lemma psiK'_lt_one (s : ℝ) : psiK' s < 1 := by
  unfold psiK'
  rw [div_lt_one (by linarith [Real.exp_pos (100 * s)])]
  linarith

lemma psiK'_eq_inv (s : ℝ) : psiK' s = 1 / (1 + Real.exp (-(100 * s))) := by
  unfold psiK'
  rw [Real.exp_neg]
  have he : Real.exp (100 * s) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have h1 : 1 + Real.exp (100 * s) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (100 * s)])
  have h2 : 1 + (Real.exp (100 * s))⁻¹ ≠ 0 :=
    ne_of_gt (by linarith [inv_pos.mpr (Real.exp_pos (100 * s))])
  field_simp [he, h1, h2]
  ring

lemma hasDerivAt_psiK (s : ℝ) : HasDerivAt psiK (psiK' s) s := by
  unfold psiK psiK'
  have h1 : HasDerivAt (fun t : ℝ => 100 * t) 100 s := by
    simpa using (hasDerivAt_id' s).const_mul (100 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => 1 + Real.exp (100 * t)) (Real.exp (100 * s) * 100) s := by
    have h := (h1.exp).const_add 1
    exact h
  have h3 : HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp (100 * t)))
      ((Real.exp (100 * s) * 100) / (1 + Real.exp (100 * s))) s :=
    h2.log (ne_of_gt (by positivity))
  refine (h3.div_const (100 : ℝ)).congr_deriv ?_
  field_simp

lemma analyticAt_psiK (s : ℝ) : AnalyticAt ℝ psiK s := by
  unfold psiK
  have h1 : AnalyticAt ℝ (fun t : ℝ => 1 + Real.exp (100 * t)) s := by fun_prop
  have hpos : 0 < 1 + Real.exp (100 * s) := by positivity
  exact (h1.log hpos).div_const

/-- Theorem 2(1): `F_analytic` is globally real-analytic on `ℝ²` and fixes `(0, 0)`. -/
theorem analyticOnNhd_F_analytic : AnalyticOnNhd ℝ F_analytic Set.univ := by
  intro p _
  unfold F_analytic
  have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) p := analyticAt_snd
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => psiK (9 - q.1)) p := by
    have hf : AnalyticAt ℝ (fun q : ℝ × ℝ => 9 - q.1) p := analyticAt_const.fun_sub hfst
    have h := (analyticAt_psiK (9 - p.1)).comp_of_eq hf rfl
    exact h
  have h3 : AnalyticAt ℝ (fun q : ℝ × ℝ => psiK (q.1 - 9)) p := by
    have hf : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1 - 9) p := hfst.fun_sub analyticAt_const
    have h := (analyticAt_psiK (p.1 - 9)).comp_of_eq hf rfl
    exact h
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.sin (Real.pi * q.2 / 18)) p := by
    have hf : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.pi * q.2 / 18) p :=
      (analyticAt_const.fun_mul hsnd).div_const
    have h := (Real.analyticAt_sin (x := Real.pi * p.2 / 18)).comp_of_eq hf rfl
    exact h
  refine AnalyticAt.prod ?_ ?_
  · exact (analyticAt_const.fun_mul h1).fun_mul h2
  · exact (analyticAt_const.fun_mul hsnd).fun_add
      (analyticAt_const.fun_mul (h3.fun_sub analyticAt_const))

theorem F_analytic_zero : F_analytic (0, 0) = (0, 0) := by
  unfold F_analytic
  ext <;> simp

/-- Exact Fréchet derivative of `F_analytic` at every `p ∈ ℝ²`. -/
theorem hasFDerivAt_F_analytic (p : ℝ × ℝ) :
    HasFDerivAt F_analytic (matCLM (DF_analytic_mat p)) p := by
  have ha : HasFDerivAt (fun q : ℝ × ℝ => psiK (9 - q.1))
      (psiK' (9 - p.1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h := (hasDerivAt_psiK (9 - p.1)).comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub (9 : ℝ))
    exact h
  have hb : HasFDerivAt (fun q : ℝ × ℝ => psiK (q.1 - 9))
      (psiK' (p.1 - 9) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := (hasDerivAt_psiK (p.1 - 9)).comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (9 : ℝ))
    exact h
  have h1 : HasFDerivAt (fun q : ℝ × ℝ =>
      (2 / 3 : ℝ) * psiK (9 - q.1) * Real.sin (Real.pi * q.2 / 18))
      ((-(2 / 3 : ℝ) * psiK' (9 - p.1) * Real.sin (Real.pi * p.2 / 18)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((Real.pi / 27 : ℝ) * psiK (9 - p.1) * Real.cos (Real.pi * p.2 / 18)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((ha.const_mul (2 / 3 : ℝ)).fun_mul (hasFDerivAt_sin_snd p)).congr_fderiv ?_
    module
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 / 3 : ℝ) * q.2 + 26 * (psiK (q.1 - 9) - psiK (-9)))
      ((26 * psiK' (p.1 - 9)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (1 / 3 : ℝ)).fun_add
      ((hb.fun_sub (hasFDerivAt_const (psiK (-9)) p)).const_mul (26 : ℝ))).congr_fderiv ?_
    module
  exact h1.prodMk h2

lemma jacobianMatrix_F_analytic (p : ℝ × ℝ) :
    jacobianMatrix F_analytic p = DF_analytic_mat p :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_F_analytic p)

/-- Key analytic identity: `ψ_κ(-u) * ψ_κ'(u) ≤ 1 / (100 * e)` for every `u ∈ ℝ`. -/
lemma psiK_mul_psiK'_le (u : ℝ) :
    psiK (-u) * psiK' u ≤ 1 / (100 * Real.exp 1) := by
  set z : ℝ := 1 + Real.exp (-(100 * u))
  have hz : 0 < z := by positivity
  have h1 : psiK (-u) = Real.log z / 100 := by
    unfold psiK
    rw [show (100 : ℝ) * -u = -(100 * u) by ring]
  have h2 : psiK' u = 1 / z := psiK'_eq_inv u
  rw [h1, h2]
  have hlog : Real.log z ≤ z / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hz (Real.exp_pos 1))
    rw [Real.log_div (ne_of_gt hz) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h
    linarith
  have hdiv : Real.log z / z ≤ 1 / Real.exp 1 := by
    rw [div_le_iff₀ hz]
    have : 1 / Real.exp 1 * z = z / Real.exp 1 := by ring
    linarith
  have hrew : Real.log z / 100 * (1 / z) = (Real.log z / z) / 100 := by ring
  rw [hrew]
  have : 1 / (100 * Real.exp 1) = (1 / Real.exp 1) / 100 := by ring
  rw [this]
  linarith

/-- Theorem 2(2): Global uniform spectral-radius bound `ρ(|DF_analytic(p)|) < 3/4 < 1`. -/
theorem F_analytic_specRad_abs_lt (p : ℝ × ℝ) :
    specRadNonneg (absMat (jacobianMatrix F_analytic p)) < 3 / 4 := by
  rw [jacobianMatrix_F_analytic]
  rw [specRadNonneg_lt_iff (absMat_nonneg _) (by norm_num)]
  simp only [absMat_apply, DF_analytic_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have ha_le : |-(2 / 3 : ℝ) * psiK' (9 - p.1) * Real.sin (Real.pi * p.2 / 18)| ≤ 2 / 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_pos (psiK'_pos _)]
    have h1 : psiK' (9 - p.1) ≤ 1 := le_of_lt (psiK'_lt_one _)
    have h2 : |Real.sin (Real.pi * p.2 / 18)| ≤ 1 := Real.abs_sin_le_one _
    nlinarith [psiK'_pos (9 - p.1), abs_nonneg (Real.sin (Real.pi * p.2 / 18))]
  refine ⟨by linarith, by norm_num, ?_⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb_eq : |(Real.pi / 27 : ℝ) * psiK (9 - p.1) * Real.cos (Real.pi * p.2 / 18)| =
      (Real.pi / 27) * psiK (9 - p.1) * |Real.cos (Real.pi * p.2 / 18)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (psiK_pos _)]
  have hc_eq : |26 * psiK' (p.1 - 9)| = 26 * psiK' (p.1 - 9) := by
    rw [abs_of_pos (mul_pos (by norm_num) (psiK'_pos _))]
  rw [hb_eq, hc_eq]
  have hcos : |Real.cos (Real.pi * p.2 / 18)| ≤ 1 := Real.abs_cos_le_one _
  have hstep1 : (Real.pi / 27) * psiK (9 - p.1) * |Real.cos (Real.pi * p.2 / 18)| *
      (26 * psiK' (p.1 - 9)) ≤
      (26 * Real.pi / 27) * (psiK (-(p.1 - 9)) * psiK' (p.1 - 9)) := by
    have h9 : 9 - p.1 = -(p.1 - 9) := by ring
    rw [h9]
    have hnonneg : 0 ≤ (Real.pi / 27) * psiK (-(p.1 - 9)) * (26 * psiK' (p.1 - 9)) := by
      have := psiK_pos (-(p.1 - 9))
      have := psiK'_pos (p.1 - 9)
      positivity
    nlinarith
  have hstep2 : (26 * Real.pi / 27) * (psiK (-(p.1 - 9)) * psiK' (p.1 - 9)) ≤
      (26 * Real.pi / 27) * (1 / (100 * Real.exp 1)) := by
    apply mul_le_mul_of_nonneg_left (psiK_mul_psiK'_le (p.1 - 9))
    positivity
  have hstep3 : (26 * Real.pi / 27) * (1 / (100 * Real.exp 1)) < 13 / 675 := by
    have h1 : 26 * Real.pi / 27 < 26 * 4 / 27 := by linarith
    have h2 : 1 / (100 * Real.exp 1) < 1 / (100 * 2) := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith
    have h3 : (26 * Real.pi / 27) * (1 / (100 * Real.exp 1)) <
        (26 * 4 / 27) * (1 / (100 * 2)) :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    linarith
  have hrhs : (5 / 144 : ℝ) ≤ (3 / 4 - |-(2 / 3 : ℝ) * psiK' (9 - p.1) *
      Real.sin (Real.pi * p.2 / 18)|) * (3 / 4 - |(1 / 3 : ℝ)|) := by
    have h13 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [h13]
    nlinarith
  linarith

/-! ### Banach Contraction on `B₁` for Theorem 2(3) -/

private def B1 : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 / 10 ^ 4 ∧ |p.2 - 27| ≤ 1 / 10 ^ 2}

private def B2 : Set (ℝ × ℝ) :=
  {p | |p.1 - (-6)| ≤ 1 / 10 ^ 4 ∧ |p.2 - 9| ≤ 4 / 10 ^ 3}

private def B3 : Set (ℝ × ℝ) :=
  {p | |p.1 - 10| ≤ 1 / 10 ^ 4 ∧ |p.2 - 3| ≤ 2 / 10 ^ 3}

/-- Weighted `ℓ_∞` distance `‖(u, v)‖_w = max(100 |u|, |v|)` used for the `F_analytic³` contraction. -/
private def wdist (p q : ℝ × ℝ) : ℝ :=
  max (100 * |p.1 - q.1|) |p.2 - q.2|

private lemma exp_neg_50_lt : Real.exp (-50) < (1 : ℝ) / 10 ^ 15 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h50 : (2 : ℝ) ^ 50 < Real.exp 50 := by
    have hpow : (Real.exp 1) ^ 50 = Real.exp 50 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← hpow]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h10 : (10 : ℝ) ^ 15 < (2 : ℝ) ^ 50 := by norm_num
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) (lt_trans h10 h50)

private lemma psiK_sub_self_lt (s : ℝ) :
    0 < psiK s - s ∧ psiK s - s < Real.exp (-(100 * s)) / 100 := by
  have hrew : psiK s - s = Real.log (1 + Real.exp (-(100 * s))) / 100 := by
    unfold psiK
    have hpos : 0 < Real.exp (100 * s) := Real.exp_pos _
    have hfac : 1 + Real.exp (100 * s) = Real.exp (100 * s) * (1 + Real.exp (-(100 * s))) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [hfac, Real.log_mul (ne_of_gt hpos) (ne_of_gt (by positivity)), Real.log_exp]
    ring
  rw [hrew]
  have ht : 0 < Real.exp (-(100 * s)) := Real.exp_pos _
  constructor
  · exact div_pos (Real.log_pos (by linarith)) (by norm_num)
  · have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (-(100 * s)))
      (by linarith)
    linarith

private lemma psiK_lt_exp (s : ℝ) :
    0 < psiK s ∧ psiK s < Real.exp (100 * s) / 100 := by
  refine ⟨psiK_pos s, ?_⟩
  unfold psiK
  have ht : 0 < Real.exp (100 * s) := Real.exp_pos _
  have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (100 * s)) (by linarith)
  linarith

private lemma psiK'_lt_exp (s : ℝ) : psiK' s < Real.exp (100 * s) := by
  unfold psiK'
  have ht : 0 < Real.exp (100 * s) := Real.exp_pos _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma one_sub_cos_le_half_sq (t : ℝ) :
    0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hident : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hident]
  constructor
  · positivity
  · have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith

private lemma F_analytic_maps_B1_B2 {p : ℝ × ℝ} (hp : p ∈ B1) : F_analytic p ∈ B2 := by
  rcases hp with ⟨hx, hy⟩
  set δy := p.2 - 27
  have hδy : |δy| ≤ 1 / 10 ^ 2 := hy
  have hsin_eq : Real.sin (Real.pi * p.2 / 18) = -Real.cos (Real.pi * δy / 18) := by
    have harg : Real.pi * p.2 / 18 = Real.pi * δy / 18 + Real.pi / 2 + Real.pi := by
      simp only [δy]; ring
    rw [harg, Real.sin_add_pi, Real.sin_add_pi_div_two]
  have hsin_err : |Real.sin (Real.pi * p.2 / 18) + 1| ≤ (4 * (1 / 10 ^ 2) / 18) ^ 2 / 2 := by
    rw [hsin_eq]
    have h1 := one_sub_cos_le_half_sq (Real.pi * δy / 18)
    have heq : -Real.cos (Real.pi * δy / 18) + 1 = 1 - Real.cos (Real.pi * δy / 18) := by ring
    rw [heq, abs_of_nonneg h1.1]
    have harg : |Real.pi * δy / 18| ≤ 4 * (1 / 10 ^ 2) / 18 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
      have := Real.pi_lt_four
      nlinarith [abs_nonneg δy]
    have hsq : (Real.pi * δy / 18) ^ 2 ≤ (4 * (1 / 10 ^ 2) / 18) ^ 2 := by
      rw [← sq_abs (Real.pi * δy / 18)]
      exact pow_le_pow_left₀ (abs_nonneg _) harg 2
    linarith
  have h9x : 8 ≤ 9 - p.1 := by linarith [(abs_le.mp hx).2]
  have he1 : Real.exp (-(100 * (9 - p.1))) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he2 : Real.exp (100 * (p.1 - 9)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he3 : Real.exp (100 * (-9 : ℝ)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_50_lt
  have hψ1 := psiK_sub_self_lt (9 - p.1)
  have hψ2 := psiK_lt_exp (p.1 - 9)
  have hψ3 := psiK_lt_exp (-9)
  constructor
  · unfold F_analytic
    dsimp only
    have hdecomp : (2 / 3 : ℝ) * psiK (9 - p.1) * Real.sin (Real.pi * p.2 / 18) - (-6) =
        -(2 / 3 : ℝ) * ((psiK (9 - p.1) - (9 - p.1)) - p.1) +
        (2 / 3 : ℝ) * psiK (9 - p.1) * (Real.sin (Real.pi * p.2 / 18) + 1) := by ring
    rw [hdecomp]
    have htri := abs_add_le
      (-(2 / 3 : ℝ) * ((psiK (9 - p.1) - (9 - p.1)) - p.1))
      ((2 / 3 : ℝ) * psiK (9 - p.1) * (Real.sin (Real.pi * p.2 / 18) + 1))
    have ht1 : |-(2 / 3 : ℝ) * ((psiK (9 - p.1) - (9 - p.1)) - p.1)| ≤
        (2 / 3 : ℝ) * (1 / 10 ^ 17 + 1 / 10 ^ 4) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      have hs := abs_sub (psiK (9 - p.1) - (9 - p.1)) p.1
      rw [abs_of_pos hψ1.1] at hs
      nlinarith
    have hψ1_ub : psiK (9 - p.1) ≤ 9 + 1 / 10 ^ 4 + 1 / 10 ^ 17 := by
      linarith [(abs_le.mp hx).1, hψ1.2, he1]
    have ht2 : |(2 / 3 : ℝ) * psiK (9 - p.1) * (Real.sin (Real.pi * p.2 / 18) + 1)| ≤
        (2 / 3 : ℝ) * (9 + 1 / 10 ^ 4 + 1 / 10 ^ 17) * ((4 * (1 / 10 ^ 2) / 18) ^ 2 / 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
        abs_of_pos (psiK_pos _)]
      have hnonneg : 0 ≤ (2 / 3 : ℝ) * psiK (9 - p.1) := by linarith [psiK_pos (9 - p.1)]
      have h1 := mul_le_mul_of_nonneg_left hsin_err hnonneg
      have h2 : (2 / 3 : ℝ) * psiK (9 - p.1) * ((4 * (1 / 10 ^ 2) / 18) ^ 2 / 2) ≤
          (2 / 3 : ℝ) * (9 + 1 / 10 ^ 4 + 1 / 10 ^ 17) * ((4 * (1 / 10 ^ 2) / 18) ^ 2 / 2) := by
        nlinarith
      exact le_trans h1 h2
    linarith
  · unfold F_analytic
    dsimp only
    have hdecomp : (1 / 3 : ℝ) * p.2 + 26 * (psiK (p.1 - 9) - psiK (-9)) - 9 =
        (1 / 3 : ℝ) * δy + 26 * (psiK (p.1 - 9) - psiK (-9)) := by simp only [δy]; ring
    rw [hdecomp]
    have htri := abs_add_le ((1 / 3 : ℝ) * δy) (26 * (psiK (p.1 - 9) - psiK (-9)))
    have hdiff : |psiK (p.1 - 9) - psiK (-9)| ≤ 1 / 10 ^ 17 := by
      rw [abs_le]
      constructor <;> linarith [hψ2.1, hψ2.2, hψ3.1, hψ3.2, he2, he3]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 26)] at htri
    linarith

private lemma F_analytic_maps_B2_B3 {p : ℝ × ℝ} (hp : p ∈ B2) : F_analytic p ∈ B3 := by
  rcases hp with ⟨hx, hy⟩
  set δx := p.1 - (-6)
  set δy := p.2 - 9
  have hsin_eq : Real.sin (Real.pi * p.2 / 18) = Real.cos (Real.pi * δy / 18) := by
    have harg : Real.pi * p.2 / 18 = Real.pi * δy / 18 + Real.pi / 2 := by
      simp only [δy]; ring
    rw [harg, Real.sin_add_pi_div_two]
  have hsin_err : |Real.sin (Real.pi * p.2 / 18) - 1| ≤ (4 * (4 / 10 ^ 3) / 18) ^ 2 / 2 := by
    rw [hsin_eq]
    have h1 := one_sub_cos_le_half_sq (Real.pi * δy / 18)
    rw [abs_sub_comm, abs_of_nonneg h1.1]
    have harg : |Real.pi * δy / 18| ≤ 4 * (4 / 10 ^ 3) / 18 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
      have := Real.pi_lt_four
      nlinarith [abs_nonneg δy]
    have hsq : (Real.pi * δy / 18) ^ 2 ≤ (4 * (4 / 10 ^ 3) / 18) ^ 2 := by
      rw [← sq_abs (Real.pi * δy / 18)]
      exact pow_le_pow_left₀ (abs_nonneg _) harg 2
    linarith
  have h9x : 14 ≤ 9 - p.1 := by linarith [(abs_le.mp hx).2]
  have he1 : Real.exp (-(100 * (9 - p.1))) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he2 : Real.exp (100 * (p.1 - 9)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he3 : Real.exp (100 * (-9 : ℝ)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_50_lt
  have hψ1 := psiK_sub_self_lt (9 - p.1)
  have hψ2 := psiK_lt_exp (p.1 - 9)
  have hψ3 := psiK_lt_exp (-9)
  constructor
  · unfold F_analytic
    dsimp only
    have hdecomp : (2 / 3 : ℝ) * psiK (9 - p.1) * Real.sin (Real.pi * p.2 / 18) - 10 =
        (2 / 3 : ℝ) * ((psiK (9 - p.1) - (9 - p.1)) - δx) +
        (2 / 3 : ℝ) * psiK (9 - p.1) * (Real.sin (Real.pi * p.2 / 18) - 1) := by
      simp only [δx]; ring
    rw [hdecomp]
    have htri := abs_add_le
      ((2 / 3 : ℝ) * ((psiK (9 - p.1) - (9 - p.1)) - δx))
      ((2 / 3 : ℝ) * psiK (9 - p.1) * (Real.sin (Real.pi * p.2 / 18) - 1))
    have ht1 : |(2 / 3 : ℝ) * ((psiK (9 - p.1) - (9 - p.1)) - δx)| ≤
        (2 / 3 : ℝ) * (1 / 10 ^ 17 + 1 / 10 ^ 4) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      have hs := abs_sub (psiK (9 - p.1) - (9 - p.1)) δx
      rw [abs_of_pos hψ1.1] at hs
      nlinarith
    have hψ1_ub : psiK (9 - p.1) ≤ 15 + 1 / 10 ^ 4 + 1 / 10 ^ 17 := by
      linarith [(abs_le.mp hx).1, hψ1.2, he1]
    have ht2 : |(2 / 3 : ℝ) * psiK (9 - p.1) * (Real.sin (Real.pi * p.2 / 18) - 1)| ≤
        (2 / 3 : ℝ) * (15 + 1 / 10 ^ 4 + 1 / 10 ^ 17) * ((4 * (4 / 10 ^ 3) / 18) ^ 2 / 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
        abs_of_pos (psiK_pos _)]
      have hnonneg : 0 ≤ (2 / 3 : ℝ) * psiK (9 - p.1) := by linarith [psiK_pos (9 - p.1)]
      have h1 := mul_le_mul_of_nonneg_left hsin_err hnonneg
      have h2 : (2 / 3 : ℝ) * psiK (9 - p.1) * ((4 * (4 / 10 ^ 3) / 18) ^ 2 / 2) ≤
          (2 / 3 : ℝ) * (15 + 1 / 10 ^ 4 + 1 / 10 ^ 17) *
            ((4 * (4 / 10 ^ 3) / 18) ^ 2 / 2) := by nlinarith
      exact le_trans h1 h2
    linarith
  · unfold F_analytic
    dsimp only
    have hdecomp : (1 / 3 : ℝ) * p.2 + 26 * (psiK (p.1 - 9) - psiK (-9)) - 3 =
        (1 / 3 : ℝ) * δy + 26 * (psiK (p.1 - 9) - psiK (-9)) := by simp only [δy]; ring
    rw [hdecomp]
    have htri := abs_add_le ((1 / 3 : ℝ) * δy) (26 * (psiK (p.1 - 9) - psiK (-9)))
    have hdiff : |psiK (p.1 - 9) - psiK (-9)| ≤ 1 / 10 ^ 17 := by
      rw [abs_le]
      constructor <;> linarith [hψ2.1, hψ2.2, hψ3.1, hψ3.2, he2, he3]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 26)] at htri
    linarith

private lemma F_analytic_maps_B3_B1 {p : ℝ × ℝ} (hp : p ∈ B3) : F_analytic p ∈ B1 := by
  rcases hp with ⟨hx, hy⟩
  set δx := p.1 - 10
  set δy := p.2 - 3
  have hx_lb : 1 / 2 ≤ p.1 - 9 := by linarith [(abs_le.mp hx).1]
  have he1 : Real.exp (100 * (9 - p.1)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he2 : Real.exp (-(100 * (p.1 - 9))) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he3 : Real.exp (100 * (-9 : ℝ)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_50_lt
  have hψ1 := psiK_lt_exp (9 - p.1)
  have hψ2 := psiK_sub_self_lt (p.1 - 9)
  have hψ3 := psiK_lt_exp (-9)
  constructor
  · unfold F_analytic
    dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_pos (psiK_pos _)]
    have hsin : |Real.sin (Real.pi * p.2 / 18)| ≤ 1 := Real.abs_sin_le_one _
    have hmul : (2 / 3 : ℝ) * psiK (9 - p.1) * |Real.sin (Real.pi * p.2 / 18)| ≤
        (2 / 3 : ℝ) * psiK (9 - p.1) := by nlinarith [psiK_pos (9 - p.1)]
    linarith [hψ1.2, he1]
  · unfold F_analytic
    dsimp only
    have hdecomp : (1 / 3 : ℝ) * p.2 + 26 * (psiK (p.1 - 9) - psiK (-9)) - 27 =
        (1 / 3 : ℝ) * δy + 26 * (δx + (psiK (p.1 - 9) - (p.1 - 9)) - psiK (-9)) := by
      simp only [δx, δy]; ring
    rw [hdecomp]
    have htri := abs_add_le ((1 / 3 : ℝ) * δy)
      (26 * (δx + (psiK (p.1 - 9) - (p.1 - 9)) - psiK (-9)))
    have herr : |δx + (psiK (p.1 - 9) - (p.1 - 9)) - psiK (-9)| ≤
        1 / 10 ^ 4 + 2 / 10 ^ 17 := by
      rw [abs_le]
      have hdx := abs_le.mp hx
      constructor <;> linarith [hdx.1, hdx.2, hψ2.1, hψ2.2, hψ3.1, hψ3.2, he2, he3]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 26)] at htri
    linarith

private lemma DF_analytic_bound_B1 {p : ℝ × ℝ} (hp : p ∈ B1) :
    |DF_analytic_mat p 0 0| ≤ 2 / 3 ∧
    |DF_analytic_mat p 0 1| ≤ 320 / 972 * (1 / 10 ^ 2) ∧
    |DF_analytic_mat p 1 0| ≤ 26 * (1 / 10 ^ 15) ∧
    |DF_analytic_mat p 1 1| ≤ 1 / 3 := by
  rcases hp with ⟨hx, hy⟩
  set δy := p.2 - 27
  have hcos : |Real.cos (Real.pi * p.2 / 18)| ≤ 4 * (1 / 10 ^ 2) / 18 := by
    have harg : Real.pi * p.2 / 18 = Real.pi * δy / 18 + Real.pi / 2 + Real.pi := by
      simp only [δy]; ring
    rw [harg, Real.cos_add_pi, abs_neg, Real.cos_add_pi_div_two, abs_neg]
    have h1 : |Real.sin (Real.pi * δy / 18)| ≤ |Real.pi * δy / 18| := Real.abs_sin_le_abs
    have h2 : |Real.pi * δy / 18| ≤ 4 * (1 / 10 ^ 2) / 18 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
      have := Real.pi_lt_four
      nlinarith [abs_nonneg δy]
    exact le_trans h1 h2
  have h9x : 8 ≤ 9 - p.1 := by linarith [(abs_le.mp hx).2]
  have he1 : Real.exp (-(100 * (9 - p.1))) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he2 : Real.exp (100 * (p.1 - 9)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have hψ1_ub : psiK (9 - p.1) ≤ 10 := by
    linarith [(abs_le.mp hx).1, (psiK_sub_self_lt (9 - p.1)).2, he1]
  simp only [DF_analytic_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_pos (psiK'_pos _)]
    have h1 := psiK'_lt_one (9 - p.1)
    have h2 := Real.abs_sin_le_one (Real.pi * p.2 / 18)
    nlinarith [psiK'_pos (9 - p.1), abs_nonneg (Real.sin (Real.pi * p.2 / 18))]
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 27),
      abs_of_pos (psiK_pos _)]
    have hpi := Real.pi_lt_four
    have hprod1 : (Real.pi / 27) * psiK (9 - p.1) ≤ (4 / 27) * 10 := by
      have h1 : Real.pi / 27 ≤ 4 / 27 := by linarith
      exact mul_le_mul h1 hψ1_ub (le_of_lt (psiK_pos _)) (by norm_num)
    have hprod2 := mul_le_mul hprod1 hcos (abs_nonneg _) (by norm_num)
    linarith
  · rw [abs_of_pos (mul_pos (by norm_num) (psiK'_pos _))]
    linarith [psiK'_lt_exp (p.1 - 9), he2]

private lemma DF_analytic_bound_B2 {p : ℝ × ℝ} (hp : p ∈ B2) :
    |DF_analytic_mat p 0 0| ≤ 2 / 3 ∧
    |DF_analytic_mat p 0 1| ≤ 2048 / 972 * (1 / 10 ^ 3) ∧
    |DF_analytic_mat p 1 0| ≤ 26 * (1 / 10 ^ 15) ∧
    |DF_analytic_mat p 1 1| ≤ 1 / 3 := by
  rcases hp with ⟨hx, hy⟩
  set δy := p.2 - 9
  have hcos : |Real.cos (Real.pi * p.2 / 18)| ≤ 4 * (4 / 10 ^ 3) / 18 := by
    have harg : Real.pi * p.2 / 18 = Real.pi * δy / 18 + Real.pi / 2 := by
      simp only [δy]; ring
    rw [harg, Real.cos_add_pi_div_two, abs_neg]
    have h1 : |Real.sin (Real.pi * δy / 18)| ≤ |Real.pi * δy / 18| := Real.abs_sin_le_abs
    have h2 : |Real.pi * δy / 18| ≤ 4 * (4 / 10 ^ 3) / 18 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
      have := Real.pi_lt_four
      nlinarith [abs_nonneg δy]
    exact le_trans h1 h2
  have h9x : 14 ≤ 9 - p.1 := by linarith [(abs_le.mp hx).2]
  have he1 : Real.exp (-(100 * (9 - p.1))) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have he2 : Real.exp (100 * (p.1 - 9)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  have hψ1_ub : psiK (9 - p.1) ≤ 16 := by
    linarith [(abs_le.mp hx).1, (psiK_sub_self_lt (9 - p.1)).2, he1]
  simp only [DF_analytic_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_pos (psiK'_pos _)]
    have h1 := psiK'_lt_one (9 - p.1)
    have h2 := Real.abs_sin_le_one (Real.pi * p.2 / 18)
    nlinarith [psiK'_pos (9 - p.1), abs_nonneg (Real.sin (Real.pi * p.2 / 18))]
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 27),
      abs_of_pos (psiK_pos _)]
    have hpi := Real.pi_lt_four
    have hprod1 : (Real.pi / 27) * psiK (9 - p.1) ≤ (4 / 27) * 16 := by
      have h1 : Real.pi / 27 ≤ 4 / 27 := by linarith
      exact mul_le_mul h1 hψ1_ub (le_of_lt (psiK_pos _)) (by norm_num)
    have hprod2 := mul_le_mul hprod1 hcos (abs_nonneg _) (by norm_num)
    linarith
  · rw [abs_of_pos (mul_pos (by norm_num) (psiK'_pos _))]
    linarith [psiK'_lt_exp (p.1 - 9), he2]

private lemma DF_analytic_bound_B3 {p : ℝ × ℝ} (hp : p ∈ B3) :
    |DF_analytic_mat p 0 0| ≤ (2 / 3) * (1 / 10 ^ 15) ∧
    |DF_analytic_mat p 0 1| ≤ (4 / 27) * (1 / 10 ^ 17) ∧
    |DF_analytic_mat p 1 0| ≤ 26 ∧
    |DF_analytic_mat p 1 1| ≤ 1 / 3 := by
  rcases hp with ⟨hx, _⟩
  have hx_lb : 1 / 2 ≤ p.1 - 9 := by linarith [(abs_le.mp hx).1]
  have he1 : Real.exp (100 * (9 - p.1)) < 1 / 10 ^ 15 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_50_lt
  simp only [DF_analytic_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_pos (psiK'_pos _)]
    have h1 : psiK' (9 - p.1) ≤ 1 / 10 ^ 15 := le_of_lt (lt_trans (psiK'_lt_exp _) he1)
    have h2 : |Real.sin (Real.pi * p.2 / 18)| ≤ 1 := Real.abs_sin_le_one _
    have hmul : psiK' (9 - p.1) * |Real.sin (Real.pi * p.2 / 18)| ≤ 1 / 10 ^ 15 := by
      nlinarith [psiK'_pos (9 - p.1), abs_nonneg (Real.sin (Real.pi * p.2 / 18))]
    nlinarith
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 27),
      abs_of_pos (psiK_pos _)]
    have h1 : Real.pi / 27 ≤ 4 / 27 := by linarith [Real.pi_lt_four]
    have h2 : psiK (9 - p.1) ≤ 1 / 10 ^ 17 := by linarith [(psiK_lt_exp (9 - p.1)).2, he1]
    have h3 : |Real.cos (Real.pi * p.2 / 18)| ≤ 1 := Real.abs_cos_le_one _
    have hp1 : (Real.pi / 27) * psiK (9 - p.1) ≤ (4 / 27) * (1 / 10 ^ 17) :=
      mul_le_mul h1 h2 (le_of_lt (psiK_pos _)) (by norm_num)
    have hp2 := mul_le_mul hp1 h3 (abs_nonneg _) (by norm_num)
    linarith
  · rw [abs_of_pos (mul_pos (by norm_num) (psiK'_pos _))]
    linarith [psiK'_lt_one (p.1 - 9)]

private lemma abs_mul_le_mat {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (hA : |A 0 0| ≤ a00 ∧ |A 0 1| ≤ a01 ∧ |A 1 0| ≤ a10 ∧ |A 1 1| ≤ a11)
    (hB : |B 0 0| ≤ b00 ∧ |B 0 1| ≤ b01 ∧ |B 1 0| ≤ b10 ∧ |B 1 1| ≤ b11)
    (ha : 0 ≤ a00 ∧ 0 ≤ a01 ∧ 0 ≤ a10 ∧ 0 ≤ a11) :
    |(A * B) 0 0| ≤ a00 * b00 + a01 * b10 ∧
    |(A * B) 0 1| ≤ a00 * b01 + a01 * b11 ∧
    |(A * B) 1 0| ≤ a10 * b00 + a11 * b10 ∧
    |(A * B) 1 1| ≤ a10 * b01 + a11 * b11 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |A 0 0 * B 0 0 + A 0 1 * B 1 0|
      _ ≤ |A 0 0| * |B 0 0| + |A 0 1| * |B 1 0| := by
        simpa [abs_mul] using abs_add_le (A 0 0 * B 0 0) (A 0 1 * B 1 0)
      _ ≤ a00 * b00 + a01 * b10 :=
        add_le_add (mul_le_mul hA.1 hB.1 (abs_nonneg _) ha.1)
          (mul_le_mul hA.2.1 hB.2.2.1 (abs_nonneg _) ha.2.1)
  · calc |A 0 0 * B 0 1 + A 0 1 * B 1 1|
      _ ≤ |A 0 0| * |B 0 1| + |A 0 1| * |B 1 1| := by
        simpa [abs_mul] using abs_add_le (A 0 0 * B 0 1) (A 0 1 * B 1 1)
      _ ≤ a00 * b01 + a01 * b11 :=
        add_le_add (mul_le_mul hA.1 hB.2.1 (abs_nonneg _) ha.1)
          (mul_le_mul hA.2.1 hB.2.2.2 (abs_nonneg _) ha.2.1)
  · calc |A 1 0 * B 0 0 + A 1 1 * B 1 0|
      _ ≤ |A 1 0| * |B 0 0| + |A 1 1| * |B 1 0| := by
        simpa [abs_mul] using abs_add_le (A 1 0 * B 0 0) (A 1 1 * B 1 0)
      _ ≤ a10 * b00 + a11 * b10 :=
        add_le_add (mul_le_mul hA.2.2.1 hB.1 (abs_nonneg _) ha.2.2.1)
          (mul_le_mul hA.2.2.2 hB.2.2.1 (abs_nonneg _) ha.2.2.2)
  · calc |A 1 0 * B 0 1 + A 1 1 * B 1 1|
      _ ≤ |A 1 0| * |B 0 1| + |A 1 1| * |B 1 1| := by
        simpa [abs_mul] using abs_add_le (A 1 0 * B 0 1) (A 1 1 * B 1 1)
      _ ≤ a10 * b01 + a11 * b11 :=
        add_le_add (mul_le_mul hA.2.2.1 hB.2.1 (abs_nonneg _) ha.2.2.1)
          (mul_le_mul hA.2.2.2 hB.2.2.2 (abs_nonneg _) ha.2.2.2)

private lemma F_analytic_iter3_contraction {z z' : ℝ × ℝ} (hz : z ∈ B1) (hz' : z' ∈ B1) :
    wdist (F_analytic^[3] z') (F_analytic^[3] z) ≤ (1 / 4 : ℝ) * wdist z' z := by
  let G := F_analytic^[3]
  have hG_fderiv : ∀ p : ℝ × ℝ,
      HasFDerivAt G
        (matCLM (DF_analytic_mat (F_analytic (F_analytic p)) *
          (DF_analytic_mat (F_analytic p) * DF_analytic_mat p))) p := by
    intro p
    have h1 := hasFDerivAt_F_analytic p
    have h2 := hasFDerivAt_F_analytic (F_analytic p)
    have h3 := hasFDerivAt_F_analytic (F_analytic (F_analytic p))
    have hc := h3.comp p (h2.comp p h1)
    rw [matCLM_comp, matCLM_comp] at hc
    exact hc
  have hDG_bound : ∀ p ∈ B1,
      let M := DF_analytic_mat (F_analytic (F_analytic p)) *
        (DF_analytic_mat (F_analytic p) * DF_analytic_mat p)
      |M 0 0| ≤ 1 / 10 ^ 15 ∧ |M 0 1| ≤ 1 / 10 ^ 17 ∧
      |M 1 0| ≤ 12 ∧ |M 1 1| ≤ 1 / 8 := by
    intro p hp
    have hB2 := F_analytic_maps_B1_B2 hp
    have hB3 := F_analytic_maps_B2_B3 hB2
    have h1 := DF_analytic_bound_B1 hp
    have h2 := DF_analytic_bound_B2 hB2
    have h3 := DF_analytic_bound_B3 hB3
    have h21 := abs_mul_le_mat h2 h1 (by norm_num)
    have h321 := abs_mul_le_mat h3 h21 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h321.1, h321.2.1, h321.2.2.1, h321.2.2.2]
  let γ : ℝ → ℝ × ℝ := fun t => (z.1 + t * (z'.1 - z.1), z.2 + t * (z'.2 - z.2))
  have hγ_B1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B1 := by
    intro t ht
    have h1 : (1 - t) * z.1 + t * z'.1 = z.1 + t * (z'.1 - z.1) := by ring
    have h2 : (1 - t) * (z.2 - 27) + t * (z'.2 - 27) = (z.2 + t * (z'.2 - z.2)) - 27 := by ring
    constructor
    · dsimp only [γ]
      rw [← h1]
      calc |(1 - t) * z.1 + t * z'.1|
        _ ≤ |(1 - t) * z.1| + |t * z'.1| := abs_add_le _ _
        _ = (1 - t) * |z.1| + t * |z'.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (1 / 10 ^ 4) + t * (1 / 10 ^ 4) := by
          nlinarith [hz.1, hz'.1, ht.1, ht.2]
        _ = 1 / 10 ^ 4 := by ring
    · dsimp only [γ]
      rw [← h2]
      calc |(1 - t) * (z.2 - 27) + t * (z'.2 - 27)|
        _ ≤ |(1 - t) * (z.2 - 27)| + |t * (z'.2 - 27)| := abs_add_le _ _
        _ = (1 - t) * |z.2 - 27| + t * |z'.2 - 27| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (1 / 10 ^ 2) + t * (1 / 10 ^ 2) := by
          nlinarith [hz.2, hz'.2, ht.1, ht.2]
        _ = 1 / 10 ^ 2 := by ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z'.1 - z.1, z'.2 - z.2) t := by
    intro t
    refine HasDerivAt.prodMk ?_ ?_
    · exact ((hasDerivAt_const t z.1).fun_add ((hasDerivAt_id' t).mul_const (z'.1 - z.1))).congr_deriv
        (by ring)
    · exact ((hasDerivAt_const t z.2).fun_add ((hasDerivAt_id' t).mul_const (z'.2 - z.2))).congr_deriv
        (by ring)
  have hcomp_deriv : ∀ t : ℝ,
      let M := DF_analytic_mat (F_analytic (F_analytic (γ t))) *
        (DF_analytic_mat (F_analytic (γ t)) * DF_analytic_mat (γ t))
      HasDerivAt (fun s => (G (γ s)).1) (M 0 0 * (z'.1 - z.1) + M 0 1 * (z'.2 - z.2)) t ∧
      HasDerivAt (fun s => (G (γ s)).2) (M 1 0 * (z'.1 - z.1) + M 1 1 * (z'.2 - z.2)) t := by
    intro t
    have h := (hG_fderiv (γ t)).comp_hasDerivAt t (hγ_deriv t)
    simp only [matCLM_apply] at h
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := G (γ t))).comp_hasDerivAt t h
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := G (γ t))).comp_hasDerivAt t h
    exact ⟨h1, h2⟩
  have hcoord1 : |(G z').1 - (G z).1| ≤
      (1 / 10 ^ 15) * |z'.1 - z.1| + (1 / 10 ^ 17) * |z'.2 - z.2| := by
    have hcont : ContinuousOn (fun s => (G (γ s)).1) (Set.Icc 0 1) :=
      fun t _ => (hcomp_deriv t).1.continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (G (γ s)).1) _
      (by norm_num : (0 : ℝ) < 1) hcont (fun t _ => (hcomp_deriv t).1)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ1 : γ 1 = z' := by simp [γ]
    rw [hγ0, hγ1, sub_zero, div_one] at hslope
    rw [← hslope]
    set M := DF_analytic_mat (F_analytic (F_analytic (γ c))) *
      (DF_analytic_mat (F_analytic (γ c)) * DF_analytic_mat (γ c))
    have hb : |M 0 0| ≤ 1 / 10 ^ 15 ∧ |M 0 1| ≤ 1 / 10 ^ 17 ∧ |M 1 0| ≤ 12 ∧ |M 1 1| ≤ 1 / 8 :=
      hDG_bound (γ c) (hγ_B1 c ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
    calc |M 0 0 * (z'.1 - z.1) + M 0 1 * (z'.2 - z.2)|
      _ ≤ |M 0 0| * |z'.1 - z.1| + |M 0 1| * |z'.2 - z.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 / 10 ^ 15) * |z'.1 - z.1| + (1 / 10 ^ 17) * |z'.2 - z.2| :=
        add_le_add (mul_le_mul_of_nonneg_right hb.1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _))
  have hcoord2 : |(G z').2 - (G z).2| ≤
      12 * |z'.1 - z.1| + (1 / 8 : ℝ) * |z'.2 - z.2| := by
    have hcont : ContinuousOn (fun s => (G (γ s)).2) (Set.Icc 0 1) :=
      fun t _ => (hcomp_deriv t).2.continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (G (γ s)).2) _
      (by norm_num : (0 : ℝ) < 1) hcont (fun t _ => (hcomp_deriv t).2)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ1 : γ 1 = z' := by simp [γ]
    rw [hγ0, hγ1, sub_zero, div_one] at hslope
    rw [← hslope]
    set M := DF_analytic_mat (F_analytic (F_analytic (γ c))) *
      (DF_analytic_mat (F_analytic (γ c)) * DF_analytic_mat (γ c))
    have hb : |M 0 0| ≤ 1 / 10 ^ 15 ∧ |M 0 1| ≤ 1 / 10 ^ 17 ∧ |M 1 0| ≤ 12 ∧ |M 1 1| ≤ 1 / 8 :=
      hDG_bound (γ c) (hγ_B1 c ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
    calc |M 1 0 * (z'.1 - z.1) + M 1 1 * (z'.2 - z.2)|
      _ ≤ |M 1 0| * |z'.1 - z.1| + |M 1 1| * |z'.2 - z.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 12 * |z'.1 - z.1| + (1 / 8 : ℝ) * |z'.2 - z.2| :=
        add_le_add (mul_le_mul_of_nonneg_right hb.2.2.1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb.2.2.2 (abs_nonneg _))
  show max (100 * |(G z').1 - (G z).1|) |(G z').2 - (G z).2| ≤
    1 / 4 * max (100 * |z'.1 - z.1|) |z'.2 - z.2|
  rw [max_le_iff]
  have hw1 : 100 * |z'.1 - z.1| ≤ max (100 * |z'.1 - z.1|) |z'.2 - z.2| := le_max_left _ _
  have hw2 : |z'.2 - z.2| ≤ max (100 * |z'.1 - z.1|) |z'.2 - z.2| := le_max_right _ _
  have hn1 := abs_nonneg (z'.1 - z.1)
  have hn2 := abs_nonneg (z'.2 - z.2)
  constructor <;> linarith

/-- Theorem 2(3): `F_analytic` has a locally attracting `3`-periodic orbit disjoint from `(0, 0)`,
so `(0, 0)` is NOT globally asymptotically stable. -/
theorem F_analytic_exists_attracting_three_cycle :
    ∃ q₁ : ℝ × ℝ,
      q₁ ∈ B1 ∧
      F_analytic^[3] q₁ = q₁ ∧
      q₁ ≠ (0, 0) ∧
      q₁ ≠ F_analytic q₁ ∧
      F_analytic q₁ ≠ F_analytic (F_analytic q₁) ∧
      F_analytic (F_analytic q₁) ≠ q₁ ∧
      (∀ z ∈ B1, Tendsto (fun n : ℕ => (F_analytic^[3])^[n] z) atTop (nhds q₁)) ∧
      ¬ IsGAS F_analytic (0, 0) := by
  let G := F_analytic^[3]
  have hG_maps : ∀ z ∈ B1, G z ∈ B1 := fun z hz =>
    F_analytic_maps_B3_B1 (F_analytic_maps_B2_B3 (F_analytic_maps_B1_B2 hz))
  have hq0_B1 : ((0 : ℝ), (27 : ℝ)) ∈ B1 := by
    simp [B1]
  let seq : ℕ → ℝ × ℝ := fun n => G^[n] (0, 27)
  have hseq_B1 : ∀ n : ℕ, seq n ∈ B1 := by
    intro n
    induction n with
    | zero => exact hq0_B1
    | succ n ih =>
      show G^[n + 1] (0, 27) ∈ B1
      rw [Function.iterate_succ_apply']
      exact hG_maps _ ih
  have hw_step : ∀ n : ℕ, wdist (seq (n + 1)) (seq n) ≤
      wdist (seq 1) (seq 0) * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hstep : ∀ m : ℕ, seq (m + 1) = G (seq m) := fun m =>
        Function.iterate_succ_apply' G m (0, 27)
      have h1 : wdist (seq (n + 2)) (seq (n + 1)) ≤
          (1 / 4 : ℝ) * wdist (seq (n + 1)) (seq n) := by
        rw [hstep (n + 1), hstep n]
        exact F_analytic_iter3_contraction (hseq_B1 n) (hG_maps _ (hseq_B1 n))
      calc wdist (seq (n + 2)) (seq (n + 1))
        _ ≤ (1 / 4 : ℝ) * (wdist (seq 1) (seq 0) * (1 / 4 : ℝ) ^ n) :=
          le_trans h1 (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = wdist (seq 1) (seq 0) * (1 / 4 : ℝ) ^ (n + 1) := by ring
  have hdist_le_wdist : ∀ p q : ℝ × ℝ, dist p q ≤ wdist p q := by
    intro p q
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    unfold wdist
    rw [max_le_iff]
    exact ⟨le_trans (by linarith [abs_nonneg (p.1 - q.1)]) (le_max_left _ _), le_max_right _ _⟩
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 4) (wdist (seq 1) (seq 0)) (by norm_num) fun n => by
      rw [dist_comm]
      exact le_trans (hdist_le_wdist _ _) (hw_step n)
  obtain ⟨q₁, hq₁_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hB1_closed : IsClosed B1 := by
    have h1 : IsClosed {p : ℝ × ℝ | |p.1| ≤ 1 / 10 ^ 4} :=
      isClosed_le (continuous_abs.comp continuous_fst) continuous_const
    have h2 : IsClosed {p : ℝ × ℝ | |p.2 - 27| ≤ 1 / 10 ^ 2} :=
      isClosed_le (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
    exact h1.inter h2
  have hq₁_B1 : q₁ ∈ B1 := hB1_closed.mem_of_tendsto hq₁_tend (Eventually.of_forall hseq_B1)
  have hG_cont : Continuous G := by
    have hF_cont : Continuous F_analytic := analyticOnNhd_F_analytic.continuous
    exact hF_cont.iterate 3
  have hG_q₁ : G q₁ = q₁ := by
    have h1 : Tendsto (fun n => G (seq n)) atTop (nhds (G q₁)) :=
      (hG_cont.tendsto q₁).comp hq₁_tend
    have h2 : Tendsto (fun n => seq (n + 1)) atTop (nhds q₁) :=
      hq₁_tend.comp (tendsto_add_atTop_nat 1)
    have heq : (fun n => G (seq n)) = (fun n => seq (n + 1)) := by
      funext n; simp [seq, Function.iterate_succ_apply']
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hq₂_B2 : F_analytic q₁ ∈ B2 := F_analytic_maps_B1_B2 hq₁_B1
  have hq₃_B3 : F_analytic (F_analytic q₁) ∈ B3 := F_analytic_maps_B2_B3 hq₂_B2
  have hq₁_ne0 : q₁ ≠ (0, 0) := by
    intro h
    have h2 := hq₁_B1.2
    rw [h] at h2
    norm_num at h2
  have hq₁_ne_q₂ : q₁ ≠ F_analytic q₁ := by
    intro h
    have h1 := (abs_le.mp hq₁_B1.1).1
    have h2 := (abs_le.mp hq₂_B2.1).2
    rw [← h] at h2
    linarith
  have hq₂_ne_q₃ : F_analytic q₁ ≠ F_analytic (F_analytic q₁) := by
    intro h
    have h1 := (abs_le.mp hq₂_B2.1).2
    have h2 := (abs_le.mp hq₃_B3.1).1
    rw [← h] at h2
    linarith
  have hq₃_ne_q₁ : F_analytic (F_analytic q₁) ≠ q₁ := by
    intro h
    have h1 := (abs_le.mp hq₁_B1.1).2
    have h2 := (abs_le.mp hq₃_B3.1).1
    rw [h] at h2
    linarith
  have hattract : ∀ z ∈ B1, Tendsto (fun n : ℕ => G^[n] z) atTop (nhds q₁) := by
    intro z hz
    have hiter_B1 : ∀ n : ℕ, G^[n] z ∈ B1 := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih =>
        show G^[n + 1] z ∈ B1
        rw [Function.iterate_succ_apply']
        exact hG_maps _ ih
    have hw_iter : ∀ n : ℕ, wdist (G^[n] z) q₁ ≤ (1 / 4 : ℝ) ^ n * wdist z q₁ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : wdist (G (G^[n] z)) (G q₁) ≤ 1 / 4 * wdist (G^[n] z) q₁ :=
          F_analytic_iter3_contraction hq₁_B1 (hiter_B1 n)
        rw [hG_q₁] at h1
        rw [Function.iterate_succ_apply']
        calc wdist (G (G^[n] z)) q₁
          _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * wdist z q₁) :=
            le_trans h1 (mul_le_mul_of_nonneg_left ih (by norm_num))
          _ = (1 / 4 : ℝ) ^ (n + 1) * wdist z q₁ := by ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n * wdist z q₁) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (wdist z q₁)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (by
      unfold wdist; exact le_trans (abs_nonneg _) (le_max_right _ _)))] at hlt
    exact lt_of_le_of_lt (le_trans (hdist_le_wdist _ _) (hw_iter n)) hlt
  have hnotGAS : ¬ IsGAS F_analytic (0, 0) := by
    intro hgas
    have htend := hgas.2.2 q₁
    have hsub : Tendsto (fun k : ℕ => F_analytic^[3 * k] q₁) atTop (nhds (0, 0)) :=
      htend.comp (tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_left 3 h)
        fun n => ⟨n, by omega⟩)
    have hfix : ∀ k : ℕ, F_analytic^[3 * k] q₁ = q₁ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hG' : F_analytic^[3] q₁ = q₁ := hG_q₁
        rw [Nat.mul_succ, Function.iterate_add_apply, hG', ih]
    have hconst : (fun k : ℕ => F_analytic^[3 * k] q₁) = fun _ => q₁ := funext hfix
    rw [hconst] at hsub
    exact hq₁_ne0 (tendsto_nhds_unique tendsto_const_nhds hsub)
  exact ⟨q₁, hq₁_B1, hG_q₁, hq₁_ne0, hq₁_ne_q₂, hq₂_ne_q₃, hq₃_ne_q₁, hattract, hnotGAS⟩

/-- Summary Theorem 2: Unconditional globally real-analytic `C^ω` disproof of Gasull Problem 20. -/
theorem gasull_problem20_analytic_disproof :
    ∃ F : ℝ × ℝ → ℝ × ℝ,
      AnalyticOnNhd ℝ F Set.univ ∧
      F (0, 0) = (0, 0) ∧
      (∀ p, specRadNonneg (absMat (jacobianMatrix F p)) < 3 / 4) ∧
      (∀ p z, IsComplexEigenvalue (absMat (jacobianMatrix F p)) z → ‖z‖ < 1) ∧
      (∀ p z, IsComplexEigenvalue (jacobianMatrix F p) z → ‖z‖ < 1) ∧
      ¬ IsGAS F (0, 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hnotGAS⟩ := F_analytic_exists_attracting_three_cycle
  refine ⟨F_analytic, analyticOnNhd_F_analytic, F_analytic_zero, F_analytic_specRad_abs_lt,
    ?_, ?_, hnotGAS⟩
  · intro p z hz
    have h1 := isComplexEigenvalue_norm_le_specRadNonneg (absMat_nonneg _) hz
    linarith [F_analytic_specRad_abs_lt p]
  · intro p z hz
    have h1 := isComplexEigenvalue_norm_le_specRadNonneg_absMat _ hz
    linarith [F_analytic_specRad_abs_lt p]

/-! ## Section 5: Theorem 3 — Minimal-Period Sharpness (P-Matrix Dichotomy & No 2-Cycles) -/

/-- A `2 × 2` real matrix `A` is a P-matrix when all principal minors are strictly positive. -/
def IsPMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < A 0 0 ∧ 0 < A 1 1 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0

private lemma isPMatrix_max_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsPMatrix A)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hnz : h ≠ 0 ∨ k ≠ 0) :
    0 < max (A 0 0 * h + A 0 1 * k) (A 1 0 * h + A 1 1 * k) := by
  by_contra hle
  push Not at hle
  rw [max_le_iff] at hle
  rcases hle with ⟨h1, h2⟩
  rcases hA with ⟨ha, hd, hdet⟩
  have hh_pos : 0 < h := by
    rcases lt_or_eq_of_le hh with hlt | rfl
    · exact hlt
    · rcases hnz with hne | hne
      · exact absurd rfl hne
      · have hk_pos : 0 < k := lt_of_le_of_ne hk (Ne.symm hne)
        nlinarith
  have hk_pos : 0 < k := by
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact hlt
    · nlinarith
  have hb_neg : A 0 1 < 0 := by nlinarith
  have hc_neg : A 1 0 < 0 := by nlinarith
  have hm1 : A 0 0 * h ≤ (-A 0 1) * k := by linarith
  have hm2 : A 1 1 * k ≤ (-A 1 0) * h := by linarith
  have hprod : (A 0 0 * h) * (A 1 1 * k) ≤ ((-A 0 1) * k) * ((-A 1 0) * h) :=
    mul_le_mul hm1 hm2 (by nlinarith) (by nlinarith)
  have hhk : 0 < h * k := mul_pos hh_pos hk_pos
  nlinarith

private lemma isPMatrix_exists_pos_dir {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsPMatrix A) :
    ∃ h k : ℝ, 0 < h ∧ 0 < k ∧ 0 < A 0 0 * h + A 0 1 * k ∧ 0 < A 1 0 * h + A 1 1 * k := by
  rcases hA with ⟨ha, hd, hdet⟩
  by_cases hb : 0 ≤ A 0 1
  · by_cases hc : 0 ≤ A 1 0
    · exact ⟨1, 1, one_pos, one_pos, by nlinarith, by nlinarith⟩
    · push Not at hc
      have hk : 0 < (-A 1 0) / A 1 1 + 1 := by
        have := div_pos (neg_pos.mpr hc) hd
        linarith
      refine ⟨1, (-A 1 0) / A 1 1 + 1, one_pos, hk, ?_, ?_⟩
      · nlinarith
      · have : A 1 1 * ((-A 1 0) / A 1 1 + 1) = -A 1 0 + A 1 1 := by field_simp
        linarith
  · push Not at hb
    by_cases hc : 0 ≤ A 1 0
    · have hh : 0 < (-A 0 1) / A 0 0 + 1 := by
        have := div_pos (neg_pos.mpr hb) ha
        linarith
      refine ⟨(-A 0 1) / A 0 0 + 1, 1, hh, one_pos, ?_, ?_⟩
      · have : A 0 0 * ((-A 0 1) / A 0 0 + 1) = -A 0 1 + A 0 0 := by field_simp
        linarith
      · nlinarith
    · push Not at hc
      have hlt : (-A 0 1) / A 0 0 < A 1 1 / (-A 1 0) := by
        rw [div_lt_div_iff₀ ha (by linarith)]
        nlinarith
      set r := ((-A 0 1) / A 0 0 + A 1 1 / (-A 1 0)) / 2 with hr
      have hr1 : (-A 0 1) / A 0 0 < r := by linarith
      have hr2 : r < A 1 1 / (-A 1 0) := by linarith
      have hr_pos : 0 < r := lt_trans (div_pos (by linarith) ha) hr1
      refine ⟨r, 1, hr_pos, one_pos, ?_, ?_⟩
      · have h1 := (div_lt_iff₀ ha).mp hr1
        linarith
      · have h2 := (lt_div_iff₀ (by linarith : 0 < -A 1 0)).mp hr2
        linarith

private lemma exists_eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), f τ < f 0 := by
  have hlim : Tendsto (fun τ : ℝ => (f τ - f 0) / τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
    refine h.congr' ?_
    filter_upwards with τ
    rw [slope_def_field, sub_zero]
  have hneg : ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), (f τ - f 0) / τ < 0 :=
    hlim.eventually (gt_mem_nhds hd)
  filter_upwards [hneg, self_mem_nhdsWithin] with τ hτ hτpos
  have hτ0 : (0 : ℝ) < τ := hτpos
  rcases div_neg_iff.mp hτ with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

private lemma strictMono_first_of_pos_jac {G : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ G) (hpos : ∀ z, 0 < jacobianMatrix G z 0 0) (y : ℝ) :
    StrictMono (fun x => (G (x, y)).1) := by
  apply strictMono_of_deriv_pos
  intro x
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have h2 := (hasFDerivAt_jacobianMatrix (hdiff (x, y))).comp_hasDerivAt x h1
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := G (x, y))).comp_hasDerivAt x h2
  have h4 : HasDerivAt (fun t => (G (t, y)).1) (jacobianMatrix G (x, y) 0 0) x :=
    h3.congr_deriv (by simp)
  rw [h4.deriv]
  exact hpos (x, y)

private lemma strictMono_second_of_pos_jac {G : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ G) (hpos : ∀ z, 0 < jacobianMatrix G z 1 1) (x : ℝ) :
    StrictMono (fun y => (G (x, y)).2) := by
  apply strictMono_of_deriv_pos
  intro y
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have h2 := (hasFDerivAt_jacobianMatrix (hdiff (x, y))).comp_hasDerivAt y h1
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := G (x, y))).comp_hasDerivAt y h2
  have h4 : HasDerivAt (fun t => (G (x, t)).2) (jacobianMatrix G (x, y) 1 1) y :=
    h3.congr_deriv (by simp)
  rw [h4.deriv]
  exact hpos (x, y)

private lemma pMatrix_no_ordered_contra {G : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ G) (hP : ∀ z, IsPMatrix (jacobianMatrix G z))
    {p q : ℝ × ℝ} (hne : p ≠ q) (hx : p.1 ≤ q.1) (hy : p.2 ≤ q.2)
    (hg1 : (G q).1 ≤ (G p).1) (hg2 : (G q).2 ≤ (G p).2) : False := by
  have hG_cont : Continuous G := hdiff.continuous
  have hx_lt : p.1 < q.1 := by
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact hlt
    · have hy_lt : p.2 < q.2 := lt_of_le_of_ne hy fun hy_eq => hne (Prod.ext heq hy_eq)
      have hqeq : (p.1, q.2) = q := Prod.ext heq rfl
      have hmono : (G p).2 < (G q).2 := by
        have h := strictMono_second_of_pos_jac hdiff (fun z => (hP z).2.1) p.1 hy_lt
        simpa only [Prod.mk.eta, hqeq] using h
      linarith
  have hy_lt : p.2 < q.2 := by
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact hlt
    · have hqeq : (q.1, p.2) = q := Prod.ext rfl heq
      have hmono : (G p).1 < (G q).1 := by
        have h := strictMono_first_of_pos_jac hdiff (fun z => (hP z).1) p.2 hx_lt
        simpa only [Prod.mk.eta, hqeq] using h
      linarith
  let box : Set (ℝ × ℝ) := Set.Icc p.1 q.1 ×ˢ Set.Icc p.2 q.2
  let E : Set (ℝ × ℝ) := {z ∈ box | (G z).1 ≤ (G p).1 ∧ (G z).2 ≤ (G p).2}
  -- Step 1a: `p` is isolated in `E`
  let A := jacobianMatrix G p
  let S : Set (ℝ × ℝ) := {v : ℝ × ℝ | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 = 1}
  have hS_compact : IsCompact S := by
    have hsub : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      intro v hv
      exact ⟨⟨hv.1, by linarith [hv.2.1, hv.2.2]⟩, ⟨hv.2.1, by linarith [hv.1, hv.2.2]⟩⟩
    have hclosed : IsClosed S := by
      have h1 : IsClosed {v : ℝ × ℝ | 0 ≤ v.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {v : ℝ × ℝ | 0 ≤ v.2} := isClosed_le continuous_const continuous_snd
      have h3 : IsClosed {v : ℝ × ℝ | v.1 + v.2 = 1} :=
        isClosed_eq (continuous_fst.add continuous_snd) continuous_const
      exact h1.inter (h2.inter h3)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hS_nonempty : S.Nonempty := ⟨(1, 0), by simp [S]⟩
  let φ : ℝ × ℝ → ℝ := fun v => max (A 0 0 * v.1 + A 0 1 * v.2) (A 1 0 * v.1 + A 1 1 * v.2)
  have hφ_cont : Continuous φ :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hφ_cont.continuousOn
  set δ₀ : ℝ := φ v₀
  have hδ₀_pos : 0 < δ₀ := by
    have hnz : v₀.1 ≠ 0 ∨ v₀.2 ≠ 0 := by
      by_contra h
      push Not at h
      linarith [hv₀S.2.2]
    exact isPMatrix_max_pos (hP p) hv₀S.1 hv₀S.2.1 hnz
  have hlo := (hasFDerivAt_jacobianMatrix (hdiff p)).isLittleO
  have hev := (Asymptotics.isLittleO_iff.mp hlo) (by positivity : (0 : ℝ) < δ₀ / 4)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε_ball⟩ := hev
  have hp_isolated : ∀ z ∈ E, dist z p < ε → z = p := by
    intro z hz hdist
    by_contra hne_p
    have hh : 0 ≤ z.1 - p.1 := by linarith [hz.1.1.1]
    have hk : 0 ≤ z.2 - p.2 := by linarith [hz.1.2.1]
    have hsum_pos : 0 < (z.1 - p.1) + (z.2 - p.2) := by
      rcases lt_or_eq_of_le hh with h1 | h1
      · linarith
      · rcases lt_or_eq_of_le hk with h2 | h2
        · linarith
        · exact absurd (Prod.ext (by linarith) (by linarith)) hne_p
    set s := (z.1 - p.1) + (z.2 - p.2)
    have hvS : ((z.1 - p.1) / s, (z.2 - p.2) / s) ∈ S := by
      refine ⟨div_nonneg hh (le_of_lt hsum_pos), div_nonneg hk (le_of_lt hsum_pos), ?_⟩
      show (z.1 - p.1) / s + (z.2 - p.2) / s = 1
      rw [← add_div]
      exact div_self (ne_of_gt hsum_pos)
    have hmin := hv₀_min hvS
    have hlin_lb : δ₀ * s ≤
        max (A 0 0 * (z.1 - p.1) + A 0 1 * (z.2 - p.2))
            (A 1 0 * (z.1 - p.1) + A 1 1 * (z.2 - p.2)) := by
      have hscale : φ ((z.1 - p.1) / s, (z.2 - p.2) / s) * s =
          max (A 0 0 * (z.1 - p.1) + A 0 1 * (z.2 - p.2))
              (A 1 0 * (z.1 - p.1) + A 1 1 * (z.2 - p.2)) := by
        simp only [φ]
        rw [max_mul_of_nonneg _ _ (le_of_lt hsum_pos)]
        congr 1 <;> field_simp [ne_of_gt hsum_pos]
      rw [← hscale]
      exact mul_le_mul_of_nonneg_right hmin (le_of_lt hsum_pos)
    have hrem := hε_ball hdist
    have hnorm_zp : ‖z - p‖ ≤ s := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [Prod.fst_sub, Prod.snd_sub, abs_of_nonneg hh, abs_of_nonneg hk, max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hrem_le : ‖G z - G p - matCLM A (z - p)‖ ≤ (δ₀ / 4) * s :=
      le_trans hrem (mul_le_mul_of_nonneg_left hnorm_zp (by positivity))
    have hrem1 : |(G z).1 - (G p).1 - (A 0 0 * (z.1 - p.1) + A 0 1 * (z.2 - p.2))| ≤
        (δ₀ / 4) * s := by
      have h1 : ‖(G z - G p - matCLM A (z - p)).1‖ ≤ ‖G z - G p - matCLM A (z - p)‖ :=
        le_max_left _ _
      simp only [Prod.fst_sub, matCLM_apply, Real.norm_eq_abs] at h1
      exact le_trans h1 hrem_le
    have hrem2 : |(G z).2 - (G p).2 - (A 1 0 * (z.1 - p.1) + A 1 1 * (z.2 - p.2))| ≤
        (δ₀ / 4) * s := by
      have h2 : ‖(G z - G p - matCLM A (z - p)).2‖ ≤ ‖G z - G p - matCLM A (z - p)‖ :=
        le_max_right _ _
      simp only [Prod.snd_sub, matCLM_apply, Real.norm_eq_abs] at h2
      exact le_trans h2 hrem_le
    have hcontra1 : A 0 0 * (z.1 - p.1) + A 0 1 * (z.2 - p.2) ≤ (δ₀ / 4) * s := by
      linarith [(abs_le.mp hrem1).1, hz.2.1]
    have hcontra2 : A 1 0 * (z.1 - p.1) + A 1 1 * (z.2 - p.2) ≤ (δ₀ / 4) * s := by
      linarith [(abs_le.mp hrem2).1, hz.2.2]
    have hmax_le : max (A 0 0 * (z.1 - p.1) + A 0 1 * (z.2 - p.2))
        (A 1 0 * (z.1 - p.1) + A 1 1 * (z.2 - p.2)) ≤ (δ₀ / 4) * s :=
      max_le hcontra1 hcontra2
    nlinarith
  -- Step 1b: Minimize `z.1 + z.2` on `E' = E \ {p}`
  let E' : Set (ℝ × ℝ) := E ∩ {z | ε ≤ dist z p}
  have hE'_eq : ∀ z, z ∈ E' ↔ z ∈ E ∧ z ≠ p := by
    intro z
    constructor
    · intro ⟨hzE, hdist⟩
      refine ⟨hzE, fun heq => ?_⟩
      have hd : ε ≤ dist z p := hdist
      rw [heq, dist_self] at hd
      linarith
    · intro ⟨hzE, hne_p⟩
      refine ⟨hzE, ?_⟩
      exact not_lt.mp fun hlt => hne_p (hp_isolated z hzE hlt)
  have hE'_compact : IsCompact E' := by
    have hE_closed : IsClosed E := by
      have hbox : IsClosed box := isClosed_Icc.prod isClosed_Icc
      have h1 : IsClosed {z : ℝ × ℝ | (G z).1 ≤ (G p).1} :=
        isClosed_le (continuous_fst.comp hG_cont) continuous_const
      have h2 : IsClosed {z : ℝ × ℝ | (G z).2 ≤ (G p).2} :=
        isClosed_le (continuous_snd.comp hG_cont) continuous_const
      exact hbox.inter (h1.inter h2)
    have hdist_closed : IsClosed {z : ℝ × ℝ | ε ≤ dist z p} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hE_closed.inter hdist_closed) (fun z hz => hz.1.1)
  have hq_E' : q ∈ E' := (hE'_eq q).mpr ⟨⟨⟨⟨hx, le_rfl⟩, ⟨hy, le_rfl⟩⟩, hg1, hg2⟩, Ne.symm hne⟩
  obtain ⟨z, hzE', hz_min⟩ := hE'_compact.exists_isMinOn ⟨q, hq_E'⟩
    (continuous_fst.add continuous_snd).continuousOn
  have ⟨hzE, hz_ne_p⟩ := (hE'_eq z).mp hzE'
  have hz1_gt : p.1 < z.1 := by
    rcases lt_or_eq_of_le hzE.1.1.1 with hlt | heq
    · exact hlt
    · have hy_gt : p.2 < z.2 := lt_of_le_of_ne hzE.1.2.1 fun hy_eq =>
        hz_ne_p (Prod.ext heq.symm hy_eq.symm)
      have hzeq : (p.1, z.2) = z := Prod.ext heq rfl
      have hmono : (G p).2 < (G z).2 := by
        have h := strictMono_second_of_pos_jac hdiff (fun w => (hP w).2.1) p.1 hy_gt
        simpa only [Prod.mk.eta, hzeq] using h
      linarith [hzE.2.2]
  have hz2_gt : p.2 < z.2 := by
    rcases lt_or_eq_of_le hzE.1.2.1 with hlt | heq
    · exact hlt
    · have hzeq : (z.1, p.2) = z := Prod.ext rfl heq
      have hmono : (G p).1 < (G z).1 := by
        have h := strictMono_first_of_pos_jac hdiff (fun w => (hP w).1) p.2 hz1_gt
        simpa only [Prod.mk.eta, hzeq] using h
      linarith [hzE.2.1]
  -- Helper: any direction `(h, k) ≥ 0` with `h + k > 0` moving into `E` for small `τ > 0`
  -- contradicts minimality of `z.1 + z.2` on `E'`.
  have hno_ray : ∀ h k : ℝ, 0 ≤ h → 0 ≤ k → 0 < h + k →
      (∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0),
        (G (z.1 - τ * h, z.2 - τ * k)).1 ≤ (G p).1 ∧
        (G (z.1 - τ * h, z.2 - τ * k)).2 ≤ (G p).2) → False := by
    intro h k hh hk hsum hevG
    have hev1 : ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), p.1 < z.1 - τ * h := by
      have ht : Tendsto (fun τ : ℝ => z.1 - τ * h) (nhdsWithin 0 (Set.Ioi 0)) (nhds z.1) := by
        have hc : Continuous (fun τ : ℝ => z.1 - τ * h) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht.eventually (lt_mem_nhds hz1_gt)
    have hev2 : ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), p.2 < z.2 - τ * k := by
      have ht : Tendsto (fun τ : ℝ => z.2 - τ * k) (nhdsWithin 0 (Set.Ioi 0)) (nhds z.2) := by
        have hc : Continuous (fun τ : ℝ => z.2 - τ * k) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht.eventually (lt_mem_nhds hz2_gt)
    have hall := hevG.and (hev1.and (hev2.and self_mem_nhdsWithin))
    obtain ⟨τ, ⟨hg1τ, hg2τ⟩, hτ1, hτ2, hτpos⟩ := hall.exists
    set w : ℝ × ℝ := (z.1 - τ * h, z.2 - τ * k)
    have hw_box : w ∈ box := by
      refine ⟨⟨le_of_lt hτ1, ?_⟩, ⟨le_of_lt hτ2, ?_⟩⟩
      · have : 0 ≤ τ * h := mul_nonneg (le_of_lt hτpos) hh
        linarith [hzE.1.1.2]
      · have : 0 ≤ τ * k := mul_nonneg (le_of_lt hτpos) hk
        linarith [hzE.1.2.2]
    have hw_ne_p : w ≠ p := fun heq => by
      have : w.1 = p.1 := congr_arg Prod.fst heq
      linarith
    have hwE' : w ∈ E' := (hE'_eq w).mpr ⟨⟨hw_box, hg1τ, hg2τ⟩, hw_ne_p⟩
    have hmin := hz_min hwE'
    change z.1 + z.2 ≤ w.1 + w.2 at hmin
    have hdec : w.1 + w.2 = z.1 + z.2 - τ * (h + k) := by simp only [w]; ring
    have : 0 < τ * (h + k) := mul_pos hτpos hsum
    linarith
  -- Step 1c: Four boundary cases at `z`
  have ray_deriv : ∀ h k : ℝ,
      HasDerivAt (fun τ : ℝ => (G (z.1 - τ * h, z.2 - τ * k)).1)
        (-(jacobianMatrix G z 0 0 * h + jacobianMatrix G z 0 1 * k)) 0 ∧
      HasDerivAt (fun τ : ℝ => (G (z.1 - τ * h, z.2 - τ * k)).2)
        (-(jacobianMatrix G z 1 0 * h + jacobianMatrix G z 1 1 * k)) 0 := by
    intro h k
    have hγ : HasDerivAt (fun τ : ℝ => (z.1 - τ * h, z.2 - τ * k)) (-h, -k) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · exact ((hasDerivAt_const (0 : ℝ) z.1).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).mul_const h)).congr_deriv (by ring)
      · exact ((hasDerivAt_const (0 : ℝ) z.2).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).mul_const k)).congr_deriv (by ring)
    have hc := (hasFDerivAt_jacobianMatrix (hdiff z)).comp_hasDerivAt_of_eq 0 hγ (by simp)
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := G (z.1 - 0 * h, z.2 - 0 * k))).comp_hasDerivAt 0 hc
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := G (z.1 - 0 * h, z.2 - 0 * k))).comp_hasDerivAt 0 hc
    constructor
    · refine h1.congr_deriv ?_
      simp only [matCLM_apply, ContinuousLinearMap.coe_fst']
      ring
    · refine h2.congr_deriv ?_
      simp only [matCLM_apply, ContinuousLinearMap.coe_snd']
      ring
  have ray_cont1 : ∀ h k : ℝ, (G z).1 < (G p).1 →
      ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), (G (z.1 - τ * h, z.2 - τ * k)).1 ≤ (G p).1 := by
    intro h k hlt
    have ht : Tendsto (fun τ : ℝ => (G (z.1 - τ * h, z.2 - τ * k)).1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (G z).1) := by
      have hcont : Continuous (fun τ : ℝ => (G (z.1 - τ * h, z.2 - τ * k)).1) :=
        continuous_fst.comp (hG_cont.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
          (continuous_const.sub (continuous_id.mul continuous_const))))
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ h => le_of_lt h
  have ray_cont2 : ∀ h k : ℝ, (G z).2 < (G p).2 →
      ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0), (G (z.1 - τ * h, z.2 - τ * k)).2 ≤ (G p).2 := by
    intro h k hlt
    have ht : Tendsto (fun τ : ℝ => (G (z.1 - τ * h, z.2 - τ * k)).2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (G z).2) := by
      have hcont : Continuous (fun τ : ℝ => (G (z.1 - τ * h, z.2 - τ * k)).2) :=
        continuous_snd.comp (hG_cont.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
          (continuous_const.sub (continuous_id.mul continuous_const))))
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ h => le_of_lt h
  rcases lt_or_eq_of_le hzE.2.1 with hlt1 | heq1
  · rcases lt_or_eq_of_le hzE.2.2 with hlt2 | heq2
    · exact hno_ray 1 0 zero_le_one le_rfl (by norm_num)
        ((ray_cont1 1 0 hlt1).and (ray_cont2 1 0 hlt2))
    · have hd2 : -(jacobianMatrix G z 1 0 * 0 + jacobianMatrix G z 1 1 * 1) < 0 := by
        linarith [(hP z).2.1]
      have hev2 := (exists_eventually_lt_of_hasDerivAt_neg (ray_deriv 0 1).2 hd2).mono
        fun τ h => by simp only [zero_mul, sub_zero, heq2] at h; exact le_of_lt h
      exact hno_ray 0 1 le_rfl zero_le_one (by norm_num)
        ((ray_cont1 0 1 hlt1).and hev2)
  · rcases lt_or_eq_of_le hzE.2.2 with hlt2 | heq2
    · have hd1 : -(jacobianMatrix G z 0 0 * 1 + jacobianMatrix G z 0 1 * 0) < 0 := by
        linarith [(hP z).1]
      have hev1 := (exists_eventually_lt_of_hasDerivAt_neg (ray_deriv 1 0).1 hd1).mono
        fun τ h => by simp only [zero_mul, sub_zero, heq1] at h; exact le_of_lt h
      exact hno_ray 1 0 zero_le_one le_rfl (by norm_num)
        (hev1.and (ray_cont2 1 0 hlt2))
    · obtain ⟨h, k, hh, hk, hd1_pos, hd2_pos⟩ := isPMatrix_exists_pos_dir (hP z)
      have hev1 := (exists_eventually_lt_of_hasDerivAt_neg (ray_deriv h k).1 (by linarith)).mono
        fun τ hlt => by simp only [zero_mul, sub_zero, heq1] at hlt; exact le_of_lt hlt
      have hev2 := (exists_eventually_lt_of_hasDerivAt_neg (ray_deriv h k).2 (by linarith)).mono
        fun τ hlt => by simp only [zero_mul, sub_zero, heq2] at hlt; exact le_of_lt hlt
      exact hno_ray h k (le_of_lt hh) (le_of_lt hk) (by linarith) (hev1.and hev2)

/-- Step 1 of Theorem 3 (Planar P-matrix sign-preservation lemma): if `G : ℝ² → ℝ²` is
differentiable and `DG(z)` is a P-matrix everywhere, then for every `p ≠ q`, at least one
coordinate satisfies `(q_i - p_i)(G_i(q) - G_i(p)) > 0`. -/
theorem pMatrix_sign_preservation {G : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ G) (hP : ∀ z, IsPMatrix (jacobianMatrix G z))
    {p q : ℝ × ℝ} (hne : p ≠ q) :
    0 < (q.1 - p.1) * ((G q).1 - (G p).1) ∨ 0 < (q.2 - p.2) * ((G q).2 - (G p).2) := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  -- Handle axis-aligned pairs directly by strict monotonicity along each coordinate
  by_cases hx_eq : p.1 = q.1
  · have hy_ne : p.2 ≠ q.2 := fun hy => hne (Prod.ext hx_eq hy)
    have hmono := strictMono_second_of_pos_jac hdiff (fun z => (hP z).2.1) p.1
    have hqeq : (p.1, q.2) = q := Prod.ext hx_eq rfl
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · have := hmono hlt; simp only [Prod.mk.eta, hqeq] at this; nlinarith
    · have := hmono hgt; simp only [Prod.mk.eta, hqeq] at this; nlinarith
  by_cases hy_eq : p.2 = q.2
  · have hmono := strictMono_first_of_pos_jac hdiff (fun z => (hP z).1) p.2
    have hqeq : (q.1, p.2) = q := Prod.ext rfl hy_eq
    rcases lt_or_gt_of_ne hx_eq with hlt | hgt
    · have := hmono hlt; simp only [Prod.mk.eta, hqeq] at this; nlinarith
    · have := hmono hgt; simp only [Prod.mk.eta, hqeq] at this; nlinarith
  let s₁ : ℝ := if p.1 < q.1 then 1 else -1
  let s₂ : ℝ := if p.2 < q.2 then 1 else -1
  have hs₁_sq : s₁ * s₁ = 1 := by simp only [s₁]; split_ifs <;> norm_num
  have hs₂_sq : s₂ * s₂ = 1 := by simp only [s₂]; split_ifs <;> norm_num
  let G' : ℝ × ℝ → ℝ × ℝ := fun z => (s₁ * (G (s₁ * z.1, s₂ * z.2)).1, s₂ * (G (s₁ * z.1, s₂ * z.2)).2)
  have hG'_fderiv : ∀ z : ℝ × ℝ,
      let w := (s₁ * z.1, s₂ * z.2)
      let A := jacobianMatrix G w
      HasFDerivAt G' (matCLM !![A 0 0, s₁ * s₂ * A 0 1; s₁ * s₂ * A 1 0, A 1 1]) z := by
    intro z
    set A := jacobianMatrix G (s₁ * z.1, s₂ * z.2)
    have hw : HasFDerivAt (fun u : ℝ × ℝ => (s₁ * u.1, s₂ * u.2))
        ((s₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul s₁).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul s₂)
    have hG := hasFDerivAt_jacobianMatrix (hdiff (s₁ * z.1, s₂ * z.2))
    have hG1 : HasFDerivAt (fun y => (G y).1)
        (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s₁ * z.1, s₂ * z.2) := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := G (s₁ * z.1, s₂ * z.2))).comp _ hG).congr_fderiv ?_
      rw [matCLM, ContinuousLinearMap.fst_comp_prod]
    have hG2 : HasFDerivAt (fun y => (G y).2)
        (A 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s₁ * z.1, s₂ * z.2) := by
      refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := G (s₁ * z.1, s₂ * z.2))).comp _ hG).congr_fderiv ?_
      rw [matCLM, ContinuousLinearMap.snd_comp_prod]
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => s₁ * (G (s₁ * y.1, s₂ * y.2)).1)
        (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (s₁ * s₂ * A 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((hG1.comp z hw).const_mul s₁).congr_fderiv ?_
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.fst_comp_prod,
        ContinuousLinearMap.snd_comp_prod]
      have e : s₁ • (A 0 0 • s₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          A 0 1 • s₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (s₁ * s₁ * A 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (s₁ * s₂ * A 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by module
      rw [e, hs₁_sq, one_mul]
    have h2 : HasFDerivAt (fun y : ℝ × ℝ => s₂ * (G (s₁ * y.1, s₂ * y.2)).2)
        ((s₁ * s₂ * A 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((hG2.comp z hw).const_mul s₂).congr_fderiv ?_
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.fst_comp_prod,
        ContinuousLinearMap.snd_comp_prod]
      have e : s₂ • (A 1 0 • s₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          A 1 1 • s₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (s₁ * s₂ * A 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (s₂ * s₂ * A 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by module
      rw [e, hs₂_sq, one_mul]
    exact h1.prodMk h2
  have hG'_diff : Differentiable ℝ G' := fun z => (hG'_fderiv z).differentiableAt
  have hG'_P : ∀ z, IsPMatrix (jacobianMatrix G' z) := by
    intro z
    rw [jacobianMatrix_eq_of_hasFDerivAt (hG'_fderiv z)]
    have hPw := hP (s₁ * z.1, s₂ * z.2)
    refine ⟨hPw.1, hPw.2.1, ?_⟩
    show 0 < jacobianMatrix G (s₁ * z.1, s₂ * z.2) 0 0 * jacobianMatrix G (s₁ * z.1, s₂ * z.2) 1 1 -
      s₁ * s₂ * jacobianMatrix G (s₁ * z.1, s₂ * z.2) 0 1 *
        (s₁ * s₂ * jacobianMatrix G (s₁ * z.1, s₂ * z.2) 1 0)
    have hsq : (s₁ * s₂) * (s₁ * s₂) = 1 := by
      calc (s₁ * s₂) * (s₁ * s₂) = (s₁ * s₁) * (s₂ * s₂) := by ring
      _ = 1 := by rw [hs₁_sq, hs₂_sq, mul_one]
    have hdet : jacobianMatrix G (s₁ * z.1, s₂ * z.2) 0 0 *
        jacobianMatrix G (s₁ * z.1, s₂ * z.2) 1 1 -
        s₁ * s₂ * jacobianMatrix G (s₁ * z.1, s₂ * z.2) 0 1 *
        (s₁ * s₂ * jacobianMatrix G (s₁ * z.1, s₂ * z.2) 1 0) =
        jacobianMatrix G (s₁ * z.1, s₂ * z.2) 0 0 *
        jacobianMatrix G (s₁ * z.1, s₂ * z.2) 1 1 -
        ((s₁ * s₂) * (s₁ * s₂)) *
        (jacobianMatrix G (s₁ * z.1, s₂ * z.2) 0 1 *
          jacobianMatrix G (s₁ * z.1, s₂ * z.2) 1 0) := by ring
    rw [hdet, hsq, one_mul]
    exact hPw.2.2
  let p' : ℝ × ℝ := (s₁ * p.1, s₂ * p.2)
  let q' : ℝ × ℝ := (s₁ * q.1, s₂ * q.2)
  have hne' : p' ≠ q' := by
    intro heq
    apply hne
    have h1eq : s₁ * p.1 = s₁ * q.1 := congr_arg Prod.fst heq
    have h2eq : s₂ * p.2 = s₂ * q.2 := congr_arg Prod.snd heq
    ext
    · calc p.1 = (s₁ * s₁) * p.1 := by rw [hs₁_sq, one_mul]
      _ = s₁ * (s₁ * p.1) := by ring
      _ = s₁ * (s₁ * q.1) := by rw [h1eq]
      _ = (s₁ * s₁) * q.1 := by ring
      _ = q.1 := by rw [hs₁_sq, one_mul]
    · calc p.2 = (s₂ * s₂) * p.2 := by rw [hs₂_sq, one_mul]
      _ = s₂ * (s₂ * p.2) := by ring
      _ = s₂ * (s₂ * q.2) := by rw [h2eq]
      _ = (s₂ * s₂) * q.2 := by ring
      _ = q.2 := by rw [hs₂_sq, one_mul]
  have hx' : p'.1 ≤ q'.1 := by
    simp only [p', q', s₁]
    split_ifs with hlt
    · linarith
    · have : q.1 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx_eq)
      linarith
  have hy' : p'.2 ≤ q'.2 := by
    simp only [p', q', s₂]
    split_ifs with hlt
    · linarith
    · have : q.2 < p.2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hy_eq)
      linarith
  have hGp' : G' p' = (s₁ * (G p).1, s₂ * (G p).2) := by
    simp only [G', p']
    have h1p : s₁ * (s₁ * p.1) = p.1 := by rw [← mul_assoc, hs₁_sq, one_mul]
    have h2p : s₂ * (s₂ * p.2) = p.2 := by rw [← mul_assoc, hs₂_sq, one_mul]
    rw [h1p, h2p]
  have hGq' : G' q' = (s₁ * (G q).1, s₂ * (G q).2) := by
    simp only [G', q']
    have h1q : s₁ * (s₁ * q.1) = q.1 := by rw [← mul_assoc, hs₁_sq, one_mul]
    have h2q : s₂ * (s₂ * q.2) = q.2 := by rw [← mul_assoc, hs₂_sq, one_mul]
    rw [h1q, h2q]
  have hg1' : (G' q').1 ≤ (G' p').1 := by
    rw [hGp', hGq']
    simp only [s₁]
    split_ifs with hlt
    · nlinarith
    · have : q.1 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx_eq)
      nlinarith
  have hg2' : (G' q').2 ≤ (G' p').2 := by
    rw [hGp', hGq']
    simp only [s₂]
    split_ifs with hlt
    · nlinarith
    · have : q.2 < p.2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hy_eq)
      nlinarith
  exact pMatrix_no_ordered_contra hG'_diff hG'_P hne' hx' hy' hg1' hg2'

/-- Theorem 3(1): Under LaSalle's Condition `C₂` (`ρ(|DF(p)|) < 1` everywhere), every pair of
distinct points contracts strictly in at least one coordinate. -/
theorem lasalle_C2_coord_contraction {F : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ F)
    (hC2 : ∀ z, specRadNonneg (absMat (jacobianMatrix F z)) < 1)
    {p q : ℝ × ℝ} (hne : p ≠ q) :
    |(F p).1 - (F q).1| < |p.1 - q.1| ∨ |(F p).2 - (F q).2| < |p.2 - q.2| := by
  let s₁ : ℝ := if 0 ≤ (q.1 - p.1) * ((F q).1 - (F p).1) then 1 else -1
  let s₂ : ℝ := if 0 ≤ (q.2 - p.2) * ((F q).2 - (F p).2) then 1 else -1
  have hs₁_abs : |s₁| = 1 := by simp only [s₁]; split_ifs <;> norm_num
  have hs₂_abs : |s₂| = 1 := by simp only [s₂]; split_ifs <;> norm_num
  have hs₁_eq : s₁ * (q.1 - p.1) * ((F q).1 - (F p).1) = |q.1 - p.1| * |(F q).1 - (F p).1| := by
    rw [← abs_mul]
    simp only [s₁]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h]
      ring
  have hs₂_eq : s₂ * (q.2 - p.2) * ((F q).2 - (F p).2) = |q.2 - p.2| * |(F q).2 - (F p).2| := by
    rw [← abs_mul]
    simp only [s₂]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h]
      ring
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 - s₁ * (F z).1, z.2 - s₂ * (F z).2)
  have hG_fderiv : ∀ z : ℝ × ℝ,
      let A := jacobianMatrix F z
      HasFDerivAt G (matCLM !![1 - s₁ * A 0 0, -(s₁ * A 0 1); -(s₂ * A 1 0), 1 - s₂ * A 1 1]) z := by
    intro z
    have hF := hasFDerivAt_jacobianMatrix (hdiff z)
    have hF1 : HasFDerivAt (fun y => (F y).1)
        (jacobianMatrix F z 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          jacobianMatrix F z 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := F z)).comp z hF).congr_fderiv ?_
      rw [matCLM, ContinuousLinearMap.fst_comp_prod]
    have hF2 : HasFDerivAt (fun y => (F y).2)
        (jacobianMatrix F z 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          jacobianMatrix F z 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := F z)).comp z hF).congr_fderiv ?_
      rw [matCLM, ContinuousLinearMap.snd_comp_prod]
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1 - s₁ * (F y).1)
        ((1 - s₁ * jacobianMatrix F z 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(s₁ * jacobianMatrix F z 0 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fun_sub (hF1.const_mul s₁)).congr_fderiv ?_
      module
    have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2 - s₂ * (F y).2)
        ((-(s₂ * jacobianMatrix F z 1 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - s₂ * jacobianMatrix F z 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fun_sub (hF2.const_mul s₂)).congr_fderiv ?_
      module
    exact h1.prodMk h2
  have hG_diff : Differentiable ℝ G := fun z => (hG_fderiv z).differentiableAt
  have hG_P : ∀ z, IsPMatrix (jacobianMatrix G z) := by
    intro z
    rw [jacobianMatrix_eq_of_hasFDerivAt (hG_fderiv z)]
    have hlt := (specRadNonneg_lt_iff (absMat_nonneg _) one_pos).mp (hC2 z)
    simp only [absMat_apply] at hlt
    rcases hlt with ⟨ha, hd, hbc⟩
    set A := jacobianMatrix F z
    have hsa : |s₁ * A 0 0| = |A 0 0| := by rw [abs_mul, hs₁_abs, one_mul]
    have hsd : |s₂ * A 1 1| = |A 1 1| := by rw [abs_mul, hs₂_abs, one_mul]
    have hsbc : |s₁ * A 0 1 * (s₂ * A 1 0)| = |A 0 1| * |A 1 0| := by
      rw [abs_mul, abs_mul, abs_mul, hs₁_abs, hs₂_abs, one_mul, one_mul]
    have h1a : 1 - |A 0 0| ≤ 1 - s₁ * A 0 0 := by linarith [le_abs_self (s₁ * A 0 0)]
    have h1d : 1 - |A 1 1| ≤ 1 - s₂ * A 1 1 := by linarith [le_abs_self (s₂ * A 1 1)]
    have hprod := mul_le_mul h1a h1d (by linarith) (by linarith)
    have hbc_le : s₁ * A 0 1 * (s₂ * A 1 0) ≤ |A 0 1| * |A 1 0| := by
      rw [← hsbc]; exact le_abs_self _
    show 0 < 1 - s₁ * A 0 0 ∧ 0 < 1 - s₂ * A 1 1 ∧
      0 < (1 - s₁ * A 0 0) * (1 - s₂ * A 1 1) - (-(s₁ * A 0 1)) * (-(s₂ * A 1 0))
    refine ⟨by linarith, by linarith, ?_⟩
    linarith
  rcases pMatrix_sign_preservation hG_diff hG_P hne with h1 | h2
  · left
    have hrew : (q.1 - p.1) * ((G q).1 - (G p).1) =
        |q.1 - p.1| * (|q.1 - p.1| - |(F q).1 - (F p).1|) := by
      simp only [G]
      have hsq : (q.1 - p.1) * (q.1 - p.1) = |q.1 - p.1| * |q.1 - p.1| := by
        rw [← sq, ← sq, sq_abs]
      calc (q.1 - p.1) * ((q.1 - s₁ * (F q).1) - (p.1 - s₁ * (F p).1))
        _ = (q.1 - p.1) * (q.1 - p.1) - s₁ * (q.1 - p.1) * ((F q).1 - (F p).1) := by ring
        _ = |q.1 - p.1| * |q.1 - p.1| - |q.1 - p.1| * |(F q).1 - (F p).1| := by rw [hsq, hs₁_eq]
        _ = |q.1 - p.1| * (|q.1 - p.1| - |(F q).1 - (F p).1|) := by ring
    rw [hrew] at h1
    have hpos : 0 < |q.1 - p.1| - |(F q).1 - (F p).1| := by
      rcases mul_pos_iff.mp h1 with ⟨_, h⟩ | ⟨hneg, _⟩
      · exact h
      · exact absurd hneg (not_lt_of_ge (abs_nonneg _))
    rw [abs_sub_comm (F p).1, abs_sub_comm p.1]
    linarith
  · right
    have hrew : (q.2 - p.2) * ((G q).2 - (G p).2) =
        |q.2 - p.2| * (|q.2 - p.2| - |(F q).2 - (F p).2|) := by
      simp only [G]
      have hsq : (q.2 - p.2) * (q.2 - p.2) = |q.2 - p.2| * |q.2 - p.2| := by
        rw [← sq, ← sq, sq_abs]
      calc (q.2 - p.2) * ((q.2 - s₂ * (F q).2) - (p.2 - s₂ * (F p).2))
        _ = (q.2 - p.2) * (q.2 - p.2) - s₂ * (q.2 - p.2) * ((F q).2 - (F p).2) := by ring
        _ = |q.2 - p.2| * |q.2 - p.2| - |q.2 - p.2| * |(F q).2 - (F p).2| := by rw [hsq, hs₂_eq]
        _ = |q.2 - p.2| * (|q.2 - p.2| - |(F q).2 - (F p).2|) := by ring
    rw [hrew] at h2
    have hpos : 0 < |q.2 - p.2| - |(F q).2 - (F p).2| := by
      rcases mul_pos_iff.mp h2 with ⟨_, h⟩ | ⟨hneg, _⟩
      · exact h
      · exact absurd hneg (not_lt_of_ge (abs_nonneg _))
    rw [abs_sub_comm (F p).2, abs_sub_comm p.2]
    linarith

/-- Theorem 3(2): Under LaSalle's Condition `C₂` in `ℝ²`, `F` has at most one fixed point. -/
theorem lasalle_C2_at_most_one_fixed_point {F : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ F)
    (hC2 : ∀ z, specRadNonneg (absMat (jacobianMatrix F z)) < 1)
    {p q : ℝ × ℝ} (hp : F p = p) (hq : F q = q) : p = q := by
  by_contra hne
  rcases lasalle_C2_coord_contraction hdiff hC2 hne with h1 | h2
  · rw [hp, hq] at h1; exact lt_irrefl _ h1
  · rw [hp, hq] at h2; exact lt_irrefl _ h2

/-- Theorem 3(3a): Under LaSalle's Condition `C₂` in `ℝ²`, `F` has NO `2`-periodic orbit. -/
theorem lasalle_C2_no_period_two {F : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ F)
    (hC2 : ∀ z, specRadNonneg (absMat (jacobianMatrix F z)) < 1)
    {p q : ℝ × ℝ} (hp : F p = q) (hq : F q = p) : p = q := by
  by_contra hne
  rcases lasalle_C2_coord_contraction hdiff hC2 hne with h1 | h2
  · rw [hp, hq, abs_sub_comm q.1 p.1] at h1; exact lt_irrefl _ h1
  · rw [hp, hq, abs_sub_comm q.2 p.2] at h2; exact lt_irrefl _ h2

/-- Theorem 3(3b): Under LaSalle's Condition `C₂` in `ℝ²`, `F` has NO `90°`-symmetric
`4`-periodic orbit `(r, 0) ↦ (0, s) ↦ (-r, 0) ↦ (0, -s)`. -/
theorem lasalle_C2_no_symmetric_period_four {F : ℝ × ℝ → ℝ × ℝ}
    (hdiff : Differentiable ℝ F)
    (hC2 : ∀ z, specRadNonneg (absMat (jacobianMatrix F z)) < 1)
    {r s : ℝ} (hr : r ≠ 0) (_hs : s ≠ 0)
    (h1 : F (r, 0) = (0, s)) (h2 : F (0, s) = (-r, 0)) : False := by
  have hne : ((r, 0) : ℝ × ℝ) ≠ (0, s) := fun h => hr (congr_arg Prod.fst h)
  rcases lasalle_C2_coord_contraction hdiff hC2 hne with hc1 | hc2
  · rw [h1, h2] at hc1
    simp only [sub_neg_eq_add, zero_add, sub_zero] at hc1
    exact lt_irrefl _ hc1
  · rw [h1, h2] at hc2
    simp only [sub_zero, zero_sub, abs_neg] at hc2
    exact lt_irrefl _ hc2

end GasullLaSallePlanarGAS
