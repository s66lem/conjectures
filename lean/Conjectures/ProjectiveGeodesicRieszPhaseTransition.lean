import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Geodesic Riesz Energy Phase Transition on Compact Projective Spaces

This file formalizes the exact determination of the geodesic Riesz energy phase transition
for every compact projective space `FP^d` (`F in {R, C, H}` with `d >= 2`, and `OP^2`).

## Main definitions

* `ProjectiveGeodesicRieszPhaseTransition.jacobiPoly`: Jacobi polynomial `P_n^{(α,β)}(t)`.
* `ProjectiveGeodesicRieszPhaseTransition.rieszKernel`: Geodesic Riesz kernel `K_s(θ)`.
* `ProjectiveGeodesicRieszPhaseTransition.jacobiCoeff`: Unnormalized Jacobi-Fourier coefficient
  `c_n(α, β, f)` defined via Mathlib's Bochner `MeasureTheory.integral`.
* `ProjectiveGeodesicRieszPhaseTransition.ProjSpace`: All compact projective spaces `FP^d`.

## Main theorems

* `ProjectiveGeodesicRieszPhaseTransition.jacobiPoly_orthogonal`: Orthogonality of Jacobi
  polynomials against `(1 - t)^α (1 + t)^β` on `(-1, 1)`.
* `ProjectiveGeodesicRieszPhaseTransition.odd_coeff_pos`: Unconditional odd-degree positivity.
* `ProjectiveGeodesicRieszPhaseTransition.suff_coeff_pos`: Strict positivity on `[s_c, 2α + 2)`.
* `ProjectiveGeodesicRieszPhaseTransition.nec_coeff_neg`: Eventually negative even-degree
  coefficients for every `s ∈ (-1, s_c)`.
* `ProjectiveGeodesicRieszPhaseTransition.projective_riesz_phase_transition`: Unified threshold
  theorem for all compact projective spaces `FP^d` and Bilyk-Grabner Table 1 resolution.
-/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology Nat BigOperators

namespace ProjectiveGeodesicRieszPhaseTransition

/-! ### Section 1: Exact Public Definitions -/

/-- Falling factorial `x (x - 1) ... (x - k + 1)`. -/
def fallingFact (x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (x - (j : ℝ))

/-- Rising factorial (Pochhammer symbol) `x (x + 1) ... (x + k - 1)`. -/
def risingFact (x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (x + (j : ℝ))

/-- Generalized binomial coefficient `x (x - 1) ... (x - k + 1) / k!`. -/
def genBinom (x : ℝ) (k : ℕ) : ℝ :=
  fallingFact x k / (k.factorial : ℝ)

/-- Jacobi polynomial `P_n^{(α,β)}(t)` via its explicit hypergeometric/binomial expansion. -/
def jacobiPoly (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k *
      ((1 - t) / 2) ^ k * ((1 + t) / 2) ^ (n - k)

/-- Geodesic Riesz kernel `K_s(θ) = sgn(s) θ^(-s)` for `s ≠ 0` and `-log θ` for `s = 0`. -/
def rieszKernel (s θ : ℝ) : ℝ :=
  if s = 0 then -Real.log θ else if 0 < s then θ ^ (-s) else -(θ ^ (-s))

/-- Unnormalized degree-`n` Jacobi-Fourier coefficient of a radial kernel `f(θ)` on `(-1, 1)`
under `t = cos(2θ)`, defined directly with Mathlib's Bochner `MeasureTheory.integral`. -/
def jacobiCoeff (α β : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioo (-1 : ℝ) 1,
    f (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β

/-- Compact projective spaces `RP^d`, `CP^d`, `HP^d` (`d ≥ 2`), and the Cayley plane `OP^2`. -/
inductive ProjSpace where
  | RP (d : ℕ) (hd : 2 ≤ d)
  | CP (d : ℕ) (hd : 2 ≤ d)
  | HP (d : ℕ) (hd : 2 ≤ d)
  | OP2
  deriving DecidableEq

/-- Real dimension `m ∈ {1, 2, 4, 8}` of the base division algebra `F`. -/
def ProjSpace.baseDim : ProjSpace → ℕ
  | .RP _ _ => 1
  | .CP _ _ => 2
  | .HP _ _ => 4
  | .OP2 => 8

/-- Projective dimension `d ≥ 2` of `FP^d`. -/
def ProjSpace.projDim : ProjSpace → ℕ
  | .RP d _ => d
  | .CP d _ => d
  | .HP d _ => d
  | .OP2 => 2

/-- Real manifold dimension `D = m * d`. -/
def ProjSpace.realDim (X : ProjSpace) : ℕ :=
  X.baseDim * X.projDim

/-- Jacobi parameter `α = D / 2 - 1`. -/
def ProjSpace.alpha (X : ProjSpace) : ℝ :=
  (X.realDim : ℝ) / 2 - 1

/-- Jacobi parameter `β = m / 2 - 1`. -/
def ProjSpace.beta (X : ProjSpace) : ℝ :=
  (X.baseDim : ℝ) / 2 - 1

/-- Critical Riesz exponent `s_c = (D - m) / 2 - 1 = α - β - 1`. -/
def ProjSpace.sc (X : ProjSpace) : ℝ :=
  ((X.realDim : ℝ) - (X.baseDim : ℝ)) / 2 - 1

lemma ProjSpace.sc_eq (X : ProjSpace) : X.sc = X.alpha - X.beta - 1 := by
  unfold ProjSpace.sc ProjSpace.alpha ProjSpace.beta
  ring

lemma ProjSpace.two_alpha_add_two (X : ProjSpace) : 2 * X.alpha + 2 = (X.realDim : ℝ) := by
  unfold ProjSpace.alpha
  ring

lemma ProjSpace.beta_ge_neg_half (X : ProjSpace) : -(1 / 2 : ℝ) ≤ X.beta := by
  cases X <;> simp [ProjSpace.beta, ProjSpace.baseDim] <;> norm_num

lemma ProjSpace.alpha_nonneg (X : ProjSpace) : 0 ≤ X.alpha := by
  cases X with
  | RP d hd =>
    simp only [ProjSpace.alpha, ProjSpace.realDim, ProjSpace.baseDim, ProjSpace.projDim, one_mul]
    have hd' : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  | CP d hd =>
    simp only [ProjSpace.alpha, ProjSpace.realDim, ProjSpace.baseDim, ProjSpace.projDim]
    have hd' : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    push_cast; linarith
  | HP d hd =>
    simp only [ProjSpace.alpha, ProjSpace.realDim, ProjSpace.baseDim, ProjSpace.projDim]
    have hd' : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    push_cast; linarith
  | OP2 =>
    simp [ProjSpace.alpha, ProjSpace.realDim, ProjSpace.baseDim, ProjSpace.projDim]
    norm_num

/-! ### Section 2: Combinatorial Identities, Beta Integrals, and Exact Jacobi Coefficients -/

private lemma fallingFact_zero (x : ℝ) : fallingFact x 0 = 1 := by
  simp [fallingFact]

private lemma fallingFact_succ (x : ℝ) (k : ℕ) :
    fallingFact x (k + 1) = fallingFact x k * (x - k) := by
  simp [fallingFact, Finset.prod_range_succ]

private lemma risingFact_zero (x : ℝ) : risingFact x 0 = 1 := by
  simp [risingFact]

private lemma risingFact_succ (x : ℝ) (k : ℕ) :
    risingFact x (k + 1) = risingFact x k * (x + k) := by
  simp [risingFact, Finset.prod_range_succ]

private lemma genBinom_zero (x : ℝ) : genBinom x 0 = 1 := by
  simp [genBinom, fallingFact]

private lemma genBinom_succ (x : ℝ) (k : ℕ) :
    genBinom x (k + 1) = genBinom x k * (x - k) / ((k : ℝ) + 1) := by
  unfold genBinom
  rw [fallingFact_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma neg_one_pow_mul_risingFact (x : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * risingFact x k = fallingFact (-x) k := by
  induction k with
  | zero => simp [risingFact, fallingFact]
  | succ k ih =>
    rw [pow_succ, risingFact_succ, fallingFact_succ]
    calc
      (-1 : ℝ) ^ k * (-1) * (risingFact x k * (x + k))
        = ((-1 : ℝ) ^ k * risingFact x k) * (-x - k) := by ring
      _ = fallingFact (-x) k * (-x - k) := by rw [ih]

private lemma fallingFact_sub_eq_risingFact (μ : ℝ) (n : ℕ) :
    fallingFact ((n : ℝ) - μ - 1) n = risingFact (-μ) n := by
  unfold fallingFact risingFact
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hcast : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
    have h1 : j ≤ n - 1 := Nat.le_sub_one_of_lt hjn
    have h2 : 1 ≤ n := Nat.one_le_of_lt hjn
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
  rw [hcast]
  ring

private lemma risingFact_neg_nat_eq_zero {k n : ℕ} (hkn : k < n) :
    risingFact (-(k : ℝ)) n = 0 := by
  unfold risingFact
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hkn) (by ring)

private lemma risingFact_neg_nat_of_ge {ℓ n : ℕ} (h : n ≤ ℓ) :
    risingFact (-(ℓ : ℝ)) n =
      (-1 : ℝ) ^ n * ((ℓ.factorial : ℝ) / ((ℓ - n).factorial : ℝ)) := by
  induction n with
  | zero =>
    simp [risingFact, div_self (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero ℓ))]
  | succ n ih =>
    have hn : n ≤ ℓ := Nat.le_of_succ_le h
    have hsub : ℓ - n = (ℓ - (n + 1)) + 1 := by omega
    rw [risingFact_succ, ih hn, pow_succ]
    have hfac : ((ℓ - n).factorial : ℝ) = ((ℓ - (n + 1) : ℕ) + 1 : ℝ) * ((ℓ - (n + 1)).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ]
      push_cast
      ring
    have hcast : ((ℓ - (n + 1) : ℕ) + 1 : ℝ) = (ℓ : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub h]
      push_cast
      ring
    rw [hfac, hcast]
    have hne : (ℓ : ℝ) - (n : ℝ) ≠ 0 := by
      have hlt' : (n : ℝ) < (ℓ : ℝ) := Nat.cast_lt.mpr h
      linarith
    have hfac_ne : ((ℓ - (n + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

private lemma fallingFact_mul_Gamma (x : ℝ) (k : ℕ) (hx : ∀ j < k, x - (j : ℝ) > 0) :
    fallingFact x k * Real.Gamma (x - k + 1) = Real.Gamma (x + 1) := by
  induction k with
  | zero => simp [fallingFact]
  | succ k ih =>
    have hk : ∀ j < k, x - (j : ℝ) > 0 := fun j hj => hx j (Nat.lt_succ_of_lt hj)
    have hpos : x - (k : ℝ) > 0 := hx k (Nat.lt_succ_self k)
    rw [fallingFact_succ, Nat.cast_succ]
    have heq : x - ((k : ℝ) + 1) + 1 = x - (k : ℝ) := by ring
    rw [heq, mul_assoc, ← Real.Gamma_add_one hpos.ne']
    exact ih hk

private lemma risingFact_mul_Gamma (x : ℝ) (k : ℕ) (hx : 0 < x) :
    risingFact x k * Real.Gamma x = Real.Gamma (x + k) := by
  induction k with
  | zero => simp [risingFact]
  | succ k ih =>
    rw [risingFact_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity)]
    calc
      risingFact x k * (x + k) * Real.Gamma x
        = (x + k) * (risingFact x k * Real.Gamma x) := by ring
      _ = (x + k) * Real.Gamma (x + k) := by rw [ih]

private lemma risingFact_eq_Gamma_div {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (k : ℕ) :
    risingFact x k = Real.Gamma (x + k) / Real.Gamma x := by
  induction k with
  | zero =>
    simp [risingFact, div_self (Real.Gamma_ne_zero hx)]
  | succ k ih =>
    have hxk : x + (k : ℝ) ≠ 0 := fun h0 => hx k (by linarith)
    rw [risingFact_succ, ih, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxk]
    ring

private lemma risingFact_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < risingFact x k := by
  unfold risingFact
  exact Finset.prod_pos fun j _ => by positivity

private lemma risingFact_half_eq_Gamma (k : ℕ) :
    risingFact (1 / 2 : ℝ) k = Real.Gamma ((k : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
  have h1 := risingFact_mul_Gamma (1 / 2 : ℝ) k (by norm_num)
  rw [Real.Gamma_one_half_eq, add_comm] at h1
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  exact eq_div_of_mul_eq hsq h1

private lemma factorial_two_mul_eq (k : ℕ) :
    ((2 * k).factorial : ℝ) = (4 : ℝ) ^ k * (k.factorial : ℝ) * risingFact (1 / 2 : ℝ) k := by
  induction k with
  | zero => simp [risingFact]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, risingFact_succ]
    push_cast
    ring

/-- Chu-Vandermonde identity for generalized binomial coefficients over `ℝ`. -/
private lemma sum_genBinom_mul (a b : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), genBinom a (n - k) * genBinom b k = genBinom (a + b) n := by
  induction n with
  | zero => simp [genBinom_zero]
  | succ n ih =>
    have hmul : ((n : ℝ) + 1) * genBinom (a + b) (n + 1) =
        ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 2), genBinom a (n + 1 - k) * genBinom b k := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hlhs : ((n : ℝ) + 1) * genBinom (a + b) (n + 1) =
          (a + b - n) * genBinom (a + b) n := by
        rw [genBinom_succ]; field_simp
      rw [hlhs, ← ih, Finset.mul_sum]
      have hsplit : ∑ k ∈ Finset.range (n + 1), (a + b - n) * (genBinom a (n - k) * genBinom b k) =
          (∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) + 1 : ℝ) * genBinom a (n - k + 1) * genBinom b k) +
          (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * genBinom a (n - k) * genBinom b (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : ((n - k : ℕ) + 1 : ℝ) * genBinom a (n - k + 1) =
            genBinom a (n - k) * (a - ((n - k : ℕ) : ℝ)) := by
          rw [genBinom_succ]; field_simp
        have h2 : ((k : ℝ) + 1) * genBinom b (k + 1) = genBinom b k * (b - (k : ℝ)) := by
          rw [genBinom_succ]; field_simp
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
        calc
          (a + b - n) * (genBinom a (n - k) * genBinom b k)
            = genBinom a (n - k) * (a - ((n : ℝ) - (k : ℝ))) * genBinom b k +
              genBinom a (n - k) * (genBinom b k * (b - (k : ℝ))) := by ring
          _ = genBinom a (n - k) * (a - ((n - k : ℕ) : ℝ)) * genBinom b k +
              genBinom a (n - k) * (((k : ℝ) + 1) * genBinom b (k + 1)) := by rw [← hcast, ← h2]
          _ = ((n - k : ℕ) + 1 : ℝ) * genBinom a (n - k + 1) * genBinom b k +
              ((k : ℝ) + 1) * genBinom a (n - k) * genBinom b (k + 1) := by rw [← h1]; ring
      rw [hsplit]
      have hsum1 : ∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) + 1 : ℝ) * genBinom a (n - k + 1) * genBinom b k =
          ∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : ℝ) * (genBinom a (n + 1 - k) * genBinom b k) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have heq : n + 1 - k = n - k + 1 := by omega
        rw [heq]; push_cast; ring
      have hsum2 : ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * genBinom a (n - k) * genBinom b (k + 1) =
          ∑ k ∈ Finset.range (n + 2), (k : ℝ) * (genBinom a (n + 1 - k) * genBinom b k) := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have heq : n + 1 - (k + 1) = n - k := by omega
        rw [heq]; push_cast; ring
      rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : ((n + 1 - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) + 1 := by
        rw [Nat.cast_sub hkn]; push_cast; ring
      calc
        ((n + 1 - k : ℕ) : ℝ) * (genBinom a (n + 1 - k) * genBinom b k) +
            (k : ℝ) * (genBinom a (n + 1 - k) * genBinom b k)
          = (((n + 1 - k : ℕ) : ℝ) + (k : ℝ)) * (genBinom a (n + 1 - k) * genBinom b k) := by ring
        _ = ((n : ℝ) + 1) * (genBinom a (n + 1 - k) * genBinom b k) := by rw [hcast]
    exact mul_left_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0) hmul.symm

/-- Reflection symmetry `P_n^{(α,β)}(-t) = (-1)^n P_n^{(β,α)}(t)`. -/
lemma jacobiPoly_neg (α β : ℝ) (n : ℕ) (t : ℝ) :
    jacobiPoly α β n (-t) = (-1 : ℝ) ^ n * jacobiPoly β α n t := by
  unfold jacobiPoly
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [h1, h2]
  have hsign : (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
    have hpow : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ (n - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by rw [hpow]
  rw [hsign]
  have ha : (1 - -t) / 2 = (1 + t) / 2 := by ring
  have hb : (1 + -t) / 2 = (1 - t) / 2 := by ring
  rw [ha, hb]
  ring

private lemma continuous_jacobiPoly (α β : ℝ) (n : ℕ) : Continuous (jacobiPoly α β n) := by
  unfold jacobiPoly
  fun_prop

private lemma exists_bound_jacobiPoly (α β : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (-1 : ℝ) 1, |jacobiPoly α β n t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_jacobiPoly α β n).continuousOn
  refine ⟨max M 1, by positivity, fun t ht => ?_⟩
  exact (hM t ht).trans (le_max_left M 1)

private lemma continuousOn_jacobi_weight (α β : ℝ) :
    ContinuousOn (fun t : ℝ => (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) := by
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_of_forall_continuousAt fun t ht =>
      (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
        (Or.inl (by dsimp; linarith [ht.2]))
  · exact continuousOn_of_forall_continuousAt fun t ht =>
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by dsimp; linarith [ht.1]))

/-- Real Beta integral on `(0, 1)`. -/
private lemma integrableOn_rpow_Ioo_zero_one {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntegrableOn (fun x : ℝ => x ^ u * (1 - x) ^ v) (Ioo (0 : ℝ) 1) := by
  have hconv := Complex.betaIntegral_convergent (u := ((u + 1 : ℝ) : ℂ)) (v := ((v + 1 : ℝ) : ℂ))
    (by simp; linarith) (by simp; linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
  have hre : IntegrableOn (fun x : ℝ => (((x : ℂ) ^ (((u + 1 : ℝ) : ℂ) - 1) *
      (1 - (x : ℂ)) ^ (((v + 1 : ℝ) : ℂ) - 1)).re)) (Ioo (0 : ℝ) 1) := hconv.re
  refine hre.congr_fun (fun x hx => ?_) measurableSet_Ioo
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have h1 : ((x : ℂ) ^ (((u + 1 : ℝ) : ℂ) - 1)) = ((x ^ u : ℝ) : ℂ) := by
    have : (((u + 1 : ℝ) : ℂ) - 1) = (u : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_cpow hx0]
  have h2 : ((1 - (x : ℂ)) ^ (((v + 1 : ℝ) : ℂ) - 1)) = (((1 - x) ^ v : ℝ) : ℂ) := by
    have : (((v + 1 : ℝ) : ℂ) - 1) = (v : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
  dsimp only
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_Ioo_zero_one_rpow {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ u * (1 - x) ^ v =
      Real.Gamma (u + 1) * Real.Gamma (v + 1) / Real.Gamma (u + v + 2) := by
  have hu' : 0 < ((u + 1 : ℝ) : ℂ).re := by simp; linarith
  have hv' : 0 < ((v + 1 : ℝ) : ℂ).re := by simp; linarith
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((u + 1 : ℝ) : ℂ) ((v + 1 : ℝ) : ℂ) hu' hv'
  have hadd : ((u + 1 : ℝ) : ℂ) + ((v + 1 : ℝ) : ℂ) = ((u + v + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hadd, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div] at hbeta
  have hre := congr_arg Complex.re hbeta
  simp only [Complex.ofReal_re] at hre
  rw [← hre, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hconv := Complex.betaIntegral_convergent hu' hv'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
  have hcomm := Complex.reCLM.integral_comp_comm hconv
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have h1 : ((x : ℂ) ^ (((u + 1 : ℝ) : ℂ) - 1)) = ((x ^ u : ℝ) : ℂ) := by
    have : (((u + 1 : ℝ) : ℂ) - 1) = (u : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_cpow hx0]
  have h2 : ((1 - (x : ℂ)) ^ (((v + 1 : ℝ) : ℂ) - 1)) = (((1 - x) ^ v : ℝ) : ℂ) := by
    have : (((v + 1 : ℝ) : ℂ) - 1) = (v : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real Beta integral on `(-1, 1)` via `t = 2x - 1`. -/
private lemma integrableOn_rpow_Ioo_neg_one_one {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ u * (1 + t) ^ v) (Ioo (-1 : ℝ) 1) := by
  have himg : (fun x : ℝ => 2 * x - 1) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; constructor <;> linarith
    · intro ⟨ht0, ht1⟩; exact ⟨(t + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => 2 * x - 1) 2 (Ioo 0 1) x :=
    fun x _ => by simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1).hasDerivWithinAt
  rw [← himg]
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo hd
    (fun x _ y _ hxy => by linarith)]
  have hbase : IntegrableOn (fun x : ℝ => (2 : ℝ) * (2 ^ (u + v) * (x ^ v * (1 - x) ^ u)))
      (Ioo (0 : ℝ) 1) :=
    ((integrableOn_rpow_Ioo_zero_one hv hu).const_mul _).const_mul _
  refine IntegrableOn.congr_fun hbase (fun x hx => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have h1 : 1 - (2 * x - 1) = 2 * (1 - x) := by ring
  have h2 : 1 + (2 * x - 1) = 2 * x := by ring
  rw [h1, h2, Real.mul_rpow (by norm_num) hx1, Real.mul_rpow (by norm_num) hx0,
    Real.rpow_add two_pos]
  ring

private lemma integral_Ioo_neg_one_one_rpow {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ u * (1 + t) ^ v =
      (2 : ℝ) ^ (u + v + 1) * (Real.Gamma (u + 1) * Real.Gamma (v + 1) / Real.Gamma (u + v + 2)) := by
  have himg : (fun x : ℝ => 2 * x - 1) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; constructor <;> linarith
    · intro ⟨ht0, ht1⟩; exact ⟨(t + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => 2 * x - 1) 2 (Ioo 0 1) x :=
    fun x _ => by simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1).hasDerivWithinAt
  rw [← himg]
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hd
    (fun x _ y _ hxy => by linarith)]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, (2 : ℝ) • ((1 - (2 * x - 1)) ^ u * (1 + (2 * x - 1)) ^ v) =
      ∫ x in Ioo (0 : ℝ) 1, (2 : ℝ) ^ (u + v + 1) * (x ^ v * (1 - x) ^ u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [smul_eq_mul]
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have h1 : 1 - (2 * x - 1) = 2 * (1 - x) := by ring
    have h2 : 1 + (2 * x - 1) = 2 * x := by ring
    rw [h1, h2, Real.mul_rpow (by norm_num) hx1, Real.mul_rpow (by norm_num) hx0,
      Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
    ring
  rw [hcongr, integral_const_mul, integral_Ioo_zero_one_rpow hv hu]
  have hsum : v + u + 2 = u + v + 2 := by ring
  rw [hsum, mul_comm (Real.Gamma (v + 1))]

/-- Helper: integrability of `g(t) * P_n(t) * (1-t)^α * (1+t)^β` when `|g(t)| ≤ C` and `g` is continuous on `(-1, 1)`. -/
private lemma integrableOn_bounded_mul_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioo (-1 : ℝ) 1)) {C : ℝ} (hC : 0 ≤ C)
    (hg_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, |g t| ≤ C) :
    IntegrableOn (fun t : ℝ => g t * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
      (Ioo (-1 : ℝ) 1) := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_jacobiPoly α β n
  have hdom : IntegrableOn (fun t : ℝ => (C * M) * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
    (integrableOn_rpow_Ioo_neg_one_one hα hβ).const_mul (C * M)
  refine hdom.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (g t * jacobiPoly α β n t) * ((1 - t) ^ α * (1 + t) ^ β))
        (Ioo (-1 : ℝ) 1) :=
      (hg_cont.mul (continuous_jacobiPoly α β n).continuousOn).mul (continuousOn_jacobi_weight α β)
    exact (hc.congr fun t _ => by ring).aestronglyMeasurable measurableSet_Ioo
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h2t : 0 < 1 + t := by linarith [ht.1]
    have hw : 0 ≤ (1 - t) ^ α * (1 + t) ^ β :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg h2t.le _)
    have hnorm : ‖g t * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β‖ =
        (|g t| * |jacobiPoly α β n t|) * ((1 - t) ^ α * (1 + t) ^ β) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (Real.rpow_pos_of_pos h2t _)]
      ring
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hg_bd t ht) (hM t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) hC) hw

/-- Exact Jacobi integral of `(1 - t)^μ` for all `μ > -α - 1`, `α > -1`, `β > -1`. -/
private lemma integral_one_sub_rpow_mul_jacobi {α β μ : ℝ} {n : ℕ}
    (_hα : -1 < α) (hβ : -1 < β) (hμ : -1 < μ + α) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ μ * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      (2 : ℝ) ^ (μ + α + β + 1) * (risingFact (-μ) n / (n.factorial : ℝ)) *
        (Real.Gamma (μ + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          Real.Gamma (μ + α + β + (n : ℝ) + 2)) := by
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn (fun t : ℝ =>
        ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
          (((1 - t) / 2) ^ k * ((1 + t) / 2) ^ (n - k) * (1 - t) ^ μ * (1 - t) ^ α * (1 + t) ^ β))
        (Ioo (-1 : ℝ) 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbase : IntegrableOn (fun t : ℝ =>
        (((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) * ((2 : ℝ) ^ n)⁻¹) *
          ((1 - t) ^ (μ + α + k) * (1 + t) ^ (β + (n - k : ℕ)))) (Ioo (-1 : ℝ) 1) :=
      (integrableOn_rpow_Ioo_neg_one_one (u := μ + α + k) (v := β + (n - k : ℕ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])).const_mul _
    refine IntegrableOn.congr_fun hbase (fun t ht => ?_) measurableSet_Ioo
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h2t : 0 < 1 + t := by linarith [ht.1]
    rw [div_pow, div_pow, Real.rpow_add h1t, Real.rpow_add h1t, Real.rpow_add h2t,
      Real.rpow_natCast, Real.rpow_natCast]
    have h2n : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    calc
      ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
          ((2 : ℝ) ^ n)⁻¹ * ((1 - t) ^ μ * (1 - t) ^ α * (1 - t) ^ k * ((1 + t) ^ β * (1 + t) ^ (n - k)))
        = ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
            ((1 - t) ^ k * (1 + t) ^ (n - k) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (n - k)) *
              (1 - t) ^ μ * (1 - t) ^ α * (1 + t) ^ β) := by rw [h2n]; ring
      _ = _ := by ring
  have hrewrite : ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ μ * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ∫ t in Ioo (-1 : ℝ) 1, ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
          (((1 - t) / 2) ^ k * ((1 + t) / 2) ^ (n - k) * (1 - t) ^ μ * (1 - t) ^ α * (1 + t) ^ β) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    unfold jacobiPoly
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrewrite, integral_finsetSum _ hterm_int]
  have hterm_val : ∀ k ∈ Finset.range (n + 1),
      ∫ t in Ioo (-1 : ℝ) 1,
        ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
          (((1 - t) / 2) ^ k * ((1 + t) / 2) ^ (n - k) * (1 - t) ^ μ * (1 - t) ^ α * (1 + t) ^ β) =
      ((2 : ℝ) ^ (μ + α + β + 1) *
        (Real.Gamma (μ + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          Real.Gamma (μ + α + β + (n : ℝ) + 2))) *
        (genBinom ((n : ℝ) + α) (n - k) * genBinom (-(μ + α + 1)) k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
          (((1 - t) / 2) ^ k * ((1 + t) / 2) ^ (n - k) * (1 - t) ^ μ * (1 - t) ^ α * (1 + t) ^ β) =
        (((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) * ((2 : ℝ) ^ n)⁻¹) *
          ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ (μ + α + k) * (1 + t) ^ (β + (n - k : ℕ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h2t : 0 < 1 + t := by linarith [ht.1]
      rw [div_pow, div_pow, Real.rpow_add h1t, Real.rpow_add h1t, Real.rpow_add h2t,
        Real.rpow_natCast, Real.rpow_natCast]
      have h2n : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      calc
        ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
            ((1 - t) ^ k / 2 ^ k * ((1 + t) ^ (n - k) / 2 ^ (n - k)) * (1 - t) ^ μ * (1 - t) ^ α * (1 + t) ^ β)
          = ((-1 : ℝ) ^ k * genBinom ((n : ℝ) + α) (n - k) * genBinom ((n : ℝ) + β) k) *
              ((2 : ℝ) ^ k * (2 : ℝ) ^ (n - k))⁻¹ *
              ((1 - t) ^ μ * (1 - t) ^ α * (1 - t) ^ k * ((1 + t) ^ β * (1 + t) ^ (n - k))) := by ring
        _ = _ := by rw [h2n]
    rw [hcongr, integral_Ioo_neg_one_one_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])]
    have hcast_nk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    have hexp : μ + α + (k : ℝ) + (β + ((n - k : ℕ) : ℝ)) + 1 = (μ + α + β + 1) + (n : ℝ) := by
      rw [hcast_nk]; ring
    have hexp2 : μ + α + (k : ℝ) + (β + ((n - k : ℕ) : ℝ)) + 2 = μ + α + β + (n : ℝ) + 2 := by
      rw [hcast_nk]; ring
    have hpow2 : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (μ + α + (k : ℝ) + (β + ((n - k : ℕ) : ℝ)) + 1) =
        (2 : ℝ) ^ (μ + α + β + 1) := by
      rw [hexp, Real.rpow_add two_pos, Real.rpow_natCast]
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    have hG1 : Real.Gamma (μ + α + (k : ℝ) + 1) =
        risingFact (μ + α + 1) k * Real.Gamma (μ + α + 1) := by
      have : μ + α + (k : ℝ) + 1 = (μ + α + 1) + (k : ℝ) := by ring
      rw [this, ← risingFact_mul_Gamma (μ + α + 1) k (by linarith)]
    have hG2 : fallingFact ((n : ℝ) + β) k * Real.Gamma (β + ((n - k : ℕ) : ℝ) + 1) =
        Real.Gamma ((n : ℝ) + β + 1) := by
      have : β + ((n - k : ℕ) : ℝ) + 1 = ((n : ℝ) + β) - (k : ℝ) + 1 := by rw [hcast_nk]; ring
      rw [this]
      refine fallingFact_mul_Gamma ((n : ℝ) + β) k fun j hj => ?_
      have hj1 : j + 1 ≤ n := Nat.succ_le_of_lt (lt_of_lt_of_le hj hkn)
      have hj' : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj1
      linarith
    have hneg : (-1 : ℝ) ^ k * risingFact (μ + α + 1) k = fallingFact (-(μ + α + 1)) k :=
      neg_one_pow_mul_risingFact (μ + α + 1) k
    rw [hexp2, hG1]
    unfold genBinom
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hGden : Real.Gamma (μ + α + β + (n : ℝ) + 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    calc
      (-1 : ℝ) ^ k * (fallingFact ((n : ℝ) + α) (n - k) / ((n - k).factorial : ℝ)) *
          (fallingFact ((n : ℝ) + β) k / (k.factorial : ℝ)) * ((2 : ℝ) ^ n)⁻¹ *
          ((2 : ℝ) ^ (μ + α + (k : ℝ) + (β + ((n - k : ℕ) : ℝ)) + 1) *
            (risingFact (μ + α + 1) k * Real.Gamma (μ + α + 1) * Real.Gamma (β + ((n - k : ℕ) : ℝ) + 1) /
              Real.Gamma (μ + α + β + (n : ℝ) + 2)))
        = (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (μ + α + (k : ℝ) + (β + ((n - k : ℕ) : ℝ)) + 1)) *
            (fallingFact ((n : ℝ) + β) k * Real.Gamma (β + ((n - k : ℕ) : ℝ) + 1)) *
            ((-1 : ℝ) ^ k * risingFact (μ + α + 1) k) *
            (fallingFact ((n : ℝ) + α) (n - k) / ((n - k).factorial : ℝ)) *
            Real.Gamma (μ + α + 1) / ((k.factorial : ℝ) * Real.Gamma (μ + α + β + (n : ℝ) + 2)) := by
              field_simp
      _ = (2 : ℝ) ^ (μ + α + β + 1) * Real.Gamma ((n : ℝ) + β + 1) * fallingFact (-(μ + α + 1)) k *
            (fallingFact ((n : ℝ) + α) (n - k) / ((n - k).factorial : ℝ)) *
            Real.Gamma (μ + α + 1) / ((k.factorial : ℝ) * Real.Gamma (μ + α + β + (n : ℝ) + 2)) := by
              rw [hpow2, hG2, hneg]
      _ = _ := by field_simp
  rw [Finset.sum_congr rfl hterm_val, ← Finset.mul_sum, sum_genBinom_mul]
  have harg : (n : ℝ) + α + -(μ + α + 1) = (n : ℝ) - μ - 1 := by ring
  rw [harg, genBinom, fallingFact_sub_eq_risingFact]
  ring

private lemma integral_one_add_rpow_mul_jacobi {α β μ : ℝ} {n : ℕ}
    (hα : -1 < α) (hβ : -1 < β) (hμ : -1 < μ + β) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 + t) ^ μ * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (μ + α + β + 1) * (risingFact (-μ) n / (n.factorial : ℝ)) *
        (Real.Gamma (μ + β + 1) * Real.Gamma ((n : ℝ) + α + 1) /
          Real.Gamma (μ + α + β + (n : ℝ) + 2)) := by
  have himg : (fun t : ℝ => -t) '' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · intro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, by ring⟩
  have hchg : ∫ t in Ioo (-1 : ℝ) 1, (1 + t) ^ μ * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ∫ t in Ioo (-1 : ℝ) 1, (1 + (-t)) ^ μ * jacobiPoly α β n (-t) * (1 - (-t)) ^ α * (1 + (-t)) ^ β := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ hxy => neg_inj.mp hxy)]
    simp
  rw [hchg]
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        (1 + (-t)) ^ μ * jacobiPoly α β n (-t) * (1 - (-t)) ^ α * (1 + (-t)) ^ β =
      (-1 : ℝ) ^ n * ∫ t in Ioo (-1 : ℝ) 1,
        (1 - t) ^ μ * jacobiPoly β α n t * (1 - t) ^ β * (1 + t) ^ α := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [jacobiPoly_neg]
    have h1 : 1 + -t = 1 - t := by ring
    have h2 : 1 - -t = 1 + t := by ring
    rw [h1, h2]
    ring
  rw [hcongr, integral_one_sub_rpow_mul_jacobi hβ hα hμ]
  have hsum1 : μ + β + α + 1 = μ + α + β + 1 := by ring
  have hsum2 : μ + β + α + (n : ℝ) + 2 = μ + α + β + (n : ℝ) + 2 := by ring
  rw [hsum1, hsum2]
  ring

private lemma integral_one_sub_pow_mul_jacobi_eq_zero {α β : ℝ} {k n : ℕ}
    (hα : -1 < α) (hβ : -1 < β) (hkn : k < n) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ k * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β = 0 := by
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ k * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ (k : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [Real.rpow_natCast]
  rw [hcongr, integral_one_sub_rpow_mul_jacobi hα hβ (by linarith [Nat.cast_nonneg (α := ℝ) k]),
    risingFact_neg_nat_eq_zero hkn]
  ring

/-- Orthogonality of `P_n^{(α,β)}` to `P_m^{(α,β)}` for `m ≠ n` against `(1 - t)^α (1 + t)^β`. -/
theorem jacobiPoly_orthogonal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in Ioo (-1 : ℝ) 1,
      jacobiPoly α β m t * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β = 0 := by
  suffices hlt : ∀ {a b : ℕ}, a < b →
      ∫ t in Ioo (-1 : ℝ) 1,
        jacobiPoly α β a t * jacobiPoly α β b t * (1 - t) ^ α * (1 + t) ^ β = 0 by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt h
    · have hcomm : ∫ t in Ioo (-1 : ℝ) 1,
          jacobiPoly α β m t * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
        ∫ t in Ioo (-1 : ℝ) 1,
          jacobiPoly α β n t * jacobiPoly α β m t * (1 - t) ^ α * (1 + t) ^ β :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
      rw [hcomm]
      exact hlt h
  intro a b hab
  let C : ℕ → ℕ → ℝ := fun k j =>
    (-1 : ℝ) ^ k * genBinom ((a : ℝ) + α) (a - k) * genBinom ((a : ℝ) + β) k *
      ((2 : ℝ) ^ a)⁻¹ * (Nat.choose (a - k) j : ℝ) * (2 : ℝ) ^ (a - k - j) * (-1 : ℝ) ^ j
  have hterm : ∀ k ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (a - k + 1),
      IntegrableOn (fun t : ℝ =>
        C k j * ((1 - t) ^ (k + j) * jacobiPoly α β b t * (1 - t) ^ α * (1 + t) ^ β))
        (Ioo (-1 : ℝ) 1) := by
    intro k _ j _
    have hb := integrableOn_bounded_mul_jacobi hα hβ b
      (g := fun t => (1 - t) ^ (k + j)) (by fun_prop) (C := (2 : ℝ) ^ (k + j)) (by positivity)
      (fun t ht => by
        rw [abs_pow, abs_of_pos (sub_pos.mpr ht.2)]
        exact pow_le_pow_left₀ (sub_pos.mpr ht.2).le (by linarith [ht.1]) _)
    exact hb.const_mul (C k j)
  have hrewrite : ∀ t : ℝ, jacobiPoly α β a t * jacobiPoly α β b t * (1 - t) ^ α * (1 + t) ^ β =
      ∑ k ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a - k + 1),
        C k j * ((1 - t) ^ (k + j) * jacobiPoly α β b t * (1 - t) ^ α * (1 + t) ^ β) := by
    intro t
    rw [show jacobiPoly α β a t = ∑ k ∈ Finset.range (a + 1),
      (-1 : ℝ) ^ k * genBinom ((a : ℝ) + α) (a - k) * genBinom ((a : ℝ) + β) k *
        ((1 - t) / 2) ^ k * ((1 + t) / 2) ^ (a - k) from rfl]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2a : (2 : ℝ) ^ k * (2 : ℝ) ^ (a - k) = (2 : ℝ) ^ a := by
      rw [← pow_add, Nat.add_sub_of_le hka]
    have hbin : (1 + t) ^ (a - k) =
        ∑ j ∈ Finset.range (a - k + 1),
          (Nat.choose (a - k) j : ℝ) * (2 : ℝ) ^ (a - k - j) * (-1 : ℝ) ^ j * (1 - t) ^ j := by
      have h1t : 1 + t = (-(1 - t)) + 2 := by ring
      rw [h1t, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [div_pow, div_pow, hbin]
    calc
      (-1 : ℝ) ^ k * genBinom ((a : ℝ) + α) (a - k) * genBinom ((a : ℝ) + β) k *
          ((1 - t) ^ k / 2 ^ k) *
          ((∑ j ∈ Finset.range (a - k + 1),
              (Nat.choose (a - k) j : ℝ) * (2 : ℝ) ^ (a - k - j) * (-1 : ℝ) ^ j * (1 - t) ^ j) /
            2 ^ (a - k)) * jacobiPoly α β b t * (1 - t) ^ α * (1 + t) ^ β
        = (((-1 : ℝ) ^ k * genBinom ((a : ℝ) + α) (a - k) * genBinom ((a : ℝ) + β) k *
              ((2 : ℝ) ^ k * (2 : ℝ) ^ (a - k))⁻¹ * (1 - t) ^ k * jacobiPoly α β b t *
              (1 - t) ^ α * (1 + t) ^ β)) *
            ∑ j ∈ Finset.range (a - k + 1),
              (Nat.choose (a - k) j : ℝ) * (2 : ℝ) ^ (a - k - j) * (-1 : ℝ) ^ j * (1 - t) ^ j := by ring
      _ = ∑ j ∈ Finset.range (a - k + 1),
            C k j * ((1 - t) ^ (k + j) * jacobiPoly α β b t * (1 - t) ^ α * (1 + t) ^ β) := by
            rw [h2a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [C]
            rw [pow_add]
            ring
  rw [setIntegral_congr_fun measurableSet_Ioo fun t _ => hrewrite t]
  rw [integral_finsetSum _ (fun k hk => integrable_finsetSum _ (hterm k hk))]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [integral_finsetSum _ (hterm k hk)]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [integral_const_mul]
  have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hja : j ≤ a - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkj : k + j < b := by omega
  rw [integral_one_sub_pow_mul_jacobi_eq_zero hα hβ hkj, mul_zero]

private lemma jacobiCoeff_const_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) (c : ℝ) :
    jacobiCoeff α β n (fun _ => c) = 0 := by
  unfold jacobiCoeff
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1, c * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      c * ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ (0 : ℕ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
  rw [hcongr, integral_one_sub_pow_mul_jacobi_eq_zero hα hβ hn, mul_zero]

private lemma arccos_div_two_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.arccos t / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have h1 : 0 < Real.arccos t := Real.arccos_pos.mpr ht.2
  have h2 : Real.arccos t < Real.pi := Real.arccos_lt_pi.mpr ht.1
  exact ⟨by linarith, by linarith⟩

private lemma sin_sq_arccos_div_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.sin (Real.arccos t / 2) ^ 2 = (1 - t) / 2 := by
  have hcos : Real.cos (2 * (Real.arccos t / 2)) = t := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos ht.1.le ht.2.le]
  rw [Real.cos_two_mul'] at hcos
  have hsum := Real.sin_sq_add_cos_sq (Real.arccos t / 2)
  linarith

private lemma cos_sq_arccos_div_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.cos (Real.arccos t / 2) ^ 2 = (1 + t) / 2 := by
  have h := Real.sin_sq_add_cos_sq (Real.arccos t / 2)
  rw [sin_sq_arccos_div_two ht] at h
  linarith

private lemma sin_arccos_div_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.sin (Real.arccos t / 2) = Real.sqrt ((1 - t) / 2) := by
  have hmem := arccos_div_two_mem ht
  have hpos : 0 ≤ Real.sin (Real.arccos t / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])).le
  rw [← Real.sqrt_sq hpos, sin_sq_arccos_div_two ht]

private lemma cos_arccos_div_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.cos (Real.arccos t / 2) = Real.sqrt ((1 + t) / 2) := by
  have hmem := arccos_div_two_mem ht
  have hpos : 0 ≤ Real.cos (Real.arccos t / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩).le
  rw [← Real.sqrt_sq hpos, cos_sq_arccos_div_two ht]

private lemma jacobiCoeff_sin_pow_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hℓn : ℓ < n) :
    jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * ℓ)) = 0 := by
  unfold jacobiCoeff
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        Real.sin (Real.arccos t / 2) ^ (2 * ℓ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ((2 : ℝ) ^ ℓ)⁻¹ * ∫ t in Ioo (-1 : ℝ) 1,
        (1 - t) ^ ℓ * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [pow_mul, sin_sq_arccos_div_two ht, div_pow]
    ring
  rw [hcongr, integral_one_sub_pow_mul_jacobi_eq_zero hα hβ hℓn, mul_zero]

private lemma jacobiCoeff_sin_pow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hnℓ : n ≤ ℓ) :
    jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * ℓ)) =
      (-1 : ℝ) ^ n * ((2 : ℝ) ^ (α + β + 1) *
        ((ℓ.factorial : ℝ) / ((n.factorial : ℝ) * ((ℓ - n).factorial : ℝ))) *
        (Real.Gamma (α + ℓ + 1) * Real.Gamma (β + n + 1) /
          Real.Gamma (α + β + ℓ + n + 2))) := by
  unfold jacobiCoeff
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        Real.sin (Real.arccos t / 2) ^ (2 * ℓ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ((2 : ℝ) ^ ℓ)⁻¹ * ∫ t in Ioo (-1 : ℝ) 1,
        (1 - t) ^ (ℓ : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [pow_mul, sin_sq_arccos_div_two ht, div_pow, Real.rpow_natCast]
    ring
  rw [hcongr, integral_one_sub_rpow_mul_jacobi hα hβ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]),
    risingFact_neg_nat_of_ge hnℓ]
  have h2 : ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) + α + β + 1) = (2 : ℝ) ^ (α + β + 1) := by
    have : (ℓ : ℝ) + α + β + 1 = (α + β + 1) + (ℓ : ℝ) := by ring
    rw [this, Real.rpow_add two_pos, Real.rpow_natCast]
    have hne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp
  have hG1 : (ℓ : ℝ) + α + 1 = α + ℓ + 1 := by ring
  have hG2 : (n : ℝ) + β + 1 = β + n + 1 := by ring
  have hG3 : (ℓ : ℝ) + α + β + (n : ℝ) + 2 = α + β + ℓ + n + 2 := by ring
  rw [hG1, hG2, hG3]
  calc
    ((2 : ℝ) ^ ℓ)⁻¹ * ((2 : ℝ) ^ ((ℓ : ℝ) + α + β + 1) *
        ((-1 : ℝ) ^ n * ((ℓ.factorial : ℝ) / ((ℓ - n).factorial : ℝ)) / (n.factorial : ℝ)) *
        (Real.Gamma (α + ℓ + 1) * Real.Gamma (β + n + 1) / Real.Gamma (α + β + ℓ + n + 2)))
      = (-1 : ℝ) ^ n * ((((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) + α + β + 1)) *
          ((ℓ.factorial : ℝ) / ((n.factorial : ℝ) * ((ℓ - n).factorial : ℝ))) *
          (Real.Gamma (α + ℓ + 1) * Real.Gamma (β + n + 1) / Real.Gamma (α + β + ℓ + n + 2))) := by ring
    _ = _ := by rw [h2]

private lemma jacobiCoeff_cos_pow_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hℓn : ℓ < n) :
    jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * ℓ)) = 0 := by
  unfold jacobiCoeff
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        Real.cos (Real.arccos t / 2) ^ (2 * ℓ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ((2 : ℝ) ^ ℓ)⁻¹ * ∫ t in Ioo (-1 : ℝ) 1,
        (1 + t) ^ (ℓ : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [pow_mul, cos_sq_arccos_div_two ht, div_pow, Real.rpow_natCast]
    ring
  rw [hcongr, integral_one_add_rpow_mul_jacobi hα hβ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]),
    risingFact_neg_nat_eq_zero hℓn]
  ring

private lemma jacobiCoeff_cos_pow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hnℓ : n ≤ ℓ) :
    jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * ℓ)) =
      (2 : ℝ) ^ (α + β + 1) *
        ((ℓ.factorial : ℝ) / ((n.factorial : ℝ) * ((ℓ - n).factorial : ℝ))) *
        (Real.Gamma (α + n + 1) * Real.Gamma (β + ℓ + 1) /
          Real.Gamma (α + β + ℓ + n + 2)) := by
  unfold jacobiCoeff
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        Real.cos (Real.arccos t / 2) ^ (2 * ℓ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ((2 : ℝ) ^ ℓ)⁻¹ * ∫ t in Ioo (-1 : ℝ) 1,
        (1 + t) ^ (ℓ : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [pow_mul, cos_sq_arccos_div_two ht, div_pow, Real.rpow_natCast]
    ring
  rw [hcongr, integral_one_add_rpow_mul_jacobi hα hβ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]),
    risingFact_neg_nat_of_ge hnℓ]
  have h2 : ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) + α + β + 1) = (2 : ℝ) ^ (α + β + 1) := by
    have : (ℓ : ℝ) + α + β + 1 = (α + β + 1) + (ℓ : ℝ) := by ring
    rw [this, Real.rpow_add two_pos, Real.rpow_natCast]
    have hne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hG1 : (ℓ : ℝ) + β + 1 = β + ℓ + 1 := by ring
  have hG2 : (n : ℝ) + α + 1 = α + n + 1 := by ring
  have hG3 : (ℓ : ℝ) + α + β + (n : ℝ) + 2 = α + β + ℓ + n + 2 := by ring
  rw [hG1, hG2, hG3]
  calc
    ((2 : ℝ) ^ ℓ)⁻¹ * ((-1 : ℝ) ^ n * (2 : ℝ) ^ ((ℓ : ℝ) + α + β + 1) *
        ((-1 : ℝ) ^ n * ((ℓ.factorial : ℝ) / ((ℓ - n).factorial : ℝ)) / (n.factorial : ℝ)) *
        (Real.Gamma (β + ℓ + 1) * Real.Gamma (α + n + 1) / Real.Gamma (α + β + ℓ + n + 2)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) + α + β + 1)) *
          ((ℓ.factorial : ℝ) / ((n.factorial : ℝ) * ((ℓ - n).factorial : ℝ))) *
          (Real.Gamma (α + n + 1) * Real.Gamma (β + ℓ + 1) / Real.Gamma (α + β + ℓ + n + 2)) := by ring
    _ = _ := by rw [hsq, h2, one_mul]

private lemma jacobiCoeff_cos_pow_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hnℓ : n ≤ ℓ) :
    0 < jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * ℓ)) := by
  rw [jacobiCoeff_cos_pow hα hβ hnℓ]
  have h1 : 0 < (2 : ℝ) ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4 : 0 < ((ℓ - n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h5 : 0 < Real.Gamma (α + n + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h6 : 0 < Real.Gamma (β + ℓ + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have h7 : 0 < Real.Gamma (α + β + ℓ + n + 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ℓ])
  positivity

private lemma jacobiCoeff_sin_pow_abs_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hnℓ : n ≤ ℓ) :
    0 < |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * ℓ))| := by
  rw [jacobiCoeff_sin_pow hα hβ hnℓ]
  have h1 : 0 < (2 : ℝ) ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4 : 0 < ((ℓ - n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h5 : 0 < Real.Gamma (α + ℓ + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have h6 : 0 < Real.Gamma (β + n + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h7 : 0 < Real.Gamma (α + β + ℓ + n + 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ℓ])
  have hpos : 0 < (2 : ℝ) ^ (α + β + 1) *
      ((ℓ.factorial : ℝ) / ((n.factorial : ℝ) * ((ℓ - n).factorial : ℝ))) *
      (Real.Gamma (α + ℓ + 1) * Real.Gamma (β + n + 1) / Real.Gamma (α + β + ℓ + n + 2)) := by positivity
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]
  exact hpos

private lemma jacobiCoeff_sin_pow_eq_sign_mul_abs {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n ℓ : ℕ}
    (hnℓ : n ≤ ℓ) :
    jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * ℓ)) =
      (-1 : ℝ) ^ n * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * ℓ))| := by
  rw [jacobiCoeff_sin_pow hα hβ hnℓ]
  have h1 : 0 < (2 : ℝ) ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4 : 0 < ((ℓ - n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h5 : 0 < Real.Gamma (α + ℓ + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have h6 : 0 < Real.Gamma (β + n + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h7 : 0 < Real.Gamma (α + β + ℓ + n + 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ℓ])
  have hpos : 0 < (2 : ℝ) ^ (α + β + 1) *
      ((ℓ.factorial : ℝ) / ((n.factorial : ℝ) * ((ℓ - n).factorial : ℝ))) *
      (Real.Gamma (α + ℓ + 1) * Real.Gamma (β + n + 1) / Real.Gamma (α + β + ℓ + n + 2)) := by positivity
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]

private lemma risingFact_neg_half {n : ℕ} (hn : 1 ≤ n) :
    risingFact (-(1 / 2 : ℝ)) n = -(Real.Gamma ((n : ℝ) - 1 / 2) / (2 * Real.sqrt Real.pi)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstep : risingFact (-(1 / 2 : ℝ)) (m + 1) = (-(1 / 2 : ℝ)) * risingFact (1 / 2 : ℝ) m := by
    unfold risingFact
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hstep, risingFact_half_eq_Gamma]
  have harg : (m : ℝ) + 1 / 2 = ((m + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; ring
  rw [harg]
  ring

private lemma jacobiCoeff_cos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) :
    jacobiCoeff α β n Real.cos =
      (-1 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (α + β + 1) *
        (Real.Gamma (α + n + 1) * Real.Gamma (β + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) /
          (2 * Real.sqrt Real.pi * (n.factorial : ℝ) * Real.Gamma (α + β + n + 5 / 2)))) := by
  unfold jacobiCoeff
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
        Real.cos (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ∫ t in Ioo (-1 : ℝ) 1,
        (1 + t) ^ (1 / 2 : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [cos_arccos_div_two ht, Real.sqrt_eq_rpow, Real.div_rpow (by linarith [ht.1]) two_pos.le]
    ring
  rw [hcongr, integral_one_add_rpow_mul_jacobi hα hβ (by linarith), risingFact_neg_half hn]
  have h2 : ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ ((1 / 2 : ℝ) + α + β + 1) = (2 : ℝ) ^ (α + β + 1) := by
    have : (1 / 2 : ℝ) + α + β + 1 = (α + β + 1) + (1 / 2 : ℝ) := by ring
    rw [this, Real.rpow_add two_pos]
    have hne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hG1 : (1 / 2 : ℝ) + β + 1 = β + 3 / 2 := by ring
  have hG2 : (n : ℝ) + α + 1 = α + n + 1 := by ring
  have hG3 : (1 / 2 : ℝ) + α + β + (n : ℝ) + 2 = α + β + n + 5 / 2 := by ring
  rw [hG1, hG2, hG3, pow_succ]
  calc
    ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((-1 : ℝ) ^ n * (2 : ℝ) ^ ((1 / 2 : ℝ) + α + β + 1) *
        (-(Real.Gamma ((n : ℝ) - 1 / 2) / (2 * Real.sqrt Real.pi)) / (n.factorial : ℝ)) *
        (Real.Gamma (β + 3 / 2) * Real.Gamma (α + n + 1) / Real.Gamma (α + β + n + 5 / 2)))
      = (-1 : ℝ) ^ n * (-1) * ((((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ ((1 / 2 : ℝ) + α + β + 1)) *
          (Real.Gamma (α + n + 1) * Real.Gamma (β + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) /
            (2 * Real.sqrt Real.pi * (n.factorial : ℝ) * Real.Gamma (α + β + n + 5 / 2)))) := by ring
    _ = _ := by rw [h2]

private lemma jacobiCoeff_cos_abs {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) :
    |jacobiCoeff α β n Real.cos| =
      (2 : ℝ) ^ (α + β + 1) *
        (Real.Gamma (α + n + 1) * Real.Gamma (β + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) /
          (2 * Real.sqrt Real.pi * (n.factorial : ℝ) * Real.Gamma (α + β + n + 5 / 2))) := by
  rw [jacobiCoeff_cos hα hβ hn]
  have h1 : 0 < (2 : ℝ) ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α + n + 1) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : 0 < Real.Gamma (β + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((n : ℝ) - 1 / 2) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact Real.Gamma_pos_of_pos (by linarith)
  have h5 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h6 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h7 : 0 < Real.Gamma (α + β + n + 5 / 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpos : 0 < (2 : ℝ) ^ (α + β + 1) *
      (Real.Gamma (α + n + 1) * Real.Gamma (β + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) /
        (2 * Real.sqrt Real.pi * (n.factorial : ℝ) * Real.Gamma (α + β + n + 5 / 2))) := by positivity
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]

private def chordalKernel (s θ : ℝ) : ℝ :=
  if s = 0 then -Real.log (Real.sin θ)
  else if 0 < s then (Real.sin θ) ^ (-s)
  else -((Real.sin θ) ^ (-s))

private def chiCoeff (s : ℝ) (ℓ : ℕ) : ℝ :=
  if s = 0 then (1 : ℝ) / (2 * (ℓ : ℝ))
  else |risingFact (s / 2) ℓ| / (ℓ.factorial : ℝ)

private def binomHalfAbs (ℓ : ℕ) : ℝ :=
  risingFact (1 / 2 : ℝ) ℓ / ((ℓ.factorial : ℝ) * (2 * (ℓ : ℝ) - 1))

private lemma binomHalfAbs_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < binomHalfAbs ℓ := by
  unfold binomHalfAbs
  have h1 : 0 < risingFact (1 / 2 : ℝ) ℓ := risingFact_pos (by norm_num) ℓ
  have h2 : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have h4 : 0 < 2 * (ℓ : ℝ) - 1 := by linarith
  positivity

private lemma chiCoeff_pos {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < chiCoeff s ℓ := by
  unfold chiCoeff
  split_ifs with hs0
  · have hℓ' : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    positivity
  · have hfac : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hne : risingFact (s / 2) ℓ ≠ 0 := by
      unfold risingFact
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rcases j with _ | j
      · simp [hs0]
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_pos (abs_pos.mpr hne) hfac

private lemma chiCoeff_eq_Gamma {s : ℝ} (hs : -1 < s) (hs0 : s ≠ 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    chiCoeff s ℓ = Real.Gamma ((ℓ : ℝ) + s / 2) / ((ℓ.factorial : ℝ) * |Real.Gamma (s / 2)|) := by
  unfold chiCoeff
  rw [if_neg hs0]
  have hne : ∀ m : ℕ, s / 2 ≠ -(m : ℝ) := by
    intro m hm
    rcases m with _ | m
    · simp at hm; exact hs0 hm
    · push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [risingFact_eq_Gamma_div hne ℓ, abs_div]
  have hpos : 0 < Real.Gamma (s / 2 + (ℓ : ℝ)) := by
    have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    exact Real.Gamma_pos_of_pos (by linarith)
  rw [abs_of_pos hpos, add_comm (s / 2) (ℓ : ℝ), div_div, mul_comm |Real.Gamma (s / 2)|]

private lemma descPochhammer_smeval_eq_fallingFact (x : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval x = fallingFact x k := by
  induction k with
  | zero => simp [fallingFact_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih, fallingFact_succ]
    simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma ring_choose_eq_genBinom (x : ℝ) (k : ℕ) :
    Ring.choose x k = genBinom x k := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_fallingFact, genBinom, div_eq_inv_mul]

private lemma hasSum_one_sub_rpow_neg {a x : ℝ} (hx : |x| < 1) :
    HasSum (fun ℓ : ℕ => (risingFact a ℓ / (ℓ.factorial : ℝ)) * x ^ ℓ) ((1 - x) ^ (-a)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast hx
  have hs := hps.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_div,
    ← Real.rpow_neg (by linarith [(abs_lt.mp hx).2] : 0 ≤ 1 - x)] at hs
  refine hs.congr_fun fun ℓ => ?_
  rw [ring_choose_eq_genBinom, genBinom]
  have hrf : fallingFact (a + (ℓ : ℝ) - 1) ℓ = risingFact a ℓ := by
    have := fallingFact_sub_eq_risingFact (-a) ℓ
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  rw [hrf, mul_comm]

private lemma hasSum_one_sub_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun ℓ : ℕ => binomHalfAbs (ℓ + 1) * x ^ (ℓ + 1)) (1 - Real.sqrt (1 - x)) := by
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have h1 := hasSum_one_sub_rpow_neg (a := -(1 / 2 : ℝ)) habs
  have hsqrt : (1 - x) ^ (-(-(1 / 2 : ℝ))) = Real.sqrt (1 - x) := by
    rw [neg_neg, ← Real.sqrt_eq_rpow]
  rw [hsqrt] at h1
  have hshift := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, risingFact_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, mul_one] at hshift
  have hneg := hshift.neg
  have hsub : -(Real.sqrt (1 - x) - 1) = 1 - Real.sqrt (1 - x) := by ring
  rw [hsub] at hneg
  refine hneg.congr_fun fun ℓ => ?_
  have hr : risingFact (-(1 / 2 : ℝ)) (ℓ + 1) =
      -(risingFact (1 / 2 : ℝ) (ℓ + 1) / (2 * ((ℓ + 1 : ℕ) : ℝ) - 1)) := by
    rw [risingFact_neg_half (Nat.succ_pos ℓ), risingFact_half_eq_Gamma]
    have hG : Real.Gamma (((ℓ + 1 : ℕ) : ℝ) + 1 / 2) =
        (((ℓ + 1 : ℕ) : ℝ) - 1 / 2) * Real.Gamma (((ℓ + 1 : ℕ) : ℝ) - 1 / 2) := by
      have hpos : 0 < ((ℓ + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
      have heq : ((ℓ + 1 : ℕ) : ℝ) + 1 / 2 = (((ℓ + 1 : ℕ) : ℝ) - 1 / 2) + 1 := by ring
      rw [heq, Real.Gamma_add_one hpos.ne']
    rw [hG]
    have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    push_cast at hG ⊢
    rw [show 2 * ((ℓ : ℝ) + 1) - 1 = 2 * (ℓ : ℝ) + 1 by ring,
      show (ℓ : ℝ) + 1 - 1 / 2 = (ℓ : ℝ) + 1 / 2 by ring]
    have hne2 : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
    set G : ℝ := Real.Gamma ((ℓ : ℝ) + 1 / 2)
    field_simp [hsq, hne2]
  rw [hr]
  unfold binomHalfAbs
  have hne1 : (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hne2 : (((ℓ + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private lemma hasSum_binomHalfAbs : HasSum (fun ℓ : ℕ => binomHalfAbs (ℓ + 1)) 1 := by
  have hnonneg : ∀ ℓ : ℕ, 0 ≤ binomHalfAbs (ℓ + 1) := fun ℓ => (binomHalfAbs_pos (Nat.succ_pos ℓ)).le
  have hbdd : ∀ N : ℕ, ∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) ≤ 1 := by
    intro N
    have hlim : Tendsto (fun x : ℝ => ∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) * x ^ (ℓ + 1))
        (𝓝[<] 1) (𝓝 (∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1))) := by
      have hcont : Continuous (fun x : ℝ => ∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) * x ^ (ℓ + 1)) := by
        fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with x hx
    have hs := hasSum_one_sub_sqrt hx.1.le hx.2
    have hle := sum_le_hasSum (Finset.range N)
      (fun ℓ _ => mul_nonneg (hnonneg ℓ) (pow_nonneg hx.1.le _)) hs
    linarith [Real.sqrt_nonneg (1 - x)]
  have hsumm : Summable (fun ℓ : ℕ => binomHalfAbs (ℓ + 1)) :=
    summable_of_sum_range_le hnonneg hbdd
  have hle1 : ∑' ℓ : ℕ, binomHalfAbs (ℓ + 1) ≤ 1 := hsumm.tsum_le_of_sum_range_le hbdd
  have hge1 : 1 ≤ ∑' ℓ : ℕ, binomHalfAbs (ℓ + 1) := by
    have hlim : Tendsto (fun x : ℝ => 1 - Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 1) := by
      have hcont : Continuous (fun x : ℝ => 1 - Real.sqrt (1 - x)) := by fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with x hx
    have hs := hasSum_one_sub_sqrt hx.1.le hx.2
    rw [← hs.tsum_eq]
    exact Summable.tsum_le_tsum (fun ℓ => mul_le_of_le_one_right (hnonneg ℓ) (pow_le_one₀ hx.1.le hx.2.le))
      hs.summable hsumm
  have heq : ∑' ℓ : ℕ, binomHalfAbs (ℓ + 1) = 1 := le_antisymm hle1 hge1
  rw [← heq]
  exact hsumm.hasSum

private lemma hasSum_chordal_series {s θ : ℝ} (hs : -1 < s) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    HasSum (fun ℓ : ℕ => chiCoeff s (ℓ + 1) * Real.cos θ ^ (2 * (ℓ + 1)))
      (chordalKernel s θ - if s = 0 then 0 else if 0 < s then 1 else -1) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos2_lt : Real.cos θ ^ 2 < 1 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_pos hsin_pos]
  have h1sub : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  by_cases hs0 : s = 0
  · subst hs0
    simp only [↓reduceIte, sub_zero, chordalKernel, chiCoeff]
    have habs : |Real.cos θ ^ 2| < 1 := abs_lt.mpr ⟨by nlinarith, hcos2_lt⟩
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (-Real.log (1 - Real.cos θ ^ 2)) = -Real.log (Real.sin θ) := by
      rw [h1sub, Real.log_pow]; push_cast; ring
    rw [hval] at hlog
    refine hlog.congr_fun fun ℓ => ?_
    rw [pow_mul]
    push_cast
    have hne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · have habs : |Real.cos θ ^ 2| < 1 := abs_lt.mpr ⟨by nlinarith, hcos2_lt⟩
    have hbin := hasSum_one_sub_rpow_neg (a := s / 2) habs
    have hpow : (1 - Real.cos θ ^ 2) ^ (-(s / 2)) = (Real.sin θ) ^ (-s) := by
      rw [h1sub, ← Real.rpow_two, ← Real.rpow_mul hsin_pos.le]
      congr 1; ring
    rw [hpow] at hbin
    have hshift := (hasSum_nat_add_iff' 1).mpr hbin
    simp only [Finset.sum_range_one, risingFact_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one] at hshift
    unfold chordalKernel chiCoeff
    simp only [hs0, ↓reduceIte]
    by_cases hpos : 0 < s
    · simp only [hpos, ↓reduceIte]
      refine hshift.congr_fun fun ℓ => ?_
      rw [abs_of_pos (risingFact_pos (by linarith) (ℓ + 1)), pow_mul]
    · simp only [hpos, ↓reduceIte]
      have hneg := hshift.neg
      have hsub : -((Real.sin θ) ^ (-s) - 1) = -(Real.sin θ) ^ (-s) - -1 := by ring
      rw [hsub] at hneg
      refine hneg.congr_fun fun ℓ => ?_
      have hrf_neg : risingFact (s / 2) (ℓ + 1) < 0 := by
        unfold risingFact
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero]
        have htail : 0 < ∏ j ∈ Finset.range ℓ, (s / 2 + ((j + 1 : ℕ) : ℝ)) :=
          Finset.prod_pos fun j _ => by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        have hsneg : s / 2 < 0 := by
          have : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
          linarith
        nlinarith
      rw [abs_of_neg hrf_neg, pow_mul]
      ring

private lemma hasSum_chi_mul_jacobiCoeff_cos_pow {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -1 < β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    HasSum (fun ℓ : ℕ => chiCoeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))))
      (jacobiCoeff α β n (chordalKernel s)) := by
  have hα' : -1 < α := by linarith
  obtain ⟨M, hMpos, hM⟩ := exists_bound_jacobiPoly α β n
  let c0 : ℝ := if s = 0 then 0 else if 0 < s then 1 else -1
  let F : ℕ → ℝ → ℝ := fun N t =>
    (∑ ℓ ∈ Finset.range N, chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
      jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  let limF : ℝ → ℝ := fun t =>
    (chordalKernel s (Real.arccos t / 2) - c0) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  have hbound_int : IntegrableOn (fun t : ℝ =>
      M * (if s = 0 then (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (α - 1 / 2) * (1 + t) ^ β
           else if 0 < s then (2 : ℝ) ^ (s / 2) * (1 - t) ^ (α - s / 2) * (1 + t) ^ β
           else (1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
    split_ifs with hs0 hpos
    · have hb : IntegrableOn (fun t : ℝ => (M * (2 : ℝ) ^ (1 / 2 : ℝ)) * ((1 - t) ^ (α - 1 / 2) * (1 + t) ^ β))
          (Ioo (-1 : ℝ) 1) :=
        (integrableOn_rpow_Ioo_neg_one_one (u := α - 1 / 2) (v := β) (by linarith) hβ).const_mul _
      exact IntegrableOn.congr_fun hb (fun t _ => by ring) measurableSet_Ioo
    · have hb : IntegrableOn (fun t : ℝ => (M * (2 : ℝ) ^ (s / 2)) * ((1 - t) ^ (α - s / 2) * (1 + t) ^ β))
          (Ioo (-1 : ℝ) 1) :=
        (integrableOn_rpow_Ioo_neg_one_one (u := α - s / 2) (v := β) (by linarith) hβ).const_mul _
      exact IntegrableOn.congr_fun hb (fun t _ => by ring) measurableSet_Ioo
    · exact (integrableOn_rpow_Ioo_neg_one_one hα' hβ).const_mul M
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    intro N
    have hc : ContinuousOn (fun t : ℝ =>
        ((∑ ℓ ∈ Finset.range N, chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
          jacobiPoly α β n t) * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (continuous_jacobiPoly α β n).continuousOn)
        (continuousOn_jacobi_weight α β)
      refine continuousOn_finsetSum _ fun ℓ _ => ?_
      have : Continuous (fun t : ℝ => chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))) := by
        fun_prop
      exact this.continuousOn
    exact (hc.congr fun t _ => by dsimp only [F]; ring).aestronglyMeasurable measurableSet_Ioo
  have hF_dom : ∀ N, ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖F N t‖ ≤ M * (if s = 0 then (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (α - 1 / 2) * (1 + t) ^ β
                     else if 0 < s then (2 : ℝ) ^ (s / 2) * (1 - t) ^ (α - s / 2) * (1 + t) ^ β
                     else (1 - t) ^ α * (1 + t) ^ β) := by
    intro N
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have hθ := arccos_div_two_mem ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h2t : 0 < 1 + t := by linarith [ht.1]
    have hsin_pos : 0 < Real.sin (Real.arccos t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsum_nonneg : 0 ≤ ∑ ℓ ∈ Finset.range N,
        chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (chiCoeff_pos hs1 (Nat.succ_pos ℓ)).le (by rw [pow_mul]; positivity)
    have hsum_le : ∑ ℓ ∈ Finset.range N,
        chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) ≤
        chordalKernel s (Real.arccos t / 2) - c0 :=
      sum_le_hasSum (Finset.range N)
        (fun ℓ _ => mul_nonneg (chiCoeff_pos hs1 (Nat.succ_pos ℓ)).le (by rw [pow_mul]; positivity))
        (hasSum_chordal_series hs1 hθ)
    have hch_bound : chordalKernel s (Real.arccos t / 2) - c0 ≤
        if s = 0 then (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))
        else if 0 < s then (2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2))
        else 1 := by
      unfold chordalKernel
      dsimp only [c0]
      split_ifs with hs0 hpos
      · rw [sub_zero]
        have hlog : -Real.log (Real.sin (Real.arccos t / 2)) ≤ (Real.sin (Real.arccos t / 2))⁻¹ := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hsin_pos)
          rw [Real.log_inv] at this
          linarith
        have hsin_inv : (Real.sin (Real.arccos t / 2))⁻¹ =
            (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
          rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, Real.div_rpow h1t.le two_pos.le,
            inv_div, div_eq_mul_inv, ← Real.rpow_neg h1t.le]
        exact hlog.trans_eq hsin_inv
      · have hsin_rpow : (Real.sin (Real.arccos t / 2)) ^ (-s) =
            (2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2)) := by
          rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            Real.div_rpow h1t.le two_pos.le]
          have : (1 / 2 : ℝ) * -s = -(s / 2) := by ring
          rw [this, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
        rw [hsin_rpow]
        linarith
      · have : 0 ≤ (Real.sin (Real.arccos t / 2)) ^ (-s) := Real.rpow_nonneg hsin_pos.le _
        linarith
    have hS_le := hsum_le.trans hch_bound
    have hnorm : ‖F N t‖ =
        (∑ ℓ ∈ Finset.range N, chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
          |jacobiPoly α β n t| * (1 - t) ^ α * (1 + t) ^ β := by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsum_nonneg,
        abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (Real.rpow_pos_of_pos h2t _)]
    rw [hnorm]
    have hjb : |jacobiPoly α β n t| ≤ M := hM t ⟨ht.1.le, ht.2.le⟩
    have hw_pos : 0 ≤ (1 - t) ^ α * (1 + t) ^ β :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg h2t.le _)
    have hprod : (∑ ℓ ∈ Finset.range N, chiCoeff s (ℓ + 1) * Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
        |jacobiPoly α β n t| ≤
        (if s = 0 then (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))
         else if 0 < s then (2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2))
         else 1) * M :=
      mul_le_mul hS_le hjb (abs_nonneg _) (hsum_nonneg.trans hS_le)
    have hmul := mul_le_mul_of_nonneg_right hprod hw_pos
    refine (by ring : _ = _).trans_le (hmul.trans_eq ?_)
    split_ifs with hs0 hpos
    · have : (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ α = (1 - t) ^ (α - 1 / 2) := by
        rw [← Real.rpow_add h1t]; congr 1; ring
      calc
        (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * M * ((1 - t) ^ α * (1 + t) ^ β)
          = M * ((2 : ℝ) ^ (1 / 2 : ℝ) * ((1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ α) * (1 + t) ^ β) := by ring
        _ = _ := by rw [this]
    · have : (1 - t) ^ (-(s / 2)) * (1 - t) ^ α = (1 - t) ^ (α - s / 2) := by
        rw [← Real.rpow_add h1t]; congr 1; ring
      calc
        (2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2)) * M * ((1 - t) ^ α * (1 + t) ^ β)
          = M * ((2 : ℝ) ^ (s / 2) * ((1 - t) ^ (-(s / 2)) * (1 - t) ^ α) * (1 + t) ^ β) := by ring
        _ = _ := by rw [this]
    · ring
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      Tendsto (fun N => F N t) atTop (𝓝 (limF t)) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have hs_ch := (hasSum_chordal_series hs1 (arccos_div_two_mem ht)).tendsto_sum_nat
    exact ((hs_ch.mul_const (jacobiPoly α β n t)).mul_const ((1 - t) ^ α)).mul_const ((1 + t) ^ β)
  have hdct := tendsto_integral_of_dominated_convergence _ hF_meas hbound_int hF_dom hF_lim
  have hF_int : ∀ N, ∫ t in Ioo (-1 : ℝ) 1, F N t =
      ∑ ℓ ∈ Finset.range N, chiCoeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
    intro N
    have hterm_int : ∀ ℓ ∈ Finset.range N,
        IntegrableOn (fun t : ℝ =>
          chiCoeff s (ℓ + 1) * (Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) *
            jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
      intro ℓ _
      have hb := integrableOn_bounded_mul_jacobi hα' hβ n
        (g := fun t => Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))) (by fun_prop)
        (C := 1) zero_le_one (fun t _ => by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
      exact hb.const_mul (chiCoeff s (ℓ + 1))
    have heq : ∫ t in Ioo (-1 : ℝ) 1, F N t =
        ∫ t in Ioo (-1 : ℝ) 1, ∑ ℓ ∈ Finset.range N,
          chiCoeff s (ℓ + 1) * (Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) *
            jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only [F]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [heq, integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [integral_const_mul]
    rfl
  have hlim_eq : ∫ t in Ioo (-1 : ℝ) 1, limF t = jacobiCoeff α β n (chordalKernel s) := by
    have hconst_int : IntegrableOn (fun t : ℝ => c0 * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα' hβ n (g := fun _ => c0) continuousOn_const
        (abs_nonneg c0) (fun _ _ => le_rfl)
    have hlim_int : IntegrableOn limF (Ioo (-1 : ℝ) 1) := by
      refine hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim) ?_
      filter_upwards [hF_lim, ae_all_iff.mpr hF_dom] with t ht hbd
      exact le_of_tendsto ht.norm (Eventually.of_forall hbd)
    have hsum_int : IntegrableOn (fun t : ℝ =>
        chordalKernel s (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        (Ioo (-1 : ℝ) 1) :=
      IntegrableOn.congr_fun (hlim_int.add hconst_int)
        (fun t _ => by dsimp only [limF, Pi.add_apply]; ring) measurableSet_Ioo
    have hsub : ∫ t in Ioo (-1 : ℝ) 1, limF t =
        (∫ t in Ioo (-1 : ℝ) 1,
          chordalKernel s (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) -
        (∫ t in Ioo (-1 : ℝ) 1, c0 * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) := by
      rw [← integral_sub hsum_int hconst_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [limF]; ring
    rw [hsub]
    have hc0 : ∫ t in Ioo (-1 : ℝ) 1, c0 * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β = 0 :=
      jacobiCoeff_const_eq_zero hα' hβ hn c0
    rw [hc0, sub_zero]
    rfl
  rw [hlim_eq] at hdct
  simp_rw [hF_int] at hdct
  have hnonneg : ∀ ℓ : ℕ, 0 ≤ chiCoeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
    intro ℓ
    by_cases h : n ≤ ℓ + 1
    · exact mul_nonneg (chiCoeff_pos hs1 (Nat.succ_pos ℓ)).le (jacobiCoeff_cos_pow_pos hα' hβ h).le
    · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ (not_le.mp h), mul_zero]
  exact hasSum_iff_tendsto_nat_of_nonneg hnonneg _ |>.mpr hdct

private lemma hasSum_binomHalf_mul_jacobiCoeff_sin_pow {α β : ℝ} {n : ℕ}
    (hα : -1 < α) (hβ : -1 < β) (hn : 1 ≤ n) :
    HasSum (fun ℓ : ℕ => binomHalfAbs (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)
      |jacobiCoeff α β n Real.cos| := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_jacobiPoly α β n
  let F : ℕ → ℝ → ℝ := fun N t =>
    (∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
      jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  let limF : ℝ → ℝ := fun t =>
    (1 - Real.cos (Real.arccos t / 2)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  have hdom_int : IntegrableOn (fun t : ℝ => M * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
    (integrableOn_rpow_Ioo_neg_one_one hα hβ).const_mul M
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    intro N
    have hc : ContinuousOn (fun t : ℝ =>
        ((∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
          jacobiPoly α β n t) * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (continuous_jacobiPoly α β n).continuousOn)
        (continuousOn_jacobi_weight α β)
      refine continuousOn_finsetSum _ fun ℓ _ => ?_
      have : Continuous (fun t : ℝ => binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))) := by
        fun_prop
      exact this.continuousOn
    exact (hc.congr fun t _ => by dsimp only [F]; ring).aestronglyMeasurable measurableSet_Ioo
  have hF_dom : ∀ N, ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖F N t‖ ≤ M * ((1 - t) ^ α * (1 + t) ^ β) := by
    intro N
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h2t : 0 < 1 + t := by linarith [ht.1]
    have hsin2_nonneg : 0 ≤ Real.sin (Real.arccos t / 2) ^ 2 := sq_nonneg _
    have hsin2_lt : Real.sin (Real.arccos t / 2) ^ 2 < 1 := by
      rw [sin_sq_arccos_div_two ht]; linarith [ht.1]
    have hhs := hasSum_one_sub_sqrt hsin2_nonneg hsin2_lt
    have hsum_nonneg : 0 ≤ ∑ ℓ ∈ Finset.range N,
        binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (binomHalfAbs_pos (Nat.succ_pos ℓ)).le (by rw [pow_mul]; positivity)
    have hsum_le1 : ∑ ℓ ∈ Finset.range N,
        binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) ≤ 1 := by
      have hle := sum_le_hasSum (Finset.range N)
        (fun ℓ _ => mul_nonneg (binomHalfAbs_pos (Nat.succ_pos ℓ)).le (pow_nonneg hsin2_nonneg _)) hhs
      have heq : ∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) =
          ∑ ℓ ∈ Finset.range N, binomHalfAbs (ℓ + 1) * (Real.sin (Real.arccos t / 2) ^ 2) ^ (ℓ + 1) :=
        Finset.sum_congr rfl fun ℓ _ => by rw [pow_mul]
      rw [heq]
      linarith [Real.sqrt_nonneg (1 - Real.sin (Real.arccos t / 2) ^ 2)]
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsum_nonneg,
      abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (Real.rpow_pos_of_pos h2t _)]
    have hw_pos : 0 ≤ (1 - t) ^ α * (1 + t) ^ β :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg h2t.le _)
    have hjb : |jacobiPoly α β n t| ≤ M := hM t ⟨ht.1.le, ht.2.le⟩
    have hprod := mul_le_mul hsum_le1 hjb (abs_nonneg _) zero_le_one
    rw [one_mul] at hprod
    have hmul := mul_le_mul_of_nonneg_right hprod hw_pos
    linarith
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      Tendsto (fun N => F N t) atTop (𝓝 (limF t)) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have hθ := arccos_div_two_mem ht
    have hsin2_nonneg : 0 ≤ Real.sin (Real.arccos t / 2) ^ 2 := sq_nonneg _
    have hsin2_lt : Real.sin (Real.arccos t / 2) ^ 2 < 1 := by
      rw [sin_sq_arccos_div_two ht]; linarith [ht.1]
    have hhs := (hasSum_one_sub_sqrt hsin2_nonneg hsin2_lt).tendsto_sum_nat
    have hsqrt : 1 - Real.sqrt (1 - Real.sin (Real.arccos t / 2) ^ 2) = 1 - Real.cos (Real.arccos t / 2) := by
      have hc : 1 - Real.sin (Real.arccos t / 2) ^ 2 = Real.cos (Real.arccos t / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.arccos t / 2)]
      have hcos_pos : 0 ≤ Real.cos (Real.arccos t / 2) :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
      rw [hc, Real.sqrt_sq hcos_pos]
    rw [hsqrt] at hhs
    have hhs' : Tendsto (fun N => ∑ ℓ ∈ Finset.range N,
        binomHalfAbs (ℓ + 1) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)))
        atTop (𝓝 (1 - Real.cos (Real.arccos t / 2))) :=
      hhs.congr fun N => Finset.sum_congr rfl fun ℓ _ => by rw [pow_mul]
    exact ((hhs'.mul_const (jacobiPoly α β n t)).mul_const ((1 - t) ^ α)).mul_const ((1 + t) ^ β)
  have hdct := tendsto_integral_of_dominated_convergence _ hF_meas hdom_int hF_dom hF_lim
  have hF_int : ∀ N, ∫ t in Ioo (-1 : ℝ) 1, F N t =
      (-1 : ℝ) ^ n * ∑ ℓ ∈ Finset.range N,
        binomHalfAbs (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by
    intro N
    have hterm_int : ∀ ℓ ∈ Finset.range N,
        IntegrableOn (fun t : ℝ =>
          binomHalfAbs (ℓ + 1) * (Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) *
            jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
      intro ℓ _
      have hb := integrableOn_bounded_mul_jacobi hα hβ n
        (g := fun t => Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))) (by fun_prop)
        (C := 1) zero_le_one (fun t _ => by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
      exact hb.const_mul (binomHalfAbs (ℓ + 1))
    have heq : ∫ t in Ioo (-1 : ℝ) 1, F N t =
        ∫ t in Ioo (-1 : ℝ) 1, ∑ ℓ ∈ Finset.range N,
          binomHalfAbs (ℓ + 1) * (Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) *
            jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only [F]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [heq, integral_finsetSum _ hterm_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [integral_const_mul]
    change binomHalfAbs (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1))) = _
    by_cases h : n ≤ ℓ + 1
    · conv_lhs => rw [jacobiCoeff_sin_pow_eq_sign_mul_abs hα hβ h]
      ring
    · rw [jacobiCoeff_sin_pow_eq_zero hα hβ (not_le.mp h), abs_zero, mul_zero, mul_zero]
  have hlim_eq : ∫ t in Ioo (-1 : ℝ) 1, limF t = -jacobiCoeff α β n Real.cos := by
    have h1_int : IntegrableOn (fun t : ℝ => (1 : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα hβ n (g := fun _ => (1 : ℝ)) continuousOn_const
        zero_le_one (fun _ _ => by simp)
    have hcos_int : IntegrableOn (fun t : ℝ =>
        Real.cos (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα hβ n (g := fun t => Real.cos (Real.arccos t / 2))
        (by fun_prop) zero_le_one (fun t _ => Real.abs_cos_le_one _)
    have hsub : ∫ t in Ioo (-1 : ℝ) 1, limF t =
        (∫ t in Ioo (-1 : ℝ) 1, (1 : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) -
        (∫ t in Ioo (-1 : ℝ) 1, Real.cos (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) := by
      rw [← integral_sub h1_int hcos_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [limF]; ring
    rw [hsub]
    have hc1 : ∫ t in Ioo (-1 : ℝ) 1, (1 : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β = 0 :=
      jacobiCoeff_const_eq_zero hα hβ hn 1
    rw [hc1, zero_sub]
    rfl
  rw [hlim_eq] at hdct
  simp_rw [hF_int] at hdct
  have hdct2 := hdct.const_mul ((-1 : ℝ) ^ n)
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hlim_abs : (-1 : ℝ) ^ n * (-jacobiCoeff α β n Real.cos) = |jacobiCoeff α β n Real.cos| := by
    conv_rhs => rw [jacobiCoeff_cos_abs hα hβ hn]
    conv_lhs => rw [jacobiCoeff_cos hα hβ hn]
    set X := (2 : ℝ) ^ (α + β + 1) *
      (Real.Gamma (α + n + 1) * Real.Gamma (β + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) /
        (2 * Real.sqrt Real.pi * (n.factorial : ℝ) * Real.Gamma (α + β + n + 5 / 2)))
    rw [pow_succ]
    calc
      (-1 : ℝ) ^ n * -((-1 : ℝ) ^ n * (-1) * X)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * X := by ring
      _ = X := by rw [hsq, one_mul]
  rw [hlim_abs] at hdct2
  have hdct3 : Tendsto (fun N => ∑ ℓ ∈ Finset.range N,
      binomHalfAbs (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)
      atTop (𝓝 |jacobiCoeff α β n Real.cos|) :=
    hdct2.congr fun N => by rw [← mul_assoc, hsq, one_mul]
  exact hasSum_iff_tendsto_nat_of_nonneg (fun ℓ => mul_nonneg (binomHalfAbs_pos (Nat.succ_pos ℓ)).le (abs_nonneg _)) _ |>.mpr hdct3

private lemma jacobiCoeff_chordal_ne_zero {α β s : ℝ} {n : ℕ}
    (hα : -1 < α) (hβ : -1 < β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) (hs0 : s ≠ 0) (_hn : 1 ≤ n) :
    jacobiCoeff α β n (chordalKernel s) =
      (2 : ℝ) ^ (α + β + 1) *
        (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + n + 1) * Real.Gamma ((n : ℝ) + s / 2) /
          ((n.factorial : ℝ) * |Real.Gamma (s / 2)| * Real.Gamma (α + β + n + 2 - s / 2))) := by
  unfold jacobiCoeff chordalKernel
  simp only [hs0, ↓reduceIte]
  have hne : ∀ m : ℕ, s / 2 ≠ -(m : ℝ) := by
    intro m hm
    rcases m with _ | m
    · simp at hm; exact hs0 hm
    · push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-(s / 2) + α + β + 1) = (2 : ℝ) ^ (α + β + 1) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hG1 : -(s / 2) + α + 1 = α + 1 - s / 2 := by ring
  have hG2 : (n : ℝ) + β + 1 = β + n + 1 := by ring
  have hG3 : -(s / 2) + α + β + (n : ℝ) + 2 = α + β + n + 2 - s / 2 := by ring
  by_cases hpos : 0 < s
  · simp only [hpos, ↓reduceIte]
    have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
          Real.sin (Real.arccos t / 2) ^ (-s) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
        (2 : ℝ) ^ (s / 2) * ∫ t in Ioo (-1 : ℝ) 1,
          (1 - t) ^ (-(s / 2)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.div_rpow h1t.le two_pos.le]
      have : (1 / 2 : ℝ) * -s = -(s / 2) := by ring
      rw [this, Real.rpow_neg two_pos.le, div_inv_eq_mul]
      ring
    rw [hcongr, integral_one_sub_rpow_mul_jacobi hα hβ (by linarith), neg_neg,
      risingFact_eq_Gamma_div hne n, abs_of_pos (Real.Gamma_pos_of_pos (by linarith)),
      hG1, hG2, hG3, add_comm (s / 2) (n : ℝ)]
    calc
      (2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(s / 2) + α + β + 1) *
          (Real.Gamma ((n : ℝ) + s / 2) / Real.Gamma (s / 2) / (n.factorial : ℝ)) *
          (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + n + 1) / Real.Gamma (α + β + n + 2 - s / 2)))
        = ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-(s / 2) + α + β + 1)) *
            (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + n + 1) * Real.Gamma ((n : ℝ) + s / 2) /
              ((n.factorial : ℝ) * Real.Gamma (s / 2) * Real.Gamma (α + β + n + 2 - s / 2))) := by ring
      _ = _ := by rw [h2]
  · simp only [hpos, ↓reduceIte]
    have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
    have hGs_neg : Real.Gamma (s / 2) < 0 := by
      have hrec := Real.Gamma_add_one (s := s / 2) (by linarith)
      have hpos1 : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      nlinarith
    have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
          -(Real.sin (Real.arccos t / 2) ^ (-s)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
        -((2 : ℝ) ^ (s / 2)) * ∫ t in Ioo (-1 : ℝ) 1,
          (1 - t) ^ (-(s / 2)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.div_rpow h1t.le two_pos.le]
      have : (1 / 2 : ℝ) * -s = -(s / 2) := by ring
      rw [this, Real.rpow_neg two_pos.le, div_inv_eq_mul]
      ring
    rw [hcongr, integral_one_sub_rpow_mul_jacobi hα hβ (by linarith), neg_neg,
      risingFact_eq_Gamma_div hne n, abs_of_neg hGs_neg,
      hG1, hG2, hG3, add_comm (s / 2) (n : ℝ)]
    have hGs_ne : Real.Gamma (s / 2) ≠ 0 := hGs_neg.ne
    calc
      -((2 : ℝ) ^ (s / 2)) * ((2 : ℝ) ^ (-(s / 2) + α + β + 1) *
          (Real.Gamma ((n : ℝ) + s / 2) / Real.Gamma (s / 2) / (n.factorial : ℝ)) *
          (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + n + 1) / Real.Gamma (α + β + n + 2 - s / 2)))
        = ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-(s / 2) + α + β + 1)) *
            (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + n + 1) * Real.Gamma ((n : ℝ) + s / 2) /
              ((n.factorial : ℝ) * (-Real.Gamma (s / 2)) * Real.Gamma (α + β + n + 2 - s / 2))) := by
                field_simp
      _ = _ := by rw [h2]

private lemma jacobiCoeff_chordal_zero {α β : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -1 < β) (hn : 1 ≤ n) :
    jacobiCoeff α β n (chordalKernel 0) =
      (2 : ℝ) ^ (α + β) *
        (Real.Gamma (α + 1) * Real.Gamma (β + n + 1) * Real.Gamma (n : ℝ) /
          ((n.factorial : ℝ) * Real.Gamma (α + β + n + 2))) := by
  have hα' : -1 < α := by linarith
  obtain ⟨M, hMpos, hM⟩ := exists_bound_jacobiPoly α β n
  let seq : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 2)
  have hseq_pos : ∀ k, 0 < seq k := fun k => by dsimp only [seq]; positivity
  have hseq_le : ∀ k, seq k ≤ 1 / 2 := fun k => by
    dsimp only [seq]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun k => by dsimp only [seq, Function.comp_apply]; push_cast; ring
  let G : ℕ → ℝ → ℝ := fun k t =>
    (((Real.sin (Real.arccos t / 2)) ^ (-(seq k)) - 1) / (seq k)) *
      jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  let limG : ℝ → ℝ := fun t =>
    (-Real.log (Real.sin (Real.arccos t / 2))) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  have hdom_int : IntegrableOn (fun t : ℝ =>
      M * ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (α - 1 / 2) * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
    have hb : IntegrableOn (fun t : ℝ => (M * (2 : ℝ) ^ (1 / 2 : ℝ)) * ((1 - t) ^ (α - 1 / 2) * (1 + t) ^ β))
        (Ioo (-1 : ℝ) 1) :=
      (integrableOn_rpow_Ioo_neg_one_one (u := α - 1 / 2) (v := β) (by linarith) hβ).const_mul _
    exact IntegrableOn.congr_fun hb (fun t _ => by ring) measurableSet_Ioo
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    intro k
    have hc : ContinuousOn (fun t : ℝ =>
        ((((Real.sin (Real.arccos t / 2)) ^ (-(seq k)) - 1) / (seq k)) * jacobiPoly α β n t) *
          ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (continuous_jacobiPoly α β n).continuousOn)
        (continuousOn_jacobi_weight α β)
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
      exact continuousOn_of_forall_continuousAt fun t ht => by
        have hsin_pos : 0 < Real.sin (Real.arccos t / 2) := by
          have hθ := arccos_div_two_mem ht
          exact Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hc0 : ContinuousAt (fun x : ℝ => Real.sin (Real.arccos x / 2)) t := by fun_prop
        exact hc0.rpow continuousAt_const (Or.inl hsin_pos.ne')
    exact (hc.congr fun t _ => by dsimp only [G]; ring).aestronglyMeasurable measurableSet_Ioo
  have hG_dom : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖G k t‖ ≤ M * ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (α - 1 / 2) * (1 + t) ^ β) := by
    intro k
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have hθ := arccos_div_two_mem ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h2t : 0 < 1 + t := by linarith [ht.1]
    have hsin_pos : 0 < Real.sin (Real.arccos t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsin_le1 : Real.sin (Real.arccos t / 2) ≤ 1 := Real.sin_le_one _
    have hL : 0 ≤ -Real.log (Real.sin (Real.arccos t / 2)) :=
      neg_nonneg.mpr (Real.log_nonpos hsin_pos.le hsin_le1)
    have hrpow : (Real.sin (Real.arccos t / 2)) ^ (-(seq k)) =
        Real.exp ((seq k) * (-Real.log (Real.sin (Real.arccos t / 2)))) := by
      rw [Real.rpow_def_of_pos hsin_pos]; congr 1; ring
    have hdiff_nonneg : 0 ≤ ((Real.sin (Real.arccos t / 2)) ^ (-(seq k)) - 1) / (seq k) := by
      rw [hrpow]
      exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (hseq_pos k).le hL))) (hseq_pos k).le
    have hdiff_le : ((Real.sin (Real.arccos t / 2)) ^ (-(seq k)) - 1) / (seq k) ≤
        (Real.sin (Real.arccos t / 2))⁻¹ := by
      have h1 : Real.exp ((seq k) * (-Real.log (Real.sin (Real.arccos t / 2)))) - 1 ≤
          (seq k) * (-Real.log (Real.sin (Real.arccos t / 2))) *
            Real.exp ((seq k) * (-Real.log (Real.sin (Real.arccos t / 2)))) := by
        have := Real.add_one_le_exp (-(seq k * (-Real.log (Real.sin (Real.arccos t / 2)))))
        have hexp_pos : 0 < Real.exp (seq k * (-Real.log (Real.sin (Real.arccos t / 2)))) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right this hexp_pos.le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      have h2 : Real.exp (seq k * (-Real.log (Real.sin (Real.arccos t / 2)))) ≤
          Real.exp ((1 / 2 : ℝ) * (-Real.log (Real.sin (Real.arccos t / 2)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hseq_le k) hL)
      have h3 : (-Real.log (Real.sin (Real.arccos t / 2))) *
          Real.exp ((1 / 2 : ℝ) * (-Real.log (Real.sin (Real.arccos t / 2)))) ≤
          (Real.sin (Real.arccos t / 2))⁻¹ := by
        set y := (1 / 2 : ℝ) * (-Real.log (Real.sin (Real.arccos t / 2))) with hy_def
        have hy : 0 ≤ y := mul_nonneg (by norm_num) hL
        have h2y : 2 * y ≤ Real.exp y := by
          have hs3 := Real.sum_le_exp_of_nonneg hy 3
          simp [Finset.sum_range_succ, Nat.factorial] at hs3
          nlinarith [sq_nonneg (y - 1)]
        have h6 : Real.exp y * Real.exp y = (Real.sin (Real.arccos t / 2))⁻¹ := by
          rw [← Real.exp_add, hy_def,
            show (1 / 2 : ℝ) * (-Real.log (Real.sin (Real.arccos t / 2))) +
              (1 / 2 : ℝ) * (-Real.log (Real.sin (Real.arccos t / 2))) =
              -Real.log (Real.sin (Real.arccos t / 2)) by ring,
            Real.exp_neg, Real.exp_log hsin_pos]
        have hL2 : -Real.log (Real.sin (Real.arccos t / 2)) = 2 * y := by rw [hy_def]; ring
        rw [hL2, ← h6]
        exact mul_le_mul_of_nonneg_right h2y (Real.exp_pos y).le
      rw [hrpow, div_le_iff₀ (hseq_pos k)]
      calc
        Real.exp (seq k * -Real.log (Real.sin (Real.arccos t / 2))) - 1
          ≤ seq k * (-Real.log (Real.sin (Real.arccos t / 2))) *
              Real.exp (seq k * -Real.log (Real.sin (Real.arccos t / 2))) := h1
        _ ≤ seq k * ((-Real.log (Real.sin (Real.arccos t / 2))) *
              Real.exp ((1 / 2 : ℝ) * -Real.log (Real.sin (Real.arccos t / 2)))) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hL) (hseq_pos k).le
        _ ≤ seq k * (Real.sin (Real.arccos t / 2))⁻¹ := mul_le_mul_of_nonneg_left h3 (hseq_pos k).le
        _ = (Real.sin (Real.arccos t / 2))⁻¹ * seq k := mul_comm _ _
    have hsin_inv : (Real.sin (Real.arccos t / 2))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, Real.div_rpow h1t.le two_pos.le, inv_div,
        div_eq_mul_inv, ← Real.rpow_neg h1t.le]
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hdiff_nonneg,
      abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (Real.rpow_pos_of_pos h2t _)]
    have hjb : |jacobiPoly α β n t| ≤ M := hM t ⟨ht.1.le, ht.2.le⟩
    have hw_pos : 0 ≤ (1 - t) ^ α * (1 + t) ^ β :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg h2t.le _)
    have hprod := mul_le_mul (hdiff_le.trans_eq hsin_inv) hjb (abs_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hprod hw_pos
    have hpow : (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ α = (1 - t) ^ (α - 1 / 2) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    calc
      ((Real.sin (Real.arccos t / 2)) ^ (-seq k) - 1) / seq k * |jacobiPoly α β n t| *
          (1 - t) ^ α * (1 + t) ^ β
        = (((Real.sin (Real.arccos t / 2)) ^ (-seq k) - 1) / seq k * |jacobiPoly α β n t|) *
            ((1 - t) ^ α * (1 + t) ^ β) := by ring
      _ ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * M) * ((1 - t) ^ α * (1 + t) ^ β) := hmul
      _ = M * ((2 : ℝ) ^ (1 / 2 : ℝ) * ((1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ α) * (1 + t) ^ β) := by ring
      _ = _ := by rw [hpow]
  have hG_lim : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      Tendsto (fun k => G k t) atTop (𝓝 (limG t)) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have hθ := arccos_div_two_mem ht
    have hsin_pos : 0 < Real.sin (Real.arccos t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    set L := -Real.log (Real.sin (Real.arccos t / 2))
    have hderiv : HasDerivAt (fun x : ℝ => Real.exp (x * L)) L 0 := by
      have h1 : HasDerivAt (fun x : ℝ => x * L) L 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const L
      simpa using h1.exp
    have hslope := hderiv.tendsto_slope_zero
    have hseq_nhds : Tendsto seq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun k => (hseq_pos k).ne')
    have hq : Tendsto (fun k => ((Real.sin (Real.arccos t / 2)) ^ (-(seq k)) - 1) / (seq k))
        atTop (𝓝 L) := by
      refine (hslope.comp hseq_nhds).congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, Real.rpow_def_of_pos hsin_pos]
      have harg : seq k * L = Real.log (Real.sin (Real.arccos t / 2)) * -(seq k) := by
        dsimp only [L]; ring
      rw [harg]
      ring
    exact ((hq.mul_const (jacobiPoly α β n t)).mul_const ((1 - t) ^ α)).mul_const ((1 + t) ^ β)
  have hdct := tendsto_integral_of_dominated_convergence _ hG_meas hdom_int hG_dom hG_lim
  have hG_int : ∀ k, ∫ t in Ioo (-1 : ℝ) 1, G k t =
      (2 : ℝ) ^ (α + β) *
        (Real.Gamma (α + 1 - seq k / 2) * Real.Gamma (β + n + 1) * Real.Gamma ((n : ℝ) + seq k / 2) /
          ((n.factorial : ℝ) * Real.Gamma (seq k / 2 + 1) * Real.Gamma (α + β + n + 2 - seq k / 2))) := by
    intro k
    have h1_int : IntegrableOn (fun t : ℝ => (1 : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα' hβ n (g := fun _ => (1 : ℝ)) continuousOn_const
        zero_le_one (fun _ _ => by simp)
    have hGk_int : IntegrableOn (G k) (Ioo (-1 : ℝ) 1) := hdom_int.mono' (hG_meas k) (hG_dom k)
    have hch_int : IntegrableOn (fun t : ℝ =>
        chordalKernel (seq k) (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        (Ioo (-1 : ℝ) 1) := by
      refine IntegrableOn.congr_fun ((hGk_int.const_mul (seq k)).add h1_int) (fun t _ => ?_) measurableSet_Ioo
      unfold chordalKernel
      rw [if_neg (hseq_pos k).ne', if_pos (hseq_pos k)]
      dsimp only [G, Pi.add_apply]
      have hne : seq k ≠ 0 := (hseq_pos k).ne'
      field_simp
      ring
    have heq : ∫ t in Ioo (-1 : ℝ) 1, G k t =
        (seq k)⁻¹ * (jacobiCoeff α β n (chordalKernel (seq k)) - jacobiCoeff α β n (fun _ => 1)) := by
      unfold jacobiCoeff
      rw [← integral_sub hch_int h1_int, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      unfold chordalKernel
      rw [if_neg (hseq_pos k).ne', if_pos (hseq_pos k)]
      dsimp only [G]
      ring
    rw [heq, jacobiCoeff_const_eq_zero hα' hβ hn 1, sub_zero,
      jacobiCoeff_chordal_ne_zero hα' hβ (by linarith [hseq_pos k]) (by linarith [hseq_le k]) (hseq_pos k).ne' hn]
    have hGs : Real.Gamma (seq k / 2 + 1) = (seq k / 2) * Real.Gamma (seq k / 2) :=
      Real.Gamma_add_one (by linarith [hseq_pos k])
    have hGs_pos : 0 < Real.Gamma (seq k / 2) := Real.Gamma_pos_of_pos (by linarith [hseq_pos k])
    rw [abs_of_pos hGs_pos, hGs]
    have hpow2 : (2 : ℝ) ^ (α + β + 1) = 2 * (2 : ℝ) ^ (α + β) := by
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
    rw [hpow2]
    have hne1 : seq k ≠ 0 := (hseq_pos k).ne'
    have hne2 : Real.Gamma (seq k / 2) ≠ 0 := hGs_pos.ne'
    field_simp
  have hRHS_lim : Tendsto (fun k =>
      (2 : ℝ) ^ (α + β) *
        (Real.Gamma (α + 1 - seq k / 2) * Real.Gamma (β + n + 1) * Real.Gamma ((n : ℝ) + seq k / 2) /
          ((n.factorial : ℝ) * Real.Gamma (seq k / 2 + 1) * Real.Gamma (α + β + n + 2 - seq k / 2))))
      atTop (𝓝 ((2 : ℝ) ^ (α + β) *
        (Real.Gamma (α + 1) * Real.Gamma (β + n + 1) * Real.Gamma (n : ℝ) /
          ((n.factorial : ℝ) * Real.Gamma (α + β + n + 2))))) := by
    have hhalf : Tendsto (fun k => seq k / 2) atTop (𝓝 0) := by
      simpa using hseq_lim.div_const 2
    have hG1 : Tendsto (fun k => Real.Gamma (α + 1 - seq k / 2)) atTop (𝓝 (Real.Gamma (α + 1))) := by
      have hc : ContinuousAt Real.Gamma (α + 1) :=
        (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have ha : Tendsto (fun k => α + 1 - seq k / 2) atTop (𝓝 (α + 1)) := by
        simpa using (tendsto_const_nhds (x := α + 1)).sub hhalf
      exact hc.tendsto.comp ha
    have hG2 : Tendsto (fun k => Real.Gamma ((n : ℝ) + seq k / 2)) atTop (𝓝 (Real.Gamma (n : ℝ))) := by
      have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hc : ContinuousAt Real.Gamma (n : ℝ) :=
        (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have ha : Tendsto (fun k => (n : ℝ) + seq k / 2) atTop (𝓝 (n : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (n : ℝ))).add hhalf
      exact hc.tendsto.comp ha
    have hG3 : Tendsto (fun k => Real.Gamma (seq k / 2 + 1)) atTop (𝓝 1) := by
      have hc : ContinuousAt Real.Gamma 1 :=
        (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have ha : Tendsto (fun k => seq k / 2 + 1) atTop (𝓝 1) := by
        simpa using hhalf.add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [Function.comp_def, Real.Gamma_one] using hc.tendsto.comp ha
    have hG4 : Tendsto (fun k => Real.Gamma (α + β + n + 2 - seq k / 2)) atTop
        (𝓝 (Real.Gamma (α + β + n + 2))) := by
      have hc : ContinuousAt Real.Gamma (α + β + n + 2) :=
        (Real.differentiableAt_Gamma fun m => by
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]).continuousAt
      have ha : Tendsto (fun k => α + β + (n : ℝ) + 2 - seq k / 2) atTop (𝓝 (α + β + (n : ℝ) + 2)) := by
        simpa using (tendsto_const_nhds (x := α + β + (n : ℝ) + 2)).sub hhalf
      exact hc.tendsto.comp ha
    have hden_ne : (n.factorial : ℝ) * 1 * Real.Gamma (α + β + n + 2) ≠ 0 := by
      have : 0 < Real.Gamma (α + β + n + 2) :=
        Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
    have hlim := (((hG1.mul (tendsto_const_nhds (x := Real.Gamma (β + n + 1)))).mul hG2).div
      (((tendsto_const_nhds (x := (n.factorial : ℝ))).mul hG3).mul hG4) hden_ne).const_mul ((2 : ℝ) ^ (α + β))
    simpa [mul_one] using hlim
  have heq_lim : ∫ t in Ioo (-1 : ℝ) 1, limG t = jacobiCoeff α β n (chordalKernel 0) := by
    unfold jacobiCoeff chordalKernel
    simp only [↓reduceIte]
    rfl
  rw [heq_lim] at hdct
  simp_rw [hG_int] at hdct
  exact tendsto_nhds_unique hdct hRHS_lim

/-! ### Section 3: Lemma 1 (Master Trigonometric-Laplace Identity) and Gamma-Modulus Bounds -/

private lemma mul_rpow_eq_add_one {x a : ℝ} (hx : 0 < x) : x * x ^ a = x ^ (a + 1) := by
  rw [Real.rpow_add hx, Real.rpow_one, mul_comm]

private lemma rpow_mul_eq_add_one {x a : ℝ} (hx : 0 < x) : x ^ a * x = x ^ (a + 1) := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma rpow_half_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ha]

private def masterCoeff (r : ℝ) (ℓ : ℕ) : ℝ :=
  (∏ j ∈ Finset.range ℓ, (4 * (j : ℝ) ^ 2 + r ^ 2)) / ((2 * ℓ).factorial : ℝ)

private lemma masterCoeff_zero (r : ℝ) : masterCoeff r 0 = 1 := by
  simp [masterCoeff]

private lemma masterCoeff_succ (r : ℝ) (ℓ : ℕ) :
    masterCoeff r (ℓ + 1) = (4 * (ℓ : ℝ) ^ 2 + r ^ 2) / (((2 * ℓ + 2 : ℕ) : ℝ) * ((2 * ℓ + 1 : ℕ) : ℝ)) *
      masterCoeff r ℓ := by
  unfold masterCoeff
  rw [Finset.prod_range_succ, show 2 * (ℓ + 1) = (2 * ℓ + 1) + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  have h1 : ((2 * ℓ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma masterCoeff_nonneg (r : ℝ) (ℓ : ℕ) : 0 ≤ masterCoeff r ℓ := by
  unfold masterCoeff
  exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (Nat.cast_nonneg _)

/-- Euler reflection on the imaginary axis: `‖Γ(iy)‖² = π / (y sinh(πy))`. -/
private lemma norm_sq_Gamma_I_mul {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma (Complex.I * y)‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
  have hz : Complex.I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
  have hconj : starRingEnd ℂ (Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) := by
    simp [mul_comm]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (Complex.I * (y : ℂ))
  have h1sub : (1 : ℂ) - Complex.I * (y : ℂ) = -(Complex.I * (y : ℂ)) + 1 := by ring
  have hGconj : Complex.Gamma (-(Complex.I * (y : ℂ))) = starRingEnd ℂ (Complex.Gamma (Complex.I * (y : ℂ))) := by
    rw [← hconj, Complex.Gamma_conj]
  rw [h1sub, Complex.Gamma_add_one _ (neg_ne_zero.mpr hz), hGconj] at hrefl
  have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * (y : ℂ))) =
      Complex.I * ((Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    rw [Complex.sin, Complex.ofReal_sinh, Complex.sinh]
    have h1 : -((Real.pi : ℂ) * (Complex.I * (y : ℂ))) * Complex.I = ((Real.pi * y : ℝ) : ℂ) := by
      push_cast
      calc
        -(↑Real.pi * (Complex.I * ↑y)) * Complex.I = -(↑Real.pi * ↑y * (Complex.I * Complex.I)) := by ring
        _ = -(↑Real.pi * ↑y * (-1)) := by rw [Complex.I_mul_I]
        _ = ↑Real.pi * ↑y := by ring
    have h2 : ((Real.pi : ℂ) * (Complex.I * (y : ℂ))) * Complex.I = -((Real.pi * y : ℝ) : ℂ) := by
      push_cast
      calc
        ↑Real.pi * (Complex.I * ↑y) * Complex.I = ↑Real.pi * ↑y * (Complex.I * Complex.I) := by ring
        _ = ↑Real.pi * ↑y * (-1) := by rw [Complex.I_mul_I]
        _ = -(↑Real.pi * ↑y) := by ring
    rw [h1, h2]
    push_cast
    ring
  rw [hsin] at hrefl
  have hnorm : Complex.Gamma (Complex.I * (y : ℂ)) * starRingEnd ℂ (Complex.Gamma (Complex.I * (y : ℂ))) =
      ((‖Complex.Gamma (Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmul : (-(Complex.I * (y : ℂ))) * ((‖Complex.Gamma (Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) / (Complex.I * ((Real.sinh (Real.pi * y) : ℝ) : ℂ)) := by
    calc
      (-(Complex.I * (y : ℂ))) * ((‖Complex.Gamma (Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ)
        = Complex.Gamma (Complex.I * (y : ℂ)) *
            (-(Complex.I * (y : ℂ)) * starRingEnd ℂ (Complex.Gamma (Complex.I * (y : ℂ)))) := by
              rw [← hnorm]; ring
      _ = _ := hrefl
  have hsh_pos : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy)
  have hsh_ne : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hcomplex : ((‖Complex.Gamma (Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / (y * Real.sinh (Real.pi * y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    have hmul2 := congr_arg (fun w : ℂ => Complex.I * w) hmul
    have hL : Complex.I * (-(Complex.I * ↑y) * ↑(‖Complex.Gamma (Complex.I * ↑y)‖ ^ 2)) =
        ↑y * ↑(‖Complex.Gamma (Complex.I * ↑y)‖ ^ 2) := by
      calc
        Complex.I * (-(Complex.I * ↑y) * ↑(‖Complex.Gamma (Complex.I * ↑y)‖ ^ 2))
          = -(Complex.I * Complex.I) * (↑y * ↑(‖Complex.Gamma (Complex.I * ↑y)‖ ^ 2)) := by ring
        _ = -(-1) * _ := by rw [Complex.I_mul_I]
        _ = _ := by ring
    have hR : Complex.I * (↑Real.pi / (Complex.I * ↑(Real.sinh (Real.pi * y)))) =
        ↑Real.pi / ↑(Real.sinh (Real.pi * y)) := by
      field_simp [Complex.I_ne_zero, hsh_ne]
    rw [hL, hR] at hmul2
    field_simp [hy_ne, hsh_ne] at hmul2 ⊢
    linear_combination hmul2
  exact Complex.ofReal_inj.mp hcomplex

/-- Relation between `‖Γ(ℓ + iy)‖²` and `∏_{j=0}^{ℓ-1} (j² + y²)`. -/
private lemma norm_sq_Gamma_nat_add_I_mul (ℓ : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 =
      (∏ j ∈ Finset.range ℓ, ((j : ℝ) ^ 2 + y ^ 2)) * (Real.pi / (y * Real.sinh (Real.pi * y))) := by
  induction ℓ with
  | zero =>
    simp [norm_sq_Gamma_I_mul hy]
  | succ ℓ ih =>
    have hne : ((ℓ : ℂ) + Complex.I * y) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp at him
      linarith
    have hadd : ((ℓ + 1 : ℕ) : ℂ) + Complex.I * y = ((ℓ : ℂ) + Complex.I * y) + 1 := by
      push_cast; ring
    rw [hadd, Complex.Gamma_add_one _ hne, norm_mul, mul_pow, ih, Finset.prod_range_succ]
    have hnorm : ‖(ℓ : ℂ) + Complex.I * y‖ ^ 2 = (ℓ : ℝ) ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hnorm]
    ring

private lemma masterCoeff_eq_Gamma {r : ℝ} (hr : 0 < r) (ℓ : ℕ) :
    masterCoeff r ℓ / Real.sinh (Real.pi * r / 2) =
      r * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
        (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ)) := by
  rw [norm_sq_Gamma_nat_add_I_mul ℓ (by linarith : 0 < r / 2)]
  unfold masterCoeff
  rw [factorial_two_mul_eq ℓ]
  have hprod : ∏ j ∈ Finset.range ℓ, (4 * (j : ℝ) ^ 2 + r ^ 2) =
      (4 : ℝ) ^ ℓ * ∏ j ∈ Finset.range ℓ, ((j : ℝ) ^ 2 + (r / 2) ^ 2) := by
    rw [show (4 : ℝ) ^ ℓ = ∏ _j ∈ Finset.range ℓ, (4 : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  rw [hprod]
  have hsh : Real.pi * (r / 2) = Real.pi * r / 2 := by ring
  rw [hsh]
  have h1 : (4 : ℝ) ^ ℓ ≠ 0 := by positivity
  have h2 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : risingFact (1 / 2 : ℝ) ℓ ≠ 0 := (risingFact_pos (by norm_num) ℓ).ne'
  have h4 : Real.sinh (Real.pi * r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have h5 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h6 : r ≠ 0 := hr.ne'
  set P : ℝ := ∏ j ∈ Finset.range ℓ, ((j : ℝ) ^ 2 + (r / 2) ^ 2)
  field_simp

/-- GammaSeq ratio identity for `‖Γ(ℓ + iy)‖² / Γ(ℓ)²`. -/
private lemma tendsto_prod_inv_one_add_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℝ) :
    Tendsto (fun N : ℕ => ∏ j ∈ Finset.range (N + 1), (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)⁻¹)
      atTop (𝓝 (‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 / Real.Gamma (ℓ : ℝ) ^ 2)) := by
  have hG1 := Complex.GammaSeq_tendsto_Gamma ((ℓ : ℂ) + Complex.I * y)
  have hG2 := Complex.GammaSeq_tendsto_Gamma (ℓ : ℂ)
  have hG2' : Complex.Gamma (ℓ : ℂ) = ((Real.Gamma (ℓ : ℝ) : ℝ) : ℂ) := Complex.Gamma_ofReal (ℓ : ℝ)
  have hGl_pos : 0 < Real.Gamma (ℓ : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hℓ)
  have h1 : Tendsto (fun N : ℕ => ‖Complex.GammaSeq ((ℓ : ℂ) + Complex.I * y) N‖ ^ 2)
      atTop (𝓝 (‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2)) := (hG1.norm).pow 2
  have h2 : Tendsto (fun N : ℕ => ‖Complex.GammaSeq (ℓ : ℂ) N‖ ^ 2)
      atTop (𝓝 (Real.Gamma (ℓ : ℝ) ^ 2)) := by
    have := (hG2.norm).pow 2
    simpa [hG2', Complex.norm_real, abs_of_pos hGl_pos] using this
  have hdiv := h1.div h2 (pow_ne_zero 2 hGl_pos.ne')
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcpow1 : ‖(N : ℂ) ^ ((ℓ : ℂ) + Complex.I * y)‖ = (N : ℝ) ^ (ℓ : ℝ) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos hNpos ((ℓ : ℂ) + Complex.I * y)
    simpa using this
  have hcpow2 : ‖(N : ℂ) ^ (ℓ : ℂ)‖ = (N : ℝ) ^ (ℓ : ℝ) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos hNpos (ℓ : ℂ)
    rw [Complex.natCast_re] at this
    exact this
  dsimp only [Pi.div_apply]
  unfold Complex.GammaSeq
  rw [norm_div, norm_div, norm_mul, norm_mul, hcpow1, hcpow2, div_pow, div_pow, mul_pow]
  have hfac_ne : ‖((N.factorial : ℕ) : ℂ)‖ ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hpow_ne : (N : ℝ) ^ (ℓ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  have hp1 : ‖∏ j ∈ Finset.range (N + 1), (((ℓ : ℂ) + Complex.I * y) + (j : ℂ))‖ ^ 2 =
      ∏ j ∈ Finset.range (N + 1), (((ℓ : ℝ) + (j : ℝ)) ^ 2 + y ^ 2) := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hp2 : ‖∏ j ∈ Finset.range (N + 1), ((ℓ : ℂ) + (j : ℂ))‖ ^ 2 =
      ∏ j ∈ Finset.range (N + 1), ((ℓ : ℝ) + (j : ℝ)) ^ 2 := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hp1, hp2]
  have hp1_ne : ∏ j ∈ Finset.range (N + 1), (((ℓ : ℝ) + (j : ℝ)) ^ 2 + y ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      have : (0 : ℝ) < (ℓ : ℝ) + (j : ℝ) := by positivity
      positivity
  have hp2_ne : ∏ j ∈ Finset.range (N + 1), ((ℓ : ℝ) + (j : ℝ)) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      have : (0 : ℝ) < (ℓ : ℝ) + (j : ℝ) := by positivity
      positivity
  have hratio : (∏ j ∈ Finset.range (N + 1), ((ℓ : ℝ) + (j : ℝ)) ^ 2) /
      (∏ j ∈ Finset.range (N + 1), (((ℓ : ℝ) + (j : ℝ)) ^ 2 + y ^ 2)) =
      ∏ j ∈ Finset.range (N + 1), (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)⁻¹ := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hlj : ((ℓ : ℝ) + (j : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [← hratio]
  field_simp [hfac_ne, hpow_ne, hp1_ne, hp2_ne]

/-- Uniform upper bound `‖Γ(ℓ + iy)‖² ≤ Γ(ℓ)²`. -/
private lemma norm_sq_Gamma_le_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℝ) :
    ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 ≤ Real.Gamma (ℓ : ℝ) ^ 2 := by
  have hGl_pos : 0 < Real.Gamma (ℓ : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hℓ)
  have hle1 : ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 / Real.Gamma (ℓ : ℝ) ^ 2 ≤ 1 := by
    refine le_of_tendsto (tendsto_prod_inv_one_add_sq hℓ y) (Eventually.of_forall fun N => ?_)
    refine Finset.prod_le_one (fun j _ => by positivity) fun j _ => ?_
    exact inv_le_one_of_one_le₀ (by linarith [div_nonneg (sq_nonneg y) (sq_nonneg ((ℓ : ℝ) + (j : ℝ)))])
  exact (div_le_one (pow_pos hGl_pos 2)).mp hle1

/-- Gaussian lower bound `‖Γ(ℓ + iy)‖² ≥ Γ(ℓ)² exp(-y² / (ℓ - 1/2))` via telescoping sum! -/
private lemma norm_sq_Gamma_ge_gaussian {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℝ) :
    Real.Gamma (ℓ : ℝ) ^ 2 * Real.exp (-(y ^ 2 / ((ℓ : ℝ) - 1 / 2))) ≤
      ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 := by
  have hGl_pos : 0 < Real.Gamma (ℓ : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hℓ)
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hge : Real.exp (-(y ^ 2 / ((ℓ : ℝ) - 1 / 2))) ≤
      ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 / Real.Gamma (ℓ : ℝ) ^ 2 := by
    refine ge_of_tendsto (tendsto_prod_inv_one_add_sq hℓ y) (Eventually.of_forall fun N => ?_)
    have hsum_le : ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((ℓ : ℝ) + (j : ℝ)) ^ 2 ≤
        1 / ((ℓ : ℝ) - 1 / 2) := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          (1 : ℝ) / ((ℓ : ℝ) + (j : ℝ)) ^ 2 ≤
            1 / ((ℓ : ℝ) + (j : ℝ) - 1 / 2) - 1 / ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ) - 1 / 2) := by
        intro j _
        have hpos1 : 0 < (ℓ : ℝ) + (j : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hpos2 : 0 < (ℓ : ℝ) + (j : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hdiff : 1 / ((ℓ : ℝ) + (j : ℝ) - 1 / 2) - 1 / ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ) - 1 / 2) =
            1 / (((ℓ : ℝ) + (j : ℝ)) ^ 2 - 1 / 4) := by
          push_cast
          set A : ℝ := (ℓ : ℝ) + (j : ℝ)
          have hA1 : A - 1 / 2 ≠ 0 := by dsimp only [A]; linarith
          have hA2 : A + 1 / 2 ≠ 0 := by dsimp only [A]; linarith
          rw [show (ℓ : ℝ) + ((j : ℝ) + 1) - 1 / 2 = A + 1 / 2 by dsimp only [A]; ring,
            show A ^ 2 - 1 / 4 = (A - 1 / 2) * (A + 1 / 2) by ring,
            div_sub_div 1 1 hA1 hA2]
          ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
      have htele : ∑ j ∈ Finset.range (N + 1),
          (1 / ((ℓ : ℝ) + (j : ℝ) - 1 / 2) - 1 / ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ) - 1 / 2)) =
          1 / ((ℓ : ℝ) - 1 / 2) - 1 / ((ℓ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2) := by
        have := Finset.sum_range_sub' (fun j => 1 / ((ℓ : ℝ) + (j : ℝ) - 1 / 2)) (N + 1)
        simpa using this
      have hposN : 0 ≤ 1 / ((ℓ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2) := by
        have : 0 < (ℓ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
        positivity
      exact (Finset.sum_le_sum hterm).trans (htele.le.trans (by linarith))
    calc
      Real.exp (-(y ^ 2 / ((ℓ : ℝ) - 1 / 2)))
        ≤ Real.exp (-(y ^ 2 * ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((ℓ : ℝ) + (j : ℝ)) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            rw [neg_le_neg_iff, div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hsum_le (sq_nonneg y)
      _ = Real.exp (∑ j ∈ Finset.range (N + 1), -(y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)) := by
            congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∏ j ∈ Finset.range (N + 1), Real.exp (-(y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)) := Real.exp_sum _ _
      _ ≤ ∏ j ∈ Finset.range (N + 1), (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)⁻¹ := by
            refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
            rw [Real.exp_neg]
            exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)])
  have hmul := mul_le_mul_of_nonneg_left hge (pow_pos hGl_pos 2).le
  rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hGl_pos.ne')] at hmul

/-- Large-`y` upper bound `‖Γ(ℓ + iy)‖² ≤ Γ(ℓ)² exp(-ℓ φ(y/ℓ))` via integral comparison. -/
private def phiFn (u : ℝ) : ℝ :=
  2 * u * Real.arctan u - Real.log (1 + u ^ 2)

private lemma norm_sq_Gamma_le_phi {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 ≤
      Real.Gamma (ℓ : ℝ) ^ 2 * Real.exp (-((ℓ : ℝ) * phiFn (y / (ℓ : ℝ)))) := by
  have hGl_pos : 0 < Real.Gamma (ℓ : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hℓ)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let F : ℝ → ℝ := fun x => x * Real.log (1 + y ^ 2 / x ^ 2) + 2 * y * Real.arctan (x / y)
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (Real.log (1 + y ^ 2 / x ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 + y ^ 2 / x ^ 2) (-(2 * y ^ 2 / x ^ 3)) x := by
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hdiv : HasDerivAt (fun x : ℝ => y ^ 2 / x ^ 2) (-(y ^ 2 * (2 * x)) / (x ^ 2) ^ 2) x := by
        simpa using (hasDerivAt_const x (y ^ 2)).fun_div hpow (pow_ne_zero 2 hx.ne')
      refine ((hasDerivAt_const x (1 : ℝ)).fun_add hdiv).congr_deriv ?_
      field_simp [hx.ne']
      ring
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + y ^ 2 / x ^ 2))
        ((-(2 * y ^ 2 / x ^ 3)) / (1 + y ^ 2 / x ^ 2)) x :=
      h1.log (by positivity)
    have hmul : HasDerivAt (fun x : ℝ => x * Real.log (1 + y ^ 2 / x ^ 2))
        (1 * Real.log (1 + y ^ 2 / x ^ 2) + x * ((-(2 * y ^ 2 / x ^ 3)) / (1 + y ^ 2 / x ^ 2))) x :=
      (hasDerivAt_id x).fun_mul hlog
    have harctan : HasDerivAt (fun x : ℝ => 2 * y * Real.arctan (x / y))
        (2 * y * (1 / (1 + (x / y) ^ 2) * (1 / y))) x := by
      have hd : HasDerivAt (fun x : ℝ => x / y) (1 / y) x := by
        simpa using (hasDerivAt_id x).div_const y
      have ha : HasDerivAt (fun x : ℝ => Real.arctan (x / y)) ((1 + (x / y) ^ 2)⁻¹ * (1 / y)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x / y)).comp x hd
      simpa [one_div] using ha.const_mul (2 * y)
    refine (hmul.fun_add harctan).congr_deriv ?_
    have hne1 : 1 + y ^ 2 / x ^ 2 ≠ 0 := by positivity
    have hne2 : 1 + (x / y) ^ 2 ≠ 0 := by positivity
    have hne3 : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hx.ne', hy.ne', hne1, hne2]
    ring
  have hsum_ge : ∀ N : ℕ,
      F ((ℓ : ℝ) + (N : ℝ) + 1) - F (ℓ : ℝ) ≤
        ∑ j ∈ Finset.range (N + 1), Real.log (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2) := by
    intro N
    have hstep : ∀ j ∈ Finset.range (N + 1),
        F ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ)) - F ((ℓ : ℝ) + (j : ℝ)) ≤
          Real.log (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2) := by
      intro j _
      have ha : (ℓ : ℝ) + (j : ℝ) < (ℓ : ℝ) + ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hposa : 0 < (ℓ : ℝ) + (j : ℝ) := by positivity
      have hcont : ContinuousOn F (Icc ((ℓ : ℝ) + (j : ℝ)) ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ))) :=
        fun x hx => (hF_deriv x (lt_of_lt_of_le hposa hx.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Ioo ((ℓ : ℝ) + (j : ℝ)) ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ)),
          HasDerivAt F (Real.log (1 + y ^ 2 / x ^ 2)) x :=
        fun x hx => hF_deriv x (lt_trans hposa hx.1)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope F _ ha hcont hdiff
      have hlen : ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ)) - ((ℓ : ℝ) + (j : ℝ)) = 1 := by push_cast; ring
      rw [hlen, div_one] at hmv
      rw [← hmv]
      refine Real.log_le_log (by positivity) ?_
      have hcpos : 0 < c := lt_trans hposa hc.1
      have hsq : ((ℓ : ℝ) + (j : ℝ)) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hposa.le hc.1.le 2
      have hdiv : y ^ 2 / c ^ 2 ≤ y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg y) (sq_pos_of_pos hposa) hsq
      linarith
    have htele : ∑ j ∈ Finset.range (N + 1),
        (F ((ℓ : ℝ) + ((j + 1 : ℕ) : ℝ)) - F ((ℓ : ℝ) + (j : ℝ))) =
        F ((ℓ : ℝ) + ((N + 1 : ℕ) : ℝ)) - F (ℓ : ℝ) := by
      simpa using Finset.sum_range_sub (fun j => F ((ℓ : ℝ) + (j : ℝ))) (N + 1)
    have hcast : (ℓ : ℝ) + ((N + 1 : ℕ) : ℝ) = (ℓ : ℝ) + (N : ℝ) + 1 := by push_cast; ring
    rw [← hcast, ← htele]
    exact Finset.sum_le_sum hstep
  have hF_lim : Tendsto (fun N : ℕ => F ((ℓ : ℝ) + (N : ℝ) + 1) - F (ℓ : ℝ))
      atTop (𝓝 ((ℓ : ℝ) * phiFn (y / (ℓ : ℝ)))) := by
    have h1 : Tendsto (fun N : ℕ => ((ℓ : ℝ) + (N : ℝ) + 1) * Real.log (1 + y ^ 2 / ((ℓ : ℝ) + (N : ℝ) + 1) ^ 2))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun N => mul_nonneg (by positivity) (Real.log_nonneg (by
        linarith [div_nonneg (sq_nonneg y) (sq_nonneg ((ℓ : ℝ) + (N : ℝ) + 1))])))
        (fun N => ?_) (by
          have hlim0 : Tendsto (fun N : ℕ => y ^ 2 * (1 / ((ℓ : ℝ) + (N : ℝ) + 1))) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat ℓ)).const_mul (y ^ 2)
            rw [mul_zero] at this
            exact this.congr fun N => by simp only [Function.comp_apply]; push_cast; ring
          exact hlim0)
      have hxpos : 0 < (ℓ : ℝ) + (N : ℝ) + 1 := by positivity
      calc
        ((ℓ : ℝ) + (N : ℝ) + 1) * Real.log (1 + y ^ 2 / ((ℓ : ℝ) + (N : ℝ) + 1) ^ 2)
          ≤ ((ℓ : ℝ) + (N : ℝ) + 1) * (y ^ 2 / ((ℓ : ℝ) + (N : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + y ^ 2 / ((ℓ : ℝ) + (N : ℝ) + 1) ^ 2)]) hxpos.le
        _ = y ^ 2 * (1 / ((ℓ : ℝ) + (N : ℝ) + 1)) := by field_simp
    have h2 : Tendsto (fun N : ℕ => 2 * y * Real.arctan (((ℓ : ℝ) + (N : ℝ) + 1) / y))
        atTop (𝓝 (2 * y * (Real.pi / 2))) := by
      have htop : Tendsto (fun N : ℕ => ((ℓ : ℝ) + (N : ℝ) + 1) / y) atTop atTop :=
        ((tendsto_atTop_add_const_left atTop (ℓ : ℝ) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds).atTop_div_const hy
      exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop).const_mul (2 * y)
    have h3 : (0 : ℝ) + 2 * y * (Real.pi / 2) - F (ℓ : ℝ) = (ℓ : ℝ) * phiFn (y / (ℓ : ℝ)) := by
      dsimp only [F, phiFn]
      have harc : Real.pi / 2 - Real.arctan ((ℓ : ℝ) / y) = Real.arctan (y / (ℓ : ℝ)) := by
        have := Real.arctan_inv_of_pos (div_pos hℓpos hy)
        rw [inv_div] at this
        linarith
      have harg : y ^ 2 / (ℓ : ℝ) ^ 2 = (y / (ℓ : ℝ)) ^ 2 := by rw [div_pow]
      rw [harg]
      calc
        0 + 2 * y * (Real.pi / 2) - ((ℓ : ℝ) * Real.log (1 + (y / (ℓ : ℝ)) ^ 2) + 2 * y * Real.arctan ((ℓ : ℝ) / y))
          = 2 * y * (Real.pi / 2 - Real.arctan ((ℓ : ℝ) / y)) - (ℓ : ℝ) * Real.log (1 + (y / (ℓ : ℝ)) ^ 2) := by ring
        _ = 2 * y * Real.arctan (y / (ℓ : ℝ)) - (ℓ : ℝ) * Real.log (1 + (y / (ℓ : ℝ)) ^ 2) := by rw [harc]
        _ = (ℓ : ℝ) * (2 * (y / (ℓ : ℝ)) * Real.arctan (y / (ℓ : ℝ)) - Real.log (1 + (y / (ℓ : ℝ)) ^ 2)) := by
              field_simp [hℓpos.ne']
    have hsub := (h1.add h2).sub (tendsto_const_nhds (x := F (ℓ : ℝ)))
    rw [h3] at hsub
    exact hsub
  have hle : ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * y)‖ ^ 2 / Real.Gamma (ℓ : ℝ) ^ 2 ≤
      Real.exp (-((ℓ : ℝ) * phiFn (y / (ℓ : ℝ)))) := by
    have hexp_lim : Tendsto (fun N : ℕ => Real.exp (-(F ((ℓ : ℝ) + (N : ℝ) + 1) - F (ℓ : ℝ))))
        atTop (𝓝 (Real.exp (-((ℓ : ℝ) * phiFn (y / (ℓ : ℝ)))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hF_lim.neg
    refine le_of_tendsto_of_tendsto (tendsto_prod_inv_one_add_sq hℓ y) hexp_lim (Eventually.of_forall fun N => ?_)
    have hprod_eq : ∏ j ∈ Finset.range (N + 1), (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2)⁻¹ =
        Real.exp (-(∑ j ∈ Finset.range (N + 1), Real.log (1 + y ^ 2 / ((ℓ : ℝ) + (j : ℝ)) ^ 2))) := by
      rw [Real.exp_neg, Real.exp_sum, Finset.prod_inv_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Real.exp_log (by positivity)]
    dsimp only
    rw [hprod_eq]
    exact Real.exp_le_exp.mpr (neg_le_neg (hsum_ge N))
  have hmul := mul_le_mul_of_nonneg_left hle (pow_pos hGl_pos 2).le
  rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hGl_pos.ne')] at hmul

/-- Key bound `‖Γ(ℓ + ir/2)‖² / (2π (1/2)_ℓ ℓ!) ≤ binomHalfAbs ℓ`. -/
private lemma Gamma_sq_div_le_binomHalfAbs {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℝ) :
    ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
        (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ)) ≤
      binomHalfAbs ℓ := by
  have h1 := norm_sq_Gamma_le_sq hℓ (r / 2)
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := (ℓ : ℝ) - 1 / 2) (t := (ℓ : ℝ) + 1 / 2) (a := 1 / 2) (b := 1 / 2)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have harg : (1 / 2 : ℝ) * ((ℓ : ℝ) - 1 / 2) + (1 / 2 : ℝ) * ((ℓ : ℝ) + 1 / 2) = (ℓ : ℝ) := by ring
  rw [harg] at hconv
  have hGsq : Real.Gamma (ℓ : ℝ) ^ 2 ≤ Real.Gamma ((ℓ : ℝ) - 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2) := by
    have hsq := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by linarith)).le hconv 2
    rw [mul_pow, rpow_half_sq (Real.Gamma_pos_of_pos (by linarith)).le,
      rpow_half_sq (Real.Gamma_pos_of_pos (by linarith)).le] at hsq
    exact hsq
  have hGrec : Real.Gamma ((ℓ : ℝ) + 1 / 2) = ((ℓ : ℝ) - 1 / 2) * Real.Gamma ((ℓ : ℝ) - 1 / 2) := by
    have heq : (ℓ : ℝ) + 1 / 2 = ((ℓ : ℝ) - 1 / 2) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by linarith)]
  have hGsq2 : Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ≤ Real.Gamma ((ℓ : ℝ) + 1 / 2) ^ 2 := by
    calc
      Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2)
        ≤ Real.Gamma ((ℓ : ℝ) - 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2) * ((ℓ : ℝ) - 1 / 2) :=
            mul_le_mul_of_nonneg_right hGsq (by linarith)
      _ = (((ℓ : ℝ) - 1 / 2) * Real.Gamma ((ℓ : ℝ) - 1 / 2)) * Real.Gamma ((ℓ : ℝ) + 1 / 2) := by ring
      _ = Real.Gamma ((ℓ : ℝ) + 1 / 2) ^ 2 := by rw [← hGrec, sq]
  have hden_pos : 0 < 2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos ℓ)
    have := Real.pi_pos
    positivity
  calc
    ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
        (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))
      ≤ Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ)) :=
          div_le_div_of_nonneg_right h1 hden_pos.le
    _ ≤ binomHalfAbs ℓ := by
          unfold binomHalfAbs
          rw [risingFact_half_eq_Gamma ℓ]
          have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          have hpos_g : 0 < Real.Gamma ((ℓ : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
          have hpos_f : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
          have hpos_sq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
          have hpos_2l : 0 < 2 * (ℓ : ℝ) - 1 := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ.factorial : ℝ) * (2 * (ℓ : ℝ) - 1))
              = 2 * (ℓ.factorial : ℝ) * (Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2)) := by ring
            _ ≤ 2 * (ℓ.factorial : ℝ) * Real.Gamma ((ℓ : ℝ) + 1 / 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hGsq2 (by positivity)
            _ = Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi *
                  (2 * (Real.sqrt Real.pi ^ 2) * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) *
                    (ℓ.factorial : ℝ)) := by field_simp
            _ = Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi *
                  (2 * Real.pi * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) * (ℓ.factorial : ℝ)) := by
                  rw [hsqpi]

/-- Master series `∑_{ℓ=0}^∞ masterCoeff r ℓ * u^(2ℓ) = cosh(r arcsin u)` on `(-1, 1)`. -/
private lemma hasSum_masterCoeff_cosh_arcsin {r u : ℝ} (hr : 0 < r) (hu : |u| < 1) :
    HasSum (fun ℓ : ℕ => masterCoeff r ℓ * u ^ (2 * ℓ)) (Real.cosh (r * Real.arcsin u)) := by
  have hsh_pos : 0 < Real.sinh (Real.pi * r / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hbound_coeff : ∀ ℓ : ℕ, 1 ≤ ℓ → masterCoeff r ℓ ≤ r * Real.sinh (Real.pi * r / 2) * binomHalfAbs ℓ := by
    intro ℓ hℓ
    have h1 := Gamma_sq_div_le_binomHalfAbs hℓ r
    have h2 := masterCoeff_eq_Gamma hr ℓ
    have hle : masterCoeff r ℓ / Real.sinh (Real.pi * r / 2) ≤ r * binomHalfAbs ℓ := by
      rw [h2]
      calc
        r * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
            (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))
          = r * (‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
              (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))) := by ring
        _ ≤ r * binomHalfAbs ℓ := mul_le_mul_of_nonneg_left h1 hr.le
    exact (div_le_iff₀ hsh_pos).mp hle |>.trans_eq (by ring)
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, masterCoeff r ℓ ≤ C := by
    refine ⟨max 1 (r * Real.sinh (Real.pi * r / 2)), by positivity, fun ℓ => ?_⟩
    rcases ℓ with _ | ℓ
    · rw [masterCoeff_zero]; exact le_max_left _ _
    · have hb1 : binomHalfAbs (ℓ + 1) ≤ 1 := by
        have h := sum_le_hasSum ({ℓ} : Finset ℕ) (fun j _ => (binomHalfAbs_pos (Nat.succ_pos j)).le)
          hasSum_binomHalfAbs
        simpa using h
      exact (hbound_coeff (ℓ + 1) (Nat.succ_pos ℓ)).trans
        ((mul_le_of_le_one_right (by positivity) hb1).trans (le_max_right _ _))
  obtain ⟨C, hCpos, hCle⟩ := hC
  let S : ℝ → ℝ := fun x => ∑' ℓ : ℕ, masterCoeff r ℓ * x ^ (2 * ℓ)
  let S1 : ℝ → ℝ := fun x => ∑' ℓ : ℕ, (2 * (ℓ : ℝ)) * masterCoeff r ℓ * x ^ (2 * ℓ - 1)
  let S2 : ℝ → ℝ := fun x => ∑' ℓ : ℕ, (2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ) - 1) * masterCoeff r ℓ * x ^ (2 * ℓ - 2)
  have hS_summ : ∀ x : ℝ, |x| < 1 → Summable (fun ℓ : ℕ => masterCoeff r ℓ * x ^ (2 * ℓ)) := by
    intro x hx
    have hgeom : Summable (fun ℓ : ℕ => C * (|x| ^ 2) ^ ℓ) :=
      (summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [abs_nonneg x])).mul_left C
    refine Summable.of_norm_bounded hgeom fun ℓ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (masterCoeff_nonneg r ℓ), abs_pow, pow_mul]
    exact mul_le_mul_of_nonneg_right (hCle ℓ) (pow_nonneg (sq_nonneg _) _)
  have hS1_deriv : ∀ x : ℝ, |x| < 1 → HasDerivAt S (S1 x) x := by
    intro x hx
    set R := (|x| + 1) / 2 with hR_def
    have hR0 : 0 < R := by rw [hR_def]; linarith [abs_nonneg x]
    have hR1 : R < 1 := by rw [hR_def]; linarith
    have hxR : x ∈ Ioo (-R) R := by
      have := abs_lt.mp hx
      constructor <;> rw [hR_def] <;> linarith [le_abs_self x, neg_le_abs x]
    have hu1 : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ)) * C * R ^ (2 * ℓ - 1)) := by
      have h2 : Summable (fun ℓ : ℕ => (2 * C / R) * ((ℓ : ℝ) * (R ^ 2) ^ ℓ)) := by
        have hbase : Summable (fun ℓ : ℕ => (ℓ : ℝ) * (R ^ 2) ^ ℓ) := by
          have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R ^ 2) (by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]; nlinarith)
          simpa using this
        exact hbase.mul_left (2 * C / R)
      refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_) h2
      rcases ℓ with _ | ℓ
      · simp
      · have hpow : R ^ (2 * (ℓ + 1) - 1) = (R ^ 2) ^ (ℓ + 1) / R := by
          conv_rhs => rw [← pow_mul, show 2 * (ℓ + 1) = (2 * (ℓ + 1) - 1) + 1 by omega, pow_succ]
          field_simp [hR0.ne']
        rw [hpow]; ring_nf; exact le_rfl
    have hunif : TendstoUniformlyOn (fun N y => ∑ ℓ ∈ Finset.range N,
        (2 * (ℓ : ℝ)) * masterCoeff r ℓ * y ^ (2 * ℓ - 1)) S1 atTop (Ioo (-R) R) := by
      refine tendstoUniformlyOn_tsum_nat hu1 fun ℓ y hy => ?_
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ)),
        abs_of_nonneg (masterCoeff_nonneg r ℓ), abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCle ℓ) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg y) hyR _) (pow_nonneg (abs_nonneg y) _) (by positivity)
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif (Eventually.of_forall fun N y _ => ?_)
      (fun y hy => (hS_summ y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).hasSum.tendsto_sum_nat) hxR
    have hterm : ∀ ℓ ∈ Finset.range N, HasDerivAt (fun y : ℝ => masterCoeff r ℓ * y ^ (2 * ℓ))
        ((2 * (ℓ : ℝ)) * masterCoeff r ℓ * y ^ (2 * ℓ - 1)) y := by
      intro ℓ _
      have hp := (hasDerivAt_pow (2 * ℓ) y).const_mul (masterCoeff r ℓ)
      refine hp.congr_deriv ?_
      push_cast; ring
    simpa using HasDerivAt.fun_sum hterm
  have hS2_deriv : ∀ x : ℝ, |x| < 1 → HasDerivAt S1 (S2 x) x := by
    intro x hx
    set R := (|x| + 1) / 2 with hR_def
    have hR0 : 0 < R := by rw [hR_def]; linarith [abs_nonneg x]
    have hR1 : R < 1 := by rw [hR_def]; linarith
    have hxR : x ∈ Ioo (-R) R := by
      have := abs_lt.mp hx
      constructor <;> rw [hR_def] <;> linarith [le_abs_self x, neg_le_abs x]
    have hS1_summ : ∀ y : ℝ, |y| < 1 → Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ)) * masterCoeff r ℓ * y ^ (2 * ℓ - 1)) := by
      intro y hy
      set Ry := (|y| + 1) / 2 with hRy_def
      have hRy0 : 0 < Ry := by rw [hRy_def]; linarith [abs_nonneg y]
      have hRy1 : Ry < 1 := by rw [hRy_def]; linarith
      have hbase : Summable (fun ℓ : ℕ => (2 * C / Ry) * ((ℓ : ℝ) * (Ry ^ 2) ^ ℓ)) := by
        have hbase0 : Summable (fun ℓ : ℕ => (ℓ : ℝ) * (Ry ^ 2) ^ ℓ) := by
          have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := Ry ^ 2) (by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Ry)]; nlinarith)
          simpa using this
        exact hbase0.mul_left (2 * C / Ry)
      refine Summable.of_norm_bounded hbase fun ℓ => ?_
      rcases ℓ with _ | ℓ
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ)),
          abs_of_nonneg (masterCoeff_nonneg r (ℓ + 1)), abs_pow]
        have hyRy : |y| ≤ Ry := by rw [hRy_def]; linarith
        have hpow : Ry ^ (2 * (ℓ + 1) - 1) = (Ry ^ 2) ^ (ℓ + 1) / Ry := by
          conv_rhs => rw [← pow_mul, show 2 * (ℓ + 1) = (2 * (ℓ + 1) - 1) + 1 by omega, pow_succ]
          field_simp [hRy0.ne']
        calc
          2 * ((ℓ + 1 : ℕ) : ℝ) * masterCoeff r (ℓ + 1) * |y| ^ (2 * (ℓ + 1) - 1)
            ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) * C * Ry ^ (2 * (ℓ + 1) - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hCle (ℓ + 1)) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg y) hyRy _) (pow_nonneg (abs_nonneg y) _) (by positivity)
          _ = (2 * C / Ry) * (((ℓ + 1 : ℕ) : ℝ) * (Ry ^ 2) ^ (ℓ + 1)) := by rw [hpow]; ring
    have hu2 : Summable (fun ℓ : ℕ => (4 * C / R ^ 2) * ((ℓ : ℝ) ^ 2 * (R ^ 2) ^ ℓ)) := by
      have := summable_pow_mul_geometric_of_norm_lt_one 2 (r := R ^ 2) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]; nlinarith)
      exact this.mul_left (4 * C / R ^ 2)
    have hunif : TendstoUniformlyOn (fun N y => ∑ ℓ ∈ Finset.range N,
        (2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ) - 1) * masterCoeff r ℓ * y ^ (2 * ℓ - 2)) S2 atTop (Ioo (-R) R) := by
      refine tendstoUniformlyOn_tsum_nat hu2 fun ℓ y hy => ?_
      rcases ℓ with _ | ℓ
      · simp
      · have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hpos1 : (0 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ)),
          abs_of_nonneg hpos1, abs_of_nonneg (masterCoeff_nonneg r (ℓ + 1)), abs_pow]
        have hpow : R ^ (2 * (ℓ + 1) - 2) = (R ^ 2) ^ (ℓ + 1) / R ^ 2 := by
          conv_rhs => rw [← pow_mul, show 2 * (ℓ + 1) = (2 * (ℓ + 1) - 2) + 2 by omega, pow_add]
          field_simp [hR0.ne']
        have hlin : (2 * ((ℓ + 1 : ℕ) : ℝ)) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) ≤ 4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ + 1)]
        calc
          2 * ((ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * masterCoeff r (ℓ + 1) * |y| ^ (2 * (ℓ + 1) - 2)
            ≤ 4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * C * R ^ (2 * (ℓ + 1) - 2) :=
              mul_le_mul (mul_le_mul hlin (hCle (ℓ + 1)) (masterCoeff_nonneg r _) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg y) hyR _) (pow_nonneg (abs_nonneg y) _) (by positivity)
          _ = (4 * C / R ^ 2) * (((ℓ + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2) ^ (ℓ + 1)) := by rw [hpow]; ring
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif (Eventually.of_forall fun N y _ => ?_)
      (fun y hy => (hS1_summ y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).hasSum.tendsto_sum_nat) hxR
    have hterm : ∀ ℓ ∈ Finset.range N,
        HasDerivAt (fun y : ℝ => (2 * (ℓ : ℝ)) * masterCoeff r ℓ * y ^ (2 * ℓ - 1))
          ((2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ) - 1) * masterCoeff r ℓ * y ^ (2 * ℓ - 2)) y := by
      intro ℓ _
      rcases ℓ with _ | ℓ
      · simpa using hasDerivAt_const y (0 : ℝ)
      · have hp := (hasDerivAt_pow (2 * (ℓ + 1) - 1) y).const_mul ((2 * ((ℓ + 1 : ℕ) : ℝ)) * masterCoeff r (ℓ + 1))
        refine hp.congr_deriv ?_
        have hsub1 : (2 * (ℓ + 1) - 1 - 1 : ℕ) = 2 * (ℓ + 1) - 2 := by omega
        have hcast : ((2 * (ℓ + 1) - 1 : ℕ) : ℝ) = 2 * ((ℓ + 1 : ℕ) : ℝ) - 1 := by
          have hle : 1 ≤ 2 * (ℓ + 1) := by omega
          rw [Nat.cast_sub hle]; push_cast; ring
        rw [hsub1, hcast]
        ring
    simpa using HasDerivAt.fun_sum hterm
  have hODE : ∀ x : ℝ, |x| < 1 → (1 - x ^ 2) * S2 x - x * S1 x = r ^ 2 * S x := by
    intro x hx
    set R := (|x| + 1) / 2 with hR_def
    have hR0 : 0 < R := by rw [hR_def]; linarith [abs_nonneg x]
    have hR1 : R < 1 := by rw [hR_def]; linarith
    have hxR : |x| ≤ R := by rw [hR_def]; linarith
    have hsumm_S2 : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ) - 1) * masterCoeff r ℓ * x ^ (2 * ℓ - 2)) := by
      have hu2 : Summable (fun ℓ : ℕ => (4 * C / R ^ 2) * ((ℓ : ℝ) ^ 2 * (R ^ 2) ^ ℓ)) := by
        have := summable_pow_mul_geometric_of_norm_lt_one 2 (r := R ^ 2) (by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]; nlinarith)
        exact this.mul_left (4 * C / R ^ 2)
      refine Summable.of_norm_bounded hu2 fun ℓ => ?_
      rcases ℓ with _ | ℓ
      · simp
      · have hpos1 : (0 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ)),
          abs_of_nonneg hpos1, abs_of_nonneg (masterCoeff_nonneg r (ℓ + 1)), abs_pow]
        have hpow : R ^ (2 * (ℓ + 1) - 2) = (R ^ 2) ^ (ℓ + 1) / R ^ 2 := by
          conv_rhs => rw [← pow_mul, show 2 * (ℓ + 1) = (2 * (ℓ + 1) - 2) + 2 by omega, pow_add]
          field_simp [hR0.ne']
        have hlin : (2 * ((ℓ + 1 : ℕ) : ℝ)) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) ≤ 4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ + 1)]
        calc
          2 * ((ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * masterCoeff r (ℓ + 1) * |x| ^ (2 * (ℓ + 1) - 2)
            ≤ 4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * C * R ^ (2 * (ℓ + 1) - 2) :=
              mul_le_mul (mul_le_mul hlin (hCle (ℓ + 1)) (masterCoeff_nonneg r _) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg x) hxR _) (pow_nonneg (abs_nonneg x) _) (by positivity)
          _ = (4 * C / R ^ 2) * (((ℓ + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2) ^ (ℓ + 1)) := by rw [hpow]; ring
    have hsumm_S1 : Summable (fun ℓ : ℕ => (2 * (ℓ : ℝ)) * masterCoeff r ℓ * x ^ (2 * ℓ - 1)) := by
      have hu1 : Summable (fun ℓ : ℕ => (2 * C / R) * ((ℓ : ℝ) * (R ^ 2) ^ ℓ)) := by
        have hu10 : Summable (fun ℓ : ℕ => (ℓ : ℝ) * (R ^ 2) ^ ℓ) := by
          have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R ^ 2) (by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)]; nlinarith)
          simpa using this
        exact hu10.mul_left (2 * C / R)
      refine Summable.of_norm_bounded hu1 fun ℓ => ?_
      rcases ℓ with _ | ℓ
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ)),
          abs_of_nonneg (masterCoeff_nonneg r (ℓ + 1)), abs_pow]
        have hpow : R ^ (2 * (ℓ + 1) - 1) = (R ^ 2) ^ (ℓ + 1) / R := by
          conv_rhs => rw [← pow_mul, show 2 * (ℓ + 1) = (2 * (ℓ + 1) - 1) + 1 by omega, pow_succ]
          field_simp [hR0.ne']
        calc
          2 * ((ℓ + 1 : ℕ) : ℝ) * masterCoeff r (ℓ + 1) * |x| ^ (2 * (ℓ + 1) - 1)
            ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) * C * R ^ (2 * (ℓ + 1) - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hCle (ℓ + 1)) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg x) hxR _) (pow_nonneg (abs_nonneg x) _) (by positivity)
          _ = (2 * C / R) * (((ℓ + 1 : ℕ) : ℝ) * (R ^ 2) ^ (ℓ + 1)) := by rw [hpow]; ring
    have hS2_shift : S2 x = ∑' ℓ : ℕ, (4 * (ℓ : ℝ) ^ 2 + r ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ) := by
      dsimp only [S2]
      rw [hsumm_S2.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
      refine tsum_congr fun ℓ => ?_
      rw [masterCoeff_succ]
      have hsub : 2 * (ℓ + 1) - 2 = 2 * ℓ := by omega
      rw [hsub]
      have hne1 : ((2 * ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hne1 hne2 ⊢
      field_simp
      ring
    have hS2_shift_summ : Summable (fun ℓ : ℕ => (4 * (ℓ : ℝ) ^ 2 + r ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ)) := by
      have hshift := (summable_nat_add_iff 1).mpr hsumm_S2
      refine hshift.congr fun ℓ => ?_
      rw [masterCoeff_succ]
      have hsub : 2 * (ℓ + 1) - 2 = 2 * ℓ := by omega
      rw [hsub]
      have hne1 : ((2 * ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hne1 hne2 ⊢
      field_simp
      ring
    have htail_summ : Summable (fun ℓ : ℕ => (4 * (ℓ : ℝ) ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ)) := by
      have h1 := hsumm_S2.mul_left (x ^ 2)
      have h2 := hsumm_S1.mul_left x
      refine (h1.add h2).congr fun ℓ => ?_
      rcases ℓ with _ | ℓ
      · simp
      · have he1 : x ^ 2 * x ^ (2 * (ℓ + 1) - 2) = x ^ (2 * (ℓ + 1)) := by
          rw [← pow_add]; congr 1; omega
        have he2 : x * x ^ (2 * (ℓ + 1) - 1) = x ^ (2 * (ℓ + 1)) := by
          rw [← pow_succ']; congr 1
        calc
          x ^ 2 * (2 * ((ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * masterCoeff r (ℓ + 1) * x ^ (2 * (ℓ + 1) - 2)) +
              x * (2 * ((ℓ + 1 : ℕ) : ℝ) * masterCoeff r (ℓ + 1) * x ^ (2 * (ℓ + 1) - 1))
            = 2 * ((ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * masterCoeff r (ℓ + 1) * (x ^ 2 * x ^ (2 * (ℓ + 1) - 2)) +
              2 * ((ℓ + 1 : ℕ) : ℝ) * masterCoeff r (ℓ + 1) * (x * x ^ (2 * (ℓ + 1) - 1)) := by ring
          _ = _ := by rw [he1, he2]; ring
    have htail_eq : x ^ 2 * S2 x + x * S1 x = ∑' ℓ : ℕ, (4 * (ℓ : ℝ) ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ) := by
      dsimp only [S2, S1]
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hsumm_S2.mul_left (x ^ 2)).tsum_add (hsumm_S1.mul_left x)]
      refine tsum_congr fun ℓ => ?_
      rcases ℓ with _ | ℓ
      · simp
      · have he1 : x ^ 2 * x ^ (2 * (ℓ + 1) - 2) = x ^ (2 * (ℓ + 1)) := by
          rw [← pow_add]; congr 1; omega
        have he2 : x * x ^ (2 * (ℓ + 1) - 1) = x ^ (2 * (ℓ + 1)) := by
          rw [← pow_succ']; congr 1
        calc
          x ^ 2 * (2 * ((ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * masterCoeff r (ℓ + 1) * x ^ (2 * (ℓ + 1) - 2)) +
              x * (2 * ((ℓ + 1 : ℕ) : ℝ) * masterCoeff r (ℓ + 1) * x ^ (2 * (ℓ + 1) - 1))
            = 2 * ((ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * masterCoeff r (ℓ + 1) * (x ^ 2 * x ^ (2 * (ℓ + 1) - 2)) +
              2 * ((ℓ + 1 : ℕ) : ℝ) * masterCoeff r (ℓ + 1) * (x * x ^ (2 * (ℓ + 1) - 1)) := by ring
          _ = _ := by rw [he1, he2]; ring
    calc
      (1 - x ^ 2) * S2 x - x * S1 x = S2 x - (x ^ 2 * S2 x + x * S1 x) := by ring
      _ = (∑' ℓ : ℕ, (4 * (ℓ : ℝ) ^ 2 + r ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ)) -
          (∑' ℓ : ℕ, (4 * (ℓ : ℝ) ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ)) := by rw [htail_eq, hS2_shift]
      _ = ∑' ℓ : ℕ, ((4 * (ℓ : ℝ) ^ 2 + r ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ) -
            (4 * (ℓ : ℝ) ^ 2) * masterCoeff r ℓ * x ^ (2 * ℓ)) := (hS2_shift_summ.tsum_sub htail_summ).symm
      _ = ∑' ℓ : ℕ, r ^ 2 * (masterCoeff r ℓ * x ^ (2 * ℓ)) := tsum_congr fun ℓ => by ring
      _ = r ^ 2 * S x := tsum_mul_left
  -- Wronskian uniqueness on t ∈ (-π/2, π/2): h(t) = S(sin t) equals cosh(r t)
  let h : ℝ → ℝ := fun t => S (Real.sin t)
  let h' : ℝ → ℝ := fun t => Real.cos t * S1 (Real.sin t)
  have hsin_lt : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), |Real.sin t| < 1 := by
    intro t ht
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
    have hsq := Real.sin_sq_add_cos_sq t
    have hlt : Real.sin t ^ 2 < 1 := by nlinarith [sq_pos_of_pos hcos_pos]
    rw [abs_lt]
    constructor <;> nlinarith
  have hh_deriv : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt h (h' t) t := by
    intro t ht
    have hd := (hS1_deriv (Real.sin t) (hsin_lt t ht)).comp t (Real.hasDerivAt_sin t)
    simpa [h, h', Function.comp_def, mul_comm] using hd
  have hh'_deriv : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt h' (r ^ 2 * h t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun x => S1 (Real.sin x)) (S2 (Real.sin t) * Real.cos t) t :=
      (hS2_deriv (Real.sin t) (hsin_lt t ht)).comp t (Real.hasDerivAt_sin t)
    have hd := (Real.hasDerivAt_cos t).fun_mul hd1
    refine hd.congr_deriv ?_
    have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    have hode := hODE (Real.sin t) (hsin_lt t ht)
    calc
      -Real.sin t * S1 (Real.sin t) + Real.cos t * (S2 (Real.sin t) * Real.cos t)
        = (Real.cos t ^ 2) * S2 (Real.sin t) - Real.sin t * S1 (Real.sin t) := by ring
      _ = (1 - Real.sin t ^ 2) * S2 (Real.sin t) - Real.sin t * S1 (Real.sin t) := by rw [hcs]
      _ = r ^ 2 * h t := hode
  let w : ℝ → ℝ := fun t => h t - Real.cosh (r * t)
  let w' : ℝ → ℝ := fun t => h' t - r * Real.sinh (r * t)
  have hw_deriv : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt w (w' t) t := by
    intro t ht
    have hc : HasDerivAt (fun x => Real.cosh (r * x)) (r * Real.sinh (r * t)) t := by
      have := (Real.hasDerivAt_cosh (r * t)).comp t ((hasDerivAt_id t).const_mul r)
      simpa [Function.comp_def, mul_comm] using this
    exact (hh_deriv t ht).fun_sub hc
  have hw'_deriv : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt w' (r ^ 2 * w t) t := by
    intro t ht
    have hs : HasDerivAt (fun x => r * Real.sinh (r * x)) (r ^ 2 * Real.cosh (r * t)) t := by
      have := ((Real.hasDerivAt_sinh (r * t)).comp t ((hasDerivAt_id t).const_mul r)).const_mul r
      refine this.congr_deriv ?_; ring
    refine ((hh'_deriv t ht).fun_sub hs).congr_deriv ?_
    dsimp only [w]; ring
  have hS0 : S 0 = 1 := by
    dsimp only [S]
    rw [tsum_eq_single 0]
    · simp [masterCoeff_zero]
    · intro ℓ hℓ
      have hpos : 2 * ℓ ≠ 0 := by omega
      simp [zero_pow hpos]
  have hS10 : S1 0 = 0 := by
    dsimp only [S1]
    have h0 : ∀ ℓ : ℕ, (2 * (ℓ : ℝ)) * masterCoeff r ℓ * (0 : ℝ) ^ (2 * ℓ - 1) = 0 := by
      intro ℓ
      rcases ℓ with _ | ℓ
      · simp
      · have hpos : 2 * (ℓ + 1) - 1 ≠ 0 := by omega
        simp [zero_pow hpos]
    simp_rw [h0]
    exact tsum_zero
  have hw0 : w 0 = 0 := by simp [w, h, hS0]
  have hw'0 : w' 0 = 0 := by simp [w', h', hS10]
  have h0mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by positivity⟩
  let E : ℝ → ℝ := fun t => Real.exp (-(r * t)) * (w' t + r * w t)
  let Fm : ℝ → ℝ := fun t => Real.exp (r * t) * (w' t - r * w t)
  have hconst_Ioo : ∀ (g : ℝ → ℝ), (∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt g 0 t) →
      ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), g t = g 0 := by
    intro g hdg t ht
    rcases lt_trichotomy 0 t with hlt | rfl | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
        (fun z hz => (hdg z ⟨lt_of_lt_of_le h0mem.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩).continuousAt.continuousWithinAt)
        (fun z hz => hdg z ⟨lt_trans h0mem.1 hz.1, lt_trans hz.2 ht.2⟩)
      have hne : t - 0 ≠ 0 := by linarith
      have h0 : g t - g 0 = 0 := by
        have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
        exact this
      linarith
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hgt
        (fun z hz => (hdg z ⟨lt_of_lt_of_le ht.1 hz.1, lt_of_le_of_lt hz.2 h0mem.2⟩).continuousAt.continuousWithinAt)
        (fun z hz => hdg z ⟨lt_trans ht.1 hz.1, lt_trans hz.2 h0mem.2⟩)
      have hne : 0 - t ≠ 0 := by linarith
      have h0 : g 0 - g t = 0 := by
        have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
        exact this
      linarith
  have hE0 : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), E t = 0 := by
    have hdE : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt E 0 t := by
      intro t ht
      have he : HasDerivAt (fun x => Real.exp (-(r * x))) (-r * Real.exp (-(r * t))) t := by
        have := (((hasDerivAt_id t).const_mul r).neg).exp
        refine this.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
      have hbr : HasDerivAt (fun x => w' x + r * w x) (r ^ 2 * w t + r * w' t) t :=
        (hw'_deriv t ht).fun_add ((hw_deriv t ht).const_mul r)
      refine (he.fun_mul hbr).congr_deriv ?_; ring
    intro t ht
    rw [hconst_Ioo E hdE t ht]
    simp [E, hw0, hw'0]
  have hF0 : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Fm t = 0 := by
    have hdF : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt Fm 0 t := by
      intro t ht
      have he : HasDerivAt (fun x => Real.exp (r * x)) (r * Real.exp (r * t)) t := by
        have := ((hasDerivAt_id t).const_mul r).exp
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have hbr : HasDerivAt (fun x => w' x - r * w x) (r ^ 2 * w t - r * w' t) t :=
        (hw'_deriv t ht).fun_sub ((hw_deriv t ht).const_mul r)
      refine (he.fun_mul hbr).congr_deriv ?_; ring
    intro t ht
    rw [hconst_Ioo Fm hdF t ht]
    simp [Fm, hw0, hw'0]
  have harcsin_mem : Real.arcsin u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_lt.mp hu
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr this.1, Real.arcsin_lt_pi_div_two.mpr this.2⟩
  have hE_u := hE0 (Real.arcsin u) harcsin_mem
  have hF_u := hF0 (Real.arcsin u) harcsin_mem
  have h1 : w' (Real.arcsin u) + r * w (Real.arcsin u) = 0 :=
    (mul_eq_zero.mp hE_u).resolve_left (Real.exp_pos _).ne'
  have h2 : w' (Real.arcsin u) - r * w (Real.arcsin u) = 0 :=
    (mul_eq_zero.mp hF_u).resolve_left (Real.exp_pos _).ne'
  have hw_u : w (Real.arcsin u) = 0 := by nlinarith
  have hSu : S u = Real.cosh (r * Real.arcsin u) := by
    have hsin : Real.sin (Real.arcsin u) = u :=
      Real.sin_arcsin (abs_lt.mp hu).1.le (abs_lt.mp hu).2.le
    have : h (Real.arcsin u) = Real.cosh (r * Real.arcsin u) := sub_eq_zero.mp hw_u
    simpa [h, hsin] using this
  rw [← hSu]
  exact (hS_summ u hu).hasSum

/-- Lemma 1: Master Trigonometric-Laplace Expansion for `e^{-r θ}` on `θ ∈ (0, π/2)`. -/
private lemma hasSum_exp_neg_mul {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    HasSum (fun ℓ : ℕ =>
        r * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
          (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
          (Real.cos θ ^ (2 * (ℓ + 1)) - Real.exp (-(Real.pi * r / 2)) * Real.sin θ ^ (2 * (ℓ + 1))))
      (Real.exp (-(r * θ)) - (1 - Real.exp (-(Real.pi * r / 2))) / Real.sinh (Real.pi * r / 2)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin_lt : |Real.sin θ| < 1 := by
    rw [abs_of_pos hsin_pos]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_pos hcos_pos]
  have hcos_lt : |Real.cos θ| < 1 := by
    rw [abs_of_pos hcos_pos]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_pos hsin_pos]
  have hs1 := hasSum_masterCoeff_cosh_arcsin hr hcos_lt
  have hs2 := hasSum_masterCoeff_cosh_arcsin hr hsin_lt
  have harcsin_cos : Real.arcsin (Real.cos θ) = Real.pi / 2 - θ := by
    rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.1])]
  have harcsin_sin : Real.arcsin (Real.sin θ) = θ :=
    Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le
  rw [harcsin_cos] at hs1
  rw [harcsin_sin] at hs2
  have hs1' := (hasSum_nat_add_iff' 1).mpr hs1
  have hs2' := (hasSum_nat_add_iff' 1).mpr hs2
  simp only [Finset.sum_range_one, masterCoeff_zero, mul_zero, pow_zero, mul_one] at hs1' hs2'
  have hcomb := (hs1'.sub (hs2'.mul_left (Real.exp (-(Real.pi * r / 2))))).div_const (Real.sinh (Real.pi * r / 2))
  have hsh_pos : 0 < Real.sinh (Real.pi * r / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have htrig : (Real.cosh (r * (Real.pi / 2 - θ)) - 1 -
      Real.exp (-(Real.pi * r / 2)) * (Real.cosh (r * θ) - 1)) / Real.sinh (Real.pi * r / 2) =
      Real.exp (-(r * θ)) - (1 - Real.exp (-(Real.pi * r / 2))) / Real.sinh (Real.pi * r / 2) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq]
    have h1 : Real.exp (r * (Real.pi / 2 - θ)) = Real.exp (Real.pi * r / 2) * Real.exp (-(r * θ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(r * (Real.pi / 2 - θ))) = Real.exp (-(Real.pi * r / 2)) * Real.exp (r * θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (Real.pi * r / 2) - Real.exp (-(Real.pi * r / 2)) ≠ 0 := by
      have hsh' : Real.sinh (Real.pi * r / 2) ≠ 0 := hsh_pos.ne'
      rw [Real.sinh_eq] at hsh'
      intro h0; apply hsh'; rw [h0, zero_div]
    rw [h1, h2]
    field_simp [h4]
    ring
  rw [htrig] at hcomb
  refine hcomb.congr_fun fun ℓ => ?_
  have heq := masterCoeff_eq_Gamma hr (ℓ + 1)
  rw [← heq]
  ring

/-! ### Section 4: Wendel's Inequality, Lemma 2, Lemma 3, Lemma 7(a, b), and Odd-Degree Positivity -/

/-- Wendel's upper bound: `Γ(w + θ) ≤ w^θ Γ(w)` for `w > 0, θ ∈ [0, 1]`. -/
private lemma wendel_upper {w θ : ℝ} (hw : 0 < w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.Gamma (w + θ) ≤ w ^ θ * Real.Gamma w := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθlt
  · rw [Real.Gamma_add_one hw.ne', Real.rpow_one]
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := w) (t := w + 1) (a := 1 - θ) (b := θ) hw (by linarith) (by linarith) hθpos (by ring)
  have harg : (1 - θ) * w + θ * (w + 1) = w + θ := by ring
  rw [harg, Real.Gamma_add_one hw.ne', Real.mul_rpow hw.le (Real.Gamma_pos_of_pos hw).le] at hconv
  have hG : Real.Gamma w ^ (1 - θ) * Real.Gamma w ^ θ = Real.Gamma w := by
    rw [← Real.rpow_add (Real.Gamma_pos_of_pos hw), sub_add_cancel, Real.rpow_one]
  calc
    Real.Gamma (w + θ) ≤ Real.Gamma w ^ (1 - θ) * (w ^ θ * Real.Gamma w ^ θ) := hconv
    _ = w ^ θ * (Real.Gamma w ^ (1 - θ) * Real.Gamma w ^ θ) := by ring
    _ = w ^ θ * Real.Gamma w := by rw [hG]

/-- Wendel's lower bound: `w / (w + θ)^(1 - θ) * Γ(w) ≤ Γ(w + θ)` for `w > 0, θ ∈ [0, 1]`. -/
private lemma wendel_lower {w θ : ℝ} (hw : 0 < w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    w / (w + θ) ^ (1 - θ) * Real.Gamma w ≤ Real.Gamma (w + θ) := by
  have hup := wendel_upper (w := w + θ) (θ := 1 - θ) (by linarith) (by linarith) (by linarith)
  have harg : w + θ + (1 - θ) = w + 1 := by ring
  rw [harg, Real.Gamma_add_one hw.ne'] at hup
  have hpos : 0 < (w + θ) ^ (1 - θ) := Real.rpow_pos_of_pos (by linarith) _
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

private def gammaNorm (s : ℝ) : ℝ :=
  if s = 0 then 1 else |Real.Gamma s|

private def kappaVal (s : ℝ) : ℝ :=
  if s = 0 then 2 / Real.pi else |s| * (Real.pi / 2) ^ (-s - 1)

private def A_coeff (s : ℝ) (ℓ : ℕ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) /
    (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s)

private def B_coeff (s : ℝ) (ℓ : ℕ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(Real.pi * r / 2)) *
      ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) /
    (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s)

private def gSeq (s : ℝ) (ℓ : ℕ) : ℝ :=
  Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2) /
    (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + s / 2))

private def hSeq (s : ℝ) (ℓ : ℕ) : ℝ :=
  2 * (2 / Real.pi) ^ s * (risingFact ((s + 1) / 2) ℓ / risingFact (1 / 2 : ℝ) ℓ) *
    (4 / Real.pi ^ 2) ^ ℓ

private lemma gammaNorm_pos {s : ℝ} (hs : -1 < s) : 0 < gammaNorm s := by
  unfold gammaNorm
  split_ifs with hs0
  · exact zero_lt_one
  · refine abs_pos.mpr (Real.Gamma_ne_zero fun m hm => ?_)
    rcases m with _ | m
    · simp at hm; exact hs0 hm
    · push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma kappaVal_pos {s : ℝ} : 0 < kappaVal s := by
  unfold kappaVal
  split_ifs with hs0
  · positivity
  · have h1 : 0 < |s| := abs_pos.mpr hs0
    have h2 : 0 < (Real.pi / 2) ^ (-s - 1) := Real.rpow_pos_of_pos (by positivity) _
    positivity

private lemma Gamma_add_one_div_gammaNorm {s : ℝ} (hs : -1 < s) :
    Real.Gamma (s + 1) / gammaNorm s = if s = 0 then 1 else |s| := by
  unfold gammaNorm
  split_ifs with hs0
  · subst hs0; simp [Real.Gamma_one]
  · rw [Real.Gamma_add_one hs0]
    by_cases hpos : 0 < s
    · have hGpos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hpos
      rw [abs_of_pos hpos, abs_of_pos hGpos, mul_div_cancel_right₀ _ hGpos.ne']
    · have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
      have hG1 : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
      rw [Real.Gamma_add_one hs0] at hG1
      have hGneg : Real.Gamma s < 0 := by nlinarith
      rw [abs_of_neg hsneg, abs_of_neg hGneg]
      have hne : Real.Gamma s ≠ 0 := hGneg.ne
      field_simp

/-- Helper integrals on `(0, ∞)`: `∫ r^s e^{-c r} dr = c^{-(s+1)} Γ(s+1)` and Gaussian `∫ r^s e^{-c r²} dr`. -/
private lemma integrableOn_rpow_mul_exp_neg_mul {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ s * Real.exp (-(c * r))) (Ioi (0 : ℝ)) := by
  have himg : (fun r : ℝ => c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
    · intro hu; exact ⟨u / c, div_pos hu hc, mul_div_cancel₀ u hc.ne'⟩
  have hG := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => c * r) c (Ioi 0) r :=
    fun r _ => by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s + 1 - 1)) ((fun r : ℝ => c * r) '' Ioi (0 : ℝ)) := by
    rw [himg]; exact hG
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hc.le)] at h1
  have h2 := h1.const_mul ((c * c ^ s)⁻¹)
  refine IntegrableOn.congr_fun h2 (fun r hr => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, add_sub_cancel_right]
  rw [Real.mul_rpow hc.le (mem_Ioi.mp hr).le]
  have hne : c * c ^ s ≠ 0 := by positivity
  field_simp

private lemma integral_Ioi_rpow_mul_exp_neg_mul {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r)) = c ^ (-(s + 1)) * Real.Gamma (s + 1) := by
  have himg : (fun r : ℝ => c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
    · intro hu; exact ⟨u / c, div_pos hu hc, mul_div_cancel₀ u hc.ne'⟩
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => c * r) c (Ioi 0) r :=
    fun r _ => by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt
  have hG : Real.Gamma (s + 1) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ s := by
    simp [Real.Gamma_eq_integral (by linarith : 0 < s + 1)]
  rw [← himg] at hG
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hc.le)] at hG
  have hcongr : ∫ r in Ioi (0 : ℝ), c • (Real.exp (-(c * r)) * (c * r) ^ s) =
      c ^ (s + 1) * ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [smul_eq_mul]
    rw [Real.mul_rpow hc.le (mem_Ioi.mp hr).le, Real.rpow_add hc, Real.rpow_one]
    ring
  rw [hcongr] at hG
  rw [Real.rpow_neg hc.le]
  have hne : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  calc
    ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r))
      = (c ^ (s + 1))⁻¹ * (c ^ (s + 1) * ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r))) := by field_simp
    _ = (c ^ (s + 1))⁻¹ * Real.Gamma (s + 1) := by rw [← hG]

private lemma integrableOn_rpow_mul_exp_neg_sq {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ s * Real.exp (-(c * r ^ 2))) (Ioi (0 : ℝ)) := by
  have himg : (fun r : ℝ => c * r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu; refine ⟨Real.sqrt (u / c), Real.sqrt_pos.mpr (div_pos hu hc), ?_⟩
      rw [Real.sq_sqrt (div_pos hu hc).le, mul_div_cancel₀ u hc.ne']
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => c * r ^ 2) (2 * c * r) (Ioi 0) r :=
    fun r _ => by
      have := ((hasDerivAt_pow 2 r).const_mul c).hasDerivWithinAt (s := Ioi 0)
      refine this.congr_deriv ?_; ring
  have hmono : MonotoneOn (fun r : ℝ => c * r ^ 2) (Ioi 0) :=
    fun x hx y _ hxy => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ioi.mp hx).le hxy 2) hc.le
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((s + 1) / 2 - 1)) ((fun r : ℝ => c * r ^ 2) '' Ioi (0 : ℝ)) := by
    rw [himg]; exact Real.GammaIntegral_convergent (s := (s + 1) / 2) (by linarith)
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono] at hG
  have h2 := hG.const_mul ((2 * c ^ ((s + 1) / 2))⁻¹)
  refine IntegrableOn.congr_fun h2 (fun r hr => ?_) measurableSet_Ioi
  have hrpos : 0 < r := mem_Ioi.mp hr
  simp only [smul_eq_mul]
  have hr2 : (r ^ 2) ^ ((s + 1) / 2 - 1) = r ^ (s - 1) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le, Nat.cast_ofNat]
    congr 1; ring
  rw [Real.mul_rpow hc.le (sq_nonneg r), hr2]
  have hexp2 : c * c ^ ((s + 1) / 2 - 1) = c ^ ((s + 1) / 2) := by
    rw [mul_rpow_eq_add_one hc]; congr 1; ring
  have hexp3 : r * r ^ (s - 1) = r ^ s := by
    rw [mul_rpow_eq_add_one hrpos]; congr 1; ring
  have hne : (2 : ℝ) * c ^ ((s + 1) / 2) ≠ 0 := by positivity
  calc
    (2 * c ^ ((s + 1) / 2))⁻¹ * (2 * c * r * (Real.exp (-(c * r ^ 2)) * (c ^ ((s + 1) / 2 - 1) * r ^ (s - 1))))
      = (2 * c ^ ((s + 1) / 2))⁻¹ * (2 * (c * c ^ ((s + 1) / 2 - 1)) * (r * r ^ (s - 1)) * Real.exp (-(c * r ^ 2))) := by ring
    _ = (2 * c ^ ((s + 1) / 2))⁻¹ * (2 * c ^ ((s + 1) / 2) * r ^ s * Real.exp (-(c * r ^ 2))) := by rw [hexp2, hexp3]
    _ = r ^ s * Real.exp (-(c * r ^ 2)) := by field_simp

private lemma integral_Ioi_rpow_mul_exp_neg_sq {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r ^ 2)) =
      (1 / 2 : ℝ) * c ^ (-((s + 1) / 2)) * Real.Gamma ((s + 1) / 2) := by
  have himg : (fun r : ℝ => c * r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu; refine ⟨Real.sqrt (u / c), Real.sqrt_pos.mpr (div_pos hu hc), ?_⟩
      rw [Real.sq_sqrt (div_pos hu hc).le, mul_div_cancel₀ u hc.ne']
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => c * r ^ 2) (2 * c * r) (Ioi 0) r :=
    fun r _ => by
      have := ((hasDerivAt_pow 2 r).const_mul c).hasDerivWithinAt (s := Ioi 0)
      refine this.congr_deriv ?_; ring
  have hmono : MonotoneOn (fun r : ℝ => c * r ^ 2) (Ioi 0) :=
    fun x hx y _ hxy => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ioi.mp hx).le hxy 2) hc.le
  have hG : Real.Gamma ((s + 1) / 2) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((s + 1) / 2 - 1) :=
    Real.Gamma_eq_integral (by linarith)
  rw [← himg] at hG
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono] at hG
  have hcongr : ∫ r in Ioi (0 : ℝ), (2 * c * r) • (Real.exp (-(c * r ^ 2)) * (c * r ^ 2) ^ ((s + 1) / 2 - 1)) =
      (2 * c ^ ((s + 1) / 2)) * ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    simp only [smul_eq_mul]
    have hr2 : (r ^ 2) ^ ((s + 1) / 2 - 1) = r ^ (s - 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le, Nat.cast_ofNat]
      congr 1; ring
    rw [Real.mul_rpow hc.le (sq_nonneg r), hr2]
    have hexp2 : c * c ^ ((s + 1) / 2 - 1) = c ^ ((s + 1) / 2) := by
      rw [mul_rpow_eq_add_one hc]; congr 1; ring
    have hexp3 : r * r ^ (s - 1) = r ^ s := by
      rw [mul_rpow_eq_add_one hrpos]; congr 1; ring
    calc
      2 * c * r * (Real.exp (-(c * r ^ 2)) * (c ^ ((s + 1) / 2 - 1) * r ^ (s - 1)))
        = 2 * (c * c ^ ((s + 1) / 2 - 1)) * (r * r ^ (s - 1)) * Real.exp (-(c * r ^ 2)) := by ring
      _ = 2 * c ^ ((s + 1) / 2) * (r ^ s * Real.exp (-(c * r ^ 2))) := by rw [hexp2, hexp3]; ring
  rw [hcongr] at hG
  rw [Real.rpow_neg hc.le]
  have hne : 2 * c ^ ((s + 1) / 2) ≠ 0 := by positivity
  calc
    ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r ^ 2))
      = (2 * c ^ ((s + 1) / 2))⁻¹ * ((2 * c ^ ((s + 1) / 2)) * ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(c * r ^ 2))) := by field_simp
    _ = (2 * c ^ ((s + 1) / 2))⁻¹ * Real.Gamma ((s + 1) / 2) := by rw [← hG]
    _ = (1 / 2 : ℝ) * (c ^ ((s + 1) / 2))⁻¹ * Real.Gamma ((s + 1) / 2) := by ring

/-- Bounds on `phiFn(u) = 2u arctan u - log(1 + u²)`. -/
private lemma phiFn_ge_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 / 2 ≤ phiFn u := by
  let f : ℝ → ℝ := fun x => phiFn x - x ^ 2 / 2
  have hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (2 * Real.arctan x - x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x * Real.arctan x)
        (2 * Real.arctan x + 2 * x * (1 + x ^ 2)⁻¹) x := by
      have ha := ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_mul (Real.hasDerivAt_arctan x)
      refine ha.congr_deriv ?_; simp only [id_eq]; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) ((2 * x) / (1 + x ^ 2)) x := by
      have hp : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      exact hp.log (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      refine this.congr_deriv ?_; ring
    refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
    have hne : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * Real.arctan x - x := by
    intro x hx
    -- Concavity/derivative of g(x) = 2 arctan x - x: g'(x) = 2/(1+x²) - 1 ≥ 0 on [0, 1]!
    let g : ℝ → ℝ := fun y => 2 * Real.arctan y - y
    have hg_deriv : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt g (2 * (1 + y ^ 2)⁻¹ - 1) y := fun y _ =>
      (((Real.hasDerivAt_arctan y).const_mul 2).fun_sub (hasDerivAt_id y)).congr_deriv (by simp [one_div])
    have hmono : MonotoneOn g (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun y hy => (hg_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hg_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      have hy' : y ∈ Icc (0 : ℝ) 1 := interior_subset hy
      rw [(hg_deriv y hy').deriv]
      have hsq : 1 + y ^ 2 ≤ 2 := by nlinarith [hy'.1, hy'.2]
      have hpos : 0 < 1 + y ^ 2 := by positivity
      rw [sub_nonneg, ← div_eq_mul_inv, one_le_div hpos]
      exact hsq
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
    simpa [g] using h0
  have hmono_f : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hf_deriv x (interior_subset hx)).deriv]; exact hf_nonneg x (interior_subset hx))
  have h0 := hmono_f ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simpa [f, phiFn] using h0

private lemma phiFn_ge_linear {u : ℝ} (hu1 : 1 ≤ u) :
    Real.pi / 2 * u - Real.log 2 ≤ phiFn u := by
  let f : ℝ → ℝ := fun x => phiFn x - (Real.pi / 2 * x - Real.log 2)
  have hf_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt f (2 * Real.arctan x - Real.pi / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x * Real.arctan x)
        (2 * Real.arctan x + 2 * x * (1 + x ^ 2)⁻¹) x := by
      have ha := ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_mul (Real.hasDerivAt_arctan x)
      refine ha.congr_deriv ?_; simp only [id_eq]; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) ((2 * x) / (1 + x ^ 2)) x := by
      have hp : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      exact hp.log (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => Real.pi / 2 * x - Real.log 2) (Real.pi / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (Real.pi / 2)).sub_const (Real.log 2)
    refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
    have hne : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hmono : MonotoneOn f (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : (1 : ℝ) ≤ x := interior_subset hx
    rw [(hf_deriv x hx').deriv]
    have harc : Real.pi / 4 ≤ Real.arctan x := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono hx'
    linarith
  have h1 := hmono (mem_Ici.mpr le_rfl) hu1 hu1
  have hf1 : f 1 = 0 := by
    dsimp only [f, phiFn]
    rw [Real.arctan_one]
    norm_num; ring
  rw [hf1] at h1
  dsimp only [f] at h1
  linarith

/-- Pointwise bound on `‖Γ(ℓ + ir/2)‖²` for integrability and Lemma 7(b). -/
private lemma norm_sq_Gamma_le_two_exp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℝ} (hr : 0 < r) :
    ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 ≤
      Real.Gamma (ℓ : ℝ) ^ 2 * (Real.exp (-(r ^ 2 / (8 * (ℓ : ℝ)))) + Real.exp (-(r / 4))) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hphi := norm_sq_Gamma_le_phi hℓ (by linarith : 0 < r / 2)
  have hGl : 0 ≤ Real.Gamma (ℓ : ℝ) ^ 2 := sq_nonneg _
  refine hphi.trans (mul_le_mul_of_nonneg_left ?_ hGl)
  by_cases hle : r / 2 ≤ (ℓ : ℝ)
  · have hu0 : 0 ≤ r / 2 / (ℓ : ℝ) := by positivity
    have hu1 : r / 2 / (ℓ : ℝ) ≤ 1 := (div_le_one hℓpos).mpr hle
    have h1 := phiFn_ge_half_sq hu0 hu1
    have h2 : r ^ 2 / (8 * (ℓ : ℝ)) ≤ (ℓ : ℝ) * phiFn (r / 2 / (ℓ : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h1 hℓpos.le
      refine (by field_simp [hℓpos.ne']; ring : r ^ 2 / (8 * (ℓ : ℝ)) = (ℓ : ℝ) * ((r / 2 / (ℓ : ℝ)) ^ 2 / 2)).trans_le hm
    have hexp : Real.exp (-((ℓ : ℝ) * phiFn (r / 2 / (ℓ : ℝ)))) ≤ Real.exp (-(r ^ 2 / (8 * (ℓ : ℝ)))) :=
      Real.exp_le_exp.mpr (neg_le_neg h2)
    linarith [Real.exp_pos (-(r / 4))]
  · have hu1 : 1 ≤ r / 2 / (ℓ : ℝ) := (one_le_div hℓpos).mpr (not_le.mp hle).le
    have h1 := phiFn_ge_linear hu1
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h2 : r / 4 ≤ (ℓ : ℝ) * phiFn (r / 2 / (ℓ : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h1 hℓpos.le
      have hlin : r / 4 ≤ (ℓ : ℝ) * (Real.pi / 2 * (r / 2 / (ℓ : ℝ)) - Real.log 2) := by
        have heq : (ℓ : ℝ) * (Real.pi / 2 * (r / 2 / (ℓ : ℝ)) - Real.log 2) =
            Real.pi / 4 * r - (ℓ : ℝ) * Real.log 2 := by field_simp [hℓpos.ne']; ring
        rw [heq]
        have hrge : 2 * (ℓ : ℝ) ≤ r := by linarith [not_le.mp hle]
        nlinarith
      exact hlin.trans hm
    have hexp : Real.exp (-((ℓ : ℝ) * phiFn (r / 2 / (ℓ : ℝ)))) ≤ Real.exp (-(r / 4)) :=
      Real.exp_le_exp.mpr (neg_le_neg h2)
    linarith [Real.exp_pos (-(r ^ 2 / (8 * (ℓ : ℝ))))]

private lemma integrableOn_A_integrand {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IntegrableOn (fun r : ℝ => r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) (Ioi (0 : ℝ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have h1 := integrableOn_rpow_mul_exp_neg_sq hs (c := 1 / (8 * (ℓ : ℝ))) (by positivity)
  have h2 := integrableOn_rpow_mul_exp_neg_mul hs (c := 1 / 4) (by norm_num)
  have hdom : IntegrableOn (fun r : ℝ =>
      Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(1 / (8 * (ℓ : ℝ)) * r ^ 2)) +
        r ^ s * Real.exp (-(1 / 4 * r)))) (Ioi (0 : ℝ)) :=
    (h1.add h2).const_mul (Real.Gamma (ℓ : ℝ) ^ 2)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun r hr =>
        continuousAt_id.rpow continuousAt_const (Or.inl (mem_Ioi.mp hr).ne')
    · refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
      refine continuousOn_of_forall_continuousAt fun r _ => ?_
      have hdiff : DifferentiableAt ℂ Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ)) := by
        refine Complex.differentiableAt_Gamma _ fun m hm => ?_
        have hre := congr_arg Complex.re hm
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hc : ContinuousAt (fun x : ℝ => ((ℓ : ℂ) + Complex.I * ((x / 2 : ℝ) : ℂ))) r := by fun_prop
      exact ContinuousAt.comp (g := Complex.Gamma) hdiff.continuousAt hc
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
    have hrpos : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hrpos.le _) (sq_nonneg _))]
    have hbd := norm_sq_Gamma_le_two_exp hℓ hrpos
    have hmul := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hrpos.le s)
    refine hmul.trans_eq ?_
    have e1 : r ^ 2 / (8 * (ℓ : ℝ)) = 1 / (8 * (ℓ : ℝ)) * r ^ 2 := by ring
    have e2 : r / 4 = 1 / 4 * r := by ring
    rw [e1, e2]; ring

private lemma integrableOn_B_integrand {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IntegrableOn (fun r : ℝ => r ^ s * Real.exp (-(Real.pi * r / 2)) *
      ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun r : ℝ =>
      Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(Real.pi / 2 * r)))) (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul hs (c := Real.pi / 2) (by positivity)).const_mul _
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) ?_
    · exact continuousOn_of_forall_continuousAt fun r hr =>
        continuousAt_id.rpow continuousAt_const (Or.inl (mem_Ioi.mp hr).ne')
    · refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
      refine continuousOn_of_forall_continuousAt fun r _ => ?_
      have hdiff : DifferentiableAt ℂ Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ)) := by
        refine Complex.differentiableAt_Gamma _ fun m hm => ?_
        have hre := congr_arg Complex.re hm
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hc : ContinuousAt (fun x : ℝ => ((ℓ : ℂ) + Complex.I * ((x / 2 : ℝ) : ℂ))) r := by fun_prop
      exact ContinuousAt.comp (g := Complex.Gamma) hdiff.continuousAt hc
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
    have hrpos : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbd := norm_sq_Gamma_le_sq hℓ (r / 2)
    have hmul := mul_le_mul_of_nonneg_left hbd
      (mul_nonneg (Real.rpow_nonneg hrpos.le s) (Real.exp_pos (-(Real.pi * r / 2))).le)
    refine hmul.trans_eq ?_
    have e1 : Real.pi * r / 2 = Real.pi / 2 * r := by ring
    rw [e1]; ring

/-- Lemma 3(3): Cut-locus upper bound `B_ℓ(s) ≤ κ(s) * binomHalfAbs ℓ`. -/
private lemma B_coeff_le {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    B_coeff s ℓ ≤ kappaVal s * binomHalfAbs ℓ := by
  unfold B_coeff
  have hden_pos : 0 < 2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos ℓ)
    have := gammaNorm_pos hs
    have := Real.pi_pos
    positivity
  have hint_le : ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(Real.pi * r / 2)) *
        ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 ≤
      Real.Gamma (ℓ : ℝ) ^ 2 * ((Real.pi / 2) ^ (-(s + 1)) * Real.Gamma (s + 1)) := by
    rw [← integral_Ioi_rpow_mul_exp_neg_mul hs (c := Real.pi / 2) (by positivity), ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_B_integrand hs hℓ)
      ((integrableOn_rpow_mul_exp_neg_mul hs (by positivity)).const_mul _) measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hbd := norm_sq_Gamma_le_sq hℓ (r / 2)
    have heq : Real.pi * r / 2 = Real.pi / 2 * r := by ring
    rw [heq]
    calc
      r ^ s * Real.exp (-(Real.pi / 2 * r)) * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2
        ≤ r ^ s * Real.exp (-(Real.pi / 2 * r)) * Real.Gamma (ℓ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hbd (mul_nonneg (Real.rpow_nonneg hrpos.le _) (Real.exp_pos _).le)
      _ = Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(Real.pi / 2 * r))) := by ring
  have hGdiv : Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ)) ≤
      binomHalfAbs ℓ := by
    have h0 := Gamma_sq_div_le_binomHalfAbs hℓ 0
    have hcast : ((ℓ : ℂ)) = (((ℓ : ℝ) : ℂ)) := by norm_cast
    rw [zero_div, Complex.ofReal_zero, mul_zero, add_zero, hcast, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hℓ))] at h0
    exact h0
  have hkap : (Real.pi / 2) ^ (-(s + 1)) * (Real.Gamma (s + 1) / gammaNorm s) = kappaVal s := by
    rw [Gamma_add_one_div_gammaNorm hs]
    unfold kappaVal
    split_ifs with hs0
    · subst hs0; simp [Real.rpow_neg_one]
    · have : -(s + 1) = -s - 1 := by ring
      rw [this, mul_comm]
  calc
    (∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(Real.pi * r / 2)) *
        ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) /
        (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s)
      ≤ Real.Gamma (ℓ : ℝ) ^ 2 * ((Real.pi / 2) ^ (-(s + 1)) * Real.Gamma (s + 1)) /
          (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s) :=
        div_le_div_of_nonneg_right hint_le hden_pos.le
    _ = ((Real.pi / 2) ^ (-(s + 1)) * (Real.Gamma (s + 1) / gammaNorm s)) *
          (Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))) := by ring
    _ = kappaVal s * (Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))) := by
        rw [hkap]
    _ ≤ kappaVal s * binomHalfAbs ℓ := mul_le_mul_of_nonneg_left hGdiv kappaVal_pos.le

/-- Lemma 3(1): Gaussian lower bound `gSeq s ℓ * chiCoeff s ℓ ≤ A_coeff s ℓ`. -/
private lemma A_coeff_ge_g {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    gSeq s ℓ * chiCoeff s ℓ ≤ A_coeff s ℓ := by
  unfold A_coeff
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hden_pos : 0 < 2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos ℓ)
    have := gammaNorm_pos hs
    have := Real.pi_pos
    positivity
  have hℓsub : 0 < (ℓ : ℝ) - 1 / 2 := by linarith
  set c := (1 : ℝ) / (4 * ((ℓ : ℝ) - 1 / 2))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hint_ge : Real.Gamma (ℓ : ℝ) ^ 2 * ((1 / 2 : ℝ) * c ^ (-((s + 1) / 2)) * Real.Gamma ((s + 1) / 2)) ≤
      ∫ r in Ioi (0 : ℝ), r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 := by
    rw [← integral_Ioi_rpow_mul_exp_neg_sq hs hc_pos, ← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_rpow_mul_exp_neg_sq hs hc_pos).const_mul _)
      (integrableOn_A_integrand hs hℓ) measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hbd := norm_sq_Gamma_ge_gaussian hℓ (r / 2)
    have heq : (r / 2) ^ 2 / ((ℓ : ℝ) - 1 / 2) = c * r ^ 2 := by
      dsimp only [c]; field_simp [hℓsub.ne']; ring
    rw [heq] at hbd
    calc
      Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(c * r ^ 2)))
        = r ^ s * (Real.Gamma (ℓ : ℝ) ^ 2 * Real.exp (-(c * r ^ 2))) := by ring
      _ ≤ r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hrpos.le _)
  have hc_pow : (1 / 2 : ℝ) * c ^ (-((s + 1) / 2)) = (2 : ℝ) ^ s * ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2) := by
    have hc_inv : c = (4 * ((ℓ : ℝ) - 1 / 2))⁻¹ := one_div _
    rw [hc_inv, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hℓsub.le]
    have h4 : (4 : ℝ) ^ ((s + 1) / 2) = (2 : ℝ) ^ (s + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [h4, Real.rpow_add two_pos, Real.rpow_one]
    ring
  rw [hc_pow] at hint_ge
  refine (le_div_iff₀ hden_pos).mpr ?_
  refine (le_of_eq ?_).trans hint_ge
  rw [risingFact_half_eq_Gamma ℓ]
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hGl_ne : Real.Gamma ((ℓ : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  by_cases hs0 : s = 0
  · subst hs0
    unfold gSeq chiCoeff gammaNorm
    simp only [↓reduceIte, zero_div, add_zero, zero_add, Real.rpow_zero, one_mul, Real.Gamma_one_half_eq]
    have hGl_fac : (ℓ.factorial : ℝ) = (ℓ : ℝ) * Real.Gamma (ℓ : ℝ) := by
      have : Real.Gamma ((ℓ : ℝ) + 1) = (ℓ.factorial : ℝ) := Real.Gamma_nat_eq_factorial ℓ
      rw [← this, Real.Gamma_add_one (by linarith)]
    have hGl_pos : Real.Gamma (ℓ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by linarith
    have hpi_div : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := Real.div_sqrt
    rw [hGl_fac]
    calc
      Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ^ (1 / 2 : ℝ) /
          (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma (ℓ : ℝ)) * (1 / (2 * (ℓ : ℝ))) *
          (2 * Real.pi * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) * ((ℓ : ℝ) * Real.Gamma (ℓ : ℝ)) * 1)
        = Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ^ (1 / 2 : ℝ) * (Real.pi / Real.sqrt Real.pi) := by field_simp
      _ = Real.Gamma (ℓ : ℝ) ^ 2 * (((ℓ : ℝ) - 1 / 2) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) := by rw [hpi_div]; ring
  · rw [chiCoeff_eq_Gamma hs hs0 hℓ]
    unfold gSeq gammaNorm
    rw [if_neg hs0]
    have hdup := Real.Gamma_mul_Gamma_add_half (s / 2)
    have h2s : 2 * (s / 2) = s := by ring
    have hshalf : s / 2 + 1 / 2 = (s + 1) / 2 := by ring
    rw [h2s, hshalf] at hdup
    have habs_dup : |Real.Gamma (s / 2)| * Real.Gamma ((s + 1) / 2) =
        |Real.Gamma s| * (2 : ℝ) ^ (1 - s) * Real.sqrt Real.pi := by
      have hG1 : 0 < Real.Gamma ((s + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h2p : 0 < (2 : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos two_pos _
      have habs := congr_arg abs hdup
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hG1, abs_of_pos h2p, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)] at habs
      exact habs
    have hGs_eq : |Real.Gamma s| = |Real.Gamma (s / 2)| * Real.Gamma ((s + 1) / 2) * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi := by
      have hpow : (2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ (s - 1) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      have hmul := congr_arg (fun x => x * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi) habs_dup.symm
      calc
        |Real.Gamma s| = |Real.Gamma s| * ((2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ (s - 1)) * (Real.sqrt Real.pi / Real.sqrt Real.pi) := by
          rw [hpow, div_self hsq_ne, mul_one, mul_one]
        _ = |Real.Gamma s| * (2 : ℝ) ^ (1 - s) * Real.sqrt Real.pi * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi := by ring
        _ = _ := hmul
    have hGs2_ne : |Real.Gamma (s / 2)| ≠ 0 := by
      refine abs_ne_zero.mpr (Real.Gamma_ne_zero fun m hm => ?_)
      rcases m with _ | m
      · simp at hm; exact hs0 hm
      · push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
    set Gls : ℝ := Real.Gamma ((ℓ : ℝ) + s / 2)
    have hGls_ne : Gls ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2mul : (2 : ℝ) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s := by
      rw [mul_rpow_eq_add_one two_pos]; congr 1; ring
    rw [hGs_eq]
    calc
      Real.Gamma (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2) /
          (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Gls) *
          (Gls / ((ℓ.factorial : ℝ) * |Real.Gamma (s / 2)|)) *
          (2 * Real.pi * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) * (ℓ.factorial : ℝ) *
            (|Real.Gamma (s / 2)| * Real.Gamma ((s + 1) / 2) * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi))
        = Real.Gamma (ℓ : ℝ) ^ 2 * (((2 : ℝ) * (2 : ℝ) ^ (s - 1)) * ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2) *
            Real.Gamma ((s + 1) / 2)) * (Real.pi / Real.sqrt Real.pi ^ 2) := by field_simp
      _ = Real.Gamma (ℓ : ℝ) ^ 2 * ((2 : ℝ) ^ s * ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2) * Real.Gamma ((s + 1) / 2)) := by
          rw [h2mul, hsqpi, div_self Real.pi_pos.ne', mul_one]

/-- Lemma 3(2): Large-`r` lower bound `hSeq s ℓ * chiCoeff s ℓ ≤ A_coeff s ℓ` for `s > 0`. -/
private lemma A_coeff_ge_h {s : ℝ} (hs : 0 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    hSeq s ℓ * chiCoeff s ℓ ≤ A_coeff s ℓ := by
  unfold A_coeff
  have hs1 : -1 < s := by linarith
  have hden_pos : 0 < 2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos ℓ)
    have := gammaNorm_pos hs1
    have := Real.pi_pos
    positivity
  have hpoint : ∀ r : ℝ, 0 < r →
      (4 * Real.pi * (2 : ℝ) ^ (-(2 * (ℓ : ℝ)))) * (r ^ (s + 2 * (ℓ : ℝ) - 1) * Real.exp (-(Real.pi / 2 * r))) ≤
        r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 := by
    intro r hr
    rw [norm_sq_Gamma_nat_add_I_mul ℓ (by linarith : 0 < r / 2)]
    have hprod_ge : ((r / 2) ^ 2) ^ ℓ ≤ ∏ j ∈ Finset.range ℓ, ((j : ℝ) ^ 2 + (r / 2) ^ 2) := by
      rw [show ((r / 2) ^ 2) ^ ℓ = ∏ _j ∈ Finset.range ℓ, (r / 2) ^ 2 by simp]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by nlinarith
    have hsh_lt : Real.sinh (Real.pi * (r / 2)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * (r / 2)) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-(Real.pi * (r / 2)))]
    have hsh_pos : 0 < Real.sinh (Real.pi * (r / 2)) := Real.sinh_pos_iff.mpr (by positivity)
    have hinv_ge : 2 * Real.exp (-(Real.pi * (r / 2))) ≤ (Real.sinh (Real.pi * (r / 2)))⁻¹ := by
      rw [Real.exp_neg, le_inv_comm₀ (by positivity) hsh_pos]
      rw [mul_inv, inv_inv]
      linarith
    have hdiv_ge : 4 * Real.pi / r * Real.exp (-(Real.pi / 2 * r)) ≤
        Real.pi / (r / 2 * Real.sinh (Real.pi * (r / 2))) := by
      have heq : Real.pi * (r / 2) = Real.pi / 2 * r := by ring
      calc
        4 * Real.pi / r * Real.exp (-(Real.pi / 2 * r))
          = (Real.pi / (r / 2)) * (2 * Real.exp (-(Real.pi * (r / 2)))) := by rw [heq]; ring
        _ ≤ (Real.pi / (r / 2)) * (Real.sinh (Real.pi * (r / 2)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        _ = Real.pi / (r / 2 * Real.sinh (Real.pi * (r / 2))) := by ring
    have hpow_eq : r ^ s * (((r / 2) ^ 2) ^ ℓ * (4 * Real.pi / r)) =
        4 * Real.pi * (2 : ℝ) ^ (-(2 * (ℓ : ℝ))) * r ^ (s + 2 * (ℓ : ℝ) - 1) := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
      have hr2l : r ^ (2 * ℓ) = r ^ (2 * (ℓ : ℝ)) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      have h2l : (2 : ℝ) ^ (-(2 * (ℓ : ℝ))) = ((2 : ℝ) ^ (2 * ℓ))⁻¹ := by
        rw [Real.rpow_neg two_pos.le, ← Real.rpow_natCast]; congr 2; push_cast; ring
      have hr_comb : r ^ s * r ^ (2 * (ℓ : ℝ)) / r = r ^ (s + 2 * (ℓ : ℝ) - 1) := by
        rw [← Real.rpow_add hr, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr, sub_eq_add_neg]
      rw [hr2l, h2l, ← hr_comb]
      ring
    calc
      4 * Real.pi * (2 : ℝ) ^ (-(2 * (ℓ : ℝ))) * (r ^ (s + 2 * (ℓ : ℝ) - 1) * Real.exp (-(Real.pi / 2 * r)))
        = (r ^ s * (((r / 2) ^ 2) ^ ℓ * (4 * Real.pi / r))) * Real.exp (-(Real.pi / 2 * r)) := by
          rw [hpow_eq]; ring
      _ = r ^ s * (((r / 2) ^ 2) ^ ℓ * (4 * Real.pi / r * Real.exp (-(Real.pi / 2 * r)))) := by ring
      _ ≤ r ^ s * ((∏ j ∈ Finset.range ℓ, ((j : ℝ) ^ 2 + (r / 2) ^ 2)) *
            (Real.pi / (r / 2 * Real.sinh (Real.pi * (r / 2))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hprod_ge hdiv_ge (by positivity) (by positivity))
            (Real.rpow_nonneg hr.le _)
  have hint_ge : (4 * Real.pi * (2 : ℝ) ^ (-(2 * (ℓ : ℝ)))) *
      ((Real.pi / 2) ^ (-(s + 2 * (ℓ : ℝ))) * Real.Gamma (s + 2 * (ℓ : ℝ))) ≤
      ∫ r in Ioi (0 : ℝ), r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 := by
    have hI := integral_Ioi_rpow_mul_exp_neg_mul (s := s + 2 * (ℓ : ℝ) - 1) (c := Real.pi / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) (by positivity)
    have hadd : s + 2 * (ℓ : ℝ) - 1 + 1 = s + 2 * (ℓ : ℝ) := by ring
    rw [hadd] at hI
    rw [← hI, ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_rpow_mul_exp_neg_mul (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) (by positivity)).const_mul _)
      (integrableOn_A_integrand hs1 hℓ) measurableSet_Ioi fun r hr => hpoint r (mem_Ioi.mp hr)
  have hpoch : Real.Gamma (s + 2 * (ℓ : ℝ)) / Real.Gamma s =
      (4 : ℝ) ^ ℓ * risingFact (s / 2) ℓ * risingFact ((s + 1) / 2) ℓ := by
    have hrf : risingFact s (2 * ℓ) = Real.Gamma (s + 2 * (ℓ : ℝ)) / Real.Gamma s := by
      have := risingFact_eq_Gamma_div (x := s) (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]) (2 * ℓ)
      simpa [Nat.cast_mul] using this
    rw [← hrf]
    clear hrf hint_ge hpoint hℓ hden_pos
    induction ℓ with
    | zero => simp [risingFact]
    | succ k ih =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, risingFact_succ, risingFact_succ, ih, pow_succ, risingFact_succ, risingFact_succ]
      push_cast
      ring
  refine (le_div_iff₀ hden_pos).mpr ?_
  refine (le_of_eq ?_).trans hint_ge
  unfold hSeq chiCoeff gammaNorm
  rw [if_neg hs.ne', if_neg hs.ne', abs_of_pos (risingFact_pos (by linarith) ℓ),
    abs_of_pos (Real.Gamma_pos_of_pos hs)]
  have hGs : Real.Gamma (s + 2 * (ℓ : ℝ)) =
      (4 : ℝ) ^ ℓ * risingFact (s / 2) ℓ * risingFact ((s + 1) / 2) ℓ * Real.Gamma s := by
    have hne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    exact (div_eq_iff hne).mp hpoch
  rw [hGs]
  have hpow_pi : (Real.pi / 2) ^ (-(s + 2 * (ℓ : ℝ))) = (2 / Real.pi) ^ s * (4 / Real.pi ^ 2) ^ ℓ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_add (by positivity),
      mul_inv, ← Real.inv_rpow (by positivity), inv_div, ← Real.inv_rpow (by positivity), inv_div]
    congr 1
    rw [show (2 * (ℓ : ℝ)) = ((2 * ℓ : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    congr 1; ring
  have hpow_4 : (2 : ℝ) ^ (-(2 * (ℓ : ℝ))) * (4 : ℝ) ^ ℓ = 1 := by
    rw [Real.rpow_neg two_pos.le, show (2 * (ℓ : ℝ)) = ((2 * ℓ : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact inv_mul_cancel₀ (by positivity)
  rw [hpow_pi]
  have h1 : risingFact (1 / 2 : ℝ) ℓ ≠ 0 := (risingFact_pos (by norm_num) ℓ).ne'
  have h2 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    2 * (2 / Real.pi) ^ s * (risingFact ((s + 1) / 2) ℓ / risingFact (1 / 2 : ℝ) ℓ) * (4 / Real.pi ^ 2) ^ ℓ *
        (risingFact (s / 2) ℓ / (ℓ.factorial : ℝ)) *
        (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * Real.Gamma s)
      = 4 * Real.pi * ((2 : ℝ) ^ (-(2 * (ℓ : ℝ))) * (4 : ℝ) ^ ℓ) *
          ((2 / Real.pi) ^ s * (4 / Real.pi ^ 2) ^ ℓ *
            (risingFact (s / 2) ℓ * risingFact ((s + 1) / 2) ℓ * Real.Gamma s)) := by
          rw [hpow_4]; field_simp; ring
    _ = _ := by ring

/-- Lemma 7(a): Cut-locus lower bound `B_coeff s ℓ ≥ (1/4) * κ(s) * binomHalfAbs ℓ` for large `ℓ`. -/
private lemma B_coeff_ge {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (hℓs : 2 * (s + 1) * (s + 2) / Real.pi ^ 2 + 1 ≤ (ℓ : ℝ)) :
    (1 / 4 : ℝ) * kappaVal s * binomHalfAbs ℓ ≤ B_coeff s ℓ := by
  have hℓ : 1 ≤ ℓ := by omega
  have hℓ' : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ2
  unfold B_coeff
  have hden_pos : 0 < 2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos ℓ)
    have := gammaNorm_pos hs
    have := Real.pi_pos
    positivity
  have hI1 := integral_Ioi_rpow_mul_exp_neg_mul hs (c := Real.pi / 2) (by positivity)
  have hI2 := integral_Ioi_rpow_mul_exp_neg_mul (s := s + 2) (c := Real.pi / 2) (by linarith) (by positivity)
  have hG_ratio : Real.Gamma (s + 2 + 1) = (s + 2) * (s + 1) * Real.Gamma (s + 1) := by
    rw [Real.Gamma_add_one (by linarith), show s + 2 = (s + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    ring
  have hint_ge : Real.Gamma (ℓ : ℝ) ^ 2 * ((Real.pi / 2) ^ (-(s + 1)) * Real.Gamma (s + 1)) *
        (1 - (s + 1) * (s + 2) / (Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2))) ≤
      ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(Real.pi * r / 2)) *
        ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 := by
    have hsub_int : ∫ r in Ioi (0 : ℝ),
        Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(Real.pi / 2 * r)) -
          (1 / (4 * ((ℓ : ℝ) - 1 / 2))) * (r ^ (s + 2) * Real.exp (-(Real.pi / 2 * r)))) =
        Real.Gamma (ℓ : ℝ) ^ 2 * ((Real.pi / 2) ^ (-(s + 1)) * Real.Gamma (s + 1)) *
          (1 - (s + 1) * (s + 2) / (Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2))) := by
      rw [integral_const_mul, integral_sub (integrableOn_rpow_mul_exp_neg_mul hs (by positivity))
        ((integrableOn_rpow_mul_exp_neg_mul (by linarith) (by positivity)).const_mul _),
        integral_const_mul, hI1, hI2, hG_ratio]
      have hpow : (Real.pi / 2) ^ (-(s + 2 + 1)) = (Real.pi / 2) ^ (-(s + 1)) * (4 / Real.pi ^ 2) := by
        rw [show -(s + 2 + 1) = -(s + 1) + (-((2 : ℕ) : ℝ)) by norm_num; ring,
          Real.rpow_add (by positivity)]
        congr 1
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
        norm_num
      rw [hpow]
      have hne1 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      have hne2 : (ℓ : ℝ) - 1 / 2 ≠ 0 := by linarith
      field_simp
    rw [← hsub_int]
    refine setIntegral_mono_on
      (((integrableOn_rpow_mul_exp_neg_mul hs (by positivity)).sub
        ((integrableOn_rpow_mul_exp_neg_mul (by linarith) (by positivity)).const_mul _)).const_mul _)
      (integrableOn_B_integrand hs hℓ) measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hbd := norm_sq_Gamma_ge_gaussian hℓ (r / 2)
    have hexp : 1 - (r / 2) ^ 2 / ((ℓ : ℝ) - 1 / 2) ≤ Real.exp (-((r / 2) ^ 2 / ((ℓ : ℝ) - 1 / 2))) := by
      linarith [Real.add_one_le_exp (-((r / 2) ^ 2 / ((ℓ : ℝ) - 1 / 2)))]
    have hbd2 : Real.Gamma (ℓ : ℝ) ^ 2 * (1 - r ^ 2 / (4 * ((ℓ : ℝ) - 1 / 2))) ≤
        ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 := by
      have hℓsub : 0 < (ℓ : ℝ) - 1 / 2 := by linarith
      have heq : (r / 2) ^ 2 / ((ℓ : ℝ) - 1 / 2) = r ^ 2 / (4 * ((ℓ : ℝ) - 1 / 2)) := by
        field_simp [hℓsub.ne']; ring
      rw [heq] at hexp hbd
      exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)).trans hbd
    have hr2 : r ^ (s + 2) = r ^ s * r ^ 2 := by
      rw [Real.rpow_add hrpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpi : Real.pi * r / 2 = Real.pi / 2 * r := by ring
    rw [hr2, hpi]
    calc
      Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(Real.pi / 2 * r)) -
          1 / (4 * ((ℓ : ℝ) - 1 / 2)) * (r ^ s * r ^ 2 * Real.exp (-(Real.pi / 2 * r))))
        = r ^ s * Real.exp (-(Real.pi / 2 * r)) * (Real.Gamma (ℓ : ℝ) ^ 2 * (1 - r ^ 2 / (4 * ((ℓ : ℝ) - 1 / 2)))) := by ring
      _ ≤ r ^ s * Real.exp (-(Real.pi / 2 * r)) * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hbd2 (mul_nonneg (Real.rpow_nonneg hrpos.le _) (Real.exp_pos _).le)
  have hfac1 : (1 / 2 : ℝ) ≤ 1 - (s + 1) * (s + 2) / (Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2)) := by
    have hℓsub : 0 < (ℓ : ℝ) - 1 / 2 := by linarith
    have hpos_d : 0 < Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2) := by positivity
    have hle1 : 2 * (s + 1) * (s + 2) / Real.pi ^ 2 ≤ (ℓ : ℝ) - 1 / 2 := by linarith
    have hle2 : 2 * (s + 1) * (s + 2) ≤ ((ℓ : ℝ) - 1 / 2) * Real.pi ^ 2 :=
      (div_le_iff₀ (pow_pos Real.pi_pos 2)).mp hle1
    have hle3 : (s + 1) * (s + 2) / (Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos_d]
      linarith
    linarith
  have hlogconv : Real.Gamma ((ℓ : ℝ) + 1 / 2) ^ 2 ≤ (ℓ : ℝ) * Real.Gamma (ℓ : ℝ) ^ 2 := by
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      (s := (ℓ : ℝ)) (t := (ℓ : ℝ) + 1) (a := 1 / 2) (b := 1 / 2)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    have harg : (1 / 2 : ℝ) * (ℓ : ℝ) + (1 / 2 : ℝ) * ((ℓ : ℝ) + 1) = (ℓ : ℝ) + 1 / 2 := by ring
    rw [harg] at hconv
    have hsq := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by linarith)).le hconv 2
    rw [mul_pow, rpow_half_sq (Real.Gamma_pos_of_pos (by linarith)).le,
      rpow_half_sq (Real.Gamma_pos_of_pos (by linarith)).le,
      Real.Gamma_add_one (by linarith)] at hsq
    linarith
  have hGdiv_ge : (1 / 2 : ℝ) * binomHalfAbs ℓ ≤
      Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ)) := by
    unfold binomHalfAbs
    rw [risingFact_half_eq_Gamma ℓ]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hpos_g : 0 < Real.Gamma ((ℓ : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpos_f : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
    have hpos_sq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpos_2l : 0 < 2 * (ℓ : ℝ) - 1 := by linarith
    have h1 : (1 / 2 : ℝ) * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi / ((ℓ.factorial : ℝ) * (2 * (ℓ : ℝ) - 1))) =
        (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) / (2 * ((ℓ.factorial : ℝ) * (2 * (ℓ : ℝ) - 1))) := by
      field_simp [hpos_sq.ne', hpos_f.ne', hpos_2l.ne']
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) *
          (2 * Real.pi * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) * (ℓ.factorial : ℝ))
        = 2 * (ℓ.factorial : ℝ) * Real.Gamma ((ℓ : ℝ) + 1 / 2) ^ 2 * (Real.pi / Real.sqrt Real.pi ^ 2) := by
            field_simp
      _ = 2 * (ℓ.factorial : ℝ) * Real.Gamma ((ℓ : ℝ) + 1 / 2) ^ 2 := by
            rw [hsqpi, div_self Real.pi_pos.ne', mul_one]
      _ ≤ 2 * (ℓ.factorial : ℝ) * ((ℓ : ℝ) * Real.Gamma (ℓ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlogconv (by positivity)
      _ ≤ Real.Gamma (ℓ : ℝ) ^ 2 * (2 * ((ℓ.factorial : ℝ) * (2 * (ℓ : ℝ) - 1))) := by
          have : (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) - 1 := by linarith
          have hnn : 0 ≤ (ℓ.factorial : ℝ) * Real.Gamma (ℓ : ℝ) ^ 2 := by positivity
          nlinarith
  have hkap : (Real.pi / 2) ^ (-(s + 1)) * (Real.Gamma (s + 1) / gammaNorm s) = kappaVal s := by
    rw [Gamma_add_one_div_gammaNorm hs]
    unfold kappaVal
    split_ifs with hs0
    · subst hs0; simp [Real.rpow_neg_one]
    · have : -(s + 1) = -s - 1 := by ring
      rw [this, mul_comm]
  have hkap_pos : 0 < kappaVal s := kappaVal_pos
  have hGdiv_nn : 0 ≤ Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ)) := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Real.pi_pos
    positivity
  calc
    (1 / 4 : ℝ) * kappaVal s * binomHalfAbs ℓ
      = (1 / 2 : ℝ) * kappaVal s * ((1 / 2 : ℝ) * binomHalfAbs ℓ) := by ring
    _ ≤ (1 / 2 : ℝ) * kappaVal s *
          (Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hGdiv_ge (by positivity)
    _ ≤ (1 - (s + 1) * (s + 2) / (Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2))) * kappaVal s *
          (Real.Gamma (ℓ : ℝ) ^ 2 / (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac1 hkap_pos.le) hGdiv_nn
    _ = Real.Gamma (ℓ : ℝ) ^ 2 * ((Real.pi / 2) ^ (-(s + 1)) * Real.Gamma (s + 1)) *
          (1 - (s + 1) * (s + 2) / (Real.pi ^ 2 * ((ℓ : ℝ) - 1 / 2))) /
          (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s) := by
        rw [← hkap]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hint_ge hden_pos.le

/-- Uniform Wendel ratio bound for Lemma 7(b): `Γ(ℓ)² ℓ^{(s+1)/2} / (Γ(ℓ+1/2) Γ(ℓ+s/2)) ≤ 2 √2`. -/
private lemma wendel_uniform_bound {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
      (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + s / 2)) ≤ 2 * Real.sqrt 2 := by
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hGl_pos : 0 < Real.Gamma (ℓ : ℝ) := Real.Gamma_pos_of_pos hℓpos
  have h1 : Real.Gamma (ℓ : ℝ) / Real.Gamma ((ℓ : ℝ) + 1 / 2) ≤ Real.sqrt 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hw := wendel_lower hℓpos (θ := 1 / 2) (by norm_num) (by norm_num)
    have hle : ((ℓ : ℝ) + 1 / 2) ^ (1 - 1 / 2 : ℝ) ≤ (2 * (ℓ : ℝ)) ^ (1 / 2 : ℝ) := by
      norm_num
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hGe : (1 / Real.sqrt 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma (ℓ : ℝ) ≤ Real.Gamma ((ℓ : ℝ) + 1 / 2) := by
      have h2 : (ℓ : ℝ) / (2 * (ℓ : ℝ)) ^ (1 / 2 : ℝ) = (1 / Real.sqrt 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow two_pos.le hℓpos.le, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt hℓpos.le
        rw [← Real.sqrt_eq_rpow]
        have hne : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓpos).ne'
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        calc
          (ℓ : ℝ) / (Real.sqrt 2 * Real.sqrt (ℓ : ℝ))
            = (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) / (Real.sqrt 2 * Real.sqrt (ℓ : ℝ)) := by rw [hsq]
          _ = 1 / Real.sqrt 2 * Real.sqrt (ℓ : ℝ) := by field_simp
      rw [← h2]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hℓpos.le (by positivity) hle) hGl_pos.le).trans hw
    rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
    have hneg : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hℓpos]; simp
    have hsq2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
      have : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
    calc
      Real.Gamma (ℓ : ℝ) = (Real.sqrt 2 * (1 / Real.sqrt 2)) * ((ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ : ℝ) ^ (1 / 2 : ℝ)) * Real.Gamma (ℓ : ℝ) := by
        rw [hsq2, hneg, one_mul, one_mul]
      _ = Real.sqrt 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 / Real.sqrt 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma (ℓ : ℝ)) := by ring
      _ ≤ Real.sqrt 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * Real.Gamma ((ℓ : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_left hGe (by positivity)
  have h2 : Real.Gamma (ℓ : ℝ) / Real.Gamma ((ℓ : ℝ) + s / 2) ≤ 2 * (ℓ : ℝ) ^ (-(s / 2)) := by
    by_cases hs0 : s < 0
    · set t := -(s / 2)
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith
      have hw := wendel_upper (w := (ℓ : ℝ) - t) (θ := t) (by dsimp only [t]; linarith) ht0 ht1
      have harg : (ℓ : ℝ) - t + t = (ℓ : ℝ) := by ring
      have harg2 : (ℓ : ℝ) - t = (ℓ : ℝ) + s / 2 := by dsimp only [t]; ring
      rw [harg, harg2] at hw
      have hpow : ((ℓ : ℝ) + s / 2) ^ t ≤ (ℓ : ℝ) ^ t :=
        Real.rpow_le_rpow (by linarith) (by linarith) ht0
      have hle1 : Real.Gamma (ℓ : ℝ) / Real.Gamma ((ℓ : ℝ) + s / 2) ≤ (ℓ : ℝ) ^ (-(s / 2)) := by
        rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
        exact hw.trans (mul_le_mul_of_nonneg_right hpow (Real.Gamma_pos_of_pos (by linarith)).le)
      linarith [Real.rpow_pos_of_pos hℓpos (-(s / 2))]
    · have hs_nn : 0 ≤ s / 2 := by linarith
      set m := ⌊s / 2⌋₊
      set θ := s / 2 - (m : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hs_nn)
      have hθ1 : θ ≤ 1 := by
        dsimp only [θ, m]
        linarith [Nat.lt_floor_add_one (s / 2)]
      have hGshift : (ℓ : ℝ) ^ m * Real.Gamma ((ℓ : ℝ) + θ) ≤ Real.Gamma ((ℓ : ℝ) + s / 2) := by
        have heq : (ℓ : ℝ) + s / 2 = ((ℓ : ℝ) + θ) + (m : ℝ) := by dsimp only [θ]; ring
        rw [heq, ← risingFact_mul_Gamma ((ℓ : ℝ) + θ) m (by linarith)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by linarith)).le
        unfold risingFact
        rw [show (ℓ : ℝ) ^ m = ∏ _j ∈ Finset.range m, (ℓ : ℝ) by simp]
        exact Finset.prod_le_prod (fun _ _ => hℓpos.le) fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hw := wendel_lower hℓpos hθ0 hθ1
      have hle_den : ((ℓ : ℝ) + θ) ^ (1 - θ) ≤ (2 * (ℓ : ℝ)) ^ (1 - θ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hGe1 : (1 / 2 : ℝ) * (ℓ : ℝ) ^ θ * Real.Gamma (ℓ : ℝ) ≤ Real.Gamma ((ℓ : ℝ) + θ) := by
        have h2pow : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
          calc
            (2 : ℝ) ^ (1 - θ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        have hbase : (1 / 2 : ℝ) * (ℓ : ℝ) ^ θ ≤ (ℓ : ℝ) / ((ℓ : ℝ) + θ) ^ (1 - θ) := by
          have h1' : (ℓ : ℝ) / (2 * (ℓ : ℝ)) ^ (1 - θ) ≤ (ℓ : ℝ) / ((ℓ : ℝ) + θ) ^ (1 - θ) :=
            div_le_div_of_nonneg_left hℓpos.le (by positivity) hle_den
          refine le_trans ?_ h1'
          rw [Real.mul_rpow two_pos.le hℓpos.le]
          have hdiv : (ℓ : ℝ) / ((2 : ℝ) ^ (1 - θ) * (ℓ : ℝ) ^ (1 - θ)) =
              ((2 : ℝ) ^ (1 - θ))⁻¹ * (ℓ : ℝ) ^ θ := by
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hℓpos.le]
            have : (ℓ : ℝ) * (ℓ : ℝ) ^ (-(1 - θ)) = (ℓ : ℝ) ^ θ := by
              rw [mul_rpow_eq_add_one hℓpos]; congr 1; ring
            calc
              (ℓ : ℝ) * (((2 : ℝ) ^ (1 - θ))⁻¹ * (ℓ : ℝ) ^ (-(1 - θ)))
                = ((2 : ℝ) ^ (1 - θ))⁻¹ * ((ℓ : ℝ) * (ℓ : ℝ) ^ (-(1 - θ))) := by ring
              _ = _ := by rw [this]
          rw [hdiv]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hℓpos.le _)
          rw [one_div]
          exact inv_anti₀ (by positivity) h2pow
        exact (mul_le_mul_of_nonneg_right hbase hGl_pos.le).trans hw
      have hGe2 : (1 / 2 : ℝ) * (ℓ : ℝ) ^ (s / 2) * Real.Gamma (ℓ : ℝ) ≤ Real.Gamma ((ℓ : ℝ) + s / 2) := by
        have hpow : (ℓ : ℝ) ^ m * (ℓ : ℝ) ^ θ = (ℓ : ℝ) ^ (s / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hℓpos]; congr 1; dsimp only [θ]; ring
        calc
          (1 / 2 : ℝ) * (ℓ : ℝ) ^ (s / 2) * Real.Gamma (ℓ : ℝ)
            = (ℓ : ℝ) ^ m * ((1 / 2 : ℝ) * (ℓ : ℝ) ^ θ * Real.Gamma (ℓ : ℝ)) := by rw [← hpow]; ring
          _ ≤ (ℓ : ℝ) ^ m * Real.Gamma ((ℓ : ℝ) + θ) := mul_le_mul_of_nonneg_left hGe1 (by positivity)
          _ ≤ Real.Gamma ((ℓ : ℝ) + s / 2) := hGshift
      rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
      have hneg : (ℓ : ℝ) ^ (-(s / 2)) * (ℓ : ℝ) ^ (s / 2) = 1 := by
        rw [← Real.rpow_add hℓpos]; simp
      calc
        Real.Gamma (ℓ : ℝ) = (2 * (1 / 2 : ℝ)) * ((ℓ : ℝ) ^ (-(s / 2)) * (ℓ : ℝ) ^ (s / 2)) * Real.Gamma (ℓ : ℝ) := by
          rw [hneg]; ring
        _ = 2 * (ℓ : ℝ) ^ (-(s / 2)) * ((1 / 2 : ℝ) * (ℓ : ℝ) ^ (s / 2) * Real.Gamma (ℓ : ℝ)) := by ring
        _ ≤ 2 * (ℓ : ℝ) ^ (-(s / 2)) * Real.Gamma ((ℓ : ℝ) + s / 2) :=
          mul_le_mul_of_nonneg_left hGe2 (by positivity)
  have hmul := mul_le_mul h1 h2 (div_nonneg hGl_pos.le (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hℓpos.le ((s + 1) / 2))
  have hpow_comb : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ : ℝ) ^ (-(s / 2)) * (ℓ : ℝ) ^ ((s + 1) / 2) = 1 := by
    rw [← Real.rpow_add hℓpos, ← Real.rpow_add hℓpos]
    have : -(1 / 2 : ℝ) + -(s / 2) + (s + 1) / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  calc
    Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
        (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + s / 2))
      = (Real.Gamma (ℓ : ℝ) / Real.Gamma ((ℓ : ℝ) + 1 / 2)) *
          (Real.Gamma (ℓ : ℝ) / Real.Gamma ((ℓ : ℝ) + s / 2)) * (ℓ : ℝ) ^ ((s + 1) / 2) := by ring
    _ ≤ (Real.sqrt 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * (2 * (ℓ : ℝ) ^ (-(s / 2))) * (ℓ : ℝ) ^ ((s + 1) / 2) := hmul2
    _ = 2 * Real.sqrt 2 * ((ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ : ℝ) ^ (-(s / 2)) * (ℓ : ℝ) ^ ((s + 1) / 2)) := by ring
    _ = 2 * Real.sqrt 2 := by rw [hpow_comb, mul_one]

/-- Lemma 7(b): Explicit uniform upper bound `∃ K > 0, ∀ ℓ ≥ 1, A_coeff s ℓ ≤ K * chiCoeff s ℓ`. -/
private lemma exists_A_coeff_le {s : ℝ} (hs : -1 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → A_coeff s ℓ ≤ K * chiCoeff s ℓ := by
  let C0 : ℝ := (1 / 2 : ℝ) * (8 : ℝ) ^ ((s + 1) / 2) * Real.Gamma ((s + 1) / 2) +
    (4 : ℝ) ^ (s + 1) * Real.Gamma (s + 1)
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]
    have h1 : 0 < Real.Gamma ((s + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hI_bound : ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∫ r in Ioi (0 : ℝ), r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 ≤
        C0 * Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) := by
    intro ℓ hℓ
    have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hI1 := integral_Ioi_rpow_mul_exp_neg_sq hs (c := 1 / (8 * (ℓ : ℝ))) (by positivity)
    have hI2 := integral_Ioi_rpow_mul_exp_neg_mul hs (c := 1 / 4) (by norm_num)
    have hdom_eq : ∫ r in Ioi (0 : ℝ),
        Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(1 / (8 * (ℓ : ℝ)) * r ^ 2)) +
          r ^ s * Real.exp (-(1 / 4 * r))) =
        Real.Gamma (ℓ : ℝ) ^ 2 * ((1 / 2 : ℝ) * (8 : ℝ) ^ ((s + 1) / 2) * Real.Gamma ((s + 1) / 2) * (ℓ : ℝ) ^ ((s + 1) / 2) +
          (4 : ℝ) ^ (s + 1) * Real.Gamma (s + 1)) := by
      rw [integral_const_mul, integral_add (integrableOn_rpow_mul_exp_neg_sq hs (by positivity))
        (integrableOn_rpow_mul_exp_neg_mul hs (by norm_num)), hI1, hI2]
      have hp1 : (1 / (8 * (ℓ : ℝ))) ^ (-((s + 1) / 2)) = (8 : ℝ) ^ ((s + 1) / 2) * (ℓ : ℝ) ^ ((s + 1) / 2) := by
        rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
          Real.mul_rpow (by norm_num) hℓpos.le]
      have hp2 : (1 / 4 : ℝ) ^ (-(s + 1)) = (4 : ℝ) ^ (s + 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      rw [hp1, hp2]; ring
    have hmono := setIntegral_mono_on (integrableOn_A_integrand hs hℓ)
      (((integrableOn_rpow_mul_exp_neg_sq hs (c := 1 / (8 * (ℓ : ℝ))) (by positivity)).add
        (integrableOn_rpow_mul_exp_neg_mul hs (c := 1 / 4) (by norm_num))).const_mul (Real.Gamma (ℓ : ℝ) ^ 2))
      measurableSet_Ioi fun r hr => by
        have hrpos : 0 < r := mem_Ioi.mp hr
        have hbd := norm_sq_Gamma_le_two_exp hℓ hrpos
        have hm := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hrpos.le s)
        refine hm.trans_eq ?_
        dsimp only [Pi.add_apply]
        have e1 : r ^ 2 / (8 * (ℓ : ℝ)) = 1 / (8 * (ℓ : ℝ)) * r ^ 2 := by ring
        have e2 : r / 4 = 1 / 4 * r := by ring
        rw [e1, e2]; ring
    have hmono' : ∫ r in Ioi (0 : ℝ), r ^ s * ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 ≤
        ∫ r in Ioi (0 : ℝ),
          Real.Gamma (ℓ : ℝ) ^ 2 * (r ^ s * Real.exp (-(1 / (8 * (ℓ : ℝ)) * r ^ 2)) +
            r ^ s * Real.exp (-(1 / 4 * r))) := hmono
    rw [hdom_eq] at hmono'
    have hpow_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ ((s + 1) / 2) := Real.one_le_rpow hℓ' (by linarith)
    refine hmono'.trans ?_
    dsimp only [C0]
    have hterm2 : (4 : ℝ) ^ (s + 1) * Real.Gamma (s + 1) ≤
        (4 : ℝ) ^ (s + 1) * Real.Gamma (s + 1) * (ℓ : ℝ) ^ ((s + 1) / 2) :=
      le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith)).le) hpow_ge1
    nlinarith [sq_nonneg (Real.Gamma (ℓ : ℝ))]
  have hKpos : 0 < 2 * Real.sqrt 2 * C0 / ((2 : ℝ) ^ s * Real.Gamma ((s + 1) / 2)) := by
    have : 0 < Real.Gamma ((s + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine ⟨2 * Real.sqrt 2 * C0 / ((2 : ℝ) ^ s * Real.Gamma ((s + 1) / 2)), hKpos, fun ℓ hℓ => ?_⟩
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hden_pos : 0 < 2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s := by
    have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) ℓ
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos ℓ)
    have := gammaNorm_pos hs
    have := Real.pi_pos
    positivity
  unfold A_coeff
  refine (div_le_div_of_nonneg_right (hI_bound ℓ hℓ) hden_pos.le).trans ?_
  have hw := wendel_uniform_bound hs hℓ
  have hratio_eq : C0 * Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
      (2 * Real.pi * risingFact (1 / 2 : ℝ) ℓ * (ℓ.factorial : ℝ) * gammaNorm s) =
      (C0 / ((2 : ℝ) ^ s * Real.Gamma ((s + 1) / 2))) *
        (Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
          (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + s / 2))) * chiCoeff s ℓ := by
    rw [risingFact_half_eq_Gamma ℓ]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hGl_ne : Real.Gamma ((ℓ : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    by_cases hs0 : s = 0
    · subst hs0
      unfold chiCoeff gammaNorm
      simp only [↓reduceIte, zero_div, add_zero, zero_add, Real.rpow_zero, one_mul, Real.Gamma_one_half_eq]
      have hGl_fac : (ℓ.factorial : ℝ) = (ℓ : ℝ) * Real.Gamma (ℓ : ℝ) := by
        have : Real.Gamma ((ℓ : ℝ) + 1) = (ℓ.factorial : ℝ) := Real.Gamma_nat_eq_factorial ℓ
        rw [← this, Real.Gamma_add_one (by linarith)]
      have hGl_pos : Real.Gamma (ℓ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := by linarith
      rw [hGl_fac]
      calc
        C0 * Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ (1 / 2 : ℝ) /
            (2 * Real.pi * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) * ((ℓ : ℝ) * Real.Gamma (ℓ : ℝ)) * 1)
          = (C0 / Real.sqrt Real.pi) *
              (Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ (1 / 2 : ℝ) / (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma (ℓ : ℝ))) *
              (1 / (2 * (ℓ : ℝ))) * (Real.sqrt Real.pi ^ 2 / Real.pi) := by field_simp
        _ = (C0 / Real.sqrt Real.pi) *
              (Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ (1 / 2 : ℝ) / (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Real.Gamma (ℓ : ℝ))) *
              (1 / (2 * (ℓ : ℝ))) := by rw [hsqpi, div_self Real.pi_pos.ne', mul_one]
    · rw [chiCoeff_eq_Gamma hs hs0 hℓ]
      unfold gammaNorm
      rw [if_neg hs0]
      have hdup := Real.Gamma_mul_Gamma_add_half (s / 2)
      have h2s : 2 * (s / 2) = s := by ring
      have hshalf : s / 2 + 1 / 2 = (s + 1) / 2 := by ring
      rw [h2s, hshalf] at hdup
      have habs_dup : |Real.Gamma (s / 2)| * Real.Gamma ((s + 1) / 2) =
          |Real.Gamma s| * (2 : ℝ) ^ (1 - s) * Real.sqrt Real.pi := by
        have hG1 : 0 < Real.Gamma ((s + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
        have h2p : 0 < (2 : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos two_pos _
        have habs := congr_arg abs hdup
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hG1, abs_of_pos h2p, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)] at habs
        exact habs
      have hGs_eq : |Real.Gamma s| = |Real.Gamma (s / 2)| * Real.Gamma ((s + 1) / 2) * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi := by
        have hpow : (2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ (s - 1) = 1 := by
          rw [← Real.rpow_add two_pos]; simp
        have hmul := congr_arg (fun x => x * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi) habs_dup.symm
        calc
          |Real.Gamma s| = |Real.Gamma s| * ((2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ (s - 1)) * (Real.sqrt Real.pi / Real.sqrt Real.pi) := by
            rw [hpow, div_self hsq_ne, mul_one, mul_one]
          _ = |Real.Gamma s| * (2 : ℝ) ^ (1 - s) * Real.sqrt Real.pi * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi := by ring
          _ = _ := hmul
      have hGs2_ne : |Real.Gamma (s / 2)| ≠ 0 := by
        refine abs_ne_zero.mpr (Real.Gamma_ne_zero fun m hm => ?_)
        rcases m with _ | m
        · simp at hm; exact hs0 hm
        · push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
      set Gls : ℝ := Real.Gamma ((ℓ : ℝ) + s / 2)
      have hGls_ne : Gls ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hGhalf_ne : Real.Gamma ((s + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h2mul : (2 : ℝ) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s := by
        rw [mul_rpow_eq_add_one two_pos]; congr 1; ring
      rw [hGs_eq]
      have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h2sm1_ne : (2 : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      calc
        C0 * Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
            (2 * Real.pi * (Real.Gamma ((ℓ : ℝ) + 1 / 2) / Real.sqrt Real.pi) * (ℓ.factorial : ℝ) *
              (|Real.Gamma (s / 2)| * Real.Gamma ((s + 1) / 2) * (2 : ℝ) ^ (s - 1) / Real.sqrt Real.pi))
          = C0 * Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
              ((2 * (2 : ℝ) ^ (s - 1)) * Real.Gamma ((s + 1) / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2) *
                (ℓ.factorial : ℝ) * |Real.Gamma (s / 2)|) * (Real.sqrt Real.pi ^ 2 / Real.pi) := by field_simp
        _ = C0 * Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) /
              ((2 : ℝ) ^ s * Real.Gamma ((s + 1) / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2) *
                (ℓ.factorial : ℝ) * |Real.Gamma (s / 2)|) := by rw [h2mul, hsqpi, div_self Real.pi_pos.ne', mul_one]
        _ = C0 / ((2 : ℝ) ^ s * Real.Gamma ((s + 1) / 2)) *
              (Real.Gamma (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ ((s + 1) / 2) / (Real.Gamma ((ℓ : ℝ) + 1 / 2) * Gls)) *
              (Gls / ((ℓ.factorial : ℝ) * |Real.Gamma (s / 2)|)) := by field_simp
  rw [hratio_eq]
  have hpre : 0 < C0 / ((2 : ℝ) ^ s * Real.Gamma ((s + 1) / 2)) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (s + 1) / 2)
    positivity
  have hmul1 := mul_le_mul_of_nonneg_left hw hpre.le
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (chiCoeff_pos hs hℓ).le
  refine hmul2.trans_eq ?_
  ring

/-- Laplace kernel `L_s(r, θ)` for all three regimes `s > 0`, `s = 0`, `s ∈ (-1, 0)`. -/
private def laplaceKernel (s r θ : ℝ) : ℝ :=
  if s = 0 then (Real.exp (-(r * θ)) - Real.exp (-r)) / r
  else if 0 < s then r ^ (s - 1) * Real.exp (-(r * θ)) / Real.Gamma s
  else r ^ (s - 1) * (Real.exp (-(r * θ)) - 1) / |Real.Gamma s|

private lemma integral_Ioi_laplaceKernel {s θ : ℝ} (hs : -1 < s) (hθ : 0 < θ) :
    ∫ r in Ioi (0 : ℝ), laplaceKernel s r θ = rieszKernel s θ := by
  unfold laplaceKernel rieszKernel
  split_ifs with hs0 hpos
  · -- s = 0: Frullani via Tonelli on Ioi 0 × Ioo (min θ 1) (max θ 1)
    have hfrullani : ∀ a b : ℝ, 0 < a → a ≤ b →
        ∫ r in Ioi (0 : ℝ), (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r = Real.log (b / a) := by
      intro a b ha hab
      have hinner : ∀ r : ℝ, 0 < r →
          ∫ y in Ioo a b, Real.exp (-(r * y)) = (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r := by
        intro r hr
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
        have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y : ℝ => -Real.exp (-(r * y)) / r) (Real.exp (-(r * y))) y := by
          intro y _
          have h1 := (((hasDerivAt_id y).const_mul r).neg).exp.neg.div_const r
          refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; field_simp [hr.ne']
        have hint : IntervalIntegrable (fun y : ℝ => Real.exp (-(r * y))) volume a b :=
          (by fun_prop : Continuous fun y : ℝ => Real.exp (-(r * y))).intervalIntegrable a b
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        ring
      have hprod_int : Integrable (Function.uncurry fun r y : ℝ => Real.exp (-(r * y)))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) := by
        rw [integrable_prod_iff]
        · constructor
          · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
            exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(r * y))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          · have hnorm_int : IntegrableOn (fun r : ℝ => (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r) (Ioi (0 : ℝ)) := by
              have hdom : IntegrableOn (fun r : ℝ => (b - a) * Real.exp (-(a * r))) (Ioi (0 : ℝ)) := by
                have := (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul (b - a)
                exact IntegrableOn.congr_fun this (fun r _ => by ring_nf) measurableSet_Ioi
              refine hdom.mono' ?_ ?_
              · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
                refine ContinuousOn.div (by fun_prop) continuousOn_id fun r hr => (mem_Ioi.mp hr).ne'
              · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
                have hrpos : 0 < r := mem_Ioi.mp hr
                have hnonneg : 0 ≤ (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r := by
                  refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) hrpos.le
                  nlinarith
                rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← hinner r hrpos]
                have hle : ∫ y in Ioo a b, Real.exp (-(r * y)) ≤ ∫ _ in Ioo a b, Real.exp (-(a * r)) := by
                  refine setIntegral_mono_on
                    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(r * y))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun y hy => ?_
                  exact Real.exp_le_exp.mpr (by nlinarith [hy.1])
                refine hle.trans_eq ?_
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
            refine hnorm_int.congr ?_
            refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
            have hrpos : 0 < r := mem_Ioi.mp hr
            dsimp only [Function.uncurry]
            rw [← hinner r hrpos]
            refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        · exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2))).aestronglyMeasurable
      have hswap := integral_integral_swap hprod_int
      have hLHS : ∫ r in Ioi (0 : ℝ), ∫ y in Ioo a b, Real.exp (-(r * y)) =
          ∫ r in Ioi (0 : ℝ), (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr => hinner r (mem_Ioi.mp hr)
      have hRHS : ∫ y in Ioo a b, ∫ r in Ioi (0 : ℝ), Real.exp (-(r * y)) = Real.log (b / a) := by
        have hI : ∀ y ∈ Ioo a b, ∫ r in Ioi (0 : ℝ), Real.exp (-(r * y)) = y⁻¹ := by
          intro y hy
          have hypos : 0 < y := lt_trans ha hy.1
          have h1 := integral_exp_mul_Ioi (a := -y) (by linarith) 0
          have h2 : ∫ r in Ioi (0 : ℝ), Real.exp (-(r * y)) = ∫ r in Ioi (0 : ℝ), Real.exp (-y * r) :=
            setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring_nf
          rw [h2, h1]
          simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
        have hlog : ∫ y in a..b, y⁻¹ = Real.log (b / a) := by
          have hd : ∀ y ∈ uIcc a b, HasDerivAt Real.log y⁻¹ y := fun y hy => by
            rw [uIcc_of_le hab] at hy
            exact Real.hasDerivAt_log (lt_of_lt_of_le ha hy.1).ne'
          have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hab]
            exact continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le ha hy.1).ne'
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']
        rw [setIntegral_congr_fun measurableSet_Ioo hI, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hab, hlog]
      rw [hLHS, hRHS] at hswap
      exact hswap
    rcases le_total θ 1 with hle | hge
    · have h := hfrullani θ 1 hθ hle
      simpa [Real.log_div one_ne_zero hθ.ne'] using h
    · have h := hfrullani 1 θ zero_lt_one hge
      have hneg : ∫ r in Ioi (0 : ℝ), (Real.exp (-(r * θ)) - Real.exp (-r)) / r =
          -(∫ r in Ioi (0 : ℝ), (Real.exp (-(r * 1)) - Real.exp (-(r * θ))) / r) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by rw [mul_one]; ring
      rw [hneg, h, div_one]
  · -- s > 0
    have hI := integral_Ioi_rpow_mul_exp_neg_mul (s := s - 1) (c := θ) (by linarith) hθ
    have h1 : s - 1 + 1 = s := by ring
    rw [h1] at hI
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-(r * θ)) / Real.Gamma s =
        (Real.Gamma s)⁻¹ * ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-(θ * r)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring_nf
    rw [hcongr, hI]
    have hne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
    field_simp
  · -- s ∈ (-1, 0): Tonelli on Ioi 0 × Ioo 0 θ
    have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
    have hG1 : Real.Gamma (s + 1) = (-s) * |Real.Gamma s| := by
      have h1 := Real.Gamma_add_one hs0
      have hGpos : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hGneg : Real.Gamma s < 0 := by nlinarith
      rw [abs_of_neg hGneg]; linarith
    have hinner : ∀ r : ℝ, 0 < r →
        ∫ y in Ioo (0 : ℝ) θ, r ^ s * Real.exp (-(r * y)) = r ^ (s - 1) * (1 - Real.exp (-(r * θ))) := by
      intro r hr
      rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hθ.le]
      have hd : ∀ y ∈ uIcc (0 : ℝ) θ, HasDerivAt (fun y : ℝ => -Real.exp (-(r * y)) / r) (Real.exp (-(r * y))) y := by
        intro y _
        have h1 := (((hasDerivAt_id y).const_mul r).neg).exp.neg.div_const r
        refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; field_simp [hr.ne']
      have hint : IntervalIntegrable (fun y : ℝ => Real.exp (-(r * y))) volume 0 θ :=
        (by fun_prop : Continuous fun y : ℝ => Real.exp (-(r * y))).intervalIntegrable 0 θ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [mul_zero, neg_zero, Real.exp_zero]
      have hpow : r ^ s / r = r ^ (s - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1
      calc
        r ^ s * (-Real.exp (-(r * θ)) / r - -1 / r) = (r ^ s / r) * (1 - Real.exp (-(r * θ))) := by ring
        _ = r ^ (s - 1) * (1 - Real.exp (-(r * θ))) := by rw [hpow]
    have hprod_int : Integrable (Function.uncurry fun r y : ℝ => r ^ s * Real.exp (-(r * y)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) θ))) := by
      rw [integrable_prod_iff']
      · constructor
        · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_)
          have := integrableOn_rpow_mul_exp_neg_mul hs (c := y) hy.1
          exact IntegrableOn.congr_fun this (fun r _ => by dsimp only [Function.uncurry]; ring_nf) measurableSet_Ioi
        · have hy_int : IntegrableOn (fun y : ℝ => y ^ (-(s + 1)) * Real.Gamma (s + 1)) (Ioo (0 : ℝ) θ) := by
            have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := θ) (r := -(s + 1)) (by linarith)
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.le] at hi
            exact hi.mul_const (Real.Gamma (s + 1))
          refine hy_int.congr ?_
          refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_)
          have hI := integral_Ioi_rpow_mul_exp_neg_mul hs (c := y) hy.1
          dsimp only [Function.uncurry]
          rw [← hI]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hr) _) (Real.exp_pos _))]
          ring_nf
      · rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioo)
        refine ContinuousOn.mul ?_ (by fun_prop)
        exact continuousOn_of_forall_continuousAt fun p hp =>
          continuousAt_fst.rpow continuousAt_const (Or.inl (mem_Ioi.mp hp.1).ne')
    have hswap := integral_integral_swap hprod_int
    have hLHS : ∫ r in Ioi (0 : ℝ), ∫ y in Ioo (0 : ℝ) θ, r ^ s * Real.exp (-(r * y)) =
        ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * (1 - Real.exp (-(r * θ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr => hinner r (mem_Ioi.mp hr)
    have hRHS : ∫ y in Ioo (0 : ℝ) θ, ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(r * y)) =
        |Real.Gamma s| * θ ^ (-s) := by
      have hI : ∀ y ∈ Ioo (0 : ℝ) θ,
          ∫ r in Ioi (0 : ℝ), r ^ s * Real.exp (-(r * y)) = Real.Gamma (s + 1) * y ^ (-(s + 1)) := by
        intro y hy
        have h1 := integral_Ioi_rpow_mul_exp_neg_mul hs (c := y) hy.1
        rw [mul_comm, ← h1]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioo hI, integral_const_mul,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.le,
        integral_rpow (Or.inl (by linarith))]
      have h0 : (0 : ℝ) ^ (-(s + 1) + 1) = 0 := Real.zero_rpow (by linarith)
      have hexp : -(s + 1) + 1 = -s := by ring
      rw [h0, sub_zero, hexp, hG1]
      have hne : -s ≠ 0 := by linarith
      field_simp
    rw [hLHS, hRHS] at hswap
    have hneg : ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * (Real.exp (-(r * θ)) - 1) / |Real.Gamma s| =
        -(|Real.Gamma s|⁻¹ * ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * (1 - Real.exp (-(r * θ)))) := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
    rw [hneg, hswap]
    have hne : |Real.Gamma s| ≠ 0 := by
      have hposG := gammaNorm_pos hs
      unfold gammaNorm at hposG
      rw [if_neg hs0] at hposG
      exact hposG.ne'
    field_simp

private lemma integral_Ioi_abs_laplaceKernel {s θ : ℝ} (hs : -1 < s) (hθ : 0 < θ) :
    ∫ r in Ioi (0 : ℝ), |laplaceKernel s r θ| = |rieszKernel s θ| := by
  have hmain := integral_Ioi_laplaceKernel hs hθ
  unfold laplaceKernel rieszKernel at hmain ⊢
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte] at hmain ⊢
    rcases le_total θ 1 with hle | hge
    · have h1 : ∀ r ∈ Ioi (0 : ℝ), |(Real.exp (-(r * θ)) - Real.exp (-r)) / r| =
          (Real.exp (-(r * θ)) - Real.exp (-r)) / r := fun r hr =>
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hr]))) (mem_Ioi.mp hr).le)
      rw [setIntegral_congr_fun measurableSet_Ioi h1, hmain, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hθ.le hle))]
    · have h1 : ∀ r ∈ Ioi (0 : ℝ), |(Real.exp (-(r * θ)) - Real.exp (-r)) / r| =
          -((Real.exp (-(r * θ)) - Real.exp (-r)) / r) := fun r hr =>
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hr]))) (mem_Ioi.mp hr).le)
      rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_neg, hmain, neg_neg, abs_neg,
        abs_of_nonneg (Real.log_nonneg hge)]
  · by_cases hpos : 0 < s
    · simp only [hs0, hpos, ↓reduceIte] at hmain ⊢
      have h1 : ∀ r ∈ Ioi (0 : ℝ), |r ^ (s - 1) * Real.exp (-(r * θ)) / Real.Gamma s| =
          r ^ (s - 1) * Real.exp (-(r * θ)) / Real.Gamma s := fun r hr =>
        abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le)
          (Real.Gamma_pos_of_pos hpos).le)
      rw [setIntegral_congr_fun measurableSet_Ioi h1, hmain, abs_of_pos (Real.rpow_pos_of_pos hθ _)]
    · simp only [hs0, hpos, ↓reduceIte] at hmain ⊢
      have h1 : ∀ r ∈ Ioi (0 : ℝ), abs (r ^ (s - 1) * (Real.exp (-(r * θ)) - 1) / |Real.Gamma s|) =
          -(r ^ (s - 1) * (Real.exp (-(r * θ)) - 1) / |Real.Gamma s|) := fun r hr => by
        have hle : Real.exp (-(r * θ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hr])
        exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (by linarith)) (abs_nonneg _))
      rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_neg, hmain, neg_neg, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos hθ _)]

private lemma integrableOn_laplaceKernel {s θ : ℝ} (hs : -1 < s) (hθ : 0 < θ) :
    IntegrableOn (fun r : ℝ => laplaceKernel s r θ) (Ioi (0 : ℝ)) := by
  unfold laplaceKernel
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte]
    have hmeas : AEStronglyMeasurable (fun r : ℝ => (Real.exp (-(r * θ)) - Real.exp (-r)) / r)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (ContinuousOn.div (by fun_prop) continuousOn_id fun r hr => (mem_Ioi.mp hr).ne').aestronglyMeasurable
        measurableSet_Ioi
    have hdom : IntegrableOn (fun r : ℝ => |1 - θ| * Real.exp (-(min θ 1 * r))) (Ioi (0 : ℝ)) := by
      have hmin : 0 < min θ 1 := lt_min hθ zero_lt_one
      have := (integrableOn_exp_mul_Ioi (a := -(min θ 1)) (by linarith) 0).const_mul |1 - θ|
      exact IntegrableOn.congr_fun this (fun r _ => by ring_nf) measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
    have hrpos : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hrpos]
    rcases le_total θ 1 with hle | hge
    · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have h1 : Real.exp (-(r * θ)) - Real.exp (-r) = Real.exp (-(θ * r)) * (1 - Real.exp (-((1 - θ) * r))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2 <;> ring
      have h2 : 0 ≤ 1 - Real.exp (-((1 - θ) * r)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h3 : 1 - Real.exp (-((1 - θ) * r)) ≤ (1 - θ) * r := by
        linarith [Real.add_one_le_exp (-((1 - θ) * r))]
      rw [h1, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h2), div_le_iff₀ hrpos]
      nlinarith [Real.exp_pos (-(θ * r))]
    · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]
      have h1 : Real.exp (-r) - Real.exp (-(r * θ)) = Real.exp (-(1 * r)) * (1 - Real.exp (-((θ - 1) * r))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2 <;> ring
      have h2 : 0 ≤ 1 - Real.exp (-((θ - 1) * r)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h3 : 1 - Real.exp (-((θ - 1) * r)) ≤ (θ - 1) * r := by
        linarith [Real.add_one_le_exp (-((θ - 1) * r))]
      rw [abs_sub_comm, h1, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h2), div_le_iff₀ hrpos]
      nlinarith [Real.exp_pos (-(1 * r))]
  · by_cases hpos : 0 < s
    · simp only [hs0, hpos, ↓reduceIte]
      have := (integrableOn_rpow_mul_exp_neg_mul (s := s - 1) (by linarith) hθ).div_const (Real.Gamma s)
      exact IntegrableOn.congr_fun this (fun r _ => by ring_nf) measurableSet_Ioi
    · simp only [hs0, hpos, ↓reduceIte]
      have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
      have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ (s - 1) * (Real.exp (-(r * θ)) - 1) / |Real.Gamma s|)
          (volume.restrict (Ioi (0 : ℝ))) := by
        refine (ContinuousOn.div_const (ContinuousOn.mul ?_ (by fun_prop)) _).aestronglyMeasurable measurableSet_Ioi
        exact continuousOn_of_forall_continuousAt fun r hr =>
          continuousAt_id.rpow continuousAt_const (Or.inl (mem_Ioi.mp hr).ne')
      have hdom1 : IntegrableOn (fun r : ℝ => θ * r ^ s / |Real.Gamma s|) (Ioc (0 : ℝ) 1) := by
        have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s) hs
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
        exact (hi.const_mul θ).div_const |Real.Gamma s|
      have hdom2 : IntegrableOn (fun r : ℝ => r ^ (s - 1) / |Real.Gamma s|) (Ioi (1 : ℝ)) := by
        have hi := integrableOn_Ioi_rpow_of_lt (a := s - 1) (by linarith) zero_lt_one
        exact hi.div_const |Real.Gamma s|
      have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · refine hdom1.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => ?_)
        have hrpos : 0 < r := hr.1
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrpos _), abs_abs]
        have h1 : |Real.exp (-(r * θ)) - 1| ≤ r * θ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
          linarith [Real.add_one_le_exp (-(r * θ))]
        have hpow : r ^ (s - 1) * r = r ^ s := by
          rw [rpow_mul_eq_add_one hrpos]; congr 1; ring
        refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
        calc
          r ^ (s - 1) * |Real.exp (-(r * θ)) - 1| ≤ r ^ (s - 1) * (r * θ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hrpos.le _)
          _ = θ * (r ^ (s - 1) * r) := by ring
          _ = θ * r ^ s := by rw [hpow]
      · refine hdom2.mono' (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
        have hrpos : 0 < r := lt_trans zero_lt_one (mem_Ioi.mp hr)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrpos _), abs_abs]
        have h1 : |Real.exp (-(r * θ)) - 1| ≤ 1 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
          linarith [Real.exp_pos (-(r * θ))]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Real.rpow_nonneg hrpos.le _) h1) (abs_nonneg _)

/-- Termwise integration of Lemma 1 for fixed `r > 0`: exact series for `c_n(e^{-r θ})`. -/
private lemma hasSum_jacobiCoeff_exp_neg_mul {α β r : ℝ} {n : ℕ}
    (hα : -1 < α) (hβ : -1 < β) (hr : 0 < r) (hn : 1 ≤ n) :
    HasSum (fun ℓ : ℕ =>
        r * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
          (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ)) *
          (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) -
            Real.exp (-(Real.pi * r / 2)) * jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))))
      (jacobiCoeff α β n (fun θ => Real.exp (-(r * θ)))) := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_jacobiPoly α β n
  let w : ℕ → ℝ := fun ℓ =>
    r * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
      (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ))
  let F : ℕ → ℝ → ℝ := fun ℓ t =>
    w ℓ * (Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) -
        Real.exp (-(Real.pi * r / 2)) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
      jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β
  let bound : ℕ → ℝ → ℝ := fun ℓ t =>
    (r * 2 * M * binomHalfAbs (ℓ + 1)) * ((1 - t) ^ α * (1 + t) ^ β)
  let c0 : ℝ := (1 - Real.exp (-(Real.pi * r / 2))) / Real.sinh (Real.pi * r / 2)
  have hw_le : ∀ ℓ : ℕ, w ℓ ≤ r * binomHalfAbs (ℓ + 1) := by
    intro ℓ
    dsimp only [w]
    have h1 := Gamma_sq_div_le_binomHalfAbs (Nat.succ_pos ℓ) r
    calc
      r * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
          (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ))
        = r * (‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
            (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ))) := by ring
      _ ≤ r * binomHalfAbs (ℓ + 1) := mul_le_mul_of_nonneg_left h1 hr.le
  have hF_meas : ∀ ℓ, AEStronglyMeasurable (F ℓ) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    intro ℓ
    have hc : ContinuousOn (fun t : ℝ =>
        (w ℓ * (Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) -
          Real.exp (-(Real.pi * r / 2)) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))) *
          jacobiPoly α β n t) * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
      ContinuousOn.mul (ContinuousOn.mul (by fun_prop) (continuous_jacobiPoly α β n).continuousOn)
        (continuousOn_jacobi_weight α β)
    exact (hc.congr fun t _ => by dsimp only [F]; ring).aestronglyMeasurable measurableSet_Ioo
  have hF_bd : ∀ ℓ, ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), ‖F ℓ t‖ ≤ bound ℓ t := by
    intro ℓ
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h2t : 0 < 1 + t := by linarith [ht.1]
    have hw_nn : 0 ≤ w ℓ := by dsimp only [w]; have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ + 1); positivity
    have htrig : |Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) -
        Real.exp (-(Real.pi * r / 2)) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))| ≤ 2 := by
      have h1 : |Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1))| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have h2 : |Real.exp (-(Real.pi * r / 2)) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))| ≤ 1 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
        exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by linarith [mul_pos Real.pi_pos hr]))
          (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
      linarith [abs_sub (Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)))
        (Real.exp (-(Real.pi * r / 2)) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)))]
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw_nn,
      abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (Real.rpow_pos_of_pos h2t _)]
    have hprod : w ℓ * |Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) -
        Real.exp (-(Real.pi * r / 2)) * Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1))| * |jacobiPoly α β n t| ≤
        r * 2 * M * binomHalfAbs (ℓ + 1) := by
      have h1 := mul_le_mul (hw_le ℓ) htrig (abs_nonneg _) (mul_nonneg hr.le (binomHalfAbs_pos (Nat.succ_pos ℓ)).le)
      have hbin_pos : 0 < binomHalfAbs (ℓ + 1) := binomHalfAbs_pos (Nat.succ_pos ℓ)
      have h2 := mul_le_mul h1 (hM t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) (by positivity)
      linarith
    have hm := mul_le_mul_of_nonneg_right hprod (mul_nonneg (Real.rpow_nonneg h1t.le α) (Real.rpow_nonneg h2t.le β))
    linarith
  have hbd_summ : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), Summable fun ℓ => bound ℓ t := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t _ => ?_)
    have hs := (hasSum_binomHalfAbs.mul_left (r * 2 * M * ((1 - t) ^ α * (1 + t) ^ β))).summable
    exact hs.congr fun ℓ => by dsimp only [bound]; ring
  have hbd_int : Integrable (fun t : ℝ => ∑' ℓ, bound ℓ t) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hdom : IntegrableOn (fun t : ℝ => (r * 2 * M) * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
      (integrableOn_rpow_Ioo_neg_one_one hα hβ).const_mul (r * 2 * M)
    refine IntegrableOn.congr_fun hdom (fun t _ => ?_) measurableSet_Ioo
    have hs := hasSum_binomHalfAbs.mul_left (r * 2 * M * ((1 - t) ^ α * (1 + t) ^ β))
    have heq : ∑' ℓ, bound ℓ t = r * 2 * M * ((1 - t) ^ α * (1 + t) ^ β) * 1 := by
      rw [← hs.tsum_eq]
      exact tsum_congr fun ℓ => by dsimp only [bound]; ring
    linarith
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
      HasSum (fun ℓ => F ℓ t) ((Real.exp (-(r * (Real.arccos t / 2))) - c0) *
        jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    have hs := hasSum_exp_neg_mul hr (arccos_div_two_mem ht)
    exact ((hs.mul_right (jacobiPoly α β n t)).mul_right ((1 - t) ^ α)).mul_right ((1 + t) ^ β)
  have hdct := hasSum_integral_of_dominated_convergence bound hF_meas hF_bd hbd_summ hbd_int hF_lim
  have hRHS : ∫ t in Ioo (-1 : ℝ) 1,
      (Real.exp (-(r * (Real.arccos t / 2))) - c0) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      jacobiCoeff α β n (fun θ => Real.exp (-(r * θ))) := by
    have he_int : IntegrableOn (fun t : ℝ =>
        Real.exp (-(r * (Real.arccos t / 2))) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα hβ n (g := fun t => Real.exp (-(r * (Real.arccos t / 2))))
        (by fun_prop) zero_le_one (fun t ht => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by linarith [mul_pos hr (arccos_div_two_mem ht).1]))
    have hc_int : IntegrableOn (fun t : ℝ => c0 * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα hβ n (g := fun _ => c0) continuousOn_const (abs_nonneg _) (fun _ _ => le_rfl)
    have hsub : ∫ t in Ioo (-1 : ℝ) 1,
        (Real.exp (-(r * (Real.arccos t / 2))) - c0) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
        jacobiCoeff α β n (fun θ => Real.exp (-(r * θ))) - jacobiCoeff α β n (fun _ => c0) := by
      unfold jacobiCoeff
      rw [← integral_sub he_int hc_int]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
    rw [hsub, jacobiCoeff_const_eq_zero hα hβ hn c0, sub_zero]
  rw [hRHS] at hdct
  refine hdct.congr_fun fun ℓ => ?_
  have hcos_int : IntegrableOn (fun t : ℝ =>
      Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) :=
    integrableOn_bounded_mul_jacobi hα hβ n (g := fun t => Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)))
      (by fun_prop) zero_le_one (fun t _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  have hsin_int : IntegrableOn (fun t : ℝ =>
      Real.exp (-(Real.pi * r / 2)) *
        (Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
    (integrableOn_bounded_mul_jacobi hα hβ n (g := fun t => Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)))
      (by fun_prop) zero_le_one (fun t _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))).const_mul _
  have heq : ∫ t in Ioo (-1 : ℝ) 1, F ℓ t =
      w ℓ * ∫ t in Ioo (-1 : ℝ) 1,
        (Real.cos (Real.arccos t / 2) ^ (2 * (ℓ + 1)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β -
          Real.exp (-(Real.pi * r / 2)) *
            (Real.sin (Real.arccos t / 2) ^ (2 * (ℓ + 1)) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [F]; ring
  rw [heq, integral_sub hcos_int hsin_int, integral_const_mul]
  rfl

/-- Lemma 2: Master Jacobi-Fourier Decomposition of `c_n(α, β, K_s)`. -/
private lemma jacobiCoeff_riesz_eq_sub_tsum {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -1 < β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    Summable (fun ℓ : ℕ => A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))) ∧
    Summable (fun ℓ : ℕ => B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) ∧
    jacobiCoeff α β n (rieszKernel s) =
      (∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))) -
      (-1 : ℝ) ^ n * (∑' ℓ : ℕ, B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) := by
  have hα' : -1 < α := by linarith
  obtain ⟨K, hKpos, hK⟩ := exists_A_coeff_le hs1
  have hchi_hs := hasSum_chi_mul_jacobiCoeff_cos_pow hα hβ hs1 hs2 hn
  have hbin_hs := hasSum_binomHalf_mul_jacobiCoeff_sin_pow hα' hβ hn
  have hA_nonneg : ∀ ℓ : ℕ, 0 ≤ A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
    intro ℓ
    by_cases h : n ≤ ℓ + 1
    · exact mul_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (sq_nonneg _))
        (by have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ + 1); have := gammaNorm_pos hs1; have := Real.pi_pos; positivity))
        (jacobiCoeff_cos_pow_pos hα' hβ h).le
    · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ (not_le.mp h), mul_zero]
  have hB_nonneg : ∀ ℓ : ℕ, 0 ≤ B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by
    intro ℓ
    exact mul_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le) (sq_nonneg _))
      (by have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ + 1); have := gammaNorm_pos hs1; have := Real.pi_pos; positivity))
      (abs_nonneg _)
  have hA_summ : Summable (fun ℓ : ℕ => A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))) := by
    refine Summable.of_nonneg_of_le hA_nonneg (fun ℓ => ?_) (hchi_hs.summable.mul_left K)
    by_cases h : n ≤ ℓ + 1
    · have hcpos := (jacobiCoeff_cos_pow_pos hα' hβ h).le
      calc
        A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))
          ≤ (K * chiCoeff s (ℓ + 1)) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
            mul_le_mul_of_nonneg_right (hK (ℓ + 1) (Nat.succ_pos ℓ)) hcpos
        _ = K * (chiCoeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))) := by ring
    · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ (not_le.mp h), mul_zero, mul_zero, mul_zero]
  have hB_summ : Summable (fun ℓ : ℕ => B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) := by
    refine Summable.of_nonneg_of_le hB_nonneg (fun ℓ => ?_) (hbin_hs.summable.mul_left (kappaVal s))
    calc
      B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|
        ≤ (kappaVal s * binomHalfAbs (ℓ + 1)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| :=
          mul_le_mul_of_nonneg_right (B_coeff_le hs1 (Nat.succ_pos ℓ)) (abs_nonneg _)
      _ = kappaVal s * (binomHalfAbs (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) := by ring
  refine ⟨hA_summ, hB_summ, ?_⟩
  -- Step 1: Fubini to write c_n(K_s) = (1/γ(s)) ∫_0^∞ r^{s-1} c_n(e^{-r θ}) dr
  obtain ⟨M, hMpos, hM⟩ := exists_bound_jacobiPoly α β n
  have hprod_int : Integrable (Function.uncurry fun t r : ℝ =>
      laplaceKernel s r (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff]
    · constructor
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
        have h1 := (integrableOn_laplaceKernel hs1 (arccos_div_two_mem ht).1).mul_const
          (jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
        exact IntegrableOn.congr_fun h1 (fun r _ => by dsimp only [Function.uncurry]; ring) measurableSet_Ioi
      · have hnorm_int : IntegrableOn (fun t : ℝ =>
            |rieszKernel s (Real.arccos t / 2)| * |jacobiPoly α β n t| * (1 - t) ^ α * (1 + t) ^ β)
            (Ioo (-1 : ℝ) 1) := by
          have hdom : IntegrableOn (fun t : ℝ =>
              M * (if s = 0 then (Real.log (Real.pi / 2) + 1) * (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (α - 1 / 2) * (1 + t) ^ β
                   else if 0 < s then (2 : ℝ) ^ (s / 2) * (1 - t) ^ (α - s / 2) * (1 + t) ^ β
                   else (Real.pi / 2) ^ (-s) * (1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) := by
            split_ifs with hs0 hpos
            · have hb : IntegrableOn (fun t : ℝ =>
                  (M * ((Real.log (Real.pi / 2) + 1) * (2 : ℝ) ^ (1 / 2 : ℝ))) * ((1 - t) ^ (α - 1 / 2) * (1 + t) ^ β))
                  (Ioo (-1 : ℝ) 1) :=
                (integrableOn_rpow_Ioo_neg_one_one (u := α - 1 / 2) (v := β) (by linarith) hβ).const_mul _
              exact IntegrableOn.congr_fun hb (fun t _ => by ring) measurableSet_Ioo
            · have hb : IntegrableOn (fun t : ℝ =>
                  (M * (2 : ℝ) ^ (s / 2)) * ((1 - t) ^ (α - s / 2) * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
                (integrableOn_rpow_Ioo_neg_one_one (u := α - s / 2) (v := β) (by linarith) hβ).const_mul _
              exact IntegrableOn.congr_fun hb (fun t _ => by ring) measurableSet_Ioo
            · have hb : IntegrableOn (fun t : ℝ =>
                  (M * (Real.pi / 2) ^ (-s)) * ((1 - t) ^ α * (1 + t) ^ β)) (Ioo (-1 : ℝ) 1) :=
                (integrableOn_rpow_Ioo_neg_one_one hα' hβ).const_mul _
              exact IntegrableOn.congr_fun hb (fun t _ => by ring) measurableSet_Ioo
          refine hdom.mono' ?_ ?_
          · have hc : ContinuousOn (fun t : ℝ =>
                (|rieszKernel s (Real.arccos t / 2)| * |jacobiPoly α β n t|) * ((1 - t) ^ α * (1 + t) ^ β))
                (Ioo (-1 : ℝ) 1) := by
              refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.abs ?_) (continuous_jacobiPoly α β n).continuousOn.abs)
                (continuousOn_jacobi_weight α β)
              unfold rieszKernel
              split_ifs
              · refine ContinuousOn.neg ?_
                exact continuousOn_of_forall_continuousAt fun t ht =>
                  ((by fun_prop : ContinuousAt (fun x => Real.arccos x / 2) t).log (arccos_div_two_mem ht).1.ne')
              · exact continuousOn_of_forall_continuousAt fun t ht =>
                  ((by fun_prop : ContinuousAt (fun x => Real.arccos x / 2) t).rpow continuousAt_const (Or.inl (arccos_div_two_mem ht).1.ne'))
              · refine ContinuousOn.neg ?_
                exact continuousOn_of_forall_continuousAt fun t ht =>
                  ((by fun_prop : ContinuousAt (fun x => Real.arccos x / 2) t).rpow continuousAt_const (Or.inl (arccos_div_two_mem ht).1.ne'))
            exact (hc.congr fun t _ => by ring).aestronglyMeasurable measurableSet_Ioo
          · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
            have hθ := arccos_div_two_mem ht
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have h2t : 0 < 1 + t := by linarith [ht.1]
            have hsin_pos : 0 < Real.sin (Real.arccos t / 2) :=
              Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
            have hsin_le : Real.sin (Real.arccos t / 2) ≤ Real.arccos t / 2 :=
              Real.sin_le hθ.1.le
            have hjb : |jacobiPoly α β n t| ≤ M := hM t ⟨ht.1.le, ht.2.le⟩
            have hw_pos : 0 ≤ (1 - t) ^ α * (1 + t) ^ β :=
              mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg h2t.le _)
            have h1t_p : 0 ≤ (1 - t) ^ α := Real.rpow_nonneg h1t.le _
            have h2t_p : 0 ≤ (1 + t) ^ β := Real.rpow_nonneg h2t.le _
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            unfold rieszKernel
            split_ifs with hs0 hpos
            · have hKbd : |-Real.log (Real.arccos t / 2)| ≤
                  (Real.log (Real.pi / 2) + 1) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
                have hsin_inv : (Real.sin (Real.arccos t / 2))⁻¹ =
                    (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
                  rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, Real.div_rpow h1t.le two_pos.le,
                    inv_div, div_eq_mul_inv, ← Real.rpow_neg h1t.le]
                rw [← hsin_inv, abs_neg]
                have hsin_inv_ge1 : 1 ≤ (Real.sin (Real.arccos t / 2))⁻¹ :=
                  one_le_inv₀ hsin_pos |>.mpr (Real.sin_le_one _)
                have hlog_ge : -Real.log (Real.arccos t / 2) ≤ (Real.sin (Real.arccos t / 2))⁻¹ := by
                  have h1 : Real.log (Real.sin (Real.arccos t / 2)) ≤ Real.log (Real.arccos t / 2) :=
                    Real.log_le_log hsin_pos hsin_le
                  have h2 : -Real.log (Real.sin (Real.arccos t / 2)) ≤ (Real.sin (Real.arccos t / 2))⁻¹ := by
                    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hsin_pos)
                    rw [Real.log_inv] at this; linarith
                  linarith
                have hlog_le : Real.log (Real.arccos t / 2) ≤ Real.log (Real.pi / 2) :=
                  Real.log_le_log hθ.1 hθ.2.le
                have hlogpi_nn : 0 ≤ Real.log (Real.pi / 2) := Real.log_nonneg (by linarith [Real.pi_gt_three])
                rw [abs_le]
                constructor <;> nlinarith
              have hlogpi_nn : 0 ≤ Real.log (Real.pi / 2) := Real.log_nonneg (by linarith [Real.pi_gt_three])
              have hprod := mul_le_mul hKbd hjb (abs_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_right hprod hw_pos
              have hpow : (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ α = (1 - t) ^ (α - 1 / 2) := by
                rw [← Real.rpow_add h1t]; congr 1; ring
              calc
                |-Real.log (Real.arccos t / 2)| * |jacobiPoly α β n t| * (1 - t) ^ α * (1 + t) ^ β
                  = (|-Real.log (Real.arccos t / 2)| * |jacobiPoly α β n t|) * ((1 - t) ^ α * (1 + t) ^ β) := by ring
                _ ≤ ((Real.log (Real.pi / 2) + 1) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) * M) *
                      ((1 - t) ^ α * (1 + t) ^ β) := hmul
                _ = M * ((Real.log (Real.pi / 2) + 1) * (2 : ℝ) ^ (1 / 2 : ℝ) *
                      ((1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ α) * (1 + t) ^ β) := by ring
                _ = _ := by rw [hpow]
            · have hKbd : |(Real.arccos t / 2) ^ (-s)| ≤ (2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2)) := by
                rw [abs_of_pos (Real.rpow_pos_of_pos hθ.1 _)]
                have hle : (Real.arccos t / 2) ^ (-s) ≤ (Real.sin (Real.arccos t / 2)) ^ (-s) := by
                  rw [Real.rpow_neg hθ.1.le, Real.rpow_neg hsin_pos.le]
                  exact inv_anti₀ (Real.rpow_pos_of_pos hsin_pos _) (Real.rpow_le_rpow hsin_pos.le hsin_le hpos.le)
                have hsin_rpow : (Real.sin (Real.arccos t / 2)) ^ (-s) = (2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2)) := by
                  rw [sin_arccos_div_two ht, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
                    Real.div_rpow h1t.le two_pos.le]
                  have : (1 / 2 : ℝ) * -s = -(s / 2) := by ring
                  rw [this, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
                exact hle.trans_eq hsin_rpow
              have hprod := mul_le_mul hKbd hjb (abs_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_right hprod hw_pos
              have hpow : (1 - t) ^ (-(s / 2)) * (1 - t) ^ α = (1 - t) ^ (α - s / 2) := by
                rw [← Real.rpow_add h1t]; congr 1; ring
              calc
                |(Real.arccos t / 2) ^ (-s)| * |jacobiPoly α β n t| * (1 - t) ^ α * (1 + t) ^ β
                  = (|(Real.arccos t / 2) ^ (-s)| * |jacobiPoly α β n t|) * ((1 - t) ^ α * (1 + t) ^ β) := by ring
                _ ≤ ((2 : ℝ) ^ (s / 2) * (1 - t) ^ (-(s / 2)) * M) * ((1 - t) ^ α * (1 + t) ^ β) := hmul
                _ = M * ((2 : ℝ) ^ (s / 2) * ((1 - t) ^ (-(s / 2)) * (1 - t) ^ α) * (1 + t) ^ β) := by ring
                _ = _ := by rw [hpow]
            · have hsneg : 0 ≤ -s := by linarith [not_lt.mp hpos]
              have hKbd : |-((Real.arccos t / 2) ^ (-s))| ≤ (Real.pi / 2) ^ (-s) := by
                rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hθ.1 _)]
                exact Real.rpow_le_rpow hθ.1.le hθ.2.le hsneg
              have hprod := mul_le_mul hKbd hjb (abs_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_right hprod hw_pos
              linarith
        refine hnorm_int.congr ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have h2t : 0 < 1 + t := by linarith [ht.1]
        have heq : ∫ r in Ioi (0 : ℝ),
            ‖laplaceKernel s r (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β‖ =
            (|jacobiPoly α β n t| * (1 - t) ^ α * (1 + t) ^ β) *
              ∫ r in Ioi (0 : ℝ), |laplaceKernel s r (Real.arccos t / 2)| := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (Real.rpow_pos_of_pos h2t _)]
          ring
        dsimp only [Function.uncurry]
        rw [heq, integral_Ioi_abs_laplaceKernel hs1 (arccos_div_two_mem ht).1]
        ring
    · rw [Measure.prod_restrict]
      have hc : ContinuousOn (fun p : ℝ × ℝ =>
          (laplaceKernel s p.2 (Real.arccos p.1 / 2) * jacobiPoly α β n p.1) *
            ((1 - p.1) ^ α * (1 + p.1) ^ β)) (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
        refine ContinuousOn.mul (ContinuousOn.mul ?_ ((continuous_jacobiPoly α β n).comp continuous_fst).continuousOn)
          ((continuousOn_jacobi_weight α β).comp continuous_fst.continuousOn fun p hp => hp.1)
        unfold laplaceKernel
        split_ifs
        · exact ContinuousOn.div (by fun_prop) continuous_snd.continuousOn fun p hp => (mem_Ioi.mp hp.2).ne'
        · refine ContinuousOn.div_const (ContinuousOn.mul ?_ (by fun_prop)) _
          exact continuousOn_of_forall_continuousAt fun p hp =>
            continuousAt_snd.rpow continuousAt_const (Or.inl (mem_Ioi.mp hp.2).ne')
        · refine ContinuousOn.div_const (ContinuousOn.mul ?_ (by fun_prop)) _
          exact continuousOn_of_forall_continuousAt fun p hp =>
            continuousAt_snd.rpow continuousAt_const (Or.inl (mem_Ioi.mp hp.2).ne')
      have hc' : ContinuousOn (Function.uncurry fun t r : ℝ =>
          laplaceKernel s r (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β)
          (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
        hc.congr fun p _ => by dsimp only [Function.uncurry]; ring
      exact hc'.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
  have hswap := integral_integral_swap hprod_int
  have hLHS : ∫ t in Ioo (-1 : ℝ) 1, ∫ r in Ioi (0 : ℝ),
      laplaceKernel s r (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      jacobiCoeff α β n (rieszKernel s) := by
    unfold jacobiCoeff
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have heq : ∫ r in Ioi (0 : ℝ),
        laplaceKernel s r (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
        (∫ r in Ioi (0 : ℝ), laplaceKernel s r (Real.arccos t / 2)) *
          (jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
    rw [heq, integral_Ioi_laplaceKernel hs1 (arccos_div_two_mem ht).1]
    ring
  have hRHS : ∫ r in Ioi (0 : ℝ), ∫ t in Ioo (-1 : ℝ) 1,
      laplaceKernel s r (Real.arccos t / 2) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
      ∫ r in Ioi (0 : ℝ), (r ^ (s - 1) / gammaNorm s) *
        jacobiCoeff α β n (fun θ => Real.exp (-(r * θ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have he_int : IntegrableOn (fun t : ℝ =>
        Real.exp (-(r * (Real.arccos t / 2))) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) :=
      integrableOn_bounded_mul_jacobi hα' hβ n (g := fun t => Real.exp (-(r * (Real.arccos t / 2))))
        (by fun_prop) zero_le_one (fun t ht => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by linarith [mul_pos hrpos (arccos_div_two_mem ht).1]))
    unfold laplaceKernel gammaNorm
    split_ifs with hs0 hpos
    · subst hs0
      have hc_int : IntegrableOn (fun t : ℝ =>
          Real.exp (-r) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) :=
        integrableOn_bounded_mul_jacobi hα' hβ n (g := fun _ => Real.exp (-r)) continuousOn_const
          (Real.exp_pos _).le (fun _ _ => by rw [abs_of_pos (Real.exp_pos _)])
      have h1 : ∫ t in Ioo (-1 : ℝ) 1,
          (Real.exp (-(r * (Real.arccos t / 2))) - Real.exp (-r)) / r * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
          r⁻¹ * (jacobiCoeff α β n (fun θ => Real.exp (-(r * θ))) - jacobiCoeff α β n (fun _ => Real.exp (-r))) := by
        unfold jacobiCoeff
        rw [← integral_sub he_int hc_int, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
      rw [h1, jacobiCoeff_const_eq_zero hα' hβ hn, sub_zero]
      simp [Real.rpow_neg_one]
    · unfold jacobiCoeff
      rw [← integral_const_mul, abs_of_pos (Real.Gamma_pos_of_pos hpos)]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
    · have hc_int : IntegrableOn (fun t : ℝ =>
          (1 : ℝ) * jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β) (Ioo (-1 : ℝ) 1) :=
        integrableOn_bounded_mul_jacobi hα' hβ n (g := fun _ => (1 : ℝ)) continuousOn_const
          zero_le_one (fun _ _ => by simp)
      have h1 : ∫ t in Ioo (-1 : ℝ) 1,
          r ^ (s - 1) * (Real.exp (-(r * (Real.arccos t / 2))) - 1) / |Real.Gamma s| *
            jacobiPoly α β n t * (1 - t) ^ α * (1 + t) ^ β =
          (r ^ (s - 1) / |Real.Gamma s|) *
            (jacobiCoeff α β n (fun θ => Real.exp (-(r * θ))) - jacobiCoeff α β n (fun _ => 1)) := by
        unfold jacobiCoeff
        rw [← integral_sub he_int hc_int, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
      rw [h1, jacobiCoeff_const_eq_zero hα' hβ hn, sub_zero]
  rw [hLHS, hRHS] at hswap
  -- Step 2: Interchange ∫_0^∞ dr and ∑'_ℓ using `hasSum_integral_of_summable_integral_norm`!
  let T : ℕ → ℝ → ℝ := fun ℓ r =>
    r ^ s * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
      (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s) *
      (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) -
        (-1 : ℝ) ^ n * Real.exp (-(Real.pi * r / 2)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)
  have hT_int : ∀ ℓ : ℕ, Integrable (T ℓ) (volume.restrict (Ioi (0 : ℝ))) := by
    intro ℓ
    let c1 : ℝ := jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) /
      (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s)
    let c2 : ℝ := (-1 : ℝ) ^ n * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| /
      (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s)
    have h1 := (integrableOn_A_integrand hs1 (Nat.succ_pos ℓ)).const_mul c1
    have h2 := (integrableOn_B_integrand hs1 (Nat.succ_pos ℓ)).const_mul c2
    refine IntegrableOn.congr_fun (h1.sub h2) (fun r _ => ?_) measurableSet_Ioi
    dsimp only [T, c1, c2, Pi.sub_apply]
    ring
  have hT_val : ∀ ℓ : ℕ, ∫ r in Ioi (0 : ℝ), T ℓ r =
      A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) -
      (-1 : ℝ) ^ n * (B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) := by
    intro ℓ
    let d : ℝ := 2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s
    have h1 := (integrableOn_A_integrand hs1 (Nat.succ_pos ℓ)).const_mul
      (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) / d)
    have h2 := (integrableOn_B_integrand hs1 (Nat.succ_pos ℓ)).const_mul
      ((-1 : ℝ) ^ n * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| / d)
    have heq : ∫ r in Ioi (0 : ℝ), T ℓ r =
        ∫ r in Ioi (0 : ℝ),
          ((jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) / d) *
              (r ^ s * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) -
            ((-1 : ℝ) ^ n * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| / d) *
              (r ^ s * Real.exp (-(Real.pi * r / 2)) *
                ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ => by dsimp only [T, d]; ring
    rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul]
    unfold A_coeff B_coeff
    dsimp only [d]
    ring
  have hT_norm_summ : Summable fun ℓ : ℕ => ∫ r in Ioi (0 : ℝ), ‖T ℓ r‖ := by
    refine Summable.of_nonneg_of_le
      (fun ℓ => setIntegral_nonneg measurableSet_Ioi fun r _ => norm_nonneg _)
      (fun ℓ => ?_) (hA_summ.add hB_summ)
    let d : ℝ := 2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s
    have hd_pos : 0 < d := by
      dsimp only [d]
      have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ + 1)
      have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos (ℓ + 1))
      have := gammaNorm_pos hs1
      have := Real.pi_pos
      positivity
    have hc_nn : 0 ≤ jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
      by_cases h : n ≤ ℓ + 1
      · exact (jacobiCoeff_cos_pow_pos hα' hβ h).le
      · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ (not_le.mp h)]
    have h1 := (integrableOn_A_integrand hs1 (Nat.succ_pos ℓ)).const_mul
      (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) / d)
    have h2 := (integrableOn_B_integrand hs1 (Nat.succ_pos ℓ)).const_mul
      (|jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| / d)
    have hle : ∫ r in Ioi (0 : ℝ), ‖T ℓ r‖ ≤
        ∫ r in Ioi (0 : ℝ),
          ((jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) / d) *
              (r ^ s * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2) +
            (|jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| / d) *
              (r ^ s * Real.exp (-(Real.pi * r / 2)) *
                ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2)) := by
      refine setIntegral_mono_on (hT_int ℓ).norm (h1.add h2) measurableSet_Ioi fun r hr => ?_
      have hrpos : 0 < r := mem_Ioi.mp hr
      have hfac_nn : 0 ≤ r ^ s * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 / d := by
        have := Real.rpow_nonneg hrpos.le s
        positivity
      dsimp only [T]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac_nn]
      have htr : abs (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) -
          (-1 : ℝ) ^ n * Real.exp (-(Real.pi * r / 2)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) ≤
          jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) +
            Real.exp (-(Real.pi * r / 2)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by
        have hab := abs_sub (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))))
          ((-1 : ℝ) ^ n * Real.exp (-(Real.pi * r / 2)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)
        rw [abs_of_nonneg hc_nn, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (Real.exp_pos _), abs_abs] at hab
        exact hab
      have hm := mul_le_mul_of_nonneg_left htr hfac_nn
      refine hm.trans_eq ?_
      dsimp only [d]; ring
    refine hle.trans_eq ?_
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
    unfold A_coeff B_coeff
    dsimp only [d]
    ring
  have htsum := hasSum_integral_of_summable_integral_norm hT_int hT_norm_summ
  have hT_point : ∀ r ∈ Ioi (0 : ℝ),
      ∑' ℓ : ℕ, T ℓ r = (r ^ (s - 1) / gammaNorm s) * jacobiCoeff α β n (fun θ => Real.exp (-(r * θ))) := by
    intro r hr
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hs_exp := (hasSum_jacobiCoeff_exp_neg_mul hα' hβ hrpos hn).mul_left (r ^ (s - 1) / gammaNorm s)
    rw [← hs_exp.tsum_eq]
    refine tsum_congr fun ℓ => ?_
    have hpow : r ^ (s - 1) * r = r ^ s := by
      rw [rpow_mul_eq_add_one hrpos]; congr 1; ring
    have hsin_eq : jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1))) =
        (-1 : ℝ) ^ n * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by
      by_cases h : n ≤ ℓ + 1
      · exact jacobiCoeff_sin_pow_eq_sign_mul_abs hα' hβ h
      · rw [jacobiCoeff_sin_pow_eq_zero hα' hβ (not_le.mp h), abs_zero, mul_zero]
    dsimp only [T]
    calc
      r ^ s * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
          (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s) *
          (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) -
            (-1 : ℝ) ^ n * Real.exp (-(Real.pi * r / 2)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)
        = (r ^ (s - 1) * r) * ‖Complex.Gamma (((ℓ + 1 : ℕ) : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))‖ ^ 2 /
            (2 * Real.pi * risingFact (1 / 2 : ℝ) (ℓ + 1) * ((ℓ + 1).factorial : ℝ) * gammaNorm s) *
            (jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) -
              Real.exp (-(Real.pi * r / 2)) * ((-1 : ℝ) ^ n * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)) := by
            rw [hpow]; ring
      _ = _ := by rw [← hsin_eq]; ring
  rw [hswap, ← setIntegral_congr_fun measurableSet_Ioi hT_point, ← htsum.tsum_eq]
  simp_rw [hT_val]
  rw [hA_summ.tsum_sub (hB_summ.mul_left ((-1 : ℝ) ^ n)), tsum_mul_left]

/-- Main Theorem Part 1 (Unconditional Odd-Degree Positivity):
For all real `α ≥ 0`, `β ≥ -1/2`, all `s ∈ (-1, 2α + 2)`, and all odd `n ≥ 1`,
`jacobiCoeff α β n (rieszKernel s) > 0`. -/
theorem odd_coeff_pos {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2)
    (hn : Odd n) :
    0 < jacobiCoeff α β n (rieszKernel s) := by
  have hα' : -1 < α := by linarith
  have hβ' : -1 < β := by linarith
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  obtain ⟨hA_summ, hB_summ, hdecomp⟩ := jacobiCoeff_riesz_eq_sub_tsum hα hβ' hs1 hs2 hn1
  rw [hdecomp, hn.neg_one_pow]
  have hA_term_pos : 0 < A_coeff s n * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * n)) := by
    have hA_ge := A_coeff_ge_g hs1 hn1
    have hg_pos : 0 < gSeq s n := by
      unfold gSeq
      have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have h1 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by linarith)
      have h2 : 0 < ((n : ℝ) - 1 / 2) ^ ((s + 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
      have h3 : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h4 : 0 < Real.Gamma ((n : ℝ) + s / 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hA_pos : 0 < A_coeff s n := lt_of_lt_of_le (mul_pos hg_pos (chiCoeff_pos hs1 hn1)) hA_ge
    exact mul_pos hA_pos (jacobiCoeff_cos_pow_pos hα' hβ' le_rfl)
  have hA_sum_pos : 0 < ∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
    have hle := hA_summ.le_tsum (n - 1) fun ℓ _ => by
      by_cases h : n ≤ ℓ + 1
      · exact mul_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr =>
          mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (sq_nonneg _))
          (by have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ + 1); have := gammaNorm_pos hs1; have := Real.pi_pos; positivity))
          (jacobiCoeff_cos_pow_pos hα' hβ' h).le
      · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ' (not_le.mp h), mul_zero]
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    rw [hsub] at hle
    exact lt_of_lt_of_le hA_term_pos hle
  have hB_sum_nn : 0 ≤ ∑' ℓ : ℕ, B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by
    refine tsum_nonneg fun ℓ => mul_nonneg ?_ (abs_nonneg _)
    exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le) (sq_nonneg _))
      (by have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) (ℓ + 1); have := gammaNorm_pos hs1; have := Real.pi_pos; positivity)
  linarith

/-! ### Section 5: Lemma 4 (Strict Monotonicity of `gSeq` and `ratioR`) -/

private lemma gSeq_pos {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < gSeq s ℓ := by
  unfold gSeq
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have h1 : 0 < Real.Gamma (ℓ : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < Real.Gamma ((ℓ : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((ℓ : ℝ) + s / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Lemma 4(1): `ℓ ↦ gSeq s ℓ` is strictly increasing on `ℓ ≥ 1` for every `s > -1`. -/
private lemma gSeq_strictMono_step {s : ℝ} (hs : -1 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    gSeq s ℓ < gSeq s (ℓ + 1) := by
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  set u : ℝ := 1 / (2 * (ℓ : ℝ)) with hu_def
  have hu0 : 0 < u := by rw [hu_def]; positivity
  have hu_le : u ≤ 1 / 2 := by
    rw [hu_def, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h1su : 0 < 1 + s * u := by nlinarith
  have hratio : gSeq s (ℓ + 1) / gSeq s ℓ =
      ((1 + u) / (1 - u)) ^ ((s + 1) / 2) / ((1 + u) * (1 + s * u)) := by
    unfold gSeq
    have hG1 : Real.Gamma (((ℓ + 1 : ℕ) : ℝ)) = (ℓ : ℝ) * Real.Gamma (ℓ : ℝ) := by
      push_cast; exact Real.Gamma_add_one hℓpos.ne'
    have hG2 : Real.Gamma (((ℓ + 1 : ℕ) : ℝ) + 1 / 2) = ((ℓ : ℝ) + 1 / 2) * Real.Gamma ((ℓ : ℝ) + 1 / 2) := by
      have harg : ((ℓ + 1 : ℕ) : ℝ) + 1 / 2 = ((ℓ : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one (by linarith)]
    have hG3 : Real.Gamma (((ℓ + 1 : ℕ) : ℝ) + s / 2) = ((ℓ : ℝ) + s / 2) * Real.Gamma ((ℓ : ℝ) + s / 2) := by
      have harg : ((ℓ + 1 : ℕ) : ℝ) + s / 2 = ((ℓ : ℝ) + s / 2) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one (by linarith)]
    have hsub : ((ℓ + 1 : ℕ) : ℝ) - 1 / 2 = (ℓ : ℝ) + 1 / 2 := by push_cast; ring
    have hq1 : ((ℓ : ℝ) + 1 / 2) / ((ℓ : ℝ) - 1 / 2) = (1 + u) / (1 - u) := by
      rw [hu_def]; field_simp [hℓpos.ne', (by linarith : (ℓ : ℝ) - 1 / 2 ≠ 0)]
    have hpow : (((ℓ : ℝ) + 1 / 2) ^ ((s + 1) / 2)) / (((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2)) =
        ((1 + u) / (1 - u)) ^ ((s + 1) / 2) := by
      rw [← Real.div_rpow (by linarith) (by linarith), hq1]
    have hq2 : (ℓ : ℝ) ^ 2 / (((ℓ : ℝ) + 1 / 2) * ((ℓ : ℝ) + s / 2)) = 1 / ((1 + u) * (1 + s * u)) := by
      rw [hu_def]
      have hne1 : (ℓ : ℝ) + 1 / 2 ≠ 0 := by linarith
      have hne2 : (ℓ : ℝ) + s / 2 ≠ 0 := by linarith
      field_simp [hℓpos.ne', hne1, hne2]
    rw [hG1, hG2, hG3, hsub]
    set Gl : ℝ := Real.Gamma (ℓ : ℝ)
    set Gl1 : ℝ := Real.Gamma ((ℓ : ℝ) + 1 / 2)
    set Gls : ℝ := Real.Gamma ((ℓ : ℝ) + s / 2)
    set powp : ℝ := ((ℓ : ℝ) + 1 / 2) ^ ((s + 1) / 2)
    set powm : ℝ := ((ℓ : ℝ) - 1 / 2) ^ ((s + 1) / 2)
    have hGl_ne : Gl ≠ 0 := (Real.Gamma_pos_of_pos hℓpos).ne'
    have hGl1_ne : Gl1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGls_ne : Gls ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hne_p : powm ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hne_a : (ℓ : ℝ) + 1 / 2 ≠ 0 := by linarith
    have hne_b : (ℓ : ℝ) + s / 2 ≠ 0 := by linarith
    calc
      ((ℓ : ℝ) * Gl) ^ 2 * powp /
          (((ℓ : ℝ) + 1 / 2) * Gl1 * (((ℓ : ℝ) + s / 2) * Gls)) /
          (Gl ^ 2 * powm / (Gl1 * Gls))
        = (powp / powm) *
            ((ℓ : ℝ) ^ 2 / (((ℓ : ℝ) + 1 / 2) * ((ℓ : ℝ) + s / 2))) := by field_simp
      _ = ((1 + u) / (1 - u)) ^ ((s + 1) / 2) * (1 / ((1 + u) * (1 + s * u))) := by
            dsimp only [powp, powm]; rw [hpow, hq2]
      _ = _ := by ring
  -- Unified strictly positive derivative on [0, u]
  let f : ℝ → ℝ := fun t =>
    ((s + 1) / 2) * (Real.log (1 + t) - Real.log (1 - t)) - Real.log (1 + t) - Real.log (1 + s * t)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt f
      (t * ((1 + s * t) ^ 2 + s ^ 2 * (1 - t ^ 2)) / ((1 - t ^ 2) * (1 + s * t))) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have ht3 : 0 < 1 + s * t := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hp : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      exact hp.log ht1.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      have hp : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact hp.log ht2.ne'
    have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 + s * x)) (s / (1 + s * t)) t := by
      have hp : HasDerivAt (fun x : ℝ => 1 + s * x) s t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul s)
      exact hp.log ht3.ne'
    refine ((((hd1.fun_sub hd2).const_mul ((s + 1) / 2)).fun_sub hd1).fun_sub hd3).congr_deriv ?_
    have hne : (1 - t ^ 2) ≠ 0 := by nlinarith
    field_simp [ht1.ne', ht2.ne', ht3.ne', hne]
    ring
  have hf_strict : StrictMonoOn f (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (0 : ℝ) u := ⟨ht.1.le, ht.2.le⟩
    rw [(hf_deriv t ht').deriv]
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1st : 0 < 1 + s * t := by nlinarith [ht.1, ht.2]
    have hnum : 0 < t * ((1 + s * t) ^ 2 + s ^ 2 * (1 - t ^ 2)) := by
      have hsq : 0 < (1 + s * t) ^ 2 := sq_pos_of_pos h1st
      have hnn : 0 ≤ s ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg s) h1mt2.le
      nlinarith [ht.1]
    exact div_pos hnum (mul_pos h1mt2 h1st)
  have hf_pos : 0 < f u := by
    have h0 := hf_strict ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
    simpa [f] using h0
  have hlog_eq : Real.log (gSeq s (ℓ + 1) / gSeq s ℓ) = f u := by
    rw [hratio, Real.log_div (Real.rpow_pos_of_pos (div_pos h1pu h1mu) _).ne' (mul_pos h1pu h1su).ne',
      Real.log_rpow (div_pos h1pu h1mu), Real.log_div h1pu.ne' h1mu.ne', Real.log_mul h1pu.ne' h1su.ne']
    dsimp only [f]; ring
  have hgt1 : 1 < gSeq s (ℓ + 1) / gSeq s ℓ := by
    rw [← Real.log_pos_iff (div_pos (gSeq_pos hs (by omega)) (gSeq_pos hs hℓ)).le, hlog_eq]
    exact hf_pos
  exact (one_lt_div (gSeq_pos hs hℓ)).mp hgt1

private lemma gSeq_mono {s : ℝ} (hs : -1 < s) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    gSeq s m ≤ gSeq s n := by
  induction hmn with
  | refl => exact le_rfl
  | step hle ih => exact ih.trans (gSeq_strictMono_step hs (hm.trans hle)).le

/-- Ratio `R(α, β, n, s) = c_n(chordal s) / (κ(s) |c_n(cos)|)` and normalized `R_0 = (2/π)^s R`. -/
private def ratioR (α β : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  jacobiCoeff α β n (chordalKernel s) / (kappaVal s * |jacobiCoeff α β n Real.cos|)

private def ratioR0 (α β : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (2 / Real.pi) ^ s * ratioR α β n s

private lemma ratioR_eq_Gamma {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -1 < β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    ratioR α β n s =
      Real.sqrt Real.pi * (Real.pi / 2) ^ (s + 1) *
        (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + n + 1) * Real.Gamma ((n : ℝ) + s / 2) *
          Real.Gamma (α + β + n + 5 / 2)) /
        (Real.Gamma (1 + s / 2) * Real.Gamma (α + β + n + 2 - s / 2) * Real.Gamma (α + n + 1) *
          Real.Gamma (β + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2)) := by
  have hα' : -1 < α := by linarith
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  unfold ratioR
  rw [jacobiCoeff_cos_abs hα' hβ hn]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow_ne : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGa_ne : Real.Gamma (α + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGb_ne : Real.Gamma (β + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn_ne : Real.Gamma ((n : ℝ) - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGab_ne : Real.Gamma (α + β + n + 5 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGabs_ne : Real.Gamma (α + β + n + 2 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  by_cases hs0 : s = 0
  · subst hs0
    rw [jacobiCoeff_chordal_zero hα hβ hn]
    unfold kappaVal
    simp only [↓reduceIte, zero_div, sub_zero, add_zero, zero_add, Real.rpow_one, Real.Gamma_one]
    have h2split : (2 : ℝ) ^ (α + β + 1) = 2 * (2 : ℝ) ^ (α + β) := by
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
    have h2ab_ne : (2 : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [h2split]
    field_simp
  · rw [jacobiCoeff_chordal_ne_zero hα' hβ hs1 hs2 hs0 hn]
    unfold kappaVal
    rw [if_neg hs0]
    have habs_sG : |s| * |Real.Gamma (s / 2)| = 2 * Real.Gamma (1 + s / 2) := by
      have hGpos : 0 < Real.Gamma (1 + s / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hrec : Real.Gamma (1 + s / 2) = (s / 2) * Real.Gamma (s / 2) := by
        rw [add_comm, Real.Gamma_add_one (div_ne_zero hs0 two_ne_zero)]
      have hrec2 : |Real.Gamma (1 + s / 2)| = |s / 2| * |Real.Gamma (s / 2)| := by
        rw [← abs_mul, ← hrec]
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      rw [abs_of_pos hGpos, abs_div, h2abs] at hrec2
      linarith
    have hpi_inv : ((Real.pi / 2) ^ (-s - 1))⁻¹ = (Real.pi / 2) ^ (s + 1) := by
      rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg (by positivity), inv_inv]
    set c2 : ℝ := (2 : ℝ) ^ (α + β + 1)
    set cp : ℝ := (Real.pi / 2) ^ (-s - 1)
    set nf : ℝ := (n.factorial : ℝ)
    set sqp : ℝ := Real.sqrt Real.pi
    set g1 : ℝ := Real.Gamma (α + 1 - s / 2)
    set g2 : ℝ := Real.Gamma (β + n + 1)
    set g3 : ℝ := Real.Gamma ((n : ℝ) + s / 2)
    set g4 : ℝ := Real.Gamma (α + β + n + 5 / 2)
    set g5 : ℝ := Real.Gamma (α + β + n + 2 - s / 2)
    set g6 : ℝ := Real.Gamma (α + n + 1)
    set g7 : ℝ := Real.Gamma (β + 3 / 2)
    set g8 : ℝ := Real.Gamma ((n : ℝ) - 1 / 2)
    set gabs : ℝ := |Real.Gamma (s / 2)|
    have hc2_ne : c2 ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hcp_ne : cp ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hnf_ne : nf ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsqp_ne : sqp ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hg4_ne : g4 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg5_ne : g5 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg6_ne : g6 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg7_ne : g7 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg8_ne : g8 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGs2_ne : gabs ≠ 0 := by
      refine abs_ne_zero.mpr (Real.Gamma_ne_zero fun m hm => ?_)
      rcases m with _ | m
      · simp at hm; exact hs0 hm
      · push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs_ne : |s| ≠ 0 := abs_ne_zero.mpr hs0
    have hG1s_ne : Real.Gamma (1 + s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    calc
      c2 * (g1 * g2 * g3 / (nf * gabs * g5)) /
          (|s| * cp * (c2 * (g6 * g7 * g8 / (2 * sqp * nf * g4))))
        = sqp * cp⁻¹ * (2 * g1 * g2 * g3 * g4) / ((|s| * gabs) * g5 * g6 * g7 * g8) := by
            field_simp [hc2_ne, hcp_ne, hnf_ne, hsqp_ne, hg4_ne, hg5_ne, hg6_ne, hg7_ne, hg8_ne, hGs2_ne, hs_ne]
      _ = _ := by
            dsimp only [cp, gabs]
            rw [hpi_inv, habs_sG]
            set G1s : ℝ := Real.Gamma (1 + s / 2)
            field_simp [hG1s_ne, hg5_ne, hg6_ne, hg7_ne, hg8_ne]

private lemma ratioR_pos {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -1 < β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    0 < ratioR α β n s := by
  rw [ratioR_eq_Gamma hα hβ hs1 hs2 hn]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1 : 0 < Real.Gamma (α + 1 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (β + n + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((n : ℝ) + s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (α + β + n + 5 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h5 : 0 < Real.Gamma (1 + s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : 0 < Real.Gamma (α + β + n + 2 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h7 : 0 < Real.Gamma (α + n + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h8 : 0 < Real.Gamma (β + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h9 : 0 < Real.Gamma ((n : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi := Real.pi_pos
  positivity

/-- Lemma 4(2) step ratio for `R(α, β, n, s)`. -/
private lemma ratioR_step {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -1 < β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    ratioR α β (n + 1) s / ratioR α β n s =
      ((n : ℝ) + β + 1) * ((n : ℝ) + s / 2) * ((n : ℝ) + α + β + 5 / 2) /
        (((n : ℝ) + α + β + 2 - s / 2) * ((n : ℝ) + α + 1) * ((n : ℝ) - 1 / 2)) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [ratioR_eq_Gamma hα hβ hs1 hs2 (by omega), ratioR_eq_Gamma hα hβ hs1 hs2 hn]
  have hG1 : Real.Gamma (β + ((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + β + 1) * Real.Gamma (β + n + 1) := by
    have : β + ((n + 1 : ℕ) : ℝ) + 1 = (β + n + 1) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by linarith)]; ring
  have hG2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + s / 2) = ((n : ℝ) + s / 2) * Real.Gamma ((n : ℝ) + s / 2) := by
    have : ((n + 1 : ℕ) : ℝ) + s / 2 = ((n : ℝ) + s / 2) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by linarith)]
  have hG3 : Real.Gamma (α + β + ((n + 1 : ℕ) : ℝ) + 5 / 2) =
      ((n : ℝ) + α + β + 5 / 2) * Real.Gamma (α + β + n + 5 / 2) := by
    have : α + β + ((n + 1 : ℕ) : ℝ) + 5 / 2 = (α + β + n + 5 / 2) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by linarith)]; ring
  have hG4 : Real.Gamma (α + β + ((n + 1 : ℕ) : ℝ) + 2 - s / 2) =
      ((n : ℝ) + α + β + 2 - s / 2) * Real.Gamma (α + β + n + 2 - s / 2) := by
    have : α + β + ((n + 1 : ℕ) : ℝ) + 2 - s / 2 = (α + β + n + 2 - s / 2) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by linarith)]; ring
  have hG5 : Real.Gamma (α + ((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + α + 1) * Real.Gamma (α + n + 1) := by
    have : α + ((n + 1 : ℕ) : ℝ) + 1 = (α + n + 1) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by linarith)]; ring
  have hG6 : Real.Gamma (((n + 1 : ℕ) : ℝ) - 1 / 2) = ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) := by
    have : ((n + 1 : ℕ) : ℝ) - 1 / 2 = ((n : ℝ) - 1 / 2) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by linarith)]
  rw [hG1, hG2, hG3, hG4, hG5, hG6]
  set G1 : ℝ := Real.Gamma (α + 1 - s / 2)
  set G2 : ℝ := Real.Gamma (β + n + 1)
  set G3 : ℝ := Real.Gamma ((n : ℝ) + s / 2)
  set G4 : ℝ := Real.Gamma (α + β + n + 5 / 2)
  set G5 : ℝ := Real.Gamma (1 + s / 2)
  set G6 : ℝ := Real.Gamma (α + β + n + 2 - s / 2)
  set G7 : ℝ := Real.Gamma (α + n + 1)
  set G8 : ℝ := Real.Gamma (β + 3 / 2)
  set G9 : ℝ := Real.Gamma ((n : ℝ) - 1 / 2)
  have h1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : G2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : G3 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : G4 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h5 : G5 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h6 : G6 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h7 : G7 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h8 : G8 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h9 : G9 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (Real.pi / 2) ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hd1 : (n : ℝ) + α + β + 2 - s / 2 ≠ 0 := by linarith
  have hd2 : (n : ℝ) + α + 1 ≠ 0 := by linarith
  have hd3 : (n : ℝ) - 1 / 2 ≠ 0 := by linarith
  field_simp

/-- Lemma 4(2): `n ↦ R(α, β, n, s)` is strictly increasing on `n ≥ 1` for `s ∈ [s_c, 2α + 2)`. -/
private lemma ratioR_strictMono_step {α β s : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hsc : -(1 / 2 : ℝ) ≤ α - β - 1)
    (hs1 : α - β - 1 ≤ s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    ratioR α β n s < ratioR α β (n + 1) s := by
  have hβ' : -1 < β := by linarith
  have hs1' : -1 < s := by linarith
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hrpos := ratioR_pos hα hβ' hs1' hs2 hn
  rw [← one_lt_div hrpos, ratioR_step hα hβ' hs1' hs2 hn]
  have hden : 0 < ((n : ℝ) + α + β + 2 - s / 2) * ((n : ℝ) + α + 1) * ((n : ℝ) - 1 / 2) := by
    have h1 : 0 < (n : ℝ) + α + β + 2 - s / 2 := by linarith
    have h2 : 0 < (n : ℝ) + α + 1 := by linarith
    have h3 : 0 < (n : ℝ) - 1 / 2 := by linarith
    positivity
  rw [one_lt_div hden, ← sub_pos]
  have hid : ((n : ℝ) + β + 1) * ((n : ℝ) + s / 2) * ((n : ℝ) + α + β + 5 / 2) -
      ((n : ℝ) + α + β + 2 - s / 2) * ((n : ℝ) + α + 1) * ((n : ℝ) - 1 / 2) =
      (2 * β + 3) * (α - β) * (α + β + 3) / 4 +
        (s - (α - β - 1)) * ((n : ℝ) ^ 2 + (α + β + 2) * (n : ℝ) +
          (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4) := by ring
  rw [hid]
  have hA : 0 < (2 * β + 3) * (α - β) * (α + β + 3) / 4 := by
    have h1 : 0 < 2 * β + 3 := by linarith
    have h2 : 0 < α - β := by linarith
    have h3 : 0 < α + β + 3 := by linarith
    positivity
  have hB : 0 ≤ (s - (α - β - 1)) * ((n : ℝ) ^ 2 + (α + β + 2) * (n : ℝ) +
      (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4) := by
    have hδ : 0 ≤ s - (α - β - 1) := by linarith
    have h2b1 : 0 ≤ 2 * β + 1 := by linarith
    have hb3 : 0 ≤ β + 3 := by linarith
    have hquad : 0 ≤ (n : ℝ) ^ 2 + (α + β + 2) * (n : ℝ) +
        (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4 := by
      have : 0 ≤ α + β + 2 := by linarith
      nlinarith
    exact mul_nonneg hδ hquad
  linarith

private lemma ratioR_mono {α β s : ℝ} {m n : ℕ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hsc : -(1 / 2 : ℝ) ≤ α - β - 1)
    (hs1 : α - β - 1 ≤ s) (hs2 : s < 2 * α + 2) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ratioR α β m s ≤ ratioR α β n s := by
  induction hmn with
  | refl => exact le_rfl
  | step hle ih => exact ih.trans (ratioR_strictMono_step hα hβ hsc hs1 hs2 (hm.trans hle)).le

/-! ### Section 6: Lemma 5, Lemma 6, Low-Dimensional Cases, and Sufficiency (`suff_coeff_pos`) -/

/-- Digamma-free proof via Bohr-Mollerup that `z ↦ log Γ(z) - (z log z - z)` is convex on `(0, ∞)`. -/
private lemma convexOn_log_Gamma_sub_mul_log :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun z => Real.log (Real.Gamma z) - (z * Real.log z - z)) := by
  let gN : ℕ → ℝ → ℝ := fun N z =>
    Real.BohrMollerup.logGammaSeq z N - (z * Real.log z - z) +
      (z + (N : ℝ) + 1) * Real.log ((z + (N : ℝ) + 1) / ((N : ℝ) + 1)) - z
  have htel : ∀ (N : ℕ) (z : ℝ), 0 < z →
      z⁻¹ - (z + (N : ℝ) + 1)⁻¹ = ∑ k ∈ Finset.range (N + 1), ((z + (k : ℝ)) * (z + (k : ℝ) + 1))⁻¹ := by
    intro N z hz
    induction N with
    | zero =>
      simp only [Nat.cast_zero, zero_add, add_zero, Finset.sum_range_one]
      have h1 : z ≠ 0 := hz.ne'
      have h2 : z + 1 ≠ 0 := by linarith
      field_simp
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : z + (N : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have h2 : z + ((N + 1 : ℕ) : ℝ) + 1 ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      have h3 : z + ((N + 1 : ℕ) : ℝ) = z + (N : ℝ) + 1 := by push_cast; ring
      rw [h3]
      have h4 : z + (N : ℝ) + 1 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      field_simp
      ring
  have hgN_conv : ∀ N : ℕ, 1 ≤ N → ConvexOn ℝ (Ioi (0 : ℝ)) (gN N) := by
    intro N hN
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let gN' : ℝ → ℝ := fun z =>
      Real.log (N : ℝ) - (∑ k ∈ Finset.range (N + 1), (z + (k : ℝ))⁻¹) - Real.log z +
        Real.log ((z + (N : ℝ) + 1) / ((N : ℝ) + 1))
    let gN'' : ℝ → ℝ := fun z =>
      (∑ k ∈ Finset.range (N + 1), ((z + (k : ℝ)) ^ 2)⁻¹) - z⁻¹ + (z + (N : ℝ) + 1)⁻¹
    have hd1 : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (gN N) (gN' z) z := by
      intro z hz
      have hzpos : 0 < z := mem_Ioi.mp hz
      have hzN : 0 < z + (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have h1 : HasDerivAt (fun x : ℝ => x * Real.log (N : ℝ) + Real.log (N.factorial : ℝ)) (Real.log (N : ℝ)) z := by
        simpa using ((hasDerivAt_id z).mul_const (Real.log (N : ℝ))).add_const (Real.log (N.factorial : ℝ))
      have hsum : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (N + 1), Real.log (x + (k : ℝ)))
          (∑ k ∈ Finset.range (N + 1), (z + (k : ℝ))⁻¹) z := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hpos : 0 < z + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hp : HasDerivAt (fun x : ℝ => x + (k : ℝ)) 1 z := by
          simpa using (hasDerivAt_id z).add_const (k : ℝ)
        simpa [one_div] using hp.log hpos.ne'
      have hlogS : HasDerivAt (fun x : ℝ => Real.BohrMollerup.logGammaSeq x N)
          (Real.log (N : ℝ) - ∑ k ∈ Finset.range (N + 1), (z + (k : ℝ))⁻¹) z :=
        h1.fun_sub hsum
      have hzlog : HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log z) z := by
        have hm := (hasDerivAt_id z).fun_mul (Real.hasDerivAt_log hzpos.ne')
        refine (hm.fun_sub (hasDerivAt_id z)).congr_deriv ?_
        simp only [id_eq]
        field_simp [hzpos.ne']
        ring
      have htail : HasDerivAt
          (fun x : ℝ => (x + (N : ℝ) + 1) * Real.log ((x + (N : ℝ) + 1) / ((N : ℝ) + 1)) - x)
          (Real.log ((z + (N : ℝ) + 1) / ((N : ℝ) + 1))) z := by
        have hlin : HasDerivAt (fun x : ℝ => x + (N : ℝ) + 1) 1 z := by
          simpa using ((hasDerivAt_id z).add_const (N : ℝ)).add_const 1
        have hquot : HasDerivAt (fun x : ℝ => (x + (N : ℝ) + 1) / ((N : ℝ) + 1)) (((N : ℝ) + 1)⁻¹) z := by
          simpa [one_div] using hlin.div_const ((N : ℝ) + 1)
        have hlg := hquot.log (div_pos hzN hN1).ne'
        refine ((hlin.fun_mul hlg).fun_sub (hasDerivAt_id z)).congr_deriv ?_
        field_simp [hzN.ne', hN1.ne']
        ring
      have hcomb := ((hlogS.fun_sub hzlog).fun_add htail)
      have hfun : (fun x : ℝ =>
          Real.BohrMollerup.logGammaSeq x N - (x * Real.log x - x) +
            ((x + (N : ℝ) + 1) * Real.log ((x + (N : ℝ) + 1) / ((N : ℝ) + 1)) - x)) = gN N := by
        ext x; dsimp only [gN]; ring
      rw [hfun] at hcomb
      exact hcomb
    have hd2 : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt gN' (gN'' z) z := by
      intro z hz
      have hzpos : 0 < z := mem_Ioi.mp hz
      have hzN : 0 < z + (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hsum : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (N + 1), (x + (k : ℝ))⁻¹)
          (∑ k ∈ Finset.range (N + 1), -((z + (k : ℝ)) ^ 2)⁻¹) z := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hpos : 0 < z + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hp : HasDerivAt (fun x : ℝ => x + (k : ℝ)) 1 z := by
          simpa using (hasDerivAt_id z).add_const (k : ℝ)
        refine hp.inv hpos.ne' |>.congr_deriv ?_
        ring
      have htail : HasDerivAt (fun x : ℝ => Real.log ((x + (N : ℝ) + 1) / ((N : ℝ) + 1)))
          ((z + (N : ℝ) + 1)⁻¹) z := by
        have hlin : HasDerivAt (fun x : ℝ => x + (N : ℝ) + 1) 1 z := by
          simpa using ((hasDerivAt_id z).add_const (N : ℝ)).add_const 1
        have hquot : HasDerivAt (fun x : ℝ => (x + (N : ℝ) + 1) / ((N : ℝ) + 1)) (((N : ℝ) + 1)⁻¹) z := by
          simpa [one_div] using hlin.div_const ((N : ℝ) + 1)
        refine (hquot.log (div_pos hzN hN1).ne').congr_deriv ?_
        field_simp [hzN.ne', hN1.ne']
      have hcomb := (((hasDerivAt_const z (Real.log (N : ℝ))).fun_sub hsum).fun_sub
        (Real.hasDerivAt_log hzpos.ne')).fun_add htail
      refine hcomb.congr_deriv ?_
      dsimp only [gN'']
      rw [Finset.sum_neg_distrib]
      ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (fun z hz => (hd1 z hz).continuousAt.continuousWithinAt)
      (fun z hz => by rw [interior_Ioi] at hz; exact (hd1 z hz).hasDerivWithinAt)
      (fun z hz => by rw [interior_Ioi] at hz; exact (hd2 z hz).hasDerivWithinAt)
      (fun z hz => ?_)
    rw [interior_Ioi] at hz
    have hzpos : 0 < z := mem_Ioi.mp hz
    dsimp only [gN'']
    have hsub : (∑ k ∈ Finset.range (N + 1), ((z + (k : ℝ)) ^ 2)⁻¹) - z⁻¹ + (z + (N : ℝ) + 1)⁻¹ =
        (∑ k ∈ Finset.range (N + 1), ((z + (k : ℝ)) ^ 2)⁻¹) - (z⁻¹ - (z + (N : ℝ) + 1)⁻¹) := by ring
    rw [hsub, htel N z hzpos, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    have hk : 0 < z + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [sub_nonneg]
    exact inv_anti₀ (sq_pos_of_pos hk) (by nlinarith)
  have htend : ∀ z : ℝ, 0 < z →
      Tendsto (fun N : ℕ => gN (N + 1) z) atTop (𝓝 (Real.log (Real.Gamma z) - (z * Real.log z - z))) := by
    intro z hz
    have hbm : Tendsto (fun N : ℕ => Real.BohrMollerup.logGammaSeq z (N + 1)) atTop (𝓝 (Real.log (Real.Gamma z))) :=
      (Real.BohrMollerup.tendsto_log_gamma hz).comp (tendsto_add_atTop_nat 1)
    have hrem : Tendsto (fun N : ℕ =>
        (z + ((N + 1 : ℕ) : ℝ) + 1) * Real.log ((z + ((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 1)) - z)
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have hup : Tendsto (fun N : ℕ => z ^ 2 / (((N + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        exact (hnat.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).congr fun N => by push_cast; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hzero hup (fun N => ?_) (fun N => ?_)
      · set m : ℝ := ((N + 1 : ℕ) : ℝ) + 1
        have hm : 0 < m := by positivity
        have hzm : 0 < z + m := by linarith
        have hlog_ge : z / (z + m) ≤ Real.log ((z + m) / m) := by
          have hinv := Real.log_le_sub_one_of_pos (div_pos hm hzm)
          rw [Real.log_div hm.ne' hzm.ne'] at hinv
          rw [Real.log_div hzm.ne' hm.ne']
          have : m / (z + m) - 1 = -(z / (z + m)) := by field_simp [hzm.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hzm.le
        rw [mul_div_cancel₀ _ hzm.ne'] at hmul
        rw [show z + ((N + 1 : ℕ) : ℝ) + 1 = z + m by dsimp only [m]; ring]
        linarith
      · set m : ℝ := ((N + 1 : ℕ) : ℝ) + 1
        have hm : 0 < m := by positivity
        have hzm : 0 < z + m := by linarith
        have hlog_le : Real.log ((z + m) / m) ≤ z / m := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hzm hm)
          have : (z + m) / m - 1 = z / m := by field_simp [hm.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_le hzm.le
        have : (z + m) * (z / m) - z = z ^ 2 / m := by field_simp [hm.ne']; ring
        rw [show z + ((N + 1 : ℕ) : ℝ) + 1 = z + m by dsimp only [m]; ring]
        linarith
    have htot := (hbm.sub (tendsto_const_nhds (x := z * Real.log z - z))).add hrem
    simpa [gN, add_zero, sub_eq_add_neg, add_assoc] using htot
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using mem_Ioi.mp hy
    · have : 0 ≤ b * y := mul_nonneg hb (mem_Ioi.mp hy).le
      nlinarith [mem_Ioi.mp hx]
  have hle : ∀ N : ℕ, gN (N + 1) (a * x + b * y) ≤ a * gN (N + 1) x + b * gN (N + 1) y := fun N => by
    have hc := (hgN_conv (N + 1) (Nat.succ_pos N)).2 hx hy ha hb hab
    simpa only [smul_eq_mul] using hc
  exact le_of_tendsto_of_tendsto (htend (a * x + b * y) hxy)
    (((htend x (mem_Ioi.mp hx)).const_mul a).add ((htend y (mem_Ioi.mp hy)).const_mul b))
    (Eventually.of_forall hle)

/-- Concavity of `s ↦ log((π/2)^s gSeq s K / √(s + 2))` on `[a, b]` when `2K + s ≤ (s + 2)²`. -/
private lemma lemma5_gK_ge_min_endpoints {K : ℕ} (hK : 2 ≤ K) {a b s : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hs : s ∈ Icc a b)
    (hquad : ∀ t ∈ Icc a b, 2 * (K : ℝ) + t ≤ (t + 2) ^ 2) :
    min ((Real.pi / 2) ^ a * gSeq a K / Real.sqrt (a + 2))
        ((Real.pi / 2) ^ b * gSeq b K / Real.sqrt (b + 2)) ≤
      (Real.pi / 2) ^ s * gSeq s K / Real.sqrt (s + 2) := by
  have hK' : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
  have hK1 : 1 ≤ K := by omega
  let psi : ℝ → ℝ := fun t => (Real.pi / 2) ^ t * gSeq t K / Real.sqrt (t + 2)
  have hpsi_pos : ∀ t ∈ Icc a b, 0 < psi t := fun t ht => by
    dsimp only [psi]
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : 0 < (Real.pi / 2) ^ t := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < gSeq t K := gSeq_pos (by linarith) hK1
    have h3 : 0 < Real.sqrt (t + 2) := Real.sqrt_pos.mpr (by linarith)
    positivity
  -- Show `-log (φ t)` is convex on `Icc a b`
  let f1 : ℝ → ℝ := fun t =>
    Real.log (Real.Gamma ((K : ℝ) + t / 2)) - (((K : ℝ) + t / 2) * Real.log ((K : ℝ) + t / 2) - ((K : ℝ) + t / 2))
  let f2 : ℝ → ℝ := fun t =>
    ((K : ℝ) + t / 2) * Real.log ((K : ℝ) + t / 2) - ((K : ℝ) + t / 2) + (1 / 2 : ℝ) * Real.log (t + 2)
  let c0 : ℝ := Real.log (Real.Gamma ((K : ℝ) + 1 / 2)) - 2 * Real.log (Real.Gamma (K : ℝ)) -
    (1 / 2 : ℝ) * Real.log ((K : ℝ) - 1 / 2)
  let c1 : ℝ := -(Real.log (Real.pi / 2) + (1 / 2 : ℝ) * Real.log ((K : ℝ) - 1 / 2))
  let f3 : ℝ → ℝ := fun t => c0 + c1 * t
  have hconv1 : ConvexOn ℝ (Icc a b) f1 := by
    refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv => ?_⟩
    have hx' : 0 < (K : ℝ) + x / 2 := by linarith [hx.1]
    have hy' : 0 < (K : ℝ) + y / 2 := by linarith [hy.1]
    have harg : (K : ℝ) + (u * x + v * y) / 2 = u * ((K : ℝ) + x / 2) + v * ((K : ℝ) + y / 2) := by
      calc
        (K : ℝ) + (u * x + v * y) / 2 = (u + v) * (K : ℝ) + (u * x + v * y) / 2 := by rw [huv, one_mul]
        _ = u * ((K : ℝ) + x / 2) + v * ((K : ℝ) + y / 2) := by ring
    simpa only [f1, smul_eq_mul, harg] using convexOn_log_Gamma_sub_mul_log.2 hx' hy' hu hv huv
  have hconv2 : ConvexOn ℝ (Icc a b) f2 := by
    let f2' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((K : ℝ) + t / 2) + 1 / (2 * (t + 2))
    let f2'' : ℝ → ℝ := fun t => 1 / (4 * ((K : ℝ) + t / 2)) - 1 / (2 * (t + 2) ^ 2)
    have hd1 : ∀ t ∈ Icc a b, HasDerivAt f2 (f2' t) t := by
      intro t ht
      have htK : 0 < (K : ℝ) + t / 2 := by linarith [ht.1]
      have ht2 : 0 < t + 2 := by linarith [ht.1]
      have hlin : HasDerivAt (fun x : ℝ => (K : ℝ) + x / 2) (1 / 2) t := by
        simpa [one_div] using (hasDerivAt_const t (K : ℝ)).fun_add ((hasDerivAt_id t).div_const 2)
      have hlg1 := hlin.log htK.ne'
      have hpart1 : HasDerivAt (fun x : ℝ => ((K : ℝ) + x / 2) * Real.log ((K : ℝ) + x / 2) - ((K : ℝ) + x / 2))
          ((1 / 2 : ℝ) * Real.log ((K : ℝ) + t / 2)) t := by
        refine ((hlin.fun_mul hlg1).fun_sub hlin).congr_deriv ?_
        rw [mul_div_cancel₀ _ htK.ne']
        ring
      have hpart2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x + 2)) (1 / (2 * (t + 2))) t := by
        have hp : HasDerivAt (fun x : ℝ => x + 2) 1 t := by
          simpa using (hasDerivAt_id t).add_const 2
        refine ((hp.log ht2.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [ht2.ne']
      exact hpart1.fun_add hpart2
    have hd2 : ∀ t ∈ Icc a b, HasDerivAt f2' (f2'' t) t := by
      intro t ht
      have htK : 0 < (K : ℝ) + t / 2 := by linarith [ht.1]
      have ht2 : 0 < t + 2 := by linarith [ht.1]
      have hlin : HasDerivAt (fun x : ℝ => (K : ℝ) + x / 2) (1 / 2) t := by
        simpa [one_div] using (hasDerivAt_const t (K : ℝ)).fun_add ((hasDerivAt_id t).div_const 2)
      have hp1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((K : ℝ) + x / 2))
          (1 / (4 * ((K : ℝ) + t / 2))) t := by
        refine ((hlin.log htK.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [htK.ne']; ring
      have hp2 : HasDerivAt (fun x : ℝ => 1 / (2 * (x + 2))) (-(1 / (2 * (t + 2) ^ 2))) t := by
        have hd : HasDerivAt (fun x : ℝ => 2 * (x + 2)) 2 t := by
          simpa using ((hasDerivAt_id t).add_const 2).const_mul 2
        have hinv := hd.fun_inv (by positivity : 2 * (t + 2) ≠ 0)
        have hfun : (fun x : ℝ => (2 * (x + 2))⁻¹) = (fun x : ℝ => 1 / (2 * (x + 2))) := by
          ext x; rw [one_div]
        rw [hfun] at hinv
        refine hinv.congr_deriv ?_
        field_simp [ht2.ne']
      refine (hp1.fun_add hp2).congr_deriv ?_
      dsimp only [f2'']; ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd1 t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hd2 t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have htK : 0 < (K : ℝ) + t / 2 := by linarith [ht'.1]
    have ht2 : 0 < t + 2 := by linarith [ht'.1]
    dsimp only [f2'']
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq := hquad t ht'
    nlinarith
  have hconv3 : ConvexOn ℝ (Icc a b) f3 := by
    refine ⟨convex_Icc a b, fun x _ y _ u v _ _ huv => ?_⟩
    dsimp only [f3]; simp only [smul_eq_mul]
    have : c0 + c1 * (u * x + v * y) = u * (c0 + c1 * x) + v * (c0 + c1 * y) := by
      calc
        c0 + c1 * (u * x + v * y) = (u + v) * c0 + c1 * (u * x + v * y) := by rw [huv, one_mul]
        _ = u * (c0 + c1 * x) + v * (c0 + c1 * y) := by ring
    exact le_of_eq this
  have hconv_tot : ConvexOn ℝ (Icc a b) (fun t => f1 t + f2 t + f3 t) :=
    (hconv1.add hconv2).add hconv3
  have heq : ∀ t ∈ Icc a b, f1 t + f2 t + f3 t = -Real.log (psi t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : 0 < (Real.pi / 2) ^ t := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < Real.Gamma (K : ℝ) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < ((K : ℝ) - 1 / 2) ^ ((t + 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : 0 < Real.Gamma ((K : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h5 : 0 < Real.Gamma ((K : ℝ) + t / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h6 : 0 < Real.sqrt (t + 2) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [psi, gSeq, f1, f2, f3, c0, c1]
    rw [Real.log_div (mul_pos h1 (div_pos (mul_pos (sq_pos_of_pos h2) h3) (mul_pos h4 h5))).ne' h6.ne',
      Real.log_mul h1.ne' (div_pos (mul_pos (sq_pos_of_pos h2) h3) (mul_pos h4 h5)).ne',
      Real.log_rpow (by positivity),
      Real.log_div (mul_pos (sq_pos_of_pos h2) h3).ne' (mul_pos h4 h5).ne',
      Real.log_mul (sq_pos_of_pos h2).ne' h3.ne', Real.log_pow,
      Real.log_rpow (by linarith), Real.log_mul h4.ne' h5.ne',
      Real.log_sqrt (by linarith)]
    push_cast
    ring
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hse : s = a := le_antisymm hs.2 hs.1
    rw [hse, min_self]
  · set u : ℝ := (b - s) / (b - a)
    set v : ℝ := (s - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hs.2) hba.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hs.1) hba.le
    have huv : u + v = 1 := by dsimp only [u, v]; field_simp [hba.ne']; ring
    have hs_comb : u * a + v * b = s := by dsimp only [u, v]; field_simp [hba.ne']; ring
    have hcv := hconv_tot.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hu hv huv
    simp only [smul_eq_mul, hs_comb] at hcv
    rw [heq s hs, heq a ⟨le_rfl, hab⟩, heq b ⟨hab, le_rfl⟩] at hcv
    have hmin_le : Real.log (min (psi a) (psi b)) ≤ Real.log (psi s) := by
      have ha_le : Real.log (min (psi a) (psi b)) ≤ Real.log (psi a) :=
        Real.log_le_log (lt_min (hpsi_pos a ⟨le_rfl, hab⟩) (hpsi_pos b ⟨hab, le_rfl⟩)) (min_le_left _ _)
      have hb_le : Real.log (min (psi a) (psi b)) ≤ Real.log (psi b) :=
        Real.log_le_log (lt_min (hpsi_pos a ⟨le_rfl, hab⟩) (hpsi_pos b ⟨hab, le_rfl⟩)) (min_le_right _ _)
      have hcomb : u * (-Real.log (psi a)) + v * (-Real.log (psi b)) ≤ -Real.log (min (psi a) (psi b)) := by
        calc
          u * (-Real.log (psi a)) + v * (-Real.log (psi b))
            ≤ u * (-Real.log (min (psi a) (psi b))) + v * (-Real.log (min (psi a) (psi b))) :=
              add_le_add (mul_le_mul_of_nonneg_left (neg_le_neg ha_le) hu)
                (mul_le_mul_of_nonneg_left (neg_le_neg hb_le) hv)
          _ = (u + v) * (-Real.log (min (psi a) (psi b))) := by ring
          _ = -Real.log (min (psi a) (psi b)) := by rw [huv, one_mul]
      linarith
    exact (Real.log_le_log_iff (lt_min (hpsi_pos a ⟨le_rfl, hab⟩) (hpsi_pos b ⟨hab, le_rfl⟩)) (hpsi_pos s hs)).mp hmin_le

/-- Case 5a: For `s ∈ [1/2, 4]` and `ℓ ≥ 2`, `(π/2)^s * gSeq s ℓ > (1/2) * √(s + 2)`. -/
private lemma lemma5a {s : ℝ} (hs1 : 1 / 2 ≤ s) (hs2 : s ≤ 4) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 / 2 : ℝ) * Real.sqrt (s + 2) < (Real.pi / 2) ^ s * gSeq s ℓ := by
  have hg_mono : gSeq s 2 ≤ gSeq s ℓ := gSeq_mono (by linarith) (by omega) hℓ
  have hsqrt_pos : 0 < Real.sqrt (s + 2) := Real.sqrt_pos.mpr (by linarith)
  suffices h : (1 / 2 : ℝ) < (Real.pi / 2) ^ s * gSeq s 2 / Real.sqrt (s + 2) by
    have h1 := (lt_div_iff₀ hsqrt_pos).mp h
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hg_mono (Real.rpow_nonneg (by positivity) _))
  refine lt_of_lt_of_le ?_ (lemma5_gK_ge_min_endpoints (K := 2) le_rfl (a := 1 / 2) (b := 4)
    (by norm_num) (by norm_num) ⟨hs1, hs2⟩ (fun t ht => by push_cast; nlinarith [ht.1]))
  rw [lt_min_iff]
  constructor
  · -- Endpoint s = 1/2: Wendel Γ(9/4) = (5/4) Γ(5/4) ≤ 5/4
    have hG2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
    have hG52 : Real.Gamma ((2 : ℝ) + 1 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      have h1 : (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 := by norm_num
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hG94 : Real.Gamma ((2 : ℝ) + (1 / 2 : ℝ) / 2) ≤ 5 / 4 := by
      have h1 : (2 : ℝ) + (1 / 2 : ℝ) / 2 = (5 / 4 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num)]
      have hw := wendel_upper (w := 1) (θ := 1 / 4) zero_lt_one (by norm_num) (by norm_num)
      have h14 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
      rw [h14, Real.one_rpow, Real.Gamma_one, one_mul] at hw
      linarith
    have hG94_pos : 0 < Real.Gamma ((2 : ℝ) + (1 / 2 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hval : (Real.pi / 2) ^ (1 / 2 : ℝ) * gSeq (1 / 2) 2 / Real.sqrt (1 / 2 + 2) ≥
        (16 / 15 : ℝ) * ((3 / 2 : ℝ) ^ (3 / 4 : ℝ)) / Real.sqrt 5 := by
      unfold gSeq
      push_cast
      rw [hG2, hG52]
      have hsub : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
      have hexp : ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 := by norm_num
      have hpi_rpow : (Real.pi / 2) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / Real.sqrt 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
      have hsq52 : Real.sqrt (1 / 2 + 2) = Real.sqrt 5 / Real.sqrt 2 := by
        rw [show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num, Real.sqrt_div (by norm_num)]
      rw [hsub, hexp, hpi_rpow, hsq52]
      have hsq_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hsq_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hsq_5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hpow_pos : 0 < (3 / 2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have hsimp : Real.sqrt Real.pi / Real.sqrt 2 *
          (1 ^ 2 * (3 / 2 : ℝ) ^ (3 / 4 : ℝ) / ((3 / 4 : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 + 1 / 2 / 2))) /
          (Real.sqrt 5 / Real.sqrt 2) =
          (4 / 3 : ℝ) * (3 / 2 : ℝ) ^ (3 / 4 : ℝ) / (Real.Gamma (2 + 1 / 2 / 2) * Real.sqrt 5) := by
        field_simp [hsq_pi.ne', hsq_2.ne', hsq_5.ne', hG94_pos.ne']
      rw [hsimp]
      have hden_le : Real.Gamma (2 + 1 / 2 / 2) * Real.sqrt 5 ≤ (5 / 4 : ℝ) * Real.sqrt 5 :=
        mul_le_mul_of_nonneg_right hG94 hsq_5.le
      calc
        (16 / 15 : ℝ) * (3 / 2 : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt 5
          = (4 / 3 : ℝ) * (3 / 2 : ℝ) ^ (3 / 4 : ℝ) / ((5 / 4 : ℝ) * Real.sqrt 5) := by ring
        _ ≤ (4 / 3 : ℝ) * (3 / 2 : ℝ) ^ (3 / 4 : ℝ) / (Real.Gamma (2 + 1 / 2 / 2) * Real.sqrt 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    refine lt_of_lt_of_le ?_ hval
    have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hsq5]
    have h4 : ((1 / 2 : ℝ) * Real.sqrt 5) ^ 4 < ((16 / 15 : ℝ) * (3 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
      rw [mul_pow, mul_pow, show (Real.sqrt 5) ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4
  · -- Endpoint s = 4: (π/2)^4 gSeq 4 2 / √6 = π^(7/2) / 64 > 3^(7/2) / 64 > 1/2
    have hG2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
    have hG4 : Real.Gamma ((2 : ℝ) + 4 / 2) = 6 := by
      have : (2 : ℝ) + 4 / 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_nat_eq_factorial 3]; norm_num
    have hG52 : Real.Gamma ((2 : ℝ) + 1 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      have h1 : (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 := by norm_num
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hval : (Real.pi / 2) ^ (4 : ℝ) * gSeq 4 2 / Real.sqrt (4 + 2) =
        Real.pi ^ 3 * Real.sqrt Real.pi / 64 := by
      unfold gSeq
      push_cast
      rw [hG2, hG4, hG52]
      have hpi4 : (Real.pi / 2) ^ (4 : ℝ) = Real.pi ^ 4 / 16 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]; norm_num
      have h32 : ((2 : ℝ) - 1 / 2) ^ (((4 : ℝ) + 1) / 2) = (9 / 4 : ℝ) * (Real.sqrt 3 / Real.sqrt 2) := by
        have h1 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
        have h2 : ((4 : ℝ) + 1) / 2 = (2 : ℝ) + 1 / 2 := by norm_num
        rw [h1, h2, Real.rpow_add (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
        norm_num
      have h6 : Real.sqrt (4 + 2) = Real.sqrt 3 * Real.sqrt 2 := by
        rw [show (4 : ℝ) + 2 = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
      rw [hpi4, h32, h6]
      have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsq_3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsq2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      calc
        Real.pi ^ 4 / 16 * (1 ^ 2 * ((9 / 4 : ℝ) * (Real.sqrt 3 / Real.sqrt 2)) / ((3 / 4 : ℝ) * Real.sqrt Real.pi * 6)) /
            (Real.sqrt 3 * Real.sqrt 2)
          = Real.pi ^ 4 / (32 * Real.sqrt Real.pi * Real.sqrt 2 ^ 2) := by field_simp; ring
        _ = Real.pi ^ 3 * (Real.pi / Real.sqrt Real.pi) / 64 := by rw [hsq2_eq]; ring
        _ = Real.pi ^ 3 * Real.sqrt Real.pi / 64 := by rw [Real.div_sqrt]
    rw [hval]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi_cu : (27 : ℝ) < Real.pi ^ 3 := by nlinarith
    have hsq : (32 : ℝ) ^ 2 < (Real.pi ^ 3 * Real.sqrt Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      have hpi7 : (2187 : ℝ) < (Real.pi ^ 3) ^ 2 * Real.pi := by nlinarith
      linarith
    have h32 : (32 : ℝ) < Real.pi ^ 3 * Real.sqrt Real.pi :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith

/-- Helper: `(1 + 1 / (K - 1/2)) ^ (K + 1/2) > e` for `K ≥ 2`. -/
private lemma one_add_inv_rpow_gt_exp {K : ℕ} (hK : 2 ≤ K) :
    Real.exp 1 < (((K : ℝ) + 1 / 2) / ((K : ℝ) - 1 / 2)) ^ ((K : ℝ) + 1 / 2) := by
  have hK' : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
  have hm : 0 < (K : ℝ) - 1 / 2 := by linarith
  have hp : 0 < (K : ℝ) + 1 / 2 := by linarith
  rw [← Real.log_lt_log_iff (Real.exp_pos 1) (Real.rpow_pos_of_pos (div_pos hp hm) _),
    Real.log_exp, Real.log_rpow (div_pos hp hm)]
  -- log((K+1/2)/(K-1/2)) > 1/(K+1/2), equivalent to log((K-1/2)/(K+1/2)) < -1/(K+1/2)
  have hlt : Real.log (((K : ℝ) - 1 / 2) / ((K : ℝ) + 1 / 2)) <
      (((K : ℝ) - 1 / 2) / ((K : ℝ) + 1 / 2)) - 1 := by
    have hne : ((K : ℝ) - 1 / 2) / ((K : ℝ) + 1 / 2) ≠ 1 := by
      intro heq
      have := (div_eq_one_iff_eq hp.ne').mp heq
      linarith
    exact Real.log_lt_sub_one_of_pos (div_pos hm hp) hne
  rw [Real.log_div hm.ne' hp.ne'] at hlt
  have hdiff : ((K : ℝ) - 1 / 2) / ((K : ℝ) + 1 / 2) - 1 = -(1 / ((K : ℝ) + 1 / 2)) := by
    field_simp [hp.ne']; ring
  rw [hdiff] at hlt
  rw [Real.log_div hp.ne' hm.ne']
  have h1 : 1 / ((K : ℝ) + 1 / 2) < Real.log ((K : ℝ) + 1 / 2) - Real.log ((K : ℝ) - 1 / 2) := by linarith
  have hmul := mul_lt_mul_of_pos_left h1 hp
  rwa [mul_one_div_cancel hp.ne'] at hmul

/-- Case 5b: For `s > 4` and `ℓ ≥ ⌈s/2⌉`, `(π/2)^s * gSeq s ℓ > (1/2) * √(s + 2)`. -/
private lemma lemma5b {s : ℝ} (hs : 4 < s) {ℓ : ℕ} (hℓ : ⌈s / 2⌉₊ ≤ ℓ) :
    (1 / 2 : ℝ) * Real.sqrt (s + 2) < (Real.pi / 2) ^ s * gSeq s ℓ := by
  set K : ℕ := ⌈s / 2⌉₊
  have hK3 : 3 ≤ K := by
    dsimp only [K]
    have h2 : (2 : ℝ) < s / 2 := by linarith
    have hlt : (2 : ℕ) < ⌈s / 2⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h2)
    omega
  have hK2 : 2 ≤ K := by omega
  have hK' : (3 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK3
  have hs_le : s ≤ 2 * (K : ℝ) := by
    have := Nat.le_ceil (s / 2)
    linarith
  have hs_ge : 2 * (K : ℝ) - 2 ≤ s := by
    have hlt : (K - 1 : ℕ) < ⌈s / 2⌉₊ := by omega
    have h1 := Nat.lt_ceil.mp hlt
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
    rw [hcast] at h1
    linarith
  have hsqrt_pos : 0 < Real.sqrt (s + 2) := Real.sqrt_pos.mpr (by linarith)
  have hg_mono : gSeq s K ≤ gSeq s ℓ := gSeq_mono (by linarith) (by omega) hℓ
  suffices h : (1 / 2 : ℝ) < (Real.pi / 2) ^ s * gSeq s K / Real.sqrt (s + 2) by
    have h1 := (lt_div_iff₀ hsqrt_pos).mp h
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hg_mono (Real.rpow_nonneg (by positivity) _))
  -- Define v_k = (π/2)^(2k) * gSeq (2k) k / √(2k + 2) and show monotonicity for k ≥ 2
  let v : ℕ → ℝ := fun k => (Real.pi / 2) ^ (2 * (k : ℝ)) * gSeq (2 * (k : ℝ)) k / Real.sqrt (2 * (k : ℝ) + 2)
  have hv_pos : ∀ k : ℕ, 2 ≤ k → 0 < v k := fun k hk => by
    dsimp only [v]
    have hk' : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : 0 < (Real.pi / 2) ^ (2 * (k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < gSeq (2 * (k : ℝ)) k := gSeq_pos (by linarith) (by omega)
    have h3 : 0 < Real.sqrt (2 * (k : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hv_step : ∀ k : ℕ, 2 ≤ k → v k ≤ v (k + 1) := by
    intro k hk
    have hk' : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hvk := hv_pos k hk
    rw [← one_le_div hvk]
    -- Compute v (k + 1) / v k
    have hratio : v (k + 1) / v k =
        (Real.pi ^ 2 / 8) * ((k : ℝ) / (2 * (k : ℝ) + 1)) *
          ((((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ^ ((k : ℝ) + 1 / 2)) *
          Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      dsimp only [v, gSeq]
      have hG1 : Real.Gamma (((k + 1 : ℕ) : ℝ)) = (k : ℝ) * Real.Gamma (k : ℝ) := by
        push_cast; exact Real.Gamma_add_one hkpos.ne'
      have hG2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) = ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
        rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith)]
      have hG3 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) / 2) =
          (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * Real.Gamma ((k : ℝ) + 2 * (k : ℝ) / 2) := by
        have h1 : ((k + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) / 2 = (2 * (k : ℝ) + 1) + 1 := by push_cast; ring
        have h2 : (k : ℝ) + 2 * (k : ℝ) / 2 = 2 * (k : ℝ) := by ring
        rw [h1, h2, Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]; ring
      have hpi_pow : (Real.pi / 2) ^ (2 * ((k + 1 : ℕ) : ℝ)) =
          (Real.pi ^ 2 / 4) * (Real.pi / 2) ^ (2 * (k : ℝ)) := by
        rw [show 2 * ((k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add (by positivity), Real.rpow_natCast, div_pow]
        norm_num; ring
      have hsub : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
      have hexp1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
      have hexp0 : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
      have hrpow : ((k : ℝ) + 1 / 2) ^ (((k : ℝ) + 1 / 2) + 1) / ((k : ℝ) - 1 / 2) ^ ((k : ℝ) + 1 / 2) =
          ((k : ℝ) + 1 / 2) * (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ^ ((k : ℝ) + 1 / 2) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, Real.div_rpow (by linarith) (by linarith)]
        ring
      have hsq_ratio : Real.sqrt (2 * (k : ℝ) + 2) / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 2) =
          Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
        rw [← Real.sqrt_div (by linarith)]
        congr 1
        push_cast
        have hne : (k : ℝ) + 2 ≠ 0 := by linarith
        field_simp; ring
      rw [hG1, hG2, hG3, hpi_pow, hsub, hexp1, hexp0]
      set Gk : ℝ := Real.Gamma (k : ℝ)
      set Gk1 : ℝ := Real.Gamma ((k : ℝ) + 1 / 2)
      set Gk2 : ℝ := Real.Gamma ((k : ℝ) + 2 * (k : ℝ) / 2)
      have h1 : Gk ≠ 0 := (Real.Gamma_pos_of_pos hkpos).ne'
      have h2 : Gk1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h3 : Gk2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h4 : (Real.pi / 2) ^ (2 * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h5 : ((k : ℝ) - 1 / 2) ^ ((k : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      have h6 : Real.sqrt (2 * (k : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have h7 : Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by push_cast; linarith)).ne'
      have h8 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith
      have h9 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
      calc
        Real.pi ^ 2 / 4 * (Real.pi / 2) ^ (2 * (k : ℝ)) *
            (((k : ℝ) * Gk) ^ 2 * ((k : ℝ) + 1 / 2) ^ ((k : ℝ) + 1 / 2 + 1) /
              (((k : ℝ) + 1 / 2) * Gk1 * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * Gk2))) /
            Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 2) /
            ((Real.pi / 2) ^ (2 * (k : ℝ)) *
              (Gk ^ 2 * ((k : ℝ) - 1 / 2) ^ ((k : ℝ) + 1 / 2) / (Gk1 * Gk2)) /
              Real.sqrt (2 * (k : ℝ) + 2))
          = (Real.pi ^ 2 / 8) * ((k : ℝ) / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1 / 2))) *
              (((k : ℝ) + 1 / 2) ^ (((k : ℝ) + 1 / 2) + 1) / ((k : ℝ) - 1 / 2) ^ ((k : ℝ) + 1 / 2)) *
              (Real.sqrt (2 * (k : ℝ) + 2) / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 2)) := by
              field_simp; ring
        _ = (Real.pi ^ 2 / 8) * ((k : ℝ) / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1 / 2))) *
              (((k : ℝ) + 1 / 2) * (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ^ ((k : ℝ) + 1 / 2)) *
              Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by rw [hrpow, hsq_ratio]
        _ = _ := by field_simp [h8]
    rw [hratio]
    have hfac1 : (2 / 5 : ℝ) ≤ (k : ℝ) / (2 * (k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hfac2 : Real.exp 1 ≤ (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ^ ((k : ℝ) + 1 / 2) :=
      (one_add_inv_rpow_gt_exp hk).le
    have hfac3 : Real.sqrt (3 / 4 : ℝ) ≤ Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hprod_ge : (Real.pi ^ 2 / 8) * (2 / 5) * Real.exp 1 * Real.sqrt (3 / 4) ≤
        (Real.pi ^ 2 / 8) * ((k : ℝ) / (2 * (k : ℝ) + 1)) *
          ((((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ^ ((k : ℝ) + 1 / 2)) *
          Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hfac1 (by positivity : 0 ≤ Real.pi ^ 2 / 8)
      have h1_nn : 0 ≤ Real.pi ^ 2 / 8 * ((k : ℝ) / (2 * (k : ℝ) + 1)) := by positivity
      have h2 := mul_le_mul h1 hfac2 (Real.exp_pos 1).le h1_nn
      have h2_nn : 0 ≤ Real.pi ^ 2 / 8 * ((k : ℝ) / (2 * (k : ℝ) + 1)) *
          (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ^ ((k : ℝ) + 1 / 2) :=
        mul_nonneg h1_nn ((Real.exp_pos 1).le.trans hfac2)
      exact mul_le_mul h2 hfac3 (Real.sqrt_nonneg _) h2_nn
    refine le_trans ?_ hprod_ge
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    have hexp : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hsq34 : (0.86 : ℝ) < Real.sqrt (3 / 4 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi2 : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hesq : (2.33 : ℝ) < Real.exp 1 * Real.sqrt (3 / 4 : ℝ) := by nlinarith
    nlinarith
  have hv_mono : v 2 ≤ v K := by
    have : ∀ m : ℕ, 2 ≤ m → v 2 ≤ v m := by
      intro m hm
      induction hm with
      | refl => exact le_rfl
      | step hle ih => exact ih.trans (hv_step _ hle)
    exact this K hK2
  -- Show both endpoints on [2K - 2, 2K] are ≥ (8/π²) * v K
  have hend_low : (8 / Real.pi ^ 2) * v K ≤
      (Real.pi / 2) ^ (2 * (K : ℝ) - 2) * gSeq (2 * (K : ℝ) - 2) K / Real.sqrt ((2 * (K : ℝ) - 2) + 2) := by
    have hrel : (Real.pi / 2) ^ (2 * (K : ℝ) - 2) * gSeq (2 * (K : ℝ) - 2) K =
        (8 / Real.pi ^ 2) * ((Real.pi / 2) ^ (2 * (K : ℝ)) * gSeq (2 * (K : ℝ)) K) := by
      unfold gSeq
      have hG : Real.Gamma ((K : ℝ) + 2 * (K : ℝ) / 2) =
          (2 * (K : ℝ) - 1) * Real.Gamma ((K : ℝ) + (2 * (K : ℝ) - 2) / 2) := by
        have h1 : (K : ℝ) + 2 * (K : ℝ) / 2 = (2 * (K : ℝ) - 1) + 1 := by ring
        have h2 : (K : ℝ) + (2 * (K : ℝ) - 2) / 2 = 2 * (K : ℝ) - 1 := by ring
        rw [h1, h2, Real.Gamma_add_one (by linarith)]
      have hrp : ((K : ℝ) - 1 / 2) ^ ((2 * (K : ℝ) + 1) / 2) =
          ((K : ℝ) - 1 / 2) * ((K : ℝ) - 1 / 2) ^ (((2 * (K : ℝ) - 2) + 1) / 2) := by
        rw [show (2 * (K : ℝ) + 1) / 2 = ((2 * (K : ℝ) - 2) + 1) / 2 + 1 by ring,
          Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      have hpip : (Real.pi / 2) ^ (2 * (K : ℝ)) =
          (Real.pi ^ 2 / 4) * (Real.pi / 2) ^ (2 * (K : ℝ) - 2) := by
        rw [show 2 * (K : ℝ) = (2 * (K : ℝ) - 2) + 2 by ring,
          Real.rpow_add (by positivity), Real.rpow_two, div_pow]
        norm_num; ring
      rw [hG, hrp, hpip]
      have hne1 : 2 * (K : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
      have hne3 : Real.Gamma ((K : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hne4 : Real.Gamma ((K : ℝ) + (2 * (K : ℝ) - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp
      ring
    rw [hrel]
    dsimp only [v]
    rw [mul_div_assoc']
    have hgp : 0 < gSeq (2 * (K : ℝ)) K := gSeq_pos (by linarith) (le_trans (by norm_num) hK2)
    refine div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have hend_hi : (8 / Real.pi ^ 2) * v K ≤ v K := by
    have hle1 : 8 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos Real.pi_pos 2)]
      nlinarith [Real.pi_gt_three]
    exact mul_le_of_le_one_left (hv_pos K hK2).le hle1
  have hconc := lemma5_gK_ge_min_endpoints hK2 (a := 2 * (K : ℝ) - 2) (b := 2 * (K : ℝ))
    (by linarith) (by linarith) ⟨hs_ge, hs_le⟩ (fun t ht => by nlinarith [ht.1])
  have hbase : (1 / 2 : ℝ) < (8 / Real.pi ^ 2) * v 2 := by
    -- v 2 = π^(7/2) / 64, so (8/π²) * v 2 = π^(3/2) / 8 > 3^(3/2) / 8 > 1/2
    have hv2_eq : v 2 = Real.pi ^ 3 * Real.sqrt Real.pi / 64 := by
      dsimp only [v, gSeq]
      push_cast
      have hG2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
      have hG4 : Real.Gamma ((2 : ℝ) + 2 * 2 / 2) = 6 := by
        have : (2 : ℝ) + 2 * 2 / 2 = ((3 : ℕ) : ℝ) + 1 := by norm_num
        rw [this, Real.Gamma_nat_eq_factorial 3]; norm_num
      have hG52 : Real.Gamma ((2 : ℝ) + 1 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
        have h1 : (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 := by norm_num
        have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
        rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      have hpi4 : (Real.pi / 2) ^ (2 * (2 : ℝ)) = Real.pi ^ 4 / 16 := by
        rw [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]; norm_num
      have h32 : ((2 : ℝ) - 1 / 2) ^ ((2 * (2 : ℝ) + 1) / 2) = (9 / 4 : ℝ) * (Real.sqrt 3 / Real.sqrt 2) := by
        have h1 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
        have h2 : (2 * (2 : ℝ) + 1) / 2 = (2 : ℝ) + 1 / 2 := by norm_num
        rw [h1, h2, Real.rpow_add (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
        norm_num
      have h6 : Real.sqrt (2 * (2 : ℝ) + 2) = Real.sqrt 3 * Real.sqrt 2 := by
        rw [show 2 * (2 : ℝ) + 2 = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
      rw [hG2, hG4, hG52, hpi4, h32, h6]
      have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsq_3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsq2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      calc
        Real.pi ^ 4 / 16 * (1 ^ 2 * ((9 / 4 : ℝ) * (Real.sqrt 3 / Real.sqrt 2)) / ((3 / 4 : ℝ) * Real.sqrt Real.pi * 6)) /
            (Real.sqrt 3 * Real.sqrt 2)
          = Real.pi ^ 4 / (32 * Real.sqrt Real.pi * Real.sqrt 2 ^ 2) := by field_simp; ring
        _ = Real.pi ^ 3 * (Real.pi / Real.sqrt Real.pi) / 64 := by rw [hsq2_eq]; ring
        _ = Real.pi ^ 3 * Real.sqrt Real.pi / 64 := by rw [Real.div_sqrt]
    rw [hv2_eq]
    have hsimp : 8 / Real.pi ^ 2 * (Real.pi ^ 3 * Real.sqrt Real.pi / 64) =
        Real.pi * Real.sqrt Real.pi / 8 := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; ring
    rw [hsimp]
    have hsq : (4 : ℝ) ^ 2 < (Real.pi * Real.sqrt Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      have hpi3 := Real.pi_gt_three
      nlinarith
    have h4 : (4 : ℝ) < Real.pi * Real.sqrt Real.pi := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith
  have hge := mul_le_mul_of_nonneg_left hv_mono (by positivity : (0 : ℝ) ≤ 8 / Real.pi ^ 2)
  exact (hbase.trans_le hge).trans_le ((le_min hend_low hend_hi).trans hconc)

/-- Case 5c: For `s > 4` and `2 ≤ ℓ ≤ ⌈s/2⌉ - 1`, `(π/2)^s * hSeq s ℓ > (1/2) * √(s + 2)`. -/
private lemma lemma5c {s : ℝ} (hs : 4 < s) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ_lt : ℓ < ⌈s / 2⌉₊) :
    (1 / 2 : ℝ) * Real.sqrt (s + 2) < (Real.pi / 2) ^ s * hSeq s ℓ := by
  set M : ℕ := ⌈s / 2⌉₊ - 1
  have hM2 : 2 ≤ M := by
    have h2 : (2 : ℝ) < s / 2 := by linarith
    have hlt : (2 : ℕ) < ⌈s / 2⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h2)
    omega
  have hℓM : ℓ ≤ M := by omega
  have hs_gt : 2 * (M : ℝ) < s := by
    have hlt : M < ⌈s / 2⌉₊ := by omega
    have := Nat.lt_ceil.mp hlt
    linarith
  have hs_le : s ≤ 2 * (M : ℝ) + 2 := by
    have h1 := Nat.le_ceil (s / 2)
    have hcast : ((⌈s / 2⌉₊ : ℕ) : ℝ) = (M : ℝ) + 1 := by
      have : ⌈s / 2⌉₊ = M + 1 := by omega
      rw [this]; push_cast; ring
    rw [hcast] at h1
    linarith
  -- Simplified form: ht k = (π/2)^s * hSeq s k = 2 * ((s+1)/2)_k / (1/2)_k * (4/π²)^k
  let ht : ℕ → ℝ := fun k => 2 * (risingFact ((s + 1) / 2) k / risingFact (1 / 2 : ℝ) k) * (4 / Real.pi ^ 2) ^ k
  have hht_eq : ∀ k : ℕ, (Real.pi / 2) ^ s * hSeq s k = ht k := by
    intro k
    unfold hSeq
    dsimp only [ht]
    have hcancel : (Real.pi / 2) ^ s * (2 / Real.pi) ^ s = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.one_rpow]
    calc
      (Real.pi / 2) ^ s * (2 * (2 / Real.pi) ^ s * (risingFact ((s + 1) / 2) k / risingFact (1 / 2 : ℝ) k) *
          (4 / Real.pi ^ 2) ^ k)
        = ((Real.pi / 2) ^ s * (2 / Real.pi) ^ s) *
            (2 * (risingFact ((s + 1) / 2) k / risingFact (1 / 2 : ℝ) k) * (4 / Real.pi ^ 2) ^ k) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [hht_eq ℓ]
  have hht_pos : ∀ k : ℕ, 0 < ht k := fun k => by
    dsimp only [ht]
    have h1 := risingFact_pos (by linarith : 0 < (s + 1) / 2) k
    have h2 := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) k
    have hpi := Real.pi_pos
    positivity
  -- Step ratio ht(k+1)/ht(k) = (k + (s+1)/2)/(k + 1/2) * (4/π²) is decreasing in k
  have hht_step : ∀ k : ℕ, ht (k + 1) = (((k : ℝ) + (s + 1) / 2) / ((k : ℝ) + 1 / 2) * (4 / Real.pi ^ 2)) * ht k := by
    intro k
    dsimp only [ht]
    rw [risingFact_succ, risingFact_succ, pow_succ]
    set rf1 : ℝ := risingFact ((s + 1) / 2) k
    set rf2 : ℝ := risingFact (1 / 2 : ℝ) k
    have h1 : rf2 ≠ 0 := (risingFact_pos (by norm_num) k).ne'
    have h2 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    have h3 : (1 / 2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have h4 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    field_simp
    ring
  have hratio_anti : ∀ j k : ℕ, j ≤ k →
      ((k : ℝ) + (s + 1) / 2) / ((k : ℝ) + 1 / 2) * (4 / Real.pi ^ 2) ≤
        ((j : ℝ) + (s + 1) / 2) / ((j : ℝ) + 1 / 2) * (4 / Real.pi ^ 2) := by
    intro j k hjk
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    nlinarith
  -- Hence min(ht 2, ht M) ≤ ht ℓ
  have hmin_le : min (ht 2) (ht M) ≤ ht ℓ := by
    by_cases hstep : 1 ≤ (((ℓ : ℝ) + (s + 1) / 2) / ((ℓ : ℝ) + 1 / 2) * (4 / Real.pi ^ 2))
    · -- All steps j < ℓ have ratio ≥ 1, so ht 2 ≤ ht ℓ
      refine (min_le_left _ _).trans ?_
      have hinc : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → ht 2 ≤ ht k := by
        intro k
        induction k with
        | zero => intro hk2 _; omega
        | succ m ih =>
          intro hm1 hm2
          by_cases hm : 2 ≤ m
          · have hrm : 1 ≤ (((m : ℝ) + (s + 1) / 2) / ((m : ℝ) + 1 / 2) * (4 / Real.pi ^ 2)) :=
              hstep.trans (hratio_anti m ℓ (by omega))
            have hle : ht m ≤ ht (m + 1) := by
              rw [hht_step m]
              exact le_mul_of_one_le_left (hht_pos m).le hrm
            exact (ih hm (by omega)).trans hle
          · have heq : m + 1 = 2 := by omega
            rw [heq]
      exact hinc ℓ hℓ2 le_rfl
    · -- Ratio at ℓ is < 1, so all steps j ≥ ℓ have ratio ≤ 1, hence ht M ≤ ht ℓ
      refine (min_le_right _ _).trans ?_
      have hstep' : (((ℓ : ℝ) + (s + 1) / 2) / ((ℓ : ℝ) + 1 / 2) * (4 / Real.pi ^ 2)) ≤ 1 :=
        (not_le.mp hstep).le
      have hdec : ∀ k : ℕ, ℓ ≤ k → ht k ≤ ht ℓ := by
        intro k hlk
        induction hlk with
        | refl => exact le_rfl
        | @step m hlm ih =>
          have hrm : (((m : ℝ) + (s + 1) / 2) / ((m : ℝ) + 1 / 2) * (4 / Real.pi ^ 2)) ≤ 1 :=
            (hratio_anti ℓ m hlm).trans hstep'
          rw [hht_step m]
          exact (mul_le_of_le_one_left (hht_pos m).le hrm).trans ih
      exact hdec M hℓM
  refine lt_of_lt_of_le ?_ hmin_le
  rw [lt_min_iff]
  constructor
  · -- Endpoint k = 2: ht 2 = (32 / (3 π⁴)) * (s + 1) * (s + 3)
    have hht2 : ht 2 = (32 / (3 * Real.pi ^ 4)) * ((s + 1) * (s + 3)) := by
      dsimp only [ht, risingFact]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one, add_zero, one_mul]
      field_simp [Real.pi_pos.ne']
      ring
    rw [hht2]
    have hsqrt_pos : 0 < Real.sqrt (s + 2) := Real.sqrt_pos.mpr (by linarith)
    rw [← lt_div_iff₀ hsqrt_pos]
    -- Show ((s + 1) * (s + 3)) / √(s + 2) ≥ 35 / √6 for s ≥ 4
    have hmono_s : (35 : ℝ) / Real.sqrt 6 ≤ (s + 1) * (s + 3) / Real.sqrt (s + 2) := by
      have hdecomp : ∀ x : ℝ, 0 < x → (x - 1) * (x + 1) / Real.sqrt x =
          x * Real.sqrt x - (Real.sqrt x)⁻¹ := by
        intro x hx
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
        have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp
        rw [hsq]; ring
      have h1 : (s + 1) * (s + 3) / Real.sqrt (s + 2) = (s + 2) * Real.sqrt (s + 2) - (Real.sqrt (s + 2))⁻¹ := by
        have := hdecomp (s + 2) (by linarith)
        have harg : (s + 2 - 1) * (s + 2 + 1) = (s + 1) * (s + 3) := by ring
        rwa [harg] at this
      have h2 : (35 : ℝ) / Real.sqrt 6 = 6 * Real.sqrt 6 - (Real.sqrt 6)⁻¹ := by
        have := hdecomp 6 (by norm_num)
        norm_num at this; exact this
      rw [h1, h2]
      have hsq_le : Real.sqrt 6 ≤ Real.sqrt (s + 2) := Real.sqrt_le_sqrt (by linarith)
      have hm1 : 6 * Real.sqrt 6 ≤ (s + 2) * Real.sqrt (s + 2) :=
        mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by linarith)
      have hm2 : (Real.sqrt (s + 2))⁻¹ ≤ (Real.sqrt 6)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq_le
      linarith
    have hge : (32 / (3 * Real.pi ^ 4)) * (35 / Real.sqrt 6) ≤
        (32 / (3 * Real.pi ^ 4)) * ((s + 1) * (s + 3)) / Real.sqrt (s + 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hmono_s (by positivity)
    refine lt_of_lt_of_le ?_ hge
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
    have hsq6 : Real.sqrt 6 < 2.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hden : 0 < 3 * Real.pi ^ 4 * Real.sqrt 6 := by positivity
    calc
      (1 / 2 : ℝ) < 1120 / (3 * Real.pi ^ 4 * Real.sqrt 6) := by
        rw [lt_div_iff₀ hden]
        nlinarith [pow_pos Real.pi_pos 4, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)]
      _ = 32 / (3 * Real.pi ^ 4) * (35 / Real.sqrt 6) := by ring
  · -- Endpoint k = M: ht M / √(s + 2) > u M / √(2M + 4) ≥ u 2 / √8 > 1/2
    let u : ℕ → ℝ := fun m => 2 * (risingFact ((m : ℝ) + 1 / 2) m / risingFact (1 / 2 : ℝ) m) *
      (4 / Real.pi ^ 2) ^ m / Real.sqrt (2 * (m : ℝ) + 4)
    have hu_pos : ∀ m : ℕ, 2 ≤ m → 0 < u m := fun m _ => by
      dsimp only [u]
      have h1 := risingFact_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2) m
      have h2 := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) m
      have h3 : 0 < Real.sqrt (2 * (m : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
      have hpi := Real.pi_pos
      positivity
    have hhtM_gt : u M * Real.sqrt (s + 2) ≤ ht M := by
      have hsq_le : Real.sqrt (s + 2) ≤ Real.sqrt (2 * (M : ℝ) + 4) := Real.sqrt_le_sqrt (by linarith)
      have hrf_le : risingFact ((M : ℝ) + 1 / 2) M ≤ risingFact ((s + 1) / 2) M := by
        unfold risingFact
        refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => by linarith)
      dsimp only [u, ht]
      have hnum_le : 2 * (risingFact ((M : ℝ) + 1 / 2) M / risingFact (1 / 2 : ℝ) M) * (4 / Real.pi ^ 2) ^ M ≤
          2 * (risingFact ((s + 1) / 2) M / risingFact (1 / 2 : ℝ) M) * (4 / Real.pi ^ 2) ^ M := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hrf_le (risingFact_pos (by norm_num) M).le) (by norm_num)) (by positivity)
      have h1 : 2 * (risingFact ((M : ℝ) + 1 / 2) M / risingFact (1 / 2 : ℝ) M) * (4 / Real.pi ^ 2) ^ M /
          Real.sqrt (2 * (M : ℝ) + 4) * Real.sqrt (s + 2) ≤
          2 * (risingFact ((M : ℝ) + 1 / 2) M / risingFact (1 / 2 : ℝ) M) * (4 / Real.pi ^ 2) ^ M := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        exact mul_le_mul_of_nonneg_left hsq_le (by have := risingFact_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1 / 2) M; have := risingFact_pos (by norm_num : (0 : ℝ) < 1 / 2) M; positivity)
      exact h1.trans hnum_le
    have hu_step : ∀ m : ℕ, 2 ≤ m → u m ≤ u (m + 1) := by
      intro m hm
      have hm' : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hum := hu_pos m hm
      rw [← one_le_div hum]
      have hrf_shift : risingFact (((m + 1 : ℕ) : ℝ) + 1 / 2) (m + 1) =
          (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / (2 * (2 * (m : ℝ) + 1)) * risingFact ((m : ℝ) + 1 / 2) m := by
        -- (m + 3/2)_{m+1} * (m + 1/2) = (m + 1/2)_{m+2} = (m + 1/2)_m * (2m + 1/2) * (2m + 3/2)
        have h1 : risingFact ((m : ℝ) + 1 / 2) (m + 2) =
            ((m : ℝ) + 1 / 2) * risingFact (((m + 1 : ℕ) : ℝ) + 1 / 2) (m + 1) := by
          unfold risingFact
          rw [Finset.prod_range_succ']
          simp only [Nat.cast_zero, add_zero, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          push_cast; ring
        have h2 : risingFact ((m : ℝ) + 1 / 2) (m + 2) =
            risingFact ((m : ℝ) + 1 / 2) m * (2 * (m : ℝ) + 1 / 2) * (2 * (m : ℝ) + 3 / 2) := by
          rw [show m + 2 = (m + 1) + 1 by omega, risingFact_succ, risingFact_succ]
          push_cast; ring
        have hne : (m : ℝ) + 1 / 2 ≠ 0 := by linarith
        have heq : ((m : ℝ) + 1 / 2) * risingFact (((m + 1 : ℕ) : ℝ) + 1 / 2) (m + 1) =
            risingFact ((m : ℝ) + 1 / 2) m * (2 * (m : ℝ) + 1 / 2) * (2 * (m : ℝ) + 3 / 2) :=
          h1.symm.trans h2
        have hne2 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hne, hne2] at heq ⊢
        linarith
      have hsq_ratio : Real.sqrt (2 * (m : ℝ) + 4) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 4) =
          Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 3)) := by
        rw [← Real.sqrt_div (by linarith)]
        congr 1
        push_cast
        have hne : (m : ℝ) + 3 ≠ 0 := by linarith
        field_simp; ring
      have hrat : u (m + 1) / u m =
          (4 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / (Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2)) *
            Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 3)) := by
        dsimp only [u]
        rw [hrf_shift, risingFact_succ (1 / 2 : ℝ) m, pow_succ]
        set rf1 : ℝ := risingFact ((m : ℝ) + 1 / 2) m
        set rf2 : ℝ := risingFact (1 / 2 : ℝ) m
        have h1 : rf1 ≠ 0 := (risingFact_pos (by linarith) m).ne'
        have h2 : rf2 ≠ 0 := (risingFact_pos (by norm_num) m).ne'
        have h3 : (4 / Real.pi ^ 2) ^ m ≠ 0 := by positivity
        have h4 : Real.sqrt (2 * (m : ℝ) + 4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have h5 : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 4) ≠ 0 := (Real.sqrt_pos.mpr (by push_cast; linarith)).ne'
        have h6 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
        have h7 : (1 / 2 : ℝ) + (m : ℝ) ≠ 0 := by linarith
        have h8 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
        calc
          2 * ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / (2 * (2 * (m : ℝ) + 1)) * rf1 /
                (rf2 * (1 / 2 + (m : ℝ)))) *
              ((4 / Real.pi ^ 2) ^ m * (4 / Real.pi ^ 2)) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 4) /
              (2 * (rf1 / rf2) * (4 / Real.pi ^ 2) ^ m /
                Real.sqrt (2 * (m : ℝ) + 4))
            = (4 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / (Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2)) *
                (Real.sqrt (2 * (m : ℝ) + 4) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 4)) := by
                field_simp; ring
          _ = _ := by rw [hsq_ratio]
      rw [hrat]
      have hfac1 : 396 / (25 * Real.pi ^ 2) ≤
          4 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / (Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : 396 * (2 * (m : ℝ) + 1) ^ 2 ≤ 25 * (4 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3)) := by
          nlinarith
        nlinarith [pow_pos Real.pi_pos 2]
      have hfac2 : Real.sqrt (4 / 5 : ℝ) ≤ Real.sqrt (((m : ℝ) + 2) / ((m : ℝ) + 3)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      refine le_trans ?_ (mul_le_mul hfac1 hfac2 (Real.sqrt_nonneg _) (by positivity))
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
      have hsq45 : (0.89 : ℝ) < Real.sqrt (4 / 5 : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h1 : 25 * Real.pi ^ 2 ≤ 396 * Real.sqrt (4 / 5 : ℝ) := by nlinarith
      calc
        (1 : ℝ) = (25 * Real.pi ^ 2) / (25 * Real.pi ^ 2) := (div_self (by positivity)).symm
        _ ≤ (396 * Real.sqrt (4 / 5 : ℝ)) / (25 * Real.pi ^ 2) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = 396 / (25 * Real.pi ^ 2) * Real.sqrt (4 / 5 : ℝ) := by ring
    have hu_mono : u 2 ≤ u M := by
      have : ∀ m : ℕ, 2 ≤ m → u 2 ≤ u m := by
        intro m hm
        induction hm with
        | refl => exact le_rfl
        | step hle ih => exact ih.trans (hu_step _ hle)
      exact this M hM2
    have hu2_gt : (1 / 2 : ℝ) < u 2 := by
      have hu2_eq : u 2 = 1120 / (3 * Real.pi ^ 4 * Real.sqrt 8) := by
        dsimp only [u, risingFact]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
          add_zero, one_mul]
        norm_num
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne']
        ring
      rw [hu2_eq, lt_div_iff₀ (by positivity)]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
      have hsq8 : Real.sqrt 8 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [pow_pos Real.pi_pos 4, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)]
    have hsqrt_pos : 0 < Real.sqrt (s + 2) := Real.sqrt_pos.mpr (by linarith)
    exact (mul_lt_mul_of_pos_right (hu2_gt.trans_le hu_mono) hsqrt_pos).trans_le hhtM_gt

/-- Lemma 5 (Universal Lower Bound for `s ≥ 1/2`):
For every `s ≥ 1/2` and `ℓ ≥ 2`, `(π/2)^s * max (gSeq s ℓ) (hSeq s ℓ) > (1/2) * √(s + 2)`. -/
private lemma lemma5_universal {s : ℝ} (hs : 1 / 2 ≤ s) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 / 2 : ℝ) * Real.sqrt (s + 2) < (Real.pi / 2) ^ s * max (gSeq s ℓ) (hSeq s ℓ) := by
  by_cases hs4 : s ≤ 4
  · exact (lemma5a hs hs4 hℓ).trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  · have hs4' : 4 < s := not_le.mp hs4
    by_cases hℓc : ⌈s / 2⌉₊ ≤ ℓ
    · exact (lemma5b hs4' hℓc).trans_le
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
    · exact (lemma5c hs4' hℓ (not_le.mp hℓc)).trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

/-- Helper from log-convexity of `Γ`: `w ↦ log Γ(w + c) - log Γ(w)` is increasing on `(0, ∞)` for `c > 0`. -/
private lemma log_Gamma_add_sub_mono {c w1 w2 : ℝ} (hc : 0 < c) (hw1 : 0 < w1) (hw : w1 ≤ w2) :
    Real.log (Real.Gamma (w1 + c)) - Real.log (Real.Gamma w1) ≤
      Real.log (Real.Gamma (w2 + c)) - Real.log (Real.Gamma w2) := by
  rcases eq_or_lt_of_le hw with rfl | hlt
  · exact le_rfl
  · have h1 := Real.convexOn_log_Gamma.secant_mono_aux2 (x := w1) (y := w1 + c) (z := w2 + c)
      hw1 (mem_Ioi.mpr (by linarith)) (by linarith) (by linarith)
    have h2 := Real.convexOn_log_Gamma.secant_mono_aux3 (x := w1) (y := w2) (z := w2 + c)
      hw1 (mem_Ioi.mpr (by linarith)) hlt (by linarith)
    have htr := h1.trans h2
    simp only [Function.comp_apply, add_sub_cancel_left] at htr
    exact (div_le_div_iff_of_pos_right hc).mp htr

private lemma Gamma_add_div_mono {c w1 w2 : ℝ} (hc : 0 < c) (hw1 : 0 < w1) (hw : w1 ≤ w2) :
    Real.Gamma (w1 + c) / Real.Gamma w1 ≤ Real.Gamma (w2 + c) / Real.Gamma w2 := by
  have h1 : 0 < Real.Gamma (w1 + c) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma w1 := Real.Gamma_pos_of_pos hw1
  have h3 : 0 < Real.Gamma (w2 + c) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma w2 := Real.Gamma_pos_of_pos (by linarith)
  rw [← Real.log_le_log_iff (div_pos h1 h2) (div_pos h3 h4),
    Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h4.ne']
  exact log_Gamma_add_sub_mono hc hw1 hw

/-- Closed-form formula for `R_0(α, β, 2, s)` and monotonicity in `s`. -/
private lemma ratioR0_two_eq {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) :
    ratioR0 α β 2 s =
      (Real.pi * (s + 2) / 2) *
        (Real.Gamma (β + 3) / Real.Gamma (β + 3 / 2)) *
        (Real.Gamma (α + β + 9 / 2) / Real.Gamma (α + 3)) *
        (Real.Gamma (α + 1 - s / 2) / Real.Gamma (α + β + 4 - s / 2)) := by
  have hβ' : -1 < β := by linarith
  unfold ratioR0
  rw [ratioR_eq_Gamma hα hβ' hs1 hs2 (by omega)]
  have hG2s : Real.Gamma (((2 : ℕ) : ℝ) + s / 2) = (1 + s / 2) * Real.Gamma (1 + s / 2) := by
    push_cast
    rw [show (2 : ℝ) + s / 2 = (1 + s / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG32 : Real.Gamma (((2 : ℕ) : ℝ) - 1 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    push_cast
    rw [show (2 : ℝ) - 1 / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi_cancel : (2 / Real.pi) ^ s * (Real.pi / 2) ^ (s + 1) = Real.pi / 2 := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
    rw [h1, Real.one_rpow, one_mul]
  rw [hG2s, hG32]
  push_cast
  set G1s : ℝ := Real.Gamma (1 + s / 2)
  set G4s : ℝ := Real.Gamma (α + β + 4 - s / 2)
  set Gb32 : ℝ := Real.Gamma (β + 3 / 2)
  have h1 : G1s ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3 : G4s ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : Real.Gamma (α + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h5 : Gb32 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have harg1 : β + 2 + 1 = β + 3 := by ring
  have harg2 : α + β + 2 + 5 / 2 = α + β + 9 / 2 := by ring
  have harg3 : α + β + 2 + 2 - s / 2 = α + β + 4 - s / 2 := by ring
  have harg4 : α + 2 + 1 = α + 3 := by ring
  rw [harg1, harg2, harg3, harg4]
  calc
    (2 / Real.pi) ^ s *
        (Real.sqrt Real.pi * (Real.pi / 2) ^ (s + 1) *
          (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + 3) * ((1 + s / 2) * G1s) *
            Real.Gamma (α + β + 9 / 2)) /
          (G1s * G4s * Real.Gamma (α + 3) * Gb32 * (1 / 2 * Real.sqrt Real.pi)))
      = ((2 / Real.pi) ^ s * (Real.pi / 2) ^ (s + 1)) * (2 * (1 + s / 2)) *
          (Real.Gamma (β + 3) / Gb32) *
          (Real.Gamma (α + β + 9 / 2) / Real.Gamma (α + 3)) *
          (Real.Gamma (α + 1 - s / 2) / G4s) := by field_simp
    _ = _ := by rw [hpi_cancel]; ring

/-- Lemma 6(1): `s ↦ R_0(α, β, 2, s)` is increasing on `(-1, 2α + 2)`. -/
private lemma ratioR0_two_mono_s {α β s1 s2 : ℝ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s1) (hs : s1 ≤ s2) (hs2 : s2 < 2 * α + 2) :
    ratioR0 α β 2 s1 ≤ ratioR0 α β 2 s2 := by
  rw [ratioR0_two_eq hα hβ hs1 (lt_of_le_of_lt hs hs2), ratioR0_two_eq hα hβ (lt_of_lt_of_le hs1 hs) hs2]
  have hG_inv : Real.Gamma (α + 1 - s1 / 2) / Real.Gamma (α + β + 4 - s1 / 2) ≤
      Real.Gamma (α + 1 - s2 / 2) / Real.Gamma (α + β + 4 - s2 / 2) := by
    have hm := Gamma_add_div_mono (c := β + 3) (w1 := α + 1 - s2 / 2) (w2 := α + 1 - s1 / 2)
      (by linarith) (by linarith) (by linarith)
    have he1 : α + 1 - s2 / 2 + (β + 3) = α + β + 4 - s2 / 2 := by ring
    have he2 : α + 1 - s1 / 2 + (β + 3) = α + β + 4 - s1 / 2 := by ring
    rw [he1, he2] at hm
    have hpos1 : 0 < Real.Gamma (α + β + 4 - s2 / 2) / Real.Gamma (α + 1 - s2 / 2) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
    have hinv := inv_anti₀ hpos1 hm
    simpa only [inv_div] using hinv
  have h1 : Real.pi * (s1 + 2) / 2 ≤ Real.pi * (s2 + 2) / 2 := by nlinarith [Real.pi_pos]
  have h2 : 0 ≤ Real.Gamma (β + 3) / Real.Gamma (β + 3 / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have h3 : 0 ≤ Real.Gamma (α + β + 9 / 2) / Real.Gamma (α + 3) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have h4 : 0 ≤ Real.Gamma (α + 1 - s1 / 2) / Real.Gamma (α + β + 4 - s1 / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hs2_pos : 0 < s2 + 2 := by linarith
  have hpi_nn : 0 ≤ Real.pi * (s2 + 2) / 2 := by have := Real.pi_pos; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3) hG_inv h4
    (mul_nonneg (mul_nonneg hpi_nn h2) h3)

/-- Auxiliary function `F(x, y) = R_0(α, β, 2, s_c) √(s_c + 2)` in variables `x = s_c + 2, y = β + 3/2`. -/
private def lemma6F (x y : ℝ) : ℝ :=
  (Real.pi / 2) * x ^ (3 / 2 : ℝ) *
    (Real.Gamma (y + 3 / 2) / Real.Gamma y) *
    (Real.Gamma (x + 2 * y + 1 / 2) / Real.Gamma (x + y + 1 / 2)) *
    (Real.Gamma (x / 2 + y - 1 / 2) / Real.Gamma (x / 2 + 2 * y + 1))

private lemma lemma6F_pos {x y : ℝ} (hx : 5 / 2 ≤ x) (hy : 1 ≤ y) : 0 < lemma6F x y := by
  unfold lemma6F
  have h1 : 0 < Real.Gamma (y + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (x + 2 * y + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (x + y + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h5 : 0 < Real.Gamma (x / 2 + y - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : 0 < Real.Gamma (x / 2 + 2 * y + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h7 : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hpi := Real.pi_pos
  positivity

private lemma ratioR0_two_sc_mul_sqrt {α β : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hsc : 1 / 2 ≤ α - β - 1) :
    ratioR0 α β 2 (α - β - 1) * Real.sqrt ((α - β - 1) + 2) =
      lemma6F ((α - β - 1) + 2) (β + 3 / 2) := by
  have hα : 0 ≤ α := by linarith
  rw [ratioR0_two_eq hα hβ (by linarith) (by linarith)]
  unfold lemma6F
  set x : ℝ := (α - β - 1) + 2
  set y : ℝ := β + 3 / 2
  have hx : 0 < x := by dsimp only [x]; linarith
  have hx32 : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_rpow_eq_add_one hx]
    congr 1; norm_num
  have h1 : β + 3 = y + 3 / 2 := by dsimp only [y]; ring
  have h2 : α + β + 9 / 2 = x + 2 * y + 1 / 2 := by dsimp only [x, y]; ring
  have h3 : α + 3 = x + y + 1 / 2 := by dsimp only [x, y]; ring
  have h4 : α + 1 - (α - β - 1) / 2 = x / 2 + y - 1 / 2 := by dsimp only [x, y]; ring
  have h5 : α + β + 4 - (α - β - 1) / 2 = x / 2 + 2 * y + 1 := by dsimp only [x, y]; ring
  rw [h1, h2, h3, h4, h5]
  calc
    Real.pi * x / 2 * (Real.Gamma (y + 3 / 2) / Real.Gamma y) *
        (Real.Gamma (x + 2 * y + 1 / 2) / Real.Gamma (x + y + 1 / 2)) *
        (Real.Gamma (x / 2 + y - 1 / 2) / Real.Gamma (x / 2 + 2 * y + 1)) * Real.sqrt x
      = (Real.pi / 2) * (x * Real.sqrt x) *
          (Real.Gamma (y + 3 / 2) / Real.Gamma y) *
          (Real.Gamma (x + 2 * y + 1 / 2) / Real.Gamma (x + y + 1 / 2)) *
          (Real.Gamma (x / 2 + y - 1 / 2) / Real.Gamma (x / 2 + 2 * y + 1)) := by ring
    _ = _ := by rw [hx32]

private lemma inv_eq_integral_exp {a : ℝ} (ha : 0 < a) :
    a⁻¹ = ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) := by
  have h1 := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) = ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf
  rw [h2, h1]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private lemma integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi (0 : ℝ)) := by
  have := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  exact IntegrableOn.congr_fun this (fun t _ => by ring_nf) measurableSet_Ioi

/-- Lemma 6(2a): Digamma-free proof via finite Bohr-Mollerup approximants `H_N(x)` that
`lemma6F (5/2) y ≤ lemma6F x y` for all `x ≥ 5/2, y ≥ 1`. -/
private lemma lemma6F_ge_five_halves {x y : ℝ} (hx : 5 / 2 ≤ x) (hy : 1 ≤ y) :
    lemma6F (5 / 2) y ≤ lemma6F x y := by
  let HN : ℕ → ℝ → ℝ := fun N z =>
    (3 / 2 : ℝ) * Real.log z +
      (∑ k ∈ Finset.range (2 * N + 2), (Real.log (z + y + 1 / 2 + (k : ℝ)) - Real.log (z + 2 * y + 1 / 2 + (k : ℝ)))) +
      (∑ k ∈ Finset.range (N + 1), (Real.log (z / 2 + 2 * y + 1 + (k : ℝ)) - Real.log (z / 2 + y - 1 / 2 + (k : ℝ))))
  let HN' : ℕ → ℝ → ℝ := fun N z =>
    (3 / 2 : ℝ) * z⁻¹ +
      (∑ k ∈ Finset.range (2 * N + 2), ((z + y + 1 / 2 + (k : ℝ))⁻¹ - (z + 2 * y + 1 / 2 + (k : ℝ))⁻¹)) +
      (∑ k ∈ Finset.range (N + 1), ((z + 4 * y + 2 + 2 * (k : ℝ))⁻¹ - (z + 2 * y - 1 + 2 * (k : ℝ))⁻¹))
  have hHN_deriv : ∀ (N : ℕ) (z : ℝ), 5 / 2 ≤ z → HasDerivAt (HN N) (HN' N z) z := by
    intro N z hz
    have h1 : HasDerivAt (fun w : ℝ => (3 / 2 : ℝ) * Real.log w) ((3 / 2 : ℝ) * z⁻¹) z :=
      (Real.hasDerivAt_log (by linarith)).const_mul (3 / 2 : ℝ)
    have h2 : HasDerivAt
        (fun w : ℝ => ∑ k ∈ Finset.range (2 * N + 2),
          (Real.log (w + y + 1 / 2 + (k : ℝ)) - Real.log (w + 2 * y + 1 / 2 + (k : ℝ))))
        (∑ k ∈ Finset.range (2 * N + 2), ((z + y + 1 / 2 + (k : ℝ))⁻¹ - (z + 2 * y + 1 / 2 + (k : ℝ))⁻¹)) z := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have ha : HasDerivAt (fun w : ℝ => Real.log (w + y + 1 / 2 + (k : ℝ))) ((z + y + 1 / 2 + (k : ℝ))⁻¹) z := by
        have hp : HasDerivAt (fun w : ℝ => w + y + 1 / 2 + (k : ℝ)) 1 z := by
          simpa using (((hasDerivAt_id z).add_const y).add_const (1 / 2 : ℝ)).add_const (k : ℝ)
        simpa [one_div] using hp.log (by linarith)
      have hb : HasDerivAt (fun w : ℝ => Real.log (w + 2 * y + 1 / 2 + (k : ℝ))) ((z + 2 * y + 1 / 2 + (k : ℝ))⁻¹) z := by
        have hp : HasDerivAt (fun w : ℝ => w + 2 * y + 1 / 2 + (k : ℝ)) 1 z := by
          simpa using (((hasDerivAt_id z).add_const (2 * y)).add_const (1 / 2 : ℝ)).add_const (k : ℝ)
        simpa [one_div] using hp.log (by linarith)
      exact ha.fun_sub hb
    have h3 : HasDerivAt
        (fun w : ℝ => ∑ k ∈ Finset.range (N + 1),
          (Real.log (w / 2 + 2 * y + 1 + (k : ℝ)) - Real.log (w / 2 + y - 1 / 2 + (k : ℝ))))
        (∑ k ∈ Finset.range (N + 1), ((z + 4 * y + 2 + 2 * (k : ℝ))⁻¹ - (z + 2 * y - 1 + 2 * (k : ℝ))⁻¹)) z := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have ha : HasDerivAt (fun w : ℝ => Real.log (w / 2 + 2 * y + 1 + (k : ℝ)))
          ((z + 4 * y + 2 + 2 * (k : ℝ))⁻¹) z := by
        have hp : HasDerivAt (fun w : ℝ => w / 2 + 2 * y + 1 + (k : ℝ)) (1 / 2 : ℝ) z := by
          simpa [one_div] using ((((hasDerivAt_id z).div_const 2).add_const (2 * y)).add_const 1).add_const (k : ℝ)
        refine (hp.log (by linarith)).congr_deriv ?_
        have hne1 : z / 2 + 2 * y + 1 + (k : ℝ) ≠ 0 := by linarith
        have hne2 : z + 4 * y + 2 + 2 * (k : ℝ) ≠ 0 := by linarith
        field_simp; ring
      have hb : HasDerivAt (fun w : ℝ => Real.log (w / 2 + y - 1 / 2 + (k : ℝ)))
          ((z + 2 * y - 1 + 2 * (k : ℝ))⁻¹) z := by
        have hp : HasDerivAt (fun w : ℝ => w / 2 + y - 1 / 2 + (k : ℝ)) (1 / 2 : ℝ) z := by
          simpa [one_div] using ((((hasDerivAt_id z).div_const 2).add_const y).sub_const (1 / 2 : ℝ)).add_const (k : ℝ)
        refine (hp.log (by linarith)).congr_deriv ?_
        have hne1 : z / 2 + y - 1 / 2 + (k : ℝ) ≠ 0 := by linarith
        have hne2 : z + 2 * y - 1 + 2 * (k : ℝ) ≠ 0 := by linarith
        field_simp
      exact ha.fun_sub hb
    exact (h1.fun_add h2).fun_add h3
  have hHN'_nonneg : ∀ (N : ℕ) (z : ℝ), 5 / 2 ≤ z → 0 ≤ HN' N z := by
    intro N z hz
    -- Rewrite HN' N z as an integral over (0, ∞) of a nonnegative integrand!
    have hI0 : (3 / 2 : ℝ) * z⁻¹ = ∫ t in Ioi (0 : ℝ), (3 / 2 : ℝ) * Real.exp (-(z * t)) := by
      rw [integral_const_mul, inv_eq_integral_exp (by linarith)]
    have hI1 : ∑ k ∈ Finset.range (2 * N + 2), ((z + y + 1 / 2 + (k : ℝ))⁻¹ - (z + 2 * y + 1 / 2 + (k : ℝ))⁻¹) =
        ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (2 * N + 2),
          (Real.exp (-((z + y + 1 / 2 + (k : ℝ)) * t)) - Real.exp (-((z + 2 * y + 1 / 2 + (k : ℝ)) * t))) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [integral_sub (integrableOn_exp_neg_mul (by linarith)) (integrableOn_exp_neg_mul (by linarith)),
          ← inv_eq_integral_exp (by linarith), ← inv_eq_integral_exp (by linarith)]
      · intro k _
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact (integrableOn_exp_neg_mul (by linarith)).sub (integrableOn_exp_neg_mul (by linarith))
    have hI2 : ∑ k ∈ Finset.range (N + 1), ((z + 4 * y + 2 + 2 * (k : ℝ))⁻¹ - (z + 2 * y - 1 + 2 * (k : ℝ))⁻¹) =
        ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (N + 1),
          (Real.exp (-((z + 4 * y + 2 + 2 * (k : ℝ)) * t)) - Real.exp (-((z + 2 * y - 1 + 2 * (k : ℝ)) * t))) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [integral_sub (integrableOn_exp_neg_mul (by linarith)) (integrableOn_exp_neg_mul (by linarith)),
          ← inv_eq_integral_exp (by linarith), ← inv_eq_integral_exp (by linarith)]
      · intro k _
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact (integrableOn_exp_neg_mul (by linarith)).sub (integrableOn_exp_neg_mul (by linarith))
    have hint0 : IntegrableOn (fun t : ℝ => (3 / 2 : ℝ) * Real.exp (-(z * t))) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_mul (by linarith)).const_mul _
    have hint1 : IntegrableOn (fun t : ℝ => ∑ k ∈ Finset.range (2 * N + 2),
        (Real.exp (-((z + y + 1 / 2 + (k : ℝ)) * t)) - Real.exp (-((z + 2 * y + 1 / 2 + (k : ℝ)) * t))))
        (Ioi (0 : ℝ)) := by
      refine integrable_finsetSum _ fun k _ => ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact (integrableOn_exp_neg_mul (by linarith)).sub (integrableOn_exp_neg_mul (by linarith))
    have hint2 : IntegrableOn (fun t : ℝ => ∑ k ∈ Finset.range (N + 1),
        (Real.exp (-((z + 4 * y + 2 + 2 * (k : ℝ)) * t)) - Real.exp (-((z + 2 * y - 1 + 2 * (k : ℝ)) * t))))
        (Ioi (0 : ℝ)) := by
      refine integrable_finsetSum _ fun k _ => ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact (integrableOn_exp_neg_mul (by linarith)).sub (integrableOn_exp_neg_mul (by linarith))
    have hint01 : IntegrableOn (fun t : ℝ => (3 / 2 : ℝ) * Real.exp (-(z * t)) +
        ∑ k ∈ Finset.range (2 * N + 2),
          (Real.exp (-((z + y + 1 / 2 + (k : ℝ)) * t)) - Real.exp (-((z + 2 * y + 1 / 2 + (k : ℝ)) * t))))
        (Ioi (0 : ℝ)) := hint0.add hint1
    dsimp only [HN']
    rw [hI0, hI1, hI2, ← integral_add hint0 hint1, ← integral_add hint01 hint2]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := mem_Ioi.mp ht
    set q : ℝ := Real.exp (-t) with hq_def
    set u : ℝ := Real.exp (-(y * t)) with hu_def
    set sq : ℝ := Real.exp (-(t / 2)) with hsq_def
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hu0 : 0 < u := Real.exp_pos _
    have huq : u ≤ q := Real.exp_le_exp.mpr (by nlinarith)
    have hu1 : u < 1 := lt_of_le_of_lt huq hq1
    have hsq0 : 0 < sq := Real.exp_pos _
    have hsq_sq : sq ^ 2 = q := by
      rw [hsq_def, hq_def, pow_two, ← Real.exp_add]; congr 1; ring
    have hsq1 : sq < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1mq : 1 - q ≠ 0 := by linarith
    have h1mq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
    have hgeom1 : ∑ k ∈ Finset.range (2 * N + 2), q ^ k = (1 - q ^ (2 * N + 2)) / (1 - q) := by
      have := geom_sum_eq (ne_of_lt hq1) (2 * N + 2)
      rw [this]
      field_simp [h1mq, (sub_ne_zero.mpr (ne_of_lt hq1))]
      ring
    have hgeom2 : ∑ k ∈ Finset.range (N + 1), (q ^ 2) ^ k = (1 - q ^ (2 * N + 2)) / (1 - q ^ 2) := by
      have hq2lt : q ^ 2 < 1 := by nlinarith
      have := geom_sum_eq (ne_of_lt hq2lt) (N + 1)
      rw [this, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by omega]
      field_simp [h1mq2, (sub_ne_zero.mpr (ne_of_lt hq2lt))]
      ring
    have hsum1 : ∑ k ∈ Finset.range (2 * N + 2),
        (Real.exp (-((z + y + 1 / 2 + (k : ℝ)) * t)) - Real.exp (-((z + 2 * y + 1 / 2 + (k : ℝ)) * t))) =
        Real.exp (-(z * t)) * ((1 - q ^ (2 * N + 2)) / (1 - q ^ 2)) * (u * sq * (1 + q) - u ^ 2 * sq * (1 + q)) := by
      have hterm : ∀ k ∈ Finset.range (2 * N + 2),
          Real.exp (-((z + y + 1 / 2 + (k : ℝ)) * t)) - Real.exp (-((z + 2 * y + 1 / 2 + (k : ℝ)) * t)) =
            (Real.exp (-(z * t)) * (u * sq - u ^ 2 * sq)) * q ^ k := by
        intro k _
        have hqk : q ^ k = Real.exp (-((k : ℝ) * t)) := by
          rw [hq_def, ← Real.exp_nat_mul]; congr 1; ring
        have he1 : Real.exp (-((z + y + 1 / 2 + (k : ℝ)) * t)) = Real.exp (-(z * t)) * u * sq * q ^ k := by
          rw [hu_def, hsq_def, hqk, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-((z + 2 * y + 1 / 2 + (k : ℝ)) * t)) = Real.exp (-(z * t)) * u ^ 2 * sq * q ^ k := by
          rw [hu_def, hsq_def, hqk, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [he1, he2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hgeom1]
      field_simp [h1mq, h1mq2]
      ring
    have hsum2 : ∑ k ∈ Finset.range (N + 1),
        (Real.exp (-((z + 4 * y + 2 + 2 * (k : ℝ)) * t)) - Real.exp (-((z + 2 * y - 1 + 2 * (k : ℝ)) * t))) =
        Real.exp (-(z * t)) * ((1 - q ^ (2 * N + 2)) / (1 - q ^ 2)) * (u ^ 4 * q ^ 2 - u ^ 2 / q) := by
      have hterm : ∀ k ∈ Finset.range (N + 1),
          Real.exp (-((z + 4 * y + 2 + 2 * (k : ℝ)) * t)) - Real.exp (-((z + 2 * y - 1 + 2 * (k : ℝ)) * t)) =
            (Real.exp (-(z * t)) * (u ^ 4 * q ^ 2 - u ^ 2 / q)) * (q ^ 2) ^ k := by
        intro k _
        have hq2k : (q ^ 2) ^ k = Real.exp (-(2 * (k : ℝ) * t)) := by
          rw [← pow_mul, hq_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        have he1 : Real.exp (-((z + 4 * y + 2 + 2 * (k : ℝ)) * t)) = Real.exp (-(z * t)) * u ^ 4 * q ^ 2 * (q ^ 2) ^ k := by
          rw [hu_def, hq_def, hq2k, show Real.exp (-(y * t)) ^ 4 = Real.exp (-(4 * y * t)) by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
            show Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        have he2 : Real.exp (-((z + 2 * y - 1 + 2 * (k : ℝ)) * t)) = Real.exp (-(z * t)) * (u ^ 2 / q) * (q ^ 2) ^ k := by
          rw [hu_def, hq_def, hq2k, show Real.exp (-(y * t)) ^ 2 = Real.exp (-(2 * y * t)) by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
            div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [he1, he2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hgeom2]
      ring
    rw [hsum1, hsum2]
    have h0ge : Real.exp (-(z * t)) * ((1 - q ^ (2 * N + 2)) / (1 - q ^ 2)) * ((3 / 2 : ℝ) * (1 - q ^ 2)) ≤
        (3 / 2 : ℝ) * Real.exp (-(z * t)) := by
      have hfac : ((1 - q ^ (2 * N + 2)) / (1 - q ^ 2)) * ((3 / 2 : ℝ) * (1 - q ^ 2)) =
          (3 / 2 : ℝ) * (1 - q ^ (2 * N + 2)) := by field_simp [h1mq2]
      rw [mul_assoc, hfac]
      have hqN : 0 ≤ q ^ (2 * N + 2) := pow_nonneg hq0.le _
      nlinarith [Real.exp_pos (-(z * t))]
    have hbr_pos : 0 ≤ (3 / 2 : ℝ) * (1 - q ^ 2) + (u * sq * (1 + q) - u ^ 2 * sq * (1 + q)) +
        (u ^ 4 * q ^ 2 - u ^ 2 / q) := by
      have hid : (3 / 2 : ℝ) * (1 - q ^ 2) + (u * sq * (1 + q) - u ^ 2 * sq * (1 + q)) +
          (u ^ 4 * q ^ 2 - u ^ 2 / q) =
          ((3 / 2 : ℝ) * (1 - q ^ 2) - (u ^ 2 / q) * (1 - q ^ 3)) +
            ((u * sq - u ^ 2 * q ^ 2) + (u * q * sq - u ^ 3 * q ^ 2)) * (1 - u) := by
        field_simp [hq0.ne']; ring
      rw [hid]
      have hA : 0 ≤ (3 / 2 : ℝ) * (1 - q ^ 2) - (u ^ 2 / q) * (1 - q ^ 3) := by
        have hu2q : u ^ 2 / q ≤ q := by
          rw [div_le_iff₀ hq0]; nlinarith only [hu0, huq]
        have h1q3 : 0 ≤ 1 - q ^ 3 := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
        have hle : (u ^ 2 / q) * (1 - q ^ 3) ≤ q * (1 - q ^ 3) := mul_le_mul_of_nonneg_right hu2q h1q3
        have hpoly : (3 / 2 : ℝ) * (1 - q ^ 2) - q * (1 - q ^ 3) =
            (1 / 2 : ℝ) * (1 - q) ^ 2 * (2 * q ^ 2 + 4 * q + 3) := by ring
        have hpos : 0 ≤ (1 / 2 : ℝ) * (1 - q) ^ 2 * (2 * q ^ 2 + 4 * q + 3) := by positivity
        linarith only [hle, hpoly, hpos]
      have hq3_le : q ^ 3 ≤ sq := by
        rw [← hsq_sq]
        have hsq5 : sq ^ 5 ≤ 1 := pow_le_one₀ hsq0.le hsq1.le
        have hm := mul_le_mul_of_nonneg_left hsq5 hsq0.le
        have heq : sq * sq ^ 5 = (sq ^ 2) ^ 3 := by ring
        linarith only [hm, heq]
      have hB1 : 0 ≤ u * sq - u ^ 2 * q ^ 2 := by
        have huq2 : u * q ^ 2 ≤ q ^ 3 := by
          have hm := mul_le_mul_of_nonneg_right huq (sq_nonneg q)
          have heq : q * q ^ 2 = q ^ 3 := by ring
          linarith only [hm, heq]
        have h1 : u * q ^ 2 ≤ sq := huq2.trans hq3_le
        have hm := mul_le_mul_of_nonneg_left h1 hu0.le
        have heq : u * (u * q ^ 2) = u ^ 2 * q ^ 2 := by ring
        linarith only [hm, heq]
      have hB2 : 0 ≤ u * q * sq - u ^ 3 * q ^ 2 := by
        have hu2 : u ^ 2 ≤ q ^ 2 := by nlinarith only [hu0, huq]
        have hu2q : u ^ 2 * q ≤ q ^ 3 := by
          have hm := mul_le_mul_of_nonneg_right hu2 hq0.le
          have heq : q ^ 2 * q = q ^ 3 := by ring
          linarith only [hm, heq]
        have h1 : u ^ 2 * q ≤ sq := hu2q.trans hq3_le
        have hm := mul_le_mul_of_nonneg_left h1 (mul_pos hu0 hq0).le
        have heq : u * q * (u ^ 2 * q) = u ^ 3 * q ^ 2 := by ring
        linarith only [hm, heq]
      exact add_nonneg hA (mul_nonneg (add_nonneg hB1 hB2) (sub_nonneg.mpr hu1.le))
    have hcoeff_nn : 0 ≤ Real.exp (-(z * t)) * ((1 - q ^ (2 * N + 2)) / (1 - q ^ 2)) := by
      have h1 : 0 ≤ 1 - q ^ (2 * N + 2) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
      have h2 : 0 < 1 - q ^ 2 := by nlinarith only [hq0, hq1]
      positivity
    have htot := mul_nonneg hcoeff_nn hbr_pos
    linarith only [h0ge, htot]
  have hHN_mono : ∀ N : ℕ, 0 ≤ HN N x - HN N (5 / 2) := by
    intro N
    have hmono : MonotoneOn (HN N) (Icc (5 / 2) x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (5 / 2) x)
        (fun z hz => (hHN_deriv N z hz.1).continuousAt.continuousWithinAt)
        (fun z hz => (hHN_deriv N z (interior_subset hz).1).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hHN_deriv N z (interior_subset hz).1).deriv]; exact hHN'_nonneg N z (interior_subset hz).1)
    have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    linarith
  -- Pass to N → ∞ via Bohr-Mollerup!
  have hHN_diff_eq : ∀ N : ℕ, 1 ≤ N →
      HN N x - HN N (5 / 2) =
        (3 / 2 : ℝ) * (Real.log x - Real.log (5 / 2)) +
          ((Real.BohrMollerup.logGammaSeq (x + 2 * y + 1 / 2) (2 * N + 1) -
            Real.BohrMollerup.logGammaSeq (x + y + 1 / 2) (2 * N + 1)) -
           (Real.BohrMollerup.logGammaSeq (5 / 2 + 2 * y + 1 / 2) (2 * N + 1) -
            Real.BohrMollerup.logGammaSeq (5 / 2 + y + 1 / 2) (2 * N + 1))) +
          ((Real.BohrMollerup.logGammaSeq (x / 2 + y - 1 / 2) N -
            Real.BohrMollerup.logGammaSeq (x / 2 + 2 * y + 1) N) -
           (Real.BohrMollerup.logGammaSeq ((5 / 2 : ℝ) / 2 + y - 1 / 2) N -
            Real.BohrMollerup.logGammaSeq ((5 / 2 : ℝ) / 2 + 2 * y + 1) N)) := by
    intro N _
    dsimp only [HN, Real.BohrMollerup.logGammaSeq]
    simp only [Finset.sum_sub_distrib]
    ring
  have hHN_tendsto : Tendsto (fun N : ℕ => HN (N + 1) x - HN (N + 1) (5 / 2)) atTop
      (𝓝 (Real.log (lemma6F x y) - Real.log (lemma6F (5 / 2) y))) := by
    have h2N : Tendsto (fun N : ℕ => 2 * (N + 1) + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hN1 : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
    have ht1 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < x + 2 * y + 1 / 2)).comp h2N
    have ht2 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < x + y + 1 / 2)).comp h2N
    have ht3 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < 5 / 2 + 2 * y + 1 / 2)).comp h2N
    have ht4 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < 5 / 2 + y + 1 / 2)).comp h2N
    have ht5 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < x / 2 + y - 1 / 2)).comp hN1
    have ht6 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < x / 2 + 2 * y + 1)).comp hN1
    have ht7 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < (5 / 2 : ℝ) / 2 + y - 1 / 2)).comp hN1
    have ht8 := (Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < (5 / 2 : ℝ) / 2 + 2 * y + 1)).comp hN1
    have hcomb := ((tendsto_const_nhds (x := (3 / 2 : ℝ) * (Real.log x - Real.log (5 / 2)))).add
      ((ht1.sub ht2).sub (ht3.sub ht4))).add ((ht5.sub ht6).sub (ht7.sub ht8))
    have hlim_eq :
        (3 / 2 : ℝ) * (Real.log x - Real.log (5 / 2)) +
          ((Real.log (Real.Gamma (x + 2 * y + 1 / 2)) - Real.log (Real.Gamma (x + y + 1 / 2))) -
           (Real.log (Real.Gamma (5 / 2 + 2 * y + 1 / 2)) - Real.log (Real.Gamma (5 / 2 + y + 1 / 2)))) +
          ((Real.log (Real.Gamma (x / 2 + y - 1 / 2)) - Real.log (Real.Gamma (x / 2 + 2 * y + 1))) -
           (Real.log (Real.Gamma ((5 / 2 : ℝ) / 2 + y - 1 / 2)) - Real.log (Real.Gamma ((5 / 2 : ℝ) / 2 + 2 * y + 1)))) =
        Real.log (lemma6F x y) - Real.log (lemma6F (5 / 2) y) := by
      have hlogF : ∀ z : ℝ, 5 / 2 ≤ z →
          Real.log (lemma6F z y) =
            Real.log (Real.pi / 2) + (3 / 2 : ℝ) * Real.log z +
              (Real.log (Real.Gamma (y + 3 / 2)) - Real.log (Real.Gamma y)) +
              (Real.log (Real.Gamma (z + 2 * y + 1 / 2)) - Real.log (Real.Gamma (z + y + 1 / 2))) +
              (Real.log (Real.Gamma (z / 2 + y - 1 / 2)) - Real.log (Real.Gamma (z / 2 + 2 * y + 1))) := by
        intro z hz
        unfold lemma6F
        have hp1 : 0 < Real.pi / 2 := by positivity
        have hp2 : 0 < z ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have hp3 : 0 < Real.Gamma (y + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hp4 : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
        have hp5 : 0 < Real.Gamma (z + 2 * y + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hp6 : 0 < Real.Gamma (z + y + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hp7 : 0 < Real.Gamma (z / 2 + y - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hp8 : 0 < Real.Gamma (z / 2 + 2 * y + 1) := Real.Gamma_pos_of_pos (by linarith)
        rw [Real.log_mul (by positivity) (div_pos hp7 hp8).ne',
          Real.log_mul (by positivity) (div_pos hp5 hp6).ne',
          Real.log_mul (by positivity) (div_pos hp3 hp4).ne',
          Real.log_mul hp1.ne' hp2.ne',
          Real.log_rpow (by linarith),
          Real.log_div hp3.ne' hp4.ne',
          Real.log_div hp5.ne' hp6.ne',
          Real.log_div hp7.ne' hp8.ne']
      rw [hlogF x hx, hlogF (5 / 2) le_rfl]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun N => (hHN_diff_eq (N + 1) (Nat.succ_pos N)).symm
  have hlog_ge : 0 ≤ Real.log (lemma6F x y) - Real.log (lemma6F (5 / 2) y) :=
    ge_of_tendsto hHN_tendsto (Eventually.of_forall fun N => hHN_mono (N + 1))
  exact (Real.log_le_log_iff (lemma6F_pos le_rfl hy) (lemma6F_pos hx hy)).mp (by linarith)

/-- Lower bound function `LB(y)` for `F(5/2, y)` via Wendel's inequality. -/
private def lemma6LB (y : ℝ) : ℝ :=
  (Real.pi / 2) * (5 / 2 : ℝ) ^ (3 / 2 : ℝ) *
    (y * (2 * y + 9 / 4)) /
    ((y + 2) * (y + 3 / 2) ^ (1 / 2 : ℝ) * (2 * y + 3) ^ (1 / 4 : ℝ) * (y + 3 / 4) ^ (1 / 4 : ℝ))

private lemma lemma6LB_pos {y : ℝ} (hy : 1 ≤ y) : 0 < lemma6LB y := by
  unfold lemma6LB
  have h1 : 0 < (5 / 2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (y + 3 / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < (2 * y + 3) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h4 : 0 < (y + 3 / 4) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hpi := Real.pi_pos
  positivity

private lemma lemma6F_five_halves_ge_LB {y : ℝ} (hy : 1 ≤ y) :
    lemma6LB y ≤ lemma6F (5 / 2) y := by
  unfold lemma6F lemma6LB
  -- Pair 1: Γ(y + 3/2) / Γ(y) ≥ y(y + 1) / (y + 3/2)^(1/2)
  have hp1 : y * (y + 1) / (y + 3 / 2) ^ (1 / 2 : ℝ) ≤ Real.Gamma (y + 3 / 2) / Real.Gamma y := by
    have hw := wendel_lower (w := y + 1) (θ := 1 / 2) (by linarith) (by norm_num) (by norm_num)
    have h1 : y + 1 + 1 / 2 = y + 3 / 2 := by ring
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2, Real.Gamma_add_one (by linarith)] at hw
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.Gamma_pos_of_pos (by linarith))]
    have hpos : 0 < (y + 3 / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hm := mul_le_mul_of_nonneg_left hw hpos.le
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at hm
    linarith
  -- Pair 2: Γ(y + 3/4) / Γ(y + 3) ≥ 1 / ((y + 2)(y + 1)(y + 3/4)^(1/4))
  have hp2 : 1 / ((y + 2) * (y + 1) * (y + 3 / 4) ^ (1 / 4 : ℝ)) ≤
      Real.Gamma ((5 / 2 : ℝ) / 2 + y - 1 / 2) / Real.Gamma (5 / 2 + y + 1 / 2) := by
    have harg1 : (5 / 2 : ℝ) / 2 + y - 1 / 2 = y + 3 / 4 := by ring
    have harg2 : (5 / 2 : ℝ) + y + 1 / 2 = y + 3 := by ring
    rw [harg1, harg2]
    have hG3 : Real.Gamma (y + 3) = (y + 2) * (y + 1) * Real.Gamma (y + 1) := by
      rw [show y + 3 = (y + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show y + 2 = (y + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
      ring
    have hw := wendel_upper (w := y + 3 / 4) (θ := 1 / 4) (by linarith) (by norm_num) (by norm_num)
    have h1 : y + 3 / 4 + 1 / 4 = y + 1 := by ring
    rw [h1] at hw
    rw [hG3, div_le_div_iff₀ (by have := Real.rpow_pos_of_pos (by linarith : 0 < y + 3 / 4) (1 / 4 : ℝ); positivity)
      (by have := Real.Gamma_pos_of_pos (by linarith : 0 < y + 1); positivity)]
    nlinarith [mul_pos (by linarith : 0 < y + 2) (by linarith : 0 < y + 1)]
  -- Pair 3: Γ(2y + 3) / Γ(2y + 9/4) ≥ (2y + 9/4) / (2y + 3)^(1/4)
  have hp3 : (2 * y + 9 / 4) / (2 * y + 3) ^ (1 / 4 : ℝ) ≤
      Real.Gamma (5 / 2 + 2 * y + 1 / 2) / Real.Gamma ((5 / 2 : ℝ) / 2 + 2 * y + 1) := by
    have harg1 : (5 / 2 : ℝ) + 2 * y + 1 / 2 = 2 * y + 3 := by ring
    have harg2 : (5 / 2 : ℝ) / 2 + 2 * y + 1 = 2 * y + 9 / 4 := by ring
    rw [harg1, harg2]
    have hw := wendel_lower (w := 2 * y + 9 / 4) (θ := 3 / 4) (by linarith) (by norm_num) (by norm_num)
    have h1 : 2 * y + 9 / 4 + 3 / 4 = 2 * y + 3 := by ring
    have h2 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [h1, h2] at hw
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.Gamma_pos_of_pos (by linarith))]
    have hpos : 0 < (2 * y + 3) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hm := mul_le_mul_of_nonneg_left hw hpos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at hm
    linarith
  have hmul12 := mul_le_mul hp1 hp2
    (div_nonneg zero_le_one (by have := Real.rpow_pos_of_pos (by linarith : 0 < y + 3 / 4) (1 / 4 : ℝ); positivity))
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
  have hmul123 := mul_le_mul hmul12 hp3
    (div_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
      (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le))
  have hpre : 0 ≤ (Real.pi / 2) * (5 / 2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hfin := mul_le_mul_of_nonneg_left hmul123 hpre
  have hLHS : (Real.pi / 2) * (5 / 2 : ℝ) ^ (3 / 2 : ℝ) * (y * (2 * y + 9 / 4)) /
      ((y + 2) * (y + 3 / 2) ^ (1 / 2 : ℝ) * (2 * y + 3) ^ (1 / 4 : ℝ) * (y + 3 / 4) ^ (1 / 4 : ℝ)) =
      (Real.pi / 2) * (5 / 2 : ℝ) ^ (3 / 2 : ℝ) *
        (y * (y + 1) / (y + 3 / 2) ^ (1 / 2 : ℝ) *
          (1 / ((y + 2) * (y + 1) * (y + 3 / 4) ^ (1 / 4 : ℝ))) *
          ((2 * y + 9 / 4) / (2 * y + 3) ^ (1 / 4 : ℝ))) := by
    have hne : y + 1 ≠ 0 := by linarith
    have hne2 : y + 2 ≠ 0 := by linarith
    have hne3 : (y + 3 / 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hne4 : (2 * y + 3) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hne5 : (y + 3 / 4) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp
  rw [hLHS]
  exact hfin.trans_eq (by ring)

private lemma lemma6LB_mono {y : ℝ} (hy : 1 ≤ y) : lemma6LB 1 ≤ lemma6LB y := by
  let L : ℝ → ℝ := fun z =>
    Real.log (Real.pi / 2) + (3 / 2 : ℝ) * Real.log (5 / 2) +
      Real.log z + Real.log (2 * z + 9 / 4) -
      Real.log (z + 2) - (1 / 2 : ℝ) * Real.log (z + 3 / 2) -
      (1 / 4 : ℝ) * Real.log (2 * z + 3) - (1 / 4 : ℝ) * Real.log (z + 3 / 4)
  let L' : ℝ → ℝ := fun z =>
    (3 / 4 : ℝ) * (z⁻¹ - (z + 2)⁻¹) + (1 / 4 : ℝ) * (z⁻¹ - (z + 3 / 4)⁻¹) +
      (3 / 4 : ℝ) * ((z + 9 / 8)⁻¹ - (z + 3 / 2)⁻¹) + (1 / 4 : ℝ) * ((z + 9 / 8)⁻¹ - (z + 2)⁻¹)
  have hd : ∀ z ∈ Ici (1 : ℝ), HasDerivAt L (L' z) z := by
    intro z hz
    have hz1 : 1 ≤ z := mem_Ici.mp hz
    have h1 : HasDerivAt (fun w : ℝ => Real.log w) z⁻¹ z := Real.hasDerivAt_log (by linarith)
    have h2 : HasDerivAt (fun w : ℝ => Real.log (2 * w + 9 / 4)) (2 / (2 * z + 9 / 4)) z := by
      have hp : HasDerivAt (fun w : ℝ => 2 * w + 9 / 4) 2 z := by
        simpa using ((hasDerivAt_id z).const_mul 2).add_const (9 / 4 : ℝ)
      exact hp.log (by linarith)
    have h3 : HasDerivAt (fun w : ℝ => Real.log (w + 2)) ((z + 2)⁻¹) z := by
      have hp : HasDerivAt (fun w : ℝ => w + 2) 1 z := by simpa using (hasDerivAt_id z).add_const 2
      simpa [one_div] using hp.log (by linarith)
    have h4 : HasDerivAt (fun w : ℝ => (1 / 2 : ℝ) * Real.log (w + 3 / 2)) ((1 / 2 : ℝ) * (z + 3 / 2)⁻¹) z := by
      have hp : HasDerivAt (fun w : ℝ => w + 3 / 2) 1 z := by simpa using (hasDerivAt_id z).add_const (3 / 2 : ℝ)
      simpa [one_div] using (hp.log (by linarith)).const_mul (1 / 2 : ℝ)
    have h5 : HasDerivAt (fun w : ℝ => (1 / 4 : ℝ) * Real.log (2 * w + 3)) ((1 / 4 : ℝ) * (2 / (2 * z + 3))) z := by
      have hp : HasDerivAt (fun w : ℝ => 2 * w + 3) 2 z := by
        simpa using ((hasDerivAt_id z).const_mul 2).add_const 3
      exact (hp.log (by linarith)).const_mul (1 / 4 : ℝ)
    have h6 : HasDerivAt (fun w : ℝ => (1 / 4 : ℝ) * Real.log (w + 3 / 4)) ((1 / 4 : ℝ) * (z + 3 / 4)⁻¹) z := by
      have hp : HasDerivAt (fun w : ℝ => w + 3 / 4) 1 z := by simpa using (hasDerivAt_id z).add_const (3 / 4 : ℝ)
      simpa [one_div] using (hp.log (by linarith)).const_mul (1 / 4 : ℝ)
    have hc := (((((hasDerivAt_const z (Real.log (Real.pi / 2) + (3 / 2 : ℝ) * Real.log (5 / 2))).fun_add h1).fun_add h2).fun_sub h3).fun_sub h4).fun_sub h5 |>.fun_sub h6
    refine hc.congr_deriv ?_
    dsimp only [L']
    have ha : 2 / (2 * z + 9 / 4) = (z + 9 / 8)⁻¹ := by
      have hne1 : 2 * z + 9 / 4 ≠ 0 := by linarith
      have hne2 : z + 9 / 8 ≠ 0 := by linarith
      field_simp; ring
    have hb : (1 / 4 : ℝ) * (2 / (2 * z + 3)) = (1 / 4 : ℝ) * (z + 3 / 2)⁻¹ := by
      have hne1 : 2 * z + 3 ≠ 0 := by linarith
      have hne2 : z + 3 / 2 ≠ 0 := by linarith
      field_simp
    rw [ha, hb]; ring
  have hmono : MonotoneOn L (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_)
    have hz1 : 1 ≤ z := mem_Ici.mp (interior_subset hz)
    rw [(hd z (interior_subset hz)).deriv]
    dsimp only [L']
    have t1 : (z + 2)⁻¹ ≤ z⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have t2 : (z + 3 / 4)⁻¹ ≤ z⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have t3 : (z + 3 / 2)⁻¹ ≤ (z + 9 / 8)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have t4 : (z + 2)⁻¹ ≤ (z + 9 / 8)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  have hL_eq : ∀ z : ℝ, 1 ≤ z → L z = Real.log (lemma6LB z) := by
    intro z hz
    unfold lemma6LB
    have hp0 : 0 < Real.pi / 2 := by positivity
    have hp1 : 0 < (5 / 2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hp2 : 0 < z * (2 * z + 9 / 4) := by positivity
    have hp3 : 0 < (z + 2) * (z + 3 / 2) ^ (1 / 2 : ℝ) * (2 * z + 3) ^ (1 / 4 : ℝ) * (z + 3 / 4) ^ (1 / 4 : ℝ) := by
      have := Real.rpow_pos_of_pos (by linarith : 0 < z + 3 / 2) (1 / 2 : ℝ)
      have := Real.rpow_pos_of_pos (by linarith : 0 < 2 * z + 3) (1 / 4 : ℝ)
      have := Real.rpow_pos_of_pos (by linarith : 0 < z + 3 / 4) (1 / 4 : ℝ)
      positivity
    rw [Real.log_div (by positivity) hp3.ne',
      Real.log_mul (by positivity) hp2.ne',
      Real.log_mul hp0.ne' hp1.ne',
      Real.log_mul (by linarith) (by linarith),
      Real.log_rpow (by norm_num),
      Real.log_mul (by have := Real.rpow_pos_of_pos (by linarith : 0 < z + 3 / 2) (1 / 2 : ℝ); have := Real.rpow_pos_of_pos (by linarith : 0 < 2 * z + 3) (1 / 4 : ℝ); positivity)
        (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_mul (by have := Real.rpow_pos_of_pos (by linarith : 0 < z + 3 / 2) (1 / 2 : ℝ); positivity)
        (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith), Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
    dsimp only [L]; ring
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  rw [hL_eq 1 le_rfl, hL_eq y hy] at hle
  exact (Real.log_le_log_iff (lemma6LB_pos le_rfl) (lemma6LB_pos hy)).mp hle

private lemma lemma6LB_one_gt_two : 2 < lemma6LB 1 := by
  unfold lemma6LB
  have hrad : ((2 * (1 : ℝ) + 3) ^ (1 / 4 : ℝ)) * (((1 : ℝ) + 3 / 4) ^ (1 / 4 : ℝ)) < 2 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    have h4 : (((2 * (1 : ℝ) + 3) * (1 + 3 / 4)) ^ (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 zero_le_two h4
  have h52 : (5 / 2 : ℝ) ^ (3 / 2 : ℝ) / ((1 : ℝ) + 3 / 2) ^ (1 / 2 : ℝ) = 5 / 2 := by
    rw [show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num, ← Real.rpow_sub (by norm_num)]
    norm_num
  have heq : Real.pi / 2 * (5 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 * (2 * 1 + 9 / 4)) /
      ((1 + 2) * (1 + 3 / 2) ^ (1 / 2 : ℝ) * (2 * 1 + 3) ^ (1 / 4 : ℝ) * (1 + 3 / 4) ^ (1 / 4 : ℝ)) =
      (85 * Real.pi / 48) / ((2 * (1 : ℝ) + 3) ^ (1 / 4 : ℝ) * ((1 : ℝ) + 3 / 4) ^ (1 / 4 : ℝ)) := by
    have h1 : ((1 : ℝ) + 3 / 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2 : (2 * (1 : ℝ) + 3) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h3 : ((1 : ℝ) + 3 / 4) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc
      Real.pi / 2 * (5 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 * (2 * 1 + 9 / 4)) /
          ((1 + 2) * (1 + 3 / 2) ^ (1 / 2 : ℝ) * (2 * 1 + 3) ^ (1 / 4 : ℝ) * (1 + 3 / 4) ^ (1 / 4 : ℝ))
        = (Real.pi / 2 * (1 * (2 * 1 + 9 / 4)) / (1 + 2)) *
            ((5 / 2 : ℝ) ^ (3 / 2 : ℝ) / ((1 : ℝ) + 3 / 2) ^ (1 / 2 : ℝ)) /
            ((2 * (1 : ℝ) + 3) ^ (1 / 4 : ℝ) * ((1 : ℝ) + 3 / 4) ^ (1 / 4 : ℝ)) := by field_simp
      _ = _ := by rw [h52]; ring
  rw [heq, lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- Lemma 6 (Universal Gamma Lower Bound for `s_c ≥ 1/2`):
`R_0(α, β, 2, s) * √(s + 2) > 2` for all `β ≥ -1/2`, `s_c = α - β - 1 ≥ 1/2`, `s ∈ [s_c, 2α + 2)`. -/
private lemma lemma6_universal {α β s : ℝ}
    (hβ : -(1 / 2 : ℝ) ≤ β) (hsc : 1 / 2 ≤ α - β - 1) (hs1 : α - β - 1 ≤ s) (hs2 : s < 2 * α + 2) :
    2 < ratioR0 α β 2 s * Real.sqrt (s + 2) := by
  have hα : 0 ≤ α := by linarith
  have h1 : 2 < lemma6LB (β + 3 / 2) := lemma6LB_one_gt_two.trans_le (lemma6LB_mono (by linarith))
  have h2 : lemma6LB (β + 3 / 2) ≤ lemma6F ((α - β - 1) + 2) (β + 3 / 2) :=
    (lemma6F_five_halves_ge_LB (by linarith)).trans (lemma6F_ge_five_halves (by linarith) (by linarith))
  rw [← ratioR0_two_sc_mul_sqrt hβ hsc] at h2
  have h3 : ratioR0 α β 2 (α - β - 1) * Real.sqrt ((α - β - 1) + 2) ≤ ratioR0 α β 2 s * Real.sqrt (s + 2) :=
    mul_le_mul (ratioR0_two_mono_s hα hβ (by linarith) hs1 hs2)
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (ratioR_pos hα (by linarith) (by linarith) hs2 (by omega)).le)
  exact h1.trans_le (h2.trans h3)

/-- Exact closed form for `gSeq s 2 * ratioR α β 2 s` (used for the three low-dimensional spaces). -/
private lemma gSeq_two_mul_ratioR_eq {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s) (hs2 : s < 2 * α + 2) :
    gSeq s 2 * ratioR α β 2 s =
      (8 / (3 * Real.sqrt Real.pi)) * (3 / 2 : ℝ) ^ ((s + 1) / 2) * (Real.pi / 2) ^ (s + 1) *
        (Real.Gamma (α + 1 - s / 2) * Real.Gamma (β + 3) * Real.Gamma (α + β + 9 / 2)) /
        (Real.Gamma (1 + s / 2) * Real.Gamma (α + β + 4 - s / 2) * Real.Gamma (β + 3 / 2) * Real.Gamma (α + 3)) := by
  have hβ' : -1 < β := by linarith
  unfold gSeq
  rw [ratioR_eq_Gamma hα hβ' hs1 hs2 (by omega)]
  push_cast
  have hG2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
  have hG52 : Real.Gamma ((2 : ℝ) + 1 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hG32 : Real.Gamma ((2 : ℝ) - 1 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) - 1 / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hG2, hG52, hG32,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show β + (2 : ℝ) + 1 = β + 3 by ring,
    show α + β + (2 : ℝ) + 5 / 2 = α + β + 9 / 2 by ring,
    show α + β + (2 : ℝ) + 2 - s / 2 = α + β + 4 - s / 2 by ring,
    show α + (2 : ℝ) + 1 = α + 3 by ring]
  set G2s : ℝ := Real.Gamma ((2 : ℝ) + s / 2)
  set G1s : ℝ := Real.Gamma (1 + s / 2)
  set G4s : ℝ := Real.Gamma (α + β + 4 - s / 2)
  set Gb32 : ℝ := Real.Gamma (β + 3 / 2)
  have hG2s_ne : G2s ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : G1s ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : G4s ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma (α + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : Gb32 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp
  ring

/-- Monotonicity of `s ↦ gSeq s 2 * ratioR α β 2 s` on `(-1, min (2α + 2) 4]` via log-convexity of `Γ`. -/
private lemma gSeq_two_mul_ratioR_mono {α β s1 s2 : ℝ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s1) (hs : s1 ≤ s2)
    (hs2 : s2 < 2 * α + 2) (hs2_le4 : s2 ≤ 4) :
    gSeq s1 2 * ratioR α β 2 s1 ≤ gSeq s2 2 * ratioR α β 2 s2 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  · have hpos1 : 0 < gSeq s1 2 * ratioR α β 2 s1 :=
      mul_pos (gSeq_pos hs1 (by omega)) (ratioR_pos hα (by linarith) hs1 (lt_trans hlt hs2) (by omega))
    have hpos2 : 0 < gSeq s2 2 * ratioR α β 2 s2 :=
      mul_pos (gSeq_pos (lt_trans hs1 hlt) (by omega)) (ratioR_pos hα (by linarith) (lt_trans hs1 hlt) hs2 (by omega))
    rw [← Real.log_le_log_iff hpos1 hpos2]
    have hlog_eq : ∀ s : ℝ, -1 < s → s < 2 * α + 2 →
        Real.log (gSeq s 2 * ratioR α β 2 s) =
          Real.log (8 / (3 * Real.sqrt Real.pi)) +
            ((s + 1) / 2) * Real.log (3 * Real.pi ^ 2 / 8) +
            Real.log (Real.Gamma (β + 3)) + Real.log (Real.Gamma (α + β + 9 / 2)) -
            Real.log (Real.Gamma (β + 3 / 2)) - Real.log (Real.Gamma (α + 3)) +
            (Real.log (Real.Gamma (α + 1 - s / 2)) - Real.log (Real.Gamma (α + β + 4 - s / 2))) -
            Real.log (Real.Gamma (1 + s / 2)) := by
      intro s ha1 ha2
      rw [gSeq_two_mul_ratioR_eq hα hβ ha1 ha2]
      have hp0 : 0 < 8 / (3 * Real.sqrt Real.pi) := by positivity
      have hp1 : 0 < (3 / 2 : ℝ) ^ ((s + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      have hp2 : 0 < (Real.pi / 2) ^ (s + 1) := Real.rpow_pos_of_pos (by positivity) _
      have hg1 : 0 < Real.Gamma (α + 1 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg2 : 0 < Real.Gamma (β + 3) := Real.Gamma_pos_of_pos (by linarith)
      have hg3 : 0 < Real.Gamma (α + β + 9 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg4 : 0 < Real.Gamma (1 + s / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg5 : 0 < Real.Gamma (α + β + 4 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg6 : 0 < Real.Gamma (β + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg7 : 0 < Real.Gamma (α + 3) := Real.Gamma_pos_of_pos (by linarith)
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hp2.ne',
        Real.log_mul hp0.ne' hp1.ne',
        Real.log_mul (by positivity) hg3.ne',
        Real.log_mul hg1.ne' hg2.ne',
        Real.log_mul (by positivity) hg7.ne',
        Real.log_mul (by positivity) hg6.ne',
        Real.log_mul hg4.ne' hg5.ne',
        Real.log_rpow (by norm_num), Real.log_rpow (by positivity)]
      have h3pi : Real.log (3 * Real.pi ^ 2 / 8) = Real.log (3 / 2) + 2 * Real.log (Real.pi / 2) := by
        have h1 : 3 * Real.pi ^ 2 / 8 = (3 / 2 : ℝ) * (Real.pi / 2) ^ 2 := by ring
        rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      rw [h3pi]; ring
    rw [hlog_eq s1 hs1 (lt_trans hlt hs2), hlog_eq s2 (lt_trans hs1 hlt) hs2]
    -- Part 1: log Γ(α+1-s/2) - log Γ(α+β+4-s/2) is increasing in s
    have hpart1 : Real.log (Real.Gamma (α + 1 - s1 / 2)) - Real.log (Real.Gamma (α + β + 4 - s1 / 2)) ≤
        Real.log (Real.Gamma (α + 1 - s2 / 2)) - Real.log (Real.Gamma (α + β + 4 - s2 / 2)) := by
      have hm := log_Gamma_add_sub_mono (c := β + 3) (w1 := α + 1 - s2 / 2) (w2 := α + 1 - s1 / 2)
        (by linarith) (by linarith) (by linarith)
      have e1 : α + 1 - s2 / 2 + (β + 3) = α + β + 4 - s2 / 2 := by ring
      have e2 : α + 1 - s1 / 2 + (β + 3) = α + β + 4 - s1 / 2 := by ring
      rw [e1, e2] at hm
      linarith
    -- Part 2: secant slope of log Γ on [1 + s1/2, 1 + s2/2] ⊂ (0, 3] is ≤ log 3
    have hpart2 : Real.log (Real.Gamma (1 + s2 / 2)) - Real.log (Real.Gamma (1 + s1 / 2)) ≤
        ((s2 - s1) / 2) * Real.log 3 := by
      set u1 : ℝ := 1 + s1 / 2
      set u2 : ℝ := 1 + s2 / 2
      have hu1 : 0 < u1 := by dsimp only [u1]; linarith
      have hu12 : u1 < u2 := by dsimp only [u1, u2]; linarith
      have hu23 : u2 ≤ 3 := by dsimp only [u2]; linarith
      have hsec1 := Real.convexOn_log_Gamma.secant_mono_aux2 (x := u1) (y := u2) (z := 4)
        hu1 (by norm_num) hu12 (by linarith)
      have hsec2 := Real.convexOn_log_Gamma.secant_mono_aux3 (x := u1) (y := 3) (z := 4)
        hu1 (by norm_num) (by linarith) (by norm_num)
      have htr := hsec1.trans hsec2
      simp only [Function.comp_apply] at htr
      have hG43 : Real.log (Real.Gamma 4) - Real.log (Real.Gamma 3) = Real.log 3 := by
        rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne']
        ring
      rw [hG43, show (4 : ℝ) - 3 = 1 by norm_num, div_one] at htr
      have hsub : u2 - u1 = (s2 - s1) / 2 := by dsimp only [u1, u2]; ring
      rw [hsub, div_le_iff₀ (by linarith)] at htr
      linarith
    -- Part 3: log 3 < log(3 π² / 8) since π > 3 ⇒ π² > 8
    have hpart3 : Real.log 3 ≤ Real.log (3 * Real.pi ^ 2 / 8) := by
      refine Real.log_le_log (by norm_num) ?_
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hdiff_nn : 0 ≤ (s2 - s1) / 2 := by linarith
    have h3mul := mul_le_mul_of_nonneg_left hpart3 hdiff_nn
    linarith

/-- Low-dim base check 1 (`RP^3`, `α = 1/2, β = -1/2, s_c = 0`): `gSeq 0 2 * R(1/2, -1/2, 2, 0) > 1`. -/
private lemma lowdim_RP3_gt_one : 1 < gSeq 0 2 * ratioR (1 / 2) (-(1 / 2)) 2 0 := by
  rw [gSeq_two_mul_ratioR_eq (by norm_num) le_rfl (by norm_num) (by norm_num)]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]; ring
  have hG72 : Real.Gamma (7 / 2 : ℝ) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG52]; ring
  have hG92 : Real.Gamma (9 / 2 : ℝ) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG72]; ring
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]; norm_num
  have hval : (8 / (3 * Real.sqrt Real.pi)) * (3 / 2 : ℝ) ^ (((0 : ℝ) + 1) / 2) * (Real.pi / 2) ^ ((0 : ℝ) + 1) *
      (Real.Gamma (1 / 2 + 1 - 0 / 2) * Real.Gamma (-(1 / 2) + 3) * Real.Gamma (1 / 2 + -(1 / 2) + 9 / 2)) /
      (Real.Gamma (1 + 0 / 2) * Real.Gamma (1 / 2 + -(1 / 2) + 4 - 0 / 2) *
        Real.Gamma (-(1 / 2) + 3 / 2) * Real.Gamma (1 / 2 + 3)) =
      7 * Real.sqrt 6 * Real.pi * Real.sqrt Real.pi / 48 := by
    have harg : (1 / 2 : ℝ) + 1 - 0 / 2 = 3 / 2 := by norm_num
    have harg2 : -(1 / 2 : ℝ) + 3 = 5 / 2 := by norm_num
    have harg3 : (1 / 2 : ℝ) + -(1 / 2) + 9 / 2 = 9 / 2 := by norm_num
    have harg4 : (1 : ℝ) + 0 / 2 = 1 := by norm_num
    have harg5 : (1 / 2 : ℝ) + -(1 / 2) + 4 - 0 / 2 = 4 := by norm_num
    have harg6 : -(1 / 2 : ℝ) + 3 / 2 = 1 := by norm_num
    have harg7 : (1 / 2 : ℝ) + 3 = 7 / 2 := by norm_num
    have hpow1 : (3 / 2 : ℝ) ^ (((0 : ℝ) + 1) / 2) = Real.sqrt 6 / 2 := by
      rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have hpow2 : (Real.pi / 2) ^ ((0 : ℝ) + 1) = Real.pi / 2 := by rw [zero_add, Real.rpow_one]
    rw [harg, harg2, harg3, harg4, harg5, harg6, harg7, hpow1, hpow2,
      hG32, hG52, hG72, hG92, hG4, Real.Gamma_one]
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
    ring
  rw [hval]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq6 : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqpi : (1.5 : ℝ) < Real.sqrt Real.pi := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have h1 : (6 : ℝ) < Real.sqrt 6 * Real.pi := by nlinarith
  have h2 : (9 : ℝ) < Real.sqrt 6 * Real.pi * Real.sqrt Real.pi := by nlinarith
  nlinarith

/-- Low-dim base check 2 (`CP^2`, `α = 1, β = 0, s_c = 0`): `gSeq 0 2 * R(1, 0, 2, 0) > 1`. -/
private lemma lowdim_CP2_gt_one : 1 < gSeq 0 2 * ratioR 1 0 2 0 := by
  rw [gSeq_two_mul_ratioR_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG112 : Real.Gamma (11 / 2 : ℝ) = (945 / 32 : ℝ) * Real.sqrt Real.pi := by
    rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]
    ring
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]; norm_num
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]; norm_num
  have hG5 : Real.Gamma (5 : ℝ) = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 4]; norm_num
  have hval : (8 / (3 * Real.sqrt Real.pi)) * (3 / 2 : ℝ) ^ (((0 : ℝ) + 1) / 2) * (Real.pi / 2) ^ ((0 : ℝ) + 1) *
      (Real.Gamma (1 + 1 - 0 / 2) * Real.Gamma (0 + 3) * Real.Gamma (1 + 0 + 9 / 2)) /
      (Real.Gamma (1 + 0 / 2) * Real.Gamma (1 + 0 + 4 - 0 / 2) * Real.Gamma (0 + 3 / 2) * Real.Gamma (1 + 3)) =
      35 * Real.sqrt 6 * Real.sqrt Real.pi / 64 := by
    have hpow1 : (3 / 2 : ℝ) ^ (((0 : ℝ) + 1) / 2) = Real.sqrt 6 / 2 := by
      rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have hpow2 : (Real.pi / 2) ^ ((0 : ℝ) + 1) = Real.pi / 2 := by rw [zero_add, Real.rpow_one]
    rw [show (1 : ℝ) + 1 - 0 / 2 = 2 by norm_num, show (0 : ℝ) + 3 = 3 by norm_num,
      show (1 : ℝ) + 0 + 9 / 2 = 11 / 2 by norm_num, show (1 : ℝ) + 0 / 2 = 1 by norm_num,
      show (1 : ℝ) + 0 + 4 - 0 / 2 = 5 by norm_num, show (0 : ℝ) + 3 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) + 3 = 4 by norm_num,
      hpow1, hpow2, Real.Gamma_two, hG3, hG112, Real.Gamma_one, hG5, hG32, hG4]
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      8 / (3 * Real.sqrt Real.pi) * (Real.sqrt 6 / 2) * (Real.pi / 2) * (1 * 2 * (945 / 32 * Real.sqrt Real.pi)) /
          (1 * 24 * (1 / 2 * Real.sqrt Real.pi) * 6)
        = 35 * Real.sqrt 6 / 64 * (Real.pi / Real.sqrt Real.pi) := by field_simp; ring
      _ = 35 * Real.sqrt 6 * Real.sqrt Real.pi / 64 := by rw [Real.div_sqrt]; ring
  rw [hval]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq6 : (2.4 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqpi : (1.7 : ℝ) < Real.sqrt Real.pi := by rw [Real.lt_sqrt (by norm_num)]; linarith
  nlinarith

/-- Low-dim base check 3 (`RP^2`, `α = 0, β = -1/2, s_c = -1/2`): `gSeq (-1/2) 2 * R(0, -1/2, 2, -1/2) > 1`. -/
private lemma lowdim_RP2_gt_one : 1 < gSeq (-(1 / 2)) 2 * ratioR 0 (-(1 / 2)) 2 (-(1 / 2)) := by
  rw [gSeq_two_mul_ratioR_eq le_rfl le_rfl (by norm_num) (by norm_num)]
  have hG54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG154 : Real.Gamma (15 / 4 : ℝ) = (231 / 64 : ℝ) * Real.Gamma (3 / 4) := by
    rw [show (15 / 4 : ℝ) = 11 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]; norm_num
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]; norm_num
  have hrefl : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h1 := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4) = Real.pi / 4 by ring,
      Real.sin_pi_div_four] at h1
    rw [h1]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp
    exact hsq22.symm
  have hG34_le : Real.Gamma (3 / 4 : ℝ) ≤ 4 / 3 := by
    have hw := wendel_upper (w := 1) (θ := 3 / 4) zero_lt_one (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 3 / 4 = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.one_rpow, Real.Gamma_one, one_mul] at hw
    linarith
  have hG34_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG14_eq : Real.Gamma (1 / 4 : ℝ) = Real.pi * Real.sqrt 2 / Real.Gamma (3 / 4) :=
    eq_div_of_mul_eq hG34_pos.ne' hrefl
  have hval : (8 / (3 * Real.sqrt Real.pi)) * (3 / 2 : ℝ) ^ ((-(1 / 2 : ℝ) + 1) / 2) *
      (Real.pi / 2) ^ (-(1 / 2 : ℝ) + 1) *
      (Real.Gamma (0 + 1 - -(1 / 2) / 2) * Real.Gamma (-(1 / 2) + 3) * Real.Gamma (0 + -(1 / 2) + 9 / 2)) /
      (Real.Gamma (1 + -(1 / 2) / 2) * Real.Gamma (0 + -(1 / 2) + 4 - -(1 / 2) / 2) *
        Real.Gamma (-(1 / 2) + 3 / 2) * Real.Gamma (0 + 3)) =
      (32 / 77 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi * Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 3 := by
    rw [show (-(1 / 2 : ℝ) + 1) / 2 = 1 / 4 by norm_num,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (0 : ℝ) + 1 - -(1 / 2) / 2 = 5 / 4 by norm_num,
      show -(1 / 2 : ℝ) + 3 = 5 / 2 by norm_num,
      show (0 : ℝ) + -(1 / 2) + 9 / 2 = 4 by norm_num,
      show (1 : ℝ) + -(1 / 2) / 2 = 3 / 4 by norm_num,
      show (0 : ℝ) + -(1 / 2) + 4 - -(1 / 2) / 2 = 15 / 4 by norm_num,
      show -(1 / 2 : ℝ) + 3 / 2 = 1 by norm_num,
      show (0 : ℝ) + 3 = 3 by norm_num,
      hG54, hG154, hG52, hG4, hG3, Real.Gamma_one, hG14_eq,
      ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
    have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hG34_pos.ne']
    ring
  rw [hval]
  have hcube : Real.Gamma (3 / 4 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hG34_pos.le hG34_le 3
  have hge : (27 / 154 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi * Real.sqrt Real.pi ≤
      (32 / 77 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi * Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 3 := by
    have heq : (27 / 154 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi * Real.sqrt Real.pi =
        (32 / 77 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi * Real.sqrt Real.pi / (4 / 3 : ℝ) ^ 3 := by ring
    rw [heq]
    refine div_le_div_of_nonneg_left (by positivity) (pow_pos hG34_pos 3) hcube
  refine lt_of_lt_of_le ?_ hge
  -- Check 4th power: ((27/154) * (3/2)^(1/4) * π * √π)^4 = (27/154)^4 * (3/2) * π^6 > 1 using π > 3
  have h4 : (1 : ℝ) ^ 4 < ((27 / 154 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi * Real.sqrt Real.pi) ^ 4 := by
    rw [one_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
      show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi6 : (3 : ℝ) ^ 6 < Real.pi ^ 4 * Real.pi ^ 2 := by
      have : Real.pi ^ 4 * Real.pi ^ 2 = Real.pi ^ 6 := by ring
      rw [this]
      exact pow_lt_pow_left₀ hpi3 (by norm_num) (by norm_num)
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4

/-- Main Theorem Part 2 (Sufficiency and Strict Positivity):
For every real pair `(α, β)` satisfying either `(α, β) ∈ {(0, -1/2), (1/2, -1/2), (1, 0)}`
or `β ≥ -1/2 ∧ α - β - 1 ≥ 1/2`, every `s ∈ [α - β - 1, 2α + 2)`, and every `n ≥ 1`,
`jacobiCoeff α β n (rieszKernel s) > 0`. -/
theorem suff_coeff_pos {α β s : ℝ} {n : ℕ}
    (hparam : (α = 0 ∧ β = -(1 / 2 : ℝ)) ∨ (α = 1 / 2 ∧ β = -(1 / 2 : ℝ)) ∨ (α = 1 ∧ β = 0) ∨
      (-(1 / 2 : ℝ) ≤ β ∧ (1 / 2 : ℝ) ≤ α - β - 1))
    (hs1 : α - β - 1 ≤ s) (hs2 : s < 2 * α + 2) (hn : 1 ≤ n) :
    0 < jacobiCoeff α β n (rieszKernel s) := by
  have hα : 0 ≤ α := by rcases hparam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;> linarith
  have hβ : -(1 / 2 : ℝ) ≤ β := by rcases hparam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;> linarith
  have hsc : -(1 / 2 : ℝ) ≤ α - β - 1 := by rcases hparam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;> linarith
  have hα' : -1 < α := by linarith
  have hβ' : -1 < β := by linarith
  have hs1' : -1 < s := by linarith
  rcases Nat.even_or_odd n with heven | hodd
  · -- Even n ≥ 2
    have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := heven; omega
    obtain ⟨hA_summ, hB_summ, hdecomp⟩ := jacobiCoeff_riesz_eq_sub_tsum hα hβ' hs1' hs2 hn
    rw [hdecomp, heven.neg_one_pow, one_mul, sub_pos]
    have hchi_hs := hasSum_chi_mul_jacobiCoeff_cos_pow hα hβ' hs1' hs2 hn
    have hbin_hs := hasSum_binomHalf_mul_jacobiCoeff_sin_pow hα' hβ' hn
    have hcos_pos : 0 < |jacobiCoeff α β n Real.cos| := by
      rw [jacobiCoeff_cos_abs hα' hβ' hn]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h1 : 0 < Real.Gamma (α + n + 1) := Real.Gamma_pos_of_pos (by linarith)
      have h2 : 0 < Real.Gamma (β + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h3 : 0 < Real.Gamma ((n : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h4 : 0 < Real.Gamma (α + β + n + 5 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hpi := Real.pi_pos
      positivity
    have hB_le : ∑' ℓ : ℕ, B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| ≤
        kappaVal s * |jacobiCoeff α β n Real.cos| := by
      rw [← hbin_hs.tsum_eq, ← tsum_mul_left]
      refine hB_summ.tsum_le_tsum (fun ℓ => ?_) (hbin_hs.summable.mul_left (kappaVal s))
      calc
        B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|
          ≤ (kappaVal s * binomHalfAbs (ℓ + 1)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| :=
            mul_le_mul_of_nonneg_right (B_coeff_le hs1' (Nat.succ_pos ℓ)) (abs_nonneg _)
        _ = kappaVal s * (binomHalfAbs (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|) := by ring
    have hch_eq : jacobiCoeff α β n (chordalKernel s) = ratioR α β n s * (kappaVal s * |jacobiCoeff α β n Real.cos|) := by
      unfold ratioR
      exact (div_mul_cancel₀ _ (mul_pos kappaVal_pos hcos_pos).ne').symm
    rcases hparam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hβge, hscge⟩
    · -- Low-dim RP^2: (0, -1/2)
      have hA_ge : gSeq s 2 * jacobiCoeff 0 (-(1 / 2)) n (chordalKernel s) ≤
          ∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff 0 (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
        rw [← hchi_hs.tsum_eq, ← tsum_mul_left]
        refine (hchi_hs.summable.mul_left (gSeq s 2)).tsum_le_tsum (fun ℓ => ?_) hA_summ
        by_cases h : n ≤ ℓ + 1
        · have hcpos := (jacobiCoeff_cos_pow_pos hα' hβ' h).le
          have hgm := gSeq_mono hs1' (by omega : 1 ≤ 2) (by omega : 2 ≤ ℓ + 1)
          have hAge := A_coeff_ge_g hs1' (Nat.succ_pos ℓ)
          calc
            gSeq s 2 * (chiCoeff s (ℓ + 1) * jacobiCoeff 0 (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))))
              = (gSeq s 2 * chiCoeff s (ℓ + 1)) * jacobiCoeff 0 (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by ring
            _ ≤ (gSeq s (ℓ + 1) * chiCoeff s (ℓ + 1)) * jacobiCoeff 0 (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgm (chiCoeff_pos hs1' (Nat.succ_pos ℓ)).le) hcpos
            _ ≤ A_coeff s (ℓ + 1) * jacobiCoeff 0 (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right hAge hcpos
        · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ' (not_le.mp h), mul_zero, mul_zero, mul_zero]
      have hgt1 : 1 < gSeq s 2 * ratioR 0 (-(1 / 2)) n s := by
        have h1 := lowdim_RP2_gt_one.trans_le (gSeq_two_mul_ratioR_mono le_rfl le_rfl (by norm_num) (by linarith) hs2 (by linarith))
        exact h1.trans_le (mul_le_mul_of_nonneg_left (ratioR_mono le_rfl le_rfl (by norm_num) hs1 hs2 (by omega) hn2) (gSeq_pos hs1' (by omega)).le)
      have hlt : kappaVal s * |jacobiCoeff 0 (-(1 / 2)) n Real.cos| <
          gSeq s 2 * jacobiCoeff 0 (-(1 / 2)) n (chordalKernel s) := by
        rw [hch_eq, ← mul_assoc]
        exact lt_mul_of_one_lt_left (mul_pos kappaVal_pos hcos_pos) hgt1
      exact hB_le.trans_lt (hlt.trans_le hA_ge)
    · -- Low-dim RP^3: (1/2, -1/2)
      have hA_ge : gSeq s 2 * jacobiCoeff (1 / 2) (-(1 / 2)) n (chordalKernel s) ≤
          ∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff (1 / 2) (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
        rw [← hchi_hs.tsum_eq, ← tsum_mul_left]
        refine (hchi_hs.summable.mul_left (gSeq s 2)).tsum_le_tsum (fun ℓ => ?_) hA_summ
        by_cases h : n ≤ ℓ + 1
        · have hcpos := (jacobiCoeff_cos_pow_pos hα' hβ' h).le
          have hgm := gSeq_mono hs1' (by omega : 1 ≤ 2) (by omega : 2 ≤ ℓ + 1)
          have hAge := A_coeff_ge_g hs1' (Nat.succ_pos ℓ)
          calc
            gSeq s 2 * (chiCoeff s (ℓ + 1) * jacobiCoeff (1 / 2) (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))))
              = (gSeq s 2 * chiCoeff s (ℓ + 1)) * jacobiCoeff (1 / 2) (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by ring
            _ ≤ (gSeq s (ℓ + 1) * chiCoeff s (ℓ + 1)) * jacobiCoeff (1 / 2) (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgm (chiCoeff_pos hs1' (Nat.succ_pos ℓ)).le) hcpos
            _ ≤ A_coeff s (ℓ + 1) * jacobiCoeff (1 / 2) (-(1 / 2)) n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right hAge hcpos
        · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ' (not_le.mp h), mul_zero, mul_zero, mul_zero]
      have hgt1 : 1 < gSeq s 2 * ratioR (1 / 2) (-(1 / 2)) n s := by
        have h1 := lowdim_RP3_gt_one.trans_le (gSeq_two_mul_ratioR_mono (by norm_num) le_rfl (by norm_num) (by linarith) hs2 (by linarith))
        exact h1.trans_le (mul_le_mul_of_nonneg_left (ratioR_mono (by norm_num) le_rfl (by norm_num) hs1 hs2 (by omega) hn2) (gSeq_pos hs1' (by omega)).le)
      have hlt : kappaVal s * |jacobiCoeff (1 / 2) (-(1 / 2)) n Real.cos| <
          gSeq s 2 * jacobiCoeff (1 / 2) (-(1 / 2)) n (chordalKernel s) := by
        rw [hch_eq, ← mul_assoc]
        exact lt_mul_of_one_lt_left (mul_pos kappaVal_pos hcos_pos) hgt1
      exact hB_le.trans_lt (hlt.trans_le hA_ge)
    · -- Low-dim CP^2: (1, 0)
      have hA_ge : gSeq s 2 * jacobiCoeff 1 0 n (chordalKernel s) ≤
          ∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff 1 0 n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
        rw [← hchi_hs.tsum_eq, ← tsum_mul_left]
        refine (hchi_hs.summable.mul_left (gSeq s 2)).tsum_le_tsum (fun ℓ => ?_) hA_summ
        by_cases h : n ≤ ℓ + 1
        · have hcpos := (jacobiCoeff_cos_pow_pos hα' hβ' h).le
          have hgm := gSeq_mono hs1' (by omega : 1 ≤ 2) (by omega : 2 ≤ ℓ + 1)
          have hAge := A_coeff_ge_g hs1' (Nat.succ_pos ℓ)
          calc
            gSeq s 2 * (chiCoeff s (ℓ + 1) * jacobiCoeff 1 0 n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))))
              = (gSeq s 2 * chiCoeff s (ℓ + 1)) * jacobiCoeff 1 0 n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by ring
            _ ≤ (gSeq s (ℓ + 1) * chiCoeff s (ℓ + 1)) * jacobiCoeff 1 0 n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgm (chiCoeff_pos hs1' (Nat.succ_pos ℓ)).le) hcpos
            _ ≤ A_coeff s (ℓ + 1) * jacobiCoeff 1 0 n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right hAge hcpos
        · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ' (not_le.mp h), mul_zero, mul_zero, mul_zero]
      have hgt1 : 1 < gSeq s 2 * ratioR 1 0 n s := by
        have h1 := lowdim_CP2_gt_one.trans_le (gSeq_two_mul_ratioR_mono (by norm_num) (by norm_num) (by norm_num) (by linarith) hs2 (by linarith))
        exact h1.trans_le (mul_le_mul_of_nonneg_left (ratioR_mono (by norm_num) (by norm_num) (by norm_num) hs1 hs2 (by omega) hn2) (gSeq_pos hs1' (by omega)).le)
      have hlt : kappaVal s * |jacobiCoeff 1 0 n Real.cos| <
          gSeq s 2 * jacobiCoeff 1 0 n (chordalKernel s) := by
        rw [hch_eq, ← mul_assoc]
        exact lt_mul_of_one_lt_left (mul_pos kappaVal_pos hcos_pos) hgt1
      exact hB_le.trans_lt (hlt.trans_le hA_ge)
    · -- General regime: β ≥ -1/2, s_c = α - β - 1 ≥ 1/2
      have hs_half : 1 / 2 ≤ s := hscge.trans hs1
      have hs_pos : 0 < s := by linarith
      set C : ℝ := (2 / Real.pi) ^ s * ((1 / 2 : ℝ) * Real.sqrt (s + 2))
      have hA_ge : C * jacobiCoeff α β n (chordalKernel s) ≤
          ∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by
        rw [← hchi_hs.tsum_eq, ← tsum_mul_left]
        refine (hchi_hs.summable.mul_left C).tsum_le_tsum (fun ℓ => ?_) hA_summ
        by_cases h : n ≤ ℓ + 1
        · have hcpos := (jacobiCoeff_cos_pow_pos hα' hβ' h).le
          have h5 := (lemma5_universal hs_half (by omega : 2 ≤ ℓ + 1)).le
          have hC_le : C ≤ max (gSeq s (ℓ + 1)) (hSeq s (ℓ + 1)) := by
            have hmul := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi) s)
            have hcancel : (2 / Real.pi) ^ s * (Real.pi / 2) ^ s = 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              have : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
              rw [this, Real.one_rpow]
            dsimp only [C]
            calc
              (2 / Real.pi) ^ s * ((1 / 2 : ℝ) * Real.sqrt (s + 2))
                ≤ (2 / Real.pi) ^ s * ((Real.pi / 2) ^ s * max (gSeq s (ℓ + 1)) (hSeq s (ℓ + 1))) := hmul
              _ = ((2 / Real.pi) ^ s * (Real.pi / 2) ^ s) * max (gSeq s (ℓ + 1)) (hSeq s (ℓ + 1)) := by ring
              _ = max (gSeq s (ℓ + 1)) (hSeq s (ℓ + 1)) := by rw [hcancel, one_mul]
          have hAge : max (gSeq s (ℓ + 1)) (hSeq s (ℓ + 1)) * chiCoeff s (ℓ + 1) ≤ A_coeff s (ℓ + 1) := by
            rw [max_mul_of_nonneg _ _ (chiCoeff_pos hs1' (Nat.succ_pos ℓ)).le]
            exact max_le (A_coeff_ge_g hs1' (Nat.succ_pos ℓ)) (A_coeff_ge_h hs_pos (Nat.succ_pos ℓ))
          calc
            C * (chiCoeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))))
              = (C * chiCoeff s (ℓ + 1)) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) := by ring
            _ ≤ (max (gSeq s (ℓ + 1)) (hSeq s (ℓ + 1)) * chiCoeff s (ℓ + 1)) *
                  jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (chiCoeff_pos hs1' (Nat.succ_pos ℓ)).le) hcpos
            _ ≤ A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
                mul_le_mul_of_nonneg_right hAge hcpos
        · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ' (not_le.mp h), mul_zero, mul_zero, mul_zero]
      have hgt1 : 1 < C * ratioR α β n s := by
        have h6 := lemma6_universal hβge hscge hs1 hs2
        have hR0_mono : ratioR0 α β 2 s ≤ ratioR0 α β n s := by
          unfold ratioR0
          exact mul_le_mul_of_nonneg_left (ratioR_mono hα hβge hsc hs1 hs2 (by omega) hn2)
            (Real.rpow_nonneg (by positivity) _)
        have hprod : 2 < ratioR0 α β n s * Real.sqrt (s + 2) :=
          h6.trans_le (mul_le_mul_of_nonneg_right hR0_mono (Real.sqrt_nonneg _))
        have heq : C * ratioR α β n s = (1 / 2 : ℝ) * (ratioR0 α β n s * Real.sqrt (s + 2)) := by
          dsimp only [C, ratioR0]; ring
        rw [heq]; linarith
      have hlt : kappaVal s * |jacobiCoeff α β n Real.cos| < C * jacobiCoeff α β n (chordalKernel s) := by
        rw [hch_eq, ← mul_assoc]
        exact lt_mul_of_one_lt_left (mul_pos kappaVal_pos hcos_pos) hgt1
      exact hB_le.trans_lt (hlt.trans_le hA_ge)
  · -- Odd n ≥ 1: unconditional positivity!
    exact odd_coeff_pos hα hβ hs1' hs2 hodd

/-! ### Section 7: Lemma 7(c), Necessity (`nec_coeff_neg`), Compact Projective Spaces, and Table 1 -/

/-- Lemma 7(c): For `α ≥ 0`, `β ≥ -1/2`, and `s ∈ (-1, α - β - 1)`, `ratioR α β n s → 0` as `n → ∞`. -/
private lemma ratioR_tendsto_zero {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s) (hs2 : s < α - β - 1) :
    Tendsto (fun n : ℕ => ratioR α β n s) atTop (𝓝 0) := by
  have hβ' : -1 < β := by linarith
  have hs_lt_D : s < 2 * α + 2 := by linarith
  set δ : ℝ := (α - β - 1) - s with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  -- Choose n1 ≥ 2 large enough that for all k ≥ n1, R(k+1)/R(k) ≤ 1 - δ/(2k) ≤ exp(-δ/(2k))
  let B1 : ℝ := |δ * (2 * α + β + 5 / 2 - s / 2) / 2| + |δ * (α + β + 2)|
  let B0 : ℝ := |δ * ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2) / 2| +
    |(2 * β + 3) * (α - β) * (α + β + 3) / 4| +
    |δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4| +
    |δ * (α + β + 2 - s / 2) * (α + 1) / 4|
  obtain ⟨n1, hn1_gt⟩ := exists_nat_gt (max 2 (2 * (B1 + B0 + 1) / δ))
  have hn1_2 : 2 ≤ n1 := by
    have : (2 : ℝ) < (n1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn1_gt
    exact_mod_cast this.le
  have hstep_le : ∀ k : ℕ, n1 ≤ k →
      ratioR α β (k + 1) s ≤ ratioR α β k s * Real.exp (-(δ / (2 * (k : ℝ)))) := by
    intro k hk
    have hk2 : 2 ≤ k := hn1_2.trans hk
    have hk1 : 1 ≤ k := by omega
    have hk' : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_big : 2 * (B1 + B0 + 1) / δ < (k : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hn1_gt).trans_le (Nat.cast_le.mpr hk)
    have hδk : 2 * (B1 + B0 + 1) < δ * (k : ℝ) := by
      rw [mul_comm δ]; exact (div_lt_iff₀ hδ).mp hk_big
    have hrpos := ratioR_pos hα hβ' hs1 hs_lt_D hk1
    rw [← div_le_iff₀' hrpos, ratioR_step hα hβ' hs1 hs_lt_D hk1]
    have hden_pos : 0 < ((k : ℝ) + α + β + 2 - s / 2) * ((k : ℝ) + α + 1) * ((k : ℝ) - 1 / 2) := by
      have h1 : 0 < (k : ℝ) + α + β + 2 - s / 2 := by linarith
      have h2 : 0 < (k : ℝ) + α + 1 := by linarith
      have h3 : 0 < (k : ℝ) - 1 / 2 := by linarith
      positivity
    refine le_trans ?_ (Real.add_one_le_exp (-(δ / (2 * (k : ℝ)))))
    rw [show -(δ / (2 * (k : ℝ))) + 1 = 1 - δ / (2 * (k : ℝ)) by ring, div_le_iff₀ hden_pos]
    set Np : ℝ := ((k : ℝ) + β + 1) * ((k : ℝ) + s / 2) * ((k : ℝ) + α + β + 5 / 2)
    set Dp : ℝ := ((k : ℝ) + α + β + 2 - s / 2) * ((k : ℝ) + α + 1) * ((k : ℝ) - 1 / 2)
    -- Suffices (δ / (2k)) * Dp ≤ Dp - Np, i.e., δ * Dp ≤ 2k * (Dp - Np)
    suffices hmul : δ * Dp ≤ 2 * (k : ℝ) * (Dp - Np) by
      have h1 : (δ / (2 * (k : ℝ))) * Dp ≤ Dp - Np := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith only [hmul]
      linarith only [h1]
    have hDp_exp : Dp = (k : ℝ) ^ 3 + (2 * α + β + 5 / 2 - s / 2) * (k : ℝ) ^ 2 +
        ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2) * (k : ℝ) -
        (α + β + 2 - s / 2) * (α + 1) / 2 := by dsimp only [Dp]; ring
    have hdiff_exp : Dp - Np =
        δ * (k : ℝ) ^ 2 + δ * (α + β + 2) * (k : ℝ) +
          δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4 -
          (2 * β + 3) * (α - β) * (α + β + 3) / 4 := by
      dsimp only [Dp, Np]; rw [hδ_def]; ring
    have hgap : 2 * (k : ℝ) * (Dp - Np) - δ * Dp =
        δ * (k : ℝ) ^ 3 +
          (2 * δ * (α + β + 2) - δ * (2 * α + β + 5 / 2 - s / 2)) * (k : ℝ) ^ 2 +
          (2 * (δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4 -
            (2 * β + 3) * (α - β) * (α + β + 3) / 4) -
            δ * ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2)) * (k : ℝ) +
          δ * (α + β + 2 - s / 2) * (α + 1) / 2 := by
      rw [hdiff_exp, hDp_exp]; ring
    have hcoeff2 : -(2 * B1) ≤ 2 * δ * (α + β + 2) - δ * (2 * α + β + 5 / 2 - s / 2) := by
      have ha2 := neg_abs_le (δ * (α + β + 2))
      have ha5 := le_abs_self (δ * (2 * α + β + 5 / 2 - s / 2) / 2)
      dsimp only [B1]; linarith only [ha2, ha5]
    have hcoeff1 : -(2 * B0) ≤
        2 * (δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4 -
          (2 * β + 3) * (α - β) * (α + β + 3) / 4) -
          δ * ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2) := by
      have ha1 := neg_abs_le (δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4)
      have ha2 := le_abs_self ((2 * β + 3) * (α - β) * (α + β + 3) / 4)
      have ha3 := le_abs_self (δ * ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2) / 2)
      have ha4 := abs_nonneg (δ * (α + β + 2 - s / 2) * (α + 1) / 4)
      dsimp only [B0]; linarith only [ha1, ha2, ha3, ha4]
    have hcoeff0 : -(2 * B0) ≤ δ * (α + β + 2 - s / 2) * (α + 1) / 2 := by
      have ha1 := neg_abs_le (δ * (α + β + 2 - s / 2) * (α + 1) / 4)
      have ha2 := abs_nonneg (δ * ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2) / 2)
      have ha3 := abs_nonneg ((2 * β + 3) * (α - β) * (α + β + 3) / 4)
      have ha4 := abs_nonneg (δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4)
      dsimp only [B0]; linarith only [ha1, ha2, ha3, ha4]
    have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
    have hgap_nn : 0 ≤ 2 * (k : ℝ) * (Dp - Np) - δ * Dp := by
      rw [hgap]
      have h1 : -(2 * B1) * (k : ℝ) ^ 2 ≤ (2 * δ * (α + β + 2) - δ * (2 * α + β + 5 / 2 - s / 2)) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg _)
      have h2 : -(2 * B0) * (k : ℝ) ≤
          (2 * (δ * (α * (2 * β + 1) + (2 * β + 1) * (β + 3) + 1) / 4 -
            (2 * β + 3) * (α - β) * (α + β + 3) / 4) -
            δ * ((α + β + 2 - s / 2) * (α + 1) - (α + β + 2 - s / 2) / 2 - (α + 1) / 2)) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff1 hkpos.le
      have h3 : (2 * B1) * (k : ℝ) ^ 2 + (2 * B0) * (k : ℝ) + 2 * B0 ≤ δ * (k : ℝ) ^ 3 := by
        have hk_sq : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by nlinarith only [hk']
        have hB0_le : (2 * B0) * (k : ℝ) + 2 * B0 ≤ (2 * B0) * (k : ℝ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hk_sq (by linarith only [hB0_nn] : 0 ≤ 2 * B0)
          linarith only [hm]
        have hlt : 2 * (B1 + B0 + 1) * (k : ℝ) ^ 2 < δ * (k : ℝ) ^ 3 := by
          have hm := mul_lt_mul_of_pos_right hδk (sq_pos_of_pos hkpos)
          have heq : δ * (k : ℝ) * (k : ℝ) ^ 2 = δ * (k : ℝ) ^ 3 := by ring
          linarith only [hm, heq]
        have hsq_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        linarith only [hB0_le, hlt, hsq_nn]
      linarith only [h1, h2, hcoeff0, h3]
    linarith only [hgap_nn]
  -- Telescope: ratioR α β (n1 + m) s ≤ ratioR α β n1 s * exp(-(δ/2) * ∑_{j<m} 1/(n1 + j))
  have htele : ∀ m : ℕ, ratioR α β (n1 + m) s ≤
      ratioR α β n1 s * Real.exp (-(δ / 2) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((n1 + j : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      have hs1' := hstep_le (n1 + m) (Nat.le_add_right n1 m)
      have hmul := mul_le_mul_of_nonneg_right ih (Real.exp_pos (-(δ / (2 * ((n1 + m : ℕ) : ℝ))))).le
      refine hs1'.trans (hmul.trans_eq ?_)
      congr 2; ring
  -- Harmonic tail diverges to +∞
  have hharm : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, (1 : ℝ) / ((n1 + j : ℕ) : ℝ)) atTop atTop := by
    have hdiv := tendsto_sum_range_one_div_nat_succ_atTop
    have hshift0 : Tendsto (fun m : ℕ => (∑ i ∈ Finset.range (m + n1), (1 : ℝ) / ((i : ℝ) + 1)) +
        (-(∑ i ∈ Finset.range n1, (1 : ℝ) / ((i : ℝ) + 1)))) atTop atTop :=
      (hdiv.comp (tendsto_add_atTop_nat n1)).atTop_add tendsto_const_nhds
    have hshift : Tendsto (fun m : ℕ => (∑ i ∈ Finset.range (n1 + m), (1 : ℝ) / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range n1, (1 : ℝ) / ((i : ℝ) + 1)) atTop atTop :=
      hshift0.congr fun m => by rw [add_comm m n1, sub_eq_add_neg]
    refine tendsto_atTop_mono (fun m => ?_) hshift
    rw [Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos : (0 : ℝ) < ((n1 + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact one_div_le_one_div_of_le hpos (by push_cast; linarith)
  have hexp_zero : Tendsto (fun m : ℕ => ratioR α β n1 s *
      Real.exp (-(δ / 2) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((n1 + j : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m : ℕ => -(δ / 2) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((n1 + j : ℕ) : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hharm
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul (ratioR α β n1 s)
  -- Conclude for original index n via tendsto_add_atTop_iff_nat
  rw [← tendsto_add_atTop_iff_nat n1]
  have htele' : ∀ m : ℕ, ratioR α β (m + n1) s ≤
      ratioR α β n1 s * Real.exp (-(δ / 2) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((n1 + j : ℕ) : ℝ)) :=
    fun m => by rw [add_comm m n1]; exact htele m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero (fun m => ?_) htele'
  exact (ratioR_pos hα hβ' hs1 hs_lt_D (by omega)).le

/-- Main Theorem Part 3 (Necessity):
For all real `α ≥ 0`, `β ≥ -1/2`, and every `s ∈ (-1, α - β - 1)`,
there exists `N₀ : ℕ` such that for all even `n ≥ N₀`, `jacobiCoeff α β n (rieszKernel s) < 0`. -/
theorem nec_coeff_neg {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hs1 : -1 < s) (hs2 : s < α - β - 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → jacobiCoeff α β n (rieszKernel s) < 0 := by
  have hα' : -1 < α := by linarith
  have hβ' : -1 < β := by linarith
  have hs_lt_D : s < 2 * α + 2 := by linarith
  obtain ⟨K, hKpos, hK⟩ := exists_A_coeff_le hs1
  obtain ⟨nB, hnB_gt⟩ := exists_nat_gt (max 2 (2 * (s + 1) * (s + 2) / Real.pi ^ 2 + 1))
  have hnB2 : 2 ≤ nB := by
    have : (2 : ℝ) < (nB : ℝ) := lt_of_le_of_lt (le_max_left _ _) hnB_gt
    exact_mod_cast this.le
  have hlim := ratioR_tendsto_zero hα hβ hs1 hs2
  have hev := (tendsto_order.mp hlim).2 (1 / (4 * K)) (by positivity)
  rw [eventually_atTop] at hev
  obtain ⟨nR, hnR⟩ := hev
  refine ⟨max nB nR, fun n hn heven => ?_⟩
  have hnB : nB ≤ n := (le_max_left _ _).trans hn
  have hnR' : nR ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hnB2.trans hnB
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hA_summ, hB_summ, hdecomp⟩ := jacobiCoeff_riesz_eq_sub_tsum hα hβ' hs1 hs_lt_D hn1
  rw [hdecomp, heven.neg_one_pow, one_mul, sub_neg]
  have hchi_hs := hasSum_chi_mul_jacobiCoeff_cos_pow hα hβ' hs1 hs_lt_D hn1
  have hbin_hs := hasSum_binomHalf_mul_jacobiCoeff_sin_pow hα' hβ' hn1
  have hcos_pos : 0 < |jacobiCoeff α β n Real.cos| := by
    rw [jacobiCoeff_cos_abs hα' hβ' hn1]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have h1 : 0 < Real.Gamma (α + n + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (β + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma ((n : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h4 : 0 < Real.Gamma (α + β + n + 5 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpi := Real.pi_pos
    positivity
  have hA_le : ∑' ℓ : ℕ, A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) ≤
      K * jacobiCoeff α β n (chordalKernel s) := by
    rw [← hchi_hs.tsum_eq, ← tsum_mul_left]
    refine hA_summ.tsum_le_tsum (fun ℓ => ?_) (hchi_hs.summable.mul_left K)
    by_cases h : n ≤ ℓ + 1
    · have hcpos := (jacobiCoeff_cos_pow_pos hα' hβ' h).le
      calc
        A_coeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))
          ≤ (K * chiCoeff s (ℓ + 1)) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1))) :=
            mul_le_mul_of_nonneg_right (hK (ℓ + 1) (Nat.succ_pos ℓ)) hcpos
        _ = K * (chiCoeff s (ℓ + 1) * jacobiCoeff α β n (fun θ => Real.cos θ ^ (2 * (ℓ + 1)))) := by ring
    · rw [jacobiCoeff_cos_pow_eq_zero hα' hβ' (not_le.mp h), mul_zero, mul_zero, mul_zero]
  have hB_ge : ((1 / 4 : ℝ) * kappaVal s) * |jacobiCoeff α β n Real.cos| ≤
      ∑' ℓ : ℕ, B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by
    rw [← hbin_hs.tsum_eq, ← tsum_mul_left]
    refine (hbin_hs.summable.mul_left ((1 / 4 : ℝ) * kappaVal s)).tsum_le_tsum (fun ℓ => ?_) hB_summ
    by_cases h : n ≤ ℓ + 1
    · have hℓ2 : 2 ≤ ℓ + 1 := hn2.trans h
      have hℓs : 2 * (s + 1) * (s + 2) / Real.pi ^ 2 + 1 ≤ ((ℓ + 1 : ℕ) : ℝ) := by
        have h1 : 2 * (s + 1) * (s + 2) / Real.pi ^ 2 + 1 < (nB : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hnB_gt
        have h2 : (nB : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hnB.trans h)
        linarith
      have hBge := B_coeff_ge hs1 hℓ2 hℓs
      calc
        1 / 4 * kappaVal s * (binomHalfAbs (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))|)
          = (1 / 4 * kappaVal s * binomHalfAbs (ℓ + 1)) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| := by ring
        _ ≤ B_coeff s (ℓ + 1) * |jacobiCoeff α β n (fun θ => Real.sin θ ^ (2 * (ℓ + 1)))| :=
            mul_le_mul_of_nonneg_right hBge (abs_nonneg _)
    · rw [jacobiCoeff_sin_pow_eq_zero hα' hβ' (not_le.mp h), abs_zero, mul_zero, mul_zero, mul_zero]
  have hch_eq : jacobiCoeff α β n (chordalKernel s) = ratioR α β n s * (kappaVal s * |jacobiCoeff α β n Real.cos|) := by
    unfold ratioR
    exact (div_mul_cancel₀ _ (mul_pos kappaVal_pos hcos_pos).ne').symm
  have hKR_lt : K * ratioR α β n s < 1 / 4 := by
    have hlt := hnR n hnR'
    have hm := mul_lt_mul_of_pos_left hlt hKpos
    rwa [show K * (1 / (4 * K)) = 1 / 4 by field_simp [hKpos.ne']] at hm
  have hmid : K * jacobiCoeff α β n (chordalKernel s) <
      ((1 / 4 : ℝ) * kappaVal s) * |jacobiCoeff α β n Real.cos| := by
    rw [hch_eq, ← mul_assoc, mul_assoc (1 / 4 : ℝ)]
    exact mul_lt_mul_of_pos_right hKR_lt (mul_pos kappaVal_pos hcos_pos)
  exact hA_le.trans_lt (hmid.trans_le hB_ge)

/-- Unified Main Theorem for all compact projective spaces `FP^d`:
1. Unconditional odd-degree positivity on `(-1, D)`.
2. Strict positivity of `c_n(α, β, K_s)` for all `s ∈ [s_c, D)` and all `n ≥ 1`.
3. Eventually negative even-degree coefficients for every `s ∈ (-1, s_c)`. -/
theorem projective_riesz_phase_transition (X : ProjSpace) :
    (∀ s : ℝ, -1 < s → s < (X.realDim : ℝ) → ∀ n : ℕ, Odd n →
      0 < jacobiCoeff X.alpha X.beta n (rieszKernel s)) ∧
    (∀ s : ℝ, X.sc ≤ s → s < (X.realDim : ℝ) → ∀ n : ℕ, 1 ≤ n →
      0 < jacobiCoeff X.alpha X.beta n (rieszKernel s)) ∧
    (∀ s : ℝ, -1 < s → s < X.sc →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
        jacobiCoeff X.alpha X.beta n (rieszKernel s) < 0) := by
  have hparam : (X.alpha = 0 ∧ X.beta = -(1 / 2 : ℝ)) ∨
      (X.alpha = 1 / 2 ∧ X.beta = -(1 / 2 : ℝ)) ∨
      (X.alpha = 1 ∧ X.beta = 0) ∨
      (-(1 / 2 : ℝ) ≤ X.beta ∧ (1 / 2 : ℝ) ≤ X.alpha - X.beta - 1) := by
    cases X with
    | RP d hd =>
      by_cases hd2 : d = 2
      · subst hd2; left
        unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
        norm_num
      · by_cases hd3 : d = 3
        · subst hd3; right; left
          unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
          norm_num
        · right; right; right
          have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
          unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
          push_cast; constructor <;> linarith
    | CP d hd =>
      by_cases hd2 : d = 2
      · subst hd2; right; right; left
        unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
        norm_num
      · right; right; right
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
        push_cast; constructor <;> linarith
    | HP d hd =>
      right; right; right
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
      push_cast; constructor <;> linarith
    | OP2 =>
      right; right; right
      unfold ProjSpace.alpha ProjSpace.beta ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
      norm_num
  have hα : 0 ≤ X.alpha := X.alpha_nonneg
  have hβ : -(1 / 2 : ℝ) ≤ X.beta := X.beta_ge_neg_half
  refine ⟨fun s hs1 hs2 n hn => ?_, fun s hs1 hs2 n hn => ?_, fun s hs1 hs2 => ?_⟩
  · exact odd_coeff_pos hα hβ hs1 (by linarith [X.two_alpha_add_two]) hn
  · exact suff_coeff_pos hparam (by linarith [X.sc_eq]) (by linarith [X.two_alpha_add_two]) hn
  · exact nec_coeff_neg hα hβ hs1 (by linarith [X.sc_eq])

/-- Bilyk-Grabner Table 1 resolution (`RP^3`, logarithmic geodesic kernel `s = 0`):
all Jacobi-Fourier coefficients `c_n` (`n ≥ 1`) are strictly positive. -/
theorem table1_RP3_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < jacobiCoeff (ProjSpace.RP 3 (by omega)).alpha (ProjSpace.RP 3 (by omega)).beta n (rieszKernel 0) := by
  have hmain := (projective_riesz_phase_transition (ProjSpace.RP 3 (by omega))).2.1
  refine hmain 0 ?_ ?_ n hn
  · unfold ProjSpace.sc ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
    norm_num
  · unfold ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
    norm_num

/-- Bilyk-Grabner Table 1 resolution (`CP^2`, logarithmic geodesic kernel `s = 0`):
all Jacobi-Fourier coefficients `c_n` (`n ≥ 1`) are strictly positive. -/
theorem table1_CP2_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < jacobiCoeff (ProjSpace.CP 2 (by omega)).alpha (ProjSpace.CP 2 (by omega)).beta n (rieszKernel 0) := by
  have hmain := (projective_riesz_phase_transition (ProjSpace.CP 2 (by omega))).2.1
  refine hmain 0 ?_ ?_ n hn
  · unfold ProjSpace.sc ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
    norm_num
  · unfold ProjSpace.realDim ProjSpace.baseDim ProjSpace.projDim
    norm_num

/-- Bilyk-Grabner Table 1 resolution (all higher projective spaces `RP^d` with `d ≥ 4`,
`CP^d` with `d ≥ 3`, `HP^d` with `d ≥ 2`, and `OP^2`): the logarithmic geodesic kernel `s = 0`
has strictly negative even-degree Jacobi-Fourier coefficients for all sufficiently large even `n`. -/
theorem table1_higher_neg (X : ProjSpace) (hX : 0 < X.sc) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → jacobiCoeff X.alpha X.beta n (rieszKernel 0) < 0 :=
  (projective_riesz_phase_transition X).2.2 0 (by norm_num) hX

end ProjectiveGeodesicRieszPhaseTransition
