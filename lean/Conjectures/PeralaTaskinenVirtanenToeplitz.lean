import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Distributional Bergman Toeplitz symbols: order-shift resolution of Problem 8

Problem 8 of Peraelae, Taskinen and Virtanen (New York J. Math. 17a, 2011) asks whether every
`a` in `W^{-m,infty}_nu` with vanishing Berezin transform has a representation
`a = sum_{|alpha| <= m} (-1)^{|alpha|} D^alpha b_alpha` with `nu^{-|alpha|} b_alpha` vanishing at
the boundary. The accompanying paper shows that the answer is negative at order `m` and positive
at order `m + 1`, and derives the `A^p` compactness criterion.

## Scope

This file proves the finite-dimensional and pointwise ingredients of that argument.

* Moebius geometry: `phi z` is an involution of the disc, `nu (phi z w) = nu w * |phi_z'(w)|`,
  the Berezin kernel covariance `|k_w(phi_z zeta)|^2 |phi_z'(zeta)|^2 = |k_{phi_z w}(zeta)|^2`,
  the closed form of every complex derivative of `phi z` (as `iteratedDeriv`), and the weight
  cancellation bound `|phi_z^{(r+1)}(w)| nu(w)^r <= (r+1)! 2^r |phi_z'(w)|`.
* Berezin derivatives: `sum_j C(m,j) (j+1)! (m-j+1)! = (m+3)!/6` and the resulting bound on the
  Leibniz expansion of `d_x^m |k_z(w)|^2`.
* Part I: disjointness and containment of the disks, weight comparability `4/5`, `6/5`, the
  Harnack factor `(5/3)^4`, the Sobolev scaling identity, the abstract duality contradiction,
  coefficient bounds, decay of the order `m + 1` coefficients and summability of the `L^1` series.
* Part II: the constants `4/5` and `112` of the hyperbolic covering, the weight comparability
  `7/64` on pseudohyperbolic disks of radius `3/4`, the Leibniz exponent cancellation and the
  abstract boundary-vanishing step of the gluing argument.
* Part III: the exponent identities for the test kernels, the pointwise bounds behind the uniform
  `A^p` norm estimate in the cases `p >= 2`, `1 < p < 2`, the radial integral, and the Hoelder
  necessity step.

The Leibniz identity for `d_x^m |k_z|^2`, density and duality for weighted Sobolev spaces,
Moebius covariance of `W^{m,1}_nu`, injectivity of the Berezin transform, Banach-Alaoglu, the
compact embedding, Hahn-Banach extension, the partition of unity, the change of variables in the
`A^p` norm, and the operator-theoretic compactness argument are proved in the paper.
-/

namespace PeralaTaskinenVirtanenToeplitz

open ComplexConjugate Filter Topology

noncomputable section

/-! ## Moebius automorphisms of the disc -/

/-- The weight `nu(w) = 1 - |w|^2`. -/
def nu (w : ℂ) : ℝ := 1 - Complex.normSq w

/-- The involutive automorphism `phi_z(w) = (z - w) / (1 - conj(z) w)`. -/
def phi (z w : ℂ) : ℂ := (z - w) / (1 - conj z * w)

/-- Closed form of the derivative of order `r + 1` of `phi z`. -/
def phiDerSucc (z : ℂ) (r : ℕ) (w : ℂ) : ℂ :=
  ((r + 1).factorial : ℂ) * conj z ^ r * ((Complex.normSq z : ℂ) - 1) / (1 - conj z * w) ^ (r + 2)

/-- The squared normalized Bergman kernel `|k_z(w)|^2`. -/
def ksq (z w : ℂ) : ℝ := nu z ^ 2 / Complex.normSq (1 - conj z * w) ^ 2

theorem normSq_one_sub_conj_mul (z w : ℂ) :
    Complex.normSq (1 - conj z * w) = Complex.normSq (z - w) + nu z * nu w := by
  simp only [nu, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem nu_eq (w : ℂ) : nu w = 1 - ‖w‖ ^ 2 := by
  rw [nu, Complex.sq_norm]

theorem nu_pos {w : ℂ} (hw : Complex.normSq w < 1) : 0 < nu w := by
  unfold nu
  linarith

theorem norm_le_one_of_normSq {w : ℂ} (hw : Complex.normSq w < 1) : ‖w‖ ≤ 1 := by
  have h : ‖w‖ ^ 2 < 1 := by rw [Complex.sq_norm]; exact hw
  nlinarith [norm_nonneg w]

theorem denom_normSq_pos {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1) :
    0 < Complex.normSq (1 - conj z * w) := by
  rw [normSq_one_sub_conj_mul]
  have h1 := mul_pos (nu_pos hz) (nu_pos hw)
  have h2 := Complex.normSq_nonneg (z - w)
  linarith

theorem denom_ne_zero {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1) :
    (1 : ℂ) - conj z * w ≠ 0 :=
  Complex.normSq_pos.mp (denom_normSq_pos hz hw)

/-- `phi z` is an involution of the disc. -/
theorem phi_phi {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1) :
    phi z (phi z w) = w := by
  have hd := denom_ne_zero hz hw
  have hzz := denom_ne_zero hz hz
  unfold phi
  have e1 : z - (z - w) / (1 - conj z * w) = w * (1 - conj z * z) / (1 - conj z * w) := by
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  have e2 : 1 - conj z * ((z - w) / (1 - conj z * w)) = (1 - conj z * z) / (1 - conj z * w) := by
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hd, mul_div_assoc, div_self hzz, mul_one]

theorem nu_phi {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1) :
    nu (phi z w) = nu z * nu w / Complex.normSq (1 - conj z * w) := by
  have hD := normSq_one_sub_conj_mul z w
  have hpos := denom_normSq_pos hz hw
  show 1 - Complex.normSq ((z - w) / (1 - conj z * w)) = _
  rw [Complex.normSq_div, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne', hD]
  ring

theorem normSq_phi_lt {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1) :
    Complex.normSq (phi z w) < 1 := by
  have h : 0 < nu (phi z w) := by
    rw [nu_phi hz hw]
    exact div_pos (mul_pos (nu_pos hz) (nu_pos hw)) (denom_normSq_pos hz hw)
  unfold nu at h
  linarith

theorem norm_phiDerSucc_zero {z : ℂ} (w : ℂ) (hz : Complex.normSq z < 1) :
    ‖phiDerSucc z 0 w‖ = nu z / Complex.normSq (1 - conj z * w) := by
  have hc : ((Complex.normSq z : ℂ) - 1) = ((Complex.normSq z - 1 : ℝ) : ℂ) := by push_cast; ring
  unfold phiDerSucc
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, hc, Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith), Complex.sq_norm, Complex.norm_natCast]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_zero, one_mul, nu]
  ring

/-- `nu(phi_z(w)) = nu(w) |phi_z'(w)|`. -/
theorem nu_phi_eq_nu_mul_norm_deriv {z w : ℂ} (hz : Complex.normSq z < 1)
    (hw : Complex.normSq w < 1) : nu (phi z w) = nu w * ‖phiDerSucc z 0 w‖ := by
  rw [nu_phi hz hw, norm_phiDerSucc_zero w hz]
  ring

theorem conj_denom (z w : ℂ) : (1 : ℂ) - z * conj w = conj (1 - conj z * w) := by
  rw [map_sub, map_one, map_mul, Complex.conj_conj]

theorem conj_phi (z w : ℂ) : conj (phi z w) = (conj z - conj w) / (1 - z * conj w) := by
  unfold phi
  rw [map_div₀, map_sub, conj_denom]

/-- Kernel covariance `|k_w(phi_z zeta)|^2 |phi_z'(zeta)|^2 = |k_{phi_z w}(zeta)|^2`. -/
theorem ksq_covariance {z w ζ : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1)
    (hζ : Complex.normSq ζ < 1) :
    ksq w (phi z ζ) * ksq z ζ = ksq (phi z w) ζ := by
  have hdζ := denom_ne_zero hz hζ
  have hdw' : (1 : ℂ) - z * conj w ≠ 0 := by
    rw [conj_denom]; exact (map_ne_zero _).mpr (denom_ne_zero hz hw)
  have hA : (1 - conj w * phi z ζ) * (1 - conj z * ζ) =
      1 - conj z * ζ - conj w * z + conj w * ζ := by
    unfold phi
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hdζ]
    ring
  have hB : (1 - conj (phi z w) * ζ) * (1 - z * conj w) =
      1 - conj z * ζ - conj w * z + conj w * ζ := by
    rw [conj_phi, sub_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hdw']
    ring
  have hnd : Complex.normSq (1 - z * conj w) = Complex.normSq (1 - conj z * w) := by
    rw [conj_denom, Complex.normSq_conj]
  set N : ℂ := 1 - conj z * ζ - conj w * z + conj w * ζ with hN
  have ha := denom_normSq_pos hz hζ
  have hd := denom_normSq_pos hz hw
  have hXpos := denom_normSq_pos hw (normSq_phi_lt hz hζ)
  have hYpos := denom_normSq_pos (normSq_phi_lt hz hw) hζ
  have hX : Complex.normSq (1 - conj w * phi z ζ) =
      Complex.normSq N / Complex.normSq (1 - conj z * ζ) := by
    rw [eq_div_iff ha.ne', ← Complex.normSq_mul, hA]
  have hY : Complex.normSq (1 - conj (phi z w) * ζ) =
      Complex.normSq N / Complex.normSq (1 - conj z * w) := by
    rw [eq_div_iff hd.ne', ← hnd, ← Complex.normSq_mul, hB]
  have hNpos : 0 < Complex.normSq N := by
    rw [← hA, Complex.normSq_mul]; exact mul_pos hXpos ha
  unfold ksq
  rw [nu_phi hz hw, hX, hY]
  field_simp

/-! ### Higher derivatives of `phi z` -/

theorem hasDerivAt_phi (z w : ℂ) (hd : (1 : ℂ) - conj z * w ≠ 0) :
    HasDerivAt (phi z) (phiDerSucc z 0 w) w := by
  have h1 : HasDerivAt (fun x : ℂ => z - x) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub z
  have h2 : HasDerivAt (fun x : ℂ => 1 - conj z * x) (-conj z) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj z)).const_sub 1
  have h := h1.fun_div h2 hd
  have e : phiDerSucc z 0 w =
      ((-1) * (1 - conj z * w) - (z - w) * (-conj z)) / (1 - conj z * w) ^ 2 := by
    unfold phiDerSucc
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_zero, one_mul]
    ring
  rw [e]
  exact h

theorem hasDerivAt_phiDerSucc (z w : ℂ) (r : ℕ) (hd : (1 : ℂ) - conj z * w ≠ 0) :
    HasDerivAt (phiDerSucc z r) (phiDerSucc z (r + 1) w) w := by
  have h2 : HasDerivAt (fun x : ℂ => 1 - conj z * x) (-conj z) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj z)).const_sub 1
  have h := (hasDerivAt_const w
    (((r + 1).factorial : ℂ) * conj z ^ r * ((Complex.normSq z : ℂ) - 1))).fun_div
    (h2.fun_pow (r + 2)) (pow_ne_zero _ hd)
  have hr : r + 2 - 1 = r + 1 := by omega
  have e : phiDerSucc z (r + 1) w =
      (0 * (1 - conj z * w) ^ (r + 2) -
        ((r + 1).factorial : ℂ) * conj z ^ r * ((Complex.normSq z : ℂ) - 1) *
          (((r + 2 : ℕ) : ℂ) * (1 - conj z * w) ^ (r + 2 - 1) * (-conj z))) /
        ((1 - conj z * w) ^ (r + 2)) ^ 2 := by
    unfold phiDerSucc
    rw [hr, Nat.factorial_succ (r + 1), div_eq_div_iff (pow_ne_zero _ hd)
      (pow_ne_zero _ (pow_ne_zero _ hd))]
    push_cast
    ring
  rw [e]
  exact h

/-- Every complex derivative of `phi z` has the closed form `phiDerSucc`. -/
theorem iteratedDeriv_phi (z : ℂ) (r : ℕ) :
    ∀ w : ℂ, (1 : ℂ) - conj z * w ≠ 0 → iteratedDeriv (r + 1) (phi z) w = phiDerSucc z r w := by
  have hU : IsOpen {x : ℂ | (1 : ℂ) - conj z * x ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  induction r with
  | zero =>
    intro w hw
    rw [iteratedDeriv_one]
    exact (hasDerivAt_phi z w hw).deriv
  | succ r ih =>
    intro w hw
    have hev : iteratedDeriv (r + 1) (phi z) =ᶠ[𝓝 w] phiDerSucc z r :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun x hx => ih x hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_phiDerSucc z w r hw).deriv

theorem phiDerSucc_eq (z w : ℂ) (r : ℕ) (hd : (1 : ℂ) - conj z * w ≠ 0) :
    phiDerSucc z r w =
      ((r + 1).factorial : ℂ) * (conj z / (1 - conj z * w)) ^ r * phiDerSucc z 0 w := by
  unfold phiDerSucc
  rw [div_pow]
  field_simp
  ring

theorem norm_sub_conj_mul_ge {z w : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖w‖ ≤ ‖1 - conj z * w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj z * w)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg w]

/-- `nu(w) <= 2 |1 - conj(z) w|`. -/
theorem nu_le_two_norm_denom {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    nu w ≤ 2 * ‖1 - conj z * w‖ := by
  have h := norm_sub_conj_mul_ge (w := w) hz
  rw [nu_eq]
  nlinarith [norm_nonneg w]

/-- `nu(z) <= 2 |1 - conj(z) w|`. -/
theorem nu_le_two_norm_denom' {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    nu z ≤ 2 * ‖1 - conj z * w‖ := by
  have h := norm_sub_conj_mul_ge (z := w) (w := z) hw
  have e : ‖1 - conj w * z‖ = ‖1 - conj z * w‖ := by
    rw [← Complex.norm_conj (1 - conj w * z), map_sub, map_one, map_mul, Complex.conj_conj,
      mul_comm]
  rw [e] at h
  rw [nu_eq]
  nlinarith [norm_nonneg z]

/-- Weight cancellation: `|phi_z^{(r+1)}(w)| nu(w)^r <= (r+1)! 2^r |phi_z'(w)|`. -/
theorem norm_phiDerSucc_mul_nu_pow_le {z w : ℂ} (hz : Complex.normSq z < 1)
    (hw : Complex.normSq w < 1) (r : ℕ) :
    ‖phiDerSucc z r w‖ * nu w ^ r ≤ (r + 1).factorial * 2 ^ r * ‖phiDerSucc z 0 w‖ := by
  have hd := denom_ne_zero hz hw
  have hdpos : 0 < ‖1 - conj z * w‖ := norm_pos_iff.mpr hd
  have hz1 := norm_le_one_of_normSq hz
  have hnu := (nu_pos hw).le
  have hkey : ‖z‖ * nu w ≤ 2 * ‖1 - conj z * w‖ := by
    have := nu_le_two_norm_denom hz1 (norm_le_one_of_normSq hw)
    nlinarith [norm_nonneg z]
  have hq0 : 0 ≤ ‖z‖ / ‖1 - conj z * w‖ * nu w := by positivity
  have hq : ‖z‖ / ‖1 - conj z * w‖ * nu w ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
    linarith
  rw [phiDerSucc_eq z w r hd, norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_conj,
    Complex.norm_natCast]
  calc ((r + 1).factorial : ℝ) * (‖z‖ / ‖1 - conj z * w‖) ^ r * ‖phiDerSucc z 0 w‖ * nu w ^ r
      = (r + 1).factorial * (‖z‖ / ‖1 - conj z * w‖ * nu w) ^ r * ‖phiDerSucc z 0 w‖ := by
        rw [mul_pow]; ring
    _ ≤ (r + 1).factorial * 2 ^ r * ‖phiDerSucc z 0 w‖ := by
        gcongr

/-- The same bound with the weight moved to the right-hand side. -/
theorem norm_phiDerSucc_le {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1)
    (r : ℕ) :
    ‖phiDerSucc z r w‖ ≤ (r + 1).factorial * 2 ^ r / nu w ^ r * ‖phiDerSucc z 0 w‖ := by
  have hp : 0 < nu w ^ r := pow_pos (nu_pos hw) r
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact norm_phiDerSucc_mul_nu_pow_le hz hw r

/-! ## Berezin derivative combinatorics -/

theorem weighted_sum_aux (c : ℤ) (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, ((j : ℤ) + 1) * (c - j) =
      3 * c * n * (n + 1) - 2 * ((n : ℤ) - 1) * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem berezin_weight_sum (m : ℕ) :
    6 * ∑ j ∈ Finset.range (m + 1), (j + 1) * (m - j + 1) = (m + 1) * (m + 2) * (m + 3) := by
  have h := weighted_sum_aux ((m : ℤ) + 1) (m + 1)
  have hcast : ((∑ j ∈ Finset.range (m + 1), (j + 1) * (m - j + 1) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (m + 1), ((j : ℤ) + 1) * (((m : ℤ) + 1) - j) := by
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_sub hjm]
    ring
  have key : ((6 * ∑ j ∈ Finset.range (m + 1), (j + 1) * (m - j + 1) : ℕ) : ℤ) =
      (((m + 1) * (m + 2) * (m + 3) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hcast]
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast key

/-- `sum_{j=0}^m C(m,j) (j+1)! (m-j+1)! = (m+3)!/6`. -/
theorem berezin_factorial_identity (m : ℕ) :
    6 * ∑ j ∈ Finset.range (m + 1), m.choose j * (j + 1).factorial * (m - j + 1).factorial =
      (m + 3).factorial := by
  have hterm : ∀ j ∈ Finset.range (m + 1),
      m.choose j * (j + 1).factorial * (m - j + 1).factorial =
        m.factorial * ((j + 1) * (m - j + 1)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.factorial_succ j, Nat.factorial_succ (m - j),
      ← Nat.choose_mul_factorial_mul_factorial hjm]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hw := berezin_weight_sum m
  have hf : (m + 3).factorial = (m + 1) * (m + 2) * (m + 3) * m.factorial := by
    rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    ring
  rw [hf, ← hw]
  ring

theorem berezin_factorial_identity_div (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * (j + 1).factorial * (m - j + 1).factorial =
      (m + 3).factorial / 6 := by
  rw [← berezin_factorial_identity m, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The Leibniz expansion of `d_x^m |k_z(w)|^2`. -/
def berezinDxSum (z w : ℂ) (m : ℕ) : ℂ :=
  (nu z : ℂ) ^ 2 * ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℂ) * (((j + 1).factorial : ℂ) * conj z ^ j / (1 - conj z * w) ^ (2 + j)) *
      (((m - j + 1).factorial : ℂ) * z ^ (m - j) / (1 - z * conj w) ^ (2 + (m - j)))

theorem norm_berezinDxSum_le {z w : ℂ} (hz : Complex.normSq z < 1)
    (hw : Complex.normSq w < 1) (m : ℕ) :
    ‖berezinDxSum z w m‖ ≤ ((m + 3).factorial / 6 : ℝ) * ksq z w / ‖1 - conj z * w‖ ^ m := by
  have hd := denom_ne_zero hz hw
  have hdpos : 0 < ‖1 - conj z * w‖ := norm_pos_iff.mpr hd
  have hd' : ‖(1 : ℂ) - z * conj w‖ = ‖1 - conj z * w‖ := by
    rw [conj_denom, Complex.norm_conj]
  have hz1 := norm_le_one_of_normSq hz
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ‖(m.choose j : ℂ) * (((j + 1).factorial : ℂ) * conj z ^ j / (1 - conj z * w) ^ (2 + j)) *
        (((m - j + 1).factorial : ℂ) * z ^ (m - j) / (1 - z * conj w) ^ (2 + (m - j)))‖ ≤
      ((m.choose j * (j + 1).factorial * (m - j + 1).factorial : ℕ) : ℝ) /
        ‖1 - conj z * w‖ ^ (m + 4) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : ‖1 - conj z * w‖ ^ (2 + j) * ‖1 - conj z * w‖ ^ (2 + (m - j)) =
        ‖1 - conj z * w‖ ^ (m + 4) := by
      rw [← pow_add]; congr 1; omega
    have hzj : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
    have hzmj : ‖z‖ ^ (m - j) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
    have hzz : ‖z‖ ^ j * ‖z‖ ^ (m - j) ≤ 1 := mul_le_one₀ hzj (by positivity) hzmj
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_pow, Complex.norm_conj, hd', Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast]
    have e : (m.choose j : ℝ) * ((j + 1).factorial * ‖z‖ ^ j / ‖1 - conj z * w‖ ^ (2 + j)) *
        ((m - j + 1).factorial * ‖z‖ ^ (m - j) / ‖1 - conj z * w‖ ^ (2 + (m - j))) =
        ((m.choose j : ℝ) * (j + 1).factorial * (m - j + 1).factorial) *
          (‖z‖ ^ j * ‖z‖ ^ (m - j)) /
          (‖1 - conj z * w‖ ^ (2 + j) * ‖1 - conj z * w‖ ^ (2 + (m - j))) := by
      ring
    rw [e, hpow]
    push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) hzz
  have hsum : (∑ j ∈ Finset.range (m + 1),
      ((m.choose j * (j + 1).factorial * (m - j + 1).factorial : ℕ) : ℝ)) =
      ((m + 3).factorial / 6 : ℝ) := by
    have h := berezin_factorial_identity m
    rw [← Nat.cast_sum, eq_div_iff (by norm_num : (6 : ℝ) ≠ 0)]
    exact_mod_cast (by rw [mul_comm]; exact h)
  have hS := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.sum_div, hsum] at hS
  unfold berezinDxSum ksq
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.normSq_eq_norm_sq]
  calc nu z ^ 2 * ‖∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (((j + 1).factorial : ℂ) * conj z ^ j / (1 - conj z * w) ^ (2 + j)) *
          (((m - j + 1).factorial : ℂ) * z ^ (m - j) / (1 - z * conj w) ^ (2 + (m - j)))‖
      ≤ nu z ^ 2 * (((m + 3).factorial / 6 : ℝ) / ‖1 - conj z * w‖ ^ (m + 4)) := by
        gcongr
    _ = ((m + 3).factorial / 6 : ℝ) * (nu z ^ 2 / (‖1 - conj z * w‖ ^ 2) ^ 2) /
          ‖1 - conj z * w‖ ^ m := by
        field_simp
        ring

/-- `|d_x^m |k_z(w)|^2| <= 2^m (m+3)!/6 nu(w)^{-m} |k_z(w)|^2`. -/
theorem norm_berezinDxSum_le_nu {z w : ℂ} (hz : Complex.normSq z < 1)
    (hw : Complex.normSq w < 1) (m : ℕ) :
    ‖berezinDxSum z w m‖ ≤ 2 ^ m * ((m + 3).factorial / 6 : ℝ) * ksq z w / nu w ^ m := by
  have hd := denom_ne_zero hz hw
  have hdpos : 0 < ‖1 - conj z * w‖ := norm_pos_iff.mpr hd
  have hnu := nu_pos hw
  have hle := nu_le_two_norm_denom (norm_le_one_of_normSq hz) (norm_le_one_of_normSq hw)
  have hk : 0 ≤ ((m + 3).factorial / 6 : ℝ) * ksq z w := by unfold ksq; positivity
  refine (norm_berezinDxSum_le hz hw m).trans ?_
  rw [div_le_div_iff₀ (pow_pos hdpos m) (pow_pos hnu m)]
  have hp : nu w ^ m ≤ 2 ^ m * ‖1 - conj z * w‖ ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hnu.le hle m
  calc ((m + 3).factorial / 6 : ℝ) * ksq z w * nu w ^ m
      ≤ ((m + 3).factorial / 6 : ℝ) * ksq z w * (2 ^ m * ‖1 - conj z * w‖ ^ m) := by gcongr
    _ = 2 ^ m * ((m + 3).factorial / 6 : ℝ) * ksq z w * ‖1 - conj z * w‖ ^ m := by ring

/-! ## Part I: the counterexample at order `m` -/

/-- Centres `z_k = 1 - 2^{-k}`. -/
def zc (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ k

/-- `nu_k = 1 - z_k^2`. -/
def nuc (k : ℕ) : ℝ := 1 - zc k ^ 2

/-- Outer radii `2^{-k} / 4`. -/
def rtil (k : ℕ) : ℝ := (1 / 4) * (1 / 2 : ℝ) ^ k

/-- Scale parameters `1 / (16 k)`. -/
def epsk (k : ℕ) : ℝ := 1 / (16 * (k : ℝ))

/-- Inner radii `epsk k * nu_k`. -/
def rk (k : ℕ) : ℝ := epsk k * nuc k

theorem half_pow_le {k : ℕ} (hk : 3 ≤ k) : (1 / 2 : ℝ) ^ k ≤ 1 / 8 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
  norm_num at h ⊢
  linarith

theorem nuc_bounds {k : ℕ} (hk : 3 ≤ k) :
    15 / 8 * (1 / 2 : ℝ) ^ k ≤ nuc k ∧ nuc k < 2 * (1 / 2 : ℝ) ^ k := by
  have ht := half_pow_le hk
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  unfold nuc zc
  constructor <;> nlinarith

theorem epsk_pos {k : ℕ} (hk : 3 ≤ k) : 0 < epsk k := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold epsk
  apply div_pos one_pos
  linarith

theorem epsk_le {k : ℕ} (hk : 3 ≤ k) : epsk k ≤ 1 / 48 := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold epsk
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem rk_lt {k : ℕ} (hk : 3 ≤ k) : rk k < (1 / 24) * (1 / 2 : ℝ) ^ k := by
  have h := nuc_bounds hk
  have he := epsk_le hk
  have he0 := epsk_pos hk
  unfold rk
  nlinarith

theorem rk_pos {k : ℕ} (hk : 3 ≤ k) : 0 < rk k := by
  have h := nuc_bounds hk
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  unfold rk
  exact mul_pos (epsk_pos hk) (by linarith)

theorem rk_lt_rtil {k : ℕ} (hk : 3 ≤ k) : rk k < rtil k := by
  have h := rk_lt hk
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  unfold rtil
  linarith

theorem rk_div_rtil_lt {k : ℕ} (hk : 3 ≤ k) : rk k / rtil k < 8 * epsk k := by
  have h := nuc_bounds hk
  have he0 := epsk_pos hk
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hr : 0 < rtil k := by unfold rtil; positivity
  rw [div_lt_iff₀ hr]
  unfold rk rtil
  nlinarith

/-- The Harnack averaging ratio `(r_k / rtil_k)^2 <= 64 eps_k^2`. -/
theorem rk_div_rtil_sq_le {k : ℕ} (hk : 3 ≤ k) : (rk k / rtil k) ^ 2 ≤ 64 * epsk k ^ 2 := by
  have h := rk_div_rtil_lt hk
  have h0 : 0 ≤ rk k / rtil k := div_nonneg (rk_pos hk).le (by unfold rtil; positivity)
  nlinarith

theorem zc_add_rtil (k : ℕ) : zc k + rtil k = 1 - (3 / 4) * (1 / 2 : ℝ) ^ k := by
  unfold zc rtil
  ring

theorem zc_pos {k : ℕ} (hk : 1 ≤ k) : 0 < zc k := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
  rw [pow_one] at h
  unfold zc
  linarith

/-- `rtil_k` disks lie in the unit disc. -/
theorem tilde_disk_subset_unit {k : ℕ} (hk : 1 ≤ k) :
    Metric.ball (zc k : ℂ) (rtil k) ⊆ Metric.ball (0 : ℂ) 1 := by
  apply Metric.ball_subset_ball'
  rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zc_pos hk), add_comm,
    zc_add_rtil]
  have : 0 < (1 / 2 : ℝ) ^ k := by positivity
  linarith

theorem disk_subset_tilde {k : ℕ} (hk : 3 ≤ k) :
    Metric.ball (zc k : ℂ) (rk k) ⊆ Metric.ball (zc k : ℂ) (rtil k) :=
  Metric.ball_subset_ball (rk_lt_rtil hk).le

theorem tilde_disks_disjoint_of_lt {k l : ℕ} (hkl : k < l) :
    Disjoint (Metric.ball (zc k : ℂ) (rtil k)) (Metric.ball (zc l : ℂ) (rtil l)) := by
  apply Metric.ball_disjoint_ball
  rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
  have hl : (1 / 2 : ℝ) ^ l ≤ (1 / 2) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hkl)
  have ht : 0 < (1 / 2 : ℝ) ^ l := by positivity
  rw [pow_succ] at hl
  refine le_trans ?_ (neg_le_abs _)
  unfold zc rtil
  linarith

/-- The disks `rtil_k` are pairwise disjoint. -/
theorem tilde_disks_pairwise_disjoint :
    Pairwise fun k l => Disjoint (Metric.ball (zc k : ℂ) (rtil k))
      (Metric.ball (zc l : ℂ) (rtil l)) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact tilde_disks_disjoint_of_lt h
  · exact (tilde_disks_disjoint_of_lt h).symm

theorem weight_comparability_real {t n r : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 8)
    (hr : r ≤ t / 24) (hn0 : 0 ≤ n) (hn : |n - (1 - t)| < r) :
    4 / 5 * (1 - (1 - t) ^ 2) ≤ 1 - n ^ 2 ∧ 1 - n ^ 2 ≤ 6 / 5 * (1 - (1 - t) ^ 2) := by
  have h := abs_lt.mp hn
  have h1 : n ≤ 1 - 23 / 24 * t := by linarith
  have h2 : 1 - 25 / 24 * t ≤ n := by linarith
  have h0 : 0 ≤ 1 - 25 / 24 * t := by linarith
  have hsq1 : n ^ 2 ≤ (1 - 23 / 24 * t) ^ 2 := pow_le_pow_left₀ hn0 h1 2
  have hsq2 : (1 - 25 / 24 * t) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ h0 h2 2
  have htt : t * t ≤ t / 8 := by nlinarith
  constructor <;> nlinarith

/-- On `B_k`, `4/5 nu_k <= nu(z) <= 6/5 nu_k`. -/
theorem weight_comparability {k : ℕ} (hk : 3 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.ball (zc k : ℂ) (rk k)) :
    4 / 5 * nuc k ≤ nu z ∧ nu z ≤ 6 / 5 * nuc k := by
  have ht := half_pow_le hk
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hr : rk k ≤ (1 / 2 : ℝ) ^ k / 24 := by have := rk_lt hk; linarith
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hn : |‖z‖ - (1 - (1 / 2 : ℝ) ^ k)| < rk k := by
    have h := abs_norm_sub_norm_le z (zc k : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zc_pos (by omega))] at h
    exact lt_of_le_of_lt h hz
  have := weight_comparability_real ht0 ht hr (norm_nonneg z) hn
  rw [nu_eq]
  unfold nuc zc
  exact this

theorem norm_le_of_mem_tilde {k : ℕ} (hk : 1 ≤ k) {w : ℂ}
    (hw : w ∈ Metric.ball (zc k : ℂ) (rtil k)) :
    ‖w‖ ≤ 1 - (3 / 4) * (1 / 2 : ℝ) ^ k := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have h := norm_sub_norm_le w (zc k : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zc_pos hk)] at h
  rw [← zc_add_rtil]
  linarith

/-- Harnack comparison on `rtil_k`: `|1 - conj(z) w_2| <= 5/3 |1 - conj(z) w_1|`. -/
theorem harnack_denom {k : ℕ} (hk : 1 ≤ k) {z w₁ w₂ : ℂ} (hz : ‖z‖ ≤ 1)
    (h₁ : w₁ ∈ Metric.ball (zc k : ℂ) (rtil k)) (h₂ : w₂ ∈ Metric.ball (zc k : ℂ) (rtil k)) :
    ‖1 - conj z * w₂‖ ≤ 5 / 3 * ‖1 - conj z * w₁‖ := by
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hw1 := norm_le_of_mem_tilde hk h₁
  have hd1 := norm_sub_conj_mul_ge (w := w₁) hz
  have h12 : ‖w₁ - w₂‖ < (1 / 2) * (1 / 2 : ℝ) ^ k := by
    have h := dist_triangle_right w₁ w₂ (zc k : ℂ)
    rw [Metric.mem_ball] at h₁ h₂
    rw [dist_eq_norm] at h
    unfold rtil at h₁ h₂
    linarith
  have e : (1 : ℂ) - conj z * w₂ = (1 - conj z * w₁) + conj z * (w₁ - w₂) := by ring
  have hb : ‖conj z * (w₁ - w₂)‖ ≤ ‖w₁ - w₂‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  rw [e]
  have := norm_add_le (1 - conj z * w₁) (conj z * (w₁ - w₂))
  linarith

/-- Uniform Harnack inequality `|k_z(w_1)|^2 <= (5/3)^4 |k_z(w_2)|^2` on `rtil_k`. -/
theorem harnack_ksq {k : ℕ} (hk : 1 ≤ k) {z w₁ w₂ : ℂ} (hz : ‖z‖ ≤ 1)
    (h₁ : w₁ ∈ Metric.ball (zc k : ℂ) (rtil k)) (h₂ : w₂ ∈ Metric.ball (zc k : ℂ) (rtil k)) :
    ksq z w₁ ≤ (5 / 3) ^ 4 * ksq z w₂ := by
  have ht0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hpos : ∀ w ∈ Metric.ball (zc k : ℂ) (rtil k), 0 < ‖1 - conj z * w‖ := by
    intro w hw
    have := norm_le_of_mem_tilde hk hw
    have := norm_sub_conj_mul_ge (w := w) hz
    linarith
  have p1 := hpos w₁ h₁
  have p2 := hpos w₂ h₂
  have hh := harnack_denom hk hz h₁ h₂
  have h4 : ‖1 - conj z * w₂‖ ^ 4 ≤ (5 / 3 * ‖1 - conj z * w₁‖) ^ 4 :=
    pow_le_pow_left₀ p2.le hh 4
  unfold ksq
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hnu : 0 ≤ nu z ^ 2 := sq_nonneg _
  calc nu z ^ 2 * (‖1 - conj z * w₂‖ ^ 2) ^ 2 = nu z ^ 2 * ‖1 - conj z * w₂‖ ^ 4 := by ring
    _ ≤ nu z ^ 2 * (5 / 3 * ‖1 - conj z * w₁‖) ^ 4 := by gcongr
    _ = (5 / 3) ^ 4 * nu z ^ 2 * (‖1 - conj z * w₁‖ ^ 2) ^ 2 := by ring

/-- Sobolev scaling: `nu^a nu^{-m} (eps nu)^{m-a} = eps^{m-a}` and this is at most `1`. -/
theorem sobolev_scaling {ε ν : ℝ} (hν : ν ≠ 0) {a m : ℕ} (ha : a ≤ m) :
    ν ^ a * (ν ^ m)⁻¹ * (ε * ν) ^ (m - a) = ε ^ (m - a) := by
  calc ν ^ a * (ν ^ m)⁻¹ * (ε * ν) ^ (m - a) = ε ^ (m - a) * (ν ^ a * ν ^ (m - a)) * (ν ^ m)⁻¹ := by
        ring
    _ = ε ^ (m - a) := by
        rw [← pow_add, Nat.add_sub_cancel' ha, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hν),
          mul_one]

theorem sobolev_scaling_le_one {k : ℕ} (hk : 3 ≤ k) {a m : ℕ} :
    epsk k ^ (m - a) ≤ 1 :=
  pow_le_one₀ (epsk_pos hk).le (by have := epsk_le hk; linarith)

/-- Abstract duality contradiction: a fixed positive pairing against test functions of bounded
norm cannot be controlled by a vanishing modulus. -/
theorem no_vanishing_representation {I₀ M : ℝ} (hI₀ : 0 < I₀) (pair nrm ω : ℕ → ℝ)
    (hpair : ∀ k, pair k = I₀) (hnrm : ∀ k, nrm k ≤ M) (hω0 : ∀ k, 0 ≤ ω k)
    (hω : Tendsto ω atTop (𝓝 0)) (hbound : ∀ k, |pair k| ≤ ω k * nrm k) : False := by
  have h := hω.mul_const M
  rw [zero_mul] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hI₀)).exists
  have h1 := hbound k
  rw [hpair k, abs_of_pos hI₀] at h1
  have h2 : ω k * nrm k ≤ ω k * M := mul_le_mul_of_nonneg_left (hnrm k) (hω0 k)
  linarith

/-- Weighted coefficient bound: if `4/5 nu_k <= nu(z)` and `|b| <= eps nu_k^n S`, then
`|b| <= (5/4)^n eps S nu(z)^n`. -/
theorem weighted_coeff_bound {νk νz b ε S : ℝ} (n : ℕ) (hνk : 0 < νk) (hν : 4 / 5 * νk ≤ νz)
    (hε : 0 ≤ ε) (hS : 0 ≤ S) (hb : |b| ≤ ε * νk ^ n * S) :
    |b| ≤ (5 / 4) ^ n * ε * S * νz ^ n := by
  have h1 : νk ≤ 5 / 4 * νz := by linarith
  have h2 : νk ^ n ≤ (5 / 4 * νz) ^ n := pow_le_pow_left₀ hνk.le h1 n
  calc |b| ≤ ε * νk ^ n * S := hb
    _ ≤ ε * (5 / 4 * νz) ^ n * S := by gcongr
    _ = (5 / 4) ^ n * ε * S * νz ^ n := by rw [mul_pow]; ring

/-- The order `m + 1` coefficients decay like `eps_k`. -/
theorem order_succ_coeff_tendsto (C : ℝ) :
    Tendsto (fun k : ℕ => C * epsk k) atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat (C / 16)).congr fun k => ?_
  unfold epsk
  ring

/-- The `L^1` series majorant `sum_k (16 k)^m 4^{-k}` converges. -/
theorem l1_series_summable (m : ℕ) :
    Summable fun k : ℕ => (16 * (k : ℝ)) ^ m * (1 / 4 : ℝ) ^ k := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one m
    (r := (1 / 4 : ℝ)) (by rw [Real.norm_eq_abs]; norm_num)).mul_left (16 ^ m)
  refine h.congr fun k => ?_
  rw [mul_pow]
  ring

/-! ## Part II: hyperbolic covering and gluing -/

/-- Strong triangle inequality constant. -/
theorem strong_triangle_constant : ((3 / 4 : ℝ) + 1 / 8) / (1 + 3 / 4 * (1 / 8)) = 4 / 5 := by
  norm_num

theorem strong_triangle_bound {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 3 / 4) (hb0 : 0 ≤ b)
    (hb : b < 1 / 8) : (a + b) / (1 + a * b) < 4 / 5 := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Hyperbolic area of a pseudohyperbolic disk of radius `R`. -/
def hypArea (R : ℝ) : ℝ := R ^ 2 / (1 - R ^ 2)

theorem hypArea_one_eighth : hypArea (1 / 8) = 1 / 63 := by
  unfold hypArea; norm_num

theorem hyperbolic_area_ratio : hypArea (4 / 5) / hypArea (1 / 8) = 112 := by
  unfold hypArea; norm_num

/-- On a pseudohyperbolic disk of radius `3/4`, `7/64 nu(u) < nu(z) < 64/7 nu(u)`. -/
theorem weight_comparability_hyperbolic {z u : ℂ} (hz : Complex.normSq z < 1)
    (hu : Complex.normSq u < 1) (hρ : Complex.normSq (phi z u) < 9 / 16) :
    7 / 64 * nu u < nu z ∧ nu z < 64 / 7 * nu u := by
  have hz1 := norm_le_one_of_normSq hz
  have hu1 := norm_le_one_of_normSq hu
  have hnz := nu_pos hz
  have hnu := nu_pos hu
  have hD := denom_normSq_pos hz hu
  have hφ : 7 / 16 < nu (phi z u) := by unfold nu; linarith
  rw [nu_phi hz hu, lt_div_iff₀ hD] at hφ
  have hlz := nu_le_two_norm_denom' (w := u) hz1 hu1
  have hlu := nu_le_two_norm_denom (z := z) hz1 hu1
  have hsz : (nu z / 2) ^ 2 ≤ Complex.normSq (1 - conj z * u) := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsu : (nu u / 2) ^ 2 ≤ Complex.normSq (1 - conj z * u) := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  constructor
  · have h2 : 7 / 64 * nu u * nu u < nu z * nu u := by nlinarith
    have := lt_of_mul_lt_mul_right h2 hnu.le
    linarith
  · have h2 : 7 / 64 * nu z * nu z < nu u * nu z := by nlinarith
    have := lt_of_mul_lt_mul_right h2 hnz.le
    linarith

/-- Exponent cancellation in the Leibniz gluing step. -/
theorem leibniz_exponent_cancel (b c : ℤ) : -c - (b - c) + b = 0 := by
  ring

/-- Boundary vanishing of the glued coefficients: if the local norms `eps` vanish at the
boundary and each glued coefficient is controlled by `eps` at centres with comparable weight,
then the glued coefficients vanish at the boundary. -/
theorem glued_coeff_vanishing (eps : ℂ → ℝ) (B : ℂ → ℝ) {C : ℝ}
    (heps : ∀ δ > 0, ∃ η > 0, ∀ z, nu z < η → eps z < δ)
    (hB : ∀ u, ∀ δ > 0, (∀ z, nu z < 64 / 7 * nu u → eps z ≤ δ) → |B u| ≤ C * δ) :
    ∀ δ > 0, ∃ ρ > 0, ∀ u, nu u < ρ → |B u| ≤ C * δ := by
  intro δ hδ
  obtain ⟨η, hη, hη'⟩ := heps δ hδ
  refine ⟨7 / 64 * η, by positivity, fun u hu => hB u δ hδ fun z hz => (hη' z ?_).le⟩
  linarith

/-! ## Part III: `A^p` test kernels -/

theorem conjugate_exponent_sum {p : ℝ} (hp : 1 < p) : 2 / (p / (p - 1)) + 2 / p = 2 := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  field_simp
  ring

/-- `(1 - |z|^2)^{2/p'} (1 - |z|^2)^{2/p} = (1 - |z|^2)^2`. -/
theorem kernel_weight_product {x p : ℝ} (hx : 0 < x) (hp : 1 < p) :
    x ^ (2 / (p / (p - 1))) * x ^ (2 / p) = x ^ 2 := by
  rw [← Real.rpow_add hx, conjugate_exponent_sum hp, Real.rpow_two]

/-- `k_{z,p}(w) conj(k_{z,p'}(w)) = |k_z(w)|^2` once the real weights multiply to `nu(z)^2`. -/
theorem kernel_pair_product {z w : ℂ} (hz : Complex.normSq z < 1) (hw : Complex.normSq w < 1)
    {a b : ℝ} (hab : a * b = nu z ^ 2) :
    (a : ℂ) / (1 - conj z * w) ^ 2 * conj ((b : ℂ) / (1 - conj z * w) ^ 2) = (ksq z w : ℂ) := by
  have hd := denom_ne_zero hz hw
  have hc : conj (1 - conj z * w) ≠ 0 := (map_ne_zero _).mpr hd
  have hm : (1 - conj z * w) * conj (1 - conj z * w) =
      ((Complex.normSq (1 - conj z * w) : ℝ) : ℂ) := Complex.mul_conj _
  have hn : ((Complex.normSq (1 - conj z * w) : ℝ) : ℂ) ≠ 0 := by
    rw [← hm]; exact mul_ne_zero hd hc
  unfold ksq
  rw [map_div₀, map_pow, Complex.conj_ofReal, ← hab]
  push_cast
  rw [div_mul_div_comm, ← mul_pow, hm]

theorem norm_denom_le_two {z ζ : ℂ} (hz : ‖z‖ ≤ 1) (hζ : ‖ζ‖ ≤ 1) :
    ‖1 - conj z * ζ‖ ≤ 2 := by
  have h := norm_sub_le (1 : ℂ) (conj z * ζ)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg z, norm_nonneg ζ]

theorem norm_denom_ge_half {z ζ : ℂ} (hz : ‖z‖ < 1 / 2) (hζ : ‖ζ‖ ≤ 1) :
    1 / 2 ≤ ‖1 - conj z * ζ‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj z * ζ)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg z, norm_nonneg ζ]

/-- Case `p >= 2`: `x^{2p-4} <= 2^{2p-4}` for `0 <= x <= 2`. -/
theorem kernel_integrand_le_of_two_le {x p : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2) (hp : 2 ≤ p) :
    x ^ (2 * p - 4) ≤ (2 : ℝ) ^ (2 * p - 4) :=
  Real.rpow_le_rpow hx0 hx (by linarith)

/-- Case `1 < p < 2`, `|z| < 1/2`: `x^{2p-4} <= 2^{4-2p}` for `x >= 1/2`. -/
theorem kernel_integrand_le_of_lt_two {x p : ℝ} (hx : 1 / 2 ≤ x) (hp : p < 2) :
    x ^ (2 * p - 4) ≤ (2 : ℝ) ^ (4 - 2 * p) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (1 / 2 : ℝ) ^ (4 - 2 * p) ≤ x ^ (4 - 2 * p) :=
    Real.rpow_le_rpow (by norm_num) hx (by linarith)
  have h2 : (1 / 2 : ℝ) ^ (4 - 2 * p) = ((2 : ℝ) ^ (4 - 2 * p))⁻¹ := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, one_div]
  have h3 : 0 < (1 / 2 : ℝ) ^ (4 - 2 * p) := by positivity
  rw [show 2 * p - 4 = -(4 - 2 * p) by ring, Real.rpow_neg hx0]
  calc (x ^ (4 - 2 * p))⁻¹ ≤ ((1 / 2 : ℝ) ^ (4 - 2 * p))⁻¹ := inv_anti₀ h3 h1
    _ = (2 : ℝ) ^ (4 - 2 * p) := by rw [h2, inv_inv]

/-- Radial integral `int_0^2 2 r^{2p-3} dr = 2^{2p-2}/(p-1)` for `p > 1`. -/
theorem radial_integral {p : ℝ} (hp : 1 < p) :
    ∫ r in (0 : ℝ)..2, 2 * r ^ (2 * p - 3) = (2 : ℝ) ^ (2 * p - 2) / (p - 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have e : 2 * p - 3 + 1 = 2 * p - 2 := by ring
  rw [e, Real.zero_rpow (by linarith : (0 : ℝ) < 2 * p - 2).ne', sub_zero]
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : 2 * p - 2 ≠ 0 := by linarith
  field_simp

/-- Jacobian bound `|z|^{-2} <= 4` for `|z| >= 1/2`. -/
theorem jacobian_le_four {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : 1 / ‖z‖ ^ 2 ≤ 4 := by
  have h0 : 0 < ‖z‖ := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Hoelder necessity step: `|a~(z)| <= C ||T_a k_{z,p}||` and `||T_a k_{z,p}|| -> 0` force
`a~(z) -> 0`. -/
theorem holder_necessity {α : Type*} {l : Filter α} (g T : α → ℝ) {C : ℝ}
    (hT : Tendsto T l (𝓝 0)) (hb : ∀ x, |g x| ≤ C * T x) : Tendsto g l (𝓝 0) := by
  have h := hT.const_mul C
  rw [mul_zero] at h
  exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact hb x) h

end

end PeralaTaskinenVirtanenToeplitz
