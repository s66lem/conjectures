import Mathlib

/-!
# Uniform metric-graph approximation of round spheres and the paraboloid

D. Burago, D. Chen, J. Lu and H. Qiu (*Groups Geom. Dyn.* 20 (2026), no. 4, §3) and
D. Burago and S. Ivanov (*Proc. AMS* 143 (2015)) ask whether the disjoint union of round
spheres `⊔ₙ S²(n)` and the paraboloid of revolution `P = {z = x² + y²}` are within finite
Gromov–Hausdorff distance of a uniform metric graph (bounded degree, edge lengths in `[δ, D]`).

The accompanying paper answers both questions affirmatively. Its proof covers each space by
checkerboard strip graphs on warped cylinders `dy² + a(y)² dx²` whose edge lengths `D ± β_j`
come from a golden-ratio sequence `β_j = Ψ(ρ(jα), a((j + 1/2)/R))`, plus a binary meridional tree
and flat rectangles on the paraboloid, glued by long switching edges. This file formalizes the
algebraic, geometric and Diophantine core of that argument:

* strip graphs (Lemma 1): rhombus norms, the concave conjugate `D - |ξ - β|` (bound and
  attainment), weak Legendre duality over a path, and horizontal flattening;
* the Clairaut comparison (Lemma 2): the dual profile `√(1 - η²/a²)` never exceeds the
  Riemannian norm, with equality along a Clairaut geodesic;
* the no-shortcut gluing lemma (Lemma 3) in any pseudometric space, and the two-sided assembly;
* the unified quadratic dual profile (Lemma 4): Bernstein slope bounds on `a ∈ [0.80, 1.01]`,
  the value and slope matching at `ξ₀`, the curvature comparison and `D > √(1 + a²)`;
* golden-ratio ingredients of the discrepancy theorem (Theorem 1): `α² + α = 1`, the exact
  Liouville bound `‖kα‖ ≥ 1/(3k)`, resonance spacing, Fibonacci (Cassini) sharpness, Abel
  summation, the geometric exponential-sum bound, the affine kink decomposition and the
  `2 × 2` Wronskian inversion;
* the exact paraboloid Wronskian (Lemma 6(2)) by explicit third-order calculus, the sphere
  Wronskian polynomial bounds (Lemma 6(1)), sphere chart scales and latitude identities;
* paraboloid geometry: the arclength derivative `dy/dr = √(1 + 4r²)`, `y(r) > r²`, the meridional
  tree climb excess, the ellipse containment bound and the numerical thresholds of §9.

Van der Corput estimates, the Fourier analysis of Theorem 1, the integral representation of
Lemma 4(4), the derivative identity behind the sphere Wronskian, Riemannian geodesic facts and
the graph-level assembly are proved in the paper only.
-/

open Finset
open scoped Real

namespace BuragoIvanovMetricGraphApproximation

noncomputable section

/-! ## 1. Constants -/

/-- Clairaut window `ξ₀ = 0.30`. -/
def xi0 : ℝ := 3 / 10

/-- Spline end `D₁ = 1.30`. -/
def D1 : ℝ := 13 / 10

/-- Horizontal edge scale `D = 1.55`. -/
def Dc : ℝ := 31 / 20

theorem constants_relations : Dc - D1 = 1 / 4 ∧ D1 - xi0 = 1 ∧ xi0 < D1 ∧ D1 < Dc := by
  norm_num [Dc, D1, xi0]

/-! ## 2. Checkerboard strip graphs (Lemma 1) -/

/-- Rhombus norm of a strip with diagonal edge lengths `u`, `v`. -/
def rhombusNorm (u v x y : ℝ) : ℝ := u / 2 * |x + y| + v / 2 * |x - y|

theorem rhombusNorm_horizontal (u v x : ℝ) (huv : u + v = 2 * Dc) :
    rhombusNorm u v x 0 = Dc * |x| := by
  simp only [rhombusNorm, add_zero, sub_zero]
  linear_combination |x| / 2 * huv

theorem rhombusNorm_flatten (u v x x' y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 2 * Dc) :
    Dc * |x + x'| ≤ rhombusNorm u v x y + rhombusNorm u v x' (-y) := by
  simp only [rhombusNorm]
  have h1 : |x + x'| ≤ |x + y| + |x' + -y| :=
    abs_le.mpr ⟨by linarith [neg_abs_le (x + y), neg_abs_le (x' + -y)],
      by linarith [le_abs_self (x + y), le_abs_self (x' + -y)]⟩
  have h2 : |x + x'| ≤ |x - y| + |x' - -y| :=
    abs_le.mpr ⟨by linarith [neg_abs_le (x - y), neg_abs_le (x' - -y)],
      by linarith [le_abs_self (x - y), le_abs_self (x' - -y)]⟩
  have hD : Dc = (u + v) / 2 := by linarith
  rw [hD]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv]

theorem strip_edge_lengths (β : ℝ) (hβ : |β| ≤ D1) :
    (Dc + β) + (Dc - β) = 2 * Dc ∧ 1 / 4 ≤ Dc + β ∧ Dc + β ≤ 57 / 20 ∧
      1 / 4 ≤ Dc - β ∧ Dc - β ≤ 57 / 20 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hβ
  simp only [Dc, D1] at h1 h2 ⊢
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Length `‖(x, 1)‖_j` of a crossing of the strip with parameter `β`. -/
def stripCost (β x : ℝ) : ℝ := rhombusNorm (Dc + β) (Dc - β) x 1

/-- Concave conjugate `h_j(ξ) = D - |ξ - β|` of the crossing length. -/
def stripDual (β ξ : ℝ) : ℝ := Dc - |ξ - β|

theorem stripDual_le_stripCost (β ξ x : ℝ) (hξ : |ξ| ≤ Dc) :
    stripDual β ξ ≤ stripCost β x - ξ * x := by
  obtain ⟨hξ1, hξ2⟩ := abs_le.mp hξ
  have a1 := le_abs_self (ξ - β)
  have a2 := neg_abs_le (ξ - β)
  simp only [stripDual, stripCost, rhombusNorm]
  rcases le_or_gt 1 x with hx | hx
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Dc - ξ) (by linarith : (0 : ℝ) ≤ x - 1)]
  · rcases le_or_gt x (-1) with hx' | hx'
    · rw [abs_of_nonpos (by linarith : x + 1 ≤ 0), abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Dc + ξ) (by linarith : (0 : ℝ) ≤ -x - 1)]
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1),
        abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |ξ - β| - (ξ - β))
          (by linarith : (0 : ℝ) ≤ 1 + x),
        mul_nonneg (by linarith : (0 : ℝ) ≤ |ξ - β| + (ξ - β)) (by linarith : (0 : ℝ) ≤ 1 - x)]

theorem stripDual_attained (β ξ : ℝ) : ∃ x : ℝ, stripCost β x - ξ * x = stripDual β ξ := by
  rcases le_total β ξ with h | h
  · refine ⟨1, ?_⟩
    simp only [stripDual, stripCost, rhombusNorm]
    rw [abs_of_nonneg (sub_nonneg.mpr h), show |(1 : ℝ) + 1| = 2 by norm_num,
      show |(1 : ℝ) - 1| = 0 by norm_num]
    ring
  · refine ⟨-1, ?_⟩
    simp only [stripDual, stripCost, rhombusNorm]
    rw [abs_of_nonpos (sub_nonpos.mpr h), show |(-1 : ℝ) + 1| = 0 by norm_num,
      show |(-1 : ℝ) - 1| = 2 by norm_num]
    ring

theorem stripDual_outer (β ξ : ℝ) (hβ : |β| ≤ D1) (hξ : D1 ≤ ξ) :
    stripDual β ξ = Dc - ξ + β := by
  have := (abs_le.mp hβ).2
  simp only [stripDual]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ξ - β)]
  ring

theorem legendre_lower_bound {ι : Type*} (s : Finset ι) (β dx : ι → ℝ) (ξ : ℝ)
    (hξ : |ξ| ≤ Dc) :
    ξ * ∑ i ∈ s, dx i + ∑ i ∈ s, stripDual (β i) ξ ≤ ∑ i ∈ s, stripCost (β i) (dx i) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := stripDual_le_stripCost (β i) ξ (dx i) hξ
  linarith

/-! ## 3. Clairaut comparison (Lemma 2) -/

theorem clairaut_dual_le_norm (a η vx vy : ℝ) (ha : 0 < a) (hη : |η| ≤ a) :
    η * vx + √(1 - η ^ 2 / a ^ 2) * |vy| ≤ √(vy ^ 2 + a ^ 2 * vx ^ 2) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hη2 : η ^ 2 ≤ a ^ 2 := by
    have := sq_le_sq' (abs_le.mp hη).1 (abs_le.mp hη).2
    simpa using this
  have h0 : 0 ≤ 1 - η ^ 2 / a ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hη2
  have hs2 : √(1 - η ^ 2 / a ^ 2) ^ 2 = 1 - η ^ 2 / a ^ 2 := Real.sq_sqrt h0
  generalize √(1 - η ^ 2 / a ^ 2) = s at hs2 ⊢
  have he : (η / a) ^ 2 + s ^ 2 = 1 := by rw [hs2, div_pow]; ring
  have hηe : η = η / a * a := (div_mul_cancel₀ η ha0).symm
  have key : vy ^ 2 + a ^ 2 * vx ^ 2 - (η * vx + s * |vy|) ^ 2
      = (η / a * |vy| - s * a * vx) ^ 2
        + (1 - ((η / a) ^ 2 + s ^ 2)) * (a ^ 2 * vx ^ 2 + |vy| ^ 2) := by
    have hv : vy ^ 2 = |vy| ^ 2 := (sq_abs vy).symm
    rw [hv]
    nth_rewrite 1 [hηe]
    ring
  rw [he, sub_self, zero_mul, add_zero] at key
  have hsq : (η * vx + s * |vy|) ^ 2 ≤ vy ^ 2 + a ^ 2 * vx ^ 2 := by
    nlinarith [sq_nonneg (η / a * |vy| - s * a * vx)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)

theorem clairaut_geodesic_identity (a ξ s : ℝ) (ha : 0 < a) (hξ : |ξ| < a)
    (hs : s = √(1 - ξ ^ 2 / a ^ 2)) :
    0 < s ∧ ξ * (ξ / (a ^ 2 * s)) + s = 1 / s ∧ √(1 + a ^ 2 * (ξ / (a ^ 2 * s)) ^ 2) = 1 / s := by
  have ha0 : a ≠ 0 := ha.ne'
  have hξ2 : ξ ^ 2 < a ^ 2 := by
    have := sq_lt_sq' (abs_lt.mp hξ).1 (abs_lt.mp hξ).2
    simpa using this
  have h0 : 0 < 1 - ξ ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hξ2
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr h0
  have hs2 : s ^ 2 = 1 - ξ ^ 2 / a ^ 2 := by rw [hs]; exact Real.sq_sqrt h0.le
  have hsn : s ≠ 0 := hs0.ne'
  refine ⟨hs0, ?_, ?_⟩
  · have e : ξ * (ξ / (a ^ 2 * s)) + s - 1 / s = (ξ ^ 2 / a ^ 2 + s ^ 2 - 1) / s := by
      field_simp
    have e2 : (ξ ^ 2 / a ^ 2 + s ^ 2 - 1) / s = 0 := by rw [hs2]; ring
    linarith
  · have e : 1 + a ^ 2 * (ξ / (a ^ 2 * s)) ^ 2 - (1 / s) ^ 2
        = (s ^ 2 + ξ ^ 2 / a ^ 2 - 1) / s ^ 2 := by
      field_simp
    have e2 : (s ^ 2 + ξ ^ 2 / a ^ 2 - 1) / s ^ 2 = 0 := by rw [hs2]; ring
    rw [show 1 + a ^ 2 * (ξ / (a ^ 2 * s)) ^ 2 = (1 / s) ^ 2 by linarith]
    exact Real.sqrt_sq (by positivity)

/-! ## 4. Chart gluing (Lemma 3) and assembly -/

theorem chart_gluing_lower_bound {X : Type*} [PseudoMetricSpace X] (u v : ℕ → X) (ℓ : ℕ → ℝ)
    (C ρ : ℝ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hseg : ∀ s, dist (u s) (v s) - C ≤ ℓ s)
    (hsw : ∀ s, dist (v s) (u (s + 1)) ≤ ρ) (r : ℕ) :
    dist (u 0) (v r) - C ≤ ∑ s ∈ range (r + 1), ℓ s + r * (2 * C + 2 * ρ + 2) := by
  induction r with
  | zero => simpa using hseg 0
  | succ n ih =>
    rw [sum_range_succ]
    have t1 := dist_triangle (u 0) (v n) (v (n + 1))
    have t2 := dist_triangle (v n) (u (n + 1)) (v (n + 1))
    have h1 := hseg (n + 1)
    have h2 := hsw n
    push_cast
    linarith

/-- `ι` realises the graph distance `dG` up to additive error `C`. -/
def IsUniformApprox {V X : Type*} [PseudoMetricSpace X] (dG : V → V → ℝ) (ι : V → X)
    (C : ℝ) : Prop :=
  ∀ p q, |dG p q - dist (ι p) (ι q)| ≤ C

theorem isUniformApprox_of_bounds {V X : Type*} [PseudoMetricSpace X] (dG : V → V → ℝ)
    (ι : V → X) (C₀ C₁ : ℝ) (hlow : ∀ p q, dist (ι p) (ι q) - C₀ ≤ dG p q)
    (hup : ∀ p q, dG p q ≤ dist (ι p) (ι q) + C₁) : IsUniformApprox dG ι (max C₀ C₁) :=
  fun p q => abs_le.mpr ⟨by linarith [hlow p q, le_max_left C₀ C₁],
    by linarith [hup p q, le_max_right C₀ C₁]⟩

theorem routing_upper_bound (r : ℕ) (ℓ g : ℕ → ℝ) (C M : ℝ)
    (hg : ∀ s ∈ range r, g s ≤ ℓ s + C) :
    ∑ s ∈ range r, g s + (r + 1) * M ≤ ∑ s ∈ range r, ℓ s + r * C + (r + 1) * M := by
  have h := sum_le_sum hg
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  linarith

/-! ## 5. The unified quadratic dual profile (Lemma 4) -/

/-- `g₀(a) = √(1 - ξ₀²/a²)`. -/
def g0 (a : ℝ) : ℝ := √(1 - xi0 ^ 2 / a ^ 2)

/-- `s₀(a) = ξ₀ / (a² g₀(a))`, the slope `-∂_ξ √(1 - ξ²/a²)` at `ξ₀`. -/
def s0 (a : ℝ) : ℝ := xi0 / (a ^ 2 * g0 a)

/-- Middle Bernstein coefficient `c(a) = 3 g₀(a) - 1.75 - s₀(a)`. -/
def cA (a : ℝ) : ℝ := 3 * g0 a - 7 / 4 - s0 a

/-- Quadratic Bernstein polynomial `s (1-t)² + 2 c t (1-t) + t²`. -/
def bernstein (s c t : ℝ) : ℝ := s * (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2

theorem bernstein_endpoints (s c : ℝ) : bernstein s c 0 = s ∧ bernstein s c 1 = 1 := by
  constructor <;> simp [bernstein]

theorem bernstein_hasDerivAt (s c t : ℝ) :
    HasDerivAt (bernstein s c) (2 * (c - s) * (1 - t) + 2 * (1 - c) * t) t := by
  have hf : bernstein s c = fun x => s + 2 * (c - s) * x + (s - 2 * c + 1) * x ^ 2 := by
    funext x
    simp only [bernstein]
    ring
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  rw [hf]
  exact ((((hasDerivAt_id' (x := t)).const_mul (2 * (c - s))).const_add s).add
    (h2.const_mul (s - 2 * c + 1))).congr_deriv (by ring)

theorem bernstein_integral (s c : ℝ) :
    ∫ t in (0 : ℝ)..1, bernstein s c t = (s + c + 1) / 3 := by
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have h3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => s * t + (c - s) * t ^ 2 + (s - 2 * c + 1) / 3 * t ^ 3)
        (bernstein s c x) x := by
    intro x _
    exact ((((hasDerivAt_id' (x := x)).const_mul s).add ((h2 x).const_mul (c - s))).add
      ((h3 x).const_mul ((s - 2 * c + 1) / 3))).congr_deriv (by simp only [bernstein]; ring)
  have hcont : Continuous (bernstein s c) := by
    unfold bernstein
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

theorem profile_value_at_xi0 (a : ℝ) :
    (Dc - D1) + ∫ t in (0 : ℝ)..1, bernstein (s0 a) (cA a) t = g0 a := by
  rw [bernstein_integral]
  simp only [cA, Dc, D1]
  ring

theorem slope_core (A P : ℝ) (hA1 : 16 / 25 ≤ A) (hA2 : A ≤ 10201 / 10000) (hP : 0 < P)
    (hP2 : P ^ 2 = A * (A - 9 / 100)) :
    1769 / 1000 * P ≤ 3 * A - 87 / 100 ∧ 3 * A - 87 / 100 ≤ 9 / 4 * P ∧
      3 * A - 57 / 100 ≤ 64 / 25 * P ∧ 227 / 100 * P ≤ 3 * A - 57 / 100 := by
  have hl : 0 ≤ A - 16 / 25 := by linarith
  have hu : 0 ≤ 10201 / 10000 - A := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hQ : (1769 / 1000) ^ 2 * (A * (A - 9 / 100)) ≤ (3 * A - 87 / 100) ^ 2 := by
      nlinarith [mul_nonneg hl hl]
    nlinarith [hQ, hP2, hP]
  · have hQ : (3 * A - 87 / 100) ^ 2 ≤ (9 / 4) ^ 2 * (A * (A - 9 / 100)) := by
      nlinarith [mul_nonneg hl hu]
    nlinarith [hQ, hP2, hP]
  · have hQ : (3 * A - 57 / 100) ^ 2 ≤ (64 / 25) ^ 2 * (A * (A - 9 / 100)) := by
      nlinarith [mul_nonneg hl hu]
    nlinarith [hQ, hP2, hP]
  · have hQ : (227 / 100) ^ 2 * (A * (A - 9 / 100)) ≤ (3 * A - 57 / 100) ^ 2 := by
      nlinarith [mul_nonneg hl hl]
    nlinarith [hQ, hP2, hP]

theorem profile_slope_bounds (a G s c : ℝ) (ha₁ : 4 / 5 ≤ a) (ha₂ : a ≤ 101 / 100)
    (hG : 0 < G) (hG2 : G ^ 2 = 1 - (3 / 10) ^ 2 / a ^ 2) (hs : s = 3 / 10 / (a ^ 2 * G))
    (hc : c = 3 * G - 7 / 4 - s) :
    19 / 1000 ≤ c - s ∧ c - s ≤ 1 / 2 ∧ 19 / 100 ≤ 1 - c ∧ 1 - c ≤ 12 / 25 := by
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha₁; norm_num at ha₁
  have hG0 : G ≠ 0 := hG.ne'
  have hApos : 0 < a ^ 2 := by positivity
  have hAG : a ^ 2 * G ^ 2 = a ^ 2 - 9 / 100 := by
    rw [hG2, mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hApos.ne']
    norm_num
  have hP : 0 < a ^ 2 * G := mul_pos hApos hG
  have hP2 : (a ^ 2 * G) ^ 2 = a ^ 2 * (a ^ 2 - 9 / 100) := by
    rw [← hAG]
    ring
  obtain ⟨k1, k2, k3, k4⟩ :=
    slope_core (a ^ 2) (a ^ 2 * G) (by nlinarith) (by nlinarith) hP hP2
  subst hc hs
  have e1 : 3 * G - 7 / 4 - 3 / 10 / (a ^ 2 * G) - 3 / 10 / (a ^ 2 * G) - 19 / 1000
      = (3 * (a ^ 2 * G ^ 2) - 1769 / 1000 * (a ^ 2 * G) - 3 / 5) / (a ^ 2 * G) := by
    field_simp
    ring
  have e2 : 1 / 2 - (3 * G - 7 / 4 - 3 / 10 / (a ^ 2 * G) - 3 / 10 / (a ^ 2 * G))
      = (9 / 4 * (a ^ 2 * G) - 3 * (a ^ 2 * G ^ 2) + 3 / 5) / (a ^ 2 * G) := by
    field_simp
    ring
  have e3 : 1 - (3 * G - 7 / 4 - 3 / 10 / (a ^ 2 * G)) - 19 / 100
      = (64 / 25 * (a ^ 2 * G) - 3 * (a ^ 2 * G ^ 2) + 3 / 10) / (a ^ 2 * G) := by
    field_simp
    ring
  have e4 : 12 / 25 - (1 - (3 * G - 7 / 4 - 3 / 10 / (a ^ 2 * G)))
      = (3 * (a ^ 2 * G ^ 2) - 227 / 100 * (a ^ 2 * G) - 3 / 10) / (a ^ 2 * G) := by
    field_simp
    ring
  rw [hAG] at e1 e2 e3 e4
  have n1 := div_nonneg (by linarith : (0 : ℝ) ≤ 3 * (a ^ 2 - 9 / 100)
    - 1769 / 1000 * (a ^ 2 * G) - 3 / 5) hP.le
  have n2 := div_nonneg (by linarith : (0 : ℝ) ≤ 9 / 4 * (a ^ 2 * G)
    - 3 * (a ^ 2 - 9 / 100) + 3 / 5) hP.le
  have n3 := div_nonneg (by linarith : (0 : ℝ) ≤ 64 / 25 * (a ^ 2 * G)
    - 3 * (a ^ 2 - 9 / 100) + 3 / 10) hP.le
  have n4 := div_nonneg (by linarith : (0 : ℝ) ≤ 3 * (a ^ 2 - 9 / 100)
    - 227 / 100 * (a ^ 2 * G) - 3 / 10) hP.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem bernstein_slope_bounds (a : ℝ) (ha₁ : 4 / 5 ≤ a) (ha₂ : a ≤ 101 / 100) :
    19 / 1000 ≤ cA a - s0 a ∧ cA a - s0 a ≤ 1 / 2 ∧ 19 / 100 ≤ 1 - cA a ∧
      1 - cA a ≤ 12 / 25 := by
  have hpos : 0 < 1 - xi0 ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (by nlinarith)]
    simp only [xi0]
    nlinarith
  refine profile_slope_bounds a (g0 a) (s0 a) (cA a) ha₁ ha₂ (Real.sqrt_pos.mpr hpos) ?_ ?_ rfl
  · rw [g0, Real.sq_sqrt hpos.le, xi0]
  · rw [s0, xi0]

theorem bernstein_deriv_bounds (a t : ℝ) (ha₁ : 4 / 5 ≤ a) (ha₂ : a ≤ 101 / 100)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    19 / 500 ≤ 2 * (cA a - s0 a) * (1 - t) + 2 * (1 - cA a) * t ∧
      2 * (cA a - s0 a) * (1 - t) + 2 * (1 - cA a) * t ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := bernstein_slope_bounds a ha₁ ha₂
  have hs : 0 ≤ 1 - t := by linarith
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ cA a - s0 a - 19 / 1000) hs,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - cA a - 19 / 100) ht₀]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - (cA a - s0 a)) hs,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 12 / 25 - (1 - cA a)) ht₀]

theorem clairaut_curvature_lt_one (a ξ : ℝ) (ha₂ : a ≤ 101 / 100) (hξ₁ : 3 / 10 ≤ ξ)
    (hξ₂ : ξ ≤ a) : a ^ 2 * √(1 - ξ ^ 2 / a ^ 2) ^ 3 < 1 := by
  have ha : 0 < a := by linarith
  have h0 : 0 ≤ 1 - ξ ^ 2 / a ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hs2 : √(1 - ξ ^ 2 / a ^ 2) ^ 2 = 1 - ξ ^ 2 / a ^ 2 := Real.sq_sqrt h0
  have hs0 : 0 ≤ √(1 - ξ ^ 2 / a ^ 2) := Real.sqrt_nonneg _
  generalize √(1 - ξ ^ 2 / a ^ 2) = s at hs2 hs0 ⊢
  have hq : 0 ≤ ξ ^ 2 / a ^ 2 := by positivity
  have hs1 : s ≤ 1 := by nlinarith
  have hAs : a ^ 2 * s ^ 2 = a ^ 2 - ξ ^ 2 := by
    rw [hs2, mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hs1 (mul_nonneg (sq_nonneg a) (sq_nonneg s))
  nlinarith

theorem dScale_gt_sqrt (a : ℝ) (ha : |a| ≤ 101 / 100) : √(1 + a ^ 2) < Dc := by
  have h : a ^ 2 ≤ (101 / 100) ^ 2 := by
    have := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
    simpa using this
  unfold Dc
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith

theorem kink_affine_decomposition (s g t : ℝ) :
    1 + bernstein s (3 * g - 7 / 4 - s) t
      = (1 - t) * (1 - 3 * t) * s + 6 * t * (1 - t) * g + (1 - 7 / 2 * t * (1 - t) + t ^ 2) := by
  simp only [bernstein]
  ring

/-! ## 6. Golden-ratio ingredients of the discrepancy theorem (Theorem 1) -/

/-- `α = (√5 - 1)/2`. -/
def goldenAlpha : ℝ := (√5 - 1) / 2

theorem goldenAlpha_sq : goldenAlpha ^ 2 + goldenAlpha = 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [goldenAlpha]
  linear_combination h5 / 4

theorem goldenAlpha_bounds : 3 / 5 < goldenAlpha ∧ goldenAlpha < 5 / 8 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  simp only [goldenAlpha]
  constructor <;> nlinarith

theorem golden_product_identity (k p : ℝ) :
    (k * goldenAlpha - p) * (k * goldenAlpha + p + k) = k ^ 2 - k * p - p ^ 2 := by
  linear_combination k ^ 2 * goldenAlpha_sq

theorem golden_form_ne_zero (k p : ℤ) (hk : k ≠ 0) : k ^ 2 - k * p - p ^ 2 ≠ 0 := by
  intro h
  have hZ : (k + 2 * p) ^ 2 = 5 * k ^ 2 := by linear_combination (-4) * h
  have h5 : ((k : ℝ) + 2 * p) ^ 2 = 5 * (k : ℝ) ^ 2 := by exact_mod_cast hZ
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hirr : Irrational (√5) := by simpa using Nat.prime_five.irrational_sqrt
  apply (irrational_iff_ne_rational _).mp hirr |k + 2 * p| |k| (abs_ne_zero.mpr hk)
  push_cast
  have hsq : (5 : ℝ) = (|(k : ℝ) + 2 * p| / |(k : ℝ)|) ^ 2 := by
    rw [div_pow, sq_abs, sq_abs, h5, mul_div_assoc, div_self (pow_ne_zero 2 hk'), mul_one]
  rw [hsq]
  exact Real.sqrt_sq (by positivity)

theorem golden_liouville (k p : ℤ) (hk : 1 ≤ k) :
    1 / (3 * (k : ℝ)) ≤ |(k : ℝ) * goldenAlpha - p| := by
  obtain ⟨ha1, ha2⟩ := goldenAlpha_bounds
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (0 : ℝ) < 3 * k := by linarith
  rw [div_le_iff₀ hk3]
  rcases le_or_gt (1 / 2 : ℝ) |(k : ℝ) * goldenAlpha - p| with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 3 * k by linarith)
      (abs_nonneg ((k : ℝ) * goldenAlpha - p))]
  · obtain ⟨hlt1, hlt2⟩ := abs_lt.mp h
    have hkα : 0 < (k : ℝ) * goldenAlpha := mul_pos (by linarith) (by linarith)
    have hkα2 : (k : ℝ) * goldenAlpha ≤ k * (5 / 8) :=
      mul_le_mul_of_nonneg_left ha2.le (by linarith)
    have hp0 : (0 : ℝ) ≤ p := by
      have h1 : (-1 : ℝ) < p := by linarith
      have h2 : (-1 : ℤ) < p := by exact_mod_cast h1
      have h3 : (0 : ℤ) ≤ p := by omega
      exact_mod_cast h3
    have hN : (1 : ℝ) ≤ |(k : ℝ) ^ 2 - k * p - p ^ 2| := by
      have h1 : (1 : ℤ) ≤ |k ^ 2 - k * p - p ^ 2| :=
        Int.one_le_abs (golden_form_ne_zero k p (by omega))
      exact_mod_cast h1
    have hF : 0 < (k : ℝ) * goldenAlpha + p + k := by linarith
    have hF3 : (k : ℝ) * goldenAlpha + p + k ≤ 3 * k := by linarith
    have hprod : |(k : ℝ) * goldenAlpha - p| * ((k : ℝ) * goldenAlpha + p + k)
        = |(k : ℝ) ^ 2 - k * p - p ^ 2| := by
      rw [← golden_product_identity, abs_mul, abs_of_pos hF]
    nlinarith [mul_le_mul_of_nonneg_left hF3 (abs_nonneg ((k : ℝ) * goldenAlpha - p))]

/-- Distance to the nearest integer. -/
def distZ (x : ℝ) : ℝ := |x - round x|

theorem distZ_le (x : ℝ) (z : ℤ) : distZ x ≤ |x - z| := round_le x z

theorem distZ_sub_le (x y : ℝ) : distZ (x - y) ≤ distZ x + distZ y := by
  unfold distZ
  have h := round_le (x - y) (round x - round y)
  have e : x - y - ((round x - round y : ℤ) : ℝ) = (x - round x) - (y - round y) := by
    push_cast
    ring
  rw [e] at h
  refine h.trans (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [neg_abs_le (x - round x), le_abs_self (y - round y)]
  · linarith [le_abs_self (x - round x), neg_abs_le (y - round y)]

theorem golden_liouville_distZ (k : ℤ) (hk : 1 ≤ k) :
    1 / (3 * (k : ℝ)) ≤ distZ (k * goldenAlpha) :=
  golden_liouville k _ hk

theorem resonance_spacing (k₁ k₂ : ℤ) (h : k₂ < k₁) (Δ : ℝ)
    (h₁ : distZ (k₁ * goldenAlpha) ≤ Δ) (h₂ : distZ (k₂ * goldenAlpha) ≤ Δ) :
    1 ≤ 6 * Δ * ((k₁ - k₂ : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ k₁ - k₂ := by omega
  have hL := golden_liouville_distZ (k₁ - k₂) hk
  have hs := distZ_sub_le (k₁ * goldenAlpha) (k₂ * goldenAlpha)
  have heq : ((k₁ - k₂ : ℤ) : ℝ) * goldenAlpha = k₁ * goldenAlpha - k₂ * goldenAlpha := by
    push_cast
    ring
  rw [heq] at hL
  have hpos : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k₁ - k₂)
  rw [div_le_iff₀ (by linarith)] at hL
  have hm := mul_le_mul_of_nonneg_right
    (show distZ (k₁ * goldenAlpha - k₂ * goldenAlpha) ≤ 2 * Δ by linarith)
    (show (0 : ℝ) ≤ 3 * ((k₁ - k₂ : ℤ) : ℝ) by linarith)
  linarith

theorem fib_golden_form (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination (-1 : ℤ) * ih

theorem geom_sum_norm_le (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (N : ℕ) :
    ‖∑ j ∈ range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  gcongr

theorem abel_summation_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → ℝ) (f : ℕ → E) (N : ℕ) (S : ℝ)
    (hS : ∀ r ≤ N, ‖∑ j ∈ range r, f j‖ ≤ S) :
    ‖∑ j ∈ range N, h j • f j‖ ≤
      S * (|h (N - 1)| + ∑ j ∈ range (N - 1), |h (j + 1) - h j|) := by
  rw [Finset.sum_range_by_parts]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, mul_sum]
  gcongr ?_ + ?_
  · rw [norm_smul, Real.norm_eq_abs]
    nlinarith [hS N le_rfl, abs_nonneg (h (N - 1)), norm_nonneg (∑ j ∈ range N, f j)]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hj' : j + 1 ≤ N := by
      have := mem_range.mp hj
      omega
    nlinarith [hS (j + 1) hj', abs_nonneg (h (j + 1) - h j),
      norm_nonneg (∑ i ∈ range (j + 1), f i)]

theorem wronskian_inversion (a b c d w₁ w₂ cW M : ℝ) (hW : cW ≤ |a * d - b * c|)
    (hM : |a| + |b| + |c| + |d| ≤ M) :
    cW * (|w₁| + |w₂|) ≤ M * max |a * w₁ + b * w₂| |c * w₁ + d * w₂| := by
  have hm1 : |a * w₁ + b * w₂| ≤ max |a * w₁ + b * w₂| |c * w₁ + d * w₂| := le_max_left _ _
  have hm2 : |c * w₁ + d * w₂| ≤ max |a * w₁ + b * w₂| |c * w₁ + d * w₂| := le_max_right _ _
  have hm0 : 0 ≤ max |a * w₁ + b * w₂| |c * w₁ + d * w₂| := le_trans (abs_nonneg _) hm1
  have e1 : |a * d - b * c| * |w₁| ≤ |d| * |a * w₁ + b * w₂| + |b| * |c * w₁ + d * w₂| := by
    rw [← abs_mul, show (a * d - b * c) * w₁ = d * (a * w₁ + b * w₂) - b * (c * w₁ + d * w₂) by
      ring, ← abs_mul, ← abs_mul]
    have q1 := neg_abs_le (d * (a * w₁ + b * w₂))
    have q2 := le_abs_self (d * (a * w₁ + b * w₂))
    have q3 := neg_abs_le (b * (c * w₁ + d * w₂))
    have q4 := le_abs_self (b * (c * w₁ + d * w₂))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e2 : |a * d - b * c| * |w₂| ≤ |c| * |a * w₁ + b * w₂| + |a| * |c * w₁ + d * w₂| := by
    rw [← abs_mul, show (a * d - b * c) * w₂ = a * (c * w₁ + d * w₂) - c * (a * w₁ + b * w₂) by
      ring, ← abs_mul, ← abs_mul]
    have q1 := neg_abs_le (a * (c * w₁ + d * w₂))
    have q2 := le_abs_self (a * (c * w₁ + d * w₂))
    have q3 := neg_abs_le (c * (a * w₁ + b * w₂))
    have q4 := le_abs_self (c * (a * w₁ + b * w₂))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have p1 := mul_le_mul_of_nonneg_left hm1 (abs_nonneg d)
  have p2 := mul_le_mul_of_nonneg_left hm2 (abs_nonneg b)
  have p3 := mul_le_mul_of_nonneg_left hm1 (abs_nonneg c)
  have p4 := mul_le_mul_of_nonneg_left hm2 (abs_nonneg a)
  have p5 := mul_le_mul_of_nonneg_right hW (add_nonneg (abs_nonneg w₁) (abs_nonneg w₂))
  have p6 := mul_le_mul_of_nonneg_right hM hm0
  nlinarith

/-! ## 7. Exact Wronskians (Lemma 6) -/

/-- `N(u) / √(1 - u)^m`. -/
def jetFun (N : ℝ → ℝ) (m : ℕ) (u : ℝ) : ℝ := N u / √(1 - u) ^ m

theorem jetFun_hasDerivAt (N : ℝ → ℝ) (N' u : ℝ) (k : ℕ) (hu : u < 1)
    (hN : HasDerivAt N N' u) :
    HasDerivAt (jetFun N (k + 1))
      ((N' * (1 - u) + ((k : ℝ) + 1) / 2 * N u) / √(1 - u) ^ (k + 3)) u := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have hS : HasDerivAt (fun x => √(1 - x)) (-1 / (2 * √(1 - u))) u :=
    ((hasDerivAt_id' (x := u)).const_sub 1).sqrt hpos.ne'
  have hD := hN.fun_div (hS.fun_pow (k + 1)) (pow_ne_zero _ (Real.sqrt_pos.mpr hpos).ne')
  refine hD.congr_deriv ?_
  have hS2 : √(1 - u) ^ 2 = 1 - u := Real.sq_sqrt hpos.le
  have hS0 : √(1 - u) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [Nat.add_sub_cancel]
  generalize √(1 - u) = S at hS2 hS0 ⊢
  rw [← hS2]
  push_cast
  field_simp
  ring

theorem jet_D_step (N M : ℝ → ℝ) (N' : ℝ) (k : ℕ) (u : ℝ) (hu0 : u ≠ 0) (hu : u < 1)
    (hN : HasDerivAt N N' u)
    (hM : M u = u ^ 2 * (N' * (1 - u) + ((k : ℝ) + 1) / 2 * N u)) :
    HasDerivAt (jetFun N (k + 1)) (jetFun M (k + 3) u / u ^ 2) u := by
  refine (jetFun_hasDerivAt N N' u k hu hN).congr_deriv ?_
  rw [jetFun, hM, eq_div_iff (pow_ne_zero 2 hu0)]
  ring

/-- Numerators of `𝒟^k √(1-u)`, `𝒟 = u² d/du`, over `√(1-u)^(2k+1)`. -/
def gN0 (u : ℝ) : ℝ := 1 - u
/-- First `𝒟`-jet numerator of `√(1-u)`. -/
def gN1 (u : ℝ) : ℝ := (-1 / 2) * u ^ 2 + 1 / 2 * u ^ 3
/-- Second `𝒟`-jet numerator of `√(1-u)`. -/
def gN2 (u : ℝ) : ℝ := (-1) * u ^ 3 + 7 / 4 * u ^ 4 + (-3 / 4) * u ^ 5
/-- Third `𝒟`-jet numerator of `√(1-u)`. -/
def gN3 (u : ℝ) : ℝ := (-3) * u ^ 4 + 15 / 2 * u ^ 5 + (-51 / 8) * u ^ 6 + 15 / 8 * u ^ 7
/-- Numerators of `𝒟^k (u/√(1-u))` over `√(1-u)^(2k+1)`. -/
def sN0 (u : ℝ) : ℝ := u
/-- First `𝒟`-jet numerator of `u/√(1-u)`. -/
def sN1 (u : ℝ) : ℝ := u ^ 2 + (-1 / 2) * u ^ 3
/-- Second `𝒟`-jet numerator of `u/√(1-u)`. -/
def sN2 (u : ℝ) : ℝ := 2 * u ^ 3 + (-2) * u ^ 4 + 3 / 4 * u ^ 5
/-- Third `𝒟`-jet numerator of `u/√(1-u)`. -/
def sN3 (u : ℝ) : ℝ := 6 * u ^ 4 + (-9) * u ^ 5 + 27 / 4 * u ^ 6 + (-15 / 8) * u ^ 7

theorem pow_hasDerivAt_small (u : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u ∧ HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u ∧
      HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u ∧
        HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u :=
  ⟨by simpa using hasDerivAt_pow 2 u, by simpa using hasDerivAt_pow 3 u,
    by simpa using hasDerivAt_pow 4 u, by simpa using hasDerivAt_pow 5 u⟩

theorem jetNumerators_hasDerivAt (u : ℝ) :
    HasDerivAt gN0 (-1) u ∧ HasDerivAt gN1 (-u + 3 / 2 * u ^ 2) u ∧
      HasDerivAt gN2 (-3 * u ^ 2 + 7 * u ^ 3 - 15 / 4 * u ^ 4) u ∧ HasDerivAt sN0 1 u ∧
        HasDerivAt sN1 (2 * u - 3 / 2 * u ^ 2) u ∧
          HasDerivAt sN2 (6 * u ^ 2 - 8 * u ^ 3 + 15 / 4 * u ^ 4) u := by
  obtain ⟨h2, h3, h4, h5⟩ := pow_hasDerivAt_small u
  refine ⟨(hasDerivAt_id' (x := u)).const_sub 1, ?_, ?_, hasDerivAt_id' (x := u), ?_, ?_⟩
  · exact ((h2.const_mul (-1 / 2)).add (h3.const_mul (1 / 2))).congr_deriv (by ring)
  · exact (((h3.const_mul (-1)).add (h4.const_mul (7 / 4))).add
      (h5.const_mul (-3 / 4))).congr_deriv (by ring)
  · exact (h2.add (h3.const_mul (-1 / 2))).congr_deriv (by ring)
  · exact (((h3.const_mul 2).add (h4.const_mul (-2))).add
      (h5.const_mul (3 / 4))).congr_deriv (by ring)

theorem gJet_steps (u : ℝ) (hu0 : 0 < u) (hu : u < 1) :
    HasDerivAt (jetFun gN0 1) (jetFun gN1 3 u / u ^ 2) u ∧
      HasDerivAt (jetFun gN1 3) (jetFun gN2 5 u / u ^ 2) u ∧
        HasDerivAt (jetFun gN2 5) (jetFun gN3 7 u / u ^ 2) u := by
  obtain ⟨d0, d1, d2, -, -, -⟩ := jetNumerators_hasDerivAt u
  refine ⟨jet_D_step gN0 gN1 _ 0 u hu0.ne' hu d0 ?_, jet_D_step gN1 gN2 _ 2 u hu0.ne' hu d1 ?_,
    jet_D_step gN2 gN3 _ 4 u hu0.ne' hu d2 ?_⟩
  · simp only [gN0, gN1, Nat.cast_zero]; ring
  · simp only [gN1, gN2, Nat.cast_ofNat]; ring
  · simp only [gN2, gN3, Nat.cast_ofNat]; ring

theorem sJet_steps (u : ℝ) (hu0 : 0 < u) (hu : u < 1) :
    HasDerivAt (jetFun sN0 1) (jetFun sN1 3 u / u ^ 2) u ∧
      HasDerivAt (jetFun sN1 3) (jetFun sN2 5 u / u ^ 2) u ∧
        HasDerivAt (jetFun sN2 5) (jetFun sN3 7 u / u ^ 2) u := by
  obtain ⟨-, -, -, d0, d1, d2⟩ := jetNumerators_hasDerivAt u
  refine ⟨jet_D_step sN0 sN1 _ 0 u hu0.ne' hu d0 ?_, jet_D_step sN1 sN2 _ 2 u hu0.ne' hu d1 ?_,
    jet_D_step sN2 sN3 _ 4 u hu0.ne' hu d2 ?_⟩
  · simp only [sN0, sN1, Nat.cast_zero]; ring
  · simp only [sN1, sN2, Nat.cast_ofNat]; ring
  · simp only [sN2, sN3, Nat.cast_ofNat]; ring

theorem tau_step (G H : ℝ → ℝ) (q τ : ℝ) (hq : q ≠ 0) (hτ : τ ≠ 0)
    (hG : HasDerivAt G (H (q / τ) / (q / τ) ^ 2) (q / τ)) :
    HasDerivAt (fun t => G (q / t)) (-(1 / q) * H (q / τ)) τ := by
  have hinv : HasDerivAt (fun t => q / t) ((0 * τ - q * 1) / τ ^ 2) τ :=
    (hasDerivAt_const (x := τ) (c := q)).fun_div (hasDerivAt_id' (x := τ)) hτ
  refine (hG.comp τ hinv).congr_deriv ?_
  field_simp
  ring

/-- `g₀(a(τ)) = √(1 - q/τ)` for the paraboloid model `a(τ) = c₀√τ`, `q = ξ₀²/c₀²`. -/
def parabG (q τ : ℝ) : ℝ := √(1 - q / τ)
/-- First `τ`-derivative of `parabG`. -/
def parabG1 (q τ : ℝ) : ℝ := -(1 / q) * jetFun gN1 3 (q / τ)
/-- Second `τ`-derivative of `parabG`. -/
def parabG2 (q τ : ℝ) : ℝ := (1 / q) ^ 2 * jetFun gN2 5 (q / τ)
/-- Third `τ`-derivative of `parabG`. -/
def parabG3 (q τ : ℝ) : ℝ := -(1 / q) ^ 3 * jetFun gN3 7 (q / τ)
/-- `s₀(a(τ)) = K u / √(1-u)` with `u = q/τ` for the paraboloid model. -/
def parabS (K q τ : ℝ) : ℝ := K * jetFun sN0 1 (q / τ)
/-- First `τ`-derivative of `parabS`. -/
def parabS1 (K q τ : ℝ) : ℝ := K * (-(1 / q)) * jetFun sN1 3 (q / τ)
/-- Second `τ`-derivative of `parabS`. -/
def parabS2 (K q τ : ℝ) : ℝ := K * (1 / q) ^ 2 * jetFun sN2 5 (q / τ)
/-- Third `τ`-derivative of `parabS`. -/
def parabS3 (K q τ : ℝ) : ℝ := K * (-(1 / q) ^ 3) * jetFun sN3 7 (q / τ)

theorem parabG_hasDerivAt (q τ : ℝ) (hq : 0 < q) (hτ : q < τ) :
    HasDerivAt (parabG q) (parabG1 q τ) τ ∧ HasDerivAt (parabG1 q) (parabG2 q τ) τ ∧
      HasDerivAt (parabG2 q) (parabG3 q τ) τ := by
  have hτ0 : τ ≠ 0 := (by linarith : (0 : ℝ) < τ).ne'
  have hu0 : 0 < q / τ := div_pos hq (by linarith)
  have hu1 : q / τ < 1 := (div_lt_one (by linarith)).mpr hτ
  obtain ⟨s0', s1', s2'⟩ := gJet_steps (q / τ) hu0 hu1
  refine ⟨?_, ?_, ?_⟩
  · have hfun : parabG q = fun t => jetFun gN0 1 (q / t) := by
      funext t
      simp only [parabG, jetFun, gN0, pow_one]
      exact Real.div_sqrt.symm
    rw [hfun]
    exact tau_step _ _ q τ hq.ne' hτ0 s0'
  · exact ((tau_step _ _ q τ hq.ne' hτ0 s1').const_mul (-(1 / q))).congr_deriv
      (by simp only [parabG2]; ring)
  · exact ((tau_step _ _ q τ hq.ne' hτ0 s2').const_mul ((1 / q) ^ 2)).congr_deriv
      (by simp only [parabG3]; ring)

theorem parabS_hasDerivAt (K q τ : ℝ) (hq : 0 < q) (hτ : q < τ) :
    HasDerivAt (parabS K q) (parabS1 K q τ) τ ∧ HasDerivAt (parabS1 K q) (parabS2 K q τ) τ ∧
      HasDerivAt (parabS2 K q) (parabS3 K q τ) τ := by
  have hτ0 : τ ≠ 0 := (by linarith : (0 : ℝ) < τ).ne'
  have hu0 : 0 < q / τ := div_pos hq (by linarith)
  have hu1 : q / τ < 1 := (div_lt_one (by linarith)).mpr hτ
  obtain ⟨s0', s1', s2'⟩ := sJet_steps (q / τ) hu0 hu1
  refine ⟨?_, ?_, ?_⟩
  · exact ((tau_step _ _ q τ hq.ne' hτ0 s0').const_mul K).congr_deriv
      (by simp only [parabS1]; ring)
  · exact ((tau_step _ _ q τ hq.ne' hτ0 s1').const_mul (K * (-(1 / q)))).congr_deriv
      (by simp only [parabS2]; ring)
  · exact ((tau_step _ _ q τ hq.ne' hτ0 s2').const_mul (K * (1 / q) ^ 2)).congr_deriv
      (by simp only [parabS3]; ring)

theorem jet_wronskian_polynomial (u : ℝ) :
    sN2 u * gN3 u - gN2 u * sN3 u = 3 / 16 * u ^ 8 * (8 * (1 - u) + u ^ 2) * (1 - u) := by
  simp only [sN2, gN3, gN2, sN3]
  ring

theorem paraboloid_wronskian (K q τ : ℝ) (hq : 0 < q) (hτ : q < τ) :
    parabS2 K q τ * parabG3 q τ - parabG2 q τ * parabS3 K q τ =
      -(3 * K * q ^ 3 / (16 * τ ^ 8)) * (8 * (1 - q / τ) + (q / τ) ^ 2) / (1 - q / τ) ^ 5 := by
  have hτ0 : 0 < τ := by linarith
  have hu1 : q / τ < 1 := (div_lt_one hτ0).mpr hτ
  have h1u : 0 < 1 - q / τ := by linarith
  have hS2 : √(1 - q / τ) ^ 2 = 1 - q / τ := Real.sq_sqrt h1u.le
  have hq0 : q ≠ 0 := hq.ne'
  have hτ0' : τ ≠ 0 := hτ0.ne'
  have h1u0 : 1 - q / τ ≠ 0 := h1u.ne'
  calc _ = -(K / q ^ 5) * (sN2 (q / τ) * gN3 (q / τ) - gN2 (q / τ) * sN3 (q / τ))
        / (√(1 - q / τ) ^ 2) ^ 6 := by
        simp only [parabS2, parabG3, parabG2, parabS3, jetFun]
        ring
    _ = _ := by
        rw [jet_wronskian_polynomial, hS2]
        generalize 1 - q / τ = X at h1u0 ⊢
        field_simp

theorem paraboloid_wronskian_neg (K q τ : ℝ) (hK : 0 < K) (hq : 0 < q) (hτ : q < τ) :
    parabS2 K q τ * parabG3 q τ - parabG2 q τ * parabS3 K q τ < 0 := by
  rw [paraboloid_wronskian K q τ hq hτ]
  have hτ0 : 0 < τ := by linarith
  have h1u : 0 < 1 - q / τ := by linarith [(div_lt_one hτ0).mpr hτ]
  have h8 : 0 < 8 * (1 - q / τ) + (q / τ) ^ 2 := by nlinarith [sq_nonneg (q / τ)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) h8)
    (pow_pos h1u 5)

theorem paraboloid_model_profiles (c τ : ℝ) (hc : 0 < c) (hτ : xi0 ^ 2 / c ^ 2 < τ) :
    g0 (c * √τ) = parabG (xi0 ^ 2 / c ^ 2) τ ∧
      s0 (c * √τ) = parabS (xi0 / (c ^ 2 * (xi0 ^ 2 / c ^ 2))) (xi0 ^ 2 / c ^ 2) τ := by
  have hx : xi0 ≠ 0 := by norm_num [xi0]
  have hq : 0 < xi0 ^ 2 / c ^ 2 := by positivity
  have hτ0 : 0 < τ := lt_trans hq hτ
  have ha2 : (c * √τ) ^ 2 = c ^ 2 * τ := by rw [mul_pow, Real.sq_sqrt hτ0.le]
  have h1 : g0 (c * √τ) = parabG (xi0 ^ 2 / c ^ 2) τ := by
    simp only [g0, parabG]
    rw [ha2, div_div]
  refine ⟨h1, ?_⟩
  have hu1 : 0 < 1 - xi0 ^ 2 / c ^ 2 / τ := by
    rw [sub_pos, div_lt_one hτ0]
    exact hτ
  have hS0 : √(1 - xi0 ^ 2 / c ^ 2 / τ) ≠ 0 := (Real.sqrt_pos.mpr hu1).ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hτ0' : τ ≠ 0 := hτ0.ne'
  rw [show s0 (c * √τ) = xi0 / ((c * √τ) ^ 2 * g0 (c * √τ)) from rfl, h1, ha2]
  simp only [parabS, parabG, jetFun, sN0, pow_one]
  field_simp

/-- Sphere Wronskian polynomial `P_sph(x, q)` (Lemma 6(1)). -/
def Psph (x q : ℝ) : ℝ :=
  2 * x * (15 - 20 * x + 8 * x ^ 2) - 4 * q * (6 - 5 * x + 2 * x ^ 2) + 2 * q ^ 2 * (4 - x)

theorem Psph_lower (x q : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) :
    6 * x - 24 * q ≤ Psph x q := by
  have h : Psph x q - (6 * x - 24 * q)
      = 8 * x * (1 - x) * (3 - 2 * x) + 4 * q * x * (5 - 2 * x) + 2 * q ^ 2 * (4 - x) := by
    simp only [Psph]
    ring
  have a1 : 0 ≤ 1 - x := by linarith
  have a2 : 0 ≤ 3 - 2 * x := by linarith
  have a3 : 0 ≤ 5 - 2 * x := by linarith
  have a4 : 0 ≤ 4 - x := by linarith
  have hnn : 0 ≤ 8 * x * (1 - x) * (3 - 2 * x) + 4 * q * x * (5 - 2 * x) + 2 * q ^ 2 * (4 - x) :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) a1) a2)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq) hx0) a3))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q)) a4)
  linarith

theorem Psph_pos_box (x q : ℝ) (hx0 : 17 / 25 ≤ x) (hx1 : x ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 9 / 100) : 48 / 25 ≤ Psph x q := by
  have := Psph_lower x q (by linarith) hx1 hq0
  linarith

theorem sphere_wronskian_pos (ξ lam x q : ℝ) (hξ : 0 < ξ) (hlam : 0 < lam) (hq : 0 < q)
    (hqx : q < x) (hx1 : x < 1) (hx0 : 17 / 25 ≤ x) (hq1 : q ≤ 9 / 100) :
    0 < ξ * q ^ 2 * √(1 - x) / (lam ^ 2 * (x * √x) * (x - q) ^ 5) * Psph x q := by
  have hP := Psph_pos_box x q hx0 hx1.le hq.le hq1
  have hxpos : 0 < x := by linarith
  refine mul_pos (div_pos (mul_pos (mul_pos hξ (pow_pos hq 2))
    (Real.sqrt_pos.mpr (by linarith))) (mul_pos (mul_pos (pow_pos hlam 2)
    (mul_pos hxpos (Real.sqrt_pos.mpr hxpos))) (pow_pos (sub_pos.mpr hqx) 5))) (by linarith)

/-! ## 8. Round spheres: chart scales and latitude geometry -/

theorem sphere_scale_bounds (R : ℝ) (hR : 2000 ≤ R) :
    1 ≤ 2 * π * R / (2 * (⌊π * R⌋ : ℝ)) ∧ 2 * π * R / (2 * (⌊π * R⌋ : ℝ)) ≤ 101 / 100 := by
  have h1 := Int.floor_le (π * R)
  have h2 := Int.lt_floor_add_one (π * R)
  have hπR : 6000 ≤ π * R := by nlinarith [Real.pi_gt_three]
  have hF : (0 : ℝ) < 2 * (⌊π * R⌋ : ℝ) := by linarith
  constructor
  · rw [le_div_iff₀ hF]
    linarith
  · rw [div_le_iff₀ hF]
    linarith

theorem sphere_warp_range (lam τ : ℝ) (hl₁ : 1 ≤ lam) (hl₂ : lam ≤ 101 / 100)
    (hτ₁ : 3 / 20 ≤ τ) (hτ₂ : τ ≤ 3 / 5) :
    4 / 5 ≤ lam * Real.cos τ ∧ lam * Real.cos τ ≤ 101 / 100 ∧ -(lam * Real.cos τ) ≤ -(4 / 5) := by
  have hb := Real.cos_bound (x := τ) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ)] at hb
  obtain ⟨hb1, -⟩ := abs_le.mp hb
  have t2 : τ ^ 2 ≤ 9 / 25 := by nlinarith
  have t4 : τ ^ 4 ≤ 81 / 625 := by nlinarith [sq_nonneg τ]
  have hcos : 81 / 100 ≤ Real.cos τ := by nlinarith
  have hc1 := Real.cos_le_one τ
  have m1 := mul_le_mul_of_nonneg_right hl₁ (by linarith : (0 : ℝ) ≤ Real.cos τ)
  have m2 := mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ lam)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem sphere_latitude_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m v : E) (hm : ‖m‖ = 1) (hv : ‖v‖ = 1) (hmv : inner ℝ m v = 0) (c t : ℝ) :
    inner ℝ (Real.cos t • m + Real.sin t • v) (Real.sin c • m + Real.cos c • v)
      = Real.sin (c + t) := by
  have hvm : inner ℝ v m = 0 := by rw [real_inner_comm]; exact hmv
  have hmm : inner ℝ m m = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hmm, hvv, hmv, hvm]
  rw [Real.sin_add]
  ring

theorem sphere_chart_clairaut {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N m v e : E) (c δ : ℝ) (hNm : inner ℝ N m = 0) (hNv : inner ℝ N v = 0) (hN : ‖N‖ = 1)
    (he : ‖e - (Real.sin c • m + Real.cos c • v)‖ ≤ δ) : |inner ℝ N e| ≤ δ := by
  have h0 : inner ℝ N (Real.sin c • m + Real.cos c • v) = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hNm, hNv]
    ring
  have h1 : inner ℝ N e = inner ℝ N (e - (Real.sin c • m + Real.cos c • v)) := by
    rw [inner_sub_right, h0, sub_zero]
  rw [h1]
  calc _ ≤ ‖N‖ * ‖e - (Real.sin c • m + Real.cos c • v)‖ := abs_real_inner_le_norm _ _
    _ ≤ δ := by rw [hN, one_mul]; exact he

theorem sphere_clairaut_numeric :
    (101 / 100 : ℝ) * (1 / 20) < xi0 ∧ (101 / 100 : ℝ) * (1 / 20) + 101 / 100 * (1 / 10) < 4 / 25 ∧
      (4 / 25 : ℝ) < xi0 := by
  norm_num [xi0]

/-! ## 9. The paraboloid `z = x² + y²` -/

/-- Meridional arclength `y(r) = ½ r √(1 + 4r²) + ¼ arsinh(2r)`. -/
def yOfR (r : ℝ) : ℝ := 1 / 2 * r * √(1 + 4 * r ^ 2) + 1 / 4 * Real.arsinh (2 * r)

theorem yOfR_hasDerivAt (r : ℝ) : HasDerivAt yOfR (√(1 + 4 * r ^ 2)) r := by
  have hpos : 0 < 1 + 4 * r ^ 2 := by positivity
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hsq : HasDerivAt (fun x => √(1 + 4 * x ^ 2)) (4 * (2 * r) / (2 * √(1 + 4 * r ^ 2))) r :=
    ((h2.const_mul 4).const_add 1).sqrt hpos.ne'
  have hprod := ((hasDerivAt_id' (x := r)).const_mul (1 / 2)).mul hsq
  have harc := ((Real.hasDerivAt_arsinh (2 * r)).comp r
    ((hasDerivAt_id' (x := r)).const_mul 2)).const_mul (1 / 4)
  refine (hprod.add harc).congr_deriv ?_
  have hS2 : √(1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt hpos.le
  have hS0 : √(1 + 4 * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [show (1 : ℝ) + (2 * r) ^ 2 = 1 + 4 * r ^ 2 by ring]
  generalize √(1 + 4 * r ^ 2) = S at hS2 hS0 ⊢
  calc _ = (S ^ 2 + (1 + 4 * r ^ 2)) / (2 * S) := by
        field_simp
        ring
    _ = S := by
        rw [← hS2]
        field_simp
        ring

theorem yOfR_gt_sq (r : ℝ) (hr : 0 < r) : r ^ 2 < yOfR r := by
  have hS2 : √(1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ √(1 + 4 * r ^ 2) := Real.sqrt_nonneg _
  have hgt : 2 * r < √(1 + 4 * r ^ 2) := by nlinarith
  have harc : 0 ≤ Real.arsinh (2 * r) := Real.arsinh_nonneg_iff.mpr (by linarith)
  have hm := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < 1 / 2 * r)
  unfold yOfR
  nlinarith

theorem sqrt_one_add_sq_sub_one_le (s : ℝ) : √(1 + s ^ 2) - 1 ≤ s ^ 2 / 2 := by
  have : √(1 + s ^ 2) ≤ 1 + s ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (s ^ 2)]
  linarith

theorem tree_branch_slope (k : ℕ) (r : ℝ) (hr : r ≤ 2 ^ (k + 1)) :
    r * (π / 2 ^ k / (3 * 4 ^ k)) ≤ 2 * π / (3 * 4 ^ k) := by
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  calc r * (π / 2 ^ k / (3 * 4 ^ k)) ≤ 2 ^ (k + 1) * (π / 2 ^ k / (3 * 4 ^ k)) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
    _ = 2 * π / (3 * 4 ^ k) := by
        rw [h2]
        field_simp

theorem tree_branch_edge (k : ℕ) (hk : 9 ≤ k) : 2 * π / (3 * 4 ^ k) < 1 / 100 := by
  have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
  norm_num at h4
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2]

theorem geom_quarter_sum (n : ℕ) : ∑ i ∈ range n, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
  have h : ∀ n : ℕ, ∑ i ∈ range n, (1 / 4 : ℝ) ^ i + 4 / 3 * (1 / 4) ^ n = 4 / 3 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  have h0 : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith [h n]

theorem tree_climb_excess (k₀ : ℕ) (hk : 9 ≤ k₀) (n : ℕ) :
    ∑ i ∈ range n, 3 * 4 ^ (k₀ + i) * (√(1 + (2 * π / (3 * 4 ^ (k₀ + i))) ^ 2) - 1) < 1 / 100 := by
  have hterm : ∀ i ∈ range n, 3 * (4 : ℝ) ^ (k₀ + i) * (√(1 + (2 * π / (3 * 4 ^ (k₀ + i))) ^ 2) - 1)
      ≤ 2 * π ^ 2 / (3 * 4 ^ k₀) * (1 / 4) ^ i := by
    intro i _
    calc 3 * (4 : ℝ) ^ (k₀ + i) * (√(1 + (2 * π / (3 * 4 ^ (k₀ + i))) ^ 2) - 1)
        ≤ 3 * (4 : ℝ) ^ (k₀ + i) * ((2 * π / (3 * 4 ^ (k₀ + i))) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (sqrt_one_add_sq_sub_one_le _) (by positivity)
      _ = 2 * π ^ 2 / (3 * 4 ^ k₀) * (1 / 4) ^ i := by
          rw [pow_add, one_div_pow]
          field_simp
  have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
  norm_num at h4
  have hπ2 : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hc : 0 ≤ 2 * π ^ 2 / (3 * 4 ^ k₀) := by positivity
  calc _ ≤ ∑ i ∈ range n, 2 * π ^ 2 / (3 * 4 ^ k₀) * (1 / 4 : ℝ) ^ i := sum_le_sum hterm
    _ = 2 * π ^ 2 / (3 * 4 ^ k₀) * ∑ i ∈ range n, (1 / 4 : ℝ) ^ i := by rw [mul_sum]
    _ ≤ 2 * π ^ 2 / (3 * 4 ^ k₀) * (4 / 3) := mul_le_mul_of_nonneg_left (geom_quarter_sum n) hc
    _ < 1 / 100 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

theorem ellipse_minor_bound (s h c A : ℝ)
    (hsum : √((s + c) ^ 2 + h ^ 2) + √((s - c) ^ 2 + h ^ 2) ≤ 2 * A) : h ^ 2 ≤ A ^ 2 - c ^ 2 := by
  have hN1 : √((s + c) ^ 2 + h ^ 2) ^ 2 = (s + c) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hN2 : √((s - c) ^ 2 + h ^ 2) ^ 2 = (s - c) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hN10 : 0 ≤ √((s + c) ^ 2 + h ^ 2) := Real.sqrt_nonneg _
  have hN20 : 0 ≤ √((s - c) ^ 2 + h ^ 2) := Real.sqrt_nonneg _
  generalize √((s + c) ^ 2 + h ^ 2) = N₁ at hN1 hN10 hsum
  generalize √((s - c) ^ 2 + h ^ 2) = N₂ at hN2 hN20 hsum
  have hP2 : (N₁ * N₂) ^ 2 = ((s + c) ^ 2 + h ^ 2) * ((s - c) ^ 2 + h ^ 2) := by
    rw [mul_pow, hN1, hN2]
  have hX : (c ^ 2 - s ^ 2 + h ^ 2) ^ 2 ≤ (N₁ * N₂) ^ 2 := by
    rw [hP2]
    nlinarith [sq_nonneg (s * h)]
  have hP0 : 0 ≤ N₁ * N₂ := mul_nonneg hN10 hN20
  have hP : c ^ 2 - s ^ 2 + h ^ 2 ≤ N₁ * N₂ := by nlinarith
  have hsq := mul_self_le_mul_self (add_nonneg hN10 hN20) hsum
  nlinarith

theorem ellipse_excursion (s h d C K : ℝ) (hC : 0 ≤ C) (hd : d ≤ 100 * K)
    (hsum : √((s + d / 2) ^ 2 + h ^ 2) + √((s - d / 2) ^ 2 + h ^ 2) ≤ d + 3 * C) :
    4 * h ^ 2 ≤ 600 * C * K + 9 * C ^ 2 := by
  have := ellipse_minor_bound s h (d / 2) ((d + 3 * C) / 2) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hd hC]

theorem dip_fraction (y : ℝ) (hy : 1000 ≤ y) : π / 2 * √y ≤ y / 20 := by
  have hs2 : √y ^ 2 = y := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √y := Real.sqrt_nonneg y
  have hs : 316 / 10 ≤ √y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hs) hs0, mul_nonneg (sub_nonneg.2 Real.pi_lt_d2.le) hs0]

theorem clairaut_threshold_numeric : 2 * π / (225 / 1000) < 28 := by
  rw [div_lt_iff₀ (by norm_num)]
  linarith [Real.pi_lt_d4]

theorem annulus_clairaut_numeric :
    82 / 100 * (225 / 1000) * √(4 / 3) < 214 / 1000 ∧ (214 / 1000 : ℝ) < xi0 := by
  have h : √(4 / 3 : ℝ) < 11548 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · linarith
  · norm_num [xi0]

theorem annulus_overlap_numeric :
    (3 / 2 : ℝ) < (4 / 3) ^ 2 ∧ (2 : ℝ) * (4 / 3) < 3 / 2 * (4 / 3) ^ 3 := by
  norm_num

theorem case4_threshold (y : ℝ) (hy : 784 < y) : 28 * √y < y := by
  have hs2 : √y ^ 2 = y := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √y := Real.sqrt_nonneg y
  have hs : 28 < √y := by nlinarith
  nlinarith

theorem band_margin (y₁ yl h : ℝ) (hl₁ : yl ≤ y₁ - 68 * h) (hl₂ : y₁ - 68 * h < yl + 64 * h) :
    yl + 64 * h ≤ y₁ - 4 * h ∧ y₁ + 56 * h < yl + 188 * h := by
  constructor <;> linarith

theorem flat_band_numeric : (256 : ℝ) / (2 * (78 / 100)) < 165 ∧ 3 / 10 < π / 8 * (78 / 100) := by
  constructor
  · norm_num
  · linarith [Real.pi_gt_d2]

end

end BuragoIvanovMetricGraphApproximation
