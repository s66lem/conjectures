import Mathlib

/-!
# Mass-symmetric 2-type tori lying fully in `S⁸(1)` (Chen's Problem 7)

B.-Y. Chen (arXiv:1307.6582, Section 3.3, Problem 7) asked whether mass-symmetric 2-type surfaces
lie fully in an even-dimensional hypersphere. For `q ≥ 2` the accompanying paper builds tori
`x = x_p + x_q : T² → S⁸(1) ⊂ 𝔼⁹` from the Jacobi elliptic functions `sn, cn, dn` with modulus
`k² = (q² - 1)/(q (q + 2))`, and deformations lying in `S¹⁰(1)` and `S¹²(1)`.

## What is formalized

Every identity is proved for an arbitrary triple `(s, c, d)` of real functions solving the Jacobi
system `s' = c d`, `c' = -s d`, `d' = -k² s c`, `s² + c² = 1`, `d² + k² s² = 1` (`JacobiSystem`);
derivatives in `t` and `θ` are Mathlib's `deriv`.

* Lamé identities for `sn, cn, dn, sn² - c₀, cn dn, sn dn, sn cn` (`lame_*`).
* `|x|² = 1`, `|x_p|² = 3/4`, `|x_q|² = 1/4`, `x_p ⊥ x_q`, `x = x_p + x_q`.
* Induced metric `y_q (dt² + q (q+2) dθ²)` with `y_q > 0` (`chen_metric_*`).
* `Δ x_p = (4/3) x_p` and `Δ x_q = 4 x_q` for the Laplace–Beltrami operator of that metric.
* Mean curvature vectors, the second fundamental form along `H'`, the traceless part
  `A_{H'} - |H'|² I = diag(-1/((q+2) y_q), 1/((q+2) y_q))`, a nonzero normal derivative
  `∇^⊥_{∂t} H'`, and at points with `sn = 0` a three-dimensional first normal space and a nonzero
  commutator entry of `[A_{H'}, A_η]`.
* Gauss curvature `K = 2/3 - 4 q²/(3 (q+1) (q - (q-1) sn²)³)`, its extremes, and strict monotonicity
  of the minimum in `q` (pairwise non-isometry).
* Fullness of `x` in `𝔼⁹`, given points where `sn = 0` and `sn = 1`.
* The deformation family in `𝔼¹³`: sphere condition, metric, Laplacian, parameter ranges.

## Not formalized

Existence and periodicity of `sn, cn, dn`; global injectivity and the quotient torus for odd `q`;
the integral form of mass-symmetry (Green's theorem); the Ricci equation relating the commutator to
`R^⊥`; fullness of the deformations; minimality of `S⁸` (it relies on Barros–Chen 1987 and
Hasanis–Vlachos 1996).
-/

noncomputable section

namespace ChenTwoTypeEvenSphereTori

open Real

/-! ## Parameters -/

/-- Squared elliptic modulus `k² = (q² - 1)/(q (q + 2))`. -/
def k2 (q : ℝ) : ℝ := (q ^ 2 - 1) / (q * (q + 2))

/-- The constant `c₀` of the `θ`-invariant mode `sn² - c₀`. -/
def c0 (q : ℝ) : ℝ := (q + 2) / (3 * (q + 1))

/-- `λ_p y_q` as a function of `σ = sn²`. -/
def ep (q σ : ℝ) : ℝ := 2 * (q + 1) / (q + 2) - 2 * k2 q * σ

/-- Conformal factor `y_q` as a function of `σ = sn²`. -/
def yq (q σ : ℝ) : ℝ := 3 * (q + 1) / (2 * q * (q + 2)) * (q - (q - 1) * σ)

/-- Amplitude `A_p = √3/2`. -/
def Ap : ℝ := Real.sqrt 3 / 2

/-- Amplitude `B₀`. -/
def B0 (q : ℝ) : ℝ := 3 * (q ^ 2 - 1) / (2 * (q + 2) * (2 * q + 1))

/-- Amplitude `B₁`. -/
def B1 (q : ℝ) : ℝ := Real.sqrt (3 * q * (q + 2)) / (2 * (2 * q + 1))

/-- Amplitude `B₂`. -/
def B2 (q : ℝ) : ℝ := Real.sqrt (3 * q / (q + 2)) / 2

private theorem q_facts {q : ℝ} (hq : 1 < q) :
    q ≠ 0 ∧ q + 2 ≠ 0 ∧ q + 1 ≠ 0 ∧ 2 * q + 1 ≠ 0 :=
  ⟨(by linarith : (0 : ℝ) < q).ne', (by linarith : (0 : ℝ) < q + 2).ne',
    (by linarith : (0 : ℝ) < q + 1).ne', (by linarith : (0 : ℝ) < 2 * q + 1).ne'⟩

theorem k2_pos {q : ℝ} (hq : 1 < q) : 0 < k2 q := by
  unfold k2
  apply div_pos <;> nlinarith

theorem k2_lt_one {q : ℝ} (hq : 1 < q) : k2 q < 1 := by
  unfold k2
  rw [div_lt_one (by nlinarith)]
  nlinarith

theorem one_sub_k2 {q : ℝ} (hq : 1 < q) : 1 - k2 q = (2 * q + 1) / (q * (q + 2)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  unfold k2
  field_simp
  ring

theorem four_mul_yq {q : ℝ} (hq : 1 < q) (σ : ℝ) : 4 * yq q σ = 3 * ep q σ := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  unfold yq ep k2
  field_simp
  ring

theorem yq_pos {q σ : ℝ} (hq : 1 < q) (hσ : σ ≤ 1) : 0 < yq q σ := by
  unfold yq
  apply mul_pos
  · apply div_pos (by linarith)
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hσ) (by linarith : (0 : ℝ) ≤ q - 1)]

theorem ep_pos {q σ : ℝ} (hq : 1 < q) (hσ : σ ≤ 1) : 0 < ep q σ := by
  have h1 := four_mul_yq hq σ
  have h2 := yq_pos hq hσ
  linarith

theorem Ap_sq : Ap ^ 2 = 3 / 4 := by
  unfold Ap
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem Ap_pos : 0 < Ap := by
  unfold Ap
  positivity

theorem B0_pos {q : ℝ} (hq : 1 < q) : 0 < B0 q := by
  unfold B0
  apply div_pos <;> nlinarith

theorem B1_sq {q : ℝ} (hq : 1 < q) : B1 q ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2) := by
  unfold B1
  rw [div_pow, Real.sq_sqrt (by nlinarith)]
  ring

theorem B1_pos {q : ℝ} (hq : 1 < q) : 0 < B1 q := by
  unfold B1
  exact div_pos (Real.sqrt_pos.2 (by nlinarith)) (by linarith)

theorem B2_sq {q : ℝ} (hq : 1 < q) : B2 q ^ 2 = 3 * q / (4 * (q + 2)) := by
  unfold B2
  rw [div_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), div_div]
  congr 1
  ring

theorem B2_pos {q : ℝ} (hq : 1 < q) : 0 < B2 q := by
  unfold B2
  exact div_pos (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))) two_pos

/-! ## Solutions of the Jacobi elliptic system -/

/-- `(s, c, d)` solves the Jacobi system with parameter `m = k²`; `(sn, cn, dn)` is one solution. -/
structure JacobiSystem (m : ℝ) (s c d : ℝ → ℝ) : Prop where
  deriv_sn : ∀ t, HasDerivAt s (c t * d t) t
  deriv_cn : ∀ t, HasDerivAt c (-(s t * d t)) t
  deriv_dn : ∀ t, HasDerivAt d (-(m * s t * c t)) t
  sn_sq_add_cn_sq : ∀ t, s t ^ 2 + c t ^ 2 = 1
  dn_sq_add : ∀ t, d t ^ 2 + m * s t ^ 2 = 1

private theorem hasDerivAt_sq' {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun x => f x ^ 2) (2 * f t * f') t := by
  have h2 := h.fun_mul h
  have e : (fun x => f x * f x) = fun x => f x ^ 2 := funext fun x => (sq (f x)).symm
  rw [e] at h2
  exact h2.congr_deriv (by ring)

/-- The two algebraic identities are first integrals of the differential system. -/
theorem jacobiSystem_of_initial {m : ℝ} {s c d : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (c t * d t) t) (hc : ∀ t, HasDerivAt c (-(s t * d t)) t)
    (hd : ∀ t, HasDerivAt d (-(m * s t * c t)) t) (t₀ : ℝ)
    (h1 : s t₀ ^ 2 + c t₀ ^ 2 = 1) (h2 : d t₀ ^ 2 + m * s t₀ ^ 2 = 1) :
    JacobiSystem m s c d := by
  have key : ∀ f : ℝ → ℝ, (∀ t, HasDerivAt f 0 t) → ∀ t, f t = f t₀ := fun f hf t =>
    is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).deriv) t t₀
  refine ⟨hs, hc, hd, fun t => ?_, fun t => ?_⟩
  · have e : s t ^ 2 + c t ^ 2 = s t₀ ^ 2 + c t₀ ^ 2 :=
      key (fun t => s t ^ 2 + c t ^ 2)
        (fun t => ((hasDerivAt_sq' (hs t)).fun_add (hasDerivAt_sq' (hc t))).congr_deriv (by ring)) t
    rw [e, h1]
  · have e : d t ^ 2 + m * s t ^ 2 = d t₀ ^ 2 + m * s t₀ ^ 2 :=
      key (fun t => d t ^ 2 + m * s t ^ 2)
        (fun t => ((hasDerivAt_sq' (hd t)).fun_add
          ((hasDerivAt_sq' (hs t)).const_mul m)).congr_deriv (by ring)) t
    rw [e, h2]

theorem sn_sq_le_one {m : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem m s c d) (t : ℝ) :
    s t ^ 2 ≤ 1 := by
  nlinarith [hJ.sn_sq_add_cn_sq t, sq_nonneg (c t)]

section Profiles

variable {m : ℝ} {s c d : ℝ → ℝ}

theorem hasDerivAt_cn_dn (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => c t * d t) (-(s t * d t ^ 2) - m * s t * c t ^ 2) t :=
  ((hJ.deriv_cn t).fun_mul (hJ.deriv_dn t)).congr_deriv (by ring)

theorem hasDerivAt_neg_sn_dn (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => -(s t * d t)) (-(c t * d t ^ 2) + m * s t ^ 2 * c t) t :=
  (((hJ.deriv_sn t).fun_mul (hJ.deriv_dn t)).fun_neg).congr_deriv (by ring)

theorem hasDerivAt_neg_sn_cn (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => -(m * s t * c t)) (-(m * (c t ^ 2 * d t - s t ^ 2 * d t))) t :=
  ((((hJ.deriv_sn t).const_mul m).fun_mul (hJ.deriv_cn t)).fun_neg).congr_deriv (by ring)

theorem hasDerivAt_sn_sq_sub (hJ : JacobiSystem m s c d) (a t : ℝ) :
    HasDerivAt (fun t => s t ^ 2 - a) (2 * s t * c t * d t) t :=
  ((hasDerivAt_sq' (hJ.deriv_sn t)).sub_const a).congr_deriv (by ring)

theorem hasDerivAt_two_sn_cn_dn (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => 2 * s t * c t * d t)
      (2 * (c t ^ 2 * d t ^ 2 - s t ^ 2 * d t ^ 2 - m * s t ^ 2 * c t ^ 2)) t :=
  ((((hJ.deriv_sn t).const_mul 2).fun_mul (hJ.deriv_cn t)).fun_mul (hJ.deriv_dn t)).congr_deriv
    (by ring)

theorem hasDerivAt_cn_dn' (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => -(s t * d t ^ 2) - m * s t * c t ^ 2)
      (-(c t * d t ^ 3) - m * c t ^ 3 * d t + 4 * m * s t ^ 2 * c t * d t) t :=
  ((((hJ.deriv_sn t).fun_mul (hasDerivAt_sq' (hJ.deriv_dn t))).fun_neg).fun_sub
    (((hJ.deriv_sn t).const_mul m).fun_mul (hasDerivAt_sq' (hJ.deriv_cn t)))).congr_deriv (by ring)

theorem hasDerivAt_sn_dn (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => s t * d t) (c t * d t ^ 2 - m * s t ^ 2 * c t) t :=
  ((hJ.deriv_sn t).fun_mul (hJ.deriv_dn t)).congr_deriv (by ring)

theorem hasDerivAt_sn_dn' (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => c t * d t ^ 2 - m * s t ^ 2 * c t)
      (-(s t * d t ^ 3) - 4 * m * s t * c t ^ 2 * d t + m * s t ^ 3 * d t) t :=
  (((hJ.deriv_cn t).fun_mul (hasDerivAt_sq' (hJ.deriv_dn t))).fun_sub
    (((hasDerivAt_sq' (hJ.deriv_sn t)).const_mul m).fun_mul (hJ.deriv_cn t))).congr_deriv (by ring)

theorem hasDerivAt_sn_cn (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => s t * c t) (c t ^ 2 * d t - s t ^ 2 * d t) t :=
  ((hJ.deriv_sn t).fun_mul (hJ.deriv_cn t)).congr_deriv (by ring)

theorem hasDerivAt_sn_cn' (hJ : JacobiSystem m s c d) (t : ℝ) :
    HasDerivAt (fun t => c t ^ 2 * d t - s t ^ 2 * d t)
      (-(4 * s t * c t * d t ^ 2) - m * s t * c t ^ 3 + m * s t ^ 3 * c t) t :=
  (((hasDerivAt_sq' (hJ.deriv_cn t)).fun_mul (hJ.deriv_dn t)).fun_sub
    ((hasDerivAt_sq' (hJ.deriv_sn t)).fun_mul (hJ.deriv_dn t))).congr_deriv (by ring)

end Profiles

/-! ## Derivatives, the Laplace–Beltrami operator and the Euclidean inner product -/

/-- `∂_t F`. -/
def dT (F : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ := deriv (fun t' => F t' θ) t

/-- `∂_θ F`. -/
def dTh (F : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ := deriv (fun θ' => F t θ') θ

/-- Laplace–Beltrami operator (positive spectrum) of `g = y(t) (dt² + A dθ²)`:
`Δ F = -(1/y) (∂_t² F + (1/A) ∂_θ² F)`. -/
def lap (A : ℝ) (y : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  -(1 / y t) * (dT (dT F) t θ + 1 / A * dTh (dTh F) t θ)

/-- Euclidean inner product on `ℝⁿ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

/-- The `i`-th coordinate function of a map `X : ℝ² → ℝⁿ`. -/
def coord {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (i : Fin n) : ℝ → ℝ → ℝ := fun t θ => X t θ i

/-- `X_t`. -/
def pT {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ := fun i => dT (coord X i) t θ

/-- `X_θ`. -/
def pTh {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ := fun i => dTh (coord X i) t θ

/-- `X_tt`. -/
def pTT {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  fun i => dT (dT (coord X i)) t θ

/-- `X_tθ = ∂_θ ∂_t X`. -/
def pTTh {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  fun i => dTh (dT (coord X i)) t θ

/-- `X_θθ`. -/
def pThTh {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  fun i => dTh (dTh (coord X i)) t θ

/-- `Δ X`, coordinatewise. -/
def lapV {n : ℕ} (A : ℝ) (y : ℝ → ℝ) (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  fun i => lap A y (coord X i) t θ

/-- Mean curvature vector `H = -(1/2) Δ X` in `𝔼ⁿ` (Beltrami's formula). -/
def meanCurv {n : ℕ} (A : ℝ) (y : ℝ → ℝ) (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  (-(1 / 2 : ℝ)) • lapV A y X t θ

theorem dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

theorem dot_add_smul_left {n : ℕ} (u v w : Fin n → ℝ) (r : ℝ) :
    dot (u + r • v) w = dot u w + r * dot v w := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem dot_add_smul_right {n : ℕ} (u v w : Fin n → ℝ) (r : ℝ) :
    dot w (u + r • v) = dot w u + r * dot w v := by
  rw [dot_comm, dot_add_smul_left, dot_comm u w, dot_comm v w]

theorem dot_add_smul_self {n : ℕ} (u v : Fin n → ℝ) (r : ℝ) :
    dot (u + r • v) (u + r • v) = dot u u + 2 * r * dot u v + r ^ 2 * dot v v := by
  rw [dot_add_smul_left, dot_add_smul_right, dot_add_smul_right, dot_comm v u]
  ring

private theorem hasDerivAt_cos_mul (m θ : ℝ) :
    HasDerivAt (fun x => cos (m * x)) (-(m * sin (m * θ))) θ :=
  (((hasDerivAt_id' θ).const_mul m).cos).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (m θ : ℝ) :
    HasDerivAt (fun x => sin (m * x)) (m * cos (m * θ)) θ :=
  (((hasDerivAt_id' θ).const_mul m).sin).congr_deriv (by ring)

/-! ## Coordinate machinery

`V9`/`V13` package the coordinates `p_j(t) (cos m_j θ, sin m_j θ)`; the lemmas compute their
derivatives, their Laplacian and their inner products. -/

/-- The 9 coordinates `p_j(t)·(cos, sin)(m_j θ)` with radial slots `p_j`. -/
def V9 (q θ p0 p1 p2 p3 p4 : ℝ) : Fin 9 → ℝ :=
  ![p0 * cos θ,
    p0 * sin θ,
    p1 * cos (q * θ),
    p1 * sin (q * θ),
    p2,
    p3 * cos ((2 * q + 1) * θ),
    p3 * sin ((2 * q + 1) * θ),
    p4 * cos ((q + 2) * θ),
    p4 * sin ((q + 2) * θ)]

/-- The `θ`-derivative pattern of `V9`. -/
def W9 (q θ p0 p1 p3 p4 : ℝ) : Fin 9 → ℝ :=
  ![-(p0 * sin θ),
    p0 * cos θ,
    -(q * p1 * sin (q * θ)),
    q * p1 * cos (q * θ),
    0,
    -((2 * q + 1) * p3 * sin ((2 * q + 1) * θ)),
    (2 * q + 1) * p3 * cos ((2 * q + 1) * θ),
    -((q + 2) * p4 * sin ((q + 2) * θ)),
    (q + 2) * p4 * cos ((q + 2) * θ)]

theorem dT_V9 {q : ℝ} {p0 p1 p2 p3 p4 p0' p1' p2' p3' p4' : ℝ → ℝ}
    (h0 : ∀ t, HasDerivAt p0 (p0' t) t) (h1 : ∀ t, HasDerivAt p1 (p1' t) t) (h2 : ∀ t, HasDerivAt p2 (p2' t) t) (h3 : ∀ t, HasDerivAt p3 (p3' t) t) (h4 : ∀ t, HasDerivAt p4 (p4' t) t) (i : Fin 9) :
    dT (fun t θ => V9 q θ (p0 t) (p1 t) (p2 t) (p3 t) (p4 t) i) =
      fun t θ => V9 q θ (p0' t) (p1' t) (p2' t) (p3' t) (p4' t) i := by
  funext t θ
  fin_cases i
  · show deriv (fun t' => (p0 t') * cos θ) t = (p0' t) * cos θ
    exact ((h0 t).mul_const _).deriv
  · show deriv (fun t' => (p0 t') * sin θ) t = (p0' t) * sin θ
    exact ((h0 t).mul_const _).deriv
  · show deriv (fun t' => (p1 t') * cos (q * θ)) t = (p1' t) * cos (q * θ)
    exact ((h1 t).mul_const _).deriv
  · show deriv (fun t' => (p1 t') * sin (q * θ)) t = (p1' t) * sin (q * θ)
    exact ((h1 t).mul_const _).deriv
  · show deriv (fun t' => (p2 t')) t = (p2' t)
    exact (h2 t).deriv
  · show deriv (fun t' => (p3 t') * cos ((2 * q + 1) * θ)) t = (p3' t) * cos ((2 * q + 1) * θ)
    exact ((h3 t).mul_const _).deriv
  · show deriv (fun t' => (p3 t') * sin ((2 * q + 1) * θ)) t = (p3' t) * sin ((2 * q + 1) * θ)
    exact ((h3 t).mul_const _).deriv
  · show deriv (fun t' => (p4 t') * cos ((q + 2) * θ)) t = (p4' t) * cos ((q + 2) * θ)
    exact ((h4 t).mul_const _).deriv
  · show deriv (fun t' => (p4 t') * sin ((q + 2) * θ)) t = (p4' t) * sin ((q + 2) * θ)
    exact ((h4 t).mul_const _).deriv

theorem dTh_V9 {q : ℝ} {p0 p1 p2 p3 p4 : ℝ → ℝ} (i : Fin 9) :
    dTh (fun t θ => V9 q θ (p0 t) (p1 t) (p2 t) (p3 t) (p4 t) i) =
      fun t θ => W9 q θ (p0 t) (p1 t) (p3 t) (p4 t) i := by
  funext t θ
  fin_cases i
  · show deriv (fun θ' => (p0 t) * cos θ') θ = -((p0 t) * sin θ)
    exact (((Real.hasDerivAt_cos θ).const_mul (p0 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p0 t) * sin θ') θ = (p0 t) * cos θ
    exact (((Real.hasDerivAt_sin θ).const_mul (p0 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p1 t) * cos (q * θ')) θ = -(q * (p1 t) * sin (q * θ))
    exact (((hasDerivAt_cos_mul q θ).const_mul (p1 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p1 t) * sin (q * θ')) θ = q * (p1 t) * cos (q * θ)
    exact (((hasDerivAt_sin_mul q θ).const_mul (p1 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p2 t)) θ = 0
    exact deriv_const θ (p2 t)
  · show deriv (fun θ' => (p3 t) * cos ((2 * q + 1) * θ')) θ = -((2 * q + 1) * (p3 t) * sin ((2 * q + 1) * θ))
    exact (((hasDerivAt_cos_mul (2 * q + 1) θ).const_mul (p3 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p3 t) * sin ((2 * q + 1) * θ')) θ = (2 * q + 1) * (p3 t) * cos ((2 * q + 1) * θ)
    exact (((hasDerivAt_sin_mul (2 * q + 1) θ).const_mul (p3 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p4 t) * cos ((q + 2) * θ')) θ = -((q + 2) * (p4 t) * sin ((q + 2) * θ))
    exact (((hasDerivAt_cos_mul (q + 2) θ).const_mul (p4 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p4 t) * sin ((q + 2) * θ')) θ = (q + 2) * (p4 t) * cos ((q + 2) * θ)
    exact (((hasDerivAt_sin_mul (q + 2) θ).const_mul (p4 t)).congr_deriv (by ring)).deriv

theorem dTh_W9 {q : ℝ} {p0 p1 p3 p4 : ℝ → ℝ} (i : Fin 9) :
    dTh (fun t θ => W9 q θ (p0 t) (p1 t) (p3 t) (p4 t) i) =
      fun t θ => V9 q θ (-(p0 t)) (-(q ^ 2 * p1 t)) (0) (-((2 * q + 1) ^ 2 * p3 t)) (-((q + 2) ^ 2 * p4 t)) i := by
  funext t θ
  fin_cases i
  · show deriv (fun θ' => -((p0 t) * sin θ')) θ = (-((p0 t))) * cos θ
    exact ((((Real.hasDerivAt_sin θ).const_mul (p0 t)).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p0 t) * cos θ') θ = (-((p0 t))) * sin θ
    exact (((Real.hasDerivAt_cos θ).const_mul (p0 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => -(q * (p1 t) * sin (q * θ'))) θ = (-(q ^ 2 * (p1 t))) * cos (q * θ)
    exact ((((hasDerivAt_sin_mul q θ).const_mul (q * (p1 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => q * (p1 t) * cos (q * θ')) θ = (-(q ^ 2 * (p1 t))) * sin (q * θ)
    exact (((hasDerivAt_cos_mul q θ).const_mul (q * (p1 t))).congr_deriv (by ring)).deriv
  · show deriv (fun _ : ℝ => (0 : ℝ)) θ = 0
    exact deriv_const θ 0
  · show deriv (fun θ' => -((2 * q + 1) * (p3 t) * sin ((2 * q + 1) * θ'))) θ = (-((2 * q + 1) ^ 2 * (p3 t))) * cos ((2 * q + 1) * θ)
    exact ((((hasDerivAt_sin_mul (2 * q + 1) θ).const_mul ((2 * q + 1) * (p3 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (2 * q + 1) * (p3 t) * cos ((2 * q + 1) * θ')) θ = (-((2 * q + 1) ^ 2 * (p3 t))) * sin ((2 * q + 1) * θ)
    exact (((hasDerivAt_cos_mul (2 * q + 1) θ).const_mul ((2 * q + 1) * (p3 t))).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => -((q + 2) * (p4 t) * sin ((q + 2) * θ'))) θ = (-((q + 2) ^ 2 * (p4 t))) * cos ((q + 2) * θ)
    exact ((((hasDerivAt_sin_mul (q + 2) θ).const_mul ((q + 2) * (p4 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (q + 2) * (p4 t) * cos ((q + 2) * θ')) θ = (-((q + 2) ^ 2 * (p4 t))) * sin ((q + 2) * θ)
    exact (((hasDerivAt_cos_mul (q + 2) θ).const_mul ((q + 2) * (p4 t))).congr_deriv (by ring)).deriv

theorem lap_V9 {q A : ℝ} {y : ℝ → ℝ} {lam0 lam1 lam2 lam3 lam4 : ℝ}
    {p0 p1 p2 p3 p4 p0' p1' p2' p3' p4' p0'' p1'' p2'' p3'' p4'' : ℝ → ℝ}
    (h0 : ∀ t, HasDerivAt p0 (p0' t) t) (h1 : ∀ t, HasDerivAt p1 (p1' t) t) (h2 : ∀ t, HasDerivAt p2 (p2' t) t) (h3 : ∀ t, HasDerivAt p3 (p3' t) t) (h4 : ∀ t, HasDerivAt p4 (p4' t) t)
    (h0' : ∀ t, HasDerivAt p0' (p0'' t) t) (h1' : ∀ t, HasDerivAt p1' (p1'' t) t) (h2' : ∀ t, HasDerivAt p2' (p2'' t) t) (h3' : ∀ t, HasDerivAt p3' (p3'' t) t) (h4' : ∀ t, HasDerivAt p4' (p4'' t) t)
    (t θ : ℝ) (hy : y t ≠ 0)
    (r0 : p0'' t - 1 / A * p0 t = -(lam0 * y t) * p0 t)
    (r1 : p1'' t - q ^ 2 / A * p1 t = -(lam1 * y t) * p1 t)
    (r2 : p2'' t = -(lam2 * y t) * p2 t)
    (r3 : p3'' t - (2 * q + 1) ^ 2 / A * p3 t = -(lam3 * y t) * p3 t)
    (r4 : p4'' t - (q + 2) ^ 2 / A * p4 t = -(lam4 * y t) * p4 t)
    (i : Fin 9) :
    lap A y (fun t θ => V9 q θ (p0 t) (p1 t) (p2 t) (p3 t) (p4 t) i) t θ =
      V9 q θ (lam0 * p0 t) (lam1 * p1 t) (lam2 * p2 t) (lam3 * p3 t) (lam4 * p4 t) i := by
  have hyy : 1 / y t * y t = 1 := one_div_mul_cancel hy
  have e1 := dT_V9 (q := q) h0 h1 h2 h3 h4 i
  have e2 := dT_V9 (q := q) h0' h1' h2' h3' h4' i
  have e3 := dTh_V9 (q := q) (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) i
  have e4 := dTh_W9 (q := q) (p0 := p0) (p1 := p1) (p3 := p3) (p4 := p4) i
  unfold lap
  rw [e1, e2, e3, e4]
  fin_cases i
  · show -(1 / y t) * ((p0'' t) * cos θ + 1 / A * ((-(p0 t)) * cos θ)) = (lam0 * p0 t) * cos θ
    linear_combination (-(1 / y t) * cos θ) * r0 + (lam0 * p0 t * cos θ) * hyy
  · show -(1 / y t) * ((p0'' t) * sin θ + 1 / A * ((-(p0 t)) * sin θ)) = (lam0 * p0 t) * sin θ
    linear_combination (-(1 / y t) * sin θ) * r0 + (lam0 * p0 t * sin θ) * hyy
  · show -(1 / y t) * ((p1'' t) * cos (q * θ) + 1 / A * ((-(q ^ 2 * p1 t)) * cos (q * θ))) = (lam1 * p1 t) * cos (q * θ)
    linear_combination (-(1 / y t) * cos (q * θ)) * r1 + (lam1 * p1 t * cos (q * θ)) * hyy
  · show -(1 / y t) * ((p1'' t) * sin (q * θ) + 1 / A * ((-(q ^ 2 * p1 t)) * sin (q * θ))) = (lam1 * p1 t) * sin (q * θ)
    linear_combination (-(1 / y t) * sin (q * θ)) * r1 + (lam1 * p1 t * sin (q * θ)) * hyy
  · show -(1 / y t) * ((p2'' t) + 1 / A * 0) = (lam2 * p2 t)
    linear_combination (-(1 / y t)) * r2 + (lam2 * p2 t) * hyy
  · show -(1 / y t) * ((p3'' t) * cos ((2 * q + 1) * θ) + 1 / A * ((-((2 * q + 1) ^ 2 * p3 t)) * cos ((2 * q + 1) * θ))) = (lam3 * p3 t) * cos ((2 * q + 1) * θ)
    linear_combination (-(1 / y t) * cos ((2 * q + 1) * θ)) * r3 + (lam3 * p3 t * cos ((2 * q + 1) * θ)) * hyy
  · show -(1 / y t) * ((p3'' t) * sin ((2 * q + 1) * θ) + 1 / A * ((-((2 * q + 1) ^ 2 * p3 t)) * sin ((2 * q + 1) * θ))) = (lam3 * p3 t) * sin ((2 * q + 1) * θ)
    linear_combination (-(1 / y t) * sin ((2 * q + 1) * θ)) * r3 + (lam3 * p3 t * sin ((2 * q + 1) * θ)) * hyy
  · show -(1 / y t) * ((p4'' t) * cos ((q + 2) * θ) + 1 / A * ((-((q + 2) ^ 2 * p4 t)) * cos ((q + 2) * θ))) = (lam4 * p4 t) * cos ((q + 2) * θ)
    linear_combination (-(1 / y t) * cos ((q + 2) * θ)) * r4 + (lam4 * p4 t * cos ((q + 2) * θ)) * hyy
  · show -(1 / y t) * ((p4'' t) * sin ((q + 2) * θ) + 1 / A * ((-((q + 2) ^ 2 * p4 t)) * sin ((q + 2) * θ))) = (lam4 * p4 t) * sin ((q + 2) * θ)
    linear_combination (-(1 / y t) * sin ((q + 2) * θ)) * r4 + (lam4 * p4 t * sin ((q + 2) * θ)) * hyy

theorem V9_add_smul (q θ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 r : ℝ) :
    V9 q θ a0 a1 a2 a3 a4 + r • V9 q θ b0 b1 b2 b3 b4 =
      V9 q θ (a0 + r * b0) (a1 + r * b1) (a2 + r * b2) (a3 + r * b3) (a4 + r * b4) := by
  funext i
  fin_cases i
  · show a0 * cos θ + r * (b0 * cos θ) = (a0 + r * b0) * cos θ
    ring
  · show a0 * sin θ + r * (b0 * sin θ) = (a0 + r * b0) * sin θ
    ring
  · show a1 * cos (q * θ) + r * (b1 * cos (q * θ)) = (a1 + r * b1) * cos (q * θ)
    ring
  · show a1 * sin (q * θ) + r * (b1 * sin (q * θ)) = (a1 + r * b1) * sin (q * θ)
    ring
  · show a2 + r * (b2) = (a2 + r * b2)
    ring
  · show a3 * cos ((2 * q + 1) * θ) + r * (b3 * cos ((2 * q + 1) * θ)) = (a3 + r * b3) * cos ((2 * q + 1) * θ)
    ring
  · show a3 * sin ((2 * q + 1) * θ) + r * (b3 * sin ((2 * q + 1) * θ)) = (a3 + r * b3) * sin ((2 * q + 1) * θ)
    ring
  · show a4 * cos ((q + 2) * θ) + r * (b4 * cos ((q + 2) * θ)) = (a4 + r * b4) * cos ((q + 2) * θ)
    ring
  · show a4 * sin ((q + 2) * θ) + r * (b4 * sin ((q + 2) * θ)) = (a4 + r * b4) * sin ((q + 2) * θ)
    ring

theorem V9_smul (q θ a0 a1 a2 a3 a4 r : ℝ) :
    r • V9 q θ a0 a1 a2 a3 a4 = V9 q θ (r * a0) (r * a1) (r * a2) (r * a3) (r * a4) := by
  funext i
  fin_cases i
  · show r * (a0 * cos θ) = (r * a0) * cos θ
    ring
  · show r * (a0 * sin θ) = (r * a0) * sin θ
    ring
  · show r * (a1 * cos (q * θ)) = (r * a1) * cos (q * θ)
    ring
  · show r * (a1 * sin (q * θ)) = (r * a1) * sin (q * θ)
    ring
  · show r * (a2) = (r * a2)
    ring
  · show r * (a3 * cos ((2 * q + 1) * θ)) = (r * a3) * cos ((2 * q + 1) * θ)
    ring
  · show r * (a3 * sin ((2 * q + 1) * θ)) = (r * a3) * sin ((2 * q + 1) * θ)
    ring
  · show r * (a4 * cos ((q + 2) * θ)) = (r * a4) * cos ((q + 2) * θ)
    ring
  · show r * (a4 * sin ((q + 2) * θ)) = (r * a4) * sin ((q + 2) * θ)
    ring

theorem V9_congr {q θ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) :
    V9 q θ a0 a1 a2 a3 a4 = V9 q θ b0 b1 b2 b3 b4 := by
  subst h0 h1 h2 h3 h4
  rfl

theorem dot_V9_V9 (q θ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) :
    dot (V9 q θ a0 a1 a2 a3 a4) (V9 q θ b0 b1 b2 b3 b4) = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
  simp only [dot, V9, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination (a0 * b0) * Real.cos_sq_add_sin_sq θ + (a1 * b1) * Real.cos_sq_add_sin_sq (q * θ) + (a3 * b3) * Real.cos_sq_add_sin_sq ((2 * q + 1) * θ) + (a4 * b4) * Real.cos_sq_add_sin_sq ((q + 2) * θ)

theorem dot_W9_W9 (q θ a0 a1 a3 a4 b0 b1 b3 b4 : ℝ) :
    dot (W9 q θ a0 a1 a3 a4) (W9 q θ b0 b1 b3 b4) = a0 * b0 + q ^ 2 * (a1 * b1) + (2 * q + 1) ^ 2 * (a3 * b3) + (q + 2) ^ 2 * (a4 * b4) := by
  simp only [dot, W9, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination (a0 * b0) * Real.cos_sq_add_sin_sq θ + (q ^ 2 * (a1 * b1)) * Real.cos_sq_add_sin_sq (q * θ) + ((2 * q + 1) ^ 2 * (a3 * b3)) * Real.cos_sq_add_sin_sq ((2 * q + 1) * θ) + ((q + 2) ^ 2 * (a4 * b4)) * Real.cos_sq_add_sin_sq ((q + 2) * θ)

theorem dot_V9_W9 (q θ a0 a1 a2 a3 a4 b0 b1 b3 b4 : ℝ) :
    dot (V9 q θ a0 a1 a2 a3 a4) (W9 q θ b0 b1 b3 b4) = 0 := by
  simp only [dot, V9, W9, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

theorem dot_W9_V9 (q θ a0 a1 a3 a4 b0 b1 b2 b3 b4 : ℝ) :
    dot (W9 q θ a0 a1 a3 a4) (V9 q θ b0 b1 b2 b3 b4) = 0 := by
  simp only [dot, V9, W9, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

theorem V9_add (q θ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) :
    V9 q θ a0 a1 a2 a3 a4 + V9 q θ b0 b1 b2 b3 b4 = V9 q θ (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) := by
  funext i
  fin_cases i
  · show a0 * cos θ + b0 * cos θ = (a0 + b0) * cos θ
    ring
  · show a0 * sin θ + b0 * sin θ = (a0 + b0) * sin θ
    ring
  · show a1 * cos (q * θ) + b1 * cos (q * θ) = (a1 + b1) * cos (q * θ)
    ring
  · show a1 * sin (q * θ) + b1 * sin (q * θ) = (a1 + b1) * sin (q * θ)
    ring
  · show a2 + b2 = (a2 + b2)
    ring
  · show a3 * cos ((2 * q + 1) * θ) + b3 * cos ((2 * q + 1) * θ) = (a3 + b3) * cos ((2 * q + 1) * θ)
    ring
  · show a3 * sin ((2 * q + 1) * θ) + b3 * sin ((2 * q + 1) * θ) = (a3 + b3) * sin ((2 * q + 1) * θ)
    ring
  · show a4 * cos ((q + 2) * θ) + b4 * cos ((q + 2) * θ) = (a4 + b4) * cos ((q + 2) * θ)
    ring
  · show a4 * sin ((q + 2) * θ) + b4 * sin ((q + 2) * θ) = (a4 + b4) * sin ((q + 2) * θ)
    ring


/-- The 13 coordinates `p_j(t)·(cos, sin)(m_j θ)` with radial slots `p_j`. -/
def V13 (q θ p0 p1 p2 p3 p4 p5 p6 : ℝ) : Fin 13 → ℝ :=
  ![p0 * cos θ,
    p0 * sin θ,
    p1 * cos (q * θ),
    p1 * sin (q * θ),
    p2 * cos ((q + 1) * θ),
    p2 * sin ((q + 1) * θ),
    p3,
    p4 * cos ((2 * q + 1) * θ),
    p4 * sin ((2 * q + 1) * θ),
    p5 * cos ((q + 2) * θ),
    p5 * sin ((q + 2) * θ),
    p6 * cos ((q - 1) * θ),
    p6 * sin ((q - 1) * θ)]

/-- The `θ`-derivative pattern of `V13`. -/
def W13 (q θ p0 p1 p2 p4 p5 p6 : ℝ) : Fin 13 → ℝ :=
  ![-(p0 * sin θ),
    p0 * cos θ,
    -(q * p1 * sin (q * θ)),
    q * p1 * cos (q * θ),
    -((q + 1) * p2 * sin ((q + 1) * θ)),
    (q + 1) * p2 * cos ((q + 1) * θ),
    0,
    -((2 * q + 1) * p4 * sin ((2 * q + 1) * θ)),
    (2 * q + 1) * p4 * cos ((2 * q + 1) * θ),
    -((q + 2) * p5 * sin ((q + 2) * θ)),
    (q + 2) * p5 * cos ((q + 2) * θ),
    -((q - 1) * p6 * sin ((q - 1) * θ)),
    (q - 1) * p6 * cos ((q - 1) * θ)]

theorem dT_V13 {q : ℝ} {p0 p1 p2 p3 p4 p5 p6 p0' p1' p2' p3' p4' p5' p6' : ℝ → ℝ}
    (h0 : ∀ t, HasDerivAt p0 (p0' t) t) (h1 : ∀ t, HasDerivAt p1 (p1' t) t) (h2 : ∀ t, HasDerivAt p2 (p2' t) t) (h3 : ∀ t, HasDerivAt p3 (p3' t) t) (h4 : ∀ t, HasDerivAt p4 (p4' t) t) (h5 : ∀ t, HasDerivAt p5 (p5' t) t) (h6 : ∀ t, HasDerivAt p6 (p6' t) t) (i : Fin 13) :
    dT (fun t θ => V13 q θ (p0 t) (p1 t) (p2 t) (p3 t) (p4 t) (p5 t) (p6 t) i) =
      fun t θ => V13 q θ (p0' t) (p1' t) (p2' t) (p3' t) (p4' t) (p5' t) (p6' t) i := by
  funext t θ
  fin_cases i
  · show deriv (fun t' => (p0 t') * cos θ) t = (p0' t) * cos θ
    exact ((h0 t).mul_const _).deriv
  · show deriv (fun t' => (p0 t') * sin θ) t = (p0' t) * sin θ
    exact ((h0 t).mul_const _).deriv
  · show deriv (fun t' => (p1 t') * cos (q * θ)) t = (p1' t) * cos (q * θ)
    exact ((h1 t).mul_const _).deriv
  · show deriv (fun t' => (p1 t') * sin (q * θ)) t = (p1' t) * sin (q * θ)
    exact ((h1 t).mul_const _).deriv
  · show deriv (fun t' => (p2 t') * cos ((q + 1) * θ)) t = (p2' t) * cos ((q + 1) * θ)
    exact ((h2 t).mul_const _).deriv
  · show deriv (fun t' => (p2 t') * sin ((q + 1) * θ)) t = (p2' t) * sin ((q + 1) * θ)
    exact ((h2 t).mul_const _).deriv
  · show deriv (fun t' => (p3 t')) t = (p3' t)
    exact (h3 t).deriv
  · show deriv (fun t' => (p4 t') * cos ((2 * q + 1) * θ)) t = (p4' t) * cos ((2 * q + 1) * θ)
    exact ((h4 t).mul_const _).deriv
  · show deriv (fun t' => (p4 t') * sin ((2 * q + 1) * θ)) t = (p4' t) * sin ((2 * q + 1) * θ)
    exact ((h4 t).mul_const _).deriv
  · show deriv (fun t' => (p5 t') * cos ((q + 2) * θ)) t = (p5' t) * cos ((q + 2) * θ)
    exact ((h5 t).mul_const _).deriv
  · show deriv (fun t' => (p5 t') * sin ((q + 2) * θ)) t = (p5' t) * sin ((q + 2) * θ)
    exact ((h5 t).mul_const _).deriv
  · show deriv (fun t' => (p6 t') * cos ((q - 1) * θ)) t = (p6' t) * cos ((q - 1) * θ)
    exact ((h6 t).mul_const _).deriv
  · show deriv (fun t' => (p6 t') * sin ((q - 1) * θ)) t = (p6' t) * sin ((q - 1) * θ)
    exact ((h6 t).mul_const _).deriv

theorem dTh_V13 {q : ℝ} {p0 p1 p2 p3 p4 p5 p6 : ℝ → ℝ} (i : Fin 13) :
    dTh (fun t θ => V13 q θ (p0 t) (p1 t) (p2 t) (p3 t) (p4 t) (p5 t) (p6 t) i) =
      fun t θ => W13 q θ (p0 t) (p1 t) (p2 t) (p4 t) (p5 t) (p6 t) i := by
  funext t θ
  fin_cases i
  · show deriv (fun θ' => (p0 t) * cos θ') θ = -((p0 t) * sin θ)
    exact (((Real.hasDerivAt_cos θ).const_mul (p0 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p0 t) * sin θ') θ = (p0 t) * cos θ
    exact (((Real.hasDerivAt_sin θ).const_mul (p0 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p1 t) * cos (q * θ')) θ = -(q * (p1 t) * sin (q * θ))
    exact (((hasDerivAt_cos_mul q θ).const_mul (p1 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p1 t) * sin (q * θ')) θ = q * (p1 t) * cos (q * θ)
    exact (((hasDerivAt_sin_mul q θ).const_mul (p1 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p2 t) * cos ((q + 1) * θ')) θ = -((q + 1) * (p2 t) * sin ((q + 1) * θ))
    exact (((hasDerivAt_cos_mul (q + 1) θ).const_mul (p2 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p2 t) * sin ((q + 1) * θ')) θ = (q + 1) * (p2 t) * cos ((q + 1) * θ)
    exact (((hasDerivAt_sin_mul (q + 1) θ).const_mul (p2 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p3 t)) θ = 0
    exact deriv_const θ (p3 t)
  · show deriv (fun θ' => (p4 t) * cos ((2 * q + 1) * θ')) θ = -((2 * q + 1) * (p4 t) * sin ((2 * q + 1) * θ))
    exact (((hasDerivAt_cos_mul (2 * q + 1) θ).const_mul (p4 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p4 t) * sin ((2 * q + 1) * θ')) θ = (2 * q + 1) * (p4 t) * cos ((2 * q + 1) * θ)
    exact (((hasDerivAt_sin_mul (2 * q + 1) θ).const_mul (p4 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p5 t) * cos ((q + 2) * θ')) θ = -((q + 2) * (p5 t) * sin ((q + 2) * θ))
    exact (((hasDerivAt_cos_mul (q + 2) θ).const_mul (p5 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p5 t) * sin ((q + 2) * θ')) θ = (q + 2) * (p5 t) * cos ((q + 2) * θ)
    exact (((hasDerivAt_sin_mul (q + 2) θ).const_mul (p5 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p6 t) * cos ((q - 1) * θ')) θ = -((q - 1) * (p6 t) * sin ((q - 1) * θ))
    exact (((hasDerivAt_cos_mul (q - 1) θ).const_mul (p6 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p6 t) * sin ((q - 1) * θ')) θ = (q - 1) * (p6 t) * cos ((q - 1) * θ)
    exact (((hasDerivAt_sin_mul (q - 1) θ).const_mul (p6 t)).congr_deriv (by ring)).deriv

theorem dTh_W13 {q : ℝ} {p0 p1 p2 p4 p5 p6 : ℝ → ℝ} (i : Fin 13) :
    dTh (fun t θ => W13 q θ (p0 t) (p1 t) (p2 t) (p4 t) (p5 t) (p6 t) i) =
      fun t θ => V13 q θ (-(p0 t)) (-(q ^ 2 * p1 t)) (-((q + 1) ^ 2 * p2 t)) (0) (-((2 * q + 1) ^ 2 * p4 t)) (-((q + 2) ^ 2 * p5 t)) (-((q - 1) ^ 2 * p6 t)) i := by
  funext t θ
  fin_cases i
  · show deriv (fun θ' => -((p0 t) * sin θ')) θ = (-((p0 t))) * cos θ
    exact ((((Real.hasDerivAt_sin θ).const_mul (p0 t)).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (p0 t) * cos θ') θ = (-((p0 t))) * sin θ
    exact (((Real.hasDerivAt_cos θ).const_mul (p0 t)).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => -(q * (p1 t) * sin (q * θ'))) θ = (-(q ^ 2 * (p1 t))) * cos (q * θ)
    exact ((((hasDerivAt_sin_mul q θ).const_mul (q * (p1 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => q * (p1 t) * cos (q * θ')) θ = (-(q ^ 2 * (p1 t))) * sin (q * θ)
    exact (((hasDerivAt_cos_mul q θ).const_mul (q * (p1 t))).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => -((q + 1) * (p2 t) * sin ((q + 1) * θ'))) θ = (-((q + 1) ^ 2 * (p2 t))) * cos ((q + 1) * θ)
    exact ((((hasDerivAt_sin_mul (q + 1) θ).const_mul ((q + 1) * (p2 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (q + 1) * (p2 t) * cos ((q + 1) * θ')) θ = (-((q + 1) ^ 2 * (p2 t))) * sin ((q + 1) * θ)
    exact (((hasDerivAt_cos_mul (q + 1) θ).const_mul ((q + 1) * (p2 t))).congr_deriv (by ring)).deriv
  · show deriv (fun _ : ℝ => (0 : ℝ)) θ = 0
    exact deriv_const θ 0
  · show deriv (fun θ' => -((2 * q + 1) * (p4 t) * sin ((2 * q + 1) * θ'))) θ = (-((2 * q + 1) ^ 2 * (p4 t))) * cos ((2 * q + 1) * θ)
    exact ((((hasDerivAt_sin_mul (2 * q + 1) θ).const_mul ((2 * q + 1) * (p4 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (2 * q + 1) * (p4 t) * cos ((2 * q + 1) * θ')) θ = (-((2 * q + 1) ^ 2 * (p4 t))) * sin ((2 * q + 1) * θ)
    exact (((hasDerivAt_cos_mul (2 * q + 1) θ).const_mul ((2 * q + 1) * (p4 t))).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => -((q + 2) * (p5 t) * sin ((q + 2) * θ'))) θ = (-((q + 2) ^ 2 * (p5 t))) * cos ((q + 2) * θ)
    exact ((((hasDerivAt_sin_mul (q + 2) θ).const_mul ((q + 2) * (p5 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (q + 2) * (p5 t) * cos ((q + 2) * θ')) θ = (-((q + 2) ^ 2 * (p5 t))) * sin ((q + 2) * θ)
    exact (((hasDerivAt_cos_mul (q + 2) θ).const_mul ((q + 2) * (p5 t))).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => -((q - 1) * (p6 t) * sin ((q - 1) * θ'))) θ = (-((q - 1) ^ 2 * (p6 t))) * cos ((q - 1) * θ)
    exact ((((hasDerivAt_sin_mul (q - 1) θ).const_mul ((q - 1) * (p6 t))).fun_neg).congr_deriv (by ring)).deriv
  · show deriv (fun θ' => (q - 1) * (p6 t) * cos ((q - 1) * θ')) θ = (-((q - 1) ^ 2 * (p6 t))) * sin ((q - 1) * θ)
    exact (((hasDerivAt_cos_mul (q - 1) θ).const_mul ((q - 1) * (p6 t))).congr_deriv (by ring)).deriv

theorem lap_V13 {q A : ℝ} {y : ℝ → ℝ} {lam0 lam1 lam2 lam3 lam4 lam5 lam6 : ℝ}
    {p0 p1 p2 p3 p4 p5 p6 p0' p1' p2' p3' p4' p5' p6' p0'' p1'' p2'' p3'' p4'' p5'' p6'' : ℝ → ℝ}
    (h0 : ∀ t, HasDerivAt p0 (p0' t) t) (h1 : ∀ t, HasDerivAt p1 (p1' t) t) (h2 : ∀ t, HasDerivAt p2 (p2' t) t) (h3 : ∀ t, HasDerivAt p3 (p3' t) t) (h4 : ∀ t, HasDerivAt p4 (p4' t) t) (h5 : ∀ t, HasDerivAt p5 (p5' t) t) (h6 : ∀ t, HasDerivAt p6 (p6' t) t)
    (h0' : ∀ t, HasDerivAt p0' (p0'' t) t) (h1' : ∀ t, HasDerivAt p1' (p1'' t) t) (h2' : ∀ t, HasDerivAt p2' (p2'' t) t) (h3' : ∀ t, HasDerivAt p3' (p3'' t) t) (h4' : ∀ t, HasDerivAt p4' (p4'' t) t) (h5' : ∀ t, HasDerivAt p5' (p5'' t) t) (h6' : ∀ t, HasDerivAt p6' (p6'' t) t)
    (t θ : ℝ) (hy : y t ≠ 0)
    (r0 : p0'' t - 1 / A * p0 t = -(lam0 * y t) * p0 t)
    (r1 : p1'' t - q ^ 2 / A * p1 t = -(lam1 * y t) * p1 t)
    (r2 : p2'' t - (q + 1) ^ 2 / A * p2 t = -(lam2 * y t) * p2 t)
    (r3 : p3'' t = -(lam3 * y t) * p3 t)
    (r4 : p4'' t - (2 * q + 1) ^ 2 / A * p4 t = -(lam4 * y t) * p4 t)
    (r5 : p5'' t - (q + 2) ^ 2 / A * p5 t = -(lam5 * y t) * p5 t)
    (r6 : p6'' t - (q - 1) ^ 2 / A * p6 t = -(lam6 * y t) * p6 t)
    (i : Fin 13) :
    lap A y (fun t θ => V13 q θ (p0 t) (p1 t) (p2 t) (p3 t) (p4 t) (p5 t) (p6 t) i) t θ =
      V13 q θ (lam0 * p0 t) (lam1 * p1 t) (lam2 * p2 t) (lam3 * p3 t) (lam4 * p4 t) (lam5 * p5 t) (lam6 * p6 t) i := by
  have hyy : 1 / y t * y t = 1 := one_div_mul_cancel hy
  have e1 := dT_V13 (q := q) h0 h1 h2 h3 h4 h5 h6 i
  have e2 := dT_V13 (q := q) h0' h1' h2' h3' h4' h5' h6' i
  have e3 := dTh_V13 (q := q) (p0 := p0) (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) (p5 := p5) (p6 := p6) i
  have e4 := dTh_W13 (q := q) (p0 := p0) (p1 := p1) (p2 := p2) (p4 := p4) (p5 := p5) (p6 := p6) i
  unfold lap
  rw [e1, e2, e3, e4]
  fin_cases i
  · show -(1 / y t) * ((p0'' t) * cos θ + 1 / A * ((-(p0 t)) * cos θ)) = (lam0 * p0 t) * cos θ
    linear_combination (-(1 / y t) * cos θ) * r0 + (lam0 * p0 t * cos θ) * hyy
  · show -(1 / y t) * ((p0'' t) * sin θ + 1 / A * ((-(p0 t)) * sin θ)) = (lam0 * p0 t) * sin θ
    linear_combination (-(1 / y t) * sin θ) * r0 + (lam0 * p0 t * sin θ) * hyy
  · show -(1 / y t) * ((p1'' t) * cos (q * θ) + 1 / A * ((-(q ^ 2 * p1 t)) * cos (q * θ))) = (lam1 * p1 t) * cos (q * θ)
    linear_combination (-(1 / y t) * cos (q * θ)) * r1 + (lam1 * p1 t * cos (q * θ)) * hyy
  · show -(1 / y t) * ((p1'' t) * sin (q * θ) + 1 / A * ((-(q ^ 2 * p1 t)) * sin (q * θ))) = (lam1 * p1 t) * sin (q * θ)
    linear_combination (-(1 / y t) * sin (q * θ)) * r1 + (lam1 * p1 t * sin (q * θ)) * hyy
  · show -(1 / y t) * ((p2'' t) * cos ((q + 1) * θ) + 1 / A * ((-((q + 1) ^ 2 * p2 t)) * cos ((q + 1) * θ))) = (lam2 * p2 t) * cos ((q + 1) * θ)
    linear_combination (-(1 / y t) * cos ((q + 1) * θ)) * r2 + (lam2 * p2 t * cos ((q + 1) * θ)) * hyy
  · show -(1 / y t) * ((p2'' t) * sin ((q + 1) * θ) + 1 / A * ((-((q + 1) ^ 2 * p2 t)) * sin ((q + 1) * θ))) = (lam2 * p2 t) * sin ((q + 1) * θ)
    linear_combination (-(1 / y t) * sin ((q + 1) * θ)) * r2 + (lam2 * p2 t * sin ((q + 1) * θ)) * hyy
  · show -(1 / y t) * ((p3'' t) + 1 / A * 0) = (lam3 * p3 t)
    linear_combination (-(1 / y t)) * r3 + (lam3 * p3 t) * hyy
  · show -(1 / y t) * ((p4'' t) * cos ((2 * q + 1) * θ) + 1 / A * ((-((2 * q + 1) ^ 2 * p4 t)) * cos ((2 * q + 1) * θ))) = (lam4 * p4 t) * cos ((2 * q + 1) * θ)
    linear_combination (-(1 / y t) * cos ((2 * q + 1) * θ)) * r4 + (lam4 * p4 t * cos ((2 * q + 1) * θ)) * hyy
  · show -(1 / y t) * ((p4'' t) * sin ((2 * q + 1) * θ) + 1 / A * ((-((2 * q + 1) ^ 2 * p4 t)) * sin ((2 * q + 1) * θ))) = (lam4 * p4 t) * sin ((2 * q + 1) * θ)
    linear_combination (-(1 / y t) * sin ((2 * q + 1) * θ)) * r4 + (lam4 * p4 t * sin ((2 * q + 1) * θ)) * hyy
  · show -(1 / y t) * ((p5'' t) * cos ((q + 2) * θ) + 1 / A * ((-((q + 2) ^ 2 * p5 t)) * cos ((q + 2) * θ))) = (lam5 * p5 t) * cos ((q + 2) * θ)
    linear_combination (-(1 / y t) * cos ((q + 2) * θ)) * r5 + (lam5 * p5 t * cos ((q + 2) * θ)) * hyy
  · show -(1 / y t) * ((p5'' t) * sin ((q + 2) * θ) + 1 / A * ((-((q + 2) ^ 2 * p5 t)) * sin ((q + 2) * θ))) = (lam5 * p5 t) * sin ((q + 2) * θ)
    linear_combination (-(1 / y t) * sin ((q + 2) * θ)) * r5 + (lam5 * p5 t * sin ((q + 2) * θ)) * hyy
  · show -(1 / y t) * ((p6'' t) * cos ((q - 1) * θ) + 1 / A * ((-((q - 1) ^ 2 * p6 t)) * cos ((q - 1) * θ))) = (lam6 * p6 t) * cos ((q - 1) * θ)
    linear_combination (-(1 / y t) * cos ((q - 1) * θ)) * r6 + (lam6 * p6 t * cos ((q - 1) * θ)) * hyy
  · show -(1 / y t) * ((p6'' t) * sin ((q - 1) * θ) + 1 / A * ((-((q - 1) ^ 2 * p6 t)) * sin ((q - 1) * θ))) = (lam6 * p6 t) * sin ((q - 1) * θ)
    linear_combination (-(1 / y t) * sin ((q - 1) * θ)) * r6 + (lam6 * p6 t * sin ((q - 1) * θ)) * hyy

theorem V13_add_smul (q θ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 r : ℝ) :
    V13 q θ a0 a1 a2 a3 a4 a5 a6 + r • V13 q θ b0 b1 b2 b3 b4 b5 b6 =
      V13 q θ (a0 + r * b0) (a1 + r * b1) (a2 + r * b2) (a3 + r * b3) (a4 + r * b4) (a5 + r * b5) (a6 + r * b6) := by
  funext i
  fin_cases i
  · show a0 * cos θ + r * (b0 * cos θ) = (a0 + r * b0) * cos θ
    ring
  · show a0 * sin θ + r * (b0 * sin θ) = (a0 + r * b0) * sin θ
    ring
  · show a1 * cos (q * θ) + r * (b1 * cos (q * θ)) = (a1 + r * b1) * cos (q * θ)
    ring
  · show a1 * sin (q * θ) + r * (b1 * sin (q * θ)) = (a1 + r * b1) * sin (q * θ)
    ring
  · show a2 * cos ((q + 1) * θ) + r * (b2 * cos ((q + 1) * θ)) = (a2 + r * b2) * cos ((q + 1) * θ)
    ring
  · show a2 * sin ((q + 1) * θ) + r * (b2 * sin ((q + 1) * θ)) = (a2 + r * b2) * sin ((q + 1) * θ)
    ring
  · show a3 + r * (b3) = (a3 + r * b3)
    ring
  · show a4 * cos ((2 * q + 1) * θ) + r * (b4 * cos ((2 * q + 1) * θ)) = (a4 + r * b4) * cos ((2 * q + 1) * θ)
    ring
  · show a4 * sin ((2 * q + 1) * θ) + r * (b4 * sin ((2 * q + 1) * θ)) = (a4 + r * b4) * sin ((2 * q + 1) * θ)
    ring
  · show a5 * cos ((q + 2) * θ) + r * (b5 * cos ((q + 2) * θ)) = (a5 + r * b5) * cos ((q + 2) * θ)
    ring
  · show a5 * sin ((q + 2) * θ) + r * (b5 * sin ((q + 2) * θ)) = (a5 + r * b5) * sin ((q + 2) * θ)
    ring
  · show a6 * cos ((q - 1) * θ) + r * (b6 * cos ((q - 1) * θ)) = (a6 + r * b6) * cos ((q - 1) * θ)
    ring
  · show a6 * sin ((q - 1) * θ) + r * (b6 * sin ((q - 1) * θ)) = (a6 + r * b6) * sin ((q - 1) * θ)
    ring

theorem V13_smul (q θ a0 a1 a2 a3 a4 a5 a6 r : ℝ) :
    r • V13 q θ a0 a1 a2 a3 a4 a5 a6 = V13 q θ (r * a0) (r * a1) (r * a2) (r * a3) (r * a4) (r * a5) (r * a6) := by
  funext i
  fin_cases i
  · show r * (a0 * cos θ) = (r * a0) * cos θ
    ring
  · show r * (a0 * sin θ) = (r * a0) * sin θ
    ring
  · show r * (a1 * cos (q * θ)) = (r * a1) * cos (q * θ)
    ring
  · show r * (a1 * sin (q * θ)) = (r * a1) * sin (q * θ)
    ring
  · show r * (a2 * cos ((q + 1) * θ)) = (r * a2) * cos ((q + 1) * θ)
    ring
  · show r * (a2 * sin ((q + 1) * θ)) = (r * a2) * sin ((q + 1) * θ)
    ring
  · show r * (a3) = (r * a3)
    ring
  · show r * (a4 * cos ((2 * q + 1) * θ)) = (r * a4) * cos ((2 * q + 1) * θ)
    ring
  · show r * (a4 * sin ((2 * q + 1) * θ)) = (r * a4) * sin ((2 * q + 1) * θ)
    ring
  · show r * (a5 * cos ((q + 2) * θ)) = (r * a5) * cos ((q + 2) * θ)
    ring
  · show r * (a5 * sin ((q + 2) * θ)) = (r * a5) * sin ((q + 2) * θ)
    ring
  · show r * (a6 * cos ((q - 1) * θ)) = (r * a6) * cos ((q - 1) * θ)
    ring
  · show r * (a6 * sin ((q - 1) * θ)) = (r * a6) * sin ((q - 1) * θ)
    ring

theorem V13_congr {q θ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℝ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) :
    V13 q θ a0 a1 a2 a3 a4 a5 a6 = V13 q θ b0 b1 b2 b3 b4 b5 b6 := by
  subst h0 h1 h2 h3 h4 h5 h6
  rfl

theorem dot_V13_V13 (q θ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℝ) :
    dot (V13 q θ a0 a1 a2 a3 a4 a5 a6) (V13 q θ b0 b1 b2 b3 b4 b5 b6) = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5 + a6 * b6 := by
  simp only [dot, V13, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination (a0 * b0) * Real.cos_sq_add_sin_sq θ + (a1 * b1) * Real.cos_sq_add_sin_sq (q * θ) + (a2 * b2) * Real.cos_sq_add_sin_sq ((q + 1) * θ) + (a4 * b4) * Real.cos_sq_add_sin_sq ((2 * q + 1) * θ) + (a5 * b5) * Real.cos_sq_add_sin_sq ((q + 2) * θ) + (a6 * b6) * Real.cos_sq_add_sin_sq ((q - 1) * θ)

theorem dot_W13_W13 (q θ a0 a1 a2 a4 a5 a6 b0 b1 b2 b4 b5 b6 : ℝ) :
    dot (W13 q θ a0 a1 a2 a4 a5 a6) (W13 q θ b0 b1 b2 b4 b5 b6) = a0 * b0 + q ^ 2 * (a1 * b1) + (q + 1) ^ 2 * (a2 * b2) + (2 * q + 1) ^ 2 * (a4 * b4) + (q + 2) ^ 2 * (a5 * b5) + (q - 1) ^ 2 * (a6 * b6) := by
  simp only [dot, W13, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination (a0 * b0) * Real.cos_sq_add_sin_sq θ + (q ^ 2 * (a1 * b1)) * Real.cos_sq_add_sin_sq (q * θ) + ((q + 1) ^ 2 * (a2 * b2)) * Real.cos_sq_add_sin_sq ((q + 1) * θ) + ((2 * q + 1) ^ 2 * (a4 * b4)) * Real.cos_sq_add_sin_sq ((2 * q + 1) * θ) + ((q + 2) ^ 2 * (a5 * b5)) * Real.cos_sq_add_sin_sq ((q + 2) * θ) + ((q - 1) ^ 2 * (a6 * b6)) * Real.cos_sq_add_sin_sq ((q - 1) * θ)

theorem dot_V13_W13 (q θ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b4 b5 b6 : ℝ) :
    dot (V13 q θ a0 a1 a2 a3 a4 a5 a6) (W13 q θ b0 b1 b2 b4 b5 b6) = 0 := by
  simp only [dot, V13, W13, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

theorem dot_W13_V13 (q θ a0 a1 a2 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℝ) :
    dot (W13 q θ a0 a1 a2 a4 a5 a6) (V13 q θ b0 b1 b2 b3 b4 b5 b6) = 0 := by
  simp only [dot, V13, W13, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

theorem V13_add (q θ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℝ) :
    V13 q θ a0 a1 a2 a3 a4 a5 a6 + V13 q θ b0 b1 b2 b3 b4 b5 b6 = V13 q θ (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) := by
  funext i
  fin_cases i
  · show a0 * cos θ + b0 * cos θ = (a0 + b0) * cos θ
    ring
  · show a0 * sin θ + b0 * sin θ = (a0 + b0) * sin θ
    ring
  · show a1 * cos (q * θ) + b1 * cos (q * θ) = (a1 + b1) * cos (q * θ)
    ring
  · show a1 * sin (q * θ) + b1 * sin (q * θ) = (a1 + b1) * sin (q * θ)
    ring
  · show a2 * cos ((q + 1) * θ) + b2 * cos ((q + 1) * θ) = (a2 + b2) * cos ((q + 1) * θ)
    ring
  · show a2 * sin ((q + 1) * θ) + b2 * sin ((q + 1) * θ) = (a2 + b2) * sin ((q + 1) * θ)
    ring
  · show a3 + b3 = (a3 + b3)
    ring
  · show a4 * cos ((2 * q + 1) * θ) + b4 * cos ((2 * q + 1) * θ) = (a4 + b4) * cos ((2 * q + 1) * θ)
    ring
  · show a4 * sin ((2 * q + 1) * θ) + b4 * sin ((2 * q + 1) * θ) = (a4 + b4) * sin ((2 * q + 1) * θ)
    ring
  · show a5 * cos ((q + 2) * θ) + b5 * cos ((q + 2) * θ) = (a5 + b5) * cos ((q + 2) * θ)
    ring
  · show a5 * sin ((q + 2) * θ) + b5 * sin ((q + 2) * θ) = (a5 + b5) * sin ((q + 2) * θ)
    ring
  · show a6 * cos ((q - 1) * θ) + b6 * cos ((q - 1) * θ) = (a6 + b6) * cos ((q - 1) * θ)
    ring
  · show a6 * sin ((q - 1) * θ) + b6 * sin ((q - 1) * θ) = (a6 + b6) * sin ((q - 1) * θ)
    ring


/-! ## Weights of the deformation family -/

/-- Weight of the `sn` mode. -/
def aSn (q u : ℝ) : ℝ := 1 - u + k2 q * u
/-- Weight of the `cn` mode. -/
def aCn (u : ℝ) : ℝ := 1 - u
/-- Weight of the `dn` mode. -/
def aDn (u : ℝ) : ℝ := u
/-- Weight of the `sn² - c₀` mode. -/
def bb0 (q w : ℝ) : ℝ :=
  9 * ((q ^ 2 - 1) ^ 2 + q * (2 * q + 1) * (q + 2) * w) / ((q + 2) ^ 2 * (2 * q + 1) ^ 2)
/-- Weight of the `cn dn` mode. -/
def bb1 (q w : ℝ) : ℝ :=
  q * (q + 2) * (3 * (q + 1) ^ 2 - (2 * q + 1) * w) / ((q + 1) ^ 2 * (2 * q + 1) ^ 2)
/-- Weight of the `sn dn` mode. -/
def bb2 (q w : ℝ) : ℝ := q * (3 * (q + 1) ^ 2 - q * (q + 2) * w) / ((q + 1) ^ 2 * (q + 2))
/-- Neumann energy `E_p(u)`. -/
def EpD (q u : ℝ) : ℝ := (q - (2 * q + 1) * u) / (q * (q + 2))
/-- Neumann energy `E_q(w)`. -/
def EqD (q w : ℝ) : ℝ := ((2 * q + 1) * (q + 2) * w - 3 * (q + 1) ^ 2) / ((q + 1) ^ 2 * (q + 2))

/-! ## Lamé identities and scalar identities -/

/-- `n = 1` Lamé identity for `sn`, frequency `1`: `f″ - (m²/(q(q+2))) f = -λ y f` with `λ y = ep` (`n = 1`) or `3 ep` (`n = 2`). -/
theorem lame_sn (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (-(S*D ^ 2) - (k2 q)*S*C ^ 2) - 1/(q*(q+2))*S = -((ep q (S ^ 2)))*S := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-S*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (-S) * hdk
  simp only [k2, ep]
  field_simp
  ring

/-- `n = 1` Lamé identity for `cn`, frequency `q`: `f″ - (m²/(q(q+2))) f = -λ y f` with `λ y = ep` (`n = 1`) or `3 ep` (`n = 2`). -/
theorem lame_cn (q S C D : ℝ) (hq : 1 < q) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (-(C*D ^ 2) + (k2 q)*S ^ 2*C) - q ^ 2/(q*(q+2))*C = -((ep q (S ^ 2)))*C := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-C) * hdk
  simp only [k2, ep]
  field_simp
  ring

/-- `n = 1` Lamé identity for `dn`, frequency `q+1`: `f″ - (m²/(q(q+2))) f = -λ y f` with `λ y = ep` (`n = 1`) or `3 ep` (`n = 2`). -/
theorem lame_dn (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) :
    (-((k2 q)*(C ^ 2*D - S ^ 2*D))) - (q+1) ^ 2/(q*(q+2))*D = -((ep q (S ^ 2)))*D := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-D*(q - 1)*(q + 1)/(q*(q + 2))) * hsc
  simp only [k2, ep]
  field_simp
  ring

/-- `n = 2` Lamé identity for `cn dn`, frequency `2q+1`: `f″ - (m²/(q(q+2))) f = -λ y f` with `λ y = ep` (`n = 1`) or `3 ep` (`n = 2`). -/
theorem lame_cn_dn (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*S ^ 2*C*D) - (2*q+1) ^ 2/(q*(q+2))*(C*D) = -(3*(ep q (S ^ 2)))*(C*D) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-C*D*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (-C*D) * hdk
  simp only [k2, ep]
  field_simp
  ring

/-- `n = 2` Lamé identity for `sn dn`, frequency `q+2`: `f″ - (m²/(q(q+2))) f = -λ y f` with `λ y = ep` (`n = 1`) or `3 ep` (`n = 2`). -/
theorem lame_sn_dn (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (-(S*D ^ 3) - 4*(k2 q)*S*C ^ 2*D + (k2 q)*S ^ 3*D) - (q+2) ^ 2/(q*(q+2))*(S*D) = -(3*(ep q (S ^ 2)))*(S*D) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-4*D*S*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (-D*S) * hdk
  simp only [k2, ep]
  field_simp
  ring

/-- `n = 2` Lamé identity for `sn cn`, frequency `q-1`: `f″ - (m²/(q(q+2))) f = -λ y f` with `λ y = ep` (`n = 1`) or `3 ep` (`n = 2`). -/
theorem lame_sn_cn (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (-(4*S*C*D ^ 2) - (k2 q)*S*C ^ 3 + (k2 q)*S ^ 3*C) - (q-1) ^ 2/(q*(q+2))*(S*C) = -(3*(ep q (S ^ 2)))*(S*C) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-C*S*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (-4*C*S) * hdk
  simp only [k2, ep]
  field_simp
  ring

/-- `n = 2` Lamé identity for the `θ`-invariant mode `sn² - c₀`. -/
theorem lame_sn_sq (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (2*(C ^ 2*D ^ 2 - S ^ 2*D ^ 2 - (k2 q)*S ^ 2*C ^ 2)) = -(3*(ep q (S ^ 2)))*(S ^ 2 - (c0 q)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (2*(D ^ 2*q ^ 2 + 2*D ^ 2*q - S ^ 2*q ^ 2 + S ^ 2)/(q*(q + 2))) * hsc + (-2*(2*S ^ 2 - 1)) * hdk
  simp only [k2, c0, ep]
  field_simp
  ring

private theorem s_sph (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*S)*(a*S) + (a*C)*(a*C) + ((B0 q)*(S ^ 2 - (c0 q)))*((B0 q)*(S ^ 2 - (c0 q))) + (b1*(C*D))*(b1*(C*D)) + (b2*(S*D))*(b2*(S*D)) = 1 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (D ^ 2*b1 ^ 2 + a ^ 2) * hsc + (-S ^ 2*b1 ^ 2 + S ^ 2*b2 ^ 2 + b1 ^ 2) * hdk + (1) * ha + ((S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (-S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_sphP (S C a : ℝ) (hsc : S ^ 2 + C ^ 2 = 1) (ha : a ^ 2 = 3 / 4) :
    (a*S)*(a*S) + (a*C)*(a*C) + (0)*(0) + (0)*(0) + (0)*(0) = 3/4 := by
  linear_combination (a ^ 2) * hsc + (1) * ha

private theorem s_sphQ (q S C D b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (0)*(0) + (0)*(0) + ((B0 q)*(S ^ 2 - (c0 q)))*((B0 q)*(S ^ 2 - (c0 q))) + (b1*(C*D))*(b1*(C*D)) + (b2*(S*D))*(b2*(S*D)) = 1/4 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (D ^ 2*b1 ^ 2) * hsc + (-S ^ 2*b1 ^ 2 + S ^ 2*b2 ^ 2 + b1 ^ 2) * hdk + ((S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (-S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_E (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*(C*D))*(a*(C*D)) + (a*(-(S*D)))*(a*(-(S*D))) + ((B0 q)*(2*S*C*D))*((B0 q)*(2*S*C*D)) + (b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2))*(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)) + (b2*(C*D ^ 2 - (k2 q)*S ^ 2*C))*(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)) = (yq q (S ^ 2)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((4*C ^ 2*S ^ 2*b1 ^ 2*q ^ 6 + 4*C ^ 2*S ^ 2*b1 ^ 2*q ^ 5 - 7*C ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 8*C ^ 2*S ^ 2*b1 ^ 2*q ^ 3 + 2*C ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 4*C ^ 2*S ^ 2*b1 ^ 2*q + C ^ 2*S ^ 2*b1 ^ 2 + 4*D ^ 4*b2 ^ 2*q ^ 6 + 20*D ^ 4*b2 ^ 2*q ^ 5 + 33*D ^ 4*b2 ^ 2*q ^ 4 + 20*D ^ 4*b2 ^ 2*q ^ 3 + 4*D ^ 4*b2 ^ 2*q ^ 2 + 8*D ^ 2*S ^ 2*b1 ^ 2*q ^ 6 + 24*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 10*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 20*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 - 18*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 - 4*D ^ 2*S ^ 2*b1 ^ 2*q - 8*D ^ 2*S ^ 2*b2 ^ 2*q ^ 6 - 24*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 - 10*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 + 20*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 + 18*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 + 4*D ^ 2*S ^ 2*b2 ^ 2*q + 9*D ^ 2*S ^ 2*q ^ 6 - 18*D ^ 2*S ^ 2*q ^ 4 + 9*D ^ 2*S ^ 2*q ^ 2 + 4*D ^ 2*a ^ 2*q ^ 6 + 20*D ^ 2*a ^ 2*q ^ 5 + 33*D ^ 2*a ^ 2*q ^ 4 + 20*D ^ 2*a ^ 2*q ^ 3 + 4*D ^ 2*a ^ 2*q ^ 2 - 4*S ^ 4*b1 ^ 2*q ^ 6 - 4*S ^ 4*b1 ^ 2*q ^ 5 + 7*S ^ 4*b1 ^ 2*q ^ 4 + 8*S ^ 4*b1 ^ 2*q ^ 3 - 2*S ^ 4*b1 ^ 2*q ^ 2 - 4*S ^ 4*b1 ^ 2*q - S ^ 4*b1 ^ 2 + 4*S ^ 4*b2 ^ 2*q ^ 6 + 4*S ^ 4*b2 ^ 2*q ^ 5 - 7*S ^ 4*b2 ^ 2*q ^ 4 - 8*S ^ 4*b2 ^ 2*q ^ 3 + 2*S ^ 4*b2 ^ 2*q ^ 2 + 4*S ^ 4*b2 ^ 2*q + S ^ 4*b2 ^ 2 + 4*S ^ 2*b1 ^ 2*q ^ 6 + 4*S ^ 2*b1 ^ 2*q ^ 5 - 7*S ^ 2*b1 ^ 2*q ^ 4 - 8*S ^ 2*b1 ^ 2*q ^ 3 + 2*S ^ 2*b1 ^ 2*q ^ 2 + 4*S ^ 2*b1 ^ 2*q + S ^ 2*b1 ^ 2)/(q ^ 2*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hsc + ((4*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 20*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 + 33*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 + 20*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 4*D ^ 2*S ^ 2*b1 ^ 2*q - 4*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 - 20*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 - 33*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 - 20*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 - 4*D ^ 2*S ^ 2*b2 ^ 2*q + 4*D ^ 2*b2 ^ 2*q ^ 5 + 20*D ^ 2*b2 ^ 2*q ^ 4 + 33*D ^ 2*b2 ^ 2*q ^ 3 + 20*D ^ 2*b2 ^ 2*q ^ 2 + 4*D ^ 2*b2 ^ 2*q - 12*S ^ 4*b1 ^ 2*q ^ 5 - 36*S ^ 4*b1 ^ 2*q ^ 4 - 15*S ^ 4*b1 ^ 2*q ^ 3 + 30*S ^ 4*b1 ^ 2*q ^ 2 + 27*S ^ 4*b1 ^ 2*q + 6*S ^ 4*b1 ^ 2 + 12*S ^ 4*b2 ^ 2*q ^ 5 + 36*S ^ 4*b2 ^ 2*q ^ 4 + 15*S ^ 4*b2 ^ 2*q ^ 3 - 30*S ^ 4*b2 ^ 2*q ^ 2 - 27*S ^ 4*b2 ^ 2*q - 6*S ^ 4*b2 ^ 2 - 9*S ^ 4*q ^ 5 + 18*S ^ 4*q ^ 3 - 9*S ^ 4*q + 12*S ^ 2*b1 ^ 2*q ^ 5 + 44*S ^ 2*b1 ^ 2*q ^ 4 + 43*S ^ 2*b1 ^ 2*q ^ 3 - 14*S ^ 2*b1 ^ 2*q - 4*S ^ 2*b1 ^ 2 - 16*S ^ 2*b2 ^ 2*q ^ 5 - 56*S ^ 2*b2 ^ 2*q ^ 4 - 48*S ^ 2*b2 ^ 2*q ^ 3 + 10*S ^ 2*b2 ^ 2*q ^ 2 + 23*S ^ 2*b2 ^ 2*q + 6*S ^ 2*b2 ^ 2 + 9*S ^ 2*q ^ 5 - 18*S ^ 2*q ^ 3 + 9*S ^ 2*q + 4*a ^ 2*q ^ 5 + 20*a ^ 2*q ^ 4 + 33*a ^ 2*q ^ 3 + 20*a ^ 2*q ^ 2 + 4*a ^ 2*q + 4*b2 ^ 2*q ^ 5 + 20*b2 ^ 2*q ^ 4 + 33*b2 ^ 2*q ^ 3 + 20*b2 ^ 2*q ^ 2 + 4*b2 ^ 2*q)/(q*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hdk + (-(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * ha + (S ^ 2*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb1 + (-(S - 1)*(S + 1)*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb2
  simp only [k2, B0, yq]
  field_simp
  ring

private theorem s_G (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    1 ^ 2*((a*S)*(a*S)) + q ^ 2*((a*C)*(a*C)) + (2*q+1) ^ 2*((b1*(C*D))*(b1*(C*D))) + (q+2) ^ 2*((b2*(S*D))*(b2*(S*D))) = q*(q+2)*(yq q (S ^ 2)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (4*D ^ 2*b1 ^ 2*q ^ 2 + 4*D ^ 2*b1 ^ 2*q + D ^ 2*b1 ^ 2 + a ^ 2*q ^ 2) * hsc + (-4*S ^ 2*b1 ^ 2*q ^ 2 - 4*S ^ 2*b1 ^ 2*q - S ^ 2*b1 ^ 2 + S ^ 2*b2 ^ 2*q ^ 2 + 4*S ^ 2*b2 ^ 2*q + 4*S ^ 2*b2 ^ 2 + 4*b1 ^ 2*q ^ 2 + 4*b1 ^ 2*q + b1 ^ 2) * hdk + (-S ^ 2*q ^ 2 + S ^ 2 + q ^ 2) * ha + ((S - 1)*(S + 1)*(2*q + 1) ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (-S ^ 2*(q + 2)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/q) * hb2
  simp only [k2, yq]
  field_simp
  ring

private theorem s_xxt (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*S)*(a*(C*D)) + (a*C)*(a*(-(S*D))) + ((B0 q)*(S ^ 2 - (c0 q)))*((B0 q)*(2*S*C*D)) + (b1*(C*D))*(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)) + (b2*(S*D))*(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)) = 0 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-C*D*S*b1 ^ 2*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (-C*D*S*(b1 - b2)*(b1 + b2)) * hdk + (C*D*S*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1)/(q*(q + 2))) * hb1 + (-C*D*S*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_HH (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*S/3)*(a*S/3) + (a*C/3)*(a*C/3) + (-((B0 q)*(S ^ 2 - (c0 q))))*(-((B0 q)*(S ^ 2 - (c0 q)))) + (-(b1*(C*D)))*(-(b1*(C*D))) + (-(b2*(S*D)))*(-(b2*(S*D))) = 1/3 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((9*D ^ 2*b1 ^ 2 + a ^ 2)/9) * hsc + (-S ^ 2*b1 ^ 2 + S ^ 2*b2 ^ 2 + b1 ^ 2) * hdk + (1/9) * ha + ((S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (-S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_Hx (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*S/3)*(a*S) + (a*C/3)*(a*C) + (-((B0 q)*(S ^ 2 - (c0 q))))*((B0 q)*(S ^ 2 - (c0 q))) + (-(b1*(C*D)))*(b1*(C*D)) + (-(b2*(S*D)))*(b2*(S*D)) = 0 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((-3*D ^ 2*b1 ^ 2 + a ^ 2)/3) * hsc + (S ^ 2*b1 ^ 2 - S ^ 2*b2 ^ 2 - b1 ^ 2) * hdk + (1/3) * ha + (-(S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_Hxt (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*S/3)*(a*(C*D)) + (a*C/3)*(a*(-(S*D))) + (-((B0 q)*(S ^ 2 - (c0 q))))*((B0 q)*(2*S*C*D)) + (-(b1*(C*D)))*(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)) + (-(b2*(S*D)))*(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)) = 0 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (C*D*S*b1 ^ 2*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (C*D*S*(b1 - b2)*(b1 + b2)) * hdk + (-C*D*S*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1)/(q*(q + 2))) * hb1 + (C*D*S*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_Ltt (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*(-(S*D ^ 2) - (k2 q)*S*C ^ 2))*(a*S/3) + (a*(-(C*D ^ 2) + (k2 q)*S ^ 2*C))*(a*C/3) + ((B0 q)*(2*(C ^ 2*D ^ 2 - S ^ 2*D ^ 2 - (k2 q)*S ^ 2*C ^ 2)))*(-((B0 q)*(S ^ 2 - (c0 q)))) + (b1*(-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*S ^ 2*C*D))*(-(b1*(C*D))) + (b2*(-(S*D ^ 3) - 4*(k2 q)*S*C ^ 2*D + (k2 q)*S ^ 3*D))*(-(b2*(S*D))) = (yq q (S ^ 2))/3 - 1/(q+2) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-(-24*C ^ 2*D ^ 2*b1 ^ 2*q ^ 6 - 120*C ^ 2*D ^ 2*b1 ^ 2*q ^ 5 - 174*C ^ 2*D ^ 2*b1 ^ 2*q ^ 4 + 174*C ^ 2*D ^ 2*b1 ^ 2*q ^ 2 + 120*C ^ 2*D ^ 2*b1 ^ 2*q + 24*C ^ 2*D ^ 2*b1 ^ 2 - 24*D ^ 4*b1 ^ 2*q ^ 6 - 168*D ^ 4*b1 ^ 2*q ^ 5 - 438*D ^ 4*b1 ^ 2*q ^ 4 - 516*D ^ 4*b1 ^ 2*q ^ 3 - 264*D ^ 4*b1 ^ 2*q ^ 2 - 48*D ^ 4*b1 ^ 2*q + 120*D ^ 2*S ^ 2*b1 ^ 2*q ^ 6 + 600*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 870*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 870*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 - 600*D ^ 2*S ^ 2*b1 ^ 2*q - 120*D ^ 2*S ^ 2*b1 ^ 2 - 96*D ^ 2*S ^ 2*b2 ^ 2*q ^ 6 - 480*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 - 696*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 + 696*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 + 480*D ^ 2*S ^ 2*b2 ^ 2*q + 96*D ^ 2*S ^ 2*b2 ^ 2 + 27*D ^ 2*S ^ 2*q ^ 6 + 54*D ^ 2*S ^ 2*q ^ 5 - 54*D ^ 2*S ^ 2*q ^ 4 - 108*D ^ 2*S ^ 2*q ^ 3 + 27*D ^ 2*S ^ 2*q ^ 2 + 54*D ^ 2*S ^ 2*q + 8*D ^ 2*a ^ 2*q ^ 6 + 56*D ^ 2*a ^ 2*q ^ 5 + 146*D ^ 2*a ^ 2*q ^ 4 + 172*D ^ 2*a ^ 2*q ^ 3 + 88*D ^ 2*a ^ 2*q ^ 2 + 16*D ^ 2*a ^ 2*q - 24*D ^ 2*b1 ^ 2*q ^ 6 - 120*D ^ 2*b1 ^ 2*q ^ 5 - 174*D ^ 2*b1 ^ 2*q ^ 4 + 174*D ^ 2*b1 ^ 2*q ^ 2 + 120*D ^ 2*b1 ^ 2*q + 24*D ^ 2*b1 ^ 2 - 9*D ^ 2*q ^ 6 - 27*D ^ 2*q ^ 5 + 9*D ^ 2*q ^ 4 + 63*D ^ 2*q ^ 3 - 36*D ^ 2*q - 27*S ^ 4*q ^ 6 + 81*S ^ 4*q ^ 4 - 81*S ^ 4*q ^ 2 + 27*S ^ 4 + 9*S ^ 2*q ^ 6 + 9*S ^ 2*q ^ 5 - 36*S ^ 2*q ^ 4 - 18*S ^ 2*q ^ 3 + 45*S ^ 2*q ^ 2 + 9*S ^ 2*q - 18*S ^ 2)/(6*q*(q + 2) ^ 3*(2*q + 1) ^ 2)) * hsc + (-(24*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 120*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 + 198*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 + 120*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 24*D ^ 2*S ^ 2*b1 ^ 2*q - 24*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 - 120*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 - 198*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 - 120*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 - 24*D ^ 2*S ^ 2*b2 ^ 2*q - 24*D ^ 2*b1 ^ 2*q ^ 5 - 120*D ^ 2*b1 ^ 2*q ^ 4 - 198*D ^ 2*b1 ^ 2*q ^ 3 - 120*D ^ 2*b1 ^ 2*q ^ 2 - 24*D ^ 2*b1 ^ 2*q - 144*S ^ 4*b1 ^ 2*q ^ 5 - 432*S ^ 4*b1 ^ 2*q ^ 4 - 180*S ^ 4*b1 ^ 2*q ^ 3 + 360*S ^ 4*b1 ^ 2*q ^ 2 + 324*S ^ 4*b1 ^ 2*q + 72*S ^ 4*b1 ^ 2 + 144*S ^ 4*b2 ^ 2*q ^ 5 + 432*S ^ 4*b2 ^ 2*q ^ 4 + 180*S ^ 4*b2 ^ 2*q ^ 3 - 360*S ^ 4*b2 ^ 2*q ^ 2 - 324*S ^ 4*b2 ^ 2*q - 72*S ^ 4*b2 ^ 2 - 54*S ^ 4*q ^ 5 + 108*S ^ 4*q ^ 3 - 54*S ^ 4*q + 192*S ^ 2*b1 ^ 2*q ^ 5 + 624*S ^ 2*b1 ^ 2*q ^ 4 + 408*S ^ 2*b1 ^ 2*q ^ 3 - 300*S ^ 2*b1 ^ 2*q ^ 2 - 354*S ^ 2*b1 ^ 2*q - 84*S ^ 2*b1 ^ 2 - 120*S ^ 2*b2 ^ 2*q ^ 5 - 408*S ^ 2*b2 ^ 2*q ^ 4 - 318*S ^ 2*b2 ^ 2*q ^ 3 + 120*S ^ 2*b2 ^ 2*q ^ 2 + 192*S ^ 2*b2 ^ 2*q + 48*S ^ 2*b2 ^ 2 + 45*S ^ 2*q ^ 5 + 18*S ^ 2*q ^ 4 - 108*S ^ 2*q ^ 3 - 18*S ^ 2*q ^ 2 + 63*S ^ 2*q + 8*a ^ 2*q ^ 5 + 40*a ^ 2*q ^ 4 + 66*a ^ 2*q ^ 3 + 40*a ^ 2*q ^ 2 + 8*a ^ 2*q - 48*b1 ^ 2*q ^ 5 - 192*b1 ^ 2*q ^ 4 - 228*b1 ^ 2*q ^ 3 - 60*b1 ^ 2*q ^ 2 + 30*b1 ^ 2*q + 12*b1 ^ 2 - 9*q ^ 5 - 9*q ^ 4 + 27*q ^ 3 + 9*q ^ 2 - 18*q)/(6*q*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hdk + ((S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(3*q*(q + 2))) * ha + (-(S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)*(6*S ^ 2*q ^ 2 - 6*S ^ 2 - 2*q ^ 2 - 2*q + 1)/(q ^ 2*(q + 2) ^ 2)) * hb1 + (S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)*(6*S ^ 2*q ^ 2 - 6*S ^ 2 - 5*q ^ 2 - 2*q + 4)/(q ^ 2*(q + 2) ^ 2)) * hb2
  simp only [k2, c0, B0, yq]
  field_simp
  ring

private theorem s_Lthth (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (-(a*S))*(a*S/3) + (-(q ^ 2*a*C))*(a*C/3) + (0)*(-((B0 q)*(S ^ 2 - (c0 q)))) + (-((2*q+1) ^ 2*b1*(C*D)))*(-(b1*(C*D))) + (-((q+2) ^ 2*b2*(S*D)))*(-(b2*(S*D))) = q*(q+2)*(yq q (S ^ 2))/3 + q := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-(-12*D ^ 2*b1 ^ 2*q ^ 2 - 12*D ^ 2*b1 ^ 2*q - 3*D ^ 2*b1 ^ 2 + a ^ 2*q ^ 2)/3) * hsc + (-4*S ^ 2*b1 ^ 2*q ^ 2 - 4*S ^ 2*b1 ^ 2*q - S ^ 2*b1 ^ 2 + S ^ 2*b2 ^ 2*q ^ 2 + 4*S ^ 2*b2 ^ 2*q + 4*S ^ 2*b2 ^ 2 + 4*b1 ^ 2*q ^ 2 + 4*b1 ^ 2*q + b1 ^ 2) * hdk + ((S ^ 2*q ^ 2 - S ^ 2 - q ^ 2)/3) * ha + ((S - 1)*(S + 1)*(2*q + 1) ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (-S ^ 2*(q + 2)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/q) * hb2
  simp only [k2, c0, B0, yq]
  field_simp
  ring

private theorem s_xttx (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*(-(S*D ^ 2) - (k2 q)*S*C ^ 2))*(a*S) + (a*(-(C*D ^ 2) + (k2 q)*S ^ 2*C))*(a*C) + ((B0 q)*(2*(C ^ 2*D ^ 2 - S ^ 2*D ^ 2 - (k2 q)*S ^ 2*C ^ 2)))*((B0 q)*(S ^ 2 - (c0 q))) + (b1*(-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*S ^ 2*C*D))*(b1*(C*D)) + (b2*(-(S*D ^ 3) - 4*(k2 q)*S*C ^ 2*D + (k2 q)*S ^ 3*D))*(b2*(S*D)) = -(yq q (S ^ 2)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-(8*C ^ 2*D ^ 2*b1 ^ 2*q ^ 6 + 40*C ^ 2*D ^ 2*b1 ^ 2*q ^ 5 + 58*C ^ 2*D ^ 2*b1 ^ 2*q ^ 4 - 58*C ^ 2*D ^ 2*b1 ^ 2*q ^ 2 - 40*C ^ 2*D ^ 2*b1 ^ 2*q - 8*C ^ 2*D ^ 2*b1 ^ 2 + 8*D ^ 4*b1 ^ 2*q ^ 6 + 56*D ^ 4*b1 ^ 2*q ^ 5 + 146*D ^ 4*b1 ^ 2*q ^ 4 + 172*D ^ 4*b1 ^ 2*q ^ 3 + 88*D ^ 4*b1 ^ 2*q ^ 2 + 16*D ^ 4*b1 ^ 2*q - 40*D ^ 2*S ^ 2*b1 ^ 2*q ^ 6 - 200*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 - 290*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 + 290*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 200*D ^ 2*S ^ 2*b1 ^ 2*q + 40*D ^ 2*S ^ 2*b1 ^ 2 + 32*D ^ 2*S ^ 2*b2 ^ 2*q ^ 6 + 160*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 + 232*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 - 232*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 - 160*D ^ 2*S ^ 2*b2 ^ 2*q - 32*D ^ 2*S ^ 2*b2 ^ 2 - 9*D ^ 2*S ^ 2*q ^ 6 - 18*D ^ 2*S ^ 2*q ^ 5 + 18*D ^ 2*S ^ 2*q ^ 4 + 36*D ^ 2*S ^ 2*q ^ 3 - 9*D ^ 2*S ^ 2*q ^ 2 - 18*D ^ 2*S ^ 2*q + 8*D ^ 2*a ^ 2*q ^ 6 + 56*D ^ 2*a ^ 2*q ^ 5 + 146*D ^ 2*a ^ 2*q ^ 4 + 172*D ^ 2*a ^ 2*q ^ 3 + 88*D ^ 2*a ^ 2*q ^ 2 + 16*D ^ 2*a ^ 2*q + 8*D ^ 2*b1 ^ 2*q ^ 6 + 40*D ^ 2*b1 ^ 2*q ^ 5 + 58*D ^ 2*b1 ^ 2*q ^ 4 - 58*D ^ 2*b1 ^ 2*q ^ 2 - 40*D ^ 2*b1 ^ 2*q - 8*D ^ 2*b1 ^ 2 + 3*D ^ 2*q ^ 6 + 9*D ^ 2*q ^ 5 - 3*D ^ 2*q ^ 4 - 21*D ^ 2*q ^ 3 + 12*D ^ 2*q + 9*S ^ 4*q ^ 6 - 27*S ^ 4*q ^ 4 + 27*S ^ 4*q ^ 2 - 9*S ^ 4 - 3*S ^ 2*q ^ 6 - 3*S ^ 2*q ^ 5 + 12*S ^ 2*q ^ 4 + 6*S ^ 2*q ^ 3 - 15*S ^ 2*q ^ 2 - 3*S ^ 2*q + 6*S ^ 2)/(2*q*(q + 2) ^ 3*(2*q + 1) ^ 2)) * hsc + (-(-8*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 - 40*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 66*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 - 40*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 - 8*D ^ 2*S ^ 2*b1 ^ 2*q + 8*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 + 40*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 + 66*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 + 40*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 + 8*D ^ 2*S ^ 2*b2 ^ 2*q + 8*D ^ 2*b1 ^ 2*q ^ 5 + 40*D ^ 2*b1 ^ 2*q ^ 4 + 66*D ^ 2*b1 ^ 2*q ^ 3 + 40*D ^ 2*b1 ^ 2*q ^ 2 + 8*D ^ 2*b1 ^ 2*q + 48*S ^ 4*b1 ^ 2*q ^ 5 + 144*S ^ 4*b1 ^ 2*q ^ 4 + 60*S ^ 4*b1 ^ 2*q ^ 3 - 120*S ^ 4*b1 ^ 2*q ^ 2 - 108*S ^ 4*b1 ^ 2*q - 24*S ^ 4*b1 ^ 2 - 48*S ^ 4*b2 ^ 2*q ^ 5 - 144*S ^ 4*b2 ^ 2*q ^ 4 - 60*S ^ 4*b2 ^ 2*q ^ 3 + 120*S ^ 4*b2 ^ 2*q ^ 2 + 108*S ^ 4*b2 ^ 2*q + 24*S ^ 4*b2 ^ 2 + 18*S ^ 4*q ^ 5 - 36*S ^ 4*q ^ 3 + 18*S ^ 4*q - 64*S ^ 2*b1 ^ 2*q ^ 5 - 208*S ^ 2*b1 ^ 2*q ^ 4 - 136*S ^ 2*b1 ^ 2*q ^ 3 + 100*S ^ 2*b1 ^ 2*q ^ 2 + 118*S ^ 2*b1 ^ 2*q + 28*S ^ 2*b1 ^ 2 + 40*S ^ 2*b2 ^ 2*q ^ 5 + 136*S ^ 2*b2 ^ 2*q ^ 4 + 106*S ^ 2*b2 ^ 2*q ^ 3 - 40*S ^ 2*b2 ^ 2*q ^ 2 - 64*S ^ 2*b2 ^ 2*q - 16*S ^ 2*b2 ^ 2 - 15*S ^ 2*q ^ 5 - 6*S ^ 2*q ^ 4 + 36*S ^ 2*q ^ 3 + 6*S ^ 2*q ^ 2 - 21*S ^ 2*q + 8*a ^ 2*q ^ 5 + 40*a ^ 2*q ^ 4 + 66*a ^ 2*q ^ 3 + 40*a ^ 2*q ^ 2 + 8*a ^ 2*q + 16*b1 ^ 2*q ^ 5 + 64*b1 ^ 2*q ^ 4 + 76*b1 ^ 2*q ^ 3 + 20*b1 ^ 2*q ^ 2 - 10*b1 ^ 2*q - 4*b1 ^ 2 + 3*q ^ 5 + 3*q ^ 4 - 9*q ^ 3 - 3*q ^ 2 + 6*q)/(2*q*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hdk + ((S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * ha + ((S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)*(6*S ^ 2*q ^ 2 - 6*S ^ 2 - 2*q ^ 2 - 2*q + 1)/(q ^ 2*(q + 2) ^ 2)) * hb1 + (-S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)*(6*S ^ 2*q ^ 2 - 6*S ^ 2 - 5*q ^ 2 - 2*q + 4)/(q ^ 2*(q + 2) ^ 2)) * hb2
  simp only [k2, c0, B0, yq]
  field_simp
  ring

private theorem s_xththx (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (-(a*S))*(a*S) + (-(q ^ 2*a*C))*(a*C) + (0)*((B0 q)*(S ^ 2 - (c0 q))) + (-((2*q+1) ^ 2*b1*(C*D)))*(b1*(C*D)) + (-((q+2) ^ 2*b2*(S*D)))*(b2*(S*D)) = -(q*(q+2)*(yq q (S ^ 2))) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (-4*D ^ 2*b1 ^ 2*q ^ 2 - 4*D ^ 2*b1 ^ 2*q - D ^ 2*b1 ^ 2 - a ^ 2*q ^ 2) * hsc + (4*S ^ 2*b1 ^ 2*q ^ 2 + 4*S ^ 2*b1 ^ 2*q + S ^ 2*b1 ^ 2 - S ^ 2*b2 ^ 2*q ^ 2 - 4*S ^ 2*b2 ^ 2*q - 4*S ^ 2*b2 ^ 2 - 4*b1 ^ 2*q ^ 2 - 4*b1 ^ 2*q - b1 ^ 2) * hdk + (S ^ 2*q ^ 2 - S ^ 2 - q ^ 2) * ha + (-(S - 1)*(S + 1)*(2*q + 1) ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (S ^ 2*(q + 2)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/q) * hb2
  simp only [k2, c0, B0, yq]
  field_simp
  ring

private theorem s_Hptx (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*(C*D)/3)*(a*S) + (a*(-(S*D))/3)*(a*C) + (-((B0 q)*(2*S*C*D)))*((B0 q)*(S ^ 2 - (c0 q))) + (-(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)))*(b1*(C*D)) + (-(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)))*(b2*(S*D)) = 0 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (C*D*S*b1 ^ 2*(q - 1)*(q + 1)/(q*(q + 2))) * hsc + (C*D*S*(b1 - b2)*(b1 + b2)) * hdk + (-C*D*S*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1)/(q*(q + 2))) * hb1 + (C*D*S*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_Hm (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (-(1/2)*(4/3*(a*S)))*(-(1/2)*(4/3*(a*S))) + (-(1/2)*(4/3*(a*C)))*(-(1/2)*(4/3*(a*C))) + (-(1/2)*(4*((B0 q)*(S ^ 2 - (c0 q)))))*(-(1/2)*(4*((B0 q)*(S ^ 2 - (c0 q))))) + (-(1/2)*(4*(b1*(C*D))))*(-(1/2)*(4*(b1*(C*D)))) + (-(1/2)*(4*(b2*(S*D))))*(-(1/2)*(4*(b2*(S*D)))) = 4/3 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (4*(9*D ^ 2*b1 ^ 2 + a ^ 2)/9) * hsc + (-4*(S ^ 2*b1 ^ 2 - S ^ 2*b2 ^ 2 - b1 ^ 2)) * hdk + (4/9) * ha + (4*(S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb1 + (-4*S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hb2
  simp only [k2, c0, B0]
  field_simp
  ring

private theorem s_W (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*(C*D)/3)*(a*(C*D)/3) + (a*(-(S*D))/3)*(a*(-(S*D))/3) + (-((B0 q)*(2*S*C*D)))*(-((B0 q)*(2*S*C*D))) + (-(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)))*(-(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2))) + (-(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)))*(-(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C))) = -(5*q ^ 2*S ^ 2 - 5*q ^ 2 - q - 5*S ^ 2)/(6*q*(q+2)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((36*C ^ 2*S ^ 2*b1 ^ 2*q ^ 6 + 36*C ^ 2*S ^ 2*b1 ^ 2*q ^ 5 - 63*C ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 72*C ^ 2*S ^ 2*b1 ^ 2*q ^ 3 + 18*C ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 36*C ^ 2*S ^ 2*b1 ^ 2*q + 9*C ^ 2*S ^ 2*b1 ^ 2 + 36*D ^ 4*b2 ^ 2*q ^ 6 + 180*D ^ 4*b2 ^ 2*q ^ 5 + 297*D ^ 4*b2 ^ 2*q ^ 4 + 180*D ^ 4*b2 ^ 2*q ^ 3 + 36*D ^ 4*b2 ^ 2*q ^ 2 + 72*D ^ 2*S ^ 2*b1 ^ 2*q ^ 6 + 216*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 90*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 180*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 - 162*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 - 36*D ^ 2*S ^ 2*b1 ^ 2*q - 72*D ^ 2*S ^ 2*b2 ^ 2*q ^ 6 - 216*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 - 90*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 + 180*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 + 162*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 + 36*D ^ 2*S ^ 2*b2 ^ 2*q + 81*D ^ 2*S ^ 2*q ^ 6 - 162*D ^ 2*S ^ 2*q ^ 4 + 81*D ^ 2*S ^ 2*q ^ 2 + 4*D ^ 2*a ^ 2*q ^ 6 + 20*D ^ 2*a ^ 2*q ^ 5 + 33*D ^ 2*a ^ 2*q ^ 4 + 20*D ^ 2*a ^ 2*q ^ 3 + 4*D ^ 2*a ^ 2*q ^ 2 - 36*S ^ 4*b1 ^ 2*q ^ 6 - 36*S ^ 4*b1 ^ 2*q ^ 5 + 63*S ^ 4*b1 ^ 2*q ^ 4 + 72*S ^ 4*b1 ^ 2*q ^ 3 - 18*S ^ 4*b1 ^ 2*q ^ 2 - 36*S ^ 4*b1 ^ 2*q - 9*S ^ 4*b1 ^ 2 + 36*S ^ 4*b2 ^ 2*q ^ 6 + 36*S ^ 4*b2 ^ 2*q ^ 5 - 63*S ^ 4*b2 ^ 2*q ^ 4 - 72*S ^ 4*b2 ^ 2*q ^ 3 + 18*S ^ 4*b2 ^ 2*q ^ 2 + 36*S ^ 4*b2 ^ 2*q + 9*S ^ 4*b2 ^ 2 + 36*S ^ 2*b1 ^ 2*q ^ 6 + 36*S ^ 2*b1 ^ 2*q ^ 5 - 63*S ^ 2*b1 ^ 2*q ^ 4 - 72*S ^ 2*b1 ^ 2*q ^ 3 + 18*S ^ 2*b1 ^ 2*q ^ 2 + 36*S ^ 2*b1 ^ 2*q + 9*S ^ 2*b1 ^ 2)/(9*q ^ 2*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hsc + ((36*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 180*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 + 297*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 + 180*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 36*D ^ 2*S ^ 2*b1 ^ 2*q - 36*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 - 180*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 - 297*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 - 180*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 - 36*D ^ 2*S ^ 2*b2 ^ 2*q + 36*D ^ 2*b2 ^ 2*q ^ 5 + 180*D ^ 2*b2 ^ 2*q ^ 4 + 297*D ^ 2*b2 ^ 2*q ^ 3 + 180*D ^ 2*b2 ^ 2*q ^ 2 + 36*D ^ 2*b2 ^ 2*q - 108*S ^ 4*b1 ^ 2*q ^ 5 - 324*S ^ 4*b1 ^ 2*q ^ 4 - 135*S ^ 4*b1 ^ 2*q ^ 3 + 270*S ^ 4*b1 ^ 2*q ^ 2 + 243*S ^ 4*b1 ^ 2*q + 54*S ^ 4*b1 ^ 2 + 108*S ^ 4*b2 ^ 2*q ^ 5 + 324*S ^ 4*b2 ^ 2*q ^ 4 + 135*S ^ 4*b2 ^ 2*q ^ 3 - 270*S ^ 4*b2 ^ 2*q ^ 2 - 243*S ^ 4*b2 ^ 2*q - 54*S ^ 4*b2 ^ 2 - 81*S ^ 4*q ^ 5 + 162*S ^ 4*q ^ 3 - 81*S ^ 4*q + 108*S ^ 2*b1 ^ 2*q ^ 5 + 396*S ^ 2*b1 ^ 2*q ^ 4 + 387*S ^ 2*b1 ^ 2*q ^ 3 - 126*S ^ 2*b1 ^ 2*q - 36*S ^ 2*b1 ^ 2 - 144*S ^ 2*b2 ^ 2*q ^ 5 - 504*S ^ 2*b2 ^ 2*q ^ 4 - 432*S ^ 2*b2 ^ 2*q ^ 3 + 90*S ^ 2*b2 ^ 2*q ^ 2 + 207*S ^ 2*b2 ^ 2*q + 54*S ^ 2*b2 ^ 2 + 81*S ^ 2*q ^ 5 - 162*S ^ 2*q ^ 3 + 81*S ^ 2*q + 4*a ^ 2*q ^ 5 + 20*a ^ 2*q ^ 4 + 33*a ^ 2*q ^ 3 + 20*a ^ 2*q ^ 2 + 4*a ^ 2*q + 36*b2 ^ 2*q ^ 5 + 180*b2 ^ 2*q ^ 4 + 297*b2 ^ 2*q ^ 3 + 180*b2 ^ 2*q ^ 2 + 36*b2 ^ 2*q)/(9*q*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hdk + (-(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(9*q*(q + 2))) * ha + (S ^ 2*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb1 + (-(S - 1)*(S + 1)*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb2
  simp only [k2, B0]
  field_simp
  ring

private theorem s_P (q S C D a b1 b2 : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    (a*(C*D)/3)*(a*(C*D)) + (a*(-(S*D))/3)*(a*(-(S*D))) + (-((B0 q)*(2*S*C*D)))*((B0 q)*(2*S*C*D)) + (-(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)))*(b1*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)) + (-(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)))*(b2*(C*D ^ 2 - (k2 q)*S ^ 2*C)) = (q-1)*(q*S ^ 2 - q + S ^ 2)/(2*q*(q+2)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((-12*C ^ 2*S ^ 2*b1 ^ 2*q ^ 6 - 12*C ^ 2*S ^ 2*b1 ^ 2*q ^ 5 + 21*C ^ 2*S ^ 2*b1 ^ 2*q ^ 4 + 24*C ^ 2*S ^ 2*b1 ^ 2*q ^ 3 - 6*C ^ 2*S ^ 2*b1 ^ 2*q ^ 2 - 12*C ^ 2*S ^ 2*b1 ^ 2*q - 3*C ^ 2*S ^ 2*b1 ^ 2 - 12*D ^ 4*b2 ^ 2*q ^ 6 - 60*D ^ 4*b2 ^ 2*q ^ 5 - 99*D ^ 4*b2 ^ 2*q ^ 4 - 60*D ^ 4*b2 ^ 2*q ^ 3 - 12*D ^ 4*b2 ^ 2*q ^ 2 - 24*D ^ 2*S ^ 2*b1 ^ 2*q ^ 6 - 72*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 - 30*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 + 60*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 + 54*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 + 12*D ^ 2*S ^ 2*b1 ^ 2*q + 24*D ^ 2*S ^ 2*b2 ^ 2*q ^ 6 + 72*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 + 30*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 - 60*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 - 54*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 - 12*D ^ 2*S ^ 2*b2 ^ 2*q - 27*D ^ 2*S ^ 2*q ^ 6 + 54*D ^ 2*S ^ 2*q ^ 4 - 27*D ^ 2*S ^ 2*q ^ 2 + 4*D ^ 2*a ^ 2*q ^ 6 + 20*D ^ 2*a ^ 2*q ^ 5 + 33*D ^ 2*a ^ 2*q ^ 4 + 20*D ^ 2*a ^ 2*q ^ 3 + 4*D ^ 2*a ^ 2*q ^ 2 + 12*S ^ 4*b1 ^ 2*q ^ 6 + 12*S ^ 4*b1 ^ 2*q ^ 5 - 21*S ^ 4*b1 ^ 2*q ^ 4 - 24*S ^ 4*b1 ^ 2*q ^ 3 + 6*S ^ 4*b1 ^ 2*q ^ 2 + 12*S ^ 4*b1 ^ 2*q + 3*S ^ 4*b1 ^ 2 - 12*S ^ 4*b2 ^ 2*q ^ 6 - 12*S ^ 4*b2 ^ 2*q ^ 5 + 21*S ^ 4*b2 ^ 2*q ^ 4 + 24*S ^ 4*b2 ^ 2*q ^ 3 - 6*S ^ 4*b2 ^ 2*q ^ 2 - 12*S ^ 4*b2 ^ 2*q - 3*S ^ 4*b2 ^ 2 - 12*S ^ 2*b1 ^ 2*q ^ 6 - 12*S ^ 2*b1 ^ 2*q ^ 5 + 21*S ^ 2*b1 ^ 2*q ^ 4 + 24*S ^ 2*b1 ^ 2*q ^ 3 - 6*S ^ 2*b1 ^ 2*q ^ 2 - 12*S ^ 2*b1 ^ 2*q - 3*S ^ 2*b1 ^ 2)/(3*q ^ 2*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hsc + ((-12*D ^ 2*S ^ 2*b1 ^ 2*q ^ 5 - 60*D ^ 2*S ^ 2*b1 ^ 2*q ^ 4 - 99*D ^ 2*S ^ 2*b1 ^ 2*q ^ 3 - 60*D ^ 2*S ^ 2*b1 ^ 2*q ^ 2 - 12*D ^ 2*S ^ 2*b1 ^ 2*q + 12*D ^ 2*S ^ 2*b2 ^ 2*q ^ 5 + 60*D ^ 2*S ^ 2*b2 ^ 2*q ^ 4 + 99*D ^ 2*S ^ 2*b2 ^ 2*q ^ 3 + 60*D ^ 2*S ^ 2*b2 ^ 2*q ^ 2 + 12*D ^ 2*S ^ 2*b2 ^ 2*q - 12*D ^ 2*b2 ^ 2*q ^ 5 - 60*D ^ 2*b2 ^ 2*q ^ 4 - 99*D ^ 2*b2 ^ 2*q ^ 3 - 60*D ^ 2*b2 ^ 2*q ^ 2 - 12*D ^ 2*b2 ^ 2*q + 36*S ^ 4*b1 ^ 2*q ^ 5 + 108*S ^ 4*b1 ^ 2*q ^ 4 + 45*S ^ 4*b1 ^ 2*q ^ 3 - 90*S ^ 4*b1 ^ 2*q ^ 2 - 81*S ^ 4*b1 ^ 2*q - 18*S ^ 4*b1 ^ 2 - 36*S ^ 4*b2 ^ 2*q ^ 5 - 108*S ^ 4*b2 ^ 2*q ^ 4 - 45*S ^ 4*b2 ^ 2*q ^ 3 + 90*S ^ 4*b2 ^ 2*q ^ 2 + 81*S ^ 4*b2 ^ 2*q + 18*S ^ 4*b2 ^ 2 + 27*S ^ 4*q ^ 5 - 54*S ^ 4*q ^ 3 + 27*S ^ 4*q - 36*S ^ 2*b1 ^ 2*q ^ 5 - 132*S ^ 2*b1 ^ 2*q ^ 4 - 129*S ^ 2*b1 ^ 2*q ^ 3 + 42*S ^ 2*b1 ^ 2*q + 12*S ^ 2*b1 ^ 2 + 48*S ^ 2*b2 ^ 2*q ^ 5 + 168*S ^ 2*b2 ^ 2*q ^ 4 + 144*S ^ 2*b2 ^ 2*q ^ 3 - 30*S ^ 2*b2 ^ 2*q ^ 2 - 69*S ^ 2*b2 ^ 2*q - 18*S ^ 2*b2 ^ 2 - 27*S ^ 2*q ^ 5 + 54*S ^ 2*q ^ 3 - 27*S ^ 2*q + 4*a ^ 2*q ^ 5 + 20*a ^ 2*q ^ 4 + 33*a ^ 2*q ^ 3 + 20*a ^ 2*q ^ 2 + 4*a ^ 2*q - 12*b2 ^ 2*q ^ 5 - 60*b2 ^ 2*q ^ 4 - 99*b2 ^ 2*q ^ 3 - 60*b2 ^ 2*q ^ 2 - 12*b2 ^ 2*q)/(3*q*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hdk + (-(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(3*q*(q + 2))) * ha + (-S ^ 2*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb1 + ((S - 1)*(S + 1)*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb2
  simp only [k2, B0]
  field_simp
  ring

private theorem s_K (q S C D : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) :
    (-((3*(q+1)/(2*q*(q+2)))*(q-1))*(2*S*C*D)) ^ 2 - (yq q (S ^ 2))*(-((3*(q+1)/(2*q*(q+2)))*(q-1))*(2*(C ^ 2*D ^ 2 - S ^ 2*D ^ 2 - (k2 q)*S ^ 2*C ^ 2))) = 4/3*(yq q (S ^ 2)) ^ 3 - 8*q ^ 2*(3*(q+1)/(2*q*(q+2))) ^ 3/(3*(q+1)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (9*(q - 1)*(q + 1) ^ 2*(D ^ 2*S ^ 2*q ^ 3 + D ^ 2*S ^ 2*q ^ 2 - 2*D ^ 2*S ^ 2*q + D ^ 2*q ^ 3 + 2*D ^ 2*q ^ 2 + S ^ 4*q ^ 3 - S ^ 4*q ^ 2 - S ^ 4*q + S ^ 4 - S ^ 2*q ^ 3 + S ^ 2*q)/(2*q ^ 3*(q + 2) ^ 3)) * hsc + (-9*(q - 1)*(q + 1) ^ 2*(S ^ 2*q + S ^ 2 - q)/(2*q ^ 2*(q + 2) ^ 2)) * hdk
  simp only [k2, yq]
  field_simp
  ring

private theorem z_eta (q C D a b1 b2 : ℝ) (hq : 1 < q) (hc1 : C ^ 2 = 1) (hd1 : D ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb2 : b2 ^ 2 = 3 * q / (4 * (q + 2))) :
    1 ^ 2*((a*(C*D))*(a*(C*D))) + q ^ 2*((a*(-(0*D)))*(a*(-(0*D)))) + (2*q+1) ^ 2*((b1*(-(0*D ^ 2) - (k2 q)*0*C ^ 2))*(b1*(-(0*D ^ 2) - (k2 q)*0*C ^ 2))) + (q+2) ^ 2*((b2*(C*D ^ 2 - (k2 q)*0 ^ 2*C))*(b2*(C*D ^ 2 - (k2 q)*0 ^ 2*C))) = 3*(q + 1) ^ 2/4 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (D ^ 2*(D ^ 2*b2 ^ 2*q ^ 2 + 4*D ^ 2*b2 ^ 2*q + 4*D ^ 2*b2 ^ 2 + a ^ 2)) * hc1 + (D ^ 2*b2 ^ 2*q ^ 2 + 4*D ^ 2*b2 ^ 2*q + 4*D ^ 2*b2 ^ 2 + a ^ 2 + b2 ^ 2*q ^ 2 + 4*b2 ^ 2*q + 4*b2 ^ 2) * hd1 + (1) * ha + ((q + 2) ^ 2) * hb2
  simp only [k2]
  field_simp
  ring

private theorem z_tt (q C D a b1 b2 : ℝ) (hq : 1 < q) (hc1 : C ^ 2 = 1) (hd1 : D ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) :
    (a*(-(0*D ^ 2) - (k2 q)*0*C ^ 2))*(a*(-(0*D ^ 2) - (k2 q)*0*C ^ 2)) + (a*(-(C*D ^ 2) + (k2 q)*0 ^ 2*C))*(a*(-(C*D ^ 2) + (k2 q)*0 ^ 2*C)) + ((B0 q)*(2*(C ^ 2*D ^ 2 - 0 ^ 2*D ^ 2 - (k2 q)*0 ^ 2*C ^ 2)))*((B0 q)*(2*(C ^ 2*D ^ 2 - 0 ^ 2*D ^ 2 - (k2 q)*0 ^ 2*C ^ 2))) + (b1*(-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*0 ^ 2*C*D))*(b1*(-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*0 ^ 2*C*D)) + (b2*(-(0*D ^ 3) - 4*(k2 q)*0*C ^ 2*D + (k2 q)*0 ^ 3*D))*(b2*(-(0*D ^ 3) - 4*(k2 q)*0*C ^ 2*D + (k2 q)*0 ^ 3*D)) = 3*(q + 1)*(5*q ^ 2 - q + 2)/(4*q*(q + 2) ^ 2) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (D ^ 2*(4*C ^ 4*b1 ^ 2*q ^ 6 + 4*C ^ 4*b1 ^ 2*q ^ 5 - 7*C ^ 4*b1 ^ 2*q ^ 4 - 8*C ^ 4*b1 ^ 2*q ^ 3 + 2*C ^ 4*b1 ^ 2*q ^ 2 + 4*C ^ 4*b1 ^ 2*q + C ^ 4*b1 ^ 2 + 8*C ^ 2*D ^ 2*b1 ^ 2*q ^ 6 + 24*C ^ 2*D ^ 2*b1 ^ 2*q ^ 5 + 10*C ^ 2*D ^ 2*b1 ^ 2*q ^ 4 - 20*C ^ 2*D ^ 2*b1 ^ 2*q ^ 3 - 18*C ^ 2*D ^ 2*b1 ^ 2*q ^ 2 - 4*C ^ 2*D ^ 2*b1 ^ 2*q + 9*C ^ 2*D ^ 2*q ^ 6 - 18*C ^ 2*D ^ 2*q ^ 4 + 9*C ^ 2*D ^ 2*q ^ 2 + 4*C ^ 2*b1 ^ 2*q ^ 6 + 4*C ^ 2*b1 ^ 2*q ^ 5 - 7*C ^ 2*b1 ^ 2*q ^ 4 - 8*C ^ 2*b1 ^ 2*q ^ 3 + 2*C ^ 2*b1 ^ 2*q ^ 2 + 4*C ^ 2*b1 ^ 2*q + C ^ 2*b1 ^ 2 + 4*D ^ 4*b1 ^ 2*q ^ 6 + 20*D ^ 4*b1 ^ 2*q ^ 5 + 33*D ^ 4*b1 ^ 2*q ^ 4 + 20*D ^ 4*b1 ^ 2*q ^ 3 + 4*D ^ 4*b1 ^ 2*q ^ 2 + 4*D ^ 2*a ^ 2*q ^ 6 + 20*D ^ 2*a ^ 2*q ^ 5 + 33*D ^ 2*a ^ 2*q ^ 4 + 20*D ^ 2*a ^ 2*q ^ 3 + 4*D ^ 2*a ^ 2*q ^ 2 + 8*D ^ 2*b1 ^ 2*q ^ 6 + 24*D ^ 2*b1 ^ 2*q ^ 5 + 10*D ^ 2*b1 ^ 2*q ^ 4 - 20*D ^ 2*b1 ^ 2*q ^ 3 - 18*D ^ 2*b1 ^ 2*q ^ 2 - 4*D ^ 2*b1 ^ 2*q + 9*D ^ 2*q ^ 6 - 18*D ^ 2*q ^ 4 + 9*D ^ 2*q ^ 2 + 4*b1 ^ 2*q ^ 6 + 4*b1 ^ 2*q ^ 5 - 7*b1 ^ 2*q ^ 4 - 8*b1 ^ 2*q ^ 3 + 2*b1 ^ 2*q ^ 2 + 4*b1 ^ 2*q + b1 ^ 2)/(q ^ 2*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hc1 + ((4*D ^ 4*b1 ^ 2*q ^ 6 + 20*D ^ 4*b1 ^ 2*q ^ 5 + 33*D ^ 4*b1 ^ 2*q ^ 4 + 20*D ^ 4*b1 ^ 2*q ^ 3 + 4*D ^ 4*b1 ^ 2*q ^ 2 + 4*D ^ 2*a ^ 2*q ^ 6 + 20*D ^ 2*a ^ 2*q ^ 5 + 33*D ^ 2*a ^ 2*q ^ 4 + 20*D ^ 2*a ^ 2*q ^ 3 + 4*D ^ 2*a ^ 2*q ^ 2 + 12*D ^ 2*b1 ^ 2*q ^ 6 + 44*D ^ 2*b1 ^ 2*q ^ 5 + 43*D ^ 2*b1 ^ 2*q ^ 4 - 14*D ^ 2*b1 ^ 2*q ^ 2 - 4*D ^ 2*b1 ^ 2*q + 9*D ^ 2*q ^ 6 - 18*D ^ 2*q ^ 4 + 9*D ^ 2*q ^ 2 + 4*a ^ 2*q ^ 6 + 20*a ^ 2*q ^ 5 + 33*a ^ 2*q ^ 4 + 20*a ^ 2*q ^ 3 + 4*a ^ 2*q ^ 2 + 16*b1 ^ 2*q ^ 6 + 48*b1 ^ 2*q ^ 5 + 36*b1 ^ 2*q ^ 4 - 8*b1 ^ 2*q ^ 3 - 12*b1 ^ 2*q ^ 2 + b1 ^ 2 + 9*q ^ 6 - 18*q ^ 4 + 9*q ^ 2)/(q ^ 2*(q + 2) ^ 2*(2*q + 1) ^ 2)) * hd1 + (1) * ha + ((2*q ^ 2 + 2*q - 1) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hb1
  simp only [k2, B0]
  field_simp
  ring

private theorem z_thth (q C D a b1 b2 : ℝ) (hq : 1 < q) (hc1 : C ^ 2 = 1) (hd1 : D ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) :
    (-(a*0))*(-(a*0)) + (-(q ^ 2*a*C))*(-(q ^ 2*a*C)) + (0)*(0) + (-((2*q+1) ^ 2*b1*(C*D)))*(-((2*q+1) ^ 2*b1*(C*D))) + (-((q+2) ^ 2*b2*(0*D)))*(-((q+2) ^ 2*b2*(0*D))) = 3*q*(q + 1) ^ 2*(5*q + 2)/4 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (16*D ^ 2*b1 ^ 2*q ^ 4 + 32*D ^ 2*b1 ^ 2*q ^ 3 + 24*D ^ 2*b1 ^ 2*q ^ 2 + 8*D ^ 2*b1 ^ 2*q + D ^ 2*b1 ^ 2 + a ^ 2*q ^ 4) * hc1 + (b1 ^ 2*(2*q + 1) ^ 4) * hd1 + (q ^ 4) * ha + ((2*q + 1) ^ 4) * hb1
  field_simp
  ring

private theorem z_ttthth (q C D a b1 b2 : ℝ) (hq : 1 < q) (hc1 : C ^ 2 = 1) (hd1 : D ^ 2 = 1) (ha : a ^ 2 = 3 / 4) (hb1 : b1 ^ 2 = 3 * q * (q + 2) / (4 * (2 * q + 1) ^ 2)) :
    (a*(-(0*D ^ 2) - (k2 q)*0*C ^ 2))*(-(a*0)) + (a*(-(C*D ^ 2) + (k2 q)*0 ^ 2*C))*(-(q ^ 2*a*C)) + ((B0 q)*(2*(C ^ 2*D ^ 2 - 0 ^ 2*D ^ 2 - (k2 q)*0 ^ 2*C ^ 2)))*(0) + (b1*(-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*0 ^ 2*C*D))*(-((2*q+1) ^ 2*b1*(C*D))) + (b2*(-(0*D ^ 3) - 4*(k2 q)*0*C ^ 2*D + (k2 q)*0 ^ 3*D))*(-((q+2) ^ 2*b2*(0*D))) = 3*(q + 1)*(3*q - 1)/4 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (D ^ 2*(4*C ^ 2*b1 ^ 2*q ^ 4 + 4*C ^ 2*b1 ^ 2*q ^ 3 - 3*C ^ 2*b1 ^ 2*q ^ 2 - 4*C ^ 2*b1 ^ 2*q - C ^ 2*b1 ^ 2 + 4*D ^ 2*b1 ^ 2*q ^ 4 + 12*D ^ 2*b1 ^ 2*q ^ 3 + 9*D ^ 2*b1 ^ 2*q ^ 2 + 2*D ^ 2*b1 ^ 2*q + a ^ 2*q ^ 4 + 2*a ^ 2*q ^ 3 + 4*b1 ^ 2*q ^ 4 + 4*b1 ^ 2*q ^ 3 - 3*b1 ^ 2*q ^ 2 - 4*b1 ^ 2*q - b1 ^ 2)/(q*(q + 2))) * hc1 + ((4*D ^ 2*b1 ^ 2*q ^ 4 + 12*D ^ 2*b1 ^ 2*q ^ 3 + 9*D ^ 2*b1 ^ 2*q ^ 2 + 2*D ^ 2*b1 ^ 2*q + a ^ 2*q ^ 4 + 2*a ^ 2*q ^ 3 + 8*b1 ^ 2*q ^ 4 + 16*b1 ^ 2*q ^ 3 + 6*b1 ^ 2*q ^ 2 - 2*b1 ^ 2*q - b1 ^ 2)/(q*(q + 2))) * hd1 + (q ^ 2) * ha + ((2*q + 1) ^ 2*(2*q ^ 2 + 2*q - 1)/(q*(q + 2))) * hb1
  simp only [k2, B0]
  field_simp
  ring

private theorem z_o1 (q C D a b1 b2 : ℝ)  :
    (a*(-(0*D ^ 2) - (k2 q)*0*C ^ 2))*(a*(C*D)) + (a*(-(C*D ^ 2) + (k2 q)*0 ^ 2*C))*(a*(-(0*D))) + ((B0 q)*(2*(C ^ 2*D ^ 2 - 0 ^ 2*D ^ 2 - (k2 q)*0 ^ 2*C ^ 2)))*((B0 q)*(2*0*C*D)) + (b1*(-(C*D ^ 3) - (k2 q)*C ^ 3*D + 4*(k2 q)*0 ^ 2*C*D))*(b1*(-(0*D ^ 2) - (k2 q)*0*C ^ 2)) + (b2*(-(0*D ^ 3) - 4*(k2 q)*0*C ^ 2*D + (k2 q)*0 ^ 3*D))*(b2*(C*D ^ 2 - (k2 q)*0 ^ 2*C)) = 0 := by
  ring

private theorem z_o2 (q C D a b1 b2 : ℝ)  :
    (-(a*0))*(a*(C*D)) + (-(q ^ 2*a*C))*(a*(-(0*D))) + (0)*((B0 q)*(2*0*C*D)) + (-((2*q+1) ^ 2*b1*(C*D)))*(b1*(-(0*D ^ 2) - (k2 q)*0*C ^ 2)) + (-((q+2) ^ 2*b2*(0*D)))*(b2*(C*D ^ 2 - (k2 q)*0 ^ 2*C)) = 0 := by
  ring

private theorem z_o3 (q C D a b1 b2 : ℝ)  :
    1 ^ 2*((a*(C*D))*(a*0)) + q ^ 2*((a*(-(0*D)))*(a*C)) + (2*q+1) ^ 2*((b1*(-(0*D ^ 2) - (k2 q)*0*C ^ 2))*(b1*(C*D))) + (q+2) ^ 2*((b2*(C*D ^ 2 - (k2 q)*0 ^ 2*C))*(b2*(0*D))) = 0 := by
  ring

private theorem d_sph (q S C D u w αs αc αd β0 β1 β2 β3 cp cq : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hAs : αs ^ 2 = cp * aSn q u) (hAc : αc ^ 2 = cp * aCn u) (hAd : αd ^ 2 = cp * aDn u) (hg0 : β0 ^ 2 = cq * bb0 q w) (hg1 : β1 ^ 2 = cq * bb1 q w) (hg2 : β2 ^ 2 = cq * bb2 q w) (hg3 : β3 ^ 2 = cq * w) :
    ((αs)*S)*((αs)*S) + ((αc)*C)*((αc)*C) + ((αd)*D)*((αd)*D) + ((β0)*(S ^ 2 - (c0 q)))*((β0)*(S ^ 2 - (c0 q))) + ((β1)*(C*D))*((β1)*(C*D)) + ((β2)*(S*D))*((β2)*(S*D)) + ((β3)*(S*C))*((β3)*(S*C)) = cp + cq := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((αc) ^ 2 + D ^ 2*(β1) ^ 2 + S ^ 2*(β3) ^ 2) * hsc + ((αd) ^ 2 - S ^ 2*(β1) ^ 2 + S ^ 2*(β2) ^ 2 + (β1) ^ 2) * hdk + (S ^ 2) * hAs + (-(S - 1)*(S + 1)) * hAc + (-(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hAd + ((3*S ^ 2*q + 3*S ^ 2 - q - 2) ^ 2/(9*(q + 1) ^ 2)) * hg0 + ((S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hg1 + (-S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hg2 + (-S ^ 2*(S - 1)*(S + 1)) * hg3
  simp only [k2, c0, aSn, aCn, aDn, bb0, bb1, bb2]
  field_simp
  ring

private theorem d_E (q S C D u w αs αc αd β0 β1 β2 β3 cp cq : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hAs : αs ^ 2 = cp * aSn q u) (hAc : αc ^ 2 = cp * aCn u) (hAd : αd ^ 2 = cp * aDn u) (hg0 : β0 ^ 2 = cq * bb0 q w) (hg1 : β1 ^ 2 = cq * bb1 q w) (hg2 : β2 ^ 2 = cq * bb2 q w) (hg3 : β3 ^ 2 = cq * w) :
    ((αs)*(C*D))*((αs)*(C*D)) + ((αc)*(-(S*D)))*((αc)*(-(S*D))) + ((αd)*(-((k2 q)*S*C)))*((αd)*(-((k2 q)*S*C))) + ((β0)*(2*S*C*D))*((β0)*(2*S*C*D)) + ((β1)*(-(S*D ^ 2) - (k2 q)*S*C ^ 2))*((β1)*(-(S*D ^ 2) - (k2 q)*S*C ^ 2)) + ((β2)*(C*D ^ 2 - (k2 q)*S ^ 2*C))*((β2)*(C*D ^ 2 - (k2 q)*S ^ 2*C)) + ((β3)*(C ^ 2*D - S ^ 2*D))*((β3)*(C ^ 2*D - S ^ 2*D)) = cp*((ep q (S ^ 2))/2 + (EpD q u)) + cq*(3*(ep q (S ^ 2))/2 + (EqD q w)) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) (((αd) ^ 2*S ^ 2*q ^ 4 - 2*(αd) ^ 2*S ^ 2*q ^ 2 + (αd) ^ 2*S ^ 2 + (αs) ^ 2*D ^ 2*q ^ 4 + 4*(αs) ^ 2*D ^ 2*q ^ 3 + 4*(αs) ^ 2*D ^ 2*q ^ 2 + C ^ 2*D ^ 2*(β3) ^ 2*q ^ 4 + 4*C ^ 2*D ^ 2*(β3) ^ 2*q ^ 3 + 4*C ^ 2*D ^ 2*(β3) ^ 2*q ^ 2 + C ^ 2*S ^ 2*(β1) ^ 2*q ^ 4 - 2*C ^ 2*S ^ 2*(β1) ^ 2*q ^ 2 + C ^ 2*S ^ 2*(β1) ^ 2 + D ^ 4*(β2) ^ 2*q ^ 4 + 4*D ^ 4*(β2) ^ 2*q ^ 3 + 4*D ^ 4*(β2) ^ 2*q ^ 2 + 4*D ^ 2*S ^ 2*(β0) ^ 2*q ^ 4 + 16*D ^ 2*S ^ 2*(β0) ^ 2*q ^ 3 + 16*D ^ 2*S ^ 2*(β0) ^ 2*q ^ 2 + 2*D ^ 2*S ^ 2*(β1) ^ 2*q ^ 4 + 4*D ^ 2*S ^ 2*(β1) ^ 2*q ^ 3 - 2*D ^ 2*S ^ 2*(β1) ^ 2*q ^ 2 - 4*D ^ 2*S ^ 2*(β1) ^ 2*q - 2*D ^ 2*S ^ 2*(β2) ^ 2*q ^ 4 - 4*D ^ 2*S ^ 2*(β2) ^ 2*q ^ 3 + 2*D ^ 2*S ^ 2*(β2) ^ 2*q ^ 2 + 4*D ^ 2*S ^ 2*(β2) ^ 2*q - 3*D ^ 2*S ^ 2*(β3) ^ 2*q ^ 4 - 12*D ^ 2*S ^ 2*(β3) ^ 2*q ^ 3 - 12*D ^ 2*S ^ 2*(β3) ^ 2*q ^ 2 + D ^ 2*(β3) ^ 2*q ^ 4 + 4*D ^ 2*(β3) ^ 2*q ^ 3 + 4*D ^ 2*(β3) ^ 2*q ^ 2 - S ^ 4*(β1) ^ 2*q ^ 4 + 2*S ^ 4*(β1) ^ 2*q ^ 2 - S ^ 4*(β1) ^ 2 + S ^ 4*(β2) ^ 2*q ^ 4 - 2*S ^ 4*(β2) ^ 2*q ^ 2 + S ^ 4*(β2) ^ 2 + S ^ 2*(β1) ^ 2*q ^ 4 - 2*S ^ 2*(β1) ^ 2*q ^ 2 + S ^ 2*(β1) ^ 2)/(q ^ 2*(q + 2) ^ 2)) * hsc + (-(-(αc) ^ 2*S ^ 2*q ^ 2 - 2*(αc) ^ 2*S ^ 2*q + (αs) ^ 2*S ^ 2*q ^ 2 + 2*(αs) ^ 2*S ^ 2*q - (αs) ^ 2*q ^ 2 - 2*(αs) ^ 2*q - D ^ 2*S ^ 2*(β1) ^ 2*q ^ 2 - 2*D ^ 2*S ^ 2*(β1) ^ 2*q + D ^ 2*S ^ 2*(β2) ^ 2*q ^ 2 + 2*D ^ 2*S ^ 2*(β2) ^ 2*q - D ^ 2*(β2) ^ 2*q ^ 2 - 2*D ^ 2*(β2) ^ 2*q + 4*S ^ 4*(β0) ^ 2*q ^ 2 + 8*S ^ 4*(β0) ^ 2*q + 3*S ^ 4*(β1) ^ 2*q ^ 2 - 3*S ^ 4*(β1) ^ 2 - 3*S ^ 4*(β2) ^ 2*q ^ 2 + 3*S ^ 4*(β2) ^ 2 - 4*S ^ 4*(β3) ^ 2*q ^ 2 - 8*S ^ 4*(β3) ^ 2*q - 4*S ^ 2*(β0) ^ 2*q ^ 2 - 8*S ^ 2*(β0) ^ 2*q - 3*S ^ 2*(β1) ^ 2*q ^ 2 - 2*S ^ 2*(β1) ^ 2*q + 2*S ^ 2*(β1) ^ 2 + 4*S ^ 2*(β2) ^ 2*q ^ 2 + 2*S ^ 2*(β2) ^ 2*q - 3*S ^ 2*(β2) ^ 2 + 4*S ^ 2*(β3) ^ 2*q ^ 2 + 8*S ^ 2*(β3) ^ 2*q - (β2) ^ 2*q ^ 2 - 2*(β2) ^ 2*q - (β3) ^ 2*q ^ 2 - 2*(β3) ^ 2*q)/(q*(q + 2))) * hdk + ((S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hAs + (-S ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hAc + (-S ^ 2*(S - 1)*(S + 1)*(q - 1) ^ 2*(q + 1) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hAd + (4*S ^ 2*(S - 1)*(S + 1)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hg0 + (S ^ 2*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - 2*q ^ 2 - 2*q + 1) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hg1 + (-(S - 1)*(S + 1)*(2*S ^ 2*q ^ 2 - 2*S ^ 2 - q ^ 2 - 2*q) ^ 2/(q ^ 2*(q + 2) ^ 2)) * hg2 + (-(2*S ^ 2 - 1) ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hg3
  simp only [k2, ep, aSn, aCn, aDn, bb0, bb1, bb2, EpD, EqD]
  field_simp
  ring

private theorem d_G (q S C D u w αs αc αd β1 β2 β3 cp cq : ℝ) (hq : 1 < q) (hsc : S ^ 2 + C ^ 2 = 1) (hdk : D ^ 2 + k2 q * S ^ 2 = 1) (hAs : αs ^ 2 = cp * aSn q u) (hAc : αc ^ 2 = cp * aCn u) (hAd : αd ^ 2 = cp * aDn u) (hg1 : β1 ^ 2 = cq * bb1 q w) (hg2 : β2 ^ 2 = cq * bb2 q w) (hg3 : β3 ^ 2 = cq * w) :
    1 ^ 2*(((αs)*S)*((αs)*S)) + q ^ 2*(((αc)*C)*((αc)*C)) + (q+1) ^ 2*(((αd)*D)*((αd)*D)) + (2*q+1) ^ 2*(((β1)*(C*D))*((β1)*(C*D))) + (q+2) ^ 2*(((β2)*(S*D))*((β2)*(S*D))) + (q-1) ^ 2*(((β3)*(S*C))*((β3)*(S*C))) = q*(q+2)*(cp*((ep q (S ^ 2))/2 - (EpD q u)) + cq*(3*(ep q (S ^ 2))/2 - (EqD q w))) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  linear_combination (norm := skip) ((αc) ^ 2*q ^ 2 + 4*D ^ 2*(β1) ^ 2*q ^ 2 + 4*D ^ 2*(β1) ^ 2*q + D ^ 2*(β1) ^ 2 + S ^ 2*(β3) ^ 2*q ^ 2 - 2*S ^ 2*(β3) ^ 2*q + S ^ 2*(β3) ^ 2) * hsc + ((αd) ^ 2*q ^ 2 + 2*(αd) ^ 2*q + (αd) ^ 2 - 4*S ^ 2*(β1) ^ 2*q ^ 2 - 4*S ^ 2*(β1) ^ 2*q - S ^ 2*(β1) ^ 2 + S ^ 2*(β2) ^ 2*q ^ 2 + 4*S ^ 2*(β2) ^ 2*q + 4*S ^ 2*(β2) ^ 2 + 4*(β1) ^ 2*q ^ 2 + 4*(β1) ^ 2*q + (β1) ^ 2) * hdk + (S ^ 2) * hAs + (-q ^ 2*(S - 1)*(S + 1)) * hAc + (-(q + 1) ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hAd + ((S - 1)*(S + 1)*(2*q + 1) ^ 2*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/(q*(q + 2))) * hg1 + (-S ^ 2*(q + 2)*(S ^ 2*q ^ 2 - S ^ 2 - q ^ 2 - 2*q)/q) * hg2 + (-S ^ 2*(S - 1)*(S + 1)*(q - 1) ^ 2) * hg3
  simp only [k2, ep, aSn, aCn, aDn, bb1, bb2, EpD, EqD]
  field_simp
  ring


/-! ## The tori `x : T² → S⁸(1) ⊂ 𝔼⁹` -/

/-- `x(t, θ) ∈ 𝔼⁹` with `s = sn`, `c = cn`, `d = dn`; see `chenTorus_eq` for the coordinates. -/
def chenTorus (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) : Fin 9 → ℝ :=
  V9 q θ (Ap * s t) (Ap * c t) (B0 q * (s t ^ 2 - c0 q)) (B1 q * (c t * d t)) (B2 q * (s t * d t))

/-- The component `x_p` (eigenvalue `4/3`). -/
def chenTorusP (q : ℝ) (s c _d : ℝ → ℝ) (t θ : ℝ) : Fin 9 → ℝ :=
  V9 q θ (Ap * s t) (Ap * c t) 0 0 0

/-- The component `x_q` (eigenvalue `4`). -/
def chenTorusQ (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) : Fin 9 → ℝ :=
  V9 q θ 0 0 (B0 q * (s t ^ 2 - c0 q)) (B1 q * (c t * d t)) (B2 q * (s t * d t))

/-- The mean curvature vector `H' = H + x` of `x` in `S⁸(1)`, in closed form. -/
def chenHprime (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) : Fin 9 → ℝ :=
  V9 q θ (Ap * s t / 3) (Ap * c t / 3) (-(B0 q * (s t ^ 2 - c0 q))) (-(B1 q * (c t * d t)))
    (-(B2 q * (s t * d t)))

theorem chenTorus_eq (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) :
    chenTorus q s c d t θ =
      ![Ap * s t * cos θ, Ap * s t * sin θ, Ap * c t * cos (q * θ), Ap * c t * sin (q * θ),
        B0 q * (s t ^ 2 - c0 q),
        B1 q * (c t * d t) * cos ((2 * q + 1) * θ), B1 q * (c t * d t) * sin ((2 * q + 1) * θ),
        B2 q * (s t * d t) * cos ((q + 2) * θ), B2 q * (s t * d t) * sin ((q + 2) * θ)] :=
  rfl

/-- Mass-symmetric 2-type decomposition `x = 0 + x_p + x_q`. -/
theorem chenTorus_eq_add (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) :
    chenTorus q s c d t θ = chenTorusP q s c d t θ + chenTorusQ q s c d t θ := by
  unfold chenTorus chenTorusP chenTorusQ
  rw [V9_add]
  exact V9_congr (by ring) (by ring) (by ring) (by ring) (by ring)

theorem chenTorusP_dot_Q (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) :
    dot (chenTorusP q s c d t θ) (chenTorusQ q s c d t θ) = 0 := by
  unfold chenTorusP chenTorusQ
  rw [dot_V9_V9]
  ring

theorem chenTorus_norm_sq {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) : dot (chenTorus q s c d t θ) (chenTorus q s c d t θ) = 1 := by
  unfold chenTorus
  rw [dot_V9_V9]
  linear_combination (s_sph q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))

theorem chenTorusP_norm_sq {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) : dot (chenTorusP q s c d t θ) (chenTorusP q s c d t θ) = 3 / 4 := by
  unfold chenTorusP
  rw [dot_V9_V9]
  linear_combination (s_sphP (s t) (c t) Ap (hJ.sn_sq_add_cn_sq t) Ap_sq)

theorem chenTorusQ_norm_sq {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) : dot (chenTorusQ q s c d t θ) (chenTorusQ q s c d t θ) = 1 / 4 := by
  unfold chenTorusQ
  rw [dot_V9_V9]
  linear_combination (s_sphQ q (s t) (c t) (d t) (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) (B1_sq hq) (B2_sq hq))

/-! ### First and second derivatives of `x` -/

theorem chen_pT {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    pT (chenTorus q s c d) t θ =
      V9 q θ (Ap * (c t * d t)) (Ap * -(s t * d t)) (B0 q * (2 * s t * c t * d t))
        (B1 q * (-(s t * d t ^ 2) - k2 q * s t * c t ^ 2))
        (B2 q * (c t * d t ^ 2 - k2 q * s t ^ 2 * c t)) := by
  funext i
  exact congrFun (congrFun (dT_V9 (q := q) (fun t => (hJ.deriv_sn t).const_mul Ap)
    (fun t => (hJ.deriv_cn t).const_mul Ap) (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (B0 q))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn hJ t).const_mul (B2 q))
    i) t) θ

theorem chen_pTT {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    pTT (chenTorus q s c d) t θ =
      V9 q θ (Ap * (-(s t * d t ^ 2) - k2 q * s t * c t ^ 2))
        (Ap * (-(c t * d t ^ 2) + k2 q * s t ^ 2 * c t))
        (B0 q * (2 * (c t ^ 2 * d t ^ 2 - s t ^ 2 * d t ^ 2 - k2 q * s t ^ 2 * c t ^ 2)))
        (B1 q * (-(c t * d t ^ 3) - k2 q * c t ^ 3 * d t + 4 * k2 q * s t ^ 2 * c t * d t))
        (B2 q * (-(s t * d t ^ 3) - 4 * k2 q * s t * c t ^ 2 * d t + k2 q * s t ^ 3 * d t)) := by
  funext i
  exact congrFun (congrFun ((congrArg dT (dT_V9 (q := q) (fun t => (hJ.deriv_sn t).const_mul Ap)
    (fun t => (hJ.deriv_cn t).const_mul Ap) (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (B0 q))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn hJ t).const_mul (B2 q))
    i)).trans (dT_V9 (q := q) (fun t => (hasDerivAt_cn_dn hJ t).const_mul Ap)
    (fun t => (hasDerivAt_neg_sn_dn hJ t).const_mul Ap)
    (fun t => (hasDerivAt_two_sn_cn_dn hJ t).const_mul (B0 q))
    (fun t => (hasDerivAt_cn_dn' hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn' hJ t).const_mul (B2 q))
    i)) t) θ

theorem chen_pTh (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) :
    pTh (chenTorus q s c d) t θ =
      W9 q θ (Ap * s t) (Ap * c t) (B1 q * (c t * d t)) (B2 q * (s t * d t)) := by
  funext i
  exact congrFun (congrFun (dTh_V9 (q := q) (p0 := fun t => Ap * s t) (p1 := fun t => Ap * c t)
    (p2 := fun t => B0 q * (s t ^ 2 - c0 q)) (p3 := fun t => B1 q * (c t * d t))
    (p4 := fun t => B2 q * (s t * d t)) i) t) θ

theorem chen_pThTh (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) :
    pThTh (chenTorus q s c d) t θ =
      V9 q θ (-(Ap * s t)) (-(q ^ 2 * (Ap * c t))) 0 (-((2 * q + 1) ^ 2 * (B1 q * (c t * d t))))
        (-((q + 2) ^ 2 * (B2 q * (s t * d t)))) := by
  funext i
  exact congrFun (congrFun ((congrArg dTh (dTh_V9 (q := q) (p0 := fun t => Ap * s t)
    (p1 := fun t => Ap * c t) (p2 := fun t => B0 q * (s t ^ 2 - c0 q))
    (p3 := fun t => B1 q * (c t * d t)) (p4 := fun t => B2 q * (s t * d t)) i)).trans
    (dTh_W9 (q := q) (p0 := fun t => Ap * s t) (p1 := fun t => Ap * c t)
    (p3 := fun t => B1 q * (c t * d t)) (p4 := fun t => B2 q * (s t * d t)) i)) t) θ

theorem chen_pTTh {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    pTTh (chenTorus q s c d) t θ =
      W9 q θ (Ap * (c t * d t)) (Ap * -(s t * d t)) (B1 q * (-(s t * d t ^ 2) - k2 q * s t * c t ^ 2))
        (B2 q * (c t * d t ^ 2 - k2 q * s t ^ 2 * c t)) := by
  funext i
  exact congrFun (congrFun ((congrArg dTh (dT_V9 (q := q) (fun t => (hJ.deriv_sn t).const_mul Ap)
    (fun t => (hJ.deriv_cn t).const_mul Ap) (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (B0 q))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn hJ t).const_mul (B2 q))
    i)).trans (dTh_V9 (q := q) (p0 := fun t => Ap * (c t * d t)) (p1 := fun t => Ap * -(s t * d t))
    (p2 := fun t => B0 q * (2 * s t * c t * d t))
    (p3 := fun t => B1 q * (-(s t * d t ^ 2) - k2 q * s t * c t ^ 2))
    (p4 := fun t => B2 q * (c t * d t ^ 2 - k2 q * s t ^ 2 * c t)) i)) t) θ

/-! ### Induced metric -/

theorem chen_metric_E {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) : dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = yq q (s t ^ 2) := by
  rw [chen_pT hJ, dot_V9_V9]
  linear_combination (s_E q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))

theorem chen_metric_F {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    dot (pT (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 := by
  rw [chen_pT hJ, chen_pTh, dot_V9_W9]

theorem chen_metric_G {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    dot (pTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = q * (q + 2) * yq q (s t ^ 2) := by
  rw [chen_pTh, dot_W9_W9]
  linear_combination (s_G q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))

theorem chen_metric_pos {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t : ℝ) : 0 < yq q (s t ^ 2) :=
  yq_pos hq (sn_sq_le_one hJ t)

/-- `y_q` in the form of the paper: `y_q = 3(q+1)/(2q(q+2)) · (q - (q-1) sn²)`, and
`3(q+1)/(2q(q+2)) ≤ y_q ≤ 3(q+1)/(2(q+2))` on `[0, 1]`. -/
theorem yq_bounds {q σ : ℝ} (hq : 1 < q) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    3 * (q + 1) / (2 * q * (q + 2)) ≤ yq q σ ∧ yq q σ ≤ 3 * (q + 1) / (2 * (q + 2)) := by
  obtain ⟨h0', -, -, -⟩ := q_facts hq
  have hq2 : q + 2 ≠ 0 := by linarith
  have hg : 0 < 3 * (q + 1) / (2 * q * (q + 2)) := by
    apply div_pos (by linarith)
    nlinarith
  unfold yq
  constructor
  · nlinarith [mul_nonneg hg.le (mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ q - 1))]
  · have e : 3 * (q + 1) / (2 * (q + 2)) = 3 * (q + 1) / (2 * q * (q + 2)) * q := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero two_ne_zero hq2)
        (mul_ne_zero (mul_ne_zero two_ne_zero h0') hq2)]
      ring
    rw [e]
    nlinarith [mul_nonneg hg.le (mul_nonneg h0 (by linarith : (0 : ℝ) ≤ q - 1))]

/-! ### The Laplacian: strictly 2-type with eigenvalues `4/3 < 4` -/

theorem chen_laplacian_V9 {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    lapV (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorus q s c d) t θ =
      V9 q θ (4 / 3 * (Ap * s t)) (4 / 3 * (Ap * c t)) (4 * (B0 q * (s t ^ 2 - c0 q)))
        (4 * (B1 q * (c t * d t))) (4 * (B2 q * (s t * d t))) := by
  funext i
  exact lap_V9 (A := q * (q + 2)) (y := fun t => yq q (s t ^ 2)) (lam0 := 4 / 3) (lam1 := 4 / 3)
    (lam2 := 4) (lam3 := 4) (lam4 := 4)
    (fun t => (hJ.deriv_sn t).const_mul Ap) (fun t => (hJ.deriv_cn t).const_mul Ap)
    (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (B0 q))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn hJ t).const_mul (B2 q))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul Ap) (fun t => (hasDerivAt_neg_sn_dn hJ t).const_mul Ap)
    (fun t => (hasDerivAt_two_sn_cn_dn hJ t).const_mul (B0 q))
    (fun t => (hasDerivAt_cn_dn' hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn' hJ t).const_mul (B2 q))
    t θ (chen_metric_pos hq hJ t).ne'
    (by linear_combination Ap * (lame_sn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (Ap * s t / 3) * four_mul_yq hq (s t ^ 2))
    (by linear_combination Ap * (lame_cn q (s t) (c t) (d t) hq (hJ.dn_sq_add t)) + (Ap * c t / 3) * four_mul_yq hq (s t ^ 2))
    (by linear_combination B0 q * (lame_sn_sq q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (B0 q * (s t ^ 2 - c0 q)) * four_mul_yq hq (s t ^ 2))
    (by linear_combination B1 q * (lame_cn_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (B1 q * (c t * d t)) * four_mul_yq hq (s t ^ 2))
    (by linear_combination B2 q * (lame_sn_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (B2 q * (s t * d t)) * four_mul_yq hq (s t ^ 2)) i

/-- `Δ x = (4/3) x_p + 4 x_q`. -/
theorem chen_laplacian {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    lapV (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorus q s c d) t θ =
      (4 / 3 : ℝ) • chenTorusP q s c d t θ + (4 : ℝ) • chenTorusQ q s c d t θ := by
  rw [chen_laplacian_V9 hq hJ]
  unfold chenTorusP chenTorusQ
  rw [V9_smul, V9_smul, V9_add]
  exact V9_congr (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `Δ x_p = (4/3) x_p`. -/
theorem chen_laplacian_P {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    lapV (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorusP q s c d) t θ =
      (4 / 3 : ℝ) • chenTorusP q s c d t θ := by
  have e : lapV (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorusP q s c d) t θ =
      V9 q θ (4 / 3 * (Ap * s t)) (4 / 3 * (Ap * c t)) (4 / 3 * 0) (4 / 3 * 0) (4 / 3 * 0) := by
    funext i
    exact lap_V9 (A := q * (q + 2)) (y := fun t => yq q (s t ^ 2)) (lam0 := 4 / 3) (lam1 := 4 / 3)
      (lam2 := 4 / 3) (lam3 := 4 / 3) (lam4 := 4 / 3)
      (fun t => (hJ.deriv_sn t).const_mul Ap) (fun t => (hJ.deriv_cn t).const_mul Ap)
      (fun t => hasDerivAt_const t (0 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
      (fun t => hasDerivAt_const t (0 : ℝ))
      (fun t => (hasDerivAt_cn_dn hJ t).const_mul Ap) (fun t => (hasDerivAt_neg_sn_dn hJ t).const_mul Ap)
      (fun t => hasDerivAt_const t (0 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
      (fun t => hasDerivAt_const t (0 : ℝ))
      t θ (chen_metric_pos hq hJ t).ne'
      (by linear_combination Ap * (lame_sn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (Ap * s t / 3) * four_mul_yq hq (s t ^ 2))
      (by linear_combination Ap * (lame_cn q (s t) (c t) (d t) hq (hJ.dn_sq_add t)) + (Ap * c t / 3) * four_mul_yq hq (s t ^ 2))
      (by ring) (by ring) (by ring) i
  rw [e]
  unfold chenTorusP
  rw [V9_smul]

/-- `Δ x_q = 4 x_q`. -/
theorem chen_laplacian_Q {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    lapV (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorusQ q s c d) t θ =
      (4 : ℝ) • chenTorusQ q s c d t θ := by
  have e : lapV (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorusQ q s c d) t θ =
      V9 q θ (4 * 0) (4 * 0) (4 * (B0 q * (s t ^ 2 - c0 q))) (4 * (B1 q * (c t * d t)))
        (4 * (B2 q * (s t * d t))) := by
    funext i
    exact lap_V9 (A := q * (q + 2)) (y := fun t => yq q (s t ^ 2)) (lam0 := 4) (lam1 := 4)
      (lam2 := 4) (lam3 := 4) (lam4 := 4)
      (fun t => hasDerivAt_const t (0 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
      (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (B0 q))
      (fun t => (hasDerivAt_cn_dn hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn hJ t).const_mul (B2 q))
      (fun t => hasDerivAt_const t (0 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
      (fun t => (hasDerivAt_two_sn_cn_dn hJ t).const_mul (B0 q))
      (fun t => (hasDerivAt_cn_dn' hJ t).const_mul (B1 q)) (fun t => (hasDerivAt_sn_dn' hJ t).const_mul (B2 q))
      t θ (chen_metric_pos hq hJ t).ne'
      (by ring) (by ring)
      (by linear_combination B0 q * (lame_sn_sq q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (B0 q * (s t ^ 2 - c0 q)) * four_mul_yq hq (s t ^ 2))
      (by linear_combination B1 q * (lame_cn_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (B1 q * (c t * d t)) * four_mul_yq hq (s t ^ 2))
      (by linear_combination B2 q * (lame_sn_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (B2 q * (s t * d t)) * four_mul_yq hq (s t ^ 2)) i
  rw [e]
  unfold chenTorusQ
  rw [V9_smul]

/-! ### Mean curvature and the shape operator `A_{H'}` -/

theorem chen_Hprime_eq {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    meanCurv (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorus q s c d) t θ + chenTorus q s c d t θ =
      chenHprime q s c d t θ := by
  unfold meanCurv
  rw [chen_laplacian_V9 hq hJ]
  unfold chenTorus chenHprime
  rw [V9_smul, V9_add]
  exact V9_congr (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `|H|² = 4/3` in `𝔼⁹`. -/
theorem chen_meanCurv_norm_sq {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    dot (meanCurv (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorus q s c d) t θ)
      (meanCurv (q * (q + 2)) (fun t => yq q (s t ^ 2)) (chenTorus q s c d) t θ) = 4 / 3 := by
  unfold meanCurv
  rw [chen_laplacian_V9 hq hJ, V9_smul, dot_V9_V9]
  linear_combination (s_Hm q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))

/-- `|H'|² = 1/3` in `S⁸(1)`. -/
theorem chen_Hprime_norm_sq {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) : dot (chenHprime q s c d t θ) (chenHprime q s c d t θ) = 1 / 3 := by
  unfold chenHprime
  rw [dot_V9_V9]
  linear_combination (s_HH q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))

/-- `H'` is normal to the surface and tangent to `S⁸(1)`. -/
theorem chen_Hprime_normal {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    dot (chenHprime q s c d t θ) (chenTorus q s c d t θ) = 0 ∧
      dot (chenHprime q s c d t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (chenHprime q s c d t θ) (pTh (chenTorus q s c d) t θ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold chenHprime chenTorus
    rw [dot_V9_V9]
    linear_combination (s_Hx q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))
  · rw [chen_pT hJ]
    unfold chenHprime
    rw [dot_V9_V9]
    linear_combination (s_Hxt q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) (B1_sq hq) (B2_sq hq))
  · rw [chen_pTh]
    unfold chenHprime
    rw [dot_V9_W9]

/-- Second fundamental form along `H'`: `⟨x_tt, H'⟩`, `⟨x_tθ, H'⟩`, `⟨x_θθ, H'⟩`. -/
theorem chen_shape {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    dot (pTT (chenTorus q s c d) t θ) (chenHprime q s c d t θ) = yq q (s t ^ 2) / 3 - 1 / (q + 2) ∧
      dot (pTTh (chenTorus q s c d) t θ) (chenHprime q s c d t θ) = 0 ∧
      dot (pThTh (chenTorus q s c d) t θ) (chenHprime q s c d t θ) =
        q * (q + 2) * yq q (s t ^ 2) / 3 + q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chen_pTT hJ]
    unfold chenHprime
    rw [dot_V9_V9]
    linear_combination (s_Ltt q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))
  · rw [chen_pTTh hJ]
    unfold chenHprime
    rw [dot_W9_V9]
  · rw [chen_pThTh]
    unfold chenHprime
    rw [dot_V9_V9]
    linear_combination (s_Lthth q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))

/-- Nowhere pseudoumbilical: in the orthonormal frame `(y^{-1/2} ∂_t, (A y)^{-1/2} ∂_θ)` the
traceless part of `A_{H'}` is `diag(-1/((q+2) y_q), 1/((q+2) y_q))`, which never vanishes. -/
theorem chen_nowhere_pseudoumbilical {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    dot (pTT (chenTorus q s c d) t θ) (chenHprime q s c d t θ) /
        dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) -
        dot (chenHprime q s c d t θ) (chenHprime q s c d t θ) = -(1 / ((q + 2) * yq q (s t ^ 2))) ∧
      dot (pThTh (chenTorus q s c d) t θ) (chenHprime q s c d t θ) /
          dot (pTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) -
          dot (chenHprime q s c d t θ) (chenHprime q s c d t θ) = 1 / ((q + 2) * yq q (s t ^ 2)) ∧
      1 / ((q + 2) * yq q (s t ^ 2)) ≠ 0 := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  have _hy := (chen_metric_pos hq hJ t).ne'
  obtain ⟨hL1, -, hL3⟩ := chen_shape hq hJ t θ
  refine ⟨?_, ?_, ?_⟩
  · rw [hL1, chen_metric_E hq hJ, chen_Hprime_norm_sq hq hJ]
    field_simp
    ring
  · rw [hL3, chen_metric_G hq hJ, chen_Hprime_norm_sq hq hJ]
    field_simp
    ring
  · exact one_div_ne_zero (mul_ne_zero _h1 _hy)

/-! ### Normal derivative of `H'` -/

theorem chen_pT_Hprime {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    pT (chenHprime q s c d) t θ =
      V9 q θ (Ap * (c t * d t) / 3) (Ap * -(s t * d t) / 3) (-(B0 q * (2 * s t * c t * d t)))
        (-(B1 q * (-(s t * d t ^ 2) - k2 q * s t * c t ^ 2)))
        (-(B2 q * (c t * d t ^ 2 - k2 q * s t ^ 2 * c t))) := by
  funext i
  exact congrFun (congrFun (dT_V9 (q := q) (fun t => ((hJ.deriv_sn t).const_mul Ap).div_const 3)
    (fun t => ((hJ.deriv_cn t).const_mul Ap).div_const 3)
    (fun t => ((hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (B0 q)).fun_neg)
    (fun t => ((hasDerivAt_cn_dn hJ t).const_mul (B1 q)).fun_neg)
    (fun t => ((hasDerivAt_sn_dn hJ t).const_mul (B2 q)).fun_neg) i) t) θ

/-- The normal part (for `M² ⊂ S⁸(1)`) of `∂_t H'`, i.e. `∇^⊥_{∂_t} H'`. -/
def chenNablaH (q : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) : Fin 9 → ℝ :=
  pT (chenHprime q s c d) t θ +
    (-(dot (pT (chenHprime q s c d) t θ) (pT (chenTorus q s c d) t θ) /
      dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ))) • pT (chenTorus q s c d) t θ

theorem chen_nablaH_normal {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    dot (chenNablaH q s c d t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (chenNablaH q s c d t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (chenNablaH q s c d t θ) (chenTorus q s c d t θ) = 0 := by
  have hE := chen_metric_E hq hJ t θ
  have hE0 : dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) ≠ 0 := by
    rw [hE]
    exact (chen_metric_pos hq hJ t).ne'
  have hF : dot (pT (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 := chen_metric_F hJ t θ
  have hHF : dot (pT (chenHprime q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 := by
    rw [chen_pT_Hprime hJ, chen_pTh, dot_V9_W9]
  have hHx : dot (pT (chenHprime q s c d) t θ) (chenTorus q s c d t θ) = 0 := by
    rw [chen_pT_Hprime hJ]
    unfold chenTorus
    rw [dot_V9_V9]
    linear_combination (s_Hptx q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) (B1_sq hq) (B2_sq hq))
  have hxx : dot (pT (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = 0 := by
    rw [chen_pT hJ]
    unfold chenTorus
    rw [dot_V9_V9]
    linear_combination (s_xxt q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) (B1_sq hq) (B2_sq hq))
  unfold chenNablaH
  refine ⟨?_, ?_, ?_⟩
  · rw [dot_add_smul_left, neg_mul, div_mul_cancel₀ _ hE0]
    ring
  · rw [dot_add_smul_left, hHF, hF]
    ring
  · rw [dot_add_smul_left, hHx, hxx]
    ring

/-- `∇^⊥ H' ≠ 0` everywhere: `|∇^⊥_{∂_t} H'|² > 0`. -/
theorem chen_nablaH_norm_sq_pos {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    0 < dot (chenNablaH q s c d t θ) (chenNablaH q s c d t θ) := by
  have hE := chen_metric_E hq hJ t θ
  have hσ := sn_sq_le_one hJ t
  have key : dot (pT (chenHprime q s c d) t θ) (pT (chenHprime q s c d) t θ) *
        dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) -
        dot (pT (chenHprime q s c d) t θ) (pT (chenTorus q s c d) t θ) ^ 2 =
      (q ^ 2 - (q ^ 2 - 1) * s t ^ 2) * (q * (q + 2) - (q ^ 2 - 1) * s t ^ 2) /
        (q ^ 2 * (q + 2) ^ 2) := by
    have hW : dot (pT (chenHprime q s c d) t θ) (pT (chenHprime q s c d) t θ) =
        -(5 * q ^ 2 * s t ^ 2 - 5 * q ^ 2 - q - 5 * s t ^ 2) / (6 * q * (q + 2)) := by
      rw [chen_pT_Hprime hJ, dot_V9_V9]
      linear_combination (s_W q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))
    have hP : dot (pT (chenHprime q s c d) t θ) (pT (chenTorus q s c d) t θ) =
        (q - 1) * (q * s t ^ 2 - q + s t ^ 2) / (2 * q * (q + 2)) := by
      rw [chen_pT_Hprime hJ, chen_pT hJ, dot_V9_V9]
      linear_combination (s_P q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))
    obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
    rw [hE, hW, hP]
    unfold yq
    field_simp
    ring
  have hE0 : 0 < dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) := by
    rw [hE]
    exact chen_metric_pos hq hJ t
  have hnum : 0 < dot (pT (chenHprime q s c d) t θ) (pT (chenHprime q s c d) t θ) *
        dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) -
        dot (pT (chenHprime q s c d) t θ) (pT (chenTorus q s c d) t θ) ^ 2 := by
    rw [key]
    have hq1 : (0 : ℝ) ≤ q ^ 2 - 1 := by nlinarith
    apply div_pos
    · apply mul_pos
      · nlinarith [mul_nonneg hq1 (sub_nonneg.2 hσ)]
      · nlinarith [mul_nonneg hq1 (sub_nonneg.2 hσ)]
    · exact mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  unfold chenNablaH
  rw [dot_add_smul_self]
  have _hE1 := hE0.ne'
  have e : ∀ W P E : ℝ, E ≠ 0 → W + 2 * -(P / E) * P + (-(P / E)) ^ 2 * E = (W * E - P ^ 2) / E := by
    intro W P E hE'
    field_simp
    ring
  rw [e _ _ _ _hE1]
  exact div_pos hnum hE0

/-! ### First normal space and normal curvature at points with `sn = 0` -/

/-- Normal part of `x_tt` at points where `⟨x_tt, x_t⟩ = 0`: `x_tt + |x_t|² x`. -/
def normTT {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  pTT X t θ + dot (pT X t θ) (pT X t θ) • X t θ

/-- Normal part of `x_θθ` at points where `⟨x_θθ, x_t⟩ = 0`: `x_θθ + |x_θ|² x`. -/
def normThTh {n : ℕ} (X : ℝ → ℝ → Fin n → ℝ) (t θ : ℝ) : Fin n → ℝ :=
  pThTh X t θ + dot (pTh X t θ) (pTh X t θ) • X t θ

private theorem chen_s0_basic {q : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) {t : ℝ}
    (hs0 : s t = 0) : c t ^ 2 = 1 ∧ d t ^ 2 = 1 := by
  have e1 := hJ.sn_sq_add_cn_sq t
  have e2 := hJ.dn_sq_add t
  rw [hs0] at e1 e2
  exact ⟨by linear_combination e1, by linear_combination e2⟩

private theorem chen_dots {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) :
    dot (chenTorus q s c d t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (chenTorus q s c d t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (pTT (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (pTT (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = -yq q (s t ^ 2) ∧
      dot (pThTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (pThTh (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = -(q * (q + 2) * yq q (s t ^ 2)) ∧
      dot (pTTh (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (pTTh (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = 0 ∧
      dot (pTT (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 0 ∧
      dot (pThTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 0 ∧
      dot (chenTorus q s c d t θ) (chenTorus q s c d t θ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chenTorus_norm_sq hq hJ t θ⟩
  · rw [chen_pT hJ]
    unfold chenTorus
    rw [dot_V9_V9]
    linear_combination (s_xxt q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) (B1_sq hq) (B2_sq hq))
  · rw [chen_pTh]
    unfold chenTorus
    rw [dot_V9_W9]
  · rw [chen_pTT hJ, chen_pTh, dot_V9_W9]
  · rw [chen_pTT hJ]
    unfold chenTorus
    rw [dot_V9_V9]
    linear_combination (s_xttx q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))
  · rw [chen_pThTh, chen_pTh, dot_V9_W9]
  · rw [chen_pThTh]
    unfold chenTorus
    rw [dot_V9_V9]
    linear_combination (s_xththx q (s t) (c t) (d t) Ap (B1 q) (B2 q) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) Ap_sq (B1_sq hq) (B2_sq hq))
  · rw [chen_pTTh hJ, chen_pT hJ, dot_W9_V9]
  · rw [chen_pTTh hJ]
    unfold chenTorus
    rw [dot_W9_V9]
  · rw [chen_pTT hJ, chen_pTTh hJ, dot_V9_W9]
  · rw [chen_pThTh, chen_pTTh hJ, dot_V9_W9]

/-- At points with `sn = 0` the vectors `normTT x`, `x_tθ`, `normThTh x` are normal to the surface
in `S⁸(1)` (orthogonal to `x_t`, `x_θ`, `x`). -/
theorem chen_firstNormal_orth {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) (hs0 : s t = 0) :
    dot (normTT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (normTT (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (normTT (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = 0 ∧
      dot (pTTh (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (pTTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (pTTh (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = 0 ∧
      dot (normThTh (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = 0 ∧
      dot (normThTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 ∧
      dot (normThTh (chenTorus q s c d) t θ) (chenTorus q s c d t θ) = 0 := by
  obtain ⟨hc1, hd1⟩ := chen_s0_basic hJ hs0
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -, a11⟩ := chen_dots hq hJ t θ
  have o1 : dot (pTT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = 0 := by
    rw [chen_pTT hJ, chen_pT hJ, dot_V9_V9, hs0]
    linear_combination (z_o1 q (c t) (d t) Ap (B1 q) (B2 q))
  have o2 : dot (pThTh (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) = 0 := by
    rw [chen_pThTh, chen_pT hJ, dot_V9_V9, hs0]
    linear_combination (z_o2 q (c t) (d t) Ap (B1 q) (B2 q))
  have o3 : dot (pTTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) = 0 := by
    rw [chen_pTTh hJ, chen_pTh, dot_W9_W9, hs0]
    linear_combination (z_o3 q (c t) (d t) Ap (B1 q) (B2 q))
  have hE := chen_metric_E hq hJ t θ
  have hG := chen_metric_G hq hJ t θ
  unfold normTT normThTh
  refine ⟨?_, ?_, ?_, a7, o3, a8, ?_, ?_, ?_⟩
  · rw [dot_add_smul_left, o1, a1]
    ring
  · rw [dot_add_smul_left, a3, a2]
    ring
  · rw [dot_add_smul_left, a4, a11, hE]
    ring
  · rw [dot_add_smul_left, o2, a1]
    ring
  · rw [dot_add_smul_left, a5, a2]
    ring
  · rw [dot_add_smul_left, a6, a11, hG]
    ring

/-- `dim N₁ = 3` at points with `sn = 0`: the Gram determinant of the three normal vectors
`normTT x`, `x_tθ`, `normThTh x` is `|x_tθ|² (g₁₁ g₂₂ - g₁₂²) > 0`, because the cross terms with
`x_tθ` vanish. -/
theorem chen_dimN1_three {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t θ : ℝ) (hs0 : s t = 0) :
    dot (normTT (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 0 ∧
      dot (normThTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 0 ∧
      dot (pTTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 3 * (q + 1) ^ 2 / 4 ∧
      dot (normTT (chenTorus q s c d) t θ) (normTT (chenTorus q s c d) t θ) =
        3 * (q - 1) ^ 2 * (q + 1) / (2 * q * (q + 2) ^ 2) ∧
      dot (normThTh (chenTorus q s c d) t θ) (normThTh (chenTorus q s c d) t θ) =
        3 * q * (q + 1) ^ 3 / 2 ∧
      dot (normTT (chenTorus q s c d) t θ) (normThTh (chenTorus q s c d) t θ) =
        3 * (q - 1) * (q + 1) / (2 * (q + 2)) ∧
      0 < dot (pTTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) *
        (dot (normTT (chenTorus q s c d) t θ) (normTT (chenTorus q s c d) t θ) *
          dot (normThTh (chenTorus q s c d) t θ) (normThTh (chenTorus q s c d) t θ) -
          dot (normTT (chenTorus q s c d) t θ) (normThTh (chenTorus q s c d) t θ) ^ 2) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  obtain ⟨hc1, hd1⟩ := chen_s0_basic hJ hs0
  obtain ⟨-, -, -, a4, -, a6, -, a8, a9, a10, a11⟩ := chen_dots hq hJ t θ
  have hE := chen_metric_E hq hJ t θ
  have hG := chen_metric_G hq hJ t θ
  have heta : dot (pTTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) =
      3 * (q + 1) ^ 2 / 4 := by
    rw [chen_pTTh hJ, dot_W9_W9, hs0]
    linear_combination (z_eta q (c t) (d t) Ap (B1 q) (B2 q) hq hc1 hd1 Ap_sq (B2_sq hq))
  have htt : dot (pTT (chenTorus q s c d) t θ) (pTT (chenTorus q s c d) t θ) =
      3 * (q + 1) * (5 * q ^ 2 - q + 2) / (4 * q * (q + 2) ^ 2) := by
    rw [chen_pTT hJ, dot_V9_V9, hs0]
    linear_combination (z_tt q (c t) (d t) Ap (B1 q) (B2 q) hq hc1 hd1 Ap_sq (B1_sq hq))
  have hthth : dot (pThTh (chenTorus q s c d) t θ) (pThTh (chenTorus q s c d) t θ) =
      3 * q * (q + 1) ^ 2 * (5 * q + 2) / 4 := by
    rw [chen_pThTh, dot_V9_V9, hs0]
    linear_combination (z_thth q (c t) (d t) Ap (B1 q) (B2 q) hq hc1 hd1 Ap_sq (B1_sq hq))
  have httthth : dot (pTT (chenTorus q s c d) t θ) (pThTh (chenTorus q s c d) t θ) =
      3 * (q + 1) * (3 * q - 1) / 4 := by
    rw [chen_pTT hJ, chen_pThTh, dot_V9_V9, hs0]
    linear_combination (z_ttthth q (c t) (d t) Ap (B1 q) (B2 q) hq hc1 hd1 Ap_sq (B1_sq hq))
  have hy0 : yq q (s t ^ 2) = 3 * (q + 1) / (2 * (q + 2)) := by
    rw [hs0]
    unfold yq
    rw [show q - (q - 1) * (0 : ℝ) ^ 2 = q by ring, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero _h0) _h1) (mul_ne_zero two_ne_zero _h1)]
    ring
  have hxthth : dot (chenTorus q s c d t θ) (pThTh (chenTorus q s c d) t θ) =
      -(q * (q + 2) * yq q (s t ^ 2)) := by
    rw [dot_comm, a6]
  have hxeta : dot (chenTorus q s c d t θ) (pTTh (chenTorus q s c d) t θ) = 0 := by
    rw [dot_comm, a8]
  have g11 : dot (normTT (chenTorus q s c d) t θ) (normTT (chenTorus q s c d) t θ) =
      3 * (q - 1) ^ 2 * (q + 1) / (2 * q * (q + 2) ^ 2) := by
    unfold normTT
    rw [dot_add_smul_self, htt, a4, a11, hE, hy0]
    field_simp
    ring
  have g22 : dot (normThTh (chenTorus q s c d) t θ) (normThTh (chenTorus q s c d) t θ) =
      3 * q * (q + 1) ^ 3 / 2 := by
    unfold normThTh
    rw [dot_add_smul_self, hthth, a6, a11, hG, hy0]
    field_simp
    ring
  have g12 : dot (normTT (chenTorus q s c d) t θ) (normThTh (chenTorus q s c d) t θ) =
      3 * (q - 1) * (q + 1) / (2 * (q + 2)) := by
    unfold normTT normThTh
    rw [dot_add_smul_left, dot_add_smul_right, dot_add_smul_right, httthth, a4, hxthth, a11, hE,
      hG, hy0]
    field_simp
    ring
  have c1 : dot (normTT (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 0 := by
    unfold normTT
    rw [dot_add_smul_left, a9, hxeta]
    ring
  have c2 : dot (normThTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) = 0 := by
    unfold normThTh
    rw [dot_add_smul_left, a10, hxeta]
    ring
  refine ⟨c1, c2, heta, g11, g22, g12, ?_⟩
  rw [heta, g11, g22, g12]
  have e : 3 * (q + 1) ^ 2 / 4 * (3 * (q - 1) ^ 2 * (q + 1) / (2 * q * (q + 2) ^ 2) *
      (3 * q * (q + 1) ^ 3 / 2) - (3 * (q - 1) * (q + 1) / (2 * (q + 2))) ^ 2) =
      27 * q * (q - 1) ^ 2 * (q + 1) ^ 4 / (16 * (q + 2)) := by
    field_simp
    ring
  rw [e]
  have hsq : 0 < (q - 1) ^ 2 := pow_pos (by linarith) 2
  have hq4 : 0 < (q + 1) ^ 4 := pow_pos (by linarith) 4
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hsq) hq4) (by linarith)

/-- Normal curvature witness at `sn = 0`: with `η = x_tθ` normal there, the `(t, θ)` entry
`(⟨h(∂_t, ∂_θ), η⟩ / E) (L_tt/E - L_θθ/G)` of the commutator `[A_{H'}, A_η]` is nonzero. Through the
Ricci equation this gives `R^⊥ ≠ 0`. -/
theorem chen_normal_curvature_witness {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) (hs0 : s t = 0) :
    dot (pTTh (chenTorus q s c d) t θ) (pTTh (chenTorus q s c d) t θ) /
        dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) *
      (dot (pTT (chenTorus q s c d) t θ) (chenHprime q s c d t θ) /
          dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) -
        dot (pThTh (chenTorus q s c d) t θ) (chenHprime q s c d t θ) /
          dot (pTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ)) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := chen_nowhere_pseudoumbilical hq hJ t θ
  obtain ⟨-, -, heta, -⟩ := chen_dimN1_three hq hJ t θ hs0
  have hE := chen_metric_E hq hJ t θ
  have hpos := chen_metric_pos hq hJ t
  have e : dot (pTT (chenTorus q s c d) t θ) (chenHprime q s c d t θ) /
          dot (pT (chenTorus q s c d) t θ) (pT (chenTorus q s c d) t θ) -
        dot (pThTh (chenTorus q s c d) t θ) (chenHprime q s c d t θ) /
          dot (pTh (chenTorus q s c d) t θ) (pTh (chenTorus q s c d) t θ) =
      -(2 * (1 / ((q + 2) * yq q (s t ^ 2)))) := by
    linear_combination h1 - h2
  rw [e, heta, hE]
  apply mul_ne_zero
  · exact div_ne_zero (div_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (by norm_num)).ne'
      hpos.ne'
  · exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h3)

/-! ### Gauss curvature -/

/-- Gauss curvature of `y (dt² + A dθ²)` (Liouville's formula `K = -(1/(2y)) (log y)''`). -/
def conformalK (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / (2 * y t)) * deriv (fun t => deriv (fun t => Real.log (y t)) t) t

/-- `K_q` as a function of `σ = sn²`. -/
def gaussK (q σ : ℝ) : ℝ := 2 / 3 - 4 * q ^ 2 / (3 * (q + 1) * (q - (q - 1) * σ) ^ 3)

/-- `max K_q = K_q(sn = 0)`. -/
def Kmax (q : ℝ) : ℝ := 2 * (q - 1) * (q + 2) / (3 * q * (q + 1))

/-- `min K_q = K_q(sn = 1)`. -/
def Kmin (q : ℝ) : ℝ := -(2 * (q - 1) * (2 * q + 1) / (3 * (q + 1)))

theorem chen_gaussK {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    (t : ℝ) : conformalK (fun t => yq q (s t ^ 2)) t = gaussK q (s t ^ 2) := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  have hy : ∀ t, HasDerivAt (fun t => yq q (s t ^ 2))
      (-(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) * (2 * s t * c t * d t)) t := by
    intro t
    unfold yq
    exact ((((hasDerivAt_sq' (hJ.deriv_sn t)).const_mul (q - 1)).const_sub q).const_mul
      (3 * (q + 1) / (2 * q * (q + 2)))).congr_deriv (by ring)
  have hY1 : ∀ t, HasDerivAt (fun t => -(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) *
        (2 * s t * c t * d t))
      (-(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) *
        (2 * (c t ^ 2 * d t ^ 2 - s t ^ 2 * d t ^ 2 - k2 q * s t ^ 2 * c t ^ 2))) t := fun t =>
    (hasDerivAt_two_sn_cn_dn hJ t).const_mul _
  have ypos : ∀ t, 0 < yq q (s t ^ 2) := fun t => chen_metric_pos hq hJ t
  have e1 : (fun t => deriv (fun t => Real.log (yq q (s t ^ 2))) t) = fun t =>
      -(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) * (2 * s t * c t * d t) / yq q (s t ^ 2) :=
    funext fun t => ((hy t).log (ypos t).ne').deriv
  have e2 : deriv (fun t => -(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) * (2 * s t * c t * d t) /
      yq q (s t ^ 2)) t =
      (-(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) *
          (2 * (c t ^ 2 * d t ^ 2 - s t ^ 2 * d t ^ 2 - k2 q * s t ^ 2 * c t ^ 2)) * yq q (s t ^ 2) -
        -(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) * (2 * s t * c t * d t) *
          (-(3 * (q + 1) / (2 * q * (q + 2)) * (q - 1)) * (2 * s t * c t * d t))) /
        yq q (s t ^ 2) ^ 2 :=
    ((hY1 t).div (hy t) (ypos t).ne').deriv
  show -(1 / (2 * yq q (s t ^ 2))) * deriv (fun t => deriv (fun t => Real.log (yq q (s t ^ 2))) t) t =
    gaussK q (s t ^ 2)
  rw [e1, e2]
  have key := (s_K q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t))
  have _hh : q - (q - 1) * s t ^ 2 ≠ 0 := by
    have := sn_sq_le_one hJ t
    nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : (0 : ℝ) ≤ q - 1)]
  have _hyt := (ypos t).ne'
  linear_combination (norm := skip) (1 / (2 * yq q (s t ^ 2) ^ 3)) * key
  unfold yq gaussK
  field_simp
  ring

theorem gaussK_zero (q : ℝ) (hq : 1 < q) : gaussK q 0 = Kmax q := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  unfold gaussK Kmax
  rw [show q - (q - 1) * (0 : ℝ) = q by ring]
  field_simp
  ring

theorem gaussK_one (q : ℝ) (hq : 1 < q) : gaussK q 1 = Kmin q := by
  obtain ⟨_h0, _h1, _h2, _h3⟩ := q_facts hq
  unfold gaussK Kmin
  field_simp
  ring

theorem Kmax_pos {q : ℝ} (hq : 1 < q) : 0 < Kmax q := by
  unfold Kmax
  apply div_pos <;> nlinarith

theorem Kmin_neg {q : ℝ} (hq : 1 < q) : Kmin q < 0 := by
  unfold Kmin
  have : 0 < 2 * (q - 1) * (2 * q + 1) / (3 * (q + 1)) := by
    apply div_pos <;> nlinarith
  linarith

/-- `K_q` is strictly decreasing in `σ = sn² ∈ [0, 1]`. -/
theorem gaussK_strictAntiOn {q : ℝ} (hq : 1 < q) : StrictAntiOn (gaussK q) (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold gaussK
  have h1 : 0 < q - (q - 1) * b := by nlinarith [hb.2]
  have h2 : q - (q - 1) * b < q - (q - 1) * a := by nlinarith
  have h3 : (q - (q - 1) * b) ^ 3 < (q - (q - 1) * a) ^ 3 :=
    pow_lt_pow_left₀ h2 h1.le (by norm_num)
  have h4 : 0 < 3 * (q + 1) := by linarith
  have h5 : 4 * q ^ 2 / (3 * (q + 1) * (q - (q - 1) * a) ^ 3) <
      4 * q ^ 2 / (3 * (q + 1) * (q - (q - 1) * b) ^ 3) :=
    div_lt_div_of_pos_left (by nlinarith) (mul_pos h4 (pow_pos h1 3))
      (mul_lt_mul_of_pos_left h3 h4)
  linarith

/-- The curvature of `x` ranges in `[K_min, K_max]` with `K_min < 0 < K_max`. -/
theorem gaussK_mem_Icc {q σ : ℝ} (hq : 1 < q) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    Kmin q ≤ gaussK q σ ∧ gaussK q σ ≤ Kmax q := by
  have hA := gaussK_strictAntiOn hq
  rw [← gaussK_zero q hq, ← gaussK_one q hq]
  constructor
  · exact hA.antitoneOn ⟨h0, h1⟩ ⟨zero_le_one, le_refl 1⟩ h1
  · exact hA.antitoneOn ⟨le_refl 0, zero_le_one⟩ ⟨h0, h1⟩ h0

/-- `K_min` is strictly decreasing in `q > 1`. -/
theorem Kmin_strictAntiOn : StrictAntiOn Kmin (Set.Ioi 1) := by
  intro a ha b hb hab
  have ha' : (1 : ℝ) < a := ha
  have hb' : (1 : ℝ) < b := hb
  unfold Kmin
  rw [neg_lt_neg_iff, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hab) (by nlinarith : (0 : ℝ) < a * b + a + b)]

/-- Pairwise non-isometry: distinct `q₁ ≠ q₂ > 1` give distinct minimal Gauss curvatures. -/
theorem Kmin_injOn : Set.InjOn Kmin (Set.Ioi 1) :=
  Kmin_strictAntiOn.injOn

/-! ### Fullness in `𝔼⁹` -/

private theorem trig_step {A B C D m n : ℝ}
    (h : ∀ θ, A * cos (m * θ) + B * sin (m * θ) + C * cos (n * θ) + D * sin (n * θ) = 0) :
    ∀ θ, B * m * cos (m * θ) + -(A * m) * sin (m * θ) + D * n * cos (n * θ) +
      -(C * n) * sin (n * θ) = 0 := by
  intro θ
  have hF : (fun x => A * cos (m * x) + B * sin (m * x) + C * cos (n * x) + D * sin (n * x)) =
      fun _ => 0 := funext h
  have hd : HasDerivAt (fun x => A * cos (m * x) + B * sin (m * x) + C * cos (n * x) + D * sin (n * x))
      (B * m * cos (m * θ) + -(A * m) * sin (m * θ) + D * n * cos (n * θ) + -(C * n) * sin (n * θ)) θ :=
    (((((hasDerivAt_cos_mul m θ).const_mul A).fun_add ((hasDerivAt_sin_mul m θ).const_mul B)).fun_add
      ((hasDerivAt_cos_mul n θ).const_mul C)).fun_add ((hasDerivAt_sin_mul n θ).const_mul D)).congr_deriv
      (by ring)
  rw [hF] at hd
  exact hd.unique (hasDerivAt_const θ 0)

/-- Linear independence of `1, cos mθ, sin mθ, cos nθ, sin nθ` for `0 < m < n`. -/
theorem trig_indep {a b c e f m n : ℝ} (hm : 0 < m) (hmn : m < n)
    (h : ∀ θ, a + b * cos (m * θ) + c * sin (m * θ) + e * cos (n * θ) + f * sin (n * θ) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 ∧ f = 0 := by
  have h1 : ∀ θ, c * m * cos (m * θ) + -(b * m) * sin (m * θ) + f * n * cos (n * θ) +
      -(e * n) * sin (n * θ) = 0 := by
    intro θ
    have hF : (fun x => a + b * cos (m * x) + c * sin (m * x) + e * cos (n * x) + f * sin (n * x)) =
        fun _ => 0 := funext h
    have hd : HasDerivAt
        (fun x => a + b * cos (m * x) + c * sin (m * x) + e * cos (n * x) + f * sin (n * x))
        (c * m * cos (m * θ) + -(b * m) * sin (m * θ) + f * n * cos (n * θ) +
          -(e * n) * sin (n * θ)) θ :=
      (((((hasDerivAt_const θ a).fun_add ((hasDerivAt_cos_mul m θ).const_mul b)).fun_add
        ((hasDerivAt_sin_mul m θ).const_mul c)).fun_add ((hasDerivAt_cos_mul n θ).const_mul e)).fun_add
        ((hasDerivAt_sin_mul n θ).const_mul f)).congr_deriv (by ring)
    rw [hF] at hd
    exact hd.unique (hasDerivAt_const θ 0)
  have h2 := trig_step h1
  have h3 := trig_step h2
  have h4 := trig_step h3
  have E0 := h 0
  have E1 := h1 0
  have E2 := h2 0
  have E3 := h3 0
  have E4 := h4 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero] at E0 E1 E2 E3 E4
  have hn : 0 < n := by linarith
  have hd2 : 0 < n ^ 2 - m ^ 2 := by nlinarith
  have he : e * (n ^ 2 * (n ^ 2 - m ^ 2)) = 0 := by linear_combination E4 + m ^ 2 * E2
  have he0 : e = 0 := (mul_eq_zero.1 he).resolve_right (mul_pos (pow_pos hn 2) hd2).ne'
  have hf : f * (n * (n ^ 2 - m ^ 2)) = 0 := by linear_combination -E3 - m ^ 2 * E1
  have hf0 : f = 0 := (mul_eq_zero.1 hf).resolve_right (mul_pos hn hd2).ne'
  have hb : b * m ^ 2 = 0 := by linear_combination -E2 - n ^ 2 * he0
  have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right (pow_pos hm 2).ne'
  have hc : c * m = 0 := by linear_combination E1 - n * hf0
  have hc0 : c = 0 := (mul_eq_zero.1 hc).resolve_right hm.ne'
  have ha : a = 0 := by linear_combination E0 - hb0 - he0
  exact ⟨ha, hb0, hc0, he0, hf0⟩

/-- Fullness: `1, x₁, …, x₉` are linearly independent functions, given points `t₀`, `t₁` with
`sn t₀ = 0`, `sn t₁ = 1` (for `sn` these are `t = 0` and `t = K`). -/
theorem chen_full {q : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hJ : JacobiSystem (k2 q) s c d)
    {t₀ t₁ : ℝ} (hs0 : s t₀ = 0) (hs1 : s t₁ = 1) (α0 α1 α2 α3 α4 α5 α6 α7 α8 α9 : ℝ)
    (h : ∀ t θ, α0 + α1 * chenTorus q s c d t θ 0 + α2 * chenTorus q s c d t θ 1 +
      α3 * chenTorus q s c d t θ 2 + α4 * chenTorus q s c d t θ 3 + α5 * chenTorus q s c d t θ 4 +
      α6 * chenTorus q s c d t θ 5 + α7 * chenTorus q s c d t θ 6 + α8 * chenTorus q s c d t θ 7 +
      α9 * chenTorus q s c d t θ 8 = 0) :
    α0 = 0 ∧ α1 = 0 ∧ α2 = 0 ∧ α3 = 0 ∧ α4 = 0 ∧ α5 = 0 ∧ α6 = 0 ∧ α7 = 0 ∧ α8 = 0 ∧ α9 = 0 := by
  have hc0 : c t₀ ≠ 0 := by
    intro hc
    have e := hJ.sn_sq_add_cn_sq t₀
    rw [hs0, hc] at e
    norm_num at e
  have hd0 : d t₀ ≠ 0 := by
    intro hd
    have e := hJ.dn_sq_add t₀
    rw [hs0, hd] at e
    norm_num at e
  have hc1 : c t₁ = 0 := by
    have e := hJ.sn_sq_add_cn_sq t₁
    rw [hs1] at e
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hd1 : d t₁ ≠ 0 := by
    intro hd
    have e := hJ.dn_sq_add t₁
    rw [hs1, hd] at e
    have := k2_lt_one hq
    nlinarith
  have expand : ∀ t θ, α0 + α1 * (Ap * s t * cos θ) + α2 * (Ap * s t * sin θ) +
      α3 * (Ap * c t * cos (q * θ)) + α4 * (Ap * c t * sin (q * θ)) +
      α5 * (B0 q * (s t ^ 2 - c0 q)) + α6 * (B1 q * (c t * d t) * cos ((2 * q + 1) * θ)) +
      α7 * (B1 q * (c t * d t) * sin ((2 * q + 1) * θ)) +
      α8 * (B2 q * (s t * d t) * cos ((q + 2) * θ)) +
      α9 * (B2 q * (s t * d t) * sin ((q + 2) * θ)) = 0 := fun t θ => h t θ
  have H0 : ∀ θ, (α0 + α5 * (B0 q * (0 ^ 2 - c0 q))) + α3 * (Ap * c t₀) * cos (q * θ) +
      α4 * (Ap * c t₀) * sin (q * θ) + α6 * (B1 q * (c t₀ * d t₀)) * cos ((2 * q + 1) * θ) +
      α7 * (B1 q * (c t₀ * d t₀)) * sin ((2 * q + 1) * θ) = 0 := by
    intro θ
    have e := expand t₀ θ
    rw [hs0] at e
    linear_combination e
  have H1 : ∀ θ, (α0 + α5 * (B0 q * (1 ^ 2 - c0 q))) + α1 * Ap * cos (1 * θ) +
      α2 * Ap * sin (1 * θ) + α8 * (B2 q * d t₁) * cos ((q + 2) * θ) +
      α9 * (B2 q * d t₁) * sin ((q + 2) * θ) = 0 := by
    intro θ
    have e := expand t₁ θ
    rw [hs1, hc1] at e
    rw [one_mul]
    linear_combination e
  obtain ⟨ha0, hb0, hcc0, he0, hf0⟩ := trig_indep (by linarith : (0 : ℝ) < q)
    (by linarith : q < 2 * q + 1) H0
  obtain ⟨ha1, hb1, hcc1, he1, hf1⟩ := trig_indep one_pos (by linarith : (1 : ℝ) < q + 2) H1
  have hAp := Ap_pos.ne'
  have hB0 := (B0_pos hq).ne'
  have hB1 := (B1_pos hq).ne'
  have hB2 := (B2_pos hq).ne'
  have h5 : α5 * B0 q = 0 := by linear_combination ha1 - ha0
  have z5 : α5 = 0 := (mul_eq_zero.1 h5).resolve_right hB0
  exact ⟨by linear_combination ha0 - (B0 q * (0 ^ 2 - c0 q)) * z5,
    (mul_eq_zero.1 hb1).resolve_right hAp, (mul_eq_zero.1 hcc1).resolve_right hAp,
    (mul_eq_zero.1 hb0).resolve_right (mul_ne_zero hAp hc0),
    (mul_eq_zero.1 hcc0).resolve_right (mul_ne_zero hAp hc0), z5,
    (mul_eq_zero.1 he0).resolve_right (mul_ne_zero hB1 (mul_ne_zero hc0 hd0)),
    (mul_eq_zero.1 hf0).resolve_right (mul_ne_zero hB1 (mul_ne_zero hc0 hd0)),
    (mul_eq_zero.1 he1).resolve_right (mul_ne_zero hB2 hd1),
    (mul_eq_zero.1 hf1).resolve_right (mul_ne_zero hB2 hd1)⟩

/-! ## Deformations in `S¹⁰(1)` and `S¹²(1)` -/

/-- `ρ = -E_q/E_p`. -/
def rhoD (q u w : ℝ) : ℝ := -EqD q w / EpD q u
/-- `c_p² = ρ/(ρ+1)`. -/
def cp2 (q u w : ℝ) : ℝ := rhoD q u w / (rhoD q u w + 1)
/-- `c_q² = 1/(ρ+1)`. -/
def cq2 (q u w : ℝ) : ℝ := 1 / (rhoD q u w + 1)
/-- `λ_p = 2(ρ+1)/(ρ+3)`. -/
def lamPD (q u w : ℝ) : ℝ := 2 * (rhoD q u w + 1) / (rhoD q u w + 3)
/-- `λ_q = 3 λ_p`. -/
def lamQD (q u w : ℝ) : ℝ := 3 * lamPD q u w
/-- Conformal factor `y_{q,u,w} = ep (ρ+3)/(2(ρ+1))`, equal to `3 ep/λ_q` (see `yD_eq`). -/
def yD (q u w σ : ℝ) : ℝ := ep q σ * (rhoD q u w + 3) / (rhoD q u w + 1) / 2
/-- The deformation rectangle `0 ≤ u < q/(2q+1)`, `0 ≤ w < 3(q+1)²/((2q+1)(q+2))`. -/
def InRect (q u w : ℝ) : Prop :=
  0 ≤ u ∧ u < q / (2 * q + 1) ∧ 0 ≤ w ∧ w < 3 * (q + 1) ^ 2 / ((2 * q + 1) * (q + 2))

/-- Amplitude `c_p √a_sn`. -/
def dAs (q u w : ℝ) : ℝ := Real.sqrt (cp2 q u w * aSn q u)
/-- Amplitude `c_p √a_cn`. -/
def dAc (q u w : ℝ) : ℝ := Real.sqrt (cp2 q u w * aCn u)
/-- Amplitude `c_p √a_dn`. -/
def dAd (q u w : ℝ) : ℝ := Real.sqrt (cp2 q u w * aDn u)
/-- Amplitude `c_q √b₀`. -/
def dB0 (q u w : ℝ) : ℝ := Real.sqrt (cq2 q u w * bb0 q w)
/-- Amplitude `c_q √b₁`. -/
def dB1 (q u w : ℝ) : ℝ := Real.sqrt (cq2 q u w * bb1 q w)
/-- Amplitude `c_q √b₂`. -/
def dB2 (q u w : ℝ) : ℝ := Real.sqrt (cq2 q u w * bb2 q w)
/-- Amplitude `c_q √b₃`, `b₃ = w`. -/
def dB3 (q u w : ℝ) : ℝ := Real.sqrt (cq2 q u w * w)

/-- The deformed torus in `𝔼¹³`; it lies in `𝔼¹¹` when `u = 0` or `w = 0`. -/
def deformTorus (q u w : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) : Fin 13 → ℝ :=
  V13 q θ (dAs q u w * s t) (dAc q u w * c t) (dAd q u w * d t) (dB0 q u w * (s t ^ 2 - c0 q))
    (dB1 q u w * (c t * d t)) (dB2 q u w * (s t * d t)) (dB3 q u w * (s t * c t))

theorem deform_params_pos {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) :
    0 < aSn q u ∧ 0 < aCn u ∧ 0 ≤ aDn u ∧ 0 < bb0 q w ∧ 0 < bb1 q w ∧ 0 < bb2 q w ∧
      0 < EpD q u ∧ EqD q w < 0 := by
  obtain ⟨hu0, hu1, hw0, hw1⟩ := hR
  have h21 : (0 : ℝ) < 2 * q + 1 := by linarith
  have hq2 : (0 : ℝ) < q + 2 := by linarith
  have hu1' : u * (2 * q + 1) < q := (lt_div_iff₀ h21).1 hu1
  have hw1' : w * ((2 * q + 1) * (q + 2)) < 3 * (q + 1) ^ 2 := (lt_div_iff₀ (mul_pos h21 hq2)).1 hw1
  have hu_lt : u < 1 := by nlinarith
  have hku : 0 ≤ k2 q * u := mul_nonneg (k2_pos hq).le hu0
  have hA : (2 * q + 1) * w ≤ w * ((2 * q + 1) * (q + 2)) := by
    nlinarith [mul_nonneg hw0 h21.le]
  have hB : q * (q + 2) * w ≤ w * ((2 * q + 1) * (q + 2)) := by
    nlinarith [mul_nonneg (mul_nonneg hw0 hq2.le) (by linarith : (0 : ℝ) ≤ q + 1)]
  refine ⟨by unfold aSn; linarith, by unfold aCn; linarith, hu0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bb0
    have h1 : 0 < (q ^ 2 - 1) ^ 2 := by
      have : 0 < q ^ 2 - 1 := by nlinarith
      positivity
    have h2 : 0 ≤ q * (2 * q + 1) * (q + 2) * w :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) h21.le) hq2.le) hw0
    exact div_pos (by linarith) (mul_pos (pow_pos hq2 2) (pow_pos h21 2))
  · unfold bb1
    apply div_pos
    · exact mul_pos (mul_pos (by linarith) hq2) (by linarith)
    · exact mul_pos (pow_pos (by linarith) 2) (pow_pos h21 2)
  · unfold bb2
    apply div_pos
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos (pow_pos (by linarith) 2) hq2
  · unfold EpD
    exact div_pos (by linarith) (mul_pos (by linarith) hq2)
  · unfold EqD
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos (pow_pos (by linarith) 2) hq2)

theorem deform_rho_pos {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) : 0 < rhoD q u w := by
  obtain ⟨-, -, -, -, -, -, hEp, hEq⟩ := deform_params_pos hq hR
  exact div_pos (neg_pos.2 hEq) hEp

private theorem deform_rho_eq {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) :
    rhoD q u w * EpD q u + EqD q w = 0 := by
  obtain ⟨-, -, -, -, -, -, hEp, -⟩ := deform_params_pos hq hR
  unfold rhoD
  rw [div_mul_cancel₀ _ hEp.ne']
  ring

/-- Eigenvalues and weights: `2/3 < λ_p < 2`, `λ_q = 3 λ_p`, `c_p² + c_q² = 1`,
`λ_p c_p² + λ_q c_q² = 2`, `c_p² E_p + c_q² E_q = 0`. -/
theorem deform_eigen {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) :
    2 / 3 < lamPD q u w ∧ lamPD q u w < 2 ∧ lamQD q u w = 3 * lamPD q u w ∧
      cp2 q u w + cq2 q u w = 1 ∧ lamPD q u w * cp2 q u w + lamQD q u w * cq2 q u w = 2 ∧
      cp2 q u w * EpD q u + cq2 q u w * EqD q w = 0 := by
  have hr := deform_rho_pos hq hR
  have h := deform_rho_eq hq hR
  have _h1 : rhoD q u w + 1 ≠ 0 := by linarith
  have _h3 : rhoD q u w + 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold lamPD
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · unfold lamPD
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · unfold cp2 cq2
    rw [← add_div, div_self _h1]
  · unfold lamQD lamPD cp2 cq2
    field_simp
  · unfold cp2 cq2
    linear_combination (1 / (rhoD q u w + 1)) * h

/-- At `u = w = 0` the deformation is the torus of `chenTorus`: `λ_p = 4/3`, `c_p² = 3/4`,
`c_q² = 1/4`. -/
theorem deform_origin {q : ℝ} (hq : 1 < q) :
    lamPD q 0 0 = 4 / 3 ∧ cp2 q 0 0 = 3 / 4 ∧ cq2 q 0 0 = 1 / 4 := by
  obtain ⟨h0, h1, h2, -⟩ := q_facts hq
  have hp : EpD q 0 = 1 / (q + 2) := by
    unfold EpD
    rw [div_eq_div_iff (mul_ne_zero h0 h1) h1]
    ring
  have hm : EqD q 0 = -3 / (q + 2) := by
    unfold EqD
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h2) h1) h1]
    ring
  have hr : rhoD q 0 0 = 3 := by
    unfold rhoD
    rw [hp, hm, div_eq_iff (one_div_ne_zero h1)]
    ring
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [lamPD, cp2, cq2, hr]

private theorem deform_y_eq {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) (σ : ℝ) :
    cp2 q u w * (ep q σ / 2 + EpD q u) + cq2 q u w * (3 * ep q σ / 2 + EqD q w) = yD q u w σ ∧
      cp2 q u w * (ep q σ / 2 - EpD q u) + cq2 q u w * (3 * ep q σ / 2 - EqD q w) =
        yD q u w σ := by
  have h := deform_rho_eq hq hR
  unfold cp2 cq2 yD
  constructor
  · linear_combination (1 / (rhoD q u w + 1)) * h
  · linear_combination (-1 / (rhoD q u w + 1)) * h

theorem deform_amp_sq {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) :
    dAs q u w ^ 2 = cp2 q u w * aSn q u ∧ dAc q u w ^ 2 = cp2 q u w * aCn u ∧
      dAd q u w ^ 2 = cp2 q u w * aDn u ∧ dB0 q u w ^ 2 = cq2 q u w * bb0 q w ∧
      dB1 q u w ^ 2 = cq2 q u w * bb1 q w ∧ dB2 q u w ^ 2 = cq2 q u w * bb2 q w ∧
      dB3 q u w ^ 2 = cq2 q u w * w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := deform_params_pos hq hR
  have hr := deform_rho_pos hq hR
  have hcp : 0 ≤ cp2 q u w := div_nonneg hr.le (by linarith)
  have hcq : 0 ≤ cq2 q u w := div_nonneg zero_le_one (by linarith)
  exact ⟨Real.sq_sqrt (mul_nonneg hcp h1.le), Real.sq_sqrt (mul_nonneg hcp h2.le),
    Real.sq_sqrt (mul_nonneg hcp h3), Real.sq_sqrt (mul_nonneg hcq h4.le),
    Real.sq_sqrt (mul_nonneg hcq h5.le), Real.sq_sqrt (mul_nonneg hcq h6.le),
    Real.sq_sqrt (mul_nonneg hcq hR.2.2.1)⟩

/-- The extra amplitudes are positive exactly when the parameters are: the deformation uses the
coordinates `5, 6` (when `u > 0`) and `12, 13` (when `w > 0`). -/
theorem deform_extra_amp {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) :
    (0 < u → 0 < dAd q u w) ∧ (0 < w → 0 < dB3 q u w) ∧ dAd q 0 w = 0 ∧ dB3 q u 0 = 0 := by
  have hr := deform_rho_pos hq hR
  have hcp : 0 < cp2 q u w := div_pos hr (by linarith)
  have hcq : 0 < cq2 q u w := div_pos one_pos (by linarith)
  refine ⟨fun hu => Real.sqrt_pos.2 (mul_pos hcp hu), fun hw => Real.sqrt_pos.2 (mul_pos hcq hw),
    ?_, ?_⟩
  · simp [dAd, aDn]
  · simp [dB3]

theorem deform_yD_pos {q u w σ : ℝ} (hq : 1 < q) (hR : InRect q u w) (hσ : σ ≤ 1) :
    0 < yD q u w σ := by
  have hr := deform_rho_pos hq hR
  unfold yD
  exact div_pos (div_pos (mul_pos (ep_pos hq hσ) (by linarith)) (by linarith)) two_pos

theorem deform_lam_mul_yD {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) (σ : ℝ) :
    lamPD q u w * yD q u w σ = ep q σ := by
  have hr := deform_rho_pos hq hR
  unfold lamPD yD
  rw [div_div, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (by linarith) (mul_ne_zero (by linarith) two_ne_zero))]
  ring

/-- `y_{q,u,w} = 3 ep/λ_q`, the form used in the paper. -/
theorem yD_eq {q u w : ℝ} (hq : 1 < q) (hR : InRect q u w) (σ : ℝ) :
    yD q u w σ = 3 * ep q σ / lamQD q u w := by
  obtain ⟨hl, -, -, -, -, -⟩ := deform_eigen hq hR
  rw [eq_div_iff (by unfold lamQD; linarith), mul_comm, lamQD, mul_assoc, deform_lam_mul_yD hq hR]

theorem deform_pT {q u w : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    pT (deformTorus q u w s c d) t θ =
      V13 q θ (dAs q u w * (c t * d t)) (dAc q u w * -(s t * d t)) (dAd q u w * -(k2 q * s t * c t))
        (dB0 q u w * (2 * s t * c t * d t)) (dB1 q u w * (-(s t * d t ^ 2) - k2 q * s t * c t ^ 2))
        (dB2 q u w * (c t * d t ^ 2 - k2 q * s t ^ 2 * c t))
        (dB3 q u w * (c t ^ 2 * d t - s t ^ 2 * d t)) := by
  funext i
  exact congrFun (congrFun (dT_V13 (q := q) (fun t => (hJ.deriv_sn t).const_mul (dAs q u w))
    (fun t => (hJ.deriv_cn t).const_mul (dAc q u w)) (fun t => (hJ.deriv_dn t).const_mul (dAd q u w))
    (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (dB0 q u w))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (dB1 q u w))
    (fun t => (hasDerivAt_sn_dn hJ t).const_mul (dB2 q u w))
    (fun t => (hasDerivAt_sn_cn hJ t).const_mul (dB3 q u w)) i) t) θ

theorem deform_pTh (q u w : ℝ) (s c d : ℝ → ℝ) (t θ : ℝ) :
    pTh (deformTorus q u w s c d) t θ =
      W13 q θ (dAs q u w * s t) (dAc q u w * c t) (dAd q u w * d t) (dB1 q u w * (c t * d t))
        (dB2 q u w * (s t * d t)) (dB3 q u w * (s t * c t)) := by
  funext i
  exact congrFun (congrFun (dTh_V13 (q := q) (p0 := fun t => dAs q u w * s t)
    (p1 := fun t => dAc q u w * c t) (p2 := fun t => dAd q u w * d t)
    (p3 := fun t => dB0 q u w * (s t ^ 2 - c0 q)) (p4 := fun t => dB1 q u w * (c t * d t))
    (p5 := fun t => dB2 q u w * (s t * d t)) (p6 := fun t => dB3 q u w * (s t * c t)) i) t) θ

theorem deform_norm_sq {q u w : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hR : InRect q u w)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    dot (deformTorus q u w s c d t θ) (deformTorus q u w s c d t θ) = 1 := by
  have hA := deform_amp_sq hq hR
  obtain ⟨-, -, -, hc, -, -⟩ := deform_eigen hq hR
  unfold deformTorus
  rw [dot_V13_V13]
  linear_combination (d_sph q (s t) (c t) (d t) u w (dAs q u w) (dAc q u w) (dAd q u w) (dB0 q u w) (dB1 q u w) (dB2 q u w) (dB3 q u w) (cp2 q u w) (cq2 q u w) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2) + hc

theorem deform_metric_E {q u w : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hR : InRect q u w)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    dot (pT (deformTorus q u w s c d) t θ) (pT (deformTorus q u w s c d) t θ) = yD q u w (s t ^ 2) := by
  have hA := deform_amp_sq hq hR
  rw [deform_pT hJ, dot_V13_V13]
  linear_combination (d_E q (s t) (c t) (d t) u w (dAs q u w) (dAc q u w) (dAd q u w) (dB0 q u w) (dB1 q u w) (dB2 q u w) (dB3 q u w) (cp2 q u w) (cq2 q u w) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2) + (deform_y_eq hq hR (s t ^ 2)).1

theorem deform_metric_F {q u w : ℝ} {s c d : ℝ → ℝ} (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    dot (pT (deformTorus q u w s c d) t θ) (pTh (deformTorus q u w s c d) t θ) = 0 := by
  rw [deform_pT hJ, deform_pTh, dot_V13_W13]

theorem deform_metric_G {q u w : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hR : InRect q u w)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    dot (pTh (deformTorus q u w s c d) t θ) (pTh (deformTorus q u w s c d) t θ) =
      q * (q + 2) * yD q u w (s t ^ 2) := by
  have hA := deform_amp_sq hq hR
  rw [deform_pTh, dot_W13_W13]
  linear_combination (d_G q (s t) (c t) (d t) u w (dAs q u w) (dAc q u w) (dAd q u w) (dB1 q u w) (dB2 q u w) (dB3 q u w) (cp2 q u w) (cq2 q u w) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t) hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2) + q * (q + 2) * (deform_y_eq hq hR (s t ^ 2)).2

/-- `Δ x = λ_p x_p + λ_q x_q` for the deformation, with `λ_q = 3 λ_p`. -/
theorem deform_laplacian {q u w : ℝ} {s c d : ℝ → ℝ} (hq : 1 < q) (hR : InRect q u w)
    (hJ : JacobiSystem (k2 q) s c d) (t θ : ℝ) :
    lapV (q * (q + 2)) (fun t => yD q u w (s t ^ 2)) (deformTorus q u w s c d) t θ =
      V13 q θ (lamPD q u w * (dAs q u w * s t)) (lamPD q u w * (dAc q u w * c t))
        (lamPD q u w * (dAd q u w * d t)) (lamQD q u w * (dB0 q u w * (s t ^ 2 - c0 q)))
        (lamQD q u w * (dB1 q u w * (c t * d t))) (lamQD q u w * (dB2 q u w * (s t * d t)))
        (lamQD q u w * (dB3 q u w * (s t * c t))) := by
  have hPy := deform_lam_mul_yD hq hR (s t ^ 2)
  have hQy : lamQD q u w * yD q u w (s t ^ 2) = 3 * ep q (s t ^ 2) := by
    unfold lamQD
    rw [mul_assoc, hPy]
  funext i
  exact lap_V13 (A := q * (q + 2)) (y := fun t => yD q u w (s t ^ 2))
    (lam0 := lamPD q u w) (lam1 := lamPD q u w) (lam2 := lamPD q u w) (lam3 := lamQD q u w)
    (lam4 := lamQD q u w) (lam5 := lamQD q u w) (lam6 := lamQD q u w)
    (fun t => (hJ.deriv_sn t).const_mul (dAs q u w)) (fun t => (hJ.deriv_cn t).const_mul (dAc q u w))
    (fun t => (hJ.deriv_dn t).const_mul (dAd q u w))
    (fun t => (hasDerivAt_sn_sq_sub hJ (c0 q) t).const_mul (dB0 q u w))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (dB1 q u w))
    (fun t => (hasDerivAt_sn_dn hJ t).const_mul (dB2 q u w))
    (fun t => (hasDerivAt_sn_cn hJ t).const_mul (dB3 q u w))
    (fun t => (hasDerivAt_cn_dn hJ t).const_mul (dAs q u w))
    (fun t => (hasDerivAt_neg_sn_dn hJ t).const_mul (dAc q u w))
    (fun t => (hasDerivAt_neg_sn_cn hJ t).const_mul (dAd q u w))
    (fun t => (hasDerivAt_two_sn_cn_dn hJ t).const_mul (dB0 q u w))
    (fun t => (hasDerivAt_cn_dn' hJ t).const_mul (dB1 q u w))
    (fun t => (hasDerivAt_sn_dn' hJ t).const_mul (dB2 q u w))
    (fun t => (hasDerivAt_sn_cn' hJ t).const_mul (dB3 q u w))
    t θ (deform_yD_pos hq hR (sn_sq_le_one hJ t)).ne'
    (by linear_combination dAs q u w * (lame_sn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (dAs q u w * s t) * hPy)
    (by linear_combination dAc q u w * (lame_cn q (s t) (c t) (d t) hq (hJ.dn_sq_add t)) + (dAc q u w * c t) * hPy)
    (by linear_combination dAd q u w * (lame_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t)) + (dAd q u w * d t) * hPy)
    (by linear_combination dB0 q u w * (lame_sn_sq q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (dB0 q u w * (s t ^ 2 - c0 q)) * hQy)
    (by linear_combination dB1 q u w * (lame_cn_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (dB1 q u w * (c t * d t)) * hQy)
    (by linear_combination dB2 q u w * (lame_sn_dn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (dB2 q u w * (s t * d t)) * hQy)
    (by linear_combination dB3 q u w * (lame_sn_cn q (s t) (c t) (d t) hq (hJ.sn_sq_add_cn_sq t) (hJ.dn_sq_add t)) + (dB3 q u w * (s t * c t)) * hQy) i

end ChenTwoTypeEvenSphereTori
