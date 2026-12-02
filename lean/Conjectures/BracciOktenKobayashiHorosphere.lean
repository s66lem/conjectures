import Mathlib

/-!
# Bracci–Ökten: counterexamples to Conjecture 3.5 and the compactified Conjecture 3.11

F. Bracci and A. Y. Ökten, *Some open questions and conjectures about visibility and iteration
in bounded convex domains in `ℂ^N`*, Complex Anal. Synerg. 11, 23 (2025), arXiv:2507.19967.

Conjecture 3.5 asserts that two distinct boundary limit points `p, q` of a sequence of
non-visible geodesic segments satisfy one of two alternatives (`Conj35Alternatives`): the open
segment `(p, q)` lies in `Ω`, or the closed segment `[p, q]` lies in `∂Ω` and the complex line
`ℂ(p - q) + q` misses `Ω`.

This file proves the explicit geometric statements behind two counterexamples.

* `OmegaA = D × 𝔻`, with `D` the right half-disc: open, convex, bounded; the segments from
  `p = (i/2, 0)` to `q = (-i/2, 1)` and to `q₀ = (-i/2, 0)` lie in `∂Ω`, and both complex lines
  meet `Ω`, so neither alternative holds. The Riemann map `Φ : D → 𝔻` is holomorphic, and the
  graphs `z ↦ (z, B_k(Φ z))` of the Blaschke products `B_k` are holomorphic discs in `Ω` that
  leave every compact subset of `Ω`.
* `OmegaB`, cut out of a ball by two super-flat convex defining functions built from
  `f(u) = exp(-exp(1/u))`: open, convex, bounded, nonempty, with the same failure of both
  alternatives, and **no nonconstant holomorphic disc in `∂Ω`** (`omegaB_no_boundary_discs`).
  The proof reduces a holomorphic boundary disc of a convex domain to an affine one by a
  supporting hyperplane and the open mapping theorem, and rules out affine discs by convexity.
  The product of rectangles used for the Kobayashi distance estimate lies in `OmegaB`, and the
  numerical gap that forces every geodesic to avoid a given compact set is proved.

For Conjecture 3.11 the file proves the Schwarz-lemma lower bound for the Kobayashi–Royden
metric and the resulting uniform Lipschitz bound on unit-speed curves, the non-landing geodesic
ray of the bidisc, the equivalence of `tanh`-uniform equicontinuity with the uniform Cauchy
condition `(UC∞)` for uniformly Lipschitz families, and the explicit estimates for the smooth
test domain `OmegaSm`.

The Kobayashi distance itself, Lempert's theorem, the product formula, and the Montel, Fatou and
Lempert steps of Proposition C.3 are used in the accompanying paper only.
-/

open Set Metric Filter Topology

namespace BracciOktenKobayashiHorosphere

noncomputable section

/-! ### Elementary inequalities -/

theorem cnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem cnorm_lt_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 < r ^ 2) :
    ‖z‖ < r := by
  rw [← cnorm_sq] at h
  nlinarith [norm_nonneg z]

theorem cnorm_le_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  rw [← cnorm_sq] at h
  nlinarith [norm_nonneg z]

theorem combo_lt {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < r) (hv : v < r) : a * u + b * v < r := by
  have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  rcases ha.eq_or_lt with h | h
  · have hb' : 0 < b := by linarith
    have h1 := mul_lt_mul_of_pos_left hv hb'
    have h2 := mul_le_mul_of_nonneg_left hu.le ha
    linarith
  · have h1 := mul_lt_mul_of_pos_left hu h
    have h2 := mul_le_mul_of_nonneg_left hv.le hb
    linarith

theorem norm_combo_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v p : ℂ) :
    ‖a • u + b • v - p‖ ≤ a * ‖u - p‖ + b * ‖v - p‖ := by
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e : a • u + b • v - p = (a : ℂ) * (u - p) + (b : ℂ) * (v - p) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination p * hab'
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]

theorem norm_sq_combo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v p : ℂ) :
    ‖a • u + b • v - p‖ ^ 2 ≤ a * ‖u - p‖ ^ 2 + b * ‖v - p‖ ^ 2 := by
  have h := norm_combo_sub_le ha hb hab u v p
  have h0 := norm_nonneg (a • u + b • v - p)
  have hsq : (a * ‖u - p‖ + b * ‖v - p‖) ^ 2 ≤ a * ‖u - p‖ ^ 2 + b * ‖v - p‖ ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u - p‖ - ‖v - p‖))]
  exact (pow_le_pow_left₀ h0 h 2).trans hsq

/-! ### The two alternatives of Conjecture 3.5 -/

/-- The conclusion of Conjecture 3.5 for boundary points `p ≠ q`. -/
def Conj35Alternatives (Ω : Set (ℂ × ℂ)) (p q : ℂ × ℂ) : Prop :=
  (∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → t • p + (1 - t) • q ∈ Ω) ∨
    ((∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → t • p + (1 - t) • q ∈ frontier Ω) ∧
      ∀ c : ℂ, q + c • (p - q) ∉ Ω)

/-- If `[p, q] ⊆ ∂Ω` for an open `Ω` and the complex line through `p, q` meets `Ω`, both
alternatives fail. -/
theorem not_conj35Alternatives {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) {p q : ℂ × ℂ}
    (hseg : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → t • p + (1 - t) • q ∈ frontier Ω)
    {c : ℂ} (hc : q + c • (p - q) ∈ Ω) : ¬ Conj35Alternatives Ω p q := by
  rintro (h | ⟨_, h⟩)
  · have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := hseg (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hΩ.frontier_eq] at h2
    exact h2.2 h1
  · exact h c hc

/-! ### Theorem A: the product domain `D × 𝔻` -/

def unitDisc : Set ℂ := ball (0 : ℂ) 1

def halfDisc : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.re}

def OmegaA : Set (ℂ × ℂ) := halfDisc ×ˢ unitDisc

theorem mem_unitDisc {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem mem_halfDisc {z : ℂ} : z ∈ halfDisc ↔ ‖z‖ < 1 ∧ 0 < z.re := Iff.rfl

theorem halfDisc_isOpen : IsOpen halfDisc :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_re)

theorem halfDisc_convex : Convex ℝ halfDisc := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfDisc] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          simpa using norm_combo_sub_le ha hb hab x y 0
      _ < 1 := combo_lt ha hb hab hx.1 hy.1
  · have e : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [e]
    have := combo_lt ha hb hab (neg_lt_neg hx.2) (neg_lt_neg hy.2)
    linarith

theorem omegaA_isOpen : IsOpen OmegaA := halfDisc_isOpen.prod isOpen_ball

theorem omegaA_convex : Convex ℝ OmegaA := halfDisc_convex.prod (convex_ball _ _)

theorem omegaA_isBounded : Bornology.IsBounded OmegaA :=
  (isBounded_ball.subset fun _ hz => mem_ball_zero_iff.2 (mem_halfDisc.1 hz).1).prod
    isBounded_ball

def pointP : ℂ × ℂ := (Complex.I / 2, 0)

def pointQ : ℂ × ℂ := (-(Complex.I / 2), 1)

def pointQ0 : ℂ × ℂ := (-(Complex.I / 2), 0)

theorem seg_eq (t : ℝ) :
    t • pointP + (1 - t) • pointQ = (((t - 1 / 2 : ℝ) : ℂ) * Complex.I, ((1 - t : ℝ) : ℂ)) := by
  ext
  · simp [pointP, pointQ]; ring
  · simp [pointP, pointQ]

theorem seg0_eq (t : ℝ) :
    t • pointP + (1 - t) • pointQ0 = (((t - 1 / 2 : ℝ) : ℂ) * Complex.I, 0) := by
  ext
  · simp [pointP, pointQ0]; ring
  · simp [pointP, pointQ0]

theorem mem_closure_halfDisc {z : ℂ} (hre : z.re = 0) (hz : ‖z‖ < 1) :
    z ∈ closure halfDisc := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ0 : 0 < min (ε / 2) ((1 - ‖z‖) / 2) := lt_min (by linarith) (by linarith)
  have hδ1 : min (ε / 2) ((1 - ‖z‖) / 2) ≤ ε / 2 := min_le_left _ _
  have hδ2 : min (ε / 2) ((1 - ‖z‖) / 2) ≤ (1 - ‖z‖) / 2 := min_le_right _ _
  set δ := min (ε / 2) ((1 - ‖z‖) / 2)
  refine ⟨z + (δ : ℂ), ?_, ?_⟩
  · rw [mem_halfDisc]
    refine ⟨?_, ?_⟩
    · calc ‖z + (δ : ℂ)‖ ≤ ‖z‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ0.le]
        _ < 1 := by linarith
    · rw [Complex.add_re, hre, Complex.ofReal_re]; linarith
  · have e : z - (z + (δ : ℂ)) = ((-δ : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
    linarith

theorem omegaA_frontier_of {z w : ℂ} (hre : z.re = 0) (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    (z, w) ∈ frontier OmegaA := by
  rw [omegaA_isOpen.frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  · rw [OmegaA, closure_prod_eq, unitDisc, closure_ball _ one_ne_zero]
    exact Set.mk_mem_prod (mem_closure_halfDisc hre hz) (mem_closedBall_zero_iff.2 hw)
  · have h1 := (mem_halfDisc.1 (Set.mem_prod.1 h).1).2
    rw [hre] at h1
    exact lt_irrefl _ h1

theorem omegaA_segment_frontier (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • pointP + (1 - t) • pointQ ∈ frontier OmegaA := by
  obtain ⟨ht0, ht1⟩ := ht
  rw [seg_eq]
  apply omegaA_frontier_of
  · simp
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

theorem omegaA_segment0_frontier (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • pointP + (1 - t) • pointQ0 ∈ frontier OmegaA := by
  obtain ⟨ht0, ht1⟩ := ht
  rw [seg0_eq]
  apply omegaA_frontier_of
  · simp
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · simp

/-- The point `(1/2 + i/2, i/2)` of `ℂ(p - q) + q` lies in `D × 𝔻`. -/
theorem omegaA_witness : pointQ + (1 - Complex.I / 2) • (pointP - pointQ) ∈ OmegaA := by
  rw [OmegaA, Set.mem_prod, mem_halfDisc, mem_unitDisc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply cnorm_lt_of_sq zero_le_one
    norm_num [pointP, pointQ]
  · norm_num [pointP, pointQ]
  · apply cnorm_lt_of_sq zero_le_one
    norm_num [pointP, pointQ]

/-- The point `(1/2 + i/2, 0)` of `ℂ(p - q₀) + q₀` lies in `D × 𝔻`. -/
theorem omegaA_witness0 : pointQ0 + (1 - Complex.I / 2) • (pointP - pointQ0) ∈ OmegaA := by
  rw [OmegaA, Set.mem_prod, mem_halfDisc, mem_unitDisc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply cnorm_lt_of_sq zero_le_one
    norm_num [pointP, pointQ0]
  · norm_num [pointP, pointQ0]
  · norm_num [pointP, pointQ0]

/-- Theorem A(i): both alternatives of Conjecture 3.5 fail for `p = (i/2, 0)`,
`q = (-i/2, 1)` in `D × 𝔻`. -/
theorem not_conj35_omegaA : ¬ Conj35Alternatives OmegaA pointP pointQ :=
  not_conj35Alternatives omegaA_isOpen omegaA_segment_frontier omegaA_witness

/-- Theorem A(ii): both alternatives fail for `p = (i/2, 0)`, `q₀ = (-i/2, 0)`. -/
theorem not_conj35_omegaA0 : ¬ Conj35Alternatives OmegaA pointP pointQ0 :=
  not_conj35Alternatives omegaA_isOpen omegaA_segment0_frontier omegaA_witness0

/-! #### The Riemann map `Φ : D → 𝔻` -/

def mobW (z : ℂ) : ℂ := (1 + Complex.I * z) / (1 - Complex.I * z)

def mobU (w : ℂ) : ℂ := (w - ((1 / 9 : ℝ) : ℂ)) / (((9 : ℝ) : ℂ) - w)

def cayley (u : ℂ) : ℂ := (u - Complex.I) / (u + Complex.I)

/-- `Φ = cayley ∘ mobU ∘ (·²) ∘ mobW`, the biholomorphism `D → 𝔻` of Lemma 3.1. -/
def PhiA (z : ℂ) : ℂ := cayley (mobU (mobW z ^ 2))

theorem re_div_pos {a b : ℂ} (hb : b ≠ 0) (h : 0 < a.re * b.re + a.im * b.im) :
    0 < (a / b).re := by
  rw [Complex.div_re, ← add_div]
  exact div_pos h (Complex.normSq_pos.2 hb)

theorem im_div_pos {a b : ℂ} (hb : b ≠ 0) (h : 0 < a.im * b.re - a.re * b.im) :
    0 < (a / b).im := by
  rw [Complex.div_im, ← sub_div]
  exact div_pos h (Complex.normSq_pos.2 hb)

theorem ne_zero_of_im_ne_zero {a : ℂ} (h : a.im ≠ 0) : a ≠ 0 := by
  rintro rfl; exact h rfl

theorem mobW_den_ne {z : ℂ} (hz : 0 < z.re) : 1 - Complex.I * z ≠ 0 := by
  apply ne_zero_of_im_ne_zero
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  intro h; nlinarith

theorem mobW_mem_Q1 {z : ℂ} (hz : z ∈ halfDisc) : 0 < (mobW z).re ∧ 0 < (mobW z).im := by
  rw [mem_halfDisc] at hz
  have hsq : z.re ^ 2 + z.im ^ 2 < 1 := by
    rw [← cnorm_sq]; nlinarith [hz.1, norm_nonneg z]
  have hne := mobW_den_ne hz.2
  constructor
  · apply re_div_pos hne
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    nlinarith
  · apply im_div_pos hne
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    nlinarith [hz.2]

theorem mobU_den_ne {w : ℂ} (hw : 0 < w.im) : ((9 : ℝ) : ℂ) - w ≠ 0 := by
  apply ne_zero_of_im_ne_zero
  rw [Complex.sub_im, Complex.ofReal_im]
  intro h; linarith

theorem mobU_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (mobU w).im := by
  apply im_div_pos (mobU_den_ne hw)
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

theorem cayley_den_ne {u : ℂ} (hu : 0 < u.im) : u + Complex.I ≠ 0 := by
  apply ne_zero_of_im_ne_zero
  rw [Complex.add_im, Complex.I_im]
  intro h; linarith

theorem cayley_mem {u : ℂ} (hu : 0 < u.im) : cayley u ∈ unitDisc := by
  have hpos : 0 < ‖u + Complex.I‖ := norm_pos_iff.2 (cayley_den_ne hu)
  have h1 : ‖u - Complex.I‖ ^ 2 < ‖u + Complex.I‖ ^ 2 := by
    rw [cnorm_sq, cnorm_sq]
    simp only [Complex.sub_re, Complex.add_re, Complex.I_re, Complex.sub_im, Complex.add_im,
      Complex.I_im, sub_zero, add_zero]
    nlinarith
  rw [mem_unitDisc, cayley, norm_div, div_lt_one hpos]
  nlinarith [norm_nonneg (u - Complex.I)]

theorem mobW_sq_im_pos {z : ℂ} (hz : z ∈ halfDisc) : 0 < (mobW z ^ 2).im := by
  obtain ⟨h1, h2⟩ := mobW_mem_Q1 hz
  rw [sq, Complex.mul_im]
  nlinarith [mul_pos h1 h2]

theorem PhiA_mapsTo : MapsTo PhiA halfDisc unitDisc := fun _ hz =>
  cayley_mem (mobU_im_pos (mobW_sq_im_pos hz))

theorem PhiA_differentiableOn : DifferentiableOn ℂ PhiA halfDisc := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hd1 : 1 - Complex.I * z ≠ 0 := mobW_den_ne (mem_halfDisc.1 hz).2
  have h3 := mobW_sq_im_pos hz
  have hd2 : ((9 : ℝ) : ℂ) - mobW z ^ 2 ≠ 0 := mobU_den_ne h3
  have hd3 : mobU (mobW z ^ 2) + Complex.I ≠ 0 := cayley_den_ne (mobU_im_pos h3)
  have dW : DifferentiableAt ℂ mobW z := by
    unfold mobW; fun_prop (disch := assumption)
  have dU : DifferentiableAt ℂ mobU (mobW z ^ 2) := by
    unfold mobU; fun_prop (disch := assumption)
  have dC : DifferentiableAt ℂ cayley (mobU (mobW z ^ 2)) := by
    unfold cayley; fun_prop (disch := assumption)
  have dW2 : DifferentiableAt ℂ (fun x => mobW x ^ 2) z := dW.pow 2
  have dUW : DifferentiableAt ℂ (fun x => mobU (mobW x ^ 2)) z :=
    DifferentiableAt.comp (f := fun x => mobW x ^ 2) z dU dW2
  exact DifferentiableAt.comp (f := fun x => mobU (mobW x ^ 2)) z dC dUW

/-! #### Blaschke products and the escaping complex geodesics of Theorem A(ii) -/

def blaschke (r : ℝ) (ζ : ℂ) : ℂ := (ζ ^ 2 - (r : ℂ) ^ 2) / (1 - (r : ℂ) ^ 2 * ζ ^ 2)

theorem norm_sub_lt_norm_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖w - s‖ < ‖1 - s * w‖ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 < 1 := by rw [← cnorm_sq]; nlinarith [norm_nonneg w]
  have hp : 0 < (1 - s ^ 2) * (1 - (w.re ^ 2 + w.im ^ 2)) := mul_pos (by nlinarith) (by linarith)
  have hsq : ‖w - s‖ ^ 2 < ‖1 - s * w‖ ^ 2 := by
    rw [cnorm_sq, cnorm_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
    nlinarith [hp]
  nlinarith [norm_nonneg (w - s), norm_nonneg (1 - s * w)]

theorem blaschke_den_ne {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    1 - (r : ℂ) ^ 2 * ζ ^ 2 ≠ 0 := by
  have hx : ‖(r : ℂ) ^ 2 * ζ ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have h1 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    nlinarith [sq_nonneg r, sq_nonneg ‖ζ‖]
  intro h
  have h' : (r : ℂ) ^ 2 * ζ ^ 2 = 1 := by linear_combination -h
  rw [h', norm_one] at hx
  exact lt_irrefl _ hx

theorem blaschke_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ} (hζ : ζ ∈ unitDisc) :
    blaschke r ζ ∈ unitDisc := by
  rw [mem_unitDisc] at hζ ⊢
  have hden := blaschke_den_ne hr0 hr1 hζ
  have hζ2 : ‖ζ ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg ζ]
  have key := norm_sub_lt_norm_one_sub (sq_nonneg r) (by nlinarith) hζ2
  push_cast at key
  rw [blaschke, norm_div, div_lt_one (norm_pos_iff.2 hden)]
  exact key

theorem blaschke_at_r (r : ℝ) : blaschke r r = 0 := by simp [blaschke]

theorem blaschke_at_neg_r (r : ℝ) : blaschke r (-r) = 0 := by simp [blaschke]

theorem blaschke_add_one {r : ℝ} {ζ : ℂ} (hden : 1 - (r : ℂ) ^ 2 * ζ ^ 2 ≠ 0) :
    blaschke r ζ + 1 = (1 - (r : ℂ) ^ 2) * (1 + ζ ^ 2) / (1 - (r : ℂ) ^ 2 * ζ ^ 2) := by
  rw [blaschke, div_add_one hden]; ring

/-- `|B_k(ζ) + 1| ≤ 2(1 - r²)/(1 - R²)` on `|ζ| ≤ R`. -/
theorem blaschke_add_one_le {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hR1 : R < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ R) : ‖blaschke r ζ + 1‖ ≤ 2 * (1 - r ^ 2) / (1 - R ^ 2) := by
  have hR0 : 0 ≤ R := (norm_nonneg ζ).trans hζ
  have hζ1 : ‖ζ‖ < 1 := hζ.trans_lt hR1
  have hden := blaschke_den_ne hr0 hr1 hζ1
  have hζ2 : ‖ζ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg ζ) hζ 2
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hRpos : 0 < 1 - R ^ 2 := by nlinarith
  have hD : 1 - R ^ 2 ≤ ‖1 - (r : ℂ) ^ 2 * ζ ^ 2‖ := by
    have h1 : ‖(r : ℂ) ^ 2 * ζ ^ 2‖ = r ^ 2 * ‖ζ‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have h2 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ 2 * ζ ^ 2)
    rw [norm_one, h1] at h2
    nlinarith [mul_nonneg (sub_nonneg.2 hr2) (sq_nonneg ‖ζ‖), sq_nonneg r]
  have hN : ‖(1 - (r : ℂ) ^ 2) * (1 + ζ ^ 2)‖ ≤ 2 * (1 - r ^ 2) := by
    have h1 : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
      rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : ‖(1 : ℂ) + ζ ^ 2‖ ≤ 2 := by
      calc ‖(1 : ℂ) + ζ ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one, norm_pow]; nlinarith [norm_nonneg ζ]
    rw [norm_mul, h1]
    nlinarith [sub_nonneg.2 hr2]
  have hDpos : 0 < ‖1 - (r : ℂ) ^ 2 * ζ ^ 2‖ := by linarith
  rw [blaschke_add_one hden, norm_div, div_le_div_iff₀ hDpos hRpos]
  nlinarith [mul_le_mul_of_nonneg_right hN hRpos.le,
    mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 2 * (1 - r ^ 2))]

theorem blaschke_norm_gt {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hR1 : R < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ R) (hsmall : 2 * (1 - r ^ 2) / (1 - R ^ 2) < 1 - R) :
    R < ‖blaschke r ζ‖ := by
  have h1 := blaschke_add_one_le hr0 hr1 hR1 hζ
  have h2 : ‖(1 : ℂ)‖ ≤ ‖blaschke r ζ + 1‖ + ‖blaschke r ζ‖ := by
    have := norm_sub_le (blaschke r ζ + 1) (blaschke r ζ)
    rwa [add_sub_cancel_left] at this
  rw [norm_one] at h2
  linarith

/-- Every compact subset of `D × 𝔻` lies in `{|Φ z| ≤ R, |w| ≤ R}` for some `R < 1`. -/
theorem exists_radius_of_isCompact {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ OmegaA) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ x ∈ K, ‖PhiA x.1‖ ≤ R ∧ ‖x.2‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, one_pos, fun x hx => absurd hx (by simp)⟩
  · have hfst : MapsTo Prod.fst K halfDisc := fun x hx => (Set.mem_prod.1 (hKΩ hx)).1
    have h1 : ContinuousOn (fun x : ℂ × ℂ => ‖PhiA x.1‖) K :=
      (PhiA_differentiableOn.continuousOn.comp continuousOn_fst hfst).norm
    have h2 : ContinuousOn (fun x : ℂ × ℂ => ‖x.2‖) K := continuous_snd.continuousOn.norm
    obtain ⟨x1, hx1, hm1⟩ := hK.exists_isMaxOn hne h1
    obtain ⟨x2, hx2, hm2⟩ := hK.exists_isMaxOn hne h2
    refine ⟨max ‖PhiA x1.1‖ ‖x2.2‖, le_max_of_le_right (norm_nonneg _), ?_, fun x hx => ?_⟩
    · exact max_lt (mem_unitDisc.1 (PhiA_mapsTo (Set.mem_prod.1 (hKΩ hx1)).1))
        (mem_unitDisc.1 (Set.mem_prod.1 (hKΩ hx2)).2)
    · exact ⟨(isMaxOn_iff.1 hm1 x hx).trans (le_max_left _ _),
        (isMaxOn_iff.1 hm2 x hx).trans (le_max_right _ _)⟩

/-- The graph `z ↦ (z, B_r(Φ z))` maps `D` into `D × 𝔻`; via `Φ` it is the complex geodesic
`ζ ↦ (Φ⁻¹ ζ, B_r ζ)` of Theorem A(ii). -/
theorem omegaA_graph_mapsTo {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MapsTo (fun z => (z, blaschke r (PhiA z))) halfDisc OmegaA := fun _ hz =>
  Set.mk_mem_prod hz (blaschke_mem hr0 hr1 (PhiA_mapsTo hz))

theorem omegaA_graph_differentiableOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DifferentiableOn ℂ (fun z => (z, blaschke r (PhiA z))) halfDisc := by
  refine DifferentiableOn.prodMk differentiableOn_id ?_
  intro z hz
  have hden := blaschke_den_ne hr0 hr1 (mem_unitDisc.1 (PhiA_mapsTo hz))
  have hB : DifferentiableAt ℂ (blaschke r) (PhiA z) := by
    unfold blaschke; fun_prop (disch := assumption)
  exact hB.comp_differentiableWithinAt z (PhiA_differentiableOn z hz)

/-- Theorem A(ii), escape from compacta: for every compact `K ⊆ D × 𝔻` the discs
`z ↦ (z, B_{1-1/k}(Φ z))` miss `K` for all large `k`. -/
theorem omegaA_graph_escapes {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ OmegaA) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ z ∈ halfDisc,
      (z, blaschke (1 - 1 / (k : ℝ)) (PhiA z)) ∉ K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_of_isCompact hK hKΩ
  have hc : 0 < (1 - R) * (1 - R ^ 2) := mul_pos (by linarith) (by nlinarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ((1 - R) * (1 - R ^ 2)))
  refine ⟨N + 1, fun k hk z hz hmem => ?_⟩
  have hkN : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hkpos : (0 : ℝ) < k := by linarith
  have hu0 : 0 < 1 / (k : ℝ) := by positivity
  have hu1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; linarith
  have h4 : 4 * (1 / (k : ℝ)) < (1 - R) * (1 - R ^ 2) := by
    have h1 : 4 / ((1 - R) * (1 - R ^ 2)) < k := by linarith
    rw [div_lt_iff₀ hc] at h1
    rw [mul_one_div, div_lt_iff₀ hkpos]
    linarith
  obtain ⟨h1, h2⟩ := hKR _ hmem
  have hsmall : 2 * (1 - (1 - 1 / (k : ℝ)) ^ 2) / (1 - R ^ 2) < 1 - R := by
    rw [div_lt_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg (1 / (k : ℝ))]
  exact absurd h2 (not_le.2 (blaschke_norm_gt (by linarith) (by linarith) hR1 h1 hsmall))

/-! ### The super-flat profile `f(u) = exp(-exp(1/u))` -/

def fflat (u : ℝ) : ℝ := if u ≤ 0 then 0 else Real.exp (-Real.exp u⁻¹)

theorem fflat_of_nonpos {u : ℝ} (h : u ≤ 0) : fflat u = 0 := if_pos h

theorem fflat_of_pos {u : ℝ} (h : 0 < u) : fflat u = Real.exp (-Real.exp u⁻¹) :=
  if_neg (not_le.2 h)

theorem fflat_nonneg (u : ℝ) : 0 ≤ fflat u := by
  unfold fflat; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem fflat_le_abs (u : ℝ) : fflat u ≤ |u| := by
  rcases le_or_gt u 0 with h | h
  · rw [fflat_of_nonpos h]; exact abs_nonneg u
  · rw [fflat_of_pos h, abs_of_pos h, Real.exp_neg]
    have hu : 0 < u⁻¹ := inv_pos.2 h
    have hE : u⁻¹ + 1 ≤ Real.exp u⁻¹ := Real.add_one_le_exp _
    have hE2 : Real.exp u⁻¹ + 1 ≤ Real.exp (Real.exp u⁻¹) := Real.add_one_le_exp _
    calc (Real.exp (Real.exp u⁻¹))⁻¹ ≤ (u⁻¹)⁻¹ := inv_anti₀ hu (by linarith)
      _ = u := inv_inv u

theorem fflat_le_self {u : ℝ} (hu : 0 ≤ u) : fflat u ≤ u := by
  simpa [abs_of_nonneg hu] using fflat_le_abs u

theorem fflat_continuous : Continuous fflat := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] fflat :=
      (eventually_lt_nhds hx).mono fun y hy => (fflat_of_nonpos hy.le).symm
    exact continuousAt_const.congr h
  · rw [ContinuousAt, fflat_of_nonpos le_rfl]
    have h0 : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    exact squeeze_zero fflat_nonneg fflat_le_abs h0
  · have h : (fun y : ℝ => Real.exp (-Real.exp y⁻¹)) =ᶠ[𝓝 x] fflat :=
      (eventually_gt_nhds hx).mono fun y hy => (fflat_of_pos hy).symm
    have hc : ContinuousAt (fun y : ℝ => Real.exp (-Real.exp y⁻¹)) x := by
      have hne : x ≠ 0 := hx.ne'
      fun_prop (disch := assumption)
    exact hc.congr h

theorem fflat_strictMonoOn : StrictMonoOn fflat (Ici 0) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  rw [fflat_of_pos hb0]
  rcases ha0.eq_or_lt with h | h
  · rw [← h, fflat_of_nonpos le_rfl]; exact Real.exp_pos _
  · rw [fflat_of_pos h]
    apply Real.exp_lt_exp.2
    apply neg_lt_neg
    apply Real.exp_lt_exp.2
    exact (inv_lt_inv₀ hb0 h).2 hab

theorem fflat_monotone : Monotone fflat := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rw [fflat_of_nonpos ha]; exact fflat_nonneg b
  · exact fflat_strictMonoOn.monotoneOn (show (0 : ℝ) ≤ a from ha.le)
      (show (0 : ℝ) ≤ b from (ha.trans_le hab).le) hab

def fflatDeriv (u : ℝ) : ℝ := Real.exp (-Real.exp u⁻¹) * (Real.exp u⁻¹ * (u ^ 2)⁻¹)

theorem hasDerivAt_fflat {u : ℝ} (hu : 0 < u) : HasDerivAt fflat (fflatDeriv u) u := by
  have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu.ne'
  have h2 := (h1.exp.neg).exp
  have h3 : fflat =ᶠ[𝓝 u] fun y => Real.exp (-Real.exp y⁻¹) :=
    (eventually_gt_nhds hu).mono fun y hy => fflat_of_pos hy
  have h4 := h2.congr_of_eventuallyEq h3
  refine h4.congr_deriv ?_
  show _ = Real.exp (-Real.exp u⁻¹) * (Real.exp u⁻¹ * (u ^ 2)⁻¹)
  simp only [Pi.neg_apply]
  ring

theorem fflatDeriv_eq (u : ℝ) :
    fflatDeriv u = u⁻¹ ^ 2 * Real.exp (u⁻¹ - Real.exp u⁻¹) := by
  unfold fflatDeriv
  rw [sub_eq_add_neg, Real.exp_add, inv_pow]
  ring

/-- For `2 ≤ s ≤ t`: `t² e^{t - e^t} ≤ s² e^{s - e^s}`. -/
theorem fflatDeriv_key {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    t ^ 2 * Real.exp (t - Real.exp t) ≤ s ^ 2 * Real.exp (s - Real.exp s) := by
  obtain ⟨δ, hδ0, rfl⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ t = s + δ := ⟨t - s, by linarith, by ring⟩
  have h1 : s + δ ≤ s * Real.exp (δ / 2) := by
    have := Real.add_one_le_exp (δ / 2)
    nlinarith [mul_nonneg (sub_nonneg.2 hs) hδ0,
      mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ s)]
  have h2 : (s + δ) ^ 2 ≤ s ^ 2 * Real.exp δ := by
    have e : Real.exp (δ / 2) ^ 2 = Real.exp δ := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (s + δ) ^ 2 ≤ (s * Real.exp (δ / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = s ^ 2 * Real.exp δ := by rw [mul_pow, e]
  have h3 : 2 * δ ≤ Real.exp (s + δ) - Real.exp s := by
    have e : Real.exp (s + δ) = Real.exp s * Real.exp δ := Real.exp_add s δ
    have h3s : 3 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.exp_pos s).le,
      mul_nonneg (sub_nonneg.2 h3s) hδ0]
  calc (s + δ) ^ 2 * Real.exp (s + δ - Real.exp (s + δ))
      ≤ s ^ 2 * Real.exp δ * Real.exp (s + δ - Real.exp (s + δ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = s ^ 2 * (Real.exp δ * Real.exp (s + δ - Real.exp (s + δ))) := by ring
    _ = s ^ 2 * Real.exp (δ + (s + δ - Real.exp (s + δ))) := by rw [← Real.exp_add]
    _ ≤ s ^ 2 * Real.exp (s - Real.exp s) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        apply Real.exp_le_exp.2
        linarith

theorem fflatDeriv_monotoneOn : MonotoneOn fflatDeriv (Ioo 0 (1 / 2)) := by
  intro a ha b hb hab
  rw [fflatDeriv_eq, fflatDeriv_eq]
  have hb2 : 2 ≤ b⁻¹ := by
    rw [← one_div, le_div_iff₀ hb.1]; linarith [hb.2]
  exact fflatDeriv_key hb2 (inv_anti₀ ha.1 hab)

/-- `f` is convex on `[0, 1/2]` (Lemma 4.1(1)). -/
theorem fflat_convexOn : ConvexOn ℝ (Icc 0 (1 / 2)) fflat := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 (1 / 2)) fflat_continuous.continuousOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_fflat hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hasDerivAt_fflat ha.1).deriv, (hasDerivAt_fflat hb.1).deriv]
    exact fflatDeriv_monotoneOn ha hb hab

/-- Super-flatness: `f(u) ≤ exp(-exp m)` for `u ≤ 1/m`. -/
theorem fflat_le_exp {u m : ℝ} (hm : 0 < m) (hu : u ≤ 1 / m) :
    fflat u ≤ Real.exp (-Real.exp m) := by
  calc fflat u ≤ fflat (1 / m) := fflat_monotone hu
    _ = Real.exp (-Real.exp m) := by rw [fflat_of_pos (by positivity), one_div, inv_inv]

theorem superflat_gap {k : ℝ} (hk : 1 ≤ k) :
    2 * Real.exp (-Real.exp (2 * k)) < Real.exp (-Real.exp k) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx : k + 1 ≤ Real.exp k := Real.add_one_le_exp k
  have h2k : Real.exp (2 * k) = Real.exp k * Real.exp k := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * Real.exp (-Real.exp (2 * k)) ≤ Real.exp 1 * Real.exp (-Real.exp (2 * k)) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (1 - Real.exp (2 * k)) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ < Real.exp (-Real.exp k) := by
        apply Real.exp_lt_exp.2
        rw [h2k]
        nlinarith

/-! ### Confocal-ellipse functions -/

/-- `s(w) = (|w - a| + |w - b|)/2 - c`. -/
def sfoc (a b : ℂ) (c : ℝ) (w : ℂ) : ℝ := (‖w - a‖ + ‖w - b‖) / 2 - c

theorem sfoc_continuous (a b : ℂ) (c : ℝ) : Continuous (sfoc a b c) := by
  unfold sfoc; fun_prop

theorem sfoc_nonneg {a b : ℂ} {c : ℝ} (h : 2 * c ≤ ‖a - b‖) (w : ℂ) : 0 ≤ sfoc a b c w := by
  unfold sfoc
  have h1 := norm_sub_le (w - b) (w - a)
  rw [sub_sub_sub_cancel_left] at h1
  linarith

theorem sfoc_combo {a b : ℂ} {c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (w w' : ℂ) : sfoc a b c (s • w + t • w') ≤ s * sfoc a b c w + t * sfoc a b c w' := by
  unfold sfoc
  have h1 := norm_combo_sub_le hs ht hst w w' a
  have h2 := norm_combo_sub_le hs ht hst w w' b
  have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith

theorem sfoc_midpoint (a b : ℂ) (c : ℝ) (w v : ℂ) :
    2 * sfoc a b c w ≤ sfoc a b c (w + v) + sfoc a b c (w - v) := by
  unfold sfoc
  have key : ∀ p : ℂ, 2 * ‖w - p‖ ≤ ‖w + v - p‖ + ‖w - v - p‖ := by
    intro p
    have h := norm_add_le (w + v - p) (w - v - p)
    have e : w + v - p + (w - v - p) = (2 : ℝ) • (w - p) := by rw [two_smul]; ring
    rwa [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  linarith [key a, key b]

/-- Strict midpoint convexity of `s` in the direction `i(w - a)` orthogonal to `w - a`. -/
theorem sfoc_midpoint_strict (a b : ℂ) (c : ℝ) {w : ℂ} (hw : w ≠ a) {σ : ℝ} (hσ : σ ≠ 0) :
    2 * sfoc a b c w < sfoc a b c (w + σ * (Complex.I * (w - a))) +
      sfoc a b c (w - σ * (Complex.I * (w - a))) := by
  unfold sfoc
  have hwa : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have hn : ∀ τ : ℝ, τ ≠ 0 → 1 < ‖(1 : ℂ) + τ * Complex.I‖ := by
    intro τ hτ
    have hsq : ‖(1 : ℂ) + τ * Complex.I‖ ^ 2 = 1 + τ ^ 2 := by
      rw [cnorm_sq]; simp
    have hτ2 : 0 < τ ^ 2 := by positivity
    nlinarith [norm_nonneg ((1 : ℂ) + τ * Complex.I)]
  have e1 : w + σ * (Complex.I * (w - a)) - a = (w - a) * (1 + (σ : ℂ) * Complex.I) := by ring
  have e2 : w - σ * (Complex.I * (w - a)) - a = (w - a) * (1 + ((-σ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have h1 : ‖w - a‖ < ‖w + σ * (Complex.I * (w - a)) - a‖ := by
    rw [e1, norm_mul]
    nlinarith [hn σ hσ]
  have h2 : ‖w - a‖ < ‖w - σ * (Complex.I * (w - a)) - a‖ := by
    rw [e2, norm_mul]
    nlinarith [hn (-σ) (neg_ne_zero.2 hσ)]
  have hb : 2 * ‖w - b‖ ≤ ‖w + σ * (Complex.I * (w - a)) - b‖ +
      ‖w - σ * (Complex.I * (w - a)) - b‖ := by
    have h := norm_add_le (w + σ * (Complex.I * (w - a)) - b) (w - σ * (Complex.I * (w - a)) - b)
    have e : w + σ * (Complex.I * (w - a)) - b + (w - σ * (Complex.I * (w - a)) - b) =
        (2 : ℝ) • (w - b) := by rw [two_smul]; ring
    rwa [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  linarith

theorem sfoc_le_of_norm_le {a b m w : ℂ} {c R : ℝ} (hw : ‖w - m‖ ≤ R) :
    sfoc a b c w ≤ R + (‖m - a‖ + ‖m - b‖) / 2 - c := by
  unfold sfoc
  have h1 := norm_add_le (w - m) (m - a)
  have h2 := norm_add_le (w - m) (m - b)
  rw [sub_add_sub_cancel] at h1 h2
  linarith

theorem norm_sub_real_le (w : ℂ) (x : ℝ) : ‖w - (x : ℂ)‖ ≤ |w.re - x| + |w.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (w - (x : ℂ))
  rwa [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h

theorem norm_sub_imag_le (z : ℂ) (y : ℝ) :
    ‖z - (y : ℂ) * Complex.I‖ ≤ |z.re| + |z.im - y| := by
  have h := Complex.norm_le_abs_re_add_abs_im (z - (y : ℂ) * Complex.I)
  have e1 : (z - (y : ℂ) * Complex.I).re = z.re := by simp
  have e2 : (z - (y : ℂ) * Complex.I).im = z.im - y := by simp
  rwa [e1, e2] at h

/-- `‖a + b i‖ ≤ |a| + κ b²` when `2κ|a| ≥ 1`. -/
theorem norm_le_quad_re {a b κ : ℝ} (hκ : 0 ≤ κ) (ha : 1 ≤ 2 * κ * |a|) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + κ * b ^ 2 := by
  apply cnorm_le_of_sq (add_nonneg (abs_nonneg a) (mul_nonneg hκ (sq_nonneg b)))
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, mul_one,
    add_zero, zero_add]
  nlinarith [sq_abs a, mul_le_mul_of_nonneg_right ha (sq_nonneg b), sq_nonneg (κ * b ^ 2),
    abs_nonneg a]

/-- `‖a + b i‖ ≤ |b| + κ a²` when `2κ|b| ≥ 1`. -/
theorem norm_le_quad_im {a b κ : ℝ} (hκ : 0 ≤ κ) (hb : 1 ≤ 2 * κ * |b|) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |b| + κ * a ^ 2 := by
  apply cnorm_le_of_sq (add_nonneg (abs_nonneg b) (mul_nonneg hκ (sq_nonneg a)))
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, mul_one,
    add_zero, zero_add]
  nlinarith [sq_abs b, mul_le_mul_of_nonneg_right hb (sq_nonneg a), sq_nonneg (κ * a ^ 2),
    abs_nonneg b]

/-! ### Theorem B: a bounded convex domain without boundary analytic discs -/

def focA1 : ℂ := ((-1 / 4 : ℝ) : ℂ)

def focB1 : ℂ := ((5 / 4 : ℝ) : ℂ)

def focA2 : ℂ := ((3 / 4 : ℝ) : ℂ) * Complex.I

def focB2 : ℂ := ((-3 / 4 : ℝ) : ℂ) * Complex.I

/-- `s₁`, vanishing exactly on `I₁ = [-1/4, 5/4]`. -/
def s1 (w : ℂ) : ℝ := sfoc focA1 focB1 (3 / 4) w

/-- `s₂`, vanishing exactly on `i I₂ = [-3i/4, 3i/4]`. -/
def s2 (z : ℂ) : ℝ := sfoc focA2 focB2 (3 / 4) z

def phi1 (w : ℂ) : ℝ := fflat (s1 w / 4)

def phi2 (z : ℂ) : ℝ := fflat (s2 z / 4)

def half : ℂ := ((1 / 2 : ℝ) : ℂ)

def gB0 (x : ℂ × ℂ) : ℝ := ‖x.1 - half‖ ^ 2 + ‖x.2 - half‖ ^ 2 - 1

def gB1 (x : ℂ × ℂ) : ℝ := phi1 x.2 - x.1.re

def gB2 (x : ℂ × ℂ) : ℝ := x.2.re + phi2 x.1 - 1

/-- `Ω = {(z, w) ∈ B : Re z > φ₁(w), Re w < 1 - φ₂(z)}`. -/
def OmegaB : Set (ℂ × ℂ) := {x | gB0 x < 0 ∧ gB1 x < 0 ∧ gB2 x < 0}

theorem mem_omegaB {x : ℂ × ℂ} : x ∈ OmegaB ↔ gB0 x < 0 ∧ gB1 x < 0 ∧ gB2 x < 0 := Iff.rfl

theorem focDist1 : 2 * (3 / 4) ≤ ‖focA1 - focB1‖ := by
  rw [focA1, focB1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; norm_num

theorem focDist2 : 2 * (3 / 4) ≤ ‖focA2 - focB2‖ := by
  rw [focA2, focB2, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem s1_nonneg (w : ℂ) : 0 ≤ s1 w := sfoc_nonneg focDist1 w

theorem s2_nonneg (z : ℂ) : 0 ≤ s2 z := sfoc_nonneg focDist2 z

theorem s1_le_abs_im {w : ℂ} (h1 : -1 / 4 ≤ w.re) (h2 : w.re ≤ 5 / 4) : s1 w ≤ |w.im| := by
  have e1 := norm_sub_real_le w (-1 / 4)
  have e2 := norm_sub_real_le w (5 / 4)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ w.re - -1 / 4 by linarith)] at e1
  rw [abs_of_nonpos (show w.re - 5 / 4 ≤ 0 by linarith)] at e2
  unfold s1 sfoc focA1 focB1
  linarith

theorem s2_le_abs_re {z : ℂ} (h1 : -3 / 4 ≤ z.im) (h2 : z.im ≤ 3 / 4) : s2 z ≤ |z.re| := by
  have e1 := norm_sub_imag_le z (3 / 4)
  have e2 := norm_sub_imag_le z (-3 / 4)
  rw [abs_of_nonpos (show z.im - 3 / 4 ≤ 0 by linarith)] at e1
  rw [abs_of_nonneg (show (0 : ℝ) ≤ z.im - -3 / 4 by linarith)] at e2
  unfold s2 sfoc focA2 focB2
  linarith

theorem s1_eq_zero {w : ℂ} (him : w.im = 0) (h1 : -1 / 4 ≤ w.re) (h2 : w.re ≤ 5 / 4) :
    s1 w = 0 :=
  le_antisymm (by simpa [him] using s1_le_abs_im h1 h2) (s1_nonneg w)

theorem s2_eq_zero {z : ℂ} (hre : z.re = 0) (h1 : -3 / 4 ≤ z.im) (h2 : z.im ≤ 3 / 4) :
    s2 z = 0 :=
  le_antisymm (by simpa [hre] using s2_le_abs_re h1 h2) (s2_nonneg z)

theorem phi_le_quarter {s : ℝ} (hs : 0 ≤ s) : fflat (s / 4) ≤ s / 4 :=
  fflat_le_self (by positivity)

theorem s1_le_two {w : ℂ} (hw : ‖w - half‖ ≤ 1) : s1 w ≤ 2 := by
  have h := sfoc_le_of_norm_le (a := focA1) (b := focB1) (c := 3 / 4) hw
  have ha : ‖half - focA1‖ = 3 / 4 := by
    rw [half, focA1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hb : ‖half - focB1‖ = 3 / 4 := by
    rw [half, focB1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; norm_num
  unfold s1
  rw [ha, hb] at h
  linarith

theorem s2_le_two {z : ℂ} (hz : ‖z - half‖ ≤ 1) : s2 z ≤ 2 := by
  have h := sfoc_le_of_norm_le (a := focA2) (b := focB2) (c := 3 / 4) hz
  have ha : ‖half - focA2‖ ≤ 1 := by
    apply cnorm_le_of_sq zero_le_one; norm_num [half, focA2]
  have hb : ‖half - focB2‖ ≤ 1 := by
    apply cnorm_le_of_sq zero_le_one; norm_num [half, focB2]
  unfold s2
  linarith

theorem region_of_gB0 {x : ℂ × ℂ} (h : gB0 x ≤ 0) : s1 x.2 ≤ 2 ∧ s2 x.1 ≤ 2 := by
  unfold gB0 at h
  have n1 : ‖x.1 - half‖ ≤ 1 := by
    nlinarith [norm_nonneg (x.1 - half), sq_nonneg ‖x.2 - half‖]
  have n2 : ‖x.2 - half‖ ≤ 1 := by
    nlinarith [norm_nonneg (x.2 - half), sq_nonneg ‖x.1 - half‖]
  exact ⟨s1_le_two n2, s2_le_two n1⟩

theorem phi1_continuous : Continuous phi1 :=
  fflat_continuous.comp ((sfoc_continuous _ _ _).div_const 4)

theorem phi2_continuous : Continuous phi2 :=
  fflat_continuous.comp ((sfoc_continuous _ _ _).div_const 4)

theorem gB0_continuous : Continuous gB0 := by
  unfold gB0; fun_prop

theorem gB1_continuous : Continuous gB1 :=
  (phi1_continuous.comp continuous_snd).sub (Complex.continuous_re.comp continuous_fst)

theorem gB2_continuous : Continuous gB2 :=
  ((Complex.continuous_re.comp continuous_snd).add (phi2_continuous.comp continuous_fst)).sub
    continuous_const

theorem omegaB_isOpen : IsOpen OmegaB :=
  (isOpen_lt gB0_continuous continuous_const).inter
    ((isOpen_lt gB1_continuous continuous_const).inter (isOpen_lt gB2_continuous continuous_const))

theorem closure_omegaB_le {x : ℂ × ℂ} (hx : x ∈ closure OmegaB) :
    gB0 x ≤ 0 ∧ gB1 x ≤ 0 ∧ gB2 x ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact closure_lt_subset_le gB0_continuous continuous_const
      (closure_mono (fun y hy => (mem_omegaB.1 hy).1) hx)
  · exact closure_lt_subset_le gB1_continuous continuous_const
      (closure_mono (fun y hy => (mem_omegaB.1 hy).2.1) hx)
  · exact closure_lt_subset_le gB2_continuous continuous_const
      (closure_mono (fun y hy => (mem_omegaB.1 hy).2.2) hx)

theorem omegaB_isBounded : Bornology.IsBounded OmegaB := by
  refine (isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 2)).subset fun x hx => ?_
  have h0 := (mem_omegaB.1 hx).1
  unfold gB0 at h0
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  have n1 : ‖x.1 - half‖ ≤ 1 := by
    nlinarith [norm_nonneg (x.1 - half), sq_nonneg ‖x.2 - half‖]
  have n2 : ‖x.2 - half‖ ≤ 1 := by
    nlinarith [norm_nonneg (x.2 - half), sq_nonneg ‖x.1 - half‖]
  have hh : ‖half‖ ≤ 1 := by
    rw [half, Complex.norm_real, Real.norm_eq_abs]; norm_num [abs_le]
  constructor
  · calc ‖x.1‖ = ‖(x.1 - half) + half‖ := by rw [sub_add_cancel]
      _ ≤ ‖x.1 - half‖ + ‖half‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  · calc ‖x.2‖ = ‖(x.2 - half) + half‖ := by rw [sub_add_cancel]
      _ ≤ ‖x.2 - half‖ + ‖half‖ := norm_add_le _ _
      _ ≤ 2 := by linarith

theorem omegaB_nonempty : (half, half) ∈ OmegaB := by
  have hs1 : s1 half = 0 := s1_eq_zero (by simp [half]) (by norm_num [half]) (by norm_num [half])
  have hs2 : s2 half ≤ 1 / 2 := by
    have h := s2_le_abs_re (z := half) (by norm_num [half]) (by norm_num [half])
    have e : |half.re| = 1 / 2 := by norm_num [half]
    linarith
  have hp2 : phi2 half ≤ 1 / 8 := by
    have := phi_le_quarter (s2_nonneg half)
    unfold phi2; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [gB0]
  · unfold gB1 phi1
    rw [hs1, zero_div, fflat_of_nonpos le_rfl]
    norm_num [half]
  · unfold gB2
    have e : half.re = 1 / 2 := by norm_num [half]
    simp only at e ⊢
    rw [e]
    linarith

theorem fflat_sfoc_combo {a b : ℂ} {c : ℝ} (hab : 2 * c ≤ ‖a - b‖) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) {w w' : ℂ} (hw : sfoc a b c w ≤ 2)
    (hw' : sfoc a b c w' ≤ 2) :
    fflat (sfoc a b c (s • w + t • w') / 4) ≤
      s * fflat (sfoc a b c w / 4) + t * fflat (sfoc a b c w' / 4) := by
  have h1 := sfoc_combo (a := a) (b := b) (c := c) hs ht hst w w'
  have hA : sfoc a b c w / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [sfoc_nonneg hab w], by linarith⟩
  have hB : sfoc a b c w' / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [sfoc_nonneg hab w'], by linarith⟩
  have hconv := fflat_convexOn.2 hA hB hs ht hst
  simp only [smul_eq_mul] at hconv
  calc fflat (sfoc a b c (s • w + t • w') / 4)
      ≤ fflat (s * (sfoc a b c w / 4) + t * (sfoc a b c w' / 4)) := by
        apply fflat_monotone; linarith
    _ ≤ _ := hconv

/-- Theorem B(1): `Ω` is convex. -/
theorem omegaB_convex : Convex ℝ OmegaB := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx0, hx1, hx2⟩ := mem_omegaB.1 hx
  obtain ⟨hy0, hy1, hy2⟩ := mem_omegaB.1 hy
  have bx := region_of_gB0 hx0.le
  have bY := region_of_gB0 hy0.le
  have e1 : (s • x + t • y).1 = s • x.1 + t • y.1 := by simp
  have e2 : (s • x + t • y).2 = s • x.2 + t • y.2 := by simp
  have r1 : (s • x.1 + t • y.1).re = s * x.1.re + t * y.1.re := by simp
  have r2 : (s • x.2 + t • y.2).re = s * x.2.re + t * y.2.re := by simp
  rw [mem_omegaB]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := norm_sq_combo_le hs ht hst x.1 y.1 half
    have h2 := norm_sq_combo_le hs ht hst x.2 y.2 half
    unfold gB0 at hx0 hy0 ⊢
    rw [e1, e2]
    nlinarith [combo_lt hs ht hst hx0 hy0]
  · have h : phi1 (s • x.2 + t • y.2) ≤ s * phi1 x.2 + t * phi1 y.2 :=
      fflat_sfoc_combo focDist1 hs ht hst bx.1 bY.1
    unfold gB1 at hx1 hy1 ⊢
    rw [e1, e2, r1]
    nlinarith [combo_lt hs ht hst hx1 hy1]
  · have h : phi2 (s • x.1 + t • y.1) ≤ s * phi2 x.1 + t * phi2 y.1 :=
      fflat_sfoc_combo focDist2 hs ht hst bx.2 bY.2
    unfold gB2 at hx2 hy2 ⊢
    rw [e1, e2, r2]
    nlinarith [combo_lt hs ht hst hx2 hy2]

theorem omegaB_mem_near_segment {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 100) :
    ((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I, ((1 - t - δ : ℝ) : ℂ)) ∈ OmegaB := by
  have hzre : ((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I).re = δ := by simp
  have hzim : ((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I).im = t - 1 / 2 := by simp
  have hs1 : s1 ((1 - t - δ : ℝ) : ℂ) = 0 :=
    s1_eq_zero (by simp) (by simp; linarith) (by simp; linarith)
  have hs2 := s2_le_abs_re (z := (δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I)
    (by rw [hzim]; linarith) (by rw [hzim]; linarith)
  rw [hzre, abs_of_pos hδ0] at hs2
  have hp2 := phi_le_quarter (s2_nonneg ((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I))
  rw [mem_omegaB]
  refine ⟨?_, ?_, ?_⟩
  · unfold gB0
    rw [cnorm_sq, cnorm_sq]
    simp [half]
    nlinarith
  · unfold gB1 phi1
    simp only
    rw [hs1, zero_div, fflat_of_nonpos le_rfl, hzre]
    linarith
  · unfold gB2 phi2
    simp only [Complex.ofReal_re]
    linarith

/-- `[p, q] ⊆ ∂Ω` (Step 3 of Theorem B). -/
theorem omegaB_segment_frontier (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • pointP + (1 - t) • pointQ ∈ frontier OmegaB := by
  obtain ⟨ht0, ht1⟩ := ht
  rw [seg_eq, omegaB_isOpen.frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ0 : 0 < min (ε / 2) (1 / 100) := lt_min (by linarith) (by norm_num)
    have hδ1 : min (ε / 2) (1 / 100) ≤ ε / 2 := min_le_left _ _
    have hδ2 : min (ε / 2) (1 / 100) ≤ 1 / 100 := min_le_right _ _
    set δ := min (ε / 2) (1 / 100)
    refine ⟨((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I, ((1 - t - δ : ℝ) : ℂ)),
      omegaB_mem_near_segment ht0 ht1 hδ0 hδ2, ?_⟩
    have d1 : dist (((t - 1 / 2 : ℝ) : ℂ) * Complex.I)
        ((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I) = δ := by
      rw [Complex.dist_eq, show ((t - 1 / 2 : ℝ) : ℂ) * Complex.I -
          ((δ : ℂ) + ((t - 1 / 2 : ℝ) : ℂ) * Complex.I) = ((-δ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
    have d2 : dist (((1 - t : ℝ) : ℂ)) (((1 - t - δ : ℝ) : ℂ)) = δ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show (1 - t) - (1 - t - δ) = δ by ring, abs_of_pos hδ0]
    rw [Prod.dist_eq, d1, d2, max_self]
    linarith
  · have h1 := (mem_omegaB.1 h).2.1
    unfold gB1 phi1 at h1
    have hs1 : s1 ((1 - t : ℝ) : ℂ) = 0 :=
      s1_eq_zero (by simp) (by simp; linarith) (by simp; linarith)
    simp only at h1
    rw [hs1, zero_div, fflat_of_nonpos le_rfl] at h1
    simp at h1

/-- The point `(1/100 + i/2, i/100)` of `ℂ(p - q) + q` lies in `Ω`. -/
theorem omegaB_witness : pointQ + (1 - Complex.I / 100) • (pointP - pointQ) ∈ OmegaB := by
  set x := pointQ + (1 - Complex.I / 100) • (pointP - pointQ) with hx
  have a1 : x.1.re = 1 / 100 := by rw [hx]; norm_num [pointP, pointQ]
  have a2 : x.1.im = 1 / 2 := by rw [hx]; norm_num [pointP, pointQ]
  have a3 : x.2.re = 0 := by rw [hx]; norm_num [pointP, pointQ]
  have a4 : x.2.im = 1 / 100 := by rw [hx]; norm_num [pointP, pointQ]
  have hs1 := s1_le_abs_im (w := x.2) (by rw [a3]; norm_num) (by rw [a3]; norm_num)
  have hs2 := s2_le_abs_re (z := x.1) (by rw [a2]; norm_num) (by rw [a2]; norm_num)
  rw [a4] at hs1
  rw [a1] at hs2
  have hp1 := phi_le_quarter (s1_nonneg x.2)
  have hp2 := phi_le_quarter (s2_nonneg x.1)
  rw [mem_omegaB]
  refine ⟨?_, ?_, ?_⟩
  · unfold gB0
    rw [cnorm_sq, cnorm_sq]
    simp only [Complex.sub_re, Complex.sub_im, half, Complex.ofReal_re, Complex.ofReal_im]
    rw [a1, a2, a3, a4]
    norm_num
  · unfold gB1 phi1
    rw [a1]
    norm_num at hs1
    linarith
  · unfold gB2 phi2
    rw [a3]
    norm_num at hs2
    linarith

/-- Theorem B(4): both alternatives of Conjecture 3.5 fail for `p = (i/2, 0)`, `q = (-i/2, 1)`
in `Ω`. -/
theorem not_conj35_omegaB : ¬ Conj35Alternatives OmegaB pointP pointQ :=
  not_conj35Alternatives omegaB_isOpen omegaB_segment_frontier omegaB_witness

/-! #### Step 4: the product of rectangles inside `Ω` -/

theorem s1_le_quad {u v : ℝ} (hu1 : -1 / 20 ≤ u) (hu2 : u ≤ 1) :
    s1 ((u : ℂ) + (v : ℂ) * Complex.I) ≤ 5 / 2 * v ^ 2 := by
  have e1 : (u : ℂ) + (v : ℂ) * Complex.I - focA1 = ((u + 1 / 4 : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
    rw [focA1]; push_cast; ring
  have e2 : (u : ℂ) + (v : ℂ) * Complex.I - focB1 = ((u - 5 / 4 : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
    rw [focB1]; push_cast; ring
  have n1 := norm_le_quad_re (a := u + 1 / 4) (b := v) (κ := 5 / 2) (by norm_num)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have n2 := norm_le_quad_re (a := u - 5 / 4) (b := v) (κ := 5 / 2) (by norm_num)
    (by rw [abs_of_neg (by linarith)]; linarith)
  rw [abs_of_pos (by linarith)] at n1
  rw [abs_of_neg (by linarith)] at n2
  unfold s1 sfoc
  rw [e1, e2]
  linarith

theorem s2_le_quad {x y : ℝ} (hy : |y| ≤ 11 / 20) :
    s2 ((x : ℂ) + (y : ℂ) * Complex.I) ≤ 5 / 2 * x ^ 2 := by
  have hy' := abs_le.1 hy
  have e1 : (x : ℂ) + (y : ℂ) * Complex.I - focA2 = (x : ℂ) + ((y - 3 / 4 : ℝ) : ℂ) * Complex.I := by
    rw [focA2]; push_cast; ring
  have e2 : (x : ℂ) + (y : ℂ) * Complex.I - focB2 = (x : ℂ) + ((y + 3 / 4 : ℝ) : ℂ) * Complex.I := by
    rw [focB2]; push_cast; ring
  have n1 := norm_le_quad_im (a := x) (b := y - 3 / 4) (κ := 5 / 2) (by norm_num)
    (by rw [abs_of_neg (by linarith)]; linarith)
  have n2 := norm_le_quad_im (a := x) (b := y + 3 / 4) (κ := 5 / 2) (by norm_num)
    (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_of_neg (by linarith)] at n1
  rw [abs_of_pos (by linarith)] at n2
  unfold s2 sfoc
  rw [e1, e2]
  linarith

theorem re_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

theorem norm_sq_sub_half (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I - half‖ ^ 2 = (x - 1 / 2) ^ 2 + y ^ 2 := by
  rw [cnorm_sq]
  simp only [half, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  ring

theorem inv_sqrt_facts {k : ℝ} (hk : 200 ≤ k) :
    0 < 1 / Real.sqrt (2 * k) ∧ 1 / Real.sqrt (2 * k) ≤ 1 / 20 ∧
      (1 / Real.sqrt (2 * k)) ^ 2 = 1 / (2 * k) := by
  have hsq20 : (20 : ℝ) ≤ Real.sqrt (2 * k) := by
    rw [show (20 : ℝ) = Real.sqrt (20 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le (by norm_num) hsq20, ?_⟩
  rw [div_pow, Real.sq_sqrt (by linarith), one_pow]

/-- Step 4: `R_k^{(1)} × R_k^{(2)} ⊆ Ω` for `k ≥ 200`, with `η = (2k)^{-1/2}`,
`ε_k = exp(-exp k)`. -/
theorem omegaB_rect_subset {k η x y u v : ℝ} (hk : 200 ≤ k) (hη : η = 1 / Real.sqrt (2 * k))
    (hx1 : Real.exp (-Real.exp k) / 2 < x) (hx2 : x < η) (hy : |y| < 1 / 2 + η)
    (hu1 : -η < u) (hu2 : u < 1 - Real.exp (-Real.exp k) / 2) (hv : |v| < η) :
    ((x : ℂ) + (y : ℂ) * Complex.I, (u : ℂ) + (v : ℂ) * Complex.I) ∈ OmegaB := by
  obtain ⟨hη0, hη20, hη2⟩ := inv_sqrt_facts hk
  rw [← hη] at hη0 hη20 hη2
  have hA : 0 < 1 / (2 * k) := one_div_pos.2 (by linarith)
  have hgap := superflat_gap (k := k) (by linarith)
  have hε0 : 0 < Real.exp (-Real.exp k) := Real.exp_pos _
  have hyb := abs_lt.1 hy
  have hvb := abs_lt.1 hv
  have hy' : |y| ≤ 11 / 20 := by linarith
  have hq1 : s1 ((u : ℂ) + (v : ℂ) * Complex.I) / 4 ≤ 1 / (2 * k) := by
    have h := s1_le_quad (u := u) (v := v) (by linarith) (by linarith)
    have hv2 : v ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [hη2] at hv2
    linarith
  have hq2 : s2 ((x : ℂ) + (y : ℂ) * Complex.I) / 4 ≤ 1 / (2 * k) := by
    have h := s2_le_quad (x := x) hy'
    have hx2' : x ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [hη2] at hx2'
    linarith
  have hf1 := fflat_le_exp (by linarith : (0 : ℝ) < 2 * k) hq1
  have hf2 := fflat_le_exp (by linarith : (0 : ℝ) < 2 * k) hq2
  rw [mem_omegaB]
  refine ⟨?_, ?_, ?_⟩
  · show ‖(x : ℂ) + (y : ℂ) * Complex.I - half‖ ^ 2 +
        ‖(u : ℂ) + (v : ℂ) * Complex.I - half‖ ^ 2 - 1 < 0
    rw [norm_sq_sub_half, norm_sq_sub_half]
    have b1 : (x - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have b2 : y ^ 2 ≤ (11 / 20) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have b3 : (u - 1 / 2) ^ 2 ≤ (11 / 20) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have b4 : v ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · show phi1 ((u : ℂ) + (v : ℂ) * Complex.I) - ((x : ℂ) + (y : ℂ) * Complex.I).re < 0
    rw [re_add_mul_I]
    unfold phi1
    linarith
  · show ((u : ℂ) + (v : ℂ) * Complex.I).re + phi2 ((x : ℂ) + (y : ℂ) * Complex.I) - 1 < 0
    rw [re_add_mul_I]
    unfold phi2
    linarith

/-! #### Steps 5–6: the Kobayashi distance gap -/

/-- First disc-chain ratio: `(r + d)/(r - d) ≤ 1/ε` for `r = (η - ε)/2`, `d = η/2 - ε`. -/
theorem discChain_ratio_first {η ε : ℝ} (hε : 0 < ε) (hη : 2 * η ≤ 1) :
    ((η - ε) / 2 + (η / 2 - ε)) / ((η - ε) / 2 - (η / 2 - ε)) ≤ 1 / ε := by
  have e : (η - ε) / 2 - (η / 2 - ε) = ε / 2 := by ring
  rw [e, div_le_div_iff₀ (by linarith) hε]
  nlinarith

/-- Second disc-chain ratio: `(r + d)/(r - d) ≤ 1/ε` for `r = η - ε/2`, `d = η - ε`. -/
theorem discChain_ratio_second {η ε : ℝ} (hε : 0 < ε) (hη : 4 * η ≤ 1) :
    ((η - ε / 2) + (η - ε)) / ((η - ε / 2) - (η - ε)) ≤ 1 / ε := by
  have e : (η - ε / 2) - (η - ε) = ε / 2 := by ring
  rw [e, div_le_div_iff₀ (by linarith) hε]
  nlinarith

theorem half_log_inv_eps (k : ℝ) :
    1 / 2 * Real.log (1 / Real.exp (-Real.exp k)) = 1 / 2 * Real.exp k := by
  rw [one_div (Real.exp _), ← Real.exp_neg, neg_neg, Real.log_exp]

theorem half_log_div_eps {α : ℝ} (hα : 0 < α) (k : ℝ) :
    1 / 2 * Real.log (α / Real.exp (-Real.exp k)) = 1 / 2 * Real.exp k + 1 / 2 * Real.log α := by
  rw [Real.log_div hα.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem omegaB_gap (C : ℝ) : ∃ k0 : ℝ, ∀ k ≥ k0,
    1 / 2 * Real.exp k + 3 * Real.sqrt (2 * k) < Real.exp k + C := by
  refine ⟨25 + |C|, fun k hk => ?_⟩
  have hC := abs_nonneg C
  have hk1 : 25 ≤ k := by linarith
  have hexp : k ^ 2 / 2 ≤ Real.exp k := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ k)]
  have hsq : Real.sqrt (2 * k) ≤ 2 * k := by
    calc Real.sqrt (2 * k) ≤ Real.sqrt ((2 * k) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * k := Real.sqrt_sq (by linarith)
  have h1 : (1 + |C|) * k ≤ (k - 24) * k := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : (1 + |C|) * 25 ≤ (1 + |C|) * k := mul_le_mul_of_nonneg_left hk1 (by linarith)
  have h3 := neg_abs_le C
  nlinarith

/-- Step 6: the upper bound `½e^k + 3√(2k)` for `k_Ω(z_k, w_k)` is eventually smaller than the
sum `½ log(α/ε_k) + ½ log(β/ε_k)` of the lower bounds for `k_Ω(z_k, x) + k_Ω(x, w_k)`, `x ∈ K`;
so no geodesic from `z_k` to `w_k` meets `K`. -/
theorem omegaB_geodesic_gap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ k0 : ℝ, ∀ k ≥ k0, 1 / 2 * Real.exp k + 3 * Real.sqrt (2 * k) <
      1 / 2 * Real.log (α / Real.exp (-Real.exp k)) +
        1 / 2 * Real.log (β / Real.exp (-Real.exp k)) := by
  obtain ⟨k0, hk0⟩ := omegaB_gap (1 / 2 * Real.log α + 1 / 2 * Real.log β)
  refine ⟨k0, fun k hk => ?_⟩
  rw [half_log_div_eps hα, half_log_div_eps hβ]
  have := hk0 k hk
  linarith

/-! #### No nonconstant holomorphic discs in `∂Ω` -/

theorem eq_zero_of_re_mul_eq_zero {β : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ τ : ℂ, ‖τ‖ < ε → (τ * β).re = 0) : β = 0 := by
  set s : ℝ := ε / (2 * (‖β‖ + 1)) with hs_def
  have hs : 0 < s := by positivity
  have hsβ : s * ‖β‖ < ε := by
    have h1 : s * (‖β‖ + 1) = ε / 2 := by rw [hs_def]; field_simp
    nlinarith
  have hτ : ‖(s : ℂ) * (starRingEnd ℂ) β‖ < ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_conj]
    exact hsβ
  have h1 := h _ hτ
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im] at h1
  have h2 : s * Complex.normSq β = 0 := by
    rw [Complex.normSq_apply]; linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hs.ne'
  · exact Complex.normSq_eq_zero.1 h3

theorem fflat_sfoc_midpoint {a b : ℂ} {c : ℝ} (hab : 2 * c ≤ ‖a - b‖) {w v : ℂ}
    (hA : sfoc a b c (w + v) ≤ 2) (hB : sfoc a b c (w - v) ≤ 2) :
    2 * fflat (sfoc a b c w / 4) ≤
      fflat (sfoc a b c (w + v) / 4) + fflat (sfoc a b c (w - v) / 4) := by
  have hm := sfoc_midpoint a b c w v
  have hA' : sfoc a b c (w + v) / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [sfoc_nonneg hab (w + v)], by linarith⟩
  have hB' : sfoc a b c (w - v) / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [sfoc_nonneg hab (w - v)], by linarith⟩
  have hconv := fflat_convexOn.2 hA' hB' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmono : fflat (sfoc a b c w / 4) ≤
      fflat (1 / 2 * (sfoc a b c (w + v) / 4) + 1 / 2 * (sfoc a b c (w - v) / 4)) := by
    apply fflat_monotone; linarith
  linarith

/-- A real-affine function of `ζ` cannot agree with `f(s(w₀ + ζδ)/4)` near `0` (`δ ≠ 0`). -/
theorem no_affine_flat_piece {a b : ℂ} {c : ℝ} (hab : 2 * c ≤ ‖a - b‖) {w0 δ α β : ℂ}
    (hδ : δ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ ζ : ℂ, ‖ζ‖ < ε → sfoc a b c (w0 + ζ * δ) ≤ 2)
    (heq : ∀ ζ : ℂ, ‖ζ‖ < ε → fflat (sfoc a b c (w0 + ζ * δ) / 4) = (α + ζ * β).re) :
    False := by
  obtain ⟨ζ0, hζ0, hne⟩ : ∃ ζ0 : ℂ, ‖ζ0‖ < ε / 2 ∧ w0 + ζ0 * δ ≠ a := by
    by_cases h : w0 = a
    · refine ⟨((ε / 4 : ℝ) : ℂ), ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      · rw [h]
        intro h'
        have h0 : ((ε / 4 : ℝ) : ℂ) * δ = 0 := by linear_combination h'
        rcases mul_eq_zero.1 h0 with h1 | h1
        · have := Complex.ofReal_eq_zero.1 h1; linarith
        · exact hδ h1
    · exact ⟨0, by rw [norm_zero]; linarith, by rwa [zero_mul, add_zero]⟩
  set w := w0 + ζ0 * δ with hw
  set e := Complex.I * (w - a) with he
  set M := ‖e / δ‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  set σ : ℝ := ε / (4 * M) with hσ_def
  have hσ : 0 < σ := by positivity
  set τ : ℂ := (σ : ℂ) * (e / δ) with hτ_def
  have hτ : ‖τ‖ < ε / 2 := by
    have h1 : σ * M = ε / 4 := by rw [hσ_def]; field_simp
    have h2 : ‖τ‖ = σ * ‖e / δ‖ := by
      rw [hτ_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    rw [h2]
    nlinarith
  have hτδ : τ * δ = (σ : ℂ) * e := by
    rw [hτ_def]; field_simp
  have h0 : ‖ζ0‖ < ε := by linarith
  have hp : ‖ζ0 + τ‖ < ε := (norm_add_le _ _).trans_lt (by linarith)
  have hm : ‖ζ0 - τ‖ < ε := (norm_sub_le _ _).trans_lt (by linarith)
  have wp : w0 + (ζ0 + τ) * δ = w + (σ : ℂ) * e := by rw [hw, ← hτδ]; ring
  have wm : w0 + (ζ0 - τ) * δ = w - (σ : ℂ) * e := by rw [hw, ← hτδ]; ring
  have E0 := heq ζ0 h0
  have Ep := heq (ζ0 + τ) hp
  have Em := heq (ζ0 - τ) hm
  have Rp := hreg (ζ0 + τ) hp
  have Rm := hreg (ζ0 - τ) hm
  rw [wp] at Ep Rp
  rw [wm] at Em Rm
  have hlin : (α + (ζ0 + τ) * β).re + (α + (ζ0 - τ) * β).re = 2 * (α + ζ0 * β).re := by
    simp only [Complex.add_re, add_mul, sub_mul, Complex.sub_re]; ring
  -- strict convexity at `w` in the direction `e`
  have hS := sfoc_midpoint_strict a b c hne hσ.ne'
  rw [← he] at hS
  have hC0 := sfoc_nonneg hab w
  have hA0 := sfoc_nonneg hab (w + (σ : ℂ) * e)
  have hB0 := sfoc_nonneg hab (w - (σ : ℂ) * e)
  have hA' : sfoc a b c (w + (σ : ℂ) * e) / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith, by linarith⟩
  have hB' : sfoc a b c (w - (σ : ℂ) * e) / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith, by linarith⟩
  have hconv := fflat_convexOn.2 hA' hB' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hlt : fflat (sfoc a b c w / 4) <
      fflat (1 / 2 * (sfoc a b c (w + (σ : ℂ) * e) / 4) +
        1 / 2 * (sfoc a b c (w - (σ : ℂ) * e) / 4)) := by
    apply fflat_strictMonoOn
    · show (0 : ℝ) ≤ sfoc a b c w / 4
      linarith
    · show (0 : ℝ) ≤ 1 / 2 * (sfoc a b c (w + (σ : ℂ) * e) / 4) +
        1 / 2 * (sfoc a b c (w - (σ : ℂ) * e) / 4)
      linarith
    · linarith
  linarith

/-- No nonconstant affine disc `τ ↦ x₀ + τ d` lies in `∂Ω`. -/
theorem omegaB_no_affine_boundary_disc {x0 d : ℂ × ℂ} (hd : d ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ τ : ℂ, ‖τ‖ < ε → x0 + τ • d ∈ frontier OmegaB) : False := by
  have hcl : ∀ τ : ℂ, ‖τ‖ < ε →
      gB0 (x0 + τ • d) ≤ 0 ∧ gB1 (x0 + τ • d) ≤ 0 ∧ gB2 (x0 + τ • d) ≤ 0 :=
    fun τ hτ => closure_omegaB_le (frontier_subset_closure (h τ hτ))
  have hneg : ∀ τ : ℂ, ‖τ‖ < ε → ‖-τ‖ < ε := fun τ hτ => by rwa [norm_neg]
  have hsub : ∀ τ : ℂ, x0 + (-τ) • d = x0 - τ • d := fun τ => by rw [neg_smul, ← sub_eq_add_neg]
  have hfst : ∀ τ : ℂ, (x0 + τ • d).1 = x0.1 + τ * d.1 := fun τ => by simp
  have hsnd : ∀ τ : ℂ, (x0 + τ • d).2 = x0.2 + τ * d.2 := fun τ => by simp
  have hfst' : ∀ τ : ℂ, (x0 - τ • d).1 = x0.1 - τ * d.1 := fun τ => by simp
  have hsnd' : ∀ τ : ℂ, (x0 - τ • d).2 = x0.2 - τ * d.2 := fun τ => by simp
  have h00 : ‖(0 : ℂ)‖ < ε := by rwa [norm_zero]
  have hx0 := h 0 h00
  rw [zero_smul, add_zero] at hx0
  have hx0' : x0 ∈ closure OmegaB \ OmegaB := by rwa [← omegaB_isOpen.frontier_eq]
  obtain ⟨c0, c1, c2⟩ := closure_omegaB_le hx0'.1
  have key : gB0 x0 = 0 ∨ gB1 x0 = 0 ∨ gB2 x0 = 0 := by
    by_contra hne
    push Not at hne
    exact hx0'.2 (mem_omegaB.2 ⟨lt_of_le_of_ne c0 hne.1, lt_of_le_of_ne c1 hne.2.1,
      lt_of_le_of_ne c2 hne.2.2⟩)
  -- regions along the disc
  have hreg : ∀ τ : ℂ, ‖τ‖ < ε → s1 (x0.2 + τ * d.2) ≤ 2 ∧ s2 (x0.1 + τ * d.1) ≤ 2 := by
    intro τ hτ
    have := region_of_gB0 (hcl τ hτ).1
    rwa [hfst, hsnd] at this
  have hregm : ∀ τ : ℂ, ‖τ‖ < ε → s1 (x0.2 - τ * d.2) ≤ 2 ∧ s2 (x0.1 - τ * d.1) ≤ 2 := by
    intro τ hτ
    have := region_of_gB0 (hcl (-τ) (hneg τ hτ)).1
    rwa [hsub, hfst', hsnd'] at this
  rcases key with k0 | k1 | k2
  · -- the sphere
    set τ : ℂ := ((ε / 2 : ℝ) : ℂ) with hτ_def
    have hτ : ‖τ‖ < ε := by
      rw [hτ_def, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have hτ0 : τ ≠ 0 := by
      rw [hτ_def]; exact_mod_cast (by positivity : (ε / 2 : ℝ) ≠ 0)
    have hp := (hcl τ hτ).1
    have hm := (hcl (-τ) (hneg τ hτ)).1
    rw [hsub] at hm
    have hmid : gB0 (x0 + τ • d) + gB0 (x0 - τ • d) =
        2 * gB0 x0 + 2 * (‖τ * d.1‖ ^ 2 + ‖τ * d.2‖ ^ 2) := by
      unfold gB0
      rw [hfst, hsnd, hfst', hsnd']
      simp only [cnorm_sq, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
      ring
    have hpos : 0 < ‖τ * d.1‖ ^ 2 + ‖τ * d.2‖ ^ 2 := by
      by_cases h1 : d.1 = 0
      · have h2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext h1 h2)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (pow_pos (norm_pos_iff.2 (mul_ne_zero hτ0 h2)) 2)
      · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 (mul_ne_zero hτ0 h1)) 2)
          (sq_nonneg _)
    linarith
  · -- the face `Re z = φ₁(w)`
    have hzero : ∀ τ : ℂ, ‖τ‖ < ε → gB1 (x0 + τ • d) = 0 := by
      intro τ hτ
      have hp := (hcl τ hτ).2.1
      have hm := (hcl (-τ) (hneg τ hτ)).2.1
      rw [hsub] at hm
      have hmid := fflat_sfoc_midpoint focDist1 (w := x0.2) (v := τ * d.2)
        (hreg τ hτ).1 (hregm τ hτ).1
      unfold gB1 at hp hm k1 ⊢
      rw [hfst, hsnd] at hp ⊢
      rw [hfst', hsnd'] at hm
      unfold phi1 at hp hm k1 ⊢
      simp only [Complex.add_re, Complex.sub_re, s1] at hp hm k1 ⊢
      linarith
    have heq : ∀ τ : ℂ, ‖τ‖ < ε → fflat (s1 (x0.2 + τ * d.2) / 4) = (x0.1 + τ * d.1).re := by
      intro τ hτ
      have := hzero τ hτ
      unfold gB1 phi1 at this
      rw [hfst, hsnd] at this
      linarith
    by_cases hd2 : d.2 = 0
    · have hd1 : d.1 = 0 := by
        apply eq_zero_of_re_mul_eq_zero hε
        intro τ hτ
        have h1 := heq τ hτ
        have h2 := heq 0 h00
        rw [hd2, mul_zero, add_zero] at h1 h2
        rw [zero_mul, add_zero] at h2
        rw [Complex.add_re] at h1
        linarith
      exact hd (Prod.ext hd1 hd2)
    · exact no_affine_flat_piece focDist1 hd2 hε (fun τ hτ => (hreg τ hτ).1) heq
  · -- the face `Re w = 1 - φ₂(z)`
    have hzero : ∀ τ : ℂ, ‖τ‖ < ε → gB2 (x0 + τ • d) = 0 := by
      intro τ hτ
      have hp := (hcl τ hτ).2.2
      have hm := (hcl (-τ) (hneg τ hτ)).2.2
      rw [hsub] at hm
      have hmid := fflat_sfoc_midpoint focDist2 (w := x0.1) (v := τ * d.1)
        (hreg τ hτ).2 (hregm τ hτ).2
      unfold gB2 at hp hm k2 ⊢
      rw [hfst, hsnd] at hp ⊢
      rw [hfst', hsnd'] at hm
      unfold phi2 at hp hm k2 ⊢
      simp only [Complex.add_re, Complex.sub_re, s2] at hp hm k2 ⊢
      linarith
    have heq : ∀ τ : ℂ, ‖τ‖ < ε →
        fflat (s2 (x0.1 + τ * d.1) / 4) = ((1 - x0.2) + τ * (-d.2)).re := by
      intro τ hτ
      have := hzero τ hτ
      unfold gB2 phi2 at this
      rw [hfst, hsnd] at this
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, mul_neg, Complex.neg_re] at this ⊢
      linarith
    by_cases hd1 : d.1 = 0
    · have hd2 : d.2 = 0 := by
        apply eq_zero_of_re_mul_eq_zero hε
        intro τ hτ
        have h1 := heq τ hτ
        have h2 := heq 0 h00
        rw [hd1, mul_zero, add_zero] at h1 h2
        rw [zero_mul, add_zero] at h2
        simp only [Complex.add_re, mul_neg, Complex.neg_re] at h1
        linarith
      exact hd (Prod.ext hd1 hd2)
    · exact no_affine_flat_piece focDist2 hd1 hε (fun τ hτ => (hreg τ hτ).2) heq

/-- For an open convex `Ω ⊆ ℂ²`, a nonconstant holomorphic disc in `∂Ω` produces a nonconstant
affine disc `τ ↦ h(0) + τ d` in `∂Ω`: a supporting complex hyperplane `{L = L(h 0)}` contains
`h(𝔻)` by the open mapping theorem, and `h(𝔻)` is open in that complex line. -/
theorem exists_affine_boundary_disc {Ω : Set (ℂ × ℂ)} (hΩc : Convex ℝ Ω) (hΩo : IsOpen Ω)
    {h : ℂ → ℂ × ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hmap : MapsTo h (ball 0 1) (frontier Ω)) {ζ1 : ℂ} (hζ1 : ζ1 ∈ ball (0 : ℂ) 1)
    (hne : h ζ1 ≠ h 0) :
    ∃ d : ℂ × ℂ, d ≠ 0 ∧ ∃ ε > 0, ∀ τ : ℂ, ‖τ‖ < ε → h 0 + τ • d ∈ frontier Ω := by
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpre : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have hx0 := hmap h0mem
  rw [hΩo.frontier_eq] at hx0
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) hΩc hΩo hx0.2
  simp only [RCLike.re_to_complex] at hf
  have hcl : ∀ y ∈ closure Ω, (f y).re ≤ (f (h 0)).re := by
    intro y hy
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le (Complex.continuous_re.comp f.continuous) continuous_const) hy
  -- `F = f ∘ h` is constant
  have hF : DifferentiableOn ℂ (fun ζ => f (h ζ)) (ball 0 1) :=
    f.differentiable.comp_differentiableOn hh
  have hFconst : ∀ ζ ∈ ball (0 : ℂ) 1, f (h ζ) = f (h 0) := by
    rcases (hF.analyticOnNhd isOpen_ball).is_constant_or_isOpen hpre with ⟨w, hw⟩ | hopen
    · intro ζ hζ; exact (hw ζ hζ).trans (hw 0 h0mem).symm
    · exfalso
      have himg := hopen _ subset_rfl isOpen_ball
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 himg (f (h 0)) ⟨0, h0mem, rfl⟩
      have hmem : f (h 0) + ((ρ / 2 : ℝ) : ℂ) ∈ ball (f (h 0)) ρ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      obtain ⟨ζ, hζ, hζeq⟩ := hball hmem
      have h1 := hcl (h ζ) (frontier_subset_closure (hmap hζ))
      have h2 : (f (h ζ)).re = (f (h 0)).re + ρ / 2 := by
        simp only at hζeq
        rw [hζeq, Complex.add_re, Complex.ofReal_re]
      linarith
  -- coordinates of the functional
  set α := f (1, 0) with hα
  set β := f (0, 1) with hβ
  have hfcoord : ∀ x : ℂ × ℂ, f x = x.1 * α + x.2 * β := by
    intro x
    have e : x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ : Ω.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, closure_empty] at hx0
      exact hx0.1
    have := hf a ha
    rw [hfcoord, hfcoord, hcon.1, hcon.2] at this
    simp at this
  have hrel : ∀ ζ ∈ ball (0 : ℂ) 1, ((h ζ).1 - (h 0).1) * α + ((h ζ).2 - (h 0).2) * β = 0 := by
    intro ζ hζ
    have := hFconst ζ hζ
    rw [hfcoord, hfcoord] at this
    linear_combination this
  -- write `h` along the complex line `{L = L(h 0)}`
  obtain ⟨d, hd, φ, hφd, hφ0, hφh⟩ : ∃ d : ℂ × ℂ, d ≠ 0 ∧ ∃ φ : ℂ → ℂ,
      DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = 0 ∧ ∀ ζ ∈ ball (0 : ℂ) 1, h ζ = h 0 + φ ζ • d := by
    rcases hαβ with hα0 | hβ0
    · refine ⟨(-β, α), fun hz => hα0 (congrArg Prod.snd hz), fun ζ => ((h ζ).2 - (h 0).2) / α,
        ((hh.snd).sub_const _).div_const _, by simp, fun ζ hζ => ?_⟩
      have hr := hrel ζ hζ
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        linear_combination hr
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring
    · by_cases hα0 : α = 0
      · refine ⟨(-β, α), fun hz => hβ0 (neg_eq_zero.1 (congrArg Prod.fst hz)),
          fun ζ => -((h ζ).1 - (h 0).1) / β, ((hh.fst).sub_const _).neg.div_const _, by simp,
          fun ζ hζ => ?_⟩
        have hr := hrel ζ hζ
        rw [hα0, mul_zero, zero_add] at hr
        have h2 : (h ζ).2 = (h 0).2 := by
          rcases mul_eq_zero.1 hr with h3 | h3
          · exact sub_eq_zero.1 h3
          · exact absurd h3 hβ0
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hα0, mul_zero, add_zero]
          exact h2
      · refine ⟨(-β, α), fun hz => hα0 (congrArg Prod.snd hz), fun ζ => ((h ζ).2 - (h 0).2) / α,
          ((hh.snd).sub_const _).div_const _, by simp, fun ζ hζ => ?_⟩
        have hr := hrel ζ hζ
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp
          linear_combination hr
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp
          ring
  -- `φ` is nonconstant, hence open
  have hφne : φ ζ1 ≠ 0 := by
    intro hz
    apply hne
    rw [hφh ζ1 hζ1, hz, zero_smul, add_zero]
  rcases (hφd.analyticOnNhd isOpen_ball).is_constant_or_isOpen hpre with ⟨w, hw⟩ | hopen
  · exact absurd ((hw ζ1 hζ1).trans ((hw 0 h0mem).symm.trans hφ0)) hφne
  · have himg := hopen _ subset_rfl isOpen_ball
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 himg 0 ⟨0, h0mem, hφ0⟩
    refine ⟨d, hd, ε, hε, fun τ hτ => ?_⟩
    obtain ⟨ζ, hζ, hζeq⟩ := hball (mem_ball_zero_iff.2 hτ)
    have := hmap hζ
    rw [hφh ζ hζ, hζeq] at this
    exact this

/-- Theorem B(2): every holomorphic map `𝔻 → ∂Ω` is constant. -/
theorem omegaB_no_boundary_discs {h : ℂ → ℂ × ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hmap : MapsTo h (ball 0 1) (frontier OmegaB)) : ∀ ζ ∈ ball (0 : ℂ) 1, h ζ = h 0 := by
  intro ζ hζ
  by_contra hne
  obtain ⟨d, hd, ε, hε, hdisc⟩ :=
    exists_affine_boundary_disc omegaB_convex omegaB_isOpen hh hmap hζ hne
  exact omegaB_no_affine_boundary_disc hd hε hdisc

/-! ### Conjecture 3.11 -/

section KobayashiRoyden

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Schwarz lemma: a holomorphic `f : 𝔻 → Ω ⊆ B̄(z, D)` with `f 0 = z`, `f'(0) = λ v` has
`λ‖v‖ ≤ D`, i.e. `κ_Ω(z; v) ≥ ‖v‖/D`. -/
theorem kobayashiRoyden_lower {Ω : Set E} {z v : E} {D lam : ℝ} (hΩ : Ω ⊆ closedBall z D)
    (hlam : 0 < lam) {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmap : MapsTo f (ball 0 1) Ω) (h0 : f 0 = z) (hder : deriv f 0 = (lam : ℂ) • v) :
    lam * ‖v‖ ≤ D := by
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball hf
    (by rw [h0]; exact hmap.mono_right hΩ) one_pos
  rwa [hder, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le, div_one] at h

/-- An admissible disc for `κ_Ω(z; v)`: `f : 𝔻 → Ω` holomorphic, `f 0 = z`, `f'(0) = λ v`. -/
def AdmissibleDisc (Ω : Set E) (z v : E) (lam : ℝ) : Prop :=
  0 < lam ∧ ∃ f : ℂ → E, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) Ω ∧
    f 0 = z ∧ deriv f 0 = (lam : ℂ) • v

/-- `κ_Ω(z; v) ≤ 1`, the unit-speed condition. -/
def KRMetricLeOne (Ω : Set E) (z v : E) : Prop :=
  ∀ ε > 0, ∃ lam : ℝ, AdmissibleDisc Ω z v lam ∧ 1 / lam ≤ 1 + ε

theorem norm_le_of_KRMetricLeOne {Ω : Set E} {z v : E} {D : ℝ} (hD : 0 < D)
    (hΩ : Ω ⊆ closedBall z D) (h : KRMetricLeOne Ω z v) : ‖v‖ ≤ D := by
  by_contra hcon
  push Not at hcon
  set ε := (‖v‖ - D) / (2 * D) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨lam, ⟨hlam, f, hf, hmap, h0, hder⟩, hle⟩ := h ε hε
  have h1 := kobayashiRoyden_lower hΩ hlam hf hmap h0 hder
  rw [div_le_iff₀ hlam] at hle
  have h2 : ε * D = (‖v‖ - D) / 2 := by
    rw [hε_def, div_mul_eq_mul_div, mul_div_mul_right _ _ hD.ne']
  nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg v),
    mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + ε)]

/-- Theorem C.1: a curve of Kobayashi speed `≤ 1` in a domain of diameter `≤ D` is
`D`-Lipschitz for the Euclidean parameter. -/
theorem unit_speed_lipschitz {Ω : Set E} {D : ℝ} (hD : 0 < D)
    (hΩ : ∀ z ∈ Ω, Ω ⊆ closedBall z D) {γ γ' : ℝ → E} {a b : ℝ}
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ (γ' s) (Icc a b) s)
    (hin : ∀ s ∈ Ico a b, γ s ∈ Ω) (hspeed : ∀ s ∈ Ico a b, KRMetricLeOne Ω (γ s) (γ' s)) :
    ∀ t ∈ Icc a b, ‖γ t - γ a‖ ≤ D * (t - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' hγ fun s hs =>
    norm_le_of_KRMetricLeOne hD (hΩ _ (hin s hs)) (hspeed s hs)

end KobayashiRoyden

/-- The Kobayashi–Royden metric of `𝔻` on real points and tangent vectors. -/
def kappaDisc (x v : ℝ) : ℝ := |v| / (1 - x ^ 2)

theorem bidisc_ray_speed_first (s : ℝ) :
    kappaDisc (Real.tanh s) (1 / Real.cosh s ^ 2) = 1 := by
  have hc2 : 0 < Real.cosh s ^ 2 := pow_pos (Real.cosh_pos s) 2
  have h1 : 1 - Real.tanh s ^ 2 = 1 / Real.cosh s ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff hc2.ne', sub_mul,
      div_mul_cancel₀ _ hc2.ne', Real.cosh_sq]
    ring
  unfold kappaDisc
  rw [h1, abs_of_pos (one_div_pos.2 hc2), div_self (one_div_pos.2 hc2).ne']

theorem bidisc_ray_speed_second (s : ℝ) :
    kappaDisc (Real.sin s / 2) (Real.cos s / 2) ≤ 2 / 3 := by
  unfold kappaDisc
  have hs := Real.sin_sq_add_cos_sq s
  have hpos : 0 < 1 - (Real.sin s / 2) ^ 2 := by nlinarith [sq_nonneg (Real.cos s)]
  rw [div_le_div_iff₀ hpos (by norm_num), abs_div, abs_two]
  nlinarith [sq_abs (Real.cos s), abs_nonneg (Real.cos s), sq_nonneg (|Real.cos s| - 3 / 2)]

/-- The second coordinate `sin s / 2` of the bidisc geodesic ray has no limit, so the ray does
not land. -/
theorem bidisc_ray_not_tendsto : ¬ ∃ L : ℝ, Tendsto (fun s => Real.sin s / 2) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hseq : ∀ c : ℝ, 0 ≤ c → Tendsto (fun n : ℕ => c + n * (2 * Real.pi)) atTop atTop := by
    intro c hc
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ) / 2) atTop (𝓝 L) :=
    Tendsto.congr (fun n => by
      simp only [Function.comp_apply]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two])
      (hL.comp (hseq (Real.pi / 2) (by positivity)))
  have h2 : Tendsto (fun _ : ℕ => (-1 : ℝ) / 2) atTop (𝓝 L) :=
    Tendsto.congr (fun n => by
      simp only [Function.comp_apply]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two])
      (hL.comp (hseq (Real.pi / 2 + Real.pi) (by positivity)))
  have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith

/-! #### The compactified uniform structure `d_tanh` and `(UC∞)` -/

theorem tanh_eq_exp (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hx := Real.exp_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2, Real.exp_neg]
  field_simp
  ring

theorem tanh_sub_ge {s t M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    4 * (t - s) / (Real.exp (2 * M) + 1) ^ 2 ≤ Real.tanh t - Real.tanh s := by
  rw [tanh_eq_exp, tanh_eq_exp]
  have hA : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith)
  have hAB : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
  have hBC : Real.exp (2 * t) ≤ Real.exp (2 * M) := Real.exp_le_exp.2 (by linarith)
  have hBA : Real.exp (2 * s) * (2 * (t - s)) ≤ Real.exp (2 * t) - Real.exp (2 * s) := by
    have e : Real.exp (2 * t) = Real.exp (2 * s) * Real.exp (2 * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith [Real.add_one_le_exp (2 * (t - s)), Real.exp_pos (2 * s)]
  have hA1 : Real.exp (2 * s) + 1 ≠ 0 := by positivity
  have hB1 : Real.exp (2 * t) + 1 ≠ 0 := by positivity
  have key : (1 - 2 / (Real.exp (2 * t) + 1)) - (1 - 2 / (Real.exp (2 * s) + 1)) =
      2 * (Real.exp (2 * t) - Real.exp (2 * s)) /
        ((Real.exp (2 * s) + 1) * (Real.exp (2 * t) + 1)) := by
    field_simp; ring
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (Real.exp (2 * s) + 1) * (Real.exp (2 * t) + 1) ≤ (Real.exp (2 * M) + 1) ^ 2 := by
    nlinarith
  have h2 : 2 * (t - s) ≤ Real.exp (2 * t) - Real.exp (2 * s) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * (t - s)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.exp (2 * M) + 1))]

theorem tanh_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Real.tanh s ≤ Real.tanh t := by
  have h := tanh_sub_ge hs hst le_rfl
  have h0 : 0 ≤ 4 * (t - s) / (Real.exp (2 * t) + 1) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem one_sub_tanh_lt {δ : ℝ} (hδ : 0 < δ) : ∃ T : ℝ, 0 ≤ T ∧ 1 - Real.tanh T < δ := by
  refine ⟨1 / δ, by positivity, ?_⟩
  rw [tanh_eq_exp, sub_sub_cancel]
  have h := Real.add_one_le_exp (2 * (1 / δ))
  have hpos : 0 < Real.exp (2 * (1 / δ)) + 1 := by positivity
  rw [div_lt_iff₀ hpos]
  have e : δ * (2 * (1 / δ)) = 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hδ.le]

section UniformCauchy

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*}

/-- `(UC∞)`: the family `g i : I i → E` is uniformly Cauchy at `+∞`. -/
def UCinfty (I : ι → Set ℝ) (g : ι → ℝ → E) : Prop :=
  ∀ ε > 0, ∃ T : ℝ, ∀ i, ∀ s ∈ I i, ∀ t ∈ I i, T ≤ s → T ≤ t → ‖g i s - g i t‖ < ε

/-- Uniform equicontinuity for `d_tanh(s, t) = |tanh s - tanh t|`. -/
def TanhEquicontinuous (I : ι → Set ℝ) (g : ι → ℝ → E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ i, ∀ s ∈ I i, ∀ t ∈ I i,
    |Real.tanh s - Real.tanh t| < δ → ‖g i s - g i t‖ < ε

theorem uCinfty_of_tanhEquicontinuous {I : ι → Set ℝ} {g : ι → ℝ → E}
    (h : TanhEquicontinuous I g) : UCinfty I g := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  obtain ⟨T, hT0, hT⟩ := one_sub_tanh_lt hδ
  refine ⟨T, fun i s hs t ht hTs hTt => hδ' i s hs t ht ?_⟩
  have h1 := tanh_mono hT0 hTs
  have h2 := tanh_mono hT0 hTt
  have h3 := Real.tanh_lt_one s
  have h4 := Real.tanh_lt_one t
  rw [abs_lt]
  constructor <;> linarith

/-- Proposition C.2(1): for a uniformly `D`-Lipschitz family on subsets of `[0, ∞)`, `(UC∞)`
implies `d_tanh`-uniform equicontinuity. -/
theorem tanhEquicontinuous_of_uCinfty {I : ι → Set ℝ} {g : ι → ℝ → E} {D : ℝ} (hD : 0 < D)
    (hI : ∀ i, I i ⊆ Ici 0) (hlip : ∀ i, ∀ s ∈ I i, ∀ t ∈ I i, ‖g i s - g i t‖ ≤ D * |s - t|)
    (h : UCinfty I g) : TanhEquicontinuous I g := by
  intro ε hε
  obtain ⟨T0, hT0⟩ := h ε hε
  obtain ⟨T, hT0T, hT⟩ : ∃ T : ℝ, T0 ≤ T ∧ 0 ≤ T := ⟨max T0 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 / (Real.exp (2 * (T + 1)) + 1) ^ 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hstep : c ≤ Real.tanh (T + 1) - Real.tanh T := by
    have := tanh_sub_ge hT (by linarith : T ≤ T + 1) le_rfl
    rwa [show T + 1 - T = 1 by ring, mul_one, ← hc] at this
  have main : ∀ i, ∀ s ∈ I i, ∀ t ∈ I i, s ≤ t →
      Real.tanh t - Real.tanh s < min c (c * ε / D) → ‖g i s - g i t‖ < ε := by
    intro i s hs t ht hst hlt
    have hs0 : 0 ≤ s := hI i hs
    by_cases hsT : T ≤ s
    · exact hT0 i s hs t ht (hT0T.trans hsT) (hT0T.trans (hsT.trans hst))
    · push Not at hsT
      have htT : t < T + 1 := by
        by_contra hge
        push Not at hge
        have h1 := tanh_mono (by linarith) hge
        have h2 := tanh_mono hs0 hsT.le
        have h3 := min_le_left c (c * ε / D)
        linarith
      have hslope : c * (t - s) ≤ Real.tanh t - Real.tanh s := by
        have := tanh_sub_ge hs0 hst htT.le
        rw [hc]
        calc 4 / (Real.exp (2 * (T + 1)) + 1) ^ 2 * (t - s)
            = 4 * (t - s) / (Real.exp (2 * (T + 1)) + 1) ^ 2 := by ring
          _ ≤ _ := this
      have h1 : c * (t - s) < c * (ε / D) := by
        have := min_le_right c (c * ε / D)
        have e : c * ε / D = c * (ε / D) := mul_div_assoc _ _ _
        linarith
      have h2 : t - s < ε / D := lt_of_mul_lt_mul_left h1 hcpos.le
      have h3 := hlip i s hs t ht
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h3
      calc ‖g i s - g i t‖ ≤ D * (t - s) := h3
        _ < D * (ε / D) := mul_lt_mul_of_pos_left h2 hD
        _ = ε := by rw [mul_comm, div_mul_cancel₀ ε hD.ne']
  refine ⟨min c (c * ε / D), lt_min hcpos (by positivity), fun i s hs t ht hlt => ?_⟩
  rcases le_total s t with hst | hts
  · exact main i s hs t ht hst (lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hlt)
  · rw [norm_sub_rev]
    exact main i t ht s hs hts (lt_of_le_of_lt (le_abs_self _) hlt)

end UniformCauchy

/-! #### The smooth test domain `Ω_sm` of Proposition C.3 -/

def ftilde (u : ℝ) : ℝ := Real.exp (Real.exp 4) * fflat u

def s0 (w : ℂ) : ℝ := sfoc 1 (-1) 1 w

def OmegaSm : Set (ℂ × ℂ) :=
  {x | ‖x.1 + 1‖ ^ 2 + ftilde (s0 x.2 / 4) < 1 ∧ s0 x.2 / 4 < 1 / 4}

theorem focDist0 : 2 * 1 ≤ ‖(1 : ℂ) - (-1)‖ := by
  rw [show (1 : ℂ) - (-1) = ((2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num

theorem ftilde_quarter : ftilde (1 / 4) = 1 := by
  rw [ftilde, fflat_of_pos (by norm_num), show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero]

theorem omegaSm_isOpen : IsOpen OmegaSm := by
  have hs : Continuous fun x : ℂ × ℂ => s0 x.2 / 4 :=
    ((sfoc_continuous _ _ _).comp continuous_snd).div_const 4
  have hf : Continuous fun x : ℂ × ℂ => ‖x.1 + 1‖ ^ 2 + ftilde (s0 x.2 / 4) :=
    (by fun_prop : Continuous fun x : ℂ × ℂ => ‖x.1 + 1‖ ^ 2).add
      (continuous_const.mul (fflat_continuous.comp hs))
  exact (isOpen_lt hf continuous_const).inter (isOpen_lt hs continuous_const)

theorem omegaSm_isBounded : Bornology.IsBounded OmegaSm := by
  refine (isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 2)).subset fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have hft : 0 ≤ ftilde (s0 x.2 / 4) :=
    mul_nonneg (Real.exp_pos _).le (fflat_nonneg _)
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  constructor
  · have n1 : ‖x.1 + 1‖ ≤ 1 := by nlinarith [norm_nonneg (x.1 + 1)]
    calc ‖x.1‖ = ‖(x.1 + 1) + (-1)‖ := by ring_nf
      _ ≤ ‖x.1 + 1‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_neg, norm_one]; linarith
  · have h3 : ‖x.2 - 1‖ + ‖x.2 - -1‖ < 4 := by unfold s0 sfoc at h2; linarith
    have h4 := norm_add_le (x.2 - 1) (x.2 - -1)
    have e : x.2 - 1 + (x.2 - -1) = (2 : ℝ) • x.2 := by rw [two_smul]; ring
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h4
    linarith

theorem omegaSm_convex : Convex ℝ OmegaSm := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have e1 : (s • x + t • y).1 = s • x.1 + t • y.1 := by simp
  have e2 : (s • x + t • y).2 = s • x.2 + t • y.2 := by simp
  have hc := sfoc_combo (a := 1) (b := -1) (c := 1) hs ht hst x.2 y.2
  have hfx : sfoc 1 (-1) 1 x.2 ≤ 2 := by unfold s0 at hx2; linarith
  have hfy : sfoc 1 (-1) 1 y.2 ≤ 2 := by unfold s0 at hy2; linarith
  have hf := fflat_sfoc_combo focDist0 hs ht hst hfx hfy
  have hn := norm_sq_combo_le hs ht hst x.1 y.1 (-1)
  simp only [sub_neg_eq_add] at hn
  have hK : 0 < Real.exp (Real.exp 4) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · show ‖(s • x + t • y).1 + 1‖ ^ 2 + ftilde (s0 (s • x + t • y).2 / 4) < 1
    rw [e1, e2]
    unfold ftilde s0 at hx1 hy1 ⊢
    have hf' := mul_le_mul_of_nonneg_left hf hK.le
    nlinarith [combo_lt hs ht hst hx1 hy1]
  · show s0 (s • x + t • y).2 / 4 < 1 / 4
    rw [e2]
    unfold s0 at hx2 hy2 ⊢
    nlinarith [combo_lt hs ht hst hx2 hy2]

theorem s0_le_quad {x y : ℝ} (hx : |x| ≤ 3 / 4) :
    s0 ((x : ℂ) + (y : ℂ) * Complex.I) ≤ 2 * y ^ 2 := by
  have hx' := abs_le.1 hx
  have e1 : (x : ℂ) + (y : ℂ) * Complex.I - 1 = ((x - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (x : ℂ) + (y : ℂ) * Complex.I - -1 = ((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    push_cast; ring
  have n1 := norm_le_quad_re (a := x - 1) (b := y) (κ := 2) (by norm_num)
    (by rw [abs_of_neg (by linarith)]; linarith)
  have n2 := norm_le_quad_re (a := x + 1) (b := y) (κ := 2) (by norm_num)
    (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_of_neg (by linarith)] at n1
  rw [abs_of_pos (by linarith)] at n2
  unfold s0 sfoc
  rw [e1, e2]
  linarith

/-- Step 2 of Proposition C.3: `{-ε_k} × ((-3/4, 3/4) + i(-η_k, η_k)) ⊆ Ω_sm` for `k ≥ 3`. -/
theorem omegaSm_slice {k x y : ℝ} (hk : 3 ≤ k) (hx : |x| ≤ 3 / 4)
    (hy : |y| < 1 / Real.sqrt (2 * k)) :
    ((((-(Real.exp (-Real.exp k)) : ℝ)) : ℂ), (x : ℂ) + (y : ℂ) * Complex.I) ∈ OmegaSm := by
  set ε := Real.exp (-Real.exp k) with hε_def
  have hk0 : 0 < k := by linarith
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := by rw [hε_def, Real.exp_lt_one_iff]; linarith [Real.exp_pos k]
  have hη2 : (1 / Real.sqrt (2 * k)) ^ 2 = 1 / (2 * k) := by
    rw [div_pow, Real.sq_sqrt (by linarith), one_pow]
  have hy2 : y ^ 2 < 1 / (2 * k) := by
    rw [← hη2]; nlinarith [sq_abs y, abs_nonneg y]
  have hq := s0_le_quad (y := y) hx
  have hs0 := sfoc_nonneg focDist0 ((x : ℂ) + (y : ℂ) * Complex.I)
  have hu : s0 ((x : ℂ) + (y : ℂ) * Complex.I) / 4 ≤ 1 / (4 * k) := by
    have h1 : 2 * y ^ 2 / 4 ≤ 1 / (4 * k) := by
      have : 1 / (4 * k) = 1 / (2 * k) / 2 := by ring
      rw [this]; linarith
    linarith
  have hf := fflat_le_exp (by linarith : (0 : ℝ) < 4 * k) hu
  have hexp : Real.exp (Real.exp 4) * Real.exp (-Real.exp (4 * k)) < ε := by
    rw [← Real.exp_add, hε_def]
    apply Real.exp_lt_exp.2
    have h1 : Real.exp (4 * k) = Real.exp (2 * k) * Real.exp (2 * k) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp 4 ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp k < Real.exp (2 * k) := Real.exp_lt_exp.2 (by linarith)
    have h4 : 2 ≤ Real.exp (2 * k) := by linarith [Real.add_one_le_exp (2 * k)]
    rw [h1]
    nlinarith
  refine ⟨?_, ?_⟩
  · have hft : ftilde (s0 ((x : ℂ) + (y : ℂ) * Complex.I) / 4) < ε := by
      unfold ftilde
      calc Real.exp (Real.exp 4) * fflat (s0 ((x : ℂ) + (y : ℂ) * Complex.I) / 4)
          ≤ Real.exp (Real.exp 4) * Real.exp (-Real.exp (4 * k)) :=
            mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
        _ < ε := hexp
    have hn : ‖((-ε : ℝ) : ℂ) + 1‖ ^ 2 = (1 - ε) ^ 2 := by
      rw [show ((-ε : ℝ) : ℂ) + 1 = ((1 - ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    show ‖((-ε : ℝ) : ℂ) + 1‖ ^ 2 + ftilde (s0 ((x : ℂ) + (y : ℂ) * Complex.I) / 4) < 1
    rw [hn]
    nlinarith
  · show s0 ((x : ℂ) + (y : ℂ) * Complex.I) / 4 < 1 / 4
    have : 1 / (4 * k) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith

/-- `artanh x = ½ log((1 + x)/(1 - x))`. -/
def artanhR (x : ℝ) : ℝ := 1 / 2 * Real.log ((1 + x) / (1 - x))

/-- `artanh(1/(1+ε)) - artanh(1-ε) = artanh(ε/2)`. -/
theorem artanhR_excess {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    artanhR (1 / (1 + ε)) - artanhR (1 - ε) = artanhR (ε / 2) := by
  have hε : ε ≠ 0 := h0.ne'
  have h1e : (1 : ℝ) + ε ≠ 0 := (by linarith : (0 : ℝ) < 1 + ε).ne'
  have h2m : (2 : ℝ) - ε ≠ 0 := (by linarith : (0 : ℝ) < 2 - ε).ne'
  have h2p : (2 : ℝ) + ε ≠ 0 := (by linarith : (0 : ℝ) < 2 + ε).ne'
  have hh : (1 : ℝ) - ε / 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - ε / 2).ne'
  have hr : 1 / (1 + ε) * (1 + ε) = 1 := one_div_mul_cancel h1e
  have hr1 : 1 / (1 + ε) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hB : 1 - 1 / (1 + ε) ≠ 0 := sub_ne_zero.2 hr1.ne'
  have e1 : (1 + 1 / (1 + ε)) / (1 - 1 / (1 + ε)) = (2 + ε) / ε := by
    rw [div_eq_div_iff hB hε]
    linear_combination 2 * hr
  have e2 : (1 + (1 - ε)) / (1 - (1 - ε)) = (2 - ε) / ε := by
    rw [show (1 : ℝ) + (1 - ε) = 2 - ε by ring, show (1 : ℝ) - (1 - ε) = ε by ring]
  have e3 : (1 + ε / 2) / (1 - ε / 2) = (2 + ε) / (2 - ε) := by
    rw [div_eq_div_iff hh h2m]
    ring
  unfold artanhR
  rw [e1, e2, e3, Real.log_div h2p hε, Real.log_div h2m hε, Real.log_div h2p h2m]
  ring

theorem artanhR_half_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : artanhR (ε / 2) ≤ ε := by
  have h2m : (2 : ℝ) - ε ≠ 0 := (by linarith : (0 : ℝ) < 2 - ε).ne'
  have hh : (1 : ℝ) - ε / 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - ε / 2).ne'
  have e3 : (1 + ε / 2) / (1 - ε / 2) = (2 + ε) / (2 - ε) := by
    rw [div_eq_div_iff hh h2m]
    ring
  unfold artanhR
  rw [e3]
  have hpos : 0 < (2 + ε) / (2 - ε) := div_pos (by linarith) (by linarith)
  have hl := Real.log_le_sub_one_of_pos hpos
  have hb : (2 + ε) / (2 - ε) - 1 ≤ 2 * ε := by
    rw [div_sub_one h2m, div_le_iff₀ (by linarith : (0 : ℝ) < 2 - ε)]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  linarith

/-- The limit jump `√((1 - tanh T)² + 1/4) ≥ 1/2` in Proposition C.3. -/
theorem jump_ge_half (T : ℝ) : 1 / 2 ≤ Real.sqrt ((1 - Real.tanh T) ^ 2 + 1 / 4) := by
  rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - Real.tanh T)])

end

end BracciOktenKobayashiHorosphere
