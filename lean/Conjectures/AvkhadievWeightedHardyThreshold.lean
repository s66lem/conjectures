import Mathlib

/-!
# Weighted `p`-Hardy constants above the critical exponent (Avkhadiev, Problem 10)

For a proper domain `Ω ⊂ ℝⁿ`, `ρ(x) = dist(x, ∂Ω)`, `p ≥ 1` and `s ∈ ℝ`, the sharp constant
`c_p(s, Ω)` is the supremum of all `c ≥ 0` with
`∫_Ω |∇u|^p ρ^{p-s} ≥ c ∫_Ω |u|^p ρ^{-s}` for every `u ∈ C₀¹(Ω)`.
Avkhadiev's Problem 10 (Anal. Math. Phys. 11 (2021), Art. 134) asks whether, for `n ≥ 3` and
`s > n`, finiteness of the maximal modulus `M₀(Ω)` of boundary-separating spherical shells
implies `c_p(s, Ω) > ((s - n)/p)^p`.

This file formalizes:

* the definitions of `c_p(s, Ω)` (`weightedHardyConst`) and of `M₀(Ω)` (`maxModulus`), with the
  one-point compactification encoded by allowing unbounded `Ω` as outer separation;
* the boundary companion lemma (Lemma 1(2)) and the inductive step of the dyadic Cantor
  construction (Lemma 2), in any real inner product space of dimension at least two;
* the arithmetic of the Frostman measure, the Riesz potential series, the Whitney summation and
  positivity of the explicit constant `c_*(n, λ)` (Theorem 1);
* the Hölder upgrade `c_p(s) ≥ (c_1(s)/p)^p` from a per-function bound;
* Avkhadiev's convex potential `Φ = |x|²/2 - ρ²/2` (convexity) and the divergence identity;
* the tangent `p`-convexity inequality, the exact `p = 2` identity, the pointwise ground-state
  identity and the quantitative excess bounds of Theorem 2 in abstract form;
* the case-split algebra, cap exclusion and integrand signs of the `p = 1` argument (Theorem 3);
* the shell distance bounds, radial test-function derivative and limit of the Rayleigh bound
  in the converse (Theorem 4), and the logical assembly of the characterization.

The Whitney decomposition, the measure-theoretic construction of the Frostman measure, the
mollification and integration-by-parts limits, the `BV` compactness and rigidity argument and
the coarea summation are proved in the accompanying paper.
-/

open Metric Set Filter Topology
open scoped ENNReal InnerProductSpace Real

namespace AvkhadievWeightedHardyThreshold

noncomputable section

/-! ### Sharp constants of abstract Rayleigh families -/

/-- The sharp constant of `N u ≥ c · D u`: the supremum of all admissible `c ≥ 0`. -/
def hardyConst {ι : Type*} (N D : ι → ℝ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∀ u, c * D u ≤ N u}

theorem hardyConst_nonneg {ι : Type*} (N D : ι → ℝ) : 0 ≤ hardyConst N D :=
  Real.sSup_nonneg fun _ hc => hc.1

theorem le_hardyConst {ι : Type*} {N D : ι → ℝ} {u₀ : ι} (hu₀ : 0 < D u₀) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, c * D u ≤ N u) : c ≤ hardyConst N D := by
  refine le_csSup ⟨N u₀ / D u₀, ?_⟩ ⟨hc, h⟩
  rintro b ⟨-, hb⟩
  rw [le_div_iff₀ hu₀]
  exact hb u₀

theorem hardyConst_mul_le {ι : Type*} {N D : ι → ℝ} (hN : ∀ u, 0 ≤ N u) (hD : ∀ u, 0 ≤ D u)
    (u : ι) : hardyConst N D * D u ≤ N u := by
  rcases (hD u).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hN u
  · have hle : hardyConst N D ≤ N u / D u := by
      refine csSup_le ⟨0, le_rfl, fun v => by rw [zero_mul]; exact hN v⟩ ?_
      rintro b ⟨-, hb⟩
      rw [le_div_iff₀ h]
      exact hb u
    rwa [le_div_iff₀ h] at hle

/-! ### The weighted Hardy constant and the maximal shell modulus -/

/-- Test functions `C₀¹(Ω)`. -/
def TestFn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  {u : EuclideanSpace ℝ (Fin n) → ℝ // ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω}

/-- The distance `ρ(x, Ω)` to the boundary. -/
def bdist {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  infDist x Ωᶜ

/-- `∫_Ω |∇u|^p ρ^{p-s}`. -/
def hardyNum {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p s : ℝ) (u : TestFn Ω) : ℝ :=
  ∫ x in Ω, ‖fderiv ℝ u.1 x‖ ^ p * bdist Ω x ^ (p - s)

/-- `∫_Ω |u|^p ρ^{-s}`. -/
def hardyDen {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p s : ℝ) (u : TestFn Ω) : ℝ :=
  ∫ x in Ω, |u.1 x| ^ p / bdist Ω x ^ s

/-- Avkhadiev's sharp constant `c_p(s, Ω)`. -/
def weightedHardyConst {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p s : ℝ) : ℝ :=
  hardyConst (hardyNum Ω p s) (hardyDen Ω p s)

theorem weightedHardyConst_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p s : ℝ) :
    0 ≤ weightedHardyConst Ω p s :=
  hardyConst_nonneg _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open spherical shell `A(x₀; r, R)`. -/
def shell (x₀ : E) (r R : ℝ) : Set E :=
  {x | r < ‖x - x₀‖ ∧ ‖x - x₀‖ < R}

/-- `A(x₀; r, R) ∈ Ann(Ω)`: the shell lies in `Ω`, is centred at a finite boundary point (so the
inner closed ball meets the boundary), and the outer region meets the boundary of `Ω` in the
one-point compactification (a finite boundary point outside `B_R(x₀)`, or `∞` when `Ω` is
unbounded). -/
def IsSeparatingShell (Ω : Set E) (x₀ : E) (r R : ℝ) : Prop :=
  x₀ ∈ frontier Ω ∧ 0 < r ∧ r < R ∧ shell x₀ r R ⊆ Ω ∧
    (((ball x₀ R)ᶜ ∩ frontier Ω).Nonempty ∨ ¬ Bornology.IsBounded Ω)

/-- The modulus `(1/2π) log(R/r)` of a shell. -/
def shellModulus (r R : ℝ) : ℝ :=
  Real.log (R / r) / (2 * π)

/-- `M₀(Ω)`: the supremum of the moduli of separating shells (`0` if there are none). -/
def maxModulus (Ω : Set E) : ℝ≥0∞ :=
  ⨆ (x₀ : E) (r : ℝ) (R : ℝ) (_ : IsSeparatingShell Ω x₀ r R), ENNReal.ofReal (shellModulus r R)

omit [InnerProductSpace ℝ E] in
theorem ratio_le_exp_of_separating {Ω : Set E} (hM : maxModulus Ω < ⊤) {x₀ : E} {r R : ℝ}
    (h : IsSeparatingShell Ω x₀ r R) : R / r ≤ Real.exp (2 * π * (maxModulus Ω).toReal) := by
  have hle : ENNReal.ofReal (shellModulus r R) ≤ maxModulus Ω :=
    le_iSup_of_le x₀ (le_iSup_of_le r (le_iSup_of_le R (le_iSup_of_le h le_rfl)))
  have h2 : shellModulus r R ≤ (maxModulus Ω).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hM.ne).1 hle
  have hpos : 0 < R / r := div_pos (h.2.1.trans h.2.2.1) h.2.1
  rw [← Real.log_le_iff_le_exp hpos]
  unfold shellModulus at h2
  rw [div_le_iff₀ (by positivity), mul_comm] at h2
  exact h2

theorem modulus_gt_of_ratio {M r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : Real.exp (2 * π * M) < R / r) : M < shellModulus r R := by
  unfold shellModulus
  rw [lt_div_iff₀ (by positivity)]
  have := (Real.lt_log_iff_exp_lt (div_pos hR hr)).2 h
  linarith

/-! ### Connectedness of shells and boundary points -/

omit [InnerProductSpace ℝ E] in
theorem frontier_meets_of_preconnected {S Ω : Set E} (hΩ : IsOpen Ω) (hS : IsPreconnected S)
    (h₁ : (S ∩ Ω).Nonempty) (h₂ : ¬ S ⊆ Ω) : (S ∩ frontier Ω).Nonempty := by
  by_contra hne
  have hcov : S ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · refine Or.inr fun hcl => hne ⟨x, hx, hcl, ?_⟩
      rwa [hΩ.interior_eq]
  have hdisj : Disjoint Ω (closure Ω)ᶜ :=
    Set.disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)
  exact h₂ (hS.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl hdisj hcov h₁)

theorem isConnected_shell (hE : 1 < Module.rank ℝ E) (x₀ : E) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) : IsConnected (shell x₀ r R) := by
  have hS : IsConnected (Ioo r R ×ˢ sphere (0 : E) 1) :=
    (isConnected_Ioo hrR).prod (isConnected_sphere hE 0 zero_le_one)
  have hcont : Continuous fun q : ℝ × E => x₀ + q.1 • q.2 := by fun_prop
  have himg : (fun q : ℝ × E => x₀ + q.1 • q.2) '' (Ioo r R ×ˢ sphere (0 : E) 1) =
      shell x₀ r R := by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have hv' : ‖v‖ = 1 := by simpa using hv
      have ht0 : 0 ≤ t := hr.trans ht.1.le
      have hn : ‖x₀ + t • v - x₀‖ = t := by
        rw [add_sub_cancel_left, norm_smul, hv', mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
      show r < ‖x₀ + t • v - x₀‖ ∧ ‖x₀ + t • v - x₀‖ < R
      rw [hn]
      exact ht
    · rintro ⟨h1, h2⟩
      have hpos : 0 < ‖x - x₀‖ := hr.trans_lt h1
      refine ⟨⟨‖x - x₀‖, ‖x - x₀‖⁻¹ • (x - x₀)⟩, ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hpos.ne']
      · simp [smul_smul, hpos.ne']
  rw [← himg]
  exact hS.image _ hcont.continuousOn

theorem ray_mem_ball {x₀ e : E} (he : ‖e‖ = 1) {r u : ℝ} (hu0 : 0 < u) (hu : u < 2 * r) :
    x₀ + u • e ∈ ball (x₀ + r • e) r := by
  rw [mem_ball, dist_eq_norm, show x₀ + u • e - (x₀ + r • e) = (u - r) • e by
    rw [sub_smul]; abel, norm_smul, he, mul_one, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- In a bounded open set, the ray leaving a boundary point through an inscribed ball meets the
boundary again at distance at least the diameter of the ball. -/
theorem far_frontier_point {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {x₀ e : E}
    (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (hball : ball (x₀ + r • e) r ⊆ Ω) :
    ∃ z ∈ frontier Ω, 2 * r ≤ ‖z - x₀‖ := by
  obtain ⟨K, hK⟩ := hb.subset_ball x₀
  have hnorm : ∀ u : ℝ, 0 ≤ u → ‖x₀ + u • e - x₀‖ = u := by
    intro u hu
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hu]
  have hcont : Continuous fun u : ℝ => x₀ + u • e := by fun_prop
  have hT : IsPreconnected ((fun u : ℝ => x₀ + u • e) '' Ici r) :=
    (isConnected_Ici.image _ hcont.continuousOn).isPreconnected
  have h1 : ((fun u : ℝ => x₀ + u • e) '' Ici r ∩ Ω).Nonempty :=
    ⟨x₀ + r • e, ⟨r, le_refl r, rfl⟩, hball (mem_ball_self hr)⟩
  have h2 : ¬ (fun u : ℝ => x₀ + u • e) '' Ici r ⊆ Ω := by
    intro hsub
    have hrK : r ≤ max r K + 1 := by linarith [le_max_left r K]
    have hmem := hK (hsub ⟨max r K + 1, hrK, rfl⟩)
    rw [mem_ball, dist_eq_norm, hnorm _ (by linarith)] at hmem
    linarith [le_max_right r K]
  obtain ⟨z, ⟨u, hu, rfl⟩, hz⟩ := frontier_meets_of_preconnected hΩ hT h1 h2
  have hu' : r ≤ u := hu
  refine ⟨x₀ + u • e, hz, ?_⟩
  rw [hnorm u (hr.le.trans hu')]
  by_contra hlt
  rw [not_le] at hlt
  have hzΩ : x₀ + u • e ∉ Ω := by
    have := hz.2
    rwa [hΩ.interior_eq] at this
  exact hzΩ (hball (ray_mem_ball he (by linarith) hlt))

/-- A connected shell that meets `Ω` but is not contained in it meets `∂Ω`. -/
theorem exists_frontier_in_shell (hE : 1 < Module.rank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h₁ : (shell x₀ a b ∩ Ω).Nonempty)
    (h₂ : ¬ shell x₀ a b ⊆ Ω) : ∃ y ∈ frontier Ω, a < ‖y - x₀‖ ∧ ‖y - x₀‖ < b := by
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ :=
    frontier_meets_of_preconnected hΩ (isConnected_shell hE x₀ ha hab).isPreconnected h₁ h₂
  exact ⟨y, hy, hy1, hy2⟩

/-- Lemma 1(2): if `x₀` is a nearest boundary point of `x`, `r = ρ(x)` and `λ > e^{2π M₀(Ω)}`,
then every scale `t ∈ (0, 2r]` carries a boundary point with `t/λ < |y - x₀| < t`. -/
theorem boundary_companion (hE : 1 < Module.rank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    (hM : maxModulus Ω < ⊤) {x x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ Ω) (hxx₀ : ‖x - x₀‖ = r) {lam t : ℝ}
    (hlam : Real.exp (2 * π * (maxModulus Ω).toReal) < lam) (ht : 0 < t) (ht2 : t ≤ 2 * r) :
    ∃ y ∈ frontier Ω, t / lam < ‖y - x₀‖ ∧ ‖y - x₀‖ < t := by
  have hlam1 : 1 < lam :=
    lt_of_le_of_lt (Real.one_le_exp (mul_nonneg (by positivity) ENNReal.toReal_nonneg)) hlam
  have hlam0 : 0 < lam := by linarith
  have he : ‖r⁻¹ • (x - x₀)‖ = 1 := by
    rw [norm_smul, hxx₀, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hx : x = x₀ + r • (r⁻¹ • (x - x₀)) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  rw [hx] at hball
  have ha : 0 < t / lam := div_pos ht hlam0
  have hat : t / lam < t := div_lt_self ht hlam1
  have h1 : (shell x₀ (t / lam) t ∩ Ω).Nonempty := by
    refine ⟨x₀ + ((t / lam + t) / 2) • (r⁻¹ • (x - x₀)), ?_,
      hball (ray_mem_ball he (by linarith) (by linarith))⟩
    have hn : ‖x₀ + ((t / lam + t) / 2) • (r⁻¹ • (x - x₀)) - x₀‖ = (t / lam + t) / 2 := by
      rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    refine ⟨?_, ?_⟩ <;> rw [hn] <;> linarith
  have h2 : ¬ shell x₀ (t / lam) t ⊆ Ω := by
    intro hsub
    have hsep : IsSeparatingShell Ω x₀ (t / lam) t := by
      refine ⟨hx₀, ha, hat, hsub, ?_⟩
      by_cases hb : Bornology.IsBounded Ω
      · left
        obtain ⟨z, hz, hz2⟩ := far_frontier_point hΩ hb he hr hball
        refine ⟨z, ?_, hz⟩
        rw [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
        linarith
      · exact Or.inr hb
    have hq := ratio_le_exp_of_separating hM hsep
    have hq' : t / (t / lam) = lam := by
      field_simp
    rw [hq'] at hq
    linarith
  exact exists_frontier_in_shell hE hΩ ha.le hat h1 h2

/-- The inductive step of the dyadic Cantor construction in Lemma 2: around a boundary point
`p` with a boundary point `p'` outside `B_{ρ/2}(p)` and a point of `Ω` outside `B̄_{ρ/2}(p)`,
there is a boundary point `q` with `ρ/(2λ) < |q - p| < ρ/2`. -/
theorem cantor_step (hE : 1 < Module.rank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hM : maxModulus Ω < ⊤) {p p' x : E} (hp : p ∈ frontier Ω)
    (hp' : p' ∈ frontier Ω) {ρ lam : ℝ} (hρ : 0 < ρ)
    (hlam : Real.exp (2 * π * (maxModulus Ω).toReal) < lam) (hpp' : ρ / 2 ≤ ‖p' - p‖)
    (hx : x ∈ Ω) (hxp : ρ / 2 < ‖x - p‖) :
    ∃ q ∈ frontier Ω, ρ / (2 * lam) < ‖q - p‖ ∧ ‖q - p‖ < ρ / 2 := by
  have hlam1 : 1 < lam :=
    lt_of_le_of_lt (Real.one_le_exp (mul_nonneg (by positivity) ENNReal.toReal_nonneg)) hlam
  have hlam0 : 0 < lam := by linarith
  have ha : 0 < ρ / (2 * lam) := div_pos hρ (by linarith)
  have hab : ρ / (2 * lam) < ρ / 2 := by
    rw [← div_div]
    exact div_lt_self (by linarith) hlam1
  have h1 : (shell p (ρ / (2 * lam)) (ρ / 2) ∩ Ω).Nonempty := by
    by_contra hne
    obtain ⟨z, hzΩ, hz⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hp)
      ((ρ / (2 * lam) + ρ / 2) / 2) (by linarith)
    have hcov : Ω ⊆ ball p ((ρ / (2 * lam) + ρ / 2) / 2) ∪
        (closedBall p ((ρ / (2 * lam) + ρ / 2) / 2))ᶜ := by
      intro w hw
      rcases lt_trichotomy (dist w p) ((ρ / (2 * lam) + ρ / 2) / 2) with h | h | h
      · exact Or.inl h
      · exfalso
        apply hne
        refine ⟨w, ⟨?_, ?_⟩, hw⟩ <;> rw [← dist_eq_norm, h] <;> linarith
      · exact Or.inr (by rw [Set.mem_compl_iff, mem_closedBall, not_le]; exact h)
    have hdisj : Disjoint (ball p ((ρ / (2 * lam) + ρ / 2) / 2))
        (closedBall p ((ρ / (2 * lam) + ρ / 2) / 2))ᶜ :=
      Set.disjoint_left.2 fun w hw hw' => hw' (ball_subset_closedBall hw)
    have hsub := hconn.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
      hdisj hcov ⟨z, hzΩ, by rw [mem_ball, dist_comm]; exact hz⟩
    have hxb := hsub hx
    rw [mem_ball, dist_eq_norm] at hxb
    linarith
  have h2 : ¬ shell p (ρ / (2 * lam)) (ρ / 2) ⊆ Ω := by
    intro hsub
    have hsep : IsSeparatingShell Ω p (ρ / (2 * lam)) (ρ / 2) := by
      refine ⟨hp, ha, hab, hsub, Or.inl ⟨p', ?_, hp'⟩⟩
      rw [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
      exact hpp'
    have hq := ratio_le_exp_of_separating hM hsep
    have hq' : ρ / 2 / (ρ / (2 * lam)) = lam := by
      field_simp
    rw [hq'] at hq
    linarith
  exact exists_frontier_in_shell hE hΩ ha.le hab h1 h2

/-! ### Arithmetic of the dyadic Cantor tree and the Frostman measure (Lemma 2) -/

omit [InnerProductSpace ℝ E] in
theorem cantor_nested {p q z : E} {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 2 ≤ lam)
    (hq : ‖q - p‖ < ρ / 2) (hz : ‖z - q‖ ≤ ρ / (6 * lam)) : ‖z - p‖ < ρ := by
  have h6 : ρ / (6 * lam) ≤ ρ / 12 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  calc ‖z - p‖ = ‖(z - q) + (q - p)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - q‖ + ‖q - p‖ := norm_add_le _ _
    _ < ρ := by linarith

omit [InnerProductSpace ℝ E] in
theorem cantor_separated {p q z₀ z₁ : E} {ρ lam : ℝ} (hlam : 0 < lam)
    (hq : ρ / (2 * lam) < ‖q - p‖) (hz₀ : ‖z₀ - p‖ ≤ ρ / (6 * lam))
    (hz₁ : ‖z₁ - q‖ ≤ ρ / (6 * lam)) : ρ / (6 * lam) < ‖z₁ - z₀‖ := by
  have h3 : ρ / (2 * lam) = 3 * (ρ / (6 * lam)) := by
    rw [eq_comm, ← mul_div_assoc, div_eq_div_iff (mul_pos (by norm_num) hlam).ne'
      (mul_pos (by norm_num) hlam).ne']
    ring
  have htri : ‖q - p‖ ≤ ‖z₁ - z₀‖ + ‖z₁ - q‖ + ‖z₀ - p‖ := by
    calc ‖q - p‖ = ‖(z₁ - z₀) - (z₁ - q) + (z₀ - p)‖ := by congr 1; abel
      _ ≤ ‖(z₁ - z₀) - (z₁ - q)‖ + ‖z₀ - p‖ := norm_add_le _ _
      _ ≤ ‖z₁ - z₀‖ + ‖z₁ - q‖ + ‖z₀ - p‖ := by
        have := norm_sub_le (z₁ - z₀) (z₁ - q)
        linarith
  linarith

/-- The Frostman exponent `Q = log 2 / log(6λ)`. -/
def frostmanExponent (lam : ℝ) : ℝ :=
  Real.log 2 / Real.log (6 * lam)

theorem frostmanExponent_bounds {lam : ℝ} (hlam : 2 ≤ lam) :
    0 < frostmanExponent lam ∧ frostmanExponent lam < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h6 : Real.log 2 < Real.log (6 * lam) := Real.log_lt_log (by norm_num) (by linarith)
  exact ⟨div_pos h2 (h2.trans h6), (div_lt_one (h2.trans h6)).2 h6⟩

theorem frostman_base {lam : ℝ} (hlam : 2 ≤ lam) : (6 * lam) ^ frostmanExponent lam = 2 := by
  have h6 : 1 < 6 * lam := by linarith
  have hlog : Real.log (6 * lam) ≠ 0 := (Real.log_pos h6).ne'
  rw [frostmanExponent, Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlog,
    Real.exp_log (by norm_num)]

theorem pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (y : ℝ) : (x ^ k) ^ y = (x ^ y) ^ k := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

/-- `(2 r_m / r)^Q = 2^{-m}` for `r_m = (r/2)/(6λ)^m`. -/
theorem frostman_scale {lam : ℝ} (hlam : 2 ≤ lam) (m : ℕ) :
    (((6 * lam) ^ m)⁻¹) ^ frostmanExponent lam = ((2 : ℝ) ^ m)⁻¹ := by
  rw [Real.inv_rpow (by positivity), pow_rpow_comm (by linarith) m, frostman_base hlam]

/-- The final estimate of Lemma 2: `3ⁿ 2^{-k} < 2·3ⁿ·2^Q (δ/r)^Q` when `r_{k+1} < δ`. -/
theorem frostman_bound (n : ℕ) {lam r δ : ℝ} (hlam : 2 ≤ lam) (hr : 0 < r) (k : ℕ)
    (hδ : r / 2 / (6 * lam) ^ (k + 1) < δ) :
    (3 : ℝ) ^ n * ((2 : ℝ) ^ k)⁻¹ <
      2 * 3 ^ n * 2 ^ frostmanExponent lam * (δ / r) ^ frostmanExponent lam := by
  obtain ⟨hQ, -⟩ := frostmanExponent_bounds hlam
  have h6 : 0 < (6 * lam) ^ (k + 1) := by positivity
  have hkey : 2 * (r / 2 / (6 * lam) ^ (k + 1)) / r = ((6 * lam) ^ (k + 1))⁻¹ := by
    field_simp
  have hlt : 2 * (r / 2 / (6 * lam) ^ (k + 1)) / r < 2 * (δ / r) := by
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hδ hr) (by norm_num)
  have hpow := Real.rpow_lt_rpow (by rw [hkey]; positivity) hlt hQ
  rw [hkey, frostman_scale hlam, Real.mul_rpow (by norm_num) (div_pos (hδ.trans' (by positivity))
    hr).le] at hpow
  have h2k : ((2 : ℝ) ^ k)⁻¹ = 2 * ((2 : ℝ) ^ (k + 1))⁻¹ := by
    rw [pow_succ]
    field_simp
  rw [h2k]
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  nlinarith

/-- The Riesz-potential constant `C₁(n, Q) = 2·3ⁿ·4^Q / (1 - 2^{Q-(n-1)})`. -/
def rieszConst (n : ℕ) (Q : ℝ) : ℝ :=
  2 * 3 ^ n * 4 ^ Q / (1 - 2 ^ (Q - ((n : ℝ) - 1)))

/-- The dyadic-shell series (5.2): `∑_m 2·3ⁿ·2^Q (2^{m+1}d/r)^Q / (2^m d)^{n-1}`
equals `C₁ (d/r)^Q / d^{n-1}`. -/
theorem riesz_series (n : ℕ) {Q d r : ℝ} (hQn : Q < (n : ℝ) - 1) (hd : 0 < d) (hr : 0 < r) :
    HasSum (fun m : ℕ => 2 * 3 ^ n * 2 ^ Q * ((2 : ℝ) ^ (m + 1) * d / r) ^ Q /
        ((2 : ℝ) ^ m * d) ^ ((n : ℝ) - 1))
      (rieszConst n Q * (d / r) ^ Q / d ^ ((n : ℝ) - 1)) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hρ0 : 0 ≤ (2 : ℝ) ^ (Q - ((n : ℝ) - 1)) := Real.rpow_nonneg h2 _
  have hρ1 : (2 : ℝ) ^ (Q - ((n : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left
    (2 * 3 ^ n * 4 ^ Q * (d / r) ^ Q / d ^ ((n : ℝ) - 1))
  have hN : (0 : ℝ) < 2 ^ ((n : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hdN : 0 < d ^ ((n : ℝ) - 1) := Real.rpow_pos_of_pos hd _
  have hfun : (fun m : ℕ => 2 * 3 ^ n * 2 ^ Q * ((2 : ℝ) ^ (m + 1) * d / r) ^ Q /
      ((2 : ℝ) ^ m * d) ^ ((n : ℝ) - 1)) = fun i : ℕ =>
      2 * 3 ^ n * 4 ^ Q * (d / r) ^ Q / d ^ ((n : ℝ) - 1) *
        ((2 : ℝ) ^ (Q - ((n : ℝ) - 1))) ^ i := by
    funext m
    have e1 : ((2 : ℝ) ^ (m + 1) * d / r) ^ Q = (2 ^ Q) ^ m * 2 ^ Q * (d / r) ^ Q := by
      rw [mul_div_assoc, Real.mul_rpow (by positivity) (div_pos hd hr).le, pow_rpow_comm h2,
        pow_succ]
    have e2 : ((2 : ℝ) ^ m * d) ^ ((n : ℝ) - 1) =
        (2 ^ ((n : ℝ) - 1)) ^ m * d ^ ((n : ℝ) - 1) := by
      rw [Real.mul_rpow (by positivity) hd.le, pow_rpow_comm h2]
    have e3 : ((2 : ℝ) ^ (Q - ((n : ℝ) - 1))) ^ m = (2 ^ Q) ^ m / (2 ^ ((n : ℝ) - 1)) ^ m := by
      rw [Real.rpow_sub (two_pos : (0 : ℝ) < 2), div_pow]
    have e4 : (4 : ℝ) ^ Q = 2 ^ Q * 2 ^ Q := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow h2 h2]
    have hNm : (2 ^ ((n : ℝ) - 1) : ℝ) ^ m ≠ 0 := (pow_pos hN m).ne'
    have hdN' : d ^ ((n : ℝ) - 1) ≠ 0 := hdN.ne'
    rw [e1, e2, e3, e4]
    field_simp
  have hval : rieszConst n Q * (d / r) ^ Q / d ^ ((n : ℝ) - 1) =
      2 * 3 ^ n * 4 ^ Q * (d / r) ^ Q / d ^ ((n : ℝ) - 1) *
        (1 - (2 : ℝ) ^ (Q - ((n : ℝ) - 1)))⁻¹ := by
    unfold rieszConst
    ring
  rw [hfun, hval]
  exact hg

/-- The Whitney summation of Step 3: with `ρ/2^{k₀} < 6`,
`∑_m (ρ/2^{k₀+m})^Q = (ρ/2^{k₀})^Q/(1 - 2^{-Q}) < 6^Q/(1 - 2^{-Q})`. -/
theorem whitney_series {Q ρ c : ℝ} (hQ : 0 < Q) (hρ : 0 ≤ ρ) (hc : 0 < c) (hρc : ρ / c < 6) :
    HasSum (fun m : ℕ => (ρ / (c * 2 ^ m)) ^ Q) ((ρ / c) ^ Q / (1 - 2 ^ (-Q))) ∧
      (ρ / c) ^ Q / (1 - 2 ^ (-Q)) < 6 ^ Q / (1 - 2 ^ (-Q)) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hq0 : 0 ≤ (2 : ℝ) ^ (-Q) := Real.rpow_nonneg h2 _
  have hq1 : (2 : ℝ) ^ (-Q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 : ℝ) ^ (-Q) := by linarith
  refine ⟨?_, div_lt_div_of_pos_right (Real.rpow_lt_rpow (div_nonneg hρ hc.le) hρc hQ) hden⟩
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((ρ / c) ^ Q)
  have hfun : (fun m : ℕ => (ρ / (c * 2 ^ m)) ^ Q) =
      fun i : ℕ => (ρ / c) ^ Q * ((2 : ℝ) ^ (-Q)) ^ i := by
    funext m
    rw [← div_div, div_eq_mul_inv (ρ / c), Real.mul_rpow (div_nonneg hρ hc.le) (by positivity),
      Real.inv_rpow (by positivity), pow_rpow_comm h2, Real.rpow_neg h2, inv_pow]
  rw [hfun, div_eq_mul_inv ((ρ / c) ^ Q)]
  exact hg

/-- The volume `ω_n = π^{n/2}/Γ(n/2+1)` of the unit ball. -/
def unitBallVolume (n : ℕ) : ℝ :=
  π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- The Whitney overlap constant `C_ov(n) = ω_n (800√n/3)ⁿ`. -/
def overlapConst (n : ℕ) : ℝ :=
  unitBallVolume n * (800 * Real.sqrt n / 3) ^ n

/-- The explicit constant `c_*(n, λ)` of Theorem 1. -/
def cStar (n : ℕ) (lam : ℝ) : ℝ :=
  ((4 / 3) ^ n * (2 ^ n / n) * rieszConst n (frostmanExponent lam) *
    (overlapConst n * 6 ^ frostmanExponent lam / (1 - 2 ^ (-frostmanExponent lam))))⁻¹

theorem cStar_pos {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 2 ≤ lam) : 0 < cStar n lam := by
  obtain ⟨hQ0, hQ1⟩ := frostmanExponent_bounds hlam
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 < rieszConst n (frostmanExponent lam) := by
    unfold rieszConst
    have : (2 : ℝ) ^ (frostmanExponent lam - ((n : ℝ) - 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  have hV : 0 < unitBallVolume n :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hO : 0 < overlapConst n :=
    mul_pos hV (pow_pos (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith)))
      (by norm_num)) n)
  have hG : 0 < 1 - (2 : ℝ) ^ (-frostmanExponent lam) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (neg_lt_zero.2 hQ0)
    linarith
  unfold cStar
  refine inv_pos.2 (mul_pos (mul_pos (mul_pos (by positivity)
    (div_pos (by positivity) (by linarith))) hR) ?_)
  exact div_pos (mul_pos hO (Real.rpow_pos_of_pos (by norm_num) _)) hG

/-! ### Hölder upgrade from `p = 1` to `p ≥ 1` (Theorem 1, Step 4) -/

theorem holder_upgrade {p c₁ N D : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c₁) (hN : 0 ≤ N) (hD : 0 < D)
    (h : c₁ * D ≤ p * N ^ (1 / p) * D ^ ((p - 1) / p)) : (c₁ / p) ^ p * D ≤ N := by
  have hp0 : 0 < p := by linarith
  have hsum : 1 / p + (p - 1) / p = 1 := by
    rw [← add_div, add_sub_cancel, div_self hp0.ne']
  have hsplit : D = D ^ (1 / p) * D ^ ((p - 1) / p) := by
    rw [← Real.rpow_add hD, hsum, Real.rpow_one]
  have h1 : c₁ * D ^ (1 / p) ≤ p * N ^ (1 / p) := by
    have hpos : 0 < D ^ ((p - 1) / p) := Real.rpow_pos_of_pos hD _
    have h' : c₁ * D ^ (1 / p) * D ^ ((p - 1) / p) ≤ p * N ^ (1 / p) * D ^ ((p - 1) / p) := by
      rw [mul_assoc, ← hsplit]
      exact h
    exact le_of_mul_le_mul_right h' hpos
  have h2 : c₁ / p * D ^ (1 / p) ≤ N ^ (1 / p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0, mul_comm (N ^ (1 / p)) p]
    exact h1
  have h3 := Real.rpow_le_rpow (by positivity) h2 hp0.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hD.le, ← Real.rpow_mul hN,
    one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h3
  exact h3

/-- Theorem 1, Step 4 at the level of sharp constants: a per-function bound
`c₁ D ≤ p N^{1/p} D^{(p-1)/p}` gives `(c₁/p)^p ≤ c`. -/
theorem holder_upgrade_const {ι : Type*} {N D : ι → ℝ} {p c₁ : ℝ} (hp : 1 ≤ p) (hc₁ : 0 ≤ c₁)
    {u₀ : ι} (hu₀ : 0 < D u₀) (hN : ∀ u, 0 ≤ N u) (hD : ∀ u, 0 ≤ D u)
    (h : ∀ u, c₁ * D u ≤ p * N u ^ (1 / p) * D u ^ ((p - 1) / p)) :
    (c₁ / p) ^ p ≤ hardyConst N D := by
  refine le_hardyConst hu₀ (Real.rpow_nonneg (div_nonneg hc₁ (by linarith)) _) fun u => ?_
  rcases (hD u).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hN u
  · exact holder_upgrade hp hc₁ (hN u) h0 (h u)

/-! ### Avkhadiev's convex potential and the divergence identity (Lemma 3) -/

/-- `Φ(x) = |x|²/2 - ρ(x)²/2` with `ρ = dist(·, S)`. -/
def convexPotential (S : Set E) (x : E) : ℝ :=
  ‖x‖ ^ 2 / 2 - infDist x S ^ 2 / 2

theorem affine_le_convexPotential {S : Set E} {y : E} (hy : y ∈ S) (x : E) :
    ⟪x, y⟫_ℝ - ‖y‖ ^ 2 / 2 ≤ convexPotential S x := by
  unfold convexPotential
  have h1 := infDist_le_dist_of_mem (x := x) hy
  have h0 : 0 ≤ infDist x S := infDist_nonneg
  have h2 : infDist x S ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← dist_eq_norm]
    nlinarith
  rw [norm_sub_sq_real] at h2
  linarith

/-- `Φ` is convex (it is the supremum of the affine maps `x ↦ ⟨x, y⟩ - |y|²/2`, `y ∈ S`). -/
theorem convexOn_convexPotential {S : Set E} (hS : S.Nonempty) :
    ConvexOn ℝ univ (convexPotential S) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ a b ha hb hab
  simp only [smul_eq_mul]
  have hy : ∀ y ∈ S, ‖a • x + b • z‖ ^ 2 -
      2 * (a * convexPotential S x + b * convexPotential S z) ≤ dist (a • x + b • z) y ^ 2 := by
    intro y hy
    have hx := affine_le_convexPotential hy x
    have hz := affine_le_convexPotential hy z
    have hw : ⟪a • x + b • z, y⟫_ℝ = a * ⟪x, y⟫_ℝ + b * ⟪z, y⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [dist_eq_norm, norm_sub_sq_real, hw]
    have hc : a * (⟪x, y⟫_ℝ - ‖y‖ ^ 2 / 2) + b * (⟪z, y⟫_ℝ - ‖y‖ ^ 2 / 2) ≤
        a * convexPotential S x + b * convexPotential S z :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
    have hsum : a * (‖y‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) = ‖y‖ ^ 2 / 2 := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  have key : ‖a • x + b • z‖ ^ 2 - 2 * (a * convexPotential S x + b * convexPotential S z) ≤
      infDist (a • x + b • z) S ^ 2 := by
    by_cases hneg : ‖a • x + b • z‖ ^ 2 -
        2 * (a * convexPotential S x + b * convexPotential S z) ≤ 0
    · exact hneg.trans (sq_nonneg _)
    · rw [not_le] at hneg
      have hm : Real.sqrt (‖a • x + b • z‖ ^ 2 -
          2 * (a * convexPotential S x + b * convexPotential S z)) ≤
          infDist (a • x + b • z) S := by
        rw [le_infDist hS]
        intro y hyS
        calc _ ≤ Real.sqrt (dist (a • x + b • z) y ^ 2) := Real.sqrt_le_sqrt (hy y hyS)
          _ = dist (a • x + b • z) y := Real.sqrt_sq dist_nonneg
      have hsq := Real.sq_sqrt hneg.le
      have hs0 := Real.sqrt_nonneg (‖a • x + b • z‖ ^ 2 -
          2 * (a * convexPotential S x + b * convexPotential S z))
      nlinarith
  show ‖a • x + b • z‖ ^ 2 / 2 - infDist (a • x + b • z) S ^ 2 / 2 ≤
    a * convexPotential S x + b * convexPotential S z
  linarith

/-- The pointwise computation behind (6.1): with `∇u = ρ∇ρ`, `|∇ρ|² = g` and `Δu = n - ΔΦ`,
`s ρ^{-s-1} (∇ρ·∇u) - ρ^{-s} Δu = (s g - n) ρ^{-s} + ρ^{-s} ΔΦ`. -/
theorem divergence_identity {s ρ g n L : ℝ} (hρ : 0 < ρ) :
    s * ρ ^ (-s - 1) * (ρ * g) - ρ ^ (-s) * (n - L) = (s * g - n) * ρ ^ (-s) + ρ ^ (-s) * L := by
  rw [Real.rpow_sub_one hρ.ne']
  field_simp
  ring

/-! ### Vector `p`-convexity (Lemma 4) -/

/-- The tangent inequality `|A + B|^p ≥ |A|^p + p |A|^{p-2} ⟨A, B⟩` for `p ≥ 1`. -/
theorem p_convexity_tangent {p : ℝ} (hp : 1 ≤ p) (A B : E) :
    ‖A‖ ^ p + p * ‖A‖ ^ (p - 2) * ⟪A, B⟫_ℝ ≤ ‖A + B‖ ^ p := by
  rcases eq_or_ne A 0 with rfl | hA
  · have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
    rw [norm_zero, h0, inner_zero_left, mul_zero, add_zero, zero_add]
    exact Real.rpow_nonneg (norm_nonneg _) _
  have ha : 0 < ‖A‖ := norm_pos_iff.2 hA
  have ha' : ‖A‖ ≠ 0 := ha.ne'
  obtain ⟨c, hc⟩ : ∃ c, ⟪A, B⟫_ℝ = ‖A‖ * c := ⟨⟪A, B⟫_ℝ / ‖A‖, (mul_div_cancel₀ _ ha').symm⟩
  have hcs : ‖A‖ + c ≤ ‖A + B‖ := by
    have h1 : ⟪A, A + B⟫_ℝ ≤ ‖A‖ * ‖A + B‖ := real_inner_le_norm _ _
    rw [inner_add_right, real_inner_self_eq_norm_sq, hc] at h1
    nlinarith
  have hsub2 : ‖A‖ ^ (p - 2) = ‖A‖ ^ p / ‖A‖ ^ 2 := by
    rw [Real.rpow_sub ha, Real.rpow_two]
  have hL : ‖A‖ ^ p + p * ‖A‖ ^ (p - 2) * ⟪A, B⟫_ℝ = ‖A‖ ^ p * (1 + p * (c / ‖A‖)) := by
    rw [hc, hsub2]
    field_simp
  rw [hL]
  by_cases hcase : -1 ≤ c / ‖A‖
  · have hb := one_add_mul_self_le_rpow_one_add hcase hp
    have hnn : 0 ≤ ‖A‖ + c := by
      have h' := hcase
      rw [le_div_iff₀ ha] at h'
      linarith
    have hfac : ‖A‖ + c = ‖A‖ * (1 + c / ‖A‖) := by
      rw [mul_add, mul_one, mul_div_cancel₀ c ha']
    calc ‖A‖ ^ p * (1 + p * (c / ‖A‖)) ≤ ‖A‖ ^ p * (1 + c / ‖A‖) ^ p :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ha.le _)
      _ = (‖A‖ + c) ^ p := by rw [hfac, Real.mul_rpow ha.le (by linarith)]
      _ ≤ ‖A + B‖ ^ p := Real.rpow_le_rpow hnn hcs (by linarith)
  · rw [not_le] at hcase
    have hneg : ‖A‖ ^ p * (1 + p * (c / ‖A‖)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ha.le _)
      nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ -(c / ‖A‖))]
    linarith [Real.rpow_nonneg (norm_nonneg (A + B)) p]

/-- Lemma 4(1) for `p = 2`: `|A + B|² - |A|² - 2⟨A, B⟩ = |B|²`. -/
theorem p_convexity_two (A B : E) : ‖A + B‖ ^ 2 - ‖A‖ ^ 2 - 2 * ⟪A, B⟫_ℝ = ‖B‖ ^ 2 := by
  rw [norm_add_sq_real]
  ring

/-! ### Ground-state substitution and the quantitative excess (Theorem 2) -/

/-- The pointwise ground-state identity: with `A = α (u/ρ) e`, `|e| = 1`, `B = G - A` and
`∇(|u|^p) = p |u|^{p-2} u G`,
`ρ^{p-s} (|A|^p + p |A|^{p-2} ⟨A, B⟩) = α^{p-1} ρ^{1-s} ⟨e, ∇|u|^p⟩ - (p-1) α^p |u|^p ρ^{-s}`. -/
theorem ground_state_pointwise {p s α ρ u : ℝ} (hp : 1 < p) (hα : 0 < α) (hρ : 0 < ρ)
    {e G : E} (he : ‖e‖ = 1) :
    ρ ^ (p - s) * (‖(α * u / ρ) • e‖ ^ p +
        p * ‖(α * u / ρ) • e‖ ^ (p - 2) * ⟪(α * u / ρ) • e, G - (α * u / ρ) • e⟫_ℝ) =
      α ^ (p - 1) * ρ ^ (1 - s) * ⟪e, (p * |u| ^ (p - 2) * u) • G⟫_ℝ -
        (p - 1) * α ^ p * (|u| ^ p / ρ ^ s) := by
  have hp0 : p ≠ 0 := by linarith
  have hnorm : ‖(α * u / ρ) • e‖ = α * |u| / ρ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hα,
      abs_of_pos hρ]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hinner : ⟪(α * u / ρ) • e, G - (α * u / ρ) • e⟫_ℝ =
      α * u / ρ * ⟪e, G⟫_ℝ - (α * |u| / ρ) ^ 2 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, hee, div_pow, mul_pow,
      sq_abs]
    ring
  rw [hnorm, hinner, real_inner_smul_right]
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow hp0]
  have hu' : 0 < |u| := abs_pos.2 hu
  have hX : 0 < α * |u| / ρ := by positivity
  have e1 : (α * |u| / ρ) ^ p = α ^ p * |u| ^ p / ρ ^ p := by
    rw [Real.div_rpow (by positivity) hρ.le, Real.mul_rpow hα.le hu'.le]
  have e2 : (α * |u| / ρ) ^ (p - 2) = α ^ p * |u| ^ p / ρ ^ p / (α * |u| / ρ) ^ 2 := by
    rw [Real.rpow_sub hX, Real.rpow_two, e1]
  have e3 : ρ ^ (p - s) = ρ ^ p / ρ ^ s := Real.rpow_sub hρ _ _
  have e4 : α ^ (p - 1) = α ^ p / α := Real.rpow_sub_one hα.ne' _
  have e5 : ρ ^ (1 - s) = ρ / ρ ^ s := by rw [Real.rpow_sub hρ, Real.rpow_one]
  have e6 : |u| ^ (p - 2) = |u| ^ p / |u| ^ 2 := by rw [Real.rpow_sub hu', Real.rpow_two]
  have hρs : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ _
  have hρp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ _
  have hup : 0 < |u| ^ p := Real.rpow_pos_of_pos hu' _
  have hαp : 0 < α ^ p := Real.rpow_pos_of_pos hα _
  rw [e1, e2, e3, e4, e5, e6]
  field_simp
  ring

/-- The integrated form (6.3): from (6.1), `ν ≥ 0` and `s - n = pα`,
`∫ ρ^{p-s}(|A|^p + p|A|^{p-2}⟨A,B⟩) ≥ α^p ∫ |u|^p ρ^{-s}`. -/
theorem ground_state_lower {p α s n D Iν I J : ℝ} (hα : 0 < α) (hsn : s - n = p * α)
    (hν : 0 ≤ Iν) (h61 : I = (s - n) * D + Iν)
    (hJ : J = α ^ (p - 1) * I - (p - 1) * α ^ p * D) : α ^ p * D ≤ J := by
  have hP : α ^ (p - 1) * α = α ^ p := by
    rw [← Real.rpow_add_one hα.ne']
    congr 1
    ring
  have hK : 0 ≤ α ^ (p - 1) * Iν := mul_nonneg (Real.rpow_nonneg hα.le _) hν
  rw [hJ, h61, hsn]
  have : α ^ (p - 1) * (p * α * D + Iν) - (p - 1) * α ^ p * D =
      α ^ p * D + α ^ (p - 1) * Iν := by
    rw [← hP]
    ring
  rw [this]
  linarith

/-- Theorem 2(1) in abstract form: if `N_s(u) ≥ a D_s(u) + κ N_n(w(u))` and
`D_n(w(u)) = D_s(u)`, then `c_s ≥ a + κ c_n`. -/
theorem excess_of_pointwise {ι ι' : Type*} {Ns Ds : ι → ℝ} {Nn Dn : ι' → ℝ} (w : ι → ι')
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {u₀ : ι} (hu₀ : 0 < Ds u₀)
    (hNn : ∀ v, 0 ≤ Nn v) (hDn : ∀ v, 0 ≤ Dn v) (hD : ∀ u, Dn (w u) = Ds u)
    (hex : ∀ u, a * Ds u + κ * Nn (w u) ≤ Ns u) :
    a + κ * hardyConst Nn Dn ≤ hardyConst Ns Ds := by
  have hc0 := hardyConst_nonneg Nn Dn
  refine le_hardyConst hu₀ (add_nonneg ha (mul_nonneg hκ hc0)) fun u => ?_
  have h1 := hardyConst_mul_le hNn hDn (w u)
  rw [hD] at h1
  calc (a + κ * hardyConst Nn Dn) * Ds u = a * Ds u + κ * (hardyConst Nn Dn * Ds u) := by ring
    _ ≤ a * Ds u + κ * Nn (w u) := by gcongr
    _ ≤ Ns u := hex u

/-- Strict excess: `κ > 0` and `c_n > 0` give `c_s > a`. -/
theorem strict_excess_of_pointwise {ι ι' : Type*} {Ns Ds : ι → ℝ} {Nn Dn : ι' → ℝ} (w : ι → ι')
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) {u₀ : ι} (hu₀ : 0 < Ds u₀)
    (hNn : ∀ v, 0 ≤ Nn v) (hDn : ∀ v, 0 ≤ Dn v) (hD : ∀ u, Dn (w u) = Ds u)
    (hex : ∀ u, a * Ds u + κ * Nn (w u) ≤ Ns u) (hc : 0 < hardyConst Nn Dn) :
    a < hardyConst Ns Ds :=
  lt_of_lt_of_le (lt_add_of_pos_right a (mul_pos hκ hc))
    (excess_of_pointwise w ha hκ.le hu₀ hNn hDn hD hex)

/-- The normalized rearrangement for `1 < p < 2`: from `c ≤ X ≤ Y^{p/2} Z^{(2-p)/2}`,
`κ Y ≤ R` and `Z ≤ M`, deduce `R ≥ κ c^{2/p} / M^{(2-p)/p}`. -/
theorem excess_of_holder_bound {p κ M c X Y Z R : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hκ : 0 < κ)
    (hM : 0 < M) (hc : 0 ≤ c) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hcX : c ≤ X)
    (hX : X ≤ Y ^ (p / 2) * Z ^ ((2 - p) / 2)) (hYR : κ * Y ≤ R) (hZM : Z ≤ M) :
    κ * c ^ (2 / p) / M ^ ((2 - p) / p) ≤ R := by
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  have hR : 0 ≤ R := le_trans (mul_nonneg hκ.le hY) hYR
  have hRk : 0 ≤ R / κ := div_nonneg hR hκ.le
  have hYk : Y ≤ R / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have h1 : c ≤ (R / κ) ^ (p / 2) * M ^ ((2 - p) / 2) :=
    calc c ≤ X := hcX
      _ ≤ Y ^ (p / 2) * Z ^ ((2 - p) / 2) := hX
      _ ≤ (R / κ) ^ (p / 2) * M ^ ((2 - p) / 2) :=
        mul_le_mul (Real.rpow_le_rpow hY hYk (by linarith))
          (Real.rpow_le_rpow hZ hZM (by linarith)) (Real.rpow_nonneg hZ _)
          (Real.rpow_nonneg hRk _)
  have h2 := Real.rpow_le_rpow hc h1 (div_pos two_pos hp0).le
  have hm1 : p / 2 * (2 / p) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ) p, div_self (mul_ne_zero hpne two_ne_zero)]
  have hm2 : (2 - p) / 2 * (2 / p) = (2 - p) / p := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ) p, mul_div_mul_right _ _ two_ne_zero]
  rw [Real.mul_rpow (Real.rpow_nonneg hRk _) (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hRk,
    ← Real.rpow_mul hM.le, hm1, hm2, Real.rpow_one] at h2
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hM _)]
  calc κ * c ^ (2 / p) ≤ κ * (R / κ * M ^ ((2 - p) / p)) := mul_le_mul_of_nonneg_left h2 hκ.le
    _ = R * M ^ ((2 - p) / p) := by rw [← mul_assoc, mul_div_cancel₀ R hκ.ne']

/-- Theorem 2(2) in abstract form (`1 < p < 2`): with `a = α^p`,
`M = 2^{p-1}((2^p+1)a + 1)` and the integrated bounds of the proof,
`c_s ≥ a + min{1, κ c_n^{2/p} / M^{(2-p)/p}}`. -/
theorem excess_lt_two {ι : Type*} {Ns Ds X Y Z : ι → ℝ} {p κ a cn : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hκ : 0 < κ) (ha : 0 ≤ a) (hcn : 0 ≤ cn) {u₀ : ι} (hu₀ : 0 < Ds u₀)
    (hDs : ∀ u, 0 ≤ Ds u) (hY : ∀ u, 0 ≤ Y u) (hZ : ∀ u, 0 ≤ Z u)
    (h1 : ∀ u, cn * Ds u ≤ X u) (h2 : ∀ u, X u ≤ Y u ^ (p / 2) * Z u ^ ((2 - p) / 2))
    (h3 : ∀ u, κ * Y u ≤ Ns u - a * Ds u)
    (h4 : ∀ u, Z u ≤ 2 ^ (p - 1) * (2 ^ p * a * Ds u + Ns u)) :
    a + min 1 (κ * cn ^ (2 / p) / (2 ^ (p - 1) * ((2 ^ p + 1) * a + 1)) ^ ((2 - p) / p)) ≤
      hardyConst Ns Ds := by
  have hp0 : 0 < p := by linarith
  have h2p : (0 : ℝ) < 2 ^ (p - 1) := Real.rpow_pos_of_pos two_pos _
  have h2p' : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos _
  have hM : 0 < 2 ^ (p - 1) * ((2 ^ p + 1) * a + 1) := by positivity
  set m := min 1 (κ * cn ^ (2 / p) / (2 ^ (p - 1) * ((2 ^ p + 1) * a + 1)) ^ ((2 - p) / p))
    with hm
  have hm0 : 0 ≤ m := le_min zero_le_one (div_nonneg (mul_nonneg hκ.le
    (Real.rpow_nonneg hcn _)) (Real.rpow_nonneg hM.le _))
  refine le_hardyConst hu₀ (add_nonneg ha hm0) fun u => ?_
  have hNs : a * Ds u ≤ Ns u := by linarith [mul_nonneg hκ.le (hY u), h3 u]
  rcases (hDs u).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    rw [← h0, mul_zero] at hNs
    exact hNs
  by_cases hbig : Ds u ≤ Ns u - a * Ds u
  · nlinarith [min_le_left 1 (κ * cn ^ (2 / p) /
      (2 ^ (p - 1) * ((2 ^ p + 1) * a + 1)) ^ ((2 - p) / p))]
  rw [not_le] at hbig
  have hZM : Z u / Ds u ≤ 2 ^ (p - 1) * ((2 ^ p + 1) * a + 1) := by
    rw [div_le_iff₀ h0]
    have := h4 u
    nlinarith
  have hsplit : Ds u = Ds u ^ (p / 2) * Ds u ^ ((2 - p) / 2) := by
    rw [← Real.rpow_add h0, show p / 2 + (2 - p) / 2 = 1 by ring, Real.rpow_one]
  have hX' : X u / Ds u ≤ (Y u / Ds u) ^ (p / 2) * (Z u / Ds u) ^ ((2 - p) / 2) := by
    rw [Real.div_rpow (hY u) h0.le, Real.div_rpow (hZ u) h0.le, div_mul_div_comm, ← hsplit]
    exact div_le_div_of_nonneg_right (h2 u) h0.le
  have hkey := excess_of_holder_bound (R := (Ns u - a * Ds u) / Ds u) hp1 hp2 hκ hM hcn
    (div_nonneg (hY u) h0.le)
    (div_nonneg (hZ u) h0.le) (by rw [le_div_iff₀ h0]; exact h1 u) hX'
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (h3 u) h0.le) hZM
  have hm' : m ≤ (Ns u - a * Ds u) / Ds u := (min_le_right _ _).trans hkey
  rw [le_div_iff₀ h0] at hm'
  linarith

/-! ### The endpoint `p = 1` (Theorem 3): algebraic and geometric ingredients -/

/-- The final case split of Theorem 3: with `η = (3/4)^s / (2A(s-n+1))`, the summed local
deficit inequality forces `I₁ ≥ (s - n + ε₀) I₀`, `ε₀ = min{1, (3/4)^s/(2KA)}`. -/
theorem p_one_case_split {s n K A I₀ I₁ : ℝ} (hsn : n < s) (hK : 0 < K) (hA : 0 < A)
    (hI₀ : 0 ≤ I₀)
    (h : (3 / 4) ^ s * I₀ ≤
      K * A * (I₁ - (s - n) * I₀) + (3 / 4) ^ s / (2 * A * (s - n + 1)) * A * I₁) :
    (s - n + min 1 ((3 / 4) ^ s / (2 * K * A))) * I₀ ≤ I₁ := by
  have hq : (0 : ℝ) < (3 / 4) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  have hε1 := min_le_left 1 ((3 / 4 : ℝ) ^ s / (2 * K * A))
  have hε2 := min_le_right 1 ((3 / 4 : ℝ) ^ s / (2 * K * A))
  by_cases hc : (s - n + 1) * I₀ ≤ I₁
  · nlinarith
  rw [not_le] at hc
  have hs1 : 0 < s - n + 1 := by linarith
  have hη : (3 / 4) ^ s / (2 * A * (s - n + 1)) * A * I₁ = (3 / 4) ^ s * I₁ / (2 * (s - n + 1)) := by
    field_simp
  have hηlt : (3 / 4) ^ s * I₁ / (2 * (s - n + 1)) ≤ (3 / 4) ^ s * I₀ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [hη] at h
  have hd : (3 / 4) ^ s / (2 * K * A) * I₀ ≤ I₁ - (s - n) * I₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hε2 hI₀]

/-- Spherical cap exclusion (Lemma 6, Step 4): for `3/4 < |w| < 5/4`,
`1/(2λ) ≤ |y| ≤ 1/2` and an angle below `60°`, `|w - y| < |w| - 1/(20λ)`. -/
theorem cap_exclusion {w y : E} {lam : ℝ} (hlam : 1 ≤ lam) (hw1 : 3 / 4 < ‖w‖)
    (hw2 : ‖w‖ < 5 / 4) (hy1 : 1 / (2 * lam) ≤ ‖y‖) (hy2 : ‖y‖ ≤ 1 / 2)
    (hcap : ‖w‖ * ‖y‖ < 2 * ⟪w, y⟫_ℝ) : ‖w - y‖ < ‖w‖ - 1 / (20 * lam) := by
  have hμ : 0 < 1 / lam := by positivity
  have hμ1 : 1 / lam ≤ 1 := by rw [div_le_one (by linarith)]; exact hlam
  have e1 : 1 / (2 * lam) = 1 / lam / 2 := by rw [div_div, mul_comm lam 2]
  have e2 : 1 / (20 * lam) = 1 / lam / 20 := by rw [div_div, mul_comm lam 20]
  rw [e1] at hy1
  rw [e2]
  have hd : ‖w - y‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real w y
  have hd2 : ‖w - y‖ ^ 2 < ‖w‖ ^ 2 - 1 / lam / 8 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ‖y‖ - 1 / lam / 2)
      (by linarith : (0 : ℝ) ≤ ‖w‖ - ‖y‖),
      mul_pos (by linarith : (0 : ℝ) < 1 / lam / 2) (by linarith : (0 : ℝ) < ‖w‖ - ‖y‖ - 1 / 4)]
  have hc : ‖w‖ ^ 2 - 1 / lam / 8 < (‖w‖ - 1 / lam / 20) ^ 2 := by
    nlinarith [mul_pos hμ (by linarith : (0 : ℝ) < 1 / 8 - ‖w‖ / 10)]
  by_contra hcon
  rw [not_lt] at hcon
  have := pow_le_pow_left₀ (by linarith) hcon 2
  linarith

/-- The integrands of the three-term rigidity identity (7.7) are nonnegative. -/
theorem rigidity_integrands_nonneg {x σ : E} (hx : x ≠ 0) (hσ : ‖σ‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρx : ρ ≤ ‖x‖) : 0 ≤ 1 - ⟪‖x‖⁻¹ • x, σ⟫_ℝ ∧ 0 ≤ 1 / ρ - 1 / ‖x‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨?_, sub_nonneg.2 (one_div_le_one_div_of_le hρ hρx)⟩
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have h1 := real_inner_le_norm (‖x‖⁻¹ • x) σ
  rw [hu, one_mul] at h1
  linarith

omit [InnerProductSpace ℝ E] in
theorem quarter_ball_in_annulus {e x : E} (he : ‖e‖ = 1) (hx : ‖x - e‖ < 1 / 4) :
    3 / 4 < ‖x‖ ∧ ‖x‖ < 5 / 4 := by
  have h1 := norm_sub_norm_le e x
  have h2 := norm_sub_norm_le x e
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-! ### The converse on wide separating shells (Theorem 4) -/

omit [InnerProductSpace ℝ E] in
/-- For `x` in the middle shell `A(x₀; a, b)` with `r = δa`, `b = δR`, every point outside the
open shell `A(x₀; r, R)` is at distance at least `(1 - δ)|x - x₀|`. -/
theorem shell_distance_lower {S : Set E} {x₀ x : E} {r R δ a b : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hr : r = δ * a) (hb : b = δ * R) (hxa : a < ‖x - x₀‖) (hxb : ‖x - x₀‖ < b)
    (hS : ∀ y ∈ S, ‖y - x₀‖ ≤ r ∨ R ≤ ‖y - x₀‖) {y : E} (hy : y ∈ S) :
    (1 - δ) * ‖x - x₀‖ ≤ dist x y := by
  have ht0 : 0 ≤ ‖x - x₀‖ := norm_nonneg _
  have hdist : |‖x - x₀‖ - ‖y - x₀‖| ≤ dist x y := by
    rw [dist_eq_norm, show x - y = (x - x₀) - (y - x₀) by abel]
    exact abs_norm_sub_norm_le _ _
  rcases hS y hy with h | h
  · have h1 : ‖x - x₀‖ - ‖y - x₀‖ ≤ dist x y := (le_abs_self _).trans hdist
    have h2 : δ * a ≤ δ * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hxa.le hδ0
    rw [hr] at h
    nlinarith
  · have h1 : ‖y - x₀‖ - ‖x - x₀‖ ≤ dist x y := by
      rw [abs_sub_comm] at hdist
      exact (le_abs_self _).trans hdist
    rw [hb] at hxb
    have hR : 0 ≤ R := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ0 hneg.le]
    have key : (2 - δ) * ‖x - x₀‖ ≤ R := by
      nlinarith [mul_le_mul_of_nonneg_left hxb.le (by linarith : (0 : ℝ) ≤ 2 - δ),
        mul_nonneg hR (sq_nonneg (1 - δ))]
    nlinarith

omit [InnerProductSpace ℝ E] in
/-- On the middle shell, `(1 - δ)|x - x₀| ≤ ρ(x) ≤ |x - x₀|` when `x₀` lies in the boundary set. -/
theorem shell_infDist_bounds {S : Set E} {x₀ x : E} {r R δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr : r = δ * a) (hb : b = δ * R) (hxa : a < ‖x - x₀‖) (hxb : ‖x - x₀‖ < b)
    (hS : ∀ y ∈ S, ‖y - x₀‖ ≤ r ∨ R ≤ ‖y - x₀‖) (hx₀ : x₀ ∈ S) :
    (1 - δ) * ‖x - x₀‖ ≤ infDist x S ∧ infDist x S ≤ ‖x - x₀‖ := by
  refine ⟨(le_infDist ⟨x₀, hx₀⟩).2 fun y hy =>
    shell_distance_lower hδ0 hδ1 hr hb hxa hxb hS hy, ?_⟩
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem hx₀

/-- The middle radii `a = r^{3/4}R^{1/4}`, `b = r^{1/4}R^{3/4}`: `log(b/a) = log(R/r)/2` and
`r/a = b/R = (R/r)^{-1/4}`. -/
theorem shell_middle_radii {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Real.log ((r ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) / (r ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ))) =
        Real.log (R / r) / 2 ∧
      r / (r ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) = (R / r) ^ (-(1 / 4 : ℝ)) ∧
      (r ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) / R = (R / r) ^ (-(1 / 4 : ℝ)) := by
  have ha : 0 < r ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := by positivity
  have hb : 0 < r ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ) := by positivity
  have hRr : 0 < R / r := div_pos hR hr
  have hr1 : 0 < r ^ (1 / 4 : ℝ) := by positivity
  have hr3 : 0 < r ^ (3 / 4 : ℝ) := by positivity
  have hR1 : 0 < R ^ (1 / 4 : ℝ) := by positivity
  have hR3 : 0 < R ^ (3 / 4 : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_div hb.ne' ha.ne', Real.log_mul hr1.ne' hR3.ne', Real.log_mul hr3.ne' hR1.ne',
      Real.log_div hR.ne' hr.ne']
    simp only [Real.log_rpow hr, Real.log_rpow hR]
    ring
  · apply Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos hr ha)) (Set.mem_Ioi.2 (by positivity))
    rw [Real.log_div hr.ne' ha.ne', Real.log_mul hr3.ne' hR1.ne', Real.log_rpow hRr,
      Real.log_div hR.ne' hr.ne']
    simp only [Real.log_rpow hr, Real.log_rpow hR]
    ring
  · apply Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos hb hR)) (Set.mem_Ioi.2 (by positivity))
    rw [Real.log_div hb.ne' hR.ne', Real.log_mul hr1.ne' hR3.ne', Real.log_rpow hRr,
      Real.log_div hR.ne' hr.ne']
    simp only [Real.log_rpow hr, Real.log_rpow hR]
    ring

/-- The radial test function `u(x) = r^α h(log(r/a))`, `r = |x - x_k|`, has radial derivative
`r^{α-1}(α h(τ) + h'(τ))`, `τ = log(r/a)`. -/
theorem radial_test_hasDerivAt {α a t : ℝ} {h h' : ℝ → ℝ} (ha : 0 < a) (ht : 0 < t)
    (hh : HasDerivAt h (h' (Real.log (t / a))) (Real.log (t / a))) :
    HasDerivAt (fun r => r ^ α * h (Real.log (r / a)))
      (t ^ (α - 1) * (α * h (Real.log (t / a)) + h' (Real.log (t / a)))) t := by
  have hlog : HasDerivAt (fun r => Real.log (r / a)) (1 / a / (t / a)) t :=
    ((hasDerivAt_id t).div_const a).log (div_pos ht ha).ne'
  have hcomp := hh.comp t hlog
  have hpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')
  refine (hpow.mul hcomp).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_sub_one ht.ne']
  field_simp

/-- The Rayleigh bound on wide shells tends to `α^p`:
`(1 - δ_k)^{-|s-p|} (α^p (L_k - 2) + C)/(L_k - 2) → α^p` when `R_k/r_k → ∞`, with
`L_k = log(R_k/r_k)/2` and `δ_k = (R_k/r_k)^{-1/4}`. -/
theorem converse_bound_tendsto {α p s C : ℝ} {ratio : ℕ → ℝ}
    (hratio : Tendsto ratio atTop atTop) :
    Tendsto (fun k => (1 - ratio k ^ (-(1 / 4 : ℝ))) ^ (-|s - p|) *
      ((α ^ p * (Real.log (ratio k) / 2 - 2) + C) / (Real.log (ratio k) / 2 - 2)))
      atTop (𝓝 (α ^ p)) := by
  have hδ : Tendsto (fun k => ratio k ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hratio
  have h1 : Tendsto (fun k => (1 - ratio k ^ (-(1 / 4 : ℝ))) ^ (-|s - p|)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hδ
    rw [sub_zero] at h
    have hc := (Real.continuousAt_rpow_const 1 (-|s - p|) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at hc
    exact hc.comp h
  have hL : Tendsto (fun k => Real.log (ratio k) / 2 - 2) atTop atTop := by
    have h := (Real.tendsto_log_atTop.comp hratio).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h' := tendsto_atTop_add_const_right _ (-2) h
    simpa [sub_eq_add_neg, Function.comp_def] using h'
  have h2 : Tendsto (fun k => (α ^ p * (Real.log (ratio k) / 2 - 2) + C) /
      (Real.log (ratio k) / 2 - 2)) atTop (𝓝 (α ^ p)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => α ^ p) atTop (𝓝 (α ^ p))).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).div_atTop hL)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with k hk
    rw [add_div, mul_div_cancel_right₀ _ hk.ne']
  have h3 := h1.mul h2
  rwa [one_mul] at h3

/-- If `a ≤ c ≤ B_k` and `B_k → a`, then `c = a`. -/
theorem eq_of_lower_of_tendsto {c a : ℝ} {B : ℕ → ℝ} (hlow : a ≤ c) (hup : ∀ k, c ≤ B k)
    (hB : Tendsto B atTop (𝓝 a)) : c = a :=
  le_antisymm (ge_of_tendsto' hB hup) hlow

/-! ### Assembly of the characterization -/

/-- The logical assembly of the Main Theorem: Theorem 1 (`M₀ < ∞ ⇒ c_p(n) > 0`), Theorems 2–3
(`M₀ < ∞ ⇒ c_p(s) > ((s-n)/p)^p`) and Theorem 4 (`M₀ = ∞ ⇒ c_p(n) = 0`,
`c_p(s) = ((s-n)/p)^p`) give `M₀ < ∞ ⇔ c_p(n) > 0 ⇔ c_p(s) > ((s-n)/p)^p`. -/
theorem characterization_of_components {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) {p s : ℝ}
    (hT1 : maxModulus Ω < ⊤ → 0 < weightedHardyConst Ω p n)
    (hT23 : maxModulus Ω < ⊤ → ((s - n) / p) ^ p < weightedHardyConst Ω p s)
    (hT4 : maxModulus Ω = ⊤ →
      weightedHardyConst Ω p n = 0 ∧ weightedHardyConst Ω p s = ((s - n) / p) ^ p) :
    (maxModulus Ω < ⊤ ↔ 0 < weightedHardyConst Ω p n) ∧
      (maxModulus Ω < ⊤ ↔ ((s - n) / p) ^ p < weightedHardyConst Ω p s) := by
  refine ⟨⟨hT1, fun h => ?_⟩, ⟨hT23, fun h => ?_⟩⟩
  · by_contra hM
    rw [not_lt, top_le_iff] at hM
    rw [(hT4 hM).1] at h
    exact lt_irrefl 0 h
  · by_contra hM
    rw [not_lt, top_le_iff] at hM
    rw [(hT4 hM).2] at h
    exact lt_irrefl _ h

end

end AvkhadievWeightedHardyThreshold
