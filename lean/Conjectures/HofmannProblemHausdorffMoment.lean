import Mathlib

/-!
# The Hofmann problem for composite Hausdorff moment operators

D. Gerth and B. Hofmann, *Open questions asked to analysis and numerics concerning the
Hausdorff moment problem* (Eurasian J. Math. Comput. Appl. 10(1) (2022) 40-50,
arXiv:2206.04127v1), Open Question 2: is `A x = y` with `A = B^(H) ∘ J : L²(0,1) → ℓ²`,
`[B^(H) z]_j = ∫₀¹ t^(j-1) z(t) dt`, `[J x](s) = ∫₀ˢ x`, moderately or exponentially ill-posed?

Answer (paper): with `T_α = D_α B^(H)`, `D_α = diag(j^(-α))`,
`-log σ_i(T_α) / √i → π √α`, `σ_{i+2}(T_1) ≤ σ_i(A) ≤ 2 σ_{i-1}(T_1)`, hence
`-log σ_i(A) / √i → π`: not moderately ill-posed, exponentially ill-posed with exponent
`θ = 1/2` and with no exponent `θ > 1/2`.

## Contents

* Approximation numbers `approxNum T n = inf {‖T - K‖ : rank K ≤ n}` of bounded operators
  between normed spaces (for compact operators between Hilbert spaces this is `σ_{n+1}(T)`):
  `approxNum_le`, `le_approxNum`, `approxNum_antitone`, `approxNum_add_rank_le` (rank-`k`
  interlacing), `approxNum_comp_left_le`, `approxNum_comp_right_le`, `approxNum_neg`, and the
  min-max lower bound `le_approxNum_of_subspace`.
* Abstract interlacing: `interlacing` (`A = R + M S* T`, `T = P + S S* T`), its `k = 1` case
  `hofmann_interlacing_J`, and `sobolev_interlacing` for `B^(H) ∘ E^k`.
* Moment identities for continuous `x`: `mom_vol` (`[B J x]_j = ([B x]_1 - [B x]_{j+1}) / j`),
  `mom_volR` (Cesàro adjoint: `B C* = D_1 B`), `mom_vol_iter` (exact formula for `B J^k`),
  `tail_weight`, and the diagonal bounds `pow_le_rising`, `rising_le_pow_mul_factorial`,
  `diag_weight_bounds` (`1/k! ≤ (j+k)^k / (j)_k ≤ (1+k)^k`).
* Mellin symbol: `Gamma_half_normSq` (`|Γ(1/2 + iξ)|² = π / cosh(πξ)`) and `sech_bounds`.
* Sampling and phase-space arithmetic: `gaussian_tail_window`, `sampling_identities`,
  `aliasing_gap`, `alias_sum_le`, `lattice_orthogonal`, `sum_range_cast`, `sum_range_reverse`,
  `upper_rank_count`, `upper_rank_count_le`, `lower_count_identity`.
* Asymptotic calculus: `lower_rate_of_rank_bounds`, `upper_rate_of_subspace_bounds`,
  `tendsto_rate`, `rate_constant`, `weighted_rate`, `tendsto_sqrt_shift`, `rate_transfer`,
  `eventually_lt_rpow_of_rate`, `not_moderately_illposed`, `exponentially_illposed_half`,
  `not_illposed_beyond_half`, and the combined `hofmann_problem_resolution`.

## Scope

Formally proved here: everything listed above. The interlacing theorems are stated for
abstract bounded operators satisfying the operator identities; the identities themselves are
proved here only coordinatewise for continuous `x` (`mom_vol`, `mom_vol_iter`, `mom_volR`).
The asymptotic theorems take as hypotheses the two phase-space estimates of the paper.

Proved in `paper.tex`, not formalized: that `T_α`, `A` are compact operators on
`L²(0,1) → ℓ²` and that approximation numbers equal singular values; the unitary Mellin
representation of `T_α`; the Gaussian-windowed Shannon sampling lemma (Poisson summation);
the operator-norm estimates giving the rank bound `σ_{N+1}(T_α) ≤ C(L) e^(-L/2)`; the
wave-packet subspace giving `σ_N(T_α) ≥ c e^(-L/2)`; extension of the coordinate identities
from continuous functions to `L²(0,1)`; and the Sobolev-space bounds for `E^k`.
-/

namespace HofmannProblemHausdorffMoment

open MeasureTheory Filter Topology Finset

noncomputable section

universe u

/-! ## Approximation numbers -/

section ApproximationNumbers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- `K` has rank at most `n`. -/
def RankLE (K : E →L[𝕜] F) (n : ℕ) : Prop :=
  LinearMap.rank (K : E →ₗ[𝕜] F) ≤ n

theorem rankLE_zero (n : ℕ) : RankLE (0 : E →L[𝕜] F) n := by
  simp [RankLE]

theorem RankLE.mono {K : E →L[𝕜] F} {n m : ℕ} (h : RankLE K n) (hnm : n ≤ m) : RankLE K m :=
  le_trans h (by exact_mod_cast hnm)

theorem RankLE.add {K R : E →L[𝕜] F} {n k : ℕ} (hK : RankLE K n) (hR : RankLE R k) :
    RankLE (K + R) (n + k) := by
  unfold RankLE at *
  rw [ContinuousLinearMap.toLinearMap_add, Nat.cast_add]
  exact (LinearMap.rank_add_le _ _).trans (add_le_add hK hR)

theorem RankLE.comp_left {K : E →L[𝕜] F} {n : ℕ} (hK : RankLE K n) (S : F →L[𝕜] G) :
    RankLE (S.comp K) n := by
  unfold RankLE at *
  rw [ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.rank_comp_le_right _ _).trans hK

theorem RankLE.comp_right {K : F →L[𝕜] G} {n : ℕ} (hK : RankLE K n) (U : E →L[𝕜] F) :
    RankLE (K.comp U) n := by
  unfold RankLE at *
  rw [ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.rank_comp_le_left _ _).trans hK

theorem RankLE.neg {K : E →L[𝕜] F} {n : ℕ} (hK : RankLE K n) : RankLE (-K) n := by
  have h : -K = (-ContinuousLinearMap.id 𝕜 F).comp K := by ext; simp
  rw [h]
  exact hK.comp_left _

/-- Approximation numbers. For compact operators between Hilbert spaces,
`approxNum T n = σ_{n+1}(T)`. -/
def approxNum (T : E →L[𝕜] F) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ K : E →L[𝕜] F, RankLE K n ∧ ‖T - K‖ = r}

private theorem approxSet_nonempty (T : E →L[𝕜] F) (n : ℕ) :
    {r : ℝ | ∃ K : E →L[𝕜] F, RankLE K n ∧ ‖T - K‖ = r}.Nonempty :=
  ⟨_, 0, rankLE_zero n, rfl⟩

private theorem approxSet_bddBelow (T : E →L[𝕜] F) (n : ℕ) :
    BddBelow {r : ℝ | ∃ K : E →L[𝕜] F, RankLE K n ∧ ‖T - K‖ = r} :=
  ⟨0, by rintro r ⟨K, -, rfl⟩; exact norm_nonneg _⟩

theorem approxNum_le (T : E →L[𝕜] F) {n : ℕ} {K : E →L[𝕜] F} (hK : RankLE K n) :
    approxNum T n ≤ ‖T - K‖ :=
  csInf_le (approxSet_bddBelow T n) ⟨K, hK, rfl⟩

theorem le_approxNum (T : E →L[𝕜] F) {n : ℕ} {c : ℝ}
    (h : ∀ K : E →L[𝕜] F, RankLE K n → c ≤ ‖T - K‖) : c ≤ approxNum T n :=
  le_csInf (approxSet_nonempty T n) (by rintro r ⟨K, hK, rfl⟩; exact h K hK)

theorem approxNum_nonneg (T : E →L[𝕜] F) (n : ℕ) : 0 ≤ approxNum T n :=
  le_approxNum T (fun _ _ => norm_nonneg _)

theorem approxNum_le_norm (T : E →L[𝕜] F) (n : ℕ) : approxNum T n ≤ ‖T‖ := by
  simpa using approxNum_le T (rankLE_zero (𝕜 := 𝕜) (E := E) (F := F) n)

theorem approxNum_antitone (T : E →L[𝕜] F) : Antitone (approxNum T) := fun _ _ hnm =>
  le_approxNum T (fun _ hK => approxNum_le T (hK.mono hnm))

/-- Transfer principle: if every rank-`n` competitor for `T` yields a rank-`m` competitor for
`T'` with error at most `c` times larger, then `a_m(T') ≤ c a_n(T)`. -/
theorem approxNum_le_mul_of {E' F' : Type u} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] (T : E →L[𝕜] F) (T' : E' →L[𝕜] F')
    {n m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ K : E →L[𝕜] F, RankLE K n →
      ∃ K' : E' →L[𝕜] F', RankLE K' m ∧ ‖T' - K'‖ ≤ c * ‖T - K‖) :
    approxNum T' m ≤ c * approxNum T n := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · obtain ⟨K', hK', hle⟩ := h 0 (rankLE_zero n)
    rw [← hc0, zero_mul] at hle ⊢
    exact (approxNum_le T' hK').trans hle
  · rw [mul_comm, ← div_le_iff₀ hcpos]
    apply le_approxNum
    intro K hK
    obtain ⟨K', hK', hle⟩ := h K hK
    rw [div_le_iff₀ hcpos, mul_comm]
    exact (approxNum_le T' hK').trans hle

theorem approxNum_comp_left_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    approxNum (S.comp T) n ≤ ‖S‖ * approxNum T n :=
  approxNum_le_mul_of T (S.comp T) (norm_nonneg S) fun K hK =>
    ⟨S.comp K, hK.comp_left S, by
      rw [← ContinuousLinearMap.comp_sub]; exact ContinuousLinearMap.opNorm_comp_le S (T - K)⟩

theorem approxNum_comp_right_le (T : F →L[𝕜] G) (U : E →L[𝕜] F) (n : ℕ) :
    approxNum (T.comp U) n ≤ ‖U‖ * approxNum T n :=
  approxNum_le_mul_of T (T.comp U) (norm_nonneg U) fun K hK =>
    ⟨K.comp U, hK.comp_right U, by
      rw [← ContinuousLinearMap.sub_comp, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le _ U⟩

/-- Rank-`k` interlacing: `σ_{i+k}(T + R) ≤ σ_i(T)` when `rank R ≤ k`. -/
theorem approxNum_add_rank_le (T R : E →L[𝕜] F) {k : ℕ} (hR : RankLE R k) (n : ℕ) :
    approxNum (T + R) (n + k) ≤ approxNum T n := by
  have h := approxNum_le_mul_of T (T + R) (n := n) (m := n + k) zero_le_one fun K hK =>
    ⟨K + R, hK.add hR, by rw [one_mul, add_sub_add_right_eq_sub]⟩
  simpa using h

private theorem approxNum_neg_le (T : E →L[𝕜] F) (n : ℕ) : approxNum (-T) n ≤ approxNum T n := by
  have h := approxNum_le_mul_of T (-T) (n := n) (m := n) zero_le_one fun K hK =>
    ⟨-K, hK.neg, by rw [one_mul, show -T - -K = -(T - K) by abel, norm_neg]⟩
  simpa using h

theorem approxNum_neg (T : E →L[𝕜] F) (n : ℕ) : approxNum (-T) n = approxNum T n := by
  refine le_antisymm (approxNum_neg_le T n) ?_
  simpa using approxNum_neg_le (-T) n

/-- Min-max lower bound: if `‖T v‖ ≥ c ‖v‖` on a subspace of dimension `> n`, then
`a_n(T) ≥ c`, i.e. `σ_{n+1}(T) ≥ c`. -/
theorem le_approxNum_of_subspace (T : E →L[𝕜] F) (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    {n : ℕ} (hV : n < Module.finrank 𝕜 V) {c : ℝ} (hc : ∀ v ∈ V, c * ‖v‖ ≤ ‖T v‖) :
    c ≤ approxNum T n := by
  apply le_approxNum
  intro K hK
  set f : V →ₗ[𝕜] F := (K : E →ₗ[𝕜] F).comp V.subtype with hf
  have hrank : Module.finrank 𝕜 (LinearMap.range f) ≤ n := by
    have h1 : LinearMap.rank f ≤ n := (LinearMap.rank_comp_le_left _ _).trans hK
    have h2 : (Module.finrank 𝕜 (LinearMap.range f) : Cardinal) = LinearMap.rank f :=
      Module.finrank_eq_rank 𝕜 (LinearMap.range f)
    exact_mod_cast h2.trans_le h1
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have h3 := f.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot] at h3
    omega
  obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hKv : K (v : E) = 0 := LinearMap.mem_ker.1 hvker
  have hvpos : 0 < ‖(v : E)‖ := norm_pos_iff.2 (by simpa using hv0)
  have h3 : c * ‖(v : E)‖ ≤ ‖(T - K) v‖ := by
    have e : (T - K) (v : E) = T v - K v := rfl
    rw [e, hKv, sub_zero]; exact hc v v.2
  have h4 : ‖(T - K) v‖ ≤ ‖T - K‖ * ‖(v : E)‖ := (T - K).le_opNorm v
  exact le_of_mul_le_mul_right (h3.trans h4) hvpos

/-! ### Abstract interlacing -/

/-- General interlacing. `A = R + M S* T` with `rank R ≤ k`, `M` invertible on the left,
and `T = P + S S* T` with `rank P ≤ k`, contractions `S, S*`. Then
`σ_{i+k}(A) ≤ c_U σ_i(T)` and `σ_{i+2k}(T) ≤ c_L σ_i(A)`. -/
theorem interlacing {A T R P : E →L[𝕜] F} {Mw Mi Sd Su : F →L[𝕜] F} {k : ℕ} {cU cL : ℝ}
    (hA : A = R + Mw.comp (Sd.comp T)) (hR : RankLE R k)
    (hT : T = P + Su.comp (Sd.comp T)) (hP : RankLE P k)
    (hMi : Mi.comp Mw = ContinuousLinearMap.id 𝕜 F)
    (hMw : ‖Mw‖ ≤ cU) (hMin : ‖Mi‖ ≤ cL) (hSd : ‖Sd‖ ≤ 1) (hSu : ‖Su‖ ≤ 1) (n : ℕ) :
    approxNum A (n + k) ≤ cU * approxNum T n ∧
      approxNum T (n + 2 * k) ≤ cL * approxNum A n := by
  have hT0 := approxNum_nonneg T n
  constructor
  · calc approxNum A (n + k) = approxNum (Mw.comp (Sd.comp T) + R) (n + k) := by
          rw [hA, add_comm]
      _ ≤ approxNum (Mw.comp (Sd.comp T)) n := approxNum_add_rank_le _ _ hR n
      _ ≤ ‖Mw‖ * approxNum (Sd.comp T) n := approxNum_comp_left_le _ _ n
      _ ≤ ‖Mw‖ * (‖Sd‖ * approxNum T n) :=
          mul_le_mul_of_nonneg_left (approxNum_comp_left_le _ _ n) (norm_nonneg _)
      _ ≤ cU * (1 * approxNum T n) :=
          mul_le_mul hMw (mul_le_mul_of_nonneg_right hSd hT0)
            (mul_nonneg (norm_nonneg _) hT0) ((norm_nonneg _).trans hMw)
      _ = cU * approxNum T n := by rw [one_mul]
  · have hX : Mw.comp (Sd.comp T) = A + -R := by rw [hA]; abel
    have hY : Sd.comp T = Mi.comp (A + -R) := by
      rw [← hX, ← ContinuousLinearMap.comp_assoc, hMi, ContinuousLinearMap.id_comp]
    have hT' : T = Su.comp (Sd.comp T) + P := by rw [add_comm]; exact hT
    have hidx : n + 2 * k = n + k + k := by ring
    have e : approxNum T (n + k + k) = approxNum (Su.comp (Sd.comp T) + P) (n + k + k) :=
      congrArg (fun X => approxNum X (n + k + k)) hT'
    calc approxNum T (n + 2 * k) = approxNum (Su.comp (Sd.comp T) + P) (n + k + k) := by
          rw [hidx, e]
      _ ≤ approxNum (Su.comp (Sd.comp T)) (n + k) := approxNum_add_rank_le _ _ hP _
      _ ≤ ‖Su‖ * approxNum (Sd.comp T) (n + k) := approxNum_comp_left_le _ _ _
      _ ≤ 1 * approxNum (Sd.comp T) (n + k) :=
          mul_le_mul_of_nonneg_right hSu (approxNum_nonneg _ _)
      _ = approxNum (Mi.comp (A + -R)) (n + k) := by rw [one_mul, hY]
      _ ≤ ‖Mi‖ * approxNum (A + -R) (n + k) := approxNum_comp_left_le _ _ _
      _ ≤ cL * approxNum A n :=
          mul_le_mul hMin (approxNum_add_rank_le _ _ hR.neg n) (approxNum_nonneg _ _)
            ((norm_nonneg _).trans hMin)

/-- Corollary 1 structure (`k = 1`, `M = diag((j+1)/j)`):
`σ_{i+1}(A) ≤ 2 σ_i(T_1)` and `σ_{i+2}(T_1) ≤ σ_i(A)` in approximation-number indexing. -/
theorem hofmann_interlacing_J {A T R P : E →L[𝕜] F} {Mw Mi Sd Su : F →L[𝕜] F}
    (hA : A = R + Mw.comp (Sd.comp T)) (hR : RankLE R 1)
    (hT : T = P + Su.comp (Sd.comp T)) (hP : RankLE P 1)
    (hMi : Mi.comp Mw = ContinuousLinearMap.id 𝕜 F)
    (hMw : ‖Mw‖ ≤ 2) (hMin : ‖Mi‖ ≤ 1) (hSd : ‖Sd‖ ≤ 1) (hSu : ‖Su‖ ≤ 1) (n : ℕ) :
    approxNum A (n + 1) ≤ 2 * approxNum T n ∧ approxNum T (n + 2) ≤ approxNum A n := by
  have h := interlacing hA hR hT hP hMi hMw hMin hSd hSu n
  refine ⟨h.1, ?_⟩
  simpa using h.2

/-- Sobolev composition: `B E^k Φ = B J^k` with `‖Φ‖ ≤ √2`, and
`B E^k = R_k + (B J^k) D_k` with `rank R_k ≤ k`, `‖D_k‖ ≤ 1`. -/
theorem sobolev_interlacing {H X : Type u} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {BE : H →L[𝕜] F} {Ak : X →L[𝕜] F} {Φ : X →L[𝕜] H} {Dk : H →L[𝕜] X} {Rk : H →L[𝕜] F}
    {k : ℕ} (hΦ : BE.comp Φ = Ak) (hΦn : ‖Φ‖ ≤ Real.sqrt 2) (hBE : BE = Rk + Ak.comp Dk)
    (hRk : RankLE Rk k) (hDk : ‖Dk‖ ≤ 1) (n : ℕ) :
    approxNum Ak n ≤ Real.sqrt 2 * approxNum BE n ∧ approxNum BE (n + k) ≤ approxNum Ak n := by
  constructor
  · rw [← hΦ]
    exact (approxNum_comp_right_le BE Φ n).trans
      (mul_le_mul_of_nonneg_right hΦn (approxNum_nonneg _ _))
  · calc approxNum BE (n + k) = approxNum (Ak.comp Dk + Rk) (n + k) := by rw [hBE, add_comm]
      _ ≤ approxNum (Ak.comp Dk) n := approxNum_add_rank_le _ _ hRk n
      _ ≤ ‖Dk‖ * approxNum Ak n := approxNum_comp_right_le _ _ n
      _ ≤ 1 * approxNum Ak n := mul_le_mul_of_nonneg_right hDk (approxNum_nonneg _ _)
      _ = approxNum Ak n := one_mul _

end ApproximationNumbers

/-! ## Moment identities -/

section Moments

/-- Hausdorff moment `[B^(H) x]_{n+1} = ∫₀¹ tⁿ x(t) dt`. -/
def mom (n : ℕ) (x : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ n * x t

/-- Volterra integration `(J x)(s) = ∫₀ˢ x`. -/
def vol (x : ℝ → ℝ) : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, x t

/-- `s ↦ ∫ₛ¹ z`; with `z(s) = y(s)/s` this is the adjoint Cesàro operator `C* y`. -/
def volR (z : ℝ → ℝ) : ℝ → ℝ := fun s => ∫ t in s..1, z t

theorem continuous_vol {x : ℝ → ℝ} (hx : Continuous x) : Continuous (vol x) :=
  continuous_iff_continuousAt.2 fun s => (hx.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt

theorem continuous_vol_iter {x : ℝ → ℝ} (hx : Continuous x) (k : ℕ) :
    Continuous (vol^[k] x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuous_vol ih

/-- Integration by parts: `[B J x]_{n+1} = ([B x]_1 - [B x]_{n+2}) / (n+1)`. -/
theorem mom_vol {x : ℝ → ℝ} (hx : Continuous x) (n : ℕ) :
    mom n (vol x) = (mom 0 x - mom (n + 1) x) / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := by
    intro t
    have h1 := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
    have e : ((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1) / ((n : ℝ) + 1) = t ^ n := by
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_eq_iff hn]; ring
    rwa [e] at h1
  have h : (∫ t in (0 : ℝ)..1, vol x t * t ^ n) =
      vol x 1 * (1 ^ (n + 1) / ((n : ℝ) + 1)) - vol x 0 * (0 ^ (n + 1) / ((n : ℝ) + 1)) -
        ∫ t in (0 : ℝ)..1, x t * (t ^ (n + 1) / ((n : ℝ) + 1)) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => (hx.integral_hasStrictDerivAt 0 t).hasDerivAt) (fun t _ => hv t)
      (hx.intervalIntegrable 0 1) ((continuous_pow n).intervalIntegrable 0 1)
  have e1 : mom n (vol x) = ∫ t in (0 : ℝ)..1, vol x t * t ^ n :=
    intervalIntegral.integral_congr (fun t _ => mul_comm _ _)
  have e2 : (∫ t in (0 : ℝ)..1, x t * (t ^ (n + 1) / ((n : ℝ) + 1))) =
      mom (n + 1) x / ((n : ℝ) + 1) := by
    rw [mom, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  have e3 : vol x 1 = mom 0 x := intervalIntegral.integral_congr (fun t _ => by simp)
  have e4 : vol x 0 = 0 := intervalIntegral.integral_same
  rw [e1, h, e2, e3, e4]
  ring

/-- Cesàro adjoint: `∫₀¹ tⁿ (∫ₜ¹ z) dt = ∫₀¹ tⁿ (t z(t)) dt / (n+1)`, i.e. `B C* = D_1 B`. -/
theorem mom_volR {z : ℝ → ℝ} (hz : Continuous z) (n : ℕ) :
    mom n (volR z) = mom n (fun t => t * z t) / ((n : ℝ) + 1) := by
  have hsplit : ∀ s, volR z s = mom 0 z - vol z s := by
    intro s
    have h := intervalIntegral.integral_interval_sub_left (μ := volume)
      (hz.intervalIntegrable 0 1) (hz.intervalIntegrable 0 s)
    have e : mom 0 z = ∫ t in (0 : ℝ)..1, z t :=
      intervalIntegral.integral_congr (fun t _ => by simp)
    rw [e]
    exact h.symm
  have hc : Continuous (vol z) := continuous_vol hz
  have hp : ∫ t in (0 : ℝ)..1, t ^ n = 1 / ((n : ℝ) + 1) := by simp [integral_pow]
  have e1 : mom n (volR z) = mom 0 z * (∫ t in (0 : ℝ)..1, t ^ n) - mom n (vol z) := by
    show (∫ t in (0 : ℝ)..1, t ^ n * volR z t) =
      mom 0 z * (∫ t in (0 : ℝ)..1, t ^ n) - ∫ t in (0 : ℝ)..1, t ^ n * vol z t
    have hA : IntervalIntegrable (fun t : ℝ => mom 0 z * t ^ n) volume 0 1 :=
      (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 1
    have hB : IntervalIntegrable (fun t : ℝ => t ^ n * vol z t) volume 0 1 :=
      ((continuous_pow n).mul hc).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hA hB]
    exact intervalIntegral.integral_congr (fun t _ => by simp only [hsplit t]; ring)
  have e2 : mom n (fun t => t * z t) = mom (n + 1) z :=
    intervalIntegral.integral_congr (fun t _ => by simp only; ring)
  rw [e1, mom_vol hz n, hp, e2]
  ring

theorem continuous_mom_integrand (n : ℕ) {x : ℝ → ℝ} (hx : Continuous x) :
    Continuous fun t : ℝ => t ^ n * x t := (continuous_pow n).mul hx

/-- Rising factorial `(a)_k = a (a+1) ⋯ (a+k-1)`. -/
def rising (a : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (a + i)

theorem rising_zero (a : ℝ) : rising a 0 = 1 := by simp [rising]

theorem rising_succ (a : ℝ) (k : ℕ) : rising a (k + 1) = rising a k * (a + k) := by
  simp [rising, Finset.prod_range_succ]

theorem rising_succ' (a : ℝ) (k : ℕ) : rising a (k + 1) = a * rising (a + 1) k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [rising_succ, ih, rising_succ]
    push_cast
    ring

theorem rising_one (a : ℝ) : rising a 1 = a := by simp [rising]

theorem rising_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rising a k :=
  Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg i)

/-- Exact formula for `B J^k`: with `j = n + 1`,
`[B J^k x]_j = Σ_{r<k} (-1)^r / (j)_{r+1} [B J^{k-1-r} x]_1 + (-1)^k / (j)_k [B x]_{j+k}`.
The sum is a rank-`≤ k` operator. -/
theorem mom_vol_iter {x : ℝ → ℝ} (hx : Continuous x) (k n : ℕ) :
    mom n (vol^[k] x) =
      (∑ r ∈ Finset.range k,
          (-1 : ℝ) ^ r / rising ((n : ℝ) + 1) (r + 1) * mom 0 (vol^[k - 1 - r] x)) +
        (-1 : ℝ) ^ k / rising ((n : ℝ) + 1) k * mom (n + k) x := by
  induction k generalizing n with
  | zero => simp [rising_zero]
  | succ k ih =>
    have hy := continuous_vol_iter hx k
    have ih' := ih (n + 1)
    push_cast at ih'
    rw [Function.iterate_succ_apply', mom_vol hy n, ih', Finset.sum_range_succ']
    have hterm : ∀ r ∈ Finset.range k,
        (-1 : ℝ) ^ (r + 1) / rising ((n : ℝ) + 1) (r + 1 + 1) *
            mom 0 (vol^[k + 1 - 1 - (r + 1)] x) =
          -((-1 : ℝ) ^ r / rising ((n : ℝ) + 1 + 1) (r + 1) * mom 0 (vol^[k - 1 - r] x)) /
            ((n : ℝ) + 1) := by
      intro r _
      rw [show k + 1 - 1 - (r + 1) = k - 1 - r by omega, rising_succ' _ (r + 1), ← div_div]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib,
      show k + 1 - 1 - 0 = k by omega, show n + (k + 1) = n + 1 + k by omega,
      rising_succ' _ k, ← div_div]
    simp only [pow_zero, zero_add, rising_one]
    ring

/-- The tail term `(-1)^k/(j)_k [B x]_{j+k}` equals `(-1)^k w_k(j) [T_k x]_{j+k}` with
`w_k(j) = (j+k)^k / (j)_k` and `[T_k x]_{j+k} = (j+k)^{-k} [B x]_{j+k}`. -/
theorem tail_weight {j : ℝ} (hj : 0 < j) (k : ℕ) (m : ℝ) :
    (-1 : ℝ) ^ k / rising j k * m = (-1) ^ k * ((j + k) ^ k / rising j k) * (m / (j + k) ^ k) := by
  have h : (j + k) ^ k ≠ 0 := by positivity
  calc (-1 : ℝ) ^ k / rising j k * m
      = (-1) ^ k * ((j + k) ^ k / (j + k) ^ k) / rising j k * m := by rw [div_self h, mul_one]
    _ = _ := by ring

theorem pow_le_rising {j : ℝ} (hj : 0 ≤ j) (k : ℕ) : j ^ k ≤ rising j k := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih =>
    rw [rising_succ, pow_succ]
    exact mul_le_mul ih (le_add_of_nonneg_right (Nat.cast_nonneg k)) hj
      ((pow_nonneg hj k).trans ih)

theorem rising_le_pow_mul_factorial {j : ℝ} (hj : 1 ≤ j) (k : ℕ) :
    rising j k ≤ j ^ k * k.factorial := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih =>
    rw [rising_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : j + k ≤ j * (k + 1) := by nlinarith [mul_nonneg (sub_nonneg.2 hj) hk]
    calc rising j k * (j + k) ≤ (j ^ k * k.factorial) * (j * (k + 1)) :=
          mul_le_mul ih h1 (by linarith) (mul_nonneg (pow_nonneg (by linarith) k)
            (Nat.cast_nonneg _))
      _ = j ^ k * j * (((k + 1 : ℕ) : ℝ) * k.factorial) := by push_cast; ring

/-- Diagonal weights of the iterated interlacing: `1/k! ≤ (j+k)^k / (j)_k ≤ (1+k)^k`. -/
theorem diag_weight_bounds {j : ℝ} (hj : 1 ≤ j) (k : ℕ) :
    1 / (k.factorial : ℝ) ≤ (j + k) ^ k / rising j k ∧
      (j + k) ^ k / rising j k ≤ (1 + k) ^ k := by
  have hj0 : (0 : ℝ) < j := by linarith
  have hR := rising_pos hj0 k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  constructor
  · rw [div_le_div_iff₀ hf hR, one_mul]
    calc rising j k ≤ j ^ k * k.factorial := rising_le_pow_mul_factorial hj k
      _ ≤ (j + k) ^ k * k.factorial :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj0.le (by linarith) k) hf.le
  · rw [div_le_iff₀ hR]
    calc (j + k) ^ k ≤ ((1 + k) * j) ^ k :=
          pow_le_pow_left₀ (by linarith) (by nlinarith [mul_nonneg hk0 (sub_nonneg.2 hj)]) k
      _ = (1 + k) ^ k * j ^ k := by rw [mul_pow]
      _ ≤ (1 + k) ^ k * rising j k :=
          mul_le_mul_of_nonneg_left (pow_le_rising hj0.le k) (by positivity)

end Moments

/-! ## Mellin symbol -/

section Mellin

/-- `|Γ(1/2 + iξ)|² = π / cosh(πξ)` (Euler reflection). -/
theorem Gamma_half_normSq (ξ : ℝ) :
    Complex.normSq (Complex.Gamma (1 / 2 + ξ * Complex.I)) =
      Real.pi / Real.cosh (Real.pi * ξ) := by
  set s : ℂ := 1 / 2 + ξ * Complex.I with hs
  have h1 : 1 - s = (starRingEnd ℂ) s := by
    rw [hs, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  rw [h1, Complex.Gamma_conj, Complex.mul_conj] at hrefl
  have hsin : Complex.sin (↑Real.pi * s) = ↑(Real.cosh (Real.pi * ξ)) := by
    have e : (↑Real.pi : ℂ) * s = ↑Real.pi / 2 + (↑(Real.pi * ξ) : ℂ) * Complex.I := by
      rw [hs]; push_cast; ring
    rw [e, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
      Complex.ofReal_cosh]
    ring
  rw [hsin] at hrefl
  exact_mod_cast hrefl

/-- `π e^{-π|ξ|} ≤ π / cosh(πξ) ≤ 2π e^{-π|ξ|}`. -/
theorem sech_bounds (ξ : ℝ) :
    Real.pi * Real.exp (-(Real.pi * |ξ|)) ≤ Real.pi / Real.cosh (Real.pi * ξ) ∧
      Real.pi / Real.cosh (Real.pi * ξ) ≤ 2 * Real.pi * Real.exp (-(Real.pi * |ξ|)) := by
  have ht : Real.cosh (Real.pi * ξ) = Real.cosh (Real.pi * |ξ|) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos]
  rw [ht]
  set t := Real.pi * |ξ| with htdef
  have ht0 : 0 ≤ t := by positivity
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hce : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hpos1 : 0 < Real.exp (-t) := Real.exp_pos _
  have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsq : Real.exp (-t) * Real.exp (-t) ≤ 1 := mul_le_one₀ hle1 hpos1.le hle1
  have hpos2 : 0 ≤ Real.exp (-t) * Real.exp (-t) := by positivity
  constructor
  · rw [le_div_iff₀ hc, hce]
    have e : Real.pi * Real.exp (-t) * ((Real.exp t + Real.exp (-t)) / 2) =
        Real.pi * (Real.exp (-t) * Real.exp t + Real.exp (-t) * Real.exp (-t)) / 2 := by ring
    rw [e, he]
    nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ hc, hce]
    have e : 2 * Real.pi * Real.exp (-t) * ((Real.exp t + Real.exp (-t)) / 2) =
        Real.pi * (Real.exp (-t) * Real.exp t + Real.exp (-t) * Real.exp (-t)) := by ring
    rw [e, he]
    nlinarith [Real.pi_pos]

end Mellin

/-! ## Sampling and phase-space arithmetic -/

section Sampling

/-- Gaussian tail (Lemma 3), on every window `[a, a+R]`:
`∫_a^{a+R} e^{-t²/2} dt ≤ e^{-a²/2} ∫₀^∞ e^{-u²/2} du`. -/
theorem gaussian_tail_window {a : ℝ} (ha : 0 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in a..a + R, Real.exp (-(1 / 2) * t ^ 2) ≤
      Real.exp (-(1 / 2) * a ^ 2) * (Real.sqrt (Real.pi / (1 / 2)) / 2) := by
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := R)
    (fun t => Real.exp (-(1 / 2) * t ^ 2)) a
  simp only [zero_add] at hshift
  rw [add_comm R a] at hshift
  rw [← hshift]
  calc ∫ u in (0 : ℝ)..R, Real.exp (-(1 / 2) * (u + a) ^ 2)
      ≤ ∫ u in (0 : ℝ)..R, Real.exp (-(1 / 2) * a ^ 2) * Real.exp (-(1 / 2) * u ^ 2) := by
        apply intervalIntegral.integral_mono_on hR
        · exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-(1 / 2) * (u + a) ^ 2)
            ).intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun u : ℝ =>
            Real.exp (-(1 / 2) * a ^ 2) * Real.exp (-(1 / 2) * u ^ 2)).intervalIntegrable _ _
        · intro u hu
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          nlinarith [mul_nonneg ha hu.1]
    _ = Real.exp (-(1 / 2) * a ^ 2) * ∫ u in (0 : ℝ)..R, Real.exp (-(1 / 2) * u ^ 2) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ Real.exp (-(1 / 2) * a ^ 2) * (Real.sqrt (Real.pi / (1 / 2)) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [← integral_gaussian_Ioi (1 / 2), intervalIntegral.integral_of_le hR]
        apply setIntegral_mono_set
        · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
        · exact ae_of_all _ (fun u => (Real.exp_pos _).le)
        · exact Set.Ioc_subset_Ioi_self.eventuallyLE

/-- Parameter identities of the sampling lemma with `γ = δ²Ξ²/(8L)`, `W = 4L/(δΞ)`:
the passband exponent `(δΞ/2)²/(2γ)` equals `L`, and `γ W² = 2L`. -/
theorem sampling_identities {Ξ δ L : ℝ} (hΞ : 0 < Ξ) (hδ : 0 < δ) (hL : 0 < L) :
    (δ * Ξ / 2) ^ 2 / (2 * (δ ^ 2 * Ξ ^ 2 / (8 * L))) = L ∧
      (δ ^ 2 * Ξ ^ 2 / (8 * L)) * (4 * L / (δ * Ξ)) ^ 2 = 2 * L := by
  have h1 : δ * Ξ ≠ 0 := by positivity
  have h2 : L ≠ 0 := hL.ne'
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Aliasing gap: with `2π/h = 2(1+δ)Ξ` and `Ω = (1+δ/2)Ξ`, every alias `ℓ ≠ 0` of a frequency
`|ξ| ≤ Ξ` lies at distance at least `|ℓ| δΞ/2` beyond the passband edge `Ω`. -/
theorem aliasing_gap {Ξ δ ξ : ℝ} (hΞ : 0 < Ξ) (hδ : 0 < δ) (hξ : |ξ| ≤ Ξ) {ℓ : ℤ}
    (hℓ : ℓ ≠ 0) :
    |(ℓ : ℝ)| * (δ * Ξ / 2) ≤ |ξ + 2 * (1 + δ) * Ξ * ℓ| - (1 + δ / 2) * Ξ := by
  have hl : (1 : ℝ) ≤ |(ℓ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hℓ
  have hc : |2 * (1 + δ) * Ξ * (ℓ : ℝ)| = 2 * (1 + δ) * Ξ * |(ℓ : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + δ) * Ξ)]
  have htri : |2 * (1 + δ) * Ξ * (ℓ : ℝ)| ≤ |ξ + 2 * (1 + δ) * Ξ * ℓ| + |ξ| := by
    have h := abs_add_le (ξ + 2 * (1 + δ) * Ξ * ℓ) (-ξ)
    rw [abs_neg] at h
    calc |2 * (1 + δ) * Ξ * (ℓ : ℝ)| = |ξ + 2 * (1 + δ) * Ξ * ℓ + -ξ| := by
          congr 1; ring
      _ ≤ _ := h
  rw [hc] at htri
  nlinarith [mul_nonneg hΞ.le (sub_nonneg.2 hl),
    mul_nonneg (mul_nonneg hΞ.le hδ.le) (sub_nonneg.2 hl), mul_pos hΞ hδ]

/-- Aliasing sum: `Σ_{ℓ=1}^{N} e^{-ℓ² L} ≤ (3/2) e^{-L}` for `L ≥ 2`. -/
theorem alias_sum_le {L : ℝ} (hL : 2 ≤ L) (N : ℕ) :
    ∑ ℓ ∈ Finset.range N, Real.exp (-(((ℓ : ℝ) + 1) ^ 2 * L)) ≤ 3 / 2 * Real.exp (-L) := by
  set q := Real.exp (-L) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq3 : q ≤ 1 / 3 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h3 : q ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg] at h3
    calc q ≤ (Real.exp 2)⁻¹ := h3
      _ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hterm : ∀ ℓ ∈ Finset.range N, Real.exp (-(((ℓ : ℝ) + 1) ^ 2 * L)) ≤ q * q ^ ℓ := by
    intro ℓ _
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ L),
      mul_nonneg h0 (by linarith : (0 : ℝ) ≤ L)]
  calc ∑ ℓ ∈ Finset.range N, Real.exp (-(((ℓ : ℝ) + 1) ^ 2 * L))
      ≤ ∑ ℓ ∈ Finset.range N, q * q ^ ℓ := Finset.sum_le_sum hterm
    _ = q * ∑ ℓ ∈ Finset.range N, q ^ ℓ := by rw [Finset.mul_sum]
    _ ≤ q * (q ^ 0 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ hq0
        rw [Finset.range_eq_Ico]
        exact geom_sum_Ico_le_of_lt_one hq0 (by linarith)
    _ ≤ 3 / 2 * q := by
        rw [pow_zero]
        have h1q : 0 < 1 - q := by linarith
        rw [mul_one_div, div_le_iff₀ h1q]
        nlinarith [mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ 1 / 3 - q)]

/-- Orthogonality of the lattice `(2π/P)ℤ` on an interval of length `P`. -/
theorem lattice_orthogonal {P : ℝ} (hP : 0 < P) {n : ℤ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..P, Complex.exp (2 * Real.pi * Complex.I * n / P * u) = 0 := by
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hc : (2 * Real.pi * Complex.I * n / P : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.2 hn)) hPc
  rw [integral_exp_mul_complex hc]
  have e : (2 * Real.pi * Complex.I * n / P : ℂ) * P = n * (2 * Real.pi * Complex.I) := by
    rw [div_mul_cancel₀ _ hPc]; ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem sum_range_cast (M : ℕ) : ∑ m ∈ Finset.range M, (m : ℝ) = (M : ℝ) * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_reverse (M : ℕ) :
    ∑ m ∈ Finset.range M, ((M : ℝ) - m) = (M : ℝ) * (M + 1) / 2 := by
  rw [Finset.sum_sub_distrib, sum_range_cast]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Rank count of the upper bound: blocks `m = 0, …, M-1` with cutoff
`Ξ_m = L (M - m)/(Mπ)`, length `Δ = L/(2αM)`, step `h_m = π/((1+δ)Ξ_m)` and window
`W_m = 4L/(δΞ_m)` contribute `(Δ + 2W_m)/h_m + 3`; with the first coordinate this totals
`(1+δ)(1+1/M) L²/(4απ²) + 8(1+δ) M L/(πδ) + 3M + 1`. -/
theorem upper_rank_count {α L δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {M : ℕ}
    (hM : 0 < M) :
    1 + ∑ m ∈ Finset.range M,
        ((L / (2 * α * M) + 2 * (4 * L / (δ * (L * (M - m) / (M * Real.pi))))) /
          (Real.pi / ((1 + δ) * (L * (M - m) / (M * Real.pi)))) + 3) =
      (1 + δ) * (1 + 1 / (M : ℝ)) * L ^ 2 / (4 * α * Real.pi ^ 2) +
        8 * (1 + δ) * M * L / (Real.pi * δ) + 3 * M + 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hterm : ∀ m ∈ Finset.range M,
      (L / (2 * α * M) + 2 * (4 * L / (δ * (L * (M - m) / (M * Real.pi))))) /
          (Real.pi / ((1 + δ) * (L * (M - m) / (M * Real.pi)))) + 3 =
        (1 + δ) * L ^ 2 / (2 * α * M ^ 2 * Real.pi ^ 2) * ((M : ℝ) - m) +
          (8 * (1 + δ) * L / (Real.pi * δ) + 3) := by
    intro m hm
    have hmM : (m : ℝ) < M := by exact_mod_cast Finset.mem_range.1 hm
    have hd : (M : ℝ) - m ≠ 0 := by linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_reverse]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- With `L = t³`, `δ = 1/t`, `t ≤ M ≤ t + 1`, `t ≥ 2`, the rank count is at most
`t⁶/(4απ²) + (3/(4απ²) + 18/π + 1) t⁵`, i.e. `L²/(4απ²) + O(L^{5/3})`. -/
theorem upper_rank_count_le {α t : ℝ} (hα : 0 < α) (ht : 2 ≤ t) {M : ℕ} (hM1 : t ≤ M)
    (hM2 : (M : ℝ) ≤ t + 1) :
    (1 + 1 / t) * (1 + 1 / (M : ℝ)) * (t ^ 3) ^ 2 / (4 * α * Real.pi ^ 2) +
        8 * (1 + 1 / t) * M * t ^ 3 / (Real.pi * (1 / t)) + 3 * M + 1 ≤
      t ^ 6 / (4 * α * Real.pi ^ 2) + (3 / (4 * α * Real.pi ^ 2) + 18 / Real.pi + 1) * t ^ 5 := by
  have ht0 : 0 < t := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hpi := Real.pi_pos
  have hA : 0 < 4 * α * Real.pi ^ 2 := by positivity
  -- first term
  have h1 : (1 + 1 / t) * (1 + 1 / (M : ℝ)) ≤ 1 + 3 / t := by
    have hinvM : 1 / (M : ℝ) ≤ 1 / t := one_div_le_one_div_of_le ht0 hM1
    have hinv : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht
    have hinv0 : 0 ≤ 1 / t := by positivity
    have hab : 1 / t * (1 / (M : ℝ)) ≤ 1 / t * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hinv0
    have e3 : 3 / t = 3 * (1 / t) := by ring
    rw [e3]
    nlinarith
  have hT1 : (1 + 1 / t) * (1 + 1 / (M : ℝ)) * (t ^ 3) ^ 2 / (4 * α * Real.pi ^ 2) ≤
      t ^ 6 / (4 * α * Real.pi ^ 2) + 3 / (4 * α * Real.pi ^ 2) * t ^ 5 := by
    have e : t ^ 6 / (4 * α * Real.pi ^ 2) + 3 / (4 * α * Real.pi ^ 2) * t ^ 5 =
        (1 + 3 / t) * (t ^ 3) ^ 2 / (4 * α * Real.pi ^ 2) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hA.le
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  -- second term
  have hT2 : 8 * (1 + 1 / t) * M * t ^ 3 / (Real.pi * (1 / t)) ≤ 18 / Real.pi * t ^ 5 := by
    have e : 8 * (1 + 1 / t) * M * t ^ 3 / (Real.pi * (1 / t)) =
        8 * (t + 1) * M * t ^ 3 / Real.pi := by
      field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi]
    have hM3 : (t + 1) * (M : ℝ) ≤ (3 * t / 2) * (3 * t / 2) := by
      apply mul_le_mul (by linarith) (by linarith) hMpos.le (by linarith)
    have ht3 : 0 ≤ t ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hM3 ht3]
  -- third term
  have hT3 : 3 * (M : ℝ) + 1 ≤ t ^ 5 := by
    have h5 : 16 * t ≤ t ^ 5 := by
      have h4 : (16 : ℝ) ≤ t ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
      nlinarith
    nlinarith
  linarith [hT1, hT2, hT3]

/-- Phase-space count of the lower bound: blocks `m = 2, …, M-1` with frequency half-width
`(L/(πM))(M - m - ε)` and period `P = (1 - 6ε) L/(2αM)` give
`Σ (P/π)(L/(πM))(M-m-ε) = (1-6ε)(M-2)(M-1-2ε)/M² · L²/(4απ²)`. -/
theorem lower_count_identity {α L ε : ℝ} (hα : 0 < α) {M : ℕ} (hM : 2 ≤ M) :
    ∑ q ∈ Finset.range (M - 2),
        ((1 - 6 * ε) * (L / (2 * α * M)) / Real.pi) * (L / (Real.pi * M)) * ((q : ℝ) + 1 - ε) =
      (1 - 6 * ε) * ((M : ℝ) - 2) * ((M : ℝ) - 1 - 2 * ε) / (M : ℝ) ^ 2 *
        (L ^ 2 / (4 * α * Real.pi ^ 2)) := by
  have hM' : (0 : ℝ) < M := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hcast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
    rw [Nat.cast_sub hM]; norm_num
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_range_cast]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcast]
  field_simp
  ring

end Sampling

/-! ## Asymptotic calculus -/

section Asymptotics

open Real

/-- Upper estimate ⇒ rate from below: if `(a + η) L² ≤ n` forces `σ n ≤ e^{-(1-η)L/2}`
for all large `L`, then `-log σ n ≥ (1/(2√a) - ε) √n` eventually. -/
theorem lower_rate_of_rank_bounds {σ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hσ : ∀ n, 0 < σ n)
    (h : ∀ η > 0, ∃ L0 : ℝ, ∀ L ≥ L0, ∀ n : ℕ,
      (a + η) * L ^ 2 ≤ n → σ n ≤ exp (-((1 - η) * L / 2))) :
    ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0, (1 / (2 * √a) - ε) * √(n : ℝ) ≤ -log (σ n) := by
  intro ε hε
  have hcont : ContinuousAt (fun η : ℝ => (1 - η) / (2 * √(a + η))) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have : 0 < √(a + 0) := Real.sqrt_pos.2 (by linarith)
    positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hcont ε hε
  set η := min (δ / 2) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hfη : dist ((1 - η) / (2 * √(a + η))) ((1 - 0) / (2 * √(a + 0))) < ε := hδf hηδ
  rw [Real.dist_eq, sub_zero, add_zero] at hfη
  have hfge : 1 / (2 * √a) - ε ≤ (1 - η) / (2 * √(a + η)) := by
    have := neg_abs_le ((1 - η) / (2 * √(a + η)) - 1 / (2 * √a))
    linarith
  obtain ⟨L0, hL0⟩ := h η hη
  set L1 := max L0 0 with hL1def
  have haη : 0 < a + η := by linarith
  refine ⟨⌈(a + η) * L1 ^ 2⌉₊, fun n hn => ?_⟩
  have hn' : (a + η) * L1 ^ 2 ≤ n := Nat.ceil_le.1 hn
  set L := √(n : ℝ) / √(a + η) with hLdef
  have hsq : (a + η) * L ^ 2 = n := by
    rw [hLdef, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt haη.le]
    field_simp
  have hL1 : L1 ≤ L := by
    rw [hLdef, le_div_iff₀ (Real.sqrt_pos.2 haη)]
    calc L1 * √(a + η) = √((a + η) * L1 ^ 2) := by
          rw [Real.sqrt_mul haη.le, Real.sqrt_sq (le_max_right _ _), mul_comm]
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hn'
  have hσn := hL0 L ((le_max_left _ _).trans hL1) n hsq.le
  have hlog : log (σ n) ≤ -((1 - η) * L / 2) := (Real.log_le_iff_le_exp (hσ n)).2 hσn
  have hrw : (1 - η) * L / 2 = (1 - η) / (2 * √(a + η)) * √(n : ℝ) := by
    rw [hLdef]; ring
  calc (1 / (2 * √a) - ε) * √(n : ℝ) ≤ (1 - η) / (2 * √(a + η)) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right hfge (Real.sqrt_nonneg _)
    _ = (1 - η) * L / 2 := hrw.symm
    _ ≤ -log (σ n) := by linarith

/-- Subspace estimate ⇒ rate from above: if for all large `L` some index `n ≥ (a - η) L²` has
`σ n ≥ e^{-(1+η)L/2}`, and `σ` is antitone, then `-log σ n ≤ (1/(2√a) + ε) √n` eventually. -/
theorem upper_rate_of_subspace_bounds {σ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hσ : ∀ n, 0 < σ n)
    (hanti : Antitone σ)
    (h : ∀ η > 0, ∃ L0 : ℝ, ∀ L ≥ L0, ∃ n : ℕ,
      (a - η) * L ^ 2 ≤ n ∧ exp (-((1 + η) * L / 2)) ≤ σ n) :
    ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0, -log (σ n) ≤ (1 / (2 * √a) + ε) * √(n : ℝ) := by
  intro ε hε
  have hcont : ContinuousAt (fun η : ℝ => (1 + η) / (2 * √(a - η))) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have : 0 < √(a - 0) := Real.sqrt_pos.2 (by linarith)
    positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hcont ε hε
  set η := min (δ / 2) (a / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηa : η ≤ a / 2 := min_le_right _ _
  have hηδ : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hfη : dist ((1 + η) / (2 * √(a - η))) ((1 + 0) / (2 * √(a - 0))) < ε := hδf hηδ
  rw [Real.dist_eq, sub_zero, add_zero] at hfη
  have hfle : (1 + η) / (2 * √(a - η)) ≤ 1 / (2 * √a) + ε := by
    have := le_abs_self ((1 + η) / (2 * √(a - η)) - 1 / (2 * √a))
    linarith
  obtain ⟨L0, hL0⟩ := h η hη
  set L1 := max L0 0 with hL1def
  have haη : 0 < a - η := by linarith
  refine ⟨⌈(a - η) * L1 ^ 2⌉₊, fun n hn => ?_⟩
  have hn' : (a - η) * L1 ^ 2 ≤ n := Nat.ceil_le.1 hn
  set L := √(n : ℝ) / √(a - η) with hLdef
  have hsq : (a - η) * L ^ 2 = n := by
    rw [hLdef, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt haη.le]
    field_simp
  have hL1 : L1 ≤ L := by
    rw [hLdef, le_div_iff₀ (Real.sqrt_pos.2 haη)]
    calc L1 * √(a - η) = √((a - η) * L1 ^ 2) := by
          rw [Real.sqrt_mul haη.le, Real.sqrt_sq (le_max_right _ _), mul_comm]
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hn'
  obtain ⟨m, hm, hσm⟩ := hL0 L ((le_max_left _ _).trans hL1)
  have hnm : n ≤ m := by
    have : (n : ℝ) ≤ m := by rw [← hsq]; exact hm
    exact_mod_cast this
  have hσn : exp (-((1 + η) * L / 2)) ≤ σ n := hσm.trans (hanti hnm)
  have hlog : -((1 + η) * L / 2) ≤ log (σ n) := (Real.le_log_iff_exp_le (hσ n)).2 hσn
  have hrw : (1 + η) * L / 2 = (1 + η) / (2 * √(a - η)) * √(n : ℝ) := by
    rw [hLdef]; ring
  calc -log (σ n) ≤ (1 + η) * L / 2 := by linarith
    _ = (1 + η) / (2 * √(a - η)) * √(n : ℝ) := hrw
    _ ≤ (1 / (2 * √a) + ε) * √(n : ℝ) := mul_le_mul_of_nonneg_right hfle (Real.sqrt_nonneg _)

/-- Both estimates give `-log σ n / √n → 1/(2√a)`. -/
theorem tendsto_rate {σ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hσ : ∀ n, 0 < σ n)
    (hanti : Antitone σ)
    (hup : ∀ η > 0, ∃ L0 : ℝ, ∀ L ≥ L0, ∀ n : ℕ,
      (a + η) * L ^ 2 ≤ n → σ n ≤ exp (-((1 - η) * L / 2)))
    (hlow : ∀ η > 0, ∃ L0 : ℝ, ∀ L ≥ L0, ∃ n : ℕ,
      (a - η) * L ^ 2 ≤ n ∧ exp (-((1 + η) * L / 2)) ≤ σ n) :
    Tendsto (fun n : ℕ => -log (σ n) / √(n : ℝ)) atTop (𝓝 (1 / (2 * √a))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, h0⟩ := lower_rate_of_rank_bounds ha hσ hup (ε / 2) (by linarith)
  obtain ⟨n1, h1⟩ := upper_rate_of_subspace_bounds ha hσ hanti hlow (ε / 2) (by linarith)
  refine ⟨max (max n0 n1) 1, fun n hn => ?_⟩
  have hn0 : n0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn2)
  have hA := h0 n hn0
  have hB := h1 n hn1
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 / (2 * √a) - ε / 2 ≤ -log (σ n) / √(n : ℝ) := by rw [le_div_iff₀ hs]; exact hA
    linarith
  · have : -log (σ n) / √(n : ℝ) ≤ 1 / (2 * √a) + ε / 2 := by rw [div_le_iff₀ hs]; exact hB
    linarith

/-- `1/(2√(1/(4απ²))) = π√α`: the rank density `L²/(4απ²)` gives the constant `π√α`. -/
theorem rate_constant {α : ℝ} (hα : 0 < α) :
    1 / (2 * √(1 / (4 * α * Real.pi ^ 2))) = Real.pi * √α := by
  have hs : 0 < √α := Real.sqrt_pos.2 hα
  have h1 : 1 / (4 * α * Real.pi ^ 2) = (1 / (2 * Real.pi * √α)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hα.le]
    ring
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

/-- Theorem 1 in asymptotic form: the phase-space estimates with density `L²/(4απ²)` give
`-log σ_n(T_α)/√n → π√α`. -/
theorem weighted_rate {σ : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hσ : ∀ n, 0 < σ n)
    (hanti : Antitone σ)
    (hup : ∀ η > 0, ∃ L0 : ℝ, ∀ L ≥ L0, ∀ n : ℕ,
      (1 / (4 * α * Real.pi ^ 2) + η) * L ^ 2 ≤ n → σ n ≤ exp (-((1 - η) * L / 2)))
    (hlow : ∀ η > 0, ∃ L0 : ℝ, ∀ L ≥ L0, ∃ n : ℕ,
      (1 / (4 * α * Real.pi ^ 2) - η) * L ^ 2 ≤ n ∧ exp (-((1 + η) * L / 2)) ≤ σ n) :
    Tendsto (fun n : ℕ => -log (σ n) / √(n : ℝ)) atTop (𝓝 (Real.pi * √α)) := by
  rw [← rate_constant hα]
  exact tendsto_rate (by positivity) hσ hanti hup hlow

theorem tendsto_sqrt_shift (j : ℕ) :
    Tendsto (fun n : ℕ => √(((n + j : ℕ) : ℝ)) / √(n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => √(1 + (j : ℝ) / n)) atTop (𝓝 1) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).const_add 1).sqrt
    simpa using h
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_div (Nat.cast_nonneg _)]
  congr 1
  push_cast
  rw [add_div, div_self hn'.ne']

private theorem tendsto_const_div_sqrt (C : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => C / √(((n + j : ℕ) : ℝ))) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply Real.tendsto_sqrt_atTop.comp
  have : Tendsto (fun n : ℕ => n + j) atTop atTop := tendsto_add_atTop_nat j
  exact tendsto_natCast_atTop_atTop.comp this

/-- Interlacing transfers the rate: if `σA(n+k) ≤ c_U σT(n)`, `σT(n+2k) ≤ c_L σA(n)` and
`-log σT(n)/√n → c`, then `-log σA(n)/√n → c`. -/
theorem rate_transfer {σA σT : ℕ → ℝ} {c cU cL : ℝ} {k : ℕ} (hA : ∀ n, 0 < σA n)
    (hT : ∀ n, 0 < σT n) (hcU : 0 < cU) (hcL : 0 < cL)
    (hup : ∀ n, σA (n + k) ≤ cU * σT n) (hlow : ∀ n, σT (n + 2 * k) ≤ cL * σA n)
    (hlim : Tendsto (fun n : ℕ => -log (σT n) / √(n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => -log (σA n) / √(n : ℝ)) atTop (𝓝 c) := by
  set Fn := fun n : ℕ => -log (σT n) / √(n : ℝ) with hFn
  have hlowA : ∀ n, -log (σT n) - log cU ≤ -log (σA (n + k)) := by
    intro n
    have h := Real.log_le_log (hA _) (hup n)
    rw [Real.log_mul hcU.ne' (hT n).ne'] at h
    linarith
  have hupA : ∀ n, -log (σA (n + k)) ≤ -log (σT (n + 3 * k)) + log cL := by
    intro n
    have h := Real.log_le_log (hT _) (hlow (n + k))
    rw [Real.log_mul hcL.ne' (hA _).ne', show n + k + 2 * k = n + 3 * k by ring] at h
    linarith
  rw [← Filter.tendsto_add_atTop_iff_nat k]
  -- ratios
  have rk := tendsto_sqrt_shift k
  have r3k := tendsto_sqrt_shift (3 * k)
  have hF3 : Tendsto (fun n : ℕ => Fn (n + 3 * k)) atTop (𝓝 c) :=
    (Filter.tendsto_add_atTop_iff_nat (3 * k)).2 hlim
  have hlowT : Tendsto (fun n : ℕ => Fn n * (√(((n + k : ℕ) : ℝ)) / √(n : ℝ))⁻¹ -
      log cU / √(((n + k : ℕ) : ℝ))) atTop (𝓝 (c * 1⁻¹ - 0)) :=
    (hlim.mul (rk.inv₀ one_ne_zero)).sub (tendsto_const_div_sqrt _ k)
  have hupT : Tendsto (fun n : ℕ => Fn (n + 3 * k) *
      ((√(((n + 3 * k : ℕ) : ℝ)) / √(n : ℝ)) / (√(((n + k : ℕ) : ℝ)) / √(n : ℝ))) +
      log cL / √(((n + k : ℕ) : ℝ))) atTop (𝓝 (c * (1 / 1) + 0)) :=
    (hF3.mul (r3k.div rk one_ne_zero)).add (tendsto_const_div_sqrt _ k)
  simp only [inv_one, mul_one, sub_zero, div_one, add_zero] at hlowT hupT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT hupT
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsk : 0 < √(((n + k : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have e : Fn n * (√(((n + k : ℕ) : ℝ)) / √(n : ℝ))⁻¹ - log cU / √(((n + k : ℕ) : ℝ)) =
        (-log (σT n) - log cU) / √(((n + k : ℕ) : ℝ)) := by
      rw [hFn]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hlowA n) hsk.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsk : 0 < √(((n + k : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hs3 : 0 < √(((n + 3 * k : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have e : Fn (n + 3 * k) *
        ((√(((n + 3 * k : ℕ) : ℝ)) / √(n : ℝ)) / (√(((n + k : ℕ) : ℝ)) / √(n : ℝ))) +
        log cL / √(((n + k : ℕ) : ℝ)) =
        (-log (σT (n + 3 * k)) + log cL) / √(((n + k : ℕ) : ℝ)) := by
      rw [hFn]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hupA n) hsk.le

/-- A positive rate `c` excludes moderate ill-posedness: for all `C, κ > 0`,
eventually `σ n < C n^{-κ}`. -/
theorem eventually_lt_rpow_of_rate {σ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hσ : ∀ n, 0 < σ n)
    (hlim : Tendsto (fun n : ℕ => -log (σ n) / √(n : ℝ)) atTop (𝓝 c)) {C κ : ℝ}
    (hC : 0 < C) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, σ n < C * (n : ℝ) ^ (-κ) := by
  have hrate : ∀ᶠ n : ℕ in atTop, c / 2 < -log (σ n) / √(n : ℝ) :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have hlo : (fun x : ℝ => log x) =o[atTop] fun x => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hloN := (hlo.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (by positivity : 0 < c / (4 * κ))
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, -log C < c / 4 * √(n : ℝ) := by
    have := (hsq.const_mul_atTop (by positivity : 0 < c / 4)).eventually_gt_atTop (-log C)
    exact this
  filter_upwards [hrate, hloN, hbig, eventually_ge_atTop 1] with n h1 h2 h3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hlogσ : c / 2 * √(n : ℝ) < -log (σ n) := by rwa [lt_div_iff₀ hs] at h1
  simp only [Function.comp, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (Real.rpow_nonneg hn'.le _), ← Real.sqrt_eq_rpow] at h2
  have hlogn : κ * log n ≤ c / 4 * √(n : ℝ) := by
    have h4 := (le_abs_self (log (n : ℝ))).trans h2
    calc κ * log n ≤ κ * (c / (4 * κ) * √(n : ℝ)) := mul_le_mul_of_nonneg_left h4 hκ.le
      _ = c / 4 * √(n : ℝ) := by field_simp
  have key : log (σ n) < log C + log n * (-κ) := by nlinarith
  rw [Real.rpow_def_of_pos hn', ← Real.exp_log hC, ← Real.exp_add]
  exact (Real.log_lt_iff_lt_exp (hσ n)).1 key

/-- Not moderately ill-posed (Definition 1 of Gerth-Hofmann). -/
theorem not_moderately_illposed {σ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hσ : ∀ n, 0 < σ n)
    (hlim : Tendsto (fun n : ℕ => -log (σ n) / √(n : ℝ)) atTop (𝓝 c)) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ (-κ) ≤ σ n := by
  rintro ⟨C, hC, κ, hκ, hbd⟩
  obtain ⟨n, h1, h2⟩ :=
    ((eventually_lt_rpow_of_rate hc hσ hlim hC hκ).and (eventually_ge_atTop 1)).exists
  exact absurd (hbd n h2) (not_le.2 h1)

/-- Exponentially ill-posed with exponent `θ = 1/2`: `σ n ≤ C₁ e^{-C₂ √n}` for all `n`. -/
theorem exponentially_illposed_half {σ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hσ : ∀ n, 0 < σ n)
    (hlim : Tendsto (fun n : ℕ => -log (σ n) / √(n : ℝ)) atTop (𝓝 c)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ n : ℕ, σ n ≤ C₁ * exp (-(C₂ * √(n : ℝ))) := by
  have hrate : ∀ᶠ n : ℕ in atTop, c / 2 < -log (σ n) / √(n : ℝ) :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hrate.and (eventually_ge_atTop 1))
  set S := ∑ m ∈ Finset.range N0, σ m * exp (c / 2 * √(m : ℝ)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun m _ => (mul_pos (hσ m) (exp_pos _)).le
  refine ⟨1 + S, by linarith, c / 2, by linarith, fun n => ?_⟩
  have hE : 0 < exp (-(c / 2 * √(n : ℝ))) := exp_pos _
  by_cases hn : n < N0
  · have hle : σ n * exp (c / 2 * √(n : ℝ)) ≤ S :=
      Finset.single_le_sum (f := fun m => σ m * exp (c / 2 * √(m : ℝ)))
        (fun m _ => (mul_pos (hσ m) (exp_pos _)).le) (Finset.mem_range.2 hn)
    calc σ n = σ n * exp (c / 2 * √(n : ℝ)) * exp (-(c / 2 * √(n : ℝ))) := by
          rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ ≤ (1 + S) * exp (-(c / 2 * √(n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
  · obtain ⟨h1, h2⟩ := hN0 n (not_lt.1 hn)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h2)
    have hl : c / 2 * √(n : ℝ) < -log (σ n) := by rwa [lt_div_iff₀ hs] at h1
    have hσle : σ n ≤ exp (-(c / 2 * √(n : ℝ))) :=
      (Real.log_le_iff_le_exp (hσ n)).1 (by linarith)
    calc σ n ≤ exp (-(c / 2 * √(n : ℝ))) := hσle
      _ ≤ (1 + S) * exp (-(c / 2 * √(n : ℝ))) := le_mul_of_one_le_left hE.le (by linarith)

/-- No exponent `θ > 1/2` is possible. -/
theorem not_illposed_beyond_half {σ : ℕ → ℝ} {c : ℝ} (hσ : ∀ n, 0 < σ n)
    (hlim : Tendsto (fun n : ℕ => -log (σ n) / √(n : ℝ)) atTop (𝓝 c)) {θ : ℝ}
    (hθ : 1 / 2 < θ) :
    ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ n : ℕ, σ n ≤ C₁ * exp (-(C₂ * (n : ℝ) ^ θ)) := by
  rintro ⟨C₁, hC₁, C₂, hC₂, hbd⟩
  have hrate : ∀ᶠ n : ℕ in atTop, -log (σ n) / √(n : ℝ) < |c| + 1 :=
    hlim.eventually (gt_mem_nhds (by linarith [le_abs_self c]))
  set K := (|c| + 1 + |log C₁| + 1) / C₂ with hK
  have hpow : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ) ^ (θ - 1 / 2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < θ - 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  obtain ⟨n, h1, h2, hn⟩ := (hrate.and (hpow.and (eventually_ge_atTop 1))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hs1 : 1 ≤ √(n : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hl1 : -log (σ n) < (|c| + 1) * √(n : ℝ) := by rwa [div_lt_iff₀ hs] at h1
  have hsplit : (n : ℝ) ^ θ = √(n : ℝ) * (n : ℝ) ^ (θ - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']; congr 1; ring
  have hlogle : log (σ n) ≤ log C₁ - C₂ * (n : ℝ) ^ θ := by
    have h := Real.log_le_log (hσ n) (hbd n)
    rwa [Real.log_mul hC₁.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at h
  have hKC : C₂ * K = |c| + 1 + |log C₁| + 1 := by rw [hK]; field_simp
  have hbig : (|c| + 1 + |log C₁| + 1) * √(n : ℝ) ≤ C₂ * (n : ℝ) ^ θ := by
    rw [hsplit, ← hKC]
    have := mul_le_mul_of_nonneg_left h2 hC₂.le
    nlinarith [mul_le_mul_of_nonneg_left this hs.le]
  have hlogC : log C₁ ≤ |log C₁| * √(n : ℝ) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1)
  nlinarith

/-- Resolution of Open Question 2 from the interlacing structure (`k = 1`) and the rate
`-log σ_n(T_1)/√n → π`: the same rate holds for `A = B^(H) J`; `A` is not moderately
ill-posed; it is exponentially ill-posed with `θ = 1/2`; and no `θ > 1/2` is possible. -/
theorem hofmann_problem_resolution {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A T R P : E →L[ℝ] F} {Mw Mi Sd Su : F →L[ℝ] F}
    (hA : A = R + Mw.comp (Sd.comp T)) (hR : RankLE R 1)
    (hT : T = P + Su.comp (Sd.comp T)) (hP : RankLE P 1)
    (hMi : Mi.comp Mw = ContinuousLinearMap.id ℝ F)
    (hMw : ‖Mw‖ ≤ 2) (hMin : ‖Mi‖ ≤ 1) (hSd : ‖Sd‖ ≤ 1) (hSu : ‖Su‖ ≤ 1)
    (hpos : ∀ n, 0 < approxNum T n)
    (hlim : Tendsto (fun n : ℕ => -log (approxNum T n) / √(n : ℝ)) atTop (𝓝 Real.pi)) :
    Tendsto (fun n : ℕ => -log (approxNum A n) / √(n : ℝ)) atTop (𝓝 Real.pi) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧
        ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ (-κ) ≤ approxNum A n) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ n : ℕ, approxNum A n ≤ C₁ * exp (-(C₂ * √(n : ℝ)))) ∧
      (∀ θ : ℝ, 1 / 2 < θ → ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ,
        approxNum A n ≤ C₁ * exp (-(C₂ * (n : ℝ) ^ θ))) := by
  have hI := hofmann_interlacing_J hA hR hT hP hMi hMw hMin hSd hSu
  have hApos : ∀ n, 0 < approxNum A n := fun n => (hpos (n + 2)).trans_le (hI n).2
  have hlimA : Tendsto (fun n : ℕ => -log (approxNum A n) / √(n : ℝ)) atTop (𝓝 Real.pi) :=
    rate_transfer (k := 1) (cU := 2) (cL := 1) hApos hpos (by norm_num) (by norm_num)
      (fun n => (hI n).1) (fun n => by simpa using (hI n).2) hlim
  exact ⟨hlimA, not_moderately_illposed Real.pi_pos hApos hlimA,
    exponentially_illposed_half Real.pi_pos hApos hlimA,
    fun θ hθ => not_illposed_beyond_half hApos hlimA hθ⟩

end Asymptotics

end

end HofmannProblemHausdorffMoment
