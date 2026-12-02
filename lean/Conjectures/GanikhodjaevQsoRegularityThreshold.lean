import Mathlib

/-!
# Exact regularity threshold for uniformly positive quadratic stochastic operators

Problem 12 of Ganikhodzhaev and Rozikov (arXiv:0902.4207; Ganikhodjaev, Mukhamedov and Rozikov,
IDAQP 14 (2011)) asks for the least `α_m` such that every quadratic stochastic operator (QSO)
`V(x)_k = ∑_{i,j} P_{ij,k} x_i x_j` on the simplex `S^{m-1}` with `P_{ij,k} > α_m` is regular.
The answer is `α_m = (1 - 1 / √(m + 1)) / (2m)` for every `m ≥ 3`.

* Setup: `simplex`, `simplexAlpha`, `IsHeredity`, `qso`, `IsRegular`; a QSO with all
  coefficients `≥ α` maps the simplex into `S_α = {x : x_k ≥ α}` (`qso_mem_simplexAlpha`).
* Threshold constants `alphaStar`, `lambdaStar = 1 - m α_m`, `sStar = 1 / (√(m+1) + 1)`.
* The hybrid `ℓ¹`–Thompson metric `phi s u v = max (‖u - v‖₁) (4 s τ(u, v))`, where
  `τ(u, v) = max_k |u_k - v_k| / (u_k + v_k)`, with its metric axioms, continuity and comparison
  with `ℓ¹`.
* One-step estimates: `l1_contraction` (`‖Vu - Vv‖₁ ≤ 2λ(1 - s) Φ_s(u, v)`) and
  `tau_contraction` (Thompson part), combined in `phi_contraction`.
* `uniform_contraction`: for `α > α_m`, `V` is a uniform `Φ_{s_m}`-contraction with factor
  `qConst m α s_m < 1` on `S_α`; `geometric_rate`.
* `phi_qso_sq_lt`: for `α ≥ α_m`, `V²` strictly decreases `Φ_{s_m}`.
* `tendsto_of_sq_strict`: convergence principle on a compact set for a nonexpansive map whose
  square is strictly contractive.
* `regular_of_alphaStar_le`: every QSO with `P_{ij,k} ≥ α_m` has a unique fixed point attracting
  every trajectory.
* `cycP`, `cycVec`, `not_regular_below`: for `m ≥ 3` and `0 < α < α_m`, an explicit QSO with
  `min P = α` and a period-2 orbit (the family of Shmalo, Zenodo 10.5281/zenodo.24237325).
* `alphaStar_isLeast`: `α_m` is the least threshold; `theorem7_two_not_least` shows that the
  value `(3 - √7)/2` stated for `m = 2` in the source is not the least threshold.
-/

open Filter Topology

noncomputable section

namespace GanikhodjaevQsoRegularityThreshold

/-! ## Setup -/

/-- The probability simplex `S^{m-1} ⊂ ℝ^m`. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The interior simplex `S_α^{m-1} = {x ∈ S^{m-1} : x_k ≥ α for all k}`. -/
def simplexAlpha (m : ℕ) (α : ℝ) : Set (Fin m → ℝ) := {x | (∀ i, α ≤ x i) ∧ ∑ i, x i = 1}

/-- Heredity coefficients bounded below by `α`: `P_{ij,k} ≥ α`, `P_{ij,k} = P_{ji,k}`,
`∑_k P_{ij,k} = 1`. A QSO is `IsHeredity 0 P`. -/
def IsHeredity {m : ℕ} (α : ℝ) (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  (∀ i j k, α ≤ P i j k) ∧ (∀ i j k, P i j k = P j i k) ∧ ∀ i j, ∑ k, P i j k = 1

/-- The quadratic stochastic operator `V(x)_k = ∑_{i,j} P_{ij,k} x_i x_j`. -/
def qso {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k => ∑ i, ∑ j, P i j k * x i * x j

/-- Regularity: every trajectory starting in the simplex converges. -/
def IsRegular {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ x ∈ simplex m, ∃ y, Tendsto (fun n => (qso P)^[n] x) atTop (𝓝 y)

theorem sum_sum_mul {m : ℕ} (f g : Fin m → ℝ) :
    ∑ i, ∑ j, f i * g j = (∑ i, f i) * ∑ j, g j :=
  (Finset.sum_mul_sum _ _ _ _).symm

theorem simplexAlpha_subset {m : ℕ} {α : ℝ} (hα : 0 ≤ α) : simplexAlpha m α ⊆ simplex m :=
  fun _ hx => ⟨fun i => hα.trans (hx.1 i), hx.2⟩

theorem isHeredity_mono {m : ℕ} {α β : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    (h : β ≤ α) : IsHeredity β P :=
  ⟨fun i j k => h.trans (hP.1 i j k), hP.2.1, hP.2.2⟩

theorem mul_le_one_of_isHeredity {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ}
    (hP : IsHeredity α P) (hm : 0 < m) : (m : ℝ) * α ≤ 1 := by
  have h := hP.2.2 ⟨0, hm⟩ ⟨0, hm⟩
  have h2 : ∑ _k : Fin m, α ≤ ∑ k, P ⟨0, hm⟩ ⟨0, hm⟩ k :=
    Finset.sum_le_sum fun k _ => hP.1 _ _ k
  rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  exact h2

theorem qso_sum {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    {x : Fin m → ℝ} (hx : ∑ i, x i = 1) : ∑ k, qso P x k = 1 := by
  unfold qso
  calc ∑ k, ∑ i, ∑ j, P i j k * x i * x j = ∑ i, ∑ j, ∑ k, P i j k * x i * x j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, x i * x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, hP.2.2 i j, one_mul]
    _ = 1 := by rw [sum_sum_mul, hx, one_mul]

theorem alpha_le_qso {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    {x : Fin m → ℝ} (hx : x ∈ simplex m) (k : Fin m) : α ≤ qso P x k := by
  have h : ∑ i, ∑ j, α * x i * x j = α := by
    rw [sum_sum_mul (fun i => α * x i) x, ← Finset.mul_sum, hx.2]; ring
  calc α = ∑ i, ∑ j, α * x i * x j := h.symm
    _ ≤ ∑ i, ∑ j, P i j k * x i * x j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP.1 i j k) (hx.1 i)) (hx.1 j)

/-- `V` maps the simplex into `S_α`. -/
theorem qso_mem_simplexAlpha {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ}
    (hP : IsHeredity α P) {x : Fin m → ℝ} (hx : x ∈ simplex m) : qso P x ∈ simplexAlpha m α :=
  ⟨alpha_le_qso hP hx, qso_sum hP hx.2⟩

/-- A QSO maps the simplex into itself. -/
theorem qso_mem_simplex {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity 0 P)
    {x : Fin m → ℝ} (hx : x ∈ simplex m) : qso P x ∈ simplex m :=
  simplexAlpha_subset le_rfl (qso_mem_simplexAlpha hP hx)

/-- For `α > 0` the image of the simplex lies in the open positive orthant. -/
theorem qso_pos {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    (hα : 0 < α) {x : Fin m → ℝ} (hx : x ∈ simplex m) (k : Fin m) : 0 < qso P x k :=
  hα.trans_le (alpha_le_qso hP hx k)

/-- Coordinates of points of `S_α` are at most `1 - (m - 1) α`. -/
theorem le_one_sub_of_mem {m : ℕ} {α : ℝ} {x : Fin m → ℝ} (hx : x ∈ simplexAlpha m α)
    (k : Fin m) : x k ≤ 1 - ((m : ℝ) - 1) * α := by
  have h1 : x k - α ≤ ∑ i, (x i - α) :=
    Finset.single_le_sum (f := fun i => x i - α) (fun i _ => sub_nonneg.2 (hx.1 i))
      (Finset.mem_univ k)
  rw [Finset.sum_sub_distrib, hx.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  linarith

theorem iterate_mem {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 ≤ α)
    (hP : IsHeredity α P) {x : Fin m → ℝ} (hx : x ∈ simplexAlpha m α) (n : ℕ) :
    (qso P)^[n] x ∈ simplexAlpha m α := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact qso_mem_simplexAlpha hP (simplexAlpha_subset hα ih)

theorem continuous_qso {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ) : Continuous (qso P) :=
  continuous_pi fun k => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
    fun_prop

theorem isCompact_simplexAlpha {m : ℕ} {α : ℝ} (hα : 0 ≤ α) : IsCompact (simplexAlpha m α) := by
  have hcl : IsClosed (simplexAlpha m α) := by
    have e : simplexAlpha m α = (⋂ i, {x : Fin m → ℝ | α ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x; simp [simplexAlpha]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun x hx => ?_
  rw [Set.mem_univ_pi]
  intro i
  have h := Finset.single_le_sum (f := x) (fun j _ => hα.trans (hx.1 j)) (Finset.mem_univ i)
  rw [hx.2] at h
  exact ⟨hα.trans (hx.1 i), h⟩

/-! ## Threshold constants -/

/-- `α_m = (1 - 1 / √(m + 1)) / (2m)`. -/
def alphaStar (m : ℕ) : ℝ := (1 - 1 / Real.sqrt ((m : ℝ) + 1)) / (2 * m)

/-- `λ_m^* = 1 - m α_m = (1 + 1 / √(m + 1)) / 2`. -/
def lambdaStar (m : ℕ) : ℝ := (1 + 1 / Real.sqrt ((m : ℝ) + 1)) / 2

/-- The metric parameter `s_m = 1 / (√(m + 1) + 1)`. -/
def sStar (m : ℕ) : ℝ := 1 / (Real.sqrt ((m : ℝ) + 1) + 1)

theorem sqrt_facts (m : ℕ) :
    0 < Real.sqrt ((m : ℝ) + 1) ∧ Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 ∧
      1 ≤ Real.sqrt ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)
  have hpos := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < (m : ℝ) + 1)
  exact ⟨hpos, h2, by nlinarith⟩

theorem alphaStar_eq {m : ℕ} (hm : 1 ≤ m) :
    alphaStar m = 1 / (2 * Real.sqrt ((m : ℝ) + 1) * (Real.sqrt ((m : ℝ) + 1) + 1)) := by
  obtain ⟨hr0, hr2, -⟩ := sqrt_facts m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold alphaStar
  generalize Real.sqrt ((m : ℝ) + 1) = r at hr0 hr2 ⊢
  have hmr : (m : ℝ) = r ^ 2 - 1 := by linarith
  have hr1 : 1 < r := by nlinarith
  rw [hmr]
  have h1 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : r ≠ 0 := hr0.ne'
  have h3 : r + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem alphaStar_pos {m : ℕ} (hm : 1 ≤ m) : 0 < alphaStar m := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts m
  rw [alphaStar_eq hm]
  positivity

theorem one_sub_mul_alphaStar {m : ℕ} (hm : 1 ≤ m) : 1 - (m : ℝ) * alphaStar m = lambdaStar m := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold alphaStar lambdaStar
  generalize Real.sqrt ((m : ℝ) + 1) = r at hr0 ⊢
  have h2 : r ≠ 0 := hr0.ne'
  field_simp
  ring

theorem lambdaStar_mul_sStar_sq {m : ℕ} (hm : 1 ≤ m) :
    lambdaStar m * sStar m ^ 2 = alphaStar m := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts m
  rw [alphaStar_eq hm]
  unfold lambdaStar sStar
  generalize Real.sqrt ((m : ℝ) + 1) = r at hr0 ⊢
  have h2 : r ≠ 0 := hr0.ne'
  have h3 : r + 1 ≠ 0 := by linarith
  field_simp

theorem two_mul_lambdaStar_mul {m : ℕ} : 2 * lambdaStar m * (1 - sStar m) = 1 := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts m
  unfold lambdaStar sStar
  generalize Real.sqrt ((m : ℝ) + 1) = r at hr0 ⊢
  have h2 : r ≠ 0 := hr0.ne'
  have h3 : r + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `λ_m^*` is the larger root of `4(m+1)λ² - 4(m+1)λ + m`. -/
theorem lambdaStar_quadratic (m : ℕ) :
    4 * ((m : ℝ) + 1) * lambdaStar m ^ 2 - 4 * ((m : ℝ) + 1) * lambdaStar m + m = 0 := by
  obtain ⟨hr0, hr2, -⟩ := sqrt_facts m
  unfold lambdaStar
  generalize Real.sqrt ((m : ℝ) + 1) = r at hr0 hr2 ⊢
  have hmr : (m : ℝ) = r ^ 2 - 1 := by linarith
  rw [hmr]
  have h2 : r ≠ 0 := hr0.ne'
  field_simp
  ring

theorem alphaStar_lt_half {m : ℕ} (hm : 1 ≤ m) : alphaStar m < 1 / (2 * m) := by
  obtain ⟨hr0, hr2, -⟩ := sqrt_facts m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [alphaStar_eq hm]
  generalize Real.sqrt ((m : ℝ) + 1) = r at hr0 hr2 ⊢
  have hr1 : 1 < r := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

theorem sStar_pos (m : ℕ) : 0 < sStar m := by
  obtain ⟨hr0, -, -⟩ := sqrt_facts m
  unfold sStar
  positivity

theorem sStar_le_half (m : ℕ) : sStar m ≤ 1 / 2 := by
  obtain ⟨-, -, hr1⟩ := sqrt_facts m
  unfold sStar
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem alphaStar_three : alphaStar 3 = 1 / 12 := by
  have h : Real.sqrt (((3 : ℕ) : ℝ) + 1) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold alphaStar
  rw [h]
  norm_num

/-- The case `m = 2`: `α_2 = (3 - √7)/4` is the root of `8α² - 12α + 1` in `(0, 1/2)`. -/
def alphaTwo : ℝ := (3 - Real.sqrt 7) / 4

theorem alphaTwo_root : 8 * alphaTwo ^ 2 - 12 * alphaTwo + 1 = 0 := by
  have h7 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  unfold alphaTwo
  linear_combination (1 / 2 : ℝ) * h7

theorem alphaStar_two_lt : alphaStar 2 < (3 - Real.sqrt 7) / 2 := by
  have e : Real.sqrt (((2 : ℕ) : ℝ) + 1) = Real.sqrt 3 := by norm_num
  have h3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h7 : Real.sqrt 7 < 11 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hinv : 1 / 2 < 1 / Real.sqrt 3 := one_div_lt_one_div_of_lt h3p h3
  unfold alphaStar
  rw [e, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  linarith

/-! ## The hybrid `ℓ¹`–Thompson metric -/

/-- `|a - b| / (a + b)`. -/
def ratio (a b : ℝ) : ℝ := |a - b| / (a + b)

/-- `τ(u, v) = max_k |u_k - v_k| / (u_k + v_k)`. -/
def tau {m : ℕ} (u v : Fin m → ℝ) : ℝ := Finset.univ.fold max 0 fun k => ratio (u k) (v k)

/-- `‖u - v‖₁`. -/
def l1 {m : ℕ} (u v : Fin m → ℝ) : ℝ := ∑ k, |u k - v k|

/-- `Φ_s(u, v) = max (‖u - v‖₁) (4 s τ(u, v))`. -/
def phi {m : ℕ} (s : ℝ) (u v : Fin m → ℝ) : ℝ := max (l1 u v) (4 * s * tau u v)

theorem ratio_comm (a b : ℝ) : ratio a b = ratio b a := by
  unfold ratio; rw [abs_sub_comm, add_comm]

theorem ratio_self (a : ℝ) : ratio a a = 0 := by simp [ratio]

theorem ratio_triangle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ratio a c ≤ ratio a b + ratio b c := by
  unfold ratio
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have q1 : (0 : ℝ) ≤ 3 * a * b + a * c + b ^ 2 + 3 * b * c := by positivity
  have q2 : (0 : ℝ) ≤ a ^ 2 + 3 * a * b + 3 * a * c + b * c := by positivity
  have q3 : (0 : ℝ) ≤ a * b + 3 * a * c + 3 * b * c + c ^ 2 := by positivity
  rcases le_total b a with h1 | h1 <;> rcases le_total c b with h2 | h2 <;>
    rcases le_total c a with h3 | h3
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2),
      abs_of_nonneg (sub_nonneg.2 h3)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)) (sub_nonneg.2 h2)]
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2),
      abs_of_nonpos (sub_nonpos.2 h3)]
    nlinarith [mul_nonneg (sub_nonneg.2 (h2.trans h1)) q1]
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 h2),
      abs_of_nonneg (sub_nonneg.2 h3)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) q2]
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 h2),
      abs_of_nonpos (sub_nonpos.2 h3)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) q3]
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonneg (sub_nonneg.2 h2),
      abs_of_nonneg (sub_nonneg.2 h3)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) q3]
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonneg (sub_nonneg.2 h2),
      abs_of_nonpos (sub_nonpos.2 h3)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) q2]
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 h2),
      abs_of_nonneg (sub_nonneg.2 h3)]
    nlinarith [mul_nonneg (sub_nonneg.2 (h1.trans h2)) q1]
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 h2),
      abs_of_nonpos (sub_nonpos.2 h3)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)) (sub_nonneg.2 h2)]

theorem ratio_le_of_bounds {a b L U : ℝ} (hL : 0 < L) (ha : L ≤ a) (ha' : a ≤ U) (hb : L ≤ b)
    (hb' : b ≤ U) : ratio a b ≤ (U - L) / (U + L) := by
  unfold ratio
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    nlinarith [mul_le_mul_of_nonneg_right ha' hL.le, mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ U)]
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    nlinarith [mul_le_mul_of_nonneg_right hb' hL.le, mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ U)]

theorem ratio_le_tau {m : ℕ} (u v : Fin m → ℝ) (k : Fin m) : ratio (u k) (v k) ≤ tau u v :=
  (Finset.le_fold_max _).2 (Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩)

theorem tau_nonneg {m : ℕ} (u v : Fin m → ℝ) : 0 ≤ tau u v :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem tau_le_iff {m : ℕ} {u v : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    tau u v ≤ c ↔ ∀ k, ratio (u k) (v k) ≤ c := by
  unfold tau
  rw [Finset.fold_max_le]
  exact ⟨fun h k => h.2 k (Finset.mem_univ k), fun h => ⟨hc, fun k _ => h k⟩⟩

theorem tau_lt_iff {m : ℕ} {u v : Fin m → ℝ} {c : ℝ} (hc : 0 < c) :
    tau u v < c ↔ ∀ k, ratio (u k) (v k) < c := by
  unfold tau
  rw [Finset.fold_max_lt]
  exact ⟨fun h k => h.2 k (Finset.mem_univ k), fun h => ⟨hc, fun k _ => h k⟩⟩

theorem tau_comm {m : ℕ} (u v : Fin m → ℝ) : tau u v = tau v u :=
  le_antisymm
    ((tau_le_iff (tau_nonneg _ _)).2 fun k => (ratio_comm _ _).trans_le (ratio_le_tau v u k))
    ((tau_le_iff (tau_nonneg _ _)).2 fun k => (ratio_comm _ _).trans_le (ratio_le_tau u v k))

theorem tau_self {m : ℕ} (u : Fin m → ℝ) : tau u u = 0 :=
  le_antisymm ((tau_le_iff le_rfl).2 fun k => (ratio_self (u k)).le) (tau_nonneg _ _)

theorem tau_triangle {m : ℕ} {u v w : Fin m → ℝ} (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k)
    (hw : ∀ k, 0 < w k) : tau u w ≤ tau u v + tau v w :=
  (tau_le_iff (add_nonneg (tau_nonneg _ _) (tau_nonneg _ _))).2 fun k =>
    (ratio_triangle (hu k) (hv k) (hw k)).trans (add_le_add (ratio_le_tau u v k) (ratio_le_tau v w k))

theorem l1_nonneg {m : ℕ} (u v : Fin m → ℝ) : 0 ≤ l1 u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_comm {m : ℕ} (u v : Fin m → ℝ) : l1 u v = l1 v u :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem l1_self {m : ℕ} (u : Fin m → ℝ) : l1 u u = 0 := by simp [l1]

theorem l1_triangle {m : ℕ} (u v w : Fin m → ℝ) : l1 u w ≤ l1 u v + l1 v w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub_le _ _ _

theorem abs_le_l1 {m : ℕ} (u v : Fin m → ℝ) (k : Fin m) : |u k - v k| ≤ l1 u v :=
  Finset.single_le_sum (f := fun k => |u k - v k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem l1_pos {m : ℕ} {u v : Fin m → ℝ} (h : u ≠ v) : 0 < l1 u v := by
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := by
    by_contra h'
    push Not at h'
    exact h (funext h')
  exact (abs_pos.2 (sub_ne_zero.2 hk)).trans_le (abs_le_l1 u v k)

theorem dist_le_l1 {m : ℕ} (u v : Fin m → ℝ) : dist u v ≤ l1 u v :=
  (dist_pi_le_iff (l1_nonneg u v)).2 fun k => by rw [Real.dist_eq]; exact abs_le_l1 u v k

theorem l1_le_phi {m : ℕ} (s : ℝ) (u v : Fin m → ℝ) : l1 u v ≤ phi s u v := le_max_left _ _

theorem tau_le_phi {m : ℕ} (s : ℝ) (u v : Fin m → ℝ) : 4 * s * tau u v ≤ phi s u v :=
  le_max_right _ _

theorem phi_nonneg {m : ℕ} (s : ℝ) (u v : Fin m → ℝ) : 0 ≤ phi s u v :=
  (l1_nonneg u v).trans (l1_le_phi s u v)

theorem phi_comm {m : ℕ} (s : ℝ) (u v : Fin m → ℝ) : phi s u v = phi s v u := by
  unfold phi; rw [l1_comm, tau_comm]

theorem phi_self {m : ℕ} (s : ℝ) (u : Fin m → ℝ) : phi s u u = 0 := by
  unfold phi; rw [l1_self, tau_self]; simp

theorem phi_pos {m : ℕ} (s : ℝ) {u v : Fin m → ℝ} (h : u ≠ v) : 0 < phi s u v :=
  (l1_pos h).trans_le (l1_le_phi s u v)

theorem phi_eq_zero_iff {m : ℕ} (s : ℝ) {u v : Fin m → ℝ} : phi s u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    exact (phi_pos s hne).ne' h
  · rintro rfl
    exact phi_self s u

theorem phi_triangle {m : ℕ} {s : ℝ} (hs : 0 ≤ s) {u v w : Fin m → ℝ} (hu : ∀ k, 0 < u k)
    (hv : ∀ k, 0 < v k) (hw : ∀ k, 0 < w k) : phi s u w ≤ phi s u v + phi s v w := by
  unfold phi
  refine max_le ((l1_triangle u v w).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  calc 4 * s * tau u w ≤ 4 * s * tau u v + 4 * s * tau v w := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (tau_triangle hu hv hw) (by positivity)
    _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- `Φ_s` is bi-Lipschitz equivalent to `ℓ¹` on `S_α`. -/
theorem phi_le_l1 {m : ℕ} {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) {u v : Fin m → ℝ}
    (hu : u ∈ simplexAlpha m α) (hv : v ∈ simplexAlpha m α) :
    phi s u v ≤ (1 + 2 * s / α) * l1 u v := by
  have hl := l1_nonneg u v
  have hτ : tau u v ≤ l1 u v / (2 * α) := (tau_le_iff (by positivity)).2 fun k => by
    unfold ratio
    rw [div_le_div_iff₀ (by linarith [hu.1 k, hv.1 k]) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (abs_le_l1 u v k) (by linarith : (0 : ℝ) ≤ 2 * α),
      mul_le_mul_of_nonneg_left (by linarith [hu.1 k, hv.1 k] : 2 * α ≤ u k + v k) hl]
  have h2 : 0 ≤ 2 * s / α := by positivity
  have hα0 : α ≠ 0 := hα.ne'
  unfold phi
  refine max_le (by nlinarith) ?_
  calc 4 * s * tau u v ≤ 4 * s * (l1 u v / (2 * α)) :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = 2 * s / α * l1 u v := by field_simp; ring
    _ ≤ _ := by nlinarith

theorem continuousOn_max_of {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => max (f x) (g x)) S :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

theorem continuousOn_tau {m : ℕ} {S : Set ((Fin m → ℝ) × (Fin m → ℝ))}
    (h : ∀ k, ContinuousOn (fun q : (Fin m → ℝ) × (Fin m → ℝ) => ratio (q.1 k) (q.2 k)) S) :
    ContinuousOn (fun q : (Fin m → ℝ) × (Fin m → ℝ) => tau q.1 q.2) S := by
  unfold tau
  generalize (Finset.univ : Finset (Fin m)) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuousOn_const
  | insert a t ha ih =>
    simp only [Finset.fold_insert ha]
    exact continuousOn_max_of (h a) ih

theorem continuousOn_ratio {m : ℕ} {α : ℝ} (hα : 0 < α) (k : Fin m) :
    ContinuousOn (fun q : (Fin m → ℝ) × (Fin m → ℝ) => ratio (q.1 k) (q.2 k))
      (simplexAlpha m α ×ˢ simplexAlpha m α) := by
  have hn : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => |q.1 k - q.2 k| := by fun_prop
  have hd : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.1 k + q.2 k := by fun_prop
  refine hn.continuousOn.div hd.continuousOn fun q hq => ?_
  obtain ⟨h1, h2⟩ := hq
  have a1 : α ≤ q.1 k := h1.1 k
  have a2 : α ≤ q.2 k := h2.1 k
  exact ne_of_gt (by linarith)

theorem continuousOn_phi {m : ℕ} {α : ℝ} (s : ℝ) (hα : 0 < α) :
    ContinuousOn (fun q : (Fin m → ℝ) × (Fin m → ℝ) => phi s q.1 q.2)
      (simplexAlpha m α ×ˢ simplexAlpha m α) := by
  have hl : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => l1 q.1 q.2 :=
    continuous_finsetSum _ fun k _ => by fun_prop
  exact continuousOn_max_of hl.continuousOn
    (continuousOn_const.mul (continuousOn_tau (continuousOn_ratio hα)))

/-! ## Pointwise inequalities -/

/-- Positive part. -/
def pp (x : ℝ) : ℝ := max x 0

/-- Negative part. -/
def np (x : ℝ) : ℝ := max (-x) 0

theorem pp_nonneg (x : ℝ) : 0 ≤ pp x := le_max_right _ _

theorem pp_of_nonneg {x : ℝ} (h : 0 ≤ x) : pp x = x := max_eq_left h

theorem pp_of_nonpos {x : ℝ} (h : x ≤ 0) : pp x = 0 := max_eq_right h

theorem np_of_nonneg {x : ℝ} (h : 0 ≤ x) : np x = 0 := max_eq_right (by linarith)

theorem np_of_nonpos {x : ℝ} (h : x ≤ 0) : np x = -x := max_eq_left (by linarith)

theorem pp_sub_np (x : ℝ) : pp x - np x = x := by
  rcases le_total 0 x with h | h
  · rw [pp_of_nonneg h, np_of_nonneg h]; ring
  · rw [pp_of_nonpos h, np_of_nonpos h]; ring

theorem pp_add_np (x : ℝ) : pp x + np x = |x| := by
  rcases le_total 0 x with h | h
  · rw [pp_of_nonneg h, np_of_nonneg h, abs_of_nonneg h]; ring
  · rw [pp_of_nonpos h, np_of_nonpos h, abs_of_nonpos h]; ring

theorem sum_pp_np {m : ℕ} {u v : Fin m → ℝ} (h : ∑ i, u i = ∑ i, v i) :
    ∑ i, pp (u i - v i) = l1 u v / 2 ∧ ∑ i, np (u i - v i) = l1 u v / 2 := by
  have h1 : ∑ i, pp (u i - v i) - ∑ i, np (u i - v i) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [pp_sub_np]
    rw [Finset.sum_sub_distrib, h, sub_self]
  have h2 : ∑ i, pp (u i - v i) + ∑ i, np (u i - v i) = l1 u v := by
    rw [← Finset.sum_add_distrib]
    simp only [pp_add_np]
    rfl
  constructor <;> linarith

/-- Four-quadrant inequality, in the variables `u_i, v_i, u_j, v_j`. -/
theorem four_quadrant {p p' r r' β : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hβ : 0 < β) (hβ1 : β ≤ 1) (h1 : |p - p'| ≤ β * (p + p')) (h2 : |r - r'| ≤ β * (r + r')) :
    2 * β * ((p * r - p' * r') - β * (p * r + p' * r')) ≤
      (1 - β ^ 2) * (pp (p - p') * pp (r - r')) := by
  obtain ⟨-, h1b⟩ := abs_le.1 h1
  obtain ⟨-, h2b⟩ := abs_le.1 h2
  rcases le_total 0 (p - p') with ha | ha <;> rcases le_total 0 (r - r') with hb | hb
  · rw [pp_of_nonneg ha, pp_of_nonneg hb]
    nlinarith [mul_nonneg (sub_nonneg.2 h1b) (sub_nonneg.2 h2b)]
  · rw [pp_of_nonneg ha, pp_of_nonpos hb]
    have h3 : 0 ≤ β * (p + p') - β ^ 2 * (p - p') := by
      nlinarith [mul_nonneg hβ.le hp', mul_nonneg (mul_nonneg hβ.le (sub_nonneg.2 hβ1)) ha]
    nlinarith [mul_nonneg (sub_nonneg.2 h1b) (mul_nonneg hβ.le (add_nonneg hr hr')),
      mul_nonneg (neg_nonneg.2 hb) h3]
  · rw [pp_of_nonpos ha, pp_of_nonneg hb]
    have h3 : 0 ≤ β * (r + r') - β ^ 2 * (r - r') := by
      nlinarith [mul_nonneg hβ.le hr', mul_nonneg (mul_nonneg hβ.le (sub_nonneg.2 hβ1)) hb]
    nlinarith [mul_nonneg (sub_nonneg.2 h2b) (mul_nonneg hβ.le (add_nonneg hp hp')),
      mul_nonneg (neg_nonneg.2 ha) h3]
  · rw [pp_of_nonpos ha, pp_of_nonpos hb]
    nlinarith [mul_nonneg (mul_nonneg hβ.le (add_nonneg hr hr')) (neg_nonneg.2 ha),
      mul_nonneg (mul_nonneg hβ.le (add_nonneg hp hp')) (neg_nonneg.2 hb),
      mul_nonneg (mul_nonneg (sq_nonneg β) (add_nonneg hp hp')) (add_nonneg hr hr'),
      mul_nonneg (mul_nonneg (sq_nonneg β) (neg_nonneg.2 ha)) (neg_nonneg.2 hb)]

/-- Pair inequality behind the `ℓ¹` estimate: `|a + b| ≤ |a| + |b| - 2 (a⁺ b⁻ + a⁻ b⁺)` for
`a, b ∈ [-1, 1]`, after the substitution `a = (u_i - v_i) / (β (u_i + v_i))`. -/
theorem pair_l1 {p p' r r' β : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hβ : 0 < β) (h1 : |p - p'| ≤ β * (p + p')) (h2 : |r - r'| ≤ β * (r + r')) :
    β * |p * r - p' * r'| ≤ β * (|p - p'| * ((r + r') / 2) + (p + p') / 2 * |r - r'|)
      - (pp (p - p') * np (r - r') + np (p - p') * pp (r - r')) := by
  have e : β * |p * r - p' * r'| = |β * (p * r - p' * r')| := by rw [abs_mul, abs_of_pos hβ]
  rw [e, abs_le]
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  rcases le_total 0 (p - p') with ha | ha <;> rcases le_total 0 (r - r') with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, pp_of_nonneg ha, pp_of_nonneg hb, np_of_nonneg ha,
      np_of_nonneg hb]
    constructor <;> nlinarith [mul_nonneg (mul_nonneg hβ.le (add_nonneg hp hp')) hb,
      mul_nonneg (mul_nonneg hβ.le ha) (add_nonneg hr hr')]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, pp_of_nonneg ha, pp_of_nonpos hb, np_of_nonneg ha,
      np_of_nonpos hb]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 h1b),
      mul_nonneg ha (by linarith : 0 ≤ β * (r + r') + (r - r'))]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, pp_of_nonpos ha, pp_of_nonneg hb, np_of_nonpos ha,
      np_of_nonneg hb]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 h2b),
      mul_nonneg hb (by linarith : 0 ≤ β * (p + p') + (p - p'))]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, pp_of_nonpos ha, pp_of_nonpos hb, np_of_nonpos ha,
      np_of_nonpos hb]
    constructor <;> nlinarith [mul_nonneg (mul_nonneg hβ.le (add_nonneg hp hp')) (neg_nonneg.2 hb),
      mul_nonneg (mul_nonneg hβ.le (neg_nonneg.2 ha)) (add_nonneg hr hr')]

/-- Strict form of `pair_l1` for coordinates of opposite strict signs strictly inside the
Thompson ball. -/
theorem pair_l1_strict {p p' r r' β : ℝ} (hβ : 0 < β) (ha : 0 < p - p') (hb : r - r' < 0)
    (h1 : |p - p'| < β * (p + p')) (h2 : |r - r'| < β * (r + r')) :
    β * |p * r - p' * r'| < β * (|p - p'| * ((r + r') / 2) + (p + p') / 2 * |r - r'|)
      - (pp (p - p') * np (r - r') + np (p - p') * pp (r - r')) := by
  have e : β * |p * r - p' * r'| = |β * (p * r - p' * r')| := by rw [abs_mul, abs_of_pos hβ]
  rw [e, abs_lt]
  obtain ⟨-, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, -⟩ := abs_lt.1 h2
  rw [abs_of_nonneg ha.le, abs_of_nonpos hb.le, pp_of_nonneg ha.le, pp_of_nonpos hb.le,
    np_of_nonneg ha.le, np_of_nonpos hb.le]
  constructor <;> nlinarith [mul_pos (neg_pos.2 hb) (sub_pos.2 h1b),
    mul_pos ha (by linarith : 0 < β * (r + r') + (r - r'))]

/-! ## The one-step estimates -/

theorem sum_bound_eq {m : ℕ} {u v : Fin m → ℝ} (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) (β : ℝ) :
    ∑ i, ∑ j, (β * (|u i - v i| * ((u j + v j) / 2) + (u i + v i) / 2 * |u j - v j|)
      - (pp (u i - v i) * np (u j - v j) + np (u i - v i) * pp (u j - v j))) =
      2 * β * l1 u v - l1 u v ^ 2 / 2 := by
  obtain ⟨hpp, hnp⟩ := sum_pp_np (u := u) (v := v) (by rw [hu, hv])
  have hz : ∑ j, (u j + v j) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hu, hv]; norm_num
  have e : ∀ i j, β * (|u i - v i| * ((u j + v j) / 2) + (u i + v i) / 2 * |u j - v j|)
      - (pp (u i - v i) * np (u j - v j) + np (u i - v i) * pp (u j - v j))
      = β * (|u i - v i| * ((u j + v j) / 2)) + β * ((u i + v i) / 2 * |u j - v j|)
        - pp (u i - v i) * np (u j - v j) - np (u i - v i) * pp (u j - v j) := fun i j => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [hz, hpp, hnp]
  unfold l1
  ring

theorem sum_pair_l1 {m : ℕ} {u v : Fin m → ℝ} (hu : u ∈ simplex m) (hv : v ∈ simplex m) {β : ℝ}
    (hβ : 0 < β) (hb : ∀ i, |u i - v i| ≤ β * (u i + v i)) :
    β * ∑ i, ∑ j, |u i * u j - v i * v j| ≤ 2 * β * l1 u v - l1 u v ^ 2 / 2 := by
  rw [← sum_bound_eq hu.2 hv.2 β, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => pair_l1 (hu.1 i) (hv.1 i) (hu.1 j) (hv.1 j) hβ (hb i) (hb j)

theorem sum_pair_l1_strict {m : ℕ} {u v : Fin m → ℝ} (hu : u ∈ simplex m) (hv : v ∈ simplex m)
    (hne : u ≠ v) {β : ℝ} (hβ : 0 < β) (hb : ∀ i, |u i - v i| < β * (u i + v i)) :
    β * ∑ i, ∑ j, |u i * u j - v i * v j| < 2 * β * l1 u v - l1 u v ^ 2 / 2 := by
  have hsum0 : ∑ i, (u i - v i) = 0 := by rw [Finset.sum_sub_distrib, hu.2, hv.2, sub_self]
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < u i - v i := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h i).1 hsum0
    exact hne (funext fun i => by linarith [h0 i (Finset.mem_univ i)])
  obtain ⟨j0, hj0⟩ : ∃ j, u j - v j < 0 := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hsum0
    exact hne (funext fun i => by linarith [h0 i (Finset.mem_univ i)])
  rw [← sum_bound_eq hu.2 hv.2 β, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      pair_l1 (hu.1 i) (hv.1 i) (hu.1 j) (hv.1 j) hβ (hb i).le (hb j).le
  · rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ =>
      pair_l1 (hu.1 i0) (hv.1 i0) (hu.1 j) (hv.1 j) hβ (hb i0).le (hb j).le)
      ⟨j0, Finset.mem_univ _, ?_⟩
    exact pair_l1_strict hβ hi0 hj0 (hb i0) (hb j0)

theorem qso_sub_eq {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} {u v : Fin m → ℝ}
    (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) (k : Fin m) :
    qso P u k - qso P v k = ∑ i, ∑ j, (P i j k - α) * (u i * u j - v i * v j) := by
  have h0 : ∑ i, ∑ j, α * (u i * u j - v i * v j) = 0 := by
    have e : ∀ i j, α * (u i * u j - v i * v j) = (α * u i) * u j - (α * v i) * v j :=
      fun i j => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hv, mul_one, sub_self]
  calc qso P u k - qso P v k = ∑ i, ∑ j, P i j k * (u i * u j - v i * v j) := by
        unfold qso
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (P i j k - α) * (u i * u j - v i * v j)
          + ∑ i, ∑ j, α * (u i * u j - v i * v j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h0, add_zero]

theorem qso_add_eq {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} {u v : Fin m → ℝ}
    (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) (k : Fin m) :
    qso P u k + qso P v k = 2 * α + ∑ i, ∑ j, (P i j k - α) * (u i * u j + v i * v j) := by
  have h0 : ∑ i, ∑ j, α * (u i * u j + v i * v j) = 2 * α := by
    have e : ∀ i j, α * (u i * u j + v i * v j) = (α * u i) * u j + (α * v i) * v j :=
      fun i j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv, mul_one]
    ring
  calc qso P u k + qso P v k = ∑ i, ∑ j, P i j k * (u i * u j + v i * v j) := by
        unfold qso
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (P i j k - α) * (u i * u j + v i * v j)
          + ∑ i, ∑ j, α * (u i * u j + v i * v j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h0]; ring

theorem row_sum_sub {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    (i j : Fin m) : ∑ k, (P i j k - α) = 1 - (m : ℝ) * α := by
  rw [Finset.sum_sub_distrib, hP.2.2 i j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem l1_qso_le {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    {u v : Fin m → ℝ} (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    l1 (qso P u) (qso P v) ≤ (1 - (m : ℝ) * α) * ∑ i, ∑ j, |u i * u j - v i * v j| := by
  calc l1 (qso P u) (qso P v)
        = ∑ k, |∑ i, ∑ j, (P i j k - α) * (u i * u j - v i * v j)| := by
        unfold l1
        exact Finset.sum_congr rfl fun k _ => by rw [qso_sub_eq (α := α) hu hv]
    _ ≤ ∑ k, ∑ i, ∑ j, (P i j k - α) * |u i * u j - v i * v j| := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hP.1 i j k))]
    _ = ∑ i, ∑ j, (∑ k, (P i j k - α)) * |u i * u j - v i * v j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = (1 - (m : ℝ) * α) * ∑ i, ∑ j, |u i * u j - v i * v j| := by
        simp only [row_sum_sub hP, Finset.mul_sum]

/-- One-sided Thompson estimate (`(4)` before symmetrization). -/
theorem thompson_one_side {m : ℕ} {α : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    {u v : Fin m → ℝ} (hu : u ∈ simplex m) (hv : v ∈ simplex m) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hb : ∀ i, |u i - v i| ≤ β * (u i + v i)) (k : Fin m) :
    2 * β * ((qso P u k - qso P v k) - β * (qso P u k + qso P v k)) ≤
      -4 * β ^ 2 * α + (1 - β ^ 2) * (1 - (m : ℝ) * α) * (∑ i, pp (u i - v i)) ^ 2 := by
  have hQ : ∀ i j, P i j k - α ≤ 1 - (m : ℝ) * α := fun i j => by
    rw [← row_sum_sub hP i j]
    exact Finset.single_le_sum (f := fun k => P i j k - α) (fun k _ => sub_nonneg.2 (hP.1 i j k))
      (Finset.mem_univ k)
  have key : ∀ i j, 2 * β * ((P i j k - α) * (u i * u j - v i * v j))
      - 2 * β * (β * ((P i j k - α) * (u i * u j + v i * v j))) ≤
      (1 - (m : ℝ) * α) * ((1 - β ^ 2) * (pp (u i - v i) * pp (u j - v j))) := by
    intro i j
    have h4 := four_quadrant (hu.1 i) (hv.1 i) (hu.1 j) (hv.1 j) hβ hβ1 (hb i) (hb j)
    have hq0 : 0 ≤ P i j k - α := sub_nonneg.2 (hP.1 i j k)
    have hpp0 : 0 ≤ (1 - β ^ 2) * (pp (u i - v i) * pp (u j - v j)) :=
      mul_nonneg (by nlinarith) (mul_nonneg (pp_nonneg _) (pp_nonneg _))
    calc 2 * β * ((P i j k - α) * (u i * u j - v i * v j))
          - 2 * β * (β * ((P i j k - α) * (u i * u j + v i * v j)))
          = (P i j k - α) * (2 * β * ((u i * u j - v i * v j) - β * (u i * u j + v i * v j))) := by
          ring
      _ ≤ (P i j k - α) * ((1 - β ^ 2) * (pp (u i - v i) * pp (u j - v j))) :=
          mul_le_mul_of_nonneg_left h4 hq0
      _ ≤ _ := mul_le_mul_of_nonneg_right (hQ i j) hpp0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key i j
  have e1 : ∑ i, ∑ j, (2 * β * ((P i j k - α) * (u i * u j - v i * v j))
      - 2 * β * (β * ((P i j k - α) * (u i * u j + v i * v j)))) =
      2 * β * ∑ i, ∑ j, (P i j k - α) * (u i * u j - v i * v j)
        - 2 * β * (β * ∑ i, ∑ j, (P i j k - α) * (u i * u j + v i * v j)) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have e2 : ∑ i, ∑ j, (1 - (m : ℝ) * α) * ((1 - β ^ 2) * (pp (u i - v i) * pp (u j - v j))) =
      (1 - β ^ 2) * (1 - (m : ℝ) * α) * (∑ i, pp (u i - v i)) ^ 2 := by
    rw [show (∑ i, pp (u i - v i)) ^ 2 = ∑ i, ∑ j, pp (u i - v i) * pp (u j - v j) by
      rw [sq, Finset.sum_mul_sum], Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2] at hsum
  rw [qso_sub_eq (α := α) hu.2 hv.2, qso_add_eq (α := α) hu.2 hv.2]
  linarith

theorem coord_le_beta {m : ℕ} {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {u v : Fin m → ℝ}
    (hu : u ∈ simplexAlpha m α) (hv : v ∈ simplexAlpha m α) (i : Fin m) :
    |u i - v i| ≤ phi s u v / (4 * s) * (u i + v i) := by
  have hpos : 0 < u i + v i := by linarith [hu.1 i, hv.1 i]
  have h1 : 4 * s * ratio (u i) (v i) ≤ phi s u v :=
    (mul_le_mul_of_nonneg_left (ratio_le_tau u v i) (by positivity)).trans (tau_le_phi s u v)
  have h2 : ratio (u i) (v i) * (u i + v i) = |u i - v i| := div_mul_cancel₀ _ hpos.ne'
  rw [← h2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]

theorem coord_lt_beta {m : ℕ} {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {u v : Fin m → ℝ}
    (hu : u ∈ simplexAlpha m α) (hv : v ∈ simplexAlpha m α)
    (hτ : 4 * s * tau u v < phi s u v) (i : Fin m) :
    |u i - v i| < phi s u v / (4 * s) * (u i + v i) := by
  have hpos : 0 < u i + v i := by linarith [hu.1 i, hv.1 i]
  have h1 : 4 * s * ratio (u i) (v i) < phi s u v :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ratio_le_tau u v i) (by positivity)) hτ
  have h2 : ratio (u i) (v i) * (u i + v i) = |u i - v i| := div_mul_cancel₀ _ hpos.ne'
  rw [← h2, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h1 hpos]

theorem beta_eq {m : ℕ} {s : ℝ} (hs : 0 < s) (u v : Fin m → ℝ) :
    phi s u v = 4 * s * (phi s u v / (4 * s)) := by
  rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (4 : ℝ) * s ≠ 0)]

/-- Lemma 3 (`ℓ¹` estimate): `‖Vu - Vv‖₁ ≤ 2 λ (1 - s) Φ_s(u, v)` for `s ≤ 1/2`. -/
theorem l1_contraction {m : ℕ} {α s : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 < α)
    (hlam : 0 ≤ 1 - (m : ℝ) * α) (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hP : IsHeredity α P)
    {u v : Fin m → ℝ} (hu : u ∈ simplexAlpha m α) (hv : v ∈ simplexAlpha m α) :
    l1 (qso P u) (qso P v) ≤ 2 * (1 - (m : ℝ) * α) * (1 - s) * phi s u v := by
  by_cases huv : u = v
  · subst huv
    rw [l1_self, phi_self, mul_zero]
  have hu' := simplexAlpha_subset hα.le hu
  have hv' := simplexAlpha_subset hα.le hv
  obtain ⟨β, hβdef⟩ : ∃ β, β = phi s u v / (4 * s) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; exact div_pos (phi_pos s huv) (by positivity)
  have hΦβ : phi s u v = 4 * s * β := by rw [hβdef]; exact beta_eq hs u v
  have hb : ∀ i, |u i - v i| ≤ β * (u i + v i) := fun i => by
    rw [hβdef]; exact coord_le_beta hα hs hu hv i
  have hl : l1 u v ≤ 4 * s * β := hΦβ ▸ l1_le_phi s u v
  have hX := sum_pair_l1 hu' hv' hβ hb
  have hL := l1_qso_le hP hu.2 hv.2
  have hquad : 2 * β * l1 u v - l1 u v ^ 2 / 2 ≤ 8 * s * (1 - s) * β ^ 2 := by
    have h4 : 0 ≤ 4 * β - 4 * s * β - l1 u v := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hl) h4]
  have h1 : β * l1 (qso P u) (qso P v) ≤ β * (2 * (1 - (m : ℝ) * α) * (1 - s) * phi s u v) := by
    rw [hΦβ]
    nlinarith [mul_le_mul_of_nonneg_left hL hβ.le, mul_le_mul_of_nonneg_left (hX.trans hquad) hlam]
  exact le_of_mul_le_mul_left h1 hβ

/-- Strict form of Lemma 3 when the Thompson part of `Φ_s(u, v)` is not attained. -/
theorem l1_contraction_strict {m : ℕ} {α s : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 < α)
    (hlam : 0 ≤ 1 - (m : ℝ) * α) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (hq : 2 * (1 - (m : ℝ) * α) * (1 - s) ≤ 1) (hP : IsHeredity α P) {u v : Fin m → ℝ}
    (hu : u ∈ simplexAlpha m α) (hv : v ∈ simplexAlpha m α) (huv : u ≠ v)
    (hτ : 4 * s * tau u v < phi s u v) : l1 (qso P u) (qso P v) < phi s u v := by
  have hu' := simplexAlpha_subset hα.le hu
  have hv' := simplexAlpha_subset hα.le hv
  obtain ⟨β, hβdef⟩ : ∃ β, β = phi s u v / (4 * s) := ⟨_, rfl⟩
  have hΦ := phi_pos s huv
  have hβ : 0 < β := by rw [hβdef]; exact div_pos hΦ (by positivity)
  have hΦβ : phi s u v = 4 * s * β := by rw [hβdef]; exact beta_eq hs u v
  have hb : ∀ i, |u i - v i| < β * (u i + v i) := fun i => by
    rw [hβdef]; exact coord_lt_beta hα hs hu hv hτ i
  have hl : l1 u v ≤ 4 * s * β := hΦβ ▸ l1_le_phi s u v
  have hX := sum_pair_l1_strict hu' hv' huv hβ hb
  have hL := l1_qso_le hP hu.2 hv.2
  have hquad : 2 * β * l1 u v - l1 u v ^ 2 / 2 ≤ 8 * s * (1 - s) * β ^ 2 := by
    have h4 : 0 ≤ 4 * β - 4 * s * β - l1 u v := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hl) h4]
  have hfin : 2 * (1 - (m : ℝ) * α) * (1 - s) * (4 * s * β) ≤ 4 * s * β :=
    by nlinarith [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ 4 * s * β)]
  have h1 : β * l1 (qso P u) (qso P v) < β * phi s u v := by
    rcases hlam.lt_or_eq with hpos | hzero
    · have h2 := mul_lt_mul_of_pos_left hX hpos
      rw [hΦβ]
      nlinarith [mul_le_mul_of_nonneg_left hL hβ.le, mul_le_mul_of_nonneg_left hquad hlam]
    · rw [← hzero, zero_mul] at hL
      nlinarith [mul_le_mul_of_nonneg_left hL hβ.le, mul_pos hβ hΦ]
  exact lt_of_mul_lt_mul_left h1 hβ.le

/-- The Thompson contraction factor `max (1 - (α - λ s²)/(1 - (m-1)α)) (λ / (λ + 2α))`. -/
def qTau (m : ℕ) (α s : ℝ) : ℝ :=
  max (1 - (α - (1 - (m : ℝ) * α) * s ^ 2) / (1 - ((m : ℝ) - 1) * α))
    ((1 - (m : ℝ) * α) / ((1 - (m : ℝ) * α) + 2 * α))

/-- The `Φ_s` contraction factor `max (2 λ (1 - s)) (qTau m α s)`. -/
def qConst (m : ℕ) (α s : ℝ) : ℝ := max (2 * (1 - (m : ℝ) * α) * (1 - s)) (qTau m α s)

theorem qTau_nonneg {m : ℕ} {α s : ℝ} (hα : 0 < α) (hlam : 0 ≤ 1 - (m : ℝ) * α) :
    0 ≤ qTau m α s :=
  le_max_of_le_right (div_nonneg hlam (by linarith))

theorem qConst_nonneg {m : ℕ} {α s : ℝ} (hα : 0 < α) (hlam : 0 ≤ 1 - (m : ℝ) * α) :
    0 ≤ qConst m α s :=
  le_max_of_le_right (qTau_nonneg hα hlam)

theorem scaled_tau_le {m : ℕ} {u v : Fin m → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (h : ∀ k, 4 * s * ratio (u k) (v k) ≤ c) : 4 * s * tau u v ≤ c := by
  have h1 : tau u v ≤ c / (4 * s) := (tau_le_iff (by positivity)).2 fun k => by
    rw [le_div_iff₀ (by positivity)]; linarith [h k]
  calc 4 * s * tau u v ≤ 4 * s * (c / (4 * s)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c := by rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (4 : ℝ) * s ≠ 0)]

theorem scaled_tau_lt {m : ℕ} {u v : Fin m → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (h : ∀ k, 4 * s * ratio (u k) (v k) < c) : 4 * s * tau u v < c := by
  have h1 : tau u v < c / (4 * s) := (tau_lt_iff (by positivity)).2 fun k => by
    rw [lt_div_iff₀ (by positivity)]; linarith [h k]
  calc 4 * s * tau u v < 4 * s * (c / (4 * s)) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = c := by rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (4 : ℝ) * s ≠ 0)]

/-- Lemma 4 (Thompson estimate): `4 s τ(Vu, Vv) ≤ qTau · Φ_s(u, v)`, and `4 s τ(Vu, Vv) <
Φ_s(u, v)` for `u ≠ v`, whenever `λ s² ≤ α`. -/
theorem tau_contraction {m : ℕ} {α s : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 < α)
    (hlam : 0 ≤ 1 - (m : ℝ) * α) (hs : 0 < s) (hsα : (1 - (m : ℝ) * α) * s ^ 2 ≤ α)
    (hP : IsHeredity α P) {u v : Fin m → ℝ} (hu : u ∈ simplexAlpha m α)
    (hv : v ∈ simplexAlpha m α) :
    4 * s * tau (qso P u) (qso P v) ≤ qTau m α s * phi s u v ∧
      (u ≠ v → 4 * s * tau (qso P u) (qso P v) < phi s u v) := by
  by_cases huv : u = v
  · subst huv
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [tau_self, phi_self]; simp
  have hu' := simplexAlpha_subset hα.le hu
  have hv' := simplexAlpha_subset hα.le hv
  have hVu := qso_mem_simplexAlpha hP hu'
  have hVv := qso_mem_simplexAlpha hP hv'
  have hUpos : 0 < 1 - ((m : ℝ) - 1) * α := by linarith
  have hΦ := phi_pos s huv
  obtain ⟨β, hβdef⟩ : ∃ β, β = phi s u v / (4 * s) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; exact div_pos hΦ (by positivity)
  have hΦβ : phi s u v = 4 * s * β := by rw [hβdef]; exact beta_eq hs u v
  have hb : ∀ i, |u i - v i| ≤ β * (u i + v i) := fun i => by
    rw [hβdef]; exact coord_le_beta hα hs hu hv i
  have hb' : ∀ i, |v i - u i| ≤ β * (v i + u i) := fun i => by
    rw [abs_sub_comm, add_comm]; exact hb i
  have hl : l1 u v ≤ 4 * s * β := hΦβ ▸ l1_le_phi s u v
  have hl0 := l1_nonneg u v
  obtain ⟨hpp, -⟩ := sum_pp_np (u := u) (v := v) (by rw [hu.2, hv.2])
  obtain ⟨hpp', -⟩ := sum_pp_np (u := v) (v := u) (by rw [hu.2, hv.2])
  rw [l1_comm] at hpp'
  have hq0 := qTau_nonneg (s := s) hα hlam
  have key : ∀ k, 4 * s * ratio (qso P u k) (qso P v k) ≤ qTau m α s * phi s u v ∧
      4 * s * ratio (qso P u k) (qso P v k) < phi s u v := by
    intro k
    have ha1 : α ≤ qso P u k := hVu.1 k
    have hb1 : α ≤ qso P v k := hVv.1 k
    have ha2 : qso P u k ≤ 1 - ((m : ℝ) - 1) * α := le_one_sub_of_mem hVu k
    have hb2 : qso P v k ≤ 1 - ((m : ℝ) - 1) * α := le_one_sub_of_mem hVv k
    have hS : 0 < qso P u k + qso P v k := by linarith
    rcases lt_or_ge β 1 with hβ1 | hβ1
    · have t1 := thompson_one_side hP hu' hv' hβ hβ1.le hb k
      have t2 := thompson_one_side hP hv' hu' hβ hβ1.le hb' k
      rw [hpp] at t1
      rw [hpp'] at t2
      have hb2le : 0 ≤ 1 - β ^ 2 := sub_nonneg.2 (pow_le_one₀ hβ.le hβ1.le)
      have hl2 : (l1 u v / 2) ^ 2 ≤ 4 * s ^ 2 * β ^ 2 := by
        have h := mul_le_mul hl hl hl0 (by positivity)
        linarith
      have hlam2 : 0 ≤ (1 - β ^ 2) * (1 - (m : ℝ) * α) := mul_nonneg hb2le hlam
      have hR := mul_le_mul_of_nonneg_left hl2 hlam2
      have habs : 2 * β * (|qso P u k - qso P v k| - β * (qso P u k + qso P v k)) ≤
          -4 * β ^ 2 * α + (1 - β ^ 2) * (1 - (m : ℝ) * α) * (4 * s ^ 2 * β ^ 2) := by
        rcases le_total 0 (qso P u k - qso P v k) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      have hδ : (1 - β ^ 2) * (1 - (m : ℝ) * α) * (4 * s ^ 2 * β ^ 2) ≤
          4 * β ^ 2 * ((1 - (m : ℝ) * α) * s ^ 2) := by
        have h := mul_nonneg (mul_nonneg (sq_nonneg β) hlam) (mul_nonneg (sq_nonneg s) (sq_nonneg β))
        linarith
      have hst : (1 - β ^ 2) * (1 - (m : ℝ) * α) * (4 * s ^ 2 * β ^ 2) ≤
          (1 - β ^ 2) * (4 * β ^ 2) * α := by
        have h5 : 0 ≤ (1 - β ^ 2) * (4 * β ^ 2) := mul_nonneg hb2le (by positivity)
        have h := mul_le_mul_of_nonneg_left hsα h5
        linarith
      have hA : |qso P u k - qso P v k| ≤
          β * (qso P u k + qso P v k) - 2 * β * (α - (1 - (m : ℝ) * α) * s ^ 2) := by
        have h : 2 * β * (|qso P u k - qso P v k| - β * (qso P u k + qso P v k)) ≤
            2 * β * (-2 * β * (α - (1 - (m : ℝ) * α) * s ^ 2)) := by linarith
        have h' := le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < 2 * β)
        linarith
      have hB : |qso P u k - qso P v k| < β * (qso P u k + qso P v k) := by
        have h4 : 0 < β ^ 4 * α := by positivity
        have h : 2 * β * (|qso P u k - qso P v k| - β * (qso P u k + qso P v k)) <
            2 * β * 0 := by linarith
        have h' := lt_of_mul_lt_mul_left h (by positivity : (0 : ℝ) ≤ 2 * β)
        linarith
      have hδ0 : 0 ≤ α - (1 - (m : ℝ) * α) * s ^ 2 := by linarith
      have hSU : (qso P u k + qso P v k) / (1 - ((m : ℝ) - 1) * α) ≤ 2 := by
        rw [div_le_iff₀ hUpos]; linarith
      have hfin : |qso P u k - qso P v k| ≤
          (1 - (α - (1 - (m : ℝ) * α) * s ^ 2) / (1 - ((m : ℝ) - 1) * α)) * β *
            (qso P u k + qso P v k) := by
        have e : (1 - (α - (1 - (m : ℝ) * α) * s ^ 2) / (1 - ((m : ℝ) - 1) * α)) * β *
            (qso P u k + qso P v k) = β * (qso P u k + qso P v k) -
              β * (α - (1 - (m : ℝ) * α) * s ^ 2) *
                ((qso P u k + qso P v k) / (1 - ((m : ℝ) - 1) * α)) := by ring
        rw [e]
        have h := mul_le_mul_of_nonneg_left hSU (mul_nonneg hβ.le hδ0)
        linarith
      have hr1 : ratio (qso P u k) (qso P v k) ≤
          (1 - (α - (1 - (m : ℝ) * α) * s ^ 2) / (1 - ((m : ℝ) - 1) * α)) * β :=
        (div_le_iff₀ hS).2 hfin
      have hr2 : ratio (qso P u k) (qso P v k) < β := (div_lt_iff₀ hS).2 hB
      constructor
      · calc 4 * s * ratio (qso P u k) (qso P v k)
            ≤ 4 * s * ((1 - (α - (1 - (m : ℝ) * α) * s ^ 2) / (1 - ((m : ℝ) - 1) * α)) * β) :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
          _ = (1 - (α - (1 - (m : ℝ) * α) * s ^ 2) / (1 - ((m : ℝ) - 1) * α)) * phi s u v := by
              rw [hΦβ]; ring
          _ ≤ qTau m α s * phi s u v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (phi_nonneg s u v)
      · rw [hΦβ]
        exact mul_lt_mul_of_pos_left hr2 (by positivity)
    · have hr := ratio_le_of_bounds hα ha1 ha2 hb1 hb2
      have e1 : (1 - ((m : ℝ) - 1) * α - α) / (1 - ((m : ℝ) - 1) * α + α) =
          (1 - (m : ℝ) * α) / ((1 - (m : ℝ) * α) + 2 * α) := by
        congr 1 <;> ring
      rw [e1] at hr
      have hlt1 : (1 - (m : ℝ) * α) / ((1 - (m : ℝ) * α) + 2 * α) < 1 :=
        (div_lt_one (by linarith)).2 (by linarith)
      have hge0 : 0 ≤ (1 - (m : ℝ) * α) / ((1 - (m : ℝ) * α) + 2 * α) :=
        div_nonneg hlam (by linarith)
      constructor
      · calc 4 * s * ratio (qso P u k) (qso P v k)
            ≤ 4 * s * ((1 - (m : ℝ) * α) / ((1 - (m : ℝ) * α) + 2 * α)) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ ≤ (1 - (m : ℝ) * α) / ((1 - (m : ℝ) * α) + 2 * α) * phi s u v := by
              rw [hΦβ]
              have h := mul_le_mul_of_nonneg_left hβ1
                (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * s) hge0)
              linarith
          _ ≤ qTau m α s * phi s u v :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (phi_nonneg s u v)
      · rw [hΦβ]
        have h1 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * s)
        have h2 := mul_lt_mul_of_pos_left hlt1 (by positivity : (0 : ℝ) < 4 * s)
        have h3 := mul_le_mul_of_nonneg_left hβ1 (by positivity : (0 : ℝ) ≤ 4 * s)
        linarith
  exact ⟨scaled_tau_le hs (mul_nonneg hq0 (phi_nonneg s u v)) fun k => (key k).1,
    fun _ => scaled_tau_lt hs hΦ fun k => (key k).2⟩

/-- One-step contraction: `Φ_s(Vu, Vv) ≤ qConst m α s · Φ_s(u, v)` on `S_α`. -/
theorem phi_contraction {m : ℕ} {α s : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 < α)
    (hlam : 0 ≤ 1 - (m : ℝ) * α) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (hsα : (1 - (m : ℝ) * α) * s ^ 2 ≤ α) (hP : IsHeredity α P) {u v : Fin m → ℝ}
    (hu : u ∈ simplexAlpha m α) (hv : v ∈ simplexAlpha m α) :
    phi s (qso P u) (qso P v) ≤ qConst m α s * phi s u v := by
  have h1 := l1_contraction hα hlam hs hs2 hP hu hv
  have h2 := (tau_contraction hα hlam hs hsα hP hu hv).1
  have hΦ := phi_nonneg s u v
  exact max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ))
    (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ))

theorem qConst_le_one {m : ℕ} {α s : ℝ} (hα : 0 < α) (hlam : 0 ≤ 1 - (m : ℝ) * α)
    (hsα : (1 - (m : ℝ) * α) * s ^ 2 ≤ α) (hq : 2 * (1 - (m : ℝ) * α) * (1 - s) ≤ 1) :
    qConst m α s ≤ 1 :=
  max_le hq (max_le (sub_le_self _ (div_nonneg (by linarith) (by linarith)))
    ((div_le_one (by linarith)).2 (by linarith)))

theorem qConst_lt_one {m : ℕ} {α s : ℝ} (hα : 0 < α) (hlam : 0 ≤ 1 - (m : ℝ) * α)
    (hsα : (1 - (m : ℝ) * α) * s ^ 2 < α) (hq : 2 * (1 - (m : ℝ) * α) * (1 - s) < 1) :
    qConst m α s < 1 :=
  max_lt hq (max_lt (sub_lt_self _ (div_pos (by linarith) (by linarith)))
    ((div_lt_one (by linarith)).2 (by linarith)))

theorem phi_qso_le_self {m : ℕ} {α s : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 < α)
    (hlam : 0 ≤ 1 - (m : ℝ) * α) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (hsα : (1 - (m : ℝ) * α) * s ^ 2 ≤ α) (hq : 2 * (1 - (m : ℝ) * α) * (1 - s) ≤ 1)
    (hP : IsHeredity α P) {u v : Fin m → ℝ} (hu : u ∈ simplexAlpha m α)
    (hv : v ∈ simplexAlpha m α) : phi s (qso P u) (qso P v) ≤ phi s u v :=
  (phi_contraction hα hlam hs hs2 hsα hP hu hv).trans
    (mul_le_of_le_one_left (phi_nonneg s u v) (qConst_le_one hα hlam hsα hq))

/-- `V²` is strictly `Φ_s`-contractive whenever `2 λ (1 - s) ≤ 1` and `λ s² ≤ α`. -/
theorem phi_qso_sq_lt {m : ℕ} {α s : ℝ} {P : Fin m → Fin m → Fin m → ℝ} (hα : 0 < α)
    (hlam : 0 ≤ 1 - (m : ℝ) * α) (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (hsα : (1 - (m : ℝ) * α) * s ^ 2 ≤ α) (hq : 2 * (1 - (m : ℝ) * α) * (1 - s) ≤ 1)
    (hP : IsHeredity α P) {u v : Fin m → ℝ} (hu : u ∈ simplexAlpha m α)
    (hv : v ∈ simplexAlpha m α) (huv : u ≠ v) :
    phi s (qso P (qso P u)) (qso P (qso P v)) < phi s u v := by
  have hu1 := qso_mem_simplexAlpha hP (simplexAlpha_subset hα.le hu)
  have hv1 := qso_mem_simplexAlpha hP (simplexAlpha_subset hα.le hv)
  have hne1 := phi_qso_le_self hα hlam hs hs2 hsα hq hP hu hv
  have hτ1 := (tau_contraction hα hlam hs hsα hP hu hv).2 huv
  by_cases h1 : qso P u = qso P v
  · rw [h1, phi_self]; exact phi_pos s huv
  rcases hne1.lt_or_eq with hlt | heq
  · exact lt_of_le_of_lt (phi_qso_le_self hα hlam hs hs2 hsα hq hP hu1 hv1) hlt
  · have hτ' : 4 * s * tau (qso P u) (qso P v) < phi s (qso P u) (qso P v) := by
      rw [heq]; exact hτ1
    have hA := l1_contraction_strict hα hlam hs hs2 hq hP hu1 hv1 h1 hτ'
    have hB := (tau_contraction hα hlam hs hsα hP hu1 hv1).2 h1
    rw [← heq]
    exact max_lt hA hB

/-! ## Convergence principle -/

/-- On a compact set, a continuous map that is nonexpansive for a continuous `d` dominating the
distance, and whose square strictly decreases `d`, has a fixed point attracting every orbit. -/
theorem tendsto_of_sq_strict {E : Type*} [MetricSpace E] {K : Set E} (hK : IsCompact K)
    (hKne : K.Nonempty) {V : E → E} (hVK : ∀ x ∈ K, V x ∈ K) (hVc : ContinuousOn V K)
    {d : E → E → ℝ} (hdc : ContinuousOn (fun q : E × E => d q.1 q.2) (K ×ˢ K))
    (hdist : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ d x y) (hdself : ∀ x ∈ K, d x x = 0)
    (hne : ∀ x ∈ K, ∀ y ∈ K, d (V x) (V y) ≤ d x y)
    (hsq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → d (V (V x)) (V (V y)) < d x y) :
    ∃ p ∈ K, V p = p ∧ ∀ y ∈ K, Tendsto (fun n => V^[n] y) atTop (𝓝 p) := by
  have hTK : ∀ x ∈ K, V (V x) ∈ K := fun x hx => hVK _ (hVK x hx)
  have hTc : ContinuousOn (fun x => V (V x)) K := hVc.comp hVc fun x hx => hVK x hx
  have hgc : ContinuousOn (fun x => d x (V (V x))) K :=
    hdc.comp (continuousOn_id.prodMk hTc) fun x hx => ⟨hx, hTK x hx⟩
  obtain ⟨p, hpK, hpmin⟩ := hK.exists_isMinOn hKne hgc
  have hTp : V (V p) = p := by
    by_contra h
    have h1 := hsq p hpK (V (V p)) (hTK p hpK) (Ne.symm h)
    have h2 := isMinOn_iff.1 hpmin _ (hTK p hpK)
    linarith
  have hVp : V p = p := by
    by_contra h
    have h1 := hsq (V p) (hVK p hpK) p hpK h
    rw [hTp] at h1
    exact lt_irrefl _ h1
  refine ⟨p, hpK, hVp, fun y hy => ?_⟩
  have hxK : ∀ n, V^[n] y ∈ K := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hVK _ ih
  have hb_succ : ∀ n, d (V^[n + 1] y) p ≤ d (V^[n] y) p := by
    intro n
    have h := hne _ (hxK n) _ hpK
    rw [hVp] at h
    rw [Function.iterate_succ_apply']
    exact h
  have hanti : Antitone fun n => d (V^[n] y) p := antitone_nat_of_succ_le hb_succ
  have hbnn : ∀ n, 0 ≤ d (V^[n] y) p := fun n => dist_nonneg.trans (hdist _ (hxK n) _ hpK)
  have hbt : Tendsto (fun n => d (V^[n] y) p) atTop (𝓝 (⨅ n, d (V^[n] y) p)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hbnn n⟩
  obtain ⟨z, hzK, φ, hφ, hφt⟩ := hK.tendsto_subseq (x := fun n => V^[n] y) hxK
  have hpair : ∀ (w : ℕ → E) (a : E), (∀ n, w n ∈ K) → a ∈ K → Tendsto w atTop (𝓝 a) →
      Tendsto (fun n => d (w n) p) atTop (𝓝 (d a p)) := by
    intro w a hw ha ht
    have h1 : Tendsto (fun n => (w n, p)) atTop (𝓝[K ×ˢ K] (a, p)) :=
      tendsto_nhdsWithin_iff.2 ⟨ht.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n => ⟨hw n, hpK⟩⟩
    exact (hdc (a, p) ⟨ha, hpK⟩).tendsto.comp h1
  have h1 : Tendsto (fun n => d (V^[φ n] y) p) atTop (𝓝 (d z p)) :=
    hpair (fun n => V^[φ n] y) z (fun n => hxK _) hzK hφt
  have hTt : Tendsto (fun n => V (V (V^[φ n] y))) atTop (𝓝 (V (V z))) :=
    (hTc z hzK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφt, Eventually.of_forall fun n => hxK _⟩)
  have h2 : Tendsto (fun n => d (V^[φ n + 1 + 1] y) p) atTop (𝓝 (d (V (V z)) p)) := by
    have e : (fun n => d (V^[φ n + 1 + 1] y) p) = fun n => d (V (V (V^[φ n] y))) p :=
      funext fun n => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [e]
    exact hpair _ _ (fun n => hTK _ (hxK _)) (hTK z hzK) hTt
  have hmono2 : Tendsto (fun n => φ n + 1 + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hφ.tendsto_atTop
  have hzL := tendsto_nhds_unique h1 (hbt.comp hφ.tendsto_atTop)
  have hTzL := tendsto_nhds_unique h2 (hbt.comp hmono2)
  have hzp : z = p := by
    by_contra h
    have h3 := hsq z hzK p hpK h
    rw [hTp] at h3
    linarith
  have hL0 : (⨅ n, d (V^[n] y) p) = 0 := by rw [← hzL, hzp, hdself p hpK]
  rw [hL0] at hbt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun n => dist_nonneg) (fun n => hdist _ (hxK n) _ hpK) hbt)

/-! ## Sufficiency: regularity for `α ≥ α_m` -/

theorem threshold_params {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : alphaStar m ≤ α) :
    0 < α ∧ 0 < sStar m ∧ sStar m ≤ 1 / 2 ∧ (1 - (m : ℝ) * α) * sStar m ^ 2 ≤ α ∧
      2 * (1 - (m : ℝ) * α) * (1 - sStar m) ≤ 1 := by
  have h1 := alphaStar_pos hm
  have h2 := one_sub_mul_alphaStar hm
  have h3 := lambdaStar_mul_sStar_sq hm
  have h4 := two_mul_lambdaStar_mul (m := m)
  have hs0 := sStar_pos m
  have hs2 := sStar_le_half m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hle : 1 - (m : ℝ) * α ≤ lambdaStar m := by
    rw [← h2]; nlinarith [mul_le_mul_of_nonneg_left hα hm0]
  refine ⟨by linarith, hs0, hs2, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg (sStar m))]
  · nlinarith [mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 - sStar m)]

theorem threshold_params_strict {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : alphaStar m < α) :
    (1 - (m : ℝ) * α) * sStar m ^ 2 < α ∧ 2 * (1 - (m : ℝ) * α) * (1 - sStar m) < 1 := by
  have h2 := one_sub_mul_alphaStar hm
  have h3 := lambdaStar_mul_sStar_sq hm
  have h4 := two_mul_lambdaStar_mul (m := m)
  have hs0 := sStar_pos m
  have hs2 := sStar_le_half m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : 1 - (m : ℝ) * α < lambdaStar m := by
    rw [← h2]; nlinarith [mul_lt_mul_of_pos_left hα hm0]
  constructor
  · nlinarith [mul_lt_mul_of_pos_right hlt (pow_pos hs0 2)]
  · nlinarith [mul_lt_mul_of_pos_right hlt (by linarith : (0 : ℝ) < 1 - sStar m)]

/-- Theorem 1(1): for `α_m < α ≤ 1/m`, every `V` with `P_{ij,k} ≥ α` is a uniform
`Φ_{s_m}`-contraction on `S_α` with factor `qConst m α s_m < 1` depending only on `m, α`. -/
theorem uniform_contraction {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : alphaStar m < α)
    (hα1 : (m : ℝ) * α ≤ 1) :
    0 ≤ qConst m α (sStar m) ∧ qConst m α (sStar m) < 1 ∧
      ∀ P : Fin m → Fin m → Fin m → ℝ, IsHeredity α P → ∀ u ∈ simplexAlpha m α,
        ∀ v ∈ simplexAlpha m α,
          phi (sStar m) (qso P u) (qso P v) ≤ qConst m α (sStar m) * phi (sStar m) u v := by
  obtain ⟨hα0, hs0, hs2, hsα, -⟩ := threshold_params hm hα.le
  obtain ⟨hsα', hq'⟩ := threshold_params_strict hm hα
  have hlam : 0 ≤ 1 - (m : ℝ) * α := by linarith
  exact ⟨qConst_nonneg hα0 hlam, qConst_lt_one hα0 hlam hsα' hq',
    fun P hP u hu v hv => phi_contraction hα0 hlam hs0 hs2 hsα hP hu hv⟩

/-- Geometric convergence to a fixed point above the threshold. -/
theorem geometric_rate {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : alphaStar m < α)
    (hα1 : (m : ℝ) * α ≤ 1) {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P)
    {p : Fin m → ℝ} (hp : p ∈ simplexAlpha m α) (hpV : qso P p = p) {x : Fin m → ℝ}
    (hx : x ∈ simplexAlpha m α) (n : ℕ) :
    phi (sStar m) ((qso P)^[n] x) p ≤ qConst m α (sStar m) ^ n * phi (sStar m) x p := by
  obtain ⟨hq0, -, hc⟩ := uniform_contraction hm hα hα1
  have hα0 : 0 < α := (alphaStar_pos hm).trans hα
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc phi (sStar m) (qso P ((qso P)^[n] x)) p
          = phi (sStar m) (qso P ((qso P)^[n] x)) (qso P p) := by rw [hpV]
      _ ≤ qConst m α (sStar m) * phi (sStar m) ((qso P)^[n] x) p :=
          hc P hP _ (iterate_mem hα0.le hP hx n) p hp
      _ ≤ qConst m α (sStar m) * (qConst m α (sStar m) ^ n * phi (sStar m) x p) :=
          mul_le_mul_of_nonneg_left ih hq0
      _ = _ := by ring

/-- Theorem 1(1)–(2): for `α ≥ α_m` (including `α = α_m`), every QSO with `P_{ij,k} ≥ α` has a
unique fixed point in the simplex, and it attracts every trajectory. -/
theorem regular_of_alphaStar_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : alphaStar m ≤ α)
    {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P) :
    ∃ p ∈ simplexAlpha m α, qso P p = p ∧
      (∀ x ∈ simplex m, Tendsto (fun n => (qso P)^[n] x) atTop (𝓝 p)) ∧
      ∀ y ∈ simplex m, qso P y = y → y = p := by
  obtain ⟨hα0, hs0, hs2, hsα, hq⟩ := threshold_params hm hα
  have hlam : 0 ≤ 1 - (m : ℝ) * α := by linarith [mul_le_one_of_isHeredity hP (by omega)]
  have hK := isCompact_simplexAlpha (m := m) hα0.le
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hKne : (simplexAlpha m α).Nonempty := by
    refine ⟨qso P fun _ => 1 / (m : ℝ), qso_mem_simplexAlpha hP ⟨fun _ => by positivity, ?_⟩⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨p, hpK, hpV, hconv⟩ := tendsto_of_sq_strict hK hKne
    (fun x hx => qso_mem_simplexAlpha hP (simplexAlpha_subset hα0.le hx))
    (continuous_qso P).continuousOn (continuousOn_phi (sStar m) hα0)
    (fun x _ y _ => (dist_le_l1 x y).trans (l1_le_phi _ x y)) (fun x _ => phi_self _ x)
    (fun x hx y hy => phi_qso_le_self hα0 hlam hs0 hs2 hsα hq hP hx hy)
    (fun x hx y hy hxy => phi_qso_sq_lt hα0 hlam hs0 hs2 hsα hq hP hx hy hxy)
  have hall : ∀ x ∈ simplex m, Tendsto (fun n => (qso P)^[n] x) atTop (𝓝 p) := by
    intro x hx
    have h1 := hconv (qso P x) (qso_mem_simplexAlpha hP hx)
    have e : (fun n => (qso P)^[n + 1] x) = fun n => (qso P)^[n] (qso P x) :=
      funext fun n => Function.iterate_succ_apply _ _ _
    rw [← e] at h1
    exact (tendsto_add_atTop_iff_nat 1).1 h1
  refine ⟨p, hpK, hpV, hall, fun y hy hyV => ?_⟩
  have hc : Tendsto (fun n => (qso P)^[n] y) atTop (𝓝 y) := by
    have e : (fun n => (qso P)^[n] y) = fun _ => y := funext fun n => Function.iterate_fixed hyV n
    rw [e]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hc (hall y hy)

theorem isRegular_of_alphaStar_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : alphaStar m ≤ α)
    {P : Fin m → Fin m → Fin m → ℝ} (hP : IsHeredity α P) : IsRegular P := by
  obtain ⟨p, -, -, h, -⟩ := regular_of_alphaStar_le hm hα hP
  exact fun x hx => ⟨p, h x hx⟩

/-- For `m = 2` every QSO with all coefficients above `α_2^Φ = alphaStar 2` is regular, and
`alphaStar 2 < (3 - √7)/2`; so the value `(3 - √7)/2` stated for `m = 2` is not the least
threshold. -/
theorem theorem7_two_not_least :
    ∃ a < (3 - Real.sqrt 7) / 2, ∀ P : Fin 2 → Fin 2 → Fin 2 → ℝ, IsHeredity 0 P →
      (∀ i j k, a < P i j k) → IsRegular P :=
  ⟨alphaStar 2, alphaStar_two_lt, fun _ hP hgt =>
    isRegular_of_alphaStar_le (by norm_num) le_rfl
      ⟨fun i j k => (hgt i j k).le, hP.2.1, hP.2.2⟩⟩

/-! ## Necessity: period-2 orbits below the threshold -/

/-- A QSO with a period-2 orbit `u ≠ v` is not regular. -/
theorem not_regular_of_two_cycle {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ} {u v : Fin m → ℝ}
    (hu : u ∈ simplex m) (huv : u ≠ v) (h1 : qso P u = v) (h2 : qso P v = u) :
    ¬ IsRegular P := by
  intro hreg
  obtain ⟨y, hy⟩ := hreg u hu
  have heven : ∀ n, (qso P)^[2 * n] u = u := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, h1, h2]
  have hodd : ∀ n, (qso P)^[2 * n + 1] u = v := fun n => by
    rw [Function.iterate_succ_apply', heven, h1]
  have t1 := hy.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id)
  have t2 := hy.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)
  have e1 : ((fun n => (qso P)^[n] u) ∘ fun n => 2 * n) = fun _ => u := funext heven
  have e2 : ((fun n => (qso P)^[n] u) ∘ fun n => 2 * n + 1) = fun _ => v := funext hodd
  rw [e1] at t1
  rw [e2] at t2
  exact huv ((tendsto_nhds_unique tendsto_const_nhds t1).trans
    (tendsto_nhds_unique tendsto_const_nhds t2).symm)

/-- Offspring class for the period-2 family on `{0, 1} ∪ A`, `A = {2, …, m - 1}`: `0` for
`(1,1), (1,A), (A,1)`; `1` for `(0,0), (0,A), (A,0)`; `2` for `(0,1), (1,0), (A,A)`. -/
def cycTarget (a b : ℕ) : ℕ :=
  if (a = 1 ∧ b ≠ 0) ∨ (b = 1 ∧ a ≠ 0) then 0
  else if (a = 0 ∧ b ≠ 1) ∨ (b = 0 ∧ a ≠ 1) then 1 else 2

theorem cycTarget_comm (a b : ℕ) : cycTarget a b = cycTarget b a := by
  unfold cycTarget; split_ifs <;> omega

theorem cycTarget_le (a b : ℕ) : cycTarget a b ≤ 2 := by
  unfold cycTarget; split_ifs <;> omega

theorem cycTarget_zero_zero : cycTarget 0 0 = 1 := by decide
theorem cycTarget_zero_one : cycTarget 0 1 = 2 := by decide
theorem cycTarget_one_zero : cycTarget 1 0 = 2 := by decide
theorem cycTarget_one_one : cycTarget 1 1 = 0 := by decide

theorem cycTarget_zero_A (a : ℕ) : cycTarget 0 (a + 1 + 1) = 1 := by
  unfold cycTarget; rw [if_neg (by omega), if_pos (by omega)]
theorem cycTarget_one_A (a : ℕ) : cycTarget 1 (a + 1 + 1) = 0 := by
  unfold cycTarget; rw [if_pos (by omega)]
theorem cycTarget_A_zero (a : ℕ) : cycTarget (a + 1 + 1) 0 = 1 := by
  unfold cycTarget; rw [if_neg (by omega), if_pos (by omega)]
theorem cycTarget_A_one (a : ℕ) : cycTarget (a + 1 + 1) 1 = 0 := by
  unfold cycTarget; rw [if_pos (by omega)]
theorem cycTarget_A_A (a b : ℕ) : cycTarget (a + 1 + 1) (b + 1 + 1) = 2 := by
  unfold cycTarget; rw [if_neg (by omega), if_neg (by omega)]

/-- Shmalo's period-2 QSO on `S^{n+2}`: `P_{ij,k} = α + λ [k = cycTarget i j]`,
`λ = 1 - (n+3) α`. -/
def cycP (n : ℕ) (α : ℝ) : Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → ℝ :=
  fun i j k => α + (1 - ((n : ℝ) + 3) * α) * (if (k : ℕ) = cycTarget i j then 1 else 0)

theorem sum_indicator {n t : ℕ} (ht : t < n + 3) :
    ∑ k : Fin (n + 3), (if (k : ℕ) = t then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cycP_isHeredity {n : ℕ} {α : ℝ} (hlam : 0 ≤ 1 - ((n : ℝ) + 3) * α) :
    IsHeredity α (cycP n α) := by
  refine ⟨fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩
  · unfold cycP; split_ifs <;> nlinarith
  · unfold cycP; rw [cycTarget_comm]
  · unfold cycP
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_indicator (t := cycTarget i j) (by have := cycTarget_le i j; omega)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat]
    ring

/-- The orbit points `(a, b, c, α, …, α)`. -/
def cycVec (n : ℕ) (a b c α : ℝ) : Fin (n + 3) → ℝ :=
  fun i => if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else if (i : ℕ) = 2 then c else α

theorem sum_split {n : ℕ} (f : Fin (n + 3) → ℝ) :
    ∑ i, f i = f 0 + f 1 + ∑ j : Fin (n + 1), f j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one']
  ring

theorem cycVec_zero {n : ℕ} {a b c α : ℝ} : cycVec n a b c α 0 = a := by
  unfold cycVec; rw [Fin.val_zero, if_pos rfl]

theorem cycVec_one {n : ℕ} {a b c α : ℝ} : cycVec n a b c α 1 = b := by
  unfold cycVec; rw [Fin.val_one, if_neg (by norm_num), if_pos rfl]

theorem cycVec_two {n : ℕ} {a b c α : ℝ} : cycVec n a b c α (0 : Fin (n + 1)).succ.succ = c := by
  unfold cycVec
  rw [Fin.val_succ, Fin.val_succ, Fin.val_zero, if_neg (by norm_num), if_neg (by norm_num),
    if_pos (by norm_num)]

theorem cycVec_rest {n : ℕ} {a b c α : ℝ} (j : Fin n) :
    cycVec n a b c α j.succ.succ.succ = α := by
  unfold cycVec
  rw [Fin.val_succ, Fin.val_succ, Fin.val_succ, if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

theorem cycVec_sA {n : ℕ} {a b c α : ℝ} :
    ∑ j : Fin (n + 1), cycVec n a b c α j.succ.succ = c + n * α := by
  rw [Fin.sum_univ_succ, cycVec_two]
  simp only [cycVec_rest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cycVec_sum {n : ℕ} {a b c α : ℝ} (hc : c = 1 - (a + b) - n * α) :
    ∑ i, cycVec n a b c α i = 1 := by
  rw [sum_split, cycVec_zero, cycVec_one, cycVec_sA, hc]; ring

theorem cycVec_nonneg {n : ℕ} {a b c α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hα : 0 ≤ α)
    (i : Fin (n + 3)) : 0 ≤ cycVec n a b c α i := by
  unfold cycVec; split_ifs <;> assumption

/-- `∑_{i,j : cycTarget i j = k} x_i x_j`. -/
def cycSum (n : ℕ) (x : Fin (n + 3) → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), if k = cycTarget i j then x i * x j else 0

theorem qso_cycP {n : ℕ} {α : ℝ} {x : Fin (n + 3) → ℝ} (hx : ∑ i, x i = 1) (k : Fin (n + 3)) :
    qso (cycP n α) x k = α + (1 - ((n : ℝ) + 3) * α) * cycSum n x k := by
  unfold qso cycP cycSum
  have e : ∀ i j : Fin (n + 3),
      (α + (1 - ((n : ℝ) + 3) * α) * (if (k : ℕ) = cycTarget i j then 1 else 0)) * x i * x j
        = α * x i * x j + (1 - ((n : ℝ) + 3) * α) *
          (if (k : ℕ) = cycTarget i j then x i * x j else 0) := by
    intro i j; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_one]

theorem cycSum_zero {n : ℕ} (x : Fin (n + 3) → ℝ) :
    cycSum n x 0 = x 1 * x 1 + 2 * x 1 * ∑ j : Fin (n + 1), x j.succ.succ := by
  unfold cycSum
  simp [sum_split, cycTarget_zero_zero, cycTarget_zero_one, cycTarget_one_zero,
    cycTarget_one_one, cycTarget_zero_A, cycTarget_one_A, cycTarget_A_zero, cycTarget_A_one,
    cycTarget_A_A]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem cycSum_one {n : ℕ} (x : Fin (n + 3) → ℝ) :
    cycSum n x 1 = x 0 * x 0 + 2 * x 0 * ∑ j : Fin (n + 1), x j.succ.succ := by
  unfold cycSum
  simp [sum_split, cycTarget_zero_zero, cycTarget_zero_one, cycTarget_one_zero,
    cycTarget_one_one, cycTarget_zero_A, cycTarget_one_A, cycTarget_A_zero, cycTarget_A_one,
    cycTarget_A_A]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem cycSum_ge_three {n : ℕ} (x : Fin (n + 3) → ℝ) {k : ℕ} (hk : 3 ≤ k) : cycSum n x k = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    if_neg (by have := cycTarget_le i j; omega)

/-- The period-2 identity: under `λ(a + b) = 2λ - 1`, `λab = α` and `c = 1 - (a + b) - nα`,
`V(a, b, c, α, …) = (b, a, c, α, …)`. -/
theorem qso_cycVec {n : ℕ} {α a b c : ℝ} (hlam : 0 ≤ 1 - ((n : ℝ) + 3) * α)
    (hab : (1 - ((n : ℝ) + 3) * α) * (a + b) = 2 * (1 - ((n : ℝ) + 3) * α) - 1)
    (hprod : (1 - ((n : ℝ) + 3) * α) * (a * b) = α) (hc : c = 1 - (a + b) - n * α) :
    qso (cycP n α) (cycVec n a b c α) = cycVec n b a c α := by
  have hx := cycVec_sum (n := n) (a := a) (b := b) (α := α) hc
  have hsA := cycVec_sA (n := n) (a := a) (b := b) (c := c) (α := α)
  have h0 : qso (cycP n α) (cycVec n a b c α) 0 = b := by
    rw [qso_cycP hx, Fin.val_zero, cycSum_zero, cycVec_one, hsA]
    linear_combination (-b) * hab - hprod + 2 * (1 - ((n : ℝ) + 3) * α) * b * hc
  have h1 : qso (cycP n α) (cycVec n a b c α) 1 = a := by
    rw [qso_cycP hx, Fin.val_one, cycSum_one, cycVec_zero, hsA]
    linear_combination (-a) * hab - hprod + 2 * (1 - ((n : ℝ) + 3) * α) * a * hc
  have hrest : ∀ j : Fin n, qso (cycP n α) (cycVec n a b c α) j.succ.succ.succ = α := by
    intro j
    rw [qso_cycP hx, cycSum_ge_three _ (by simp only [Fin.val_succ]; omega)]
    ring
  have h2 : qso (cycP n α) (cycVec n a b c α) (0 : Fin (n + 1)).succ.succ = c := by
    have hs := qso_sum (cycP_isHeredity hlam) hx
    rw [sum_split, Fin.sum_univ_succ, h0, h1] at hs
    simp only [hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [h0, cycVec_zero]
  · refine Fin.cases ?_ (fun k => ?_) k
    · rw [Fin.succ_zero_eq_one', h1, cycVec_one]
    · refine Fin.cases ?_ (fun k => ?_) k
      · rw [h2, cycVec_two]
      · rw [hrest, cycVec_rest]

/-- Theorem 1(3) (necessity, following Shmalo): for `m = n + 3 ≥ 3` and `0 < α < α_m`, the QSO
`cycP n α` has all coefficients `≥ α`, minimum exactly `α`, and a period-2 orbit `u ≠ v` in
`S_α`; in particular it is not regular. -/
theorem not_regular_below (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα : α < alphaStar (n + 3)) :
    IsHeredity α (cycP n α) ∧ cycP n α 0 0 0 = α ∧
      (∃ u ∈ simplexAlpha (n + 3) α, ∃ v ∈ simplexAlpha (n + 3) α,
        u ≠ v ∧ qso (cycP n α) u = v ∧ qso (cycP n α) v = u) ∧ ¬ IsRegular (cycP n α) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 1 - ((n : ℝ) + 3) * α := ⟨_, rfl⟩
  obtain ⟨hr0, hr2, -⟩ := sqrt_facts (n + 3)
  have hstar := one_sub_mul_alphaStar (m := n + 3) (by omega)
  unfold lambdaStar at hstar
  generalize Real.sqrt (((n + 3 : ℕ) : ℝ) + 1) = r at hstar hr0 hr2
  push_cast at hstar hr2
  have hn0 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h2L : 1 / r < 2 * L - 1 := by
    have := mul_lt_mul_of_pos_left hα hn0
    rw [hL]; linarith
  have h1r : 1 < (2 * L - 1) * r := (div_lt_iff₀ hr0).1 h2L
  have hrinv : 0 < 1 / r := by positivity
  have hLhalf : 1 / 2 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hL1 : L < 1 := by rw [hL]; nlinarith
  have hlam : 0 ≤ 1 - ((n : ℝ) + 3) * α := by rw [← hL]; linarith
  have hsq : 1 < ((n : ℝ) + 4) * (2 * L - 1) ^ 2 := by nlinarith
  obtain ⟨D, hDdef⟩ : ∃ D, D = (2 * L - 1) ^ 2 - 4 * L * α := ⟨_, rfl⟩
  have hDe : ((n : ℝ) + 3) * D = ((n : ℝ) + 4) * (2 * L - 1) ^ 2 - 1 := by
    rw [hDdef, hL]; ring
  have hD : 0 < D := by nlinarith
  have hsD := Real.sq_sqrt hD.le
  have hsDpos := Real.sqrt_pos.2 hD
  have hsA : Real.sqrt D < 2 * L - 1 :=
    (Real.sqrt_lt' (by linarith)).2 (by rw [hDdef]; nlinarith [mul_pos hLpos hα0])
  obtain ⟨y1, hy1⟩ : ∃ y, y = (2 * L - 1 - Real.sqrt D) / (2 * L) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = (2 * L - 1 + Real.sqrt D) / (2 * L) := ⟨_, rfl⟩
  have h2L0 : (2 * L) ≠ 0 := by positivity
  have hsum : L * (y1 + y2) = 2 * L - 1 := by
    rw [hy1, hy2, ← add_div, mul_div_assoc', div_eq_iff h2L0]; ring
  have hprod : L * (y1 * y2) = α := by
    have e : (2 * L - 1 - Real.sqrt D) * (2 * L - 1 + Real.sqrt D) = 4 * L * α := by
      rw [show (2 * L - 1 - Real.sqrt D) * (2 * L - 1 + Real.sqrt D)
        = (2 * L - 1) ^ 2 - Real.sqrt D ^ 2 by ring, hsD, hDdef]
      ring
    rw [hy1, hy2, div_mul_div_comm, e, mul_div_assoc', div_eq_iff (by positivity)]
    ring
  have hy1pos : 0 < y1 := by rw [hy1]; exact div_pos (by linarith) (by positivity)
  have hy12 : y1 < y2 := by rw [hy1, hy2]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - (y1 + y2) - n * α := ⟨_, rfl⟩
  have hcL : c * L = α * (n * (1 - L) + 3) := by
    linear_combination L * hc - hsum - hL
  have hc0 : 0 < c := by
    have h6 : 0 < α * (n * (1 - L) + 3) := mul_pos hα0 (by nlinarith)
    rw [← hcL] at h6
    exact pos_of_mul_pos_left h6 hLpos.le
  have hlamL : 1 - ((n : ℝ) + 3) * α = L := hL.symm
  have hab : (1 - ((n : ℝ) + 3) * α) * (y1 + y2) = 2 * (1 - ((n : ℝ) + 3) * α) - 1 := by
    rw [hlamL]; exact hsum
  have hba : (1 - ((n : ℝ) + 3) * α) * (y2 + y1) = 2 * (1 - ((n : ℝ) + 3) * α) - 1 := by
    rw [hlamL, add_comm]; exact hsum
  have hpab : (1 - ((n : ℝ) + 3) * α) * (y1 * y2) = α := by rw [hlamL]; exact hprod
  have hpba : (1 - ((n : ℝ) + 3) * α) * (y2 * y1) = α := by rw [hlamL, mul_comm y2]; exact hprod
  have hc' : c = 1 - (y2 + y1) - n * α := by rw [add_comm]; exact hc
  have huv1 := qso_cycVec hlam hab hpab hc
  have huv2 := qso_cycVec hlam hba hpba hc'
  have hu : cycVec n y1 y2 c α ∈ simplex (n + 3) :=
    ⟨cycVec_nonneg hy1pos.le (by linarith) hc0.le hα0.le, cycVec_sum hc⟩
  have hv : cycVec n y2 y1 c α ∈ simplex (n + 3) :=
    ⟨cycVec_nonneg (by linarith) hy1pos.le hc0.le hα0.le, cycVec_sum hc'⟩
  have hne : cycVec n y1 y2 c α ≠ cycVec n y2 y1 c α := by
    intro h
    have h0 := congrFun h 0
    rw [cycVec_zero, cycVec_zero] at h0
    linarith
  refine ⟨cycP_isHeredity hlam, ?_, ⟨cycVec n y1 y2 c α, ?_, cycVec n y2 y1 c α, ?_, hne, huv1, huv2⟩,
    not_regular_of_two_cycle hu hne huv1 huv2⟩
  · simp [cycP, cycTarget_zero_zero]
  · rw [← huv2]; exact qso_mem_simplexAlpha (cycP_isHeredity hlam) hv
  · rw [← huv1]; exact qso_mem_simplexAlpha (cycP_isHeredity hlam) hu

/-- For every `a < α_m` (`m = n + 3`) some QSO with all coefficients `> a` is not regular. -/
theorem exists_not_regular_above (n : ℕ) {a : ℝ} (ha : a < alphaStar (n + 3)) :
    ∃ P : Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → ℝ, IsHeredity 0 P ∧
      (∀ i j k, a < P i j k) ∧ ¬ IsRegular P := by
  have hpos := alphaStar_pos (m := n + 3) (by omega)
  have hmax := max_lt ha hpos
  have h0 := le_max_right a 0
  have h1 := le_max_left a 0
  obtain ⟨hP, -, -, hnot⟩ := not_regular_below n (α := (max a 0 + alphaStar (n + 3)) / 2)
    (by linarith) (by linarith)
  exact ⟨cycP n ((max a 0 + alphaStar (n + 3)) / 2), isHeredity_mono hP (by linarith),
    fun i j k => lt_of_lt_of_le (by linarith) (hP.1 i j k), hnot⟩

/-- Resolution of Problem 12: for every `m ≥ 3`, `α_m = (1 - 1/√(m+1))/(2m)` is the least `a`
such that every QSO on `S^{m-1}` with all `P_{ij,k} > a` is regular. -/
theorem alphaStar_isLeast (n : ℕ) :
    IsLeast {a : ℝ | ∀ P : Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → ℝ, IsHeredity 0 P →
      (∀ i j k, a < P i j k) → IsRegular P} (alphaStar (n + 3)) := by
  refine ⟨fun P hP hgt => isRegular_of_alphaStar_le (by omega) le_rfl
    ⟨fun i j k => (hgt i j k).le, hP.2.1, hP.2.2⟩, fun a ha => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP0, hgt, hnot⟩ := exists_not_regular_above n hlt
  exact hnot (ha P hP0 hgt)

end GanikhodjaevQsoRegularityThreshold

end
