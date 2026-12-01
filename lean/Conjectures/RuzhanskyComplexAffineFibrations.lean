import Mathlib

/-!
# Ruzhansky's affine fibrations: sharp dimension bound and gradient counterexamples

M. Ruzhansky, *An open problem in complex analytic geometry arising in harmonic analysis*
(arXiv:0711.0605v1; Math. Model. Nat. Phenom. 8 (2013) 230-236) studies holomorphic maps
`Γ : Ω → ℂⁿ` whose Jacobian has generic rank `k ∈ [1, n-1]` (A1) and whose level sets through
points of maximal rank are affine `(n-k)`-planes (A2). His Theorem 1 asserts
`max {k-1, n-k+1} ≤ dim_ξ Ω_sing ≤ n-2` for the essential singular set of the kernel map.

Formalized here (`f = n - k` is the fibre dimension, so `n = f + k`):

* Part 1 (dimension arithmetic): `grassmann_count_iff`, `lowerBound_le_iff`,
  `lowerBound_eq_iff`, `ceil_lowerBound_le_iff`, `sharp_bound_of_fiber_count`,
  `fiber_succ_le_of_lowerBound_le`, `fiber_fills_of_equality`, `corollary1`, `corollary1_small_n`, `range_nonempty_iff`,
  `lowerBound_n4`, `n4_unique`, `family_equality`, `family_beats_theorem1`, `realization`,
  `theorem1_failure_range`. The corrected bound is `⌈f + (k-1)/(f+1)⌉ ≤ d ≤ n - 2`.
* Part 2 (linear-algebra rigidity and Grassmannian charts): `exists_between_finrank`,
  `exists_plane_through`, `affine_fill`, `grassmannChart_finrank`.
* Part 3 (the gradient family `ψ_{m,r} = x Σ y_j² + u²`, `u = z - Σ y_j w_j + Σ s_l²`, on
  `ℂ^{2m+r+2}`): `hasFDerivAt_psi` (`Γ = ∇ψ` as a pairing), `hasFDerivAt_Gam` (the Jacobian
  `D Γ = D²ψ` is `Jac`), `jac_ker_iff` and `jacRank_of_ne` (rank `2m+r+1` where `u ≠ 0`),
  `jacRank_add_le_of_eq_zero` (rank at most `m+2` where `u = 0`), `jacRank_le`, `jacRank_eq_iff`,
  `exists_uf_ne` (condition (A1) with `k = n-1` when `m + r ≥ 2`), `level_set_iff` (global
  (A2): every level set through `u ≠ 0` is the affine line `ξ + ℂ v(ξ)`), `kerVec_eq_zero_iff`,
  `uf_curve`, `kerVec_curve`, `limDir_not_proportional` (two curves into the zero set of `v`
  with distinct limit lines), `mem_sing_iff`, `sing_eq_flat_r0`, `flat_finrank`,
  `theorem1_counterexample` (for `r = 0`, `m ≥ 2`: `n = 2m+2`, `k = 2m+1`, the set `{v = 0}` is
  a linear space of dimension `m+1 < max {k-1, n-k+1} = 2m`), `parabola_no_line`,
  `affine_in_sing_r1`, `finrank_affine_in_sing_r1` (for `r = 1`, affine subspaces of `{v = 0}`
  have dimension at most `m+1` while `{v = 0}` is a graph over `m+2` coordinates).
* Part 4 (exponential family): `exp_re_pos`, `exp_injOn_strip`, `sum_exp_ne_zero`.

Not formalized (proved in `paper.tex`): Remmert meromorphy of the kernel map and the graph
`𝒞 ⊂ Ω × 𝔾_{n-k}(ℂⁿ)`; analyticity of `Ω_sing` and `dim Ω_sing ≤ n-2`; the purity lemma
(normalization, Remmert-Stein, Cousin II, Riemann extension on normal spaces); the ruling of
`Ω_sing` by affine `(n-k)`-planes (Theorem A); the fibre-dimension theorem and the identity
`dim 𝔾_f(ℂ^d) = f(d-f)` as complex manifolds (only the chart dimension is proved here); the
passage from distinct limit lines to non-extendibility in the Grassmannian topology; the
identification `Ω_sing = {v = 0}` from these limits; the exponential family's affine bound via
linear independence of exponentials; and the audit of the seven-dimensional example (checked in
`verify.py`).
-/

namespace RuzhanskyComplexAffineFibrations

open Finset Module

noncomputable section

/-! ## Part 1. Dimension arithmetic -/

/-- The unrounded lower bound `f + (k-1)/(f+1)`, where `f = n - k` is the fibre dimension. -/
def lowerBound (f k : ℕ) : ℚ := (f : ℚ) + ((k : ℚ) - 1) / ((f : ℚ) + 1)

/-- Purity `n-1-d ≤ dim(fibre)` combined with `dim 𝔾_f(ℂ^d) = f(d-f)` is equivalent to
`(f+1) d ≥ f² + n - 1`. -/
theorem grassmann_count_iff (f k d : ℤ) :
    (f + k) - 1 - d ≤ f * (d - f) ↔ f ^ 2 + f + k - 1 ≤ (f + 1) * d := by
  constructor <;> intro h <;> nlinarith [h]

theorem lowerBound_le_iff (f k : ℕ) (d : ℚ) :
    lowerBound f k ≤ d ↔ (f : ℚ) ^ 2 + f + k - 1 ≤ ((f : ℚ) + 1) * d := by
  have hf : (0 : ℚ) < (f : ℚ) + 1 := by positivity
  have e1 : lowerBound f k ≤ d ↔ ((k : ℚ) - 1) / ((f : ℚ) + 1) ≤ d - f := by
    unfold lowerBound
    constructor <;> intro h <;> linarith
  rw [e1, div_le_iff₀ hf]
  constructor <;> intro h <;> nlinarith [h]

theorem lowerBound_eq_iff (f k : ℕ) (d : ℚ) :
    lowerBound f k = d ↔ ((f : ℚ) + 1) * d = (f : ℚ) ^ 2 + f + k - 1 := by
  have hf : (0 : ℚ) < (f : ℚ) + 1 := by positivity
  have e1 : lowerBound f k = d ↔ ((k : ℚ) - 1) / ((f : ℚ) + 1) = d - f := by
    unfold lowerBound
    constructor <;> intro h <;> linarith
  rw [e1, div_eq_iff hf.ne']
  constructor <;> intro h <;> nlinarith [h]

theorem ceil_lowerBound_le_iff (f k : ℕ) (d : ℤ) :
    ⌈lowerBound f k⌉ ≤ d ↔ (f : ℤ) ^ 2 + f + k - 1 ≤ ((f : ℤ) + 1) * d := by
  rw [Int.ceil_le, lowerBound_le_iff]
  constructor <;> intro h <;> exact_mod_cast h

/-- Theorem B(1), arithmetic core: from purity (`n-1-d ≤ e`, where `e` is the dimension of the
fibre of the exceptional component) and `e ≤ dim 𝔾_f(ℂ^d) = f(d-f)`. -/
theorem sharp_bound_of_fiber_count (f k : ℕ) (d e : ℤ)
    (hpur : ((f : ℤ) + k) - 1 - d ≤ e) (hgr : e ≤ (f : ℤ) * (d - f)) :
    lowerBound f k ≤ d ∧ ⌈lowerBound f k⌉ ≤ d := by
  have h : (f : ℤ) ^ 2 + f + k - 1 ≤ ((f : ℤ) + 1) * d := by nlinarith
  refine ⟨?_, (ceil_lowerBound_le_iff f k d).2 h⟩
  rw [lowerBound_le_iff]
  exact_mod_cast h

/-- For `k ≥ 2` the corrected bound implies the term `n - k + 1 = f + 1` of Theorem 1. -/
theorem fiber_succ_le_of_lowerBound_le (f k : ℕ) (hk : 2 ≤ k) (d : ℤ)
    (h : lowerBound f k ≤ d) : (f : ℤ) + 1 ≤ d := by
  rw [lowerBound_le_iff] at h
  have h' : (f : ℤ) ^ 2 + f + k - 1 ≤ ((f : ℤ) + 1) * d := by exact_mod_cast h
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  by_contra hc
  have hd : d ≤ (f : ℤ) := by omega
  nlinarith [mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ (f : ℤ) + 1 by positivity)]

/-- Theorem B(3), arithmetic core: equality in the unrounded bound forces the fibre dimension to
equal the Grassmannian dimension. -/
theorem fiber_fills_of_equality (f k : ℕ) (d e : ℤ)
    (hpur : ((f : ℤ) + k) - 1 - d ≤ e) (hgr : e ≤ (f : ℤ) * (d - f))
    (heq : lowerBound f k = d) : e = (f : ℤ) * (d - f) := by
  rw [lowerBound_eq_iff] at heq
  have h : ((f : ℤ) + 1) * d = (f : ℤ) ^ 2 + f + k - 1 := by exact_mod_cast heq
  nlinarith

/-- Corollary 1 (2): for `k ≤ 2` no integer `d ≤ n - 2` satisfies the bound. -/
theorem corollary1 (f k : ℕ) (hf : 1 ≤ f) (hk : k ≤ 2) (d : ℤ)
    (hd : d ≤ (f : ℤ) + k - 2) : ¬ lowerBound f k ≤ d := by
  rw [lowerBound_le_iff]
  intro h
  have h' : (f : ℤ) ^ 2 + f + k - 1 ≤ ((f : ℤ) + 1) * d := by exact_mod_cast h
  have h2 : ((f : ℤ) + 1) * d ≤ ((f : ℤ) + 1) * ((f : ℤ) + k - 2) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have hk' : (k : ℤ) ≤ 2 := by exact_mod_cast hk
  have hf' : (1 : ℤ) ≤ f := by exact_mod_cast hf
  nlinarith [mul_le_mul_of_nonneg_left hk' (show (0 : ℤ) ≤ f by positivity)]

/-- Corollary 1 (1): `n = f + k ≤ 3` forces `k ≤ 2`. -/
theorem corollary1_small_n (f k : ℕ) (hf : 1 ≤ f) (hn : f + k ≤ 3) (d : ℤ)
    (hd : d ≤ (f : ℤ) + k - 2) : ¬ lowerBound f k ≤ d :=
  corollary1 f k hf (by omega) d hd

/-- The interval `[lowerBound, n-2]` contains an integer iff `k ≥ 3`. -/
theorem range_nonempty_iff (f k : ℕ) (hf : 1 ≤ f) :
    (∃ d : ℤ, lowerBound f k ≤ d ∧ d ≤ (f : ℤ) + k - 2) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨d, h1, h2⟩
    by_contra hk
    exact corollary1 f k hf (by omega) d h2 h1
  · intro hk
    refine ⟨(f : ℤ) + k - 2, ?_, le_rfl⟩
    rw [lowerBound_le_iff]
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have hf' : (1 : ℤ) ≤ f := by exact_mod_cast hf
    have h : (f : ℤ) ^ 2 + f + k - 1 ≤ ((f : ℤ) + 1) * ((f : ℤ) + k - 2) := by
      nlinarith [mul_le_mul hf' (show (1 : ℤ) ≤ (k : ℤ) - 2 by linarith) (by norm_num)
        (by positivity)]
    exact_mod_cast h

theorem lowerBound_n4 : lowerBound 1 3 = 2 := by
  norm_num [lowerBound]

/-- Theorem B(4), arithmetic core: for `n = 4`, `k = 3` the bound pins `d = 2` with equality
before rounding. -/
theorem n4_unique (d : ℤ) : (lowerBound 1 3 ≤ d ∧ d ≤ 2) ↔ d = 2 := by
  rw [lowerBound_n4]
  constructor
  · rintro ⟨h1, h2⟩
    have : (2 : ℤ) ≤ d := by exact_mod_cast h1
    omega
  · rintro rfl
    norm_num

/-- For `k = 2m+1`, `f = 1` the unrounded bound equals `m + 1`. -/
theorem family_equality (m : ℕ) : lowerBound 1 (2 * m + 1) = (m : ℚ) + 1 := by
  rw [lowerBound]
  push_cast
  ring

/-- With `n = 2m+2`, `k = 2m+1`, `d = m+1`: Ruzhansky's bound `max {k-1, n-k+1}` exceeds `d`
once `m ≥ 2`, by `m - 1`. -/
theorem family_beats_theorem1 (m : ℕ) (hm : 2 ≤ m) :
    m + 1 < max (2 * m) 2 ∧ max (2 * m) 2 - (m + 1) = m - 1 := by
  constructor <;> omega

/-- Every `d ∈ [⌈n/2⌉, n-2]` arises as `(n, d) = (2m+2+a, m+1+a)` with `m ≥ 1`, `a ≥ 0`. -/
theorem realization (n d : ℕ) (hd1 : n ≤ 2 * d) (hd2 : d + 2 ≤ n) :
    ∃ m a : ℕ, 1 ≤ m ∧ 2 * m + 2 + a = n ∧ m + 1 + a = d :=
  ⟨n - 1 - d, 2 * d - n, by omega, by omega, by omega⟩

/-- Range of failure of Theorem 1's `k-1` bound: for `k ≥ 5` and `k+1 ≤ n ≤ ⌊(3k-3)/2⌋`
there are `m ≥ 2`, `a, b ≥ 0` with `k = 2m+1+a`, `n - k = b + 1` and `m+1+a+b < k-1`. -/
theorem theorem1_failure_range (k f : ℕ) (hk : 5 ≤ k) (hf : 1 ≤ f)
    (hn : 2 * (k + f) ≤ 3 * k - 3) :
    ∃ m a b : ℕ, 2 ≤ m ∧ 2 * m + 1 + a = k ∧ b + 1 = f ∧ m + 1 + a + b < k - 1 :=
  ⟨(k - 1) / 2, k - 1 - 2 * ((k - 1) / 2), f - 1, by omega, by omega, by omega, by omega⟩

/-! ## Part 2. Linear-algebra rigidity and Grassmannian charts -/

section Rigidity

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem exists_between_finrank (T : Submodule ℂ E) (j : ℕ) :
    ∀ N : Submodule ℂ E, N ≤ T → finrank ℂ N + j ≤ finrank ℂ T →
      ∃ V : Submodule ℂ E, N ≤ V ∧ V ≤ T ∧ finrank ℂ V = finrank ℂ N + j := by
  induction j with
  | zero => exact fun N hN _ => ⟨N, le_rfl, hN, rfl⟩
  | succ j ih =>
    intro N hN h
    have hlt : N < T := by
      refine lt_of_le_of_ne hN ?_
      rintro rfl
      omega
    obtain ⟨x, hxT, hxN⟩ := SetLike.exists_of_lt hlt
    have hN' : N ⊔ Submodule.span ℂ {x} ≤ T :=
      sup_le hN ((Submodule.span_singleton_le_iff_mem _ _).2 hxT)
    have hfin : finrank ℂ (N ⊔ Submodule.span ℂ {x} : Submodule ℂ E) = finrank ℂ N + 1 :=
      Submodule.finrank_sup_span_singleton hxN
    obtain ⟨V, h1, h2, h3⟩ := ih _ hN' (by omega)
    exact ⟨V, le_trans le_sup_left h1, h2, by omega⟩

/-- Every vector of `T` lies in some `f`-dimensional subspace of `T` (`1 ≤ f ≤ dim T`). -/
theorem exists_plane_through (T : Submodule ℂ E) (f : ℕ) (hf : 1 ≤ f)
    (hfT : f ≤ finrank ℂ T) (w : E) (hw : w ∈ T) :
    ∃ V : Submodule ℂ E, V ≤ T ∧ finrank ℂ V = f ∧ w ∈ V := by
  have h1 : finrank ℂ (Submodule.span ℂ {w}) ≤ 1 := by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hw0]
  obtain ⟨V, h1V, h2V, h3V⟩ := exists_between_finrank T (f - finrank ℂ (Submodule.span ℂ {w}))
    (Submodule.span ℂ {w}) ((Submodule.span_singleton_le_iff_mem _ _).2 hw) (by omega)
  exact ⟨V, h2V, by omega, h1V (Submodule.mem_span_singleton_self w)⟩

/-- Flatness rigidity, linear-algebra core: if `ξ + V ⊂ S` for every `f`-dimensional `V ≤ T`
(the fibre fills the Grassmannian `𝔾_f(T)`), then `ξ + T ⊂ S`. -/
theorem affine_fill (T : Submodule ℂ E) (f : ℕ) (hf : 1 ≤ f) (hfT : f ≤ finrank ℂ T)
    (S : Set E) (ξ : E)
    (h : ∀ V : Submodule ℂ E, V ≤ T → finrank ℂ V = f → ∀ v ∈ V, ξ + v ∈ S) :
    ∀ w ∈ T, ξ + w ∈ S := by
  intro w hw
  obtain ⟨V, hVT, hVf, hwV⟩ := exists_plane_through T f hf hfT w hw
  exact h V hVT hVf w hwV

end Rigidity

/-- The standard affine chart of `𝔾_f(ℂ^{f+e})` is `Hom(ℂ^f, ℂ^e)`, of dimension `f e`. -/
theorem grassmannChart_finrank (f e : ℕ) :
    finrank ℂ ((Fin f → ℂ) →ₗ[ℂ] (Fin e → ℂ)) = f * e := by
  rw [Module.finrank_linearMap, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-! ## Part 3. The gradient family `ψ_{m,r}` -/

/-- Coordinates `(x, y_1..y_m, z, w_1..w_m, s_1..s_r)` of `ℂ^{2m+r+2}`. -/
abbrev Var (m r : ℕ) : Type := Unit ⊕ Fin m ⊕ Unit ⊕ Fin m ⊕ Fin r

/-- Points of `ℂ^{2m+r+2}`. -/
abbrev Pt (m r : ℕ) : Type := Var m r → ℂ

variable {m r : ℕ}

abbrev iX : Var m r := Sum.inl ()
abbrev iY (j : Fin m) : Var m r := Sum.inr (Sum.inl j)
abbrev iZ : Var m r := Sum.inr (Sum.inr (Sum.inl ()))
abbrev iW (j : Fin m) : Var m r := Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
abbrev iS (l : Fin r) : Var m r := Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))

theorem pt_ext {ξ η : Pt m r} (hX : ξ iX = η iX) (hY : ∀ j, ξ (iY j) = η (iY j))
    (hZ : ξ iZ = η iZ) (hW : ∀ j, ξ (iW j) = η (iW j)) (hS : ∀ l, ξ (iS l) = η (iS l)) :
    ξ = η := by
  funext i
  rcases i with ⟨⟩ | j | ⟨⟩ | j | l
  · exact hX
  · exact hY j
  · exact hZ
  · exact hW j
  · exact hS l

/-- The point with coordinates `(a, b, c, d, e)`. -/
def vec (a : ℂ) (b : Fin m → ℂ) (c : ℂ) (d : Fin m → ℂ) (e : Fin r → ℂ) (i : Var m r) : ℂ :=
  match i with
  | Sum.inl _ => a
  | Sum.inr (Sum.inl j) => b j
  | Sum.inr (Sum.inr (Sum.inl _)) => c
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => d j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => e l

section VecLemmas

variable (a c : ℂ) (b d : Fin m → ℂ) (e : Fin r → ℂ)

@[simp] theorem vec_X : vec a b c d e iX = a := rfl
@[simp] theorem vec_Y (j : Fin m) : vec a b c d e (iY j) = b j := rfl
@[simp] theorem vec_Z : vec a b c d e iZ = c := rfl
@[simp] theorem vec_W (j : Fin m) : vec a b c d e (iW j) = d j := rfl
@[simp] theorem vec_S (l : Fin r) : vec a b c d e (iS l) = e l := rfl

end VecLemmas

/-- `Σ_j y_j²`. -/
def ysq (ξ : Pt m r) : ℂ := ∑ j, ξ (iY j) ^ 2

/-- `u = z - Σ_j y_j w_j + Σ_l s_l²`. -/
def uf (ξ : Pt m r) : ℂ := ξ iZ - ∑ j, ξ (iY j) * ξ (iW j) + ∑ l, ξ (iS l) ^ 2

/-- `ψ_{m,r} = x Σ_j y_j² + u²`. -/
def psi (ξ : Pt m r) : ℂ := ξ iX * ysq ξ + uf ξ ^ 2

/-- Components of `Γ = ∇ψ`. -/
def gradC (a : Var m r) (ξ : Pt m r) : ℂ :=
  match a with
  | Sum.inl _ => ysq ξ
  | Sum.inr (Sum.inl j) => 2 * (ξ iX * ξ (iY j)) - 2 * (ξ (iW j) * uf ξ)
  | Sum.inr (Sum.inr (Sum.inl _)) => 2 * uf ξ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => -2 * (ξ (iY j) * uf ξ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => 4 * (ξ (iS l) * uf ξ)

/-- The map `Γ = ∇ψ_{m,r}`. -/
def Gam (ξ : Pt m r) : Pt m r := fun a => gradC a ξ

section GamLemmas

variable (ξ : Pt m r)

@[simp] theorem Gam_X : Gam ξ iX = ysq ξ := rfl
@[simp] theorem Gam_Y (j : Fin m) :
    Gam ξ (iY j) = 2 * (ξ iX * ξ (iY j)) - 2 * (ξ (iW j) * uf ξ) := rfl
@[simp] theorem Gam_Z : Gam ξ iZ = 2 * uf ξ := rfl
@[simp] theorem Gam_W (j : Fin m) : Gam ξ (iW j) = -2 * (ξ (iY j) * uf ξ) := rfl
@[simp] theorem Gam_S (l : Fin r) : Gam ξ (iS l) = 4 * (ξ (iS l) * uf ξ) := rfl

end GamLemmas

/-- The coordinate functional `δ ↦ δ a`. -/
def pr (a : Var m r) : Pt m r →L[ℂ] ℂ := ContinuousLinearMap.proj a

@[simp] theorem pr_apply (a : Var m r) (δ : Pt m r) : pr a δ = δ a := rfl

/-- The pairing `δ ↦ Σ_a g_a δ_a`; `HasFDerivAt ψ (gradPair g) ξ` says `g = ∇ψ(ξ)`. -/
def gradPair (g : Pt m r) : Pt m r →L[ℂ] ℂ :=
  g iX • pr iX + ∑ j, g (iY j) • pr (iY j) + g iZ • pr iZ + ∑ j, g (iW j) • pr (iW j) +
    ∑ l, g (iS l) • pr (iS l)

theorem gradPair_apply (g δ : Pt m r) :
    gradPair g δ = g iX * δ iX + ∑ j, g (iY j) * δ (iY j) + g iZ * δ iZ +
      ∑ j, g (iW j) * δ (iW j) + ∑ l, g (iS l) * δ (iS l) := by
  simp [gradPair]

/-- The differential of `u`. -/
def dU (ξ : Pt m r) : Pt m r →L[ℂ] ℂ :=
  pr iZ - ∑ j, (ξ (iY j) • pr (iW j) + ξ (iW j) • pr (iY j)) + ∑ l, (2 * ξ (iS l)) • pr (iS l)

theorem dU_apply (ξ δ : Pt m r) :
    dU ξ δ = δ iZ - ∑ j, (ξ (iY j) * δ (iW j) + ξ (iW j) * δ (iY j)) +
      ∑ l, 2 * ξ (iS l) * δ (iS l) := by
  simp [dU]

theorem hd_apply (a : Var m r) (ξ : Pt m r) :
    HasFDerivAt (fun η : Pt m r => η a) (pr a) ξ :=
  hasFDerivAt_apply a ξ

theorem hd_mul (a b : Var m r) (ξ : Pt m r) :
    HasFDerivAt (fun η : Pt m r => η a * η b) (ξ a • pr b + ξ b • pr a) ξ :=
  (hd_apply a ξ).fun_mul (hd_apply b ξ)

theorem hasFDerivAt_sq' {g : Pt m r → ℂ} {g' : Pt m r →L[ℂ] ℂ} {ξ : Pt m r}
    (h : HasFDerivAt g g' ξ) : HasFDerivAt (fun η => g η ^ 2) ((2 * g ξ) • g') ξ := by
  rw [show (fun η => g η ^ 2) = fun η => g η * g η from funext fun η => sq (g η)]
  exact (h.fun_mul h).congr_fderiv (ContinuousLinearMap.ext fun δ => by simp; ring)

theorem hd_sq (a : Var m r) (ξ : Pt m r) :
    HasFDerivAt (fun η : Pt m r => η a ^ 2) ((2 * ξ a) • pr a) ξ :=
  hasFDerivAt_sq' (hd_apply a ξ)

theorem hd_uf (ξ : Pt m r) : HasFDerivAt (uf (m := m) (r := r)) (dU ξ) ξ :=
  (((hd_apply iZ ξ).fun_sub (HasFDerivAt.fun_sum (u := Finset.univ)
    fun j _ => hd_mul (iY j) (iW j) ξ)).fun_add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hd_sq (iS l) ξ))

theorem hd_ysq (ξ : Pt m r) :
    HasFDerivAt (ysq (m := m) (r := r)) (∑ j, (2 * ξ (iY j)) • pr (iY j)) ξ :=
  HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hd_sq (iY j) ξ

/-- `Γ_{m,r}` is the gradient of `ψ_{m,r}`. -/
theorem hasFDerivAt_psi (ξ : Pt m r) : HasFDerivAt psi (gradPair (Gam ξ)) ξ := by
  have h : HasFDerivAt psi
      ((ξ iX • (∑ j, (2 * ξ (iY j)) • pr (iY j)) + ysq ξ • pr iX) + (2 * uf ξ) • dU ξ) ξ :=
    ((hd_apply iX ξ).fun_mul (hd_ysq ξ)).fun_add (hasFDerivAt_sq' (hd_uf ξ))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun δ => ?_)
  have lhs : (((ξ iX • (∑ j, (2 * ξ (iY j)) • pr (iY j)) + ysq ξ • pr iX) +
      (2 * uf ξ) • dU ξ : Pt m r →L[ℂ] ℂ)) δ =
      ξ iX * ∑ j, 2 * ξ (iY j) * δ (iY j) + ysq ξ * δ iX + 2 * uf ξ * dU ξ δ := by
    simp
  have e1 : ∑ j, (2 * (ξ iX * ξ (iY j)) - 2 * (ξ (iW j) * uf ξ)) * δ (iY j) =
      ξ iX * ∑ j, 2 * ξ (iY j) * δ (iY j) - 2 * uf ξ * ∑ j, ξ (iW j) * δ (iY j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, -2 * (ξ (iY j) * uf ξ) * δ (iW j) =
      -2 * uf ξ * ∑ j, ξ (iY j) * δ (iW j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ l, 4 * (ξ (iS l) * uf ξ) * δ (iS l) =
      2 * uf ξ * ∑ l, 2 * ξ (iS l) * δ (iS l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e4 : ∑ j, (ξ (iY j) * δ (iW j) + ξ (iW j) * δ (iY j)) =
      ∑ j, ξ (iY j) * δ (iW j) + ∑ j, ξ (iW j) * δ (iY j) := Finset.sum_add_distrib
  rw [lhs, gradPair_apply, dU_apply]
  simp only [Gam_X, Gam_Y, Gam_Z, Gam_W, Gam_S]
  linear_combination -e1 - e2 - e3 - 2 * uf ξ * e4

/-- Rows of the Jacobian `D Γ = D²ψ`. -/
def gradD (ξ : Pt m r) (a : Var m r) : Pt m r →L[ℂ] ℂ :=
  match a with
  | Sum.inl _ => ∑ j, (2 * ξ (iY j)) • pr (iY j)
  | Sum.inr (Sum.inl j) =>
      (2 : ℂ) • (ξ iX • pr (iY j) + ξ (iY j) • pr iX) - (2 : ℂ) • (ξ (iW j) • dU ξ + uf ξ • pr (iW j))
  | Sum.inr (Sum.inr (Sum.inl _)) => (2 : ℂ) • dU ξ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => (-2 : ℂ) • (ξ (iY j) • dU ξ + uf ξ • pr (iY j))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => (4 : ℂ) • (ξ (iS l) • dU ξ + uf ξ • pr (iS l))

/-- The Jacobian matrix `D Γ(ξ) = D²ψ(ξ)`. -/
def Jac (ξ : Pt m r) : Pt m r →L[ℂ] Pt m r := ContinuousLinearMap.pi (gradD ξ)

theorem hasFDerivAt_Gam (ξ : Pt m r) : HasFDerivAt (Gam (m := m) (r := r)) (Jac ξ) ξ := by
  show HasFDerivAt (fun x i => gradC i x) (ContinuousLinearMap.pi (gradD ξ)) ξ
  refine hasFDerivAt_pi.2 fun a => ?_
  rcases a with u | j | u | j | l
  · exact hd_ysq ξ
  · exact ((hd_mul iX (iY j) ξ).const_mul 2).fun_sub
      (((hd_apply (iW j) ξ).fun_mul (hd_uf ξ)).const_mul 2)
  · exact (hd_uf ξ).const_mul 2
  · exact ((hd_apply (iY j) ξ).fun_mul (hd_uf ξ)).const_mul (-2)
  · exact ((hd_apply (iS l) ξ).fun_mul (hd_uf ξ)).const_mul 4

theorem fderiv_Gam (ξ : Pt m r) : fderiv ℂ (Gam (m := m) (r := r)) ξ = Jac ξ :=
  (hasFDerivAt_Gam ξ).fderiv

section JacLemmas

variable (ξ δ : Pt m r)

theorem Jac_X : Jac ξ δ iX = ∑ j, 2 * ξ (iY j) * δ (iY j) := by
  simp [Jac, gradD]

theorem Jac_Y (j : Fin m) : Jac ξ δ (iY j) =
    2 * (ξ iX * δ (iY j) + ξ (iY j) * δ iX) - 2 * (ξ (iW j) * dU ξ δ + uf ξ * δ (iW j)) := by
  simp [Jac, gradD]
  ring

theorem Jac_Z : Jac ξ δ iZ = 2 * dU ξ δ := by
  simp [Jac, gradD]

theorem Jac_W (j : Fin m) : Jac ξ δ (iW j) = -2 * (ξ (iY j) * dU ξ δ + uf ξ * δ (iY j)) := by
  simp [Jac, gradD]
  ring

theorem Jac_S (l : Fin r) : Jac ξ δ (iS l) = 4 * (ξ (iS l) * dU ξ δ + uf ξ * δ (iS l)) := by
  simp [Jac, gradD]
  ring

end JacLemmas

/-- The kernel vector `v(ξ) = (u, 0, Σ y_j², y, 0)`. -/
def kerVec (ξ : Pt m r) : Pt m r := vec (uf ξ) 0 (ysq ξ) (fun j => ξ (iY j)) 0

section KerVecLemmas

variable (ξ : Pt m r)

theorem kerVec_X : kerVec ξ iX = uf ξ := rfl
theorem kerVec_Y (j : Fin m) : kerVec ξ (iY j) = 0 := rfl
theorem kerVec_Z : kerVec ξ iZ = ysq ξ := rfl
theorem kerVec_W (j : Fin m) : kerVec ξ (iW j) = ξ (iY j) := rfl
theorem kerVec_S (l : Fin r) : kerVec ξ (iS l) = 0 := rfl

end KerVecLemmas

theorem dU_kerVec (ξ : Pt m r) : dU ξ (kerVec ξ) = 0 := by
  rw [dU_apply]
  have h1 : ∑ j, (ξ (iY j) * kerVec ξ (iW j) + ξ (iW j) * kerVec ξ (iY j)) = ysq ξ := by
    unfold ysq
    exact Finset.sum_congr rfl fun j _ => by rw [kerVec_W, kerVec_Y]; ring
  have h2 : ∑ l, 2 * ξ (iS l) * kerVec ξ (iS l) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [kerVec_S, mul_zero]
  rw [h1, h2, kerVec_Z]
  ring

theorem jac_kerVec (ξ : Pt m r) : Jac ξ (kerVec ξ) = 0 := by
  refine pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)
  · rw [Jac_X, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [kerVec_Y, mul_zero]
  · rw [Jac_Y, dU_kerVec, kerVec_X, kerVec_Y, kerVec_W, Pi.zero_apply]
    ring
  · rw [Jac_Z, dU_kerVec, Pi.zero_apply, mul_zero]
  · rw [Jac_W, dU_kerVec, kerVec_Y, Pi.zero_apply]
    ring
  · rw [Jac_S, dU_kerVec, kerVec_S, Pi.zero_apply]
    ring

/-- On `{u ≠ 0}` the kernel of `D²ψ(ξ)` is exactly the line `ℂ v(ξ)`. -/
theorem jac_ker_iff (ξ : Pt m r) (hu : uf ξ ≠ 0) (δ : Pt m r) :
    Jac ξ δ = 0 ↔ ∃ c : ℂ, δ = c • kerVec ξ := by
  constructor
  · intro h
    have hZ := congrFun h iZ
    rw [Jac_Z, Pi.zero_apply] at hZ
    have hd : dU ξ δ = 0 := by linear_combination hZ / 2
    have hY : ∀ j, δ (iY j) = 0 := fun j => by
      have h1 := congrFun h (iW j)
      rw [Jac_W, hd, Pi.zero_apply] at h1
      have h2 : uf ξ * δ (iY j) = 0 := by linear_combination (-1 / 2 : ℂ) * h1
      exact (mul_eq_zero.1 h2).resolve_left hu
    have hS : ∀ l, δ (iS l) = 0 := fun l => by
      have h1 := congrFun h (iS l)
      rw [Jac_S, hd, Pi.zero_apply] at h1
      have h2 : uf ξ * δ (iS l) = 0 := by linear_combination (1 / 4 : ℂ) * h1
      exact (mul_eq_zero.1 h2).resolve_left hu
    have hW : ∀ j, δ (iW j) = δ iX / uf ξ * ξ (iY j) := fun j => by
      have h1 := congrFun h (iY j)
      rw [Jac_Y, hd, hY j, Pi.zero_apply] at h1
      rw [div_mul_eq_mul_div, eq_div_iff hu]
      linear_combination (-1 / 2 : ℂ) * h1
    have hZ' : δ iZ = δ iX / uf ξ * ysq ξ := by
      have h0 := hd
      rw [dU_apply] at h0
      have hs1 : ∑ j, (ξ (iY j) * δ (iW j) + ξ (iW j) * δ (iY j)) = δ iX / uf ξ * ysq ξ := by
        unfold ysq
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hW j, hY j]; ring
      have hs2 : ∑ l, 2 * ξ (iS l) * δ (iS l) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [hS l, mul_zero]
      rw [hs1, hs2] at h0
      linear_combination h0
    refine ⟨δ iX / uf ξ, pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)⟩
    · rw [Pi.smul_apply, kerVec_X, smul_eq_mul]
      field_simp
    · rw [Pi.smul_apply, kerVec_Y, smul_eq_mul, mul_zero, hY j]
    · rw [Pi.smul_apply, kerVec_Z, smul_eq_mul, hZ']
    · rw [Pi.smul_apply, kerVec_W, smul_eq_mul, hW j]
    · rw [Pi.smul_apply, kerVec_S, smul_eq_mul, mul_zero, hS l]
  · rintro ⟨c, rfl⟩
    rw [map_smul, jac_kerVec, smul_zero]

theorem kerVec_ne (ξ : Pt m r) (hu : uf ξ ≠ 0) : kerVec ξ ≠ 0 := fun h =>
  hu (by simpa [kerVec_X] using congrFun h iX)

theorem ker_eq_span (ξ : Pt m r) (hu : uf ξ ≠ 0) :
    LinearMap.ker (Jac ξ : Pt m r →ₗ[ℂ] Pt m r) = Submodule.span ℂ {kerVec ξ} := by
  ext δ
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton, ContinuousLinearMap.coe_coe,
    jac_ker_iff ξ hu]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

theorem finrank_Pt : finrank ℂ (Pt m r) = 2 * m + r + 2 := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- The rank of `D²ψ(ξ)`. -/
def jacRank (ξ : Pt m r) : ℕ := finrank ℂ (LinearMap.range (Jac ξ : Pt m r →ₗ[ℂ] Pt m r))

/-- Rank `2m+r+1 = n-1` on `{u ≠ 0}`. -/
theorem jacRank_of_ne (ξ : Pt m r) (hu : uf ξ ≠ 0) : jacRank ξ = 2 * m + r + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Jac ξ : Pt m r →ₗ[ℂ] Pt m r)
  rw [ker_eq_span ξ hu, finrank_span_singleton (kerVec_ne ξ hu), finrank_Pt] at h
  unfold jacRank
  omega

/-- Components of the injection `(a, b) ↦ Σ a_j (e_{w_j} + y_j e_z) + Σ b_l (e_{s_l} - 2 s_l e_z)`. -/
def injC (ξ : Pt m r) (a : Var m r) : ((Fin m → ℂ) × (Fin r → ℂ)) →ₗ[ℂ] ℂ :=
  match a with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) =>
      ∑ j, ξ (iY j) • (LinearMap.proj j).comp (LinearMap.fst ℂ (Fin m → ℂ) (Fin r → ℂ)) -
        (2 : ℂ) • ∑ l, ξ (iS l) • (LinearMap.proj l).comp (LinearMap.snd ℂ (Fin m → ℂ) (Fin r → ℂ))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      (LinearMap.proj j).comp (LinearMap.fst ℂ (Fin m → ℂ) (Fin r → ℂ))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) =>
      (LinearMap.proj l).comp (LinearMap.snd ℂ (Fin m → ℂ) (Fin r → ℂ))

def injU (ξ : Pt m r) : ((Fin m → ℂ) × (Fin r → ℂ)) →ₗ[ℂ] Pt m r := LinearMap.pi (injC ξ)

section InjLemmas

variable (ξ : Pt m r) (p : (Fin m → ℂ) × (Fin r → ℂ))

theorem injU_X : injU ξ p iX = 0 := rfl
theorem injU_Y (j : Fin m) : injU ξ p (iY j) = 0 := rfl
theorem injU_W (j : Fin m) : injU ξ p (iW j) = p.1 j := rfl
theorem injU_S (l : Fin r) : injU ξ p (iS l) = p.2 l := rfl
theorem injU_Z : injU ξ p iZ = ∑ j, ξ (iY j) * p.1 j - 2 * ∑ l, ξ (iS l) * p.2 l := by
  simp [injU, injC]

end InjLemmas

theorem injU_injective (ξ : Pt m r) : Function.Injective (injU ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => Prod.ext (funext fun j => ?_)
    (funext fun l => ?_)
  · have := congrFun hp (iW j)
    rwa [injU_W] at this
  · have := congrFun hp (iS l)
    rwa [injU_S] at this

theorem jac_injU (ξ : Pt m r) (hu : uf ξ = 0) (p : (Fin m → ℂ) × (Fin r → ℂ)) :
    Jac ξ (injU ξ p) = 0 := by
  have hd : dU ξ (injU ξ p) = 0 := by
    rw [dU_apply, injU_Z]
    have h1 : ∑ j, (ξ (iY j) * injU ξ p (iW j) + ξ (iW j) * injU ξ p (iY j)) =
        ∑ j, ξ (iY j) * p.1 j :=
      Finset.sum_congr rfl fun j _ => by rw [injU_W, injU_Y, mul_zero, add_zero]
    have h2 : ∑ l, 2 * ξ (iS l) * injU ξ p (iS l) = 2 * ∑ l, ξ (iS l) * p.2 l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [injU_S]; ring
    rw [h1, h2]
    ring
  refine pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)
  · rw [Jac_X, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [injU_Y, mul_zero]
  · rw [Jac_Y, hd, hu, injU_X, injU_Y, Pi.zero_apply]
    ring
  · rw [Jac_Z, hd, Pi.zero_apply, mul_zero]
  · rw [Jac_W, hd, hu, injU_Y, Pi.zero_apply]
    ring
  · rw [Jac_S, hd, hu, Pi.zero_apply]
    ring

theorem finrank_ker_ge (ξ : Pt m r) (hu : uf ξ = 0) :
    m + r ≤ finrank ℂ (LinearMap.ker (Jac ξ : Pt m r →ₗ[ℂ] Pt m r)) := by
  have hle : LinearMap.range (injU ξ) ≤ LinearMap.ker (Jac ξ : Pt m r →ₗ[ℂ] Pt m r) := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact jac_injU ξ hu p
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (injU_injective ξ)] at h1
  simpa [Module.finrank_prod] using h1

/-- On `{u = 0}` the rank is at most `n - (m + r) = m + 2`. -/
theorem jacRank_add_le_of_eq_zero (ξ : Pt m r) (hu : uf ξ = 0) :
    jacRank ξ + (m + r) ≤ 2 * m + r + 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Jac ξ : Pt m r →ₗ[ℂ] Pt m r)
  have h2 := finrank_ker_ge ξ hu
  rw [finrank_Pt] at h
  unfold jacRank
  omega

/-- Condition (A1): the maximal rank is `k = 2m+r+1 = n-1` (for `m + r ≥ 1`). -/
theorem jacRank_le (hmr : 1 ≤ m + r) (ξ : Pt m r) : jacRank ξ ≤ 2 * m + r + 1 := by
  by_cases hu : uf ξ = 0
  · have := jacRank_add_le_of_eq_zero ξ hu
    omega
  · rw [jacRank_of_ne ξ hu]

/-- The maximal-rank locus is exactly `{u ≠ 0}` (for `m + r ≥ 2`). -/
theorem jacRank_eq_iff (hmr : 2 ≤ m + r) (ξ : Pt m r) :
    jacRank ξ = 2 * m + r + 1 ↔ uf ξ ≠ 0 := by
  constructor
  · intro h hu
    have := jacRank_add_le_of_eq_zero ξ hu
    omega
  · exact jacRank_of_ne ξ

theorem exists_uf_ne : ∃ ξ : Pt m r, uf ξ ≠ 0 :=
  ⟨vec 0 0 1 0 0, by simp [uf]⟩

/-- Global condition (A2): the level set of `Γ` through a point with `u ≠ 0` is the affine line
`ξ + ℂ v(ξ) = ξ + ker D²ψ(ξ)`. -/
theorem level_set_iff (ξ η : Pt m r) (hu : uf ξ ≠ 0) :
    Gam η = Gam ξ ↔ ∃ t : ℂ, η = ξ + t • kerVec ξ := by
  constructor
  · intro h
    have hZ := congrFun h iZ
    simp only [Gam_Z] at hZ
    have hu' : uf η = uf ξ := by linear_combination hZ / 2
    have hY : ∀ j, η (iY j) = ξ (iY j) := fun j => by
      have h1 := congrFun h (iW j)
      simp only [Gam_W, hu'] at h1
      have h2 : (η (iY j) - ξ (iY j)) * uf ξ = 0 := by linear_combination (-1 / 2 : ℂ) * h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hu)
    have hS : ∀ l, η (iS l) = ξ (iS l) := fun l => by
      have h1 := congrFun h (iS l)
      simp only [Gam_S, hu'] at h1
      have h2 : (η (iS l) - ξ (iS l)) * uf ξ = 0 := by linear_combination (1 / 4 : ℂ) * h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hu)
    have hW : ∀ j, η (iW j) = ξ (iW j) + (η iX - ξ iX) / uf ξ * ξ (iY j) := fun j => by
      have h1 := congrFun h (iY j)
      simp only [Gam_Y, hu', hY j] at h1
      field_simp
      linear_combination (-1 / 2 : ℂ) * h1
    have hZ' : η iZ = ξ iZ + (η iX - ξ iX) / uf ξ * ysq ξ := by
      have h0 := hu'
      unfold uf at h0
      have hs1 : ∑ j, η (iY j) * η (iW j) =
          ∑ j, ξ (iY j) * ξ (iW j) + (η iX - ξ iX) / uf ξ * ysq ξ := by
        unfold ysq
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hY j, hW j]; ring
      have hs2 : ∑ l, η (iS l) ^ 2 = ∑ l, ξ (iS l) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by rw [hS l]
      rw [hs1, hs2] at h0
      linear_combination h0
    refine ⟨(η iX - ξ iX) / uf ξ, pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)⟩
    · rw [Pi.add_apply, Pi.smul_apply, kerVec_X, smul_eq_mul]
      field_simp
      ring
    · rw [Pi.add_apply, Pi.smul_apply, kerVec_Y, smul_eq_mul, mul_zero, add_zero, hY j]
    · rw [Pi.add_apply, Pi.smul_apply, kerVec_Z, smul_eq_mul, hZ']
    · rw [Pi.add_apply, Pi.smul_apply, kerVec_W, smul_eq_mul, hW j]
    · rw [Pi.add_apply, Pi.smul_apply, kerVec_S, smul_eq_mul, mul_zero, add_zero, hS l]
  · rintro ⟨t, rfl⟩
    have hy : ∀ j, (ξ + t • kerVec ξ) (iY j) = ξ (iY j) := fun j => by
      rw [Pi.add_apply, Pi.smul_apply, kerVec_Y, smul_eq_mul, mul_zero, add_zero]
    have hs : ∀ l, (ξ + t • kerVec ξ) (iS l) = ξ (iS l) := fun l => by
      rw [Pi.add_apply, Pi.smul_apply, kerVec_S, smul_eq_mul, mul_zero, add_zero]
    have hw : ∀ j, (ξ + t • kerVec ξ) (iW j) = ξ (iW j) + t * ξ (iY j) := fun j => by
      rw [Pi.add_apply, Pi.smul_apply, kerVec_W, smul_eq_mul]
    have hx : (ξ + t • kerVec ξ) iX = ξ iX + t * uf ξ := by
      rw [Pi.add_apply, Pi.smul_apply, kerVec_X, smul_eq_mul]
    have hz : (ξ + t • kerVec ξ) iZ = ξ iZ + t * ysq ξ := by
      rw [Pi.add_apply, Pi.smul_apply, kerVec_Z, smul_eq_mul]
    have hu' : uf (ξ + t • kerVec ξ) = uf ξ := by
      unfold uf
      have hs1 : ∑ j, (ξ + t • kerVec ξ) (iY j) * (ξ + t • kerVec ξ) (iW j) =
          ∑ j, ξ (iY j) * ξ (iW j) + t * ysq ξ := by
        unfold ysq
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hy j, hw j]; ring
      have hs2 : ∑ l, (ξ + t • kerVec ξ) (iS l) ^ 2 = ∑ l, ξ (iS l) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by rw [hs l]
      rw [hs1, hs2, hz]
      ring
    have hq : ysq (ξ + t • kerVec ξ) = ysq ξ := by
      unfold ysq
      exact Finset.sum_congr rfl fun j _ => by rw [hy j]
    refine pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)
    · rw [Gam_X, Gam_X, hq]
    · rw [Gam_Y, Gam_Y, hu', hx, hy j, hw j]
      ring
    · rw [Gam_Z, Gam_Z, hu']
    · rw [Gam_W, Gam_W, hu', hy j]
    · rw [Gam_S, Gam_S, hu', hs l]

/-- The zero set of `v`: `{y = 0, u = 0} = {y = 0, z + Σ s_l² = 0}`. -/
def sing (m r : ℕ) : Set (Pt m r) := {ξ | (∀ j, ξ (iY j) = 0) ∧ uf ξ = 0}

theorem mem_sing_iff (ξ : Pt m r) :
    ξ ∈ sing m r ↔ (∀ j, ξ (iY j) = 0) ∧ ξ iZ = -∑ l, ξ (iS l) ^ 2 := by
  constructor
  · rintro ⟨hY, hu⟩
    refine ⟨hY, ?_⟩
    unfold uf at hu
    simp only [hY, zero_mul, Finset.sum_const_zero, sub_zero] at hu
    linear_combination hu
  · rintro ⟨hY, hz⟩
    refine ⟨hY, ?_⟩
    unfold uf
    simp only [hY, zero_mul, Finset.sum_const_zero, sub_zero, hz]
    ring

theorem kerVec_eq_zero_iff (ξ : Pt m r) : kerVec ξ = 0 ↔ ξ ∈ sing m r := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have := congrFun h (iW j)
      rwa [kerVec_W] at this
    · have := congrFun h iX
      rwa [kerVec_X] at this
  · rintro ⟨hY, hu⟩
    refine pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)
    · rw [kerVec_X, hu, Pi.zero_apply]
    · rw [kerVec_Y, Pi.zero_apply]
    · rw [kerVec_Z, Pi.zero_apply]
      unfold ysq
      exact Finset.sum_eq_zero fun j _ => by rw [hY j]; ring
    · rw [kerVec_W, hY j, Pi.zero_apply]
    · rw [kerVec_S, Pi.zero_apply]

/-- Direction `(0, b, α, 0, 0)` of a curve leaving `sing`. -/
def dirV (b : Fin m → ℂ) (α : ℂ) : Pt m r := vec 0 b α 0 0

/-- The limit direction `(α - Σ b_j w_j, 0, 0, b, 0)`. -/
def limDir (ξ0 : Pt m r) (b : Fin m → ℂ) (α : ℂ) : Pt m r :=
  vec (α - ∑ j, b j * ξ0 (iW j)) 0 0 b 0

/-- The curve `ε ↦ ξ0 + ε (0, b, α, 0, 0)`. -/
def curve (ξ0 : Pt m r) (b : Fin m → ℂ) (α ε : ℂ) : Pt m r := ξ0 + ε • dirV b α

section CurveLemmas

variable (ξ0 : Pt m r) (b : Fin m → ℂ) (α ε : ℂ)

theorem curve_X : curve ξ0 b α ε iX = ξ0 iX := by simp [curve, dirV]
theorem curve_Y (j : Fin m) : curve ξ0 b α ε (iY j) = ξ0 (iY j) + ε * b j := by
  simp [curve, dirV]
theorem curve_Z : curve ξ0 b α ε iZ = ξ0 iZ + ε * α := by simp [curve, dirV]
theorem curve_W (j : Fin m) : curve ξ0 b α ε (iW j) = ξ0 (iW j) := by simp [curve, dirV]
theorem curve_S (l : Fin r) : curve ξ0 b α ε (iS l) = ξ0 (iS l) := by simp [curve, dirV]

end CurveLemmas

theorem uf_curve (ξ0 : Pt m r) (h : ξ0 ∈ sing m r) (b : Fin m → ℂ) (α ε : ℂ) :
    uf (curve ξ0 b α ε) = ε * (α - ∑ j, b j * ξ0 (iW j)) := by
  obtain ⟨hY, hu⟩ := h
  have hu' : ξ0 iZ + ∑ l, ξ0 (iS l) ^ 2 = 0 := by
    unfold uf at hu
    simp only [hY, zero_mul, Finset.sum_const_zero, sub_zero] at hu
    exact hu
  unfold uf
  have h1 : ∑ j, curve ξ0 b α ε (iY j) * curve ξ0 b α ε (iW j) =
      ε * ∑ j, b j * ξ0 (iW j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [curve_Y, curve_W, hY j]; ring
  have h2 : ∑ l, curve ξ0 b α ε (iS l) ^ 2 = ∑ l, ξ0 (iS l) ^ 2 :=
    Finset.sum_congr rfl fun l _ => by rw [curve_S]
  rw [h1, h2, curve_Z]
  linear_combination hu'

/-- Along the curve, `v = ε (limDir + ε (0, 0, Σ b_j², 0, 0))`; the line `ℂ v` tends to
`ℂ limDir` as `ε → 0`, while `u = ε (α - Σ b_j w_j) ≠ 0` for small `ε ≠ 0`. -/
theorem kerVec_curve (ξ0 : Pt m r) (h : ξ0 ∈ sing m r) (b : Fin m → ℂ) (α ε : ℂ) :
    kerVec (curve ξ0 b α ε) =
      ε • (limDir ξ0 b α + ε • (vec 0 0 (∑ j, b j ^ 2) 0 0 : Pt m r)) := by
  have hY := h.1
  have hy : ∀ j, curve ξ0 b α ε (iY j) = ε * b j := fun j => by
    rw [curve_Y, hY j, zero_add]
  refine pt_ext ?_ (fun j => ?_) ?_ (fun j => ?_) (fun l => ?_)
  · rw [kerVec_X, uf_curve ξ0 h]
    simp [limDir]
  · rw [kerVec_Y]
    simp [limDir]
  · rw [kerVec_Z]
    unfold ysq
    simp only [hy]
    have e : (ε • (limDir ξ0 b α + ε • (vec 0 0 (∑ j, b j ^ 2) 0 0 : Pt m r))) iZ =
        ε * (ε * ∑ j, b j ^ 2) := by
      simp [limDir]
    rw [e, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [kerVec_W, hy j]
    simp [limDir]
  · rw [kerVec_S]
    simp [limDir]

/-- Two curves into `sing` with the same `b ≠ 0` and different `α` have non-proportional limit
directions, so `ξ ↦ ℂ v(ξ)` has two distinct limit lines at every point of `sing`. -/
theorem limDir_not_proportional (ξ0 : Pt m r) {b : Fin m → ℂ} (hb : b ≠ 0) {α α' : ℂ}
    (hα : α ≠ α') (c : ℂ) : limDir ξ0 b α' ≠ c • limDir ξ0 b α := by
  intro h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  have hW := congrFun h (iW j)
  have hX := congrFun h iX
  simp only [limDir, Pi.smul_apply, vec_W, vec_X, smul_eq_mul] at hW hX
  have hc : c = 1 := by
    have : (c - 1) * b j = 0 := by linear_combination -hW
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  rw [hc, one_mul] at hX
  exact hα (by linear_combination -hX)

/-! ### The flat part `{δ : δ_y = 0, δ_z = 0, δ_s = 0}` -/

def flatC (a : Var m r) : (ℂ × (Fin m → ℂ)) →ₗ[ℂ] ℂ :=
  match a with
  | Sum.inl _ => LinearMap.fst ℂ ℂ (Fin m → ℂ)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      (LinearMap.proj j).comp (LinearMap.snd ℂ ℂ (Fin m → ℂ))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0

/-- `(x, w) ↦ (x, 0, 0, w, 0)`. -/
def flatMap (m r : ℕ) : (ℂ × (Fin m → ℂ)) →ₗ[ℂ] Pt m r := LinearMap.pi flatC

section FlatLemmas

variable (p : ℂ × (Fin m → ℂ))

theorem flatMap_X : flatMap m r p iX = p.1 := rfl
theorem flatMap_Y (j : Fin m) : flatMap m r p (iY j) = 0 := rfl
theorem flatMap_Z : flatMap m r p iZ = 0 := rfl
theorem flatMap_W (j : Fin m) : flatMap m r p (iW j) = p.2 j := rfl
theorem flatMap_S (l : Fin r) : flatMap m r p (iS l) = 0 := rfl

end FlatLemmas

theorem flatMap_injective : Function.Injective (flatMap m r) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => Prod.ext ?_ (funext fun j => ?_)
  · have := congrFun hp iX
    rwa [flatMap_X] at this
  · have := congrFun hp (iW j)
    rwa [flatMap_W] at this

theorem flat_finrank : finrank ℂ (LinearMap.range (flatMap m r)) = m + 1 := by
  rw [LinearMap.finrank_range_of_inj flatMap_injective]
  simp [Module.finrank_prod]
  omega

/-- For `r = 0`, `sing = {y = 0, z = 0}` is the `(m+1)`-dimensional linear space of `(x, w)`. -/
theorem sing_eq_flat_r0 : sing m 0 = (LinearMap.range (flatMap m 0) : Set (Pt m 0)) := by
  ext ξ
  rw [SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨hY, hu⟩
    refine ⟨(ξ iX, fun j => ξ (iW j)), pt_ext rfl (fun j => (hY j).symm) ?_ (fun j => rfl)
      (fun l => l.elim0)⟩
    unfold uf at hu
    simp only [hY, zero_mul, Finset.sum_const_zero, sub_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] at hu
    exact hu.symm
  · rintro ⟨p, rfl⟩
    refine ⟨fun j => flatMap_Y p j, ?_⟩
    unfold uf
    simp [flatMap_Y, flatMap_Z]

/-- Counterexample to Theorem 1 of arXiv:0711.0605 (`r = 0`, `m ≥ 2`, `n = 2m+2`): `∇ψ_{m,0}`
satisfies (A1) with `k = 2m+1` and global (A2), and the zero set of the kernel field `v` is a
linear space of dimension `m + 1 < max {k-1, n-k+1} = 2m`. -/
theorem theorem1_counterexample (hm : 2 ≤ m) :
    (∀ ξ : Pt m 0, jacRank ξ ≤ 2 * m + 1) ∧
    (∀ ξ : Pt m 0, jacRank ξ = 2 * m + 1 ↔ uf ξ ≠ 0) ∧
    (∃ ξ : Pt m 0, uf ξ ≠ 0) ∧
    (∀ ξ η : Pt m 0, uf ξ ≠ 0 → (Gam η = Gam ξ ↔ ∃ t : ℂ, η = ξ + t • kerVec ξ)) ∧
    (∀ ξ : Pt m 0, kerVec ξ = 0 ↔ ξ ∈ sing m 0) ∧
    sing m 0 = (LinearMap.range (flatMap m 0) : Set (Pt m 0)) ∧
    finrank ℂ (LinearMap.range (flatMap m 0)) = m + 1 ∧
    m + 1 < max (2 * m) 2 :=
  ⟨fun ξ => by simpa using jacRank_le (by omega) ξ,
   fun ξ => by simpa using jacRank_eq_iff (by omega) ξ,
   exists_uf_ne, fun ξ η hu => level_set_iff ξ η hu, kerVec_eq_zero_iff, sing_eq_flat_r0,
   flat_finrank, by omega⟩

/-- The parabola `z + s² = 0` contains no affine line. -/
theorem parabola_no_line (z0 vz s0 vs : ℂ) (h : ∀ t : ℂ, (z0 + t * vz) + (s0 + t * vs) ^ 2 = 0) :
    vs = 0 ∧ vz = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have hvs : vs ^ 2 = 0 := by linear_combination (h1 + h2 - 2 * h0) / 2
  have hvs' : vs = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hvs
  refine ⟨hvs', ?_⟩
  rw [hvs'] at h1
  linear_combination h1 - h0

/-- For `r = 1`, every affine subspace `ξ0 + V ⊂ sing` has direction inside the flat part. -/
theorem affine_in_sing_r1 (ξ0 : Pt m 1) (V : Submodule ℂ (Pt m 1))
    (hV : ∀ v ∈ V, ξ0 + v ∈ sing m 1) : V ≤ LinearMap.range (flatMap m 1) := by
  intro v hv
  have hline : ∀ t : ℂ, ξ0 + t • v ∈ sing m 1 := fun t => hV _ (V.smul_mem t hv)
  have hY : ∀ j, v (iY j) = 0 := fun j => by
    have h0 := (hline 0).1 j
    have h1 := (hline 1).1 j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at h0
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h1
    linear_combination h1 - h0
  have hpar : ∀ t : ℂ, (ξ0 iZ + t * v iZ) + (ξ0 (iS 0) + t * v (iS 0)) ^ 2 = 0 := fun t => by
    have h := (hline t).2
    have hY0 := (hline t).1
    unfold uf at h
    have hs : ∑ j, (ξ0 + t • v) (iY j) * (ξ0 + t • v) (iW j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hY0 j, zero_mul]
    rw [hs, Fin.sum_univ_one, sub_zero] at h
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  obtain ⟨hs, hz⟩ := parabola_no_line _ _ _ _ hpar
  refine ⟨(v iX, fun j => v (iW j)), pt_ext rfl (fun j => (hY j).symm) hz.symm (fun j => rfl)
    (fun l => ?_)⟩
  rw [Subsingleton.elim l 0]
  exact hs.symm

/-- Hence affine subspaces of `sing` (a graph over the `m + 2` coordinates `x, w, s`) have
dimension at most `m + 1`. -/
theorem finrank_affine_in_sing_r1 (ξ0 : Pt m 1) (V : Submodule ℂ (Pt m 1))
    (hV : ∀ v ∈ V, ξ0 + v ∈ sing m 1) : finrank ℂ V ≤ m + 1 :=
  (Submodule.finrank_mono (affine_in_sing_r1 ξ0 V hV)).trans flat_finrank.le

/-! ## Part 4. The exponential family on the strip `|Im s| < π/2` -/

open Real in
theorem exp_re_pos {s : ℂ} (hs : |s.im| < π / 2) : 0 < (Complex.exp s).re := by
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  exact ⟨h1, h2⟩

/-- `exp` is injective on the strip, so the `s`-components of `∇ψ^exp` determine `s`. -/
theorem exp_injOn_strip {s S : ℂ} (hs : |s.im| < Real.pi / 2) (hS : |S.im| < Real.pi / 2)
    (h : Complex.exp S = Complex.exp s) : S = s := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp at him
  obtain ⟨a1, a2⟩ := abs_lt.1 hs
  obtain ⟨b1, b2⟩ := abs_lt.1 hS
  have hpi := Real.pi_pos
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have hn2 : (-1 : ℝ) < n := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have hn0 : n = 0 := by
    have c1 : n < 1 := by exact_mod_cast hn1
    have c2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn, hn0]
  simp

/-- A nonempty sum of exponentials of strip points is nonzero (its real part is positive). -/
theorem sum_exp_ne_zero {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (z : ι → ℂ)
    (hz : ∀ i ∈ t, |(z i).im| < Real.pi / 2) : ∑ i ∈ t, Complex.exp (z i) ≠ 0 := by
  intro h
  have h1 : 0 < (∑ i ∈ t, Complex.exp (z i)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_pos (fun i hi => exp_re_pos (hz i hi)) ht
  rw [h, Complex.zero_re] at h1
  exact lt_irrefl 0 h1

end

end RuzhanskyComplexAffineFibrations
