import Mathlib

/-!
# Quadratic Poisson brackets without polynomial integrable systems

A. Bolsinov, V. S. Matveev, E. Miranda, S. Tabachnikov, *Open problems, questions and challenges
in finite-dimensional integrable systems*, Phil. Trans. R. Soc. A 376 (2018), 20170430,
Question 5.9: is there a polynomial integrable system for every quadratic Poisson bracket on a
vector space?

For a skew-symmetric matrix `c` over a field `k` of characteristic zero, the log-canonical bracket
is `{f, g} = Σ_{i,j} c_{ij} x_i x_j ∂_i f ∂_j g`, so `{x_i, x_j} = c_{ij} x_i x_j`.

## What is proved here

* `logBracket_X_X`, `logBracket_swap`, `logBracket_mul_right`, `logBracket_jacobi`: the bracket is
  quadratic on coordinates, skew-symmetric, a derivation in each argument and satisfies the
  Jacobi identity, i.e. it is a quadratic Poisson bracket.
* `not_algebraicIndependent_of_logBracket_eq_zero`: if the entries `c_{ij}` (`i < j`) are linearly
  independent over `ℚ`, then any two Poisson-commuting polynomials are algebraically dependent.
* `card_le_one_of_commuting_family`, `no_polynomial_integrable_system`: an algebraically
  independent Poisson-commuting family has at most one member, so no family of `r` such
  polynomials with `n ≤ 2r` exists when `n ≥ 3`.
* `exists_isSkew_isQIndep_real`, `question_5_9_negative`: for every `n ≥ 3` such a matrix exists
  over `ℝ`, which gives a negative answer to Question 5.9.

## Scope

The integrability condition of the paper asks for `(n + corank)/2` independent commuting first
integrals; here it is used only through the consequence `n ≤ 2r`, and independence is algebraic
independence over the coefficient field. Not formalized (proved in `paper.tex`, checked in
`verify.py`): the extension to algebraic functions in dimension three, and the explicit
integer-coefficient brackets obtained by Galois descent.

## Proof idea

Fix a monomial order. If `{p, q} = 0` then the coefficient of `x^{deg p + deg q}` in `{p, q}`,
which is `lc(p) lc(q) Σ c_{ij} (deg p)_i (deg q)_j`, vanishes; `ℚ`-independence then forces all
`2 × 2` minors of `(deg p, deg q)` to vanish. Hence every nonzero polynomial commuting with `f`
has leading exponent on the ray of `deg f`. For algebraically independent commuting `f, g`, the
`(K+1)^2` products `f^a g^b` (`a, b ≤ K`) span a space whose leading exponents take at most
`K^2 + 1` values, which is impossible for `K ≥ 1`.
-/

namespace BolsinovMatveevMirandaTabachnikovPoisson

open MvPolynomial

variable {σ k : Type*} [Field k]

/-- Skew-symmetry of the coefficient matrix. -/
def IsSkew (c : Matrix σ σ k) : Prop := ∀ i j, c j i = -c i j

/-- `ℚ`-linear independence of the strictly upper triangular entries. -/
def IsQIndep [LinearOrder σ] [CharZero k] (c : Matrix σ σ k) : Prop :=
  LinearIndependent ℚ fun p : {p : σ × σ // p.1 < p.2} => c p.1.1 p.1.2

section Bracket

variable [Fintype σ]

/-- The log-canonical quadratic bracket `{f, g} = Σ_{i,j} c_{ij} x_i x_j ∂_i f ∂_j g`. -/
noncomputable def logBracket (c : Matrix σ σ k) (f g : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ i, ∑ j, C (c i j) * X i * X j * pderiv i f * pderiv j g

/-- The bilinear form `(α, β) ↦ Σ_{i,j} c_{ij} α_i β_j` on exponent vectors. -/
noncomputable def bil (c : Matrix σ σ k) (α β : σ →₀ ℕ) : k :=
  ∑ i, ∑ j, c i j * ((α i : k) * (β j : k))

/-- A family of pairwise Poisson-commuting polynomials. -/
def IsCommutingFamily (c : Matrix σ σ k) {r : ℕ} (F : Fin r → MvPolynomial σ k) : Prop :=
  ∀ a b, logBracket c (F a) (F b) = 0

theorem logBracket_eq_euler (c : Matrix σ σ k) (f g : MvPolynomial σ k) :
    logBracket c f g = ∑ i, ∑ j, C (c i j) * (X i * pderiv i f) * (X j * pderiv j g) := by
  unfold logBracket
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem logBracket_X_X (c : Matrix σ σ k) (i j : σ) :
    logBracket c (X i) (X j) = C (c i j) * X i * X j := by
  classical
  simp [logBracket, pderiv_X, Pi.single_apply, mul_ite, Finset.sum_ite_eq]

theorem logBracket_zero_right (c : Matrix σ σ k) (f : MvPolynomial σ k) :
    logBracket c f 0 = 0 := by
  simp [logBracket]

theorem logBracket_one_right (c : Matrix σ σ k) (f : MvPolynomial σ k) :
    logBracket c f 1 = 0 := by
  simp [logBracket, Derivation.map_one_eq_zero]

theorem logBracket_add_left (c : Matrix σ σ k) (f₁ f₂ g : MvPolynomial σ k) :
    logBracket c (f₁ + f₂) g = logBracket c f₁ g + logBracket c f₂ g := by
  simp only [logBracket, map_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem logBracket_add_right (c : Matrix σ σ k) (f g₁ g₂ : MvPolynomial σ k) :
    logBracket c f (g₁ + g₂) = logBracket c f g₁ + logBracket c f g₂ := by
  simp only [logBracket, map_add, mul_add, Finset.sum_add_distrib]

theorem logBracket_smul_right (c : Matrix σ σ k) (a : k) (f g : MvPolynomial σ k) :
    logBracket c f (a • g) = a • logBracket c f g := by
  unfold logBracket
  simp only [Derivation.map_smul]
  simp only [smul_eq_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem logBracket_mul_right (c : Matrix σ σ k) (f g h : MvPolynomial σ k) :
    logBracket c f (g * h) = g * logBracket c f h + h * logBracket c f g := by
  simp only [logBracket, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem logBracket_pow_right {c : Matrix σ σ k} {f g : MvPolynomial σ k}
    (h : logBracket c f g = 0) (n : ℕ) : logBracket c f (g ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, logBracket_one_right]
  | succ n ih => rw [pow_succ, logBracket_mul_right, ih, h]; simp

theorem logBracket_swap {c : Matrix σ σ k} (hc : IsSkew c) (f g : MvPolynomial σ k) :
    logBracket c g f = -logBracket c f g := by
  unfold logBracket
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc i j, C_neg]
  ring

theorem logBracket_self [CharZero k] {c : Matrix σ σ k} (hc : IsSkew c)
    (f : MvPolynomial σ k) : logBracket c f f = 0 := by
  have h := logBracket_swap hc f f
  have h2 : (2 : k) • logBracket c f f = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Monomials and the Jacobi identity -/

theorem logBracket_monomial (c : Matrix σ σ k) (α β : σ →₀ ℕ) (a b : k) :
    logBracket c (monomial α a) (monomial β b) = monomial (α + β) (bil c α β * (a * b)) := by
  rw [logBracket_eq_euler, bil, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X_mul_pderiv_monomial, X_mul_pderiv_monomial, smul_monomial, smul_monomial,
    C_mul_monomial, monomial_mul]
  congr 1
  simp only [nsmul_eq_mul]
  ring

theorem bil_add_right (c : Matrix σ σ k) (α β γ : σ →₀ ℕ) :
    bil c α (β + γ) = bil c α β + bil c α γ := by
  simp only [bil, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem bil_swap {c : Matrix σ σ k} (hc : IsSkew c) (α β : σ →₀ ℕ) :
    bil c β α = -bil c α β := by
  unfold bil
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc i j]
  ring

theorem jacobi_monomial {c : Matrix σ σ k} (hc : IsSkew c) (α β γ : σ →₀ ℕ) (a b e : k) :
    logBracket c (monomial α a) (logBracket c (monomial β b) (monomial γ e)) +
        logBracket c (monomial β b) (logBracket c (monomial γ e) (monomial α a)) +
        logBracket c (monomial γ e) (logBracket c (monomial α a) (monomial β b)) = 0 := by
  simp only [logBracket_monomial]
  rw [show β + (γ + α) = α + (β + γ) by abel, show γ + (α + β) = α + (β + γ) by abel,
    ← map_add, ← map_add, monomial_eq_zero, bil_add_right, bil_add_right,
    bil_add_right]
  have h1 := bil_swap hc γ α
  have h2 := bil_swap hc α β
  have h3 := bil_swap hc β γ
  linear_combination (a * b * e) * (bil c β γ * h1 + bil c γ α * h2 + bil c α β * h3)

/-- The log-canonical bracket satisfies the Jacobi identity. -/
theorem logBracket_jacobi {c : Matrix σ σ k} (hc : IsSkew c) (f g h : MvPolynomial σ k) :
    logBracket c f (logBracket c g h) + logBracket c g (logBracket c h f) +
        logBracket c h (logBracket c f g) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    induction g using MvPolynomial.induction_on' with
    | monomial β b =>
      induction h using MvPolynomial.induction_on' with
      | monomial γ e => exact jacobi_monomial hc α β γ a b e
      | add h₁ h₂ ih₁ ih₂ =>
        simp only [logBracket_add_left, logBracket_add_right]
        linear_combination ih₁ + ih₂
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [logBracket_add_left, logBracket_add_right]
      linear_combination ih₁ + ih₂
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [logBracket_add_left, logBracket_add_right]
    linear_combination ih₁ + ih₂

end Bracket

/-! ### Leading terms -/

theorem coeff_X_mul_pderiv (i : σ) (p : MvPolynomial σ k) (α : σ →₀ ℕ) :
    coeff α (X i * pderiv i p) = (α i : k) * coeff α p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h
      simp [nsmul_eq_mul]
    · simp
  | add p q hp hq => rw [map_add, mul_add, coeff_add, hp, hq, coeff_add, mul_add]

theorem degree_X_mul_pderiv_le (m : MonomialOrder σ) (i : σ) (p : MvPolynomial σ k) :
    m.toSyn (m.degree (X i * pderiv i p)) ≤ m.toSyn (m.degree p) := by
  apply m.degree_le_degree_of_support_subset
  intro α hα
  rw [mem_support_iff] at hα ⊢
  rw [coeff_X_mul_pderiv] at hα
  exact right_ne_zero_of_mul hα

theorem coeff_degree_add_logBracket [Fintype σ] (m : MonomialOrder σ) (c : Matrix σ σ k)
    (f g : MvPolynomial σ k) :
    coeff (m.degree f + m.degree g) (logBracket c f g) =
      bil c (m.degree f) (m.degree g) * (coeff (m.degree f) f * coeff (m.degree g) g) := by
  rw [logBracket_eq_euler, bil, Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_C_mul, m.coeff_mul_of_add_of_degree_le (degree_X_mul_pderiv_le m i f)
    (degree_X_mul_pderiv_le m j g), coeff_X_mul_pderiv, coeff_X_mul_pderiv]
  ring

/-! ### From `ℚ`-independence to vanishing minors -/

theorem sum_subtype_lt [Fintype σ] [LinearOrder σ] {M : Type*} [AddCommMonoid M]
    (H : σ × σ → M) :
    ∑ p : {p : σ × σ // p.1 < p.2}, H p.1 = ∑ x : σ × σ, if x.1 < x.2 then H x else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (F := inferInstance)
    (p := fun x : σ × σ => x.1 < x.2) (Finset.univ.filter fun x : σ × σ => x.1 < x.2)
    (by simp) H]

theorem sum_sum_eq_sum_lt [Fintype σ] [LinearOrder σ] {M : Type*} [AddCommMonoid M]
    (G : σ → σ → M) (hG : ∀ i, G i i = 0) :
    ∑ i, ∑ j, G i j = ∑ p : {p : σ × σ // p.1 < p.2}, (G p.1.1 p.1.2 + G p.1.2 p.1.1) := by
  have hsplit : ∀ x : σ × σ, G x.1 x.2 =
      (if x.1 < x.2 then G x.1 x.2 else 0) + (if x.2 < x.1 then G x.1 x.2 else 0) := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, lt_asymm h]
    · simp [hG]
    · simp [h, lt_asymm h]
  have hswap : (∑ x : σ × σ, if x.2 < x.1 then G x.1 x.2 else 0) =
      ∑ x : σ × σ, if x.1 < x.2 then G x.2 x.1 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm σ σ) _ _ (fun _ => rfl)
  calc ∑ i, ∑ j, G i j = ∑ x : σ × σ, G x.1 x.2 := (Fintype.sum_prod_type' G).symm
    _ = ∑ x : σ × σ, ((if x.1 < x.2 then G x.1 x.2 else 0) +
          (if x.2 < x.1 then G x.1 x.2 else 0)) :=
        Finset.sum_congr rfl fun x _ => hsplit x
    _ = _ := by
        rw [Finset.sum_add_distrib, hswap, Finset.sum_add_distrib,
          sum_subtype_lt (fun x => G x.1 x.2), sum_subtype_lt (fun x => G x.2 x.1)]

/-- If the upper triangular entries of a skew matrix are `ℚ`-independent and
`Σ c_{ij} d_i e_j = 0` for natural vectors `d, e`, then all `2 × 2` minors of `(d, e)` vanish. -/
theorem minors_eq_zero [Fintype σ] [LinearOrder σ] [CharZero k] {c : Matrix σ σ k}
    (hc : IsSkew c) (hq : IsQIndep c) {d e : σ → ℕ}
    (h : ∑ i, ∑ j, c i j * ((d i : k) * (e j : k)) = 0) (i j : σ) :
    d i * e j = d j * e i := by
  have hdiag : ∀ i, c i i * ((d i : k) * (e i : k)) = 0 := by
    intro i
    have h2 : (2 : k) * c i i = 0 := by linear_combination hc i i
    rw [(mul_eq_zero.mp h2).resolve_left two_ne_zero, zero_mul]
  rw [sum_sum_eq_sum_lt (fun i j => c i j * ((d i : k) * (e j : k))) hdiag] at h
  unfold IsQIndep at hq
  have hz := Fintype.linearIndependent_iff.mp hq
    (fun p => ((d p.1.1 * e p.1.2 : ℕ) : ℚ) - ((d p.1.2 * e p.1.1 : ℕ) : ℚ))
    (by
      refine (Finset.sum_congr rfl fun p _ => ?_).trans h
      rw [Rat.smul_def, hc p.1.1 p.1.2]
      push_cast
      ring)
  have key : ∀ a b : σ, a < b → d a * e b = d b * e a := by
    intro a b hab
    have := hz ⟨(a, b), hab⟩
    simp only [sub_eq_zero] at this
    exact_mod_cast this
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij
  · rfl
  · exact (key j i hij).symm

theorem degree_minors_of_logBracket_eq_zero [Fintype σ] [LinearOrder σ] [CharZero k]
    (m : MonomialOrder σ) {c : Matrix σ σ k} (hc : IsSkew c) (hq : IsQIndep c)
    {p q : MvPolynomial σ k} (hpq : logBracket c p q = 0) (i j : σ) :
    m.degree p i * m.degree q j = m.degree p j * m.degree q i := by
  by_cases hp : p = 0
  · simp [hp, MonomialOrder.degree_zero]
  by_cases hq0 : q = 0
  · simp [hq0, MonomialOrder.degree_zero]
  have hcoef := coeff_degree_add_logBracket m c p q
  rw [hpq, coeff_zero] at hcoef
  have hlc : coeff (m.degree p) p * coeff (m.degree q) q ≠ 0 :=
    mul_ne_zero (m.coeff_degree_ne_zero_iff.mpr hp) (m.coeff_degree_ne_zero_iff.mpr hq0)
  have hb : bil c (m.degree p) (m.degree q) = 0 :=
    (mul_eq_zero.mp hcoef.symm).resolve_right hlc
  exact minors_eq_zero (d := m.degree p) (e := m.degree q) hc hq hb i j

/-! ### Exponent vectors on a ray -/

theorem le_of_minors {d γ γ' : σ →₀ ℕ} {i₀ : σ} (hd : d i₀ ≠ 0)
    (hγ : ∀ j, d i₀ * γ j = d j * γ i₀) (hγ' : ∀ j, d i₀ * γ' j = d j * γ' i₀)
    (h : γ i₀ ≤ γ' i₀) : γ ≤ γ' := by
  rw [Finsupp.le_def]
  intro j
  have hle : d i₀ * γ j ≤ d i₀ * γ' j := by
    rw [hγ j, hγ' j]
    exact Nat.mul_le_mul_left _ h
  exact le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hd)

theorem ray_coord_le (m : MonomialOrder σ) {d γ γ' : σ →₀ ℕ} {i₀ : σ} (hd : d i₀ ≠ 0)
    (hγ : ∀ j, d i₀ * γ j = d j * γ i₀) (hγ' : ∀ j, d i₀ * γ' j = d j * γ' i₀)
    (h : m.toSyn γ ≤ m.toSyn γ') : γ i₀ ≤ γ' i₀ := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hle : γ' ≤ γ := le_of_minors hd hγ' hγ hlt.le
  have hne : γ' ≠ γ := fun heq => by
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  exact absurd h (not_le.mpr (m.toSyn_strictMono (lt_of_le_of_ne hle hne)))

/-! ### Main theorem -/

/-- For a skew matrix with `ℚ`-independent upper triangular entries, any two polynomials that
commute for the log-canonical bracket are algebraically dependent. -/
theorem not_algebraicIndependent_of_logBracket_eq_zero [Fintype σ] [LinearOrder σ] [CharZero k]
    {c : Matrix σ σ k} (hc : IsSkew c) (hq : IsQIndep c) {f g : MvPolynomial σ k}
    (hfg : logBracket c f g = 0) : ¬ AlgebraicIndependent k ![f, g] := by
  intro hai
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  obtain ⟨m⟩ : Nonempty (MonomialOrder σ) := ⟨MonomialOrder.lex⟩
  have hd0 : m.degree f ≠ 0 := by
    intro h0
    have hf : f = C (m.leadingCoeff f) := m.eq_C_of_degree_eq_zero h0
    apply hai.transcendental 0
    simp only [Matrix.cons_val_zero]
    rw [hf, ← MvPolynomial.algebraMap_eq]
    exact isAlgebraic_algebraMap _
  obtain ⟨i₀, hi₀'⟩ := DFunLike.ne_iff.mp hd0
  have hi₀ : m.degree f i₀ ≠ 0 := by simpa using hi₀'
  have hcol : ∀ h : MvPolynomial σ k, logBracket c f h = 0 → ∀ j,
      m.degree f i₀ * m.degree h j = m.degree f j * m.degree h i₀ :=
    fun h hh j => degree_minors_of_logBracket_eq_zero m hc hq hh i₀ j
  obtain ⟨K, hK⟩ : ∃ K, K = m.degree f i₀ + m.degree g i₀ := ⟨_, rfl⟩
  let F : Fin (K + 1) × Fin (K + 1) → MvPolynomial σ k :=
    fun x => f ^ (x.1 : ℕ) * g ^ (x.2 : ℕ)
  -- the products `f^a g^b` are linearly independent
  have hFli : LinearIndependent k F := by
    have hinj : Function.Injective (fun x : Fin (K + 1) × Fin (K + 1) =>
        Finsupp.single (0 : Fin 2) (x.1 : ℕ) + Finsupp.single 1 (x.2 : ℕ)) := by
      intro x y hxy
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hxy
      have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hxy
      exact Prod.ext (Fin.ext (by simpa using h0)) (Fin.ext (by simpa using h1))
    have hmon : LinearIndependent k (fun x : Fin (K + 1) × Fin (K + 1) =>
        (X 0 ^ (x.1 : ℕ) * X 1 ^ (x.2 : ℕ) : MvPolynomial (Fin 2) k)) := by
      have := (basisMonomials (Fin 2) k).linearIndependent.comp _ hinj
      have heq : (fun x : Fin (K + 1) × Fin (K + 1) =>
          (X 0 ^ (x.1 : ℕ) * X 1 ^ (x.2 : ℕ) : MvPolynomial (Fin 2) k)) =
          ⇑(basisMonomials (Fin 2) k) ∘ fun x : Fin (K + 1) × Fin (K + 1) =>
            Finsupp.single (0 : Fin 2) (x.1 : ℕ) + Finsupp.single 1 (x.2 : ℕ) := by
        funext x
        simp only [Function.comp_apply, coe_basisMonomials, X_pow_eq_monomial, monomial_mul,
          mul_one]
      rw [heq]
      exact this
    have := hmon.map' (aeval ![f, g]).toLinearMap (LinearMap.ker_eq_bot.mpr hai)
    have heq : F = ⇑(aeval ![f, g]).toLinearMap ∘ fun x : Fin (K + 1) × Fin (K + 1) =>
        (X 0 ^ (x.1 : ℕ) * X 1 ^ (x.2 : ℕ) : MvPolynomial (Fin 2) k) := by
      funext x
      simp [F]
    rw [heq]
    exact this
  -- every element of the span commutes with `f`
  have hspan_comm : ∀ h ∈ Submodule.span k (Set.range F), logBracket c f h = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      show logBracket c f (f ^ (y.1 : ℕ) * g ^ (y.2 : ℕ)) = 0
      rw [logBracket_mul_right, logBracket_pow_right hfg,
        logBracket_pow_right (logBracket_self hc f)]
      simp
    | zero => exact logBracket_zero_right c f
    | add x y _ _ hx hy => rw [logBracket_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [logBracket_smul_right, hx, smul_zero]
  -- leading exponents in the span are bounded by those of the generators
  have hspan_deg : ∀ h ∈ Submodule.span k (Set.range F), ∃ x : Fin (K + 1) × Fin (K + 1),
      m.toSyn (m.degree h) ≤ m.toSyn ((x.1 : ℕ) • m.degree f + (x.2 : ℕ) • m.degree g) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      refine ⟨y, ?_⟩
      have h1 := m.degree_mul_le (f := f ^ (y.1 : ℕ)) (g := g ^ (y.2 : ℕ))
      have h2 := m.degree_pow_le (f := f) (y.1 : ℕ)
      have h3 := m.degree_pow_le (f := g) (y.2 : ℕ)
      rw [map_add] at h1 ⊢
      exact h1.trans (add_le_add h2 h3)
    | zero => exact ⟨(0, 0), by simp [MonomialOrder.degree_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      rcases le_total (m.toSyn ((a.1 : ℕ) • m.degree f + (a.2 : ℕ) • m.degree g))
          (m.toSyn ((b.1 : ℕ) • m.degree f + (b.2 : ℕ) • m.degree g)) with hab | hab
      · exact ⟨b, m.degree_add_le.trans (sup_le (ha.trans hab) hb)⟩
      · exact ⟨a, m.degree_add_le.trans (sup_le ha (hb.trans hab))⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, m.degree_smul_le.trans ha⟩
  -- the `i₀`-coordinate of a leading exponent in the span is at most `K^2`
  have hbound : ∀ h ∈ Submodule.span k (Set.range F), m.degree h i₀ ≤ K * K := by
    intro h hh
    obtain ⟨x, hx⟩ := hspan_deg h hh
    have hγ := hcol h (hspan_comm h hh)
    have hB : ∀ j, m.degree f i₀ * ((x.1 : ℕ) • m.degree f + (x.2 : ℕ) • m.degree g) j =
        m.degree f j * ((x.1 : ℕ) • m.degree f + (x.2 : ℕ) • m.degree g) i₀ := by
      intro j
      have hfg' := hcol g hfg j
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      calc m.degree f i₀ * ((x.1 : ℕ) * m.degree f j + (x.2 : ℕ) * m.degree g j)
          = (x.1 : ℕ) * (m.degree f i₀ * m.degree f j) +
              (x.2 : ℕ) * (m.degree f i₀ * m.degree g j) := by ring
        _ = (x.1 : ℕ) * (m.degree f j * m.degree f i₀) +
              (x.2 : ℕ) * (m.degree f j * m.degree g i₀) := by
          rw [hfg', mul_comm (m.degree f i₀) (m.degree f j)]
        _ = m.degree f j * ((x.1 : ℕ) * m.degree f i₀ + (x.2 : ℕ) * m.degree g i₀) := by ring
    have hle := ray_coord_le m hi₀ hγ hB hx
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hle
    have h1 : (x.1 : ℕ) ≤ K := Nat.lt_succ_iff.mp x.1.isLt
    have h2 : (x.2 : ℕ) ≤ K := Nat.lt_succ_iff.mp x.2.isLt
    calc m.degree h i₀ ≤ (x.1 : ℕ) * m.degree f i₀ + (x.2 : ℕ) * m.degree g i₀ := hle
      _ ≤ K * m.degree f i₀ + K * m.degree g i₀ := by gcongr
      _ = K * K := by rw [← mul_add, ← hK]
  -- coefficient extraction along the ray
  let ray : ℕ → σ →₀ ℕ := fun t =>
    Finsupp.equivFunOnFinite.symm fun j => t * m.degree f j / m.degree f i₀
  have hray : ∀ γ : σ →₀ ℕ, (∀ j, m.degree f i₀ * γ j = m.degree f j * γ i₀) →
      ray (γ i₀) = γ := by
    intro γ hγ
    ext j
    simp only [ray, Finsupp.coe_equivFunOnFinite_symm]
    rw [mul_comm, ← hγ j, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hi₀)]
  let Ψ : MvPolynomial σ k →ₗ[k] (Fin (K * K + 1) → k) :=
    LinearMap.pi fun t => lcoeff k (ray (t : ℕ))
  have hdisj : Disjoint (Submodule.span k (Set.range F)) (LinearMap.ker Ψ) := by
    rw [Submodule.disjoint_def]
    intro h hh hker
    by_contra hne
    have hγ := hcol h (hspan_comm h hh)
    have hb := hbound h hh
    have h0 : coeff (ray (m.degree h i₀)) h = 0 :=
      congrFun (LinearMap.mem_ker.mp hker) ⟨m.degree h i₀, Nat.lt_succ_of_le hb⟩
    rw [hray _ hγ] at h0
    exact (m.coeff_degree_ne_zero_iff.mpr hne) h0
  have hcard := (hFli.map hdisj).fintype_card_le_finrank
  rw [Module.finrank_fin_fun k, Fintype.card_prod, Fintype.card_fin] at hcard
  have hK1 : 1 ≤ K := by omega
  have hsq : (K + 1) * (K + 1) = K * K + 2 * K + 1 := by ring
  omega

/-- An algebraically independent Poisson-commuting family has at most one member. -/
theorem card_le_one_of_commuting_family [Fintype σ] [LinearOrder σ] [CharZero k]
    {c : Matrix σ σ k} (hc : IsSkew c) (hq : IsQIndep c) {r : ℕ} {F : Fin r → MvPolynomial σ k}
    (hF : IsCommutingFamily c F) (hai : AlgebraicIndependent k F) : r ≤ 1 := by
  by_contra hr
  have h2 : 2 ≤ r := by omega
  have hsub := hai.comp (Fin.castLE h2) (Fin.castLE_injective h2)
  have heq : F ∘ Fin.castLE h2 = ![F (Fin.castLE h2 0), F (Fin.castLE h2 1)] := by
    funext x
    fin_cases x <;> rfl
  rw [heq] at hsub
  exact not_algebraicIndependent_of_logBracket_eq_zero hc hq (hF _ _) hsub

/-- No family of `r` algebraically independent Poisson-commuting polynomials with
`n ≤ 2r` exists when `n ≥ 3` (an integrable system needs `(n + corank)/2 ≥ n/2` integrals). -/
theorem no_polynomial_integrable_system [Fintype σ] [LinearOrder σ] [CharZero k]
    {c : Matrix σ σ k} (hc : IsSkew c) (hq : IsQIndep c) (hσ : 3 ≤ Fintype.card σ) {r : ℕ}
    (hr : Fintype.card σ ≤ 2 * r) (F : Fin r → MvPolynomial σ k) :
    ¬ (AlgebraicIndependent k F ∧ IsCommutingFamily c F) := by
  rintro ⟨hai, hF⟩
  have := card_le_one_of_commuting_family hc hq hF hai
  omega

/-! ### Existence over `ℝ` -/

/-- The skew matrix with prescribed strictly upper triangular entries. -/
noncomputable def skewOfUpper [LinearOrder σ] (v : {p : σ × σ // p.1 < p.2} → k) :
    Matrix σ σ k :=
  fun i j => if h : i < j then v ⟨(i, j), h⟩ else if h' : j < i then -v ⟨(j, i), h'⟩ else 0

theorem skewOfUpper_isSkew [LinearOrder σ] (v : {p : σ × σ // p.1 < p.2} → k) :
    IsSkew (skewOfUpper v) := by
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skewOfUpper, h, lt_asymm h]
  · simp [skewOfUpper]
  · simp [skewOfUpper, h, lt_asymm h]

theorem isQIndep_skewOfUpper [LinearOrder σ] [CharZero k] {v : {p : σ × σ // p.1 < p.2} → k}
    (hv : LinearIndependent ℚ v) : IsQIndep (skewOfUpper v) := by
  have hfun : (fun p : {p : σ × σ // p.1 < p.2} => skewOfUpper v p.1.1 p.1.2) = v := by
    funext p
    exact dif_pos p.2
  unfold IsQIndep
  rw [hfun]
  exact hv

theorem exists_isSkew_isQIndep_real (n : ℕ) :
    ∃ c : Matrix (Fin n) (Fin n) ℝ, IsSkew c ∧ IsQIndep c := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank (R := ℚ) (M := ℝ)
    (n := Fintype.card {p : Fin n × Fin n // p.1 < p.2})
    (by rw [Real.rank_rat_real]; exact (Cardinal.nat_lt_continuum _).le)
  let e := Fintype.equivFin {p : Fin n × Fin n // p.1 < p.2}
  exact ⟨skewOfUpper (w ∘ e), skewOfUpper_isSkew _, isQIndep_skewOfUpper (hw.comp e e.injective)⟩

/-- Negative answer to Question 5.9: for every `n ≥ 3` there is a real quadratic Poisson bracket
`{x_i, x_j} = c_{ij} x_i x_j` on `ℝ^n` under which any two commuting polynomials are
algebraically dependent, so no polynomial integrable system exists. -/
theorem question_5_9_negative (n : ℕ) (hn : 3 ≤ n) :
    ∃ c : Matrix (Fin n) (Fin n) ℝ, IsSkew c ∧
      (∀ i j, logBracket c (X i) (X j) = C (c i j) * X i * X j) ∧
      (∀ f g h : MvPolynomial (Fin n) ℝ, logBracket c f (logBracket c g h) +
        logBracket c g (logBracket c h f) + logBracket c h (logBracket c f g) = 0) ∧
      (∀ f g : MvPolynomial (Fin n) ℝ, logBracket c f g = 0 →
        ¬ AlgebraicIndependent ℝ ![f, g]) ∧
      ∀ (r : ℕ) (F : Fin r → MvPolynomial (Fin n) ℝ), n ≤ 2 * r →
        ¬ (AlgebraicIndependent ℝ F ∧ IsCommutingFamily c F) := by
  obtain ⟨c, hc, hq⟩ := exists_isSkew_isQIndep_real n
  refine ⟨c, hc, logBracket_X_X c, logBracket_jacobi hc,
    fun f g hfg => not_algebraicIndependent_of_logBracket_eq_zero hc hq hfg, fun r F hr => ?_⟩
  exact no_polynomial_integrable_system hc hq (by simpa using hn) (by simpa using hr) F

end BolsinovMatveevMirandaTabachnikovPoisson
