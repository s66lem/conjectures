import Mathlib

/-!
# Attraction rates of superattracting germs need not be linearly recurrent (`n ≥ 3`)

M. Abate, *Open problems in local discrete holomorphic dynamics*, Anal. Math. Phys. 1 (2011),
Open Problem (OP6): for a non-invertible dominant germ `f ∈ End(ℂⁿ, O)`, does the sequence of
orders `c(f^k)` eventually satisfy a linear recursion?

A polynomial endomorphism of `(ℂⁿ, O)` is a map `Fin n → MvPolynomial (Fin n) ℂ`. Its order
`c(f)` is the least total degree of a monomial occurring in some component, and its projective
degree is the largest such degree. For every dimension `n = e + 3 ≥ 3` we prove:

* `abate_OP6_monomial`: the monomial germ
  `f₀(z) = (z₂z₃, z₁²z₂, z₂⁴z₃, z₄⁴, …, zₙ⁴)` is superattracting and dominant, and along every
  arithmetic progression `k = q m + r₀` the orders `c(f₀^k)` satisfy no eventual linear
  recurrence over `ℂ`;
* `abate_OP6_disproved`: the same holds for the finite germ
  `f(z) = (z₂z₃ + z₁⁶, z₁²z₂ + z₂⁶, z₂⁴z₃ + z₃⁶, z₄⁴, …, zₙ⁴)`, whose zero set near `O` is `{O}`
  and whose orders coincide with those of `f₀`;
* `favre_wulcan_refuted`: the monomial map `g(z) = (z₁z₂², z₂²z₃², z₁z₃, z₄, …, zₙ)`, whose
  exponent block has characteristic polynomial `(t - 3)(t² - t + 2)` (simple dominant eigenvalue
  `3`, the other two of modulus `√2`), has projective degrees `deg(g^k)` satisfying no eventual
  linear recurrence over `ℂ`.

Orders are computed exactly: `c(f₀^k) = min(r₁(k), r₂(k))` with `r(k) = A^k 𝟙`. The difference
`r₁ - r₂` is `-K (√2)^k sin(kθ)` with `sin(kθ) ≠ 0` for `k ≥ 1` (the difference is odd). A
recurrence for `c` and the Cayley–Hamilton recurrence for `r₁ + r₂` combine into a nontrivial
relation `∑ wₛ |sin((m + ℓₛ)α + φ)| = 0` for all large `m`. Density of the orbit `mα mod π`
extends it to all real arguments, and the non-differentiability of `|sin|` at the zero of the
term with largest shift gives a contradiction (`no_abs_sin_relation`).
-/

namespace AbateNonRecurrentAttractionRate

open MvPolynomial Finset Real
open scoped Matrix

/-! ## Polynomial maps and their invariants -/

section Defs

variable {σ R : Type*} [CommSemiring R]

/-- Composition of polynomial maps: the `i`-th component of `polyComp f g` is `fᵢ(g)`. -/
noncomputable def polyComp (f g : σ → MvPolynomial σ R) : σ → MvPolynomial σ R :=
  fun i => bind₁ g (f i)

/-- The iterates `f^0 = id`, `f^(k+1) = f ∘ f^k`. -/
noncomputable def polyIter (f : σ → MvPolynomial σ R) : ℕ → σ → MvPolynomial σ R
  | 0 => X
  | k + 1 => polyComp f (polyIter f k)

/-- Total degrees of the monomials occurring with nonzero coefficient in some component. -/
def monomialDegrees (f : σ → MvPolynomial σ R) : Set ℕ :=
  {d | ∃ i, ∃ s ∈ (f i).support, s.degree = d}

/-- The order `c(f)`: the least total degree of a nonzero term of a component of `f`. -/
noncomputable def order (f : σ → MvPolynomial σ R) : ℕ := sInf (monomialDegrees f)

/-- The degree `deg(f)`: the largest total degree of a nonzero term of a component of `f`. -/
noncomputable def projDegree (f : σ → MvPolynomial σ R) : ℕ := sSup (monomialDegrees f)

/-- Superattracting: `c(f) ≥ 2`, i.e. every component vanishes to order two at the origin. -/
def IsSuperattracting (f : σ → MvPolynomial σ R) : Prop := 2 ≤ order f

end Defs

section Jacobian

variable {σ R : Type*} [CommRing R]

/-- The Jacobian matrix `(∂fᵢ/∂zⱼ)`. -/
noncomputable def jacobian [Fintype σ] [DecidableEq σ] (f : σ → MvPolynomial σ R) :
    Matrix σ σ (MvPolynomial σ R) :=
  Matrix.of fun i j => pderiv j (f i)

/-- Dominant: the Jacobian determinant is not identically zero. -/
def IsDominant [Fintype σ] [DecidableEq σ] (f : σ → MvPolynomial σ R) : Prop :=
  (jacobian f).det ≠ 0

end Jacobian

/-- Finite germ: `f(0) = 0` and the only zero of `f` in the unit polydisc is the origin. -/
def IsFiniteGerm {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ i, eval 0 (f i) = 0) ∧
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < 1) → (∀ i, eval z (f i) = 0) → z = 0

/-- `a` eventually satisfies a monic linear recurrence of order `d ≥ 1` over `ℂ`. -/
def EventuallyLinearRecurrent (a : ℕ → ℂ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ α : Fin d → ℂ, ∃ k₀ : ℕ,
    ∀ k, k₀ ≤ k → a (k + d) + ∑ i, α i * a (k + i) = 0

/-! ## Order and degree bookkeeping -/

section Bookkeeping

variable {σ R : Type*} [CommSemiring R]

/-- `P` has a monomial of degree `d` and none of smaller degree. -/
def OrdIs (P : MvPolynomial σ R) (d : ℕ) : Prop :=
  (∃ s ∈ P.support, s.degree = d) ∧ ∀ s ∈ P.support, d ≤ s.degree

/-- `P` has a monomial of degree `d` and none of larger degree. -/
def DegIs (P : MvPolynomial σ R) (d : ℕ) : Prop :=
  (∃ s ∈ P.support, s.degree = d) ∧ ∀ s ∈ P.support, s.degree ≤ d

theorem order_eq_of (f : σ → MvPolynomial σ R) (v : σ → ℕ) (hf : ∀ i, OrdIs (f i) (v i))
    (d : ℕ) (hd : ∃ i, v i = d) (h : ∀ i, d ≤ v i) : order f = d := by
  obtain ⟨i₀, rfl⟩ := hd
  obtain ⟨s, hs, hsd⟩ := (hf i₀).1
  apply le_antisymm
  · exact Nat.sInf_le ⟨i₀, s, hs, hsd⟩
  · refine le_csInf ⟨_, i₀, s, hs, hsd⟩ ?_
    rintro _ ⟨i, t, ht, rfl⟩
    exact (h i).trans ((hf i).2 t ht)

theorem projDegree_eq_of (f : σ → MvPolynomial σ R) (v : σ → ℕ) (hf : ∀ i, DegIs (f i) (v i))
    (d : ℕ) (hd : ∃ i, v i = d) (h : ∀ i, v i ≤ d) : projDegree f = d := by
  obtain ⟨i₀, rfl⟩ := hd
  obtain ⟨s, hs, hsd⟩ := (hf i₀).1
  have hb : BddAbove (monomialDegrees f) := by
    refine ⟨v i₀, ?_⟩
    rintro _ ⟨i, t, ht, rfl⟩
    exact ((hf i).2 t ht).trans (h i)
  apply le_antisymm
  · refine csSup_le ⟨_, i₀, s, hs, hsd⟩ ?_
    rintro _ ⟨i, t, ht, rfl⟩
    exact ((hf i).2 t ht).trans (h i)
  · exact le_csSup hb ⟨i₀, s, hs, hsd⟩

theorem mem_support_add_left {P Q : MvPolynomial σ ℕ} {s : σ →₀ ℕ} (h : s ∈ P.support) :
    s ∈ (P + Q).support := by
  rw [mem_support_iff] at h ⊢
  rw [coeff_add]
  omega

theorem mem_support_add_right {P Q : MvPolynomial σ ℕ} {s : σ →₀ ℕ} (h : s ∈ Q.support) :
    s ∈ (P + Q).support := by
  rw [mem_support_iff] at h ⊢
  rw [coeff_add]
  omega

/-- With natural coefficients there is no cancellation in products. -/
theorem mem_support_mul {P Q : MvPolynomial σ ℕ} {s t : σ →₀ ℕ} (hs : s ∈ P.support)
    (ht : t ∈ Q.support) : s + t ∈ (P * Q).support := by
  classical
  rw [mem_support_iff] at hs ht ⊢
  rw [coeff_mul]
  have hmem : (s, t) ∈ antidiagonal (s + t) := mem_antidiagonal.2 rfl
  have hle := Finset.single_le_sum
    (f := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff x.1 P * coeff x.2 Q)
    (fun _ _ => Nat.zero_le _) hmem
  simp only at hle
  have hpos : 0 < coeff s P * coeff t Q :=
    Nat.mul_pos (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero ht)
  omega

theorem OrdIs.X (i : σ) : OrdIs (X i : MvPolynomial σ ℕ) 1 := by
  refine ⟨⟨Finsupp.single i 1, by simp [support_X], by simp⟩, ?_⟩
  intro s hs
  rw [support_X, Finset.mem_singleton] at hs
  simp [hs]

theorem OrdIs.one : OrdIs (1 : MvPolynomial σ ℕ) 0 :=
  ⟨⟨0, by rw [mem_support_iff, coeff_zero_one]; norm_num, by simp⟩, fun _ _ => Nat.zero_le _⟩

theorem OrdIs.mul {P Q : MvPolynomial σ ℕ} {a b : ℕ} (hP : OrdIs P a) (hQ : OrdIs Q b) :
    OrdIs (P * Q) (a + b) := by
  classical
  obtain ⟨⟨s, hs, rfl⟩, hP'⟩ := hP
  obtain ⟨⟨t, ht, rfl⟩, hQ'⟩ := hQ
  refine ⟨⟨s + t, mem_support_mul hs ht, map_add _ _ _⟩, fun u hu => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul P Q hu)
  rw [map_add]
  exact Nat.add_le_add (hP' x hx) (hQ' y hy)

theorem OrdIs.add {P Q : MvPolynomial σ ℕ} {a b : ℕ} (hP : OrdIs P a) (hQ : OrdIs Q b) :
    OrdIs (P + Q) (min a b) := by
  classical
  refine ⟨?_, fun u hu => ?_⟩
  · rcases le_total a b with h | h
    · obtain ⟨s, hs, hsd⟩ := hP.1
      exact ⟨s, mem_support_add_left hs, by rw [hsd, min_eq_left h]⟩
    · obtain ⟨s, hs, hsd⟩ := hQ.1
      exact ⟨s, mem_support_add_right hs, by rw [hsd, min_eq_right h]⟩
  · rcases Finset.mem_union.1 (support_add hu) with h | h
    · exact (min_le_left _ _).trans (hP.2 u h)
    · exact (min_le_right _ _).trans (hQ.2 u h)

theorem OrdIs.pow {P : MvPolynomial σ ℕ} {a : ℕ} (hP : OrdIs P a) :
    ∀ k : ℕ, OrdIs (P ^ k) (k * a)
  | 0 => by simpa using OrdIs.one
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (OrdIs.pow hP k).mul hP

theorem DegIs.X (i : σ) : DegIs (X i : MvPolynomial σ ℕ) 1 := by
  refine ⟨⟨Finsupp.single i 1, by simp [support_X], by simp⟩, ?_⟩
  intro s hs
  rw [support_X, Finset.mem_singleton] at hs
  simp [hs]

theorem DegIs.one : DegIs (1 : MvPolynomial σ ℕ) 0 := by
  classical
  refine ⟨⟨0, by rw [mem_support_iff, coeff_zero_one]; norm_num, by simp⟩, fun s hs => ?_⟩
  have : s = 0 := by
    by_contra h
    rw [mem_support_iff, coeff_one, if_neg (Ne.symm h)] at hs
    exact hs rfl
  simp [this]

theorem DegIs.mul {P Q : MvPolynomial σ ℕ} {a b : ℕ} (hP : DegIs P a) (hQ : DegIs Q b) :
    DegIs (P * Q) (a + b) := by
  classical
  obtain ⟨⟨s, hs, rfl⟩, hP'⟩ := hP
  obtain ⟨⟨t, ht, rfl⟩, hQ'⟩ := hQ
  refine ⟨⟨s + t, mem_support_mul hs ht, map_add _ _ _⟩, fun u hu => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul P Q hu)
  rw [map_add]
  exact Nat.add_le_add (hP' x hx) (hQ' y hy)

theorem DegIs.pow {P : MvPolynomial σ ℕ} {a : ℕ} (hP : DegIs P a) :
    ∀ k : ℕ, DegIs (P ^ k) (k * a)
  | 0 => by simpa using DegIs.one
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (DegIs.pow hP k).mul hP

end Bookkeeping

section Transport

variable {σ : Type*}

theorem polyIter_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : σ → MvPolynomial σ R) :
    ∀ k i, polyIter (fun j => map φ (f j)) k i = map φ (polyIter f k i)
  | 0, i => by simp [polyIter]
  | k + 1, i => by
    have hfun : (fun j => map φ (polyIter f k j)) = polyIter (fun j => map φ (f j)) k :=
      funext fun j => (polyIter_map φ f k j).symm
    simp only [polyIter, polyComp]
    rw [map_bind₁, hfun]

theorem polyIter_one {R : Type*} [CommSemiring R] (f : σ → MvPolynomial σ R) :
    polyIter f 1 = f := by
  funext i
  simp [polyIter, polyComp, bind₁_X_left]

theorem support_natCast (P : MvPolynomial σ ℕ) :
    (map (Nat.castRingHom ℂ) P).support = P.support :=
  support_map_of_injective P fun a b h => by simpa using h

theorem OrdIs.natCast {P : MvPolynomial σ ℕ} {d : ℕ} (h : OrdIs P d) :
    OrdIs (map (Nat.castRingHom ℂ) P) d := by
  unfold OrdIs
  rw [support_natCast]
  exact h

theorem DegIs.natCast {P : MvPolynomial σ ℕ} {d : ℕ} (h : DegIs P d) :
    DegIs (map (Nat.castRingHom ℂ) P) d := by
  unfold DegIs
  rw [support_natCast]
  exact h

end Transport

/-! ## Determinants of the evaluated Jacobians -/

/-- A `3 × 3` block `B` followed by the scalar `c` on the remaining diagonal. -/
def blockMat (B : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if h : (i : ℕ) < 3 ∧ (j : ℕ) < 3 then B ⟨i, h.1⟩ ⟨j, h.2⟩
    else if (i : ℕ) = j then c else 0

theorem det_blockMat (B : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) :
    ∀ e : ℕ, (blockMat B c (e + 3)).det = c ^ e * B.det
  | 0 => by
    rw [pow_zero, one_mul]
    congr 1
    ext i j
    simp [blockMat]
  | e + 1 => by
    rw [show e + 1 + 3 = e + 3 + 1 from rfl, Matrix.det_succ_column _ (Fin.last _),
      Finset.sum_eq_single (Fin.last _)]
    · have hsub : (blockMat B c (e + 3 + 1)).submatrix (Fin.last (e + 3)).succAbove
          (Fin.last (e + 3)).succAbove = blockMat B c (e + 3) := by
        ext i j
        simp [blockMat]
      rw [hsub, det_blockMat B c e]
      have hc : blockMat B c (e + 3 + 1) (Fin.last _) (Fin.last _) = c := by
        simp [blockMat]
      rw [hc, ← two_mul, pow_mul]
      simp
      ring
    · intro i _ hi
      have hv : (i : ℕ) ≠ e + 3 := fun h => hi (Fin.ext h)
      simp [blockMat, hv]
    · simp

/-! ## Two-term recurrences with irrational rotation -/

/-- An integer sequence with `d₀ = 0`, `d₁ = -1`, `d_{k+2} = p d_{k+1} - 2 d_k` (`p = ±1`) is
`-K (√2)^k sin(kθ)` with `cos θ = p√2/4`. -/
theorem closed_form (p : ℤ) (hp : p = 1 ∨ p = -1) (d : ℕ → ℤ) (h0 : d 0 = 0) (h1 : d 1 = -1)
    (hrec : ∀ k, d (k + 2) = p * d (k + 1) - 2 * d k) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ,
      |(d k : ℝ)| = K * √2 ^ k * |sin (k * arccos ((p : ℝ) * √2 / 4))| := by
  set θ := arccos ((p : ℝ) * √2 / 4)
  have hp2 : ((p : ℝ)) ^ 2 = 1 := by rcases hp with rfl | rfl <;> norm_num
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : ((p : ℝ) * √2 / 4) ^ 2 = 1 / 8 := by
    rw [div_pow, mul_pow, hp2, hs2]; norm_num
  have hcos : cos θ = (p : ℝ) * √2 / 4 :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hσ : 0 < sin θ := by
    rw [Real.sin_arccos, hx]; positivity
  set y : ℕ → ℝ := fun k => √2 ^ k * sin (k * θ)
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hy : ∀ k, y (k + 2) = p * y (k + 1) - 2 * y k := by
    intro k
    simp only [y]
    have e1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [e1, e2, sin_add, sin_sub, hcos]
    set A := ((k + 1 : ℕ) : ℝ) * θ
    linear_combination (√2 ^ k * √2 * sin A * p / 4 + √2 ^ k * cos A * sin θ) * h22
  have hσ2 : 0 < √2 * sin θ := by positivity
  set K := 1 / (√2 * sin θ)
  have key : ∀ k, (d k : ℝ) = -K * y k ∧ (d (k + 1) : ℝ) = -K * y (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [y, h0], ?_⟩
      simp only [y, h1, K]
      field_simp
      simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have := hrec k
      have hc : (d (k + 2) : ℝ) = p * d (k + 1) - 2 * d k := by exact_mod_cast this
      rw [hc, ih.1, ih.2, hy k]
      ring
  refine ⟨K, by positivity, fun k => ?_⟩
  rw [(key k).1]
  simp only [y]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < K),
    abs_of_pos (by positivity : (0 : ℝ) < √2 ^ k)]
  ring

theorem odd_of_rec (p : ℤ) (hp : Odd p) (d : ℕ → ℤ) (h1 : d 1 = -1)
    (hrec : ∀ k, d (k + 2) = p * d (k + 1) - 2 * d k) : ∀ k, Odd (d (k + 1))
  | 0 => by rw [h1]; exact ⟨-1, by norm_num⟩
  | k + 1 => by
    rw [hrec]
    exact (hp.mul (odd_of_rec p hp d h1 hrec k)).sub_even (even_two_mul _)

/-- Under the hypotheses of `closed_form`, `sin(nθ) ≠ 0` for every `n ≥ 1`. -/
theorem sin_ne_zero_of_rec (p : ℤ) (hp : p = 1 ∨ p = -1) (d : ℕ → ℤ) (h0 : d 0 = 0)
    (h1 : d 1 = -1) (hrec : ∀ k, d (k + 2) = p * d (k + 1) - 2 * d k) (n : ℕ) (hn : 1 ≤ n) :
    sin (n * arccos ((p : ℝ) * √2 / 4)) ≠ 0 := by
  intro hsin
  obtain ⟨K, hK, hd⟩ := closed_form p hp d h0 h1 hrec
  have hpo : Odd p := by rcases hp with rfl | rfl <;> decide
  obtain ⟨j, hj⟩ := odd_of_rec p hpo d h1 hrec (n - 1)
  rw [show n - 1 + 1 = n by omega] at hj
  have h := hd n
  rw [hsin, abs_zero, mul_zero, abs_eq_zero] at h
  have : d n = 0 := by exact_mod_cast h
  omega

theorem irrational_of_sin_ne_zero (θ : ℝ) (h : ∀ n : ℕ, 1 ≤ n → sin (n * θ) ≠ 0) :
    Irrational (θ / π) := by
  rintro ⟨r, hr⟩
  apply h r.den r.den_pos
  have hθ : θ = r * π := by rw [hr]; field_simp
  have hnum : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    have := Rat.mul_den_eq_num r
    rw [mul_comm] at this
    exact_mod_cast this
  rw [hθ, ← mul_assoc, hnum]
  exact sin_int_mul_pi _

theorem sin_ne_zero_of_irrational (θ : ℝ) (h : Irrational (θ / π)) (n : ℕ) (hn : 1 ≤ n) :
    sin (n * θ) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  apply h
  refine ⟨(k : ℚ) / n, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [div_eq_div_iff hn0 pi_ne_zero]
  linarith

/-! ## The non-recurrence criterion -/

/-- `|sin(kα + φ)|`, kept opaque so that casts do not rewrite it. -/
noncomputable def absSinSeq (α φ : ℝ) (k : ℕ) : ℝ := |sin (k * α + φ)|

theorem abs_sub_floor_mul_lt (u h : ℝ) (hh : h ≠ 0) (hu : 0 ≤ u / h) :
    |u - ⌊u / h⌋₊ * h| < |h| := by
  have h1 := Nat.floor_le hu
  have h2 := Nat.lt_floor_add_one (u / h)
  have : u - ⌊u / h⌋₊ * h = (u / h - ⌊u / h⌋₊) * h := by field_simp
  rw [this, abs_mul, abs_of_nonneg (by linarith)]
  have := abs_pos.2 hh
  nlinarith

/-- The forward orbit `{mα + φ : m ≥ M}` is dense modulo `π`. -/
theorem dense_orbit (α φ : ℝ) (hα : ∀ n : ℕ, 1 ≤ n → sin (n * α) ≠ 0) (M : ℕ) :
    Dense {x : ℝ | ∃ m : ℕ, M ≤ m ∧ ∃ K : ℤ, x = m * α + φ + K * π} := by
  rw [Metric.dense_iff]
  intro t ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (π / ε)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := (div_pos pi_pos hε).trans hn
    exact_mod_cast this
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (α / π) hn0
  obtain ⟨kN, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  set h := (kN : ℝ) * α - j * π with hh_def
  have hhπ : h = π * ((kN : ℤ) * (α / π) - j) := by
    simp only [h]; push_cast; field_simp
  have hεn : π / (n + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith [pi_pos]
  have hhε : |h| < ε := by
    rw [hhπ, abs_mul, abs_of_pos pi_pos]
    calc π * |((kN : ℤ) : ℝ) * (α / π) - j| ≤ π * (1 / (n + 1)) :=
          mul_le_mul_of_nonneg_left hjk pi_pos.le
      _ = π / (n + 1) := by ring
      _ < ε := hεn
  have hh0 : h ≠ 0 := by
    intro h0
    have hk1 : 1 ≤ kN := by exact_mod_cast hk0
    apply hα kN hk1
    have : (kN : ℝ) * α = j * π := by simp only [h] at h0; linarith
    rw [this]
    exact sin_int_mul_pi _
  set s := (M : ℝ) * α + φ
  obtain ⟨K, hK⟩ : ∃ K : ℤ, 0 ≤ (t - s - K * π) / h := by
    rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · refine ⟨⌈(t - s) / π⌉, div_nonneg_of_nonpos ?_ hneg.le⟩
      have := Int.le_ceil ((t - s) / π)
      rw [div_le_iff₀ pi_pos] at this
      linarith
    · refine ⟨⌊(t - s) / π⌋, div_nonneg ?_ hpos.le⟩
      have := Int.floor_le ((t - s) / π)
      rw [le_div_iff₀ pi_pos] at this
      linarith
  set u := t - s - K * π
  set N := ⌊u / h⌋₊
  refine ⟨s + N * h + K * π, ?_, M + N * kN, by omega, K - N * j, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have := abs_sub_floor_mul_lt u h hh0 hK
    rw [show s + N * h + K * π - t = -(u - N * h) by simp only [u]; ring, abs_neg]
    linarith
  · simp only [s, h]
    push_cast
    ring

/-- No nontrivial relation `∑ₛ wₛ |sin((m + ℓₛ)α + φ)| = 0` (for all large `m`) exists when the
largest shift occurs once with nonzero weight and `α/π` is irrational. -/
theorem no_abs_sin_relation {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) (ℓ : ι → ℕ) (s₀ : ι)
    (hs₀ : s₀ ∈ S) (hw : w s₀ ≠ 0) (hℓ : ∀ s ∈ S, s ≠ s₀ → ℓ s < ℓ s₀) (α φ : ℝ)
    (hα : ∀ n : ℕ, 1 ≤ n → sin (n * α) ≠ 0) (M : ℕ)
    (h : ∀ m : ℕ, M ≤ m → ∑ s ∈ S, w s * absSinSeq α φ (m + ℓ s) = 0) : False := by
  set F : ℝ → ℝ := fun t => ∑ s ∈ S, w s * |sin (t + ℓ s * α)|
  have hFc : Continuous F := by fun_prop
  have hF0 : F = fun _ => 0 := by
    refine Continuous.ext_on (dense_orbit α φ hα M) hFc continuous_const ?_
    rintro x ⟨m, hm, K, rfl⟩
    simp only [F]
    rw [← h m hm]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [absSinSeq, show (m : ℝ) * α + φ + K * π + ℓ s * α =
      ((m + ℓ s : ℕ) : ℝ) * α + φ + K * π by push_cast; ring, sin_add_int_mul_pi, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  set L := ℓ s₀
  set t₀ : ℝ := -(L * α)
  have hsplit : ∀ t, w s₀ * |sin (t + L * α)| =
      -∑ s ∈ S.erase s₀, w s * |sin (t + ℓ s * α)| := by
    intro t
    have := congrFun hF0 t
    simp only [F] at this
    rw [← Finset.add_sum_erase S _ hs₀] at this
    linarith
  have hG : DifferentiableAt ℝ (fun t => ∑ s ∈ S.erase s₀, w s * |sin (t + ℓ s * α)|) t₀ := by
    refine DifferentiableAt.fun_sum fun s hs => ?_
    obtain ⟨hne, hsS⟩ := Finset.mem_erase.1 hs
    have hlt := hℓ s hsS hne
    refine DifferentiableAt.const_mul (DifferentiableAt.abs ?_ ?_) _
    · exact (differentiableAt_id.add_const _).sin
    · have : t₀ + ℓ s * α = -(((L - ℓ s : ℕ) : ℝ) * α) := by
        simp only [t₀]; rw [Nat.cast_sub hlt.le]; ring
      rw [this, sin_neg, neg_ne_zero]
      exact hα _ (by omega)
  have hD : DifferentiableAt ℝ (fun t => |sin (t + L * α)|) t₀ := by
    have : (fun t => |sin (t + L * α)|) =
        fun t => (w s₀)⁻¹ * -∑ s ∈ S.erase s₀, w s * |sin (t + ℓ s * α)| := by
      funext t
      rw [← hsplit t]
      field_simp
    rw [this]
    exact hG.neg.const_mul _
  have hD0 : DifferentiableAt ℝ (fun u => |sin u|) 0 := by
    have hshift : DifferentiableAt ℝ (fun u : ℝ => u - L * α) 0 :=
      differentiableAt_id.sub_const _
    have hpt : (fun u : ℝ => u - L * α) 0 = t₀ := by simp [t₀]
    rw [← hpt] at hD
    have hcomp : (fun u => |sin u|) = (fun t => |sin (t + L * α)|) ∘ (fun u => u - L * α) := by
      funext u
      simp
    rw [hcomp]
    exact hD.comp (0 : ℝ) hshift
  have hA : DifferentiableAt ℝ (fun u => |sin (arcsin u)|) 0 := by
    have harc : DifferentiableAt ℝ arcsin 0 :=
      Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩
    rw [← arcsin_zero] at hD0
    exact hD0.comp (0 : ℝ) harc
  have hEq : (fun u => |sin (arcsin u)|) =ᶠ[nhds 0] (abs : ℝ → ℝ) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with u hu
    rw [sin_arcsin hu.1.le hu.2.le]
  exact not_differentiableAt_abs_zero (hA.congr_of_eventuallyEq hEq.symm)

/-- If `a = u + c·K·λᵐ·|sin(mα + φ)|` eventually, with `u` annihilated by a monic recurrence of
order `D`, `c ≠ 0` and `α/π` irrational, then `a` is not eventually linearly recurrent. -/
theorem not_elr_of_decomp (a u : ℕ → ℂ) (D : ℕ) (β : ℕ → ℂ) (hβ : β D = 1)
    (hu : ∀ m, ∑ j ∈ range (D + 1), β j * u (m + j) = 0) (c : ℂ) (hc : c ≠ 0)
    (K lam α φ : ℝ) (hK : 0 < K) (hlam : 0 < lam) (hα : ∀ n : ℕ, 1 ≤ n → sin (n * α) ≠ 0)
    (M : ℕ) (ha : ∀ m, M ≤ m → a m = u m + c * ((K * lam ^ m * absSinSeq α φ m : ℝ) : ℂ)) :
    ¬ EventuallyLinearRecurrent a := by
  rintro ⟨d, -, γ, k₀, hrec⟩
  set A' : ℕ → ℂ := fun i => if h : i < d then γ ⟨i, h⟩ else 1
  have hA'd : A' d = 1 := by simp [A']
  have hrec' : ∀ m, k₀ ≤ m → ∑ i ∈ range (d + 1), A' i * a (m + i) = 0 := by
    intro m hm
    rw [Finset.sum_range_succ, hA'd, one_mul, ← hrec m hm, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => A' i * a (m + i)) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A', i.isLt]
  set x := absSinSeq α φ
  have hrel : ∀ m, max k₀ M ≤ m →
      ∑ p ∈ range (d + 1) ×ˢ range (D + 1),
        ((A' p.1 * β p.2).re * lam ^ (p.1 + p.2)) * x (m + (p.1 + p.2)) = 0 := by
    intro m hm
    have e1 : ∑ i ∈ range (d + 1), ∑ j ∈ range (D + 1), A' i * β j * a (m + (i + j)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hrec' (m + j) (by omega)
      calc _ = β j * ∑ i ∈ range (d + 1), A' i * a (m + j + i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show m + (i + j) = m + j + i by ring]
            ring
        _ = 0 := by rw [this, mul_zero]
    have e2 : ∑ i ∈ range (d + 1), ∑ j ∈ range (D + 1), A' i * β j * u (m + (i + j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      calc _ = A' i * ∑ j ∈ range (D + 1), β j * u (m + i + j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show m + (i + j) = m + i + j by ring]
            ring
        _ = 0 := by rw [hu (m + i), mul_zero]
    have hne : (c * K * lam ^ m : ℂ) ≠ 0 := by
      have : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      have : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
      positivity
    have h2 : (c * K * lam ^ m : ℂ) * ∑ p ∈ range (d + 1) ×ˢ range (D + 1),
        A' p.1 * β p.2 * ((lam ^ (p.1 + p.2) * x (m + (p.1 + p.2)) : ℝ) : ℂ) = 0 := by
      rw [← sub_eq_zero.2 (e1.trans e2.symm), ← Finset.sum_sub_distrib, Finset.sum_product,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha (m + (i + j)) (by omega)]
      push_cast
      ring
    have h3 := congrArg Complex.re ((mul_eq_zero.1 h2).resolve_left hne)
    rw [Complex.re_sum, Complex.zero_re] at h3
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h3
    rw [Complex.re_mul_ofReal]
    ring
  refine no_abs_sin_relation (range (d + 1) ×ˢ range (D + 1))
    (fun p => (A' p.1 * β p.2).re * lam ^ (p.1 + p.2)) (fun p => p.1 + p.2) (d, D)
    (by simp) ?_ ?_ α φ hα (max k₀ M) hrel
  · simp only [hA'd, hβ, one_mul, Complex.one_re]
    positivity
  · rintro ⟨i, j⟩ hp hne
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [ne_eq, Prod.mk.injEq] at hne
    omega

/-- Lemma 2: `R ρ^k |sin(kθ + ψ)|` along `k = q m + r₀` is not eventually linearly recurrent when
`θ/π` is irrational. -/
theorem abs_sin_not_linearRecurrent (θ ψ ρ R : ℝ) (hθ : Irrational (θ / π)) (hρ : 0 < ρ)
    (hR : 0 < R) (q r₀ : ℕ) (hq : 1 ≤ q) :
    ¬ EventuallyLinearRecurrent
      (fun m => ((R * ρ ^ (q * m + r₀) * |sin ((q * m + r₀ : ℕ) * θ + ψ)| : ℝ) : ℂ)) := by
  refine not_elr_of_decomp _ (fun _ => 0) 0 (fun _ => 1) rfl (fun m => by simp) 1 one_ne_zero
    (R * ρ ^ r₀) (ρ ^ q) (q * θ) (r₀ * θ + ψ) (by positivity) (by positivity) ?_ 0 ?_
  · intro n hn
    have := sin_ne_zero_of_irrational θ hθ (n * q) (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by omega)))
    rwa [Nat.cast_mul, mul_assoc] at this
  · intro m _
    simp only [absSinSeq, zero_add, one_mul]
    congr 1
    rw [pow_add, pow_mul]
    push_cast
    ring_nf

/-! ## The exponent matrices and their row sums -/

/-- Exponent matrix of `f₀`. -/
def A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; 2, 1, 0; 0, 4, 1]

/-- Exponent block of `g`. -/
def B : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 0; 0, 2, 2; 1, 0, 1]

/-- Row sums `r k = A^k 𝟙`. -/
def r : ℕ → Fin 3 → ℕ
  | 0 => fun _ => 1
  | k + 1 => ![r k 1 + r k 2, 2 * r k 0 + r k 1, 4 * r k 1 + r k 2]

/-- Row sums `s k = B^k 𝟙`. -/
def s : ℕ → Fin 3 → ℕ
  | 0 => fun _ => 1
  | k + 1 => ![s k 0 + 2 * s k 1, 2 * s k 1 + 2 * s k 2, s k 0 + s k 2]

@[simp] theorem r_zero (i : Fin 3) : r 0 i = 1 := rfl
theorem r_succ0 (k : ℕ) : r (k + 1) 0 = r k 1 + r k 2 := rfl
theorem r_succ1 (k : ℕ) : r (k + 1) 1 = 2 * r k 0 + r k 1 := rfl
theorem r_succ2 (k : ℕ) : r (k + 1) 2 = 4 * r k 1 + r k 2 := rfl
@[simp] theorem s_zero (i : Fin 3) : s 0 i = 1 := rfl
theorem s_succ0 (k : ℕ) : s (k + 1) 0 = s k 0 + 2 * s k 1 := rfl
theorem s_succ1 (k : ℕ) : s (k + 1) 1 = 2 * s k 1 + 2 * s k 2 := rfl
theorem s_succ2 (k : ℕ) : s (k + 1) 2 = s k 0 + s k 2 := rfl

theorem r_eq_mulVec (k : ℕ) : (fun i => (r k i : ℤ)) = (A ^ k) *ᵥ (fun _ => 1) := by
  induction k with
  | zero => ext i; simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    ext i
    fin_cases i <;> simp [A, r_succ0, r_succ1, r_succ2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

theorem s_eq_mulVec (k : ℕ) : (fun i => (s k i : ℤ)) = (B ^ k) *ᵥ (fun _ => 1) := by
  induction k with
  | zero => ext i; simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    ext i
    fin_cases i <;> simp [B, s_succ0, s_succ1, s_succ2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- Cayley–Hamilton for `M^q`: row sums along `k = q m + r₀` satisfy a monic recurrence. -/
theorem progression_annihilator (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) (q r₀ : ℕ) :
    ∃ β : ℕ → ℤ, β 3 = 1 ∧
      ∀ m i, ∑ j ∈ range 4, β j * ((M ^ (q * (m + j) + r₀)) *ᵥ v) i = 0 := by
  set N := M ^ q
  refine ⟨fun j => N.charpoly.coeff j, ?_, fun m i => ?_⟩
  · have := (Matrix.charpoly_monic N).coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  · have h := Matrix.aeval_self_charpoly N
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    have h2 := congrArg (fun X => ((X * (N ^ m * M ^ r₀)) *ᵥ v) i) h
    simp only [Finset.sum_mul, Matrix.sum_mulVec, Finset.sum_apply, Matrix.zero_mul,
      Matrix.zero_mulVec, Pi.zero_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : M ^ (q * (m + j) + r₀) = N ^ j * (N ^ m * M ^ r₀) := by
      simp only [N, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hp, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

theorem r_inv (k : ℕ) : 1 ≤ r k 0 ∧ 1 ≤ r k 1 ∧ 1 ≤ r k 2 ∧ r k 0 ≤ r k 2 ∧
    r k 1 + r k 2 ≤ 6 * r k 0 ∧ 2 * r k 0 ≤ 5 * r k 1 ∧ 4 * r k 1 ≤ 5 * r k 2 := by
  induction k with
  | zero => simp
  | succ k ih => simp only [r_succ0, r_succ1, r_succ2]; omega

theorem r_left_eigen (k : ℕ) : 2 * r k 0 + 3 * r k 1 + r k 2 = 6 * 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [r_succ0, r_succ1, r_succ2, pow_succ]; linarith

theorem min_r_le_four_pow (k : ℕ) : min (r k 0) (r k 1) ≤ 4 ^ k := by
  rcases k with _ | k
  · simp
  have hk : ∀ j : ℕ, 6 * 3 ^ (j + 1) ≤ 5 * 4 ^ (j + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ 3, pow_succ 4]
      have : 0 ≤ 4 ^ (j + 1) := Nat.zero_le _
      linarith
  have := r_left_eigen (k + 1)
  have := hk k
  omega

theorem s_inv (k : ℕ) : 1 ≤ s k 0 ∧ 1 ≤ s k 1 ∧ 1 ≤ s k 2 ∧ s k 2 ≤ s k 0 ∧ s k 2 ≤ s k 1 ∧
    s k 0 ≤ 2 * s k 1 + s k 2 := by
  induction k with
  | zero => simp
  | succ k ih => simp only [s_succ0, s_succ1, s_succ2]; omega

/-- `d_A = r₁ - r₂` satisfies `d(k+2) = -d(k+1) - 2 d(k)`. -/
def dA (k : ℕ) : ℤ := (r k 0 : ℤ) - r k 1

/-- `d_B = s₁ - s₂` satisfies `d(k+2) = d(k+1) - 2 d(k)`. -/
def dB (k : ℕ) : ℤ := (s k 0 : ℤ) - s k 1

theorem dA_rec (k : ℕ) : dA (k + 2) = -1 * dA (k + 1) - 2 * dA k := by
  simp only [dA, r_succ0, r_succ1, r_succ2]
  push_cast
  ring

theorem dB_rec (k : ℕ) : dB (k + 2) = 1 * dB (k + 1) - 2 * dB k := by
  simp only [dB, s_succ0, s_succ1, s_succ2]
  push_cast
  ring

/-- The rotation angle `θ_A = arccos(-√2/4)` of the subdominant eigenvalues of `A`. -/
noncomputable def θA : ℝ := arccos (((-1 : ℤ) : ℝ) * √2 / 4)

/-- The rotation angle `θ_B = arccos(√2/4)` of the subdominant eigenvalues of `B`. -/
noncomputable def θB : ℝ := arccos (((1 : ℤ) : ℝ) * √2 / 4)

theorem sin_θA_ne (n : ℕ) (hn : 1 ≤ n) : sin (n * θA) ≠ 0 :=
  sin_ne_zero_of_rec (-1) (Or.inr rfl) dA (by simp [dA]) (by simp [dA, r_succ0, r_succ1])
    dA_rec n hn

theorem sin_θB_ne (n : ℕ) (hn : 1 ≤ n) : sin (n * θB) ≠ 0 :=
  sin_ne_zero_of_rec 1 (Or.inl rfl) dB (by simp [dB]) (by simp [dB, s_succ0, s_succ1])
    dB_rec n hn

theorem irrational_θA : Irrational (θA / π) := irrational_of_sin_ne_zero θA sin_θA_ne

theorem irrational_θB : Irrational (θB / π) := irrational_of_sin_ne_zero θB sin_θB_ne

/-! ## Spectral data -/

theorem charpoly_A :
    A.charpoly = (Polynomial.X - 3) * (Polynomial.X ^ 2 + Polynomial.X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [A]
  ring

theorem charpoly_B :
    B.charpoly = (Polynomial.X - 3) * (Polynomial.X ^ 2 - Polynomial.X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [B]
  ring

theorem roots_modulus (p : ℝ) (hp : p ^ 2 = 1) (z : ℂ) (hz : z ^ 2 - p * z + 2 = 0) :
    ‖z‖ = √2 ∧ z.im ≠ 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [sq] at hre him
  have hy : z.im * (2 * z.re - p) = 0 := by linarith
  have hyne : z.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (2 * z.re - p)]
  refine ⟨?_, hyne⟩
  have hx : z.re = p / 2 := by
    have := (mul_eq_zero.1 hy).resolve_left hyne
    linarith
  rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  rw [hx] at hre ⊢
  linear_combination -hre

/-- `A` has the simple dominant eigenvalue `3`; its other eigenvalues are non-real of modulus
`√2 < 3`. -/
theorem spectrum_A :
    A.charpoly = (Polynomial.X - 3) * (Polynomial.X ^ 2 + Polynomial.X + 2) ∧
      (∀ z : ℂ, z ^ 2 + z + 2 = 0 → ‖z‖ = √2 ∧ z.im ≠ 0) ∧ √2 < 3 := by
  refine ⟨charpoly_A, fun z hz => roots_modulus (-1) (by norm_num) z (by push_cast; linear_combination hz),
    ?_⟩
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `B` has the simple dominant eigenvalue `3`; its other eigenvalues are non-real of modulus
`√2 < 3`. -/
theorem spectrum_B :
    B.charpoly = (Polynomial.X - 3) * (Polynomial.X ^ 2 - Polynomial.X + 2) ∧
      (∀ z : ℂ, z ^ 2 - z + 2 = 0 → ‖z‖ = √2 ∧ z.im ≠ 0) ∧ √2 < 3 := by
  refine ⟨charpoly_B, fun z hz => roots_modulus 1 (by norm_num) z (by push_cast; linear_combination hz),
    spectrum_A.2.2⟩

/-! ## The maps -/

section Maps

variable (R : Type*) [CommSemiring R] (e : ℕ)

/-- Coordinate `z₁`. -/
def v0 : Fin (e + 3) := ⟨0, by omega⟩
/-- Coordinate `z₂`. -/
def v1 : Fin (e + 3) := ⟨1, by omega⟩
/-- Coordinate `z₃`. -/
def v2 : Fin (e + 3) := ⟨2, by omega⟩

/-- The monomial germ `f₀(z) = (z₂z₃, z₁²z₂, z₂⁴z₃, z₄⁴, …, zₙ⁴)`. -/
noncomputable def f0 : Fin (e + 3) → MvPolynomial (Fin (e + 3)) R := fun i =>
  if (i : ℕ) = 0 then X (v1 e) * X (v2 e)
  else if (i : ℕ) = 1 then X (v0 e) ^ 2 * X (v1 e)
  else if (i : ℕ) = 2 then X (v1 e) ^ 4 * X (v2 e)
  else X i ^ 4

/-- The finite germ `f(z) = (z₂z₃ + z₁⁶, z₁²z₂ + z₂⁶, z₂⁴z₃ + z₃⁶, z₄⁴, …, zₙ⁴)`. -/
noncomputable def fFin : Fin (e + 3) → MvPolynomial (Fin (e + 3)) R := fun i =>
  if (i : ℕ) = 0 then X (v1 e) * X (v2 e) + X (v0 e) ^ 6
  else if (i : ℕ) = 1 then X (v0 e) ^ 2 * X (v1 e) + X (v1 e) ^ 6
  else if (i : ℕ) = 2 then X (v1 e) ^ 4 * X (v2 e) + X (v2 e) ^ 6
  else X i ^ 4

/-- The monomial map `g(z) = (z₁z₂², z₂²z₃², z₁z₃, z₄, …, zₙ)`. -/
noncomputable def g : Fin (e + 3) → MvPolynomial (Fin (e + 3)) R := fun i =>
  if (i : ℕ) = 0 then X (v0 e) * X (v1 e) ^ 2
  else if (i : ℕ) = 1 then X (v1 e) ^ 2 * X (v2 e) ^ 2
  else if (i : ℕ) = 2 then X (v0 e) * X (v2 e)
  else X i

end Maps

@[simp] theorem v0_val (e : ℕ) : (v0 e : ℕ) = 0 := rfl
@[simp] theorem v1_val (e : ℕ) : (v1 e : ℕ) = 1 := rfl
@[simp] theorem v2_val (e : ℕ) : (v2 e : ℕ) = 2 := rfl

theorem f0_natCast (e : ℕ) : (fun i => map (Nat.castRingHom ℂ) (f0 ℕ e i)) = f0 ℂ e := by
  funext i
  simp only [f0]
  split_ifs <;> simp

theorem fFin_natCast (e : ℕ) : (fun i => map (Nat.castRingHom ℂ) (fFin ℕ e i)) = fFin ℂ e := by
  funext i
  simp only [fFin]
  split_ifs <;> simp

theorem g_natCast (e : ℕ) : (fun i => map (Nat.castRingHom ℂ) (g ℕ e i)) = g ℂ e := by
  funext i
  simp only [g]
  split_ifs <;> simp

/-! ## Orders of the iterates -/

/-- Predicted order of the `i`-th component of the `k`-th iterate of `f₀` (and of `f`). -/
def ordVal (e k : ℕ) (i : Fin (e + 3)) : ℕ :=
  if (i : ℕ) = 0 then r k 0 else if (i : ℕ) = 1 then r k 1 else if (i : ℕ) = 2 then r k 2
  else 4 ^ k

@[simp] theorem ordVal_v0 (e k : ℕ) : ordVal e k (v0 e) = r k 0 := by simp [ordVal]
@[simp] theorem ordVal_v1 (e k : ℕ) : ordVal e k (v1 e) = r k 1 := by simp [ordVal]
@[simp] theorem ordVal_v2 (e k : ℕ) : ordVal e k (v2 e) = r k 2 := by simp [ordVal]

theorem f0_iter_ordIs (e : ℕ) : ∀ k i, OrdIs (polyIter (f0 ℕ e) k i) (ordVal e k i)
  | 0, i => by
    simp only [polyIter, ordVal]
    split_ifs <;> simpa using OrdIs.X i
  | k + 1, i => by
    have ih := f0_iter_ordIs e k
    simp only [polyIter, polyComp, f0]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0]
      simp only [map_mul, bind₁_X_right]
      have := (ih (v1 e)).mul (ih (v2 e))
      simpa [ordVal, h0, r_succ0] using this
    by_cases h1 : (i : ℕ) = 1
    · rw [if_neg h0, if_pos h1]
      simp only [map_mul, map_pow, bind₁_X_right]
      have := ((ih (v0 e)).pow 2).mul (ih (v1 e))
      simpa [ordVal, h1, r_succ1] using this
    by_cases h2 : (i : ℕ) = 2
    · rw [if_neg h0, if_neg h1, if_pos h2]
      simp only [map_mul, map_pow, bind₁_X_right]
      have := ((ih (v1 e)).pow 4).mul (ih (v2 e))
      simpa [ordVal, h2, r_succ2] using this
    · rw [if_neg h0, if_neg h1, if_neg h2]
      simp only [map_pow, bind₁_X_right]
      have := (ih i).pow 4
      simpa [ordVal, h0, h1, h2, pow_succ, mul_comm] using this

theorem fFin_iter_ordIs (e : ℕ) : ∀ k i, OrdIs (polyIter (fFin ℕ e) k i) (ordVal e k i)
  | 0, i => by
    simp only [polyIter, ordVal]
    split_ifs <;> simpa using OrdIs.X i
  | k + 1, i => by
    have ih := fFin_iter_ordIs e k
    have hr := r_inv k
    simp only [polyIter, polyComp, fFin]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0]
      simp only [map_add, map_mul, map_pow, bind₁_X_right]
      have := ((ih (v1 e)).mul (ih (v2 e))).add ((ih (v0 e)).pow 6)
      simp only [ordVal_v0, ordVal_v1, ordVal_v2] at this
      rw [min_eq_left (by omega)] at this
      simpa [ordVal, h0, r_succ0] using this
    by_cases h1 : (i : ℕ) = 1
    · rw [if_neg h0, if_pos h1]
      simp only [map_add, map_mul, map_pow, bind₁_X_right]
      have := (((ih (v0 e)).pow 2).mul (ih (v1 e))).add ((ih (v1 e)).pow 6)
      simp only [ordVal_v0, ordVal_v1] at this
      rw [min_eq_left (by omega)] at this
      simpa [ordVal, h1, r_succ1] using this
    by_cases h2 : (i : ℕ) = 2
    · rw [if_neg h0, if_neg h1, if_pos h2]
      simp only [map_add, map_mul, map_pow, bind₁_X_right]
      have := (((ih (v1 e)).pow 4).mul (ih (v2 e))).add ((ih (v2 e)).pow 6)
      simp only [ordVal_v1, ordVal_v2] at this
      rw [min_eq_left (by omega)] at this
      simpa [ordVal, h2, r_succ2] using this
    · rw [if_neg h0, if_neg h1, if_neg h2]
      simp only [map_pow, bind₁_X_right]
      have := (ih i).pow 4
      simpa [ordVal, h0, h1, h2, pow_succ, mul_comm] using this

theorem order_of_ordVal (e k : ℕ) (f : Fin (e + 3) → MvPolynomial (Fin (e + 3)) ℂ)
    (hf : ∀ i, OrdIs (f i) (ordVal e k i)) : order f = min (r k 0) (r k 1) := by
  refine order_eq_of f (ordVal e k) hf _ ?_ ?_
  · rcases le_total (r k 0) (r k 1) with h | h
    · exact ⟨v0 e, by simp [min_eq_left h]⟩
    · exact ⟨v1 e, by simp [min_eq_right h]⟩
  · intro i
    have hr := r_inv k
    have h4 := min_r_le_four_pow k
    simp only [ordVal]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans hr.2.2.2.1
    · exact h4

/-- `c(f₀^k) = min(r₁(k), r₂(k))` for every `k`. -/
theorem f0_order_iter (e k : ℕ) : order (polyIter (f0 ℂ e) k) = min (r k 0) (r k 1) := by
  refine order_of_ordVal e k _ fun i => ?_
  rw [← f0_natCast, polyIter_map]
  exact (f0_iter_ordIs e k i).natCast

/-- `c(f^k) = min(r₁(k), r₂(k))` for every `k`. -/
theorem fFin_order_iter (e k : ℕ) : order (polyIter (fFin ℂ e) k) = min (r k 0) (r k 1) := by
  refine order_of_ordVal e k _ fun i => ?_
  rw [← fFin_natCast, polyIter_map]
  exact (fFin_iter_ordIs e k i).natCast

theorem fFin_order_eq_f0 (e k : ℕ) :
    order (polyIter (fFin ℂ e) k) = order (polyIter (f0 ℂ e) k) := by
  rw [fFin_order_iter, f0_order_iter]

theorem min_r_ge_two (k : ℕ) (hk : 1 ≤ k) : 2 ≤ min (r k 0) (r k 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := r_inv k
  rw [r_succ0, r_succ1]
  omega

/-! ## Projective degrees of the iterates of `g` -/

/-- Predicted degree of the `i`-th component of `g^k`. -/
def degVal (e k : ℕ) (i : Fin (e + 3)) : ℕ :=
  if (i : ℕ) = 0 then s k 0 else if (i : ℕ) = 1 then s k 1 else if (i : ℕ) = 2 then s k 2 else 1

@[simp] theorem degVal_v0 (e k : ℕ) : degVal e k (v0 e) = s k 0 := by simp [degVal]
@[simp] theorem degVal_v1 (e k : ℕ) : degVal e k (v1 e) = s k 1 := by simp [degVal]
@[simp] theorem degVal_v2 (e k : ℕ) : degVal e k (v2 e) = s k 2 := by simp [degVal]

theorem g_iter_degIs (e : ℕ) : ∀ k i, DegIs (polyIter (g ℕ e) k i) (degVal e k i)
  | 0, i => by
    simp only [polyIter, degVal]
    split_ifs <;> simpa using DegIs.X i
  | k + 1, i => by
    have ih := g_iter_degIs e k
    simp only [polyIter, polyComp, g]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0]
      simp only [map_mul, map_pow, bind₁_X_right]
      have := (ih (v0 e)).mul ((ih (v1 e)).pow 2)
      simpa [degVal, h0, s_succ0, mul_comm] using this
    by_cases h1 : (i : ℕ) = 1
    · rw [if_neg h0, if_pos h1]
      simp only [map_mul, map_pow, bind₁_X_right]
      have := ((ih (v1 e)).pow 2).mul ((ih (v2 e)).pow 2)
      simpa [degVal, h1, s_succ1] using this
    by_cases h2 : (i : ℕ) = 2
    · rw [if_neg h0, if_neg h1, if_pos h2]
      simp only [map_mul, bind₁_X_right]
      have := (ih (v0 e)).mul (ih (v2 e))
      simpa [degVal, h2, s_succ2] using this
    · rw [if_neg h0, if_neg h1, if_neg h2]
      simp only [bind₁_X_right]
      simpa [degVal, h0, h1, h2] using ih i

/-- `deg(g^k) = max(s₁(k), s₂(k))` for every `k`. -/
theorem g_projDegree_iter (e k : ℕ) : projDegree (polyIter (g ℂ e) k) = max (s k 0) (s k 1) := by
  refine projDegree_eq_of _ (degVal e k) (fun i => ?_) _ ?_ ?_
  · rw [← g_natCast, polyIter_map]
    exact (g_iter_degIs e k i).natCast
  · rcases le_total (s k 0) (s k 1) with h | h
    · exact ⟨v1 e, by simp [max_eq_right h]⟩
    · exact ⟨v0 e, by simp [max_eq_left h]⟩
  · intro i
    have hs := s_inv k
    simp only [degVal]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact hs.2.2.2.1.trans (le_max_left _ _)
    · exact hs.1.trans (le_max_left _ _)

/-! ## Non-recurrence of the order and degree sequences -/

theorem min_eq_half (x y : ℝ) : min x y = (x + y) / 2 - |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

theorem max_eq_half (x y : ℝ) : max x y = (x + y) / 2 + |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- A sequence `t k = min/max(x k, y k)` along `k = q m + r₀`, with `x, y` row sums of an integer
matrix and `|x - y| = K (√2)^k |sin(kθ)|`, is not eventually linearly recurrent. -/
theorem not_elr_rowsums (Mx : Matrix (Fin 3) (Fin 3) ℤ) (x : ℕ → Fin 3 → ℕ)
    (hx : ∀ k, (fun i => (x k i : ℤ)) = (Mx ^ k) *ᵥ (fun _ => 1)) (θ K : ℝ) (hK : 0 < K)
    (hθ : ∀ n : ℕ, 1 ≤ n → sin (n * θ) ≠ 0)
    (hd : ∀ k, |((x k 0 : ℝ) - x k 1)| = K * √2 ^ k * |sin (k * θ)|)
    (c : ℝ) (hc : c ≠ 0) (t : ℕ → ℕ) (q r₀ : ℕ) (hq : 1 ≤ q)
    (ht : ∀ k, 1 ≤ k → (t k : ℝ) = ((x k 0 : ℝ) + x k 1) / 2 + c * |((x k 0 : ℝ) - x k 1)|) :
    ¬ EventuallyLinearRecurrent (fun m => (t (q * m + r₀) : ℂ)) := by
  obtain ⟨β, hβ, hann⟩ := progression_annihilator Mx (fun _ => 1) q r₀
  refine not_elr_of_decomp _ (fun m => (((x (q * m + r₀) 0 : ℝ) + x (q * m + r₀) 1) / 2 : ℝ))
    3 (fun j => (β j : ℂ)) (by simp [hβ]) ?_ c (by exact_mod_cast hc) (K * √2 ^ r₀) (√2 ^ q) (q * θ) (r₀ * θ)
    (by positivity) (by positivity) ?_ 1 ?_
  · intro m
    have h0 := hann m 0
    have h1 := hann m 1
    have hx0 : ∀ j, ((Mx ^ (q * (m + j) + r₀)) *ᵥ fun _ => 1) 0 = x (q * (m + j) + r₀) 0 := by
      intro j; rw [← hx]
    have hx1 : ∀ j, ((Mx ^ (q * (m + j) + r₀)) *ᵥ fun _ => 1) 1 = x (q * (m + j) + r₀) 1 := by
      intro j; rw [← hx]
    simp only [hx0, hx1] at h0 h1
    have h01 : ∑ j ∈ range 4, (β j : ℂ) * (((x (q * (m + j) + r₀) 0 : ℂ) +
        x (q * (m + j) + r₀) 1)) = 0 := by
      have := congrArg (fun z : ℤ => (z : ℂ)) (congrArg₂ (· + ·) h0 h1)
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
        add_zero] at this
      rw [← this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    calc _ = (∑ j ∈ range 4, (β j : ℂ) * (((x (q * (m + j) + r₀) 0 : ℂ) +
        x (q * (m + j) + r₀) 1))) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring
      _ = 0 := by rw [h01, zero_div]
  · intro n hn
    have := hθ (n * q) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    rwa [Nat.cast_mul, mul_assoc] at this
  · intro m hm
    have hk : 1 ≤ q * m + r₀ := by nlinarith
    have hR := ht _ hk
    rw [hd] at hR
    have hsin : K * √2 ^ (q * m + r₀) * |sin (((q * m + r₀ : ℕ) : ℝ) * θ)| =
        K * √2 ^ r₀ * (√2 ^ q) ^ m * absSinSeq (q * θ) (r₀ * θ) m := by
      rw [absSinSeq, pow_add, pow_mul]
      push_cast
      ring_nf
    rw [hsin] at hR
    have hcast : ((t (q * m + r₀) : ℕ) : ℂ) = (((t (q * m + r₀) : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hcast, hR]
    push_cast
    ring

/-- Theorem 1 (sequence part): the orders `c(f₀^k)` along any progression `k = q m + r₀` satisfy
no eventual linear recurrence over `ℂ`. -/
theorem f0_not_linearRecurrent (e q r₀ : ℕ) (hq : 1 ≤ q) :
    ¬ EventuallyLinearRecurrent (fun m => (order (polyIter (f0 ℂ e) (q * m + r₀)) : ℂ)) := by
  obtain ⟨K, hK, hd⟩ := closed_form (-1) (Or.inr rfl) dA (by simp [dA])
    (by simp [dA, r_succ0, r_succ1]) dA_rec
  refine not_elr_rowsums A r r_eq_mulVec θA K hK sin_θA_ne (fun k => ?_) (-1 / 2)
    (by norm_num) (fun k => order (polyIter (f0 ℂ e) k)) q r₀ hq (fun k _ => ?_)
  · have := hd k
    simp only [dA, Int.cast_sub, Int.cast_natCast] at this
    exact this
  · rw [f0_order_iter, Nat.cast_min, min_eq_half]
    ring

/-- Theorem 2 (sequence part): the same for the finite germ `f`. -/
theorem fFin_not_linearRecurrent (e q r₀ : ℕ) (hq : 1 ≤ q) :
    ¬ EventuallyLinearRecurrent (fun m => (order (polyIter (fFin ℂ e) (q * m + r₀)) : ℂ)) := by
  simp only [fFin_order_eq_f0]
  exact f0_not_linearRecurrent e q r₀ hq

/-- Theorem 3 (sequence part): the projective degrees `deg(g^k)` along any progression satisfy no
eventual linear recurrence over `ℂ`. -/
theorem g_not_linearRecurrent (e q r₀ : ℕ) (hq : 1 ≤ q) :
    ¬ EventuallyLinearRecurrent
      (fun m => (projDegree (polyIter (g ℂ e) (q * m + r₀)) : ℂ)) := by
  obtain ⟨K, hK, hd⟩ := closed_form 1 (Or.inl rfl) dB (by simp [dB])
    (by simp [dB, s_succ0, s_succ1]) dB_rec
  refine not_elr_rowsums B s s_eq_mulVec θB K hK sin_θB_ne (fun k => ?_) (1 / 2)
    (by norm_num) (fun k => projDegree (polyIter (g ℂ e) k)) q r₀ hq (fun k _ => ?_)
  · have := hd k
    simp only [dB, Int.cast_sub, Int.cast_natCast] at this
    exact this
  · rw [g_projDegree_iter, Nat.cast_max, max_eq_half]
    ring

/-! ## Superattraction, dominance, finiteness -/

theorem f0_superattracting (e : ℕ) : IsSuperattracting (f0 ℂ e) := by
  have := f0_order_iter e 1
  rw [polyIter_one] at this
  unfold IsSuperattracting
  rw [this]
  exact min_r_ge_two 1 le_rfl

theorem fFin_superattracting (e : ℕ) : IsSuperattracting (fFin ℂ e) := by
  have := fFin_order_iter e 1
  rw [polyIter_one] at this
  unfold IsSuperattracting
  rw [this]
  exact min_r_ge_two 1 le_rfl

/-- Evaluated Jacobians are block matrices. -/
theorem jacobian_eval_eq {e : ℕ} (f : Fin (e + 3) → MvPolynomial (Fin (e + 3)) ℂ)
    (Bm : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ)
    (h : ∀ i j, eval (fun _ => 1) (pderiv j (f i)) = blockMat Bm c (e + 3) i j) :
    IsDominant f ∨ (blockMat Bm c (e + 3)).det = 0 := by
  by_cases hd : (jacobian f).det = 0
  · right
    have := congrArg (eval (fun _ => (1 : ℂ))) hd
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [jacobian, h]
  · exact Or.inl hd

theorem dominant_of_block {e : ℕ} (f : Fin (e + 3) → MvPolynomial (Fin (e + 3)) ℂ)
    (Bm : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (hc : c ≠ 0) (hB : Bm.det ≠ 0)
    (h : ∀ i j, eval (fun _ => 1) (pderiv j (f i)) = blockMat Bm c (e + 3) i j) :
    IsDominant f := by
  rcases jacobian_eval_eq f Bm c h with h' | h'
  · exact h'
  · rw [det_blockMat] at h'
    exact absurd h' (mul_ne_zero (pow_ne_zero _ hc) hB)

theorem f0_dominant (e : ℕ) : IsDominant (f0 ℂ e) := by
  refine dominant_of_block _ !![0, 1, 1; 2, 1, 0; 0, 4, 1] 4 (by norm_num)
    (by simp [Matrix.det_fin_three]; norm_num) fun i j => ?_
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have h3 : ∀ a : ℕ, ¬ (a + 1 + 1 + 1 < 3) := fun a => by omega
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    simp [f0, blockMat, v0, v1, v2, Pi.single_apply, Derivation.leibniz,
      Derivation.leibniz_pow, h3, apply_ite (eval fun _ : Fin (e + 3) => (1 : ℂ))]

theorem fFin_dominant (e : ℕ) : IsDominant (fFin ℂ e) := by
  refine dominant_of_block _ !![6, 1, 1; 2, 7, 0; 0, 4, 7] 4 (by norm_num)
    (by simp [Matrix.det_fin_three]; norm_num) fun i j => ?_
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have h3 : ∀ a : ℕ, ¬ (a + 1 + 1 + 1 < 3) := fun a => by omega
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    simp [fFin, blockMat, v0, v1, v2, Pi.single_apply, Derivation.leibniz,
      Derivation.leibniz_pow, h3, apply_ite (eval fun _ : Fin (e + 3) => (1 : ℂ))] <;>
    norm_num

theorem g_dominant (e : ℕ) : IsDominant (g ℂ e) := by
  refine dominant_of_block _ !![1, 2, 0; 0, 2, 2; 1, 0, 1] 1 one_ne_zero
    (by simp [Matrix.det_fin_three]; norm_num) fun i j => ?_
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    simp [g, blockMat, v0, v1, v2, Pi.single_apply, Derivation.leibniz,
      Derivation.leibniz_pow]

theorem fFin_finite (e : ℕ) : IsFiniteGerm (fFin ℂ e) := by
  refine ⟨fun i => ?_, fun z hz h => ?_⟩
  · simp only [fFin]
    split_ifs <;> simp
  have h0 := h (v0 e)
  have h1 := h (v1 e)
  have h2 := h (v2 e)
  simp [fFin] at h0 h1 h2
  set a := z (v0 e)
  set b := z (v1 e)
  set c := z (v2 e)
  have key : a = 0 ∧ b = 0 ∧ c = 0 := by
    by_cases hb : b = 0
    · rw [hb] at h0 h2
      simp at h0 h2
      exact ⟨h0, hb, h2⟩
    · exfalso
      have ha2 : a ^ 2 = -b ^ 5 := by
        have : b * (a ^ 2 + b ^ 5) = 0 := by linear_combination h1
        have := (mul_eq_zero.1 this).resolve_left hb
        linear_combination this
      have hc : c = b ^ 14 := by
        have : b * (c - b ^ 14) = 0 := by
          linear_combination h0 - (a ^ 4 - a ^ 2 * b ^ 5 + b ^ 10) * ha2
        have := (mul_eq_zero.1 this).resolve_left hb
        linear_combination this
      have h66 : b ^ 66 = -1 := by
        have : b ^ 18 * (b ^ 66 + 1) = 0 := by rw [hc] at h2; linear_combination h2
        have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hb)
        linear_combination this
      have hn := congrArg norm h66
      rw [norm_pow, norm_neg, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)]
        at hn
      exact (hz (v1 e)).ne hn
  funext i
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | i
  · exact key.1
  · exact key.2.1
  · exact key.2.2
  · have := h ⟨i + 3, hi⟩
    simpa [fFin] using this

/-! ## Main theorems -/

/-- **Theorem 1.** For every `n ≥ 3` there is a superattracting dominant monomial germ
`f ∈ End(ℂⁿ, O)` with `c(f^k) ≥ 2` for `k ≥ 1` whose order sequence, along every arithmetic
progression, satisfies no eventual linear recurrence over `ℂ`. -/
theorem abate_OP6_monomial (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, ∃ t, f i = monomial t 1) ∧
      IsSuperattracting f ∧ IsDominant f ∧ (∀ k, 1 ≤ k → 2 ≤ order (polyIter f k)) ∧
      ∀ q r₀ : ℕ, 1 ≤ q →
        ¬ EventuallyLinearRecurrent (fun m => (order (polyIter f (q * m + r₀)) : ℂ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 3 := ⟨n - 3, by omega⟩
  refine ⟨f0 ℂ e, fun i => ?_, f0_superattracting e, f0_dominant e,
    fun k hk => by rw [f0_order_iter]; exact min_r_ge_two k hk,
    fun q r₀ hq => f0_not_linearRecurrent e q r₀ hq⟩
  simp only [f0]
  split_ifs
  · exact ⟨Finsupp.single (v1 e) 1 + Finsupp.single (v2 e) 1, by simp [X, monomial_mul]⟩
  · exact ⟨Finsupp.single (v0 e) 2 + Finsupp.single (v1 e) 1,
      by simp [X, monomial_mul, monomial_pow]⟩
  · exact ⟨Finsupp.single (v1 e) 4 + Finsupp.single (v2 e) 1,
      by simp [X, monomial_mul, monomial_pow]⟩
  · exact ⟨Finsupp.single i 4, by simp [X, monomial_pow]⟩

/-- **Theorem 2.** For every `n ≥ 3` there is a finite superattracting dominant polynomial germ
`f ∈ End(ℂⁿ, O)` with `c(f^k) ≥ 2` for `k ≥ 1` whose order sequence, along every arithmetic
progression, satisfies no eventual linear recurrence over `ℂ`. -/
theorem abate_OP6_disproved (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : Fin n → MvPolynomial (Fin n) ℂ, IsSuperattracting f ∧ IsDominant f ∧
      IsFiniteGerm f ∧ (∀ k, 1 ≤ k → 2 ≤ order (polyIter f k)) ∧
      ∀ q r₀ : ℕ, 1 ≤ q →
        ¬ EventuallyLinearRecurrent (fun m => (order (polyIter f (q * m + r₀)) : ℂ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 3 := ⟨n - 3, by omega⟩
  exact ⟨fFin ℂ e, fFin_superattracting e, fFin_dominant e, fFin_finite e,
    fun k hk => by rw [fFin_order_iter]; exact min_r_ge_two k hk,
    fun q r₀ hq => fFin_not_linearRecurrent e q r₀ hq⟩

/-- **Theorem 3.** For every `n ≥ 3` the dominant monomial map `g`, whose exponent block `B` has
the simple dominant eigenvalue `3` and two non-real eigenvalues of modulus `√2`, has projective
degrees satisfying, along every arithmetic progression, no eventual linear recurrence over `ℂ`. -/
theorem favre_wulcan_refuted (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ i : Fin n, ∃ t : Fin n →₀ ℕ, f i = monomial t 1 ∧
        ∀ j : Fin n, (t j : ℂ) = blockMat (B.map (Int.castRingHom ℂ)) 1 n i j) ∧
      IsDominant f ∧
      (B.charpoly = (Polynomial.X - 3) * (Polynomial.X ^ 2 - Polynomial.X + 2) ∧
        (∀ z : ℂ, z ^ 2 - z + 2 = 0 → ‖z‖ = √2 ∧ z.im ≠ 0) ∧ √2 < 3) ∧
      ∀ q r₀ : ℕ, 1 ≤ q →
        ¬ EventuallyLinearRecurrent (fun m => (projDegree (polyIter f (q * m + r₀)) : ℂ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 3 := ⟨n - 3, by omega⟩
  refine ⟨g ℂ e, fun i => ?_, g_dominant e, spectrum_B,
    fun q r₀ hq => g_not_linearRecurrent e q r₀ hq⟩
  simp only [g]
  split_ifs with h0 h1 h2
  · refine ⟨Finsupp.single (v0 e) 1 + Finsupp.single (v1 e) 2,
      by simp [X, monomial_mul, monomial_pow], fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    rcases j with _ | _ | _ | j <;>
      simp [blockMat, B, v0, v1, h0, Fin.ext_iff]
  · refine ⟨Finsupp.single (v1 e) 2 + Finsupp.single (v2 e) 2,
      by simp [X, monomial_mul, monomial_pow], fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    rcases j with _ | _ | _ | j <;>
      simp [blockMat, B, v1, v2, h1, Fin.ext_iff]
  · refine ⟨Finsupp.single (v0 e) 1 + Finsupp.single (v2 e) 1,
      by simp [X, monomial_mul], fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    rcases j with _ | _ | _ | j <;>
      simp [blockMat, B, v0, v2, h2, Fin.ext_iff]
  · refine ⟨Finsupp.single i 1, by simp [X], fun j => ?_⟩
    have hi3 : ¬ (i : ℕ) < 3 := by omega
    by_cases hij : i = j
    · subst hij
      simp [blockMat, hi3]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [blockMat, hi3, hij, hne]

end AbateNonRecurrentAttractionRate
