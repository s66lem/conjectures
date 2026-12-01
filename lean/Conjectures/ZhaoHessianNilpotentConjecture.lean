import Mathlib

/-!
# Zhao's Conjecture 6.4 on Hessian nilpotent power series

W. Zhao, *Some properties of and open problems on Hessian nilpotent polynomials*,
Ann. Polon. Math. 93 (2008), Conjecture 6.4 (= Conjecture 4.3 of *Hessian nilpotent polynomials and
the Jacobian conjecture*, Trans. Amer. Math. Soc. 359 (2007)): if `P ∈ ℂ[[z_1,...,z_n]]` has order
at least `2` and `Δ^m (P^m) = 0` for all large `m`, then the Hessian matrix of `P` is nilpotent.

## What is proved here

* `not_zhaoConjecture_fin`: the conjecture fails in `ℂ[[z_1,...,z_n]]` for every `n ≥ 4`.
* `zhaoP_counterexample`: for distinct indices `a, b`, a finite set `T` of `2r` further indices
  (`r ≥ 1`) and `d ≥ 2`, the series `P = (v + q e)^d` with `u = z_a + i z_b`, `v = z_a - i z_b`,
  `q = Σ_{j ∈ T} z_j^2`, `e = (1 + u)⁻¹` has order exactly `d`, satisfies `Δ^s (P^m) = 0` for all
  `m` and all `s > r`, satisfies `Δ^m (P^m) ≠ 0` for `1 ≤ m ≤ r`, and is not Hessian nilpotent
  (its Hessian has trace `Δ P ≠ 0`).
* `lap_iterate_invE_phiR`: the closed form
  `Δ^j (e^k φ^t) = (Π_{i<j} (2|T| - 4(k+i))) · t!/(t-j)! · e^(k+j) φ^(t-j)`, from the one-step
  identity `lap_invE_pow_mul_phiR_pow`, `Δ (e^k φ^t) = (2|T| - 4k) t e^(k+1) φ^(t-1)`.
* `zhaoConjecture_fin_one`: the conjecture holds in one variable.
* `pow_card_eq_zero_of_sq_mul_charpolyRev_eq_one`: the last step of the polynomial case. Over an
  integral domain `S`, if `h(t)^2 · det(1 - tA) = 1` for a polynomial `h ∈ S[t]`, then
  `A^n = 0`.

## Scope

Not formalized here (proved in `paper.tex`, checked in `verify.py`): the polynomial case in every
dimension (the commutation lemma for `Λ_C` and a linear form, the generating-function identity
`Σ_m t^m Λ_C^m (q_A^m) / (2^m (m!)^2) = det(1 - tCA)^(-1/2)`, and the Taylor-shift degree argument
that makes this generating function a polynomial; only its final algebraic step is formalized);
the two-variable power-series case (integral closure and the Newton polygon reduction).
The three-variable power-series case is not settled.
-/

namespace ZhaoHessianNilpotentConjecture

open MvPowerSeries

noncomputable section

/-! ## Differential operators on `ℂ[[z_i : i ∈ σ]]` -/

section Operators

variable {σ : Type*} [Fintype σ]

/-- The formal Laplacian `Δ f = Σ_i ∂_i ∂_i f`. -/
def lap (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  ∑ i, pderiv ℂ i (pderiv ℂ i f)

/-- The gradient pairing `⟨∇f, ∇g⟩ = Σ_i ∂_i f · ∂_i g`. -/
def gr (f g : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  ∑ i, pderiv ℂ i f * pderiv ℂ i g

/-- The Hessian matrix `(∂_i ∂_j f)_{i,j}`. -/
def hes (f : MvPowerSeries σ ℂ) : Matrix σ σ (MvPowerSeries σ ℂ) :=
  Matrix.of fun i j => pderiv ℂ i (pderiv ℂ j f)

/-- `f` is Hessian nilpotent. -/
def IsHN [DecidableEq σ] (f : MvPowerSeries σ ℂ) : Prop :=
  IsNilpotent (hes f)

/-- Zhao's Conjecture 6.4 in the variables indexed by `σ`. -/
def ZhaoConjecture (σ : Type*) [Fintype σ] [DecidableEq σ] : Prop :=
  ∀ P : MvPowerSeries σ ℂ, 2 ≤ P.order →
    (∃ M : ℕ, ∀ m : ℕ, M ≤ m → lap^[m] (P ^ m) = 0) → IsHN P

theorem trace_hes (f : MvPowerSeries σ ℂ) : (hes f).trace = lap f :=
  rfl

theorem gr_comm (f g : MvPowerSeries σ ℂ) : gr f g = gr g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gr_add_left (f g h : MvPowerSeries σ ℂ) : gr (f + g) h = gr f h + gr g h := by
  unfold gr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, add_mul]

theorem gr_sub_left (f g h : MvPowerSeries σ ℂ) : gr (f - g) h = gr f h - gr g h := by
  unfold gr
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]

theorem gr_neg_left (f h : MvPowerSeries σ ℂ) : gr (-f) h = -gr f h := by
  unfold gr
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_neg, neg_mul]

theorem gr_mul_left (f g h : MvPowerSeries σ ℂ) :
    gr (f * g) h = f * gr g h + g * gr f h := by
  unfold gr
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem gr_add_right (f g h : MvPowerSeries σ ℂ) : gr h (f + g) = gr h f + gr h g := by
  rw [gr_comm h (f + g), gr_add_left, gr_comm f h, gr_comm g h]

theorem gr_mul_right (f g h : MvPowerSeries σ ℂ) :
    gr h (f * g) = f * gr h g + g * gr h f := by
  rw [gr_comm h (f * g), gr_mul_left, gr_comm g h, gr_comm f h]

theorem gr_zero_right (h : MvPowerSeries σ ℂ) : gr h 0 = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [map_zero, mul_zero]

/-- If `∂_i f = g ∂_i w` for every `i`, then `⟨∇f, ∇h⟩ = g ⟨∇w, ∇h⟩`. -/
theorem gr_of_pderiv {f g w : MvPowerSeries σ ℂ}
    (hf : ∀ i, pderiv ℂ i f = g * pderiv ℂ i w) (h : MvPowerSeries σ ℂ) :
    gr f h = g * gr w h := by
  unfold gr
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hf i, mul_assoc]

theorem gr_pow_left (f h : MvPowerSeries σ ℂ) (k : ℕ) :
    gr (f ^ k) h = (k : MvPowerSeries σ ℂ) * f ^ (k - 1) * gr f h :=
  gr_of_pderiv (fun _ => pderiv_pow f k) h

theorem gr_pow_right (f h : MvPowerSeries σ ℂ) (k : ℕ) :
    gr h (f ^ k) = (k : MvPowerSeries σ ℂ) * f ^ (k - 1) * gr h f := by
  rw [gr_comm h, gr_pow_left, gr_comm f h]

theorem gr_C_left (c : ℂ) (h : MvPowerSeries σ ℂ) : gr (C c : MvPowerSeries σ ℂ) h = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [pderiv_C, zero_mul]

theorem gr_natCast_left (k : ℕ) (h : MvPowerSeries σ ℂ) :
    gr (k : MvPowerSeries σ ℂ) h = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Derivation.map_natCast, zero_mul]

theorem gr_X_left (j : σ) (h : MvPowerSeries σ ℂ) : gr (X j) h = pderiv ℂ j h := by
  unfold gr
  rw [Finset.sum_eq_single j
    (fun i _ hij => by rw [pderiv_X_of_ne (Ne.symm hij), zero_mul])
    (fun hj => absurd (Finset.mem_univ j) hj), pderiv_X_self, one_mul]

theorem lap_add (f g : MvPowerSeries σ ℂ) : lap (f + g) = lap f + lap g := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add]

theorem lap_sub (f g : MvPowerSeries σ ℂ) : lap (f - g) = lap f - lap g := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_sub, map_sub]

/-- The Leibniz rule `Δ (fg) = (Δ f) g + 2 ⟨∇f, ∇g⟩ + f Δ g`. -/
theorem lap_mul (f g : MvPowerSeries σ ℂ) :
    lap (f * g) = lap f * g + 2 * gr f g + f * lap g := by
  unfold lap gr
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

/-- If `∂_i f = g ∂_i w` for every `i`, then `Δ f = ⟨∇g, ∇w⟩ + g Δ w`. -/
theorem lap_of_pderiv {f g w : MvPowerSeries σ ℂ}
    (hf : ∀ i, pderiv ℂ i f = g * pderiv ℂ i w) : lap f = gr g w + g * lap w := by
  unfold lap gr
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf i, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- For an isotropic series (`⟨∇f, ∇f⟩ = 0`), `Δ (f^k) = k f^(k-1) Δ f`. -/
theorem lap_pow_of_gr_self {f : MvPowerSeries σ ℂ} (hf : gr f f = 0) (k : ℕ) :
    lap (f ^ k) = (k : MvPowerSeries σ ℂ) * f ^ (k - 1) * lap f := by
  rw [lap_of_pderiv (fun _ => pderiv_pow f k), gr_mul_left, gr_pow_left, hf, gr_natCast_left]
  ring

theorem lap_X (j : σ) : lap (X j : MvPowerSeries σ ℂ) = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rcases eq_or_ne j i with rfl | h
    · rw [pderiv_X_self, pderiv_one]
    · rw [pderiv_X_of_ne h, map_zero]

theorem lap_C (c : ℂ) : lap (C c : MvPowerSeries σ ℂ) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [pderiv_C, map_zero]

theorem lap_C_mul (c : ℂ) (f : MvPowerSeries σ ℂ) : lap (C c * f) = C c * lap f := by
  rw [lap_mul, lap_C, gr_C_left]
  ring

theorem lap_iterate_C_mul (c : ℂ) (j : ℕ) :
    ∀ f : MvPowerSeries σ ℂ, lap^[j] (C c * f) = C c * lap^[j] f := by
  induction j with
  | zero => intro f; rfl
  | succ j ih =>
    intro f
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, lap_C_mul, ih]

end Operators

/-! ## The counterexample -/

section Building

variable {σ : Type*}

/-- `u = z_a + i z_b`. -/
def isoU (a b : σ) : MvPowerSeries σ ℂ :=
  X a + C Complex.I * X b

/-- `v = z_a - i z_b`. -/
def isoV (a b : σ) : MvPowerSeries σ ℂ :=
  X a - C Complex.I * X b

/-- `q = Σ_{j ∈ T} z_j^2`. -/
def quadQ (T : Finset σ) : MvPowerSeries σ ℂ :=
  ∑ j ∈ T, X j ^ 2

/-- `e = (1 + u)⁻¹`. -/
def invE (a b : σ) : MvPowerSeries σ ℂ :=
  (1 + isoU a b)⁻¹

/-- `φ = v + q e`. -/
def phiR (a b : σ) (T : Finset σ) : MvPowerSeries σ ℂ :=
  isoV a b + quadQ T * invE a b

/-- The counterexample `P = φ^d`. -/
def zhaoP (a b : σ) (T : Finset σ) (d : ℕ) : MvPowerSeries σ ℂ :=
  phiR a b T ^ d

variable {a b : σ} {T : Finset σ}

theorem cI_mul_cI : (C Complex.I : MvPowerSeries σ ℂ) * C Complex.I = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

theorem pderiv_isoU_left (hab : a ≠ b) : pderiv ℂ a (isoU a b) = 1 := by
  simp [isoU, Derivation.leibniz, pderiv_X_of_ne hab.symm]

theorem pderiv_isoU_right (hab : a ≠ b) : pderiv ℂ b (isoU a b) = C Complex.I := by
  simp [isoU, Derivation.leibniz, pderiv_X_of_ne hab]

theorem pderiv_isoU_of_ne {i : σ} (hia : i ≠ a) (hib : i ≠ b) : pderiv ℂ i (isoU a b) = 0 := by
  simp [isoU, Derivation.leibniz, pderiv_X_of_ne hia.symm, pderiv_X_of_ne hib.symm]

theorem pderiv_isoV_left (hab : a ≠ b) : pderiv ℂ a (isoV a b) = 1 := by
  simp [isoV, Derivation.leibniz, pderiv_X_of_ne hab.symm]

theorem pderiv_isoV_right (hab : a ≠ b) : pderiv ℂ b (isoV a b) = -C Complex.I := by
  simp [isoV, Derivation.leibniz, pderiv_X_of_ne hab]

theorem pderiv_isoV_of_ne {i : σ} (hia : i ≠ a) (hib : i ≠ b) : pderiv ℂ i (isoV a b) = 0 := by
  simp [isoV, Derivation.leibniz, pderiv_X_of_ne hia.symm, pderiv_X_of_ne hib.symm]

theorem pderiv_quadQ [DecidableEq σ] (i : σ) :
    pderiv ℂ i (quadQ T) = if i ∈ T then 2 * X i else 0 := by
  rw [quadQ, map_sum]
  split_ifs with hi
  · rw [Finset.sum_eq_single i (fun j _ hji => by rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero])
      (fun h => absurd hi h), pderiv_pow, pderiv_X_self]
    norm_num
  · exact Finset.sum_eq_zero fun j hj => by
      rw [pderiv_pow, pderiv_X_of_ne (fun (h : j = i) => hi (h ▸ hj)), mul_zero]

theorem pderiv_quadQ_of_mem {i : σ} (hi : i ∈ T) : pderiv ℂ i (quadQ T) = 2 * X i := by
  classical
  rw [pderiv_quadQ, if_pos hi]

theorem pderiv_quadQ_of_not_mem {i : σ} (hi : i ∉ T) : pderiv ℂ i (quadQ T) = 0 := by
  classical
  rw [pderiv_quadQ, if_neg hi]

theorem constantCoeff_isoU : constantCoeff (isoU a b) = 0 := by
  simp [isoU]

theorem constantCoeff_isoV : constantCoeff (isoV a b) = 0 := by
  simp [isoV]

theorem constantCoeff_quadQ : constantCoeff (quadQ T) = 0 := by
  simp [quadQ]

theorem one_add_isoU_mul_invE : (1 + isoU a b) * invE a b = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp [constantCoeff_isoU])

theorem invE_ne_zero : invE a b ≠ 0 := fun h => by
  have := one_add_isoU_mul_invE (a := a) (b := b)
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem pderiv_invE (i : σ) : pderiv ℂ i (invE a b) = -invE a b ^ 2 * pderiv ℂ i (isoU a b) := by
  rw [invE, pderiv_inv', map_add, pderiv_one, zero_add]

theorem constantCoeff_phiR : constantCoeff (phiR a b T) = 0 := by
  simp [phiR, constantCoeff_isoV, constantCoeff_quadQ]

/-- `φ` has order `1`: its constant term vanishes and its `z_a`-coefficient is `1`. -/
theorem order_phiR (hab : a ≠ b) (haT : a ∉ T) : (phiR a b T).order = 1 := by
  have h1 : coeff (Finsupp.single a 1) (phiR a b T) = constantCoeff (pderiv ℂ a (phiR a b T)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  have hc : coeff (Finsupp.single a 1) (phiR a b T) = 1 := by
    rw [h1, phiR, map_add, Derivation.leibniz, pderiv_isoV_left hab, pderiv_quadQ_of_not_mem haT]
    simp [constantCoeff_quadQ]
  have key := (order_eq_nat (f := phiR a b T) (n := 1)).2
    ⟨⟨Finsupp.single a 1, by rw [hc]; exact one_ne_zero, Finsupp.degree_single a 1⟩,
      fun d hd => by
        rw [(Finsupp.degree_eq_zero_iff d).1 (by omega), coeff_zero_eq_constantCoeff_apply,
          constantCoeff_phiR]⟩
  simpa using key

theorem phiR_ne_zero (hab : a ≠ b) (haT : a ∉ T) : phiR a b T ≠ 0 := fun h => by
  have h1 := order_phiR hab haT
  rw [h, order_zero] at h1
  exact ENat.one_ne_top h1.symm

/-- In a power series ring over `ℂ`, `order (f^m) = m · order f`. -/
theorem order_pow_of_order_eq {τ : Type*} {f : MvPowerSeries τ ℂ} {N : ℕ} (hf : f.order = N)
    (m : ℕ) : (f ^ m).order = ((m * N : ℕ) : ℕ∞) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_mul, Nat.cast_zero]
    exact weightedOrder_one (fun _ => 1)
  | succ m ih => rw [pow_succ, order_mul, ih, hf, ← Nat.cast_add, add_mul, one_mul]

theorem order_zhaoP (hab : a ≠ b) (haT : a ∉ T) (d : ℕ) : (zhaoP a b T d).order = d := by
  rw [zhaoP, order_pow_of_order_eq (N := 1) (by rw [order_phiR hab haT, Nat.cast_one]), mul_one]

/-- The coefficient `(Π_{i<j} (2κ - 4(k+i))) · t!/(t-j)!` of `Δ^j (e^k φ^t)`, with `κ = |T|`. -/
def coef (κ : ℂ) (j k t : ℕ) : ℂ :=
  (∏ i ∈ Finset.range j, (2 * κ - 4 * ((k + i : ℕ) : ℂ))) * (t.descFactorial j : ℂ)

theorem coef_eq_zero (κ : ℂ) (r s t : ℕ) (hκ : κ = 2 * r) (hs : r < s) : coef κ s 0 t = 0 := by
  have h0 : 2 * κ - 4 * ((0 + r : ℕ) : ℂ) = 0 := by
    rw [hκ, zero_add]
    ring
  unfold coef
  rw [Finset.prod_eq_zero (f := fun i => 2 * κ - 4 * ((0 + i : ℕ) : ℂ))
    (Finset.mem_range.2 hs) h0, zero_mul]

theorem coef_ne_zero (κ : ℂ) (r d m : ℕ) (hκ : κ = 2 * r) (hmr : m ≤ r) (hdm : m ≤ d * m) :
    coef κ m 0 (d * m) ≠ 0 := by
  unfold coef
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    (Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hdm)))
  rw [Finset.mem_range] at hi
  intro h
  rw [hκ] at h
  push_cast at h
  have h' : (r : ℂ) = (i : ℂ) := by linear_combination h / 4
  exact absurd (Nat.cast_injective h') (by omega)

theorem natCast_mul_pow_pred {A : Type*} [CommSemiring A] (x : A) (k : ℕ) :
    (k : A) * (x ^ (k - 1) * x ^ 2) = (k : A) * x ^ (k + 1) := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

end Building

section Identities

variable {σ : Type*} [Fintype σ] {a b : σ} {T : Finset σ}

theorem gr_isoU_left (h : MvPowerSeries σ ℂ) :
    gr (isoU a b) h = pderiv ℂ a h + C Complex.I * pderiv ℂ b h := by
  rw [isoU, gr_add_left, gr_mul_left, gr_X_left, gr_X_left, gr_C_left]
  ring

theorem gr_isoV_left (h : MvPowerSeries σ ℂ) :
    gr (isoV a b) h = pderiv ℂ a h - C Complex.I * pderiv ℂ b h := by
  rw [isoV, gr_sub_left, gr_mul_left, gr_X_left, gr_X_left, gr_C_left]
  ring

theorem gr_UU (hab : a ≠ b) : gr (isoU a b) (isoU a b) = 0 := by
  rw [gr_isoU_left, pderiv_isoU_left hab, pderiv_isoU_right hab]
  linear_combination (cI_mul_cI : (C Complex.I : MvPowerSeries σ ℂ) * C Complex.I = -1)

theorem gr_UV (hab : a ≠ b) : gr (isoU a b) (isoV a b) = 2 := by
  rw [gr_isoU_left, pderiv_isoV_left hab, pderiv_isoV_right hab]
  linear_combination (-1 : MvPowerSeries σ ℂ) *
    (cI_mul_cI : (C Complex.I : MvPowerSeries σ ℂ) * C Complex.I = -1)

theorem gr_VV (hab : a ≠ b) : gr (isoV a b) (isoV a b) = 0 := by
  rw [gr_isoV_left, pderiv_isoV_left hab, pderiv_isoV_right hab]
  linear_combination (cI_mul_cI : (C Complex.I : MvPowerSeries σ ℂ) * C Complex.I = -1)

theorem gr_quadQ_left (h : MvPowerSeries σ ℂ) :
    gr (quadQ T) h = ∑ j ∈ T, 2 * X j * pderiv ℂ j h := by
  classical
  simp only [gr, pderiv_quadQ, ite_mul, zero_mul, Fintype.sum_ite_mem]

theorem gr_QU (haT : a ∉ T) (hbT : b ∉ T) : gr (quadQ T) (isoU a b) = 0 := by
  rw [gr_quadQ_left]
  exact Finset.sum_eq_zero fun j hj => by
    rw [pderiv_isoU_of_ne (fun (h : j = a) => haT (h ▸ hj)) (fun (h : j = b) => hbT (h ▸ hj)),
      mul_zero]

theorem gr_QV (haT : a ∉ T) (hbT : b ∉ T) : gr (quadQ T) (isoV a b) = 0 := by
  rw [gr_quadQ_left]
  exact Finset.sum_eq_zero fun j hj => by
    rw [pderiv_isoV_of_ne (fun (h : j = a) => haT (h ▸ hj)) (fun (h : j = b) => hbT (h ▸ hj)),
      mul_zero]

theorem gr_UQ (haT : a ∉ T) (hbT : b ∉ T) : gr (isoU a b) (quadQ T) = 0 := by
  rw [gr_comm, gr_QU haT hbT]

theorem gr_VQ (haT : a ∉ T) (hbT : b ∉ T) : gr (isoV a b) (quadQ T) = 0 := by
  rw [gr_comm, gr_QV haT hbT]

theorem gr_QQ : gr (quadQ T) (quadQ T : MvPowerSeries σ ℂ) = 4 * quadQ T := by
  rw [gr_quadQ_left]
  conv_rhs => rw [quadQ]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [pderiv_quadQ_of_mem hj]
    ring

theorem lap_isoU : lap (isoU a b : MvPowerSeries σ ℂ) = 0 := by
  rw [isoU, lap_add, lap_mul, lap_X, lap_X, lap_C, gr_C_left]
  ring

theorem lap_isoV : lap (isoV a b : MvPowerSeries σ ℂ) = 0 := by
  rw [isoV, lap_sub, lap_mul, lap_X, lap_X, lap_C, gr_C_left]
  ring

theorem lap_quadQ : lap (quadQ T : MvPowerSeries σ ℂ) = 2 * (T.card : MvPowerSeries σ ℂ) := by
  classical
  have h : ∀ i, pderiv ℂ i (pderiv ℂ i (quadQ T : MvPowerSeries σ ℂ)) =
      if i ∈ T then 2 else 0 := by
    intro i
    rw [pderiv_quadQ]
    split_ifs
    · rw [two_mul, map_add, pderiv_X_self, one_add_one_eq_two]
    · exact map_zero _
  rw [lap]
  simp only [h]
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem gr_invE_left (h : MvPowerSeries σ ℂ) :
    gr (invE a b) h = -invE a b ^ 2 * gr (isoU a b) h :=
  gr_of_pderiv pderiv_invE h

theorem gr_EU (hab : a ≠ b) : gr (invE a b) (isoU a b) = 0 := by
  rw [gr_invE_left, gr_UU hab, mul_zero]

theorem gr_UE (hab : a ≠ b) : gr (isoU a b) (invE a b) = 0 := by
  rw [gr_comm, gr_EU hab]

theorem gr_EV (hab : a ≠ b) : gr (invE a b) (isoV a b) = -invE a b ^ 2 * 2 := by
  rw [gr_invE_left, gr_UV hab]

theorem gr_VE (hab : a ≠ b) : gr (isoV a b) (invE a b) = -invE a b ^ 2 * 2 := by
  rw [gr_comm, gr_EV hab]

theorem gr_EQ (haT : a ∉ T) (hbT : b ∉ T) : gr (invE a b) (quadQ T) = 0 := by
  rw [gr_invE_left, gr_UQ haT hbT, mul_zero]

theorem gr_QE (haT : a ∉ T) (hbT : b ∉ T) : gr (quadQ T) (invE a b) = 0 := by
  rw [gr_comm, gr_EQ haT hbT]

theorem gr_EE (hab : a ≠ b) : gr (invE a b) (invE a b : MvPowerSeries σ ℂ) = 0 := by
  rw [gr_invE_left, gr_UE hab, mul_zero]

theorem lap_invE (hab : a ≠ b) : lap (invE a b : MvPowerSeries σ ℂ) = 0 := by
  rw [lap_of_pderiv pderiv_invE, gr_neg_left, gr_pow_left, gr_invE_left, gr_UU hab, lap_isoU]
  ring

/-- `⟨∇u, ∇φ⟩ = 2`. -/
theorem gr_U_phiR (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) :
    gr (isoU a b) (phiR a b T) = 2 := by
  rw [phiR, gr_add_right, gr_mul_right, gr_UV hab, gr_UE hab, gr_UQ haT hbT]
  ring

theorem gr_E_phiR (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) :
    gr (invE a b) (phiR a b T) = -invE a b ^ 2 * 2 := by
  rw [gr_invE_left, gr_U_phiR hab haT hbT]

/-- `φ` is isotropic: `⟨∇φ, ∇φ⟩ = 0`. -/
theorem gr_phiR_phiR (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) :
    gr (phiR a b T) (phiR a b T) = 0 := by
  simp only [phiR, gr_add_left, gr_add_right, gr_mul_left, gr_mul_right, gr_VV hab,
    gr_VQ haT hbT, gr_QV haT hbT, gr_VE hab, gr_EV hab, gr_QQ, gr_QE haT hbT, gr_EQ haT hbT,
    gr_EE hab]
  ring

/-- `Δ φ = 2 |T| e`. -/
theorem lap_phiR (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) :
    lap (phiR a b T) = 2 * (T.card : MvPowerSeries σ ℂ) * invE a b := by
  rw [phiR, lap_add, lap_mul, lap_isoV, lap_quadQ, lap_invE hab, gr_QE haT hbT]
  ring

theorem lap_invE_pow (hab : a ≠ b) (k : ℕ) : lap (invE a b ^ k : MvPowerSeries σ ℂ) = 0 := by
  rw [lap_pow_of_gr_self (gr_EE hab), lap_invE hab, mul_zero]

theorem lap_phiR_pow (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) (t : ℕ) :
    lap (phiR a b T ^ t) = (t : MvPowerSeries σ ℂ) * phiR a b T ^ (t - 1) *
      (2 * (T.card : MvPowerSeries σ ℂ) * invE a b) := by
  rw [lap_pow_of_gr_self (gr_phiR_phiR hab haT hbT), lap_phiR hab haT hbT]

/-- One step: `Δ (e^k φ^t) = (2|T| - 4k) t e^(k+1) φ^(t-1)`. -/
theorem lap_invE_pow_mul_phiR_pow (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) (k t : ℕ) :
    lap (invE a b ^ k * phiR a b T ^ t) =
      C ((2 * (T.card : ℂ) - 4 * (k : ℂ)) * (t : ℂ)) *
        (invE a b ^ (k + 1) * phiR a b T ^ (t - 1)) := by
  have H := natCast_mul_pow_pred (invE a b : MvPowerSeries σ ℂ) k
  rw [lap_mul, lap_invE_pow hab, lap_phiR_pow hab haT hbT, gr_pow_left, gr_pow_right,
    gr_E_phiR hab haT hbT]
  simp only [map_mul, map_sub, map_natCast, map_ofNat]
  linear_combination (-4 * (t : MvPowerSeries σ ℂ) * phiR a b T ^ (t - 1)) * H

/-- Closed form of `Δ^j (e^k φ^t)`. -/
theorem lap_iterate_invE_phiR (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) (j : ℕ) :
    ∀ k t : ℕ, lap^[j] (invE a b ^ k * phiR a b T ^ t) =
      C (coef (T.card : ℂ) j k t) * (invE a b ^ (k + j) * phiR a b T ^ (t - j)) := by
  induction j with
  | zero => intro k t; simp [coef]
  | succ j ih =>
    intro k t
    rw [Function.iterate_succ_apply, lap_invE_pow_mul_phiR_pow hab haT hbT, lap_iterate_C_mul,
      ih, ← mul_assoc, ← map_mul]
    rcases t with _ | t
    · simp [coef]
    · have hp : ∏ i ∈ Finset.range j, (2 * (T.card : ℂ) - 4 * ((k + (i + 1) : ℕ) : ℂ)) =
          ∏ i ∈ Finset.range j, (2 * (T.card : ℂ) - 4 * ((k + 1 + i : ℕ) : ℂ)) :=
        Finset.prod_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
      rw [show t + 1 - 1 - j = t + 1 - (j + 1) by omega, show k + 1 + j = k + (j + 1) by omega]
      congr 2
      simp only [coef, Finset.prod_range_succ', Nat.succ_descFactorial_succ, Nat.add_sub_cancel,
        hp]
      push_cast
      ring

theorem lap_iterate_zhaoP_pow (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) (d m s : ℕ) :
    lap^[s] (zhaoP a b T d ^ m) =
      C (coef (T.card : ℂ) s 0 (d * m)) * (invE a b ^ s * phiR a b T ^ (d * m - s)) := by
  have h : zhaoP a b T d ^ m = invE a b ^ 0 * phiR a b T ^ (d * m) := by
    rw [pow_zero, one_mul, zhaoP, ← pow_mul]
  rw [h, lap_iterate_invE_phiR hab haT hbT, zero_add]

/-- The counterexample: `P` has order `d`, `Δ^s (P^m) = 0` for all `m` and `s > r`,
`Δ^m (P^m) ≠ 0` for `1 ≤ m ≤ r`, `Δ P ≠ 0`, and `P` is not Hessian nilpotent. -/
theorem zhaoP_counterexample [DecidableEq σ] (hab : a ≠ b) (haT : a ∉ T) (hbT : b ∉ T) {r d : ℕ}
    (hT : T.card = 2 * r) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    (zhaoP a b T d).order = d ∧
    (∀ m s : ℕ, r < s → lap^[s] (zhaoP a b T d ^ m) = 0) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ r → lap^[m] (zhaoP a b T d ^ m) ≠ 0) ∧
    lap (zhaoP a b T d) ≠ 0 ∧ ¬ IsHN (zhaoP a b T d) := by
  have hκ : (T.card : ℂ) = 2 * r := by exact_mod_cast hT
  have hne : ∀ m : ℕ, 1 ≤ m → m ≤ r → lap^[m] (zhaoP a b T d ^ m) ≠ 0 := by
    intro m _ hmr
    rw [lap_iterate_zhaoP_pow hab haT hbT]
    refine mul_ne_zero (fun h => ?_)
      (mul_ne_zero (pow_ne_zero _ invE_ne_zero) (pow_ne_zero _ (phiR_ne_zero hab haT)))
    have h' := congrArg constantCoeff h
    rw [constantCoeff_C, map_zero] at h'
    exact coef_ne_zero _ r d m hκ hmr (by nlinarith) h'
  have hlap : lap (zhaoP a b T d) ≠ 0 := by
    have h1 := hne 1 le_rfl hr
    rwa [Function.iterate_one, pow_one] at h1
  refine ⟨order_zhaoP hab haT d, fun m s hs => ?_, hne, hlap, fun hN => ?_⟩
  · rw [lap_iterate_zhaoP_pow hab haT hbT, coef_eq_zero _ r s _ hκ hs, map_zero, zero_mul]
  · have hN' : IsNilpotent (hes (zhaoP a b T d)) := hN
    have htr := Matrix.isNilpotent_trace_of_isNilpotent hN'
    rw [trace_hes] at htr
    exact hlap htr.eq_zero

end Identities

/-- Zhao's Conjecture 6.4 is false in `ℂ[[z_1,...,z_n]]` for every `n ≥ 4`. -/
theorem not_zhaoConjecture_fin (n : ℕ) (hn : 4 ≤ n) : ¬ ZhaoConjecture (Fin n) := by
  intro hZ
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have haT : (⟨0, by omega⟩ : Fin n) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) := by
    simp
  have hbT : (⟨1, by omega⟩ : Fin n) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) := by
    simp
  have hT : ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)).card = 2 * 1 :=
    (Finset.card_pair (by simp)).trans rfl
  obtain ⟨hord, hvan, -, -, hHN⟩ := zhaoP_counterexample (d := 2) hab haT hbT hT le_rfl le_rfl
  exact hHN (hZ _ (by simp [hord]) ⟨2, fun m hm => hvan m m (by omega)⟩)

/-! ## One variable -/

section OneVariable

theorem lap_fin_one (g : MvPowerSeries (Fin 1) ℂ) : lap g = pderiv ℂ 0 (pderiv ℂ 0 g) := by
  rw [lap, Fin.sum_univ_one]

theorem order_pderiv_fin_one (g : MvPowerSeries (Fin 1) ℂ) (L : ℕ)
    (hg : g.order = ((L + 1 : ℕ) : ℕ∞)) : (pderiv ℂ 0 g).order = (L : ℕ∞) := by
  rw [order_eq_nat] at hg ⊢
  obtain ⟨⟨d, hd, hdeg⟩, hlow⟩ := hg
  have h0 : d 0 = L + 1 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at hdeg
    exact hdeg
  have hd' : d = Finsupp.single 0 (L + 1) :=
    Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h0, Finsupp.single_eq_same]
  refine ⟨⟨Finsupp.single 0 L, ?_, Finsupp.degree_single 0 L⟩, fun e he => ?_⟩
  · rw [coeff_pderiv, ← Finsupp.single_add, ← hd', Finsupp.single_eq_same]
    exact mul_ne_zero hd (Nat.cast_add_one_ne_zero L)
  · rw [coeff_pderiv,
      hlow (e + Finsupp.single 0 1) (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

theorem order_lap_iterate_fin_one (m : ℕ) : ∀ (g : MvPowerSeries (Fin 1) ℂ) (L : ℕ),
    g.order = ((L + 2 * m : ℕ) : ℕ∞) → (lap^[m] g).order = (L : ℕ∞) := by
  induction m with
  | zero => intro g L hg; simpa using hg
  | succ m ih =>
    intro g L hg
    rw [Function.iterate_succ_apply, lap_fin_one]
    refine ih _ L (order_pderiv_fin_one _ (L + 2 * m) (order_pderiv_fin_one g (L + 2 * m + 1) ?_))
    rw [hg, show L + 2 * (m + 1) = L + 2 * m + 1 + 1 by ring]

/-- Zhao's Conjecture 6.4 holds in one variable (only `P = 0` satisfies the hypotheses). -/
theorem zhaoConjecture_fin_one : ZhaoConjecture (Fin 1) := by
  intro P hP hM
  obtain ⟨M, hM⟩ := hM
  by_cases h0 : P = 0
  · subst h0
    have h : hes (0 : MvPowerSeries (Fin 1) ℂ) = 0 := by
      ext i j
      simp [hes]
    show IsNilpotent (hes (0 : MvPowerSeries (Fin 1) ℂ))
    rw [h]
    exact IsNilpotent.zero
  · exfalso
    obtain ⟨N, hN⟩ : ∃ N : ℕ, P.order = N :=
      ⟨P.order.toNat, (ne_zero_iff_order_finite.1 h0).symm⟩
    have h2 : 2 ≤ N := by
      rw [hN] at hP
      exact_mod_cast hP
    have hle : 2 * (M + 1) ≤ (M + 1) * N := by nlinarith
    have hord := order_lap_iterate_fin_one (M + 1) (P ^ (M + 1)) ((M + 1) * N - 2 * (M + 1))
      (by rw [order_pow_of_order_eq hN, Nat.sub_add_cancel hle])
    rw [hM (M + 1) (by omega), order_zero] at hord
    exact ENat.top_ne_natCast _ hord

end OneVariable

/-! ## The last step of the polynomial case -/

/-- Over an integral domain, if `h(t)^2 · det(1 - tA) = 1` for a polynomial `h`, then
`A^n = 0`. In the polynomial case of the conjecture, `h(t)` is the generating function
`Σ_m t^m Λ_C^m (q_A^m) / (2^m (m!)^2)` with `A` replaced by `C · Hess P`. -/
theorem pow_card_eq_zero_of_sq_mul_charpolyRev_eq_one {S ι : Type*} [CommRing S] [IsDomain S]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι S) (h : Polynomial S)
    (hh : h ^ 2 * A.charpolyRev = 1) : A ^ Fintype.card ι = 0 := by
  have hu : IsUnit A.charpolyRev := IsUnit.of_mul_eq_one_right (h ^ 2) hh
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 hu
  have hr1 : r = 1 := by
    have h0 := Matrix.eval_charpolyRev (M := A)
    rwa [← hr, Polynomial.eval_C] at h0
  have hrev : A.charpoly.reverse = 1 := by
    rw [Matrix.reverse_charpoly, ← hr, hr1, map_one]
  have hcp : A.charpoly = Polynomial.X ^ Fintype.card ι := by
    ext j
    rw [Polynomial.coeff_X_pow]
    by_cases hj : j ≤ Fintype.card ι
    · have hc := congrArg (fun p => Polynomial.coeff p (Fintype.card ι - j)) hrev
      simp only [Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
        Polynomial.revAt_le (Nat.sub_le (Fintype.card ι) j), Nat.sub_sub_self hj,
        Polynomial.coeff_one] at hc
      rw [hc]
      split_ifs <;> first | rfl | (exfalso; omega)
    · rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)]
  have hA := Matrix.aeval_self_charpoly A
  rwa [hcp, Polynomial.aeval_X_pow] at hA

end

end ZhaoHessianNilpotentConjecture
