import Mathlib

/-!
# Rank-raising rank-`k` preservers over `F₂` (Huang, arXiv:2611.31807, §7.4, Open Question 1)

H. Huang, *Linear rank-k nonincreasing and preserving maps*, arXiv:2611.31807v1 (24 Nov 2026),
§7.4, Open Question 1: fix `k ≥ 2` and `p, q ≥ k + 1`. For which `m, n ≥ k` is there an
`F₂`-linear map `φ : M_{m,n}(F₂) → M_{p,q}(F₂)` that preserves rank `k` and sends some matrix of
rank `< k` to a matrix of rank `> k`?

Definitions (all over `ZMod 2`, with Mathlib's `Matrix.rank`):
* `PreservesRankK k φ`: every rank-`k` matrix is sent to a rank-`k` matrix.
* `RaisesSomeLowRank k φ`: some `X` with `rank X < k` has `rank (φ X) > k`.
* `HasRankRaisingPreserver m n p q k`: some linear `φ` has both properties.

Results:
* `exists_k_k_succ`, `exists_k_succ_k`, `exists_k_k`: for every `k ≥ 2` and `p, q ≥ k + 1`,
  such maps exist for `(m, n) = (k, k + 1), (k + 1, k), (k, k)`. The map is
  `X ↦ [u ↦ r_k(X) u + r_1(X) u²]` on `GF(2^(k+1))`, written in a basis and padded by zeros.
* `f2_poly_vanishing_full_rank`: a polynomial over `F₂` in the entries of a `k × n` matrix
  (`k ≤ n`) of total degree `< n` that vanishes on all rank-`k` matrices vanishes everywhere.
* `no_preserver_of_max_ge_k_add_two`: no such map exists when `max m n ≥ k + 2` (any `p, q`).
* `no_preserver_square_two`, `no_preserver_square_three`: none for `(m, n, k) = (3, 3, 2)` and
  `(4, 4, 3)` (any `p, q`).
* `huang_open_question_1_resolved_cases`: for `k ≥ 2`, `m, n ≥ k`, `p, q ≥ k + 1`, outside the
  single square shape `m = n = k + 1` with `k ≥ 4`, a map exists iff
  `(m, n) ∈ {(k, k), (k, k + 1), (k + 1, k)}`.

Scope: the square shape `m = n = k + 1` with `k ≥ 4` is not settled here.

Method: affine flats over `F₂` of dimension `d` sum every polynomial of degree `< d` to zero
(Chevalley–Warning summation). A rank-`(k + 1)` image yields a `(k + 1)`-minor of `φ`, a
polynomial of degree `≤ k + 1` vanishing on rank-`k` matrices; explicit flats through every
matrix of rank `< k` whose other points have higher rank force it to vanish there too.
-/

namespace HuangRankPreservingF2

open Matrix Module MvPolynomial

/-- `F₂`. -/
abbrev F := ZMod 2

/-- `a × b` matrices over `F₂`. -/
abbrev M (a b : ℕ) := Matrix (Fin a) (Fin b) (ZMod 2)

/-- `φ` preserves rank `k`. -/
def PreservesRankK {m n p q : ℕ} (k : ℕ)
    (φ : Matrix (Fin m) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin p) (Fin q) (ZMod 2)) : Prop :=
  ∀ X : Matrix (Fin m) (Fin n) (ZMod 2), X.rank = k → (φ X).rank = k

/-- `φ` sends some matrix of rank `< k` to a matrix of rank `> k`. -/
def RaisesSomeLowRank {m n p q : ℕ} (k : ℕ)
    (φ : Matrix (Fin m) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin p) (Fin q) (ZMod 2)) : Prop :=
  ∃ X : Matrix (Fin m) (Fin n) (ZMod 2), X.rank < k ∧ k < (φ X).rank

/-- There is a rank-`k` preserver `M_{m,n}(F₂) → M_{p,q}(F₂)` raising some lower rank above `k`. -/
def HasRankRaisingPreserver (m n p q k : ℕ) : Prop :=
  ∃ φ : Matrix (Fin m) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin p) (Fin q) (ZMod 2),
    PreservesRankK k φ ∧ RaisesSomeLowRank k φ

/-! ## Rank tools -/

theorem rank_mul_mul_of_inv {a b c d : ℕ} {A : M c a} {A' : M a c} {B : M b d} {B' : M d b}
    (hA : A' * A = 1) (hB : B * B' = 1) (Y : M a b) : (A * Y * B).rank = Y.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have h : Y = A' * (A * Y * B) * B' := by
      simp only [← Matrix.mul_assoc, hA, Matrix.one_mul]
      rw [Matrix.mul_assoc, hB, Matrix.mul_one]
    calc Y.rank = (A' * (A * Y * B) * B').rank := by rw [← h]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_unit_mul_mul {a b : ℕ} {P : M a a} {Q : M b b} (hP : IsUnit P.det)
    (hQ : IsUnit Q.det) (Y : M a b) : (P * Y * Q).rank = Y.rank := by
  rw [rank_mul_eq_left_of_isUnit_det Q _ hQ, rank_mul_eq_right_of_isUnit_det P _ hP]

/-- The `a × b` matrix with ones at positions `(i, i)`. -/
def emb (a b : ℕ) : M a b := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

theorem emb_mul_emb (a b c : ℕ) (h : min a c ≤ b) : emb a b * emb b c = emb a c := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [emb, mul_apply, of_apply]
  by_cases hij : (i : ℕ) = j
  · have hib : (i : ℕ) < b := by omega
    rw [Finset.sum_eq_single ⟨i, hib⟩]
    · simp [hij]
    · intro l _ hl
      have : (i : ℕ) ≠ l := fun e => hl (Fin.ext e.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h1 : (i : ℕ) = l
    · have : (l : ℕ) ≠ j := by omega
      simp [h1, this]
    · simp [h1]

theorem emb_self (a : ℕ) : emb a a = 1 := by
  ext i j
  simp [emb, one_apply, Fin.ext_iff]

theorem rank_emb_mul_emb {r a b : ℕ} (ha : r ≤ a) (hb : r ≤ b) : (emb a r * emb r b).rank = r := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
  · have h1 : emb r a * emb a r = 1 := by rw [emb_mul_emb r a r (by omega), emb_self]
    have h2 : emb r b * emb b r = 1 := by rw [emb_mul_emb r b r (by omega), emb_self]
    calc r = (1 : M r r).rank := by rw [rank_one, Fintype.card_fin]
      _ = (emb r a * (emb a r * emb r b) * emb b r).rank := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul, h2]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- `Y ↦ A * Y * B` as an `F₂`-linear map. -/
def mulLR {a b c d : ℕ} (A : M a b) (B : M c d) : M b c →ₗ[F] M a d where
  toFun Y := A * Y * B
  map_add' Y Z := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t Y := by simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem mulLR_apply {a b c d : ℕ} (A : M a b) (B : M c d) (Y : M b c) :
    mulLR A B Y = A * Y * B := rfl

/-- Transposition as an `F₂`-linear map. -/
def transposeL (a b : ℕ) : M a b →ₗ[F] M b a where
  toFun Y := Yᵀ
  map_add' Y Z := transpose_add Y Z
  map_smul' t Y := transpose_smul t Y

@[simp] theorem transposeL_apply {a b : ℕ} (Y : M a b) : transposeL a b Y = Yᵀ := rfl

theorem HasRankRaisingPreserver.transpose {m n p q k : ℕ}
    (h : HasRankRaisingPreserver m n p q k) : HasRankRaisingPreserver n m p q k := by
  obtain ⟨φ, hpres, X₀, hX₀, hφ⟩ := h
  refine ⟨φ ∘ₗ transposeL n m, fun X hX => ?_, X₀ᵀ, by rwa [rank_transpose], ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, transposeL_apply]
    exact hpres _ (by rwa [rank_transpose])
  · simpa using hφ

/-! ## Equivalence of matrices of equal rank -/

section Orbit

variable {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem exists_equiv_comp (f g : V →ₗ[F] W)
    (h : finrank F (LinearMap.range f) = finrank F (LinearMap.range g)) :
    ∃ (α : V ≃ₗ[F] V) (β : W ≃ₗ[F] W), ∀ v, g (α v) = β (f v) := by
  obtain ⟨Cf, hCf⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨Cg, hCg⟩ := (LinearMap.ker g).exists_isCompl
  obtain ⟨Rf, hRf⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨Rg, hRg⟩ := (LinearMap.range g).exists_isCompl
  have hK : finrank F (LinearMap.ker f) = finrank F (LinearMap.ker g) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    omega
  have hR : finrank F Rf = finrank F Rg := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hRf
    have h2 := Submodule.finrank_add_eq_of_isCompl hRg
    omega
  let ef : Cf ≃ₗ[F] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl _ _ hCf).symm.trans f.quotKerEquivRange
  let eg : Cg ≃ₗ[F] LinearMap.range g :=
    (Submodule.quotientEquivOfIsCompl _ _ hCg).symm.trans g.quotKerEquivRange
  have hef : ∀ c : Cf, (ef c : W) = f c := fun c => by simp [ef]
  have heg : ∀ c : Cg, (eg c : W) = g c := fun c => by simp [eg]
  let γ : LinearMap.range f ≃ₗ[F] LinearMap.range g := LinearEquiv.ofFinrankEq _ _ h
  let eK : LinearMap.ker f ≃ₗ[F] LinearMap.ker g := LinearEquiv.ofFinrankEq _ _ hK
  let eR : Rf ≃ₗ[F] Rg := LinearEquiv.ofFinrankEq _ _ hR
  let α : V ≃ₗ[F] V := (Submodule.prodEquivOfIsCompl _ _ hCf).symm.trans
    ((eK.prodCongr (ef.trans (γ.trans eg.symm))).trans (Submodule.prodEquivOfIsCompl _ _ hCg))
  let β : W ≃ₗ[F] W := (Submodule.prodEquivOfIsCompl _ _ hRf).symm.trans
    ((γ.prodCongr eR).trans (Submodule.prodEquivOfIsCompl _ _ hRg))
  have key : ∀ z : LinearMap.range g, g (eg.symm z) = z := fun z => by
    rw [← heg, LinearEquiv.apply_symm_apply]
  have key2 : ∀ c : Cf, f c = ef c := fun c => (hef c).symm
  refine ⟨α, β, fun v => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hCf).surjective v
  have hx : f x = 0 := x.2
  have hgx : g (eK x) = 0 := (eK x).2
  simp only [α, β, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl', map_add, hx, zero_add]
  simp [key, key2, hgx]

end Orbit

/-- Matrices of equal rank are equivalent. -/
theorem exists_units_of_rank_eq {a b : ℕ} (X Y : M a b) (h : X.rank = Y.rank) :
    ∃ P : M a a, ∃ Q : M b b, IsUnit P.det ∧ IsUnit Q.det ∧ X = P * Y * Q := by
  obtain ⟨α, β, hαβ⟩ := exists_equiv_comp Y.mulVecLin X.mulVecLin h.symm
  have hX : X.mulVecLin = β.toLinearMap ∘ₗ Y.mulVecLin ∘ₗ α.symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    have := hαβ (α.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact this
  have unit_of : ∀ {c : ℕ} (e : (Fin c → F) ≃ₗ[F] (Fin c → F)),
      IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    intro c e
    refine isUnit_det_of_right_inverse (B := LinearMap.toMatrix' e.symm.toLinearMap) ?_
    have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => by simp
    rw [← LinearMap.toMatrix'_comp, hid, LinearMap.toMatrix'_id]
  refine ⟨LinearMap.toMatrix' β.toLinearMap, LinearMap.toMatrix' α.symm.toLinearMap,
    unit_of β, unit_of α.symm, ?_⟩
  have e1 : LinearMap.toMatrix' X.mulVecLin = X := LinearMap.toMatrix'_toLin' X
  have e2 : LinearMap.toMatrix' Y.mulVecLin = Y := LinearMap.toMatrix'_toLin' Y
  rw [← e1, hX, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, e2, Matrix.mul_assoc]

/-- A matrix of rank at least `r` has an `r × r` minor-type compression equal to `1`. -/
theorem exists_compress {p q r : ℕ} (Z : M p q) (hr : r ≤ Z.rank) :
    ∃ (A : M r p) (B : M q r), A * Z * B = 1 := by
  have hρp : Z.rank ≤ p := by simpa using rank_le_card_height Z
  have hρq : Z.rank ≤ q := by simpa using rank_le_card_width Z
  obtain ⟨P, Q, hP, hQ, hZ⟩ :=
    exists_units_of_rank_eq Z (emb p Z.rank * emb Z.rank q) (by rw [rank_emb_mul_emb hρp hρq])
  refine ⟨emb r p * P⁻¹, Q⁻¹ * emb q r, ?_⟩
  have e1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
  set ρ := Z.rank
  rw [hZ]
  calc emb r p * P⁻¹ * (P * (emb p ρ * emb ρ q) * Q) * (Q⁻¹ * emb q r)
      = emb r p * (P⁻¹ * P) * (emb p ρ * emb ρ q) * (Q * Q⁻¹) * emb q r := by
        simp only [Matrix.mul_assoc]
    _ = emb r p * emb p ρ * (emb ρ q * emb q r) := by
        rw [e1, e2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc]
    _ = 1 := by
        rw [emb_mul_emb r p ρ (by omega), emb_mul_emb ρ q r (by omega),
          emb_mul_emb r ρ r (by omega), emb_self]

theorem det_eq_zero_of_rank_lt {r : ℕ} (N : M r r) (h : N.rank < r) : N.det = 0 := by
  by_contra hd
  have hu : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hd)
  have := rank_of_isUnit N hu
  simp at this
  omega

/-! ## Polynomial functions and flat sums -/

/-- Evaluate a polynomial in the entries of a matrix. -/
noncomputable def evalM {a b : ℕ} (Y : M a b) (f : MvPolynomial (Fin a × Fin b) F) : F :=
  eval (fun ij => Y ij.1 ij.2) f

theorem totalDegree_bind_le {σ τ : Type*} (ρ : σ → MvPolynomial τ F)
    (hρ : ∀ i, (ρ i).totalDegree ≤ 1) (f : MvPolynomial σ F) :
    (bind₁ ρ f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (ρ i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hρ i))
    _ ≤ f.totalDegree := le_totalDegree hm

theorem totalDegree_affine_le {d : ℕ} (c : F) (v : Fin d → F) :
    (MvPolynomial.C c + ∑ l, MvPolynomial.C (v l) * X l :
      MvPolynomial (Fin d) F).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro l _
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

/-- Chevalley–Warning summation over an affine flat `t ↦ C + D t` of dimension `d`. -/
theorem flat_sum_zero {a b d : ℕ} (f : MvPolynomial (Fin a × Fin b) F) (hf : f.totalDegree < d)
    (C : M a b) (D : (Fin d → F) →ₗ[F] M a b) : ∑ t : Fin d → F, evalM (C + D t) f = 0 := by
  let e : Fin d → Fin d → F := fun l j => if l = j then 1 else 0
  let ρ : Fin a × Fin b → MvPolynomial (Fin d) F := fun ij =>
    MvPolynomial.C (C ij.1 ij.2) + ∑ l, MvPolynomial.C (D (e l) ij.1 ij.2) * X l
  have heval : ∀ t, evalM (C + D t) f = eval t (bind₁ ρ f) := by
    intro t
    have hb : eval t (bind₁ ρ f) = eval (fun i => eval t (ρ i)) f :=
      eval₂Hom_bind₁ (RingHom.id F) t ρ f
    unfold evalM
    rw [hb]
    refine congrArg (fun x => eval x f) (funext fun ij => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ D t]
    simp [ρ, e, Matrix.sum_apply, mul_comm]
  simp_rw [heval]
  apply MvPolynomial.sum_eval_eq_zero
  have hc : (Fintype.card F - 1) * Fintype.card (Fin d) = d := by simp [ZMod.card]
  rw [hc]
  exact lt_of_le_of_lt (totalDegree_bind_le ρ (fun ij => totalDegree_affine_le _ _) f) hf

/-- The one-step vanishing principle: transport an isolating flat to every matrix of rank `s`. -/
theorem vanish_step {a b d s : ℕ} (f : MvPolynomial (Fin a × Fin b) F) (hf : f.totalDegree < d)
    (C : M a b) (D : (Fin d → F) →ₗ[F] M a b) (hC : C.rank = s) (good : ℕ → Prop)
    (hD : ∀ t, t ≠ 0 → good (C + D t).rank) (hvan : ∀ Y : M a b, good Y.rank → evalM Y f = 0) :
    ∀ X : M a b, X.rank = s → evalM X f = 0 := by
  intro X hX
  obtain ⟨P, Q, hP, hQ, rfl⟩ := exists_units_of_rank_eq X C (by rw [hX, hC])
  have hsum := flat_sum_zero f hf (P * C * Q) (mulLR P Q ∘ₗ D)
  rw [Finset.sum_eq_single 0] at hsum
  · simpa using hsum
  · intro t _ ht
    have e : P * C * Q + (mulLR P Q ∘ₗ D) t = P * (C + D t) * Q := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [e]
    exact hvan _ (by rw [rank_unit_mul_mul hP hQ]; exact hD t ht)
  · simp

/-- `Y ↦ det (L Y)` is a polynomial of degree at most `r` in the entries of `Y`. -/
theorem exists_poly_det {a b r : ℕ} (L : M a b →ₗ[F] M r r) :
    ∃ g : MvPolynomial (Fin a × Fin b) F, g.totalDegree ≤ r ∧ ∀ Y, evalM Y g = (L Y).det := by
  let vec : (Fin a × Fin b → F) →ₗ[F] M a b :=
    { toFun := fun y => Matrix.of fun i j => y (i, j)
      map_add' := fun y z => by ext; simp
      map_smul' := fun c y => by ext; simp }
  let L' := L ∘ₗ vec
  let e : Fin a × Fin b → Fin a × Fin b → F := fun l j => if l = j then 1 else 0
  let ℓ : Fin r → Fin r → MvPolynomial (Fin a × Fin b) F := fun i j =>
    ∑ l, MvPolynomial.C (L' (e l) i j) * X l
  refine ⟨(Matrix.of ℓ).det, ?_, fun Y => ?_⟩
  · rw [det_apply']
    apply totalDegree_finsetSum_le
    intro σ _
    refine (totalDegree_mul _ _).trans ?_
    rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin a × Fin b) F), totalDegree_C,
      zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, ((Matrix.of ℓ) (σ i) i).totalDegree ≤ ∑ _i : Fin r, 1 :=
          Finset.sum_le_sum fun i _ => by
            show (∑ l, MvPolynomial.C (L' (e l) (σ i) i) * X l).totalDegree ≤ 1
            refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
            simp [totalDegree_X]
      _ = r := by simp
  · unfold evalM
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [show L Y = L' (fun ij => Y ij.1 ij.2) from rfl,
      LinearMap.pi_apply_eq_sum_univ L' (fun ij => Y ij.1 ij.2)]
    simp [ℓ, e, Matrix.sum_apply, RingHom.mapMatrix_apply, mul_comm]

/-- If every linear `L : M a b → M (k+1) (k+1)` with `det ∘ L` vanishing on rank `k` also
vanishes on all ranks `< k`, then no rank-`k` preserver raises a lower rank. -/
theorem no_preserver_of_det_vanishing {a b p q k : ℕ}
    (hvan : ∀ L : M a b →ₗ[F] M (k + 1) (k + 1), (∀ Y : M a b, Y.rank = k → (L Y).det = 0) →
      ∀ Y : M a b, Y.rank < k → (L Y).det = 0) :
    ¬ HasRankRaisingPreserver a b p q k := by
  rintro ⟨φ, hpres, X₀, hX₀, hφ⟩
  obtain ⟨A, B, hAB⟩ := exists_compress (φ X₀) (r := k + 1) hφ
  have h := hvan (mulLR A B ∘ₗ φ) (fun Y hY => by
    apply det_eq_zero_of_rank_lt
    simp only [LinearMap.coe_comp, Function.comp_apply, mulLR_apply]
    have := (rank_mul_le_left (A * φ Y) B).trans (rank_mul_le_right A (φ Y))
    rw [hpres Y hY] at this
    omega) X₀ hX₀
  simp [hAB] at h

/-! ## The isolating flat in `M_{k,n}` -/

section Flat

variable (s n : ℕ)

/-- Base point: rows `i < s` are `e_i + e_{i-1}` (with `e_s` added to row `0`), row `s` is zero. -/
def R0 : M (s + 1) n := Matrix.of fun i j =>
  if (i : ℕ) < s then
    (if (j : ℕ) = i then 1 else 0) + (if (j : ℕ) + 1 = i then 1 else 0) +
      (if (j : ℕ) = s ∧ 0 = (i : ℕ) then 1 else 0)
  else 0

/-- Direction: row `i < s` gets `t_i e_i`, row `s` gets `t`. -/
def Rlin : (Fin n → F) →ₗ[F] M (s + 1) n where
  toFun t := Matrix.of fun i j => if (i : ℕ) < s then (if (j : ℕ) = i then t j else 0) else t j
  map_add' t u := by
    ext i j
    simp only [of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c t := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem R0_apply (i : Fin (s + 1)) (j : Fin n) : R0 s n i j =
    if (i : ℕ) < s then
      (if (j : ℕ) = i then 1 else 0) + (if (j : ℕ) + 1 = i then 1 else 0) +
        (if (j : ℕ) = s ∧ 0 = (i : ℕ) then 1 else 0)
    else 0 := rfl

theorem Rlin_apply (t : Fin n → F) (i : Fin (s + 1)) (j : Fin n) : Rlin s n t i j =
    if (i : ℕ) < s then (if (j : ℕ) = i then t j else 0) else t j := rfl

variable {s n}

theorem sum_fin_ite (y : Fin s → F) (c : ℕ) :
    ∑ i : Fin s, (if c = (i : ℕ) then y i else 0) = if h : c < s then y ⟨c, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro l _ hl
      rw [if_neg]
      intro hc
      exact hl (Fin.ext hc.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hc
    exact h (hc ▸ i.isLt)

theorem sum_fin_ite_and (y : Fin s → F) (c : ℕ) (P : Prop) [Decidable P] :
    ∑ i : Fin s, (if P ∧ c = (i : ℕ) then y i else 0) =
      if P then (if h : c < s then y ⟨c, h⟩ else 0) else 0 := by
  by_cases hP : P <;> simp [hP, sum_fin_ite]

/-- Coefficients of a row combination, extended by zero to `ℕ`. -/
def xg (s : ℕ) (g : Fin (s + 1) → F) (c : ℕ) : F :=
  if h : c < s then g (Fin.castSucc ⟨c, h⟩) else 0

/-- `t`, extended by zero to `ℕ`. -/
def tx {n : ℕ} (t : Fin n → F) (c : ℕ) : F := if h : c < n then t ⟨c, h⟩ else 0

theorem coord_eq (g : Fin (s + 1) → F) (t : Fin n → F) (j : Fin n) :
    (∑ i, g i • (R0 s n + Rlin s n t).row i) j =
      xg s g j * (1 + t j) + xg s g (j + 1) + (if (j : ℕ) = s then xg s g 0 else 0) +
        g (Fin.last s) * t j := by
  rw [Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.row, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, R0_apply, Rlin_apply,
    Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_self_iff_false, if_false, zero_add,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, sum_fin_ite, sum_fin_ite_and]
  unfold xg
  split_ifs <;> ring

/-- The `F₂` recursion behind the flat: only the trivial solution survives. -/
theorem core (hsn : s < n) (x t : ℕ → F) (δ : F) (hx : ∀ j, s ≤ j → x j = 0)
    (ht : ∀ j, n ≤ j → t j = 0)
    (hE : ∀ j < n, x j * (1 + t j) + x (j + 1) + (if j = s then x 0 else 0) + δ * t j = 0) :
    (δ = 0 → ∀ j, x j = 0) ∧ (δ = 1 → ∀ j, t j = 0) := by
  constructor
  · rintro rfl j
    induction j with
    | zero =>
      rcases Nat.eq_zero_or_pos s with hs | hs
      · exact hx 0 (by omega)
      · have h := hE s hsn
        rw [hx s le_rfl, hx (s + 1) (by omega), if_pos rfl] at h
        simpa using h
    | succ j ih =>
      by_cases hj : s ≤ j + 1
      · exact hx _ hj
      · have h := hE j (by omega)
        rw [ih, if_neg (by omega)] at h
        simpa using h
  · rintro rfl
    have F2 : ∀ a b : F, a * (1 + b) + b = 0 → a = 0 ∧ b = 0 := by decide
    have H : ∀ m j, s ≤ j + m → x j = 0 ∧ (j < s → t j = 0) := by
      intro m
      induction m with
      | zero => intro j hj; exact ⟨hx j (by omega), fun h => absurd h (by omega)⟩
      | succ m ih =>
        intro j hj
        by_cases hjm : s ≤ j + m
        · exact ih j hjm
        · have h1 := (ih (j + 1) (by omega)).1
          have h := hE j (by omega)
          rw [h1, if_neg (by omega), add_zero, add_zero, one_mul] at h
          have := F2 _ _ h
          exact ⟨this.1, fun _ => this.2⟩
    intro j
    by_cases hjs : j < s
    · exact (H s j (by omega)).2 hjs
    · by_cases hjn : n ≤ j
      · exact ht j hjn
      · have h := hE j (by omega)
        rw [(H s j (by omega)).1, (H s (j + 1) (by omega)).1] at h
        by_cases hj : j = s
        · rw [if_pos hj, (H s 0 (by omega)).1] at h
          simpa using h
        · rw [if_neg hj] at h
          simpa using h

theorem rows_dep (hsn : s < n) (t : Fin n → F) (g : Fin (s + 1) → F)
    (hg : ∑ i, g i • (R0 s n + Rlin s n t).row i = 0) :
    (g (Fin.last s) = 0 → ∀ i : Fin s, g (Fin.castSucc i) = 0) ∧
      (g (Fin.last s) = 1 → t = 0) := by
  have hE : ∀ j < n, xg s g j * (1 + tx t j) + xg s g (j + 1) +
      (if j = s then xg s g 0 else 0) + g (Fin.last s) * tx t j = 0 := by
    intro j hj
    have := congrFun hg ⟨j, hj⟩
    rw [coord_eq] at this
    simpa [tx, hj] using this
  have hx : ∀ j, s ≤ j → xg s g j = 0 := fun j hj => by simp [xg, not_lt.2 hj]
  have htx : ∀ j, n ≤ j → tx t j = 0 := fun j hj => by simp [tx, not_lt.2 hj]
  obtain ⟨h0, h1⟩ := core hsn (xg s g) (tx t) (g (Fin.last s)) hx htx hE
  refine ⟨fun hδ i => ?_, fun hδ => ?_⟩
  · have := h0 hδ i
    simpa [xg, i.isLt] using this
  · funext j
    have := h1 hδ j
    simpa [tx, j.isLt] using this

theorem rank_R_pos (hsn : s < n) (t : Fin n → F) (ht : t ≠ 0) :
    (R0 s n + Rlin s n t).rank = s + 1 := by
  have hli : LinearIndependent F (R0 s n + Rlin s n t).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hd := rows_dep hsn t g hg
    have hδ : g (Fin.last s) = 0 := by
      have F2 : ∀ a : F, a = 0 ∨ a = 1 := by decide
      rcases F2 (g (Fin.last s)) with h | h
      · exact h
      · exact absurd (hd.2 h) ht
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · exact hd.1 hδ i'
    · exact hδ
  rw [rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]

theorem rank_R0 (hsn : s < n) : (R0 s n).rank = s := by
  have hli : LinearIndependent F (fun i : Fin s => (R0 s n).row (Fin.castSucc i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g' hg'
    have hg : ∑ i, (Fin.snoc (α := fun _ => F) g' 0) i • (R0 s n + Rlin s n 0).row i = 0 := by
      rw [map_zero, add_zero, Fin.sum_univ_castSucc]
      simpa using hg'
    intro i
    have := (rows_dep hsn 0 _ hg).1 (by simp) i
    simpa using this
  have hlast : (R0 s n).row (Fin.last s) = 0 := by
    funext j
    simp [Matrix.row, R0_apply]
  have hspan : Submodule.span F (Set.range (R0 s n).row) =
      Submodule.span F (Set.range fun i : Fin s => (R0 s n).row (Fin.castSucc i)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · exact Submodule.subset_span ⟨i', rfl⟩
      · rw [hlast]
        exact Submodule.zero_mem _
    · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  rw [rank_eq_finrank_span_row, hspan, finrank_span_eq_card hli, Fintype.card_fin]

end Flat

/-- The flat `t ↦ emb k (s+1) * (R0 + Rlin t)` inside `M_{k,n}`. -/
def flatC (k s n : ℕ) : M k n := emb k (s + 1) * R0 s n

/-- Direction map of the flat in `M_{k,n}`. -/
def flatD (k s n : ℕ) : (Fin n → F) →ₗ[F] M k n := mulLR (emb k (s + 1)) (1 : M n n) ∘ₗ Rlin s n

theorem rank_emb_left {k s n : ℕ} (h : s + 1 ≤ k) (Y : M (s + 1) n) :
    (emb k (s + 1) * Y).rank = Y.rank := by
  have h1 : emb (s + 1) k * emb k (s + 1) = 1 := by
    rw [emb_mul_emb (s + 1) k (s + 1) (by omega), emb_self]
  simpa using rank_mul_mul_of_inv h1 (Matrix.mul_one (1 : M n n)) Y

theorem flat_point (k s n : ℕ) (t : Fin n → F) :
    flatC k s n + flatD k s n t = emb k (s + 1) * (R0 s n + Rlin s n t) := by
  simp [flatC, flatD, Matrix.mul_add]

/-! ## Part 2: vanishing on full rank and non-existence for `max m n ≥ k + 2` -/

/-- A polynomial over `F₂` of total degree `< n` in the entries of a `k × n` matrix (`k ≤ n`)
that vanishes on every rank-`k` matrix vanishes on every matrix. -/
theorem f2_poly_vanishing_full_rank {k n : ℕ} (hkn : k ≤ n)
    (f : MvPolynomial (Fin k × Fin n) (ZMod 2)) (hf : f.totalDegree < n)
    (h : ∀ X : Matrix (Fin k) (Fin n) (ZMod 2), X.rank = k →
      MvPolynomial.eval (fun ij => X ij.1 ij.2) f = 0) :
    ∀ X : Matrix (Fin k) (Fin n) (ZMod 2), MvPolynomial.eval (fun ij => X ij.1 ij.2) f = 0 := by
  have key : ∀ d, ∀ X : M k n, k - d ≤ X.rank → evalM X f = 0 := by
    intro d
    induction d with
    | zero =>
      intro X hX
      have := rank_le_card_height X
      simp only [Fintype.card_fin] at this
      exact h X (by omega)
    | succ d ih =>
      intro X hX
      by_cases hXd : k - d ≤ X.rank
      · exact ih X hXd
      · have hs : X.rank < k := by omega
        refine vanish_step f hf (flatC k X.rank n) (flatD k X.rank n) ?_ (fun r => X.rank < r)
          ?_ ?_ X rfl
        · rw [flatC, rank_emb_left (by omega), rank_R0 (by omega)]
        · intro t ht
          show X.rank < _
          rw [flat_point, rank_emb_left (by omega), rank_R_pos (by omega) t ht]
          omega
        · intro Y hY
          have hY' : X.rank < Y.rank := hY
          exact ih Y (by omega)
  intro X
  exact key k X (by omega)

/-- The wide case `n ≥ k + 2`. -/
theorem no_preserver_wide {m n p q k : ℕ} (hm : k ≤ m) (hn : k + 2 ≤ n) :
    ¬ HasRankRaisingPreserver m n p q k := by
  apply no_preserver_of_det_vanishing
  intro L hL X₀ hX₀
  set s := X₀.rank
  have hC : (flatC k s n).rank = s := by
    rw [flatC, rank_emb_left (by omega), rank_R0 (by omega)]
  have hE : emb k m * emb m k = 1 := by rw [emb_mul_emb k m k (by omega), emb_self]
  have hιrank : ∀ Y : M k n, (emb m k * Y).rank = Y.rank := fun Y => by
    simpa using rank_mul_mul_of_inv hE (Matrix.mul_one (1 : M n n)) Y
  obtain ⟨P, Q, hP, hQ, hX⟩ :=
    exists_units_of_rank_eq X₀ (emb m k * flatC k s n) (by rw [hιrank, hC])
  let ι : M k n →ₗ[F] M m n := mulLR P Q ∘ₗ mulLR (emb m k) 1
  have hι : ∀ Y, (ι Y).rank = Y.rank := fun Y => by
    simp only [ι, LinearMap.coe_comp, Function.comp_apply, mulLR_apply, Matrix.mul_one]
    rw [rank_unit_mul_mul hP hQ, hιrank]
  obtain ⟨g, hg, hgY⟩ := exists_poly_det (L ∘ₗ ι)
  have hvan := f2_poly_vanishing_full_rank (by omega : k ≤ n) g (by omega) (fun Y hY => by
    have := hgY Y
    unfold evalM at this
    rw [this]
    exact hL (ι Y) (by rw [hι, hY]))
  have := hvan (flatC k s n)
  rw [show MvPolynomial.eval (fun ij => flatC k s n ij.1 ij.2) g = evalM (flatC k s n) g from rfl,
    hgY] at this
  simpa [ι, hX] using this

/-- No rank-raising rank-`k` preserver exists when `m, n ≥ k` and `max m n ≥ k + 2`, for any
target size `p × q`. -/
theorem no_preserver_of_max_ge_k_add_two {m n p q k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (hbig : k + 2 ≤ max m n) : ¬ HasRankRaisingPreserver m n p q k := by
  by_cases h : k + 2 ≤ n
  · exact no_preserver_wide hm h
  · have hm2 : k + 2 ≤ m := by omega
    exact fun H => no_preserver_wide hn hm2 H.transpose

/-! ## Part 1: existence via `GF(2^(k+1))` -/

section Existence

variable (k : ℕ)

/-- `GF(2^(k+1))`. -/
abbrev L := GaloisField 2 (k + 1)

theorem finrank_L : finrank F (L k) = k + 1 := GaloisField.finrank 2 (Nat.succ_ne_zero k)

/-- A basis of `GF(2^(k+1))` over `F₂`. -/
noncomputable def bL : Basis (Fin (k + 1)) F (L k) := Module.finBasisOfFinrankEq _ _ (finrank_L k)

variable {k}

/-- Row `i` of `X`, read as an element of `GF(2^(k+1))`. -/
noncomputable def rowL {n : ℕ} (hn : n ≤ k + 1) {r : ℕ} (i : Fin r) : M r n →ₗ[F] L k where
  toFun X := ∑ j, X i j • bL k (Fin.castLE hn j)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, mul_smul]

/-- `u ↦ α u + β u²`. -/
noncomputable def Tmap (α β : L k) : L k →ₗ[F] L k where
  toFun u := α * u + β * u ^ 2
  map_add' u v := by
    rw [add_pow_char u v 2]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card]
    ring

theorem Tmap_apply (α β u : L k) : Tmap α β u = α * u + β * u ^ 2 := rfl

theorem finrank_range_Tmap_inj (α : L k) (hα : α ≠ 0) :
    finrank F (LinearMap.range (Tmap α 0)) = k + 1 := by
  rw [LinearMap.finrank_range_of_inj, finrank_L]
  intro u v huv
  simp only [Tmap_apply, zero_mul, add_zero] at huv
  exact mul_left_cancel₀ hα huv

theorem finrank_range_Tmap (α β : L k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    finrank F (LinearMap.range (Tmap α β)) = k := by
  have hv : α / β ≠ 0 := div_ne_zero hα hβ
  have hker : LinearMap.ker (Tmap α β) = F ∙ (α / β) := by
    apply le_antisymm
    · intro u hu
      rw [LinearMap.mem_ker, Tmap_apply] at hu
      have hu' : u * (α + β * u) = 0 := by rw [← hu]; ring
      rcases mul_eq_zero.1 hu' with h0 | h1
      · rw [h0]; exact Submodule.zero_mem _
      · have : u = α / β := by
          rw [eq_div_iff hβ]
          have h2 : β * u + α = 0 := by rw [add_comm]; exact h1
          rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h2
          rw [mul_comm]
          exact h2
        rw [this]
        exact Submodule.mem_span_singleton_self _
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        Tmap_apply]
      have e : β * (α / β) ^ 2 = α * (α / β) := by field_simp
      rw [e, CharTwo.add_self_eq_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Tmap α β)
  rw [hker, finrank_span_singleton hv, finrank_L] at h1
  omega

theorem rank_toMatrix (T : L k →ₗ[F] L k) :
    (LinearMap.toMatrix (bL k) (bL k) T).rank = finrank F (LinearMap.range T) := by
  rw [rank_eq_finrank_range_toLin _ (bL k) (bL k), Matrix.toLin_toMatrix]

theorem rowL_ne_zero {n r : ℕ} (hn : n ≤ k + 1) (X : M r n) (i : Fin r) (hX : X.row i ≠ 0) :
    rowL hn i X ≠ 0 := by
  intro h0
  apply hX
  have hli := ((bL k).linearIndependent.comp _ (Fin.castLE_injective hn))
  rw [Fintype.linearIndependent_iff] at hli
  funext j
  exact hli (fun j => X i j) h0 j

theorem row_ne_zero_of_rank {r n : ℕ} (X : M r n) (hX : X.rank = r) (i : Fin r) :
    X.row i ≠ 0 := by
  have hli : LinearIndependent F X.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    rw [rank_eq_finrank_span_row] at hX
    exact hX.symm
  exact hli.ne_zero i

/-- The core preserver `M_{k,n} → M_{k+1}` for `n ≤ k + 1`. -/
noncomputable def Phi (hk : 2 ≤ k) {n : ℕ} (hn : n ≤ k + 1) : M k n →ₗ[F] M (k + 1) (k + 1) :=
  (LinearMap.toMatrix (bL k) (bL k)).toLinearMap ∘ₗ
    { toFun := fun X => Tmap (rowL hn ⟨k - 1, by omega⟩ X) (rowL hn ⟨0, by omega⟩ X)
      map_add' := fun X Y => by
        refine LinearMap.ext fun u => ?_
        simp only [Tmap_apply, map_add, LinearMap.add_apply]
        ring
      map_smul' := fun c X => by
        refine LinearMap.ext fun u => ?_
        rw [LinearMap.smul_apply]
        simp only [Tmap_apply, map_smul, RingHom.id_apply, Algebra.smul_def]
        ring }

theorem Phi_rank (hk : 2 ≤ k) {n : ℕ} (hn : n ≤ k + 1) (X : M k n) :
    (Phi hk hn X).rank =
      finrank F (LinearMap.range (Tmap (rowL hn ⟨k - 1, by omega⟩ X) (rowL hn ⟨0, by omega⟩ X))) :=
  rank_toMatrix (Tmap (rowL hn ⟨k - 1, by omega⟩ X) (rowL hn ⟨0, by omega⟩ X))

theorem exists_core (hk : 2 ≤ k) {n p q : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ k + 1) (hp : k + 1 ≤ p)
    (hq : k + 1 ≤ q) : HasRankRaisingPreserver k n p q k := by
  have hA : emb (k + 1) p * emb p (k + 1) = 1 := by
    rw [emb_mul_emb (k + 1) p (k + 1) (by omega), emb_self]
  have hB : emb (k + 1) q * emb q (k + 1) = 1 := by
    rw [emb_mul_emb (k + 1) q (k + 1) (by omega), emb_self]
  have hpad : ∀ Y : M (k + 1) (k + 1), (emb p (k + 1) * Y * emb (k + 1) q).rank = Y.rank :=
    rank_mul_mul_of_inv hA hB
  refine ⟨mulLR (emb p (k + 1)) (emb (k + 1) q) ∘ₗ Phi hk hn, fun X hX => ?_, ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, mulLR_apply]
    rw [hpad, Phi_rank]
    exact finrank_range_Tmap _ _ (rowL_ne_zero hn X _ (row_ne_zero_of_rank X hX _))
      (rowL_ne_zero hn X _ (row_ne_zero_of_rank X hX _))
  · let w : Fin n → F := fun j => if (j : ℕ) = 0 then 1 else 0
    have hw : w ≠ 0 := fun h => by simpa [w] using congrFun h ⟨0, by omega⟩
    let E : M k n := Matrix.of fun i => if i = (⟨k - 1, by omega⟩ : Fin k) then w else 0
    have hrow : ∀ i, E.row i = if i = (⟨k - 1, by omega⟩ : Fin k) then w else 0 := fun i => rfl
    refine ⟨E, ?_, ?_⟩
    · have : E.rank ≤ 1 := by
        rw [rank_eq_finrank_span_row]
        calc finrank F (Submodule.span F (Set.range E.row)) ≤ finrank F (F ∙ w) := by
              apply Submodule.finrank_mono
              rw [Submodule.span_le]
              rintro _ ⟨i, rfl⟩
              by_cases hi : i = (⟨k - 1, by omega⟩ : Fin k)
              · rw [hrow, if_pos hi]
                exact Submodule.mem_span_singleton_self w
              · rw [hrow, if_neg hi]
                exact Submodule.zero_mem _
          _ = 1 := finrank_span_singleton hw
      omega
    · simp only [LinearMap.coe_comp, Function.comp_apply, mulLR_apply]
      rw [hpad, Phi_rank]
      have h0 : rowL hn ⟨0, by omega⟩ E = 0 := by
        have : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
          intro h
          rw [Fin.mk.injEq] at h
          omega
        show ∑ j, E ⟨0, by omega⟩ j • bL k (Fin.castLE hn j) = 0
        simp [E, this]
      have h1 : rowL hn ⟨k - 1, by omega⟩ E = bL k (Fin.castLE hn ⟨0, by omega⟩) := by
        show ∑ j, E ⟨k - 1, by omega⟩ j • bL k (Fin.castLE hn j) = _
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [E, w]
        · intro j _ hj
          have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          simp [E, w, this]
        · simp
      rw [h0, h1, finrank_range_Tmap_inj _ ((bL k).ne_zero _)]
      omega

/-- Existence for `(m, n) = (k, k + 1)`. -/
theorem exists_k_k_succ {k p q : ℕ} (hk : 2 ≤ k) (hp : k + 1 ≤ p) (hq : k + 1 ≤ q) :
    HasRankRaisingPreserver k (k + 1) p q k :=
  exists_core hk (by omega) le_rfl hp hq

/-- Existence for `(m, n) = (k + 1, k)`. -/
theorem exists_k_succ_k {k p q : ℕ} (hk : 2 ≤ k) (hp : k + 1 ≤ p) (hq : k + 1 ≤ q) :
    HasRankRaisingPreserver (k + 1) k p q k :=
  (exists_k_k_succ hk hp hq).transpose

/-- Existence for `(m, n) = (k, k)` (Huang's Example 3.6 shape). -/
theorem exists_k_k {k p q : ℕ} (hk : 2 ≤ k) (hp : k + 1 ≤ p) (hq : k + 1 ≤ q) :
    HasRankRaisingPreserver k k p q k :=
  exists_core hk (by omega) (by omega) hp hq

end Existence

/-! ## Part 3: the square shapes `(3, 3, 2)` and `(4, 4, 3)` -/

/-- `t ↦ ∑ j, t j • G j`. -/
def flatOf {a b d : ℕ} (G : Fin d → M a b) : (Fin d → F) →ₗ[F] M a b where
  toFun t := ∑ j, t j • G j
  map_add' t u := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c t := by simp [Finset.smul_sum, smul_smul]

/-- Over `F₂` the kernel of a square matrix `X` has `2 ^ (N - rank X)` elements. -/
theorem kerCard {N : ℕ} (X : M N N) :
    (Finset.univ.filter fun (v : Fin N → F) => X *ᵥ v = 0).card = 2 ^ (N - X.rank) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : Nat.card (LinearMap.ker X.mulVecLin) = 2 ^ finrank F (LinearMap.ker X.mulVecLin) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  have h3 : Nat.card (LinearMap.ker X.mulVecLin) =
      (Finset.univ.filter fun (v : Fin N → F) => X *ᵥ v = 0).card :=
    Nat.subtype_card _ (fun v => by simp)
  rw [← h3, h2]
  congr 1
  exact Nat.eq_sub_of_add_eq' h1

theorem rank_bounds_of_kerCard {N lo hi : ℕ} (X : M N N) (hlo : lo ≤ hi) (hhi : hi ≤ N)
    (h : 2 ^ (N - hi) ≤ (Finset.univ.filter fun (v : Fin N → F) => X *ᵥ v = 0).card ∧
      (Finset.univ.filter fun (v : Fin N → F) => X *ᵥ v = 0).card ≤ 2 ^ (N - lo)) :
    lo ≤ X.rank ∧ X.rank ≤ hi := by
  rw [kerCard] at h
  have hr : X.rank ≤ N := by simpa using rank_le_card_height X
  have h1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h.1
  have h2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h.2
  omega

theorem rank_of_kerCard_eq {N r : ℕ} (X : M N N) (hr : r ≤ N)
    (h : (Finset.univ.filter fun (v : Fin N → F) => X *ᵥ v = 0).card = 2 ^ (N - r)) :
    X.rank = r := by
  have := rank_bounds_of_kerCard X le_rfl hr ⟨h.ge, h.le⟩
  omega

theorem flat_bounds {N d lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ N) (C : M N N)
    (G : Fin d → M N N)
    (h : ∀ t : Fin d → F, t ≠ 0 →
      2 ^ (N - hi) ≤
          (Finset.univ.filter fun (v : Fin N → F) => (C + ∑ j, t j • G j) *ᵥ v = 0).card ∧
        (Finset.univ.filter fun (v : Fin N → F) => (C + ∑ j, t j • G j) *ᵥ v = 0).card ≤
          2 ^ (N - lo)) :
    ∀ t, t ≠ 0 → lo ≤ (C + flatOf G t).rank ∧ (C + flatOf G t).rank ≤ hi :=
  fun t ht => rank_bounds_of_kerCard (C + flatOf G t) hlo hhi (h t ht)

/-! Explicit flats. `Iso2` and `Iso3` pass through a matrix of rank `k - 1` and all their other
points have rank `k`; `Low2`, `One3`, `Low3` pass through rank `s ≤ k - 2` and all their other
points have rank in `(s, k]`. Each flat has dimension `k + 2`. -/

/-- Base point of the `Iso2` flat. -/
def CIso2 : M 3 3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- Generators of the `Iso2` flat. -/
def GIso2 : Fin 4 → M 3 3 :=
  ![!![0, 0, 1; 1, 0, 1; 0, 1, 1],
    !![1, 0, 1; 1, 1, 0; 1, 1, 1],
    !![0, 0, 1; 0, 0, 1; 1, 0, 1],
    !![0, 1, 0; 0, 0, 1; 0, 0, 0]]

/-- Base point of the `Low2` flat. -/
def CLow2 : M 3 3 := !![0, 0, 0; 0, 0, 0; 0, 0, 0]

/-- Generators of the `Low2` flat. -/
def GLow2 : Fin 4 → M 3 3 :=
  ![!![0, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 1],
    !![0, 1, 0; 0, 0, 0; 0, 0, 0]]

/-- Base point of the `Iso3` flat. -/
def CIso3 : M 4 4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Generators of the `Iso3` flat. -/
def GIso3 : Fin 5 → M 4 4 :=
  ![!![1, 0, 1, 1; 1, 0, 0, 1; 1, 1, 0, 1; 0, 1, 0, 1],
    !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 0, 1, 1, 0],
    !![1, 1, 0, 1; 1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 1],
    !![0, 1, 0, 1; 1, 0, 1, 1; 1, 1, 1, 0; 1, 1, 0, 1],
    !![1, 0, 1, 0; 1, 1, 1, 1; 1, 0, 1, 1; 0, 0, 0, 1]]

/-- Base point of the `One3` flat. -/
def COne3 : M 4 4 := !![1, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Generators of the `One3` flat. -/
def GOne3 : Fin 5 → M 4 4 :=
  ![!![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1],
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

/-- Base point of the `Low3` flat. -/
def CLow3 : M 4 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Generators of the `Low3` flat. -/
def GLow3 : Fin 5 → M 4 4 :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1],
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

theorem Iso2_check : ∀ t : Fin 4 → F, t ≠ 0 →
    2 ^ (3 - 2) ≤ (Finset.univ.filter fun (v : Fin 3 → F) =>
        (CIso2 + ∑ j, t j • GIso2 j) *ᵥ v = 0).card ∧
      (Finset.univ.filter fun (v : Fin 3 → F) =>
        (CIso2 + ∑ j, t j • GIso2 j) *ᵥ v = 0).card ≤ 2 ^ (3 - 2) := by
  decide

theorem CIso2_rank : (CIso2).rank = 1 :=
  rank_of_kerCard_eq _ (by norm_num) (by decide)

theorem Low2_check : ∀ t : Fin 4 → F, t ≠ 0 →
    2 ^ (3 - 2) ≤ (Finset.univ.filter fun (v : Fin 3 → F) =>
        (CLow2 + ∑ j, t j • GLow2 j) *ᵥ v = 0).card ∧
      (Finset.univ.filter fun (v : Fin 3 → F) =>
        (CLow2 + ∑ j, t j • GLow2 j) *ᵥ v = 0).card ≤ 2 ^ (3 - 1) := by
  decide

theorem CLow2_rank : (CLow2).rank = 0 :=
  rank_of_kerCard_eq _ (by norm_num) (by decide)

theorem Iso3_check : ∀ t : Fin 5 → F, t ≠ 0 →
    2 ^ (4 - 3) ≤ (Finset.univ.filter fun (v : Fin 4 → F) =>
        (CIso3 + ∑ j, t j • GIso3 j) *ᵥ v = 0).card ∧
      (Finset.univ.filter fun (v : Fin 4 → F) =>
        (CIso3 + ∑ j, t j • GIso3 j) *ᵥ v = 0).card ≤ 2 ^ (4 - 3) := by
  decide

theorem CIso3_rank : (CIso3).rank = 2 :=
  rank_of_kerCard_eq _ (by norm_num) (by decide)

theorem One3_check : ∀ t : Fin 5 → F, t ≠ 0 →
    2 ^ (4 - 3) ≤ (Finset.univ.filter fun (v : Fin 4 → F) =>
        (COne3 + ∑ j, t j • GOne3 j) *ᵥ v = 0).card ∧
      (Finset.univ.filter fun (v : Fin 4 → F) =>
        (COne3 + ∑ j, t j • GOne3 j) *ᵥ v = 0).card ≤ 2 ^ (4 - 2) := by
  decide

theorem COne3_rank : (COne3).rank = 1 :=
  rank_of_kerCard_eq _ (by norm_num) (by decide)

theorem Low3_check : ∀ t : Fin 5 → F, t ≠ 0 →
    2 ^ (4 - 3) ≤ (Finset.univ.filter fun (v : Fin 4 → F) =>
        (CLow3 + ∑ j, t j • GLow3 j) *ᵥ v = 0).card ∧
      (Finset.univ.filter fun (v : Fin 4 → F) =>
        (CLow3 + ∑ j, t j • GLow3 j) *ᵥ v = 0).card ≤ 2 ^ (4 - 1) := by
  decide

theorem CLow3_rank : (CLow3).rank = 0 :=
  rank_of_kerCard_eq _ (by norm_num) (by decide)

theorem van_square_two (L : M 3 3 →ₗ[F] M (2 + 1) (2 + 1))
    (hL : ∀ Y : M 3 3, Y.rank = 2 → (L Y).det = 0) :
    ∀ Y : M 3 3, Y.rank < 2 → (L Y).det = 0 := by
  obtain ⟨g, hg, hgY⟩ := exists_poly_det L
  have V2 : ∀ Y : M 3 3, Y.rank = 2 → evalM Y g = 0 := fun Y hY => by
    rw [hgY]; exact hL Y hY
  have V1 : ∀ Y : M 3 3, Y.rank = 1 → evalM Y g = 0 :=
    vanish_step g (by omega) CIso2 (flatOf GIso2) CIso2_rank (fun r => 2 ≤ r ∧ r ≤ 2)
      (flat_bounds (by norm_num) (by norm_num) CIso2 GIso2 Iso2_check)
      (fun Y hY => by obtain ⟨h1, h2⟩ := hY; exact V2 Y (by omega))
  have V0 : ∀ Y : M 3 3, Y.rank = 0 → evalM Y g = 0 :=
    vanish_step g (by omega) CLow2 (flatOf GLow2) CLow2_rank (fun r => 1 ≤ r ∧ r ≤ 2)
      (flat_bounds (by norm_num) (by norm_num) CLow2 GLow2 Low2_check)
      (fun Y hY => by
        obtain ⟨h1, h2⟩ := hY
        rcases (by omega : Y.rank = 1 ∨ Y.rank = 2) with h | h
        · exact V1 Y h
        · exact V2 Y h)
  intro Y hY
  rw [← hgY]
  rcases (by omega : Y.rank = 0 ∨ Y.rank = 1) with h | h
  · exact V0 Y h
  · exact V1 Y h

theorem van_square_three (L : M 4 4 →ₗ[F] M (3 + 1) (3 + 1))
    (hL : ∀ Y : M 4 4, Y.rank = 3 → (L Y).det = 0) :
    ∀ Y : M 4 4, Y.rank < 3 → (L Y).det = 0 := by
  obtain ⟨g, hg, hgY⟩ := exists_poly_det L
  have V3 : ∀ Y : M 4 4, Y.rank = 3 → evalM Y g = 0 := fun Y hY => by
    rw [hgY]; exact hL Y hY
  have V2 : ∀ Y : M 4 4, Y.rank = 2 → evalM Y g = 0 :=
    vanish_step g (by omega) CIso3 (flatOf GIso3) CIso3_rank (fun r => 3 ≤ r ∧ r ≤ 3)
      (flat_bounds (by norm_num) (by norm_num) CIso3 GIso3 Iso3_check)
      (fun Y hY => by obtain ⟨h1, h2⟩ := hY; exact V3 Y (by omega))
  have V1 : ∀ Y : M 4 4, Y.rank = 1 → evalM Y g = 0 :=
    vanish_step g (by omega) COne3 (flatOf GOne3) COne3_rank (fun r => 2 ≤ r ∧ r ≤ 3)
      (flat_bounds (by norm_num) (by norm_num) COne3 GOne3 One3_check)
      (fun Y hY => by
        obtain ⟨h1, h2⟩ := hY
        rcases (by omega : Y.rank = 2 ∨ Y.rank = 3) with h | h
        · exact V2 Y h
        · exact V3 Y h)
  have V0 : ∀ Y : M 4 4, Y.rank = 0 → evalM Y g = 0 :=
    vanish_step g (by omega) CLow3 (flatOf GLow3) CLow3_rank (fun r => 1 ≤ r ∧ r ≤ 3)
      (flat_bounds (by norm_num) (by norm_num) CLow3 GLow3 Low3_check)
      (fun Y hY => by
        obtain ⟨h1, h2⟩ := hY
        rcases (by omega : Y.rank = 1 ∨ Y.rank = 2 ∨ Y.rank = 3) with h | h | h
        · exact V1 Y h
        · exact V2 Y h
        · exact V3 Y h)
  intro Y hY
  rw [← hgY]
  rcases (by omega : Y.rank = 0 ∨ Y.rank = 1 ∨ Y.rank = 2) with h | h | h
  · exact V0 Y h
  · exact V1 Y h
  · exact V2 Y h

/-- No rank-raising rank-`2` preserver on `M₃(F₂)`, for any target size. -/
theorem no_preserver_square_two (p q : ℕ) : ¬ HasRankRaisingPreserver 3 3 p q 2 :=
  no_preserver_of_det_vanishing van_square_two

/-- No rank-raising rank-`3` preserver on `M₄(F₂)`, for any target size. -/
theorem no_preserver_square_three (p q : ℕ) : ¬ HasRankRaisingPreserver 4 4 p q 3 :=
  no_preserver_of_det_vanishing van_square_three

/-! ## Combined answer -/

/-- Huang's Open Question 1 on every shape settled here: for `k ≥ 2`, `m, n ≥ k`,
`p, q ≥ k + 1`, excluding only `m = n = k + 1` with `k ≥ 4`, a rank-raising rank-`k` preserver
`M_{m,n}(F₂) → M_{p,q}(F₂)` exists iff `(m, n)` is `(k, k)`, `(k, k + 1)` or `(k + 1, k)`. -/
theorem huang_open_question_1_resolved_cases {m n p q k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m)
    (hn : k ≤ n) (hp : k + 1 ≤ p) (hq : k + 1 ≤ q) (hopen : ¬ (m = k + 1 ∧ n = k + 1 ∧ 4 ≤ k)) :
    HasRankRaisingPreserver m n p q k ↔
      (m = k ∧ n = k) ∨ (m = k ∧ n = k + 1) ∨ (m = k + 1 ∧ n = k) := by
  constructor
  · intro H
    by_contra hcon
    by_cases hbig : k + 2 ≤ max m n
    · exact no_preserver_of_max_ge_k_add_two hm hn hbig H
    · have hmn : m = k + 1 ∧ n = k + 1 := by omega
      obtain ⟨rfl, rfl⟩ := hmn
      have hk23 : k = 2 ∨ k = 3 := by omega
      rcases hk23 with rfl | rfl
      · exact no_preserver_square_two p q H
      · exact no_preserver_square_three p q H
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact exists_k_k hk hp hq
    · exact exists_k_k_succ hk hp hq
    · exact exists_k_succ_k hk hp hq

end HuangRankPreservingF2
