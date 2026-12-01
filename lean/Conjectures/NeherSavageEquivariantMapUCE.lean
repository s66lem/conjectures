import Mathlib

/-!
# Neher–Savage, Section 7.2.4: `uce((g ⊗ A)^Γ)` versus `(uce(g ⊗ A))^Γ`

E. Neher and A. Savage (arXiv:1211.1024v2, Section 7.2.4) ask whether, for a perfect
equivariant map algebra `M = (g ⊗ A)^Γ`, the canonical map
`Φ : uce(M) → (uce(g ⊗ A))^Γ` is an isomorphism. On centres `Φ` is
`φ : H₂(M) → (Ω¹_A/dA)^Γ`; its dual `φ^* : ((Ω¹_A/dA)^Γ)^* → H²(M)` sends `λ` to the class of the
Kassel cocycle `(X, Y) ↦ κ(X, Y) λ(a db)`. This file proves, in the dual (cohomological) form:

* `ker Φ ≠ 0`, infinite-dimensional, for `g = sp₄` with `g^Γ = sl₂ ⊕ sl₂`, `Γ = ℤ/2`,
  `A = ℚ[x, y, z]`, `σ(x, y, z) = (-x, y, z)` (`MI`, `MI_isPerfect`, `psiI_isLie2Cocycle`,
  `obstructionI_ker`): the cocycles `ψₙ` are linearly independent modulo coboundaries and modulo
  every Kassel-type cocycle `(X, Y) ↦ ∑ B(Xᵢⱼ, Yⱼᵢ)`.
* `ker Φ ≠ 0`, infinite-dimensional, for `so₈` with triality (`g^Γ = G₂` simple),
  `A = k[x, y, z]`, `τ(x, y, z) = (ωx, ωy, z)` (`MII`, `psiII_isLie2Cocycle`, `obstructionII_ker`),
  in the local-triality model `so₈ ≅ {(A, B, C) ∈ so₈³ : (A, B, C) · t = 0}` of the octonion
  form `t(x, y, z) = Re((xy)z)`, where triality is `σ(A, B, C) = (B, C, A)`.
* `coker Φ ≠ 0`, infinite-dimensional, for `sp₈`, `Γ = (ℤ/2)³`, `A = ℚ[x₁, x₂, u, v, z]`
  (`MIII`, `MIII_isPerfect`, `lamIII_D`, `kaehlerForm_lamIII_invariant`,
  `lamIII_linearIndependent`, `obstructionIII_vanish`): linearly independent
  `λₙ ∈ ((Ω¹_A/dA)^Γ)^*` with `φ^*(λₙ) = 0` on the nose.
* General infrastructure: Chevalley–Eilenberg 2-cocycles, central and universal central
  extensions, Lemma 3.2 (`perfect_coboundary_invariant`), Kassel's cocycles from `Ω¹_A/dA`
  (`kaehlerForm_isCyclicCocycle`, `traceKassel_isLie2Cocycle`), perfection of all `sp`-type
  equivariant map algebras with diagonal involutions (`emaSp_isPerfect`), and the fixed-locus
  restriction of `M_I` onto `g^Γ ⊗ A/I_Γ` (`restrictI_surjective`).

The identification of `H²(M)` with `H₂(M)^*` and of `ker Φ`, `coker Φ` with the cokernel and
kernel of `φ^*`, the isomorphism `g_t ≅ so₈`, and perfection of `M_II` are proved in `paper.tex`.
-/

open scoped Matrix

namespace NeherSavageEquivariantMapUCE

noncomputable section

/-! Matrix algebras are Lie algebras under the commutator bracket. -/

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ## Chevalley–Eilenberg 2-cocycles, central extensions, perfection -/

section General

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

/-- A Chevalley–Eilenberg 2-cocycle with trivial coefficients `k`. -/
def IsLie2Cocycle (ψ : L →ₗ[k] L →ₗ[k] k) : Prop :=
  (∀ x y, ψ x y = -ψ y x) ∧ ∀ x y z, ψ ⁅x, y⁆ z + ψ ⁅y, z⁆ x + ψ ⁅z, x⁆ y = 0

/-- The coboundary `(δ f)(x, y) = -f ⁅x, y⁆` of a 1-cochain `f`. -/
def coboundary (f : L →ₗ[k] k) : L →ₗ[k] L →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => -f ⁅x, y⁆)
    (fun x x' y => by simp only [add_lie, map_add, neg_add])
    (fun c x y => by simp [smul_lie])
    (fun x y y' => by simp only [lie_add, map_add, neg_add])
    (fun c x y => by simp [lie_smul])

theorem coboundary_apply (f : L →ₗ[k] k) (x y : L) : coboundary f x y = -f ⁅x, y⁆ := rfl

/-- A 2-coboundary. -/
def IsLie2Coboundary (ψ : L →ₗ[k] L →ₗ[k] k) : Prop :=
  ∃ f : L →ₗ[k] k, ψ = coboundary f

theorem coboundary_isLie2Cocycle (f : L →ₗ[k] k) : IsLie2Cocycle (coboundary f) := by
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · rw [coboundary_apply, coboundary_apply, ← lie_skew x y, map_neg, neg_neg]
  · rw [coboundary_apply, coboundary_apply, coboundary_apply, ← lie_skew ⁅x, y⁆ z,
      ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
    have h := congrArg f (lie_jacobi x y z)
    simp only [map_add, map_zero] at h
    simp only [map_neg, neg_neg]
    linear_combination h

theorem IsLie2Coboundary.isLie2Cocycle {ψ : L →ₗ[k] L →ₗ[k] k} (h : IsLie2Coboundary ψ) :
    IsLie2Cocycle ψ := by
  obtain ⟨f, rfl⟩ := h
  exact coboundary_isLie2Cocycle f

/-- Pulling a 2-cocycle back along a Lie algebra morphism gives a 2-cocycle. -/
theorem IsLie2Cocycle.comp {L' : Type*} [LieRing L'] [LieAlgebra k L']
    {ψ : L →ₗ[k] L →ₗ[k] k} (h : IsLie2Cocycle ψ) (φ : L' →ₗ⁅k⁆ L) :
    IsLie2Cocycle (ψ.compl₁₂ (φ : L' →ₗ[k] L) (φ : L' →ₗ[k] L)) := by
  refine ⟨fun x y => h.1 (φ x) (φ y), fun x y z => ?_⟩
  simpa [LieHom.map_lie] using h.2 (φ x) (φ y) (φ z)

/-- A Lie algebra is perfect if it is spanned by its brackets, i.e. `[L, L] = L`. -/
def IsPerfectLie (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L] : Prop :=
  ∀ x : L, x ∈ Submodule.span k {z : L | ∃ a b : L, ⁅a, b⁆ = z}

/-- A central extension `π : E → L`: surjective with central kernel. -/
def IsCentralExtension {E : Type*} [LieRing E] [LieAlgebra k E] (π : E →ₗ⁅k⁆ L) : Prop :=
  Function.Surjective π ∧ ∀ z : E, π z = 0 → ∀ e : E, ⁅z, e⁆ = 0

/-- A universal central extension: a central extension with a unique morphism to every
central extension (in the same universe). -/
def IsUniversalCentralExtension.{u} {E : Type u} [LieRing E] [LieAlgebra k E] (π : E →ₗ⁅k⁆ L) :
    Prop :=
  IsCentralExtension π ∧
    ∀ (E' : Type u) [LieRing E'] [LieAlgebra k E'] (π' : E' →ₗ⁅k⁆ L),
      IsCentralExtension π' → ∃! φ : E →ₗ⁅k⁆ E', π'.comp φ = π

/-- Perfect-coboundary invariance (Lemma 3.2): if `L` is perfect and `δ f` is invariant under
`ad X`, then `f` is invariant under `ad X`. -/
theorem perfect_coboundary_invariant (hL : IsPerfectLie k L) (f : L →ₗ[k] k) (X : L)
    (hX : ∀ u v : L, f ⁅⁅X, u⁆, v⁆ + f ⁅u, ⁅X, v⁆⁆ = 0) (w : L) : f ⁅X, w⁆ = 0 := by
  let g : L →ₗ[k] k := f.comp (LieAlgebra.ad k L X)
  have hs : Submodule.span k {z : L | ∃ a b : L, ⁅a, b⁆ = z} ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, g, LinearMap.comp_apply,
      LieAlgebra.ad_apply]
    rw [leibniz_lie, map_add]
    exact hX u v
  have := hs (hL w)
  simpa [g] using this

/-- Perfection of a Lie subalgebra from a span statement in the ambient algebra. -/
theorem isPerfectLie_of_span {M : LieSubalgebra k L}
    (h : ∀ x ∈ M, x ∈ Submodule.span k {z : L | ∃ a ∈ M, ∃ b ∈ M, ⁅a, b⁆ = z}) :
    IsPerfectLie k M := by
  intro x
  have hle : Submodule.span k {z : L | ∃ a ∈ M, ∃ b ∈ M, ⁅a, b⁆ = z} ≤
      (Submodule.span k {z : M | ∃ a b : M, ⁅a, b⁆ = z}).map (M.incl : M →ₗ[k] L) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨⁅⟨a, ha⟩, ⟨b, hb⟩⁆, Submodule.subset_span ⟨_, _, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle (h x x.2)
  have : y = x := Subtype.ext hyx
  rwa [← this]

end General

/-! ## Trace–Kassel cocycles on matrix current algebras -/

section TraceKassel

variable {k R n : Type*} [CommRing k] [CommRing R] [Algebra k R] [Fintype n]

/-- Cyclic 1-cocycles on a commutative algebra (Kassel): skew-symmetric bilinear forms with
`B(ab, c) + B(bc, a) + B(ca, b) = 0`. -/
def IsCyclicCocycle (B : R →ₗ[k] R →ₗ[k] k) : Prop :=
  (∀ a b, B a b = -B b a) ∧ ∀ a b c, B (a * b) c + B (b * c) a + B (c * a) b = 0

/-- The Kassel cocycle attached to a bilinear form `B` on `R`, using the trace form:
`(X, Y) ↦ ∑ᵢⱼ B(Xᵢⱼ, Yⱼᵢ)`. For `B = B_λ` this is `κ(X, Y) λ(a db)` on pure tensors. -/
def traceKassel (B : R →ₗ[k] R →ₗ[k] k) : Matrix n n R →ₗ[k] Matrix n n R →ₗ[k] k :=
  LinearMap.mk₂ k (fun X Y => ∑ i, ∑ j, B (X i j) (Y j i))
    (fun X X' Y => by simp [Finset.sum_add_distrib])
    (fun c X Y => by simp [Finset.mul_sum])
    (fun X Y Y' => by simp [Finset.sum_add_distrib])
    (fun c X Y => by simp [Finset.mul_sum])

theorem traceKassel_apply (B : R →ₗ[k] R →ₗ[k] k) (X Y : Matrix n n R) :
    traceKassel B X Y = ∑ i, ∑ j, B (X i j) (Y j i) := rfl

private theorem sum3_rot {M : Type*} [AddCommMonoid M] (f : n → n → n → M) :
    ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ l, ∑ i, f i j l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private theorem traceKassel_mul (B : R →ₗ[k] R →ₗ[k] k) (X Y Z : Matrix n n R) :
    traceKassel B (X * Y) Z = ∑ i, ∑ j, ∑ l, B (X i j * Y j l) (Z l i) := by
  simp only [traceKassel_apply, Matrix.mul_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem traceKassel_cyc3 {B : R →ₗ[k] R →ₗ[k] k} (hB : IsCyclicCocycle B)
    (X Y Z : Matrix n n R) :
    (∑ i, ∑ j, ∑ l, B (X i j * Y j l) (Z l i)) + (∑ i, ∑ j, ∑ l, B (Y i j * Z j l) (X l i)) +
      (∑ i, ∑ j, ∑ l, B (Z i j * X j l) (Y l i)) = 0 := by
  have h0 : ∑ i, ∑ j, ∑ l, (B (X i j * Y j l) (Z l i) + B (Y j l * Z l i) (X i j) +
      B (Z l i * X i j) (Y j l)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero
      fun l _ => hB.2 _ _ _
  simp only [Finset.sum_add_distrib] at h0
  rw [sum3_rot (fun i j l => B (Y j l * Z l i) (X i j)),
    sum3_rot (fun i j l => B (Z l i * X i j) (Y j l)),
    sum3_rot (fun j l i => B (Z l i * X i j) (Y j l))] at h0
  exact h0

/-- Kassel: for a cyclic 1-cocycle `B`, the trace–Kassel form is a 2-cocycle on `gl_n(R)`. -/
theorem traceKassel_isLie2Cocycle [DecidableEq n] {B : R →ₗ[k] R →ₗ[k] k} (hB : IsCyclicCocycle B) :
    IsLie2Cocycle (k := k) (L := Matrix n n R) (traceKassel B) := by
  refine ⟨fun X Y => ?_, fun X Y Z => ?_⟩
  · simp only [traceKassel_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hB.1 _ _
  · simp only [Ring.lie_def, map_sub, LinearMap.sub_apply, traceKassel_mul]
    have h1 := traceKassel_cyc3 hB X Y Z
    have h2 := traceKassel_cyc3 hB Y X Z
    linear_combination h1 - h2

end TraceKassel

/-! ## Cyclic cocycles from Kähler differentials and from Poisson brackets -/

section Cyclic

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The bilinear form `B_λ(a, b) = λ(a db)` attached to `λ : Ω¹_{A/k} → k`. -/
def kaehlerForm (lam : KaehlerDifferential k A →ₗ[k] k) : A →ₗ[k] A →ₗ[k] k :=
  LinearMap.mk₂ k (fun a b => lam (a • KaehlerDifferential.D k A b))
    (fun a a' b => by simp [add_smul])
    (fun c a b => by simp [smul_assoc])
    (fun a b b' => by simp)
    (fun c a b => by simp [smul_comm a c])

theorem kaehlerForm_apply (lam : KaehlerDifferential k A →ₗ[k] k) (a b : A) :
    kaehlerForm lam a b = lam (a • KaehlerDifferential.D k A b) := rfl

/-- Kassel's lemma (one direction): if `λ` vanishes on exact forms `dA`, then `B_λ` is a
cyclic 1-cocycle. -/
theorem kaehlerForm_isCyclicCocycle (lam : KaehlerDifferential k A →ₗ[k] k)
    (hlam : ∀ a, lam (KaehlerDifferential.D k A a) = 0) :
    IsCyclicCocycle (kaehlerForm lam) := by
  refine ⟨fun a b => ?_, fun a b c => ?_⟩
  · have h := hlam (a * b)
    rw [Derivation.leibniz, map_add] at h
    simp only [kaehlerForm_apply]
    linear_combination h
  · have h := hlam (a * b * c)
    rw [Derivation.leibniz, Derivation.leibniz, smul_add, smul_smul, smul_smul, map_add,
      map_add, mul_comm c b] at h
    simp only [kaehlerForm_apply]
    linear_combination h

/-- The Kassel cocycle `X, Y ↦ ∑ λ(Xᵢⱼ dYⱼᵢ)` on `gl_n(A)`; this is the cocycle class
`φ*(λ)` pulled back to any equivariant map algebra inside `gl_n(A)`. -/
def kasselCocycle (n : Type*) [Fintype n] [DecidableEq n]
    (lam : KaehlerDifferential k A →ₗ[k] k) : Matrix n n A →ₗ[k] Matrix n n A →ₗ[k] k :=
  traceKassel (kaehlerForm lam)

theorem kasselCocycle_isLie2Cocycle (n : Type*) [Fintype n] [DecidableEq n]
    (lam : KaehlerDifferential k A →ₗ[k] k)
    (hlam : ∀ a, lam (KaehlerDifferential.D k A a) = 0) :
    IsLie2Cocycle (k := k) (L := Matrix n n A) (kasselCocycle n lam) :=
  traceKassel_isLie2Cocycle (kaehlerForm_isCyclicCocycle lam hlam)

end Cyclic

section Poisson

open MvPolynomial

variable {k σ : Type*} [CommRing k]

/-- `(a, b) ↦ ℓ(∂ᵢa ∂ⱼb - ∂ⱼa ∂ᵢb)`: a linear functional of a Poisson bracket. -/
def poissonForm (i j : σ) (ℓ : MvPolynomial σ k →ₗ[k] k) :
    MvPolynomial σ k →ₗ[k] MvPolynomial σ k →ₗ[k] k :=
  ((LinearMap.mul k (MvPolynomial σ k)).compl₁₂ (pderiv i).toLinearMap (pderiv j).toLinearMap -
    (LinearMap.mul k (MvPolynomial σ k)).compl₁₂ (pderiv j).toLinearMap
      (pderiv i).toLinearMap).compr₂ ℓ

theorem poissonForm_apply (i j : σ) (ℓ : MvPolynomial σ k →ₗ[k] k) (a b : MvPolynomial σ k) :
    poissonForm i j ℓ a b = ℓ (pderiv i a * pderiv j b - pderiv j a * pderiv i b) := rfl

theorem poissonForm_isCyclicCocycle (i j : σ) (ℓ : MvPolynomial σ k →ₗ[k] k) :
    IsCyclicCocycle (poissonForm i j ℓ) := by
  refine ⟨fun a b => ?_, fun a b c => ?_⟩
  · rw [poissonForm_apply, poissonForm_apply, ← map_neg]
    congr 1
    ring
  · rw [poissonForm_apply, poissonForm_apply, poissonForm_apply, ← map_add, ← map_add]
    convert map_zero ℓ using 2
    simp only [pderiv_mul]
    ring

/-- Mixed second derivatives commute. -/
theorem pderiv_comm [DecidableEq σ] (i j : σ) (p : MvPolynomial σ k) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m hp =>
    by_cases hi : m = i <;> by_cases hj : m = j
    · subst hi; subst hj; rfl
    · subst hi
      simp [pderiv_X_of_ne hj, hp, add_comm]
    · subst hj
      simp [pderiv_X_of_ne hi, hp, add_comm]
    · simp [pderiv_X_of_ne hi, pderiv_X_of_ne hj, hp]

/-- The diagonal substitution `Xᵢ ↦ cᵢ Xᵢ`. -/
def scaleHom (c : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => C (c i) * X i

theorem scaleHom_X (c : σ → k) (i : σ) : scaleHom c (X i) = C (c i) * X i := by
  simp [scaleHom]

/-- `∂ⱼ (p(cX)) = cⱼ (∂ⱼ p)(cX)`. -/
theorem pderiv_scaleHom [DecidableEq σ] (c : σ → k) (j : σ) (p : MvPolynomial σ k) :
    pderiv j (scaleHom c p) = C (c j) * scaleHom c (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleHom]
  | add p q hp hq => simp [hp, hq, mul_add]
  | mul_X p m hp =>
    have e1 : pderiv j (scaleHom c (p * X m)) = C (c j) * scaleHom c (pderiv j p) *
        (C (c m) * X m) + scaleHom c p * (C (c m) * pderiv j (X m)) := by
      rw [map_mul, scaleHom_X, pderiv_mul, hp, pderiv_C_mul]
    have e2 : scaleHom c (pderiv j (p * X m)) = scaleHom c (pderiv j p) * (C (c m) * X m) +
        scaleHom c p * scaleHom c (pderiv j (X m)) := by
      rw [pderiv_mul, map_add, map_mul, map_mul, scaleHom_X]
    rw [e1, e2]
    by_cases hm : m = j
    · subst hm
      simp only [pderiv_X_self, map_one]
      ring
    · simp only [pderiv_X_of_ne hm, map_zero]
      ring

end Poisson

/-! ## Equivariant map algebras inside `sp(l ⊕ l)` over a commutative `ℚ`-algebra -/

section SpEMA

variable {l ι A : Type*} [Fintype l] [DecidableEq l] [CommRing A] [Algebra ℚ A]

/-- `X ∈ sp_{2|l|}(A)`, i.e. `Xᵀ J = J (-X)` for the canonical `J`. -/
def IsSp (X : Matrix (l ⊕ l) (l ⊕ l) A) : Prop :=
  Xᵀ * Matrix.J l A = Matrix.J l A * -X

omit [Algebra ℚ A] in
theorem isSp_iff_mem_sp (X : Matrix (l ⊕ l) (l ⊕ l) A) :
    IsSp X ↔ X ∈ LieAlgebra.Symplectic.sp l A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  rfl

omit [Algebra ℚ A] in
theorem transpose_mul_J_inl (X : Matrix (l ⊕ l) (l ⊕ l) A) (p : l ⊕ l) (b : l) :
    (Xᵀ * Matrix.J l A) p (Sum.inl b) = X (Sum.inr b) p := by
  simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [Algebra ℚ A] in
theorem transpose_mul_J_inr (X : Matrix (l ⊕ l) (l ⊕ l) A) (p : l ⊕ l) (b : l) :
    (Xᵀ * Matrix.J l A) p (Sum.inr b) = -X (Sum.inl b) p := by
  simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [Algebra ℚ A] in
theorem J_mul_neg_inl (X : Matrix (l ⊕ l) (l ⊕ l) A) (a : l) (q : l ⊕ l) :
    (Matrix.J l A * -X) (Sum.inl a) q = X (Sum.inr a) q := by
  simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [Algebra ℚ A] in
theorem J_mul_neg_inr (X : Matrix (l ⊕ l) (l ⊕ l) A) (a : l) (q : l ⊕ l) :
    (Matrix.J l A * -X) (Sum.inr a) q = -X (Sum.inl a) q := by
  simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [Algebra ℚ A] in
/-- Entrywise description of `sp`. -/
theorem isSp_iff (X : Matrix (l ⊕ l) (l ⊕ l) A) : IsSp X ↔
    (∀ a b, X (Sum.inr b) (Sum.inl a) = X (Sum.inr a) (Sum.inl b)) ∧
    (∀ a b, -X (Sum.inl b) (Sum.inl a) = X (Sum.inr a) (Sum.inr b)) ∧
    (∀ a b, X (Sum.inr b) (Sum.inr a) = -X (Sum.inl a) (Sum.inl b)) ∧
    (∀ a b, -X (Sum.inl b) (Sum.inr a) = -X (Sum.inl a) (Sum.inr b)) := by
  rw [IsSp, ← Matrix.ext_iff]
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · have := h (Sum.inl a) (Sum.inl b)
      rwa [transpose_mul_J_inl, J_mul_neg_inl] at this
    · have := h (Sum.inl a) (Sum.inr b)
      rwa [transpose_mul_J_inr, J_mul_neg_inl] at this
    · have := h (Sum.inr a) (Sum.inl b)
      rwa [transpose_mul_J_inl, J_mul_neg_inr] at this
    · have := h (Sum.inr a) (Sum.inr b)
      rwa [transpose_mul_J_inr, J_mul_neg_inr] at this
  · rintro ⟨h1, h2, h3, h4⟩ p q
    rcases p with a | a <;> rcases q with b | b
    · rw [transpose_mul_J_inl, J_mul_neg_inl]; exact h1 a b
    · rw [transpose_mul_J_inr, J_mul_neg_inl]; exact h2 a b
    · rw [transpose_mul_J_inl, J_mul_neg_inr]; exact h3 a b
    · rw [transpose_mul_J_inr, J_mul_neg_inr]; exact h4 a b

/-- The block sign `Sum.elim d d` of the inner automorphism `Ad(diag(d, d))` of `sp`. -/
def dd (d : ι → l → ℚ) (a : ι) : l ⊕ l → ℚ := Sum.elim (d a) (d a)

omit [Fintype l] [DecidableEq l] in
theorem dd_mul_self {d : ι → l → ℚ} (hd : ∀ a i, d a i * d a i = 1) (a : ι) (p : l ⊕ l) :
    dd d a p * dd d a p = 1 := by
  rcases p with i | i <;> exact hd a i

/-- The equivariant map algebra `(sp(l ⊕ l) ⊗ A)^Γ` for `Γ` generated by the commuting
involutions `X ↦ Ad(diag(dₐ, dₐ)) (τₐ X)`: an entry `Xₚq` must have `τₐ`-parity
`dd a p * dd a q`. -/
def emaSp (τ : ι → A →ₐ[ℚ] A) (d : ι → l → ℚ) (hd : ∀ a i, d a i * d a i = 1) :
    LieSubalgebra ℚ (Matrix (l ⊕ l) (l ⊕ l) A) where
  carrier := {X | IsSp X ∧ ∀ a p q, τ a (X p q) = (dd d a p * dd d a q) • X p q}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨?_, fun a p q => ?_⟩
    · rw [isSp_iff_mem_sp] at hX hY ⊢
      exact add_mem hX hY
    · simp [hX', hY', smul_add]
  zero_mem' := ⟨by simp [IsSp], fun a p q => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    refine ⟨?_, fun a p q => ?_⟩
    · rw [isSp_iff_mem_sp] at hX ⊢
      rw [← algebraMap_smul A c X]
      exact (LieAlgebra.Symplectic.sp l A).smul_mem _ hX
    · simp [hX', smul_comm c]
  lie_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨?_, fun a p q => ?_⟩
    · rw [isSp_iff_mem_sp] at hX hY ⊢
      exact (LieAlgebra.Symplectic.sp l A).lie_mem hX hY
    · simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul,
        hX', hY', smul_sub, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_ <;>
        rw [smul_mul_smul_comm] <;> congr 1 <;>
        linear_combination (dd d a p * dd d a q) * dd_mul_self hd a r

theorem mem_emaSp {τ : ι → A →ₐ[ℚ] A} {d : ι → l → ℚ} {hd : ∀ a i, d a i * d a i = 1}
    (X : Matrix (l ⊕ l) (l ⊕ l) A) :
    X ∈ emaSp τ d hd ↔ IsSp X ∧ ∀ a p q, τ a (X p q) = (dd d a p * dd d a q) • X p q :=
  Iff.rfl

/-- Weights for the regular element `H = diag(w, -w)` of `sp`. -/
def wt (n : ℕ) : Fin n ⊕ Fin n → ℚ := Sum.elim (fun i => (i : ℚ) + 1) (fun i => -((i : ℚ) + 1))

theorem wt_inl (n : ℕ) (i : Fin n) : wt n (Sum.inl i) = (i : ℚ) + 1 := rfl

theorem wt_inr (n : ℕ) (i : Fin n) : wt n (Sum.inr i) = -((i : ℚ) + 1) := rfl

theorem wt_injective (n : ℕ) : Function.Injective (wt n) := by
  intro p q h
  rcases p with i | i <;> rcases q with j | j <;> simp only [wt, Sum.elim_inl, Sum.elim_inr] at h
  · congr 1; exact Fin.ext (by exact_mod_cast (add_right_cancel h))
  · have : (0 : ℚ) ≤ i := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ j := Nat.cast_nonneg _
    linarith
  · have : (0 : ℚ) ≤ i := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ j := Nat.cast_nonneg _
    linarith
  · congr 1; exact Fin.ext (by exact_mod_cast (add_right_cancel (neg_inj.mp h)))

/-- Every equivariant map algebra `emaSp` with `l = Fin n` is perfect: with the regular
diagonal `H = diag(1, …, n, -1, …, -n)` one has
`X = [H, Y] + ∑ᵢ [E_{i, n+i}, Xᵢᵢ E_{n+i, i}]`. -/
theorem emaSp_isPerfect {n : ℕ} (τ : ι → A →ₐ[ℚ] A) (d : ι → Fin n → ℚ)
    (hd : ∀ a i, d a i * d a i = 1) : IsPerfectLie ℚ (emaSp τ d hd) := by
  classical
  apply isPerfectLie_of_span
  rintro X ⟨hXsp, hXpar⟩
  have hsp := (isSp_iff X).1 hXsp
  let H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A :=
    Matrix.diagonal fun p => algebraMap ℚ A (wt n p)
  let Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A := Matrix.of fun p q =>
    if p = q then 0 else algebraMap ℚ A ((wt n p - wt n q)⁻¹) * X p q
  let E : Fin n → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A := fun i =>
    Matrix.single (Sum.inl i) (Sum.inr i) 1
  let F : Fin n → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A := fun i =>
    Matrix.single (Sum.inr i) (Sum.inl i) (X (Sum.inl i) (Sum.inl i))
  -- membership of the four kinds of elements
  have hH : H ∈ emaSp τ d hd := by
    refine ⟨(isSp_iff H).2 ⟨?_, ?_, ?_, ?_⟩, fun a p q => ?_⟩
    · intro a b; simp [H]
    · intro a b
      by_cases h : a = b
      · subst h; simp [H, wt]
      · simp [H, h, Ne.symm h]
    · intro a b
      by_cases h : a = b
      · subst h; simp [H, wt]
      · simp [H, h, Ne.symm h]
    · intro a b; simp [H]
    · by_cases h : p = q
      · subst h; simp [H, dd_mul_self hd]
      · simp [H, h]
  have hY : Y ∈ emaSp τ d hd := by
    obtain ⟨h1, h2, h3, h4⟩ := hsp
    refine ⟨(isSp_iff Y).2 ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩,
      fun a p q => ?_⟩
    · have hw : wt n (Sum.inr b) - wt n (Sum.inl a) = wt n (Sum.inr a) - wt n (Sum.inl b) := by
        rw [wt_inl, wt_inl, wt_inr, wt_inr]; ring
      simp only [Y, Matrix.of_apply, reduceCtorEq, if_false, h1 a b, hw]
    · by_cases h : a = b
      · subst h; simp [Y]
      · simp only [Y, Matrix.of_apply, Sum.inl.injEq, Sum.inr.injEq, Ne.symm h, h, if_false]
        rw [← h2 a b]
        simp only [wt, Sum.elim_inl, Sum.elim_inr]
        rw [mul_neg]; congr 3; ring
    · by_cases h : a = b
      · subst h; simp [Y]
      · simp only [Y, Matrix.of_apply, Sum.inl.injEq, Sum.inr.injEq, Ne.symm h, h, if_false]
        rw [h3 a b]
        simp only [wt, Sum.elim_inl, Sum.elim_inr]
        rw [mul_neg]; congr 3; ring
    · have hx : X (Sum.inl b) (Sum.inr a) = X (Sum.inl a) (Sum.inr b) := neg_inj.mp (h4 a b)
      have hw : wt n (Sum.inl b) - wt n (Sum.inr a) = wt n (Sum.inl a) - wt n (Sum.inr b) := by
        rw [wt_inl, wt_inl, wt_inr, wt_inr]; ring
      simp only [Y, Matrix.of_apply, reduceCtorEq, if_false, hx, hw]
    · by_cases h : p = q
      · simp [Y, h]
      · simp only [Y, Matrix.of_apply, h, if_false, map_mul, AlgHom.commutes, hXpar a p q]
        rw [mul_smul_comm]
  have hE : ∀ i, E i ∈ emaSp τ d hd := by
    intro i
    refine ⟨(isSp_iff (E i)).2 ⟨?_, ?_, ?_, ?_⟩, fun a p q => ?_⟩
    · intro a b; simp [E]
    · intro a b; simp [E]
    · intro a b; simp [E]
    · intro a b
      simp only [E, Matrix.single_apply, Sum.inl.injEq, Sum.inr.injEq]
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    · simp only [E, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        simp [dd, hd]
      · simp
  have hF : ∀ i, F i ∈ emaSp τ d hd := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hsp
    refine ⟨(isSp_iff (F i)).2 ⟨?_, ?_, ?_, ?_⟩, fun a p q => ?_⟩
    · intro a b
      simp only [F, Matrix.single_apply, Sum.inl.injEq, Sum.inr.injEq]
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    · intro a b; simp [F]
    · intro a b; simp [F]
    · intro a b; simp [F]
    · simp only [F, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [hXpar a (Sum.inl i) (Sum.inl i)]
        simp [dd, hd]
      · simp
  -- the decomposition
  have hEF : ∀ i, ⁅E i, F i⁆ =
      Matrix.single (Sum.inl i) (Sum.inl i) (X (Sum.inl i) (Sum.inl i)) -
        Matrix.single (Sum.inr i) (Sum.inr i) (X (Sum.inl i) (Sum.inl i)) := by
    intro i
    simp only [E, F, Ring.lie_def, Matrix.single_mul_single_same, one_mul, mul_one]
  have hdecomp : X = ⁅H, Y⁆ + ∑ i, ⁅E i, F i⁆ := by
    simp only [hEF]
    ext p q
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Ring.lie_def, H, Y,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.single_apply]
    by_cases hpq : p = q
    · subst hpq
      rcases p with j | j
      · simp
      · rw [← hsp.2.1 j j]
        simp
    · have hs : (∑ i, ((if Sum.inl i = p ∧ Sum.inl i = q then X (Sum.inl i) (Sum.inl i) else 0) -
          (if Sum.inr i = p ∧ Sum.inr i = q then X (Sum.inl i) (Sum.inl i) else 0))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have e1 : ¬ (Sum.inl i = p ∧ Sum.inl i = q) := fun h => hpq (h.1.symm.trans h.2)
          have e2 : ¬ (Sum.inr i = p ∧ Sum.inr i = q) := fun h => hpq (h.1.symm.trans h.2)
          rw [if_neg e1, if_neg e2, sub_zero]
      rw [hs, add_zero, if_neg hpq]
      have hne : wt n p - wt n q ≠ 0 := sub_ne_zero.mpr ((wt_injective n).ne hpq)
      have e : algebraMap ℚ A (wt n p) * (algebraMap ℚ A ((wt n p - wt n q)⁻¹) * X p q) -
          algebraMap ℚ A ((wt n p - wt n q)⁻¹) * X p q * algebraMap ℚ A (wt n q) =
          algebraMap ℚ A ((wt n p - wt n q) * (wt n p - wt n q)⁻¹) * X p q := by
        simp only [map_mul, map_sub]; ring
      rw [e, mul_inv_cancel₀ hne, map_one, one_mul]
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨H, hH, Y, hY, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨E i, hE i, F i, hF i, rfl⟩)

end SpEMA

theorem eq_zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℚ V] {v : V} (h : v = -v) :
    v = 0 := by
  have h2 : (2 : ℚ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel v
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ## Obstruction I: `ker Φ ≠ 0` for `sp₄`, `g₀ = sl₂ ⊕ sl₂`, `A = ℚ[x, y, z]`, `x ↦ -x` -/

section ObstructionI

open MvPolynomial

/-- `ℚ[x, y, z]`, with `x, y, z = X 0, X 1, X 2`. -/
abbrev A3 : Type := MvPolynomial (Fin 3) ℚ

/-- The reflection `σ(x, y, z) = (-x, y, z)`. -/
def tauI : A3 →ₐ[ℚ] A3 := scaleHom ![-1, 1, 1]

/-- Restriction to the fixed locus `{x = 0}`. -/
def rhoI : A3 →ₐ[ℚ] A3 := aeval ![0, X 1, X 2]

/-- Block signs of `Ad(diag(1, -1, 1, -1))` on `sp₄ = sp(V₁ ⊕ V₂)`, `Vᵢ = ⟨eᵢ, fᵢ⟩`; the fixed
subalgebra is `sp(V₁) ⊕ sp(V₂) ≅ sl₂ ⊕ sl₂` (`r = 2`). -/
def dI : Unit → Fin 2 → ℚ := fun _ => ![1, -1]

theorem dI_sq (a : Unit) (i : Fin 2) : dI a i * dI a i = 1 := by
  fin_cases i <;> norm_num [dI]

/-- `M_I = (sp₄ ⊗ ℚ[x, y, z])^{ℤ/2}`. -/
def MI : LieSubalgebra ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A3) :=
  emaSp (fun _ => tauI) dI dI_sq

theorem mem_MI (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A3) :
    X ∈ MI ↔ IsSp X ∧ ∀ a p q, tauI (X p q) = (dd dI a p * dd dI a q) • X p q :=
  Iff.rfl

theorem MI_isPerfect : IsPerfectLie ℚ MI := emaSp_isPerfect _ _ _

theorem rhoI_comp_tauI : rhoI.comp tauI = rhoI := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rhoI, tauI, scaleHom]

theorem tauI_comp_rhoI : tauI.comp rhoI = rhoI := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rhoI, tauI, scaleHom]

/-- Entries of odd parity vanish on the fixed locus. -/
theorem rhoI_odd {X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A3} (hX : X ∈ MI)
    (p q : Fin 2 ⊕ Fin 2) (h : dd dI () p * dd dI () q = -1) : rhoI (X p q) = 0 := by
  have h1 := ((mem_MI X).1 hX).2 () p q
  rw [h, neg_one_smul] at h1
  have h2 := congrArg rhoI h1
  rw [← AlgHom.comp_apply, rhoI_comp_tauI, map_neg] at h2
  exact eq_zero_of_eq_neg h2

/-- Fixed-locus restriction `M_I → sp₄(ℚ[x, y, z])`, `X ↦ X|_{x = 0}`. -/
def restrictI : MI →ₗ⁅ℚ⁆ Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A3 :=
  (AlgHom.mapMatrix rhoI).toLieHom.comp MI.incl

theorem restrictI_apply (X : MI) : restrictI X = X.1.map rhoI := rfl

/-- The restriction lands in `g^Γ ⊗ (A/I_Γ)`: block-diagonal and `x`-free. -/
theorem restrictI_mem (X : MI) :
    (∀ p q, dd dI () p * dd dI () q = -1 → restrictI X p q = 0) ∧
      ∀ p q, rhoI (restrictI X p q) = restrictI X p q := by
  refine ⟨fun p q h => rhoI_odd X.2 p q h, fun p q => ?_⟩
  rw [restrictI_apply, Matrix.map_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rhoI]

/-- Theorem 1(2) for `M_I`: restriction is onto `g^Γ ⊗ (A/I_Γ)`, the block-diagonal
`sp₄`-matrices over `ℚ[y, z]`. -/
theorem restrictI_surjective (Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A3) (hZ : IsSp Z)
    (hblk : ∀ p q, dd dI () p * dd dI () q ≠ 1 → Z p q = 0)
    (hfree : ∀ p q, rhoI (Z p q) = Z p q) : ∃ X : MI, restrictI X = Z := by
  refine ⟨⟨Z, (mem_MI Z).2 ⟨hZ, fun u p q => ?_⟩⟩, ?_⟩
  · cases u
    by_cases hs : dd dI () p * dd dI () q = 1
    · rw [hs, one_smul, ← hfree p q, ← AlgHom.comp_apply, tauI_comp_rhoI]
    · rw [hblk p q hs, map_zero, smul_zero]
  · exact Matrix.ext fun p q => hfree p q

/-- The `V₂ = ⟨e₂, f₂⟩` block. -/
def blkI : Fin 2 → Fin 2 ⊕ Fin 2 := ![Sum.inl 1, Sum.inr 1]

/-- Restriction to the fixed locus followed by projection onto the second `sl₂`. -/
def resI : MI →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) A3 where
  toFun X := Matrix.of fun i j => rhoI (X.1 (blkI i) (blkI j))
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp
  map_lie' {X Y} := by
    have kx := rhoI_odd X.2
    have ky := rhoI_odd Y.2
    ext i j
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_two, map_sub, map_add, map_mul]
    fin_cases i <;> fin_cases j <;> simp [blkI, kx, ky, dd, dI]

theorem resI_apply (X : MI) (i j : Fin 2) : resI X i j = rhoI (X.1 (blkI i) (blkI j)) := rfl

/-- `ℓₙ(a) = [zⁿ] a(0, y, z)`. -/
def ellI (n : ℕ) : A3 →ₗ[ℚ] ℚ := (lcoeff ℚ (Finsupp.single 2 n)).comp rhoI.toLinearMap

/-- `Bₙ(a, b) = [zⁿ](∂_y a ∂_z b - ∂_z a ∂_y b)|_{x = 0}`: a cyclic 1-cocycle of `A/I_Γ = ℚ[y, z]`
(the functional `ā db̄ ↦ [zⁿ] (dā ∧ db̄)/(dy ∧ dz)` on `Ω¹_{ℚ[y,z]}/d`). -/
def BI (n : ℕ) : A3 →ₗ[ℚ] A3 →ₗ[ℚ] ℚ := poissonForm (1 : Fin 3) 2 (ellI n)

/-- The obstruction cocycles `ψₙ = res^*(κ ⊗ Bₙ)` on `M_I`, supported on the second `sl₂`. -/
def psiI (n : ℕ) : MI →ₗ[ℚ] MI →ₗ[ℚ] ℚ :=
  (traceKassel (BI n)).compl₁₂ resI.toLinearMap resI.toLinearMap

theorem psiI_isLie2Cocycle (n : ℕ) : IsLie2Cocycle (psiI n) :=
  (traceKassel_isLie2Cocycle (poissonForm_isCyclicCocycle (1 : Fin 3) 2 (ellI n))).comp resI

/-- `Hᵢ(a) = a (E_{eᵢ eᵢ} - E_{fᵢ fᵢ})`. -/
def HI (i : Fin 2) (a : A3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A3 :=
  Matrix.single (Sum.inl i) (Sum.inl i) a - Matrix.single (Sum.inr i) (Sum.inr i) a

theorem HI_mem (i : Fin 2) (a : A3) (ha : tauI a = a) : HI i a ∈ MI := by
  refine (mem_MI _).2 ⟨(isSp_iff _).2 ⟨fun b c => ?_, fun b c => ?_, fun b c => ?_,
    fun b c => ?_⟩, fun u p q => ?_⟩
  · simp [HI]
  · rcases eq_or_ne i b with rfl | h1 <;> rcases eq_or_ne i c with rfl | h2 <;>
      simp [HI, *]
  · rcases eq_or_ne i b with rfl | h1 <;> rcases eq_or_ne i c with rfl | h2 <;>
      simp [HI, *]
  · simp [HI]
  · by_cases hpq : p = q
    · subst hpq
      rw [dd_mul_self dI_sq u p, one_smul]
      simp only [HI, Matrix.sub_apply, Matrix.single_apply, map_sub]
      split_ifs <;> simp [ha]
    · have : HI i a p q = 0 := by
        simp only [HI, Matrix.sub_apply, Matrix.single_apply]
        rw [if_neg (fun h => hpq (h.1.symm.trans h.2)),
          if_neg (fun h => hpq (h.1.symm.trans h.2)), sub_zero]
      rw [this, map_zero, smul_zero]

theorem HI_comm (i : Fin 2) (a b : A3) : HI i a * HI i b = HI i b * HI i a := by
  simp [HI, sub_mul, mul_sub, Matrix.single_mul_single_same, mul_comm a b]

theorem traceKassel_single {n : Type*} [Fintype n] [DecidableEq n]
    (B : A3 →ₗ[ℚ] A3 →ₗ[ℚ] ℚ) (p q : n) (a b : A3) :
    traceKassel B (Matrix.single p p a) (Matrix.single q q b) = if p = q then B a b else 0 := by
  rw [traceKassel_apply]
  by_cases h : p = q
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single p, Finset.sum_eq_single p]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h'; exact absurd (Finset.mem_univ p) h'
    · intro r _ hr
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hr]
    · intro h'; exact absurd (Finset.mem_univ p) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hr : p = r
    · subst hr
      by_cases hj : p = j
      · subst hj; simp [Ne.symm h]
      · simp [Matrix.single_apply, hj]
    · simp [Matrix.single_apply, hr]

theorem kassel_HI (B : A3 →ₗ[ℚ] A3 →ₗ[ℚ] ℚ) (i : Fin 2) (a b : A3) :
    traceKassel B (HI i a) (HI i b) = B a b + B a b := by
  simp only [HI, map_sub, LinearMap.sub_apply, traceKassel_single]
  simp

theorem resI_HI0 (a : A3) (ha : tauI a = a) : resI ⟨HI 0 a, HI_mem 0 a ha⟩ = 0 := by
  ext i j
  rw [resI_apply]
  fin_cases i <;> fin_cases j <;> simp [HI, blkI]

theorem resI_HI1 (a : A3) (ha : tauI a = a) :
    resI ⟨HI 1 a, HI_mem 1 a ha⟩ =
      Matrix.single 0 0 (rhoI a) - Matrix.single 1 1 (rhoI a) := by
  ext i j
  rw [resI_apply]
  fin_cases i <;> fin_cases j <;> simp [HI, blkI]

theorem BI_test (n m : ℕ) : BI n (X 1 * X 2 ^ m) (X 2) = if m = n then 1 else 0 := by
  rw [BI, poissonForm_apply]
  simp [ellI, rhoI, MvPolynomial.coeff_X_pow, (Finsupp.single_injective _).eq_iff]

/-- **Obstruction I.** The cocycles `ψₙ` (`n ∈ ℕ`) are linearly independent modulo
coboundaries and modulo all Kassel-type cocycles `(X, Y) ↦ ∑ B(Xᵢⱼ, Yⱼᵢ)` (for *every* bilinear
`B`, in particular every `B_λ`, `λ ∈ ((Ω¹_A/dA)^Γ)^*`). Hence `coker(φ^*)` and, dually,
`ker Φ = ker(φ : H₂(M_I) → (Ω¹_A/dA)^Γ)` are infinite-dimensional. -/
theorem obstructionI_ker (s : Finset ℕ) (c : ℕ → ℚ) (B : A3 →ₗ[ℚ] A3 →ₗ[ℚ] ℚ)
    (f : MI →ₗ[ℚ] ℚ)
    (h : ∑ n ∈ s, c n • psiI n =
      (traceKassel B).compl₁₂ MI.incl.toLinearMap MI.incl.toLinearMap + coboundary f) :
    ∀ m ∈ s, c m = 0 := by
  intro m hm
  have ha : tauI (X 1 * X 2 ^ m) = X 1 * X 2 ^ m := by simp [tauI, scaleHom]
  have hb : tauI (X 2) = X 2 := by simp [tauI, scaleHom]
  have hra : rhoI (X 1 * X 2 ^ m) = X 1 * X 2 ^ m := by simp [rhoI]
  have hrb : rhoI (X 2) = X 2 := by simp [rhoI]
  let u : Fin 2 → MI := fun i => ⟨HI i (X 1 * X 2 ^ m), HI_mem i _ ha⟩
  let v : Fin 2 → MI := fun i => ⟨HI i (X 2), HI_mem i _ hb⟩
  have hbr : ∀ i, ⁅u i, v i⁆ = 0 := fun i => Subtype.ext (by
    show HI i _ * HI i _ - HI i _ * HI i _ = 0
    rw [HI_comm, sub_self])
  have e : ∀ i, (∑ n ∈ s, c n * psiI n (u i) (v i)) =
      B (X 1 * X 2 ^ m) (X 2) + B (X 1 * X 2 ^ m) (X 2) := by
    intro i
    have := congrArg (fun φ : MI →ₗ[ℚ] MI →ₗ[ℚ] ℚ => φ (u i) (v i)) h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.compl₁₂_apply, coboundary_apply, hbr, map_zero, neg_zero, add_zero] at this
    rw [this]
    exact kassel_HI B i _ _
  have e0 := e 0
  have e1 := e 1
  have p0 : ∀ n, psiI n (u 0) (v 0) = 0 := by
    intro n
    show traceKassel (BI n) (resI (u 0)) (resI (v 0)) = 0
    rw [show resI (u 0) = 0 from resI_HI0 _ ha, map_zero, LinearMap.zero_apply]
  have p1 : ∀ n, psiI n (u 1) (v 1) =
      BI n (X 1 * X 2 ^ m) (X 2) + BI n (X 1 * X 2 ^ m) (X 2) := by
    intro n
    show traceKassel (BI n) (resI (u 1)) (resI (v 1)) = _
    rw [show resI (u 1) = _ from resI_HI1 _ ha, show resI (v 1) = _ from resI_HI1 _ hb, hra,
      hrb]
    simp only [map_sub, LinearMap.sub_apply, traceKassel_single]
    simp
  simp only [p0, mul_zero, Finset.sum_const_zero] at e0
  simp only [p1, BI_test] at e1
  rw [← e0] at e1
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm,
    if_true] at e1
  linarith

/-- Obstruction I in the language of Kähler differentials. -/
theorem obstructionI_ker_kaehler (s : Finset ℕ) (c : ℕ → ℚ)
    (lam : KaehlerDifferential ℚ A3 →ₗ[ℚ] ℚ) (f : MI →ₗ[ℚ] ℚ)
    (h : ∑ n ∈ s, c n • psiI n = (kasselCocycle (Fin 2 ⊕ Fin 2) lam).compl₁₂
      MI.incl.toLinearMap MI.incl.toLinearMap + coboundary f) :
    ∀ m ∈ s, c m = 0 :=
  obstructionI_ker s c (kaehlerForm lam) f h

end ObstructionI

/-! ## Obstruction III: `coker Φ ≠ 0` for `sp₈`, `Γ = (ℤ/2)³`, `A = ℚ[x₁, x₂, u, v, z]` -/

section ObstructionIII

open MvPolynomial

/-- `ℚ[x₁, x₂, u, v, z]`, with variables `X 0, …, X 4`. -/
abbrev A5 : Type := MvPolynomial (Fin 5) ℚ

/-- The generator `γₐ` (`a = 0, 1, 2`) of `(ℤ/2)³` dual to `χ_{a+1}`: it negates `x₁` iff
`a = 0`, `x₂` iff `a = 1`, and always negates `u, v` (weight `χ* = χ₁ + χ₂ + χ₃`). -/
def tauIII (a : Fin 3) : A5 →ₐ[ℚ] A5 :=
  scaleHom ![if a = 0 then -1 else 1, if a = 1 then -1 else 1, -1, -1, 1]

/-- On `ℚ⁸ = V₀ ⊕ V₁ ⊕ V₂ ⊕ V₃` (symplectic planes), `γₐ` is `-1` on `V_{a+1}`, `1` elsewhere. -/
def dIII (a : Fin 3) (m : Fin 4) : ℚ := if m = a.succ then -1 else 1

theorem dIII_sq (a : Fin 3) (m : Fin 4) : dIII a m * dIII a m = 1 := by
  unfold dIII
  split_ifs <;> norm_num

/-- `M_III = (sp₈ ⊗ ℚ[x₁, x₂, u, v, z])^{(ℤ/2)³}`. -/
def MIII : LieSubalgebra ℚ (Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) A5) :=
  emaSp tauIII dIII dIII_sq

theorem mem_MIII (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) A5) :
    X ∈ MIII ↔ IsSp X ∧ ∀ a p q, tauIII a (X p q) = (dd dIII a p * dd dIII a q) • X p q :=
  Iff.rfl

theorem MIII_isPerfect : IsPerfectLie ℚ MIII := emaSp_isPerfect _ _ _

/-- No entry of `sp₈` has weight `χ*`: for every pair of blocks some `γₐ` acts by `+1`. -/
theorem exists_even_char (m1 m2 : Fin 4) : ∃ a : Fin 3, dIII a m1 * dIII a m2 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, (m1 = a.succ ↔ m2 = a.succ) := by
    revert m1 m2
    decide
  refine ⟨a, ?_⟩
  unfold dIII
  by_cases h1 : m1 = a.succ
  · rw [if_pos h1, if_pos (ha.mp h1)]
    norm_num
  · rw [if_neg h1, if_neg (fun h => h1 (ha.mpr h))]
    norm_num

/-- Evaluation at `x₁ = x₂ = u = v = 0`. -/
def rhoIII : A5 →ₐ[ℚ] A5 := aeval ![0, 0, 0, 0, X 4]

theorem rhoIII_comp_tauIII (a : Fin 3) : rhoIII.comp (tauIII a) = rhoIII := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rhoIII, tauIII, scaleHom]

/-- `ℓₙ(a) = [zⁿ] a(0, 0, 0, 0, z)`. -/
def ellIII (n : ℕ) : A5 →ₗ[ℚ] ℚ := (lcoeff ℚ (Finsupp.single 4 n)).comp rhoIII.toLinearMap

theorem ellIII_tau (n : ℕ) (a : Fin 3) (x : A5) : ellIII n (tauIII a x) = ellIII n x := by
  simp only [ellIII, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, rhoIII_comp_tauIII]

/-- `λₙ(ω) = [zⁿ] (∂ᵤ ω_v - ∂ᵥ ω_u)|_{x₁ = x₂ = u = v = 0}`, i.e. the `du ∧ dv`-coefficient of
`dω` along the line `{x₁ = x₂ = u = v = 0}`; a linear functional on `Ω¹_{A/ℚ}`. -/
def lamIII (n : ℕ) : KaehlerDifferential ℚ A5 →ₗ[ℚ] ℚ :=
  (ellIII n).comp
    ((pderiv (R := ℚ) (2 : Fin 5)).toLinearMap.comp
        ((pderiv (R := ℚ) (3 : Fin 5)).liftKaehlerDifferential.restrictScalars ℚ) -
      (pderiv (R := ℚ) (3 : Fin 5)).toLinearMap.comp
        ((pderiv (R := ℚ) (2 : Fin 5)).liftKaehlerDifferential.restrictScalars ℚ))

theorem lamIII_smul_D (n : ℕ) (a b : A5) :
    lamIII n (a • KaehlerDifferential.D ℚ A5 b) =
      ellIII n (pderiv 2 (a * pderiv 3 b) - pderiv 3 (a * pderiv 2 b)) := by
  simp [lamIII, Derivation.liftKaehlerDifferential_comp_D]

/-- `λₙ` vanishes on exact forms, so `λₙ ∈ (Ω¹_A/dA)^*`. -/
theorem lamIII_D (n : ℕ) (b : A5) : lamIII n (KaehlerDifferential.D ℚ A5 b) = 0 := by
  have h := lamIII_smul_D n 1 b
  rw [one_smul, one_mul, one_mul, pderiv_comm (2 : Fin 5) 3, sub_self, map_zero] at h
  exact h

theorem kaehlerForm_lamIII (n : ℕ) : kaehlerForm (lamIII n) = poissonForm 2 3 (ellIII n) := by
  refine LinearMap.ext₂ fun a b => ?_
  rw [kaehlerForm_apply, lamIII_smul_D, poissonForm_apply]
  congr 1
  rw [pderiv_mul, pderiv_mul, pderiv_comm (2 : Fin 5) 3]
  ring

theorem tauIII_poisson (a : Fin 3) (p q : A5) :
    pderiv 2 (tauIII a p) * pderiv 3 (tauIII a q) -
        pderiv 3 (tauIII a p) * pderiv 2 (tauIII a q) =
      tauIII a (pderiv 2 p * pderiv 3 q - pderiv 3 p * pderiv 2 q) := by
  have h2 : (![if a = 0 then -1 else 1, if a = 1 then -1 else 1, -1, -1, 1] : Fin 5 → ℚ) 2 =
    -1 := rfl
  have h3 : (![if a = 0 then -1 else 1, if a = 1 then -1 else 1, -1, -1, 1] : Fin 5 → ℚ) 3 =
    -1 := rfl
  simp only [tauIII, pderiv_scaleHom, map_sub, map_mul, h2, h3, map_neg, map_one]
  ring

/-- `B_{λₙ}` is `Γ`-invariant, so `λₙ ∈ ((Ω¹_A/dA)^Γ)^*`. -/
theorem kaehlerForm_lamIII_invariant (n : ℕ) (a : Fin 3) (p q : A5) :
    kaehlerForm (lamIII n) (tauIII a p) (tauIII a q) = kaehlerForm (lamIII n) p q := by
  rw [kaehlerForm_lamIII, poissonForm_apply, poissonForm_apply, tauIII_poisson, ellIII_tau]

theorem rhoIII_pderiv_even {a : Fin 3} {f : A5} (hf : tauIII a f = f) (i : Fin 5)
    (hi : i = 2 ∨ i = 3) : rhoIII (pderiv i f) = 0 := by
  have h1 : pderiv i (tauIII a f) = -tauIII a (pderiv i f) := by
    rw [tauIII, pderiv_scaleHom]
    rcases hi with rfl | rfl <;> simp
  rw [hf] at h1
  apply eq_zero_of_eq_neg
  have h2 := congrArg rhoIII h1
  rw [map_neg, ← AlgHom.comp_apply, rhoIII_comp_tauIII] at h2
  exact h2

/-- **Obstruction III.** `φ^*(λₙ) = 0`: the Kassel cocycle of `λₙ` vanishes identically on
`M_III`, because only coefficients of weight `χ*` enter `B_{λₙ}` and `sp₈` has no `χ*`-part. -/
theorem obstructionIII_vanish (n : ℕ) {X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) A5}
    (Y : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) A5) (hX : X ∈ MIII) :
    kasselCocycle (Fin 4 ⊕ Fin 4) (lamIII n) X Y = 0 := by
  rw [kasselCocycle, traceKassel_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, dd dIII a p * dd dIII a q = 1 := by
    rcases p with i | i <;> rcases q with j | j <;> exact exists_even_char i j
  have hf : tauIII a (X p q) = X p q := by
    rw [((mem_MIII X).1 hX).2 a p q, ha, one_smul]
  rw [kaehlerForm_lamIII, poissonForm_apply]
  simp only [ellIII, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_sub, map_mul,
    rhoIII_pderiv_even hf 2 (Or.inl rfl), rhoIII_pderiv_even hf 3 (Or.inr rfl), zero_mul,
    sub_zero, map_zero]

theorem lamIII_test (n m : ℕ) :
    lamIII n ((X 2 : A5) • KaehlerDifferential.D ℚ A5 (X 4 ^ m * X 3)) =
      if m = n then 1 else 0 := by
  rw [← kaehlerForm_apply, kaehlerForm_lamIII, poissonForm_apply]
  simp [ellIII, rhoIII, MvPolynomial.coeff_X_pow, (Finsupp.single_injective _).eq_iff]

/-- The functionals `λₙ ∈ ((Ω¹_A/dA)^Γ)^*` are linearly independent, so
`coker(Φ) ⊇ coker(φ)` is infinite-dimensional. -/
theorem lamIII_linearIndependent : LinearIndependent ℚ lamIII := by
  rw [linearIndependent_iff']
  intro s g hg m hm
  have h := congrArg
    (fun φ : KaehlerDifferential ℚ A5 →ₗ[ℚ] ℚ =>
      φ ((X 2 : A5) • KaehlerDifferential.D ℚ A5 (X 4 ^ m * X 3))) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, lamIII_test,
    LinearMap.zero_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm, if_true] at h
  exact h

end ObstructionIII

/-! ## Obstruction II: `ker Φ ≠ 0` for `so₈` with triality, `g^Γ = G₂` simple -/

section Triality

/-- Octonion multiplication `eᵢ eⱼ = octSgn i j • e_{octIdx i j}` in a Fano-plane basis with
`e₀ = 1`. -/
def octIdx : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- Signs of the octonion multiplication table. -/
def octSgn : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, -1, 1],
    ![1, -1, -1, 1, 1, 1, -1, -1],
    ![1, 1, -1, -1, 1, -1, 1, -1],
    ![1, -1, -1, -1, -1, 1, 1, 1],
    ![1, 1, -1, 1, -1, -1, -1, 1],
    ![1, 1, 1, -1, -1, 1, -1, -1],
    ![1, -1, 1, 1, -1, -1, 1, -1]]

/-- The trilinear form `t(eᵢ, eⱼ, eₗ) = Re((eᵢ eⱼ) eₗ)`. -/
def octT (i j l : Fin 8) : ℤ :=
  if octIdx (octIdx i j) l = 0 then octSgn i j * octSgn (octIdx i j) l else 0

theorem octT_cyclic : ∀ i j l : Fin 8, octT i j l = octT j l i := by decide

theorem octT_p0 : ∀ p l : Fin 8,
    octT p 0 l = if p = l then (if l = 0 then 1 else -1) else 0 := by
  decide

theorem octT_0p : ∀ p l : Fin 8,
    octT 0 p l = if p = l then (if l = 0 then 1 else -1) else 0 := by
  decide

theorem octT_00 : ∀ p : Fin 8, octT 0 0 p = if p = 0 then 1 else 0 := by decide

/-- Index set of `k⁸ ⊕ k⁸ ⊕ k⁸` (the vector and two half-spin representations of `so₈`). -/
abbrev Ix : Type := Fin 3 × Fin 8

variable {R : Type*} [CommRing R]

/-- The `a`-th diagonal `8 × 8` block. -/
def blk (X : Matrix Ix Ix R) (a : Fin 3) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j => X (a, i) (a, j)

omit [CommRing R] in
theorem blk_apply (X : Matrix Ix Ix R) (a : Fin 3) (i j : Fin 8) :
    blk X a i j = X (a, i) (a, j) :=
  rfl

/-- Arrays `T i j l`, for trilinear forms on `R⁸`. -/
abbrev Arr (R : Type*) : Type _ := Fin 8 → Fin 8 → Fin 8 → R

/-- `(M · T)(eᵢ, eⱼ, eₗ) = T(M eᵢ, eⱼ, eₗ)`. -/
def s1 (M : Matrix (Fin 8) (Fin 8) R) (T : Arr R) : Arr R := fun i j l => ∑ p, M p i * T p j l
/-- `T(eᵢ, M eⱼ, eₗ)`. -/
def s2 (M : Matrix (Fin 8) (Fin 8) R) (T : Arr R) : Arr R := fun i j l => ∑ p, M p j * T i p l
/-- `T(eᵢ, eⱼ, M eₗ)`. -/
def s3 (M : Matrix (Fin 8) (Fin 8) R) (T : Arr R) : Arr R := fun i j l => ∑ p, M p l * T i j p

/-- `(A, B, C) · T = T(A·, ·, ·) + T(·, B·, ·) + T(·, ·, C·)`. -/
def act (X : Matrix Ix Ix R) (T : Arr R) : Arr R :=
  s1 (blk X 0) T + s2 (blk X 1) T + s3 (blk X 2) T

/-- The octonion form `t` as an array over `R`. -/
def tArr : Arr R := fun i j l => (octT i j l : R)

/-- Block-diagonal `24 × 24` matrices, i.e. triples `(A, B, C)`. -/
def IsBlockDiag (X : Matrix Ix Ix R) : Prop := ∀ a b i j, a ≠ b → X (a, i) (b, j) = 0
/-- All three blocks lie in `so₈`. -/
def IsSkewBlocks (X : Matrix Ix Ix R) : Prop := ∀ a, (blk X a)ᵀ = -blk X a
/-- The triple stabilizes `t` (local triality). -/
def IsTStab (X : Matrix Ix Ix R) : Prop := act X tArr = 0

section SlotLemmas

variable (M N : Matrix (Fin 8) (Fin 8) R) (T T' : Arr R)

theorem s1_add : s1 M (T + T') = s1 M T + s1 M T' := by
  funext i j l; simp [s1, mul_add, Finset.sum_add_distrib]
theorem s2_add : s2 M (T + T') = s2 M T + s2 M T' := by
  funext i j l; simp [s2, mul_add, Finset.sum_add_distrib]
theorem s3_add : s3 M (T + T') = s3 M T + s3 M T' := by
  funext i j l; simp [s3, mul_add, Finset.sum_add_distrib]
theorem s1_zero : s1 M (0 : Arr R) = 0 := by funext i j l; simp [s1]
theorem s2_zero : s2 M (0 : Arr R) = 0 := by funext i j l; simp [s2]
theorem s3_zero : s3 M (0 : Arr R) = 0 := by funext i j l; simp [s3]
theorem s1_sub_mat : s1 (M - N) T = s1 M T - s1 N T := by
  funext i j l; simp [s1, sub_mul, Finset.sum_sub_distrib]
theorem s2_sub_mat : s2 (M - N) T = s2 M T - s2 N T := by
  funext i j l; simp [s2, sub_mul, Finset.sum_sub_distrib]
theorem s3_sub_mat : s3 (M - N) T = s3 M T - s3 N T := by
  funext i j l; simp [s3, sub_mul, Finset.sum_sub_distrib]
theorem s1_add_mat : s1 (M + N) T = s1 M T + s1 N T := by
  funext i j l; simp [s1, add_mul, Finset.sum_add_distrib]
theorem s2_add_mat : s2 (M + N) T = s2 M T + s2 N T := by
  funext i j l; simp [s2, add_mul, Finset.sum_add_distrib]
theorem s3_add_mat : s3 (M + N) T = s3 M T + s3 N T := by
  funext i j l; simp [s3, add_mul, Finset.sum_add_distrib]
theorem s1_smul_mat (c : R) : s1 (c • M) T = c • s1 M T := by
  funext i j l; simp [s1, Finset.mul_sum, mul_assoc]
theorem s2_smul_mat (c : R) : s2 (c • M) T = c • s2 M T := by
  funext i j l; simp [s2, Finset.mul_sum, mul_assoc]
theorem s3_smul_mat (c : R) : s3 (c • M) T = c • s3 M T := by
  funext i j l; simp [s3, Finset.mul_sum, mul_assoc]

theorem s1_s1 : s1 M (s1 N T) = s1 (N * M) T := by
  funext i j l
  simp only [s1, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
theorem s2_s2 : s2 M (s2 N T) = s2 (N * M) T := by
  funext i j l
  simp only [s2, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
theorem s3_s3 : s3 M (s3 N T) = s3 (N * M) T := by
  funext i j l
  simp only [s3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
theorem s1_s2 : s1 M (s2 N T) = s2 N (s1 M T) := by
  funext i j l
  simp only [s1, s2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
theorem s1_s3 : s1 M (s3 N T) = s3 N (s1 M T) := by
  funext i j l
  simp only [s1, s3, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
theorem s2_s3 : s2 M (s3 N T) = s3 N (s2 M T) := by
  funext i j l
  simp only [s2, s3, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

end SlotLemmas

theorem blk_mul {X : Matrix Ix Ix R} (hX : IsBlockDiag X) (Y : Matrix Ix Ix R) (a : Fin 3) :
    blk (X * Y) a = blk X a * blk Y a := by
  ext i j
  simp only [blk_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    exact Finset.sum_eq_zero fun p _ => by rw [hX a b i p (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem blk_sub (X Y : Matrix Ix Ix R) (a : Fin 3) : blk (X - Y) a = blk X a - blk Y a := rfl
theorem blk_add (X Y : Matrix Ix Ix R) (a : Fin 3) : blk (X + Y) a = blk X a + blk Y a := rfl
theorem blk_smul (c : R) (X : Matrix Ix Ix R) (a : Fin 3) : blk (c • X) a = c • blk X a := rfl

theorem act_zero (X : Matrix Ix Ix R) : act X 0 = 0 := by
  simp only [act, s1_zero, s2_zero, s3_zero, add_zero]

theorem act_add (X Y : Matrix Ix Ix R) (T : Arr R) : act (X + Y) T = act X T + act Y T := by
  simp only [act, blk_add, s1_add_mat, s2_add_mat, s3_add_mat]
  abel

theorem act_smul (c : R) (X : Matrix Ix Ix R) (T : Arr R) : act (c • X) T = c • act X T := by
  simp only [act, blk_smul, s1_smul_mat, s2_smul_mat, s3_smul_mat, smul_add]

/-- The stabilizer of a trilinear form is closed under commutators. -/
theorem act_lie {X Y : Matrix Ix Ix R} (hX : IsBlockDiag X) (hY : IsBlockDiag Y) (T : Arr R) :
    act (X * Y - Y * X) T = act Y (act X T) - act X (act Y T) := by
  simp only [act, blk_sub, blk_mul hX, blk_mul hY, s1_sub_mat, s2_sub_mat, s3_sub_mat, s1_add,
    s2_add, s3_add, s1_s1, s2_s2, s3_s3, s1_s2, s1_s3, s2_s3]
  abel

theorem IsBlockDiag.mul {X Y : Matrix Ix Ix R} (hX : IsBlockDiag X) (hY : IsBlockDiag Y) :
    IsBlockDiag (X * Y) := by
  intro a b i j hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  obtain ⟨c, p⟩ := P
  by_cases h : c = a
  · subst h
    rw [hY c b p j hab, mul_zero]
  · rw [hX a c i p (Ne.symm h), zero_mul]

theorem skew_comm {M N : Matrix (Fin 8) (Fin 8) R} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    (M * N - N * M)ᵀ = -(M * N - N * M) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hM, hN]
  noncomm_ring

/-- The cyclic shift `(a, i) ↦ (a + 1, i)` of the three copies of `k⁸`. -/
def shiftE : Ix ≃ Ix where
  toFun P := (P.1 + 1, P.2)
  invFun P := (P.1 - 1, P.2)
  left_inv P := by simp
  right_inv P := by simp

/-- Triality `σ(A, B, C) = (B, C, A)` on block-diagonal matrices. -/
def shiftM (X : Matrix Ix Ix R) : Matrix Ix Ix R := X.submatrix shiftE shiftE

omit [CommRing R] in
theorem shiftM_apply (X : Matrix Ix Ix R) (P Q : Ix) :
    shiftM X P Q = X (shiftE P) (shiftE Q) :=
  rfl

theorem shiftM_mul (X Y : Matrix Ix Ix R) : shiftM (X * Y) = shiftM X * shiftM Y :=
  (Matrix.submatrix_mul_equiv X Y shiftE shiftE shiftE).symm

theorem shiftM_add (X Y : Matrix Ix Ix R) : shiftM (X + Y) = shiftM X + shiftM Y := rfl
omit [CommRing R] in
theorem shiftM_smul {S : Type*} [SMul S R] (c : S) (X : Matrix Ix Ix R) :
    shiftM (c • X) = c • shiftM X := rfl

theorem fin3_add_three : ∀ a : Fin 3, a + 1 + 1 + 1 = a := by decide

theorem shiftE3 (P : Ix) : shiftE (shiftE (shiftE P)) = P :=
  Prod.ext (fin3_add_three P.1) rfl

omit [CommRing R] in
theorem shift3 (X : Matrix Ix Ix R) : shiftM (shiftM (shiftM X)) = X := by
  ext P Q
  simp only [shiftM_apply, shiftE3]

theorem tArr_cyclic (i j l : Fin 8) : (tArr : Arr R) i j l = tArr j l i := by
  simp only [tArr]
  rw [octT_cyclic]

theorem act_shift (X : Matrix Ix Ix R) (T : Arr R) (hT : ∀ i j l, T i j l = T j l i)
    (i j l : Fin 8) : act (shiftM X) T i j l = act X T l i j := by
  simp only [act, Pi.add_apply, s1, s2, s3, blk_apply, shiftM_apply, shiftE, Equiv.coe_fn_mk]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hT p i j, hT l p j, hT l i p]
  have e1 : ((0 : Fin 3) + 1) = 1 := rfl
  have e2 : ((1 : Fin 3) + 1) = 2 := rfl
  have e3 : ((2 : Fin 3) + 1) = 0 := rfl
  rw [e1, e2, e3]
  ring

theorem IsBlockDiag.shift {X : Matrix Ix Ix R} (hX : IsBlockDiag X) :
    IsBlockDiag (shiftM X) := by
  intro a b i j hab
  exact hX _ _ _ _ (fun h => hab (add_right_cancel h))

theorem IsSkewBlocks.shift {X : Matrix Ix Ix R} (hX : IsSkewBlocks X) :
    IsSkewBlocks (shiftM X) := fun a => hX (a + 1)

theorem IsTStab.shift {X : Matrix Ix Ix R} (hX : IsTStab X) : IsTStab (shiftM X) := by
  funext i j l
  rw [act_shift X tArr tArr_cyclic i j l, hX]
  rfl

theorem IsBlockDiag.add' {X Y : Matrix Ix Ix R} (hX : IsBlockDiag X) (hY : IsBlockDiag Y) :
    IsBlockDiag (X + Y) := fun a b i j hab => by simp [hX a b i j hab, hY a b i j hab]

theorem IsBlockDiag.smul' {X : Matrix Ix Ix R} (c : R) (hX : IsBlockDiag X) :
    IsBlockDiag (c • X) := fun a b i j hab => by simp [hX a b i j hab]

theorem IsSkewBlocks.add' {X Y : Matrix Ix Ix R} (hX : IsSkewBlocks X) (hY : IsSkewBlocks Y) :
    IsSkewBlocks (X + Y) := fun a => by
  rw [blk_add, Matrix.transpose_add, hX a, hY a, neg_add]

theorem IsSkewBlocks.smul' {X : Matrix Ix Ix R} (c : R) (hX : IsSkewBlocks X) :
    IsSkewBlocks (c • X) := fun a => by rw [blk_smul, Matrix.transpose_smul, hX a, smul_neg]

theorem IsTStab.add' {X Y : Matrix Ix Ix R} (hX : IsTStab X) (hY : IsTStab Y) :
    IsTStab (X + Y) := by rw [IsTStab, act_add, hX, hY, add_zero]

theorem IsTStab.smul' {X : Matrix Ix Ix R} (c : R) (hX : IsTStab X) : IsTStab (c • X) := by
  rw [IsTStab, act_smul, hX, smul_zero]

end Triality

section ObstructionII

open MvPolynomial

variable {k : Type*} [Field k]

/-- `k[x, y, z]` with `x, y, z = X 0, X 1, X 2`. -/
abbrev AII (k : Type*) [Field k] : Type _ := MvPolynomial (Fin 3) k

/-- `τ(x, y, z) = (ωx, ωy, z)`. -/
def tauII (ω : k) : AII k →ₐ[k] AII k := scaleHom ![ω, ω, 1]

/-- Restriction to the fixed line `x = y = 0`. -/
def rhoII : AII k →ₐ[k] AII k := aeval ![0, 0, X 2]

theorem rhoII_comp_tauII (ω : k) : rhoII.comp (tauII ω) = rhoII := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rhoII, tauII, scaleHom]

/-- `(g_t ⊗ A)^{ℤ/3}` in the local-triality model
`so₈ ≅ g_t = {(A, B, C) ∈ so₈³ : t(A·,·,·) + t(·,B·,·) + t(·,·,C·) = 0}`, with `ℤ/3` acting by
`σ ⊗ τ`, `σ(A, B, C) = (B, C, A)`. For `A = k[x, y, z]` and `τ = tauII ω` this is `M_II`. -/
def MII {A : Type*} [CommRing A] [Algebra k A] (τ : A →ₐ[k] A) :
    LieSubalgebra k (Matrix Ix Ix A) where
  carrier := {X | IsBlockDiag X ∧ IsSkewBlocks X ∧ IsTStab X ∧
    ∀ P Q, τ (X (shiftE P) (shiftE Q)) = X P Q}
  add_mem' := by
    rintro X Y ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨h1.add' g1, h2.add' g2, h3.add' g3, fun P Q => ?_⟩
    simp [h4, g4]
  zero_mem' := by
    refine ⟨fun a b i j _ => rfl, fun a => ?_, ?_, fun P Q => by simp⟩
    · ext i j
      simp [blk_apply]
    · funext i j l
      simp [act, s1, s2, s3, blk_apply]
  smul_mem' := by
    rintro c X ⟨h1, h2, h3, h4⟩
    rw [← algebraMap_smul A c X]
    refine ⟨h1.smul' _, h2.smul' _, h3.smul' _, fun P Q => ?_⟩
    simp [h4]
  lie_mem' := by
    rintro X Y ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    rw [Ring.lie_def]
    refine ⟨fun a b i j hab => ?_, fun a => ?_, ?_, fun P Q => ?_⟩
    · rw [Matrix.sub_apply, (h1.mul g1) a b i j hab, (g1.mul h1) a b i j hab, sub_zero]
    · rw [blk_sub, blk_mul h1, blk_mul g1]
      exact skew_comm (h2 a) (g2 a)
    · rw [IsTStab, act_lie h1 g1, h3, g3, act_zero, act_zero, sub_zero]
    · simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]
      congr 1
      · exact (Fintype.sum_equiv shiftE (fun S => X P S * Y S Q)
          (fun S => τ (X (shiftE P) S) * τ (Y S (shiftE Q)))
          (fun S => by rw [h4 P S, g4 S Q])).symm
      · exact (Fintype.sum_equiv shiftE (fun S => Y P S * X S Q)
          (fun S => τ (Y (shiftE P) S) * τ (X S (shiftE Q)))
          (fun S => by rw [g4 P S, h4 S Q])).symm

theorem mem_MII {A : Type*} [CommRing A] [Algebra k A] (τ : A →ₐ[k] A)
    (X : Matrix Ix Ix A) :
    X ∈ MII τ ↔ IsBlockDiag X ∧ IsSkewBlocks X ∧ IsTStab X ∧
      ∀ P Q, τ (X (shiftE P) (shiftE Q)) = X P Q :=
  Iff.rfl

/-- Triality preserves the local-triality algebra (cyclicity of `t`), and `σ³ = 1`. -/
theorem shift_preserves {A : Type*} [CommRing A] (X : Matrix Ix Ix A) (h1 : IsBlockDiag X)
    (h2 : IsSkewBlocks X) (h3 : IsTStab X) :
    IsBlockDiag (shiftM X) ∧ IsSkewBlocks (shiftM X) ∧ IsTStab (shiftM X) ∧
      shiftM (shiftM (shiftM X)) = X :=
  ⟨h1.shift, h2.shift, h3.shift, shift3 X⟩

/-- The fixed-line value `C_X = X_{(0,·),(0,·)}|_{x=y=0}` of the first block. -/
def cmat (X : Matrix Ix Ix (AII k)) : Matrix (Fin 8) (Fin 8) (AII k) :=
  Matrix.of fun p q => rhoII (X (0, p) (0, q))

/-- `∂ᵢ X_{(0,r),(0,0)}` on the fixed line. -/
def avec (i : Fin 3) (X : Matrix Ix Ix (AII k)) : Fin 8 → AII k :=
  fun r => rhoII (pderiv i (X (0, r) (0, 0)))

theorem rhoII_shift {ω : k} {X : Matrix Ix Ix (AII k)} (hX : X ∈ MII (tauII ω)) (P Q : Ix) :
    rhoII (X (shiftE P) (shiftE Q)) = rhoII (X P Q) := by
  rw [← hX.2.2.2 P Q, ← AlgHom.comp_apply, rhoII_comp_tauII]

/-- On the fixed line all three blocks agree (`σ`-invariance of the constants). -/
theorem rhoII_blocks {ω : k} {X : Matrix Ix Ix (AII k)} (hX : X ∈ MII (tauII ω)) (a : Fin 3)
    (p q : Fin 8) : rhoII (X (a, p) (a, q)) = rhoII (X (0, p) (0, q)) := by
  fin_cases a
  · rfl
  · exact rhoII_shift hX (0, p) (0, q)
  · exact (rhoII_shift hX (1, p) (1, q)).trans (rhoII_shift hX (0, p) (0, q))

theorem cmat_skew {ω : k} {X : Matrix Ix Ix (AII k)} (hX : X ∈ MII (tauII ω)) :
    (cmat X)ᵀ = -cmat X := by
  ext p q
  have := congrFun (congrFun (hX.2.1 0) p) q
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blk_apply] at this
  simp only [cmat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, this, map_neg]

/-- `G₂` kills `e₀ = 1`: the fixed-line column `C_X e₀` vanishes. -/
theorem cmat_col0 [CharZero k] {ω : k} {X : Matrix Ix Ix (AII k)} (hX : X ∈ MII (tauII ω)) (l : Fin 8) :
    rhoII (X (0, l) (0, 0)) = 0 := by
  have ht := congrFun (congrFun (congrFun hX.2.2.1 0) 0) l
  simp only [act, Pi.add_apply, s1, s2, s3, blk_apply, tArr, Pi.zero_apply] at ht
  have hr := congrArg rhoII ht
  simp only [map_add, map_sum, map_mul, map_intCast, map_zero, rhoII_blocks hX] at hr
  simp only [octT_p0, octT_0p, Int.cast_ite, Int.cast_one, Int.cast_neg,
    Int.cast_zero, mul_ite, mul_one, mul_neg, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hr
  have hs := congrFun (congrFun (cmat_skew hX) 0) l
  simp only [cmat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] at hs
  have h3 : (3 : AII k) * rhoII (X (0, l) (0, 0)) = 0 := by
    split_ifs at hr with hl
    · subst hl
      linear_combination hr
    · linear_combination -hr + hs
  have h3' : C (3 : k) * rhoII (X (0, l) (0, 0)) = 0 := by rw [map_ofNat]; exact h3
  rcases mul_eq_zero.mp h3' with h | h
  · exact absurd (MvPolynomial.C_eq_zero.mp h) (by norm_num)
  · exact h

theorem avec_lie [CharZero k] {ω : k} {X Y : Matrix Ix Ix (AII k)} (hX : X ∈ MII (tauII ω)) (hY : Y ∈ MII (tauII ω))
    (i : Fin 3) (r : Fin 8) :
    avec i (X * Y - Y * X) r =
      ∑ q, (cmat X r q * avec i Y q - cmat Y r q * avec i X q) := by
  have eXY : (X * Y) (0, r) (0, 0) = ∑ q, X (0, r) (0, q) * Y (0, q) (0, 0) :=
    congrFun (congrFun (blk_mul hX.1 Y 0) r) 0
  have eYX : (Y * X) (0, r) (0, 0) = ∑ q, Y (0, r) (0, q) * X (0, q) (0, 0) :=
    congrFun (congrFun (blk_mul hY.1 X 0) r) 0
  simp only [avec, cmat, Matrix.of_apply, Matrix.sub_apply, eXY, eYX, map_sub, map_sum,
    pderiv_mul, map_add, map_mul, cmat_col0 hX, cmat_col0 hY, mul_zero, zero_add,
    Finset.sum_sub_distrib]

/-- Linear functional of a column Poisson bracket: `(X, Y) ↦ ∑ᵣ P(X_{r0}, Y_{r0})`. -/
def colForm (ℓ : AII k →ₗ[k] k) :
    Matrix Ix Ix (AII k) →ₗ[k] Matrix Ix Ix (AII k) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun X Y => ∑ r : Fin 8, poissonForm 0 1 ℓ (X (0, r) (0, 0)) (Y (0, r) (0, 0)))
    (fun X X' Y => by simp [Finset.sum_add_distrib])
    (fun c X Y => by simp [Finset.mul_sum])
    (fun X Y Y' => by simp [Finset.sum_add_distrib])
    (fun c X Y => by simp [Finset.mul_sum])

theorem colForm_apply (ℓ : AII k →ₗ[k] k) (X Y : Matrix Ix Ix (AII k)) :
    colForm ℓ X Y = ∑ r : Fin 8, poissonForm 0 1 ℓ (X (0, r) (0, 0)) (Y (0, r) (0, 0)) := rfl

/-- `ℓₙ(a) = [zⁿ] a(0, 0, z)`. -/
def ellII (n : ℕ) : AII k →ₗ[k] k := (lcoeff k (Finsupp.single 2 n)).comp rhoII.toLinearMap

theorem colForm_ellII (n : ℕ) (X Y : Matrix Ix Ix (AII k)) :
    colForm (ellII n) X Y = coeff (Finsupp.single 2 n)
      (∑ r, (avec 0 X r * avec 1 Y r - avec 1 X r * avec 0 Y r)) := by
  simp [colForm_apply, poissonForm_apply, ellII, avec, coeff_sum]

/-- **The exterior-square cocycles** `ψₙ(X, Y) = ⟨u, v⟩ [zⁿ](f̄ ∧ ḡ)` on `g₂ ⊗ A₁`
(`Λ²_{A₀}(A₁/A₂²) ≅ k[z] (x ∧ y)`). -/
def psiII (ω : k) (n : ℕ) : MII (tauII ω) →ₗ[k] MII (tauII ω) →ₗ[k] k :=
  (colForm (ellII n)).compl₁₂ (MII (tauII ω)).incl.toLinearMap (MII (tauII ω)).incl.toLinearMap

theorem psiII_apply (ω : k) (n : ℕ) (X Y : MII (tauII ω)) :
    psiII ω n X Y = colForm (ellII n) X.1 Y.1 :=
  rfl

section Core

variable {S : Type*} [CommRing S]

/-- `∑_{r,q} C_{rq} u_q v_r`. -/
def Dform (C : Matrix (Fin 8) (Fin 8) S) (u v : Fin 8 → S) : S :=
  ∑ r, ∑ q, C r q * u q * v r

theorem Dform_skew {C : Matrix (Fin 8) (Fin 8) S} (hC : Cᵀ = -C) (u v : Fin 8 → S) :
    Dform C u v = -Dform C v u := by
  have h : ∀ r q, C q r = -C r q := fun r q => by
    have := congrFun (congrFun hC r) q
    simpa using this
  unfold Dform
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  rw [h]
  ring

theorem Dform_expand (C : Matrix (Fin 8) (Fin 8) S) (u v : Fin 8 → S) :
    ∑ r, (∑ q, C r q * u q) * v r = Dform C u v := by
  simp only [Dform, Finset.sum_mul]

/-- The algebraic identity behind the cocycle property of `ψₙ`. -/
theorem core_cyclic {CX CY CZ : Matrix (Fin 8) (Fin 8) S} (hX : CXᵀ = -CX) (hY : CYᵀ = -CY)
    (hZ : CZᵀ = -CZ) (aX bX aY bY aZ bZ : Fin 8 → S) :
    (∑ r, ((∑ q, (CX r q * aY q - CY r q * aX q)) * bZ r -
        (∑ q, (CX r q * bY q - CY r q * bX q)) * aZ r)) +
      (∑ r, ((∑ q, (CY r q * aZ q - CZ r q * aY q)) * bX r -
        (∑ q, (CY r q * bZ q - CZ r q * bY q)) * aX r)) +
      (∑ r, ((∑ q, (CZ r q * aX q - CX r q * aZ q)) * bY r -
        (∑ q, (CZ r q * bX q - CX r q * bZ q)) * aY r)) = 0 := by
  simp only [Finset.sum_sub_distrib, sub_mul, Dform_expand]
  linear_combination Dform_skew hX aY bZ - Dform_skew hX bY aZ - Dform_skew hY aX bZ +
    Dform_skew hY bX aZ - Dform_skew hZ aY bX + Dform_skew hZ bY aX

end Core

theorem psiII_isLie2Cocycle [CharZero k] (ω : k) (n : ℕ) : IsLie2Cocycle (psiII ω n) := by
  refine ⟨fun X Y => ?_, fun X Y Z => ?_⟩
  · rw [psiII_apply, psiII_apply, colForm_apply, colForm_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => (poissonForm_isCyclicCocycle 0 1 _).1 _ _
  · simp only [psiII_apply, LieSubalgebra.coe_bracket, Ring.lie_def, colForm_ellII,
      avec_lie X.2 Y.2, avec_lie Y.2 Z.2, avec_lie Z.2 X.2]
    rw [← coeff_add, ← coeff_add, core_cyclic (cmat_skew X.2) (cmat_skew Y.2) (cmat_skew Z.2),
      coeff_zero]

/-! ### Test elements in `g_{ω²} ⊗ A_ω` -/

/-- The triality triple of the rotation `2(E₀₁ - E₁₀)` (first block), with the second and third
blocks given by local triality; all entries are integers. -/
def Vz : Fin 3 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![![![0, 2, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0]],
    ![![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0]]]

theorem Vz_skew : ∀ (a : Fin 3) (i j : Fin 8), Vz a j i = -Vz a i j := by decide

theorem Vz_tstab : ∀ i j l : Fin 8,
    (∑ p, Vz 0 p i * octT p j l) + (∑ p, Vz 1 p j * octT i p l) +
      (∑ p, Vz 2 p l * octT i j p) = 0 := by
  decide

theorem Vz_col0 : ∀ (a : Fin 3) (r : Fin 8),
    Vz a r 0 = if r = 1 then (if a = 0 then -2 else 1) else 0 := by
  decide

/-- The triple `V ∈ g_t(k)` as a block-diagonal matrix. -/
def VII : Matrix Ix Ix k := Matrix.of fun P Q => if P.1 = Q.1 then (Vz P.1 P.2 Q.2 : k) else 0

theorem VII_same (a : Fin 3) (i j : Fin 8) :
    (VII : Matrix Ix Ix k) (a, i) (a, j) = Vz a i j := by
  simp [VII]

theorem VII_blockDiag : IsBlockDiag (VII : Matrix Ix Ix k) := by
  intro a b i j hab
  simp [VII, hab]

theorem VII_skew : IsSkewBlocks (VII : Matrix Ix Ix k) := by
  intro a
  ext i j
  simp [VII, blk_apply, Vz_skew a i j]

theorem VII_tstab : IsTStab (VII : Matrix Ix Ix k) := by
  funext i j l
  have h := congrArg (Int.cast : ℤ → k) (Vz_tstab i j l)
  push_cast at h
  simp only [act, Pi.add_apply, s1, s2, s3, blk_apply, VII_same, tArr, Pi.zero_apply]
  exact h

/-- `U = V + ω σV + ω² σ²V`, a triality eigenvector with eigenvalue `ω²`. -/
def Uk (ω : k) : Matrix Ix Ix k := VII + ω • shiftM VII + ω ^ 2 • shiftM (shiftM VII)

theorem Uk_props (ω : k) :
    IsBlockDiag (Uk ω) ∧ IsSkewBlocks (Uk ω) ∧ IsTStab (Uk ω) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (VII_blockDiag.add' (VII_blockDiag.shift.smul' ω)).add'
      (VII_blockDiag.shift.shift.smul' _)
  · exact (VII_skew.add' (VII_skew.shift.smul' ω)).add' (VII_skew.shift.shift.smul' _)
  · exact (VII_tstab.add' (VII_tstab.shift.smul' ω)).add' (VII_tstab.shift.shift.smul' _)

theorem omega_cube {ω : k} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

theorem shiftM_Uk {ω : k} (hω : ω ^ 2 + ω + 1 = 0) : shiftM (Uk ω) = ω ^ 2 • Uk ω := by
  have h3 := omega_cube hω
  simp only [Uk, shiftM_add, shiftM_smul, shift3, smul_add, smul_smul]
  rw [show ω ^ 2 * ω = 1 by linear_combination h3,
    show ω ^ 2 * ω ^ 2 = ω by linear_combination ω * h3, one_smul]
  abel

/-- The `24`-dimensional trace form (proportional to the Killing form of `so₈`) vanishes on
`g_{ω²} × g_{ω²}`. -/
theorem trace_Uk_sq [CharZero k] {ω : k} (hω : ω ^ 2 + ω + 1 = 0) :
    ∑ P, ∑ Q, Uk ω P Q * Uk ω Q P = 0 := by
  have hsh : ∀ P Q, Uk ω (shiftE P) (shiftE Q) = ω ^ 2 * Uk ω P Q := fun P Q => by
    have := congrFun (congrFun (shiftM_Uk hω) P) Q
    rwa [shiftM_apply, Matrix.smul_apply, smul_eq_mul] at this
  have hre : ∑ P, ∑ Q, Uk ω (shiftE P) (shiftE Q) * Uk ω (shiftE Q) (shiftE P) =
      ∑ P, ∑ Q, Uk ω P Q * Uk ω Q P :=
    Fintype.sum_equiv shiftE _ (fun P => ∑ Q, Uk ω P Q * Uk ω Q P) fun P =>
      Fintype.sum_equiv shiftE _ (fun Q => Uk ω (shiftE P) Q * Uk ω Q (shiftE P)) fun _ => rfl
  simp only [hsh] at hre
  have h3 := omega_cube hω
  have hne : (1 : k) - ω ≠ 0 := by
    intro h
    have h1 : ω = 1 := by linear_combination -h
    rw [h1] at hω
    norm_num at hω
  have e : ∑ P, ∑ Q, ω ^ 2 * Uk ω P Q * (ω ^ 2 * Uk ω Q P) =
      ω * ∑ P, ∑ Q, Uk ω P Q * Uk ω Q P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    linear_combination (ω * Uk ω P Q * Uk ω Q P) * h3
  rw [e] at hre
  have : (1 - ω) * ∑ P, ∑ Q, Uk ω P Q * Uk ω Q P = 0 := by linear_combination -hre
  exact (mul_eq_zero.mp this).resolve_left hne

/-- `U` over `k[x, y, z]`. -/
def UA (ω : k) : Matrix Ix Ix (AII k) := (Uk ω).map (algebraMap k (AII k))

theorem act_map (X : Matrix Ix Ix k) (i j l : Fin 8) :
    act (X.map (algebraMap k (AII k))) tArr i j l =
      algebraMap k (AII k) (act X tArr i j l) := by
  simp [act, s1, s2, s3, blk_apply, tArr, map_sum, map_add, map_mul]

theorem smul_UA_mem {ω : k} (hω : ω ^ 2 + ω + 1 = 0) (r : AII k) (hr : tauII ω r = C ω * r) :
    r • UA ω ∈ MII (tauII ω) := by
  obtain ⟨hb, hs, ht⟩ := Uk_props ω
  refine ⟨fun a b i j hab => ?_, fun a => ?_, ?_, fun P Q => ?_⟩
  · simp [UA, hb a b i j hab]
  · have hsA : (blk (UA ω) a)ᵀ = -blk (UA ω) a := by
      ext i j
      have := congrFun (congrFun (hs a) i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, blk_apply] at this
      simp [UA, blk_apply, this]
    rw [blk_smul, Matrix.transpose_smul, hsA, smul_neg]
  · have htA : IsTStab (UA ω) := by
      funext i j l
      rw [UA, act_map, ht]
      simp
    exact htA.smul' r
  · have hsh : Uk ω (shiftE P) (shiftE Q) = ω ^ 2 * Uk ω P Q := by
      have := congrFun (congrFun (shiftM_Uk hω) P) Q
      rwa [shiftM_apply, Matrix.smul_apply, smul_eq_mul] at this
    have h3 := omega_cube hω
    simp only [UA, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, AlgHom.commutes,
      hr, hsh]
    have e : (C ω * (C (ω ^ 2) * C (Uk ω P Q)) : AII k) = C (Uk ω P Q) := by
      rw [← map_mul, ← map_mul, ← mul_assoc, ← pow_succ', h3, one_mul]
    simp only [MvPolynomial.algebraMap_eq]
    linear_combination r * e

theorem tau_x (ω : k) (m : ℕ) : tauII ω (X 0 * X 2 ^ m) = C ω * (X 0 * X 2 ^ m) := by
  have e0 : (![ω, ω, 1] : Fin 3 → k) 0 = ω := rfl
  have e2 : (![ω, ω, 1] : Fin 3 → k) 2 = 1 := rfl
  rw [map_mul, map_pow, tauII, scaleHom_X, scaleHom_X, e0, e2, map_one, one_mul]
  ring

theorem tau_y (ω : k) : tauII ω (X 1) = C ω * X 1 := by
  rw [tauII, scaleHom_X]
  rfl

theorem kassel_UA (ω : k) (B : AII k →ₗ[k] AII k →ₗ[k] k) (r r' : AII k) :
    traceKassel B (r • UA ω) (r' • UA ω) = (∑ P, ∑ Q, Uk ω P Q * Uk ω Q P) * B r r' := by
  simp only [traceKassel_apply, Matrix.smul_apply, UA, Matrix.map_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [mul_comm r, mul_comm r', ← Algebra.smul_def, ← Algebra.smul_def, LinearMap.map_smul₂,
    LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem Uk_col0 (ω : k) (r : Fin 8) :
    Uk ω (0, r) (0, 0) = if r = 1 then -2 + ω + ω ^ 2 else 0 := by
  have e : Uk ω (0, r) (0, 0) =
      VII (0, r) (0, 0) + ω * VII (1, r) (1, 0) + ω ^ 2 * VII (2, r) (2, 0) := rfl
  rw [e, VII_same, VII_same, VII_same, Vz_col0, Vz_col0, Vz_col0]
  by_cases hr : r = 1 <;> simp [hr]

theorem avec_smul (ω : k) (i : Fin 3) (f : AII k) (r : Fin 8) :
    avec i (f • UA ω) r = rhoII (pderiv i f) * C (Uk ω (0, r) (0, 0)) := by
  simp only [avec, UA, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    MvPolynomial.algebraMap_eq, pderiv_mul, pderiv_C, mul_zero, add_zero, map_mul]
  congr 1
  simp [rhoII]

theorem psiII_test {ω : k} (hω : ω ^ 2 + ω + 1 = 0) (n m : ℕ) :
    psiII ω n ⟨(X 0 * X 2 ^ m) • UA ω, smul_UA_mem hω _ (tau_x ω m)⟩
      ⟨X 1 • UA ω, smul_UA_mem hω _ (tau_y ω)⟩ = 9 * (if m = n then 1 else 0) := by
  have d0x : pderiv 0 (X 0 * X 2 ^ m : AII k) = X 2 ^ m := by simp
  have d1x : pderiv 1 (X 0 * X 2 ^ m : AII k) = 0 := by simp
  have d0y : pderiv 0 (X 1 : AII k) = 0 := by simp
  have d1y : pderiv 1 (X 1 : AII k) = 1 := by simp
  have rz : rhoII (X 2 ^ m : AII k) = X 2 ^ m := by simp [rhoII]
  rw [psiII_apply, colForm_ellII]
  simp only [avec_smul, d0x, d1x, d0y, d1y, rz, map_zero, map_one, zero_mul, one_mul,
    mul_zero, sub_zero]
  have hs : ∑ r : Fin 8, Uk ω (0, r) (0, 0) * Uk ω (0, r) (0, 0) = 9 := by
    rw [Finset.sum_eq_single (1 : Fin 8)]
    · rw [Uk_col0, if_pos rfl]
      linear_combination (ω ^ 2 + ω - 5) * hω
    · intro b _ hb
      rw [Uk_col0, if_neg hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum : ∑ r : Fin 8, X 2 ^ m * C (Uk ω (0, r) (0, 0)) * C (Uk ω (0, r) (0, 0)) =
      C (∑ r : Fin 8, Uk ω (0, r) (0, 0) * Uk ω (0, r) (0, 0)) * (X 2 ^ m : AII k) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul]
    ring
  rw [hsum, hs, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
  simp only [(Finsupp.single_injective (2 : Fin 3)).eq_iff]

/-- **Obstruction II.** For `so₈` with triality (`g^Γ = G₂` simple, so Obstruction I is absent)
and `A = k[x, y, z]`, `τ(x, y, z) = (ωx, ωy, z)`, the exterior-square cocycles `ψₙ` are
linearly independent modulo coboundaries and all Kassel-type cocycles; `ker Φ` is
infinite-dimensional. -/
theorem obstructionII_ker [CharZero k] {ω : k} (hω : ω ^ 2 + ω + 1 = 0) (s : Finset ℕ) (c : ℕ → k)
    (B : AII k →ₗ[k] AII k →ₗ[k] k) (f : MII (tauII ω) →ₗ[k] k)
    (h : ∑ n ∈ s, c n • psiII ω n = (traceKassel B).compl₁₂ (MII (tauII ω)).incl.toLinearMap
      (MII (tauII ω)).incl.toLinearMap + coboundary f) :
    ∀ m ∈ s, c m = 0 := by
  intro m hm
  let u : MII (tauII ω) := ⟨(X 0 * X 2 ^ m) • UA ω, smul_UA_mem hω _ (tau_x ω m)⟩
  let v : MII (tauII ω) := ⟨X 1 • UA ω, smul_UA_mem hω _ (tau_y ω)⟩
  have hbr : ⁅u, v⁆ = 0 := Subtype.ext (by
    show (X 0 * X 2 ^ m) • UA ω * (X 1 • UA ω) - X 1 • UA ω * ((X 0 * X 2 ^ m) • UA ω) = 0
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (X 1 : AII k), sub_self])
  have e := congrArg (fun φ : MII (tauII ω) →ₗ[k] MII (tauII ω) →ₗ[k] k => φ u v) h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, coboundary_apply, hbr, map_zero, neg_zero, add_zero] at e
  have e2 : traceKassel B ((MII (tauII ω)).incl.toLinearMap u)
      ((MII (tauII ω)).incl.toLinearMap v) = 0 := by
    have := kassel_UA ω B (X 0 * X 2 ^ m) (X 1)
    rw [trace_Uk_sq hω, zero_mul] at this
    exact this
  have hp : ∀ n, psiII ω n u v = 9 * (if m = n then 1 else 0) := fun n => psiII_test hω n m
  rw [e2] at e
  simp only [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm, if_true] at e
  have h9 : (9 : k) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp (by linear_combination e : c m * 9 = 0)).resolve_right h9

end ObstructionII

end

end NeherSavageEquivariantMapUCE
