import Mathlib

/-!
# Lezama's Problems 4 and 5 on semi-graded Artin–Schelter regular algebras

O. Lezama, *Some open problems in the context of skew PBW extensions and semi-graded rings*,
Commun. Math. Stat. 9 (2021), 347–378 (arXiv:1908.04880), asks:

* **Problem 4.** Is every `SAS` algebra of finite Gelfand–Kirillov dimension a left noetherian
  domain?
* **Problem 5.** Is every noetherian `SAS` algebra over a field of characteristic `0`, generated
  in degree `1` and of global dimension `3`, cancellative?

Both answers are negative. This file formalizes:

* Lezama's notions of a semi-graded ring and of a connected finitely semi-graded `K`-algebra
  (`IsSemiGraded`, `IsConnectedFSG`, `GeneratedInDegreeOne`) and of a cancellative algebra
  (`IsCancellative`);
* **Problem 4.** For every field `K`, the algebra `T = [[K, K[x,x⁻¹]], [0, K[x,x⁻¹]]]` (`TT`)
  with the explicit semi-graduation `piece` is connected `FSG` and generated in degree `1`; every
  left ideal containing all `T_p` with `p ≥ 1` is `T` (so `T_{≥1} = T` and Lezama's condition (iv)
  is vacuous, as for the Weyl algebra in his Example 4.3); the subspaces `(T_0 ⊕ T_1)^n` have
  dimension at most `6(n+1)` (finite Gelfand–Kirillov dimension); `Z(T) = K`; `T` is not a domain
  and not left noetherian (`lezama_problem4_counterexample`);
* **Problem 5.** For every field `K` with `2 ≠ 0`, the explicit isomorphism of Danielewski
  cylinders `D₂[s] ≅ D₁[t]` (`danCylinder`), its transfer to `E ⊗ D₂` and `E ⊗ D₁` for every
  `K`-algebra `E` (`tensorCylinder`), in particular to the commutative examples `D_i ⊗ C`
  (`Baug`, `C` the affine curve `v² = u³ + u`) and to `A₁(K) ⊗ D_i` (`Bnpi`, `A₁` the Weyl
  algebra); the reduction of non-cancellation to the non-isomorphism `B₁ ≇ B₂`
  (`baug_not_cancellative`, `bnpi_not_cancellative`); `1 = qp - pq` forces `B_{≥1} = B` for
  `A₁(K) ⊗ D` (`weyl_tensor_ideal_eq_top`); the locally nilpotent derivations of Proposition 5.2
  and the Jacobian certificates for the smoothness of `D₁` and `C`.

Kept in the paper only: `lgld(T) = 1`; Gelfand–Kirillov dimension equal to (not just at most) `1`;
the product counterexamples `K[x₁,…,x_d] × T` and `K[x₁,…,x_d] × K`; the Makar-Limanov invariants
`ML(D₁) = K`, `ML(D₂) = K[x]` and their transfer to `B_i`, which give `B₁ ≇ B₂`; the
semi-graduations, noetherianity, domain property, global dimension `3` and the `Ext` condition for
`B₁ = D₁ ⊗ C` and `A₁(K) ⊗ D₁`; the centre `Z(A₁(K) ⊗ D_i) = D_i`.
-/

open scoped TensorProduct

namespace LezamaSasAlgebras

noncomputable section

universe u

/-! ## Lezama's definitions -/

section Defs

variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- Lezama's semi-graded rings (Definition 2.1), for a `K`-algebra with `K`-subspaces `B n`:
`A = ⊕ B n`, `B m * B n ⊆ B 0 ⊕ ⋯ ⊕ B (m + n)` and `1 ∈ B 0`. -/
structure IsSemiGraded (B : ℕ → Submodule K A) : Prop where
  isInternal : DirectSum.IsInternal B
  mul_le : ∀ m n, B m * B n ≤ ⨆ (k : ℕ) (_ : k ≤ m + n), B k
  one_mem : (1 : A) ∈ B 0

/-- A connected finitely semi-graded `K`-algebra: semi-graded with `B 0 = K`, finitely generated
over `B 0 = K`, and every `B n` a finite-dimensional (hence free) `B 0`-module. -/
structure IsConnectedFSG (B : ℕ → Submodule K A) : Prop extends IsSemiGraded K B where
  connected : B 0 = 1
  finiteType : ∃ S : Finset A, Algebra.adjoin K (S : Set A) = ⊤
  finiteDim : ∀ n, FiniteDimensional K (B n)

/-- Generated in degree `1`: a finite subset of `B 1` generates the `K`-algebra. -/
def GeneratedInDegreeOne (B : ℕ → Submodule K A) : Prop :=
  ∃ S : Finset A, (S : Set A) ⊆ B 1 ∧ Algebra.adjoin K (S : Set A) = ⊤

/-- Lezama's Definition 5.1: `A` is cancellative if `A[t] ≅ B[t]` implies `A ≅ B`. -/
def IsCancellative (A : Type u) [Ring A] [Algebra K A] : Prop :=
  ∀ (B : Type u) [Ring B] [Algebra K B],
    Nonempty (Polynomial A ≃ₐ[K] Polynomial B) → Nonempty (A ≃ₐ[K] B)

theorem not_isCancellative_of_cylinder {A B : Type u} [Ring A] [Algebra K A] [Ring B]
    [Algebra K B] (e : Polynomial A ≃ₐ[K] Polynomial B) (h : IsEmpty (A ≃ₐ[K] B)) :
    ¬ IsCancellative K A :=
  fun hc => h.false (hc B ⟨e⟩).some

/-- A direct sum decomposition is certified by linear maps `π n` that fix `P n` and kill `P m`
for `m ≠ n`, together with `⨆ P n = ⊤`. -/
theorem isInternal_of_proj {M : Type*} [AddCommGroup M] [Module K M] (P : ℕ → Submodule K M)
    (π : ℕ → M →ₗ[K] M) (hself : ∀ n, ∀ x ∈ P n, π n x = x)
    (hother : ∀ n m, n ≠ m → ∀ x ∈ P m, π n x = 0) (htop : ⨆ n, P n = ⊤) :
    DirectSum.IsInternal P := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun n => ?_, htop⟩
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (m : ℕ) (_ : m ≠ n), P m) ≤ LinearMap.ker (π n) :=
    iSup₂_le fun m hm y hy => LinearMap.mem_ker.mpr (hother n m (Ne.symm hm) y hy)
  rw [← hself n x hx]
  exact LinearMap.mem_ker.mp (hle hx')

end Defs

/-! ## Problem 4: the triangular algebra `T` -/

section Triangular

variable (K : Type*) [Field K]

/-- The Laurent polynomial ring `K[x, x⁻¹]`. -/
abbrev Lau := LaurentPolynomial K

/-- The monomial `x ^ k`. -/
def lmon (k : ℤ) : Lau K := LaurentPolynomial.T k

theorem lmon_zero : lmon K 0 = 1 := LaurentPolynomial.T_zero

theorem lmon_add (i j : ℤ) : lmon K (i + j) = lmon K i * lmon K j := LaurentPolynomial.T_add i j

/-- The monomial basis of `K[x, x⁻¹]`. -/
def lbasis : Module.Basis ℤ K (Lau K) := AddMonoidAlgebra.basis ℤ K

theorem lbasis_apply (k : ℤ) : lbasis K k = lmon K k := rfl

/-- The coefficient of `x ^ k`, as a linear form. -/
def lc (k : ℤ) : Lau K →ₗ[K] K := (lbasis K).coord k

theorem lc_lmon (j k : ℤ) : lc K k (lmon K j) = if j = k then 1 else 0 := by
  rw [← lbasis_apply, lc, Module.Basis.coord_apply, Module.Basis.repr_self_apply]

theorem lc_alg (k : ℤ) (a : K) :
    lc K k (algebraMap K (Lau K) a) = if (0 : ℤ) = k then a else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← lmon_zero, map_smul, lc_lmon, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

theorem lc_C (k : ℤ) (a : K) :
    lc K k (LaurentPolynomial.C a) = if (0 : ℤ) = k then a else 0 := by
  rw [show (LaurentPolynomial.C a : Lau K) = algebraMap K (Lau K) a by simp, lc_alg]

theorem lmon_ne_zero (j : ℤ) : lmon K j ≠ 0 := by
  intro h
  have := lc_lmon K j j
  rw [h, map_zero, if_pos rfl] at this
  exact zero_ne_one this

/-- The upper triangular matrices `[[α, f], [0, g]]` with `α ∈ K` and `f, g ∈ K[x, x⁻¹]`. -/
def triSub : Subalgebra K (Matrix (Fin 2) (Fin 2) (Lau K)) where
  carrier := {M | M 1 0 = 0 ∧ ∃ a : K, M 0 0 = algebraMap K (Lau K) a}
  mul_mem' := by
    rintro M N ⟨hM, a, ha⟩ ⟨hN, b, hb⟩
    refine ⟨?_, a * b, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hN]
  add_mem' := by
    rintro M N ⟨hM, a, ha⟩ ⟨hN, b, hb⟩
    exact ⟨by simp [hM, hN], a + b, by simp [ha, hb]⟩
  algebraMap_mem' a :=
    ⟨by simp [Matrix.algebraMap_matrix_apply], a, by simp [Matrix.algebraMap_matrix_apply]⟩

/-- Lezama-style counterexample to Problem 4: `T = [[K, K[x,x⁻¹]], [0, K[x,x⁻¹]]]`. -/
abbrev TT := ↥(triSub K)

theorem mem_triSub (M : Matrix (Fin 2) (Fin 2) (Lau K)) :
    M ∈ triSub K ↔ M 1 0 = 0 ∧ ∃ a : K, M 0 0 = algebraMap K (Lau K) a :=
  Iff.rfl

theorem tt_ext {M N : TT K} (h : ∀ i j, M.1 i j = N.1 i j) : M = N :=
  Subtype.ext (Matrix.ext h)

/-- The element `[[a, f], [0, g]]` of `T`. -/
def tmk (a : K) (f g : Lau K) : TT K :=
  ⟨!![algebraMap K (Lau K) a, f; 0, g], (mem_triSub K _).2 ⟨by simp, a, by simp⟩⟩

theorem tmk_mul (a b : K) (f g f' g' : Lau K) :
    tmk K a f g * tmk K b f' g' =
      tmk K (a * b) (algebraMap K (Lau K) a * f' + f * g') (g * g') := by
  apply tt_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tmk]

theorem tmk_add (a b : K) (f g f' g' : Lau K) :
    tmk K a f g + tmk K b f' g' = tmk K (a + b) (f + f') (g + g') := by
  apply tt_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tmk]

theorem algebraMap_tri (a : K) :
    algebraMap K (TT K) a = tmk K a 0 (algebraMap K (Lau K) a) := by
  apply tt_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tmk, Matrix.algebraMap_matrix_apply]

theorem tmk_smul (c a : K) (f g : Lau K) : c • tmk K a f g = tmk K (c * a) (c • f) (c • g) := by
  rw [Algebra.smul_def, algebraMap_tri, tmk_mul]
  congr 1 <;> simp [Algebra.smul_def]

theorem tmk_zero : tmk K 0 0 0 = 0 := by
  apply tt_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tmk]

theorem one_eq_tmk : (1 : TT K) = tmk K 1 0 (lmon K 0) := by
  apply tt_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tmk, lmon_zero]

/-- The coordinate `α` of `[[α, f], [0, g]]`. -/
def tca (M : TT K) : K := lc K 0 (M.1 0 0)

theorem tmk_decomp (M : TT K) : M = tmk K (tca K M) (M.1 0 1) (M.1 1 1) := by
  obtain ⟨h10, a, ha⟩ := M.2
  apply tt_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tmk, tca, ha, h10, lc_C]

/-- `e₁₁`. -/
def E11 : TT K := tmk K 1 0 0

/-- `x ^ j e₁₂`. -/
def up (j : ℤ) : TT K := tmk K 0 (lmon K j) 0

/-- `x ^ j e₂₂`. -/
def dg (j : ℤ) : TT K := tmk K 0 0 (lmon K j)

theorem E11_mul_E11 : E11 K * E11 K = E11 K := by
  rw [E11, tmk_mul]
  congr 1 <;> simp

theorem E11_mul_up (j : ℤ) : E11 K * up K j = up K j := by
  rw [E11, up, tmk_mul]
  congr 1 <;> simp

theorem E11_mul_dg (j : ℤ) : E11 K * dg K j = 0 := by
  rw [E11, dg, tmk_mul, ← tmk_zero K]
  congr 1 <;> simp

theorem up_mul_E11 (i : ℤ) : up K i * E11 K = 0 := by
  rw [E11, up, tmk_mul, ← tmk_zero K]
  congr 1 <;> simp

theorem up_mul_up (i j : ℤ) : up K i * up K j = 0 := by
  rw [up, up, tmk_mul, ← tmk_zero K]
  congr 1 <;> simp

theorem up_mul_dg (i j : ℤ) : up K i * dg K j = up K (i + j) := by
  rw [up, dg, up, tmk_mul, lmon_add]
  congr 1 <;> simp

theorem dg_mul_E11 (i : ℤ) : dg K i * E11 K = 0 := by
  rw [E11, dg, tmk_mul, ← tmk_zero K]
  congr 1 <;> simp

theorem dg_mul_up (i j : ℤ) : dg K i * up K j = 0 := by
  rw [up, dg, tmk_mul, ← tmk_zero K]
  congr 1 <;> simp

theorem dg_mul_dg (i j : ℤ) : dg K i * dg K j = dg K (i + j) := by
  rw [dg, dg, dg, tmk_mul, lmon_add]
  congr 1 <;> simp

theorem one_eq_E11_add_dg0 : (1 : TT K) = E11 K + dg K 0 := by
  rw [one_eq_tmk, E11, dg, tmk_add]
  congr 1 <;> simp

theorem dg_zero_eq : dg K 0 = 1 - E11 K := by
  rw [one_eq_E11_add_dg0, add_sub_cancel_left]

/-- `f ↦ f e₁₂`. -/
def upE : Lau K →ₗ[K] TT K where
  toFun f := tmk K 0 f 0
  map_add' f g := by rw [tmk_add]; simp
  map_smul' c f := by rw [tmk_smul]; simp

/-- `g ↦ g e₂₂`. -/
def dgE : Lau K →ₗ[K] TT K where
  toFun g := tmk K 0 0 g
  map_add' f g := by rw [tmk_add]; simp
  map_smul' c f := by rw [tmk_smul]; simp

theorem tmk_split (a : K) (f g : Lau K) : tmk K a f g = a • E11 K + upE K f + dgE K g := by
  rw [E11, tmk_smul]
  change tmk K a f g = tmk K (a * 1) (a • 0) (a • 0) + tmk K 0 f 0 + tmk K 0 0 g
  rw [tmk_add, tmk_add]
  congr 1 <;> simp

/-- The entry `(i, j)`, as a linear map. -/
def ent (i j : Fin 2) : TT K →ₗ[K] Lau K where
  toFun M := M.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate of `e₁₁` in the matrix basis. -/
def ca : TT K →ₗ[K] K := lc K 0 ∘ₗ ent K 0 0

/-- Coordinate of `x ^ k e₁₂`. -/
def cf (k : ℤ) : TT K →ₗ[K] K := lc K k ∘ₗ ent K 0 1

/-- Coordinate of `x ^ k e₂₂`. -/
def cg (k : ℤ) : TT K →ₗ[K] K := lc K k ∘ₗ ent K 1 1

theorem ca_tmk (a : K) (f g : Lau K) : ca K (tmk K a f g) = a := by
  change lc K 0 (algebraMap K (Lau K) a) = a
  rw [lc_alg, if_pos rfl]

theorem cf_tmk (k : ℤ) (a : K) (f g : Lau K) : cf K k (tmk K a f g) = lc K k f := rfl

theorem cg_tmk (k : ℤ) (a : K) (f g : Lau K) : cg K k (tmk K a f g) = lc K k g := rfl

/-- Generators of the semi-graduation: `T₀ = K·1`, `T₁ = ⟨e₁₁, e₁₂, x e₂₂, x⁻¹ e₂₂⟩`,
`T_n = ⟨x^{n-1} e₁₂, x^{-(n-1)} e₁₂, x^n e₂₂, x^{-n} e₂₂⟩`; the degree of `x^j e₁₂` is
`|j| + 1` and that of `x^j e₂₂` (`j ≠ 0`) is `|j|`. -/
def gen (n : ℕ) : Set (TT K) :=
  {M | (n = 0 ∧ M = 1) ∨ (n = 1 ∧ M = E11 K) ∨ (∃ j : ℤ, j.natAbs + 1 = n ∧ M = up K j) ∨
    (∃ j : ℤ, j ≠ 0 ∧ j.natAbs = n ∧ M = dg K j)}

/-- The semi-graduation `T_n`. -/
def piece (n : ℕ) : Submodule K (TT K) := Submodule.span K (gen K n)

theorem one_mem_piece : (1 : TT K) ∈ piece K 0 :=
  Submodule.subset_span (Or.inl ⟨rfl, rfl⟩)

theorem E11_mem_piece : E11 K ∈ piece K 1 :=
  Submodule.subset_span (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem up_mem_piece (j : ℤ) : up K j ∈ piece K (j.natAbs + 1) :=
  Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩)))

theorem dg_mem_piece {j : ℤ} (hj : j ≠ 0) : dg K j ∈ piece K j.natAbs :=
  Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)))

theorem up_mem_piece' {j : ℤ} {n : ℕ} (hn : j.natAbs + 1 = n) : up K j ∈ piece K n :=
  hn ▸ up_mem_piece K j

theorem dg_mem_piece' {j : ℤ} {n : ℕ} (hj : j ≠ 0) (hn : j.natAbs = n) : dg K j ∈ piece K n :=
  hn ▸ dg_mem_piece K hj

/-- Exponents `j` with `|j| + 1 = n`. -/
def upIdx (n : ℕ) : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (fun j => j.natAbs + 1 = n)

/-- Exponents `j ≠ 0` with `|j| = n`. -/
def dgIdx (n : ℕ) : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (fun j => j ≠ 0 ∧ j.natAbs = n)

theorem mem_upIdx {n : ℕ} {j : ℤ} : j ∈ upIdx n ↔ j.natAbs + 1 = n := by
  simp only [upIdx, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem mem_dgIdx {n : ℕ} {j : ℤ} : j ∈ dgIdx n ↔ j ≠ 0 ∧ j.natAbs = n := by
  simp only [dgIdx, Finset.mem_filter, Finset.mem_Icc]
  omega

/-- The projection onto `T_n` along the other `T_m`. -/
def proj (n : ℕ) : TT K →ₗ[K] TT K :=
  (if n = 0 then (1 : K) else 0) • (cg K 0).smulRight (1 : TT K) +
    (if n = 1 then (1 : K) else 0) • (ca K - cg K 0).smulRight (E11 K) +
    ∑ j ∈ upIdx n, (cf K j).smulRight (up K j) + ∑ j ∈ dgIdx n, (cg K j).smulRight (dg K j)

theorem proj_apply (n : ℕ) (M : TT K) :
    proj K n M =
      (if n = 0 then (1 : K) else 0) • (cg K 0 M • (1 : TT K)) +
        (if n = 1 then (1 : K) else 0) • ((ca K M - cg K 0 M) • E11 K) +
        ∑ j ∈ upIdx n, cf K j M • up K j + ∑ j ∈ dgIdx n, cg K j M • dg K j := by
  simp only [proj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.sum_apply, LinearMap.sub_apply]

theorem ca_one : ca K 1 = 1 := by rw [one_eq_tmk, ca_tmk]

theorem cf_one (k : ℤ) : cf K k 1 = 0 := by rw [one_eq_tmk, cf_tmk, map_zero]

theorem cg_one (k : ℤ) : cg K k 1 = if 0 = k then 1 else 0 := by
  rw [one_eq_tmk, cg_tmk, lc_lmon]

theorem ca_E11 : ca K (E11 K) = 1 := by rw [E11, ca_tmk]

theorem cf_E11 (k : ℤ) : cf K k (E11 K) = 0 := by rw [E11, cf_tmk, map_zero]

theorem cg_E11 (k : ℤ) : cg K k (E11 K) = 0 := by rw [E11, cg_tmk, map_zero]

theorem ca_up (j : ℤ) : ca K (up K j) = 0 := by rw [up, ca_tmk]

theorem cf_up (j k : ℤ) : cf K k (up K j) = if j = k then 1 else 0 := by
  rw [up, cf_tmk, lc_lmon]

theorem cg_up (j k : ℤ) : cg K k (up K j) = 0 := by rw [up, cg_tmk, map_zero]

theorem ca_dg (j : ℤ) : ca K (dg K j) = 0 := by rw [dg, ca_tmk]

theorem cf_dg (j k : ℤ) : cf K k (dg K j) = 0 := by rw [dg, cf_tmk, map_zero]

theorem cg_dg (j k : ℤ) : cg K k (dg K j) = if j = k then 1 else 0 := by
  rw [dg, cg_tmk, lc_lmon]

theorem proj_one (n : ℕ) : proj K n 1 = if n = 0 then 1 else 0 := by
  rw [proj_apply]
  simp [cg_one, ca_one, cf_one, mem_dgIdx, ite_smul]

theorem proj_E11 (n : ℕ) : proj K n (E11 K) = if n = 1 then E11 K else 0 := by
  rw [proj_apply]
  simp [ca_E11, cf_E11, cg_E11, ite_smul]

theorem proj_up (n : ℕ) (i : ℤ) :
    proj K n (up K i) = if i.natAbs + 1 = n then up K i else 0 := by
  rw [proj_apply]
  simp [ca_up, cf_up, cg_up, mem_upIdx, ite_smul]

theorem proj_dg (n : ℕ) {i : ℤ} (hi : i ≠ 0) :
    proj K n (dg K i) = if i.natAbs = n then dg K i else 0 := by
  rw [proj_apply]
  simp [ca_dg, cf_dg, cg_dg, mem_dgIdx, hi, ite_smul]

theorem proj_gen {n m : ℕ} {s : TT K} (hs : s ∈ gen K m) :
    proj K n s = if n = m then s else 0 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · exact proj_one K n
  · exact proj_E11 K n
  · rw [proj_up]
    exact if_congr eq_comm rfl rfl
  · rw [proj_dg K n hj]
    exact if_congr eq_comm rfl rfl

theorem proj_self (n : ℕ) : ∀ x ∈ piece K n, proj K n x = x := by
  have h : piece K n ≤ LinearMap.ker (proj K n - LinearMap.id) := by
    rw [piece, Submodule.span_le]
    intro s hs
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, proj_gen K hs,
      if_pos rfl, sub_self]
  intro x hx
  have hx' := LinearMap.mem_ker.mp (h hx)
  rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx'

theorem proj_other {n m : ℕ} (hnm : n ≠ m) : ∀ x ∈ piece K m, proj K n x = 0 := by
  have h : piece K m ≤ LinearMap.ker (proj K n) := by
    rw [piece, Submodule.span_le]
    intro s hs
    rw [SetLike.mem_coe, LinearMap.mem_ker, proj_gen K hs, if_neg hnm]
  exact fun x hx => LinearMap.mem_ker.mp (h hx)

theorem iSup_piece : ⨆ n, piece K n = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  have h1 : (1 : TT K) ∈ ⨆ n, piece K n := Submodule.mem_iSup_of_mem 0 (one_mem_piece K)
  have hE : E11 K ∈ ⨆ n, piece K n := Submodule.mem_iSup_of_mem 1 (E11_mem_piece K)
  have hup : Submodule.map (upE K) ⊤ ≤ ⨆ n, piece K n := by
    rw [← (lbasis K).span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (up_mem_piece K k)
  have hdg : Submodule.map (dgE K) ⊤ ≤ ⨆ n, piece K n := by
    rw [← (lbasis K).span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    by_cases hk : k = 0
    · subst hk
      change dg K 0 ∈ ⨆ n, piece K n
      rw [dg_zero_eq]
      exact Submodule.sub_mem _ h1 hE
    · exact Submodule.mem_iSup_of_mem _ (dg_mem_piece K hk)
  rw [tmk_decomp K M, tmk_split]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE)
    (hup (Submodule.mem_map_of_mem trivial))) (hdg (Submodule.mem_map_of_mem trivial))

theorem piece_mul_le (m n : ℕ) :
    piece K m * piece K n ≤ ⨆ (k : ℕ) (_ : k ≤ m + n), piece K k := by
  have low : ∀ {k : ℕ}, k ≤ m + n → ∀ {x : TT K}, x ∈ piece K k →
      x ∈ ⨆ (k : ℕ) (_ : k ≤ m + n), piece K k :=
    fun {k} hk {_} hx => Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk hx)
  rw [piece, piece, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨s, hs, t, ht, rfl⟩
  beta_reduce
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · rw [one_mul]
    exact low (by omega) (Submodule.subset_span ht)
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rw [mul_one]
      exact low (by omega) (E11_mem_piece K)
    · rw [E11_mul_E11]
      exact low (by omega) (E11_mem_piece K)
    · rw [E11_mul_up]
      exact low (by omega) (up_mem_piece K j)
    · rw [E11_mul_dg]
      exact zero_mem _
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rw [mul_one]
      exact low (by omega) (up_mem_piece K i)
    · rw [up_mul_E11]
      exact zero_mem _
    · rw [up_mul_up]
      exact zero_mem _
    · rw [up_mul_dg]
      exact low (by have := Int.natAbs_add_le i j; omega) (up_mem_piece K (i + j))
  · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rw [mul_one]
      exact low (by omega) (dg_mem_piece K hi)
    · rw [dg_mul_E11]
      exact zero_mem _
    · rw [dg_mul_up]
      exact zero_mem _
    · rw [dg_mul_dg]
      by_cases hij : i + j = 0
      · rw [hij, dg_zero_eq]
        exact Submodule.sub_mem _ (low (by omega) (one_mem_piece K))
          (low (by omega) (E11_mem_piece K))
      · exact low (by have := Int.natAbs_add_le i j; omega) (dg_mem_piece K hij)

theorem piece_zero : piece K 0 = 1 := by
  have h : gen K 0 = {1} := by
    ext M
    constructor
    · rintro (⟨-, rfl⟩ | ⟨h, -⟩ | ⟨j, hj, -⟩ | ⟨j, hj, hj', -⟩)
      · exact Set.mem_singleton _
      · omega
      · omega
      · omega
    · rintro rfl
      exact Or.inl ⟨rfl, rfl⟩
  rw [piece, h, Submodule.one_eq_span]

/-- A spanning family for `gen n`. -/
def genVec (n : ℕ) : Fin 6 → TT K :=
  ![1, E11 K, up K ((n : ℤ) - 1), up K (-((n : ℤ) - 1)), dg K n, dg K (-(n : ℤ))]

theorem gen_subset (n : ℕ) : gen K n ⊆ Set.range (genVec K n) := by
  rintro _ (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, -, hj, rfl⟩)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · rcases (by omega : j = (n : ℤ) - 1 ∨ j = -((n : ℤ) - 1)) with h | h
    · exact ⟨2, by rw [h]; rfl⟩
    · exact ⟨3, by rw [h]; rfl⟩
  · rcases (by omega : j = (n : ℤ) ∨ j = -(n : ℤ)) with h | h
    · exact ⟨4, by rw [h]; rfl⟩
    · exact ⟨5, by rw [h]; rfl⟩

theorem tri_generated_in_degree_one : GeneratedInDegreeOne K (piece K) := by
  classical
  refine ⟨{E11 K, up K 0, dg K 1, dg K (-1)}, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E11_mem_piece K
    · exact up_mem_piece' K rfl
    · exact dg_mem_piece' K one_ne_zero rfl
    · exact dg_mem_piece' K (by norm_num) rfl
  · set A := Algebra.adjoin K
      (({E11 K, up K 0, dg K 1, dg K (-1)} : Finset (TT K)) : Set (TT K)) with hA
    have hE : E11 K ∈ A := Algebra.subset_adjoin (by simp)
    have hu : up K 0 ∈ A := Algebra.subset_adjoin (by simp)
    have hv : dg K 1 ∈ A := Algebra.subset_adjoin (by simp)
    have hw : dg K (-1) ∈ A := Algebra.subset_adjoin (by simp)
    have hdg : ∀ k : ℕ, dg K k ∈ A ∧ dg K (-(k : ℤ)) ∈ A := by
      intro k
      induction k with
      | zero =>
        have h0 : dg K 0 ∈ A := by
          rw [dg_zero_eq]
          exact A.sub_mem A.one_mem hE
        refine ⟨?_, ?_⟩ <;> simpa using h0
      | succ k ih =>
        constructor
        · have h := A.mul_mem hv ih.1
          rwa [dg_mul_dg, show (1 : ℤ) + k = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
        · have h := A.mul_mem hw ih.2
          rwa [dg_mul_dg, show (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
    have hdgall : ∀ j : ℤ, dg K j ∈ A := by
      intro j
      rcases Int.natAbs_eq j with h | h
      · rw [h]
        exact (hdg _).1
      · rw [h]
        exact (hdg _).2
    have hupall : ∀ j : ℤ, up K j ∈ A := by
      intro j
      have h := A.mul_mem hu (hdgall j)
      rwa [up_mul_dg, zero_add] at h
    have hupE : Submodule.map (upE K) ⊤ ≤ Subalgebra.toSubmodule A := by
      rw [← (lbasis K).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact hupall k
    have hdgE : Submodule.map (dgE K) ⊤ ≤ Subalgebra.toSubmodule A := by
      rw [← (lbasis K).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact hdgall k
    rw [eq_top_iff]
    intro M _
    rw [tmk_decomp K M, tmk_split]
    exact A.add_mem (A.add_mem (A.smul_mem hE _) (hupE (Submodule.mem_map_of_mem trivial)))
      (hdgE (Submodule.mem_map_of_mem trivial))

theorem tri_isConnectedFSG : IsConnectedFSG K (piece K) where
  isInternal := isInternal_of_proj K (piece K) (proj K) (proj_self K)
    (fun _ _ h => proj_other K h) (iSup_piece K)
  mul_le := piece_mul_le K
  one_mem := one_mem_piece K
  connected := piece_zero K
  finiteType := by
    obtain ⟨S, -, hS⟩ := tri_generated_in_degree_one K
    exact ⟨S, hS⟩
  finiteDim n := FiniteDimensional.span_of_finite K ((Set.finite_range _).subset (gen_subset K n))

/-- `T_{≥1} = T`: every left ideal containing all `T_p` with `p ≥ 1` is `T`, because
`1 = e₁₁ + (x e₂₂)(x⁻¹ e₂₂)`. -/
theorem tri_geOne_eq_top (I : Ideal (TT K)) (hI : ∀ p, 1 ≤ p → ∀ x ∈ piece K p, x ∈ I) :
    I = ⊤ := by
  have hE := hI 1 le_rfl _ (E11_mem_piece K)
  have hw := hI 1 le_rfl _ (dg_mem_piece' K (j := -1) (by norm_num) rfl)
  have h0 : dg K 0 ∈ I := by
    have h := I.mul_mem_left (dg K 1) hw
    rwa [dg_mul_dg, add_neg_cancel] at h
  rw [Ideal.eq_top_iff_one, one_eq_E11_add_dg0]
  exact I.add_mem hE h0

/-- The filtration `F_n = T₀ ⊕ ⋯ ⊕ T_n`. -/
def filt (n : ℕ) : Submodule K (TT K) := ⨆ (k : ℕ) (_ : k ≤ n), piece K k

theorem piece_le_filt {k n : ℕ} (h : k ≤ n) : piece K k ≤ filt K n :=
  le_iSup₂ (f := fun k (_ : k ≤ n) => piece K k) k h

theorem filt_mul (a b : ℕ) : filt K a * filt K b ≤ filt K (a + b) := by
  simp only [filt, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun i hi => iSup₂_le fun j hj => ?_
  exact (piece_mul_le K _ _).trans (iSup₂_le fun k hk => piece_le_filt K (by omega))

theorem pow_le_filt (n : ℕ) : filt K 1 ^ n ≤ filt K n := by
  induction n with
  | zero =>
    rw [pow_zero, ← piece_zero]
    exact piece_le_filt K le_rfl
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (filt_mul K n 1)

/-- A spanning family for `F_n`. -/
def filtVec (n : ℕ) : Fin (n + 1) × Fin 6 → TT K := fun p => genVec K p.1 p.2

theorem filt_le_span (n : ℕ) : filt K n ≤ Submodule.span K (Set.range (filtVec K n)) := by
  refine iSup₂_le fun k hk => Submodule.span_le.2 fun x hx => Submodule.subset_span ?_
  obtain ⟨i, rfl⟩ := gen_subset K k hx
  exact ⟨(⟨k, by omega⟩, i), rfl⟩

/-- Polynomial growth: the `n`-th power of the generating subspace `F₁ = T₀ ⊕ T₁` (which
contains `1` and the generators) has dimension at most `6 (n + 1)`, so `GKdim T ≤ 1`. -/
theorem tri_growth (n : ℕ) : Module.finrank K ↥(filt K 1 ^ n) ≤ 6 * (n + 1) := by
  have : FiniteDimensional K (Submodule.span K (Set.range (filtVec K n))) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  calc Module.finrank K ↥(filt K 1 ^ n)
      ≤ Module.finrank K (Submodule.span K (Set.range (filtVec K n))) :=
        Submodule.finrank_mono ((pow_le_filt K n).trans (filt_le_span K n))
    _ ≤ Fintype.card (Fin (n + 1) × Fin 6) := finrank_range_le_card (filtVec K n)
    _ = 6 * (n + 1) := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- `Z(T) = K`. -/
theorem tri_center : Subalgebra.center K (TT K) = ⊥ := by
  refine eq_bot_iff.2 fun z hz => ?_
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨a, f, g, rfl⟩ : ∃ a f g, z = tmk K a f g := ⟨_, _, _, tmk_decomp K z⟩
  have h1 := hz (E11 K)
  have h2 := hz (up K 0)
  rw [E11, tmk_mul, tmk_mul] at h1
  rw [up, tmk_mul, tmk_mul] at h2
  have hf : f = 0 := by
    have h := congrArg (fun M : TT K => M.1 0 1) h1
    simpa [tmk] using h
  have hg : g = algebraMap K (Lau K) a := by
    have h := congrArg (fun M : TT K => M.1 0 1) h2
    simpa [tmk, lmon_zero] using h
  rw [Algebra.mem_bot]
  exact ⟨a, by rw [algebraMap_tri, hf, hg]⟩

/-- `T` is ring-indecomposable: its only central idempotents are `0` and `1`. -/
theorem tri_central_idempotent (z : TT K) (hz : z ∈ Subalgebra.center K (TT K))
    (hzz : z * z = z) : z = 0 ∨ z = 1 := by
  rw [tri_center, Algebra.mem_bot] at hz
  obtain ⟨c, rfl⟩ := hz
  have hc : c * c = c := (algebraMap K (TT K)).injective (by rw [map_mul, hzz])
  have h : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · left
    rw [h, map_zero]
  · right
    rw [sub_eq_zero.mp h, map_one]

theorem E11_ne_zero : E11 K ≠ 0 := by
  intro h
  have h' := congrArg (fun M : TT K => M.1 0 0) h
  simp [E11, tmk] at h'

theorem dg_ne_zero (j : ℤ) : dg K j ≠ 0 := by
  intro h
  have h' := congrArg (fun M : TT K => M.1 1 1) h
  exact lmon_ne_zero K j (by simpa [dg, tmk] using h')

theorem tri_not_isDomain : ¬ IsDomain (TT K) := by
  intro hd
  rcases mul_eq_zero.mp (E11_mul_dg K 0) with h | h
  · exact E11_ne_zero K h
  · exact dg_ne_zero K 0 h

/-- `span_K {1, x, …, x^n}`. -/
def lspan (n : ℕ) : Submodule K (Lau K) :=
  Submodule.span K {f | ∃ i : ℕ, i ≤ n ∧ f = lmon K i}

/-- The left ideals `[[0, span_K {1, …, x^n}], [0, 0]]`. -/
def chain (n : ℕ) : Submodule (TT K) (TT K) where
  carrier := {M | M.1 0 0 = 0 ∧ M.1 1 1 = 0 ∧ M.1 0 1 ∈ lspan K n}
  add_mem' := by
    rintro M N ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ⟨by simp [h1, h1'], by simp [h2, h2'], by simpa using add_mem h3 h3'⟩
  zero_mem' := ⟨rfl, rfl, zero_mem _⟩
  smul_mem' := by
    rintro r M ⟨h1, h2, h3⟩
    obtain ⟨hr, a, ha⟩ := r.2
    have hM := M.2.1
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h1, hM]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h2, hr]
    · have h : (r • M).1 0 1 = a • M.1 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, h2, ha, Algebra.smul_def]
      rw [h]
      exact Submodule.smul_mem _ a h3

theorem chain_mono : Monotone (chain K) := by
  intro m n hmn M hM
  obtain ⟨h1, h2, h3⟩ := hM
  refine ⟨h1, h2, Submodule.span_mono ?_ h3⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans hmn, rfl⟩

theorem up_mem_chain (N : ℕ) : up K ((N + 1 : ℕ) : ℤ) ∈ chain K (N + 1) :=
  ⟨by simp [up, tmk], by simp [up, tmk], Submodule.subset_span ⟨N + 1, le_rfl, rfl⟩⟩

theorem lmon_succ_not_mem (N : ℕ) : lmon K ((N + 1 : ℕ) : ℤ) ∉ lspan K N := by
  intro h
  have hle : lspan K N ≤ LinearMap.ker (lc K ((N + 1 : ℕ) : ℤ)) := by
    rw [lspan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, lc_lmon, if_neg (by omega)]
  have h' := LinearMap.mem_ker.mp (hle h)
  rw [lc_lmon, if_pos rfl] at h'
  exact one_ne_zero h'

theorem tri_not_leftNoetherian : ¬ IsNoetherian (TT K) (TT K) := by
  intro h
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr h ⟨chain K, chain_mono K⟩
  have hNN : chain K N = chain K (N + 1) := hN (N + 1) (Nat.le_succ N)
  have hmem := up_mem_chain K N
  rw [← hNN] at hmem
  obtain ⟨-, -, h3⟩ := hmem
  exact lmon_succ_not_mem K N h3

/-- **Problem 4, negative answer.** Over every field `K`, the algebra `T` is connected finitely
semi-graded and generated in degree `1`, has `T_{≥1} = T` (so condition (iv) of `SAS` holds
vacuously), has finite Gelfand–Kirillov dimension (polynomial growth of degree `1`), has centre
`K`, and is neither a domain nor left noetherian. Its left global dimension `1` is proved in the
paper. -/
theorem lezama_problem4_counterexample :
    IsConnectedFSG K (piece K) ∧ GeneratedInDegreeOne K (piece K) ∧
      (∀ I : Ideal (TT K), (∀ p, 1 ≤ p → ∀ x ∈ piece K p, x ∈ I) → I = ⊤) ∧
      (∀ n, Module.finrank K ↥(filt K 1 ^ n) ≤ 6 * (n + 1)) ∧
      Subalgebra.center K (TT K) = ⊥ ∧ ¬ IsDomain (TT K) ∧ ¬ IsNoetherian (TT K) (TT K) :=
  ⟨tri_isConnectedFSG K, tri_generated_in_degree_one K, tri_geOne_eq_top K, tri_growth K,
    tri_center K, tri_not_isDomain K, tri_not_leftNoetherian K⟩

end Triangular

/-! ## Problem 5: Danielewski cylinders -/

section RingIdentities

variable {R : Type*} [CommRing R]

/-- `Φ(z₂) = z₁ - ½ x y₁ z₁ + x² t` (with `h = ½`). -/
def phiZ (h x y z t : R) : R := z - h * x * y * z + x ^ 2 * t

/-- `Φ(y₂) = -¾ y₁² + ¼ x y₁³ + 2 z₁ t - x y₁ z₁ t + x² t²` (with `h = ½`). -/
def phiY (h x y z t : R) : R :=
  -(3 * h ^ 2 * y ^ 2) + h ^ 2 * x * y ^ 3 + 2 * z * t - x * y * z * t + x ^ 2 * t ^ 2

/-- `Φ(s) = ½ y₁ z₁ - x t` (with `h = ½`). -/
def phiS (h x y z t : R) : R := h * y * z - x * t

/-- `Ψ(z₁) = z₂ + x s`. -/
def psiZ (x z s : R) : R := z + x * s

/-- `Ψ(y₁) = x y₂ + 2 z₂ s + x s²`. -/
def psiY (x y z s : R) : R := x * y + 2 * z * s + x * s ^ 2

/-- `Ψ(t) = ½ y₂ z₂ + 3/2 x y₂ s + 3/2 z₂ s² + ½ x s³` (with `h = ½`). -/
def psiT (h x y z s : R) : R := h * y * z + 3 * h * x * y * s + 3 * h * z * s ^ 2 + h * x * s ^ 3

theorem phi_wd (h x y z t : R) (hr : x ^ 1 * y - z ^ 2 + 1 = 0) (hh : 2 * h = 1) :
    x ^ 2 * phiY h x y z t - phiZ h x y z t ^ 2 + 1 = 0 := by
  unfold phiY phiZ
  linear_combination (h ^ 2 * x ^ 2 * y ^ 2 - 2 * h * x * y + 1) * hr +
    (-2 * h * x ^ 2 * y ^ 2 + t * x ^ 3 * y * z + x * y) * hh

theorem psi_wd (x y z s : R) (hr : x ^ 2 * y - z ^ 2 + 1 = 0) :
    x ^ 1 * psiY x y z s - psiZ x z s ^ 2 + 1 = 0 := by
  unfold psiY psiZ
  linear_combination hr

theorem phi_psi_y (h x y z t : R) (hr : x ^ 1 * y - z ^ 2 + 1 = 0) (hh : 2 * h = 1) :
    psiY x (phiY h x y z t) (phiZ h x y z t) (phiS h x y z t) = y := by
  unfold psiY phiY phiZ phiS
  linear_combination (h ^ 2 * x * y ^ 2 - 2 * h * y) * hr +
    (-2 * h * x * y ^ 2 + t * x ^ 2 * y * z + y) * hh

theorem phi_psi_z (h x y z t : R) : psiZ x (phiZ h x y z t) (phiS h x y z t) = z := by
  unfold psiZ phiZ phiS
  ring

theorem phi_psi_t (h x y z t : R) (hr : x ^ 1 * y - z ^ 2 + 1 = 0) (hh : 2 * h = 1) :
    psiT h x (phiY h x y z t) (phiZ h x y z t) (phiS h x y z t) = t := by
  unfold psiT phiY phiZ phiS
  linear_combination (2 * h ^ 4 * x * y ^ 3 * z - 6 * h ^ 3 * t * x ^ 2 * y ^ 2 -
      3 * h ^ 3 * y ^ 2 * z + 2 * h ^ 2 * t * x ^ 2 * y ^ 2 + 2 * h ^ 2 * t * x * y +
      h * t * x * y - 2 * h * t) * hr +
    (-4 * h ^ 3 * x * y ^ 3 * z + 2 * h ^ 2 * t * x ^ 3 * y ^ 3 + 6 * h ^ 2 * t * x ^ 2 * y ^ 2 -
      2 * h * t ^ 2 * x ^ 3 * y * z + h * t * x ^ 2 * y ^ 2 - h * t * x * y + t) * hh

theorem psi_phi_y (h x y z s : R) (hr : x ^ 2 * y - z ^ 2 + 1 = 0) (hh : 2 * h = 1) :
    phiY h x (psiY x y z s) (psiZ x z s) (psiT h x y z s) = y := by
  unfold phiY psiY psiZ psiT
  linear_combination (-21 * h ^ 2 * s ^ 4 * x ^ 2 - 8 * h ^ 2 * s ^ 3 * x * z -
      18 * h ^ 2 * s ^ 2 * x ^ 2 * y + 12 * h ^ 2 * s ^ 2 - h ^ 2 * x ^ 2 * y ^ 2 +
      11 * h * s ^ 4 * x ^ 2 + 6 * h * s ^ 3 * x * z + 12 * h * s ^ 2 * x ^ 2 * y -
      6 * h * s ^ 2 + 2 * h * s * x * y * z + h * x ^ 2 * y ^ 2 - 2 * h * y) * hr +
    (h * s ^ 6 * x ^ 4 + 6 * h * s ^ 5 * x ^ 3 * z + 15 * h * s ^ 4 * x ^ 4 * y +
      9 * h * s ^ 4 * x ^ 2 + 20 * h * s ^ 3 * x ^ 3 * y * z - 2 * h * s ^ 3 * x * z +
      15 * h * s ^ 2 * x ^ 4 * y ^ 2 - 6 * h * s ^ 2 + 6 * h * s * x ^ 3 * y ^ 2 * z -
      6 * h * s * x * y * z + h * x ^ 4 * y ^ 3 - h * x ^ 2 * y ^ 2 + y) * hh

theorem psi_phi_z (h x y z s : R) (hr : x ^ 2 * y - z ^ 2 + 1 = 0) (hh : 2 * h = 1) :
    phiZ h x (psiY x y z s) (psiZ x z s) (psiT h x y z s) = z := by
  unfold phiZ psiY psiZ psiT
  linear_combination (2 * h * s * x) * hr + (-s * x) * hh

theorem psi_phi_s (h x y z s : R) (hr : x ^ 2 * y - z ^ 2 + 1 = 0) (hh : 2 * h = 1) :
    phiS h x (psiY x y z s) (psiZ x z s) (psiT h x y z s) = s := by
  unfold phiS psiY psiZ psiT
  linear_combination (-2 * h * s) * hr + s * hh

variable {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]

theorem map_phiZ (f : F) (h x y z t : R) :
    f (phiZ h x y z t) = phiZ (f h) (f x) (f y) (f z) (f t) := by
  simp [phiZ]

theorem map_phiY (f : F) (h x y z t : R) :
    f (phiY h x y z t) = phiY (f h) (f x) (f y) (f z) (f t) := by
  simp [phiY, map_ofNat]

theorem map_phiS (f : F) (h x y z t : R) :
    f (phiS h x y z t) = phiS (f h) (f x) (f y) (f z) (f t) := by
  simp [phiS]

theorem map_psiZ (f : F) (x z s : R) : f (psiZ x z s) = psiZ (f x) (f z) (f s) := by
  simp [psiZ]

theorem map_psiY (f : F) (x y z s : R) : f (psiY x y z s) = psiY (f x) (f y) (f z) (f s) := by
  simp [psiY, map_ofNat]

theorem map_psiT (f : F) (h x y z s : R) :
    f (psiT h x y z s) = psiT (f h) (f x) (f y) (f z) (f s) := by
  simp [psiT, map_ofNat]

end RingIdentities

section Danielewski

variable (K : Type*) [Field K]

/-- `x^n y - z² + 1` in `K[x, y, z]` (variables `X 0, X 1, X 2`). -/
def danRel (n : ℕ) : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2 + 1

/-- The Danielewski surface algebra `D_n = K[x, y, z] / (x^n y - z² + 1)`. -/
abbrev Dan (n : ℕ) := MvPolynomial (Fin 3) K ⧸ Ideal.span {danRel K n}

/-- The class of the variable `X i` in `D_n`. -/
def dvar (n : ℕ) (i : Fin 3) : Dan K n := Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem dan_rel (n : ℕ) : dvar K n 0 ^ n * dvar K n 1 - dvar K n 2 ^ 2 + 1 = 0 := by
  have h : Ideal.Quotient.mk (Ideal.span {danRel K n}) (danRel K n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [danRel, map_add, map_sub, map_mul, map_pow, map_pow, map_one] at h
  exact h

/-- `x` in `D_n[t]`. -/
def px (n : ℕ) : Polynomial (Dan K n) := Polynomial.C (dvar K n 0)

/-- `y` in `D_n[t]`. -/
def py (n : ℕ) : Polynomial (Dan K n) := Polynomial.C (dvar K n 1)

/-- `z` in `D_n[t]`. -/
def pz (n : ℕ) : Polynomial (Dan K n) := Polynomial.C (dvar K n 2)

/-- The cylinder variable `t` of `D_n[t]`. -/
def pt (n : ℕ) : Polynomial (Dan K n) := Polynomial.X

/-- `½` in `D_n[t]`. -/
def ph (n : ℕ) : Polynomial (Dan K n) := algebraMap K (Polynomial (Dan K n)) 2⁻¹

theorem prel (n : ℕ) : px K n ^ n * py K n - pz K n ^ 2 + 1 = 0 := by
  have h := congrArg (Polynomial.C : Dan K n →+* Polynomial (Dan K n)) (dan_rel K n)
  rw [map_add, map_sub, map_mul, map_pow, map_pow, map_one, map_zero] at h
  exact h

variable [NeZero (2 : K)]

theorem ph_two (n : ℕ) : 2 * ph K n = 1 := by
  rw [ph, ← map_ofNat (algebraMap K (Polynomial (Dan K n))) 2, ← map_mul,
    mul_inv_cancel₀ two_ne_zero, map_one]

/-- Images of `x, y₂, z₂` under `Φ`. -/
def phiImg : Fin 3 → Polynomial (Dan K 1) :=
  ![px K 1, phiY (ph K 1) (px K 1) (py K 1) (pz K 1) (pt K 1),
    phiZ (ph K 1) (px K 1) (py K 1) (pz K 1) (pt K 1)]

/-- Images of `x, y₁, z₁` under `Ψ`. -/
def psiImg : Fin 3 → Polynomial (Dan K 2) :=
  ![px K 2, psiY (px K 2) (py K 2) (pz K 2) (pt K 2), psiZ (px K 2) (pz K 2) (pt K 2)]

theorem phiImg_rel : MvPolynomial.aeval (phiImg K) (danRel K 2) = 0 := by
  simp only [danRel, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X]
  exact phi_wd (R := Polynomial (Dan K 1)) _ _ _ _ _ (prel K 1) (ph_two K 1)

omit [NeZero (2 : K)] in
theorem psiImg_rel : MvPolynomial.aeval (psiImg K) (danRel K 1) = 0 := by
  simp only [danRel, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X]
  exact psi_wd (R := Polynomial (Dan K 2)) _ _ _ _ (prel K 2)

theorem phiImg_ker : ∀ a ∈ Ideal.span {danRel K 2}, MvPolynomial.aeval (phiImg K) a = 0 := by
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul, phiImg_rel, mul_zero]

omit [NeZero (2 : K)] in
theorem psiImg_ker : ∀ a ∈ Ideal.span {danRel K 1}, MvPolynomial.aeval (psiImg K) a = 0 := by
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul, psiImg_rel, mul_zero]

/-- `Φ` on `D₂`. -/
def phi0 : Dan K 2 →ₐ[K] Polynomial (Dan K 1) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (phiImg K)) (phiImg_ker K)

/-- `Ψ` on `D₁`. -/
def psi0 : Dan K 1 →ₐ[K] Polynomial (Dan K 2) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (psiImg K)) (psiImg_ker K)

/-- `Φ : D₂[s] → D₁[t]`. -/
def Phi : Polynomial (Dan K 2) →ₐ[K] Polynomial (Dan K 1) :=
  Polynomial.aevalTower (phi0 K) (phiS (ph K 1) (px K 1) (py K 1) (pz K 1) (pt K 1))

/-- `Ψ : D₁[t] → D₂[s]`. -/
def Psi : Polynomial (Dan K 1) →ₐ[K] Polynomial (Dan K 2) :=
  Polynomial.aevalTower (psi0 K) (psiT (ph K 2) (px K 2) (py K 2) (pz K 2) (pt K 2))

theorem phi0_dvar (i : Fin 3) : phi0 K (dvar K 2 i) = phiImg K i := by
  have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span {danRel K 2})
    (MvPolynomial.aeval (phiImg K)) (phiImg_ker K)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  exact h

omit [NeZero (2 : K)] in
theorem psi0_dvar (i : Fin 3) : psi0 K (dvar K 1 i) = psiImg K i := by
  have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span {danRel K 1})
    (MvPolynomial.aeval (psiImg K)) (psiImg_ker K)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  exact h

theorem Phi_px : Phi K (px K 2) = px K 1 := by
  rw [Phi, show px K 2 = Polynomial.C (dvar K 2 0) from rfl,
    Polynomial.aevalTower_C, phi0_dvar]
  rfl

theorem Phi_py : Phi K (py K 2) = phiY (ph K 1) (px K 1) (py K 1) (pz K 1) (pt K 1) := by
  rw [Phi, show py K 2 = Polynomial.C (dvar K 2 1) from rfl,
    Polynomial.aevalTower_C, phi0_dvar]
  rfl

theorem Phi_pz : Phi K (pz K 2) = phiZ (ph K 1) (px K 1) (py K 1) (pz K 1) (pt K 1) := by
  rw [Phi, show pz K 2 = Polynomial.C (dvar K 2 2) from rfl,
    Polynomial.aevalTower_C, phi0_dvar]
  rfl

theorem Phi_pt : Phi K (pt K 2) = phiS (ph K 1) (px K 1) (py K 1) (pz K 1) (pt K 1) := by
  simp [Phi, pt]

theorem Phi_ph : Phi K (ph K 2) = ph K 1 := by
  rw [ph, ph, AlgHom.commutes]

omit [NeZero (2 : K)] in
theorem Psi_px : Psi K (px K 1) = px K 2 := by
  rw [Psi, show px K 1 = Polynomial.C (dvar K 1 0) from rfl,
    Polynomial.aevalTower_C, psi0_dvar]
  rfl

omit [NeZero (2 : K)] in
theorem Psi_py : Psi K (py K 1) = psiY (px K 2) (py K 2) (pz K 2) (pt K 2) := by
  rw [Psi, show py K 1 = Polynomial.C (dvar K 1 1) from rfl,
    Polynomial.aevalTower_C, psi0_dvar]
  rfl

omit [NeZero (2 : K)] in
theorem Psi_pz : Psi K (pz K 1) = psiZ (px K 2) (pz K 2) (pt K 2) := by
  rw [Psi, show pz K 1 = Polynomial.C (dvar K 1 2) from rfl,
    Polynomial.aevalTower_C, psi0_dvar]
  rfl

omit [NeZero (2 : K)] in
theorem Psi_pt : Psi K (pt K 1) = psiT (ph K 2) (px K 2) (py K 2) (pz K 2) (pt K 2) := by
  simp [Psi, pt]

omit [NeZero (2 : K)] in
theorem Psi_ph : Psi K (ph K 1) = ph K 2 := by
  rw [ph, ph, AlgHom.commutes]

theorem Phi_comp_Psi : (Phi K).comp (Psi K) = AlgHom.id K (Polynomial (Dan K 1)) := by
  apply Polynomial.algHom_ext'
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change Phi K (Psi K (px K 1)) = px K 1
      rw [Psi_px, Phi_px]
    · change Phi K (Psi K (py K 1)) = py K 1
      rw [Psi_py, map_psiY, Phi_px, Phi_py, Phi_pz, Phi_pt]
      exact phi_psi_y (R := Polynomial (Dan K 1)) _ _ _ _ _ (prel K 1) (ph_two K 1)
    · change Phi K (Psi K (pz K 1)) = pz K 1
      rw [Psi_pz, map_psiZ, Phi_px, Phi_pz, Phi_pt]
      exact phi_psi_z (R := Polynomial (Dan K 1)) _ _ _ _ _
  · change Phi K (Psi K (pt K 1)) = pt K 1
    rw [Psi_pt, map_psiT, Phi_ph, Phi_px, Phi_py, Phi_pz, Phi_pt]
    exact phi_psi_t (R := Polynomial (Dan K 1)) _ _ _ _ _ (prel K 1) (ph_two K 1)

theorem Psi_comp_Phi : (Psi K).comp (Phi K) = AlgHom.id K (Polynomial (Dan K 2)) := by
  apply Polynomial.algHom_ext'
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change Psi K (Phi K (px K 2)) = px K 2
      rw [Phi_px, Psi_px]
    · change Psi K (Phi K (py K 2)) = py K 2
      rw [Phi_py, map_phiY, Psi_ph, Psi_px, Psi_py, Psi_pz, Psi_pt]
      exact psi_phi_y (R := Polynomial (Dan K 2)) _ _ _ _ _ (prel K 2) (ph_two K 2)
    · change Psi K (Phi K (pz K 2)) = pz K 2
      rw [Phi_pz, map_phiZ, Psi_ph, Psi_px, Psi_py, Psi_pz, Psi_pt]
      exact psi_phi_z (R := Polynomial (Dan K 2)) _ _ _ _ _ (prel K 2) (ph_two K 2)
  · change Psi K (Phi K (pt K 2)) = pt K 2
    rw [Phi_pt, map_phiS, Psi_ph, Psi_px, Psi_py, Psi_pz, Psi_pt]
    exact psi_phi_s (R := Polynomial (Dan K 2)) _ _ _ _ _ (prel K 2) (ph_two K 2)

/-- **Proposition 5.1.** `D₂[s] ≅ D₁[t]` whenever `2 ≠ 0` in `K`. -/
def danCylinder : Polynomial (Dan K 2) ≃ₐ[K] Polynomial (Dan K 1) :=
  AlgEquiv.ofAlgHom (Phi K) (Psi K) (Phi_comp_Psi K) (Psi_comp_Phi K)

/-- `(E ⊗ D₂)[s] ≅ (E ⊗ D₁)[t]` for every `K`-algebra `E`. -/
def tensorCylinder (E : Type*) [Ring E] [Algebra K E] :
    Polynomial (E ⊗[K] Dan K 2) ≃ₐ[K] Polynomial (E ⊗[K] Dan K 1) :=
  (polyEquivTensor K (E ⊗[K] Dan K 2)).trans <|
    (Algebra.TensorProduct.assoc K K K E (Dan K 2) (Polynomial K)).trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl ((polyEquivTensor K (Dan K 2)).symm.trans
        ((danCylinder K).trans (polyEquivTensor K (Dan K 1))))).trans <|
        (Algebra.TensorProduct.assoc K K K E (Dan K 1) (Polynomial K)).symm.trans
          (polyEquivTensor K (E ⊗[K] Dan K 1)).symm

end Danielewski

section Examples

variable (K : Type*) [Field K]

/-- `v² - u³ - u` in `K[u, v]` (variables `X 0, X 1`). -/
def ellRel : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0

/-- The affine curve algebra `C = K[u, v] / (v² - u³ - u)`. -/
abbrev Ell := MvPolynomial (Fin 2) K ⧸ Ideal.span {ellRel K}

/-- `B_n^aug = D_n ⊗ C` (commutative, augmented). -/
abbrev Baug (n : ℕ) := Dan K n ⊗[K] Ell K

/-- The relation `q p = p q + 1` of the first Weyl algebra. -/
inductive WeylRel : FreeAlgebra K (Fin 2) → FreeAlgebra K (Fin 2) → Prop
  | comm : WeylRel (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 + 1)

/-- The first Weyl algebra `A₁(K) = K⟨p, q⟩ / (qp - pq - 1)`. -/
abbrev Weyl := RingQuot (WeylRel K)

/-- `p ∈ A₁(K)`. -/
def wp : Weyl K := RingQuot.mkAlgHom K (WeylRel K) (FreeAlgebra.ι K 0)

/-- `q ∈ A₁(K)`. -/
def wq : Weyl K := RingQuot.mkAlgHom K (WeylRel K) (FreeAlgebra.ι K 1)

theorem weyl_comm : wq K * wp K - wp K * wq K = 1 := by
  have h := RingQuot.mkAlgHom_rel K (WeylRel.comm (K := K))
  rw [map_mul, map_add, map_mul, map_one] at h
  rw [wq, wp, h, add_sub_cancel_left]

/-- `B_n^npi = A₁(K) ⊗ D_n` (noncommutative, not PI). -/
abbrev Bnpi (n : ℕ) := Weyl K ⊗[K] Dan K n

/-- A left ideal containing `a` and `b` with `b a - a b = 1` is the whole ring. -/
theorem ideal_eq_top_of_comm {B : Type*} [Ring B] (I : Ideal B) {a b : B}
    (hab : b * a - a * b = 1) (ha : a ∈ I) (hb : b ∈ I) : I = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← hab]
  exact I.sub_mem (I.mul_mem_left b ha) (I.mul_mem_left a hb)

/-- In `A₁(K)`, any left ideal containing `p` and `q` is everything (`A₁(K)_{≥1} = A₁(K)`). -/
theorem weyl_ideal_eq_top (I : Ideal (Weyl K)) (hp : wp K ∈ I) (hq : wq K ∈ I) : I = ⊤ :=
  ideal_eq_top_of_comm I (weyl_comm K) hp hq

/-- In `A₁(K) ⊗ D`, any left ideal containing `p ⊗ 1` and `q ⊗ 1` is everything, so
`B_{≥1} = B` for `B = A₁(K) ⊗ D_n`. -/
theorem weyl_tensor_ideal_eq_top {D : Type*} [Ring D] [Algebra K D] (I : Ideal (Weyl K ⊗[K] D))
    (hp : wp K ⊗ₜ[K] (1 : D) ∈ I) (hq : wq K ⊗ₜ[K] (1 : D) ∈ I) : I = ⊤ := by
  have h1 : wq K ⊗ₜ[K] (1 : D) * wp K ⊗ₜ[K] (1 : D) - wp K ⊗ₜ[K] (1 : D) * wq K ⊗ₜ[K] (1 : D) =
      1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.sub_tmul, weyl_comm, Algebra.TensorProduct.one_def]
  exact ideal_eq_top_of_comm (B := Weyl K ⊗[K] D) I h1 hp hq

variable [NeZero (2 : K)]

/-- `B₂^aug[s] ≅ B₁^aug[t]`. -/
def baugCylinder : Polynomial (Baug K 2) ≃ₐ[K] Polynomial (Baug K 1) :=
  (Polynomial.mapAlgEquiv (Algebra.TensorProduct.comm K (Dan K 2) (Ell K))).trans <|
    (tensorCylinder K (Ell K)).trans
      (Polynomial.mapAlgEquiv (Algebra.TensorProduct.comm K (Ell K) (Dan K 1)))

/-- `B₂^npi[s] ≅ B₁^npi[t]`. -/
def bnpiCylinder : Polynomial (Bnpi K 2) ≃ₐ[K] Polynomial (Bnpi K 1) :=
  tensorCylinder K (Weyl K)

/-- `D₁` is not cancellative once `D₁ ≇ D₂` (Makar-Limanov invariant, paper). -/
theorem dan_not_cancellative (h : IsEmpty (Dan K 1 ≃ₐ[K] Dan K 2)) :
    ¬ IsCancellative K (Dan K 1) :=
  not_isCancellative_of_cylinder K (A := Dan K 1) (B := Dan K 2) (danCylinder K).symm h

/-- **Problem 5, Theorem 2A reduction.** `B₁^aug = D₁ ⊗ C` is not cancellative once
`B₁^aug ≇ B₂^aug` (proved in the paper via `ML(B₁^aug) = C`, `ML(B₂^aug) = C[x]`). -/
theorem baug_not_cancellative (h : IsEmpty (Baug K 1 ≃ₐ[K] Baug K 2)) :
    ¬ IsCancellative K (Baug K 1) :=
  not_isCancellative_of_cylinder K (A := Baug K 1) (B := Baug K 2) (baugCylinder K).symm h

/-- **Problem 5, Theorem 2B reduction.** `B₁^npi = A₁(K) ⊗ D₁` is not cancellative once
`B₁^npi ≇ B₂^npi` (proved in the paper via the centres `Z(B_i^npi) = D_i`). -/
theorem bnpi_not_cancellative (h : IsEmpty (Bnpi K 1 ≃ₐ[K] Bnpi K 2)) :
    ¬ IsCancellative K (Bnpi K 1) :=
  not_isCancellative_of_cylinder K (A := Bnpi K 1) (B := Bnpi K 2) (bnpiCylinder K).symm h

/-- The cylinder isomorphisms behind Problem 5. -/
theorem lezama_problem5_cylinders :
    Nonempty (Polynomial (Dan K 2) ≃ₐ[K] Polynomial (Dan K 1)) ∧
      Nonempty (Polynomial (Baug K 2) ≃ₐ[K] Polynomial (Baug K 1)) ∧
      Nonempty (Polynomial (Bnpi K 2) ≃ₐ[K] Polynomial (Bnpi K 1)) :=
  ⟨⟨danCylinder K⟩, ⟨baugCylinder K⟩, ⟨bnpiCylinder K⟩⟩

end Examples

/-! ## Proposition 5.2 and smoothness certificates -/

section Certificates

variable (K : Type*) [Field K]

/-- `δ₁ = x ∂/∂z + 2z ∂/∂y` on `K[x, y, z]`. -/
def delta1 : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  MvPolynomial.mkDerivation K ![0, MvPolynomial.X 2 + MvPolynomial.X 2, MvPolynomial.X 0]

/-- `δ₂ = y ∂/∂z + 2z ∂/∂x` on `K[x, y, z]`. -/
def delta2 : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  MvPolynomial.mkDerivation K ![MvPolynomial.X 2 + MvPolynomial.X 2, 0, MvPolynomial.X 1]

/-- `δ₀ = x² ∂/∂z + 2z ∂/∂y` on `K[x, y, z]`. -/
def delta0 : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  MvPolynomial.mkDerivation K ![0, MvPolynomial.X 2 + MvPolynomial.X 2, MvPolynomial.X 0 ^ 2]

theorem delta1_rel : delta1 K (danRel K 1) = 0 := by
  simp [delta1, danRel, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem delta2_rel : delta2 K (danRel K 1) = 0 := by
  simp [delta2, danRel, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem delta0_rel : delta0 K (danRel K 2) = 0 := by
  simp [delta0, danRel, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem delta1_nilpotent (i : Fin 3) : (⇑(delta1 K))^[3] (MvPolynomial.X i) = 0 := by
  fin_cases i <;> simp [delta1]

theorem delta2_nilpotent (i : Fin 3) : (⇑(delta2 K))^[3] (MvPolynomial.X i) = 0 := by
  fin_cases i <;> simp [delta2]

theorem delta0_nilpotent (i : Fin 3) : (⇑(delta0 K))^[3] (MvPolynomial.X i) = 0 := by
  fin_cases i <;> simp [delta0, Derivation.leibniz_pow]

/-- `D₁` is smooth: `2 f - 2x ∂f/∂x - z ∂f/∂z = 2` for `f = xy - z² + 1`. -/
theorem dan1_jacobian_certificate :
    2 * danRel K 1 - 2 * MvPolynomial.X 0 * MvPolynomial.pderiv 0 (danRel K 1) -
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 (danRel K 1) = 2 := by
  simp [danRel, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
  ring

/-- `C` is smooth: `18u g - 2(3u² + 2) ∂g/∂u - 9uv ∂g/∂v = 4` for `g = v² - u³ - u`. -/
theorem ell_jacobian_certificate :
    18 * MvPolynomial.X 0 * ellRel K - 2 * (3 * MvPolynomial.X 0 ^ 2 + 2) *
        MvPolynomial.pderiv 0 (ellRel K) -
      9 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.pderiv 1 (ellRel K) = 4 := by
  simp [ellRel, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
  ring

end Certificates

end

end LezamaSasAlgebras
