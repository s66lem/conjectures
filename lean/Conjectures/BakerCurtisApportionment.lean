import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! # Matrix apportionment and nilpotent Jordan blocks -/

namespace BakerCurtisApportionment

open Matrix
open scoped Matrix

noncomputable section

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsUniform {n : ℕ} (B : Sq n) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ i j, ‖B i j‖ = κ

def IsApportionmentConst {n : ℕ} (A : Sq n) (κ : ℝ) : Prop :=
  ∃ M : Sq n, IsUnit M.det ∧ IsUniform (M * A * M⁻¹) κ

def IsApportionable {n : ℕ} (A : Sq n) : Prop := ∃ κ, IsApportionmentConst A κ

def jordanNilp (m : ℕ) : Sq m := fun i j => if j.val = i.val + 1 then 1 else 0

def blockDiag {n m : ℕ} (A : Sq n) (B : Sq m) : Sq (n + m) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

def residual {n : ℕ} (C : Sq n) (u v : Fin n → ℂ) : Sq n :=
  C - Matrix.vecMulVec u v

structure Gadget (m : ℕ) where
  C : Sq (m + 1)
  u : Fin (m + 1) → ℂ
  v : Fin (m + 1) → ℂ
  uniform : IsUniform C 1
  norm_u : ∀ i, ‖u i‖ = 1
  norm_v : ∀ i, ‖v i‖ = 1
  right_fixed : C *ᵥ u = u
  left_fixed : v ᵥ* C = v
  paired : v ⬝ᵥ u = 1
  vanishes : residual C u v ^ m = 0
  sharp : residual C u v ^ (m - 1) ≠ 0

def HasGoodIndex {m : ℕ} (G : Gadget m) (i : Fin (m + 1)) : Prop :=
  G.C i i = 1 ∧ ∃ ψ : Fin (m + 1) → ℂ, ψ ᵥ* G.C = 0 ∧ ψ i ≠ 0

theorem zero_apportionable (n : ℕ) : IsApportionable (0 : Sq n) := by
  refine ⟨0, 1, by simp, le_rfl, ?_⟩
  simp

theorem apportionmentConst_pos {n : ℕ} {A : Sq n} {κ : ℝ}
    (hA : A ≠ 0) (h : IsApportionmentConst A κ) : 0 < κ := by
  obtain ⟨M, hM, hκ, hB⟩ := h
  apply lt_of_le_of_ne hκ
  rintro rfl
  have hz : M * A * M⁻¹ = 0 := by
    ext i j
    exact norm_eq_zero.mp (hB i j)
  have h := congrArg (fun B : Sq n => M⁻¹ * B * M) hz
  exact hA (by simpa [Matrix.mul_assoc, M.nonsing_inv_mul hM,
    M.nonsing_inv_mul_cancel_left _ hM] using h)

private def ζ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private def η : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩

private theorem phase_sum : ζ + η = 1 := by
  apply Complex.ext <;> norm_num [ζ, η]

private theorem norm_phase (x : ℂ) (h : x = ζ ∨ x = η) : ‖x‖ = 1 := by
  have hsq := Complex.sq_norm x
  rw [Complex.normSq_apply] at hsq
  have hn := norm_nonneg x
  rcases h with rfl | rfl <;> dsimp [ζ, η] at hsq hn ⊢ <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private def rowOne : Fin 2 → ℂ := ![ζ, η]
private def matOne : Sq 2 := fun _ j => rowOne j

def gadgetOne : Gadget 1 where
  C := matOne
  u := fun _ => 1
  v := rowOne
  uniform := ⟨zero_le_one, fun _ j => by fin_cases j <;> apply norm_phase <;> simp [matOne, rowOne]⟩
  norm_u := fun _ => norm_one
  norm_v := fun j => by fin_cases j <;> apply norm_phase <;> simp [rowOne]
  right_fixed := by ext i : 1; simp [matOne, mulVec, dotProduct, Fin.sum_univ_two, rowOne, phase_sum]
  left_fixed := by
    ext i : 1
    simp [vecMul, dotProduct, Fin.sum_univ_two, matOne, ← add_mul, rowOne, phase_sum]
  paired := by simp [dotProduct, rowOne, Fin.sum_univ_two, phase_sum]
  vanishes := by ext i j; simp [residual, matOne, vecMulVec]
  sharp := by simp

private def matTwo : Sq 3 := !![-1, 1, 1; 1, 1, -1; -1, 1, 1]
private def rowTwo : Fin 3 → ℂ := ![1, 1, -1]

def gadgetTwo : Gadget 2 where
  C := matTwo
  u := fun _ => 1
  v := rowTwo
  uniform := ⟨zero_le_one, by intro i j; fin_cases i <;> fin_cases j <;> simp [matTwo]⟩
  norm_u := fun _ => norm_one
  norm_v := by intro i; fin_cases i <;> simp [rowTwo]
  right_fixed := by
    ext i : 1
    fin_cases i <;> norm_num [matTwo, mulVec, dotProduct, Fin.sum_univ_succ]
  left_fixed := by
    ext i : 1
    fin_cases i <;> norm_num [matTwo, rowTwo, vecMul, dotProduct, Fin.sum_univ_succ]
  paired := by norm_num [rowTwo, dotProduct, Fin.sum_univ_succ]
  vanishes := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sq, mul_apply, Fin.sum_univ_succ, residual, vecMulVec, matTwo, rowTwo,
        Matrix.vecHead, Matrix.vecTail] <;>
      norm_num [show (![-1, 1, 1] : Fin 3 → ℂ) 2 = 1 by rfl]
  sharp := by
    intro h
    have h' := congrFun (congrFun h 0) 0
    norm_num [residual, vecMulVec, matTwo, rowTwo] at h'

theorem gadgetTwo_good : HasGoodIndex gadgetTwo 2 := by
  refine ⟨by simp [gadgetTwo, matTwo], ![1, 0, -1], ?_, by simp⟩
  ext i : 1
  fin_cases i <;> norm_num [gadgetTwo, matTwo, vecMul, dotProduct, Fin.sum_univ_succ]

section LinearAlgebra

variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

/-- Independence of a Jordan chain, indexed from the generating vector. -/
theorem chain_independent (f : Module.End ℂ V) (r : ℕ) (y : V)
    (h : (f ^ r) y ≠ 0) (hz : (f ^ (r + 1)) y = 0) :
    LinearIndependent ℂ (fun i : Fin (r + 1) => (f ^ i.val) y) := by
  induction r generalizing y with
  | zero =>
    have hy : y ≠ 0 := by simpa using h
    change LinearIndependent ℂ (fun i : Fin 1 => (f ^ i.val) y)
    apply linearIndependent_unique_iff.mpr
    simpa using hy
  | succ r ih =>
    apply linearIndependent_finSucc.mpr
    have tail_eq : Fin.tail (fun i : Fin (r + 1 + 1) => (f ^ i.val) y) =
        (fun i : Fin (r + 1) => (f ^ i.val) (f y)) := by
      funext i
      change (f ^ (i.val + 1)) y = _
      rw [pow_succ, Module.End.mul_apply]
    rw [tail_eq]
    refine ⟨ih (f y) (by simpa only [pow_succ f r, Module.End.mul_apply] using h)
      (by simpa only [pow_succ f (r + 1), Module.End.mul_apply] using hz), ?_⟩
    have hs : Submodule.span ℂ (Set.range (fun i : Fin (r + 1) => (f ^ i.val) (f y)))
        ≤ LinearMap.ker (f ^ (r + 1)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (f ^ (r + 1)) ((f ^ i.val) (f y)) = 0
      calc
        _ = (f ^ (r + 1 + i.val + 1)) y := by
          rw [pow_succ f (r + 1 + i.val), pow_add f (r + 1) i.val, Module.End.mul_apply,
            Module.End.mul_apply]
        _ = (f ^ i.val) ((f ^ (r + 1 + 1)) y) := by
          rw [show r + 1 + i.val + 1 = i.val + (r + 1 + 1) by omega, pow_add, Module.End.mul_apply]
        _ = 0 := by rw [hz, map_zero]
    intro hmem
    apply h
    simpa using hs hmem

private theorem intertwine_pow (f : Module.End ℂ V) (g : Module.End ℂ W)
    (p : V →ₗ[ℂ] W) (hp : ∀ x, p (f x) = g (p x)) (r : ℕ) (x : V) :
    p ((f ^ r) x) = (g ^ r) (p x) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hp, ih]

/-- Nilpotence of an extension from the exponents on the subspace and quotient. -/
theorem extension_pow_zero (f : Module.End ℂ V) (g : Module.End ℂ W) (t : Module.End ℂ Z)
    (ι : V →ₗ[ℂ] W) (q : W →ₗ[ℂ] Z) (hker : LinearMap.ker q ≤ LinearMap.range ι)
    (hι : ∀ x, ι (f x) = g (ι x)) (hq : ∀ x, q (g x) = t (q x))
    {m k : ℕ} (hm : f ^ m = 0) (hk : t ^ k = 0) : g ^ (m + k) = 0 := by
  ext x
  have hmem : (g ^ k) x ∈ LinearMap.ker q := by
    change q ((g ^ k) x) = 0
    rw [intertwine_pow g t q hq, hk, LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := hker hmem
  rw [pow_add, Module.End.mul_apply, ← hy, ← intertwine_pow f g ι hι, hm]
  simp

/-- The nullity of a power grows by at most the nullity of the original map per step. -/
theorem nullity_pow_le [FiniteDimensional ℂ V] (f : Module.End ℂ V)
    (hker : Module.finrank ℂ (LinearMap.ker f) ≤ 1) (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (f ^ r)) ≤ r := by
  induction r with
  | zero => simp [Module.End.one_eq_id]
  | succ r ih =>
    let S := LinearMap.ker (f ^ (r + 1))
    let g := f.domRestrict S
    have hr : LinearMap.range g ≤ LinearMap.ker (f ^ r) := by
      rintro _ ⟨x, rfl⟩
      change (f ^ r) (f x.val) = 0
      have hx := x.property
      change (f ^ (r + 1)) x.val = 0 at hx
      simpa only [pow_succ, Module.End.mul_apply] using hx
    let e : LinearMap.ker g →ₗ[ℂ] LinearMap.ker f :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he : Function.Injective e := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker f => z.val) h
    have h₁ := Submodule.finrank_mono hr
    have h₂ := LinearMap.finrank_le_finrank_of_injective he
    have h₃ := g.finrank_range_add_finrank_ker
    change Module.finrank ℂ S ≤ r + 1
    omega

end LinearAlgebra

namespace Gadget

def action {m : ℕ} (G : Gadget m) : Module.End ℂ (Fin (m+1) → ℂ) :=
  Matrix.toLinAlgEquiv' (residual G.C G.u G.v)

def dual {m : ℕ} (G : Gadget m) : (Fin (m+1) → ℂ) →ₗ[ℂ] ℂ :=
  dotProductBilin ℂ ℂ G.v

theorem action_apply {m : ℕ} (G : Gadget m) (x : Fin (m+1) → ℂ) :
    G.action x = G.C *ᵥ x - G.dual x • G.u := by
  simp [Gadget.action, Matrix.toLinAlgEquiv'_apply, residual,
    vecMulVec_mulVec, op_smul_eq_smul, Gadget.dual]

theorem dual_action {m : ℕ} (G : Gadget m) (x : Fin (m+1) → ℂ) :
    G.dual (G.action x) = 0 := by
  rw [G.action_apply, map_sub, map_smul]
  change G.v ⬝ᵥ (G.C *ᵥ x) - (G.v ⬝ᵥ x) * (G.v ⬝ᵥ G.u) = 0
  rw [dotProduct_mulVec, G.left_fixed, G.paired, mul_one, sub_self]

theorem action_u {m : ℕ} (G : Gadget m) : G.action G.u = 0 := by
  rw [G.action_apply, G.right_fixed]
  change G.u - (G.v ⬝ᵥ G.u) • G.u = 0
  simp [G.paired]

theorem action_pow {m : ℕ} (G : Gadget m) : G.action ^ m = 0 := by
  rw [Gadget.action, ← map_pow, G.vanishes, map_zero]

theorem chain_top {r : ℕ} (G : Gadget (r+1)) :
    ∃ y, G.dual y = 0 ∧ (G.action ^ r) y ≠ 0 := by
  cases r with
  | zero =>
    have hr := G.dual.finrank_range_add_finrank_ker
    have hle := G.dual.range.finrank_le
    have hdim : 0 < Module.finrank ℂ (LinearMap.ker G.dual) := by
      have hsum : Module.finrank ℂ G.dual.range + Module.finrank ℂ G.dual.ker = 2 := by
        simpa using hr
      have hbound : Module.finrank ℂ G.dual.range ≤ 1 := by simpa using hle
      omega
    have : Nontrivial (LinearMap.ker G.dual) := Module.finrank_pos_iff.mp hdim
    obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.ker G.dual)
    exact ⟨y.val, y.property, by simpa using (fun h => hy (Subtype.ext h) : y.val ≠ 0)⟩
  | succ r =>
    have hne : G.action ^ (r + 1) ≠ 0 := by
      rw [Gadget.action, ← map_pow]
      intro heq
      apply G.sharp
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_zero]
      exact heq
    obtain ⟨x, hx⟩ : ∃ x, (G.action ^ (r + 1)) x ≠ 0 := by
      by_contra! h
      exact hne (LinearMap.ext h)
    refine ⟨x - G.dual x • G.u, ?_, ?_⟩
    · rw [map_sub, map_smul, show G.dual G.u = 1 from G.paired]
      simp
    · simpa [map_sub, map_smul, pow_succ, Module.End.mul_apply, G.action_u] using
        (show (G.action ^ (r+1)) x ≠ 0 from hx)

/-- Columns of a full basis: the fixed vector followed by the powers in increasing order. -/
theorem chain_basis {r : ℕ} (G : Gadget (r+1)) :
    ∃ y, G.dual y = 0 ∧ LinearIndependent ℂ
      (Fin.cons G.u (fun i : Fin (r+1) => (G.action ^ i.val) y)) := by
  obtain ⟨y, hy, htop⟩ := G.chain_top
  refine ⟨y, hy, linearIndependent_finCons.mpr ⟨chain_independent _ _ _ htop ?_, ?_⟩⟩
  · rw [G.action_pow, LinearMap.zero_apply]
  · have hs : Submodule.span ℂ (Set.range (fun i : Fin (r+1) => (G.action ^ i.val) y))
          ≤ LinearMap.ker G.dual := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change G.dual ((G.action ^ i.val) y) = 0
      cases i.val with
      | zero => simpa using hy
      | succ n => rw [pow_succ', Module.End.mul_apply, G.dual_action]
    intro h
    exact one_ne_zero (G.paired.symm.trans (hs h : G.dual G.u = 0))

end Gadget

def blowup {r m : ℕ} (B : Sq (r+1)) (G : Gadget m) :
    Matrix (Fin r ⊕ Fin (m+1)) (Fin r ⊕ Fin (m+1)) ℂ :=
  fromBlocks (B.submatrix Fin.succ Fin.succ)
    (vecMulVec (fun i => B i.succ 0) G.v)
    (vecMulVec G.u (fun j => B 0 j.succ))
    (B 0 0 • G.C)

theorem blowup_uniform {r m : ℕ} {B : Sq (r+1)} {κ : ℝ} (hB : IsUniform B κ)
    (G : Gadget m) (i j : Fin r ⊕ Fin (m+1)) : ‖blowup B G i j‖ = κ := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blowup, fromBlocks, vecMulVec, hB.2, G.norm_u, G.norm_v, G.uniform.2]

private def embedOld {r m : ℕ} (G : Gadget m) (x : Fin (r+1) → ℂ) :
    Fin r ⊕ Fin (m+1) → ℂ := Sum.elim (Fin.tail x) (x 0 • G.u)

private def embedNew {r m : ℕ} (y : Fin (m+1) → ℂ) :
    Fin r ⊕ Fin (m+1) → ℂ := Sum.elim 0 y

private theorem old_action {r m : ℕ} (B : Sq (r+1)) (G : Gadget m) (x : Fin (r+1) → ℂ) :
    blowup B G *ᵥ embedOld G x = embedOld G (B *ᵥ x) := by
  unfold blowup
  rw [fromBlocks_mulVec]
  have hcompL : embedOld G x ∘ Sum.inl = Fin.tail x := rfl
  have hcompR : embedOld G x ∘ Sum.inr = x 0 • G.u := rfl
  rw [hcompL, hcompR, vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_smul,
    G.paired, smul_mulVec, mulVec_smul, G.right_fixed]
  funext i
  cases i with
  | inl i =>
    simp [embedOld, Fin.tail, mulVec, dotProduct, Fin.sum_univ_succ, op_smul_eq_smul]
    ring
  | inr i =>
    simp [embedOld, Fin.tail, mulVec, dotProduct, Fin.sum_univ_succ, op_smul_eq_smul]
    ring

private theorem new_action {r m : ℕ} (B : Sq (r+1)) (G : Gadget m) (y : Fin (m+1) → ℂ)
    (hy : G.dual y = 0) :
    blowup B G *ᵥ embedNew y = embedNew (B 0 0 • G.action y) := by
  rw [G.action_apply, hy, zero_smul, sub_zero]
  unfold blowup
  rw [fromBlocks_mulVec]
  have hcompL : (embedNew (r := r) y) ∘ Sum.inl = 0 := rfl
  have hcompR : (embedNew (r := r) y) ∘ Sum.inr = y := rfl
  change G.v ⬝ᵥ y = 0 at hy
  rw [hcompL, hcompR, vecMulVec_mulVec, hy, smul_mulVec]
  simp [embedNew]

/-- A diagonal change of coordinates removes the scalar on a nilpotent block. -/
theorem jordan_scaling (m : ℕ) {d : ℂ} (hd : d ≠ 0) :
    ∃ S : Sq m, IsUnit S.det ∧ S * (d • jordanNilp m) * S⁻¹ = jordanNilp m := by
  let S : Sq m := diagonal (fun i => d ^ i.val)
  have hS : IsUnit S.det := by
    simp [S, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, hd]
  refine ⟨S, hS, ?_⟩
  have hh : S * (d • jordanNilp m) = jordanNilp m * S := by
    ext i j
    by_cases h : j.val = i.val + 1
    · simp [S, jordanNilp, h, pow_succ]
    · simp [S, jordanNilp, h]
  rw [hh, S.mul_nonsing_inv_cancel_right _ hS]

private def assemble {r m : ℕ} (G : Gadget m) (K : Fin m → Fin (m+1) → ℂ) :
    Matrix (Fin r ⊕ Fin (m+1)) (Fin (r+1) ⊕ Fin m) ℂ :=
  Matrix.of fun i j => match j with
    | Sum.inl l => embedOld G (Pi.single l 1) i
    | Sum.inr l => embedNew (K l) i

private def assemblyEquiv (r m : ℕ) : (Fin (r+1) ⊕ Fin m) ≃ (Fin r ⊕ Fin (m+1)) where
  toFun := Sum.elim (Fin.cases (Sum.inr 0) Sum.inl) (fun j => Sum.inr j.succ)
  invFun := Sum.elim (fun i => Sum.inl i.succ) (Fin.cases (Sum.inl 0) Sum.inr)
  left_inv := by
    rintro (i | i)
    · induction i using Fin.cases <;> rfl
    · rfl
  right_inv := by
    rintro (i | i)
    · rfl
    · induction i using Fin.cases <;> rfl

private theorem assembly_isUnit {r m : ℕ} (G : Gadget m) (K : Fin m → Fin (m+1) → ℂ)
    (hK : LinearIndependent ℂ (Fin.cons G.u K)) :
    IsUnit ((assemble (r := r) G K).submatrix id (assemblyEquiv r m).symm) := by
  let M : Sq (m+1) := Matrix.of fun i j => (Fin.cons G.u K : Fin (m+1) → Fin (m+1) → ℂ) j i
  have hM : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.mp hK
  have hblock : (assemble (r := r) G K).submatrix id (assemblyEquiv r m).symm =
      fromBlocks 1 0 0 M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [assemble, embedOld, assemblyEquiv, Fin.tail, Pi.single_apply, one_apply,
        eq_comm]
    · induction j using Fin.cases <;> simp [assemble, embedOld, embedNew, assemblyEquiv,
        Fin.tail, Pi.single_apply]
    · simp [assemble, embedOld, assemblyEquiv, Pi.single_apply, Ne.symm (Fin.succ_ne_zero j)]
    · induction j using Fin.cases <;> simp [assemble, embedOld, embedNew, assemblyEquiv, M]
  rw [hblock, Matrix.isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  simpa using (Matrix.isUnit_iff_isUnit_det _).mp hM

private theorem mul_assembly_old {r m : ℕ} (B : Sq (r+1)) (G : Gadget m)
    (K : Fin m → Fin (m+1) → ℂ) (J : Sq m) (l : Fin (r+1)) :
    (blowup B G * assemble G K).col (Sum.inl l) =
      (assemble G K * fromBlocks B 0 0 J).col (Sum.inl l) := by
  change blowup B G *ᵥ embedOld G (Pi.single l 1) = _
  rw [old_action, mulVec_single_one]
  funext i
  rcases i with i | i
  · simp [Matrix.col, mul_apply, assemble, fromBlocks, embedOld, Fin.tail,
      Fintype.sum_sum_type, Pi.single_apply]
  · simp [Matrix.col, mul_apply, assemble, fromBlocks, embedOld, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Pi.single_apply, eq_comm, mul_comm]

private theorem scaled_chain {r : ℕ} (G : Gadget (r+1)) {d : ℂ} (hd : d ≠ 0) :
    ∃ K : Fin (r+1) → Fin (r+1+1) → ℂ,
      LinearIndependent ℂ (Fin.cons G.u K) ∧ (∀ i, G.dual (K i) = 0) ∧
      d • G.action (K 0) = 0 ∧
      ∀ i : Fin r, d • G.action (K i.succ) = K i.castSucc := by
  obtain ⟨y, hy, htop⟩ := G.chain_top
  let f : Module.End ℂ (Fin (r+1+1) → ℂ) := d • G.action
  have hp (k : ℕ) : f ^ k = d ^ k • G.action ^ k := by
    simp [f, smul_pow]
  have hvan : f ^ (r+1) = 0 := by rw [hp, G.action_pow, smul_zero]
  have hn : (f ^ r) y ≠ 0 := by
    rw [hp, LinearMap.smul_apply]
    exact smul_ne_zero (pow_ne_zero _ hd) htop
  let K (i : Fin (r+1)) := (f ^ i.rev.val) y
  have hind : LinearIndependent ℂ K :=
    (chain_independent f r y hn (by rw [hvan, LinearMap.zero_apply])).comp
      Fin.rev Fin.rev_injective
  have hdual (i : Fin (r+1)) : G.dual (K i) = 0 := by
    unfold K
    cases i.rev.val with
    | zero => simpa using hy
    | succ n =>
      rw [pow_succ', Module.End.mul_apply]
      change G.dual (d • G.action _) = 0
      simp [G.dual_action]
  have hspan : Submodule.span ℂ (Set.range K) ≤ LinearMap.ker G.dual := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hdual i
  refine ⟨K, linearIndependent_finCons.mpr ⟨hind, ?_⟩, hdual, ?_, ?_⟩
  · exact fun h => one_ne_zero (G.paired.symm.trans (hspan h : G.dual G.u = 0))
  · change f ((f ^ r) y) = 0
    rw [← Module.End.mul_apply, ← pow_succ', hvan, LinearMap.zero_apply]
  · intro i
    change f ((f ^ i.succ.rev.val) y) = (f ^ i.castSucc.rev.val) y
    rw [Fin.rev_succ, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ',
      Module.End.mul_apply]

private theorem mul_assembly_new {r m : ℕ} (B : Sq (r+1)) (G : Gadget (m+1))
    (K : Fin (m+1) → Fin (m+1+1) → ℂ) (hdual : ∀ i, G.dual (K i) = 0)
    (hzero : B 0 0 • G.action (K 0) = 0)
    (hstep : ∀ i : Fin m, B 0 0 • G.action (K i.succ) = K i.castSucc)
    (l : Fin (m+1)) :
    (blowup B G * assemble G K).col (Sum.inr l) =
      (assemble G K * fromBlocks B 0 0 (jordanNilp (m+1))).col (Sum.inr l) := by
  change blowup B G *ᵥ embedNew (K l) = _
  rw [new_action _ _ _ (hdual l)]
  induction l using Fin.cases with
  | zero =>
    rw [hzero]
    ext i
    cases i <;> simp [embedNew, Matrix.col, mul_apply, fromBlocks, Fintype.sum_sum_type, jordanNilp]
  | succ j =>
    rw [hstep j]
    funext i
    have hc (s : Fin (m+1)) : (j.val = s.val) ↔ s = j.castSucc := by
      simp [Fin.ext_iff, eq_comm]
    simp [Matrix.col, mul_apply, fromBlocks, Fintype.sum_sum_type, jordanNilp, hc, assemble]

theorem blowup_apportionmentConst {r s : ℕ} {B : Sq (r+1)} {κ : ℝ}
    (hB : IsUniform B κ) (hk : 0 < κ) (G : Gadget (s+1)) :
    IsApportionmentConst (blockDiag B (jordanNilp (s+1))) κ := by
  have hd : B 0 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hB.2]; exact hk.ne')
  obtain ⟨K, hind, hdual, hz, hs⟩ := scaled_chain G hd
  let Q := assemble (r := r) G K
  let D := fromBlocks B 0 0 (jordanNilp (s+1))
  have intertwine : blowup B G * Q = Q * D := by
    ext i j
    cases j with
    | inl l => exact congrFun (mul_assembly_old B G K _ l) i
    | inr l => exact congrFun (mul_assembly_new B G K hdual hz hs l) i
  let f := (finSumFinEquiv (m := r+1) (n := s+1)).symm
  let e := f.trans (assemblyEquiv r (s+1))
  let S := Q.submatrix e f
  have hS : IsUnit S.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    have hh := (Matrix.isUnit_submatrix_equiv e e).mpr (assembly_isUnit (r := r) G K hind)
    convert hh using 1
    ext i j
    simp [S, Q, e, submatrix_apply]
  have heq : (blowup B G).submatrix e e * S = S * blockDiag B (jordanNilp (s+1)) := by
    change (blowup B G).submatrix e e * Q.submatrix e f = Q.submatrix e f * D.submatrix f f
    rw [submatrix_mul_equiv, submatrix_mul_equiv, intertwine]
  refine ⟨S, hS, hB.1, ?_⟩
  rw [← heq, S.mul_nonsing_inv_cancel_right _ hS]
  exact fun i j => blowup_uniform hB G (e i) (e j)

private theorem blockDiag_mul {n m : ℕ} (A C : Sq n) (B D : Sq m) :
    blockDiag A B * blockDiag C D = blockDiag (A*C) (B*D) := by
  unfold blockDiag
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero]

private theorem blockDiag_det {n m : ℕ} (A : Sq n) (B : Sq m) :
    (blockDiag A B).det = A.det * B.det := by
  unfold blockDiag
  rw [det_reindex_self, det_fromBlocks_zero₂₁]

theorem apportionmentConst_directSum_of_gadget {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A : Sq n} {κ : ℝ} (hA : A ≠ 0) (hκ : IsApportionmentConst A κ) (G : Gadget m) :
    IsApportionmentConst (blockDiag A (jordanNilp m)) κ := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s+1 := ⟨m-1, by omega⟩
  have hpos := apportionmentConst_pos hA hκ
  obtain ⟨M, hM, hu⟩ := hκ
  obtain ⟨S, hS, hx⟩ := blowup_apportionmentConst hu hpos G
  let P := blockDiag M (1 : Sq (s+1))
  have hP : IsUnit P.det := by simpa [P, blockDiag_det] using hM
  have hsim : P * blockDiag A (jordanNilp (s+1)) =
      blockDiag (M * A * M⁻¹) (jordanNilp (s+1)) * P := by
    simp [P, blockDiag_mul, M.nonsing_inv_mul_cancel_right _ hM]
  refine ⟨S * P, by rw [det_mul]; exact hS.mul hP, ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc S P _, hsim, ← Matrix.mul_assoc S _ P]
  simpa only [← Matrix.mul_assoc, P.mul_nonsing_inv_cancel_right _ hP] using hx

namespace Gadget

theorem kernel_dim_le_one {r : ℕ} (G : Gadget (r+1)) :
    Module.finrank ℂ (LinearMap.ker G.C.mulVecLin) ≤ 1 := by
  obtain ⟨K, hind, hd, _, hstep⟩ := scaled_chain G (one_ne_zero : (1 : ℂ) ≠ 0)
  let F : Fin (r+1+1) → Fin (r+1+1) → ℂ := Fin.cons G.u K
  let R := LinearMap.range G.C.mulVecLin
  have hmem (i : Fin (r+1)) : F i.castSucc ∈ R := by
    induction i using Fin.cases with
    | zero => exact ⟨G.u, G.right_fixed⟩
    | succ i =>
      refine ⟨K i.succ, ?_⟩
      change G.C *ᵥ K i.succ = K i.castSucc
      simpa [G.action_apply, hd i.succ] using hstep i
  let U (i : Fin (r+1)) : R := ⟨F i.castSucc, hmem i⟩
  have hU : LinearIndependent ℂ U :=
    LinearIndependent.of_comp R.subtype (hind.comp Fin.castSucc (Fin.castSucc_injective _))
  have hle : r+1 ≤ Module.finrank ℂ R := by simpa using hU.fintype_card_le_finrank
  have hdim : Module.finrank ℂ R + Module.finrank ℂ (LinearMap.ker G.C.mulVecLin) = r+1+1 := by
    simpa [R] using G.C.mulVecLin.finrank_range_add_finrank_ker
  omega

end Gadget

/-- A gluing functional separates the one-dimensional nullspace of the inserted block. -/
structure GluingRow {k : ℕ} (L : Gadget k) where
  a : Fin (k+1) → ℂ
  norm_a : ∀ i, ‖a i‖ = 1
  paired : a ⬝ᵥ L.u = 1
  separates : ∀ y, L.C *ᵥ y = 0 → a ⬝ᵥ y = 0 → y = 0

def gluingTwo : GluingRow gadgetTwo where
  a := ![1,-1,1]
  norm_a := by intro i; fin_cases i <;> simp
  paired := by norm_num [gadgetTwo, dotProduct, Fin.sum_univ_succ]
  separates := by
    intro y hL ha
    have h₀ := congrFun hL 0
    have h₁ := congrFun hL 1
    simp [gadgetTwo, matTwo, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
    simp [dotProduct, Fin.sum_univ_succ] at ha
    funext i
    fin_cases i <;> simp
    · linear_combination (h₁ + ha) / 2
    · linear_combination (h₀ + h₁) / 2
    · linear_combination (h₀ + ha) / 2

def gluingOne : GluingRow gadgetOne where
  a := ![η,ζ]
  norm_a := by intro i; fin_cases i <;> apply norm_phase <;> simp
  paired := by simpa [gadgetOne, dotProduct, Fin.sum_univ_two, add_comm] using phase_sum
  separates := by
    intro y hL ha
    have h₀ := congrFun hL 0
    simp [gadgetOne, matOne, rowOne, mulVec, dotProduct, Fin.sum_univ_two] at h₀
    simp [dotProduct, Fin.sum_univ_two] at ha
    have hsum : y 0 + y 1 = 0 := by
      calc
        _ = (ζ + η) * (y 0 + y 1) := by rw [phase_sum, one_mul]
        _ = 0 := by linear_combination h₀ + ha
    have hdiff : ζ - η ≠ 0 := by
      intro heq
      have hi := congrArg Complex.im heq
      simp [ζ, η] at hi
    have hz : (ζ - η) * y 0 = 0 := by linear_combination h₀ - η * hsum
    have hy₀ := (mul_eq_zero.mp hz).resolve_left hdiff
    funext i
    fin_cases i <;> simp_all

section Glue

variable {m k : ℕ} (C : Gadget m) (L : Gadget k) (a : GluingRow L)

private abbrev Joined (m k : ℕ) := Fin m ⊕ Fin (k+1)

private def glueMatrix : Matrix (Joined m k) (Joined m k) ℂ :=
  fromBlocks (C.C.submatrix Fin.succ Fin.succ) (vecMulVec (fun i => C.C i.succ 0) a.a)
    (vecMulVec L.u (fun i => C.C 0 i.succ)) L.C

private def glueLeft : Joined m k → ℂ := Sum.elim (Fin.tail C.v) (C.v 0 • L.v)

private def reconstruct (z : Joined m k → ℂ) : Fin (m+1) → ℂ :=
  Fin.cons (a.a ⬝ᵥ (z ∘ Sum.inr)) (z ∘ Sum.inl)

private theorem glue_action (hc : C.C 0 0 = 1) (z : Joined m k → ℂ) :
    glueMatrix C L a *ᵥ z = Sum.elim (Fin.tail (C.C *ᵥ reconstruct L a z))
      (L.C *ᵥ (z ∘ Sum.inr) + ((C.C *ᵥ reconstruct L a z) 0 - a.a ⬝ᵥ (z ∘ Sum.inr)) • L.u) := by
  unfold glueMatrix
  rw [fromBlocks_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
  funext i
  cases i with
  | inl i =>
    simp [Fin.tail, reconstruct, mulVec, dotProduct, Fin.sum_univ_succ,
      add_comm, mul_comm]
  | inr i =>
    simp [reconstruct, mulVec, dotProduct, Fin.sum_univ_succ, hc, add_comm, mul_comm]

private theorem glue_embed (hc : C.C 0 0 = 1) (x : Fin (m+1) → ℂ) :
    glueMatrix C L a *ᵥ embedOld L x = embedOld L (C.C *ᵥ x) := by
  rw [glue_action C L a hc]
  have hrec : reconstruct L a (embedOld L x) = x := by
    funext i
    induction i using Fin.cases with
    | zero =>
      change a.a ⬝ᵥ (x 0 • L.u) = x 0
      simp [dotProduct_smul, a.paired]
    | succ i => rfl
  rw [hrec]
  change Sum.elim _ (L.C *ᵥ (x 0 • L.u) + (_ - a.a ⬝ᵥ (x 0 • L.u)) • L.u) = _
  rw [mulVec_smul, L.right_fixed, dotProduct_smul, a.paired, smul_eq_mul, mul_one,
    ← add_smul, add_sub_cancel]
  rfl

private theorem good_image {ψ : Fin (m+1) → ℂ} (hψ : ψ ᵥ* C.C = 0) (hne : ψ 0 ≠ 0)
    {x : Fin (m+1) → ℂ} (h : Fin.tail (C.C *ᵥ x) = 0) : C.C *ᵥ x = 0 := by
  have hd : ψ ⬝ᵥ (C.C *ᵥ x) = 0 := by simp [dotProduct_mulVec, hψ]
  have ht (i : Fin m) : (C.C *ᵥ x) i.succ = 0 := congrFun h i
  rw [dotProduct, Fin.sum_univ_succ] at hd
  simp [ht, hne] at hd
  funext i
  induction i using Fin.cases with
  | zero => exact hd
  | succ i => exact ht i

private theorem glue_kernel (hc : HasGoodIndex C 0) (z : Joined m k → ℂ)
    (hz : glueMatrix C L a *ᵥ z = 0) :
    C.C *ᵥ reconstruct L a z = 0 ∧ embedOld L (reconstruct L a z) = z := by
  obtain ⟨hc, ψ, hψ, hne⟩ := hc
  rw [glue_action C L a hc] at hz
  have htail : Fin.tail (C.C *ᵥ reconstruct L a z) = 0 :=
    funext fun i => congrFun hz (Sum.inl i)
  have hx := good_image C hψ hne htail
  refine ⟨hx, ?_⟩
  let y := z ∘ Sum.inr
  let t := a.a ⬝ᵥ y
  have hl : L.C *ᵥ y + (0 - t) • L.u = 0 := by
    rw [hx] at hz
    exact funext fun i => congrFun hz (Sum.inr i)
  have hy : y - t • L.u = 0 := by
    apply a.separates
    · rw [mulVec_sub, mulVec_smul, L.right_fixed]
      simpa [sub_eq_add_neg] using hl
    · simp [dotProduct_sub, dotProduct_smul, a.paired, t]
  have he := sub_eq_zero.mp hy
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact congrFun he.symm i

end Glue

private theorem sharp_on_hyperplane {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (u v : I → ℂ) (hv : v ᵥ* X = v) (hvu : v ⬝ᵥ u = 1)
    (hker : Module.finrank ℂ X.mulVecLin.ker ≤ 1) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hd : 1 ≤ d) :
    (X - vecMulVec u v) ^ (d-1) ≠ 0 := by
  let p := dotProductBilin ℂ ℂ v
  let H := LinearMap.ker p
  let f := Matrix.toLinAlgEquiv' (X - vecMulVec u v)
  have happ (x : I → ℂ) : f x = X *ᵥ x - p x • u := by
    simp [f, p, vecMulVec_mulVec, op_smul_eq_smul]
  have hinv (x : I → ℂ) (_hx : x ∈ H) : f x ∈ H := by
    change v ⬝ᵥ f x = 0
    rw [happ, dotProduct_sub, dotProduct_mulVec, hv, dotProduct_smul, hvu, smul_eq_mul, mul_one]
    exact sub_self _
  let T : Module.End ℂ H := f.restrict hinv
  have hT (x : H) : (T x).val = X *ᵥ x.val := by
    change f x.val = _
    rw [happ, show p x.val = 0 from x.property, zero_smul, sub_zero]
  let j : T.ker →ₗ[ℂ] X.mulVecLin.ker :=
    { toFun := fun x => ⟨x.val.val, (hT x.val).symm.trans
        (congrArg Subtype.val (x.property : T x.val = 0))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : X.mulVecLin.ker => z.val) h))
  have hbound := nullity_pow_le T ((LinearMap.finrank_le_finrank_of_injective hj).trans hker) (d-1)
  have hr := p.finrank_range_add_finrank_ker
  have hle := p.range.finrank_le
  have hbig : d ≤ Module.finrank ℂ H := by
    have htot : Module.finrank ℂ p.range + Module.finrank ℂ H = d+1 := by
      simpa [H, hcard] using hr
    have hsmall : Module.finrank ℂ p.range ≤ 1 := by simpa using hle
    omega
  intro he
  have hz : f ^ (d-1) = 0 := by rw [← map_zero Matrix.toLinAlgEquiv', ← he, map_pow]
  have ht : T ^ (d-1) = 0 := by
    ext x : 1
    apply Subtype.ext
    change H.subtype ((T ^ (d-1)) x) = 0
    rw [intertwine_pow T f H.subtype (fun _ => rfl), hz, LinearMap.zero_apply]
  rw [ht, LinearMap.ker_zero, finrank_top] at hbound
  omega

private def embedLin {m k : ℕ} (L : Gadget k) :
    (Fin (m+1) → ℂ) →ₗ[ℂ] (Joined m k → ℂ) where
  toFun := embedOld L
  map_add' x y := by ext (i | i) <;> simp [embedOld, Fin.tail, add_smul]
  map_smul' c x := by ext (i | i) <;> simp [embedOld, Fin.tail, mul_assoc]

private def quotientLin {m k : ℕ} (L : Gadget k) :
    (Joined m k → ℂ) →ₗ[ℂ] (Fin (k+1) → ℂ) :=
  let t : (Joined m k → ℂ) →ₗ[ℂ] (Fin (k+1) → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inr
  t - (L.dual.comp t).smulRight L.u

private theorem quotient_apply {m k : ℕ} (L : Gadget k) (x : Joined m k → ℂ) :
    quotientLin L x = (x ∘ Sum.inr) - L.dual (x ∘ Sum.inr) • L.u := rfl

private theorem glue_left_embed {m k : ℕ} (C : Gadget m) (L : Gadget k) (x : Fin (m+1) → ℂ) :
    glueLeft C L ⬝ᵥ embedOld L x = C.v ⬝ᵥ x := by
  rw [dotProduct_block]
  change Fin.tail C.v ⬝ᵥ Fin.tail x + (C.v 0 • L.v) ⬝ᵥ (x 0 • L.u) = _
  rw [smul_dotProduct, dotProduct_smul, L.paired]
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail, add_comm]

private theorem glue_left_fixed {m k : ℕ} (C : Gadget m) (L : Gadget k) (a : GluingRow L)
    (hc : C.C 0 0 = 1) : glueLeft C L ᵥ* glueMatrix C L a = glueLeft C L := by
  unfold glueMatrix
  rw [vecMul_fromBlocks]
  have hL : glueLeft C L ∘ Sum.inl = Fin.tail C.v := rfl
  have hR : glueLeft C L ∘ Sum.inr = C.v 0 • L.v := rfl
  rw [hL, hR, vecMul_vecMulVec, vecMul_vecMulVec, smul_dotProduct, L.paired, smul_vecMul,
    L.left_fixed, smul_eq_mul, mul_one]
  have hz := congrFun C.left_fixed 0
  simp [vecMul, dotProduct, Fin.sum_univ_succ, hc] at hz
  funext i
  cases i with
  | inl i =>
    have ht := congrFun C.left_fixed i.succ
    simpa [glueLeft, vecMul, dotProduct, Fin.sum_univ_succ, Fin.tail, add_comm] using ht
  | inr i =>
    have htail : (Fin.tail C.v) ⬝ᵥ (fun i => C.C i.succ 0) = 0 := by
      simpa [Fin.tail, dotProduct] using hz
    simp [htail, glueLeft]

private theorem glue_vanishes {m k : ℕ} (C : Gadget m) (L : Gadget k) (a : GluingRow L)
    (hc : C.C 0 0 = 1) :
    (glueMatrix C L a - vecMulVec (embedOld L C.u) (glueLeft C L)) ^ (m+k) = 0 := by
  let U := embedOld (r := m) L C.u
  let V := glueLeft C L
  let X := glueMatrix C L a
  let f := Matrix.toLinAlgEquiv' (X - vecMulVec U V)
  have happ (w : Joined m k → ℂ) : f w = X *ᵥ w - (V ⬝ᵥ w) • U := by
    simp [f, vecMulVec_mulVec, op_smul_eq_smul]
  have hι (x) : embedLin (m := m) L (C.action x) = f (embedLin L x) := by
    rw [C.action_apply, map_sub, map_smul, happ]
    change _ = glueMatrix C L a *ᵥ embedOld L x - (glueLeft C L ⬝ᵥ embedOld L x) • _
    rw [glue_embed C L a hc, glue_left_embed]
    rfl
  have hqU : quotientLin L U = 0 := by
    rw [quotient_apply]
    change C.u 0 • L.u - L.dual (C.u 0 • L.u) • L.u = 0
    rw [map_smul, show L.dual L.u = 1 from L.paired, smul_eq_mul, mul_one, sub_self]
  have hq (w) : quotientLin (m := m) L (f w) = L.action (quotientLin L w) := by
    rw [happ, map_sub, map_smul, hqU, smul_zero, sub_zero, quotient_apply, quotient_apply]
    rw [show X = glueMatrix C L a from rfl, glue_action C L a hc w]
    let y := w ∘ Sum.inr
    let t := (C.C *ᵥ reconstruct L a w) 0 - a.a ⬝ᵥ y
    change L.C *ᵥ y + t • L.u - L.dual (L.C *ᵥ y + t • L.u) • L.u =
      L.action (y - L.dual y • L.u)
    rw [map_sub, map_smul, L.action_u, smul_zero, sub_zero, L.action_apply,
      map_add, map_smul, show L.dual L.u = 1 from L.paired, smul_eq_mul, mul_one]
    have hf : L.dual (L.C *ᵥ y) = L.dual y := by
      change L.v ⬝ᵥ (L.C *ᵥ y) = _
      rw [dotProduct_mulVec, L.left_fixed]
      rfl
    rw [hf, add_smul]
    abel
  have hker : (quotientLin (m := m) L).ker ≤ (embedLin L).range := by
    intro w hw
    have hh := sub_eq_zero.mp (show w ∘ Sum.inr - L.dual (w ∘ Sum.inr) • L.u = 0 from hw)
    refine ⟨Fin.cons (L.dual (w ∘ Sum.inr)) (w ∘ Sum.inl), ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun hh.symm i
  have hf := extension_pow_zero C.action f L.action (embedLin L) (quotientLin L) hker hι hq
    C.action_pow L.action_pow
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_pow, map_zero]
  exact hf

private theorem glue_kernel_dim {r k : ℕ} (C : Gadget (r+1)) (L : Gadget k)
    (a : GluingRow L) (hc : HasGoodIndex C 0) :
    Module.finrank ℂ (glueMatrix C L a).mulVecLin.ker ≤ 1 := by
  let X := glueMatrix C L a
  let p : X.mulVecLin.ker →ₗ[ℂ] C.C.mulVecLin.ker :=
    { toFun := fun x => ⟨reconstruct L a x.val, (glue_kernel C L a hc _ x.property).1⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        induction i using Fin.cases with
        | zero => exact dotProduct_add a.a (x.val ∘ Sum.inr) (y.val ∘ Sum.inr)
        | succ i => rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        induction i using Fin.cases with
        | zero => exact dotProduct_smul c a.a (x.val ∘ Sum.inr)
        | succ i => rfl }
  have hp : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    rw [← (glue_kernel C L a hc _ x.property).2, ← (glue_kernel C L a hc _ y.property).2]
    exact congrArg (embedOld L) (congrArg (fun z : C.C.mulVecLin.ker => z.val) h)
  exact (LinearMap.finrank_le_finrank_of_injective hp).trans C.kernel_dim_le_one

private theorem vec_relabel {I J : Type*} [Fintype I] [Fintype J] (e : J ≃ I)
    (v : I → ℂ) (C : Matrix I I ℂ) :
    (v ∘ e) ᵥ* C.submatrix e e = (v ᵥ* C) ∘ e := by
  funext i
  exact e.sum_comp (fun j => v j * C j (e i))

private def packGadget {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (e : Fin (d+1) ≃ I)
    (X : Matrix I I ℂ) (u v : I → ℂ) (hc : ∀ i j, ‖X i j‖ = 1)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hr : X *ᵥ u = u)
    (hl : v ᵥ* X = v) (hp : v ⬝ᵥ u = 1)
    (hz : (X - vecMulVec u v) ^ d = 0) (hn : (X - vecMulVec u v) ^ (d-1) ≠ 0) :
    Gadget d where
  C := X.submatrix e e
  u := u ∘ e
  v := v ∘ e
  uniform := ⟨zero_le_one, fun i j => hc (e i) (e j)⟩
  norm_u i := hu (e i)
  norm_v i := hv (e i)
  right_fixed := by
    funext i
    exact (e.sum_comp (fun j => X (e i) j * u j)).trans (congrFun hr (e i))
  left_fixed := by rw [vec_relabel, hl]
  paired := (e.sum_comp (fun j => v j * u j)).trans hp
  vanishes := by
    let φ := Matrix.reindexRingEquiv ℂ e.symm
    change φ (X - vecMulVec u v) ^ d = 0
    rw [← map_pow, hz, map_zero]
  sharp := by
    let φ := Matrix.reindexRingEquiv ℂ e.symm
    change φ (X - vecMulVec u v) ^ (d-1) ≠ 0
    rw [← map_pow]
    exact fun h => hn (φ.injective (h.trans (map_zero φ).symm))

private def putFirst {m : ℕ} (G : Gadget m) (j : Fin (m+1)) : Gadget m :=
  packGadget (Equiv.swap 0 j) G.C G.u G.v G.uniform.2 G.norm_u G.norm_v G.right_fixed
    G.left_fixed G.paired G.vanishes G.sharp

private theorem putFirst_good {m : ℕ} (G : Gadget m) {j : Fin (m+1)} (h : HasGoodIndex G j) :
    HasGoodIndex (putFirst G j) 0 := by
  obtain ⟨hjj, ψ, hψ, hj⟩ := h
  let e := Equiv.swap (0 : Fin (m+1)) j
  refine ⟨?_, ψ ∘ e, ?_, ?_⟩
  · change G.C (e 0) (e 0) = 1
    simpa [e] using hjj
  · change (ψ ∘ e) ᵥ* G.C.submatrix e e = 0
    rw [vec_relabel, hψ]
    rfl
  · simpa [e] using hj

private def joinEquiv (m k : ℕ) : Fin (m+k+1) ≃ Joined m k :=
  (finCongr (by omega : m+k+1 = m+(k+1))).trans finSumFinEquiv.symm

private def glueFirst {r k : ℕ} (C : Gadget (r+1)) (L : Gadget k) (a : GluingRow L)
    (hc : HasGoodIndex C 0) : Gadget (r+1+k) := by
  let U := embedOld (r := r+1) L C.u
  let V := glueLeft C L
  let X := glueMatrix C L a
  have he := (glue_embed C L a hc.1 C.u).trans (congrArg (embedOld L) C.right_fixed)
  have hl := glue_left_fixed C L a hc.1
  have hp := (glue_left_embed C L C.u).trans C.paired
  refine packGadget (joinEquiv (r+1) k) X U V ?_ ?_ ?_ he hl hp
    (glue_vanishes C L a hc.1) (sharp_on_hyperplane X U V hl hp
      (glue_kernel_dim C L a hc) (by simp [Joined]; omega) (by omega))
  · rintro (i | i) (j | j) <;>
      simp [X, glueMatrix, fromBlocks, vecMulVec, C.uniform.2, L.uniform.2, a.norm_a, L.norm_u]
  · rintro (i | i) <;> simp [U, embedOld, Fin.tail, C.norm_u, L.norm_u]
  · rintro (i | i) <;> simp [V, glueLeft, Fin.tail, C.norm_v, L.norm_v]

private theorem glueFirst_good {r k : ℕ} (C : Gadget (r+1)) (L : Gadget k) (a : GluingRow L)
    (hc : HasGoodIndex C 0) (j : Fin (k+1)) (hj : HasGoodIndex L j) :
    HasGoodIndex (glueFirst C L a hc) ((joinEquiv (r+1) k).symm (Sum.inr j)) := by
  obtain ⟨hjj, ψ, hψ, hj⟩ := hj
  have hψu : ψ ⬝ᵥ L.u = 0 := by
    nth_rw 1 [← L.right_fixed]
    rw [dotProduct_mulVec, hψ, zero_dotProduct]
  let w : Joined (r+1) k → ℂ := Sum.elim 0 ψ
  let e := joinEquiv (r+1) k
  have hw : w ᵥ* glueMatrix C L a = 0 := by
    unfold glueMatrix
    rw [vecMul_fromBlocks]
    change Sum.elim (0 ᵥ* _ + ψ ᵥ* vecMulVec L.u _) (0 ᵥ* _ + ψ ᵥ* L.C) = _
    rw [vecMul_vecMulVec, hψu, zero_smul, hψ]
    funext i
    cases i <;> simp
  refine ⟨?_, w ∘ e, ?_, ?_⟩
  · change glueMatrix C L a (e (e.symm _)) (e (e.symm _)) = 1
    simpa [glueMatrix, fromBlocks] using hjj
  · change (w ∘ e) ᵥ* (glueMatrix C L a).submatrix e e = 0
    rw [vec_relabel, hw]
    rfl
  · change w (e (e.symm _)) ≠ 0
    simpa [w] using hj

theorem gadget_composition {m k : ℕ} (hm : 1 ≤ m) (C : Gadget m) (L : Gadget k)
    (a : GluingRow L) {i : Fin (m+1)} (hi : HasGoodIndex C i) :
    ∃ G : Gadget (m+k), ∀ j, HasGoodIndex L j →
      HasGoodIndex G ((joinEquiv m k).symm (Sum.inr j)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
  let C' := putFirst C i
  have hC : HasGoodIndex C' 0 := putFirst_good C hi
  exact ⟨glueFirst C' L a hC, glueFirst_good C' L a hC⟩

private theorem even_gadget (t : ℕ) :
    ∃ G : Gadget (2*t+2), ∃ i, HasGoodIndex G i := by
  induction t with
  | zero => exact ⟨gadgetTwo, 2, gadgetTwo_good⟩
  | succ t ih =>
    obtain ⟨G, i, hi⟩ := ih
    obtain ⟨D, hd⟩ := gadget_composition (by omega) G gadgetTwo gluingTwo hi
    rw [show 2*(t+1)+2 = (2*t+2)+2 by omega]
    exact ⟨D, _, hd 2 gadgetTwo_good⟩

theorem exists_gadget (m : ℕ) (hm : 1 ≤ m) : Nonempty (Gadget m) := by
  by_cases h₁ : m = 1
  · subst m
    exact ⟨gadgetOne⟩
  let t := (m-2)/2
  obtain ⟨G, i, hi⟩ := even_gadget t
  have hpar : m = 2*t+2 ∨ m = (2*t+2)+1 := by dsimp [t]; omega
  rcases hpar with he | ho
  · exact he ▸ ⟨G⟩
  · obtain ⟨D, _⟩ := gadget_composition (by omega) G gadgetOne gluingOne hi
    exact ho ▸ ⟨D⟩

theorem apportionmentConst_directSum_jordanNilp {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A : Sq n} {κ : ℝ} (hA : A ≠ 0) (hκ : IsApportionmentConst A κ) :
    IsApportionmentConst (blockDiag A (jordanNilp m)) κ := by
  obtain ⟨G⟩ := exists_gadget m hm
  exact apportionmentConst_directSum_of_gadget hn hm hA hκ G


private theorem phase_quad : ζ - ζ^2 = 1 := by
  apply Complex.ext <;> simp [ζ, pow_two] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem cyclic_denom : 1 - ζ^2 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re phase_quad
  rw [← sub_eq_zero.mp h] at hr
  norm_num [ζ] at hr

private def staircase (n : ℕ) : Sq n := Matrix.of fun i j => if j ≤ i then 1 else ζ^2

private def rowDiff {n : ℕ} (A : Sq (n+1)) : Sq (n+1) := Matrix.of fun i =>
  Fin.cases (A 0 - ζ^2 • A (Fin.last n)) (fun k => A k.succ - A k.castSucc) i

private def rowUp {n : ℕ} (A : Sq n) : Sq n := Matrix.of fun i j =>
  if h : i.val+1 < n then ζ^i.val * A ⟨i.val+1,h⟩ j else 0

private theorem rowDiff_mul {n : ℕ} (A B : Sq (n+1)) :
    rowDiff A * B = rowDiff (A * B) := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    simp [rowDiff, mul_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
  | succ i => simp [rowDiff, mul_apply, sub_mul, Finset.sum_sub_distrib]

private theorem rowUp_mul {n : ℕ} (A B : Sq n) :
    rowUp A * B = rowUp (A * B) := by
  ext i j
  by_cases h : i.val+1 < n <;> simp [rowUp, mul_apply, h, mul_assoc, Finset.mul_sum]

private theorem rowDiff_staircase (n : ℕ) :
    rowDiff (staircase (n+1)) = (1-ζ^2) • (1 : Sq (n+1)) := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    by_cases h : j = 0 <;>
      simp [rowDiff, staircase, h, one_apply, eq_comm, Fin.le_last]
  | succ i =>
    by_cases h : j = i.succ
    · subst j
      simp [rowDiff, staircase, one_apply]
    · have he : j ≤ i.succ ↔ j ≤ i.castSucc := by
        have hn : j.val ≠ i.val+1 := fun hh => h (Fin.ext hh)
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      simp [rowDiff, staircase, he, one_apply, Ne.symm h]

private def gains : ℕ → ℂ
  | 0 => 1
  | t+1 => gains t / ζ^t

private theorem gains_ne_zero (t : ℕ) : gains t ≠ 0 := by
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase _ (Or.inl rfl)]; norm_num)
  induction t with
  | zero => simp [gains]
  | succ t ih => exact div_ne_zero ih (pow_ne_zero _ hz)

private theorem weighted_jordan (n : ℕ) :
    diagonal (fun i : Fin n => gains i.val) * jordanNilp n =
      rowUp (1 : Sq n) * diagonal (fun i : Fin n => gains i.val) := by
  ext i j
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase _ (Or.inl rfl)]; norm_num)
  by_cases hj : j.val = i.val+1
  · have hlt : i.val+1 < n := hj ▸ j.isLt
    have he : (⟨i.val+1,hlt⟩ : Fin n) = j := Fin.ext hj.symm
    simp [jordanNilp, rowUp, hlt, one_apply, he, hj, gains]
    field_simp
  · by_cases hlt : i.val+1 < n
    · have he : (⟨i.val+1,hlt⟩ : Fin n) ≠ j := fun hh => hj (congrArg Fin.val hh.symm)
      simp [rowUp, jordanNilp, hj, hlt, one_apply, he]
    · simp [rowUp, jordanNilp, hj, hlt]

private theorem cyclic_entries (t : ℕ) (i j : Fin (t+2)) :
    ‖rowDiff (rowUp (staircase (t+2))) i j‖ = 1 := by
  have hz := norm_phase ζ (Or.inl rfl)
  have hη := norm_phase η (Or.inr rfl)
  have hphase : ‖ζ - 1‖ = 1 := by
    have hh : ζ - 1 = -η := by linear_combination phase_sum
    rw [hh, norm_neg, hη]
  have hd : ‖ζ^2‖ = 1 := by simp [norm_pow, hz]
  have hval (p : ℕ) : ‖ζ^p‖ = 1 := by simp [norm_pow, hz]
  have he (k : Fin (t+2)) : ‖staircase (t+2) k j‖ = 1 := by
    change ‖ite (j ≤ k) (1 : ℂ) (ζ^2)‖ = 1
    split_ifs <;> simp [hd]
  induction i using Fin.cases with
  | zero =>
    simpa [rowDiff, rowUp, Fin.val_last, show 1 < t+2 by omega] using he 1
  | succ a =>
    by_cases h : a.val+2 < t+2
    · let k : Fin (t+2) := ⟨a.val+1, by omega⟩
      let l : Fin (t+2) := ⟨a.val+2, h⟩
      change ‖rowUp (staircase _) a.succ j - rowUp (staircase _) a.castSucc j‖ = 1
      have hp : a.val+1 < t+2 := Nat.succ_lt_succ a.isLt
      simp only [rowUp, of_apply, Fin.val_succ, Fin.val_castSucc, pow_succ]
      split_ifs <;> try omega
      change ‖ζ^a.val * ζ * staircase _ l j - ζ^a.val * staircase _ k j‖ = 1
      rw [mul_assoc, ← mul_sub, norm_mul, hval, one_mul]
      by_cases hj : j = l
      · have hlt : ¬ l ≤ k := by change ¬ a.val+2 ≤ a.val+1; omega
        simp [staircase, hj, hlt, phase_quad]
      · have heq : (j ≤ l) ↔ j ≤ k := by
          have hn : j.val ≠ a.val+2 := fun hh => hj (Fin.ext hh)
          change (j.val ≤ a.val+2) ↔ j.val ≤ a.val+1
          omega
        have hv : staircase _ l j = staircase _ k j := by simp [staircase, heq]
        rw [hv, ← sub_one_mul, norm_mul, hphase, he, one_mul]
    · have hs : ¬ a.succ.val+1 < t+2 := h
      have hp : a.castSucc.val+1 < t+2 := Nat.succ_lt_succ a.isLt
      change ‖rowUp (staircase _) a.succ j - rowUp (staircase _) a.castSucc j‖ = 1
      simp only [rowUp, of_apply, dif_neg hs, dif_pos hp, zero_sub, norm_neg, norm_mul, hval, he, one_mul]

theorem jordanNilp_apportionable (m : ℕ) (hm : 2 ≤ m) : IsApportionable (jordanNilp m) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t+2 := ⟨m-2, by omega⟩
  let c := 1 - ζ^2
  let H := staircase (t+2)
  let M := rowDiff (1 : Sq (t+2))
  let D := diagonal (fun i : Fin (t+2) => gains i.val)
  let W := rowUp (1 : Sq (t+2))
  have hg : M * (c⁻¹ • H) = 1 := by
    simp [M, H, rowDiff_mul, rowDiff_staircase, c, smul_smul, cyclic_denom]
  have hM := Matrix.isUnit_det_of_right_inverse hg
  have hD : IsUnit D.det := by simp [D, det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff, gains_ne_zero]
  refine ⟨‖c⁻¹‖, M * D, by rw [det_mul]; exact hM.mul hD, norm_nonneg _, ?_⟩
  have hdj : D * jordanNilp (t+2) = W * D := weighted_jordan _
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc M D _, hdj, ← Matrix.mul_assoc M W D,
    ← Matrix.mul_assoc, D.mul_nonsing_inv_cancel_right _ hD, Matrix.inv_eq_right_inv hg]
  intro i j
  simp [M, H, W, rowUp_mul, rowDiff_mul, cyclic_entries]

private theorem const_reindex {n m : ℕ} {A : Sq n} {κ : ℝ} (e : Fin m ≃ Fin n)
    (h : IsApportionmentConst A κ) : IsApportionmentConst (A.submatrix e e) κ := by
  obtain ⟨M, hM, hκ, hu⟩ := h
  refine ⟨M.submatrix e e, by simpa using hM, hκ, ?_⟩
  rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
  exact fun i j => hu (e i) (e j)

private theorem blockDiag_at {n m : ℕ} (A : Sq n) (B : Sq m) (i j : Fin n ⊕ Fin m) :
    blockDiag A B (finSumFinEquiv i) (finSumFinEquiv j) = fromBlocks A 0 0 B i j := by
  simp [blockDiag, reindex_apply]

private theorem const_swap {n m : ℕ} {A : Sq n} {B : Sq m} {κ : ℝ}
    (h : IsApportionmentConst (blockDiag A B) κ) : IsApportionmentConst (blockDiag B A) κ := by
  let e : Fin (m+n) ≃ Fin (n+m) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hh : blockDiag B A = (blockDiag A B).submatrix e e := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [submatrix_apply, e, Equiv.trans_apply, Equiv.symm_apply_apply, blockDiag_at]
    cases i <;> cases j <;> rfl
  rw [hh]
  exact const_reindex e h

private theorem const_assoc {n m k : ℕ} {A : Sq n} {B : Sq m} {C : Sq k} {κ : ℝ}
    (h : IsApportionmentConst (blockDiag (blockDiag A B) C) κ) :
    IsApportionmentConst (blockDiag A (blockDiag B C)) κ := by
  let f : ((Fin n ⊕ Fin m) ⊕ Fin k) ≃ Fin (n+m+k) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let g : (Fin n ⊕ (Fin m ⊕ Fin k)) ≃ Fin (n+(m+k)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let e := g.symm.trans ((Equiv.sumAssoc (Fin n) (Fin m) (Fin k)).symm.trans f)
  have hh : blockDiag A (blockDiag B C) = (blockDiag (blockDiag A B) C).submatrix e e := by
    ext i j
    obtain ⟨i, rfl⟩ := g.surjective i
    obtain ⟨j, rfl⟩ := g.surjective j
    simp only [submatrix_apply, e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [g, f, blockDiag, reindex_apply, fromBlocks]
  rw [hh]
  exact const_reindex e h

private theorem blockDiag_zeros (n m : ℕ) : blockDiag (0 : Sq n) (0 : Sq m) = 0 := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [blockDiag_at]
  cases i <;> cases j <;> rfl

private theorem blockDiag_nonzero {n m : ℕ} {A : Sq n} (hA : A ≠ 0) (B : Sq m) :
    blockDiag A B ≠ 0 := by
  intro hz
  apply hA
  ext i j
  have h := congrFun (congrFun hz (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  rw [blockDiag_at] at h
  exact h

private theorem jordan_one_zero : jordanNilp 1 = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [jordanNilp]

private theorem pad_zeros {n : ℕ} (hn : 1 ≤ n) {A : Sq n} (hA : A ≠ 0) {κ : ℝ}
    (hκ : IsApportionmentConst A κ) (t : ℕ) :
    IsApportionmentConst (blockDiag A (0 : Sq (t+1))) κ := by
  induction t with
  | zero =>
    simpa [jordan_one_zero] using apportionmentConst_directSum_jordanNilp hn (m := 1)
      (by omega) hA hκ
  | succ t ih =>
    have h := apportionmentConst_directSum_jordanNilp (n := n+(t+1)) (m := 1) (by omega)
      (by omega) (blockDiag_nonzero hA _) ih
    simpa [jordan_one_zero, blockDiag_zeros] using const_assoc h

theorem question_3_3 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A : Sq n} (h : IsApportionable A) : IsApportionable (blockDiag A (jordanNilp m)) := by
  by_cases hA : A = 0
  · subst A
    by_cases h₁ : m = 1
    · subst m
      rw [jordan_one_zero, blockDiag_zeros]
      exact zero_apportionable _
    · have hm₂ : 2 ≤ m := by omega
      have hJ : jordanNilp m ≠ 0 := by
        intro hz
        have hh := congrFun (congrFun hz (⟨0,by omega⟩ : Fin m)) (⟨1,by omega⟩ : Fin m)
        simp [jordanNilp] at hh
      obtain ⟨κ, hκ⟩ := jordanNilp_apportionable m hm₂
      obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
      exact ⟨κ, const_swap (pad_zeros hm hJ hκ t)⟩
  · obtain ⟨κ, hκ⟩ := h
    exact ⟨κ, apportionmentConst_directSum_jordanNilp hn hm hA hκ⟩

def blockOrder : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, m :: ms => blockOrder (n+m) ms

theorem blockOrder_eq_sum (n : ℕ) (ms : List ℕ) : blockOrder n ms = n + ms.sum := by
  induction ms generalizing n with
  | nil => simp [blockOrder]
  | cons m ms ih => simp [blockOrder, ih, Nat.add_assoc]

def directSumJordanBlocks {n : ℕ} (A : Sq n) : (ms : List ℕ) → Sq (blockOrder n ms)
  | [] => A
  | m :: ms => directSumJordanBlocks (blockDiag A (jordanNilp m)) ms

theorem apportionmentConst_directSum_jordanBlocks {n : ℕ} (hn : 1 ≤ n) {A : Sq n}
    (hA : A ≠ 0) {κ : ℝ} (hκ : IsApportionmentConst A κ) (ms : List ℕ)
    (hs : ∀ m ∈ ms, 1 ≤ m) : IsApportionmentConst (directSumJordanBlocks A ms) κ := by
  induction ms generalizing n with
  | nil => exact hκ
  | cons m ms ih =>
    exact ih (by omega : 1 ≤ n+m) (blockDiag_nonzero hA _)
      (apportionmentConst_directSum_jordanNilp hn (hs m (by simp)) hA hκ)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem apportionable_directSum_jordanBlocks {n : ℕ} (hn : 1 ≤ n) {A : Sq n}
    (hA : IsApportionable A) (ms : List ℕ) (hs : ∀ m ∈ ms, 1 ≤ m) :
    IsApportionable (directSumJordanBlocks A ms) := by
  induction ms generalizing n with
  | nil => exact hA
  | cons m ms ih =>
    exact ih (by omega : 1 ≤ n+m) (question_3_3 hn (hs m (by simp)) hA)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))

end
end BakerCurtisApportionment
