import Mathlib

/-!
# Almost conjugate finite subgroups of `Sp(3)`, `G₂` and `SU(3)`

E. A. Lauret and B. Linowitz, *The spectral geometry of hyperbolic and spherical manifolds:
analogies and open problems*, New York J. Math. 30 (2024), 682–721, Question 7.5: are there
almost conjugate, non-conjugate finite subgroups of `SU(3)`, `Sp(2)`, `Sp(3)`, `G₂`?

Two subgroups `H₁ H₂` of a group `G` are *almost conjugate* (`AlmostConj`) if some bijection
`H₁ ≃ H₂` sends every element to a `G`-conjugate of itself.

* Theorem A (`Sp(3)`), complete: `Sp(3)` is the group of unitary `3 × 3` quaternionic matrices.
  `H₁ ≅ C₄ × C₄` and `H₂ ≅ Q₈ × C₂` are explicit diagonal subgroups of order 16; they are almost
  conjugate in `Sp(3)` (explicit conjugators in `Sp(1)³` and block permutations) and not
  isomorphic, hence not conjugate.
* Theorem B (`G₂`): Lemma B.1, the lifting of almost conjugacy along a surjection `N → Q`, and
  its specialization to `Q = GL₃(𝔽₂)` from the conjugacy-class hypothesis. The model of
  `N = 2³·GL₃(𝔽₂) ⊂ G₂` is not formalized.
* Theorem C (`SU(3)`): the arithmetic of the Schur-norm separation (Step 1), the Weyl elements
  and the conjugation step of the torus case (Step 2), the averaging identity behind the
  parity Lemma C.1, and the trace-zero lemma on the maximal torus used for Classes C/D.
-/

noncomputable section

open scoped Quaternion
open Matrix QuaternionGroup

namespace LauretLinowitzIsospectral

/-! ## Almost conjugacy -/

/-- `H₁` and `H₂` are almost conjugate in `G`. -/
def AlmostConj {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ φ : H₁ ≃ H₂, ∀ h : H₁, IsConj (h : G) (φ h : G)

theorem isConj_of_semiconj {G : Type*} [Group G] {x y : G} (c : G) (h : c * x = y * c) :
    IsConj x y :=
  isConj_iff.2 ⟨c, by rw [h, mul_inv_cancel_right]⟩

/-- Equal fibre cardinalities give a fibre-preserving bijection. -/
theorem exists_equiv_of_fiber_card {X Y T : Type*} [Fintype X] [Fintype Y] [DecidableEq T]
    (κX : X → T) (κY : Y → T)
    (h : ∀ t, Fintype.card {x // κX x = t} = Fintype.card {y // κY y = t}) :
    ∃ e : X ≃ Y, ∀ x, κY (e x) = κX x :=
  ⟨Equiv.ofFiberEquiv (fun t => Fintype.equivOfCardEq (h t)),
    fun x => Equiv.ofFiberEquiv_map _ x⟩

theorem card_fiber_eq_count {Z T : Type*} [Fintype Z] [DecidableEq T] (κ : Z → T) (t : T) :
    Fintype.card {z // κ z = t} = ((Finset.univ : Finset Z).val.map κ).count t := by
  rw [Fintype.card_subtype, Multiset.count_map, Finset.card, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))

theorem fiber_card_eq_of_map_eq {X Y T : Type*} [Fintype X] [Fintype Y] [DecidableEq T]
    (κX : X → T) (κY : Y → T)
    (h : (Finset.univ : Finset X).val.map κX = (Finset.univ : Finset Y).val.map κY) (t : T) :
    Fintype.card {x // κX x = t} = Fintype.card {y // κY y = t} := by
  rw [card_fiber_eq_count, card_fiber_eq_count, h]

/-- Almost conjugacy is preserved by injective homomorphisms. -/
theorem almostConj_map {N G : Type*} [Group N] [Group G] (f : N →* G)
    (hf : Function.Injective f) {H₁ H₂ : Subgroup N} (h : AlmostConj H₁ H₂) :
    AlmostConj (H₁.map f) (H₂.map f) := by
  obtain ⟨φ, hφ⟩ := h
  let e₁ := H₁.equivMapOfInjective f hf
  let e₂ := H₂.equivMapOfInjective f hf
  refine ⟨e₁.symm.toEquiv.trans (φ.trans e₂.toEquiv), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e₁.surjective y
  have h1 : ((e₁ x : H₁.map f) : G) = f x := rfl
  have h2 : ((e₁.symm.toEquiv.trans (φ.trans e₂.toEquiv)) (e₁ x) : G) = f (φ x) := by
    show ((e₂ (φ (e₁.symm (e₁ x))) : H₂.map f) : G) = f (φ x)
    rw [e₁.symm_apply_apply]
    rfl
  rw [h1, h2]
  exact f.map_isConj (hφ x)

/-! ## Theorem A: `Sp(3)` -/

/-- The unit quaternions `Sp(1)`. -/
abbrev Sp1 := unitary ℍ[ℝ]

/-- The compact symplectic group `Sp(3)`: unitary `3 × 3` quaternionic matrices. -/
abbrev Sp3 := unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ])

/-- The quaternion group of order 8. -/
abbrev Q8 := QuaternionGroup 2

/-- The quaternion `i`. -/
def qI : ℍ[ℝ] := QuaternionAlgebra.mk 0 1 0 0

/-- The quaternion `j`. -/
def qJ : ℍ[ℝ] := QuaternionAlgebra.mk 0 0 1 0

/-- `ω = (1 + i + j + k)/2`, with `ω i ω⁻¹ = j`, `ω j ω⁻¹ = k`, `ω k ω⁻¹ = i`. -/
def qW : ℍ[ℝ] := QuaternionAlgebra.mk (1 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- `ω⁻¹ = (1 - i - j - k)/2`. -/
def qWinv : ℍ[ℝ] := QuaternionAlgebra.mk (1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)

@[simp]
theorem qI_re : qI.re = 0 := rfl
@[simp]
theorem qI_imI : qI.imI = 1 := rfl
@[simp]
theorem qI_imJ : qI.imJ = 0 := rfl
@[simp]
theorem qI_imK : qI.imK = 0 := rfl
@[simp]
theorem qJ_re : qJ.re = 0 := rfl
@[simp]
theorem qJ_imI : qJ.imI = 0 := rfl
@[simp]
theorem qJ_imJ : qJ.imJ = 1 := rfl
@[simp]
theorem qJ_imK : qJ.imK = 0 := rfl
@[simp]
theorem qW_re : qW.re = 1 / 2 := rfl
@[simp]
theorem qW_imI : qW.imI = 1 / 2 := rfl
@[simp]
theorem qW_imJ : qW.imJ = 1 / 2 := rfl
@[simp]
theorem qW_imK : qW.imK = 1 / 2 := rfl
@[simp]
theorem qWinv_re : qWinv.re = 1 / 2 := rfl
@[simp]
theorem qWinv_imI : qWinv.imI = -1 / 2 := rfl
@[simp]
theorem qWinv_imJ : qWinv.imJ = -1 / 2 := rfl
@[simp]
theorem qWinv_imK : qWinv.imK = -1 / 2 := rfl

theorem qI_mul_qI : qI * qI = -1 := by ext <;> simp

theorem qJ_mul_qJ : qJ * qJ = -1 := by ext <;> simp

theorem qI_mul_qJ : qI * qJ = qJ * qI⁻¹ := by
  have hinv : qI⁻¹ = -qI := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [mul_neg, qI_mul_qI, neg_neg]
  rw [hinv]
  ext <;> simp

theorem qI_pow_four : qI ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, qI_mul_qI]
  norm_num

theorem unit_mem {u : ℍ[ℝ]} (h₁ : star u * u = 1) (h₂ : u * star u = 1) : u ∈ unitary ℍ[ℝ] :=
  Unitary.mem_iff.2 ⟨h₁, h₂⟩

theorem qI_mem : qI ∈ unitary ℍ[ℝ] :=
  unit_mem (by ext <;> simp) (by ext <;> simp)

theorem qJ_mem : qJ ∈ unitary ℍ[ℝ] :=
  unit_mem (by ext <;> simp) (by ext <;> simp)

theorem qW_mem : qW ∈ unitary ℍ[ℝ] :=
  unit_mem (by ext <;> norm_num) (by ext <;> norm_num)

theorem qWinv_mem : qWinv ∈ unitary ℍ[ℝ] :=
  unit_mem (by ext <;> norm_num) (by ext <;> norm_num)

/-- `i ^ k` for `k : ZMod 4`. -/
def ipow (k : ZMod (2 * 2)) : ℍ[ℝ] := qI ^ k.val

theorem ipow_add (i j : ZMod (2 * 2)) : ipow (i + j) = ipow i * ipow j := by
  unfold ipow
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ qI_pow_four).symm

theorem ipow_zero : ipow 0 = 1 := by
  unfold ipow
  rw [ZMod.val_zero, pow_zero]

theorem ipow_one : ipow 1 = qI := by
  unfold ipow
  rw [show (1 : ZMod (2 * 2)).val = 1 by decide, pow_one]

theorem ipow_two : ipow 2 = -1 := by
  unfold ipow
  rw [show (2 : ZMod (2 * 2)).val = 2 by decide, pow_two, qI_mul_qI]

theorem ipow_three : ipow 3 = -qI := by
  unfold ipow
  rw [show (3 : ZMod (2 * 2)).val = 3 by decide, pow_succ, pow_two, qI_mul_qI, neg_one_mul]

theorem ipow_mul_qJ (i : ZMod (2 * 2)) : ipow i * qJ = qJ * ipow (-i) := by
  have hpow : ∀ m : ℕ, qI ^ m * qJ = qJ * (qI ^ m)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, qI_mul_qJ, ← mul_assoc, ih, mul_assoc, ← _root_.mul_inv_rev,
        ← pow_succ', ← pow_succ]
  have hneg : ipow (-i) = (ipow i)⁻¹ := by
    refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← ipow_add, add_neg_cancel, ipow_zero]
  rw [hneg]
  exact hpow _

/-- Quaternion values of `Q₈`: `a k ↦ i^k`, `xa k ↦ j i^k`. -/
def qval : Q8 → ℍ[ℝ]
  | .a k => ipow k
  | .xa k => qJ * ipow k

/-- The embedding `Q₈ → ℍ`. -/
def iotaH : Q8 →* ℍ[ℝ] where
  toFun := qval
  map_one' := by
    show ipow 0 = 1
    exact ipow_zero
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa_mul_xa, qval]
    · exact ipow_add i j
    · rw [← mul_assoc, ipow_mul_qJ, mul_assoc, ← ipow_add, sub_eq_neg_add]
    · rw [mul_assoc, ipow_add]
    · calc ipow _ = ipow (2 + (-i + j)) := by congr 1; push_cast; ring
        _ = qJ * qJ * (ipow (-i) * ipow j) := by rw [ipow_add, ipow_add, ipow_two, qJ_mul_qJ]
        _ = qJ * ipow i * (qJ * ipow j) := by
          rw [mul_assoc qJ (ipow i), ← mul_assoc (ipow i), ipow_mul_qJ]
          simp only [mul_assoc]

theorem iotaH_mem (q : Q8) : iotaH q ∈ unitary ℍ[ℝ] := by
  rcases q with k | k
  · exact pow_mem qI_mem _
  · exact mul_mem qJ_mem (pow_mem qI_mem _)

/-- The embedding `Q₈ → Sp(1)`. -/
def iota : Q8 →* Sp1 := iotaH.codRestrict (unitary ℍ[ℝ]) iotaH_mem

theorem iota_coe (q : Q8) : ((iota q : Sp1) : ℍ[ℝ]) = qval q := rfl

theorem q8_cases (q : Q8) :
    q = a 0 ∨ q = a 1 ∨ q = a 2 ∨ q = a 3 ∨ q = xa 0 ∨ q = xa 1 ∨ q = xa 2 ∨ q = xa 3 := by
  revert q
  decide

theorem iota_injective : Function.Injective iota := by
  rw [injective_iff_map_eq_one]
  intro q hq
  have h : qval q = 1 := congrArg Subtype.val hq
  rcases q8_cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    simp only [qval, ipow_zero, ipow_one, ipow_two, ipow_three] at h
    have h' := congrArg QuaternionAlgebra.re h
    norm_num at h'

/-- Canonical representatives of the `Sp(1)`-classes met in `Q₈`: `1`, `-1`, `i`. -/
def canonQ (q : Q8) : Q8 := if q = a 0 then a 0 else if q = a 2 then a 2 else a 1

theorem sp1_isConj {x y : Sp1} (u : ℍ[ℝ]) (hu : u ∈ unitary ℍ[ℝ])
    (h : u * (x : ℍ[ℝ]) = (y : ℍ[ℝ]) * u) : IsConj x y :=
  isConj_of_semiconj ⟨u, hu⟩ (Subtype.ext h)

/-- Every element of `Q₈` is `Sp(1)`-conjugate to its canonical representative. -/
theorem iota_isConj_canonQ (q : Q8) : IsConj (iota q) (iota (canonQ q)) := by
  rcases q8_cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show canonQ (a 0) = a 0 by decide]
  · rw [show canonQ (a 1) = a 1 by decide]
  · rw [show canonQ (a 2) = a 2 by decide]
  · rw [show canonQ (a 3) = a 1 by decide]
    refine sp1_isConj qJ qJ_mem ?_
    simp only [iota_coe, qval, ipow_one, ipow_three]
    ext <;> norm_num
  · rw [show canonQ (xa 0) = a 1 by decide]
    refine sp1_isConj qWinv qWinv_mem ?_
    simp only [iota_coe, qval, ipow_zero, ipow_one]
    ext <;> norm_num
  · rw [show canonQ (xa 1) = a 1 by decide]
    refine sp1_isConj (qW * qI) (mul_mem qW_mem qI_mem) ?_
    simp only [iota_coe, qval, ipow_one]
    ext <;> norm_num
  · rw [show canonQ (xa 2) = a 1 by decide]
    refine sp1_isConj (qWinv * qI) (mul_mem qWinv_mem qI_mem) ?_
    simp only [iota_coe, qval, ipow_one, ipow_two]
    ext <;> norm_num
  · rw [show canonQ (xa 3) = a 1 by decide]
    refine sp1_isConj qW qW_mem ?_
    simp only [iota_coe, qval, ipow_one, ipow_three]
    ext <;> norm_num

/-! ### `Sp(1)³ ⊂ Sp(3)` and block permutations -/

theorem diag_mem (q : Fin 3 → Sp1) :
    Matrix.diagonal (fun r => (q r : ℍ[ℝ])) ∈ unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  constructor <;> congr 1 <;> funext r
  · exact Unitary.coe_star_mul_self (q r)
  · exact Unitary.coe_mul_star_self (q r)

/-- The block-diagonal embedding `Sp(1)³ → Sp(3)`. -/
def diagHom : (Fin 3 → Sp1) →* Sp3 where
  toFun q := ⟨Matrix.diagonal (fun r => (q r : ℍ[ℝ])), diag_mem q⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp [Matrix.diagonal_mul_diagonal])

theorem diagHom_injective : Function.Injective diagHom := by
  intro p q h
  funext r
  apply Subtype.ext
  have := congrArg (fun M : Sp3 => (M : Matrix (Fin 3) (Fin 3) ℍ[ℝ]) r r) h
  simpa [diagHom] using this

/-- The block permutation matrix of `σ`. -/
def permMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  (1 : Matrix (Fin 3) (Fin 3) ℍ[ℝ]).submatrix σ id

theorem permMat_mem (σ : Equiv.Perm (Fin 3)) :
    permMat σ ∈ unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, permMat, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_one]
  constructor
  · rw [← Matrix.submatrix_mul _ _ _ _ _ σ.bijective, Matrix.one_mul, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one_equiv]

theorem permMat_mul_diagonal (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℍ[ℝ]) :
    permMat σ * Matrix.diagonal d = Matrix.diagonal (d ∘ σ) * permMat σ := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [permMat, Matrix.submatrix_apply, Matrix.one_apply, id_eq, Function.comp_apply]
  split_ifs with h
  · rw [h, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

theorem diagHom_isConj_perm (q : Fin 3 → Sp1) (σ : Equiv.Perm (Fin 3)) :
    IsConj (diagHom q) (diagHom (q ∘ σ)) :=
  isConj_of_semiconj ⟨permMat σ, permMat_mem σ⟩ (Subtype.ext (permMat_mul_diagonal σ _))

theorem diagHom_isConj_of_forall (p q : Fin 3 → Sp1) (h : ∀ r, IsConj (p r) (q r)) :
    IsConj (diagHom p) (diagHom q) := by
  apply diagHom.map_isConj
  simp only [isConj_iff] at h ⊢
  choose c hc using h
  exact ⟨c, funext hc⟩

/-- The embedding `Q₈³ → Sp(3)`. -/
def embQ8 : (Fin 3 → Q8) →* Sp3 := diagHom.comp (iota.compLeft (Fin 3))

theorem embQ8_injective : Function.Injective embQ8 :=
  diagHom_injective.comp fun _ _ h => funext fun r => iota_injective (congrFun h r)

/-- If the canonical entries of `t` are a permutation of those of `s`, then `s` and `t` are
conjugate in `Sp(3)`. -/
theorem embQ8_isConj_of_perm (s t : Fin 3 → Q8) (σ : Equiv.Perm (Fin 3))
    (h : canonQ ∘ t = canonQ ∘ s ∘ σ) : IsConj (embQ8 s) (embQ8 t) := by
  have hs : IsConj (embQ8 s) (embQ8 (canonQ ∘ s)) :=
    diagHom_isConj_of_forall _ _ fun r => iota_isConj_canonQ (s r)
  have ht : IsConj (embQ8 t) (embQ8 (canonQ ∘ t)) :=
    diagHom_isConj_of_forall _ _ fun r => iota_isConj_canonQ (t r)
  have hp : IsConj (embQ8 (canonQ ∘ s)) (embQ8 (canonQ ∘ s ∘ σ)) :=
    diagHom_isConj_perm _ σ
  rw [← h] at hp
  exact (hs.trans hp).trans ht.symm

/-- The six elements of `S₃`. -/
def S3list : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The number of entries of `t` with canonical representative `p`. -/
def cnt (p : Q8) (t : Fin 3 → Q8) : ℕ :=
  (if canonQ (t 0) = p then 1 else 0) + (if canonQ (t 1) = p then 1 else 0) +
    (if canonQ (t 2) = p then 1 else 0)

/-- The sorted canonical form `(-1, …, -1, i, …, i, 1, …, 1)` of a triple. -/
def kappa (t : Fin 3 → Q8) : Fin 3 → Q8 := fun r =>
  if (r : ℕ) < cnt (a 2) t then a 2 else if (r : ℕ) < 3 - cnt (a 0) t then a 1 else a 0

theorem embQ8_isConj_of_kappa {s t : Fin 3 → Q8}
    (hs : ∃ σ ∈ S3list, canonQ ∘ kappa s = canonQ ∘ s ∘ σ)
    (ht : ∃ σ ∈ S3list, canonQ ∘ kappa t = canonQ ∘ t ∘ σ) (h : kappa s = kappa t) :
    IsConj (embQ8 s) (embQ8 t) := by
  obtain ⟨σ, -, hσ⟩ := hs
  obtain ⟨τ, -, hτ⟩ := ht
  have h1 := embQ8_isConj_of_perm s (kappa s) σ hσ
  have h2 := embQ8_isConj_of_perm t (kappa t) τ hτ
  rw [h] at h1
  exact h1.trans h2.symm

/-! ### The two subgroups of order 16 -/

/-- `D₁ = C₄ × C₄`. -/
abbrev D1 := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)

/-- `D₂ = Q₈ × C₂`. -/
abbrev D2 := Q8 × Multiplicative (ZMod 2)

/-- `(z₁, z₂) ↦ (i^{z₁}, i^{z₂}, i^{z₁+z₂})`. -/
def T1 : D1 →* (Fin 3 → Q8) where
  toFun x := ![a (Multiplicative.toAdd x.1), a (Multiplicative.toAdd x.2),
    a (Multiplicative.toAdd x.1 + Multiplicative.toAdd x.2)]
  map_one' := by
    funext r
    fin_cases r <;> simp
  map_mul' x y := by
    funext r
    fin_cases r <;> simp [QuaternionGroup.a_mul_a, add_add_add_comm]

/-- `C₂ → Z(Q₈) = {±1}`. -/
def sgn (e : Multiplicative (ZMod 2)) : Q8 := if e = 1 then 1 else a 2

theorem sgn_mul : ∀ e f : Multiplicative (ZMod 2), sgn (e * f) = sgn e * sgn f := by decide

theorem sgn_comm : ∀ (e : Multiplicative (ZMod 2)) (q : Q8), sgn e * q = q * sgn e := by decide

theorem sgn_injective : ∀ e f : Multiplicative (ZMod 2), sgn e = sgn f → e = f := by decide

/-- `(q, ε) ↦ (q, qε, ε)`. -/
def T2 : D2 →* (Fin 3 → Q8) where
  toFun x := ![x.1, x.1 * sgn x.2, sgn x.2]
  map_one' := by
    funext r
    fin_cases r <;> rfl
  map_mul' x y := by
    funext r
    fin_cases r
    · rfl
    · show x.1 * y.1 * sgn (x.2 * y.2) = x.1 * sgn x.2 * (y.1 * sgn y.2)
      rw [sgn_mul, mul_assoc x.1 y.1, ← mul_assoc y.1, ← sgn_comm x.2 y.1]
      simp only [mul_assoc]
    · exact sgn_mul x.2 y.2

theorem T1_injective : Function.Injective T1 := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [T1, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuaternionGroup.a.injEq] at h0 h1
  exact Prod.ext (Multiplicative.toAdd.injective h0) (Multiplicative.toAdd.injective h1)

theorem T2_injective : Function.Injective T2 := by
  intro x y h
  have h0 : x.1 = y.1 := congrFun h 0
  have h2 : sgn x.2 = sgn y.2 := congrFun h 2
  exact Prod.ext h0 (sgn_injective _ _ h2)

/-- `H₁ = {diag(z₁, z₂, z₁z₂) : z₁, z₂ ∈ ⟨i⟩} ≅ C₄ × C₄`. -/
def H1 : Subgroup Sp3 := (embQ8.comp T1).range

/-- `H₂ = ⟨diag(i, i, 1), diag(j, j, 1), diag(1, -1, -1)⟩ ≅ Q₈ × C₂`. -/
def H2 : Subgroup Sp3 := (embQ8.comp T2).range

/-- `C₄ × C₄ ≃* H₁`. -/
def H1equiv : D1 ≃* H1 := MonoidHom.ofInjective (embQ8_injective.comp T1_injective)

/-- `Q₈ × C₂ ≃* H₂`. -/
def H2equiv : D2 ≃* H2 := MonoidHom.ofInjective (embQ8_injective.comp T2_injective)

theorem H1_iso : Nonempty (H1 ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) :=
  ⟨H1equiv.symm⟩

theorem H2_iso : Nonempty (H2 ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)) :=
  ⟨H2equiv.symm⟩

theorem H1_card : Nat.card H1 = 16 := by
  rw [← Nat.card_congr H1equiv.toEquiv, Nat.card_eq_fintype_card]
  rfl

theorem H2_card : Nat.card H2 = 16 := by
  rw [← Nat.card_congr H2equiv.toEquiv, Nat.card_eq_fintype_card]
  rfl

theorem H1_comm (x y : H1) : x * y = y * x := by
  apply H1equiv.symm.injective
  rw [map_mul, map_mul, mul_comm]

theorem H2_not_comm : ∃ x y : H2, x * y ≠ y * x := by
  refine ⟨H2equiv (a 1, 1), H2equiv (xa 0, 1), ?_⟩
  rw [← map_mul, ← map_mul, Ne, H2equiv.injective.eq_iff]
  decide

theorem H1_not_iso_H2 : IsEmpty (H1 ≃* H2) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨x, y, hxy⟩ := H2_not_comm
  apply hxy
  apply φ.symm.injective
  rw [map_mul, map_mul, H1_comm]

/-- `H₁` and `H₂` are not conjugate in `Sp(3)`. -/
theorem H1_not_conj_H2 (g : Sp3) : H1.map (MulAut.conj g).toMonoidHom ≠ H2 := by
  intro h
  exact H1_not_iso_H2.false
    ((H1.equivMapOfInjective _ (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr h))

theorem kappa_multiset_eq :
    (Finset.univ : Finset D1).val.map (fun x => kappa (T1 x)) =
      (Finset.univ : Finset D2).val.map (fun y => kappa (T2 y)) := by
  decide +kernel

theorem kappa_good1 : ∀ x : D1, ∃ σ ∈ S3list, canonQ ∘ kappa (T1 x) = canonQ ∘ T1 x ∘ σ := by
  decide +kernel

theorem kappa_good2 : ∀ y : D2, ∃ σ ∈ S3list, canonQ ∘ kappa (T2 y) = canonQ ∘ T2 y ∘ σ := by
  decide +kernel

/-- Theorem A: `H₁ ≅ C₄ × C₄` and `H₂ ≅ Q₈ × C₂` are almost conjugate in `Sp(3)`. -/
theorem sp3_almost_conjugate : AlmostConj H1 H2 := by
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_card (fun x => kappa (T1 x)) (fun y => kappa (T2 y))
    (fiber_card_eq_of_map_eq _ _ kappa_multiset_eq)
  refine ⟨(H1equiv.symm.toEquiv.trans e).trans H2equiv.toEquiv, fun h => ?_⟩
  obtain ⟨x, rfl⟩ := H1equiv.surjective h
  have h1 : ((H1equiv x : H1) : Sp3) = embQ8 (T1 x) := rfl
  have h2 : ((((H1equiv.symm.toEquiv.trans e).trans H2equiv.toEquiv) (H1equiv x) : H2) : Sp3) =
      embQ8 (T2 (e x)) := by
    show ((H2equiv (e (H1equiv.symm (H1equiv x))) : H2) : Sp3) = _
    rw [H1equiv.symm_apply_apply]
    rfl
  rw [h1, h2]
  exact embQ8_isConj_of_kappa (kappa_good1 x) (kappa_good2 (e x)) (he x).symm

/-- Theorem A, summary: almost conjugate, non-isomorphic subgroups of order 16 in `Sp(3)`. -/
theorem sp3_answer_yes :
    AlmostConj H1 H2 ∧ Nat.card H1 = 16 ∧ Nat.card H2 = 16 ∧ IsEmpty (H1 ≃* H2) ∧
      ∀ g : Sp3, H1.map (MulAut.conj g).toMonoidHom ≠ H2 :=
  ⟨sp3_almost_conjugate, H1_card, H2_card, H1_not_iso_H2, H1_not_conj_H2⟩

/-! ## Theorem B: Lemma B.1 -/

theorem conj_inv_conj {G : Type*} [Group G] (g x : G) : g⁻¹ * (g * x * g⁻¹) * g = x := by
  group

theorem conj_conj_inv {G : Type*} [Group G] (g x : G) : g * (g⁻¹ * x * g) * g⁻¹ = x := by
  group

/-- Lemma B.1 (general form): almost conjugacy in `Q` lifts to preimages along a surjection
`π : N → Q`. -/
theorem almostConj_comap {N Q : Type*} [Group N] [Group Q] (π : N →* Q)
    (hπ : Function.Surjective π) {U₁ U₂ : Subgroup Q} (h : AlmostConj U₁ U₂) :
    AlmostConj (U₁.comap π) (U₂.comap π) := by
  obtain ⟨e, he⟩ := h
  have hc : ∀ x : U₁, ∃ n : N, π n * x * (π n)⁻¹ = e x := fun x => by
    obtain ⟨g, hg⟩ := isConj_iff.1 (he x)
    obtain ⟨n, rfl⟩ := hπ g
    exact ⟨n, hg⟩
  choose c hc using hc
  let f : U₁.comap π → U₁ := fun m => ⟨π m, m.2⟩
  let g : U₂.comap π → U₁ := fun m => e.symm ⟨π m, m.2⟩
  let fib : ∀ x : U₁, {m // f m = x} ≃ {m // g m = x} := fun x =>
    { toFun := fun m => ⟨⟨c x * m.1 * (c x)⁻¹, by
          have hm : π (m.1 : N) = x := congrArg Subtype.val m.2
          show π _ ∈ U₂
          rw [map_mul, map_mul, map_inv, hm, hc]
          exact (e x).2⟩, by
          have hm : π (m.1 : N) = x := congrArg Subtype.val m.2
          show e.symm _ = x
          rw [Equiv.symm_apply_eq]
          apply Subtype.ext
          show π _ = _
          rw [map_mul, map_mul, map_inv, hm, hc]⟩
      invFun := fun m => ⟨⟨(c x)⁻¹ * m.1 * c x, by
          have hm : π (m.1 : N) = e x := congrArg Subtype.val ((Equiv.symm_apply_eq e).1 m.2)
          show π _ ∈ U₁
          rw [map_mul, map_mul, map_inv, hm, ← hc x, conj_inv_conj]
          exact x.2⟩, by
          have hm : π (m.1 : N) = e x := congrArg Subtype.val ((Equiv.symm_apply_eq e).1 m.2)
          apply Subtype.ext
          show π _ = _
          rw [map_mul, map_mul, map_inv, hm, ← hc x, conj_inv_conj]⟩
      left_inv := fun m => Subtype.ext (Subtype.ext (conj_inv_conj _ _))
      right_inv := fun m => Subtype.ext (Subtype.ext (conj_conj_inv _ _)) }
  refine ⟨Equiv.ofFiberEquiv fib, fun m => ?_⟩
  have hval : ((Equiv.ofFiberEquiv fib m : U₂.comap π) : N) = c (f m) * m * (c (f m))⁻¹ := rfl
  rw [hval]
  exact isConj_iff.2 ⟨c (f m), rfl⟩

/-- Subgroups of a finite group with equal element-order counts, all of whose elements of equal
order are conjugate, are almost conjugate. -/
theorem almostConj_of_orders {Q : Type*} [Group Q] (U₁ U₂ : Subgroup Q) [Fintype U₁]
    [Fintype U₂] (hcl : ∀ x ∈ U₁, ∀ y ∈ U₂, orderOf x = orderOf y → IsConj x y)
    (hcount : ∀ d : ℕ, Fintype.card {x : U₁ // orderOf (x : Q) = d} =
      Fintype.card {y : U₂ // orderOf (y : Q) = d}) :
    AlmostConj U₁ U₂ := by
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_card (fun x : U₁ => orderOf (x : Q))
    (fun y : U₂ => orderOf (y : Q)) hcount
  exact ⟨e, fun x => hcl x x.2 (e x) (e x).2 (he x).symm⟩

/-- Lemma B.1 for `GL₃(𝔽₂)`: if `GL₃(𝔽₂)` has a single conjugacy class of elements of each order
`1, 2, 3, 4`, and `U₁, U₂` have the same element-order counts with all orders in `{1, 2, 3, 4}`,
then the preimages of `U₁, U₂` in any extension `π : N ↠ GL₃(𝔽₂)` are almost conjugate in `N`. -/
theorem lemmaB1_GL3F2 {N : Type*} [Group N] (π : N →* GL (Fin 3) (ZMod 2))
    (hπ : Function.Surjective π)
    (hGL : ∀ x y : GL (Fin 3) (ZMod 2), orderOf x = orderOf y →
      orderOf x ∈ ({1, 2, 3, 4} : Finset ℕ) → IsConj x y)
    (U₁ U₂ : Subgroup (GL (Fin 3) (ZMod 2))) [Fintype U₁] [Fintype U₂]
    (hU₁ : ∀ x ∈ U₁, orderOf x ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hcount : ∀ d : ℕ, Fintype.card {x : U₁ // orderOf (x : GL (Fin 3) (ZMod 2)) = d} =
      Fintype.card {y : U₂ // orderOf (y : GL (Fin 3) (ZMod 2)) = d}) :
    AlmostConj (U₁.comap π) (U₂.comap π) :=
  almostConj_comap π hπ
    (almostConj_of_orders U₁ U₂ (fun x hx y _ hxy => hGL x y hxy (hU₁ x hx)) hcount)

/-- The preimages remain almost conjugate in any group `G` containing `N`. -/
theorem lemmaB1_in_ambient {N G : Type*} [Group N] [Group G] {Q : Type*} [Group Q]
    (π : N →* Q) (hπ : Function.Surjective π) (ι : N →* G) (hι : Function.Injective ι)
    {U₁ U₂ : Subgroup Q} (h : AlmostConj U₁ U₂) :
    AlmostConj ((U₁.comap π).map ι) ((U₂.comap π).map ι) :=
  almostConj_map ι hι (almostConj_comap π hπ h)

/-! ## Theorem C: `SU(3)` -/

/-! ### Step 1: Schur-norm separation -/

theorem pair_cases {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (h : m * d ≤ 3) :
    (m = 1 ∧ d = 1) ∨ (m = 1 ∧ d = 2) ∨ (m = 1 ∧ d = 3) ∨ (m = 2 ∧ d = 1) ∨
      (m = 3 ∧ d = 1) := by
  have hm3 : m ≤ 3 := by nlinarith
  have hd3 : d ≤ 3 := by nlinarith
  interval_cases m <;> interval_cases d <;> simp_all

theorem sum_sq_of_sum_mul_eq_one {ι : Type*} (s : Finset ι) (m d : ι → ℕ)
    (hm : ∀ j ∈ s, 0 < m j) (hd : ∀ j ∈ s, 0 < d j) (h : ∑ j ∈ s, m j * d j = 1) :
    ∑ j ∈ s, m j ^ 2 = 1 := by
  have hcard : s.card ≤ 1 := by
    calc s.card = ∑ _j ∈ s, 1 := by simp
      _ ≤ ∑ j ∈ s, m j * d j := Finset.sum_le_sum fun j hj => Nat.mul_pos (hm j hj) (hd j hj)
      _ = 1 := h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp at h
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
    simp only [Finset.sum_singleton] at h ⊢
    simp [Nat.eq_one_of_mul_eq_one_right h]

theorem schur_norm_abelian {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (hdim : ∑ i, m i = 3) :
    ∑ i, m i ^ 2 ∈ ({3, 5, 9} : Finset ℕ) := by
  have hk : k ≤ 3 := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => hm i
      _ = 3 := hdim
  interval_cases k
  · simp at hdim
  · rw [Fin.sum_univ_one] at hdim ⊢
    simp [hdim]
  · rw [Fin.sum_univ_two] at hdim ⊢
    have h0 := hm 0
    have h1 := hm 1
    rcases (by omega : (m 0 = 1 ∧ m 1 = 2) ∨ (m 0 = 2 ∧ m 1 = 1)) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      simp [e0, e1]
  · rw [Fin.sum_univ_three] at hdim ⊢
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have e0 : m 0 = 1 := by omega
    have e1 : m 1 = 1 := by omega
    have e2 : m 2 = 1 := by omega
    simp [e0, e1, e2]

/-- Step 1: if `ℂ³ = ⊕ᵢ ρᵢ^{mᵢ}` with `dim ρᵢ = dᵢ`, then `N(H) = Σ mᵢ²` lies in `{3, 5, 9}`
(abelian), equals `2` (a 2-dimensional constituent) or `1` (irreducible); these regimes are
exhaustive. -/
theorem schur_norm_separation {k : ℕ} (m d : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (hd : ∀ i, 0 < d i) (hdim : ∑ i, m i * d i = 3) :
    ((∀ i, d i = 1) → ∑ i, m i ^ 2 ∈ ({3, 5, 9} : Finset ℕ)) ∧
      ((∃ i, d i = 2) → ∑ i, m i ^ 2 = 2) ∧
      ((∃ i, d i = 3) → ∑ i, m i ^ 2 = 1) ∧
      ((∀ i, d i = 1) ∨ (∃ i, d i = 2) ∨ (∃ i, d i = 3)) := by
  have hle : ∀ i, m i * d i ≤ 3 := fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m j * d j)) (Finset.mem_univ i)).trans
      hdim.le
  refine ⟨fun h1 => ?_, fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_, ?_⟩
  · exact schur_norm_abelian m hm (by simpa [h1] using hdim)
  · have hmi : m i = 1 := by
      have := hle i
      have := hm i
      rw [hi] at *
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hmi, hi] at hdim
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hmi,
      sum_sq_of_sum_mul_eq_one _ m d (fun j _ => hm j) (fun j _ => hd j) (by omega)]
    norm_num
  · have hmi : m i = 1 := by
      have := hle i
      have := hm i
      rw [hi] at *
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hmi, hi] at hdim
    have hsum0 : ∑ j ∈ Finset.univ.erase i, m j * d j = 0 := by omega
    have hrest : ∀ j ∈ Finset.univ.erase i, m j ^ 2 = 0 := by
      intro j hj
      exact absurd ((Finset.sum_eq_zero_iff.1 hsum0) j hj) (Nat.mul_pos (hm j) (hd j)).ne'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero hrest, hmi]
    norm_num
  · by_cases h1 : ∀ i, d i = 1
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      have hdi : d i ≤ 3 := le_trans (Nat.le_mul_of_pos_left (d i) (hm i)) (hle i)
      have := hd i
      rcases (by omega : d i = 2 ∨ d i = 3) with h2 | h3
      · exact Or.inr (Or.inl ⟨i, h2⟩)
      · exact Or.inr (Or.inr ⟨i, h3⟩)

/-! ### Step 2: Weyl group elements and the conjugation step for abelian subgroups -/

/-- The cyclic permutation matrix `P`. -/
def weylP : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- `Q = -(transposition matrix)`, of determinant `1`. -/
def weylQ : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; -1, 0, 0; 0, 0, -1]

theorem weylP_mem : weylP ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [weylP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [weylP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · simp [weylP, Matrix.det_fin_three]

theorem weylQ_mem : weylQ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [weylQ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [weylQ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · simp [weylQ, Matrix.det_fin_three]

/-- `P` normalizes the diagonal torus, acting by the cyclic permutation of entries. -/
theorem weylP_mul_diagonal (z : Fin 3 → ℂ) :
    weylP * Matrix.diagonal z = Matrix.diagonal ![z 1, z 2, z 0] * weylP := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [weylP, Matrix.mul_apply, Matrix.diagonal_apply]

/-- `Q` normalizes the diagonal torus, acting by the transposition of the first two entries. -/
theorem weylQ_mul_diagonal (z : Fin 3 → ℂ) :
    weylQ * Matrix.diagonal z = Matrix.diagonal ![z 1, z 0, z 2] * weylQ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [weylQ, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Step 2, conjugation step: if `w g₁ w⁻¹ = g₂` and `w` normalizes `K` (for instance the
`d`-torsion of the torus), then `w ⟨g₁, K⟩ w⁻¹ = ⟨g₂, K⟩`. -/
theorem closure_sup_map_conj {G : Type*} [Group G] (K : Subgroup G) (w g₁ g₂ : G)
    (hK : K.map (MulAut.conj w).toMonoidHom = K) (hg : w * g₁ * w⁻¹ = g₂) :
    (Subgroup.closure {g₁} ⊔ K).map (MulAut.conj w).toMonoidHom =
      Subgroup.closure {g₂} ⊔ K := by
  rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton, hK]
  simp [hg]

/-! ### Lemma C.1: the averaging identity behind the parity theorem -/

theorem norm_add_sq_eq (x y : ℂ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (star x * y).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Lemma C.1, core identity: write `tr(h^r) = a(h) + λ(h) t(h)` with `|a| = |λ| = 1`,
`t` real and `t² = 1 + s` (`s = tr_{SO(3)}(h̄^r)`). If the Schur pairing
`(1/|H|) Σ conj(a) λ t` is an integer `n`, then
`T_r = (1/|H|) Σ |tr(h^r)|² = 2 + γ_r + 2n` with `γ_r = (1/|H|) Σ s`. -/
theorem adams_parity_identity {ι : Type*} [Fintype ι] [Nonempty ι] (a lam : ι → ℂ)
    (t s : ι → ℝ) (ha : ∀ h, ‖a h‖ = 1) (hlam : ∀ h, ‖lam h‖ = 1)
    (hts : ∀ h, t h ^ 2 = 1 + s h) (n : ℤ)
    (hc : (∑ h, star (a h) * (lam h * t h)).re = Fintype.card ι * n) :
    (∑ h, ‖a h + lam h * t h‖ ^ 2) / Fintype.card ι =
      2 + (∑ h, s h) / Fintype.card ι + 2 * n := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ h, ‖a h + lam h * t h‖ ^ 2 =
      2 + s h + 2 * (star (a h) * (lam h * t h)).re := by
    intro h
    rw [norm_add_sq_eq, ha, norm_mul, hlam, Complex.norm_real, Real.norm_eq_abs, one_mul,
      sq_abs, hts]
    ring
  rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.re_sum, hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Lemma C.1, parity: under the hypotheses above, if `γ_r` is an integer `g`, then `T_r` is an
integer congruent to `g` modulo `2`. -/
theorem adams_parity {ι : Type*} [Fintype ι] [Nonempty ι] (a lam : ι → ℂ) (t s : ι → ℝ)
    (ha : ∀ h, ‖a h‖ = 1) (hlam : ∀ h, ‖lam h‖ = 1) (hts : ∀ h, t h ^ 2 = 1 + s h) (n g : ℤ)
    (hc : (∑ h, star (a h) * (lam h * t h)).re = Fintype.card ι * n)
    (hg : (∑ h, s h) / Fintype.card ι = g) :
    ∃ T : ℤ, (∑ h, ‖a h + lam h * t h‖ ^ 2) / Fintype.card ι = T ∧ T ≡ g [ZMOD 2] := by
  refine ⟨2 + g + 2 * n, ?_, ?_⟩
  · rw [adams_parity_identity a lam t s ha hlam hts n hc, hg]
    push_cast
    ring
  · rw [Int.modEq_iff_dvd]
    exact ⟨-1 - n, by ring⟩

/-! ### Classes C/D: trace-zero elements of the maximal torus -/

theorem not_two_mul_add_eq_zero {x w : ℂ} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (h : 2 * x + w = 0) :
    False := by
  have hw' : w = -(2 * x) := by linear_combination h
  rw [hw', norm_neg, norm_mul, hx] at hw
  norm_num at hw

/-- A diagonal element `diag(z₀, z₁, z₂)` of the maximal torus of `SU(3)` with trace zero has
pairwise distinct cube roots of unity as entries; in particular at most six elements of the
torus have trace zero. -/
theorem torus_trace_zero (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hprod : z 0 * z 1 * z 2 = 1)
    (htr : z 0 + z 1 + z 2 = 0) : (∀ i, z i ^ 3 = 1) ∧ Function.Injective z := by
  have hconj : ∀ i, z i * star (z i) = 1 := by
    intro i
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]
    norm_num
  have hc : star (z 0) + star (z 1) + star (z 2) = 0 := by
    rw [← star_add, ← star_add, htr, star_zero]
  have he2 : z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = 0 := by
    linear_combination (-(z 1 * z 2)) * hconj 0 + (-(z 0 * z 2)) * hconj 1 +
      (-(z 0 * z 1)) * hconj 2 + (z 0 * z 1 * z 2) * hc
  have c0 : z 0 ^ 3 = 1 := by linear_combination (z 0 ^ 2) * htr - z 0 * he2 + hprod
  have c1 : z 1 ^ 3 = 1 := by linear_combination (z 1 ^ 2) * htr - z 1 * he2 + hprod
  have c2 : z 2 ^ 3 = 1 := by linear_combination (z 2 ^ 2) * htr - z 2 * he2 + hprod
  have d01 : z 0 ≠ z 1 := fun h =>
    not_two_mul_add_eq_zero (hz 0) (hz 2) (by linear_combination htr + h)
  have d02 : z 0 ≠ z 2 := fun h =>
    not_two_mul_add_eq_zero (hz 0) (hz 1) (by linear_combination htr + h)
  have d12 : z 1 ≠ z 2 := fun h =>
    not_two_mul_add_eq_zero (hz 1) (hz 0) (by linear_combination htr + h)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact c0
    · exact c1
    · exact c2
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Classes C and D never share an order and a trace-zero count: Class C has
`Z₀ ≥ 2|H|/3`, Class D has `Z₀ ≤ |H|/3 + 6`, and irreducible Class D groups have `|H| ≥ 24`. -/
theorem classC_classD_disjoint (n Z : ℕ) (h24 : 24 ≤ n) (hC : 2 * n ≤ 3 * Z)
    (hD : 3 * Z ≤ n + 18) : False := by
  omega

end LauretLinowitzIsospectral
