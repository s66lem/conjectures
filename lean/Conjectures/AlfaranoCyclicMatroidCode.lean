import Mathlib

/-!
# A cyclic matroid that is not the matroid of a cyclic code

G. N. Alfarano, K. Khathuria and S. Tinani, *On cyclic matroids and their applications*,
Bull. Inst. Combin. Appl. 104 (2025) 114–152 (arXiv:2107.14214), ask:

* Problem 4.8: is every representable cyclic `k`-matroid on `n` elements the matroid of an
  `[n, k]` cyclic code over some finite field?
* Problem 4.11: is every representable cyclic `k`-matroid the matroid of the Frobenius
  conjugates `α, α^q, …, α^{q^{n-1}}` of an `(n - k)`-normal element `α ∈ 𝔽_{q^n}`?

Both answers are negative. The rank-3 matroid `C₃(9)` on `ℤ/9` whose dependent triples are
`{j, j+1, j+3}` is cyclic and representable over `𝔽₅`, but it is the matroid of no cyclic code
over any field (`C3_9_not_cyclicCode`). Parallel-class inflation gives such a matroid on
`ℤ/9k` for every `k ≥ 1` (`infinite_family_not_cyclicCode`).

A matroid on `Fin n` is recorded by its family of independent sets.
-/

namespace AlfaranoCyclicMatroidCode

open Module

section General

open Fin.NatCast

variable {F : Type*} [Field F]

variable (F) in
/-- The linear matroid of a family of vectors: `S` is independent iff `v ∘ (↑)` is linearly
independent on `S`. -/
def linearMatroid {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ} (v : Fin n → V) :
    Set (Finset (Fin n)) :=
  {S | LinearIndependent F (v ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n))}

theorem mem_linearMatroid {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ} (v : Fin n → V)
    (S : Finset (Fin n)) : S ∈ linearMatroid F v ↔ LinearIndepOn F v (S : Set (Fin n)) :=
  Iff.rfl

/-- A linear code `C ≤ F^n` is cyclic if it is closed under the cyclic shift
`(c₀, …, c_{n-1}) ↦ (c_{n-1}, c₀, …, c_{n-2})`. -/
def IsCyclicCode {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, (fun j => c ((finRotate n).symm j)) ∈ C

/-- Column `j` of a generator matrix of `C`, as the coordinate functional `c ↦ c j` on `C`
(see `codeMatroid_eq_columns`). -/
def codeCol {n : ℕ} (C : Submodule F (Fin n → F)) (j : Fin n) : Dual F C :=
  (LinearMap.proj j : (Fin n → F) →ₗ[F] F) ∘ₗ C.subtype

/-- The matroid `M_C` of a linear code: the column matroid of a generator matrix. -/
def codeMatroid {n : ℕ} (C : Submodule F (Fin n → F)) : Set (Finset (Fin n)) :=
  linearMatroid F (codeCol C)

/-- `codeMatroid C` is the column matroid of the generator matrix whose rows are a basis of
`C`. -/
theorem codeMatroid_eq_columns {n k : ℕ} (C : Submodule F (Fin n → F)) (b : Basis (Fin k) F C) :
    codeMatroid C = linearMatroid F (fun j : Fin n => fun i : Fin k => (b i : Fin n → F) j) := by
  ext S
  let e : Dual F C ≃ₗ[F] (Fin k → F) := (b.constr F).symm
  have key : ∀ j, e (codeCol C j) = fun i => (b i : Fin n → F) j := fun j => by
    funext i; rfl
  constructor
  · intro h
    show LinearIndependent F
      ((fun j : Fin n => fun i : Fin k => (b i : Fin n → F) j) ∘
        (Subtype.val : ↥(S : Set (Fin n)) → Fin n))
    have hfun : (fun j : Fin n => fun i : Fin k => (b i : Fin n → F) j) ∘
        (Subtype.val : ↥(S : Set (Fin n)) → Fin n) = e.toLinearMap ∘ codeCol C ∘ Subtype.val :=
      funext fun x => (key x).symm
    rw [hfun]
    exact h.map' e.toLinearMap e.ker
  · intro h
    show LinearIndependent F (codeCol C ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n))
    have hfun : codeCol C ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n) = e.symm.toLinearMap ∘
        (fun j : Fin n => fun i : Fin k => (b i : Fin n → F) j) ∘ Subtype.val :=
      funext fun x => (e.symm_apply_apply (codeCol C x)).symm.trans (congrArg e.symm (key x))
    rw [hfun]
    exact h.map' e.symm.toLinearMap e.symm.ker

/-- A matroid on `Fin n` is cyclic if `j ↦ j + 1` is an automorphism. -/
def IsCyclicMatroid {n : ℕ} (M : Set (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), S ∈ M ↔ S.map (finRotate n).toEmbedding ∈ M

/-- The matroid `M` has rank `k`. -/
def HasRank {n : ℕ} (M : Set (Finset (Fin n))) (k : ℕ) : Prop :=
  (∃ S ∈ M, S.card = k) ∧ ∀ S ∈ M, S.card ≤ k

variable (F) in
/-- `M` is the matroid of `n` vectors in `F^k`. -/
def IsRepresentable {n : ℕ} (k : ℕ) (M : Set (Finset (Fin n))) : Prop :=
  ∃ v : Fin n → Fin k → F, linearMatroid F v = M

theorem linearMatroid_mono {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ} {v : Fin n → V}
    {S T : Finset (Fin n)} (h : S ⊆ T) (hT : T ∈ linearMatroid F v) : S ∈ linearMatroid F v :=
  (mem_linearMatroid _ _).mpr (((mem_linearMatroid _ _).mp hT).mono (Finset.coe_subset.mpr h))

theorem li_pair {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ} (v : Fin n → V) {x y : Fin n}
    (hxy : x ≠ y) :
    ({x, y} : Finset (Fin n)) ∈ linearMatroid F v ↔ LinearIndependent F ![v x, v y] := by
  rw [mem_linearMatroid, Finset.coe_pair, LinearIndepOn.pair_iff _ hxy,
    LinearIndependent.pair_iff]

theorem li_triple {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ} (v : Fin n → V)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin n)) ∈ linearMatroid F v ↔ LinearIndependent F ![v x, v y, v z] := by
  let S : Finset (Fin n) := {x, y, z}
  let f : Fin 3 → (S : Set (Fin n)) :=
    ![⟨x, by simp [S]⟩, ⟨y, by simp [S]⟩, ⟨z, by simp [S]⟩]
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => ?_, fun ⟨t, ht⟩ => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; simp [f, Subtype.ext_iff] at h; simp_all)
    · simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  show LinearIndependent F (v ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n)) ↔ _
  rw [← linearIndependent_equiv (Equiv.ofBijective f hf)]
  have hcomp : (v ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n)) ∘ (Equiv.ofBijective f hf) =
      ![v x, v y, v z] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]

/-- The `3 × 3` determinant with rows `u, v, w`. -/
def det3 (u v w : Fin 3 → F) : F :=
  u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 -
    u 2 * v 1 * w 0

theorem li3_iff (u v w : Fin 3 → F) : LinearIndependent F ![u, v, w] ↔ det3 u v w ≠ 0 := by
  have h := ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![u, v, w])).trans
    (Matrix.isUnit_iff_isUnit_det _)).trans isUnit_iff_ne_zero
  rw [Matrix.det_fin_three] at h
  exact h

/-! ### Shifts -/

theorem finRotate_pow_apply {n : ℕ} [NeZero n] (m : ℕ) (i : Fin n) :
    ((finRotate n) ^ m) i = i + m := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

theorem finRotate_apply' {n : ℕ} [NeZero n] (i : Fin n) : finRotate n i = i + 1 := by
  simp

theorem finRotate_val {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n i : ℕ) = ((i : ℕ) + 1) % n := by
  rw [finRotate_apply', Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A finite-dimensional subspace invariant under a bijective linear map is invariant under its
inverse. -/
theorem invariant_of_inverse {n : ℕ} (C : Submodule F (Fin n → F))
    (T T' : (Fin n → F) →ₗ[F] (Fin n → F)) (hT'T : ∀ x, T' (T x) = x)
    (hT : ∀ c ∈ C, T c ∈ C) : ∀ c ∈ C, T' c ∈ C := by
  intro c hc
  have hinj : Function.Injective (T.restrict hT) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun w : C => T' (w : Fin n → F)) hxy
    simpa [LinearMap.restrict_apply, hT'T] using this
  obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨c, hc⟩
  have hd' : T d = c := by simpa [LinearMap.restrict_apply] using congrArg Subtype.val hd
  rw [← hd', hT'T]
  exact d.2

/-- The left shift `c ↦ (c₁, …, c_{n-1}, c₀)`. -/
abbrev lshift (F : Type*) [Field F] (n : ℕ) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  LinearMap.funLeft F F (finRotate n)

/-- The right shift `c ↦ (c_{n-1}, c₀, …, c_{n-2})`. -/
abbrev rshift (F : Type*) [Field F] (n : ℕ) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  LinearMap.funLeft F F (finRotate n).symm

theorem rshift_lshift {n : ℕ} (x : Fin n → F) : rshift F n (lshift F n x) = x := by
  funext j
  simp only [LinearMap.funLeft_apply, Equiv.apply_symm_apply]

theorem lshift_rshift {n : ℕ} (x : Fin n → F) : lshift F n (rshift F n x) = x := by
  funext j
  simp only [LinearMap.funLeft_apply, Equiv.symm_apply_apply]

/-! ### Cyclic codes and linear orbits -/

/-- **Cyclic code ⇒ linear orbit.** The generator-matrix columns `g_j` of a cyclic code satisfy
`g_m = B^m g_0` (indices mod `n`) for an endomorphism `B` of `C*` with `B^n = 1`. -/
theorem cyclicCode_orbit {n : ℕ} [NeZero n] (C : Submodule F (Fin n → F)) (hC : IsCyclicCode C) :
    ∃ B : Module.End F (Dual F C), B ^ n = 1 ∧
      (∀ m : ℕ, (B ^ m) (codeCol C 0) = codeCol C (m : Fin n)) ∧
      ∀ j : Fin n, codeCol C j = (B ^ (j : ℕ)) (codeCol C 0) := by
  have hL0 : ∀ c ∈ C, lshift F n c ∈ C :=
    invariant_of_inverse C (rshift F n) (lshift F n) lshift_rshift hC
  let L : Module.End F C := (lshift F n).restrict hL0
  have hLm : ∀ (m : ℕ) (c : C) (j : Fin n),
      ((L ^ m) c : Fin n → F) j = (c : Fin n → F) (j + m) := by
    intro m
    induction m with
    | zero => intro c j; simp
    | succ m ih =>
      intro c j
      rw [pow_succ', Module.End.mul_apply]
      show ((L ^ m) c : Fin n → F) (finRotate n j) = _
      rw [ih, finRotate_apply', Nat.cast_succ, add_assoc, add_comm (1 : Fin n)]
  let B : Module.End F (Dual F C) := L.dualMap
  have hBm : ∀ (m : ℕ) (φ : Dual F C) (c : C), ((B ^ m) φ) c = φ ((L ^ m) c) := by
    intro m
    induction m with
    | zero => intro φ c; simp
    | succ m ih =>
      intro φ c
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      rfl
  have horb : ∀ m : ℕ, (B ^ m) (codeCol C 0) = codeCol C (m : Fin n) := by
    intro m
    refine LinearMap.ext fun c => ?_
    rw [hBm]
    show ((L ^ m) c : Fin n → F) 0 = (c : Fin n → F) (m : Fin n)
    rw [hLm, zero_add]
  refine ⟨B, ?_, horb, fun j => ?_⟩
  · refine LinearMap.ext fun φ => LinearMap.ext fun c => ?_
    rw [hBm, Module.End.one_apply]
    congr 1
    apply Subtype.ext
    funext j
    rw [hLm, Fin.natCast_self, add_zero]
  · rw [horb, Fin.cast_val_eq_self]

/-- **Linear orbit ⇒ cyclic code.** If `B^n g = g`, the matroid of `g, Bg, …, B^{n-1} g` is the
matroid of the cyclic code `{(φ(B^j g))_j : φ ∈ V*}`. -/
theorem orbit_isCodeMatroid {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module F V]
    (B : Module.End F V) (g : V) (hB : (B ^ n) g = g) :
    ∃ C : Submodule F (Fin n → F), IsCyclicCode C ∧
      codeMatroid C = linearMatroid F (fun j : Fin n => (B ^ (j : ℕ)) g) := by
  let v : Fin n → V := fun j => (B ^ (j : ℕ)) g
  let Φ : Dual F V →ₗ[F] (Fin n → F) := LinearMap.pi fun j => Dual.eval F V (v j)
  have hpow : ∀ q : ℕ, (B ^ (n * q)) g = g := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Module.End.mul_apply, hB, ih]
  have hv : ∀ m : ℕ, v (m : Fin n) = (B ^ m) g := by
    intro m
    show (B ^ ((m : Fin n) : ℕ)) g = _
    rw [Fin.val_natCast]
    calc (B ^ (m % n)) g = (B ^ (m % n)) ((B ^ (n * (m / n))) g) := by rw [hpow]
      _ = (B ^ m) g := by rw [← Module.End.mul_apply, ← pow_add, Nat.mod_add_div]
  have hrot : ∀ j : Fin n, v (finRotate n j) = B (v j) := by
    intro j
    have : finRotate n j = (((j : ℕ) + 1 : ℕ) : Fin n) := by rw [finRotate_apply']; simp
    rw [this, hv, pow_succ', Module.End.mul_apply]
  have hL : ∀ c ∈ LinearMap.range Φ, lshift F n c ∈ LinearMap.range Φ := by
    rintro _ ⟨φ, rfl⟩
    refine ⟨φ ∘ₗ B, ?_⟩
    funext j
    show φ (B (v j)) = φ (v (finRotate n j))
    rw [hrot]
  refine ⟨LinearMap.range Φ, fun c hc =>
    invariant_of_inverse _ (lshift F n) (rshift F n) rshift_lshift hL c hc, ?_⟩
  ext S
  let Ψ : Dual F V →ₗ[F] LinearMap.range Φ := Φ.rangeRestrict
  have hker : LinearMap.ker Ψ.dualMap = ⊥ := LinearMap.ker_eq_bot.mpr
    (LinearMap.dualMap_injective_of_surjective (LinearMap.surjective_rangeRestrict Φ))
  have hcol : ∀ j, Ψ.dualMap (codeCol (LinearMap.range Φ) j) = Dual.eval F V (v j) :=
    fun j => LinearMap.ext fun φ => rfl
  show LinearIndependent F (codeCol (LinearMap.range Φ) ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n)) ↔
    LinearIndependent F (v ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n))
  rw [← LinearMap.linearIndependent_iff Ψ.dualMap hker,
    ← LinearMap.linearIndependent_iff (Dual.eval F V) (Module.eval_ker F V)]
  simp only [Function.comp_def, hcol]

/-! ### The algebraic core -/

/-- One multiplication by `x` modulo `x³ + a x + b`, on coefficient triples `(c₀, c₁, c₂)`. -/
def step (a b : F) (c : F × F × F) : F × F × F := (-b * c.2.2, c.1 - a * c.2.2, c.2.1)

/-- Coefficients of `x^m` modulo `x³ + a x + b`. -/
def coef (a b : F) : ℕ → F × F × F
  | 0 => (1, 0, 0)
  | m + 1 => step a b (coef a b m)

/-- If `g, Bg, B²g` and `g, Bg, B⁴g` are independent, `g, Bg, B³g` are dependent, and `B⁹g` is a
multiple of `g`, we reach a contradiction. With `B³g = -b g - a Bg`, the conditions on `x⁹` modulo
`x³ + a x + b` give `a⁴ - 3ab² = 0` and `-3a²b = 0`, hence `a⁸ = 0`, so `B⁴g = -b Bg`. -/
theorem core {V : Type*} [AddCommGroup V] [Module F V] (B : Module.End F V) (g : V) (c : F)
    (h9 : (B ^ 9) g = c • g)
    (i012 : LinearIndependent F ![g, B g, (B ^ 2) g])
    (d013 : ¬ LinearIndependent F ![g, B g, (B ^ 3) g])
    (i014 : LinearIndependent F ![g, B g, (B ^ 4) g]) : False := by
  have hB2 : B (B g) = (B ^ 2) g := by rw [pow_two, Module.End.mul_apply]
  have hB3 : B ((B ^ 2) g) = (B ^ 3) g := by rw [pow_succ' B 2, Module.End.mul_apply]
  obtain ⟨a, b, h3⟩ : ∃ a b : F, (B ^ 3) g = -b • g - a • B g := by
    rw [Fintype.linearIndependent_iff] at d013
    push Not at d013
    obtain ⟨w, hw, i, hi⟩ := d013
    rw [Fin.sum_univ_three] at hw
    change w 0 • g + w 1 • B g + w 2 • (B ^ 3) g = 0 at hw
    have hw2 : w 2 ≠ 0 := by
      intro h2
      rw [h2, zero_smul, add_zero] at hw
      have h0 := Fintype.linearIndependent_iff.mp i012 ![w 0, w 1, 0] (by
        rw [Fin.sum_univ_three]
        change w 0 • g + w 1 • B g + (0 : F) • (B ^ 2) g = 0
        rw [zero_smul, add_zero, hw])
      fin_cases i
      · exact hi (h0 0)
      · exact hi (h0 1)
      · exact hi h2
    refine ⟨w 1 * (w 2)⁻¹, w 0 * (w 2)⁻¹, ?_⟩
    have hw' : w 2 • (B ^ 3) g = -(w 0 • g) - w 1 • B g := by
      rw [← sub_eq_zero, ← hw]; abel
    calc (B ^ 3) g = (w 2)⁻¹ • (w 2 • (B ^ 3) g) := by
          rw [smul_smul, inv_mul_cancel₀ hw2, one_smul]
      _ = _ := by rw [hw']; module
  have key : ∀ m : ℕ, (B ^ m) g =
      (coef a b m).1 • g + (coef a b m).2.1 • B g + (coef a b m).2.2 • (B ^ 2) g := by
    intro m
    induction m with
    | zero => simp [coef]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [map_add, map_smul, hB2, hB3, h3, coef, step]
      module
  have c9 : coef a b 9 = (a ^ 3 * b - b ^ 3, a ^ 4 - 3 * a * b ^ 2, -3 * a ^ 2 * b) := by
    simp only [coef, step, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have c4 : coef a b 4 = (0, -b, -a) := by
    simp only [coef, step, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have e9 := key 9
  simp only [c9, h9] at e9
  have hz := Fintype.linearIndependent_iff.mp i012
    ![a ^ 3 * b - b ^ 3 - c, a ^ 4 - 3 * a * b ^ 2, -3 * a ^ 2 * b] (by
      rw [Fin.sum_univ_three]
      change (a ^ 3 * b - b ^ 3 - c) • g + (a ^ 4 - 3 * a * b ^ 2) • B g +
        (-3 * a ^ 2 * b) • (B ^ 2) g = 0
      rw [sub_smul, e9]; abel)
  have hc1 : a ^ 4 - 3 * a * b ^ 2 = 0 := hz 1
  have hc2 : -3 * a ^ 2 * b = 0 := hz 2
  have ha8 : a ^ 8 = 0 := by linear_combination (a ^ 4 + 3 * a * b ^ 2) * hc1 - 3 * b ^ 3 * hc2
  have ha : a = 0 := (pow_eq_zero_iff (by norm_num : (8 : ℕ) ≠ 0)).mp ha8
  have e4 := key 4
  rw [c4] at e4
  simp only [ha, neg_zero] at e4
  have h1 := Fintype.linearIndependent_iff.mp i014 ![0, b, 1] (by
    rw [Fin.sum_univ_three]
    change (0 : F) • g + b • B g + (1 : F) • (B ^ 4) g = 0
    rw [e4]; module)
  simpa using h1 2

/-- The four matroid facts used by `core`, read off the generator-matrix columns of a cyclic
code. -/
theorem not_code_of_facts {n : ℕ} [NeZero n] (C : Submodule F (Fin n → F)) (hC : IsCyclicCode C)
    (i012 : LinearIndependent F
      ![codeCol C ((0 : ℕ) : Fin n), codeCol C ((1 : ℕ) : Fin n), codeCol C ((2 : ℕ) : Fin n)])
    (d013 : ¬ LinearIndependent F
      ![codeCol C ((0 : ℕ) : Fin n), codeCol C ((1 : ℕ) : Fin n), codeCol C ((3 : ℕ) : Fin n)])
    (i014 : LinearIndependent F
      ![codeCol C ((0 : ℕ) : Fin n), codeCol C ((1 : ℕ) : Fin n), codeCol C ((4 : ℕ) : Fin n)])
    (h9 : ∃ c : F, codeCol C ((9 : ℕ) : Fin n) = c • codeCol C ((0 : ℕ) : Fin n)) : False := by
  obtain ⟨B, -, hB, -⟩ := cyclicCode_orbit C hC
  obtain ⟨c, hc⟩ := h9
  have e : ∀ m : ℕ, codeCol C (m : Fin n) = (B ^ m) (codeCol C 0) := fun m => (hB m).symm
  rw [e 0, e 1, e 2, pow_zero, pow_one, Module.End.one_apply] at i012
  rw [e 0, e 1, e 3, pow_zero, pow_one, Module.End.one_apply] at d013
  rw [e 0, e 1, e 4, pow_zero, pow_one, Module.End.one_apply] at i014
  rw [e 9, e 0, pow_zero, Module.End.one_apply] at hc
  exact core B (codeCol C 0) c hc i012 d013 i014

end General

/-! ### The matroid `C₃(9)` -/

/-- Independent sets of `C₃(9)`: at most three points, containing no line `{j, j+1, j+3}`. -/
def c39Indep (S : Finset (Fin 9)) : Prop :=
  S.card ≤ 3 ∧ ∀ j : Fin 9, ¬ ({j, j + 1, j + 3} ⊆ S)

instance : DecidablePred c39Indep := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The rank-3 cyclic matroid `C₃(9)` on `ℤ/9`. -/
def C39 : Set (Finset (Fin 9)) := {S | c39Indep S}

/-- The dependent triples of `C₃(9)` are exactly the nine lines `{j, j+1, j+3}`. -/
theorem C39_dependent_triples :
    ∀ S : Finset (Fin 9), S.card = 3 → (¬ c39Indep S ↔ ∃ j : Fin 9, S = {j, j + 1, j + 3}) := by
  decide +kernel

theorem C3_9_isCyclic : IsCyclicMatroid C39 := by
  intro S
  show c39Indep S ↔ c39Indep (S.map (finRotate 9).toEmbedding)
  revert S
  decide +kernel

theorem C3_9_hasRank : HasRank C39 3 :=
  ⟨⟨{0, 1, 2}, by show c39Indep _; decide, by decide⟩, fun _ h => h.1⟩

theorem c39Indep_mono {S T : Finset (Fin 9)} (h : S ⊆ T) (hT : c39Indep T) : c39Indep S :=
  ⟨(Finset.card_le_card h).trans hT.1, fun j hj => hT.2 j (hj.trans h)⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The `𝔽₅` representation of `C₃(9)`. -/
def rep5 : Fin 9 → Fin 3 → ZMod 5 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 2], ![1, 1, 1], ![1, 3, 4],
    ![1, 4, 2], ![1, 0, 2]]

theorem rep5_triples : ∀ x y z : Fin 9, x ≠ y → x ≠ z → y ≠ z →
    (det3 (rep5 x) (rep5 y) (rep5 z) ≠ 0 ↔ c39Indep {x, y, z}) := by
  decide +kernel

theorem exists_triple (S : Finset (Fin 9)) (hS : S.card ≤ 2) :
    ∃ x y z : Fin 9, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S ⊆ {x, y, z} ∧ c39Indep {x, y, z} := by
  rcases Nat.lt_or_ge S.card 1 with h0 | h1
  · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h0
    subst h0
    exact ⟨0, 1, 2, by decide, by decide, by decide, Finset.empty_subset _, by decide⟩
  rcases Nat.lt_or_ge S.card 2 with h1' | h2
  · obtain ⟨a, rfl⟩ := (Finset.card_eq_one (s := S)).mp (by omega)
    have hall : ∀ a : Fin 9, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 ∧
        c39Indep {a, a + 1, a + 2} := by decide +kernel
    obtain ⟨p1, p2, p3, p4⟩ := hall a
    exact ⟨a, a + 1, a + 2, p1, p2, p3, by simp, p4⟩
  · obtain ⟨a, b, hab, rfl⟩ := (Finset.card_eq_two (s := S)).mp (by omega)
    have hall : ∀ a b : Fin 9, a ≠ b → ∃ z, a ≠ z ∧ b ≠ z ∧ c39Indep {a, b, z} := by
      decide +kernel
    obtain ⟨z, haz, hbz, hz⟩ := hall a b hab
    exact ⟨a, b, z, hab, haz, hbz, by intro t ht; simp at ht ⊢; tauto, hz⟩

/-- `C₃(9)` is exactly the linear matroid of the nine vectors `rep5` over `𝔽₅`. -/
theorem C3_9_representable_F5 : linearMatroid (ZMod 5) rep5 = C39 := by
  ext S
  show S ∈ linearMatroid (ZMod 5) rep5 ↔ c39Indep S
  rcases le_or_gt S.card 2 with h | h
  · obtain ⟨x, y, z, hxy, hxz, hyz, hsub, hT⟩ := exists_triple S h
    have hli : ({x, y, z} : Finset (Fin 9)) ∈ linearMatroid (ZMod 5) rep5 :=
      (li_triple rep5 hxy hxz hyz).mpr ((li3_iff _ _ _).mpr ((rep5_triples x y z hxy hxz hyz).mpr hT))
    exact ⟨fun _ => c39Indep_mono hsub hT, fun _ => linearMatroid_mono hsub hli⟩
  rcases (show S.card = 3 ∨ 4 ≤ S.card by omega) with h3 | h4
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
    rw [li_triple rep5 hxy hxz hyz, li3_iff, rep5_triples x y z hxy hxz hyz]
  · refine ⟨fun hli => ?_, fun hS => absurd hS.1 (by omega)⟩
    have hc := LinearIndependent.cardinalMk_le_finrank (show LinearIndependent (ZMod 5)
      (rep5 ∘ (Subtype.val : ↥(S : Set (Fin 9)) → Fin 9)) from hli)
    simp at hc
    omega

theorem C3_9_isRepresentable : IsRepresentable (ZMod 5) 3 C39 := ⟨rep5, C3_9_representable_F5⟩

open Fin.NatCast in
/-- **Main theorem.** `C₃(9)` is not the matroid of any cyclic code over any field. -/
theorem C3_9_not_cyclicCode (F : Type*) [Field F] (C : Submodule F (Fin 9 → F))
    (hC : IsCyclicCode C) : codeMatroid C ≠ C39 := by
  intro hM
  have mem : ∀ S, S ∈ codeMatroid C ↔ c39Indep S := fun S => by rw [hM]; exact Iff.rfl
  refine not_code_of_facts C hC ?_ ?_ ?_ ?_
  · exact (li_triple _ (by decide) (by decide) (by decide)).mp ((mem _).mpr (by decide))
  · exact fun h => absurd
      ((mem _).mp ((li_triple (codeCol C) (by decide) (by decide) (by decide)).mpr h)) (by decide)
  · exact (li_triple _ (by decide) (by decide) (by decide)).mp ((mem _).mpr (by decide))
  · exact ⟨1, by rw [one_smul]; exact congrArg _ (by decide)⟩

/-! ### Problems 4.8 and 4.11 -/

/-- Problem 4.8 of Alfarano–Khathuria–Tinani, as a statement. -/
def Problem_4_8 : Prop :=
  ∀ (n k : ℕ) (M : Set (Finset (Fin n))), IsCyclicMatroid M → HasRank M k →
    (∃ (K : Type) (_ : Field K) (_ : Fintype K), IsRepresentable K k M) →
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (C : Submodule K (Fin n → K)),
      IsCyclicCode C ∧ finrank K C = k ∧ codeMatroid C = M

theorem problem_4_8_false : ¬ Problem_4_8 := by
  intro h
  obtain ⟨K, _, _, C, hC, -, hM⟩ :=
    h 9 3 C39 C3_9_isCyclic C3_9_hasRank ⟨ZMod 5, inferInstance, inferInstance, C3_9_isRepresentable⟩
  exact C3_9_not_cyclicCode K C hC hM

/-- The matroid of the conjugates `α, α^q, …, α^{q^{n-1}}` over `K`, where `q = |K|`. -/
def conjMatroid (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] (n : ℕ) (α : L) :
    Set (Finset (Fin n)) :=
  linearMatroid K (fun i : Fin n => α ^ (Fintype.card K ^ (i : ℕ)))

/-- Every conjugate matroid over `𝔽_{q^n} / 𝔽_q` is the matroid of a cyclic code over `𝔽_q`. -/
theorem conjMatroid_isCodeMatroid (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] {n : ℕ} [NeZero n] (hn : finrank K L = n) (α : L) :
    ∃ C : Submodule K (Fin n → K), IsCyclicCode C ∧ codeMatroid C = conjMatroid K L n α := by
  let σ : Module.End K L := (FiniteField.frobeniusAlgHom K L).toLinearMap
  have hσ : ∀ m : ℕ, (σ ^ m) α = α ^ (Fintype.card K ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      show (α ^ (Fintype.card K ^ m)) ^ Fintype.card K = _
      rw [← pow_mul, ← pow_succ]
  have hn' : (σ ^ n) α = α := by
    rw [hσ, ← hn, ← Module.card_eq_pow_finrank, FiniteField.pow_card]
  obtain ⟨C, hC, hM⟩ := orbit_isCodeMatroid σ α hn'
  refine ⟨C, hC, ?_⟩
  rw [hM]
  unfold conjMatroid
  congr 1
  funext i
  exact hσ i

/-- Problem 4.11 of Alfarano–Khathuria–Tinani, as a statement: the `(n - k)`-normal element
`α ∈ 𝔽_{q^n}` has conjugates spanning a `k`-dimensional `𝔽_q`-space. -/
def Problem_4_11 : Prop :=
  ∀ (n k : ℕ) (M : Set (Finset (Fin n))), IsCyclicMatroid M → HasRank M k →
    (∃ (K : Type) (_ : Field K) (_ : Fintype K), IsRepresentable K k M) →
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Field L) (_ : Fintype L)
      (_ : Algebra K L), finrank K L = n ∧ ∃ α : L,
        finrank K (Submodule.span K (Set.range fun i : Fin n => α ^ (Fintype.card K ^ (i : ℕ)))) =
          k ∧ conjMatroid K L n α = M

theorem problem_4_11_false : ¬ Problem_4_11 := by
  intro h
  obtain ⟨K, L, _, _, _, _, _, hn, α, -, hM⟩ :=
    h 9 3 C39 C3_9_isCyclic C3_9_hasRank ⟨ZMod 5, inferInstance, inferInstance, C3_9_isRepresentable⟩
  obtain ⟨C, hC, hCM⟩ := conjMatroid_isCodeMatroid K L hn α
  exact C3_9_not_cyclicCode K C hC (hCM.trans hM)

/-! ### Parallel inflation on `ℤ/9k` -/

/-- Reduction `ℤ/9k → ℤ/9`. -/
def mod9 {k : ℕ} (j : Fin (9 * k)) : Fin 9 := ⟨j % 9, Nat.mod_lt _ (by norm_num)⟩

/-- Parallel inflation of a matroid on `ℤ/9` to `ℤ/9k`: `j` becomes a copy of `j mod 9`. -/
def inflate (k : ℕ) (M : Set (Finset (Fin 9))) : Set (Finset (Fin (9 * k))) :=
  {S | Set.InjOn mod9 (S : Set (Fin (9 * k))) ∧ S.image mod9 ∈ M}

section Inflate

open Fin.NatCast

variable {k : ℕ} [NeZero (9 * k)]

theorem mod9_finRotate (j : Fin (9 * k)) : mod9 (finRotate (9 * k) j) = finRotate 9 (mod9 j) := by
  apply Fin.ext
  show (finRotate (9 * k) j : ℕ) % 9 = (finRotate 9 (mod9 j) : ℕ)
  rw [finRotate_val, finRotate_val]
  show ((j : ℕ) + 1) % (9 * k) % 9 = ((j : ℕ) % 9 + 1) % 9
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 9 k), Nat.mod_add_mod]

theorem mod9_cast (m : ℕ) : mod9 (m : Fin (9 * k)) = (m : Fin 9) := by
  apply Fin.ext
  show ((m : Fin (9 * k)) : ℕ) % 9 = _
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 9 k)]

theorem cast_ne_of_mod9 {a b : ℕ} (h : (a : Fin 9) ≠ b) : (a : Fin (9 * k)) ≠ b :=
  fun e => h (by rw [← mod9_cast (k := k), e, mod9_cast])

theorem inflate_triple {x y z : ℕ} (hxy : (x : Fin 9) ≠ y) (hxz : (x : Fin 9) ≠ z)
    (hyz : (y : Fin 9) ≠ z) :
    ({(x : Fin (9 * k)), (y : Fin (9 * k)), (z : Fin (9 * k))} : Finset (Fin (9 * k))) ∈
      inflate k C39 ↔ c39Indep {(x : Fin 9), (y : Fin 9), (z : Fin 9)} := by
  have himg : ({(x : Fin (9 * k)), (y : Fin (9 * k)), (z : Fin (9 * k))} :
      Finset (Fin (9 * k))).image mod9 = {(x : Fin 9), (y : Fin 9), (z : Fin 9)} := by
    simp [Finset.image_insert, mod9_cast]
  have hinj : Set.InjOn mod9 (({(x : Fin (9 * k)), (y : Fin (9 * k)), (z : Fin (9 * k))} :
      Finset (Fin (9 * k))) : Set (Fin (9 * k))) := by
    rw [← Finset.card_image_iff, himg, Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩,
      Finset.card_eq_three.mpr ⟨_, _, _, cast_ne_of_mod9 hxy, cast_ne_of_mod9 hxz,
        cast_ne_of_mod9 hyz, rfl⟩]
  show Set.InjOn mod9 _ ∧ _ ∈ C39 ↔ _
  rw [himg]
  exact ⟨fun h => h.2, fun h => ⟨hinj, h⟩⟩

omit [NeZero (9 * k)] in
theorem inflate_rep :
    linearMatroid (ZMod 5) (fun j : Fin (9 * k) => rep5 (mod9 j)) = inflate k C39 := by
  ext S
  rw [mem_linearMatroid]
  show LinearIndepOn (ZMod 5) (rep5 ∘ mod9) (S : Set (Fin (9 * k))) ↔
    Set.InjOn mod9 (S : Set (Fin (9 * k))) ∧ S.image mod9 ∈ C39
  rw [← C3_9_representable_F5, mem_linearMatroid, Finset.coe_image]
  exact ⟨fun h => ⟨h.injOn.of_comp, LinearIndepOn.image_of_comp mod9 rep5 h⟩,
    fun h => h.2.comp_of_image h.1⟩

theorem inflate_isCyclic : IsCyclicMatroid (inflate k C39) := by
  intro S
  have himg : (S.map (finRotate (9 * k)).toEmbedding).image mod9 =
      (S.image mod9).map (finRotate 9).toEmbedding := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    congr 1
    funext j
    exact mod9_finRotate j
  have hinj : Set.InjOn mod9 ((S.map (finRotate (9 * k)).toEmbedding : Finset _) :
      Set (Fin (9 * k))) ↔ Set.InjOn mod9 (S : Set (Fin (9 * k))) := by
    simp only [Finset.coe_map, Set.InjOn, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
    constructor
    · intro h a ha b hb hab
      have := h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (by rw [mod9_finRotate, mod9_finRotate, hab])
      exact (finRotate _).injective this
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [mod9_finRotate, mod9_finRotate] at hab
      rw [h ha hb ((finRotate 9).injective hab)]
  show (Set.InjOn mod9 _ ∧ _ ∈ C39) ↔ (Set.InjOn mod9 _ ∧ _ ∈ C39)
  rw [hinj, himg]
  exact and_congr_right' (C3_9_isCyclic _)

theorem inflate_hasRank : HasRank (inflate k C39) 3 := by
  refine ⟨⟨_, (inflate_triple (x := 0) (y := 1) (z := 2) (by decide) (by decide)
    (by decide)).mpr (by decide), Finset.card_eq_three.mpr ⟨_, _, _,
      cast_ne_of_mod9 (by decide), cast_ne_of_mod9 (by decide), cast_ne_of_mod9 (by decide),
      rfl⟩⟩, fun S h => ?_⟩
  obtain ⟨hinj, hS⟩ := h
  rw [← Finset.card_image_of_injOn hinj]
  exact hS.1

theorem inflate_not_cyclicCode (F : Type*) [Field F] (C : Submodule F (Fin (9 * k) → F))
    (hC : IsCyclicCode C) : codeMatroid C ≠ inflate k C39 := by
  intro hM
  have tri : ∀ {x y z : ℕ} (hxy : (x : Fin 9) ≠ y) (hxz : (x : Fin 9) ≠ z)
      (hyz : (y : Fin 9) ≠ z), c39Indep {(x : Fin 9), (y : Fin 9), (z : Fin 9)} ↔
        LinearIndependent F ![codeCol C (x : Fin (9 * k)), codeCol C (y : Fin (9 * k)),
          codeCol C (z : Fin (9 * k))] := by
    intro x y z hxy hxz hyz
    rw [← inflate_triple (k := k) hxy hxz hyz, ← hM]
    exact li_triple _ (cast_ne_of_mod9 hxy) (cast_ne_of_mod9 hxz) (cast_ne_of_mod9 hyz)
  have i012 := (tri (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)).mp
    (by decide)
  refine not_code_of_facts C hC i012 ?_ ?_ ?_
  · exact fun h => absurd ((tri (x := 0) (y := 1) (z := 3) (by decide) (by decide)
      (by decide)).mpr h) (by decide)
  · exact (tri (x := 0) (y := 1) (z := 4) (by decide) (by decide) (by decide)).mp (by decide)
  · by_cases h90 : ((9 : ℕ) : Fin (9 * k)) = ((0 : ℕ) : Fin (9 * k))
    · exact ⟨1, by rw [h90, one_smul]⟩
    · have hdep : ¬ LinearIndependent F
          ![codeCol C ((0 : ℕ) : Fin (9 * k)), codeCol C ((9 : ℕ) : Fin (9 * k))] := by
        intro h
        have hmem : ({((0 : ℕ) : Fin (9 * k)), ((9 : ℕ) : Fin (9 * k))} : Finset _) ∈
            codeMatroid C := (li_pair (codeCol C) (Ne.symm h90)).mpr h
        rw [hM] at hmem
        obtain ⟨hinj, -⟩ := hmem
        exact h90 (hinj (show ((0 : ℕ) : Fin (9 * k)) ∈ _ by simp)
          (show ((9 : ℕ) : Fin (9 * k)) ∈ _ by simp)
          (by rw [mod9_cast, mod9_cast]; decide)).symm
      have hne : codeCol C ((0 : ℕ) : Fin (9 * k)) ≠ 0 := i012.ne_zero 0
      rw [LinearIndependent.pair_iff' hne] at hdep
      push Not at hdep
      obtain ⟨c, hc⟩ := hdep
      exact ⟨c, hc.symm⟩

end Inflate

/-- For every `k ≥ 1`, the parallel inflation of `C₃(9)` on `ℤ/9k` is a rank-3 cyclic matroid,
representable over `𝔽₅`, that is not the matroid of any cyclic code over any field. -/
theorem infinite_family_not_cyclicCode (k : ℕ) (hk : 1 ≤ k) :
    IsCyclicMatroid (inflate k C39) ∧ HasRank (inflate k C39) 3 ∧
      linearMatroid (ZMod 5) (fun j : Fin (9 * k) => rep5 (mod9 j)) = inflate k C39 ∧
      ∀ (F : Type*) [Field F] (C : Submodule F (Fin (9 * k) → F)), IsCyclicCode C →
        codeMatroid C ≠ inflate k C39 := by
  have : NeZero (9 * k) := ⟨by omega⟩
  exact ⟨inflate_isCyclic, inflate_hasRank, inflate_rep,
    fun F _ C hC => inflate_not_cyclicCode F C hC⟩

end AlfaranoCyclicMatroidCode
