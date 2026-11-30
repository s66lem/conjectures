import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Right quaternionic lines for the order-sixteen MUB reflection group. -/
namespace BuckleyWaldronQuaternionic

open scoped Quaternion
noncomputable section

abbrev Q := ℍ[ℝ]
abbrev V := Fin 2 → Q
abbrev M := Matrix (Fin 2) (Fin 2) Q

def qi : Q := ⟨0, 1, 0, 0⟩
def qj : Q := ⟨0, 0, 1, 0⟩
def qk : Q := ⟨0, 0, 0, 1⟩

def diag (q : Q) : M := !![q, 0; 0, q]
def off (q : Q) : M := !![0, q; -q, 0]
def ri := off qi
def rj := off qj
def rk := off qk
def sPrime := off 1

def qLine (v : V) : Set V := {w | ∃ a : Q, w = fun i ↦ v i * a}
def IsRightLine (L : Set V) := ∃ v ≠ (0 : V), L = qLine v
def FixesLine (g : M) (v : V) := g.mulVec v ∈ qLine v
def FixesLineSet (g : M) (L : Set V) := g.mulVec '' L = L
def fixedLines (H : Subgroup Mˣ) : Set (Set V) :=
  {L | IsRightLine L ∧ ∀ g ∈ H, FixesLineSet (g : M) L}
def Irreducible (H : Subgroup Mˣ) := ∀ v ≠ (0 : V), ¬ ∀ g ∈ H, FixesLine (g : M) v

local macro "entries" : tactic => `(tactic|
  (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [diag, off, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.star_apply]))

private theorem qmulneg (a b : Q) : a * -b = -(a*b) := mul_neg a b
private theorem qnegmul (a b : Q) : -a * b = -(a*b) := neg_mul a b
private theorem qmone (a : Q) : (-1 : Q)*a = -a := neg_one_mul a
private theorem umulneg (a b : Qˣ) : a * -b = -(a*b) := Units.ext (qmulneg _ _)
private theorem unegmul (a b : Qˣ) : -a * b = -(a*b) := Units.ext (qnegmul _ _)
private theorem unegneg (a : Qˣ) : - -a = a := Units.ext (neg_neg (a : Q))
private theorem umone (a : Qˣ) : (-1 : Qˣ)*a = -a := Units.ext (qmone _)
private theorem uinvneg (a : Qˣ) : (-a)⁻¹ = -a⁻¹ := Units.ext rfl
attribute [local simp] qmulneg qnegmul qmone umulneg unegmul unegneg umone uinvneg

private theorem dd (a b : Q) : diag a * diag b = diag (a*b) := by entries
private theorem da (a b : Q) : diag a * off b = off (a*b) := by entries
private theorem ad (a b : Q) : off a * diag b = off (a*b) := by entries
private theorem aa (a b : Q) : off a * off b = diag (-(a*b)) := by entries
private theorem d1 : diag 1 = 1 := by entries
private theorem diagVec (q : Q) (v : V) : (diag q).mulVec v = fun i ↦ q * v i := by
  funext i; fin_cases i <;> simp [diag, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem offVec (q : Q) (v : V) : (off q).mulVec v = ![q * v 1, -(q * v 0)] := by
  funext i; fin_cases i <;> simp [off, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

local macro "basis_calc" : tactic => `(tactic|
  (apply Quaternion.ext <;> first | rfl | (simp only [Quaternion.re_mul _ _, Quaternion.imI_mul _ _,
    Quaternion.imJ_mul _ _, Quaternion.imK_mul _ _, Quaternion.re_star _, Quaternion.imI_star _,
    Quaternion.imJ_star _, Quaternion.imK_star _, Quaternion.re_neg _, Quaternion.imI_neg _,
    Quaternion.imJ_neg _, Quaternion.imK_neg _] <;> norm_num [qi, qj, qk])))
private theorem ii : qi * qi = -1 := by basis_calc
private theorem jj : qj * qj = -1 := by basis_calc
private theorem kk : qk * qk = -1 := by basis_calc
private theorem ij : qi * qj = qk := by basis_calc
private theorem ji : qj * qi = -qk := by basis_calc
private theorem jk : qj * qk = qi := by basis_calc
private theorem kj : qk * qj = -qi := by basis_calc
private theorem ki : qk * qi = qj := by basis_calc
private theorem ik : qi * qk = -qj := by basis_calc

def IsReflection (g : M) := g ≠ 1 ∧ g^2 = 1 ∧ star g * g = 1 ∧
  ∃ u ≠ (0 : V), ∃ w ≠ (0 : V),
    (∀ x ∈ qLine u, g.mulVec x = x) ∧ Set.range (1 - g).mulVec = qLine w

private theorem reflection (q : Q) (hs : q*q = -1) (hc : star q = -q) :
    off q ≠ 1 ∧ (off q)^2 = 1 ∧ star (off q) * off q = 1 ∧
    (∀ x ∈ qLine ![q, 1], (off q).mulVec x = x) ∧
    Set.range (1 - off q).mulVec = qLine ![1, q] := by
  have sq : off q * off q = 1 := by rw [aa, hs, neg_neg, d1]
  have herm : star (off q) = off q := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b
    · exact star_zero Q
    · change star (-q) = q
      exact (congrArg star hc.symm).trans (star_star q)
    · exact hc
    · exact star_zero Q
  refine ⟨?_, by simpa [pow_two] using sq, by rwa [herm], ?_, ?_⟩
  · intro h
    have := congrArg (fun a : M ↦ a 0 0) h
    simp [off] at this
  · rintro _ ⟨b, rfl⟩
    rw [offVec]
    funext i; fin_cases i <;> simp [← mul_assoc, hs]
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v 0 - q * v 1, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, offVec]
      funext i; fin_cases i <;> simp [mul_sub, ← mul_assoc, hs, add_comm]
    · rintro ⟨b, rfl⟩
      refine ⟨![b, 0], ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, offVec]
      funext i; fin_cases i <;> simp

theorem mub_reflections (q : Q) (h : q = qi ∨ q = qj ∨ q = qk) :
    off q ≠ 1 ∧ (off q)^2 = 1 ∧ star (off q) * off q = 1 ∧
    (∀ x ∈ qLine ![q, 1], (off q).mulVec x = x) ∧
    Set.range (1 - off q).mulVec = qLine ![1, q] := by
  apply reflection
  · rcases h with rfl | rfl | rfl <;> first | exact ii | exact jj | exact kk
  · rcases h with rfl | rfl | rfl <;> basis_calc

def D (q : Qˣ) : Mˣ where
  val := diag q
  inv := diag (↑q⁻¹)
  val_inv := by rw [dd, Units.mul_inv, d1]
  inv_val := by rw [dd, Units.inv_mul, d1]

def A (q : Qˣ) : Mˣ where
  val := off q
  inv := off (-(↑q⁻¹))
  val_inv := by rw [aa, qmulneg, neg_neg, Units.mul_inv, d1]
  inv_val := by rw [aa, qnegmul, neg_neg, Units.inv_mul, d1]

private theorem DD (q t : Qˣ) : D q * D t = D (q*t) := Units.ext (dd _ _)
private theorem DA (q t : Qˣ) : D q * A t = A (q*t) := Units.ext (da _ _)
private theorem AD (q t : Qˣ) : A q * D t = A (q*t) := Units.ext (ad _ _)
private theorem AA (q t : Qˣ) : A q * A t = D (-(q*t)) := Units.ext (aa _ _)
private theorem D_one : D 1 = 1 := Units.ext d1
private theorem D_inv (q : Qˣ) : (D q)⁻¹ = D q⁻¹ := Units.ext rfl
private theorem A_inv (q : Qˣ) : (A q)⁻¹ = A (-q⁻¹) := Units.ext rfl

private theorem D_inj : Function.Injective D := by
  intro a b h
  exact Units.ext (congrArg (fun u : Mˣ ↦ (u : M) 0 0) h)
private theorem A_inj : Function.Injective A := by
  intro a b h
  exact Units.ext (congrArg (fun u : Mˣ ↦ (u : M) 0 1) h)
private theorem disjoint_forms (a b : Qˣ) : D a ≠ A b := by
  intro h
  exact a.ne_zero (congrArg (fun u : Mˣ ↦ (u : M) 0 0) h)

def scalars (T : Subgroup Qˣ) : Subgroup Mˣ where
  carrier := {g | ∃ q ∈ T, D q = g}
  one_mem' := ⟨1, T.one_mem, D_one⟩
  mul_mem' := by
    rintro _ _ ⟨q, hq, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨_, T.mul_mem hq ht, (DD q t).symm⟩
  inv_mem' := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, T.inv_mem hq, (D_inv q).symm⟩

private theorem neg_mem {T : Subgroup Qˣ} (hm : -1 ∈ T) {q : Qˣ} (hq : q ∈ T) :
    -q ∈ T := by simpa using T.mul_mem hm hq

def family (T : Subgroup Qˣ) (hm : -1 ∈ T) : Subgroup Mˣ where
  carrier := {g | (∃ q ∈ T, D q = g) ∨ (∃ q ∈ T, A q = g)}
  one_mem' := Or.inl ⟨1, T.one_mem, D_one⟩
  mul_mem' := by
    rintro _ _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨_, T.mul_mem hq ht, (DD q t).symm⟩
    · exact Or.inr ⟨_, T.mul_mem hq ht, (DA q t).symm⟩
    · exact Or.inr ⟨_, T.mul_mem hq ht, (AD q t).symm⟩
    · exact Or.inl ⟨_, neg_mem hm (T.mul_mem hq ht), (AA q t).symm⟩
  inv_mem' := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨_, T.inv_mem hq, (D_inv q).symm⟩
    · exact Or.inr ⟨_, neg_mem hm (T.inv_mem hq), (A_inv q).symm⟩


private def quaternionUnit (q : Q) (h : q*q = -1) : Qˣ where
  val := q
  inv := -q
  val_inv := by rw [qmulneg, h, neg_neg]
  inv_val := by rw [qnegmul, h, neg_neg]

def iu := quaternionUnit qi ii
def ju := quaternionUnit qj jj
def ku := quaternionUnit qk kk

private theorem minus_one_mem {T : Subgroup Qˣ} (hi : iu ∈ T) : -1 ∈ T := by
  have e : iu * iu = -1 := Units.ext ii
  rw [← e]
  exact T.mul_mem hi hi

private def scalarEquiv (T : Subgroup Qˣ) : T ≃ scalars T :=
  Equiv.ofBijective (fun q ↦ ⟨D q, q, q.property, rfl⟩) <| by
    constructor
    · intro a b h
      exact Subtype.ext (D_inj (congrArg Subtype.val h))
    · rintro ⟨_, q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩

private def formEquiv (T : Subgroup Qˣ) (hm : -1 ∈ T) : T ⊕ T ≃ family T hm :=
  Equiv.ofBijective (Sum.elim
    (fun q : T ↦ (⟨D q, Or.inl ⟨q, q.property, rfl⟩⟩ : family T hm))
    (fun q : T ↦ (⟨A q, Or.inr ⟨q, q.property, rfl⟩⟩ : family T hm))) <| by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext (D_inj (congrArg Subtype.val h)))
      · exact ((disjoint_forms a b) (congrArg Subtype.val h)).elim
      · exact ((disjoint_forms b a) (congrArg Subtype.val h.symm)).elim
      · exact congrArg Sum.inr (Subtype.ext (A_inj (congrArg Subtype.val h)))
    · rintro ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩⟩
      · exact ⟨.inl ⟨q, hq⟩, rfl⟩
      · exact ⟨.inr ⟨q, hq⟩, rfl⟩

private theorem scalars_lt (T : Subgroup Qˣ) (hm : -1 ∈ T) : scalars T < family T hm := by
  refine lt_of_le_of_ne (fun _ h ↦ Or.inl h) ?_
  intro e
  have h : A 1 ∈ family T hm := Or.inr ⟨1, T.one_mem, rfl⟩
  rw [← e] at h
  obtain ⟨q, _, eq⟩ := h
  exact disjoint_forms q 1 eq

private theorem overgroup {T : Subgroup Qˣ} {hm : -1 ∈ T} {H : Subgroup Mˣ}
    (h : scalars T < H) (hle : H ≤ family T hm) : H = family T hm := by
  obtain ⟨g, hg, hn⟩ := SetLike.exists_of_lt h
  rcases hle hg with hd | ⟨q, hq, rfl⟩
  · exact (hn hd).elim
  · have dmem (t : Qˣ) (ht : t ∈ T) : D t ∈ H := h.le (show D t ∈ scalars T from ⟨t, ht, rfl⟩)
    have ha := H.mul_mem (dmem _ (T.inv_mem hq)) hg
    rw [DA, inv_mul_cancel] at ha
    apply le_antisymm hle
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact dmem t ht
    · simpa [DA] using H.mul_mem (dmem t ht) ha

theorem centralizer_i_j (c : Q) (hi : qi*c = c*qi) (hj : qj*c = c*qj) :
    c = (c.re : Q) := by
  have h₁ := congrArg QuaternionAlgebra.imK hi
  have h₂ := congrArg QuaternionAlgebra.imJ hi
  have h₃ := congrArg QuaternionAlgebra.imK hj
  rw [Quaternion.imK_mul qi c, Quaternion.imK_mul c qi] at h₁
  rw [Quaternion.imJ_mul qi c, Quaternion.imJ_mul c qi] at h₂
  rw [Quaternion.imK_mul qj c, Quaternion.imK_mul c qj] at h₃
  simp [qi, qj] at h₁ h₂ h₃
  apply Quaternion.ext <;> simp <;> linarith

theorem family_centralizer (T : Subgroup Qˣ) (hi : iu ∈ T) (hj : ju ∈ T) (c : Q) :
    (∀ q ∈ T, (q : Q)*c = c*q) ↔ ∃ r : ℝ, c = (r : Q) := by
  constructor
  · intro h
    exact ⟨c.re, centralizer_i_j c (h iu hi) (h ju hj)⟩
  · rintro ⟨r, rfl⟩ q _
    exact (Quaternion.coe_commutes r q).symm

private theorem fix_rescale {g : M} {v : V} (h : FixesLine g v) (b : Q) (hb : b ≠ 0) :
    FixesLine g (fun i ↦ v i * b) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨b⁻¹ * a * b, ?_⟩
  funext i
  have e := congrFun ha i
  change (∑ j, g i j * (v j * b)) = (v i * b) * (b⁻¹ * a * b)
  change (∑ j, g i j * v j) = v i * a at e
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, e]
  simp [mul_assoc, hb]

private theorem family_irred {T : Subgroup Qˣ} (hi : iu ∈ T) (hj : ju ∈ T) :
    Irreducible (family T (minus_one_mem hi)) := by
  intro v hv hall
  have hs : A 1 ∈ family T (minus_one_mem hi) := Or.inr ⟨1, T.one_mem, rfl⟩
  have h0 : v 0 ≠ 0 := by
    intro e
    obtain ⟨a, ha⟩ := hall (A 1) hs
    change (off 1).mulVec v = _ at ha
    rw [offVec] at ha
    have h1 := congrFun ha 0
    simp [e] at h1
    exact hv (by funext i; fin_cases i <;> assumption)
  let c := v 1 * (v 0)⁻¹
  have hnorm : (fun i ↦ v i * (v 0)⁻¹) = ![1, c] := by
    funext i; fin_cases i <;> simp [h0, c]
  have fixes (g) (hg : g ∈ family T (minus_one_mem hi)) : FixesLine (g : M) ![1,c] := by
    rw [← hnorm]
    exact fix_rescale (hall g hg) _ (inv_ne_zero h0)
  have comm (q : Qˣ) (hq : q ∈ T) : (q : Q)*c = c*q := by
    obtain ⟨a, ha⟩ := fixes (D q) (Or.inl ⟨q, hq, rfl⟩)
    change (diag q).mulVec _ = _ at ha
    rw [diagVec] at ha
    have e := congrFun ha 0
    have f := congrFun ha 1
    simp at e f
    simpa [e] using f
  have realc := centralizer_i_j c (comm iu hi) (comm ju hj)
  obtain ⟨a, ha⟩ := fixes (A 1) hs
  change (off 1).mulVec _ = _ at ha
  rw [offVec] at ha
  have e := congrFun ha 0
  have f := congrFun ha 1
  simp at e f
  rw [← e, realc] at f
  have eq := congrArg QuaternionAlgebra.re f
  simp [Quaternion.re_mul] at eq
  nlinarith [sq_nonneg c.re]

def slope (r : ℝ) : V := ![1, (r : Q)]

private theorem slope_ne (r : ℝ) : slope r ≠ 0 := by
  intro e
  have := congrFun e 0
  simp [slope] at this

private theorem self_mem (v : V) : v ∈ qLine v := ⟨1, by simp⟩

theorem slope_lines_injective : Function.Injective (fun r ↦ qLine (slope r)) := by
  intro r s e
  change qLine (slope r) = qLine (slope s) at e
  have h := self_mem (slope r)
  rw [e] at h
  obtain ⟨a, ha⟩ := h
  have h1 := congrFun ha 0
  have h2 := congrFun ha 1
  simp [slope] at h1 h2
  simpa [← h1] using h2

theorem slope_fixed (T : Subgroup Qˣ) (r : ℝ) : qLine (slope r) ∈ fixedLines (scalars T) := by
  refine ⟨⟨_, slope_ne r, rfl⟩, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  change (diag q).mulVec '' qLine (slope r) = qLine (slope r)
  have act (a : Q) : (diag q).mulVec (fun i ↦ slope r i * a) =
      fun i ↦ slope r i * ((q : Q) * a) := by
    rw [diagVec]
    funext i; fin_cases i
    · simp [slope]
    · change (q : Q) * ((r : Q) * a) = (r : Q) * ((q : Q) * a)
      rw [← mul_assoc, ← Quaternion.coe_commutes, mul_assoc]
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, act a⟩
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨(↑q⁻¹ : Q)*a, rfl⟩, ?_⟩
    rw [act]
    simp

theorem real_slopes_embed (T : Subgroup Qˣ) : Function.Injective
    (fun r : ℝ ↦ (⟨qLine (slope r), slope_fixed T r⟩ : fixedLines (scalars T))) :=
  fun _ _ h ↦ slope_lines_injective (congrArg Subtype.val h)

theorem infinitely_many_fixed_lines (T : Subgroup Qˣ) : (fixedLines (scalars T)).Infinite :=
  (Set.infinite_range_of_injective slope_lines_injective).mono <| by
    rintro _ ⟨r, rfl⟩
    exact slope_fixed T r

private theorem e2_fixed (T : Subgroup Qˣ) : ∀ g ∈ scalars T,
    FixesLine (g : M) (![0, 1] : V) := by
  rintro _ ⟨q, _, rfl⟩
  refine ⟨q, ?_⟩
  change (diag q).mulVec _ = _
  rw [diagVec]
  funext i; fin_cases i <;> simp

def MaximalReducible (K G : Subgroup Mˣ) := K < G ∧ ¬ Irreducible K ∧
  ∀ H : Subgroup Mˣ, K < H → H ≤ G → Irreducible H

private theorem max_reduce {T : Subgroup Qˣ} (hi : iu ∈ T) (hj : ju ∈ T) :
    MaximalReducible (scalars T) (family T (minus_one_mem hi)) := by
  refine ⟨scalars_lt _ _, ?_, ?_⟩
  · intro h
    apply h ![0, 1] _ (e2_fixed T)
    intro e
    have := congrFun e 1
    simp at this
  · intro H h hle
    rw [overgroup h hle]
    exact family_irred hi hj

theorem finite_subgroup_family (T : Subgroup Qˣ) [Finite T] (hi : iu ∈ T) (hj : ju ∈ T) :
    Finite (family T (minus_one_mem hi)) ∧
    Nat.card (family T (minus_one_mem hi)) = 2 * Nat.card T ∧
    Irreducible (family T (minus_one_mem hi)) ∧
    MaximalReducible (scalars T) (family T (minus_one_mem hi)) ∧
    (fixedLines (scalars T)).Infinite := by
  refine ⟨Finite.of_equiv _ (formEquiv T _), ?_, family_irred hi hj, max_reduce hi hj,
    infinitely_many_fixed_lines T⟩
  rw [← Nat.card_congr (formEquiv T _), Nat.card_sum, two_mul]


private theorem uii : iu * iu = -1 := Units.ext ii
private theorem uij : iu * ju = ku := Units.ext ij
private theorem uik : iu * ku = -ju := Units.ext ik
private theorem uji : ju * iu = -ku := Units.ext ji
private theorem ujj : ju * ju = -1 := Units.ext jj
private theorem ujk : ju * ku = iu := Units.ext jk
private theorem uki : ku * iu = ju := Units.ext ki
private theorem ukj : ku * ju = -iu := Units.ext kj
private theorem ukk : ku * ku = -1 := Units.ext kk
private theorem uiinv : iu⁻¹ = -iu := Units.ext rfl
private theorem ujinv : ju⁻¹ = -ju := Units.ext rfl
private theorem ukinv : ku⁻¹ = -ku := Units.ext rfl

private def eight (q : Qˣ) := q = 1 ∨ q = -1 ∨ q = iu ∨ q = -iu ∨
  q = ju ∨ q = -ju ∨ q = ku ∨ q = -ku

private theorem neg_eight {q : Qˣ} (hq : eight q) : eight (-q) := by
  rcases hq with h | h | h | h | h | h | h | h <;> subst q <;> simp [eight]

private theorem pos_mul_eight {q t : Qˣ} (hq : q = 1 ∨ q = iu ∨ q = ju ∨ q = ku)
    (ht : t = 1 ∨ t = iu ∨ t = ju ∨ t = ku) : eight (q*t) := by
  rcases hq with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
    simp [eight, uii, uij, uik, uji, ujj, ujk, uki, ukj, ukk]

private theorem signed_form {q : Qˣ} (h : eight q) :
    ∃ t, (t = 1 ∨ t = iu ∨ t = ju ∨ t = ku) ∧ (q = t ∨ q = -t) := by
  rcases h with h | h | h | h | h | h | h | h <;> subst q <;>
    first | exact ⟨1, by simp, by simp⟩ | exact ⟨iu, by simp, by simp⟩ |
            exact ⟨ju, by simp, by simp⟩ | exact ⟨ku, by simp, by simp⟩

def Q8 : Subgroup Qˣ where
  carrier := {q | eight q}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro q t hq ht
    change eight (q*t)
    obtain ⟨a, ha, rfl | rfl⟩ := signed_form hq <;>
      obtain ⟨b, hb, rfl | rfl⟩ := signed_form ht <;>
      first | simpa only [unegmul, umulneg, unegneg] using pos_mul_eight ha hb |
              simpa only [unegmul, umulneg, unegneg] using neg_eight (pos_mul_eight ha hb)
  inv_mem' := by
    intro q h
    rcases h with h | h | h | h | h | h | h | h <;> subst q <;>
      change eight _ <;> simp [eight, uiinv, ujinv, ukinv]

private theorem i_mem : iu ∈ Q8 := by change eight iu; simp [eight]
private theorem j_mem : ju ∈ Q8 := by change eight ju; simp [eight]
private theorem k_mem : ku ∈ Q8 := by change eight ku; simp [eight]

private def enumQ : Fin 8 → Qˣ := ![1, -1, iu, -iu, ju, -ju, ku, -ku]
private def enumCode (q : Qˣ) : ℝ :=
  (q : Q).re + 2 * (q : Q).imI + 3 * (q : Q).imJ + 4 * (q : Q).imK
private theorem code_values (n : Fin 8) :
    enumCode (enumQ n) = (![1, -1, 2, -2, 3, -3, 4, -4] : Fin 8 → ℝ) n := by
  fin_cases n <;> norm_num [enumCode, enumQ, iu, ju, ku, quaternionUnit, qi, qj, qk] <;>
    change (-0 : ℝ) + 2 * _ + 3 * _ + 4 * _ = _ <;> first |
      change -0 + 2 * (-1) + 3 * (-0) + 4 * (-0 : ℝ) = -2; norm_num |
      change -0 + 2 * (-0) + 3 * (-1) + 4 * (-0 : ℝ) = -3; norm_num |
      change -0 + 2 * (-0) + 3 * (-0) + 4 * (-1 : ℝ) = -4; norm_num

private def eightEquiv : Fin 8 ≃ Q8 := Equiv.ofBijective
  (fun n ↦ ⟨enumQ n, by fin_cases n <;> change eight _ <;> simp [enumQ, eight]⟩) <| by
    constructor
    · intro a b h
      have e := congrArg (fun q : Q8 ↦ enumCode q) h
      change enumCode (enumQ a) = enumCode (enumQ b) at e
      rw [code_values, code_values] at e
      fin_cases a <;> fin_cases b <;> norm_num at *
    · rintro ⟨q, h⟩
      rcases h with h | h | h | h | h | h | h | h <;> subst q
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩

private instance : Finite Q8 := Finite.of_equiv _ eightEquiv
private theorem card8 : Nat.card Q8 = 8 := by rw [← Nat.card_congr eightEquiv, Nat.card_fin]

def generators : Set Mˣ := {A iu, A ju, A ku}
def G := Subgroup.closure generators
def K := scalars Q8

theorem group_normal_form : G = family Q8 (minus_one_mem i_mem) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    intro g hg
    rcases hg with rfl | rfl | h
    · exact Or.inr ⟨iu, i_mem, rfl⟩
    · exact Or.inr ⟨ju, j_mem, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact Or.inr ⟨ku, k_mem, rfl⟩
  · have gi : A iu ∈ G := Subgroup.subset_closure (by simp [generators])
    have gj : A ju ∈ G := Subgroup.subset_closure (by simp [generators])
    have gk : A ku ∈ G := Subgroup.subset_closure (by simp [generators])
    have di := G.mul_mem gk gj
    have dj := G.mul_mem gi gk
    have dk := G.mul_mem gj gi
    simp only [AA, ukj, uik, uji, unegneg] at di dj dk
    have dm := G.mul_mem di di
    rw [DD, uii] at dm
    have ds (q : Qˣ) (hq : q ∈ Q8) : D q ∈ G := by
      have negD (a : Qˣ) (ha : D a ∈ G) : D (-a) ∈ G := by
        simpa only [DD, umone] using G.mul_mem dm ha
      rcases hq with h | h | h | h | h | h | h | h <;> subst q
      exacts [D_one ▸ G.one_mem, dm, di, negD _ di, dj, negD _ dj, dk, negD _ dk]
    have sa := G.mul_mem (G.inv_mem di) gi
    rw [D_inv, DA, inv_mul_cancel] at sa
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ds q hq
    · simpa only [DA, mul_one] using G.mul_mem (ds q hq) sa

theorem group_order : Nat.card G = 16 := by
  rw [group_normal_form, (finite_subgroup_family Q8 i_mem j_mem).2.1, card8]

theorem scalar_order : Nat.card K = 8 := by
  rw [K, ← Nat.card_congr (scalarEquiv Q8), card8]

theorem group_irreducible : Irreducible G := group_normal_form ▸ family_irred i_mem j_mem

/-- Coordinatewise passage to the opposite division ring presents the right module
as a free left module on two coordinates. -/
private def rightCoordinates : V ≃ₗ[Qᵐᵒᵖ] (Fin 2 → Qᵐᵒᵖ) where
  toFun v i := MulOpposite.op (v i)
  invFun v i := (v i).unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem invariant_right_submodule {H : Subgroup Mˣ} (hirr : Irreducible H)
    (U : Submodule Qᵐᵒᵖ V)
    (hinv : ∀ g ∈ H, ∀ v ∈ U, (g : M).mulVec v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_contra! hn
  obtain ⟨hb, ht⟩ := hn
  let _ : Module.Finite Qᵐᵒᵖ V := Module.Finite.equiv rightCoordinates.symm
  have hdim : Module.finrank Qᵐᵒᵖ V = 2 := by
    rw [rightCoordinates.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hlt := Submodule.finrank_lt ht
  have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb)
  rw [finrank_bot] at hpos
  have one : Module.finrank Qᵐᵒᵖ U = 1 := by omega
  obtain ⟨v, hv, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  let u : U := ⟨v, hv⟩
  have hu : u ≠ 0 := fun e ↦ hnz (congrArg Subtype.val e)
  apply hirr v hnz
  intro g hg
  obtain ⟨b, he⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp one
    (⟨_, hinv g hg v hv⟩ : U)
  exact ⟨b.unop, (congrArg Subtype.val he).symm⟩

theorem scalar_maximal_reducible : MaximalReducible K G :=
  group_normal_form ▸ max_reduce i_mem j_mem

theorem scalar_index : K.relIndex G = 2 := by
  have h := Subgroup.relIndex_mul_relIndex ⊥ K G (show (⊥ : Subgroup Mˣ) ≤ K from bot_le)
    scalar_maximal_reducible.1.le
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, scalar_order, group_order] at h
  omega

theorem strict_overgroup {H : Subgroup Mˣ} (h : K < H) (hle : H ≤ G) : H = G := by
  rw [group_normal_form] at hle ⊢
  exact overgroup h hle

theorem scalar_fixes_e2 : ∀ g ∈ K, FixesLine (g : M) (![0, 1] : V) := e2_fixed Q8

theorem scalar_fixed_lines_infinite : (fixedLines K).Infinite := infinitely_many_fixed_lines Q8

private theorem gen_reflect {g : Mˣ} (hg : g ∈ generators) : IsReflection (g : M) := by
  have gen (q : Q) (h : q = qi ∨ q = qj ∨ q = qk) : IsReflection (off q) := by
    obtain ⟨hn, hs, hu, hf, hr⟩ := mub_reflections q h
    refine ⟨hn, hs, hu, ![q, 1], ?_, ![1, q], ?_, hf, hr⟩
    · intro e
      have := congrFun e 1
      simp at this
    · intro e
      have := congrFun e 0
      simp at this
  rcases hg with rfl | rfl | h
  · exact gen qi (by simp)
  · exact gen qj (by simp)
  · rw [Set.mem_singleton_iff.mp h]
    exact gen qk (by simp)

theorem group_unitary {g : Mˣ} (hg : g ∈ G) : (g : M) ∈ unitary M := by
  have hin : G ≤ (Unitary.toUnits : unitary M →* Mˣ).range := by
    apply (Subgroup.closure_le _).2
    intro u hu
    have hm := u.isUnit.mem_unitary_of_star_mul_self (gen_reflect hu).2.2.1
    exact ⟨⟨u, hm⟩, Units.ext rfl⟩
  obtain ⟨u, rfl⟩ := hin hg
  exact u.property

theorem buckley_waldron_conjecture_1_false :
    ∃ G' K' : Subgroup Mˣ, Finite G' ∧ Nat.card G' = 16 ∧ Irreducible G' ∧
      (∀ g ∈ G', (g : M) ∈ unitary M) ∧
      (∃ S : Set Mˣ, G' = Subgroup.closure S ∧ ∀ g ∈ S, IsReflection (g : M)) ∧
      MaximalReducible K' G' ∧ (fixedLines K').Infinite :=
  ⟨G, K, group_normal_form ▸ (finite_subgroup_family Q8 i_mem j_mem).1, group_order,
    group_irreducible, fun _ hg ↦ group_unitary hg, ⟨generators, rfl, fun _ hg ↦ gen_reflect hg⟩,
    scalar_maximal_reducible, scalar_fixed_lines_infinite⟩

end
end BuckleyWaldronQuaternionic
