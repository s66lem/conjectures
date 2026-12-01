import Mathlib

/-!
# Jabłonowski candidate (c7): Jones span versus skein tree depth

Source: M. Jabłonowski, *Integer Knot Invariants: Inequalities, Computations, and Open
Problems*, arXiv:2605.22652v5, Section 5, candidate (c7): `⌈spV_t(K) / 2⌉ ≤ td(K)`.

Conventions (source, Convention 1.2): `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`,
`P(U_r) = ((a - a⁻¹) / z) ^ (r - 1)`. The Jones polynomial is the specialisation
`a = t⁻¹`, `z = t^{1/2} - t^{-1/2}`; it is written here in `q = t^{1/2}`, so a `t`-exponent is
half of the corresponding `q`-exponent and `spV_t = spanQ / 2`.

An ordinary oriented binary skein tree (source, Appendix A, item 4) is recorded by `SkeinTree`:
a leaf is an `r`-component unlink, an internal vertex records the sign of the resolved crossing,
the switched child and the smoothed child. `Valid c T` says that `T` is a tree for a
`c`-component link (switching keeps the number of components, smoothing changes it by one).
Every diagrammatic skein tree of a link `L` gives a valid abstract tree of the same depth whose
invariants `homfly` and `jones` are `P_L` and `V_L`, because the invariants satisfy the skein
relations (`jones_skein_positive`, `homfly_skein_positive`, ...). Hence `td c P V` below is a
lower bound for the diagrammatic `td(L)`, and the universal inequalities proved for abstract trees
hold for every link. The identification of the explicit abstract trees with resolutions of the
pretzel diagrams `P(-p₁, -p₂, -p₃, 1, q)` (Reidemeister moves) is proved in the companion paper;
`PretzelTree` checks the column bookkeeping of that identification for `P(-3, -3, -3, 1, 3)`.
-/

namespace JablonowskiJonesSpanSkeinDepth

/-! ## Laurent polynomials -/

/-- Laurent polynomials over `ℤ` in `q = t^{1/2}`. -/
abbrev LP := LaurentPolynomial ℤ

/-- Laurent polynomials over `ℤ` in `(a, z)`; the exponent `(i, j)` encodes `a^i z^j`. -/
abbrev LP2 := AddMonoidAlgebra ℤ (ℤ × ℤ)

/-- The monomial `q^n`. -/
noncomputable def qm (n : ℤ) : LP := AddMonoidAlgebra.single n 1

/-- The monomial `a^i z^j`. -/
noncomputable def mon (i j : ℤ) : LP2 := AddMonoidAlgebra.single (i, j) 1

theorem qm_mul_qm (a b : ℤ) : qm a * qm b = qm (a + b) := by
  unfold qm
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

theorem mon_mul_mon (i j k l : ℤ) : mon i j * mon k l = mon (i + k) (j + l) := by
  unfold mon
  rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk]

theorem qm_zero : qm 0 = 1 := AddMonoidAlgebra.one_def.symm

theorem mon_zero : mon 0 0 = 1 := AddMonoidAlgebra.one_def.symm

section Coeff
variable {M : Type*} [AddMonoid M]

theorem cAdd (f g : AddMonoidAlgebra ℤ M) (m : M) : (f + g).coeff m = f.coeff m + g.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem cSub (f g : AddMonoidAlgebra ℤ M) (m : M) : (f - g).coeff m = f.coeff m - g.coeff m := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

end Coeff

theorem cNeg {M : Type*} (f : AddMonoidAlgebra ℤ M) (m : M) : (-f).coeff m = -f.coeff m := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

theorem cSmul {M : Type*} (k : ℕ) (f : AddMonoidAlgebra ℤ M) (m : M) :
    (k • f).coeff m = k * f.coeff m := by
  rw [AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]

theorem coeff_qm (k n : ℤ) : (qm k).coeff n = if n = k then 1 else 0 := by
  unfold qm
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : n = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem coeff_qm_mul (k : ℤ) (f : LP) (n : ℤ) : (qm k * f).coeff n = f.coeff (n - k) := by
  unfold qm
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem coeff_mon (i j x y : ℤ) : (mon i j).coeff (x, y) = if x = i ∧ y = j then 1 else 0 := by
  unfold mon
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : x = i ∧ y = j
  · rw [if_pos (by rw [h.1, h.2]), if_pos h]
  · rw [if_neg (fun e => h ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩), if_neg h]

theorem coeff_mon_mul (i j : ℤ) (P : LP2) (x y : ℤ) :
    (mon i j * P).coeff (x, y) = P.coeff (x - i, y - j) := by
  unfold mon
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, Prod.neg_mk, Prod.mk_add_mk,
    neg_add_eq_sub, neg_add_eq_sub]

/-- Normalises an identity between sums of products of `q`-monomials. -/
local macro "lp_norm" : tactic => `(tactic| (simp only [mul_add, mul_sub, mul_neg, mul_smul_comm,
  ← mul_assoc, qm_mul_qm, Int.reduceAdd, qm_zero, mul_one, one_mul]; abel))

/-- Normalises an identity between sums of products of `(a, z)`-monomials. -/
local macro "hp_norm" : tactic => `(tactic| (simp only [mul_add, mul_sub, mul_neg, mul_smul_comm,
  ← mul_assoc, mon_mul_mon, Int.reduceAdd, mon_zero, mul_one, one_mul]; abel))

/-- `hp_norm` for identities closed by the simp normal form alone. -/
local macro "hp_simp" : tactic => `(tactic| simp only [mul_add, mul_sub, mul_neg, mul_smul_comm,
  ← mul_assoc, mon_mul_mon, Int.reduceAdd, mon_zero, mul_one, one_mul])

/-! ## Support bounds and spans -/

/-- Every exponent with nonzero coefficient lies in `[lo, hi]`. -/
def SuppIn (f : LP) (lo hi : ℤ) : Prop := ∀ n, n < lo ∨ hi < n → f.coeff n = 0

/-- The coefficient of `q^p` is `c`. -/
def CoeffAt (f : LP) (p c : ℤ) : Prop := ∀ n, n = p → f.coeff n = c

theorem SuppIn.mono {f : LP} {lo hi lo' hi' : ℤ} (h : SuppIn f lo hi) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : SuppIn f lo' hi' := fun n hn => h n (by omega)

/-- Span of a Laurent polynomial in `q`: maximal minus minimal exponent (`0` for `0`). -/
noncomputable def spanQ (f : LP) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.max' h - f.coeff.support.min' h else 0

/-- `spV_t`: the span in `t = q²` (source, Appendix A, item 30). -/
noncomputable def spV (f : LP) : ℤ := spanQ f / 2

theorem spanQ_le {f : LP} {lo hi : ℤ} (h : SuppIn f lo hi) (hlh : lo ≤ hi) :
    spanQ f ≤ hi - lo := by
  unfold spanQ
  split_ifs with hne
  · have h1 : f.coeff.support.max' hne ≤ hi := Finset.max'_le _ _ _ fun y hy => by
      by_contra hc
      exact (Finsupp.mem_support_iff.mp hy) (h y (Or.inr (not_le.mp hc)))
    have h2 : lo ≤ f.coeff.support.min' hne := Finset.le_min' _ _ _ fun y hy => by
      by_contra hc
      exact (Finsupp.mem_support_iff.mp hy) (h y (Or.inl (not_le.mp hc)))
    omega
  · omega

theorem spanQ_eq {f : LP} {lo hi : ℤ} (h : SuppIn f lo hi) (hl : f.coeff lo ≠ 0)
    (hh : f.coeff hi ≠ 0) : spanQ f = hi - lo := by
  have hlo : lo ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hl
  have hhi : hi ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hh
  have hne : f.coeff.support.Nonempty := ⟨lo, hlo⟩
  have h1 : f.coeff.support.max' hne = hi := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun y hy => by
        by_contra hc
        exact (Finsupp.mem_support_iff.mp hy) (h y (Or.inr (not_le.mp hc)))
    · exact Finset.le_max' _ _ hhi
  have h2 : f.coeff.support.min' hne = lo := by
    apply le_antisymm
    · exact Finset.min'_le _ _ hlo
    · exact Finset.le_min' _ _ _ fun y hy => by
        by_contra hc
        exact (Finsupp.mem_support_iff.mp hy) (h y (Or.inl (not_le.mp hc)))
  rw [spanQ, dif_pos hne, h1, h2]

theorem qm0_supp : SuppIn (qm 0) 0 0 := fun n hn => by
  rw [coeff_qm, if_neg (show ¬ n = 0 by omega)]

theorem coeff_mul_eq_sum (f g : LP) (n : ℤ) :
    (f * g).coeff n = ∑ k ∈ f.coeff.support, f.coeff k * g.coeff (n - k) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [neg_add_eq_sub]

theorem suppIn_mul {f g : LP} {l1 h1 l2 h2 : ℤ} (hf : SuppIn f l1 h1) (hg : SuppIn g l2 h2) :
    SuppIn (f * g) (l1 + l2) (h1 + h2) := by
  intro n hn
  rw [coeff_mul_eq_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hfk : f.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
  have hb : l1 ≤ k ∧ k ≤ h1 := by
    by_contra hc
    exact hfk (hf k (by omega))
  rw [hg (n - k) (by omega), mul_zero]

theorem coeff_mul_top {f g : LP} {l1 h1 l2 h2 : ℤ} (hf : SuppIn f l1 h1) (hg : SuppIn g l2 h2) :
    (f * g).coeff (h1 + h2) = f.coeff h1 * g.coeff h2 := by
  rw [coeff_mul_eq_sum, Finset.sum_eq_single h1]
  · rw [add_sub_cancel_left]
  · intro k hk hne
    have hfk : f.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have : k ≤ h1 := by
      by_contra hc
      exact hfk (hf k (Or.inr (not_le.mp hc)))
    rw [hg (h1 + h2 - k) (Or.inr (by omega)), mul_zero]
  · intro hn
    have : f.coeff h1 = 0 := by
      by_contra hne
      exact hn (Finsupp.mem_support_iff.mpr hne)
    rw [this, zero_mul]

theorem coeff_mul_bot {f g : LP} {l1 h1 l2 h2 : ℤ} (hf : SuppIn f l1 h1) (hg : SuppIn g l2 h2) :
    (f * g).coeff (l1 + l2) = f.coeff l1 * g.coeff l2 := by
  rw [coeff_mul_eq_sum, Finset.sum_eq_single l1]
  · rw [add_sub_cancel_left]
  · intro k hk hne
    have hfk : f.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have : l1 ≤ k := by
      by_contra hc
      exact hfk (hf k (Or.inl (not_le.mp hc)))
    rw [hg (l1 + l2 - k) (Or.inl (by omega)), mul_zero]
  · intro hn
    have : f.coeff l1 = 0 := by
      by_contra hne
      exact hn (Finsupp.mem_support_iff.mpr hne)
    rw [this, zero_mul]

/-- Extreme terms of powers: no cancellation at either end over `ℤ`. -/
theorem pow_ends {f : LP} {l h : ℤ} (hS : SuppIn f l h) : ∀ m : ℕ,
    SuppIn (f ^ m) ((m : ℤ) * l) ((m : ℤ) * h) ∧ (f ^ m).coeff ((m : ℤ) * l) = f.coeff l ^ m ∧
      (f ^ m).coeff ((m : ℤ) * h) = f.coeff h ^ m
  | 0 => by
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · rw [pow_zero, ← qm_zero, coeff_qm, if_neg (show ¬ n = 0 by omega)]
    · rw [pow_zero, pow_zero, ← qm_zero, coeff_qm, if_pos (show ((0 : ℕ) : ℤ) * l = 0 by simp)]
    · rw [pow_zero, pow_zero, ← qm_zero, coeff_qm, if_pos (show ((0 : ℕ) : ℤ) * h = 0 by simp)]
  | m + 1 => by
    obtain ⟨h1, h2, h3⟩ := pow_ends hS m
    have e1 : ((m + 1 : ℕ) : ℤ) * l = (m : ℤ) * l + l := by push_cast; ring
    have e2 : ((m + 1 : ℕ) : ℤ) * h = (m : ℤ) * h + h := by push_cast; ring
    rw [e1, e2, pow_succ, pow_succ, pow_succ]
    exact ⟨suppIn_mul h1 hS, by rw [coeff_mul_bot h1 hS, h2], by rw [coeff_mul_top h1 hS, h3]⟩

/-! ## Abstract oriented binary skein trees -/

/-- An abstract oriented binary skein tree. `leaf r` is the `r`-component unlink `U_r`;
`node positive sw sm` resolves a crossing of sign `+` (if `positive`) or `-`, with switched
child `sw` and oriented smoothing `sm`. -/
inductive SkeinTree : Type
  | leaf (r : ℕ) : SkeinTree
  | node (positive : Bool) (sw sm : SkeinTree) : SkeinTree
  deriving DecidableEq

namespace SkeinTree

/-- Maximal number of edges on a root-to-leaf path. -/
def depth : SkeinTree → ℕ
  | leaf _ => 0
  | node _ sw sm => max sw.depth sm.depth + 1

end SkeinTree

open SkeinTree

theorem depth_leaf (r : ℕ) : (leaf r).depth = 0 := rfl

theorem depth_node (ε : Bool) (sw sm : SkeinTree) :
    (node ε sw sm).depth = max sw.depth sm.depth + 1 := rfl

theorem depth_sw_le (ε : Bool) (sw sm : SkeinTree) : sw.depth + 1 ≤ (node ε sw sm).depth :=
  Nat.add_le_add_right (le_max_left _ _) 1

theorem depth_sm_le (ε : Bool) (sw sm : SkeinTree) : sm.depth + 1 ≤ (node ε sw sm).depth :=
  Nat.add_le_add_right (le_max_right _ _) 1

theorem depth_node_le {ε : Bool} {sw sm : SkeinTree} {k : ℕ} (h1 : sw.depth ≤ k)
    (h2 : sm.depth ≤ k) : (node ε sw sm).depth ≤ k + 1 :=
  Nat.add_le_add_right (max_le h1 h2) 1

/-- `Valid c T`: `T` is a skein tree for a `c`-component link. Leaves are unlinks with the right
number of components, a switch keeps the number of components and an oriented smoothing changes
it by exactly one. -/
def Valid : ℕ → SkeinTree → Prop
  | c, .leaf r => r = c ∧ 1 ≤ c
  | c, .node _ sw sm => Valid c sw ∧ (Valid (c + 1) sm ∨ (2 ≤ c ∧ Valid (c - 1) sm))

theorem Valid.one_le : ∀ {c : ℕ} (T : SkeinTree), Valid c T → 1 ≤ c
  | _, .leaf _, h => by
    obtain ⟨_, h2⟩ := h
    exact h2
  | _, .node _ sw _, h => by
    obtain ⟨h1, _⟩ := h
    exact Valid.one_le sw h1

theorem valid_leaf (c : ℕ) (hc : 1 ≤ c) : Valid c (.leaf c) := ⟨rfl, hc⟩

theorem valid_node {c c0 : ℕ} (ε : Bool) {sw sm : SkeinTree} (hsw : Valid c sw)
    (hsm : Valid c0 sm) (h : c0 = c + 1 ∨ c0 + 1 = c) : Valid c (.node ε sw sm) := by
  rcases h with rfl | rfl
  · exact ⟨hsw, Or.inl hsm⟩
  · have := Valid.one_le sm hsm
    refine ⟨hsw, Or.inr ⟨by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel]
    exact hsm

/-! ## Jones and HOMFLY-PT polynomials of skein trees -/

/-- `V(U_{r+1}) = (-q - q⁻¹)^r`, written recursively. -/
noncomputable def unlinkV : ℕ → LP
  | 0 => qm 0
  | r + 1 => -(qm 1 * unlinkV r) - qm (-1) * unlinkV r

/-- The Jones polynomial computed along a skein tree, in `q = t^{1/2}`:
`V(L₊) = q⁴ V(L₋) + (q³ - q) V(L₀)` and `V(L₋) = q⁻⁴ V(L₊) + (q⁻³ - q⁻¹) V(L₀)`. -/
noncomputable def jones : SkeinTree → LP
  | .leaf r => unlinkV (r - 1)
  | .node true sw sm => qm 4 * jones sw + qm 3 * jones sm - qm 1 * jones sm
  | .node false sw sm => qm (-4) * jones sw + qm (-3) * jones sm - qm (-1) * jones sm

/-- `P(U_{r+1}) = ((a - a⁻¹) / z)^r`, written recursively. -/
noncomputable def unlinkP : ℕ → LP2
  | 0 => mon 0 0
  | r + 1 => mon 1 (-1) * unlinkP r - mon (-1) (-1) * unlinkP r

/-- The HOMFLY-PT polynomial computed along a skein tree (Convention 1.2):
`P(L₊) = a⁻² P(L₋) + a⁻¹ z P(L₀)` and `P(L₋) = a² P(L₊) - a z P(L₀)`. -/
noncomputable def homfly : SkeinTree → LP2
  | .leaf r => unlinkP (r - 1)
  | .node true sw sm => mon (-2) 0 * homfly sw + mon (-1) 1 * homfly sm
  | .node false sw sm => mon 2 0 * homfly sw - mon 1 1 * homfly sm

theorem jones_leaf (r : ℕ) : jones (.leaf r) = unlinkV (r - 1) := rfl

theorem jones_node_true (sw sm : SkeinTree) :
    jones (.node true sw sm) = qm 4 * jones sw + qm 3 * jones sm - qm 1 * jones sm := rfl

theorem jones_node_false (sw sm : SkeinTree) :
    jones (.node false sw sm) = qm (-4) * jones sw + qm (-3) * jones sm - qm (-1) * jones sm :=
  rfl

theorem homfly_leaf (r : ℕ) : homfly (.leaf r) = unlinkP (r - 1) := rfl

theorem homfly_node_true (sw sm : SkeinTree) :
    homfly (.node true sw sm) = mon (-2) 0 * homfly sw + mon (-1) 1 * homfly sm := rfl

theorem homfly_node_false (sw sm : SkeinTree) :
    homfly (.node false sw sm) = mon 2 0 * homfly sw - mon 1 1 * homfly sm := rfl

/-- Jones skein relation `t⁻¹ V(L₊) - t V(L₋) = (t^{1/2} - t^{-1/2}) V(L₀)` at a positive
crossing (root is `L₊`, switched child is `L₋`). -/
theorem jones_skein_positive (sw sm : SkeinTree) :
    qm (-2) * jones (.node true sw sm) - qm 2 * jones sw = (qm 1 - qm (-1)) * jones sm := by
  rw [jones_node_true]
  simp only [mul_add, mul_sub, sub_mul, ← mul_assoc, qm_mul_qm, Int.reduceAdd]
  abel

/-- Jones skein relation at a negative crossing (switched child is `L₊`, root is `L₋`). -/
theorem jones_skein_negative (sw sm : SkeinTree) :
    qm (-2) * jones sw - qm 2 * jones (.node false sw sm) = (qm 1 - qm (-1)) * jones sm := by
  rw [jones_node_false]
  simp only [mul_add, mul_sub, sub_mul, ← mul_assoc, qm_mul_qm, Int.reduceAdd]
  abel

/-- HOMFLY-PT skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` at a positive crossing. -/
theorem homfly_skein_positive (sw sm : SkeinTree) :
    mon 1 0 * homfly (.node true sw sm) - mon (-1) 0 * homfly sw = mon 0 1 * homfly sm := by
  rw [homfly_node_true]
  simp only [mul_add, ← mul_assoc, mon_mul_mon, Int.reduceAdd]
  abel

/-- HOMFLY-PT skein relation at a negative crossing. -/
theorem homfly_skein_negative (sw sm : SkeinTree) :
    mon 1 0 * homfly sw - mon (-1) 0 * homfly (.node false sw sm) = mon 0 1 * homfly sm := by
  rw [homfly_node_false]
  simp only [mul_sub, ← mul_assoc, mon_mul_mon, Int.reduceAdd]
  abel

theorem unlinkV_eq_pow (r : ℕ) : unlinkV r = (-qm 1 - qm (-1)) ^ r := by
  induction r with
  | zero => rw [unlinkV, pow_zero, qm_zero]
  | succ r ih => rw [unlinkV, ih, pow_succ]; ring

/-- `P(U_{r+1}) = (a z⁻¹ - a⁻¹ z⁻¹)^r = ((a - a⁻¹) / z)^r`. -/
theorem unlinkP_eq_pow (r : ℕ) : unlinkP r = (mon 1 (-1) - mon (-1) (-1)) ^ r := by
  induction r with
  | zero => rw [unlinkP, pow_zero, mon_zero]
  | succ r ih => rw [unlinkP, ih, pow_succ]; ring

theorem jones_leaf_one : jones (.leaf 1) = qm 0 := rfl

theorem jones_leaf_two : jones (.leaf 2) = -qm 1 - qm (-1) := by
  show -(qm 1 * qm 0) - qm (-1) * qm 0 = _
  rw [qm_mul_qm, qm_mul_qm, add_zero, add_zero]

theorem homfly_leaf_one : homfly (.leaf 1) = mon 0 0 := rfl

theorem homfly_leaf_two : homfly (.leaf 2) = mon 1 (-1) - mon (-1) (-1) := by
  show mon 1 (-1) * mon 0 0 - mon (-1) (-1) * mon 0 0 = _
  simp only [mon_mul_mon, add_zero]

theorem coeff_jones_true (sw sm : SkeinTree) (n : ℤ) :
    (jones (.node true sw sm)).coeff n =
      (jones sw).coeff (n - 4) + (jones sm).coeff (n - 3) - (jones sm).coeff (n - 1) := by
  rw [jones_node_true, cSub, cAdd, coeff_qm_mul, coeff_qm_mul, coeff_qm_mul]

theorem coeff_jones_false (sw sm : SkeinTree) (n : ℤ) :
    (jones (.node false sw sm)).coeff n =
      (jones sw).coeff (n + 4) + (jones sm).coeff (n + 3) - (jones sm).coeff (n + 1) := by
  rw [jones_node_false, cSub, cAdd, coeff_qm_mul, coeff_qm_mul, coeff_qm_mul]
  simp only [sub_neg_eq_add]

theorem coeff_homfly_true (sw sm : SkeinTree) (x y : ℤ) :
    (homfly (.node true sw sm)).coeff (x, y) =
      (homfly sw).coeff (x + 2, y) + (homfly sm).coeff (x + 1, y - 1) := by
  rw [homfly_node_true, cAdd, coeff_mon_mul, coeff_mon_mul]
  simp only [sub_neg_eq_add, sub_zero]

theorem coeff_homfly_false (sw sm : SkeinTree) (x y : ℤ) :
    (homfly (.node false sw sm)).coeff (x, y) =
      (homfly sw).coeff (x - 2, y) - (homfly sm).coeff (x - 1, y - 1) := by
  rw [homfly_node_false, cSub, coeff_mon_mul, coeff_mon_mul, sub_zero]

theorem coeff_unlinkV_succ (r : ℕ) (n : ℤ) :
    (unlinkV (r + 1)).coeff n = -(unlinkV r).coeff (n - 1) - (unlinkV r).coeff (n + 1) := by
  rw [unlinkV, cSub, cNeg, coeff_qm_mul, coeff_qm_mul, sub_neg_eq_add]

theorem coeff_unlinkP_succ (r : ℕ) (x y : ℤ) :
    (unlinkP (r + 1)).coeff (x, y) =
      (unlinkP r).coeff (x - 1, y + 1) - (unlinkP r).coeff (x + 1, y + 1) := by
  rw [unlinkP, cSub, coeff_mon_mul, coeff_mon_mul]
  simp only [sub_neg_eq_add]

theorem leafOne_supp : SuppIn (jones (.leaf 1)) 0 0 := qm0_supp

theorem leafOne_at : CoeffAt (jones (.leaf 1)) 0 1 := fun n hn => by
  rw [jones_leaf_one, coeff_qm, if_pos hn]

theorem leafTwo_supp : SuppIn (jones (.leaf 2)) (-1) 1 := fun n hn => by
  have h1 : (qm 1).coeff n = 0 := by rw [coeff_qm, if_neg (show ¬ n = 1 by omega)]
  have h2 : (qm (-1)).coeff n = 0 := by rw [coeff_qm, if_neg (show ¬ n = -1 by omega)]
  rw [jones_leaf_two, cSub, cNeg]
  omega

theorem leafTwo_at_one : CoeffAt (jones (.leaf 2)) 1 (-1) := fun n hn => by
  have h1 : (qm 1).coeff n = 1 := by rw [coeff_qm, if_pos hn]
  have h2 : (qm (-1)).coeff n = 0 := by rw [coeff_qm, if_neg (show ¬ n = -1 by omega)]
  rw [jones_leaf_two, cSub, cNeg]
  omega

/-! ## Universal degree bounds (replacement theorem) -/

theorem suppIn_unlinkV : ∀ r : ℕ, SuppIn (unlinkV r) (-(r : ℤ)) r
  | 0 => fun n hn => by rw [unlinkV, coeff_qm, if_neg (show ¬ n = 0 by omega)]
  | r + 1 => fun n hn => by
    have h1 := suppIn_unlinkV r (n - 1) (by omega)
    have h2 := suppIn_unlinkV r (n + 1) (by omega)
    rw [coeff_unlinkV_succ]
    omega

/-- Degree bound for links: a valid skein tree of depth `d` for a `c`-component link has all
`q`-exponents of `V` in `[-(4d + c - 1), 4d + c - 1]`, i.e. `|deg_t| ≤ 2d + (c - 1)/2`. -/
theorem jones_suppIn : ∀ (T : SkeinTree) (c : ℕ), Valid c T →
    SuppIn (jones T) (-(4 * (T.depth : ℤ) + c - 1)) (4 * (T.depth : ℤ) + c - 1)
  | .leaf r, c, h => by
    obtain ⟨hrc, hc⟩ := h
    intro n hn
    rw [depth_leaf] at hn
    exact suppIn_unlinkV (r - 1) n (by omega)
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    have ihsw := jones_suppIn sw c hsw
    have d1 := depth_sw_le ε sw sm
    have d2 := depth_sm_le ε sw sm
    intro n hn
    rcases hsm with hsm | ⟨hc2, hsm⟩
    · have ihsm := jones_suppIn sm (c + 1) hsm
      cases ε
      · rw [coeff_jones_false]
        have e1 := ihsw (n + 4) (by omega)
        have e2 := ihsm (n + 3) (by omega)
        have e3 := ihsm (n + 1) (by omega)
        omega
      · rw [coeff_jones_true]
        have e1 := ihsw (n - 4) (by omega)
        have e2 := ihsm (n - 3) (by omega)
        have e3 := ihsm (n - 1) (by omega)
        omega
    · have ihsm := jones_suppIn sm (c - 1) hsm
      cases ε
      · rw [coeff_jones_false]
        have e1 := ihsw (n + 4) (by omega)
        have e2 := ihsm (n + 3) (by omega)
        have e3 := ihsm (n + 1) (by omega)
        omega
      · rw [coeff_jones_true]
        have e1 := ihsw (n - 4) (by omega)
        have e2 := ihsm (n - 3) (by omega)
        have e3 := ihsm (n - 1) (by omega)
        omega

theorem valid_two_of_knot {ε : Bool} {sw sm : SkeinTree} (h : Valid 1 (.node ε sw sm)) :
    Valid 1 sw ∧ Valid 2 sm := by
  obtain ⟨hsw, hsm⟩ := h
  rcases hsm with hsm | ⟨hc, _⟩
  · exact ⟨hsw, hsm⟩
  · omega

/-- Knot refinement: a valid knot tree of depth `d ≥ 1` has `q`-span at most `8d - 4`. -/
theorem knot_spanQ_le (T : SkeinTree) (h : Valid 1 T) (hd : 1 ≤ T.depth) :
    spanQ (jones T) ≤ 8 * (T.depth : ℤ) - 4 := by
  cases T with
  | leaf _ => exact absurd hd (Nat.not_succ_le_zero 0)
  | node ε sw sm =>
    obtain ⟨hsw, hsm⟩ := valid_two_of_knot h
    have d1 := depth_sw_le ε sw sm
    have d2 := depth_sm_le ε sw sm
    have ih1 := jones_suppIn sw 1 hsw
    have ih2 := jones_suppIn sm 2 hsm
    cases ε
    · have hV : SuppIn (jones (.node false sw sm))
          (-4 * ((node false sw sm).depth : ℤ)) (4 * ((node false sw sm).depth : ℤ) - 4) :=
        fun n hn => by
          rw [coeff_jones_false]
          have e1 := ih1 (n + 4) (by omega)
          have e2 := ih2 (n + 3) (by omega)
          have e3 := ih2 (n + 1) (by omega)
          omega
      exact (spanQ_le hV (by omega)).trans (by omega)
    · have hV : SuppIn (jones (.node true sw sm))
          (4 - 4 * ((node true sw sm).depth : ℤ)) (4 * ((node true sw sm).depth : ℤ)) :=
        fun n hn => by
          rw [coeff_jones_true]
          have e1 := ih1 (n - 4) (by omega)
          have e2 := ih2 (n - 3) (by omega)
          have e3 := ih2 (n - 1) (by omega)
          omega
      exact (spanQ_le hV (by omega)).trans (by omega)

/-- `spV_t(K) ≤ 4 d - 2` for every valid knot tree of depth `d ≥ 1`. -/
theorem knot_spV_le (T : SkeinTree) (h : Valid 1 T) (hd : 1 ≤ T.depth) :
    spV (jones T) ≤ 4 * (T.depth : ℤ) - 2 := by
  have := knot_spanQ_le T h hd
  unfold spV
  omega

/-- Every valid knot tree of depth at most one computes `V = 1`. -/
theorem jones_knot_depth_le_one : ∀ T : SkeinTree, Valid 1 T → T.depth ≤ 1 → jones T = qm 0
  | .leaf r, h, _ => by
    obtain ⟨rfl, _⟩ := h
    rfl
  | .node ε sw sm, h, hd => by
    obtain ⟨hsw, hsm⟩ := valid_two_of_knot h
    have h1 := depth_sw_le ε sw sm
    have h2 := depth_sm_le ε sw sm
    have esw : sw = .leaf 1 := by
      cases sw with
      | leaf r =>
        obtain ⟨rfl, _⟩ := hsw
        rfl
      | node a b c =>
        have := depth_sw_le a b c
        omega
    have esm : sm = .leaf 2 := by
      cases sm with
      | leaf r =>
        obtain ⟨rfl, _⟩ := hsm
        rfl
      | node a b c =>
        have := depth_sw_le a b c
        omega
    subst esw esm
    cases ε
    · rw [jones_node_false, jones_leaf_one, jones_leaf_two]
      lp_norm
    · rw [jones_node_true, jones_leaf_one, jones_leaf_two]
      lp_norm

/-- Valid two-component trees of depth at most one have `V` supported in `[-1, 5]` or
`[-5, 1]`. -/
theorem link2_depth_le_one (T : SkeinTree) (h : Valid 2 T) (hd : T.depth ≤ 1) :
    SuppIn (jones T) (-1) 5 ∨ SuppIn (jones T) (-5) 1 := by
  cases T with
  | leaf r =>
    obtain ⟨rfl, -⟩ := h
    exact Or.inl (leafTwo_supp.mono le_rfl (by norm_num))
  | node ε sw sm =>
    obtain ⟨hsw, hsm⟩ := h
    have d1 := depth_sw_le ε sw sm
    have d2 := depth_sm_le ε sw sm
    have hswS : SuppIn (jones sw) (-1) 1 := by
      cases sw with
      | leaf r =>
        obtain ⟨rfl, -⟩ := hsw
        exact leafTwo_supp
      | node a b c =>
        have := depth_sw_le a b c
        omega
    have hsmS : SuppIn (jones sm) (-2) 2 := by
      cases sm with
      | leaf r =>
        have hr : r = 1 ∨ r = 3 := by
          rcases hsm with ⟨hr, -⟩ | ⟨-, hr, -⟩
          · omega
          · omega
        exact (suppIn_unlinkV (r - 1)).mono (by omega) (by omega)
      | node a b c =>
        have := depth_sw_le a b c
        omega
    cases ε
    · right
      intro n hn
      rw [coeff_jones_false]
      have e1 := hswS (n + 4) (by omega)
      have e2 := hsmS (n + 3) (by omega)
      have e3 := hsmS (n + 1) (by omega)
      omega
    · left
      intro n hn
      rw [coeff_jones_true]
      have e1 := hswS (n - 4) (by omega)
      have e2 := hsmS (n - 3) (by omega)
      have e3 := hsmS (n - 1) (by omega)
      omega

/-- Exact boundary: candidate (c7) holds for every valid knot tree of depth at most two,
`spanQ V ≤ 4 d`, i.e. `spV_t ≤ 2 d`. -/
theorem knot_spanQ_depth_le_two (T : SkeinTree) (h : Valid 1 T) (hd : T.depth ≤ 2) :
    spanQ (jones T) ≤ 4 * (T.depth : ℤ) := by
  by_cases h1 : T.depth ≤ 1
  · rw [jones_knot_depth_le_one T h h1]
    exact (spanQ_le qm0_supp le_rfl).trans (by omega)
  · cases T with
    | leaf _ => exact absurd (Nat.zero_le 1) h1
    | node ε sw sm =>
      obtain ⟨hsw, hsm⟩ := valid_two_of_knot h
      have d1 := depth_sw_le ε sw sm
      have d2 := depth_sm_le ε sw sm
      have hJ : jones sw = qm 0 := jones_knot_depth_le_one sw hsw (by omega)
      have hdepth : (node ε sw sm).depth = 2 := by omega
      rw [hdepth]
      rcases link2_depth_le_one sm hsm (by omega) with hS | hS
      · cases ε
        · have hV : SuppIn (jones (.node false sw sm)) (-4) 4 := fun n hn => by
            rw [coeff_jones_false, hJ]
            have e1 := qm0_supp (n + 4) (by omega)
            have e2 := hS (n + 3) (by omega)
            have e3 := hS (n + 1) (by omega)
            omega
          exact (spanQ_le hV (by norm_num)).trans (by norm_num)
        · have hV : SuppIn (jones (.node true sw sm)) 0 8 := fun n hn => by
            rw [coeff_jones_true, hJ]
            have e1 := qm0_supp (n - 4) (by omega)
            have e2 := hS (n - 3) (by omega)
            have e3 := hS (n - 1) (by omega)
            omega
          exact (spanQ_le hV (by norm_num)).trans (by norm_num)
      · cases ε
        · have hV : SuppIn (jones (.node false sw sm)) (-8) 0 := fun n hn => by
            rw [coeff_jones_false, hJ]
            have e1 := qm0_supp (n + 4) (by omega)
            have e2 := hS (n + 3) (by omega)
            have e3 := hS (n + 1) (by omega)
            omega
          exact (spanQ_le hV (by norm_num)).trans (by norm_num)
        · have hV : SuppIn (jones (.node true sw sm)) (-4) 4 := fun n hn => by
            rw [coeff_jones_true, hJ]
            have e1 := qm0_supp (n - 4) (by omega)
            have e2 := hS (n - 3) (by omega)
            have e3 := hS (n - 1) (by omega)
            omega
          exact (spanQ_le hV (by norm_num)).trans (by norm_num)

/-! ## Leading `z`-coefficient obstruction (source, Theorem 3.1 and Corollary 3.3) -/

theorem unlinkP_zdeg : ∀ (r : ℕ) (x y : ℤ), -(r : ℤ) < y → (unlinkP r).coeff (x, y) = 0
  | 0, x, y, hy => by
    rw [unlinkP, coeff_mon, if_neg (show ¬ (x = 0 ∧ y = 0) by omega)]
  | r + 1, x, y, hy => by
    rw [coeff_unlinkP_succ, unlinkP_zdeg r (x - 1) (y + 1) (by omega),
      unlinkP_zdeg r (x + 1) (y + 1) (by omega), sub_zero]

/-- `deg_z P ≤ depth`. -/
theorem homfly_zdeg : ∀ (T : SkeinTree) (x y : ℤ), (T.depth : ℤ) < y → (homfly T).coeff (x, y) = 0
  | .leaf r, x, y, hy => by
    rw [depth_leaf] at hy
    exact unlinkP_zdeg (r - 1) x y (by omega)
  | .node true sw sm, x, y, hy => by
    have h1 := depth_sw_le true sw sm
    have h2 := depth_sm_le true sw sm
    rw [coeff_homfly_true, homfly_zdeg sw (x + 2) y (by omega),
      homfly_zdeg sm (x + 1) (y - 1) (by omega), add_zero]
  | .node false sw sm, x, y, hy => by
    have h1 := depth_sw_le false sw sm
    have h2 := depth_sm_le false sw sm
    rw [coeff_homfly_false, homfly_zdeg sw (x - 2) y (by omega),
      homfly_zdeg sm (x - 1) (y - 1) (by omega), sub_zero]

/-- Theorem 3.1 of the source: if `T` has depth at most `d`, then `[z^d] P` is `0` or a signed
monomial `(-1)^q a^{2q - d}` with `0 ≤ q ≤ d`. -/
theorem leading_z_coeff : ∀ (T : SkeinTree) (d : ℕ), T.depth ≤ d →
    (∀ i : ℤ, (homfly T).coeff (i, (d : ℤ)) = 0) ∨
    ∃ q : ℕ, q ≤ d ∧ ∀ i : ℤ,
      (homfly T).coeff (i, (d : ℤ)) = if i = 2 * (q : ℤ) - d then (-1) ^ q else 0
  | .leaf r, d, _ => by
    by_cases h : d = 0 ∧ r - 1 = 0
    · obtain ⟨rfl, hr⟩ := h
      refine Or.inr ⟨0, le_rfl, fun i => ?_⟩
      rw [homfly_leaf, hr, unlinkP, coeff_mon]
      simp
    · exact Or.inl fun i => by
        rw [homfly_leaf]
        exact unlinkP_zdeg (r - 1) i d (by omega)
  | .node ε sw sm, d, hd => by
    have h1 := depth_sw_le ε sw sm
    have h2 := depth_sm_le ε sw sm
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hz : ∀ x, (homfly sw).coeff (x, ((d + 1 : ℕ) : ℤ)) = 0 :=
      fun x => homfly_zdeg sw x _ (by omega)
    have hcast : ((d + 1 : ℕ) : ℤ) - 1 = d := by push_cast; ring
    rcases leading_z_coeff sm d (by omega) with h0 | ⟨q, hq, hc⟩
    · left
      intro i
      cases ε
      · rw [coeff_homfly_false, hz, hcast, h0, sub_zero]
      · rw [coeff_homfly_true, hz, hcast, h0, add_zero]
    · cases ε
      · refine Or.inr ⟨q + 1, by omega, fun i => ?_⟩
        rw [coeff_homfly_false, hz, hcast, hc, zero_sub]
        split_ifs <;> omega
      · refine Or.inr ⟨q, by omega, fun i => ?_⟩
        rw [coeff_homfly_true, hz, hcast, hc, zero_add]
        split_ifs <;> first | rfl | omega

/-! ## Pretzel skein trees

`torusTree m` resolves the antiparallel torus link `T(2, 2m)` (`P(x, y)` with `x + y = 2m`),
`threeTree b a` resolves `P(-(2a+1), 1, 2b+1)`, `fourTree0 b a` resolves `P(-1, -(2a+1), 1, 2b+1)`,
`fourTree a2 b a1` resolves `P(-(2a1+1), -(2a2+1), 1, 2b+1)`, and `fiveTree a2 a3 b a1`
resolves `P(-(2a1+1), -(2a2+1), -(2a3+1), 1, 2b+1)` (`fiveTree0`, `fiveTree00`: `a1 = 0`,
`a1 = a2 = 0`). Each internal vertex resolves one crossing of a negative column. -/

def torusTree : ℕ → SkeinTree
  | 0 => .leaf 2
  | m + 1 => .node true (torusTree m) (.leaf 1)

def torusTreeNeg : ℕ → SkeinTree
  | 0 => .leaf 2
  | m + 1 => .node false (torusTreeNeg m) (.leaf 1)

def threeTree (b : ℕ) : ℕ → SkeinTree
  | 0 => .leaf 1
  | a + 1 => .node false (threeTree b a) (torusTree (b + 1))

def fourTree0 (b : ℕ) : ℕ → SkeinTree
  | 0 => torusTree b
  | a + 1 => .node false (fourTree0 b a) (.leaf 1)

def fourTree (a2 b : ℕ) : ℕ → SkeinTree
  | 0 => fourTree0 b a2
  | a1 + 1 => .node false (fourTree a2 b a1) (threeTree b a2)

def fiveTree00 (b : ℕ) : ℕ → SkeinTree
  | 0 => .node false (.leaf 1) (torusTree b)
  | a3 + 1 => .node false (fiveTree00 b a3) (torusTree b)

def fiveTree0 (a3 b : ℕ) : ℕ → SkeinTree
  | 0 => fiveTree00 b a3
  | a2 + 1 => .node false (fiveTree0 a3 b a2) (fourTree0 b a3)

def fiveTree (a2 a3 b : ℕ) : ℕ → SkeinTree
  | 0 => fiveTree0 a3 b a2
  | a1 + 1 => .node false (fiveTree a2 a3 b a1) (fourTree a3 b a2)

/-- The skein tree for `K(a1, a2, a3, b) = P(-(2a1+1), -(2a2+1), -(2a3+1), 1, 2b+1)`. -/
def familyTree (a1 a2 a3 b : ℕ) : SkeinTree := fiveTree a2 a3 b a1

/-- The skein tree for `K = P(-3, -3, -3, 1, 3)`. -/
def kTree : SkeinTree := familyTree 1 1 1 1

theorem depth_torus : ∀ m, (torusTree m).depth ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => depth_node_le (depth_torus m) (Nat.zero_le _)

theorem depth_three (b : ℕ) : ∀ a, (threeTree b a).depth ≤ a + b + 1
  | 0 => Nat.zero_le _
  | a + 1 => (depth_node_le (k := a + b + 1) (depth_three b a)
      ((depth_torus (b + 1)).trans (by omega))).trans (by omega)

theorem depth_four0 (b : ℕ) : ∀ a, (fourTree0 b a).depth ≤ a + b
  | 0 => (depth_torus b).trans (by omega)
  | a + 1 => (depth_node_le (k := a + b) (depth_four0 b a) (Nat.zero_le _)).trans (by omega)

theorem depth_four (a2 b : ℕ) : ∀ a1, (fourTree a2 b a1).depth ≤ a1 + a2 + b + 1
  | 0 => (depth_four0 b a2).trans (by omega)
  | a1 + 1 => (depth_node_le (k := a1 + a2 + b + 1) (depth_four a2 b a1)
      ((depth_three b a2).trans (by omega))).trans (by omega)

theorem depth_five00 (b : ℕ) : ∀ a3, (fiveTree00 b a3).depth ≤ a3 + b + 1
  | 0 => (depth_node_le (k := b) (Nat.zero_le _) (depth_torus b)).trans (by omega)
  | a3 + 1 => (depth_node_le (k := a3 + b + 1) (depth_five00 b a3)
      ((depth_torus b).trans (by omega))).trans (by omega)

theorem depth_five0 (a3 b : ℕ) : ∀ a2, (fiveTree0 a3 b a2).depth ≤ a2 + a3 + b + 1
  | 0 => (depth_five00 b a3).trans (by omega)
  | a2 + 1 => (depth_node_le (k := a2 + a3 + b + 1) (depth_five0 a3 b a2)
      ((depth_four0 b a3).trans (by omega))).trans (by omega)

theorem depth_five (a2 a3 b : ℕ) : ∀ a1, (fiveTree a2 a3 b a1).depth ≤ a1 + a2 + a3 + b + 1
  | 0 => (depth_five0 a3 b a2).trans (by omega)
  | a1 + 1 => (depth_node_le (k := a1 + a2 + a3 + b + 1) (depth_five a2 a3 b a1)
      ((depth_four a3 b a2).trans (by omega))).trans (by omega)

/-- The family tree has depth at most `a1 + a2 + a3 + b + 1`. -/
theorem family_depth_le (a1 a2 a3 b : ℕ) :
    (familyTree a1 a2 a3 b).depth ≤ a1 + a2 + a3 + b + 1 :=
  depth_five a2 a3 b a1

theorem valid_torus : ∀ m, Valid 2 (torusTree m)
  | 0 => valid_leaf 2 (by norm_num)
  | m + 1 => valid_node true (valid_torus m) (valid_leaf 1 le_rfl) (Or.inr rfl)

theorem valid_three (b : ℕ) : ∀ a, Valid 1 (threeTree b a)
  | 0 => valid_leaf 1 le_rfl
  | a + 1 => valid_node false (valid_three b a) (valid_torus (b + 1)) (Or.inl rfl)

theorem valid_four0 (b : ℕ) : ∀ a, Valid 2 (fourTree0 b a)
  | 0 => valid_torus b
  | a + 1 => valid_node false (valid_four0 b a) (valid_leaf 1 le_rfl) (Or.inr rfl)

theorem valid_four (a2 b : ℕ) : ∀ a1, Valid 2 (fourTree a2 b a1)
  | 0 => valid_four0 b a2
  | a1 + 1 => valid_node false (valid_four a2 b a1) (valid_three b a2) (Or.inr rfl)

theorem valid_five00 (b : ℕ) : ∀ a3, Valid 1 (fiveTree00 b a3)
  | 0 => valid_node false (valid_leaf 1 le_rfl) (valid_torus b) (Or.inl rfl)
  | a3 + 1 => valid_node false (valid_five00 b a3) (valid_torus b) (Or.inl rfl)

theorem valid_five0 (a3 b : ℕ) : ∀ a2, Valid 1 (fiveTree0 a3 b a2)
  | 0 => valid_five00 b a3
  | a2 + 1 => valid_node false (valid_five0 a3 b a2) (valid_four0 b a3) (Or.inl rfl)

theorem valid_five (a2 a3 b : ℕ) : ∀ a1, Valid 1 (fiveTree a2 a3 b a1)
  | 0 => valid_five0 a3 b a2
  | a1 + 1 => valid_node false (valid_five a2 a3 b a1) (valid_four a3 b a2) (Or.inl rfl)

theorem valid_family (a1 a2 a3 b : ℕ) : Valid 1 (familyTree a1 a2 a3 b) := valid_five a2 a3 b a1

/-! ### Extreme Jones terms along the pretzel trees -/

theorem torus_supp : ∀ m : ℕ, SuppIn (jones (torusTree m)) (-1) (4 * (m : ℤ) + 1) ∧
    CoeffAt (jones (torusTree m)) (4 * (m : ℤ) + 1) (-1)
  | 0 => ⟨leafTwo_supp.mono le_rfl (by norm_num), fun n hn => leafTwo_at_one n (by omega)⟩
  | m + 1 => by
    obtain ⟨hS, hT⟩ := torus_supp m
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [show torusTree (m + 1) = .node true (torusTree m) (.leaf 1) from rfl, coeff_jones_true]
      have e1 := hS (n - 4) (by omega)
      have e2 := leafOne_supp (n - 3) (by omega)
      have e3 := leafOne_supp (n - 1) (by omega)
      omega
    · rw [show torusTree (m + 1) = .node true (torusTree m) (.leaf 1) from rfl, coeff_jones_true]
      have e1 := hT (n - 4) (by omega)
      have e2 := leafOne_supp (n - 3) (by omega)
      have e3 := leafOne_supp (n - 1) (by omega)
      omega

theorem torus_supp_pos (m : ℕ) : SuppIn (jones (torusTree (m + 1))) 1 (4 * (m : ℤ) + 5) := by
  intro n hn
  obtain ⟨hS, -⟩ := torus_supp m
  rw [show torusTree (m + 1) = .node true (torusTree m) (.leaf 1) from rfl, coeff_jones_true]
  have e1 := hS (n - 4) (by omega)
  have e2 := leafOne_supp (n - 3) (by omega)
  have e3 := leafOne_supp (n - 1) (by omega)
  omega

theorem torusNeg_supp : ∀ m : ℕ, SuppIn (jones (torusTreeNeg m)) (-(4 * (m : ℤ) + 1)) 1
  | 0 => leafTwo_supp.mono (by norm_num) le_rfl
  | m + 1 => fun n hn => by
    have hS := torusNeg_supp m
    rw [show torusTreeNeg (m + 1) = .node false (torusTreeNeg m) (.leaf 1) from rfl,
      coeff_jones_false]
    have e1 := hS (n + 4) (by omega)
    have e2 := leafOne_supp (n + 3) (by omega)
    have e3 := leafOne_supp (n + 1) (by omega)
    omega

/-- Undoing one positive full twist with one negative one. -/
theorem neg_step_pos_step (J : LP) :
    qm (-4) * (qm 4 * J + qm 3 * qm 0 - qm 1 * qm 0) + qm (-3) * qm 0 - qm (-1) * qm 0 = J := by
  lp_norm

theorem jones_four0_le (b : ℕ) : ∀ a, a ≤ b → jones (fourTree0 b a) = jones (torusTree (b - a))
  | 0, _ => rfl
  | a + 1, h => by
    obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - (a + 1), by omega⟩
    rw [show fourTree0 b (a + 1) = .node false (fourTree0 b a) (.leaf 1) from rfl,
      jones_node_false, jones_four0_le b a (by omega), hk,
      show torusTree (k + 1) = .node true (torusTree k) (.leaf 1) from rfl, jones_node_true,
      show b - (a + 1) = k by omega, jones_leaf_one, neg_step_pos_step]

theorem jones_four0_ge (b : ℕ) : ∀ a, b ≤ a →
    jones (fourTree0 b a) = jones (torusTreeNeg (a - b))
  | 0, h => by
    obtain rfl : b = 0 := by omega
    rfl
  | a + 1, h => by
    rcases Nat.lt_or_ge a b with hab | hab
    · rw [jones_four0_le b (a + 1) (by omega), show b - (a + 1) = 0 by omega,
        show a + 1 - b = 0 by omega]
      rfl
    · rw [show fourTree0 b (a + 1) = .node false (fourTree0 b a) (.leaf 1) from rfl,
        show a + 1 - b = (a - b) + 1 by omega,
        show torusTreeNeg (a - b + 1) = .node false (torusTreeNeg (a - b)) (.leaf 1) from rfl,
        jones_node_false, jones_node_false, jones_four0_ge b a hab]

theorem four0_supp (b a : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    SuppIn (jones (fourTree0 b a)) (3 - 4 * (a : ℤ)) (4 * (b : ℤ) - 3) := by
  rcases le_total a b with h | h
  · rw [jones_four0_le b a h]
    exact (torus_supp (b - a)).1.mono (by omega) (by omega)
  · rw [jones_four0_ge b a h]
    exact (torusNeg_supp (a - b)).mono (by omega) (by omega)

theorem three_props (b : ℕ) : ∀ a : ℕ,
    SuppIn (jones (threeTree b (a + 1))) (-4 * (a : ℤ) - 4) (4 * (b : ℤ) + 4) ∧
    CoeffAt (jones (threeTree b (a + 1))) (-4 * (a : ℤ) - 4) 1 ∧
    CoeffAt (jones (threeTree b (a + 1))) (4 * (b : ℤ) + 4) 1
  | 0 => by
    have hA := torus_supp_pos b
    have hT := (torus_supp (b + 1)).2
    have e : threeTree b (0 + 1) = .node false (.leaf 1) (torusTree (b + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := leafOne_supp (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := leafOne_at (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := leafOne_supp (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hT (n + 1) (by omega)
      omega
  | a + 1 => by
    have hA := torus_supp_pos b
    have hT := (torus_supp (b + 1)).2
    obtain ⟨hS, hlo, -⟩ := three_props b a
    have e : threeTree b (a + 1 + 1) =
        .node false (threeTree b (a + 1)) (torusTree (b + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := hS (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := hlo (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := hS (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hT (n + 1) (by omega)
      omega

theorem four_props (a2 b : ℕ) : ∀ a1 : ℕ,
    SuppIn (jones (fourTree (a2 + 1) (b + 1) (a1 + 1)))
      (-4 * (a1 : ℤ) - 4 * a2 - 7) (4 * (b : ℤ) + 7) ∧
    CoeffAt (jones (fourTree (a2 + 1) (b + 1) (a1 + 1))) (-4 * (a1 : ℤ) - 4 * a2 - 7) 1 ∧
    CoeffAt (jones (fourTree (a2 + 1) (b + 1) (a1 + 1))) (4 * (b : ℤ) + 7) (-1)
  | 0 => by
    have hC := four0_supp (b + 1) (a2 + 1) (by omega) (by omega)
    obtain ⟨hB, hBlo, hBhi⟩ := three_props (b + 1) a2
    have e : fourTree (a2 + 1) (b + 1) (0 + 1) =
        .node false (fourTree0 (b + 1) (a2 + 1)) (threeTree (b + 1) (a2 + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := hC (n + 4) (by omega)
      have e2 := hB (n + 3) (by omega)
      have e3 := hB (n + 1) (by omega)
      omega
    · have e1 := hC (n + 4) (by omega)
      have e2 := hBlo (n + 3) (by omega)
      have e3 := hB (n + 1) (by omega)
      omega
    · have e1 := hC (n + 4) (by omega)
      have e2 := hB (n + 3) (by omega)
      have e3 := hBhi (n + 1) (by omega)
      omega
  | a1 + 1 => by
    obtain ⟨hB, -, hBhi⟩ := three_props (b + 1) a2
    obtain ⟨hS, hlo, -⟩ := four_props a2 b a1
    have e : fourTree (a2 + 1) (b + 1) (a1 + 1 + 1) =
        .node false (fourTree (a2 + 1) (b + 1) (a1 + 1)) (threeTree (b + 1) (a2 + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := hS (n + 4) (by omega)
      have e2 := hB (n + 3) (by omega)
      have e3 := hB (n + 1) (by omega)
      omega
    · have e1 := hlo (n + 4) (by omega)
      have e2 := hB (n + 3) (by omega)
      have e3 := hB (n + 1) (by omega)
      omega
    · have e1 := hS (n + 4) (by omega)
      have e2 := hB (n + 3) (by omega)
      have e3 := hBhi (n + 1) (by omega)
      omega

theorem five00_props (b : ℕ) : ∀ a3 : ℕ,
    SuppIn (jones (fiveTree00 (b + 1) a3)) (-4 * (a3 : ℤ) - 4) (4 * (b : ℤ) + 4) ∧
    CoeffAt (jones (fiveTree00 (b + 1) a3)) (-4 * (a3 : ℤ) - 4) 1 ∧
    CoeffAt (jones (fiveTree00 (b + 1) a3)) (4 * (b : ℤ) + 4) 1
  | 0 => by
    have hA := torus_supp_pos b
    have hT := (torus_supp (b + 1)).2
    have e : fiveTree00 (b + 1) 0 = .node false (.leaf 1) (torusTree (b + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := leafOne_supp (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := leafOne_at (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := leafOne_supp (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hT (n + 1) (by omega)
      omega
  | a3 + 1 => by
    have hA := torus_supp_pos b
    have hT := (torus_supp (b + 1)).2
    obtain ⟨hS, hlo, -⟩ := five00_props b a3
    have e : fiveTree00 (b + 1) (a3 + 1) =
        .node false (fiveTree00 (b + 1) a3) (torusTree (b + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := hS (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := hlo (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hA (n + 1) (by omega)
      omega
    · have e1 := hS (n + 4) (by omega)
      have e2 := hA (n + 3) (by omega)
      have e3 := hT (n + 1) (by omega)
      omega

theorem five0_props (a3 b : ℕ) : ∀ a2 : ℕ,
    SuppIn (jones (fiveTree0 (a3 + 1) (b + 1) a2))
      (-4 * (a2 : ℤ) - 4 * a3 - 8) (4 * (b : ℤ) + 4) ∧
    CoeffAt (jones (fiveTree0 (a3 + 1) (b + 1) a2)) (-4 * (a2 : ℤ) - 4 * a3 - 8) 1
  | 0 => by
    obtain ⟨hS, hlo, -⟩ := five00_props b (a3 + 1)
    exact ⟨hS.mono (by omega) le_rfl, fun n hn => hlo n (by omega)⟩
  | a2 + 1 => by
    have hC := four0_supp (b + 1) (a3 + 1) (by omega) (by omega)
    obtain ⟨hS, hlo⟩ := five0_props a3 b a2
    have e : fiveTree0 (a3 + 1) (b + 1) (a2 + 1) =
        .node false (fiveTree0 (a3 + 1) (b + 1) a2) (fourTree0 (b + 1) (a3 + 1)) := rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := hS (n + 4) (by omega)
      have e2 := hC (n + 3) (by omega)
      have e3 := hC (n + 1) (by omega)
      omega
    · have e1 := hlo (n + 4) (by omega)
      have e2 := hC (n + 3) (by omega)
      have e3 := hC (n + 1) (by omega)
      omega

theorem five_props (a2 a3 b : ℕ) : ∀ a1 : ℕ,
    SuppIn (jones (fiveTree (a2 + 1) (a3 + 1) (b + 1) a1))
      (-4 * (a1 : ℤ) - 4 * a2 - 4 * a3 - 12) (4 * (b : ℤ) + 6) ∧
    CoeffAt (jones (fiveTree (a2 + 1) (a3 + 1) (b + 1) a1))
      (-4 * (a1 : ℤ) - 4 * a2 - 4 * a3 - 12) 1
  | 0 => by
    obtain ⟨hS, hlo⟩ := five0_props a3 b (a2 + 1)
    exact ⟨hS.mono (by omega) (by omega), fun n hn => hlo n (by omega)⟩
  | a1 + 1 => by
    obtain ⟨hC, -, -⟩ := four_props a3 b a2
    obtain ⟨hS, hlo⟩ := five_props a2 a3 b a1
    have e : fiveTree (a2 + 1) (a3 + 1) (b + 1) (a1 + 1) =
        .node false (fiveTree (a2 + 1) (a3 + 1) (b + 1) a1) (fourTree (a3 + 1) (b + 1) (a2 + 1)) :=
      rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> rw [e, coeff_jones_false]
    · have e1 := hS (n + 4) (by omega)
      have e2 := hC (n + 3) (by omega)
      have e3 := hC (n + 1) (by omega)
      omega
    · have e1 := hlo (n + 4) (by omega)
      have e2 := hC (n + 3) (by omega)
      have e3 := hC (n + 1) (by omega)
      omega

theorem five_top (a2 a3 b a1 : ℕ) :
    CoeffAt (jones (fiveTree (a2 + 1) (a3 + 1) (b + 1) (a1 + 1))) (4 * (b : ℤ) + 6) 1 := by
  intro n hn
  obtain ⟨hC, -, hChi⟩ := four_props a3 b a2
  obtain ⟨hS, -⟩ := five_props a2 a3 b a1
  rw [show fiveTree (a2 + 1) (a3 + 1) (b + 1) (a1 + 1) =
      .node false (fiveTree (a2 + 1) (a3 + 1) (b + 1) a1) (fourTree (a3 + 1) (b + 1) (a2 + 1))
      from rfl, coeff_jones_false]
  have e1 := hS (n + 4) (by omega)
  have e2 := hC (n + 3) (by omega)
  have e3 := hChi (n + 1) (by omega)
  omega

theorem family_spanQ (a1 a2 a3 b : ℕ) :
    spanQ (jones (familyTree (a1 + 1) (a2 + 1) (a3 + 1) (b + 1))) =
      4 * ((a1 + a2 + a3 + b : ℕ) : ℤ) + 22 := by
  obtain ⟨hS, hlo⟩ := five_props a2 a3 b (a1 + 1)
  have htop := five_top a2 a3 b a1
  rw [show familyTree (a1 + 1) (a2 + 1) (a3 + 1) (b + 1) =
      fiveTree (a2 + 1) (a3 + 1) (b + 1) (a1 + 1) from rfl,
    spanQ_eq hS (by rw [hlo _ rfl]; norm_num) (by rw [htop _ rfl]; norm_num)]
  push_cast
  ring

/-- Exact Jones span of the four-parameter family:
`spV_t(K(a1, a2, a3, b)) = 2 (a1 + a2 + a3 + b) + 3` for `a1, a2, a3, b ≥ 1`. -/
theorem family_spV (a1 a2 a3 b : ℕ) (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (hb : 1 ≤ b) :
    spV (jones (familyTree a1 a2 a3 b)) = 2 * ((a1 + a2 + a3 + b : ℕ) : ℤ) + 3 := by
  obtain ⟨a1, rfl⟩ : ∃ k, a1 = k + 1 := ⟨a1 - 1, by omega⟩
  obtain ⟨a2, rfl⟩ : ∃ k, a2 = k + 1 := ⟨a2 - 1, by omega⟩
  obtain ⟨a3, rfl⟩ : ∃ k, a3 = k + 1 := ⟨a3 - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [spV, family_spanQ]
  push_cast
  omega

/-! ## The counterexample `K = P(-3, -3, -3, 1, 3)` -/

/-- `V_K` in `q = t^{1/2}`: `t⁻⁸ - t⁻⁷ + t⁻⁶ - t⁻⁵ - 3t⁻⁴ + 4t⁻³ - 4t⁻² + 7t⁻¹ - 5 + 4t - 3t² + t³`. -/
noncomputable def jonesK : LP :=
  qm (-16) - qm (-14) + qm (-12) - qm (-10) - 3 • qm (-8) + 4 • qm (-6) - 4 • qm (-4) +
    7 • qm (-2) - 5 • qm 0 + 4 • qm 2 - 3 • qm 4 + qm 6

/-- `P_K = (3a² - 2a⁴ - a⁶ + a⁸) + (a⁻² - 1 - a⁶) z² + (-1 - a²) z⁴`. -/
noncomputable def homflyK : LP2 :=
  3 • mon 2 0 - 2 • mon 4 0 - mon 6 0 + mon 8 0 + mon (-2) 2 - mon 0 2 - mon 6 2 - mon 0 4 -
    mon 2 4

theorem jones_A1 : jones (torusTree 1) = -qm 1 - qm 5 := by
  rw [show torusTree 1 = .node true (.leaf 2) (.leaf 1) from rfl, jones_node_true,
    jones_leaf_two, jones_leaf_one]
  lp_norm

theorem jones_A2 : jones (torusTree 2) = -qm 1 + qm 3 - qm 5 - qm 9 := by
  rw [show torusTree 2 = .node true (torusTree 1) (.leaf 1) from rfl, jones_node_true, jones_A1,
    jones_leaf_one]
  lp_norm

theorem jones_B1 : jones (threeTree 1 1) =
    qm (-4) - qm (-2) + 2 • qm 0 - 2 • qm 2 + qm 4 - qm 6 + qm 8 := by
  rw [show threeTree 1 1 = .node false (.leaf 1) (torusTree 2) from rfl, jones_node_false,
    jones_leaf_one, jones_A2]
  lp_norm

theorem jones_C01 : jones (fourTree0 1 1) = -qm (-1) - qm 1 := by
  rw [show fourTree0 1 1 = .node false (torusTree 1) (.leaf 1) from rfl, jones_node_false,
    jones_A1, jones_leaf_one]
  lp_norm

theorem jones_C1 : jones (fourTree 1 1 1) = qm (-7) - 3 • qm (-5) + 2 • qm (-3) - 4 • qm (-1) +
    3 • qm 1 - 2 • qm 3 + 2 • qm 5 - qm 7 := by
  rw [show fourTree 1 1 1 = .node false (fourTree0 1 1) (threeTree 1 1) from rfl,
    jones_node_false, jones_C01, jones_B1]
  lp_norm

theorem jones_E000 : jones (fiveTree00 1 0) = qm (-4) - qm (-2) + qm 0 - qm 2 + qm 4 := by
  rw [show fiveTree00 1 0 = .node false (.leaf 1) (torusTree 1) from rfl, jones_node_false,
    jones_leaf_one, jones_A1]
  lp_norm

theorem jones_E001 : jones (fiveTree00 1 1) =
    qm (-8) - qm (-6) + qm (-4) - 2 • qm (-2) + 2 • qm 0 - qm 2 + qm 4 := by
  rw [show fiveTree00 1 1 = .node false (fiveTree00 1 0) (torusTree 1) from rfl,
    jones_node_false, jones_E000, jones_A1]
  lp_norm

theorem jones_E011 : jones (fiveTree0 1 1 1) =
    qm (-12) - qm (-10) + qm (-8) - 2 • qm (-6) + qm (-4) - qm (-2) + 2 • qm 0 := by
  rw [show fiveTree0 1 1 1 = .node false (fiveTree00 1 1) (fourTree0 1 1) from rfl,
    jones_node_false, jones_E001, jones_C01]
  lp_norm

/-- The Jones polynomial of `K`, computed from its depth-5 skein tree. -/
theorem jones_kTree : jones kTree = jonesK := by
  rw [show kTree = .node false (fiveTree0 1 1 1) (fourTree 1 1 1) from rfl, jones_node_false,
    jones_E011, jones_C1]
  unfold jonesK
  lp_norm

theorem homfly_A1 : homfly (torusTree 1) = -mon (-3) (-1) + mon (-1) (-1) + mon (-1) 1 := by
  rw [show torusTree 1 = .node true (.leaf 2) (.leaf 1) from rfl, homfly_node_true,
    homfly_leaf_two, homfly_leaf_one]
  hp_norm

theorem homfly_A2 : homfly (torusTree 2) =
    -mon (-5) (-1) + mon (-3) (-1) + mon (-3) 1 + mon (-1) 1 := by
  rw [show torusTree 2 = .node true (torusTree 1) (.leaf 1) from rfl, homfly_node_true,
    homfly_A1, homfly_leaf_one]
  hp_simp

theorem homfly_B1 : homfly (threeTree 1 1) =
    mon (-4) 0 - mon (-2) 0 + mon 2 0 - mon (-2) 2 - mon 0 2 := by
  rw [show threeTree 1 1 = .node false (.leaf 1) (torusTree 2) from rfl, homfly_node_false,
    homfly_leaf_one, homfly_A2]
  hp_norm

theorem homfly_C01 : homfly (fourTree0 1 1) = -mon (-1) (-1) + mon 1 (-1) := by
  rw [show fourTree0 1 1 = .node false (torusTree 1) (.leaf 1) from rfl, homfly_node_false,
    homfly_A1, homfly_leaf_one]
  hp_norm

theorem homfly_C1 : homfly (fourTree 1 1 1) = -mon 1 (-1) + mon 3 (-1) - mon (-3) 1 +
    mon (-1) 1 - mon 3 1 + mon (-1) 3 + mon 1 3 := by
  rw [show fourTree 1 1 1 = .node false (fourTree0 1 1) (threeTree 1 1) from rfl,
    homfly_node_false, homfly_C01, homfly_B1]
  hp_norm

theorem homfly_E000 : homfly (fiveTree00 1 0) = mon (-2) 0 - mon 0 0 + mon 2 0 - mon 0 2 := by
  rw [show fiveTree00 1 0 = .node false (.leaf 1) (torusTree 1) from rfl, homfly_node_false,
    homfly_leaf_one, homfly_A1]
  hp_norm

theorem homfly_E001 : homfly (fiveTree00 1 1) =
    mon (-2) 0 - mon 2 0 + mon 4 0 - mon 0 2 - mon 2 2 := by
  rw [show fiveTree00 1 1 = .node false (fiveTree00 1 0) (torusTree 1) from rfl,
    homfly_node_false, homfly_E000, homfly_A1]
  hp_norm

theorem homfly_E011 : homfly (fiveTree0 1 1 1) =
    2 • mon 0 0 - mon 2 0 - mon 4 0 + mon 6 0 - mon 2 2 - mon 4 2 := by
  rw [show fiveTree0 1 1 1 = .node false (fiveTree00 1 1) (fourTree0 1 1) from rfl,
    homfly_node_false, homfly_E001, homfly_C01]
  hp_norm

/-- The HOMFLY-PT polynomial of `K`, computed from its depth-5 skein tree. -/
theorem homfly_kTree : homfly kTree = homflyK := by
  rw [show kTree = .node false (fiveTree0 1 1 1) (fourTree 1 1 1) from rfl, homfly_node_false,
    homfly_E011, homfly_C1]
  unfold homflyK
  hp_norm

theorem kTree_depth : kTree.depth = 5 := rfl

theorem valid_kTree : Valid 1 kTree := valid_family 1 1 1 1

theorem homflyK_coeff_04 : homflyK.coeff (0, 4) = -1 := by
  unfold homflyK
  simp only [cAdd, cSub, cSmul, coeff_mon]
  norm_num

theorem homflyK_coeff_24 : homflyK.coeff (2, 4) = -1 := by
  unfold homflyK
  simp only [cAdd, cSub, cSmul, coeff_mon]
  norm_num

/-- Any skein tree computing `P_K` has depth at least `5` (Corollary 3.3 of the source:
`deg_z P_K = 4` and `[z⁴] P_K = -1 - a²` is not a signed monomial). -/
theorem depth_ge_five (T : SkeinTree) (hP : homfly T = homflyK) : 5 ≤ T.depth := by
  by_contra hlt
  rcases leading_z_coeff T 4 (by omega) with h0 | ⟨q, -, hq⟩
  · have e0 := h0 0
    rw [hP] at e0
    simp only [Nat.cast_ofNat] at e0
    rw [homflyK_coeff_04] at e0
    norm_num at e0
  · have e0 := hq 0
    have e2 := hq 2
    rw [hP] at e0 e2
    simp only [Nat.cast_ofNat] at e0 e2
    rw [homflyK_coeff_04] at e0
    rw [homflyK_coeff_24] at e2
    by_cases hc : (0 : ℤ) = 2 * (q : ℤ) - 4
    · rw [if_neg (show ¬ (2 : ℤ) = 2 * (q : ℤ) - 4 by omega)] at e2
      norm_num at e2
    · rw [if_neg hc] at e0
      norm_num at e0

theorem jonesK_props : SuppIn jonesK (-16) 6 ∧ jonesK.coeff (-16) = 1 ∧ jonesK.coeff 6 = 1 := by
  rw [← jones_kTree]
  obtain ⟨hS, hlo⟩ := five_props 0 0 0 1
  have htop := five_top 0 0 0 0
  refine ⟨hS.mono (by norm_num) (by norm_num), hlo _ (by norm_num), htop _ (by norm_num)⟩

/-- `spV_t(K) = 11`. -/
theorem spV_jonesK : spV jonesK = 11 := by
  rw [← jones_kTree, kTree, family_spV 1 1 1 1 le_rfl le_rfl le_rfl le_rfl]
  norm_num

/-! ### Pretzel bookkeeping for the tree of `K`

Columns of an all-odd pretzel diagram carry the canonical antiparallel orientation, in which
every crossing of column `i` has sign `sgn pᵢ`; a diagram with `k` columns has one component
for odd `k` and two for even `k`. Switching a crossing of column `i` replaces `pᵢ` by
`pᵢ - 2 sgn pᵢ`, smoothing it deletes the column, and cyclically adjacent columns `±1, ∓1`
cancel by a Reidemeister II move (companion paper, Lemmas 3.1 and 3.2). -/

/-- First cyclic position `i` where columns `i` and `i + 1` form an adjacent `±1, ∓1` pair. -/
def r2Pos (l : List ℤ) : Option ℕ :=
  (List.range l.length).find? fun i =>
    decide (2 ≤ l.length) && decide ((l.getD i 0).natAbs = 1) &&
      decide (l.getD i 0 + l.getD ((i + 1) % l.length) 0 = 0)

/-- Delete the cyclically adjacent columns `i` and `i + 1`. -/
def delPair (l : List ℤ) (i : ℕ) : List ℤ :=
  if i + 1 < l.length then (l.eraseIdx i).eraseIdx i else (l.drop 1).dropLast

/-- Iterated Reidemeister II cancellation with a step budget. -/
def r2Reduce : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k + 1, l =>
    match r2Pos l with
    | none => l
    | some i => r2Reduce k (delPair l i)

def reduceR2 (l : List ℤ) : List ℤ := r2Reduce l.length l

def switchCol (l : List ℤ) (i : ℕ) : List ℤ := l.set i (l.getD i 0 - 2 * Int.sign (l.getD i 0))

def smoothCol (l : List ℤ) (i : ℕ) : List ℤ := l.eraseIdx i

/-- Number of components of an all-odd pretzel diagram (`[]` is the two-component unlink). -/
def components (l : List ℤ) : ℕ := if l.length % 2 = 1 then 1 else 2

/-- A skein tree whose vertices are labelled by pretzel parameter lists. -/
inductive PretzelTree : Type
  | leaf (l : List ℤ) : PretzelTree
  | node (l : List ℤ) (i : ℕ) (sw sm : PretzelTree) : PretzelTree

namespace PretzelTree

def label : PretzelTree → List ℤ
  | leaf l => l
  | node l _ _ _ => l

/-- Leaves reduce to at most one column (an unlink); each internal vertex resolves column `i`
of its reduced list (at least two odd columns) and its children carry the switched and smoothed
lists. -/
def check : PretzelTree → Bool
  | leaf l => decide ((reduceR2 l).length ≤ 1) && l.all fun p => p % 2 != 0
  | node l i sw sm =>
    decide (2 ≤ (reduceR2 l).length) && decide (i < (reduceR2 l).length) &&
      ((reduceR2 l).all fun p => p % 2 != 0) && (sw.label == switchCol (reduceR2 l) i) &&
      (sm.label == smoothCol (reduceR2 l) i) && sw.check && sm.check

/-- The abstract skein tree: crossing sign `sgn pᵢ`, leaves `U_r` with `r` components. -/
def toSkein : PretzelTree → SkeinTree
  | leaf l => .leaf (components (reduceR2 l))
  | node l i sw sm => .node (decide (0 < (reduceR2 l).getD i 0)) sw.toSkein sm.toSkein

end PretzelTree

/-- The depth-5 resolution tree of `P(-3, -3, -3, 1, 3)` (29 vertices, 15 leaves). -/
def kPretzelTree : PretzelTree :=
  .node [-3, -3, -3, 1, 3] 0
    (.node [-1, -3, -3, 1, 3] 1
      (.node [-1, -1, -3, 1, 3] 2
        (.node [-1, -1, -1, 1, 3] 0
          (.leaf [1, -1, 3])
          (.node [-1, 3] 1 (.leaf [-1, 1]) (.leaf [-1])))
        (.node [-1, -1, 1, 3] 1 (.leaf [-1, 1]) (.leaf [-1])))
      (.node [-1, -3, 1, 3] 1
        (.node [-1, -1, 1, 3] 1 (.leaf [-1, 1]) (.leaf [-1]))
        (.leaf [-1, 1, 3])))
    (.node [-3, -3, 1, 3] 0
      (.node [-1, -3, 1, 3] 1
        (.node [-1, -1, 1, 3] 1 (.leaf [-1, 1]) (.leaf [-1]))
        (.leaf [-1, 1, 3]))
      (.node [-3, 1, 3] 0
        (.leaf [-1, 1, 3])
        (.node [1, 3] 1
          (.node [1, 1] 0 (.leaf [-1, 1]) (.leaf [1]))
          (.leaf [1]))))

theorem kPretzelTree_label : kPretzelTree.label = [-3, -3, -3, 1, 3] := rfl

theorem kPretzelTree_check : kPretzelTree.check = true := by decide

theorem kPretzelTree_toSkein : kPretzelTree.toSkein = kTree := by decide

/-! ## Skein tree depth -/

/-- `T` is a valid skein tree for a `c`-component link with invariants `P` and `V`. -/
structure IsTreeFor (c : ℕ) (P : LP2) (V : LP) (T : SkeinTree) : Prop where
  valid : Valid c T
  homfly_eq : homfly T = P
  jones_eq : jones T = V

/-- Skein tree depth: the minimal depth of a valid skein tree with invariants `(P, V)`. The
diagrammatic `td(L)` of a link with invariants `(P_L, V_L)` is at least `td c P_L V_L`. -/
noncomputable def td (c : ℕ) (P : LP2) (V : LP) : ℕ :=
  sInf {d | ∃ T, IsTreeFor c P V T ∧ T.depth = d}

theorem td_le {c : ℕ} {P : LP2} {V : LP} {T : SkeinTree} (h : IsTreeFor c P V T) :
    td c P V ≤ T.depth :=
  Nat.sInf_le ⟨T, h, rfl⟩

theorem exists_optimal {c : ℕ} {P : LP2} {V : LP} (h : ∃ T, IsTreeFor c P V T) :
    ∃ T, IsTreeFor c P V T ∧ T.depth = td c P V := by
  obtain ⟨T, hT⟩ := h
  exact Nat.sInf_mem (s := {d | ∃ T, IsTreeFor c P V T ∧ T.depth = d}) ⟨T.depth, T, hT, rfl⟩

theorem le_td {c : ℕ} {P : LP2} {V : LP} {k : ℕ} (h : ∃ T, IsTreeFor c P V T)
    (hk : ∀ T, IsTreeFor c P V T → k ≤ T.depth) : k ≤ td c P V := by
  obtain ⟨T, hT, hd⟩ := exists_optimal h
  rw [← hd]
  exact hk T hT

/-- Universal degree bound in terms of `td`: `|deg_t V_L| ≤ 2 td(L) + (c - 1) / 2`. -/
theorem jones_suppIn_td {c : ℕ} {P : LP2} {V : LP} (h : ∃ T, IsTreeFor c P V T) :
    SuppIn V (-(4 * (td c P V : ℤ) + c - 1)) (4 * (td c P V : ℤ) + c - 1) := by
  obtain ⟨T, hT, hd⟩ := exists_optimal h
  rw [← hd, ← hT.jones_eq]
  exact jones_suppIn T c hT.valid

/-- `spV_t(L) ≤ 4 td(L) + c - 1` for every `c`-component link. -/
theorem link_spV_le_td {c : ℕ} {P : LP2} {V : LP} (h : ∃ T, IsTreeFor c P V T) :
    spV V ≤ 4 * (td c P V : ℤ) + c - 1 := by
  have hc : 1 ≤ c := by
    obtain ⟨T, hT⟩ := h
    exact Valid.one_le T hT.valid
  have := spanQ_le (jones_suppIn_td h) (by omega)
  unfold spV
  omega

/-- Knots: `max deg_t V ≤ 2 td` and `min deg_t V ≥ -2 td`. -/
theorem knot_suppIn_td {P : LP2} {V : LP} (h : ∃ T, IsTreeFor 1 P V T) :
    SuppIn V (-4 * (td 1 P V : ℤ)) (4 * (td 1 P V : ℤ)) :=
  (jones_suppIn_td h).mono (by omega) (by omega)

/-- Replacement theorem: `spV_t(K) ≤ 4 td(K) - 2` for every nontrivial knot (`V ≠ 1`). -/
theorem knot_spV_le_td {P : LP2} {V : LP} (h : ∃ T, IsTreeFor 1 P V T) (hV : V ≠ qm 0) :
    spV V ≤ 4 * (td 1 P V : ℤ) - 2 := by
  obtain ⟨T, hT, hd⟩ := exists_optimal h
  rw [← hd]
  rcases Nat.eq_zero_or_pos T.depth with h0 | hpos
  · exact absurd (hT.jones_eq ▸ jones_knot_depth_le_one T hT.valid (by omega)) hV
  · rw [← hT.jones_eq]
    exact knot_spV_le T hT.valid hpos

/-- Candidate (c7) holds whenever `td(K) ≤ 2`. -/
theorem c7_of_td_le_two {P : LP2} {V : LP} (h : ∃ T, IsTreeFor 1 P V T) (h2 : td 1 P V ≤ 2) :
    (spV V + 1) / 2 ≤ (td 1 P V : ℤ) := by
  obtain ⟨T, hT, hd⟩ := exists_optimal h
  have := knot_spanQ_depth_le_two T hT.valid (by omega)
  rw [hT.jones_eq, hd] at this
  unfold spV
  omega

/-- Candidate (c7) of the source for all knot invariants realised by valid skein trees. -/
def C7 : Prop :=
  ∀ (P : LP2) (V : LP), (∃ T, IsTreeFor 1 P V T) → (spV V + 1) / 2 ≤ (td 1 P V : ℤ)

/-- `td(K) = 5` for the invariants of `K = P(-3, -3, -3, 1, 3)`. -/
theorem td_K : td 1 homflyK jonesK = 5 := by
  have hK : IsTreeFor 1 homflyK jonesK kTree := ⟨valid_kTree, homfly_kTree, jones_kTree⟩
  apply le_antisymm
  · exact (td_le hK).trans kTree_depth.le
  · exact le_td ⟨kTree, hK⟩ fun T hT => depth_ge_five T hT.homfly_eq

/-- Main counterexample: `⌈spV_t(K) / 2⌉ = 6 > 5 = td(K)`. -/
theorem not_C7 : ¬ C7 := by
  intro h
  have := h homflyK jonesK ⟨kTree, valid_kTree, homfly_kTree, jones_kTree⟩
  rw [spV_jonesK, td_K] at this
  norm_num at this

/-- Every member of the four-parameter family violates (c7):
`td ≤ a1 + a2 + a3 + b + 1 < a1 + a2 + a3 + b + 2 = ⌈spV_t / 2⌉`. -/
theorem family_violates_c7 (a1 a2 a3 b : ℕ) (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3)
    (hb : 1 ≤ b) :
    (td 1 (homfly (familyTree a1 a2 a3 b)) (jones (familyTree a1 a2 a3 b)) : ℤ) ≤
        a1 + a2 + a3 + b + 1 ∧
      (spV (jones (familyTree a1 a2 a3 b)) + 1) / 2 = a1 + a2 + a3 + b + 2 := by
  have hT : IsTreeFor 1 (homfly (familyTree a1 a2 a3 b)) (jones (familyTree a1 a2 a3 b))
      (familyTree a1 a2 a3 b) := ⟨valid_family a1 a2 a3 b, rfl, rfl⟩
  have hd := (td_le hT).trans (family_depth_le a1 a2 a3 b)
  have hs := family_spV a1 a2 a3 b h1 h2 h3 hb
  push_cast at hs
  constructor
  · exact_mod_cast hd
  · rw [hs]
    omega

/-! ## Connected sums -/

/-- Adds `k` split unknotted components to every vertex of a tree. -/
def addUnknots (k : ℕ) : SkeinTree → SkeinTree
  | .leaf r => .leaf (r + k)
  | .node ε sw sm => .node ε (addUnknots k sw) (addUnknots k sm)

/-- Tree for a connected sum: at a leaf `U_r` of the first tree, resolve the second summand,
carrying `r - 1` split unknots. -/
def graft (T2 : SkeinTree) : SkeinTree → SkeinTree
  | .leaf r => addUnknots (r - 1) T2
  | .node ε sw sm => .node ε (graft T2 sw) (graft T2 sm)

theorem valid_addUnknots (k : ℕ) : ∀ (T : SkeinTree) (c : ℕ), Valid c T →
    Valid (c + k) (addUnknots k T)
  | .leaf r, c, h => by
    obtain ⟨hrc, hc⟩ := h
    rw [hrc]
    exact valid_leaf (c + k) (by omega)
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    rcases hsm with hsm | ⟨hc, hsm⟩
    · exact valid_node ε (valid_addUnknots k sw c hsw) (valid_addUnknots k sm _ hsm)
        (by omega)
    · exact valid_node ε (valid_addUnknots k sw c hsw) (valid_addUnknots k sm _ hsm)
        (by omega)

theorem depth_addUnknots (k : ℕ) : ∀ T : SkeinTree, (addUnknots k T).depth = T.depth
  | .leaf _ => rfl
  | .node ε sw sm => by
    rw [show addUnknots k (.node ε sw sm) = .node ε (addUnknots k sw) (addUnknots k sm) from rfl,
      depth_node, depth_node, depth_addUnknots k sw, depth_addUnknots k sm]

theorem jones_addUnknots (k : ℕ) : ∀ (T : SkeinTree) (c : ℕ), Valid c T →
    jones (addUnknots k T) = unlinkV k * jones T
  | .leaf r, c, h => by
    obtain ⟨hrc, hc⟩ := h
    rw [show addUnknots k (.leaf r) = .leaf (r + k) from rfl, jones_leaf, jones_leaf,
      show r + k - 1 = (r - 1) + k by omega]
    simp only [unlinkV_eq_pow]
    ring
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    have ih1 := jones_addUnknots k sw c hsw
    have ih2 : jones (addUnknots k sm) = unlinkV k * jones sm := by
      rcases hsm with hsm | ⟨_, hsm⟩
      · exact jones_addUnknots k sm _ hsm
      · exact jones_addUnknots k sm _ hsm
    rw [show addUnknots k (.node ε sw sm) = .node ε (addUnknots k sw) (addUnknots k sm) from rfl]
    cases ε
    · rw [jones_node_false, jones_node_false, ih1, ih2]
      ring
    · rw [jones_node_true, jones_node_true, ih1, ih2]
      ring

theorem homfly_addUnknots (k : ℕ) : ∀ (T : SkeinTree) (c : ℕ), Valid c T →
    homfly (addUnknots k T) = unlinkP k * homfly T
  | .leaf r, c, h => by
    obtain ⟨hrc, hc⟩ := h
    rw [show addUnknots k (.leaf r) = .leaf (r + k) from rfl, homfly_leaf, homfly_leaf,
      show r + k - 1 = (r - 1) + k by omega]
    simp only [unlinkP_eq_pow]
    ring
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    have ih1 := homfly_addUnknots k sw c hsw
    have ih2 : homfly (addUnknots k sm) = unlinkP k * homfly sm := by
      rcases hsm with hsm | ⟨_, hsm⟩
      · exact homfly_addUnknots k sm _ hsm
      · exact homfly_addUnknots k sm _ hsm
    rw [show addUnknots k (.node ε sw sm) = .node ε (addUnknots k sw) (addUnknots k sm) from rfl]
    cases ε
    · rw [homfly_node_false, homfly_node_false, ih1, ih2]
      ring
    · rw [homfly_node_true, homfly_node_true, ih1, ih2]
      ring

theorem valid_graft {T2 : SkeinTree} (h2 : Valid 1 T2) : ∀ (T1 : SkeinTree) (c : ℕ),
    Valid c T1 → Valid c (graft T2 T1)
  | .leaf r, c, h => by
    obtain ⟨hrc, hc⟩ := h
    rw [← hrc]
    have := valid_addUnknots (r - 1) T2 1 h2
    rw [show 1 + (r - 1) = r by omega] at this
    exact this
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    rcases hsm with hsm | ⟨hc, hsm⟩
    · exact valid_node ε (valid_graft h2 sw c hsw) (valid_graft h2 sm _ hsm) (by omega)
    · exact valid_node ε (valid_graft h2 sw c hsw) (valid_graft h2 sm _ hsm) (by omega)

theorem depth_graft (T2 : SkeinTree) : ∀ T1 : SkeinTree, (graft T2 T1).depth ≤ T1.depth + T2.depth
  | .leaf r => by
    rw [show graft T2 (.leaf r) = addUnknots (r - 1) T2 from rfl, depth_addUnknots, depth_leaf]
    omega
  | .node ε sw sm => by
    have h1 := depth_graft T2 sw
    have h2 := depth_graft T2 sm
    have a := le_max_left sw.depth sm.depth
    have b := le_max_right sw.depth sm.depth
    rw [show graft T2 (.node ε sw sm) = .node ε (graft T2 sw) (graft T2 sm) from rfl]
    refine (depth_node_le (k := max sw.depth sm.depth + T2.depth) (by omega) (by omega)).trans ?_
    rw [depth_node]
    omega

/-- Multiplicativity `V_{K₁ # K₂} = V_{K₁} V_{K₂}` on skein trees. -/
theorem jones_graft {T2 : SkeinTree} (h2 : Valid 1 T2) : ∀ (T1 : SkeinTree) (c : ℕ),
    Valid c T1 → jones (graft T2 T1) = jones T1 * jones T2
  | .leaf r, _, _ => by
    rw [show graft T2 (.leaf r) = addUnknots (r - 1) T2 from rfl,
      jones_addUnknots (r - 1) T2 1 h2, jones_leaf]
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    have ih1 := jones_graft h2 sw c hsw
    have ih2 : jones (graft T2 sm) = jones sm * jones T2 := by
      rcases hsm with hsm | ⟨_, hsm⟩
      · exact jones_graft h2 sm _ hsm
      · exact jones_graft h2 sm _ hsm
    rw [show graft T2 (.node ε sw sm) = .node ε (graft T2 sw) (graft T2 sm) from rfl]
    cases ε
    · rw [jones_node_false, jones_node_false, ih1, ih2]
      ring
    · rw [jones_node_true, jones_node_true, ih1, ih2]
      ring

/-- Multiplicativity of the HOMFLY-PT polynomial on skein trees. -/
theorem homfly_graft {T2 : SkeinTree} (h2 : Valid 1 T2) : ∀ (T1 : SkeinTree) (c : ℕ),
    Valid c T1 → homfly (graft T2 T1) = homfly T1 * homfly T2
  | .leaf r, _, _ => by
    rw [show graft T2 (.leaf r) = addUnknots (r - 1) T2 from rfl,
      homfly_addUnknots (r - 1) T2 1 h2, homfly_leaf]
  | .node ε sw sm, c, h => by
    obtain ⟨hsw, hsm⟩ := h
    have ih1 := homfly_graft h2 sw c hsw
    have ih2 : homfly (graft T2 sm) = homfly sm * homfly T2 := by
      rcases hsm with hsm | ⟨_, hsm⟩
      · exact homfly_graft h2 sm _ hsm
      · exact homfly_graft h2 sm _ hsm
    rw [show graft T2 (.node ε sw sm) = .node ε (graft T2 sw) (graft T2 sm) from rfl]
    cases ε
    · rw [homfly_node_false, homfly_node_false, ih1, ih2]
      ring
    · rw [homfly_node_true, homfly_node_true, ih1, ih2]
      ring

/-- Subadditivity `td(K₁ # K₂) ≤ td(K₁) + td(K₂)`. -/
theorem td_mul_le {P1 P2 : LP2} {V1 V2 : LP} (h1 : ∃ T, IsTreeFor 1 P1 V1 T)
    (h2 : ∃ T, IsTreeFor 1 P2 V2 T) :
    td 1 (P1 * P2) (V1 * V2) ≤ td 1 P1 V1 + td 1 P2 V2 := by
  obtain ⟨T1, hT1, hd1⟩ := exists_optimal h1
  obtain ⟨T2, hT2, hd2⟩ := exists_optimal h2
  have hG : IsTreeFor 1 (P1 * P2) (V1 * V2) (graft T2 T1) :=
    ⟨valid_graft hT2.valid T1 1 hT1.valid,
      by rw [homfly_graft hT2.valid T1 1 hT1.valid, hT1.homfly_eq, hT2.homfly_eq],
      by rw [jones_graft hT2.valid T1 1 hT1.valid, hT1.jones_eq, hT2.jones_eq]⟩
  calc td 1 (P1 * P2) (V1 * V2) ≤ (graft T2 T1).depth := td_le hG
    _ ≤ T1.depth + T2.depth := depth_graft T2 T1
    _ = td 1 P1 V1 + td 1 P2 V2 := by rw [hd1, hd2]

/-- The `m`-fold connected sum tree. -/
def knotPow (T : SkeinTree) : ℕ → SkeinTree
  | 0 => .leaf 1
  | m + 1 => graft T (knotPow T m)

theorem valid_knotPow {T : SkeinTree} (h : Valid 1 T) : ∀ m, Valid 1 (knotPow T m)
  | 0 => valid_leaf 1 le_rfl
  | m + 1 => valid_graft h (knotPow T m) 1 (valid_knotPow h m)

theorem jones_knotPow {T : SkeinTree} (h : Valid 1 T) : ∀ m, jones (knotPow T m) = jones T ^ m
  | 0 => by rw [pow_zero, ← qm_zero]; rfl
  | m + 1 => by
    rw [show knotPow T (m + 1) = graft T (knotPow T m) from rfl,
      jones_graft h (knotPow T m) 1 (valid_knotPow h m), jones_knotPow h m, pow_succ]

theorem homfly_knotPow {T : SkeinTree} (h : Valid 1 T) :
    ∀ m, homfly (knotPow T m) = homfly T ^ m
  | 0 => by rw [pow_zero, ← mon_zero]; rfl
  | m + 1 => by
    rw [show knotPow T (m + 1) = graft T (knotPow T m) from rfl,
      homfly_graft h (knotPow T m) 1 (valid_knotPow h m), homfly_knotPow h m, pow_succ]

theorem depth_knotPow (T : SkeinTree) : ∀ m, (knotPow T m).depth ≤ m * T.depth
  | 0 => Nat.zero_le _
  | m + 1 => by
    have := depth_knotPow T m
    have := depth_graft T (knotPow T m)
    show (graft T (knotPow T m)).depth ≤ (m + 1) * T.depth
    rw [add_one_mul]
    omega

theorem isTreeFor_knotPow {T : SkeinTree} (h : Valid 1 T) (m : ℕ) :
    IsTreeFor 1 (homfly T ^ m) (jones T ^ m) (knotPow T m) :=
  ⟨valid_knotPow h m, homfly_knotPow h m, jones_knotPow h m⟩

/-- `spV_t(K^{# m}) = 11 m`. -/
theorem K_pow_spV (m : ℕ) : spV (jonesK ^ m) = 11 * m := by
  obtain ⟨hS, hlo, hhi⟩ := jonesK_props
  obtain ⟨hSm, hlom, hhim⟩ := pow_ends hS m
  rw [spV, spanQ_eq hSm (by rw [hlom, hlo]; norm_num) (by rw [hhim, hhi]; norm_num)]
  omega

/-- `td(K^{# m}) ≤ 5 m`. -/
theorem K_pow_td_le (m : ℕ) : td 1 (homflyK ^ m) (jonesK ^ m) ≤ 5 * m := by
  have h := isTreeFor_knotPow valid_kTree m
  rw [homfly_kTree, jones_kTree] at h
  exact (td_le h).trans ((depth_knotPow kTree m).trans (by rw [kTree_depth]; omega))

/-- Unbounded gap: `⌈spV_t(K^{# m}) / 2⌉ - td(K^{# m}) ≥ ⌈m / 2⌉`. -/
theorem K_pow_gap (m : ℕ) :
    ((m : ℤ) + 1) / 2 ≤ (spV (jonesK ^ m) + 1) / 2 - td 1 (homflyK ^ m) (jonesK ^ m) := by
  have h1 := K_pow_spV m
  have h2 := K_pow_td_le m
  rw [h1]
  omega

/-- Ratio bound: `spV_t(K^{# m}) / td(K^{# m}) ≥ 11 / 5`. -/
theorem K_pow_ratio (m : ℕ) :
    11 * (td 1 (homflyK ^ m) (jonesK ^ m) : ℤ) ≤ 5 * spV (jonesK ^ m) := by
  have h1 := K_pow_spV m
  have h2 := K_pow_td_le m
  rw [h1]
  omega

/-! ## Sharpness of `max deg_t V ≤ 2 td` -/

/-- A skein tree of the trefoil `T(2, 3)`. -/
def trefoilTree : SkeinTree := .node true (.leaf 1) (torusTree 1)

/-- `V_{T(2,3)} = t + t³ - t⁴`. -/
noncomputable def jonesTrefoil : LP := qm 2 + qm 6 - qm 8

theorem jones_trefoil : jones trefoilTree = jonesTrefoil := by
  rw [show trefoilTree = .node true (.leaf 1) (torusTree 1) from rfl, jones_node_true,
    jones_leaf_one, jones_A1]
  unfold jonesTrefoil
  lp_norm

theorem valid_trefoil : Valid 1 trefoilTree :=
  valid_node true (valid_leaf 1 le_rfl) (valid_torus 1) (Or.inl rfl)

theorem trefoil_supp : SuppIn jonesTrefoil 2 8 := fun n hn => by
  have h1 : (qm 2).coeff n = 0 := by rw [coeff_qm, if_neg (show ¬ n = 2 by omega)]
  have h2 : (qm 6).coeff n = 0 := by rw [coeff_qm, if_neg (show ¬ n = 6 by omega)]
  have h3 : (qm 8).coeff n = 0 := by rw [coeff_qm, if_neg (show ¬ n = 8 by omega)]
  unfold jonesTrefoil
  rw [cSub, cAdd]
  omega

theorem trefoil_top : jonesTrefoil.coeff 8 = -1 := by
  unfold jonesTrefoil
  rw [cSub, cAdd, coeff_qm, coeff_qm, coeff_qm]
  norm_num

/-- `td(T(2,3)^{# m}) = 2 m` and `max deg_t V = 4 m`: the bound `max deg_t V ≤ 2 td` is
attained for every `m`. -/
theorem trefoil_pow_sharp (m : ℕ) :
    td 1 (homfly trefoilTree ^ m) (jonesTrefoil ^ m) = 2 * m ∧
      SuppIn (jonesTrefoil ^ m) (2 * m) (8 * m) ∧ (jonesTrefoil ^ m).coeff (8 * m) = (-1) ^ m := by
  have h := isTreeFor_knotPow valid_trefoil m
  rw [jones_trefoil] at h
  obtain ⟨hS, -, hc⟩ := pow_ends trefoil_supp m
  have hc' : (jonesTrefoil ^ m).coeff (8 * m) = (-1) ^ m := by
    rw [mul_comm, hc, trefoil_top]
  refine ⟨le_antisymm ?_ ?_, hS.mono (by omega) (by omega), hc'⟩
  · exact (td_le h).trans ((depth_knotPow trefoilTree m).trans
      (by rw [show trefoilTree.depth = 2 from rfl]; omega))
  · refine le_td ⟨_, h⟩ fun T hT => ?_
    by_contra hlt
    have hz := jones_suppIn T 1 hT.valid (8 * m) (by omega)
    rw [hT.jones_eq, hc'] at hz
    exact pow_ne_zero m (by norm_num) hz

end JablonowskiJonesSpanSkeinDepth
