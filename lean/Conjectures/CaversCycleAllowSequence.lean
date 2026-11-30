import Mathlib

/-!
# Allow sequences of `n`-cycle patterns with loops

Cavers, Charette, Colvin, Vander Meulen, *Combinatorial considerations for the number of distinct
eigenvalues of a matrix*, Electron. J. Linear Algebra 41 (2025) 669–693, Question 6.1.

For an `n`-cycle pattern with `ℓ` loops, a matrix with that pattern has exactly `k` distinct
eigenvalues for some realization iff `n - N_max n ℓ ≤ k ≤ n`.
-/

open Polynomial Finset Topology

namespace CaversCycleAllowSequence

/-! ## Definitions -/

/-- `A` has the zero–nonzero pattern of the directed cycle `i → i + 1 (mod n)` together with
loops exactly at the vertices in `S`. -/
def IsCyclePattern (n : ℕ) (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j ≠ 0 ↔ (j = finRotate n i ∨ (j = i ∧ i ∈ S))

/-- Number of distinct complex eigenvalues of a real matrix. -/
noncomputable def numDistinctEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (A.map (algebraMap ℝ ℂ)).charpoly.roots.toFinset.card

/-- The maximal number of coincidences `N(n, ℓ)`. -/
def N_max (n ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 0 else min (n / 2) ((ℓ + 1) / 2 + if Even n ∧ Even ℓ then 1 else 0)

/-! ## Logarithmic derivative of a split polynomial -/

section LogDeriv

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The monic polynomial `∏ₐ (X - d a)`. -/
noncomputable def rootPoly (d : ι → K) : K[X] := ∏ a, (X - C (d a))

omit [DecidableEq ι] in
theorem rootPoly_eval (d : ι → K) (z : K) : (rootPoly d).eval z = ∏ a, (z - d a) := by
  simp [rootPoly, eval_prod]

theorem rootPoly_derivative (d : ι → K) :
    derivative (rootPoly d) = ∑ a, ∏ b ∈ univ.erase a, (X - C (d b)) := by
  simp [rootPoly, derivative_prod_finset]

theorem rootPoly_derivative_eval (d : ι → K) (z : K) :
    (derivative (rootPoly d)).eval z = ∑ a, ∏ b ∈ univ.erase a, (z - d b) := by
  simp [rootPoly_derivative, eval_finsetSum, eval_prod]

theorem rootPoly_derivative2_eval (d : ι → K) (z : K) :
    (derivative (derivative (rootPoly d))).eval z =
      ∑ a, ∑ b ∈ univ.erase a, ∏ c ∈ (univ.erase a).erase b, (z - d c) := by
  rw [rootPoly_derivative, derivative_sum]
  simp [derivative_prod_finset, eval_finsetSum, eval_prod]

omit [Fintype ι] in
theorem prod_erase_eq_mul_inv (s : Finset ι) (f : ι → K) {a : ι} (ha : a ∈ s) (hf : f a ≠ 0) :
    ∏ b ∈ s.erase a, f b = (∏ b ∈ s, f b) * (f a)⁻¹ := by
  rw [← prod_erase_mul s f ha, mul_assoc, mul_inv_cancel₀ hf, mul_one]

omit [DecidableEq ι] in
theorem rootPoly_eval_ne_zero {d : ι → K} {z : K} (hz : ∀ a, z ≠ d a) :
    (rootPoly d).eval z ≠ 0 := by
  rw [rootPoly_eval]; exact prod_ne_zero_iff.2 fun a _ => sub_ne_zero.2 (hz a)

omit [DecidableEq ι] in
theorem ne_of_eval_ne_zero {d : ι → K} {z : K} (h : (rootPoly d).eval z ≠ 0) (a : ι) :
    z ≠ d a := by
  intro hza; apply h; rw [rootPoly_eval]; exact prod_eq_zero (mem_univ a) (by simp [hza])

theorem rootPoly_derivative_eval_eq (d : ι → K) (z : K) (hz : ∀ a, z ≠ d a) :
    (derivative (rootPoly d)).eval z = (rootPoly d).eval z * ∑ a, (z - d a)⁻¹ := by
  rw [rootPoly_derivative_eval, rootPoly_eval, mul_sum]
  exact sum_congr rfl fun a _ =>
    prod_erase_eq_mul_inv univ (fun b => z - d b) (mem_univ a) (sub_ne_zero.2 (hz a))

/-- At a critical non-root the logarithmic derivative vanishes. -/
theorem sum_inv_eq_zero {d : ι → K} {z : K} (h0 : (rootPoly d).eval z ≠ 0)
    (h1 : (derivative (rootPoly d)).eval z = 0) : ∑ a, (z - d a)⁻¹ = 0 := by
  have := rootPoly_derivative_eval_eq d z (ne_of_eval_ne_zero h0)
  rw [h1] at this
  exact (mul_eq_zero.1 this.symm).resolve_left h0

theorem rootPoly_derivative2_eval_eq (d : ι → K) (z : K) (hz : ∀ a, z ≠ d a) :
    (derivative (derivative (rootPoly d))).eval z =
      (rootPoly d).eval z * ((∑ a, (z - d a)⁻¹) ^ 2 - ∑ a, ((z - d a)⁻¹) ^ 2) := by
  rw [rootPoly_derivative2_eval, rootPoly_eval]
  have key : ∀ a, ∀ b ∈ univ.erase a, ∏ c ∈ (univ.erase a).erase b, (z - d c) =
      (∏ c, (z - d c)) * (z - d a)⁻¹ * (z - d b)⁻¹ := by
    intro a b hb
    rw [prod_erase_eq_mul_inv _ (fun c => z - d c) hb (sub_ne_zero.2 (hz b)),
      prod_erase_eq_mul_inv _ (fun c => z - d c) (mem_univ a) (sub_ne_zero.2 (hz a))]
  have hsq : (∑ a, (z - d a)⁻¹) ^ 2 - ∑ a, ((z - d a)⁻¹) ^ 2 =
      ∑ a, ∑ b ∈ univ.erase a, (z - d a)⁻¹ * (z - d b)⁻¹ := by
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← add_sum_erase univ (fun b => (z - d a)⁻¹ * (z - d b)⁻¹) (mem_univ a)]
    ring
  rw [hsq, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [key a b hb]; ring

omit [DecidableEq ι] in
theorem rootPoly_monic (d : ι → K) : (rootPoly d).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (d a)

omit [DecidableEq ι] in
theorem rootPoly_natDegree (d : ι → K) : (rootPoly d).natDegree = Fintype.card ι := by
  rw [rootPoly, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (d a)]
  simp

end LogDeriv

section RealCrit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- At a real critical non-root, `h'' h < 0`; in particular `h'' ≠ 0`. -/
theorem real_crit_second_ne {d : ι → ℝ} {z : ℝ} (h0 : (rootPoly d).eval z ≠ 0)
    (h1 : (derivative (rootPoly d)).eval z = 0) :
    (derivative (derivative (rootPoly d))).eval z ≠ 0 := by
  have hz := ne_of_eval_ne_zero h0
  rw [rootPoly_derivative2_eval_eq d z hz, sum_inv_eq_zero h0 h1]
  refine mul_ne_zero h0 ?_
  have hS : 0 < ∑ a, ((z - d a)⁻¹) ^ 2 := sum_pos (fun a _ =>
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (inv_ne_zero (sub_ne_zero.2 (hz a))))))
    univ_nonempty
  intro h; nlinarith

/-- A complex critical non-root of a real-rooted polynomial is real. -/
theorem complex_crit_real {d : ι → ℝ} {z : ℂ}
    (h0 : (rootPoly (fun a => (d a : ℂ))).eval z ≠ 0)
    (h1 : (derivative (rootPoly (fun a => (d a : ℂ)))).eval z = 0) : z.im = 0 := by
  have hs := sum_inv_eq_zero h0 h1
  have hz := ne_of_eval_ne_zero h0
  have him := congrArg Complex.im hs
  rw [Complex.im_sum, Complex.zero_im] at him
  simp only [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  have hpos : ∀ a, 0 < Complex.normSq (z - (d a : ℂ)) :=
    fun a => Complex.normSq_pos.2 (sub_ne_zero.2 (hz a))
  have heq : ∑ a, -z.im / Complex.normSq (z - (d a : ℂ)) =
      -z.im * ∑ a, (Complex.normSq (z - (d a : ℂ)))⁻¹ := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [div_eq_mul_inv]
  rw [heq] at him
  have hS : 0 < ∑ a, (Complex.normSq (z - (d a : ℂ)))⁻¹ :=
    sum_pos (fun a _ => inv_pos.2 (hpos a)) univ_nonempty
  have := (mul_eq_zero.1 him).resolve_right hS.ne'
  linarith

/-- The logarithmic derivative is strictly decreasing across a root-free interval, so two
distinct real critical non-roots are separated by a root. -/
theorem crit_sep {d : ι → ℝ} {z z' : ℝ} (hzz : z < z')
    (h0 : (rootPoly d).eval z ≠ 0) (h1 : (derivative (rootPoly d)).eval z = 0)
    (h0' : (rootPoly d).eval z' ≠ 0) (h1' : (derivative (rootPoly d)).eval z' = 0) :
    ∃ a, z < d a ∧ d a < z' := by
  by_contra hne
  push Not at hne
  have hs := sum_inv_eq_zero h0 h1
  have hs' := sum_inv_eq_zero h0' h1'
  have hz := ne_of_eval_ne_zero h0
  have hz' := ne_of_eval_ne_zero h0'
  have hlt : ∑ a, (z' - d a)⁻¹ < ∑ a, (z - d a)⁻¹ := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    rcases lt_or_gt_of_ne (hz a) with h | h
    · have h2 : z' < d a := lt_of_le_of_ne (hne a h) (hz' a)
      exact (inv_lt_inv_of_neg (by linarith) (by linarith)).2 (by linarith)
    · exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith)
  linarith

theorem crit_has_left {d : ι → ℝ} {z : ℝ} (h0 : (rootPoly d).eval z ≠ 0)
    (h1 : (derivative (rootPoly d)).eval z = 0) : ∃ a, d a < z := by
  by_contra hne
  push Not at hne
  have hs := sum_inv_eq_zero h0 h1
  have hz := ne_of_eval_ne_zero h0
  have : ∑ a, (z - d a)⁻¹ < ∑ _a : ι, (0 : ℝ) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    have : z < d a := lt_of_le_of_ne (hne a) (hz a)
    exact inv_lt_zero'.2 (by linarith)
  simp at this; linarith

theorem crit_has_right {d : ι → ℝ} {z : ℝ} (h0 : (rootPoly d).eval z ≠ 0)
    (h1 : (derivative (rootPoly d)).eval z = 0) : ∃ a, z < d a := by
  by_contra hne
  push Not at hne
  have hs := sum_inv_eq_zero h0 h1
  have hz := ne_of_eval_ne_zero h0
  have : ∑ _a : ι, (0 : ℝ) < ∑ a, (z - d a)⁻¹ := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    have : d a < z := lt_of_le_of_ne (hne a) (Ne.symm (hz a))
    exact inv_pos.2 (by linarith)
  simp at this; linarith

omit [DecidableEq ι] [Nonempty ι] in
/-- Sign of a product with a prescribed set of negative factors. -/
theorem sign_prod (f : ι → ℝ) (P : ι → Prop) [DecidablePred P] (hneg : ∀ a, P a → f a < 0)
    (hpos : ∀ a, ¬ P a → 0 < f a) : 0 < (-1 : ℝ) ^ (univ.filter P).card * ∏ a, f a := by
  rw [← prod_filter_mul_prod_filter_not univ P]
  have h1 : ∏ a ∈ univ.filter P, f a = (-1) ^ (univ.filter P).card * ∏ a ∈ univ.filter P, -f a := by
    rw [← prod_const, ← prod_mul_distrib]; exact prod_congr rfl fun a _ => by ring
  rw [h1, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  refine mul_pos (prod_pos fun a ha => ?_) (prod_pos fun a ha => ?_)
  · have := hneg a (mem_filter.1 ha).2; linarith
  · exact hpos a (mem_filter.1 ha).2

end RealCrit

/-! ## Counting distinct roots of `h - w` -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Real critical points of `h` at level `w`. -/
noncomputable def critSet (d : ι → ℝ) (w : ℝ) : Finset ℝ :=
  (derivative (rootPoly d)).roots.toFinset.filter fun z => (rootPoly d).eval z = w

omit [DecidableEq ι] in
theorem rootPoly_derivative_ne_zero (d : ι → ℝ) : derivative (rootPoly d) ≠ 0 := by
  intro h
  have := derivative_eq_zero.1 h
  rw [rootPoly_natDegree] at this
  exact Fintype.card_ne_zero this

omit [DecidableEq ι] in
theorem mem_critSet {d : ι → ℝ} {w z : ℝ} :
    z ∈ critSet d w ↔ (derivative (rootPoly d)).eval z = 0 ∧ (rootPoly d).eval z = w := by
  simp [critSet, mem_roots (rootPoly_derivative_ne_zero d)]

omit [DecidableEq ι] [Nonempty ι] in
theorem rootPoly_map (d : ι → ℝ) :
    (rootPoly d).map (algebraMap ℝ ℂ) = rootPoly (fun a => (d a : ℂ)) := by
  simp [rootPoly, Polynomial.map_prod]

omit [DecidableEq ι] [Nonempty ι] in
theorem eval_ofReal (d : ι → ℝ) (x : ℝ) :
    (rootPoly (fun a => (d a : ℂ))).eval (x : ℂ) = (((rootPoly d).eval x : ℝ) : ℂ) := by
  simp [rootPoly_eval]

omit [Nonempty ι] in
theorem derivative_eval_ofReal (d : ι → ℝ) (x : ℝ) :
    (derivative (rootPoly (fun a => (d a : ℂ)))).eval (x : ℂ) =
      (((derivative (rootPoly d)).eval x : ℝ) : ℂ) := by
  simp [rootPoly_derivative_eval]

omit [Nonempty ι] in
theorem derivative2_eval_ofReal (d : ι → ℝ) (x : ℝ) :
    (derivative (derivative (rootPoly (fun a => (d a : ℂ))))).eval (x : ℂ) =
      (((derivative (derivative (rootPoly d))).eval x : ℝ) : ℂ) := by
  simp [rootPoly_derivative2_eval]

/-- The complexified characteristic polynomial `h - w`. -/
noncomputable abbrev cpoly (d : ι → ℝ) (w : ℝ) : ℂ[X] := (rootPoly d - C w).map (algebraMap ℝ ℂ)

omit [DecidableEq ι] [Nonempty ι] in
theorem cpoly_eq (d : ι → ℝ) (w : ℝ) : cpoly d w = rootPoly (fun a => (d a : ℂ)) - C (w : ℂ) := by
  simp [cpoly, Polynomial.map_sub, rootPoly_map]

omit [DecidableEq ι] [Nonempty ι] in
theorem cpoly_natDegree (d : ι → ℝ) (w : ℝ) : (cpoly d w).natDegree = Fintype.card ι := by
  rw [cpoly_eq, natDegree_sub_C, rootPoly_natDegree]

omit [DecidableEq ι] in
theorem cpoly_ne_zero (d : ι → ℝ) (w : ℝ) : cpoly d w ≠ 0 := by
  intro h
  have := cpoly_natDegree d w
  rw [h, natDegree_zero] at this
  exact Fintype.card_ne_zero this.symm

omit [DecidableEq ι] [Nonempty ι] in
theorem cpoly_derivative (d : ι → ℝ) (w : ℝ) :
    derivative (cpoly d w) = derivative (rootPoly (fun a => (d a : ℂ))) := by
  rw [cpoly_eq, derivative_sub, derivative_C, sub_zero]

/-- A root of `h - w` that is also a root of its derivative is real and lies in `critSet`. -/
theorem double_root_real {d : ι → ℝ} {w : ℝ} (hw : w ≠ 0) {z : ℂ}
    (hz : (cpoly d w).IsRoot z) (hz' : (derivative (cpoly d w)).IsRoot z) :
    z = (z.re : ℂ) ∧ z.re ∈ critSet d w := by
  rw [cpoly_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] at hz
  rw [cpoly_derivative, IsRoot] at hz'
  have h0 : (rootPoly (fun a => (d a : ℂ))).eval z ≠ 0 := by
    rw [hz]; exact_mod_cast hw
  have him := complex_crit_real h0 hz'
  have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨hzre, mem_critSet.2 ⟨?_, ?_⟩⟩
  · rw [hzre, derivative_eval_ofReal] at hz'; exact_mod_cast hz'
  · rw [hzre, eval_ofReal] at hz; exact_mod_cast hz

theorem rootMultiplicity_le_two {d : ι → ℝ} {w : ℝ} (hw : w ≠ 0) (z : ℂ) :
    (cpoly d w).rootMultiplicity z ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have h2 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
  have h1 := ((one_lt_rootMultiplicity_iff_isRoot (t := z) (cpoly_ne_zero d w)).1 (by omega))
  obtain ⟨hzre, hcrit⟩ := double_root_real hw h1.1 h1.2
  rw [mem_critSet] at hcrit
  have hw0 : (rootPoly d).eval z.re ≠ 0 := by rw [hcrit.2]; exact hw
  apply real_crit_second_ne hw0 hcrit.1
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h2
  rw [cpoly_derivative, IsRoot, hzre, derivative2_eval_ofReal] at h2
  exact_mod_cast h2

theorem one_lt_rootMultiplicity_iff {d : ι → ℝ} {w : ℝ} (hw : w ≠ 0) (z : ℂ) :
    1 < (cpoly d w).rootMultiplicity z ↔ z = (z.re : ℂ) ∧ z.re ∈ critSet d w := by
  rw [one_lt_rootMultiplicity_iff_isRoot (cpoly_ne_zero d w)]
  refine ⟨fun h => double_root_real hw h.1 h.2, fun ⟨hzre, hc⟩ => ?_⟩
  rw [mem_critSet] at hc
  rw [hzre, cpoly_derivative, cpoly_eq, IsRoot, IsRoot, eval_sub, eval_C, eval_ofReal,
    derivative_eval_ofReal, hc.1, hc.2]
  simp

/-- **Lemma 1.** Every root of `h - w` has multiplicity at most two, multiplicity two exactly at
the real critical points of `h` at level `w`; hence the number of distinct roots is
`n - #critSet`. -/
theorem card_roots_toFinset_add (d : ι → ℝ) {w : ℝ} (hw : w ≠ 0) :
    (cpoly d w).roots.toFinset.card + (critSet d w).card = Fintype.card ι := by
  set q := cpoly d w
  set F := q.roots.toFinset
  have hcard : Multiset.card q.roots = Fintype.card ι := by
    rw [← cpoly_natDegree d w]
    exact (splits_iff_card_roots.1 (IsAlgClosed.splits q))
  have hsum : ∑ z ∈ F, q.roots.count z = Fintype.card ι := by
    rw [Multiset.toFinset_sum_count_eq, hcard]
  set G := F.filter fun z => 1 < q.rootMultiplicity z
  have hcount : ∀ z ∈ F, q.roots.count z = 1 + if 1 < q.rootMultiplicity z then 1 else 0 := by
    intro z hz
    rw [count_roots]
    have hpos : 0 < q.rootMultiplicity z :=
      (rootMultiplicity_pos (cpoly_ne_zero d w)).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hz))
    have hle : q.rootMultiplicity z ≤ 2 := rootMultiplicity_le_two hw z
    split_ifs with h <;> omega
  have hFG : F.card + G.card = Fintype.card ι := by
    rw [← hsum, sum_congr rfl hcount, sum_add_distrib, card_filter]
    simp
  have hG : G.card = (critSet d w).card := by
    refine card_nbij' (fun z => z.re) (fun x => (x : ℂ)) ?_ ?_ ?_ ?_
    · intro z hz
      exact ((one_lt_rootMultiplicity_iff hw z).1 (mem_filter.1 hz).2).2
    · intro x hx
      have hx' : (x : ℂ) = ((x : ℂ).re : ℂ) ∧ (x : ℂ).re ∈ critSet d w := by simpa using hx
      have h1 := (one_lt_rootMultiplicity_iff hw (x : ℂ)).2 hx'
      refine mem_filter.2 ⟨Multiset.mem_toFinset.2 ?_, h1⟩
      exact (mem_roots (cpoly_ne_zero d w)).2
        ((one_lt_rootMultiplicity_iff_isRoot (cpoly_ne_zero d w)).1 h1).1
    · intro z hz
      exact ((one_lt_rootMultiplicity_iff hw z).1 (mem_filter.1 hz).2).1.symm
    · intro x _; simp
  omega

/-- **Lemma 1** in one statement: every root of `h - w` has multiplicity at most two, the double
roots are exactly the real critical points of `h` at level `w`, and the distinct roots number
`n - #critSet`. -/
theorem repeated_roots_eq_critical_hits (d : ι → ℝ) {w : ℝ} (hw : w ≠ 0) :
    (∀ z : ℂ, (cpoly d w).rootMultiplicity z ≤ 2 ∧
      (1 < (cpoly d w).rootMultiplicity z ↔ z = (z.re : ℂ) ∧ z.re ∈ critSet d w)) ∧
    (cpoly d w).roots.toFinset.card + (critSet d w).card = Fintype.card ι :=
  ⟨fun z => ⟨rootMultiplicity_le_two hw z, one_lt_rootMultiplicity_iff hw z⟩,
    card_roots_toFinset_add d hw⟩

end Count

/-! ## The upper bound -/

section Upper

theorem card_le_of_parity (T : Finset ℕ) (c lo hi : ℕ) (hc : c ≤ 1)
    (hT : ∀ v ∈ T, v % 2 = c ∧ lo ≤ v ∧ v ≤ hi) :
    T.card ≤ (hi + 2 - c) / 2 - (lo + 1 - c) / 2 := by
  have h := Finset.card_le_card_of_injOn (fun v => v / 2)
    (t := Finset.Ico ((lo + 1 - c) / 2) ((hi + 2 - c) / 2)) (s := T)
    (fun v hv => by
      have := hT v hv
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega)
    (fun v hv v' hv' he => by
      have := hT v hv; have := hT v' hv'
      simp only at he
      omega)
  simpa using h

theorem parity_bound (n ℓ a c t1 t2 t : ℕ) (hn : 1 ≤ n) (hc : c ≤ 1) (hℓ : ℓ ≤ n) (ha : a ≤ ℓ)
    (h1 : t1 ≤ (a + 2 - c) / 2 - (1 + 1 - c) / 2)
    (h2 : t2 ≤ (n - 1 + 2 - c) / 2 - (a + (n - ℓ) + 1 - c) / 2)
    (ht : t ≤ t1 + t2) (htot : t ≤ (n - 1 + 2 - c) / 2 - (1 + 1 - c) / 2) :
    t ≤ N_max n ℓ := by
  unfold N_max
  simp only [Nat.even_iff]
  split_ifs <;> omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] in
theorem crit_props {d : ι → ℝ} {w z : ℝ} (hw : w ≠ 0) (hz : z ∈ critSet d w) :
    (rootPoly d).eval z ≠ 0 ∧ (derivative (rootPoly d)).eval z = 0 := by
  rw [mem_critSet] at hz; exact ⟨by rw [hz.2]; exact hw, hz.1⟩

/-- Count of roots below `z`. -/
noncomputable def below (d : ι → ℝ) (z : ℝ) : ℕ := (univ.filter fun a => d a < z).card

theorem below_lt {d : ι → ℝ} {w z z' : ℝ} (hw : w ≠ 0) (hz : z ∈ critSet d w)
    (hz' : z' ∈ critSet d w) (hlt : z < z') : below d z < below d z' := by
  obtain ⟨h0, h1⟩ := crit_props hw hz
  obtain ⟨h0', h1'⟩ := crit_props hw hz'
  obtain ⟨a, ha1, ha2⟩ := crit_sep hlt h0 h1 h0' h1'
  apply card_lt_card
  refine (ssubset_iff_of_subset fun b hb => ?_).2 ⟨a, by simp [ha2], by simp; linarith⟩
  simp only [mem_filter, mem_univ, true_and] at hb ⊢; linarith

/-- **Upper bound on coincidences.** -/
theorem critSet_card_le (d : ι → ℝ) {w : ℝ} (hw : w ≠ 0) :
    (critSet d w).card ≤ N_max (Fintype.card ι) (univ.filter fun a => d a ≠ 0).card := by
  set n := Fintype.card ι
  set E := critSet d w
  set a0 := (univ.filter fun a => d a < 0).card
  set m := (univ.filter fun a => d a = 0).card
  set ℓ := (univ.filter fun a => d a ≠ 0).card
  have hmℓ : m + ℓ = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun a => d a = 0)
    simp only [card_univ] at this
    exact this
  have ha0m : a0 + m ≤ n := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun a _ h1 h2 => by linarith)]
    exact card_le_univ _
  have hn : 1 ≤ n := Fintype.card_pos
  set c := (n + if 0 < w then 0 else 1) % 2
  have hinj : Set.InjOn (below d) E := by
    intro z hz z' hz' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := below_lt hw hz hz' h; omega
    · have := below_lt hw hz' hz h; omega
  have hprops : ∀ z ∈ E, below d z % 2 = c ∧ 1 ≤ below d z ∧ below d z ≤ n - 1 ∧
      (below d z ≤ a0 ∨ a0 + m ≤ below d z) := by
    intro z hz
    obtain ⟨h0, h1⟩ := crit_props hw hz
    have hne := ne_of_eval_ne_zero h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- parity from the sign of `h(z) = w`
      have hs := sign_prod (fun a => z - d a) (fun a => ¬ d a < z)
        (fun a ha => by have := lt_of_le_of_ne (not_lt.1 ha) (hne a); simp; linarith)
        (fun a ha => by simp at ha; simp; linarith)
      rw [← rootPoly_eval, (mem_critSet.1 hz).2] at hs
      have hk := card_filter_add_card_filter_not (s := (univ : Finset ι))
        (fun a => d a < z)
      simp only [card_univ] at hk
      unfold below
      set k := (univ.filter fun a => ¬ d a < z).card
      rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow, one_mul] at hs
        have : (0 : ℝ) < w := hs
        simp only [c, if_pos this]
        rw [Nat.even_iff] at he; omega
      · rw [ho.neg_one_pow] at hs
        have : ¬ (0 : ℝ) < w := by linarith
        simp only [c, if_neg this]
        rw [Nat.odd_iff] at ho; omega
    · obtain ⟨a, ha⟩ := crit_has_left h0 h1
      exact card_pos.2 ⟨a, by simp [ha]⟩
    · obtain ⟨b, hb⟩ := crit_has_right h0 h1
      have : below d z < n := by
        apply card_lt_card
        refine (ssubset_iff_of_subset (subset_univ _)).2 ⟨b, mem_univ b, ?_⟩
        simp; linarith
      omega
    · rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
      · left; apply card_le_card; intro b hb; simp at hb ⊢; linarith
      · left; simp [below, a0, hz0]
      · right
        rw [← card_union_of_disjoint (disjoint_filter.2 fun a _ h1 h2 => by linarith)]
        apply card_le_card; intro b hb
        simp only [mem_union, mem_filter, mem_univ, true_and] at hb ⊢
        rcases hb with hb | hb <;> linarith
  set T := E.image (below d)
  have hT : T.card = E.card := card_image_of_injOn hinj
  have hTprops : ∀ v ∈ T, v % 2 = c ∧ 1 ≤ v ∧ v ≤ n - 1 ∧ (v ≤ a0 ∨ a0 + m ≤ v) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    exact hprops z hz
  have hc : c ≤ 1 := by omega
  have h1 := card_le_of_parity (T.filter (· ≤ a0)) c 1 a0 hc (fun v hv => by
    have := hTprops v (mem_filter.1 hv).1; have := (mem_filter.1 hv).2; omega)
  have h2 := card_le_of_parity (T.filter (fun v => a0 + m ≤ v)) c (a0 + m) (n - 1) hc
    (fun v hv => by have := hTprops v (mem_filter.1 hv).1; have := (mem_filter.1 hv).2; omega)
  have htot := card_le_of_parity T c 1 (n - 1) hc (fun v hv => by
    have := hTprops v hv; omega)
  have hsplit : T.card ≤ (T.filter (· ≤ a0)).card + (T.filter (fun v => a0 + m ≤ v)).card := by
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    have := hTprops v hv
    rcases this.2.2.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hv, h⟩)
  rw [← hT]
  have hm : m = n - ℓ := by omega
  rw [hm] at h2 hsplit
  exact parity_bound n ℓ a0 c _ _ T.card hn hc (by omega) (by omega) h1 h2 hsplit htot

end Upper


/-! ## Characteristic polynomial of a cycle pattern -/

section Charpoly

open Fin.CommRing in
theorem perm_cases {m : ℕ} (σ : Equiv.Perm (Fin (m + 1 + 1)))
    (hσ : ∀ i, σ i = i ∨ σ i = i - 1) : σ = 1 ∨ σ = (finRotate (m + 1 + 1)).symm := by
  have hσ0 : ∀ i, (finRotate (m + 1 + 1)).symm i = i - 1 := by
    intro i; rw [Equiv.symm_apply_eq, finRotate_apply]; ring
  by_cases h : ∀ i, σ i = i
  · left; exact Equiv.ext fun i => by simp [h i]
  · right
    push Not at h
    obtain ⟨i0, hi0⟩ := h
    have hi0' : σ i0 = i0 - 1 := (hσ i0).resolve_left hi0
    have step : ∀ k : ℕ, σ (i0 - k) = i0 - k - 1 := by
      intro k
      induction k with
      | zero => simpa using hi0'
      | succ k ih =>
        rcases hσ (i0 - ((k + 1 : ℕ) : Fin (m + 1 + 1))) with h | h
        · exfalso
          have h' : σ (i0 - ((k + 1 : ℕ) : Fin (m + 1 + 1))) = σ (i0 - k) := by
            rw [h, ih]; push_cast; ring
          have h'' := σ.injective h'
          have h10 : (1 : Fin (m + 1 + 1)) = 0 := by
            push_cast at h''; linear_combination -h''
          exact absurd h10 (by simp)
        · exact h
    refine Equiv.ext fun j => ?_
    have := step ((i0 - j).val)
    rw [Fin.cast_val_eq_self, sub_sub_cancel] at this
    rw [this, hσ0]

open Fin.CommRing in
/-- The characteristic polynomial of a matrix with an `n`-cycle pattern is
`∏ (X - A i i) - ∏ A i (i+1)`. -/
theorem charpoly_cyclePattern {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclePattern n S A) :
    A.charpoly = (∏ i : Fin n, (X - C (A i i))) - C (∏ i, A i (finRotate n i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  set σ0 : Equiv.Perm (Fin (m + 1 + 1)) := (finRotate (m + 1 + 1)).symm
  have hσ0 : ∀ i, σ0 i = i - 1 := by
    intro i; rw [Equiv.symm_apply_eq, finRotate_apply]; ring
  have hnext : ∀ i : Fin (m + 1 + 1), finRotate (m + 1 + 1) i = i + 1 :=
    fun i => finRotate_apply i
  have hne1 : ∀ i : Fin (m + 1 + 1), i - 1 ≠ i := by
    intro i h
    have : (1 : Fin (m + 1 + 1)) = 0 := by linear_combination -h
    exact absurd this (by simp)
  have hzero : ∀ i j : Fin (m + 1 + 1), j ≠ i + 1 → j ≠ i → A i j = 0 := by
    intro i j h1 h2
    by_contra h
    rcases (hA i j).1 h with h' | h'
    · exact h1 (h'.trans (hnext i))
    · exact h2 h'.1
  have hσ0ne : (1 : Equiv.Perm (Fin (m + 1 + 1))) ≠ σ0 := by
    intro h
    have := congrArg (fun σ : Equiv.Perm (Fin (m + 1 + 1)) => σ 0) h
    simp only [Equiv.Perm.one_apply, hσ0] at this
    exact hne1 0 this.symm
  rw [Matrix.charpoly, Matrix.det_apply, Fintype.sum_eq_add 1 σ0 hσ0ne]
  · congr 1
    · simp [Matrix.charmatrix_apply_eq]
    · have hprod : ∏ i, Matrix.charmatrix A (σ0 i) i = ∏ i, -C (A (i - 1) i) := by
        refine prod_congr rfl fun i _ => ?_
        rw [hσ0, Matrix.charmatrix_apply_ne A _ _ (hne1 i)]
      have hreindex : ∏ i : Fin (m + 1 + 1), A (i - 1) i = ∏ i, A i (finRotate (m + 1 + 1) i) := by
        refine Fintype.prod_equiv (Equiv.subRight 1) _ _ fun i => ?_
        simp [hnext]
      have hsign : Equiv.Perm.sign σ0 = (-1) ^ (m + 1) := by
        simp [σ0, sign_finRotate]
      rw [hprod, hsign]
      have hneg : ∏ i : Fin (m + 1 + 1), -C (A (i - 1) i) =
          (-1) ^ (m + 1 + 1) * C (∏ i, A (i - 1) i) := by
        rw [prod_neg, card_univ, Fintype.card_fin, map_prod]
      rw [hneg, hreindex, Units.smul_def]
      have hpow : (((-1 : ℤˣ) ^ (m + 1) : ℤˣ) : ℤ) = (-1) ^ (m + 1) := by simp
      rw [hpow, zsmul_eq_mul]
      push_cast
      have h2 : ((-1 : ℝ[X]) ^ (m + 1)) * (-1) ^ (m + 1 + 1) = -1 := by
        rw [← pow_add, show m + 1 + (m + 1 + 1) = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]
        simp
      linear_combination (C (∏ i, A i (finRotate (m + 1 + 1) i))) * h2
  · intro σ ⟨h1, h2⟩
    have : ∃ i, σ i ≠ i ∧ σ i ≠ i - 1 := by
      by_contra hall
      push Not at hall
      rcases perm_cases σ fun i => (em (σ i = i)).elim Or.inl fun h => Or.inr (hall i h) with
        h | h
      · exact h1 h
      · exact h2 h
    obtain ⟨i, hi1, hi2⟩ := this
    have hz : Matrix.charmatrix A (σ i) i = 0 := by
      rw [Matrix.charmatrix_apply_ne A _ _ hi1, hzero (σ i) i (fun h => hi2 (eq_sub_of_add_eq h.symm))
        (Ne.symm hi1)]
      simp
    rw [prod_eq_zero (f := fun j => A.charmatrix (σ j) j) (mem_univ i) hz, smul_zero]

/-- An explicit matrix with the cycle pattern: loop entries `d i`, cycle weight `w` on the arc
leaving `i0` and `1` on every other arc. -/
noncomputable def cycleMatrix {n : ℕ} (i0 : Fin n) (d : Fin n → ℝ) (w : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j = i then d i else if j = finRotate n i then (if i = i0 then w else 1) else 0

open Fin.CommRing in
theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  rw [finRotate_apply]
  intro h
  have : (1 : Fin (m + 1 + 1)) = 0 := by linear_combination h
  exact absurd this (by simp)

theorem cycleMatrix_pattern {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n) {d : Fin n → ℝ} {w : ℝ}
    (hw : w ≠ 0) {S : Finset (Fin n)} (hS : ∀ i, d i ≠ 0 ↔ i ∈ S) :
    IsCyclePattern n S (cycleMatrix i0 d w) := by
  intro i j
  have hr := finRotate_ne_self hn i
  unfold cycleMatrix
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    constructor
    · intro h; exact Or.inr ⟨rfl, (hS j).1 h⟩
    · rintro (h | h)
      · exact absurd h.symm hr
      · exact (hS j).2 h.2
  · rw [if_neg hji]
    by_cases hjr : j = finRotate n i
    · rw [if_pos hjr]
      refine ⟨fun _ => Or.inl hjr, fun _ => ?_⟩
      split_ifs
      · exact hw
      · exact one_ne_zero
    · rw [if_neg hjr]
      constructor
      · intro h; exact absurd rfl h
      · rintro (h | h)
        · exact absurd h hjr
        · exact absurd h.1 hji

theorem cycleMatrix_charpoly {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n) {d : Fin n → ℝ} {w : ℝ}
    (hw : w ≠ 0) {S : Finset (Fin n)} (hS : ∀ i, d i ≠ 0 ↔ i ∈ S) :
    (cycleMatrix i0 d w).charpoly = rootPoly d - C w := by
  rw [charpoly_cyclePattern hn (cycleMatrix_pattern hn i0 hw hS)]
  congr 1
  · simp [rootPoly, cycleMatrix]
  · congr 1
    simp only [cycleMatrix, finRotate_ne_self hn, if_false, if_true]
    rw [prod_ite_eq']
    simp

end Charpoly

/-! ## Distinct eigenvalues of a cycle pattern matrix -/

section Eigen

theorem numDistinct_eq {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclePattern n S A) :
    numDistinctEigenvalues A + (critSet (fun i => A i i) (∏ i, A i (finRotate n i))).card = n ∧
      (∏ i, A i (finRotate n i)) ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hw : (∏ i, A i (finRotate n i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => (hA i (finRotate n i)).2 (Or.inl rfl)
  refine ⟨?_, hw⟩
  have h := card_roots_toFinset_add (fun i => A i i) hw
  rw [Fintype.card_fin] at h
  unfold numDistinctEigenvalues
  rw [Matrix.charpoly_map, charpoly_cyclePattern hn hA]
  exact h

theorem diag_ne_zero_iff {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclePattern n S A) (i : Fin n) : A i i ≠ 0 ↔ i ∈ S := by
  rw [hA i i]
  constructor
  · rintro (h | h)
    · exact absurd h.symm (finRotate_ne_self hn i)
    · exact h.2
  · intro h; exact Or.inr ⟨rfl, h⟩

/-- **Upper bound.** -/
theorem upper_bound_distinct {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclePattern n S A) :
    n - N_max n S.card ≤ numDistinctEigenvalues A ∧ numDistinctEigenvalues A ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h, hw⟩ := numDistinct_eq hn hA
  have hle := critSet_card_le (fun i => A i i) hw
  rw [Fintype.card_fin] at hle
  have hS : (univ.filter fun i : Fin n => A i i ≠ 0) = S := by
    ext i; simp [diag_ne_zero_iff hn hA]
  rw [hS] at hle
  omega

end Eigen

/-! ## Realization of critical values

Roots sit at positions `x 0 < x 1 < ⋯ < x D`; the slot `a : ι` is a root at position `κ a`, so
the multiplicity of `x k` is the size of the fibre `κ⁻¹ k`. The critical-value map sends a
configuration to the values of `h` at its `D` gap critical points. It is surjective onto the
open orthant prescribed by the sign rule: its image is open (inverse function theorem; the
Jacobian is injective by a polynomial-degree argument), closed in the orthant (critical values
bound the gaps), and nonempty, while the orthant is convex. -/

section Cauchy

theorem cauchy_kernel {D : ℕ} (x : Fin (D + 1) → ℝ) (u : Fin D → ℝ) (hx : Function.Injective x)
    (hu : Function.Injective u) (hux : ∀ i k, u i ≠ x k) (c μ : Fin (D + 1) → ℝ)
    (hc : ∀ i, ∑ k, c k * (u i - x k)⁻¹ = 0) (hμ : ∀ i, ∑ k, μ k * (u i - x k)⁻¹ = 0)
    (k : Fin (D + 1)) : (∑ r, μ r) * c k = (∑ r, c r) * μ k := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp [Subsingleton.elim (0 : Fin 1) k]; ring
  let M : Fin (D + 1) → ℝ[X] := fun k => ∏ r ∈ univ.erase k, (X - C (x r))
  let Q : (Fin (D + 1) → ℝ) → ℝ[X] := fun f => ∑ k, C (f k) * M k
  have hMm : ∀ k, (M k).Monic := fun k => monic_prod_of_monic _ _ fun r _ => monic_X_sub_C _
  have hMd : ∀ k, (M k).natDegree = D := by
    intro k
    simp only [M]
    rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C _]
    simp [card_erase_of_mem]
  have hMc : ∀ k, (M k).coeff D = 1 := fun k => by
    have := (hMm k).coeff_natDegree; rwa [hMd k] at this
  have hQd : ∀ f, (Q f).natDegree ≤ D := fun f =>
    natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans (hMd k).le
  have hQc : ∀ f, (Q f).coeff D = ∑ k, f k := by
    intro f; simp only [Q, finsetSum_coeff, coeff_C_mul, hMc, mul_one]
  have hQu : ∀ f i, (Q f).eval (u i) = (∏ r, (u i - x r)) * ∑ k, f k * (u i - x k)⁻¹ := by
    intro f i
    simp only [Q, M, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_erase_eq_mul_inv univ (fun r => u i - x r) (mem_univ k) (sub_ne_zero.2 (hux i k))]
    ring
  have hQx : ∀ f j, (Q f).eval (x j) = f j * ∏ r ∈ univ.erase j, (x j - x r) := by
    intro f j
    simp only [Q, M, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [sum_eq_single j]
    · intro k _ hkj
      rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hkj, mem_univ j⟩) (sub_self _), mul_zero]
    · simp
  let R := C (∑ r, μ r) * Q c - C (∑ r, c r) * Q μ
  have hRd : R.natDegree ≤ D := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (hQd c)) ((natDegree_C_mul_le _ _).trans (hQd μ)))
  have hRc : R.coeff D = 0 := by
    simp only [R, coeff_sub, coeff_C_mul, hQc]; ring
  have hR0 : R = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hu (fun i => ?_) ?_
    · simp only [R, eval_sub, eval_mul, eval_C, hQu, hc, hμ, mul_zero, sub_zero]
    · rw [Fintype.card_fin]; have := natDegree_le_pred hRd hRc; omega
  have hxk := congrArg (eval (x k)) hR0
  simp only [R, eval_sub, eval_mul, eval_C, hQx, eval_zero] at hxk
  have hPk : ∏ r ∈ univ.erase k, (x k - x r) ≠ 0 :=
    prod_ne_zero_iff.2 fun r hr => sub_ne_zero.2 (hx.ne (Ne.symm (mem_erase.1 hr).1))
  have h2 : ((∑ r, μ r) * c k - (∑ r, c r) * μ k) * ∏ r ∈ univ.erase k, (x k - x r) = 0 := by
    linear_combination hxk
  have := (mul_eq_zero.1 h2).resolve_right hPk
  linarith

end Cauchy

section Realization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- The polynomial `∏ₐ (X - x (κ a))`. -/
noncomputable abbrev hpoly (κ : ι → Fin (D + 1)) (x : Fin (D + 1) → ℝ) : ℝ[X] :=
  rootPoly fun a => x (κ a)

/-- One point strictly inside each gap. -/
def Adm (x : Fin (D + 1) → ℝ) (u : Fin D → ℝ) : Prop :=
  ∀ i : Fin D, x i.castSucc < u i ∧ u i < x i.succ

theorem fin_dichotomy (k : Fin (D + 1)) (i : Fin D) : k ≤ i.castSucc ∨ i.succ ≤ k := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega

theorem Adm.strictMono {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ} (hp : Adm x u) : StrictMono x :=
  Fin.strictMono_iff_lt_succ.2 fun i => (hp i).1.trans (hp i).2

theorem Adm.nonroot {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ} (hp : Adm x u) (i : Fin D)
    (k : Fin (D + 1)) : u i ≠ x k := by
  rcases fin_dichotomy k i with h | h
  · have := hp.strictMono.monotone h; have := (hp i).1; intro h'; linarith
  · have := hp.strictMono.monotone h; have := (hp i).2; intro h'; linarith

theorem Adm.u_injective {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ} (hp : Adm x u) :
    Function.Injective u := by
  have hlt : ∀ i j : Fin D, i < j → u i < u j := by
    intro i j hij
    have h1 : i.succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hij
    have := hp.strictMono.monotone h1
    have := (hp i).2; have := (hp j).1; linarith
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := hlt i j h'; linarith
  · have := hlt j i h'; linarith

omit [DecidableEq ι] in
theorem Adm.eval_ne_zero (κ : ι → Fin (D + 1)) {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ}
    (hp : Adm x u) (i : Fin D) : (hpoly κ x).eval (u i) ≠ 0 :=
  rootPoly_eval_ne_zero fun a => hp.nonroot i (κ a)

omit [DecidableEq ι] in
theorem adm_sign (κ : ι → Fin (D + 1)) {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ} (hp : Adm x u)
    (i : Fin D) :
    0 < (-1 : ℝ) ^ (univ.filter fun a => i.succ ≤ κ a).card * (hpoly κ x).eval (u i) := by
  rw [rootPoly_eval]
  apply sign_prod
  · intro a ha; have := hp.strictMono.monotone ha; have := (hp i).2; linarith
  · intro a ha
    have h : κ a ≤ i.castSucc := (fin_dichotomy (κ a) i).resolve_right ha
    have := hp.strictMono.monotone h; have := (hp i).1; linarith

/-- Two critical non-roots in the same gap coincide; every critical non-root is a gap point. -/
theorem crit_eq_u (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ) {x : Fin (D + 1) → ℝ}
    {u : Fin D → ℝ} (hp : Adm x u) (hA : ∀ i, (derivative (hpoly κ x)).eval (u i) = 0) {z : ℝ}
    (h0 : (hpoly κ x).eval z ≠ 0) (h1 : (derivative (hpoly κ x)).eval z = 0) : ∃ i, u i = z := by
  obtain ⟨a00, -⟩ := hκ 0
  have : Nonempty ι := ⟨a00⟩
  have hmono := hp.strictMono
  have hne := ne_of_eval_ne_zero h0
  obtain ⟨a, ha⟩ := crit_has_left h0 h1
  obtain ⟨b, hb⟩ := crit_has_right h0 h1
  set K := univ.filter fun k => x k < z with hKdef
  have hK : K.Nonempty := ⟨κ a, by simp [K, ha]⟩
  set k1 := K.max' hK
  have hk1 : x k1 < z := (mem_filter.1 (K.max'_mem hK)).2
  have hk1lt : k1.val < D := by
    by_contra hcon
    have : κ b ≤ k1 := by rw [Fin.le_iff_val_le_val]; have := (κ b).isLt; omega
    have := hmono.monotone this; linarith
  set i : Fin D := ⟨k1.val, hk1lt⟩
  have hci : i.castSucc = k1 := Fin.ext rfl
  have hsi : z < x i.succ := by
    have hnot : i.succ ∉ K := by
      intro hm
      have := K.le_max' _ hm
      change i.succ ≤ k1 at this
      rw [Fin.le_iff_val_le_val, Fin.val_succ] at this
      simp only [i] at this
      omega
    have hle : z ≤ x i.succ := by simpa [K] using hnot
    obtain ⟨a2, ha2⟩ := hκ i.succ
    exact lt_of_le_of_ne hle (by have := hne a2; rwa [ha2] at this)
  refine ⟨i, ?_⟩
  by_contra hzu
  have hu0 := hp.eval_ne_zero κ i
  rcases lt_or_gt_of_ne hzu with h | h
  · obtain ⟨c, hc1, hc2⟩ := crit_sep h hu0 (hA i) h0 h1
    rcases fin_dichotomy (κ c) i with hc | hc
    · have := hmono.monotone hc; have := (hp i).1; linarith
    · have := hmono.monotone hc; linarith
  · obtain ⟨c, hc1, hc2⟩ := crit_sep h h0 h1 hu0 (hA i)
    rcases fin_dichotomy (κ c) i with hc | hc
    · have := hmono.monotone hc; rw [hci] at this; linarith
    · have := hmono.monotone hc; have := (hp i).2; linarith

theorem critSet_realized (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ)
    {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ} (hp : Adm x u)
    (hA : ∀ i, (derivative (hpoly κ x)).eval (u i) = 0) {w : ℝ} (hw : w ≠ 0) :
    (critSet (fun a => x (κ a)) w).card =
      (univ.filter fun i => (hpoly κ x).eval (u i) = w).card := by
  obtain ⟨a00, -⟩ := hκ 0
  have : Nonempty ι := ⟨a00⟩
  symm
  refine card_bij (fun i _ => u i) (fun i hi => mem_critSet.2 ⟨hA i, (mem_filter.1 hi).2⟩)
    (fun i _ j _ h => hp.u_injective h) (fun z hz => ?_)
  obtain ⟨h1, h2⟩ := mem_critSet.1 hz
  have h0 : (hpoly κ x).eval z ≠ 0 := by rw [h2]; exact hw
  obtain ⟨i, rfl⟩ := crit_eq_u κ hκ hp hA h0 h1
  exact ⟨i, mem_filter.2 ⟨mem_univ i, h2⟩, rfl⟩


/-- Gap lengths are controlled by the critical values: each gap point is at distance at least
`gap / (n + 1)` from every root. -/
theorem gap_bound (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ) {x : Fin (D + 1) → ℝ}
    {u : Fin D → ℝ} (hp : Adm x u) (hA : ∀ i, (derivative (hpoly κ x)).eval (u i) = 0)
    (i : Fin D) :
    ((x i.succ - x i.castSucc) / (Fintype.card ι + 1)) ^ Fintype.card ι ≤
      |(hpoly κ x).eval (u i)| := by
  obtain ⟨a00, -⟩ := hκ 0
  have : Nonempty ι := ⟨a00⟩
  set n := Fintype.card ι
  have hl : 0 < u i - x i.castSucc := by linarith [(hp i).1]
  have hr : 0 < x i.succ - u i := by linarith [(hp i).2]
  have hmono := hp.strictMono
  have hcls : ∀ a, x (κ a) ≤ x i.castSucc ∨ x i.succ ≤ x (κ a) := fun a =>
    (fin_dichotomy (κ a) i).imp (fun h => hmono.monotone h) (fun h => hmono.monotone h)
  have hsum := sum_inv_eq_zero (hp.eval_ne_zero κ i) (hA i)
  set P : ι → Prop := fun a => x (κ a) ≤ x i.castSucc
  set f : ι → ℝ := fun a => (u i - x (κ a))⁻¹
  have hsplit := sum_filter_add_sum_filter_not univ P f
  rw [hsum] at hsplit
  obtain ⟨al, hal⟩ := hκ i.castSucc
  obtain ⟨ar, har⟩ := hκ i.succ
  have hn : ((univ.filter P).card : ℝ) ≤ n := by exact_mod_cast card_le_univ _
  have hn' : ((univ.filter fun a => ¬ P a).card : ℝ) ≤ n := by exact_mod_cast card_le_univ _
  have hfl : ∀ a ∈ univ.filter P, 0 ≤ f a ∧ f a ≤ (u i - x i.castSucc)⁻¹ := by
    intro a ha
    have h := (mem_filter.1 ha).2
    have hpos : 0 < u i - x (κ a) := by simp only [P] at h; linarith
    exact ⟨inv_nonneg.2 hpos.le, (inv_le_inv₀ hpos hl).2 (by simp only [P] at h; linarith)⟩
  have hfr : ∀ a ∈ univ.filter (fun a => ¬ P a), -(x i.succ - u i)⁻¹ ≤ f a ∧ f a ≤ 0 := by
    intro a ha
    have h := (hcls a).resolve_left (mem_filter.1 ha).2
    have hneg : u i - x (κ a) < 0 := by linarith
    refine ⟨?_, inv_nonpos.2 hneg.le⟩
    rw [← inv_neg]
    exact (inv_le_inv_of_neg (by linarith) hneg).2 (by linarith)
  have hL1 : (u i - x i.castSucc)⁻¹ ≤ ∑ a ∈ univ.filter P, f a := by
    have hal' : al ∈ univ.filter P := by simp [P, hal]
    have := single_le_sum (fun a ha => (hfl a ha).1) hal'
    simpa [f, hal] using this
  have hL2 : ∑ a ∈ univ.filter P, f a ≤ n * (u i - x i.castSucc)⁻¹ := by
    have := sum_le_card_nsmul (univ.filter P) f _ fun a ha => (hfl a ha).2
    rw [nsmul_eq_mul] at this
    nlinarith [inv_pos.2 hl]
  have hR1 : -(n : ℝ) * (x i.succ - u i)⁻¹ ≤ ∑ a ∈ univ.filter (fun a => ¬ P a), f a := by
    have := card_nsmul_le_sum (univ.filter fun a => ¬ P a) f _ fun a ha => (hfr a ha).1
    rw [nsmul_eq_mul] at this
    nlinarith [inv_pos.2 hr]
  have hR2 : ∑ a ∈ univ.filter (fun a => ¬ P a), f a ≤ -(x i.succ - u i)⁻¹ := by
    have har' : ar ∈ univ.filter fun a => ¬ P a := by
      simp only [P, mem_filter, mem_univ, true_and, har, not_le]
      exact hmono Fin.castSucc_lt_succ
    have := single_le_sum (f := fun a => -f a) (fun a ha => by linarith [(hfr a ha).2]) har'
    rw [sum_neg_distrib] at this
    have hfar : f ar = -(x i.succ - u i)⁻¹ := by
      simp only [f, har]; rw [← inv_neg, neg_sub]
    linarith
  -- the two distances to the gap ends are comparable
  have flip : ∀ p q : ℝ, 0 < p → 0 < q → p⁻¹ ≤ n * q⁻¹ → q ≤ n * p := by
    intro p q hp hq h
    have h' := mul_le_mul_of_nonneg_left h (mul_pos hp hq).le
    have e1 : p * q * p⁻¹ = q := by
      rw [mul_comm p q, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    have e2 : p * q * (n * q⁻¹) = n * p := by
      rw [show p * q * (n * q⁻¹) = n * p * (q * q⁻¹) by ring, mul_inv_cancel₀ hq.ne', mul_one]
    rwa [e1, e2] at h'
  have key1 : x i.succ - u i ≤ n * (u i - x i.castSucc) := flip _ _ hl hr (by linarith)
  have key2 : u i - x i.castSucc ≤ n * (x i.succ - u i) := flip _ _ hr hl (by linarith)
  set δ := (x i.succ - x i.castSucc) / (n + 1)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hδl : δ ≤ u i - x i.castSucc := by
    rw [div_le_iff₀ hn1]; nlinarith
  have hδr : δ ≤ x i.succ - u i := by
    rw [div_le_iff₀ hn1]; nlinarith
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hn1.le
  rw [rootPoly_eval, abs_prod]
  calc δ ^ n = ∏ _a : ι, δ := by rw [prod_const, card_univ]
    _ ≤ ∏ a, |u i - x (κ a)| := by
      refine prod_le_prod (fun _ _ => hδ0) fun a _ => ?_
      rcases hcls a with h | h
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith

/-! ### The critical-value map -/

/-- Configurations and targets. -/
abbrev Cfg (D : ℕ) := (Fin (D + 1) → ℝ) × (Fin D → ℝ)
abbrev Tgt (D : ℕ) := (Fin D → ℝ) × (Fin D → ℝ) × ℝ

/-- `(x, u) ↦ (h'(u), h(u), x k0)`. -/
noncomputable def critMap (κ : ι → Fin (D + 1)) (k0 : Fin (D + 1)) (p : Cfg D) : Tgt D :=
  (fun i => (derivative (hpoly κ p.1)).eval (p.2 i), fun i => (hpoly κ p.1).eval (p.2 i), p.1 k0)

theorem critMap_eq (κ : ι → Fin (D + 1)) (k0 : Fin (D + 1)) :
    critMap κ k0 = fun p : Cfg D =>
      ((fun i => ∑ a, ∏ b ∈ univ.erase a, (p.2 i - p.1 (κ b))),
        (fun i => ∏ a, (p.2 i - p.1 (κ a))), p.1 k0) := by
  funext p; simp only [critMap, rootPoly_derivative_eval, rootPoly_eval]

theorem critMap_contDiff (κ : ι → Fin (D + 1)) (k0 : Fin (D + 1)) :
    ContDiff ℝ 1 (critMap κ k0) := by
  rw [critMap_eq]
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_)
    (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (by fun_prop))
  · exact ContDiff.sum fun a _ => contDiff_prod fun b _ => by fun_prop
  · exact contDiff_prod fun a _ => by fun_prop

theorem hasDerivAt_affine (c e : ℝ) : HasDerivAt (fun t : ℝ => c + t * e) e 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add c

theorem fderiv_dir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {p v : E} (hf : HasFDerivAt f f' p) {y : F}
    (hy : HasDerivAt (fun t : ℝ => f (p + t • v)) y 0) : f' v = y := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact (hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique hy

omit [DecidableEq ι] in
theorem sum_fiber (κ : ι → Fin (D + 1)) (F : Fin (D + 1) → ℝ) :
    ∑ a, F (κ a) = ∑ k, ((univ.filter fun a => κ a = k).card : ℝ) * F k := by
  rw [← sum_fiberwise' univ κ F]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_const, nsmul_eq_mul]

/-- **Injectivity of the Jacobian.** -/
theorem critMap_fderiv_injective (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ)
    (k0 : Fin (D + 1)) {x : Fin (D + 1) → ℝ} {u : Fin D → ℝ} (hp : Adm x u)
    (hA : ∀ i, (derivative (hpoly κ x)).eval (u i) = 0) :
    Function.Injective (fderiv ℝ (critMap κ k0) (x, u)) := by
  obtain ⟨a00, -⟩ := hκ 0
  have : Nonempty ι := ⟨a00⟩
  set L := fderiv ℝ (critMap κ k0) (x, u)
  have hL : HasFDerivAt (critMap κ k0) L (x, u) :=
    ((critMap_contDiff κ k0).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h0 : ∀ i, (hpoly κ x).eval (u i) ≠ 0 := hp.eval_ne_zero κ
  have hsum0 : ∀ i, ∑ a, (u i - x (κ a))⁻¹ = 0 := fun i => sum_inv_eq_zero (h0 i) (hA i)
  rw [injective_iff_map_eq_zero]
  rintro ⟨dx, du⟩ hv
  let π3 : Tgt D →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let πB : Fin D → Tgt D →L[ℝ] ℝ := fun i => (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let πA : Fin D → Tgt D →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  -- third component: `dx k0 = 0`
  have h3 : dx k0 = 0 := by
    have hfun : (fun t : ℝ => π3 (critMap κ k0 ((x, u) + t • (dx, du)))) =
        fun t => x k0 + t * dx k0 := by
      funext t
      show (x + t • dx) k0 = _
      simp
    have hder : HasDerivAt (fun t : ℝ => π3 (critMap κ k0 ((x, u) + t • (dx, du)))) (dx k0) 0 := by
      rw [hfun]; exact hasDerivAt_affine _ _
    have := fderiv_dir ((π3.hasFDerivAt).comp (x, u) hL) hder
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at this
    exact this.symm
  -- value components: `∑ₐ dx (κ a) / (u i - x (κ a)) = 0`
  have hB : ∀ i, ∑ a, dx (κ a) * (u i - x (κ a))⁻¹ = 0 := by
    intro i
    have hfac : ∀ a ∈ (univ : Finset ι), HasDerivAt
        (fun t : ℝ => (u i - x (κ a)) + t * (du i - dx (κ a))) (du i - dx (κ a)) 0 :=
      fun a _ => hasDerivAt_affine _ _
    have hprod := HasDerivAt.fun_finsetProd hfac
    have hfun : (fun t : ℝ => πB i (critMap κ k0 ((x, u) + t • (dx, du)))) =
        fun t => ∏ a, ((u i - x (κ a)) + t * (du i - dx (κ a))) := by
      funext t
      show (hpoly κ (x + t • dx)).eval ((u + t • du) i) = _
      rw [rootPoly_eval]
      refine prod_congr rfl fun a _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hder : HasDerivAt (fun t : ℝ => πB i (critMap κ k0 ((x, u) + t • (dx, du))))
        (∑ a, (∏ b ∈ univ.erase a, (u i - x (κ b))) * (du i - dx (κ a))) 0 := by
      rw [hfun]
      exact hprod.congr_deriv (by simp)
    have := fderiv_dir ((πB i).hasFDerivAt.comp (x, u) hL) hder
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at this
    have hrw : ∑ a, (∏ b ∈ univ.erase a, (u i - x (κ b))) * (du i - dx (κ a)) =
        (hpoly κ x).eval (u i) * (du i * ∑ a, (u i - x (κ a))⁻¹ -
          ∑ a, dx (κ a) * (u i - x (κ a))⁻¹) := by
      have hterm : ∀ a, (∏ b ∈ univ.erase a, (u i - x (κ b))) * (du i - dx (κ a)) =
          (hpoly κ x).eval (u i) *
            (du i * (u i - x (κ a))⁻¹ - dx (κ a) * (u i - x (κ a))⁻¹) := by
        intro a
        rw [rootPoly_eval, prod_erase_eq_mul_inv univ (fun b => u i - x (κ b)) (mem_univ a)
          (sub_ne_zero.2 (hp.nonroot i (κ a)))]
        ring
      rw [sum_congr rfl fun a _ => hterm a, ← mul_sum, sum_sub_distrib, ← mul_sum]
    rw [hrw, hsum0 i, mul_zero, zero_sub, mul_neg] at this
    exact (mul_eq_zero.1 (neg_eq_zero.1 this.symm)).resolve_left (h0 i)
  -- polynomial-degree step: `dx` is constant, hence zero
  set μ : Fin (D + 1) → ℝ := fun k => ((univ.filter fun a => κ a = k).card : ℝ)
  have hμpos : ∀ k, μ k ≠ 0 := by
    intro k
    obtain ⟨a, ha⟩ := hκ k
    exact Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simp [ha]⟩)
  have hμsum : ∑ k, μ k = Fintype.card ι := by
    have := sum_fiber κ (fun _ => (1 : ℝ))
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [this]
  have hux : ∀ i k, u i ≠ x k := hp.nonroot
  have hker := cauchy_kernel x u hp.strictMono.injective hp.u_injective hux (fun k => μ k * dx k) μ
    (fun i => by rw [← hB i, sum_fiber κ (fun k => dx k * (u i - x k)⁻¹)]
                 exact sum_congr rfl fun k _ => by ring)
    (fun i => by rw [← hsum0 i, sum_fiber κ (fun k => (u i - x k)⁻¹)])
  have hconst : ∀ k, (∑ r, μ r) * dx k = ∑ r, μ r * dx r := by
    intro k
    have := hker k
    have h' : ((∑ r, μ r) * dx k - ∑ r, μ r * dx r) * μ k = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (hμpos k))
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdx : dx = 0 := by
    have hk0 := hconst k0
    rw [h3, mul_zero] at hk0
    funext k
    have := hconst k
    rw [← hk0, hμsum] at this
    simpa [hcard.ne'] using this
  subst hdx
  -- derivative components: `h''(u i) du i = 0`
  have hdu : du = 0 := by
    funext i
    have hin : HasDerivAt (fun t : ℝ => u i + t * du i) (du i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (du i)).const_add (u i)
    have hout : HasDerivAt (fun z => (derivative (hpoly κ x)).eval z)
        ((derivative (derivative (hpoly κ x))).eval (u i + 0 * du i)) (u i + 0 * du i) := by
      simpa using Polynomial.hasDerivAt (derivative (hpoly κ x)) (u i)
    have hcomp := hout.comp (0 : ℝ) hin
    have hfun : (fun t : ℝ => πA i (critMap κ k0 ((x, u) + t • ((0 : Fin (D + 1) → ℝ), du)))) =
        fun t => (derivative (hpoly κ x)).eval (u i + t * du i) := by
      funext t
      show (derivative (hpoly κ (x + t • (0 : Fin (D + 1) → ℝ)))).eval ((u + t • du) i) = _
      simp
    have hder : HasDerivAt
        (fun t : ℝ => πA i (critMap κ k0 ((x, u) + t • ((0 : Fin (D + 1) → ℝ), du))))
        ((derivative (derivative (hpoly κ x))).eval (u i) * du i) 0 := by
      rw [hfun]
      exact hcomp.congr_deriv (by simp)
    have := fderiv_dir ((πA i).hasFDerivAt.comp (x, u) hL) hder
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (real_crit_second_ne (h0 i) (hA i))
  subst hdu
  rfl

/-- The set of realizable critical-value vectors (with `x k0 = t`). -/
def Img (κ : ι → Fin (D + 1)) (k0 : Fin (D + 1)) (t : ℝ) : Set (Fin D → ℝ) :=
  {y | ∃ p : Cfg D, Adm p.1 p.2 ∧ critMap κ k0 p = (0, y, t)}

/-- The open orthant given by the sign rule. -/
def Osign (κ : ι → Fin (D + 1)) : Set (Fin D → ℝ) :=
  {y | ∀ i, 0 < (-1 : ℝ) ^ (univ.filter fun a => i.succ ≤ κ a).card * y i}

theorem isOpen_adm : IsOpen {p : Cfg D | Adm p.1 p.2} := by
  have : {p : Cfg D | Adm p.1 p.2} =
      ⋂ i : Fin D, ({p : Cfg D | p.1 i.castSucc < p.2 i} ∩ {p | p.2 i < p.1 i.succ}) := by
    ext p; simp [Adm, Set.mem_iInter]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

omit [DecidableEq ι] in
theorem critMap_fst {κ : ι → Fin (D + 1)} {k0 : Fin (D + 1)} {p : Cfg D} {y : Fin D → ℝ} {t : ℝ}
    (h : critMap κ k0 p = (0, y, t)) :
    (∀ i, (derivative (hpoly κ p.1)).eval (p.2 i) = 0) ∧
      (∀ i, (hpoly κ p.1).eval (p.2 i) = y i) ∧ p.1 k0 = t := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := congrArg (fun q : Tgt D => q.1 i) h; simpa [critMap] using this
  · have := congrArg (fun q : Tgt D => q.2.1 i) h; simpa [critMap] using this
  · have := congrArg (fun q : Tgt D => q.2.2) h; simpa [critMap] using this

/-- **Open image** (inverse function theorem). -/
theorem isOpen_img (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ) (k0 : Fin (D + 1))
    (t : ℝ) : IsOpen (Img κ k0 t) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨⟨x, u⟩, hp, hpy⟩
  have hA := (critMap_fst hpy).1
  have hinj := critMap_fderiv_injective κ hκ k0 hp hA
  have hdim : Module.finrank ℝ (Cfg D) = Module.finrank ℝ (Tgt D) := by
    simp [Module.finrank_prod]; ring
  set L := fderiv ℝ (critMap κ k0) (x, u)
  let e : Cfg D ≃L[ℝ] Tgt D :=
    (LinearMap.linearEquivOfInjective (L : Cfg D →ₗ[ℝ] Tgt D) hinj hdim).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (critMap κ k0) (e : Cfg D →L[ℝ] Tgt D) (x, u) := by
    have := ((critMap_contDiff κ k0).contDiffAt (x := (x, u))).hasStrictFDerivAt (by norm_num)
    have he : (e : Cfg D →L[ℝ] Tgt D) = fderiv ℝ (critMap κ k0) (x, u) :=
      ContinuousLinearMap.ext fun v => rfl
    rw [he]; exact this
  have hmap := hstrict.map_nhds_eq_of_equiv
  have hW : {q : Cfg D | Adm q.1 q.2} ∈ 𝓝 (x, u) := isOpen_adm.mem_nhds hp
  have himg : critMap κ k0 '' {q : Cfg D | Adm q.1 q.2} ∈ 𝓝 (critMap κ k0 (x, u)) := by
    rw [← hmap]; exact Filter.image_mem_map hW
  rw [hpy] at himg
  have hcont : Continuous fun y' : Fin D → ℝ => ((0 : Fin D → ℝ), y', t) := by fun_prop
  have hpre := hcont.continuousAt.preimage_mem_nhds (x := y) himg
  refine Filter.mem_of_superset hpre ?_
  rintro y' ⟨q, hq, hqy⟩
  exact ⟨q, hq, hqy⟩

/-- **Closed image** in the orthant (properness). -/
theorem closure_inter_subset (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ)
    (k0 : Fin (D + 1)) (t : ℝ) : closure (Img κ k0 t) ∩ Osign κ ⊆ Img κ k0 t := by
  rintro y ⟨hcl, hyO⟩
  obtain ⟨a00, -⟩ := hκ 0
  have : Nonempty ι := ⟨a00⟩
  obtain ⟨ys, hys, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose ps hps using hys
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 hlim 1 one_pos
  set n := Fintype.card ι
  set Y : ℝ := max 1 (‖y‖ + 1)
  have hY1 : 1 ≤ Y := le_max_left _ _
  set G : ℝ := (n + 1) * Y
  have hG0 : 0 ≤ G := by positivity
  -- gap bound along the tail
  have hgap : ∀ m, ∀ i : Fin D, (ps (m + M0)).1 i.succ - (ps (m + M0)).1 i.castSucc ≤ G := by
    intro m i
    obtain ⟨hp, hpy⟩ := hps (m + M0)
    obtain ⟨hA, hB, -⟩ := critMap_fst hpy
    have hgb := gap_bound κ hκ hp hA i
    rw [hB i] at hgb
    have hyb : |ys (m + M0) i| ≤ Y := by
      have h1 : ‖ys (m + M0) i‖ ≤ ‖ys (m + M0)‖ := norm_le_pi_norm _ i
      have h2 : ‖ys (m + M0)‖ ≤ ‖y‖ + 1 := by
        have hd := hM0 (m + M0) (by omega)
        rw [dist_eq_norm] at hd
        have := norm_sub_norm_le (ys (m + M0)) y
        linarith
      rw [Real.norm_eq_abs] at h1
      linarith [le_max_right 1 (‖y‖ + 1)]
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    by_contra hcon
    push Not at hcon
    have hδ : Y < ((ps (m + M0)).1 i.succ - (ps (m + M0)).1 i.castSucc) / (n + 1) := by
      rw [lt_div_iff₀ hn1]; linarith
    have hpow := le_self_pow₀ (hY1.trans hδ.le) (Fintype.card_ne_zero : n ≠ 0)
    linarith
  -- coordinate bound along the tail
  set R : ℝ := |t| + 2 * D * G + 1
  have hbox : ∀ m, ps (m + M0) ∈ Metric.closedBall (0 : Cfg D) R := by
    intro m
    obtain ⟨hp, hpy⟩ := hps (m + M0)
    obtain ⟨-, -, hk0⟩ := critMap_fst hpy
    set x := (ps (m + M0)).1
    set u := (ps (m + M0)).2
    have hmono := hp.strictMono
    have hcum : ∀ k : Fin (D + 1), x k - x 0 ≤ (k : ℕ) * G := by
      intro k
      induction k using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := hgap m i
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        push_cast; linarith
    have hx : ∀ k, |x k| ≤ |t| + 2 * D * G := by
      intro k
      have hk := hcum k
      have hk0' := hcum k0
      have hlo : x 0 ≤ x k := hmono.monotone (Fin.zero_le k)
      have hlo' : x 0 ≤ x k0 := hmono.monotone (Fin.zero_le k0)
      have hkD : ((k : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
      have hk0D : ((k0 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.lt_succ_iff.1 k0.isLt
      have h1 : x k - x 0 ≤ D * G := hk.trans (mul_le_mul_of_nonneg_right hkD hG0)
      have h2 : x k0 - x 0 ≤ D * G := hk0'.trans (mul_le_mul_of_nonneg_right hk0D hG0)
      rw [hk0] at h2 hlo'
      have hDG : 0 ≤ (D : ℝ) * G := by positivity
      rw [abs_le]; constructor <;> linarith [le_abs_self t, neg_abs_le t]
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    have hR0 : 0 ≤ R := by positivity
    refine max_le ((pi_norm_le_iff_of_nonneg hR0).2 fun k => ?_)
      ((pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_)
    · rw [Real.norm_eq_abs]; linarith [hx k]
    · rw [Real.norm_eq_abs]
      have h1 := hx i.castSucc
      have h2 := hx i.succ
      have h3 := (hp i).1
      have h4 := (hp i).2
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  obtain ⟨p, -, φ, hφ, hconv⟩ := (ProperSpace.isCompact_closedBall (0 : Cfg D) R).tendsto_subseq hbox
  have hcm : Filter.Tendsto (fun m => critMap κ k0 (ps (φ m + M0))) Filter.atTop (𝓝 (critMap κ k0 p)) :=
    ((critMap_contDiff κ k0).continuous.tendsto p).comp hconv
  have hcm' : Filter.Tendsto (fun m => critMap κ k0 (ps (φ m + M0))) Filter.atTop
      (𝓝 ((0 : Fin D → ℝ), y, t)) := by
    have hsub : Filter.Tendsto (fun m => ys (φ m + M0)) Filter.atTop (𝓝 y) :=
      hlim.comp ((Filter.tendsto_add_atTop_nat M0).comp hφ.tendsto_atTop)
    have hc : Continuous fun y' : Fin D → ℝ => ((0 : Fin D → ℝ), y', t) := by fun_prop
    refine ((hc.tendsto y).comp hsub).congr fun m => ?_
    exact ((hps (φ m + M0)).2).symm
  have hpy := tendsto_nhds_unique hcm hcm'
  refine ⟨p, fun i => ?_, hpy⟩
  have hc1 : Filter.Tendsto (fun m => (ps (φ m + M0)).1 i.castSucc) Filter.atTop (𝓝 (p.1 i.castSucc)) :=
    (((continuous_apply i.castSucc).comp continuous_fst).tendsto p).comp hconv
  have hc2 : Filter.Tendsto (fun m => (ps (φ m + M0)).1 i.succ) Filter.atTop (𝓝 (p.1 i.succ)) :=
    (((continuous_apply i.succ).comp continuous_fst).tendsto p).comp hconv
  have hc3 : Filter.Tendsto (fun m => (ps (φ m + M0)).2 i) Filter.atTop (𝓝 (p.2 i)) :=
    (((continuous_apply i).comp continuous_snd).tendsto p).comp hconv
  have hle1 : p.1 i.castSucc ≤ p.2 i :=
    le_of_tendsto_of_tendsto' hc1 hc3 fun m => ((hps (φ m + M0)).1 i).1.le
  have hle2 : p.2 i ≤ p.1 i.succ :=
    le_of_tendsto_of_tendsto' hc3 hc2 fun m => ((hps (φ m + M0)).1 i).2.le
  have hB := (critMap_fst hpy).2.1 i
  have hyi : y i ≠ 0 := by
    intro h; have := hyO i; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hne := ne_of_eval_ne_zero (hB ▸ hyi : (hpoly κ p.1).eval (p.2 i) ≠ 0)
  obtain ⟨a1, ha1⟩ := hκ i.castSucc
  obtain ⟨a2, ha2⟩ := hκ i.succ
  refine ⟨lt_of_le_of_ne hle1 fun h => hne a1 ?_, lt_of_le_of_ne hle2 fun h => hne a2 ?_⟩
  · rw [ha1, h]
  · rw [ha2, h]

omit [DecidableEq ι] in
theorem img_nonempty (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ) (k0 : Fin (D + 1))
    (t : ℝ) : (Osign κ ∩ Img κ k0 t).Nonempty := by
  set x : Fin (D + 1) → ℝ := fun k => ((k : ℕ) : ℝ) - ((k0 : ℕ) : ℝ) + t
  have hroot : ∀ k, (hpoly κ x).eval (x k) = 0 := by
    intro k
    obtain ⟨a, ha⟩ := hκ k
    rw [rootPoly_eval]
    exact prod_eq_zero (mem_univ a) (by simp [ha])
  have hrolle : ∀ i : Fin D, ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ),
      (derivative (hpoly κ x)).eval c = 0 := by
    intro i
    have hlt : x i.castSucc < x i.succ := by simp [x]
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hlt (hpoly κ x).continuousOn
      (by simp only [hroot])
    exact ⟨c, hc, by rwa [Polynomial.deriv] at hd⟩
  choose u hu using hrolle
  have hp : Adm x u := fun i => ⟨(hu i).1.1, (hu i).1.2⟩
  refine ⟨fun i => (hpoly κ x).eval (u i), fun i => adm_sign κ hp i, (x, u), hp, ?_⟩
  simp only [critMap]
  refine Prod.ext (funext fun i => (hu i).2) (Prod.ext rfl ?_)
  simp [x]

omit [DecidableEq ι] in
theorem convex_osign (κ : ι → Fin (D + 1)) : Convex ℝ (Osign κ) := by
  intro y hy y' hy' a b ha hb hab i
  have h1 := hy i
  have h2 := hy' i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have : b = 1 := by linarith
    subst this
    simpa using h2
  · nlinarith [mul_pos ha0 h1, mul_nonneg hb h2.le]

/-- **Realization lemma.** For roots of prescribed multiplicities (the fibres of `κ`) and any
target in the open orthant fixed by the sign rule, some configuration with `x k0 = t` has exactly
these critical values. -/
theorem critical_values_surjective (κ : ι → Fin (D + 1)) (hκ : Function.Surjective κ)
    (k0 : Fin (D + 1)) (t : ℝ) (y : Fin D → ℝ)
    (hy : ∀ i, 0 < (-1 : ℝ) ^ (univ.filter fun a => i.succ ≤ κ a).card * y i) :
    ∃ x : Fin (D + 1) → ℝ, ∃ u : Fin D → ℝ, x k0 = t ∧
      (∀ i, x i.castSucc < u i ∧ u i < x i.succ) ∧
      (∀ i, (derivative (hpoly κ x)).eval (u i) = 0) ∧ ∀ i, (hpoly κ x).eval (u i) = y i := by
  have hsub := (convex_osign κ).isPreconnected.subset_of_closure_inter_subset
    (isOpen_img κ hκ k0 t) (img_nonempty κ hκ k0 t) (closure_inter_subset κ hκ k0 t)
  obtain ⟨⟨x, u⟩, hp, hpy⟩ := hsub (show y ∈ Osign κ from hy)
  obtain ⟨hA, hB, hk0⟩ := critMap_fst hpy
  exact ⟨x, u, hk0, hp, hA, hB⟩

end Realization

/-! ## Lower bound: explicit root patterns -/

section Lower

theorem card_fin_filter (ℓ : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun r : Fin ℓ => P r.val).card = ((range ℓ).filter P).card := by
  refine card_bij' (fun r _ => r.val) (fun v hv => ⟨v, by simp at hv; exact hv.1⟩) ?_ ?_ ?_ ?_
  · intro r hr; simp at hr ⊢; exact hr
  · intro v hv; simp at hv ⊢; exact hv.2
  · intro r _; rfl
  · intro v _; rfl

theorem card_range_filter_ge (ℓ c : ℕ) : ((range ℓ).filter fun v => c ≤ v).card = ℓ - c := by
  have : (range ℓ).filter (fun v => c ≤ v) = Ico c ℓ := by ext v; simp; omega
  rw [this, Nat.card_Ico]

theorem card_range_filter_lt (D j : ℕ) (h : j ≤ D) : ((range D).filter fun v => v < j).card = j := by
  have : (range D).filter (fun v => v < j) = range j := by ext v; simp; omega
  rw [this, card_range]

theorem card_filter_kappa {n : ℕ} (S : Finset (Fin n)) {D : ℕ} (τ : Fin S.card → Fin (D + 1))
    (k0 : Fin (D + 1)) (P : Fin (D + 1) → Prop) [DecidablePred P] :
    (univ.filter fun a : Fin n => P (if h : a ∈ S then τ (S.equivFin ⟨a, h⟩) else k0)).card =
      (univ.filter fun r => P (τ r)).card + if P k0 then n - S.card else 0 := by
  set κ := fun a : Fin n => if h : a ∈ S then τ (S.equivFin ⟨a, h⟩) else k0 with hκ
  show (univ.filter fun a => P (κ a)).card = _
  rw [← card_filter_add_card_filter_not (s := univ.filter fun a => P (κ a))
    (fun a => a ∈ S), filter_filter, filter_filter]
  congr 1
  · refine card_bij' (fun a ha => S.equivFin ⟨a, (mem_filter.1 ha).2.2⟩)
      (fun r _ => (S.equivFin.symm r).1) ?_ ?_ ?_ ?_
    · intro a ha
      have h := (mem_filter.1 ha).2
      simp only [κ, dif_pos h.2] at h
      simpa using h.1
    · intro r hr
      have hS := (S.equivFin.symm r).2
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      refine ⟨?_, hS⟩
      simp only [κ, dif_pos hS, Subtype.coe_eta, Equiv.apply_symm_apply]
      exact hr
    · intro a ha; simp
    · intro r hr; simp
  · split_ifs with hP
    · have : (univ.filter fun a => P (κ a) ∧ a ∉ S) = Sᶜ := by
        ext a; by_cases ha : a ∈ S <;> simp [κ, ha, hP]
      rw [this, card_compl, Fintype.card_fin]
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro a - ⟨h1, h2⟩
      simp only [κ, dif_neg h2] at h1
      exact hP h1

/-- Assembly: a root pattern with all relevant gaps of one sign realizes every number of
coincidences up to the number of gaps. -/
theorem realize_of_pattern {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) {D : ℕ} (k0 : Fin (D + 1))
    (τ : Fin S.card → Fin (D + 1)) (t : ℝ) (c : ℕ)
    (hsurj : ∀ k, (∃ r, τ r = k) ∨ (k = k0 ∧ S.card < n))
    (hsign : ∀ i : Fin D, ((univ.filter fun r => i.succ ≤ τ r).card +
      if i.succ ≤ k0 then n - S.card else 0) % 2 = c)
    (hzero : (S.card < n → t = 0 ∧ ∀ r, τ r ≠ k0) ∧ (S.card = n → k0 = 0 ∧ 0 < t))
    (j : ℕ) (hj : j ≤ D) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsCyclePattern n S A ∧ numDistinctEigenvalues A = n - j := by
  set κ : Fin n → Fin (D + 1) := fun a => if h : a ∈ S then τ (S.equivFin ⟨a, h⟩) else k0
    with hκdef
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  have hκ : Function.Surjective κ := by
    intro k
    rcases hsurj k with ⟨r, hr⟩ | ⟨hk, hlt⟩
    · refine ⟨(S.equivFin.symm r).1, ?_⟩
      simp [κ, hr]
    · obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
        by_contra hall
        push Not at hall
        have : S = univ := eq_univ_of_forall hall
        rw [this, card_univ, Fintype.card_fin] at hlt
        omega
      exact ⟨a, by simp only [κ, dif_neg ha, hk]⟩
  set w : ℝ := (-1) ^ c
  have hww : w * w = 1 := by
    simp only [w]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hw : w ≠ 0 := by intro h; rw [h, mul_zero] at hww; exact zero_ne_one hww
  set y : Fin D → ℝ := fun i => if i.val < j then w else 2 * w
  have hy : ∀ i, 0 < (-1 : ℝ) ^ (univ.filter fun a => i.succ ≤ κ a).card * y i := by
    intro i
    have hcnt := card_filter_kappa S τ k0 (fun k => i.succ ≤ k)
    have hpar : (univ.filter fun a => i.succ ≤ κ a).card % 2 = c :=
      (congrArg (· % 2) hcnt).trans (hsign i)
    have hpow : (-1 : ℝ) ^ (univ.filter fun a => i.succ ≤ κ a).card = w := by
      rw [← Nat.mod_add_div (univ.filter fun a => i.succ ≤ κ a).card 2, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one, hpar]
    rw [hpow]
    simp only [y]
    split_ifs
    · rw [hww]; norm_num
    · nlinarith [hww]
  obtain ⟨x, u, hxk0, hp, hA, hB⟩ := critical_values_surjective κ hκ k0 t y hy
  set d : Fin n → ℝ := fun a => x (κ a)
  have hκS : ∀ a (ha : a ∈ S), κ a = τ (S.equivFin ⟨a, ha⟩) := fun a ha => by
    simp only [κ, dif_pos ha]
  have hκS' : ∀ a, a ∉ S → κ a = k0 := fun a ha => by simp only [κ, dif_neg ha]
  have hS : ∀ a, d a ≠ 0 ↔ a ∈ S := by
    intro a
    have hmono := (show Adm x u from hp).strictMono
    show x (κ a) ≠ 0 ↔ a ∈ S
    by_cases ha : a ∈ S
    · refine ⟨fun _ => ha, fun _ => ?_⟩
      rw [hκS a ha]
      rcases lt_or_eq_of_le hSn with hlt | heq
      · obtain ⟨ht, hτ⟩ := hzero.1 hlt
        intro h0
        exact hτ _ (hmono.injective (by rw [h0, hxk0, ht]))
      · obtain ⟨hk0, ht⟩ := hzero.2 heq
        have h1 : x k0 ≤ x (τ (S.equivFin ⟨a, ha⟩)) :=
          hmono.monotone (by rw [hk0]; exact Fin.zero_le _)
        rw [hxk0] at h1
        intro h0; rw [h0] at h1; linarith
    · have hlt : S.card < n := by
        by_contra h
        have : S = univ := eq_of_subset_of_card_le (subset_univ S) (by simp; omega)
        exact ha (this ▸ mem_univ a)
      refine ⟨fun h => absurd ?_ h, fun h => absurd h ha⟩
      rw [hκS' a ha, hxk0, (hzero.1 hlt).1]
  have hn0 : 0 < n := by omega
  refine ⟨cycleMatrix ⟨0, hn0⟩ d w, cycleMatrix_pattern hn _ hw hS, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hcount := card_roots_toFinset_add d hw
  rw [Fintype.card_fin] at hcount
  have hcrit := critSet_realized κ hκ hp hA hw
  have hfilt : (univ.filter fun i => (hpoly κ x).eval (u i) = w) =
      univ.filter fun i : Fin D => i.val < j := by
    ext i
    simp only [mem_filter, mem_univ, true_and, hB, y]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      intro h2; apply hw; linarith
  rw [hfilt, card_fin_filter D (fun v => v < j), card_range_filter_lt D j hj] at hcrit
  unfold numDistinctEigenvalues
  rw [Matrix.charpoly_map, cycleMatrix_charpoly hn _ hw hS]
  change (cpoly d w).roots.toFinset.card = n - j
  have : (critSet d w).card = j := hcrit
  omega

/-- Every `j ≤ N(n, ℓ)` is realized. -/
theorem lower_bound {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) (j : ℕ)
    (hj : j ≤ N_max n S.card) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsCyclePattern n S A ∧ numDistinctEigenvalues A = n - j := by
  set ℓ := S.card with hℓdef
  have hSn : ℓ ≤ n := by simpa using card_le_univ S
  rcases lt_or_eq_of_le hSn with hlt | heq
  · by_cases hB : Even n ∧ Even ℓ ∧ 2 ≤ ℓ
    · -- zero root interior: multiplicities `1, n - ℓ, 2, …, 2, 1`
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := hB
      let τ : Fin ℓ → Fin (ℓ / 2 + 1 + 1) := fun r =>
        ⟨if r.val = 0 then 0 else (r.val + 3) / 2, by split_ifs <;> omega⟩
      refine realize_of_pattern hn S (D := ℓ / 2 + 1) ⟨1, by omega⟩ τ 0 1 ?_ ?_ ?_ j ?_
      · intro k
        by_cases hk0 : k.val = 0
        · left; exact ⟨⟨0, by omega⟩, Fin.ext (by simp [τ, hk0])⟩
        · by_cases hk1 : k.val = 1
          · right; exact ⟨Fin.ext hk1, hlt⟩
          · left
            refine ⟨⟨2 * k.val - 3, by omega⟩, Fin.ext ?_⟩
            simp only [τ]; split_ifs <;> omega
      · intro i
        have hcnt : (univ.filter fun r : Fin ℓ => i.succ ≤ τ r) =
            univ.filter fun r : Fin ℓ => (if i.val = 0 then 1 else 2 * i.val - 1) ≤ r.val := by
          ext r
          simp only [mem_filter, mem_univ, true_and, τ, Fin.le_iff_val_le_val, Fin.val_succ]
          split_ifs <;> omega
        rw [hcnt, card_fin_filter ℓ (fun v => (if i.val = 0 then 1 else 2 * i.val - 1) ≤ v),
          card_range_filter_ge]
        have hi := i.isLt
        simp only [Fin.le_iff_val_le_val, Fin.val_succ]
        split_ifs <;> omega
      · refine ⟨fun _ => ⟨rfl, fun r h => ?_⟩, fun h => absurd h (by omega)⟩
        have := congrArg Fin.val h
        simp only [τ] at this
        split_ifs at this
        omega
      · have : N_max n ℓ ≤ ℓ / 2 + 1 := by
          unfold N_max; simp only [Nat.even_iff]; split_ifs <;> omega
        omega
    · -- zero root at the left end: multiplicities `n - ℓ, 2, …, 2[, 1]`
      let τ : Fin ℓ → Fin ((ℓ + 1) / 2 + 1) := fun r => ⟨1 + r.val / 2, by omega⟩
      refine realize_of_pattern hn S (D := (ℓ + 1) / 2) 0 τ 0 (ℓ % 2) ?_ ?_ ?_ j ?_
      · intro k
        by_cases hk0 : k.val = 0
        · right; exact ⟨Fin.ext hk0, hlt⟩
        · left
          refine ⟨⟨2 * (k.val - 1), by omega⟩, Fin.ext ?_⟩
          simp only [τ]; omega
      · intro i
        have hcnt : (univ.filter fun r : Fin ℓ => i.succ ≤ τ r) =
            univ.filter fun r : Fin ℓ => 2 * i.val ≤ r.val := by
          ext r
          simp only [mem_filter, mem_univ, true_and, τ, Fin.le_iff_val_le_val, Fin.val_succ]
          omega
        rw [hcnt, card_fin_filter ℓ (fun v => 2 * i.val ≤ v), card_range_filter_ge]
        have hi := i.isLt
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero]
        split_ifs <;> omega
      · refine ⟨fun _ => ⟨rfl, fun r h => ?_⟩, fun h => absurd h (by omega)⟩
        have := congrArg Fin.val h
        simp only [τ, Fin.val_zero] at this
        omega
      · have : N_max n ℓ ≤ (ℓ + 1) / 2 := by
          unfold N_max
          simp only [Nat.even_iff] at hB ⊢
          split_ifs <;> omega
        omega
  · -- no zero root: multiplicities `1, 2, …, 2[, 1]`
    let τ : Fin ℓ → Fin (n / 2 + 1) := fun r => ⟨(r.val + 1) / 2, by omega⟩
    refine realize_of_pattern hn S (D := n / 2) 0 τ 1 ((n + 1) % 2) ?_ ?_ ?_ j ?_
    · intro k
      left
      by_cases hk0 : k.val = 0
      · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [τ, hk0])⟩
      · refine ⟨⟨2 * k.val - 1, by omega⟩, Fin.ext ?_⟩
        simp only [τ]; omega
    · intro i
      have hcnt : (univ.filter fun r : Fin ℓ => i.succ ≤ τ r) =
          univ.filter fun r : Fin ℓ => 2 * i.val + 1 ≤ r.val := by
        ext r
        simp only [mem_filter, mem_univ, true_and, τ, Fin.le_iff_val_le_val, Fin.val_succ]
        omega
      rw [hcnt, card_fin_filter ℓ (fun v => 2 * i.val + 1 ≤ v), card_range_filter_ge]
      have hi := i.isLt
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero]
      split_ifs <;> omega
    · exact ⟨fun h => absurd h (by omega), fun _ => ⟨rfl, one_pos⟩⟩
    · have : N_max n ℓ ≤ n / 2 := by unfold N_max; split_ifs <;> omega
      omega

end Lower

/-! ## Main theorem -/

/-- **Question 6.1.** For an `n`-cycle pattern with loop set `S`, some realization has exactly
`k` distinct eigenvalues iff `n - N(n, |S|) ≤ k ≤ n`. -/
theorem allow_sequence_iff {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) (k : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, IsCyclePattern n S A ∧ numDistinctEigenvalues A = k) ↔
      n - N_max n S.card ≤ k ∧ k ≤ n := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact upper_bound_distinct hn hA
  · rintro ⟨hk1, hk2⟩
    obtain ⟨A, hA, hAk⟩ := lower_bound hn S (n - k) (by omega)
    exact ⟨A, hA, by rw [hAk]; omega⟩

/-- For odd `n ≥ 3` and two loops, `n - 2` distinct eigenvalues never occur. -/
theorem odd_n_two_loops_forbids_n_sub_2 {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (S : Finset (Fin n)) (hS : S.card = 2) :
    ¬ ∃ A : Matrix (Fin n) (Fin n) ℝ, IsCyclePattern n S A ∧ numDistinctEigenvalues A = n - 2 := by
  rw [allow_sequence_iff (by omega), hS]
  have hN : N_max n 2 = 1 := by
    unfold N_max
    rw [Nat.odd_iff] at hodd
    simp only [Nat.even_iff]
    split_ifs <;> omega
  rw [hN]
  omega

end CaversCycleAllowSequence


