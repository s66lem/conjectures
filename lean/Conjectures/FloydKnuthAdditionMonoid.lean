import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FloydKnuthAdditionMonoid

open Matrix

variable {ι : Type*} [DecidableEq ι]

inductive RowOp (ι : Type*) where
  | add (i j : ι) (distinct : i ≠ j)
  | double (i : ι)

def RowOp.allowed (doubling : Bool) : RowOp ι → Prop
  | .add .. => True
  | .double _ => doubling = true

def addRow (M : Matrix ι ι ℕ) (i j : ι) (k : ℕ) : Matrix ι ι ℕ :=
  M.updateRow i (fun x => M i x + k * M j x)

def RowOp.apply (o : RowOp ι) (M : Matrix ι ι ℕ) : Matrix ι ι ℕ :=
  match o with
  | .add i j _ => addRow M i j 1
  | .double i => addRow M i i 1

def RowOp.generator (o : RowOp ι) : Matrix ι ι ℕ :=
  match o with
  | .add i j _ => 1 + Matrix.single i j 1
  | .double i => 1 + Matrix.single i i 1

def replay (w : List (RowOp ι)) (M : Matrix ι ι ℕ) : Matrix ι ι ℕ :=
  w.foldr RowOp.apply M

inductive Reach (doubling : Bool) : Matrix ι ι ℕ → Prop where
  | one : Reach doubling 1
  | step {M : Matrix ι ι ℕ} (h : Reach doubling M) (o : RowOp ι)
      (ho : o.allowed doubling) : Reach doubling (o.apply M)

abbrev ReachA (M : Matrix ι ι ℕ) := Reach false M
abbrev ReachD (M : Matrix ι ι ℕ) := Reach true M

private theorem addRow_entry (M : Matrix ι ι ℕ) (i j : ι) (k : ℕ) (a x : ι) :
    addRow M i j k a x = if a = i then M i x + k * M j x else M a x := by
  by_cases h : a = i
  · subst a
    simp [addRow]
  · simp [addRow, h]

theorem rowOp_monotone (o : RowOp ι) (M : Matrix ι ι ℕ) (a x : ι) :
    M a x ≤ o.apply M a x := by
  cases o <;> simp only [RowOp.apply, addRow_entry] <;> split <;> simp_all

theorem replay_entry_le (w : List (RowOp ι)) (M : Matrix ι ι ℕ) (a x : ι) :
    M a x ≤ replay w M a x := by
  induction w with
  | nil => exact le_rfl
  | cons o w ih => exact ih.trans (rowOp_monotone o (replay w M) a x)

theorem positive_diagonal {d : Bool} {M : Matrix ι ι ℕ} (h : Reach d M) (i : ι) :
    0 < M i i := by
  induction h with
  | one => simp
  | @step M h o ho ih => exact ih.trans_le (rowOp_monotone o M i i)

theorem donor_support {d : Bool} {M T : Matrix ι ι ℕ} (h : Reach d M)
    {i j : ι} (hij : i ≠ j) (hle : ∀ a x, (RowOp.add i j hij).apply M a x ≤ T a x) :
    0 < T i j := by
  have hd := positive_diagonal h j
  have ht := hle i j
  simp [RowOp.apply, addRow_entry] at ht
  omega

theorem reach_iff_replay {d : Bool} {M : Matrix ι ι ℕ} :
    Reach d M ↔ ∃ w : List (RowOp ι), (∀ o ∈ w, o.allowed d) ∧ replay w 1 = M := by
  constructor
  · intro h
    induction h with
    | one => exact ⟨[], by simp, rfl⟩
    | step _ o ho ih =>
      obtain ⟨w, hw, rfl⟩ := ih
      exact ⟨o :: w, by simpa using And.intro ho hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    induction w with
    | nil => exact .one
    | cons o w ih =>
      exact .step (ih (fun u hu => hw u (List.mem_cons_of_mem o hu))) o
        (hw o (List.mem_cons_self))

section Finite

variable [Fintype ι]

theorem addRow_eq_mul (M : Matrix ι ι ℕ) (i j : ι) (k : ℕ) :
    addRow M i j k = (1 + Matrix.single i j k) * M := by
  ext a x
  rw [add_mul, one_mul, Matrix.add_apply, addRow_entry]
  split
  · rename_i h
    subst a
    rw [Matrix.single_mul_apply_same]
  · rename_i h
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, add_zero]

theorem rowOp_eq_mul (o : RowOp ι) (M : Matrix ι ι ℕ) :
    o.apply M = o.generator * M := by
  cases o <;> exact addRow_eq_mul _ _ _ _

theorem replay_eq_prod_mul (w : List (RowOp ι)) (M : Matrix ι ι ℕ) :
    replay w M = (w.map RowOp.generator).prod * M := by
  induction w with
  | nil => simp [replay]
  | cons o w ih =>
    change o.apply (replay w M) = (o.generator * (w.map RowOp.generator).prod) * M
    rw [rowOp_eq_mul, ih, mul_assoc]

theorem reach_iff_prod {d : Bool} {M : Matrix ι ι ℕ} :
    Reach d M ↔ ∃ w : List (RowOp ι), (∀ o ∈ w, o.allowed d) ∧
      (w.map RowOp.generator).prod = M := by
  simp only [reach_iff_replay, replay_eq_prod_mul, mul_one]

omit [Fintype ι] in
private theorem cast_addRow (M : Matrix ι ι ℕ) (i j : ι) (k : ℕ) :
    (addRow M i j k).map (Nat.cast : ℕ → ℤ) =
      (M.map (Nat.cast : ℕ → ℤ)).updateRow i
        ((M.map (Nat.cast : ℕ → ℤ)) i + (k : ℤ) • (M.map (Nat.cast : ℕ → ℤ)) j) := by
  ext a x
  by_cases h : a = i
  · subst a
    simp [addRow_entry, Pi.add_apply]
  · simp [addRow_entry, h]

private theorem det_addRow (M : Matrix ι ι ℕ) {i j : ι} (h : i ≠ j) (k : ℕ) :
    ((addRow M i j k).map (Nat.cast : ℕ → ℤ)).det =
      (M.map (Nat.cast : ℕ → ℤ)).det := by
  rw [cast_addRow, Matrix.det_updateRow_add_smul_self _ h]

private theorem det_double (M : Matrix ι ι ℕ) (i : ι) :
    ((addRow M i i 1).map (Nat.cast : ℕ → ℤ)).det =
      2 * (M.map (Nat.cast : ℕ → ℤ)).det := by
  rw [cast_addRow, Int.natCast_one, one_smul, ← two_smul ℤ,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

private theorem det_cast_one : ((1 : Matrix ι ι ℕ).map (Nat.cast : ℕ → ℤ)).det = 1 := by
  rw [Matrix.map_one _ (by simp) (by simp), Matrix.det_one]

theorem reachA_det_one {M : Matrix ι ι ℕ} (h : ReachA M) :
    (M.map (Nat.cast : ℕ → ℤ)).det = 1 := by
  induction h with
  | one => exact det_cast_one
  | step _ o ho ih =>
    cases o with
    | add i j hij => exact (det_addRow _ hij 1).trans ih
    | double i => cases ho

theorem reachD_det_one_iff_reachA (M : Matrix ι ι ℕ) :
    ReachD M ∧ (M.map (Nat.cast : ℕ → ℤ)).det = 1 ↔ ReachA M := by
  constructor
  · rintro ⟨h, hd⟩
    induction h with
    | one => exact .one
    | step _ o _ ih =>
      cases o with
      | add i j hij =>
        exact .step (ih ((det_addRow _ hij 1).symm.trans hd)) (.add i j hij) trivial
      | double i =>
        change ((addRow _ i i 1).map (Nat.cast : ℕ → ℤ)).det = 1 at hd
        rw [det_double] at hd
        omega
  · intro h
    refine ⟨?_, reachA_det_one h⟩
    induction h with
    | one => exact .one
    | step _ o ho ih =>
      cases o with
      | add i j hij => exact .step ih (.add i j hij) trivial
      | double i => cases ho

end Finite

inductive BatchOp (ι : Type*) where
  | batchAdd (i j : ι) (distinct : i ≠ j) (k : ℕ)
  | double (i : ι)

def BatchOp.apply (o : BatchOp ι) (M : Matrix ι ι ℕ) : Matrix ι ι ℕ :=
  match o with
  | .batchAdd i j _ k => addRow M i j k
  | .double i => addRow M i i 1

def BatchOp.allowed (d : Bool) (H : ℕ) : BatchOp ι → Prop
  | .batchAdd _ _ _ k => k ≤ H
  | .double _ => d = true

def BatchOp.expand : BatchOp ι → List (RowOp ι)
  | .batchAdd i j h k => List.replicate k (.add i j h)
  | .double i => [.double i]

def batchReplay (w : List (BatchOp ι)) (M : Matrix ι ι ℕ) : Matrix ι ι ℕ :=
  w.foldr BatchOp.apply M

private theorem replay_replicate_add (M : Matrix ι ι ℕ) {i j : ι} (h : i ≠ j) (k : ℕ) :
    replay (List.replicate k (.add i j h)) M = addRow M i j k := by
  induction k with
  | zero =>
    ext a x
    by_cases ha : a = i <;> simp [replay, addRow_entry, ha]
  | succ k ih =>
    change addRow (replay (List.replicate k (.add i j h)) M) i j 1 = addRow M i j (k + 1)
    rw [ih]
    ext a x
    by_cases ha : a = i
    · subst a
      simp [addRow_entry, Ne.symm h, Nat.add_mul, Nat.add_assoc]
    · simp [addRow_entry, ha]

theorem batch_generator_pow [Fintype ι] {i j : ι} (h : i ≠ j) (k : ℕ) :
    (1 + Matrix.single i j k : Matrix ι ι ℕ) =
      (1 + Matrix.single i j 1 : Matrix ι ι ℕ) ^ k := by
  rw [← mul_one (1 + Matrix.single i j k : Matrix ι ι ℕ), ← addRow_eq_mul,
    ← replay_replicate_add _ h, replay_eq_prod_mul, mul_one, List.map_replicate,
    List.prod_replicate]
  rfl

theorem batchReplay_expands (w : List (BatchOp ι)) (M : Matrix ι ι ℕ) :
    batchReplay w M = replay (w.flatMap BatchOp.expand) M := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    change o.apply (batchReplay w M) = replay (o.expand ++ w.flatMap BatchOp.expand) M
    rw [ih]
    simp only [replay, List.foldr_append]
    cases o with
    | batchAdd i j h k => exact (replay_replicate_add _ h k).symm
    | double i => rfl

theorem batchReplay_sound {d : Bool} {H : ℕ} (w : List (BatchOp ι))
    (hw : ∀ o ∈ w, o.allowed d H) : Reach d (batchReplay w 1) := by
  rw [batchReplay_expands]
  refine reach_iff_replay.mpr ⟨w.flatMap BatchOp.expand, ?_, rfl⟩
  intro o ho
  obtain ⟨b, hb, ho⟩ := List.mem_flatMap.mp ho
  cases b with
  | batchAdd i j h k =>
    rcases List.mem_replicate.mp ho with ⟨_, rfl⟩
    trivial
  | double i =>
    have he : o = RowOp.double i := by simpa [BatchOp.expand] using ho
    subst o
    exact hw _ hb

section Certificates

variable [Fintype ι]

def rowSum (M : Matrix ι ι ℕ) (i : ι) : ℕ := ∑ x, M i x

def maxRowSum (M : Matrix ι ι ℕ) : ℕ := Finset.univ.sup (rowSum M)

private def level (P : Matrix ι ι ℕ) (i : ι) : ℕ := Nat.log2 (rowSum P i)

private def levelSum (P : Matrix ι ι ℕ) : ℕ := ∑ i, level P i

private def pairBound (ι : Type*) [Fintype ι] : ℕ :=
  Fintype.card ι * (Fintype.card ι - 1) / 2

def certificateBound (r H : ℕ) : ℕ :=
  (r * Nat.log2 H + 1) * (r * (r - 1) / 2) + r * Nat.log2 H

private def lowerPairs (ℓ : ι → ℕ) : Finset (ι × ι) :=
  Finset.univ.filter (fun p => ℓ p.2 < ℓ p.1)

private theorem lowerPairs_card (ℓ : ι → ℕ) : (lowerPairs ℓ).card ≤ pairBound ι := by
  let s := lowerPairs ℓ
  let e := (Equiv.prodComm ι ι).toEmbedding
  have hmem (p : ι × ι) : p ∈ s ↔ ℓ p.2 < ℓ p.1 := by simp [s, lowerPairs]
  have hdis : Disjoint s (s.map e) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp'
    exact (hmem _).mp hp |>.not_gt ((hmem _).mp hq)
  have hsub : s ∪ s.map e ⊆ (Finset.univ : Finset ι).offDiag := by
    intro p hp
    suffices p.1 ≠ p.2 by simpa [Finset.mem_offDiag]
    intro he
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hmem _).mp hp |>.ne (congrArg ℓ he.symm)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact (hmem _).mp hq |>.ne (congrArg ℓ he)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.offDiag_card,
    Finset.card_univ] at hc
  unfold pairBound
  rw [Nat.mul_sub, Nat.mul_one]
  change (lowerPairs ℓ).card + (lowerPairs ℓ).card ≤ _ at hc
  omega

private def restrictCoeffs (B : Matrix ι ι ℕ) (s : Finset (ι × ι)) : Matrix ι ι ℕ :=
  fun a x => if a = x then 1 else if (a, x) ∈ s then B a x else 0

private theorem factorCoeffs (ℓ : ι → ℕ) (B : Matrix ι ι ℕ) (d : Bool) (H : ℕ)
    (hk : ∀ i j, B i j ≤ H) (s : Finset (ι × ι)) (hs : s ⊆ lowerPairs ℓ) :
    ∃ w : List (BatchOp ι), w.length ≤ s.card ∧ (∀ o ∈ w, o.allowed d H) ∧
      batchReplay w 1 = restrictCoeffs B s := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs' : s.Nonempty
    · let f : ι × ι → ℕ := fun p => ℓ p.1
      obtain ⟨p, hp, hpn⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image f) (hs'.image f))
      have hmin (q : ι × ι) (hq : q ∈ s) : ℓ p.1 ≤ ℓ q.1 := by
        change f p ≤ f q
        rw [hpn]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hq)
      have hpℓ : ℓ p.2 < ℓ p.1 := (Finset.mem_filter.mp (hs hp)).2
      have hpne : p.1 ≠ p.2 := fun h => hpℓ.ne (congrArg ℓ h).symm
      obtain ⟨w, hw, hv, hr⟩ := ih (s.erase p) (Finset.erase_ssubset hp)
        ((Finset.erase_subset p s).trans hs)
      refine ⟨.batchAdd p.1 p.2 hpne (B p.1 p.2) :: w, ?_, ?_, ?_⟩
      · exact (show w.length + 1 ≤ s.card by
          rw [Finset.card_erase_of_mem hp] at hw
          have := Finset.card_pos.mpr hs'
          omega)
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact hk _ _
        · exact hv _ ho
      · change addRow (batchReplay w 1) p.1 p.2 (B p.1 p.2) = restrictCoeffs B s
        rw [hr]
        have hd (x : ι) : restrictCoeffs B (s.erase p) p.2 x = if p.2 = x then 1 else 0 := by
          have hn : (p.2, x) ∉ s := fun hx => (hmin _ hx).not_gt hpℓ
          simp [restrictCoeffs, hn]
        ext a x
        rw [addRow_entry, hd]
        by_cases ha : a = p.1
        · subst a
          by_cases hx : x = p.2
          · subst x
            simp [restrictCoeffs, hpne, hp]
          · have he : (p.1, x) ≠ p := fun h => hx (congrArg Prod.snd h)
            simp [restrictCoeffs, Ne.symm hx, he]
        · have he : (a, x) ≠ p := fun h => ha (congrArg Prod.fst h)
          simp [restrictCoeffs, ha, he]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst s
      refine ⟨[], by simp, by simp, ?_⟩
      ext i j
      simp [batchReplay, restrictCoeffs, Matrix.one_apply]

private def Triangular (ℓ : ι → ℕ) (B : Matrix ι ι ℕ) : Prop :=
  (∀ i, B i i = 1) ∧ ∀ i j, i ≠ j → ℓ i ≤ ℓ j → B i j = 0

private theorem factorTriangular (ℓ : ι → ℕ) (B : Matrix ι ι ℕ) (d : Bool) (H : ℕ)
    (hB : Triangular ℓ B) (hk : ∀ i j, B i j ≤ H) :
    ∃ w : List (BatchOp ι), w.length ≤ pairBound ι ∧ (∀ o ∈ w, o.allowed d H) ∧
      ∀ P, batchReplay w P = B * P := by
  obtain ⟨w, hw, hv, hr⟩ := factorCoeffs ℓ B d H hk (lowerPairs ℓ) (fun _ h => h)
  have he : restrictCoeffs B (lowerPairs ℓ) = B := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [restrictCoeffs, hB.1]
    · by_cases hl : ℓ j < ℓ i
      · simp [restrictCoeffs, lowerPairs, h, hl]
      · simp [restrictCoeffs, lowerPairs, h, hl, hB.2 i j h (Nat.le_of_not_gt hl)]
  rw [he] at hr
  refine ⟨w, hw.trans (lowerPairs_card ℓ), hv, fun P => ?_⟩
  rw [batchReplay_expands, replay_eq_prod_mul, ← hr, batchReplay_expands,
    replay_eq_prod_mul, mul_one]

private theorem rowSum_addRow (P : Matrix ι ι ℕ) (i j a : ι) :
    rowSum (addRow P i j 1) a = if a = i then rowSum P i + rowSum P j else rowSum P a := by
  by_cases ha : a = i <;> simp [rowSum, addRow_entry, ha, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem rowSum_mul (B P : Matrix ι ι ℕ) (i : ι) :
    rowSum (B * P) i = ∑ j, B i j * rowSum P j := by
  unfold rowSum
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
private theorem rowSum_mono {P Q : Matrix ι ι ℕ} (h : ∀ i j, P i j ≤ Q i j) (i : ι) :
    rowSum P i ≤ rowSum Q i := Finset.sum_le_sum (fun x _ => h _ x)

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

omit [DecidableEq ι] in
private theorem levelSum_mono {P Q : Matrix ι ι ℕ} (h : ∀ i j, P i j ≤ Q i j) :
    levelSum P ≤ levelSum Q :=
  Finset.sum_le_sum (fun i _ => log2_mono (rowSum_mono h i))

omit [DecidableEq ι] in
private theorem levelSum_strict {P Q : Matrix ι ι ℕ} (h : ∀ i j, P i j ≤ Q i j)
    (hne : level P ≠ level Q) : levelSum P < levelSum Q := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, level P i ≠ level Q i := by
    by_contra! h
    exact hne (funext h)
  exact Finset.sum_lt_sum (fun j _ => log2_mono (rowSum_mono h j))
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (log2_mono (rowSum_mono h i)) hi⟩

private theorem donor_level_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (a + b).log2 = a.log2) : b.log2 < a.log2 := by
  by_contra! hge
  have ha' := Nat.log2_self_le ha.ne'
  have hb' := (Nat.le_log2 hb.ne').mp hge
  have ht := (Nat.log2_lt (show a + b ≠ 0 by omega)).mp
    (show (a + b).log2 < a.log2 + 1 by omega)
  rw [pow_succ] at ht
  omega

omit [Fintype ι] in
private theorem triangular_add {ℓ : ι → ℕ} {B : Matrix ι ι ℕ}
    (hB : Triangular ℓ B) {i j : ι} (h : ℓ j < ℓ i) :
    Triangular ℓ (addRow B i j 1) := by
  have hij : i ≠ j := fun he => h.ne (congrArg ℓ he).symm
  refine ⟨?_, ?_⟩
  · intro a
    by_cases ha : a = i
    · subst a
      simp [addRow_entry, hB.1, hB.2 j i hij.symm h.le]
    · simp [addRow_entry, ha, hB.1]
  · intro a x hax hx
    by_cases ha : a = i
    · subst a
      have hjx : j ≠ x := fun he => h.not_ge (he ▸ hx)
      simp [addRow_entry, hB.2 i x hax hx, hB.2 j x hjx (h.le.trans hx)]
    · simp [addRow_entry, ha, hB.2 a x hax hx]

omit [Fintype ι] in
private theorem triangular_one (ℓ : ι → ℕ) : Triangular ℓ 1 :=
  ⟨by simp, fun _ _ h _ => by simp [h]⟩

omit [DecidableEq ι] in
private theorem entry_le_rowSum_mul {B P : Matrix ι ι ℕ}
    (hP : ∀ i, 0 < rowSum P i) (i j : ι) : B i j ≤ rowSum (B * P) i := by
  rw [rowSum_mul]
  exact (show B i j ≤ B i j * rowSum P j from
    by simpa using Nat.mul_le_mul_left (B i j) (Nat.succ_le_of_lt (hP j))).trans
    (Finset.single_le_sum (f := fun x => B i x * rowSum P x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

private def chronReplay (w : List (RowOp ι)) (P : Matrix ι ι ℕ) : Matrix ι ι ℕ :=
  replay w.reverse P

omit [Fintype ι] in
private theorem chronReplay_cons (o : RowOp ι) (w : List (RowOp ι)) (P : Matrix ι ι ℕ) :
    chronReplay (o :: w) P = chronReplay w (o.apply P) := by
  simp [chronReplay, replay, List.reverse_cons, List.foldr_append]

private def singletonBatch : RowOp ι → BatchOp ι
  | .add i j h => .batchAdd i j h 1
  | .double i => .double i

omit [Fintype ι] in
private theorem singletonBatch_apply (o : RowOp ι) (P : Matrix ι ι ℕ) :
    (singletonBatch o).apply P = o.apply P := by cases o <;> rfl

omit [DecidableEq ι] [Fintype ι] in
private theorem singletonBatch_allowed {d : Bool} {H : ℕ} (o : RowOp ι)
    (ho : o.allowed d) (hH : 1 ≤ H) : (singletonBatch o).allowed d H := by
  cases o
  · exact hH
  · exact ho

private theorem level_stable_add {P : Matrix ι ι ℕ} {i j : ι} (hP : ∀ i, 0 < rowSum P i)
    (h : level (addRow P i j 1) = level P) : level P j < level P i := by
  apply donor_level_lt (hP i) (hP j)
  have he := congrFun h i
  simp only [level, rowSum_addRow] at he
  exact he

private theorem rowOp_stable_triangular {P B : Matrix ι ι ℕ} (o : RowOp ι)
    (hP : ∀ i, 0 < rowSum (B * P) i) (hB : Triangular (level P) B)
    (hQ : level (B * P) = level P) (h : level (o.apply (B * P)) = level P) :
    Triangular (level P) (o.apply B) := by
  have hs := h.trans hQ.symm
  cases o with
  | add i j hij =>
    have hl := level_stable_add hP hs
    rw [hQ] at hl
    exact triangular_add hB hl
  | double i =>
    exact False.elim ((level_stable_add hP hs).false)

private theorem apply_mul (o : RowOp ι) (B P : Matrix ι ι ℕ) :
    o.apply (B * P) = o.apply B * P := by
  simp only [rowOp_eq_mul, mul_assoc]

private theorem compress (d : Bool) (H : ℕ) (w : List (RowOp ι))
    (hw : ∀ o ∈ w, o.allowed d) (fuel : ℕ) (P B : Matrix ι ι ℕ)
    (hP : ∀ i, 0 < rowSum P i) (hB : Triangular (level P) B)
    (hlev : level (B * P) = level P)
    (hcap : ∀ i, rowSum (chronReplay w (B * P)) i ≤ H)
    (hfuel : levelSum (chronReplay w (B * P)) ≤ levelSum P + fuel) :
    ∃ c : List (BatchOp ι), c.length ≤ (fuel + 1) * pairBound ι + fuel ∧
      (∀ o ∈ c, o.allowed d H) ∧ batchReplay c P = chronReplay w (B * P) := by
  induction w generalizing P B fuel with
  | nil =>
    obtain ⟨c, hc, hvalid, hr⟩ := factorTriangular _ B d H hB
      (fun i j => (entry_le_rowSum_mul hP i j).trans (hcap i))
    refine ⟨c, hc.trans ?_, hvalid, hr P⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | cons o w ih =>
    let Q := B * P
    let J := o.apply Q
    have hfinal : chronReplay (o :: w) (B * P) = chronReplay w J := chronReplay_cons _ _ _
    rw [hfinal] at hcap hfuel ⊢
    have hQ (i : ι) : 0 < rowSum Q i := by
      have hb := entry_le_rowSum_mul (B := B) hP i i
      rw [hB.1 i] at hb
      exact Nat.zero_lt_one.trans_le hb
    have hmono : ∀ i j, Q i j ≤ J i j := rowOp_monotone o Q
    have hJ (i : ι) : 0 < rowSum J i := (hQ i).trans_le (rowSum_mono hmono i)
    have htail : ∀ i j, J i j ≤ chronReplay w J i j := replay_entry_le w.reverse J
    have hv : ∀ u ∈ w, u.allowed d := fun u hu => hw u (List.mem_cons_of_mem o hu)
    by_cases hstable : level J = level P
    · have he : o.apply B * P = J := (apply_mul o B P).symm
      rw [← he]
      exact ih hv fuel P (o.apply B) hP (rowOp_stable_triangular o hQ hB hlev hstable)
        (he.symm ▸ hstable) (he.symm ▸ hcap) (he.symm ▸ hfuel)
    · have hlt : levelSum P < levelSum J := by
        have hl : levelSum Q = levelSum P := congrArg (fun ℓ : ι → ℕ => ∑ i, ℓ i) hlev
        rw [← hl]
        exact levelSum_strict hmono (fun h => hstable (h.symm.trans hlev))
      have hpos : 0 < fuel := by
        have hh := levelSum_mono htail
        omega
      have hk (i j : ι) : B i j ≤ H :=
        (entry_le_rowSum_mul hP i j).trans
          ((rowSum_mono hmono i).trans ((rowSum_mono htail i).trans (hcap i)))
      obtain ⟨c₀, hc₀, hv₀, hr₀⟩ := factorTriangular _ B d H hB hk
      have hcap' : ∀ i, rowSum (chronReplay w (1 * J)) i ≤ H := by simpa using hcap
      have hfuel' : levelSum (chronReplay w (1 * J)) ≤ levelSum J + (fuel - 1) := by
        rw [one_mul]
        omega
      obtain ⟨c, hc, hcvalid, hr⟩ := ih hv (fuel - 1) J 1 hJ (triangular_one _)
        (by rw [one_mul]) hcap' hfuel'
      refine ⟨c ++ singletonBatch o :: c₀, ?_, ?_, ?_⟩
      · have hfe : fuel - 1 + 1 = fuel := by omega
        rw [hfe] at hc
        simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hcvalid u hu
        · rcases List.mem_cons.mp hu with rfl | hu
          · have hH : 1 ≤ H := by
              cases o with
              | add i j h =>
                exact (hJ i).trans_le ((rowSum_mono htail i).trans (hcap i))
              | double i => exact (hJ i).trans_le ((rowSum_mono htail i).trans (hcap i))
            exact singletonBatch_allowed _ (hw _ List.mem_cons_self) hH
          · exact hv₀ u hu
      · have hrep : batchReplay c J = chronReplay w J := by simpa using hr
        simp only [batchReplay, List.foldr_append, List.foldr_cons]
        change c.foldr BatchOp.apply ((singletonBatch o).apply (batchReplay c₀ P)) = _
        rw [hr₀, singletonBatch_apply]
        exact hrep

def PolyBatched (d : Bool) (M : Matrix ι ι ℕ) : Prop :=
  ∃ c : List (BatchOp ι),
    c.length ≤ certificateBound (Fintype.card ι) (maxRowSum M) ∧
    (∀ o ∈ c, o.allowed d (maxRowSum M)) ∧ batchReplay c 1 = M

private theorem reach_iff_polyBatched {d : Bool} (M : Matrix ι ι ℕ) :
    Reach d M ↔ PolyBatched d M := by
  constructor
  · intro h
    obtain ⟨w, hw, hr⟩ := reach_iff_replay.mp h
    have h₁ (i : ι) : rowSum (1 : Matrix ι ι ℕ) i = 1 := by
      simp [rowSum, Matrix.one_apply]
    have hP (i : ι) : 0 < rowSum (1 : Matrix ι ι ℕ) i := by simp [h₁]
    have hstart : levelSum (1 : Matrix ι ι ℕ) = 0 := by
      simp [levelSum, level, h₁, show Nat.log2 1 = 0 from rfl]
    have hrep : chronReplay w.reverse ((1 : Matrix ι ι ℕ) * 1) = M := by
      simpa [chronReplay] using hr
    have hcap (i : ι) : rowSum M i ≤ maxRowSum M := Finset.le_sup (Finset.mem_univ i)
    have hfuel : levelSum M ≤ Fintype.card ι * (maxRowSum M).log2 := by
      calc
        levelSum M ≤ ∑ _ : ι, (maxRowSum M).log2 :=
          Finset.sum_le_sum (fun i _ => log2_mono (hcap i))
        _ = _ := by simp
    obtain ⟨c, hc, hvalid, hreplay⟩ := compress d (maxRowSum M) w.reverse
      (fun o ho => hw o (List.mem_reverse.mp ho)) (Fintype.card ι * (maxRowSum M).log2)
      1 1 hP (triangular_one _)
      (by rw [one_mul]) (by rw [hrep]; exact hcap) (by simpa only [hrep, hstart, zero_add] using hfuel)
    exact ⟨c, hc, hvalid, hreplay.trans hrep⟩
  · rintro ⟨c, _, hvalid, rfl⟩
    exact batchReplay_sound c hvalid

theorem reachA_iff_polyBatched (M : Matrix ι ι ℕ) :
    ReachA M ↔ PolyBatched false M := reach_iff_polyBatched M

theorem reachD_iff_polyBatched (M : Matrix ι ι ℕ) :
    ReachD M ↔ PolyBatched true M := reach_iff_polyBatched M

omit [Fintype ι] in
private theorem reachA_addRow {P : Matrix ι ι ℕ} (hP : ReachA P) {i j : ι} (hij : i ≠ j) (k : ℕ) :
    ReachA (addRow P i j k) := by
  obtain ⟨w, hw, rfl⟩ := reach_iff_replay.mp hP
  apply reach_iff_replay.mpr
  refine ⟨List.replicate k (.add i j hij) ++ w, ?_, ?_⟩
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp ho
      trivial
    · exact hw o ho
  · simpa only [replay, List.foldr_append] using replay_replicate_add (replay w 1) hij k

omit [Fintype ι] in
private theorem reachA_addMany {P : Matrix ι ι ℕ} (hP : ReachA P) (i : ι) (c : ι → ℕ)
    (hii : c i = 0) (s : Finset ι) :
    ReachA (P.updateRow i (fun x => P i x + ∑ j ∈ s, c j * P j x)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hP
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    by_cases h : c j = 0
    · simpa [h] using ih
    · have hij : i ≠ j := fun he => h (he ▸ hii)
      let Q := P.updateRow i (fun x => P i x + ∑ j ∈ s, c j * P j x)
      have he : addRow Q i j (c j) =
          P.updateRow i (fun x => P i x + (c j * P j x + ∑ v ∈ s, c v * P v x)) := by
        ext a x
        by_cases ha : a = i
        · subst a
          simp [Q, addRow_entry, hij.symm, Nat.add_left_comm, Nat.add_comm]
        · simp [Q, addRow_entry, ha]
      rw [← he]
      exact reachA_addRow ih hij (c j)

private def parallelAdd (P : Matrix ι ι ℕ) (c : ι → ι → ℕ) : Matrix ι ι ℕ :=
  fun i x => P i x + ∑ j, c i j * P j x

private theorem reachA_parallelAdd {P : Matrix ι ι ℕ} (hP : ReachA P) (c : ι → ι → ℕ)
    (hdis : ∀ i j, c i j ≠ 0 → ∀ k, c j k = 0) : ReachA (parallelAdd P c) := by
  classical
  let Q (s : Finset ι) : Matrix ι ι ℕ :=
    fun i x => if i ∈ s then parallelAdd P c i x else P i x
  have hQ (s : Finset ι) : ReachA (Q s) := by
    induction s using Finset.induction_on with
    | empty => simpa [Q] using hP
    | @insert i s hi ih =>
      have hself : c i i = 0 := by
        by_contra h
        exact h (hdis _ _ h i)
      let P' := Q s
      have he : P'.updateRow i (fun x => P' i x + ∑ j, c i j * P' j x) = Q (insert i s) := by
        ext a x
        by_cases ha : a = i
        · subst a
          have hPi : P' i x = P i x := by simp [P', Q, hi]
          simp only [Matrix.updateRow_self, hPi]
          change P i x + (∑ j, c i j * P' j x) =
            if i ∈ insert i s then parallelAdd P c i x else P i x
          simp only [Finset.mem_insert_self, if_pos, parallelAdd, Nat.add_right_inj]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : c i j = 0
          · simp [hj]
          · simp [P', Q, parallelAdd, hdis _ _ hj]
        · rw [Matrix.updateRow_ne ha]
          simp [P', Q, ha, Finset.mem_insert]
      rw [← he]
      exact reachA_addMany ih i (c i) hself Finset.univ
  convert hQ Finset.univ using 1
  ext i j
  simp [Q]

end Certificates

private theorem reach_step_back {d : Bool} {M : Matrix ι ι ℕ} (h : Reach d M) :
    M = 1 ∨ ∃ P : Matrix ι ι ℕ, ∃ o : RowOp ι, Reach d P ∧ o.allowed d ∧ o.apply P = M := by
  cases h with
  | one => exact Or.inl rfl
  | step h o ho => exact Or.inr ⟨_, o, h, ho, rfl⟩

private theorem predecessor_of_dominates {M : Matrix ι ι ℕ} {i j : ι} (h : i ≠ j)
    (hdom : ∀ x, M j x ≤ M i x) :
    addRow (M.updateRow i (fun x => M i x - M j x)) i j 1 = M := by
  ext a x
  by_cases ha : a = i
  · subst a
    simp [addRow_entry, Matrix.updateRow_ne h.symm, Nat.sub_add_cancel (hdom x)]
  · simp [addRow_entry, ha]

private theorem determinant_two (M : Matrix (Fin 2) (Fin 2) ℕ) :
    (M.map (Nat.cast : ℕ → ℤ)).det = 1 ↔ M 0 0 * M 1 1 = M 0 1 * M 1 0 + 1 := by
  rw [Matrix.det_fin_two]
  change (M 0 0 : ℤ) * M 1 1 - (M 0 1 : ℤ) * M 1 0 = 1 ↔ _
  rw [sub_eq_iff_eq_add, add_comm (1 : ℤ)]
  exact_mod_cast (Iff.rfl : M 0 0 * M 1 1 = M 0 1 * M 1 0 + 1 ↔ _)

private theorem two_dominates {a b c d : ℕ} (h : a * d = b * c + 1) :
    (c ≤ a ∧ d ≤ b) ∨ (a ≤ c ∧ b ≤ d) ∨ (a = 1 ∧ d = 1 ∧ b = 0 ∧ c = 0) := by
  by_cases hac : a ≤ c
  · by_cases hbd : b ≤ d
    · exact Or.inr (Or.inl ⟨hac, hbd⟩)
    · have hc := Nat.mul_le_mul hac (Nat.le_of_lt (Nat.lt_of_not_ge hbd))
      rw [Nat.mul_comm c b] at hc
      omega
  · by_cases hdb : d ≤ b
    · exact Or.inl ⟨by omega, hdb⟩
    · have h₁ := Nat.mul_le_mul_right d (show c + 1 ≤ a by omega)
      have h₂ := Nat.mul_le_mul_left c (show b + 1 ≤ d by omega)
      rw [Nat.add_mul, Nat.one_mul] at h₁
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm c b] at h₂
      have hc : c = 0 := by omega
      have hd : d = 1 := by omega
      simp [hc, hd] at h
      exact Or.inr (Or.inr ⟨h, hd, by omega, hc⟩)

private def weightTwo (M : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
  M 0 0 + M 0 1 + M 1 0 + M 1 1

theorem dim2_reachA_iff_sl2 (M : Matrix (Fin 2) (Fin 2) ℕ) :
    ReachA M ↔ (M.map (Nat.cast : ℕ → ℤ)).det = 1 := by
  refine ⟨reachA_det_one, ?_⟩
  suffices h : ∀ n (P : Matrix (Fin 2) (Fin 2) ℕ), weightTwo P = n →
      (P.map (Nat.cast : ℕ → ℤ)).det = 1 → ReachA P by
    exact h _ M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hn hd
    have hmul := (determinant_two P).mp hd
    have h00 : 0 < P 0 0 := by
      by_contra! h
      have hz : P 0 0 = 0 := by omega
      simp [hz] at hmul
    have h11 : 0 < P 1 1 := by
      by_contra! h
      have hz : P 1 1 = 0 := by omega
      simp [hz] at hmul
    have build (i j : Fin 2) (hij : i ≠ j) (hdom : ∀ x, P j x ≤ P i x)
        (hweight : weightTwo (P.updateRow i (fun x => P i x - P j x)) < n) :
        ReachA P := by
      have hp := predecessor_of_dominates hij hdom
      have hpdet := det_addRow (P.updateRow i (fun x => P i x - P j x)) hij 1
      rw [hp, hd] at hpdet
      have hreach := ih _ hweight _ rfl hpdet.symm
      exact hp ▸ Reach.step hreach (.add i j hij) trivial
    rcases two_dominates hmul with ⟨h10, h11'⟩ | ⟨h00', h01⟩ | ⟨ha, hd', hb, hc⟩
    · apply build 0 1 (by decide)
      · intro x
        fin_cases x <;> assumption
      · rw [← hn]
        simp [weightTwo]
        omega
    · apply build 1 0 (by decide)
      · intro x
        fin_cases x <;> assumption
      · rw [← hn]
        simp [weightTwo]
        omega
    · have he : P = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
      rw [he]
      exact .one

private theorem last_add_necessary {d : Bool} {P M : Matrix ι ι ℕ} {i j : ι}
    (h : Reach d P) (hij : i ≠ j) (he : addRow P i j 1 = M) :
    M j i < M i i ∧ ∀ x, M j x ≤ M i x := by
  have he' (x : ι) : M i x = P i x + P j x := by
    rw [← he]
    simp [addRow_entry]
  have hj (x : ι) : M j x = P j x := by
    rw [← he]
    simp [addRow_entry, Ne.symm hij]
  exact ⟨by rw [he', hj]; have := positive_diagonal h i; omega,
    fun x => by rw [he', hj]; omega⟩

def goodThree : Matrix (Fin 3) (Fin 3) ℕ := !![1, 1, 1; 1, 1, 0; 1, 2, 2]

def badThree : Matrix (Fin 3) (Fin 3) ℕ := !![1, 1, 1; 1, 1, 0; 0, 1, 2]

private theorem goodThree_reach : ReachA goodThree := by
  apply reach_iff_replay.mpr
  refine ⟨[.add 2 0 (by decide), .add 0 2 (by decide), .add 1 0 (by decide),
    .add 2 1 (by decide)], ?_, ?_⟩
  · simp [RowOp.allowed]
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem badThree_not_reach : ¬ ReachA badThree := by
  intro h
  rcases reach_step_back h with h | ⟨P, o, hP, ho, he⟩
  · have hne : badThree 0 1 ≠ (1 : Matrix (Fin 3) (Fin 3) ℕ) 0 1 := by decide
    exact hne (congrArg (fun M => M 0 1) h)
  · cases o with
    | add i j hij =>
      have hne (i j : Fin 3) :
          ¬ (badThree j i < badThree i i ∧ ∀ x, badThree j x ≤ badThree i x) := by
        fin_cases i <;> fin_cases j <;> decide
      exact hne i j (last_add_necessary hP hij he)
    | double i => cases ho

theorem dim3_strict_subset :
    (badThree.map (Nat.cast : ℕ → ℤ)).det = 1 ∧
    (∀ i, 0 < badThree i i) ∧ ¬ ReachA badThree := by
  refine ⟨?_, by decide, badThree_not_reach⟩
  rw [Matrix.det_fin_three]
  decide

theorem dim3_greedy_fails :
    ReachA goodThree ∧ addRow badThree 2 1 1 = goodThree ∧
    (∀ i, 0 < badThree i i) ∧ ¬ ReachA badThree := by
  refine ⟨goodThree_reach, ?_, dim3_strict_subset.2⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def goodTwo : Matrix (Fin 2) (Fin 2) ℕ := !![3, 1; 4, 4]

def badTwo : Matrix (Fin 2) (Fin 2) ℕ := !![3, 1; 1, 3]

theorem dim2_doubling_greedy_fails :
    ReachD goodTwo ∧ addRow badTwo 1 0 1 = goodTwo ∧ ¬ ReachD badTwo := by
  refine ⟨?_, ?_, ?_⟩
  · apply reach_iff_replay.mpr
    refine ⟨[.double 1, .double 1, .add 0 1 (by decide), .double 0, .add 1 0 (by decide)],
      ?_, ?_⟩
    · simp [RowOp.allowed]
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    rcases reach_step_back h with h | ⟨P, o, hP, _, he⟩
    · have hne : badTwo 0 1 ≠ (1 : Matrix (Fin 2) (Fin 2) ℕ) 0 1 := by decide
      exact hne (congrArg (fun M => M 0 1) h)
    · cases o with
      | add i j hij =>
        have hne (i j : Fin 2) :
            ¬ (badTwo j i < badTwo i i ∧ ∀ x, badTwo j x ≤ badTwo i x) := by
          fin_cases i <;> fin_cases j <;> decide
        exact hne i j (last_add_necessary hP hij he)
      | double i =>
        have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ => M i i) he
        change addRow P i i 1 i i = badTwo i i at hx
        have hi : badTwo i i = 3 := by
          fin_cases i <;> decide
        have hsum : P i i + P i i = 3 := by
          simpa [addRow, hi] using hx
        omega

section Padding

variable {κ : Type*} [DecidableEq κ]

def padIdentity (M : Matrix ι ι ℕ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℕ :=
  Matrix.fromBlocks M 0 0 1

private theorem pad_addRow (M : Matrix ι ι ℕ) (i j : ι) (k : ℕ) :
    addRow (padIdentity (κ := κ) M) (Sum.inl i) (Sum.inl j) k = padIdentity (addRow M i j k) := by
  ext a x
  cases a <;> cases x <;> simp [padIdentity, addRow_entry]

private theorem reachA_pad {M : Matrix ι ι ℕ} (h : ReachA M) :
    ReachA (padIdentity (κ := κ) M) := by
  induction h with
  | one =>
    have h1 : padIdentity (κ := κ) (1 : Matrix ι ι ℕ) = 1 := by
      ext a x
      cases a <;> cases x <;> simp [padIdentity, Matrix.one_apply]
    rw [h1]
    exact .one
  | step _ o ho ih =>
    cases o with
    | double i => cases ho
    | add i j hij =>
      have hh := Reach.step ih (.add (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))) trivial
      simpa only [RowOp.apply, pad_addRow] using hh

private theorem reachA_restrict {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℕ} (h : ReachA M)
    (h₁ : ∀ (i : ι) (j : κ), M (.inl i) (.inr j) = 0)
    (h₂ : ∀ (i : ι) (j : κ), M (.inr j) (.inl i) = 0) :
    ReachA (M.submatrix Sum.inl Sum.inl) := by
  induction h with
  | one =>
    have h1 : (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℕ).submatrix Sum.inl Sum.inl = 1 := by
      ext a x
      simp [Matrix.one_apply]
    rw [h1]
    exact .one
  | @step P hP o ho ih =>
    have hr := ih
      (fun i j => Nat.eq_zero_of_le_zero ((rowOp_monotone o P (.inl i) (.inr j)).trans (h₁ i j).le))
      (fun i j => Nat.eq_zero_of_le_zero ((rowOp_monotone o P (.inr j) (.inl i)).trans (h₂ i j).le))
    cases o with
    | double i => cases ho
    | add i j hij =>
      rcases i with i | i <;> rcases j with j | j
      · have he : (addRow P (Sum.inl i) (Sum.inl j) 1).submatrix Sum.inl Sum.inl =
            addRow (P.submatrix Sum.inl Sum.inl) i j 1 := by
          ext a x
          simp [addRow_entry]
        change ReachA ((addRow P (Sum.inl i) (Sum.inl j) 1).submatrix Sum.inl Sum.inl)
        rw [he]
        exact Reach.step hr (.add i j (fun h => hij (congrArg Sum.inl h))) trivial
      · exact False.elim ((h₁ i j).not_gt (donor_support hP hij (fun _ _ => le_rfl)))
      · exact False.elim ((h₂ j i).not_gt (donor_support hP hij (fun _ _ => le_rfl)))
      · have he : (addRow P (Sum.inr i) (Sum.inr j) 1).submatrix Sum.inl Sum.inl =
            P.submatrix Sum.inl Sum.inl := by
          ext a x
          simp [addRow_entry]
        change ReachA ((addRow P (Sum.inr i) (Sum.inr j) 1).submatrix Sum.inl Sum.inl)
        rw [he]
        exact hr

theorem reachA_padIdentity_iff (M : Matrix ι ι ℕ) :
    ReachA (padIdentity (κ := κ) M) ↔ ReachA M := by
  constructor
  · intro h
    have hr := reachA_restrict h (fun _ _ => rfl) (fun _ _ => rfl)
    exact hr
  · exact reachA_pad

theorem padded_dim3_greedy_fails [Fintype κ] :
    ReachA (padIdentity (κ := κ) goodThree) ∧
    addRow (padIdentity (κ := κ) badThree) (.inl 2) (.inl 1) 1 = padIdentity goodThree ∧
    ((padIdentity (κ := κ) badThree).map (Nat.cast : ℕ → ℤ)).det = 1 ∧
    (∀ i, 0 < padIdentity (κ := κ) badThree i i) ∧ ¬ ReachA (padIdentity (κ := κ) badThree) := by
  refine ⟨reachA_pad goodThree_reach, ?_, ?_, ?_, fun h => badThree_not_reach
    ((reachA_padIdentity_iff (κ := κ) _).mp h)⟩
  · rw [pad_addRow, dim3_greedy_fails.2.1]
  · have hmap : (padIdentity (κ := κ) badThree).map (Nat.cast : ℕ → ℤ) =
        Matrix.fromBlocks (badThree.map (Nat.cast : ℕ → ℤ)) 0 0 1 := by
      ext i j
      cases i <;> cases j <;> simp [padIdentity, Matrix.one_apply]
    rw [hmap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact dim3_strict_subset.1
  · intro i
    cases i with
    | inl i => exact dim3_strict_subset.2.1 i
    | inr i => simp [padIdentity]

end Padding

inductive Label (q m : ℕ)
  | g
  | t
  | p
  | u (x : Fin (3 * q))
  | a (s : Fin m)
  | b (s : Fin m)
  deriving DecidableEq, Fintype

open Label

section Reduction

variable {q m : ℕ}

private def labelEquiv : Label q m ≃
    Unit ⊕ (Unit ⊕ (Unit ⊕ (Fin (3 * q) ⊕ (Fin m ⊕ Fin m)))) where
  toFun
    | .g => .inl ()
    | .t => .inr (.inl ())
    | .p => .inr (.inr (.inl ()))
    | .u x => .inr (.inr (.inr (.inl x)))
    | .a s => .inr (.inr (.inr (.inr (.inl s))))
    | .b s => .inr (.inr (.inr (.inr (.inr s))))
  invFun
    | .inl _ => .g
    | .inr (.inl _) => .t
    | .inr (.inr (.inl _)) => .p
    | .inr (.inr (.inr (.inl x))) => .u x
    | .inr (.inr (.inr (.inr (.inl s)))) => .a s
    | .inr (.inr (.inr (.inr (.inr s)))) => .b s
  left_inv i := by cases i <;> rfl
  right_inv i := by
    rcases i with _ | (_ | (_ | (x | (s | s)))) <;> rfl

theorem label_card (q m : ℕ) : Fintype.card (Label q m) = 3 + 3 * q + 2 * m := by
  rw [Fintype.card_congr labelEquiv]
  simp
  omega

private theorem sum_label {R : Type*} [AddCommMonoid R] (f : Label q m → R) :
    (∑ i, f i) = f g + f t + f p + (∑ x, f (u x)) + (∑ s, f (a s)) + ∑ s, f (b s) := by
  classical
  calc
    (∑ i, f i) = ∑ j, f (labelEquiv.symm j) :=
      Fintype.sum_equiv labelEquiv _ _ (fun i => by simp)
    _ = _ := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      change f g + (f t + (f p + ((∑ x, f (u x)) + ((∑ s, f (a s)) + ∑ s, f (b s))))) = _
      ac_rfl

def HasExactCover (S : Fin m → Finset (Fin (3 * q))) : Prop :=
  ∃ C : Finset (Fin m), ∀ x, (∑ s ∈ C, if x ∈ S s then 1 else 0 : ℕ) = 1

private def coverDegree (S : Fin m → Finset (Fin (3 * q))) (x : Fin (3 * q)) : ℕ :=
  ∑ s, if x ∈ S s then 1 else 0

private theorem sum_incidence (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m))
    (hS : ∀ s, (S s).card = 3) :
    (∑ x, ∑ s ∈ C, if x ∈ S s then 1 else 0 : ℕ) = 3 * C.card := by
  rw [Finset.sum_comm]
  have h (s : Fin m) : (∑ x, if x ∈ S s then 1 else 0 : ℕ) = 3 := by
    rw [← Finset.sum_filter]
    simp [hS]
  simp [h, Nat.mul_comm]

private theorem cover_card {S : Fin m → Finset (Fin (3 * q))} (hS : ∀ s, (S s).card = 3)
    {C : Finset (Fin m)} (hC : ∀ x, (∑ s ∈ C, if x ∈ S s then 1 else 0 : ℕ) = 1) :
    C.card = q := by
  have h := sum_incidence S C hS
  simp [hC] at h
  omega

private def target (S : Fin m → Finset (Fin (3 * q))) : Matrix (Label q m) (Label q m) ℕ
  | g, g | g, t | p, p | t, t => 1
  | p, g => 3
  | t, p => m - q
  | t, u _ | t, a _ | t, b _ => 1
  | u _, g => 1
  | u x, u y => if x = y then 1 else 0
  | a s, a v | b s, b v | b s, a v => if s = v then 1 else 0
  | a s, u x | b s, u x => if x ∈ S s then 1 else 0
  | b _, g => 3
  | b _, p => 1
  | _, _ => 0

private def cycleLabels : Equiv.Perm (Label q m) := Equiv.swap g t * Equiv.swap t p

private def cycleMatrix : Matrix (Label q m) (Label q m) ℕ :=
  (1 : Matrix (Label q m) (Label q m) ℕ).submatrix cycleLabels id

def reductionMatrix (S : Fin m → Finset (Fin (3 * q))) : Matrix (Label q m) (Label q m) ℕ :=
  if q = 0 then 1 else if m < q then cycleMatrix else target S

theorem reductionMatrix_entry_le (S : Fin m → Finset (Fin (3 * q))) (i j : Label q m) :
    reductionMatrix S i j ≤ max 3 (m - q) := by
  unfold reductionMatrix
  split
  · simp only [Matrix.one_apply]
    split <;> omega
  · split
    · simp only [cycleMatrix, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      split <;> omega
    · cases i <;> cases j <;> simp [target] <;> split <;> omega

private def labelRank : Label q m → ℕ
  | b s => s
  | a s => m + s
  | u x => 2 * m + x
  | p => 2 * m + 3 * q
  | g => 2 * m + 3 * q + 1
  | t => 2 * m + 3 * q + 2

private theorem labelRank_injective : Function.Injective (labelRank : Label q m → ℕ) := by
  intro i j h
  cases i <;> cases j <;> simp only [labelRank] at h <;> first
    | rfl
    | (congr 1; apply Fin.ext; omega)
    | omega

private theorem target_det_one (S : Fin m → Finset (Fin (3 * q))) (hqm : q ≤ m)
    (hS : ∀ s, (S s).card = 3) : ((target S).map (Nat.cast : ℕ → ℤ)).det = 1 := by
  classical
  let M := (target S).map (Nat.cast : ℕ → ℤ)
  let c : Label q m → ℤ
    | t => 1
    | p => q
    | b _ => -1
    | u x => (coverDegree S x : ℤ) - 1
    | _ => 0
  have hs : (∑ x, coverDegree S x) = 3 * m := by
    simpa [coverDegree] using sum_incidence S Finset.univ hS
  have hs' : (∑ x, (coverDegree S x : ℤ)) = 3 * m := by exact_mod_cast hs
  have hrow : (∑ i, c i • M i) = (1 : Matrix (Label q m) (Label q m) ℤ) t := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_label]
    cases j with
    | g => simp [M, c, target, Finset.sum_sub_distrib, hs']; ring
    | t => simp [M, c, target]
    | p => simp [M, c, target, Int.ofNat_sub hqm]
    | u x =>
      simp [M, c, target, mul_ite]
      push_cast [coverDegree]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun s _ => by split <;> decide)
    | a s => simp [M, c, target, mul_ite, eq_comm]
    | b s => simp [M, c, target, mul_ite, eq_comm]
  let B := M.updateRow t ((1 : Matrix (Label q m) (Label q m) ℤ) t)
  have hdet : B.det = M.det := by
    change (M.updateRow t _).det = M.det
    rw [← hrow, Matrix.det_updateRow_sum]
    simp [c]
  have hdiag (i : Label q m) : B i i = 1 := by
    cases i <;> simp [B, M, target]
  have htri : B.BlockTriangular labelRank := by
    intro i j hij
    cases i <;> cases j <;> simp [B, M, target] <;> simp only [labelRank] at hij <;> omega
  have hblock (k : ℕ) : B.toSquareBlock labelRank k = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl := labelRank_injective (hi.trans hj.symm)
    simpa [Matrix.toSquareBlock_def] using hdiag i
  have hB : B.det = 1 := by
    rw [htri.det]
    simp [hblock]
  exact hdet.symm.trans hB

theorem reductionMatrix_det_one (S : Fin m → Finset (Fin (3 * q)))
    (hS : ∀ s, (S s).card = 3) : ((reductionMatrix S).map (Nat.cast : ℕ → ℤ)).det = 1 := by
  unfold reductionMatrix
  split
  · exact det_cast_one
  · split
    · have hcast : (cycleMatrix : Matrix (Label q m) (Label q m) ℕ).map
          (Nat.cast : ℕ → ℤ) = (1 : Matrix (Label q m) (Label q m) ℤ).submatrix cycleLabels id := by
        ext i j
        simp [cycleMatrix, Matrix.one_apply]
      rw [hcast, Matrix.det_permute, Matrix.det_one, mul_one]
      simp [cycleLabels]
    · exact target_det_one S (by omega) hS

private def firstCoeffs (C : Finset (Fin m)) : Label q m → Label q m → ℕ
  | b s, a v => if s = v ∧ s ∉ C then 1 else 0
  | b s, p => if s ∉ C then 1 else 0
  | _, _ => 0

private def bundleCoeffs (S : Fin m → Finset (Fin (3 * q))) : Label q m → Label q m → ℕ
  | a s, u x => if x ∈ S s then 1 else 0
  | _, _ => 0

private def gateCoeffs : Label q m → Label q m → ℕ
  | u _, g => 1
  | p, g => 3
  | _, _ => 0

private def collectCoeffs (C : Finset (Fin m)) : Label q m → Label q m → ℕ
  | t, a s => if s ∈ C then 1 else 0
  | t, b _ => 1
  | _, _ => 0

private def finishCoeffs (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    Label q m → Label q m → ℕ
  | b s, a v => if s = v ∧ s ∈ C then 1 else 0
  | b s, p => if s ∈ C then 1 else 0
  | b s, u x => if s ∉ C ∧ x ∈ S s then 1 else 0
  | _, _ => 0

private theorem sum_ite_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (s : α) :
    (∑ v, if P v then (if s = v then 1 else 0) else 0 : ℕ) = if P s then 1 else 0 := by
  rw [Fintype.sum_eq_single s]
  · simp
  · intro v hv
    simp [Ne.symm hv]

private theorem card_filter_eq_and {α : Type*} [Fintype α] [DecidableEq α] (s : α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun v => v = s ∧ P v)).card = if P s then 1 else 0 := by
  by_cases h : P s
  · rw [if_pos h, Finset.card_eq_one]
    refine ⟨s, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, by subst hv; exact h⟩⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro v - ⟨rfl, hv⟩
    exact h hv

private def stage₁ (C : Finset (Fin m)) : Matrix (Label q m) (Label q m) ℕ :=
  parallelAdd 1 (firstCoeffs C)

private def stage₂ (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    Matrix (Label q m) (Label q m) ℕ :=
  parallelAdd (stage₁ C) (bundleCoeffs S)

private def stage₃ (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    Matrix (Label q m) (Label q m) ℕ :=
  parallelAdd (stage₂ S C) gateCoeffs

private def stage₄ (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    Matrix (Label q m) (Label q m) ℕ :=
  addRow (stage₃ S C) g t 1

private def stage₅ (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    Matrix (Label q m) (Label q m) ℕ :=
  parallelAdd (stage₄ S C) (collectCoeffs C)

private def stage₆ (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    Matrix (Label q m) (Label q m) ℕ :=
  parallelAdd (stage₅ S C) (finishCoeffs S C)

private theorem stage₆_reach (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m)) :
    ReachA (stage₆ S C) := by
  have h₁ : ReachA (stage₁ (q := q) C) := reachA_parallelAdd Reach.one _ (by
    intro i j hij k
    cases i <;> cases j <;> first | exact (hij rfl).elim | (cases k <;> rfl))
  have h₂ : ReachA (stage₂ S C) := reachA_parallelAdd h₁ _ (by
    intro i j hij k
    cases i <;> cases j <;> first | exact (hij rfl).elim | (cases k <;> rfl))
  have h₃ : ReachA (stage₃ S C) := reachA_parallelAdd h₂ _ (by
    intro i j hij k
    cases i <;> cases j <;> first | exact (hij rfl).elim | (cases k <;> rfl))
  have h₄ : ReachA (stage₄ S C) := Reach.step h₃ (.add g t (by simp)) trivial
  have h₅ : ReachA (stage₅ S C) := reachA_parallelAdd h₄ _ (by
    intro i j hij k
    cases i <;> cases j <;> first | exact (hij rfl).elim | (cases k <;> rfl))
  exact reachA_parallelAdd h₅ _ (by
    intro i j hij k
    cases i <;> cases j <;> first | exact (hij rfl).elim | (cases k <;> rfl))

private theorem stage₁_apply (C : Finset (Fin m)) (i x : Label q m) :
    stage₁ C i x = (1 : Matrix (Label q m) (Label q m) ℕ) i x + firstCoeffs C i x := by
  simp [stage₁, parallelAdd, Matrix.one_apply, mul_ite]

private theorem stage₂_apply (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m))
    (i x : Label q m) : stage₂ S C i x = stage₁ C i x + bundleCoeffs S i x := by
  cases i <;> cases x <;>
    simp [stage₂, parallelAdd, sum_label, bundleCoeffs, stage₁_apply, firstCoeffs,
      Matrix.one_apply, mul_ite]

private theorem stage₃_apply (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m))
    (i x : Label q m) : stage₃ S C i x = stage₂ S C i x + gateCoeffs i x := by
  cases i <;> cases x <;>
    simp [stage₃, parallelAdd, sum_label, gateCoeffs, stage₂_apply, stage₁_apply, firstCoeffs,
      bundleCoeffs]

private theorem stage₄_apply (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m))
    (i x : Label q m) :
    stage₄ S C i x = stage₃ S C i x + if i = g ∧ x = t then 1 else 0 := by
  by_cases hi : i = g
  · subst i
    cases x <;> simp [stage₄, addRow_entry, stage₃_apply, stage₂_apply, stage₁_apply, gateCoeffs,
      bundleCoeffs, firstCoeffs]
  · simp [stage₄, addRow_entry, hi]

private theorem stage₅_t {S : Fin m → Finset (Fin (3 * q))} {C : Finset (Fin m)}
    (hC : ∀ x, (∑ s ∈ C, if x ∈ S s then 1 else 0 : ℕ) = 1)
    (hcount : (∑ s, if s ∉ C then 1 else 0 : ℕ) = m - q) (x : Label q m) :
    stage₅ S C t x = target S t x := by
  cases x with
  | g => simp [stage₅, parallelAdd, sum_label, collectCoeffs, stage₄_apply, stage₃_apply,
      stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs]
  | t => simp [stage₅, parallelAdd, sum_label, collectCoeffs, stage₄_apply, stage₃_apply,
      stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs]
  | p => simpa [stage₅, parallelAdd, sum_label, collectCoeffs, stage₄_apply, stage₃_apply,
      stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs] using hcount
  | u x =>
    have hs : (∑ s, if x ∈ S s then (if s ∈ C then 1 else 0) else 0 : ℕ) = 1 := by
      calc (∑ s, if x ∈ S s then (if s ∈ C then 1 else 0) else 0 : ℕ)
          = ∑ s, if s ∈ C then (if x ∈ S s then 1 else 0) else 0 :=
            Finset.sum_congr rfl (fun s _ => by split_ifs <;> rfl)
        _ = ∑ s ∈ Finset.univ ∩ C, if x ∈ S s then 1 else 0 := Finset.sum_ite_mem _ _ _
        _ = 1 := by rw [Finset.univ_inter]; exact hC x
    simpa [stage₅, parallelAdd, sum_label, collectCoeffs, stage₄_apply, stage₃_apply,
      stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs] using hs
  | a s =>
    by_cases hs : s ∈ C <;>
      simp [stage₅, parallelAdd, sum_label, collectCoeffs, stage₄_apply, stage₃_apply,
        stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs,
        Matrix.one_apply, mul_ite, and_comm, hs, card_filter_eq_and]
  | b s => simp [stage₅, parallelAdd, collectCoeffs, stage₄_apply, stage₃_apply, stage₂_apply,
      stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs, Matrix.one_apply]

private theorem stage₅_other (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m))
    (i x : Label q m) (hi : i ≠ t) : stage₅ S C i x = stage₄ S C i x := by
  cases i <;> simp_all [stage₅, parallelAdd, collectCoeffs]

private theorem stage₆_b {S : Fin m → Finset (Fin (3 * q))} (hS : ∀ s, (S s).card = 3)
    (C : Finset (Fin m)) (s : Fin m) (x : Label q m) :
    stage₆ S C (b s) x = target S (b s) x := by
  by_cases hs : s ∈ C <;>
    cases x <;>
    simp [stage₆, parallelAdd, sum_label, finishCoeffs, hs, stage₅_other, stage₄_apply,
      stage₃_apply, stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs,
      Matrix.one_apply, mul_ite, hS, sum_ite_ite_eq]

private theorem stage₆_rest (S : Fin m → Finset (Fin (3 * q))) (C : Finset (Fin m))
    (i x : Label q m) (ht : i ≠ t) (hb : ∀ s, i ≠ b s) :
    stage₆ S C i x = target S i x := by
  cases i with
  | t => exact (ht rfl).elim
  | b s => exact (hb s rfl).elim
  | g | p | u _ | a _ =>
    cases x <;>
      simp [stage₆, parallelAdd, finishCoeffs, stage₅_other, stage₄_apply, stage₃_apply,
        stage₂_apply, stage₁_apply, gateCoeffs, target, firstCoeffs, bundleCoeffs,
        Matrix.one_apply]

private theorem cover_reaches_target {S : Fin m → Finset (Fin (3 * q))}
    (hS : ∀ s, (S s).card = 3) (h : HasExactCover S) : ReachA (target S) := by
  obtain ⟨C, hC⟩ := h
  have hcard := cover_card hS hC
  have hcount : (∑ s, if s ∉ C then 1 else 0 : ℕ) = m - q := by
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter (fun s => s ∉ C)) = Finset.univ \ C := by
      ext s
      simp
    rw [he]
    simp [Finset.card_sdiff_of_subset C.subset_univ, hcard]
  have he : stage₆ S C = target S := by
    ext i x
    cases i with
    | t => simp [stage₆, parallelAdd, finishCoeffs, stage₅_t hC hcount]
    | b s => exact stage₆_b hS C s x
    | g => exact stage₆_rest S C _ x (by simp) (by simp)
    | p => exact stage₆_rest S C _ x (by simp) (by simp)
    | u _ => exact stage₆_rest S C _ x (by simp) (by simp)
    | a _ => exact stage₆_rest S C _ x (by simp) (by simp)
  exact he ▸ stage₆_reach S C

theorem exactCover_reachA {S : Fin m → Finset (Fin (3 * q))}
    (hS : ∀ s, (S s).card = 3) (h : HasExactCover S) : ReachA (reductionMatrix S) := by
  by_cases hq : q = 0
  · simp [reductionMatrix, hq]
    exact .one
  · obtain ⟨C, hC⟩ := h
    have hc := Finset.card_le_univ C
    rw [cover_card hS hC, Fintype.card_fin] at hc
    simpa [reductionMatrix, hq, Nat.not_lt.mpr hc] using cover_reaches_target hS ⟨C, hC⟩

private def EntryLE {α : Type*} (P T : Matrix α α ℕ) : Prop := ∀ i x, P i x ≤ T i x

private inductive AddPath {α : Type*} [DecidableEq α] :
    Matrix α α ℕ → Matrix α α ℕ → Prop where
  | nil (P : Matrix α α ℕ) : AddPath P P
  | cons {P T : Matrix α α ℕ} (i j : α) (hne : i ≠ j)
      (tail : AddPath (addRow P i j 1) T) : AddPath P T

private theorem AddPath.snoc {α : Type*} [DecidableEq α] {P T : Matrix α α ℕ}
    (h : AddPath P T) {i j : α} (hne : i ≠ j) : AddPath P (addRow T i j 1) := by
  induction h with
  | nil => exact .cons i j hne (.nil _)
  | cons a x hax _ ih => exact .cons a x hax ih

private theorem AddPath.fromReach {α : Type*} [DecidableEq α] {P : Matrix α α ℕ}
    (h : ReachA P) : AddPath 1 P := by
  induction h with
  | one => exact .nil _
  | step _ o ho ih =>
    cases o with
    | add i j hij => exact ih.snoc hij
    | double i => cases ho

private theorem AddPath.le {α : Type*} [DecidableEq α] {P T : Matrix α α ℕ}
    (h : AddPath P T) : EntryLE P T := by
  induction h with
  | nil => exact fun _ _ => le_rfl
  | @cons P T i j hij _ ih =>
    exact fun a x => (rowOp_monotone (.add i j hij) P a x).trans (ih a x)

private theorem AddPath.fixedRow {α : Type*} [DecidableEq α] {P T : Matrix α α ℕ}
    (h : AddPath P T) (hP : ReachA P) (a : α) (I : Matrix α α ℕ → Prop) (hi : I P)
    (hmono : ∀ Q R, EntryLE Q R → I Q → I R)
    (hfixed : ∀ Q i j, i ≠ j → ReachA Q → I Q → EntryLE (addRow Q i j 1) T → i ≠ a) :
    P a = T a := by
  induction h with
  | nil => rfl
  | @cons Q T i j hij htail ih =>
    have hne := hfixed Q i j hij hP hi htail.le
    have hstep : EntryLE Q (addRow Q i j 1) := rowOp_monotone (.add i j hij) Q
    have he := ih (Reach.step hP (.add i j hij) trivial) (hmono _ _ hstep hi) hfixed
    funext x
    simpa [addRow_entry, hne.symm] using congrFun he x

private theorem step_carries {α : Type*} [DecidableEq α] {P T : Matrix α α ℕ} {i j : α}
    (hle : EntryLE (addRow P i j 1) T) (x : α) : P j x ≤ T i x := by
  have ht := hle i x
  simp [addRow_entry] at ht
  omega

private theorem gateStep {S : Fin m → Finset (Fin (3 * q))}
    {P : Matrix (Label q m) (Label q m) ℕ} (hP : ReachA P) (hp : AddPath P (target S))
    (hzero : P g t = 0) :
    ∃ Q : Matrix (Label q m) (Label q m) ℕ,
      ReachA Q ∧ AddPath Q (target S) ∧ 0 < Q g t ∧ Q t = (1 : Matrix (Label q m) (Label q m) ℕ) t := by
  generalize hT : target S = T at hp ⊢
  induction hp with
  | nil =>
    subst hT
    simp [target] at hzero
  | @cons P T i j hij tail ih =>
    subst hT
    by_cases hi : i = g
    · subst i
      have hdon : 0 < target S g j := donor_support hP hij tail.le
      have hj : j = t := by
        cases j with
        | t => rfl
        | g => exact absurd rfl hij
        | p | u _ | a _ | b _ => simp [target] at hdon
      subst j
      have hentry (x : Label q m) : addRow P g t 1 g x ≤ target S g x := tail.le g x
      have ht : P t = (1 : Matrix (Label q m) (Label q m) ℕ) t := by
        funext x
        have h := hentry x
        have hgg := positive_diagonal hP g
        have htt := positive_diagonal hP t
        cases x <;> simp [target, addRow_entry, hzero] at h ⊢ <;> omega
      refine ⟨addRow P g t 1, Reach.step hP (.add g t hij) trivial, tail, ?_, ?_⟩
      · have htt := positive_diagonal hP t
        simp [addRow_entry, hzero, htt]
      · funext x
        simpa [addRow_entry] using congrFun ht x
    · have hnext : addRow P i j 1 g t = 0 := by simpa [addRow_entry, Ne.symm hi] using hzero
      exact ih (Reach.step hP (.add i j hij) trivial) hnext rfl

private theorem gate_rows {S : Fin m → Finset (Fin (3 * q))}
    {P : Matrix (Label q m) (Label q m) ℕ} (hP : ReachA P) (hp : AddPath P (target S))
    (hg : 0 < P g t) :
    P g = target S g ∧ P p = target S p ∧ (∀ x, P (u x) = target S (u x)) ∧
      ∀ s, P (a s) = target S (a s) := by
  have hg' : P g = target S g := by
    funext x
    have h := hp.le g x
    cases x with
    | g =>
      have hd := positive_diagonal hP g
      simp [target] at h ⊢
      omega
    | t => simp [target] at h ⊢; omega
    | p | u _ | a _ | b _ => simpa [target] using h
  have hp' : P p = target S p := by
    apply hp.fixedRow hP p (fun Q => 0 < Q g t) hg (fun _ _ h hQ => hQ.trans_le (h g t))
    intro Q i j hij hQ hpos hle hi
    subst i
    have hd : 0 < target S p j := donor_support hQ hij hle
    have hj : j = g := by cases j <;> simp_all [target]
    subst j
    have ht := step_carries hle t
    simp [target] at ht
    omega
  have hu' (x) : P (u x) = target S (u x) := by
    apply hp.fixedRow hP (u x) (fun Q => 0 < Q g t) hg (fun _ _ h hQ => hQ.trans_le (h g t))
    intro Q i j hij hQ hpos hle hi
    subst i
    have hd : 0 < target S (u x) j := donor_support hQ hij hle
    have hj : j = g := by
      cases j <;> simp_all [target]
    subst j
    have ht := step_carries hle t
    simp [target] at ht
    omega
  refine ⟨hg', hp', hu', ?_⟩
  intro s
  apply hp.fixedRow hP (a s) (fun Q => ∀ x, 0 < Q (u x) g)
    (fun x => by rw [hu']; simp [target]) (fun _ _ h hQ x => (hQ x).trans_le (h (u x) g))
  intro Q i j hij hQ hpos hle hi
  subst i
  have hd : 0 < target S (a s) j := donor_support hQ hij hle
  obtain ⟨x, rfl⟩ : ∃ x, j = u x := by
    cases j <;> simp_all [target]
  have ht := step_carries hle g
  simp [target] at ht
  exact (hpos x).ne' ht

private def Frozen (S : Fin m → Finset (Fin (3 * q)))
    (P : Matrix (Label q m) (Label q m) ℕ) : Prop :=
  P g = target S g ∧ P p = target S p ∧ (∀ x, P (u x) = target S (u x)) ∧
    ∀ s, P (a s) = target S (a s)

private theorem Frozen.between {S : Fin m → Finset (Fin (3 * q))}
    {P Q : Matrix (Label q m) (Label q m) ℕ}
    (hP : Frozen S P) (h₁ : EntryLE P Q) (h₂ : EntryLE Q (target S)) : Frozen S Q := by
  have h (i : Label q m) (hi : P i = target S i) : Q i = target S i := by
    funext x
    exact le_antisymm (h₂ i x) ((congrFun hi x).ge.trans (h₁ i x))
  exact ⟨h _ hP.1, h _ hP.2.1, fun x => h _ (hP.2.2.1 x), fun s => h _ (hP.2.2.2 s)⟩

private def tokens (v : Label q m → ℕ) : ℕ := ∑ x, v (u x)

private theorem target_tokens_a (S : Fin m → Finset (Fin (3 * q))) (s : Fin m)
    (hS : (S s).card = 3) : tokens (target S (a s)) = 3 := by
  simp only [tokens, target]
  rw [← Finset.sum_filter]
  simpa using hS

private theorem target_tokens_b (S : Fin m → Finset (Fin (3 * q))) (s : Fin m)
    (hS : (S s).card = 3) : tokens (target S (b s)) = 3 := by
  exact target_tokens_a S s hS

private theorem b_balance {S : Fin m → Finset (Fin (3 * q))}
    (hS : ∀ s, (S s).card = 3) (s : Fin m)
    {P : Matrix (Label q m) (Label q m) ℕ} (hP : ReachA P)
    (hpath : AddPath P (target S)) (hfrozen : Frozen S P) (hpp : P (b s) p = 1) :
    tokens (P (b s)) + 3 = P (b s) g + 3 * P (b s) (a s) := by
  generalize hT : target S = T at hpath
  induction hpath with
  | nil =>
    subst hT
    simp [target_tokens_b S s (hS s), target]
  | @cons P T i j hij tail ih =>
    subst hT
    let Q := addRow P i j 1
    have hQ : ReachA Q := Reach.step hP (.add i j hij) trivial
    have hstep : EntryLE P Q := rowOp_monotone (.add i j hij) P
    have hfrozen' := hfrozen.between hstep tail.le
    have hqpp : Q (b s) p = 1 := by
      have hprev : P (b s) p ≤ Q (b s) p := hstep (b s) p
      have hlast : Q (b s) p ≤ target S (b s) p := tail.le (b s) p
      have h1 : target S (b s) p = 1 := by simp [target]
      omega
    have hnext := ih hQ hfrozen' hqpp rfl
    by_cases hi : i = b s
    · subst i
      have hdon : 0 < target S (b s) j := donor_support hP hij tail.le
      have hjg : j ≠ g := by
        intro hj
        subst j
        have hh := step_carries tail.le t
        rw [hfrozen.1] at hh
        simp [target] at hh
      have hjp : j ≠ p := by
        intro hj
        subst j
        have hp' : P p p = 1 := by rw [hfrozen.2.1]; rfl
        have hh := tail.le (b s) p
        simp [addRow_entry, target, hpp, hp'] at hh
      have hdelta : tokens (P j) = P j g + 3 * P j (a s) := by
        cases j with
        | g => contradiction
        | p => contradiction
        | t => simp [target] at hdon
        | a v =>
          have hv : s = v := by
            by_contra hv
            simp [target, hv] at hdon
          subst v
          rw [hfrozen.2.2.2 s, target_tokens_a S s (hS s)]
          simp [target]
        | b v =>
          by_cases hv : s = v
          · subst v
            exact (hij rfl).elim
          · simp [target, hv] at hdon
        | u x =>
          rw [hfrozen.2.2.1 x]
          simp [tokens, target]
      change tokens (addRow P (b s) j 1 (b s)) + 3 =
        addRow P (b s) j 1 (b s) g + 3 * addRow P (b s) j 1 (b s) (a s) at hnext
      simp [tokens, addRow_entry, Finset.sum_add_distrib] at hnext
      unfold tokens at hdelta ⊢
      omega
    · have he : addRow P i j 1 (b s) = P (b s) := by
        funext x
        simp [addRow_entry, Ne.symm hi]
      rw [he] at hnext
      exact hnext

private def ValidDonation (S : Fin m → Finset (Fin (3 * q))) (s : Fin m)
    (v : Label q m → ℕ) : Prop :=
  (v = 0 ∨ v (b s) = 1) ∧ (∀ x, v x ≤ target S (b s) x) ∧
    (0 < v p → v (a s) = 1 ∧ ∀ x, v (u x) = 0)

private structure Donations (S : Fin m → Finset (Fin (3 * q)))
    (P : Matrix (Label q m) (Label q m) ℕ) where
  bundles : Fin m → ℕ
  copies : Fin m → Label q m → ℕ
  valid (s : Fin m) : ValidDonation S s (copies s)
  total (x : Label q m) :
    target S t x = P t x + ∑ s, (bundles s * target S (a s) x + copies s x)

private theorem sum_add_at {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ)
    (s : α) (c : ℕ) : (∑ v, if v = s then f v + c else f v) = (∑ v, f v) + c := by
  have h (v : α) : (if v = s then f v + c else f v) = f v + if v = s then c else 0 := by
    by_cases hv : v = s <;> simp [hv]
  simp only [h, Finset.sum_add_distrib]
  simp

private theorem post_donations {S : Fin m → Finset (Fin (3 * q))}
    (hS : ∀ s, (S s).card = 3) {P : Matrix (Label q m) (Label q m) ℕ}
    (hP : ReachA P) (hpath : AddPath P (target S)) (hfrozen : Frozen S P) :
    Nonempty (Donations S P) := by
  classical
  generalize hT : target S = T at hpath
  induction hpath with
  | nil =>
    subst hT
    refine ⟨⟨0, 0, fun s => ?_, fun x => ?_⟩⟩
    · simp [ValidDonation]
    · simp
  | @cons P T i j hij tail ih =>
    subst hT
    let Q := addRow P i j 1
    have hQ : ReachA Q := Reach.step hP (.add i j hij) trivial
    have hfrozen' := hfrozen.between (rowOp_monotone (.add i j hij) P) tail.le
    obtain ⟨D⟩ := ih hQ hfrozen' rfl
    by_cases hi : i = t
    · subst i
      have hcarry := step_carries tail.le g
      simp [target] at hcarry
      cases j with
      | g =>
        rw [hfrozen.1] at hcarry
        simp [target] at hcarry
      | p =>
        rw [hfrozen.2.1] at hcarry
        simp [target] at hcarry
      | u x =>
        rw [hfrozen.2.2.1 x] at hcarry
        simp [target] at hcarry
      | t => exact (hij rfl).elim
      | a s =>
        refine ⟨⟨Function.update D.bundles s (D.bundles s + 1), D.copies, D.valid, ?_⟩⟩
        intro x
        have ht := D.total x
        change target S t x = addRow P t (a s) 1 t x + _ at ht
        simp only [addRow_entry, one_mul, hfrozen.2.2.2 s, ↓reduceIte] at ht
        have he (v : Fin m) :
            Function.update D.bundles s (D.bundles s + 1) v * target S (a v) x + D.copies v x =
              if v = s then D.bundles v * target S (a v) x + D.copies v x + target S (a s) x
              else D.bundles v * target S (a v) x + D.copies v x := by
          by_cases h : v = s
          · subst v
            simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm]
          · simp [h]
        simp only [he, sum_add_at]
        omega
      | b s =>
        have hpivot : P (b s) (b s) = 1 := by
          have hh := tail.le t (b s)
          have hp := positive_diagonal hP (b s)
          simp [addRow_entry, target] at hh
          omega
        have hzero : D.copies s = 0 := by
          rcases (D.valid s).1 with he | he
          · exact he
          · have hb := D.total (b s)
            have hs := Finset.single_le_sum
              (f := fun v => D.bundles v * target S (a v) (b s) + D.copies v (b s))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
            change target S t (b s) = addRow P t (b s) 1 t (b s) + _ at hb
            simp [addRow_entry, target, hpivot] at hb hs
            omega
        have hvalid : ValidDonation S s (P (b s)) := by
          refine ⟨Or.inr hpivot, fun x => ?_, ?_⟩
          · exact (rowOp_monotone (.add t (b s) hij) P (b s) x).trans (tail.le (b s) x)
          · intro hpos
            have hpp : P (b s) p = 1 := by
              have hh := (rowOp_monotone (.add t (b s) hij) P (b s) p).trans (tail.le (b s) p)
              simp [target] at hh
              omega
            have hbal := b_balance hS s hP (.cons t (b s) hij tail) hfrozen hpp
            have ha := (rowOp_monotone (.add t (b s) hij) P (b s) (a s)).trans (tail.le (b s) (a s))
            simp [target] at ha
            have hb : P (b s) (a s) = 1 := by omega
            refine ⟨hb, fun x => ?_⟩
            have ht : tokens (P (b s)) = 0 := by omega
            have hx := Finset.single_le_sum (f := fun y => P (b s) (u y))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
            exact Nat.eq_zero_of_le_zero (ht ▸ hx)
        refine ⟨⟨D.bundles, Function.update D.copies s (P (b s)), ?_, ?_⟩⟩
        · intro v
          by_cases h : v = s
          · subst v
            simpa using hvalid
          · simpa [Function.update_of_ne h] using D.valid v
        · intro x
          have ht := D.total x
          change target S t x = addRow P t (b s) 1 t x + _ at ht
          simp only [addRow_entry, one_mul, ↓reduceIte] at ht
          have he (v : Fin m) :
              D.bundles v * target S (a v) x + Function.update D.copies s (P (b s)) v x =
                if v = s then D.bundles v * target S (a v) x + D.copies v x + P (b s) x
                else D.bundles v * target S (a v) x + D.copies v x := by
            by_cases h : v = s
            · subst v
              simp [hzero]
            · simp [h]
          simp only [he, sum_add_at]
          omega
    · refine ⟨⟨D.bundles, D.copies, D.valid, ?_⟩⟩
      intro x
      simpa [Q, addRow_entry, Ne.symm hi] using D.total x

private theorem cover_of_donations {S : Fin m → Finset (Fin (3 * q))}
    (hS : ∀ s, (S s).card = 3) (hqm : q ≤ m)
    {P : Matrix (Label q m) (Label q m) ℕ} (D : Donations S P)
    (ht : P t = (1 : Matrix (Label q m) (Label q m) ℕ) t) : HasExactCover S := by
  classical
  let C := Finset.univ.filter (fun s => D.copies s p = 0)
  have hC (s : Fin m) : s ∈ C ↔ D.copies s p = 0 := by simp [C]
  have hcap (s : Fin m) : D.copies s p ≤ 1 := (D.valid s).2.1 p
  have hcount := D.total p
  simp [target, ht] at hcount
  have hsum : C.card + (∑ s, D.copies s p) = m := by
    calc
      C.card + (∑ s, D.copies s p) =
          ∑ s, ((if D.copies s p = 0 then 1 else 0) + D.copies s p) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [C]
      _ = m := by
        have hs (s : Fin m) : (if D.copies s p = 0 then 1 else 0) + D.copies s p = 1 := by
          have hh := hcap s
          split <;> omega
        simp [hs]
  have hcard : C.card = q := by omega
  have hnoA (s : Fin m) (hs : s ∉ C) : D.bundles s = 0 := by
    have hp : 0 < D.copies s p := Nat.pos_of_ne_zero (fun h => hs ((hC s).2 h))
    have ha := ((D.valid s).2.2 hp).1
    have hc := D.total (a s)
    have hle := Finset.single_le_sum (f := fun v => D.bundles v * target S (a v) (a s) +
      D.copies v (a s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    simp [target, ht] at hc hle
    omega
  have hge (x : Fin (3 * q)) : 1 ≤ (∑ s ∈ C, if x ∈ S s then 1 else 0 : ℕ) := by
    let f (s : Fin m) := D.bundles s * target S (a s) (u x) + D.copies s (u x)
    have ht' : (∑ s, f s) = 1 := by
      have h := D.total (u x)
      simpa [target, ht, f] using h.symm
    have hf (s : Fin m) : f s ≤ if s ∈ C then (if x ∈ S s then 1 else 0) else 0 := by
      by_cases hs : s ∈ C
      · by_cases hx : x ∈ S s
        · have hh := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          simpa [ht', hs, hx] using hh
        · have hb : D.copies s (u x) = 0 := by
            have h := (D.valid s).2.1 (u x)
            simpa [target, hx] using h
          simp [f, target, hs, hx, hb]
      · have hp : 0 < D.copies s p := Nat.pos_of_ne_zero (fun h => hs ((hC s).2 h))
        simp [f, hs, hnoA s hs, ((D.valid s).2.2 hp).2 x]
    calc
      1 = ∑ s, f s := ht'.symm
      _ ≤ ∑ s, if s ∈ C then (if x ∈ S s then 1 else 0) else 0 :=
        Finset.sum_le_sum (fun s _ => hf s)
      _ = ∑ s ∈ Finset.univ ∩ C, if x ∈ S s then 1 else 0 := Finset.sum_ite_mem _ _ _
      _ = ∑ s ∈ C, if x ∈ S s then 1 else 0 := by rw [Finset.univ_inter]
  have hall := sum_incidence S C hS
  rw [hcard] at hall
  refine ⟨C, fun x => ?_⟩
  by_contra hx
  have hlt := lt_of_le_of_ne (hge x) (Ne.symm hx)
  have hh : (∑ _ : Fin (3 * q), 1 : ℕ) <
      ∑ y, ∑ s ∈ C, if y ∈ S s then 1 else 0 :=
    Finset.sum_lt_sum (fun y _ => hge y) ⟨x, Finset.mem_univ x, hlt⟩
  have h3 : (∑ _ : Fin (3 * q), 1 : ℕ) = 3 * q := by simp
  omega

private theorem target_reaches_cover {S : Fin m → Finset (Fin (3 * q))}
    (hS : ∀ s, (S s).card = 3) (hqm : q ≤ m) (h : ReachA (target S)) : HasExactCover S := by
  obtain ⟨P, hP, hpath, hg, ht⟩ := gateStep Reach.one (AddPath.fromReach h) (by simp)
  have hfrozen := gate_rows hP hpath hg
  obtain ⟨D⟩ := post_donations hS hP hpath hfrozen
  exact cover_of_donations hS hqm D ht

theorem exactCover_iff_reachA (S : Fin m → Finset (Fin (3 * q)))
    (hS : ∀ s, (S s).card = 3) : HasExactCover S ↔ ReachA (reductionMatrix S) := by
  refine ⟨exactCover_reachA hS, ?_⟩
  intro h
  by_cases hq : q = 0
  · subst q
    exact ⟨∅, fun x => absurd x.isLt (by omega)⟩
  · by_cases hm : m < q
    · have hp := positive_diagonal h (g : Label q m)
      have hz : (cycleMatrix : Matrix (Label q m) (Label q m) ℕ) g g = 0 := by
        simp [cycleMatrix, cycleLabels, Equiv.swap_apply_def]
      simp [reductionMatrix, hq, hm, hz] at hp
    · exact target_reaches_cover hS (by omega) (by simpa [reductionMatrix, hq, hm] using h)

theorem exactCover_iff_reachD (S : Fin m → Finset (Fin (3 * q)))
    (hS : ∀ s, (S s).card = 3) : HasExactCover S ↔ ReachD (reductionMatrix S) := by
  rw [exactCover_iff_reachA S hS, ← reachD_det_one_iff_reachA, reductionMatrix_det_one S hS]
  simp

theorem exactCover_iff_reachable (S : Fin m → Finset (Fin (3 * q)))
    (hS : ∀ s, (S s).card = 3) (d : Bool) : HasExactCover S ↔ Reach d (reductionMatrix S) := by
  cases d
  · exact exactCover_iff_reachA S hS
  · exact exactCover_iff_reachD S hS

end Reduction

end FloydKnuthAdditionMonoid
