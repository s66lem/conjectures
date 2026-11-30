import Mathlib

/-!
# Inagaki–Pramatarova Open Problem 6.1: Duck words and 3D Balanced ballot paths

R. Inagaki, D. Pramatarova, *On Weighted and Bounded Multidimensional Catalan Numbers*,
Enumer. Combin. Appl. **6:2** (2026), Article #S2R14, arXiv:2510.14956.

A `d`-dimensional Balanced ballot path with `d * n` steps (Def. 2.1) is encoded as a word
`w : List (Fin d)` (step `e_{a+1}` is the letter `a`) in which every letter occurs `n` times and every
prefix satisfies `#0 ≥ #1 ≥ ⋯ ≥ #(d-1)` (`IsBallotWord`). A peak (Def. 6.1) is a point reached by an
up-step and left by a down-step. `peaks w` counts the maximal runs of the letter `0`, each counted
at its last letter; `peaks_eq_upDownPeaks` identifies it with the number of factors `0 b`, `b ≠ 0`.

For `d = 3` the letters `0, 1, 2` are Axelrod-Freed's `X, Y, Z` (ECA 1 (2021) #S2R14, Def. 2.8,
OEIS A338403), and an `(n, i)`-Duck word (Def. 5.1) is such a word with exactly `i` letters `1` not
immediately preceded by `0` (`duckParam w = i`).

**Open Problem 6.1.** Establish a bijection between the `(n, ℓ)`-Duck words and the 3-dimensional
Balanced ballot paths with `3n` steps and `ℓ` peaks.

**Indexing.** Duck words are indexed by `i ∈ {0, …, n-1}` and peak counts by `ℓ ∈ {1, …, n}`; the
paper compares the two triangles row by row, i.e. `ℓ = i + 1`. Read literally (`ℓ = i`) the
statement fails at `n = 1`: `literal_open_problem_6_1_off_by_one`.

## Main results (all `d ≥ 2`, `n ≥ 1`)

* `decomp`: an explicit `Equiv` between `BallotWord d n` and `ValidTriple d n`, the data
  `(v, Q, (A, J))` where `v` is the subword of nonzero letters, `Q` the set of positions of letters
  `≥ 2` of `v` immediately preceded by `0`, and `A, J ⊆ {1, …, n-1}` with `|A| = |J| + |Q|` and
  `|A ∩ [1, s]| ≤ |J ∩ [1, s]| + q(s + 1)` for `s < n`. Here `a ∈ A` iff the `a`-th `0` is followed by
  a nonzero letter and `a ∈ J` iff the `(a+1)`-th `1` is preceded by `0`.
* `phi`: the involution `(A, J) ↦ ([1, n-1] \ J, [1, n-1] \ A)`, with `phi_involutive`,
  `phi_preserves_v_Q`, `phi_swaps_11_12` (`count12 (phi w) = count11 w + 1`,
  `count11 (phi w) + 1 = count12 w`) and `phi_peaks` (`peaks (phi w) = n + 1 - count12 w`).
* `inagaki_open_problem_6_1_bijection`, `inagaki_open_problem_6_1_card`: for `d = 3`,
  `Duck(n, i) ≃ {paths with i + 1 peaks}`.
* `narayana_symmetry_d2`: for `d = 2`, peaks `ℓ ↔ n + 1 - ℓ` on Dyck words.
-/

namespace InagakiDuckWords

open Finset

/-! ## Ballot words and statistics -/

/-- `w` is a `d`-dimensional balanced ballot word of size `n`: length `d * n`, every letter used
`n` times, and every prefix `w.take m` (`m ≤ w.length`; longer prefixes equal `w`) satisfies
`#a ≥ #(a+1)` for all consecutive letters. -/
def IsBallotWord (d n : ℕ) (w : List (Fin d)) : Prop :=
  w.length = d * n ∧ (∀ a : Fin d, w.count a = n) ∧
    ∀ m ≤ w.length, ∀ a b : Fin d, b.val = a.val + 1 → (w.take m).count b ≤ (w.take m).count a

instance instDecidableIsBallotWord (d n : ℕ) : DecidablePred (IsBallotWord d n) := fun w => by
  unfold IsBallotWord; infer_instance

/-- `d`-dimensional Balanced ballot paths with `d * n` steps. -/
abbrev BallotWord (d n : ℕ) := {w : List (Fin d) // IsBallotWord d n w}

instance instFintypeBallotWord (d n : ℕ) : Fintype (BallotWord d n) :=
  Fintype.ofEquiv {x : List.Vector (Fin d) (d * n) // IsBallotWord d n x.1}
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Number of adjacent factors `a b` of a word with `r a b`. -/
def adjCount {d : ℕ} (r : Fin d → Fin d → Prop) [DecidableRel r] : List (Fin d) → ℕ
  | a :: b :: w => (if r a b then 1 else 0) + adjCount r (b :: w)
  | _ => 0

/-- Number of factors `0 0` (in the paper's letters, `1 1`). -/
def count11 {d : ℕ} (w : List (Fin d)) : ℕ := adjCount (fun a b => a.val = 0 ∧ b.val = 0) w

/-- Number of factors `0 1` (in the paper's letters, `1 2`; Axelrod-Freed's `XY`). -/
def count12 {d : ℕ} (w : List (Fin d)) : ℕ := adjCount (fun a b => a.val = 0 ∧ b.val = 1) w

/-- Number of maximal runs of the letter `0`; each run is counted at its last letter. -/
def peaks {d : ℕ} : List (Fin d) → ℕ
  | [] => 0
  | a :: w => (if a.val = 0 ∧ w.head?.map Fin.val ≠ some 0 then 1 else 0) + peaks w

/-- The paper's peak count (Def. 6.1): an up-step `0` directly followed by a down-step. -/
def upDownPeaks {d : ℕ} (w : List (Fin d)) : ℕ := adjCount (fun a b => a.val = 0 ∧ b.val ≠ 0) w

/-- Occurrences of `1` whose immediately preceding letter (if any) is not `0`; the argument is the
letter before the list. -/
def onesNotAfterZero {d : ℕ} : Option (Fin d) → List (Fin d) → ℕ
  | _, [] => 0
  | p, a :: w => (if a.val = 1 ∧ p.map Fin.val ≠ some 0 then 1 else 0) + onesNotAfterZero (some a) w

/-- Axelrod-Freed's Duck parameter: the number of `Y`s (letter `1`) not immediately preceded by an
`X` (letter `0`). The `(n, i)`-Duck words are the `d = 3` ballot words with `duckParam w = i`. -/
def duckParam {d : ℕ} (w : List (Fin d)) : ℕ := onesNotAfterZero none w

/-- The word does not end with the letter `0`. -/
def NotEndZero {d : ℕ} (w : List (Fin d)) : Prop := ∀ l z, w = l ++ [z] → z.val ≠ 0

section Stats

variable {d : ℕ}

lemma adjCount_cons_cons (r : Fin d → Fin d → Prop) [DecidableRel r] (a b : Fin d) (w : List (Fin d)) :
    adjCount r (a :: b :: w) = (if r a b then 1 else 0) + adjCount r (b :: w) := rfl

lemma adjCount_cons_of_not (r : Fin d → Fin d → Prop) [DecidableRel r] (a : Fin d) (w : List (Fin d))
    (h : ∀ b, ¬ r a b) : adjCount r (a :: w) = adjCount r w := by
  cases w with
  | nil => rfl
  | cons b w => rw [adjCount_cons_cons, if_neg (h b), Nat.zero_add]

lemma peaks_cons (a : Fin d) (w : List (Fin d)) :
    peaks (a :: w) = (if a.val = 0 ∧ w.head?.map Fin.val ≠ some 0 then 1 else 0) + peaks w := rfl

lemma onesNotAfterZero_cons (p : Option (Fin d)) (a : Fin d) (w : List (Fin d)) :
    onesNotAfterZero p (a :: w) =
      (if a.val = 1 ∧ p.map Fin.val ≠ some 0 then 1 else 0) + onesNotAfterZero (some a) w := rfl

/-- Every `0` ends a run or is followed by `0`. -/
theorem peaks_add_count11 (w : List (Fin d)) :
    peaks w + count11 w = w.countP (fun a => a.val = 0) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => by_cases ha : a.val = 0 <;> simp [peaks, count11, adjCount, ha]
    | cons b w =>
      unfold count11 at ih ⊢
      rw [peaks_cons, adjCount_cons_cons, List.countP_cons, ← ih]
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [ha, hb] <;> omega

lemma onesNotAfterZero_add (a : Fin d) (w : List (Fin d)) :
    onesNotAfterZero (some a) w + count12 (a :: w) = w.countP (fun b => b.val = 1) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    have h := ih b
    unfold count12 at h ⊢
    rw [onesNotAfterZero_cons, adjCount_cons_cons, List.countP_cons, ← h]
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 1 <;> simp [ha, hb] <;> omega

/-- Every `1` is either preceded by `0` or counted by `duckParam`. -/
theorem duckParam_add_count12 (w : List (Fin d)) :
    duckParam w + count12 w = w.countP (fun a => a.val = 1) := by
  cases w with
  | nil => rfl
  | cons a w =>
    have h := onesNotAfterZero_add a w
    unfold duckParam
    rw [onesNotAfterZero_cons, List.countP_cons]
    by_cases ha : a.val = 1 <;> simp [ha] <;> omega

/-- For words not ending in `0`, maximal `0`-runs are exactly the paper's peaks. -/
theorem peaks_eq_upDownPeaks (w : List (Fin d)) (h : NotEndZero w) : peaks w = upDownPeaks w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil =>
      have := h [] a rfl
      simp [peaks, upDownPeaks, adjCount, this]
    | cons b w =>
      have h' : NotEndZero (b :: w) := fun l z hl => h (a :: l) z (by rw [hl, List.cons_append])
      rw [peaks_cons, ih h']
      unfold upDownPeaks
      rw [adjCount_cons_cons]
      simp

end Stats

/-! ## Words as a skeleton with gaps -/

section Build

variable {d : ℕ}

/-- `build v g` inserts `g t` letters `0` immediately before the `t`-th letter of `v`. -/
def build : List (Fin d) → (ℕ → ℕ) → List (Fin d)
  | [], _ => []
  | a :: v, g => List.replicate (g 0) ⟨0, a.pos⟩ ++ a :: build v (fun t => g (t + 1))

/-- `gapsOf w t` is the number of `0`s immediately before the `t`-th nonzero letter of `w`. -/
def gapsOf : List (Fin d) → ℕ → ℕ
  | [] => fun _ => 0
  | a :: w => if a.val = 0 then (fun t => gapsOf w t + if t = 0 then 1 else 0)
      else (fun t => if t = 0 then 0 else gapsOf w (t - 1))

/-- The subword of nonzero letters. -/
def nzSub (w : List (Fin d)) : List (Fin d) := w.filter (fun a => a.val ≠ 0)

/-- `gsum g k = g 0 + ⋯ + g (k - 1)`. -/
def gsum (g : ℕ → ℕ) (k : ℕ) : ℕ := ∑ t ∈ range k, g t

/-- Number of letters `1` among the first `k` letters. -/
def yCount (v : List (Fin d)) (k : ℕ) : ℕ := (v.take k).countP (fun a => a.val = 1)

lemma gsum_zero (g : ℕ → ℕ) : gsum g 0 = 0 := by simp [gsum]

lemma gsum_succ (g : ℕ → ℕ) (k : ℕ) : gsum g (k + 1) = gsum g k + g k := by
  simp [gsum, Finset.sum_range_succ]

lemma gsum_succ' (g : ℕ → ℕ) (k : ℕ) : gsum g (k + 1) = g 0 + gsum (fun t => g (t + 1)) k := by
  unfold gsum
  rw [Finset.sum_range_succ', Nat.add_comm]

lemma gsum_mono (g : ℕ → ℕ) {k k' : ℕ} (h : k ≤ k') : gsum g k ≤ gsum g k' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma yCount_zero (v : List (Fin d)) : yCount v 0 = 0 := by simp [yCount]

lemma yCount_succ_cons (a : Fin d) (v : List (Fin d)) (k : ℕ) :
    yCount (a :: v) (k + 1) = (if a.val = 1 then 1 else 0) + yCount v k := by
  unfold yCount
  rw [List.take_succ_cons, List.countP_cons]
  simp only [decide_eq_true_eq]
  omega

lemma build_cons (a : Fin d) (v : List (Fin d)) (g : ℕ → ℕ) :
    build (a :: v) g = List.replicate (g 0) ⟨0, a.pos⟩ ++ a :: build v (fun t => g (t + 1)) := rfl

lemma gapsOf_cons_zero (a : Fin d) (w : List (Fin d)) (ha : a.val = 0) (t : ℕ) :
    gapsOf (a :: w) t = gapsOf w t + if t = 0 then 1 else 0 := by
  simp [gapsOf, ha]

lemma gapsOf_cons_ne (a : Fin d) (w : List (Fin d)) (ha : a.val ≠ 0) (t : ℕ) :
    gapsOf (a :: w) t = if t = 0 then 0 else gapsOf w (t - 1) := by
  simp [gapsOf, ha]

lemma build_bump (b : Fin d) (v : List (Fin d)) (g : ℕ → ℕ) :
    build (b :: v) (fun t => g t + if t = 0 then 1 else 0) = ⟨0, b.pos⟩ :: build (b :: v) g := by
  simp [build_cons, List.replicate_succ]

theorem build_gapsOf (w : List (Fin d)) (h : NotEndZero w) : build (nzSub w) (gapsOf w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw : NotEndZero w := fun l z hl => h (a :: l) z (by rw [hl, List.cons_append])
    have e := ih hw
    by_cases ha : a.val = 0
    · have hf : nzSub (a :: w) = nzSub w := by simp [nzSub, ha]
      have hg : gapsOf (a :: w) = fun t => gapsOf w t + if t = 0 then 1 else 0 :=
        funext (gapsOf_cons_zero a w ha)
      rw [hf, hg]
      cases hv : nzSub w with
      | nil =>
        rw [hv] at e
        have hw0 : w = [] := e.symm
        subst hw0
        exact absurd ha (h [] a rfl)
      | cons b v =>
        rw [hv] at e
        rw [build_bump, e]
        congr 1
        exact Fin.ext ha.symm
    · have hf : nzSub (a :: w) = a :: nzSub w := by simp [nzSub, ha]
      have hg : gapsOf (a :: w) = fun t => if t = 0 then 0 else gapsOf w (t - 1) :=
        funext (gapsOf_cons_ne a w ha)
      rw [hf, hg, build_cons]
      simpa using e

theorem filter_build (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) :
    ∀ g, nzSub (build v g) = v := by
  induction v with
  | nil => intro g; rfl
  | cons a v ih =>
    intro g
    have ha := hv a (by simp)
    have e := ih (fun b hb => hv b (by simp [hb])) (fun t => g (t + 1))
    unfold nzSub at e ⊢
    rw [build_cons, List.filter_append, List.filter_cons, e]
    simp [ha]

lemma gapsOf_replicate (z : Fin d) (hz : z.val = 0) (l : List (Fin d)) (k t : ℕ) :
    gapsOf (List.replicate k z ++ l) t = gapsOf l t + if t = 0 then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, gapsOf_cons_zero z _ hz, ih]
    split_ifs <;> omega

theorem gapsOf_build (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) :
    ∀ (g : ℕ → ℕ) (t : ℕ), gapsOf (build v g) t = if t < v.length then g t else 0 := by
  induction v with
  | nil => intro g t; simp [build, gapsOf]
  | cons a v ih =>
    intro g t
    have hv' : ∀ b ∈ v, b.val ≠ 0 := fun b hb => hv b (by simp [hb])
    rw [build_cons, gapsOf_replicate ⟨0, a.pos⟩ rfl, gapsOf_cons_ne a _ (hv a (by simp))]
    cases t with
    | zero => simp
    | succ t => simp [ih hv']

lemma length_build (v : List (Fin d)) : ∀ g, (build v g).length = v.length + gsum g v.length := by
  induction v with
  | nil => intro g; simp [build, gsum]
  | cons a v ih =>
    intro g
    rw [build_cons, List.length_append, List.length_replicate, List.length_cons, ih,
      List.length_cons, gsum_succ']
    omega

lemma countP_zero_build (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) :
    ∀ g, (build v g).countP (fun a => a.val = 0) = gsum g v.length := by
  induction v with
  | nil => intro g; simp [build, gsum]
  | cons a v ih =>
    intro g
    rw [build_cons, List.countP_append, List.countP_replicate, List.countP_cons,
      ih (fun b hb => hv b (by simp [hb])), List.length_cons, gsum_succ']
    simp [hv a (by simp)]

lemma countP_build_of_ne (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) (c : ℕ) (hc : c ≠ 0) :
    ∀ g, (build v g).countP (fun a => a.val = c) = v.countP (fun a => a.val = c) := by
  induction v with
  | nil => intro g; rfl
  | cons a v ih =>
    intro g
    rw [build_cons, List.countP_append, List.countP_replicate, List.countP_cons,
      ih (fun b hb => hv b (by simp [hb])), List.countP_cons]
    have : ¬ (0 = c) := fun h => hc h.symm
    simp [this]

lemma peaks_rep (z a : Fin d) (hz : z.val = 0) (ha : a.val ≠ 0) (rest : List (Fin d)) (k : ℕ) :
    peaks (List.replicate k z ++ a :: rest) = (if 0 < k then 1 else 0) + peaks rest := by
  induction k with
  | zero => simp [peaks_cons, ha]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, peaks_cons, ih]
    cases k with
    | zero => simp [hz, ha]
    | succ k => simp [hz, List.replicate_succ]

lemma count12_rep (z a : Fin d) (hz : z.val = 0) (ha : a.val ≠ 0) (rest : List (Fin d)) (k : ℕ) :
    count12 (List.replicate k z ++ a :: rest) = (if 0 < k ∧ a.val = 1 then 1 else 0) + count12 rest := by
  unfold count12
  induction k with
  | zero =>
    rw [List.replicate_zero, List.nil_append, adjCount_cons_of_not _ a rest (fun b h => ha h.1)]
    simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases k with
    | zero =>
      rw [List.replicate_zero, List.nil_append, adjCount_cons_cons,
        adjCount_cons_of_not _ a rest (fun b h => ha h.1)]
      simp [hz]
    | succ k =>
      rw [List.replicate_succ, List.cons_append, adjCount_cons_cons]
      rw [List.replicate_succ, List.cons_append] at ih
      rw [ih]
      simp [hz]

theorem peaks_build (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) :
    ∀ g, peaks (build v g) = ∑ t ∈ range v.length, if 0 < g t then 1 else 0 := by
  induction v with
  | nil => intro g; simp [build, peaks]
  | cons a v ih =>
    intro g
    rw [build_cons, peaks_rep ⟨0, a.pos⟩ a rfl (hv a (by simp)), ih (fun b hb => hv b (by simp [hb])),
      List.length_cons, Finset.sum_range_succ']
    omega

theorem count12_build (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) :
    ∀ g, count12 (build v g) =
      ∑ t ∈ range v.length, if 0 < g t ∧ v[t]?.map Fin.val = some 1 then 1 else 0 := by
  induction v with
  | nil => intro g; simp [build, count12, adjCount]
  | cons a v ih =>
    intro g
    rw [build_cons, count12_rep ⟨0, a.pos⟩ a rfl (hv a (by simp)),
      ih (fun b hb => hv b (by simp [hb])), List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
    omega

end Build

/-! ## Prefix conditions -/

section Prefix

variable {d : ℕ}

/-- Shifted `0`/`1` prefix dominance: `y + #1 ≤ x + #0` on every prefix. -/
def DomOff (x y : ℕ) (l : List (Fin d)) : Prop :=
  ∀ m, y + (l.take m).countP (fun a => a.val = 1) ≤ x + (l.take m).countP (fun a => a.val = 0)

lemma domOff_cons (x y : ℕ) (c : Fin d) (l : List (Fin d)) :
    DomOff x y (c :: l) ↔
      y ≤ x ∧ DomOff (x + if c.val = 0 then 1 else 0) (y + if c.val = 1 then 1 else 0) l := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun m => ?_⟩
    have := h (m + 1)
    rw [List.take_succ_cons, List.countP_cons, List.countP_cons] at this
    simp only [decide_eq_true_eq] at this
    split_ifs at this ⊢ <;> omega
  · rintro ⟨h0, h⟩ m
    cases m with
    | zero => simpa using h0
    | succ m =>
      have := h m
      rw [List.take_succ_cons, List.countP_cons, List.countP_cons]
      simp only [decide_eq_true_eq]
      split_ifs at this ⊢ <;> omega

lemma domOff_rep (z : Fin d) (hz : z.val = 0) (l : List (Fin d)) (k : ℕ) :
    ∀ x y, DomOff x y (List.replicate k z ++ l) ↔ y ≤ x ∧ DomOff (x + k) y l := by
  induction k with
  | zero =>
    intro x y
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
    exact ⟨fun h => ⟨by simpa using h 0, h⟩, fun h => h.2⟩
  | succ k ih =>
    intro x y
    rw [List.replicate_succ, List.cons_append, domOff_cons, ih]
    have h1 : (if z.val = 0 then 1 else 0) = 1 := if_pos hz
    have h2 : (if z.val = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [h1, h2, Nat.add_zero, show x + 1 + k = x + (k + 1) by omega]
    constructor
    · rintro ⟨h, -, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by omega, h'⟩

theorem domOff_build (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0) :
    ∀ g x y, DomOff x y (build v g) ↔ ∀ k ≤ v.length, y + yCount v k ≤ x + gsum g k := by
  induction v with
  | nil =>
    intro g x y
    show DomOff x y [] ↔ _
    constructor
    · intro h k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simpa [yCount, gsum] using h 0
    · intro h m
      have := h 0 (le_refl _)
      simpa [yCount, gsum] using this
  | cons a v ih =>
    intro g x y
    have ha := hv a (by simp)
    rw [build_cons, domOff_rep ⟨0, a.pos⟩ rfl, domOff_cons, ih (fun b hb => hv b (by simp [hb]))]
    have h0 : (if a.val = 0 then 1 else 0) = 0 := if_neg ha
    rw [h0, Nat.add_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩ k hk
      cases k with
      | zero => simpa [yCount, gsum] using h1
      | succ k =>
        have := h3 k (by simpa using hk)
        rw [yCount_succ_cons, gsum_succ']
        split_ifs at this ⊢ <;> omega
    · intro h
      refine ⟨by simpa [yCount, gsum] using h 0 (by simp), ?_, fun k hk => ?_⟩
      · have := h (0 + 1) (by simp)
        rw [yCount_succ_cons, gsum_succ', yCount_zero, gsum_zero] at this
        split_ifs at this <;> omega
      · have := h (k + 1) (by simpa using hk)
        rw [yCount_succ_cons, gsum_succ'] at this
        split_ifs at this ⊢ <;> omega

lemma take_filter_exists (p : Fin d → Bool) :
    ∀ (l : List (Fin d)) (m : ℕ), ∃ m', (l.filter p).take m = (l.take m').filter p
  | [], _ => ⟨0, by simp⟩
  | _ :: _, 0 => ⟨0, by simp⟩
  | x :: l, m + 1 => by
    by_cases hx : p x
    · obtain ⟨m', h⟩ := take_filter_exists p l m
      exact ⟨m' + 1, by simp [hx, h]⟩
    · obtain ⟨m', h⟩ := take_filter_exists p l (m + 1)
      exact ⟨m' + 1, by simp [hx, h]⟩

lemma dom_filter_iff (p : Fin d → Bool) (a b : Fin d) (ha : p a = true) (hb : p b = true)
    (l : List (Fin d)) :
    (∀ m, (l.take m).count b ≤ (l.take m).count a) ↔
      ∀ m, ((l.filter p).take m).count b ≤ ((l.filter p).take m).count a := by
  constructor
  · intro h m
    obtain ⟨m', e⟩ := take_filter_exists p l m
    rw [e, List.count_filter hb, List.count_filter ha]
    exact h m'
  · intro h m
    have hpre := List.IsPrefix.filter p (List.take_prefix m l)
    rw [List.prefix_iff_eq_take] at hpre
    have := h ((l.take m).filter p).length
    rw [← hpre, List.count_filter hb, List.count_filter ha] at this
    exact this

lemma forall_le_length_iff (l : List (Fin d)) (P : List (Fin d) → Prop) :
    (∀ m ≤ l.length, P (l.take m)) ↔ ∀ m, P (l.take m) := by
  constructor
  · intro h m
    by_cases hm : m ≤ l.length
    · exact h m hm
    · rw [List.take_of_length_le (by omega)]
      simpa using h l.length le_rfl
  · intro h m _
    exact h m

lemma count_eq_countP_val (c : Fin d) (l : List (Fin d)) :
    l.count c = l.countP (fun a => a.val = c.val) := by
  rw [List.count_eq_countP]
  apply List.countP_congr
  intro x _
  simp [Fin.ext_iff]

lemma dom01_iff (z o : Fin d) (hz : z.val = 0) (ho : o.val = 1) (l : List (Fin d)) :
    (∀ m, (l.take m).count o ≤ (l.take m).count z) ↔ DomOff 0 0 l := by
  unfold DomOff
  simp only [count_eq_countP_val, hz, ho, Nat.zero_add]

/-- The nonzero subword `v` of a ballot word: no zeros, length `(d - 1) * n`, each nonzero letter
`n` times, and prefix dominance between consecutive nonzero letters. -/
def IsSkeleton (d n : ℕ) (v : List (Fin d)) : Prop :=
  (∀ a ∈ v, a.val ≠ 0) ∧ v.length = (d - 1) * n ∧ (∀ a : Fin d, a.val ≠ 0 → v.count a = n) ∧
    ∀ a b : Fin d, 1 ≤ a.val → b.val = a.val + 1 → ∀ m, (v.take m).count b ≤ (v.take m).count a

theorem ballot_build_iff (hd : 2 ≤ d) (n : ℕ) (v : List (Fin d)) (hv : ∀ a ∈ v, a.val ≠ 0)
    (g : ℕ → ℕ) :
    IsBallotWord d n (build v g) ↔
      IsSkeleton d n v ∧ gsum g v.length = n ∧ ∀ k ≤ v.length, yCount v k ≤ gsum g k := by
  have hc0 : ∀ c : Fin d, c.val = 0 → (build v g).count c = gsum g v.length := by
    intro c hc
    rw [count_eq_countP_val, hc, countP_zero_build v hv g]
  have hc : ∀ c : Fin d, c.val ≠ 0 → (build v g).count c = v.count c := by
    intro c hc
    rw [count_eq_countP_val, count_eq_countP_val, countP_build_of_ne v hv c.val hc g]
  have hf := filter_build v hv g
  have hpa : ∀ a : Fin d, 1 ≤ a.val → (fun c : Fin d => decide (c.val ≠ 0)) a = true := by
    intro a ha
    simp only [ne_eq, decide_eq_true_eq]
    omega
  constructor
  · rintro ⟨hl, hcnt, hpre⟩
    have hpre' := (forall_le_length_iff (build v g)
      (fun u => ∀ a b : Fin d, b.val = a.val + 1 → u.count b ≤ u.count a)).1 hpre
    have hsum : gsum g v.length = n := by
      rw [← hc0 ⟨0, by omega⟩ rfl]
      exact hcnt _
    refine ⟨⟨hv, ?_, ?_, ?_⟩, hsum, ?_⟩
    · rw [length_build, hsum] at hl
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    · intro a ha
      rw [← hc a ha]
      exact hcnt a
    · intro a b ha hab m
      have h1 : ∀ m, ((build v g).take m).count b ≤ ((build v g).take m).count a :=
        fun m => hpre' m a b hab
      have h2 := (dom_filter_iff (fun c : Fin d => decide (c.val ≠ 0)) a b (hpa a ha)
        (hpa b (by omega)) (build v g)).1 h1
      have hf' : (build v g).filter (fun c : Fin d => decide (c.val ≠ 0)) = v := hf
      rw [hf'] at h2
      exact h2 m
    · have h01 := (dom01_iff (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ rfl rfl (build v g)).1
        (fun m => hpre' m _ _ rfl)
      have := (domOff_build v hv g 0 0).1 h01
      intro k hk
      have := this k hk
      omega
  · rintro ⟨⟨-, hlen, hcv, hdom⟩, hsum, hbal⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [length_build, hsum, hlen]
      have h1 : 1 ≤ d := by omega
      calc (d - 1) * n + n = (d - 1 + 1) * n := by rw [Nat.succ_mul]
        _ = d * n := by rw [Nat.sub_add_cancel h1]
    · intro a
      by_cases ha : a.val = 0
      · rw [hc0 a ha, hsum]
      · rw [hc a ha, hcv a ha]
    · refine (forall_le_length_iff (build v g)
        (fun u => ∀ a b : Fin d, b.val = a.val + 1 → u.count b ≤ u.count a)).2 ?_
      intro m a b hab
      by_cases ha : a.val = 0
      · have hb : b.val = 1 := by omega
        have h01 : DomOff 0 0 (build v g) :=
          (domOff_build v hv g 0 0).2 (fun k hk => by simpa using hbal k hk)
        exact (dom01_iff a b ha hb (build v g)).2 h01 m
      · have h1 : ∀ m, (v.take m).count b ≤ (v.take m).count a := hdom a b (by omega) hab
        have hf' : (build v g).filter (fun c : Fin d => decide (c.val ≠ 0)) = v := hf
        have h2 : ∀ m, (((build v g).filter (fun c : Fin d => decide (c.val ≠ 0))).take m).count b ≤
            (((build v g).filter (fun c : Fin d => decide (c.val ≠ 0))).take m).count a := by
          rw [hf']
          exact h1
        exact (dom_filter_iff (fun c : Fin d => decide (c.val ≠ 0)) a b (hpa a (by omega))
          (hpa b (by omega)) (build v g)).2 h2 m

theorem notEndZero_of_ballot (hd : 2 ≤ d) {n : ℕ} {w : List (Fin d)}
    (h : IsBallotWord d n w) : NotEndZero w := by
  intro l z hw hz
  have hpre := h.2.2 l.length (by rw [hw]; simp) z ⟨1, by omega⟩ (by simp [hz])
  rw [hw, List.take_left' rfl] at hpre
  have c1 := h.2.1 ⟨1, by omega⟩
  have c0 := h.2.1 z
  rw [hw, List.count_append] at c1 c0
  have e1 : ([z] : List (Fin d)).count (⟨1, by omega⟩ : Fin d) = 0 :=
    List.count_eq_zero.2 (by simp only [List.mem_singleton, Fin.ext_iff]; omega)
  have e0 : ([z] : List (Fin d)).count z = 1 := List.count_singleton_self
  omega

end Prefix

/-! ## Counting core -/

section Core

/-- `cnt S k` is the number of elements of `S` below `k`. -/
def cnt (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (· < k)).card

lemma cnt_zero (S : Finset ℕ) : cnt S 0 = 0 := by simp [cnt]

lemma cnt_succ (S : Finset ℕ) (k : ℕ) : cnt S (k + 1) = cnt S k + if k ∈ S then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (s := S.filter (· < k)) (a := k) (by simp)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxk⟩
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hxk with hlt | heq
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl heq
    · rintro (rfl | ⟨hx, hxk⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨hx, by omega⟩
  · rw [Nat.add_zero]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxk⟩
      refine ⟨hx, ?_⟩
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hxk with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ hx) h
    · rintro ⟨hx, hxk⟩
      exact ⟨hx, by omega⟩

lemma cnt_mono (S : Finset ℕ) {k k' : ℕ} (h : k ≤ k') : cnt S k ≤ cnt S k' := by
  unfold cnt
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma cnt_le_card (S : Finset ℕ) (k : ℕ) : cnt S k ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma cnt_lt_card (S : Finset ℕ) {b : ℕ} (hb : b ∈ S) : cnt S b < S.card := by
  have h1 := cnt_succ S b
  rw [if_pos hb] at h1
  have h2 := cnt_le_card S (b + 1)
  omega

lemma cnt_eq_card (S : Finset ℕ) {k : ℕ} (h : ∀ x ∈ S, x < k) : cnt S k = S.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem h]

lemma rank_le (S : Finset ℕ) {b : ℕ} (hb : b ∈ S) (a : ℕ) : cnt S a ≤ cnt S b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    have h1 := cnt_mono S (show b + 1 ≤ a by omega)
    rw [cnt_succ, if_pos hb] at h1
    omega
  · exact cnt_mono S

lemma rank_injOn (S : Finset ℕ) : Set.InjOn (cnt S) S := by
  intro a ha b hb h
  have h1 := (rank_le S (Finset.mem_coe.1 hb) a).1 (le_of_eq h)
  have h2 := (rank_le S (Finset.mem_coe.1 ha) b).1 (le_of_eq h.symm)
  omega

lemma rank_surj (S : Finset ℕ) {r : ℕ} (hr : r < S.card) : ∃ b ∈ S, cnt S b = r := by
  have hsub : S.image (cnt S) ⊆ range S.card := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact Finset.mem_range.2 (cnt_lt_card S hb)
  have heq : S.image (cnt S) = range S.card :=
    Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (by rw [Finset.card_range, Finset.card_image_of_injOn (rank_injOn S)]))
  have : r ∈ S.image (cnt S) := by
    rw [heq]
    exact Finset.mem_range.2 hr
  rw [Finset.mem_image] at this
  exact this

/-- `cfun n B r = #{a ∈ [1, n] : #{b ∈ B : b < a} < r}`; for `1 ≤ r ≤ |B|` it is the `r`-th smallest
element of `B`. -/
def cfun (n : ℕ) (B : Finset ℕ) (r : ℕ) : ℕ := ((Icc 1 n).filter (fun a => cnt B a < r)).card

lemma cfun_zero (n : ℕ) (B : Finset ℕ) : cfun n B 0 = 0 := by simp [cfun]

lemma cfun_le (n : ℕ) (B : Finset ℕ) (r : ℕ) : cfun n B r ≤ n := by
  have := Finset.card_le_card (Finset.filter_subset (fun a => cnt B a < r) (Icc 1 n))
  simpa [cfun] using this

lemma cfun_mono (n : ℕ) (B : Finset ℕ) {r r' : ℕ} (h : r ≤ r') : cfun n B r ≤ cfun n B r' := by
  unfold cfun
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, by omega⟩

lemma cfun_rank (n : ℕ) {B : Finset ℕ} (hB : B ⊆ Icc 1 n) {b : ℕ} (hb : b ∈ B) :
    cfun n B (cnt B b + 1) = b := by
  have hb' := Finset.mem_Icc.1 (hB hb)
  have : (Icc 1 n).filter (fun a => cnt B a < cnt B b + 1) = Icc 1 b := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.lt_add_one_iff, rank_le B hb]
    omega
  unfold cfun
  rw [this, Nat.card_Icc]
  omega

lemma cfun_char (n : ℕ) {B : Finset ℕ} (hB : B ⊆ Icc 1 n) {r : ℕ} (hr : r ≤ B.card) {a : ℕ}
    (ha : 1 ≤ a) : a ≤ cfun n B r ↔ cnt B a < r := by
  cases r with
  | zero =>
    rw [cfun_zero]
    omega
  | succ r =>
    obtain ⟨b, hb, hbr⟩ := rank_surj B (show r < B.card by omega)
    rw [← hbr, cfun_rank n hB hb, Nat.lt_add_one_iff, rank_le B hb]

lemma cfun_card (n : ℕ) {B : Finset ℕ} (hB : B ⊆ Icc 1 n) (hnB : n ∈ B) : cfun n B B.card = n := by
  have h1 : 1 ≤ n := (Finset.mem_Icc.1 (hB hnB)).1
  apply le_antisymm (cfun_le n B _)
  exact (cfun_char n hB le_rfl h1).2 (cnt_lt_card B hnB)

lemma cfun_strict (n : ℕ) {B : Finset ℕ} (hB : B ⊆ Icc 1 n) {r : ℕ} (hr : r < B.card) :
    cfun n B r < cfun n B (r + 1) := by
  obtain ⟨b, hb, hbr⟩ := rank_surj B hr
  have hb1 := (Finset.mem_Icc.1 (hB hb)).1
  have h1 := (cfun_char n hB (show r + 1 ≤ B.card by omega) hb1).2 (by omega)
  have h2 : ¬ b ≤ cfun n B r := fun h => by
    have := (cfun_char n hB hr.le hb1).1 h
    omega
  omega

lemma cfun_mem (n : ℕ) {B : Finset ℕ} (hB : B ⊆ Icc 1 n) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ B.card) :
    cfun n B r ∈ B := by
  obtain ⟨b, hb, hbr⟩ := rank_surj B (show r - 1 < B.card by omega)
  have := cfun_rank n hB hb
  rw [hbr, Nat.sub_add_cancel h1] at this
  rw [this]
  exact hb

/-! ### Gap functions from corner sets -/

/-- Cumulative count of `0`s decoded from the corner sets `T` (positions) and `B` (heights). -/
def Gd (n : ℕ) (T B : Finset ℕ) (k : ℕ) : ℕ := cfun n B (cnt T k)

/-- Decoded gap function. -/
def gd (n : ℕ) (T B : Finset ℕ) (t : ℕ) : ℕ := Gd n T B (t + 1) - Gd n T B t

lemma Gd_mono (n : ℕ) (T B : Finset ℕ) {k k' : ℕ} (h : k ≤ k') : Gd n T B k ≤ Gd n T B k' :=
  cfun_mono n B (cnt_mono T h)

lemma gsum_gd (n : ℕ) (T B : Finset ℕ) (k : ℕ) : gsum (gd n T B) k = Gd n T B k := by
  induction k with
  | zero => simp [gsum, Gd, cnt_zero, cfun_zero]
  | succ k ih =>
    rw [gsum_succ, ih]
    unfold gd
    have := Gd_mono n T B (Nat.le_add_right k 1)
    omega

lemma gd_pos_iff (n : ℕ) {T B : Finset ℕ} (hB : B ⊆ Icc 1 n) (hTB : T.card = B.card) (t : ℕ) :
    0 < gd n T B t ↔ t ∈ T := by
  unfold gd Gd
  rw [cnt_succ]
  by_cases ht : t ∈ T
  · rw [if_pos ht]
    have := cfun_strict n hB (show cnt T t < B.card by have := cnt_lt_card T ht; omega)
    simp only [ht, iff_true]
    omega
  · rw [if_neg ht, Nat.add_zero, Nat.sub_self]
    simp [ht]

lemma gd_eq_zero (n N : ℕ) {T B : Finset ℕ} (hT : T ⊆ range N) (hB : B ⊆ Icc 1 n)
    (hTB : T.card = B.card) {t : ℕ} (ht : N ≤ t) : gd n T B t = 0 := by
  have hnot : t ∉ T := fun h => by
    have := Finset.mem_range.1 (hT h)
    omega
  have : ¬ 0 < gd n T B t := fun h => hnot ((gd_pos_iff n hB hTB t).1 h)
  omega

lemma Gd_top (n N : ℕ) {T B : Finset ℕ} (hT : T ⊆ range N) (hB : B ⊆ Icc 1 n) (hnB : n ∈ B)
    (hTB : T.card = B.card) : Gd n T B N = n := by
  unfold Gd
  rw [cnt_eq_card T (fun x hx => Finset.mem_range.1 (hT hx)), hTB, cfun_card n hB hnB]

lemma Tg_gd (n N : ℕ) {T B : Finset ℕ} (hT : T ⊆ range N) (hB : B ⊆ Icc 1 n)
    (hTB : T.card = B.card) : (range N).filter (fun t => 0 < gd n T B t) = T := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, gd_pos_iff n hB hTB]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Finset.mem_range.1 (hT h), h⟩

lemma Bg_gd (n N : ℕ) {T B : Finset ℕ} (hT : T ⊆ range N) (hB : B ⊆ Icc 1 n) (hTB : T.card = B.card) :
    ((range N).filter (fun t => 0 < gd n T B t)).image (fun t => gsum (gd n T B) (t + 1)) = B := by
  rw [Tg_gd n N hT hB hTB]
  simp only [gsum_gd]
  have hinj : Set.InjOn (fun t => Gd n T B (t + 1)) T := by
    intro t ht t' ht' h
    have h' : Gd n T B (t + 1) = Gd n T B (t' + 1) := h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := Gd_mono n T B (show t + 1 ≤ t' by omega)
      have h2 := (gd_pos_iff n hB hTB t').2 (Finset.mem_coe.1 ht')
      unfold gd at h2
      omega
    · have h1 := Gd_mono n T B (show t' + 1 ≤ t by omega)
      have h2 := (gd_pos_iff n hB hTB t).2 (Finset.mem_coe.1 ht)
      unfold gd at h2
      omega
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    apply cfun_mem n hB
    · have := cnt_succ T t
      rw [if_pos ht] at this
      omega
    · rw [← hTB]
      exact cnt_le_card T _
  · exact le_of_eq (by rw [Finset.card_image_of_injOn hinj, hTB])

/-! ### Corner sets from gap functions -/

/-- Positions carrying a nonempty run of `0`s. -/
def Tg (N : ℕ) (g : ℕ → ℕ) : Finset ℕ := (range N).filter (fun t => 0 < g t)

/-- Cumulative numbers of `0`s at the ends of the runs. -/
def Bg (N : ℕ) (g : ℕ → ℕ) : Finset ℕ := (Tg N g).image (fun t => gsum g (t + 1))

lemma gsum_ivt (g : ℕ → ℕ) {x : ℕ} (hx : 0 < x) :
    ∀ k, x ≤ gsum g k → ∃ t < k, gsum g t < x ∧ x ≤ gsum g (t + 1) := by
  intro k
  induction k with
  | zero =>
    intro h
    rw [gsum_zero] at h
    omega
  | succ k ih =>
    intro h
    by_cases hk : x ≤ gsum g k
    · obtain ⟨t, ht, h1, h2⟩ := ih hk
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨k, by omega, by omega, h⟩

lemma mem_Tg {N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) (t : ℕ) : t ∈ Tg N g ↔ 0 < g t := by
  unfold Tg
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra h'
    have := hsupp t (by omega)
    omega

lemma gsum_lt_of_mem {N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) {t : ℕ} (ht : t ∈ Tg N g) :
    gsum g t < gsum g (t + 1) := by
  rw [gsum_succ]
  have := (mem_Tg hsupp t).1 ht
  omega

lemma Bg_injOn {N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) :
    Set.InjOn (fun t => gsum g (t + 1)) (Tg N g) := by
  intro t ht t' ht' h
  have h' : gsum g (t + 1) = gsum g (t' + 1) := h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := gsum_mono g (show t + 1 ≤ t' by omega)
    have := gsum_lt_of_mem hsupp (Finset.mem_coe.1 ht')
    omega
  · have := gsum_mono g (show t' + 1 ≤ t by omega)
    have := gsum_lt_of_mem hsupp (Finset.mem_coe.1 ht)
    omega

lemma Bg_card {N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) : (Bg N g).card = (Tg N g).card :=
  Finset.card_image_of_injOn (Bg_injOn hsupp)

lemma Bg_sub {n N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) (hsum : gsum g N = n) :
    Bg N g ⊆ Icc 1 n := by
  intro x hx
  unfold Bg at hx
  rw [Finset.mem_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have h1 := gsum_lt_of_mem hsupp ht
  have htN : t < N := by
    unfold Tg at ht
    exact Finset.mem_range.1 (Finset.mem_filter.1 ht).1
  have h2 := gsum_mono g (show t + 1 ≤ N by omega)
  rw [Finset.mem_Icc]
  omega

lemma n_mem_Bg {n N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) (hsum : gsum g N = n)
    (hn : 1 ≤ n) : n ∈ Bg N g := by
  obtain ⟨t, ht, h1, h2⟩ := gsum_ivt g (show 0 < n by omega) N (le_of_eq hsum.symm)
  have h3 := gsum_mono g (show t + 1 ≤ N by omega)
  unfold Bg
  rw [Finset.mem_image]
  refine ⟨t, ?_, by omega⟩
  rw [mem_Tg hsupp]
  rw [gsum_succ] at h2
  omega

lemma cnt_Bg {N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) (a : ℕ) :
    cnt (Bg N g) a = ((Tg N g).filter (fun t => gsum g (t + 1) < a)).card := by
  unfold cnt Bg
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  exact Set.InjOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) (Bg_injOn hsupp)

lemma eq_of_pos_le_iff {x y : ℕ} (h : ∀ a, 1 ≤ a → (a ≤ x ↔ a ≤ y)) : x = y := by
  rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
  · have := (h y (by omega)).2 le_rfl
    omega
  · exact hxy
  · have := (h x (by omega)).1 le_rfl
    omega

lemma Gd_encode {n N : ℕ} {g : ℕ → ℕ} (hsupp : ∀ t, N ≤ t → g t = 0) (hsum : gsum g N = n)
    (k : ℕ) : Gd n (Tg N g) (Bg N g) k = gsum g k := by
  have hB := Bg_sub hsupp hsum
  apply eq_of_pos_le_iff
  intro a ha
  unfold Gd
  rw [cfun_char n hB (by rw [Bg_card hsupp]; exact cnt_le_card _ _) ha, cnt_Bg hsupp]
  unfold cnt
  constructor
  · intro h
    by_contra hak
    replace hak := Nat.lt_of_not_le hak
    have hsub : (Tg N g).filter (· < k) ⊆ (Tg N g).filter (fun t => gsum g (t + 1) < a) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, lt_of_le_of_lt (gsum_mono g (by omega)) hak⟩
    have := Finset.card_le_card hsub
    omega
  · intro hak
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨t, htk, h1, h2⟩ := gsum_ivt g (by omega) k hak
      refine ⟨t, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_Tg hsupp]
        rw [gsum_succ] at h2
        exact ⟨by omega, htk⟩
      · rw [Finset.mem_filter]
        intro h
        have := h.2
        omega
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      by_contra htk
      replace htk := Nat.lt_of_not_le htk
      have := gsum_mono g (show k ≤ t + 1 by omega)
      have := ht.2
      omega

/-! ### Splitting the corners: `(T, B) ↔ (Q, A, J)` -/

/-- Corner positions rebuilt from `Q` and `J`: `Q`, the first `1`, and the `(j+1)`-th `1` for `j ∈ J`. -/
def Tof (P Q J : Finset ℕ) : Finset ℕ := Q ∪ P.filter (fun t => t = 0 ∨ cnt P t ∈ J)

lemma cnt_ne_zero {P : Finset ℕ} (h0 : 0 ∈ P) {t : ℕ} (ht : t ≠ 0) : cnt P t ≠ 0 := by
  have h1 := cnt_succ P 0
  rw [if_pos h0, cnt_zero] at h1
  have h2 := cnt_mono P (show 0 + 1 ≤ t by omega)
  omega

lemma image_Pfilter {n : ℕ} {P : Finset ℕ} (hPn : P.card = n) (h0 : 0 ∈ P) {J : Finset ℕ}
    (hJ : J ⊆ Icc 1 (n - 1)) : (P.filter (fun t => t = 0 ∨ cnt P t ∈ J)).image (cnt P) = insert 0 J := by
  ext j
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨t, ⟨_, ht⟩, rfl⟩
    rcases ht with rfl | h
    · exact Or.inl (cnt_zero P)
    · exact Or.inr h
  · rintro (rfl | hj)
    · exact ⟨0, ⟨h0, Or.inl rfl⟩, cnt_zero P⟩
    · have hjn := Finset.mem_Icc.1 (hJ hj)
      obtain ⟨t, ht, htj⟩ := rank_surj P (show j < P.card by omega)
      exact ⟨t, ⟨ht, Or.inr (by rw [htj]; exact hj)⟩, htj⟩

lemma card_Pfilter {n : ℕ} {P : Finset ℕ} (hPn : P.card = n) (h0 : 0 ∈ P) {J : Finset ℕ}
    (hJ : J ⊆ Icc 1 (n - 1)) : (P.filter (fun t => t = 0 ∨ cnt P t ∈ J)).card = J.card + 1 := by
  have hinj : Set.InjOn (cnt P) ↑(P.filter (fun t => t = 0 ∨ cnt P t ∈ J)) :=
    Set.InjOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) (rank_injOn P)
  have h1 := Finset.card_image_of_injOn hinj
  rw [image_Pfilter hPn h0 hJ] at h1
  have h2 : 0 ∉ J := fun h => by
    have := Finset.mem_Icc.1 (hJ h)
    omega
  have h3 := Finset.card_insert_of_notMem h2
  omega

lemma card_Tof {n : ℕ} {P Q J : Finset ℕ} (hPn : P.card = n) (h0 : 0 ∈ P) (hQP : ∀ x ∈ Q, x ∉ P)
    (hJ : J ⊆ Icc 1 (n - 1)) : (Tof P Q J).card = Q.card + J.card + 1 := by
  have hdisj : Disjoint Q (P.filter (fun t => t = 0 ∨ cnt P t ∈ J)) := by
    rw [Finset.disjoint_left]
    intro x hxQ hxP
    exact hQP x hxQ (Finset.mem_filter.1 hxP).1
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 := card_Pfilter hPn h0 hJ
  unfold Tof
  omega

lemma Tof_encode {P T : Finset ℕ} (h0 : 0 ∈ P) (h0T : 0 ∈ T) :
    Tof P (T.filter (· ∉ P)) (((T.filter (· ∈ P)).image (cnt P)).erase 0) = T := by
  ext t
  unfold Tof
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro (⟨ht, _⟩ | ⟨htP, rfl | ⟨_, t', ⟨ht'T, ht'P⟩, he⟩⟩)
    · exact ht
    · exact h0T
    · rw [← rank_injOn P ht'P htP he]
      exact ht'T
  · intro ht
    by_cases htP : t ∈ P
    · refine Or.inr ⟨htP, ?_⟩
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · exact Or.inr ⟨cnt_ne_zero h0 ht0, t, ⟨ht, htP⟩, rfl⟩
    · exact Or.inl ⟨ht, htP⟩

lemma insert_sub_Icc {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : A ⊆ Icc 1 (n - 1)) :
    insert n A ⊆ Icc 1 n := by
  intro x hx
  rw [Finset.mem_insert] at hx
  rw [Finset.mem_Icc]
  rcases hx with hx | hx
  · omega
  · have := Finset.mem_Icc.1 (hA hx)
    omega

lemma bal_iff_atY {N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) {F : ℕ → ℕ} (hF : Monotone F) :
    (∀ k ≤ N, cnt P k ≤ F k) ↔ ∀ t ∈ P, cnt P t + 1 ≤ F (t + 1) := by
  constructor
  · intro h t ht
    have htN := Finset.mem_range.1 (hP ht)
    have := h (t + 1) (by omega)
    rw [cnt_succ, if_pos ht] at this
    exact this
  · intro h k
    induction k with
    | zero =>
      intro _
      rw [cnt_zero]
      exact Nat.zero_le _
    | succ k ih =>
      intro hk
      rw [cnt_succ]
      by_cases hkP : k ∈ P
      · rw [if_pos hkP]
        exact h k hkP
      · rw [if_neg hkP, Nat.add_zero]
        exact le_trans (ih (by omega)) (hF (Nat.le_succ k))

lemma cond_at_Y {n : ℕ} {P Q A J : Finset ℕ} (hPn : P.card = n) (h0 : 0 ∈ P) (hn : 1 ≤ n)
    (hQP : ∀ x ∈ Q, x ∉ P) (hA : A ⊆ Icc 1 (n - 1)) (hJ : J ⊆ Icc 1 (n - 1))
    (hTB : (Tof P Q J).card = (insert n A).card) {t : ℕ} (ht : t ∈ P) :
    cnt P t + 1 ≤ Gd n (Tof P Q J) (insert n A) (t + 1) ↔
      (A.filter (· ≤ cnt P t)).card ≤
        (J.filter (· ≤ cnt P t)).card + (Q.filter (fun u => cnt P u ≤ cnt P t)).card := by
  have hjn : cnt P t < n := by
    rw [← hPn]
    exact cnt_lt_card P ht
  have hB := insert_sub_Icc hn hA
  unfold Gd
  rw [cfun_char n hB (by rw [← hTB]; exact cnt_le_card _ _) (show 1 ≤ cnt P t + 1 by omega)]
  have e1' : ∀ s < n, cnt (insert n A) (s + 1) = (A.filter (· ≤ s)).card := by
    intro s hs
    unfold cnt
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx | hx, hxj⟩
      · omega
      · exact ⟨hx, by omega⟩
    · rintro ⟨hx, hxj⟩
      exact ⟨Or.inr hx, by omega⟩
  have e1 := e1' (cnt P t) hjn
  have hdisj : Disjoint (Q.filter (· < t + 1))
      ((P.filter (fun u => u = 0 ∨ cnt P u ∈ J)).filter (· < t + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hQP x (Finset.mem_filter.1 hx1).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx2).1).1
  have eQ : Q.filter (· < t + 1) = Q.filter (fun u => cnt P u ≤ cnt P t) := by
    ext u
    simp only [Finset.mem_filter, Nat.lt_add_one_iff, rank_le P ht]
  have eP : (P.filter (fun u => u = 0 ∨ cnt P u ∈ J)).filter (· < t + 1) =
      P.filter (fun u => u = 0 ∨ cnt P u ∈ J.filter (· ≤ cnt P t)) := by
    ext u
    simp only [Finset.mem_filter, Nat.lt_add_one_iff]
    constructor
    · rintro ⟨⟨hu, h | h⟩, hut⟩
      · exact ⟨hu, Or.inl h⟩
      · exact ⟨hu, Or.inr ⟨h, (rank_le P ht u).2 hut⟩⟩
    · rintro ⟨hu, h | ⟨h, hle⟩⟩
      · exact ⟨⟨hu, Or.inl h⟩, by omega⟩
      · exact ⟨⟨hu, Or.inr h⟩, (rank_le P ht u).1 hle⟩
  have e2 : cnt (Tof P Q J) (t + 1) =
      (Q.filter (fun u => cnt P u ≤ cnt P t)).card + ((J.filter (· ≤ cnt P t)).card + 1) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 := card_Pfilter hPn h0 (subset_trans (Finset.filter_subset (· ≤ cnt P t) J) hJ)
    rw [eQ, eP] at h1
    show ((Q ∪ P.filter (fun t => t = 0 ∨ cnt P t ∈ J)).filter (· < t + 1)).card = _
    rw [Finset.filter_union, eQ, eP, h1, h2]
  rw [e1, e2]
  omega

/-- The valid triples `(Q, A, J)` for a skeleton with `1`-positions `P` and length `N`:
`Q` avoids `P`, `A, J ⊆ [1, n-1]`, `|A| = |J| + |Q|`, and
`|A ∩ [1, s]| ≤ |J ∩ [1, s]| + q(s + 1)` for `s < n`, where `q(s + 1)` counts the elements of `Q`
before the `(s+1)`-th `1` (equivalently, with at most `s` letters `1` before them). -/
def TripleOK (n N : ℕ) (P Q A J : Finset ℕ) : Prop :=
  Q ⊆ (range N).filter (· ∉ P) ∧ A ⊆ Icc 1 (n - 1) ∧ J ⊆ Icc 1 (n - 1) ∧ A.card = J.card + Q.card ∧
    ∀ s < n, (A.filter (· ≤ s)).card ≤ (J.filter (· ≤ s)).card + (Q.filter (fun t => cnt P t ≤ s)).card

/-- Valid gap functions: support in `[0, N)`, total `n`, and `#1 ≤ #0` at the end of every block. -/
def GapOK (n N : ℕ) (P : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ t, N ≤ t → g t = 0) ∧ gsum g N = n ∧ ∀ k ≤ N, cnt P k ≤ gsum g k

/-- Encoding of a gap function as `(Q, A, J)`. -/
def encode (n N : ℕ) (P : Finset ℕ) (g : ℕ → ℕ) : Finset ℕ × Finset ℕ × Finset ℕ :=
  ((Tg N g).filter (· ∉ P), (Bg N g).erase n, (((Tg N g).filter (· ∈ P)).image (cnt P)).erase 0)

/-- Decoding of `(Q, A, J)` as a gap function. -/
def decode (n : ℕ) (P : Finset ℕ) (x : Finset ℕ × Finset ℕ × Finset ℕ) : ℕ → ℕ :=
  gd n (Tof P x.1 x.2.2) (insert n x.2.1)

lemma ballot_iff_C {n N : ℕ} {P Q A J : Finset ℕ} (hP : P ⊆ range N) (hPn : P.card = n)
    (h0 : 0 ∈ P) (hn : 1 ≤ n) (hQ : Q ⊆ (range N).filter (· ∉ P)) (hA : A ⊆ Icc 1 (n - 1))
    (hJ : J ⊆ Icc 1 (n - 1)) (hS : A.card = J.card + Q.card) :
    (∀ k ≤ N, cnt P k ≤ Gd n (Tof P Q J) (insert n A) k) ↔
      ∀ s < n, (A.filter (· ≤ s)).card ≤ (J.filter (· ≤ s)).card + (Q.filter (fun t => cnt P t ≤ s)).card := by
  have hQP : ∀ x ∈ Q, x ∉ P := fun x hx => (Finset.mem_filter.1 (hQ hx)).2
  have hnA : n ∉ A := fun h => by
    have := Finset.mem_Icc.1 (hA h)
    omega
  have hTB : (Tof P Q J).card = (insert n A).card := by
    have h1 := card_Tof hPn h0 hQP hJ
    have h2 := Finset.card_insert_of_notMem hnA
    omega
  rw [bal_iff_atY hP (fun k k' h => Gd_mono n _ _ h)]
  constructor
  · intro h s hs
    obtain ⟨t, ht, rfl⟩ := rank_surj P (show s < P.card by omega)
    exact (cond_at_Y hPn h0 hn hQP hA hJ hTB ht).1 (h t ht)
  · intro h t ht
    exact (cond_at_Y hPn h0 hn hQP hA hJ hTB ht).2 (h _ (by rw [← hPn]; exact cnt_lt_card P ht))

lemma zero_mem_Tg {n N : ℕ} {P : Finset ℕ} {g : ℕ → ℕ} (hP : P ⊆ range N) (h0 : 0 ∈ P)
    (hg : GapOK n N P g) : 0 ∈ Tg N g := by
  obtain ⟨hsupp, -, hbal⟩ := hg
  have h0N : 0 < N := Finset.mem_range.1 (hP h0)
  rw [mem_Tg hsupp]
  have := hbal (0 + 1) (by omega)
  rw [cnt_succ, if_pos h0, cnt_zero, gsum_succ, gsum_zero] at this
  omega

theorem encode_ok {n N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) (hPn : P.card = n) (h0 : 0 ∈ P)
    (hn : 1 ≤ n) {g : ℕ → ℕ} (hg : GapOK n N P g) :
    TripleOK n N P (encode n N P g).1 (encode n N P g).2.1 (encode n N P g).2.2 := by
  have h0T := zero_mem_Tg hP h0 hg
  obtain ⟨hsupp, hsum, hbal⟩ := hg
  have hB := Bg_sub hsupp hsum
  have hnB := n_mem_Bg hsupp hsum hn
  have hTof := Tof_encode (P := P) h0 h0T
  have hQP : ∀ x ∈ (Tg N g).filter (· ∉ P), x ∉ P := fun x hx => (Finset.mem_filter.1 hx).2
  have hJ : (((Tg N g).filter (· ∈ P)).image (cnt P)).erase 0 ⊆ Icc 1 (n - 1) := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_image] at hj
    obtain ⟨hj0, t, ht, rfl⟩ := hj
    have := cnt_lt_card P (Finset.mem_filter.1 ht).2
    rw [Finset.mem_Icc]
    omega
  have hA : (Bg N g).erase n ⊆ Icc 1 (n - 1) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have := Finset.mem_Icc.1 (hB hx.2)
    rw [Finset.mem_Icc]
    omega
  have hQ : (Tg N g).filter (· ∉ P) ⊆ (range N).filter (· ∉ P) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    unfold Tg at hx
    exact ⟨(Finset.mem_filter.1 hx.1).1, hx.2⟩
  have hcardT := card_Tof hPn h0 hQP hJ
  rw [hTof] at hcardT
  have hS : ((Bg N g).erase n).card =
      ((((Tg N g).filter (· ∈ P)).image (cnt P)).erase 0).card + ((Tg N g).filter (· ∉ P)).card := by
    have h1 := Finset.card_erase_of_mem hnB
    have h2 := Bg_card hsupp
    omega
  show TripleOK n N P ((Tg N g).filter (· ∉ P)) ((Bg N g).erase n)
    ((((Tg N g).filter (· ∈ P)).image (cnt P)).erase 0)
  refine ⟨hQ, hA, hJ, hS, ?_⟩
  have key := ballot_iff_C hP hPn h0 hn hQ hA hJ hS
  rw [hTof, Finset.insert_erase hnB] at key
  apply key.1
  intro k hk
  rw [Gd_encode hsupp hsum]
  exact hbal k hk

theorem decode_ok' {n N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) (hPn : P.card = n) (h0 : 0 ∈ P)
    (hn : 1 ≤ n) {Q A J : Finset ℕ} (hx : TripleOK n N P Q A J) : GapOK n N P (decode n P (Q, A, J)) := by
  obtain ⟨hQ, hA, hJ, hS, hC⟩ := hx
  have hQP : ∀ x ∈ Q, x ∉ P := fun x hx => (Finset.mem_filter.1 (hQ hx)).2
  have hnA : n ∉ A := fun h => by
    have := Finset.mem_Icc.1 (hA h)
    omega
  have hT : Tof P Q J ⊆ range N := by
    intro x hx
    unfold Tof at hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact (Finset.mem_filter.1 (hQ hx)).1
    · exact hP (Finset.mem_filter.1 hx).1
  have hB := insert_sub_Icc hn hA
  have hnB : n ∈ insert n A := Finset.mem_insert_self n A
  have hTB : (Tof P Q J).card = (insert n A).card := by
    have h1 := card_Tof hPn h0 hQP hJ
    have h2 := Finset.card_insert_of_notMem hnA
    omega
  refine ⟨fun t ht => gd_eq_zero n N hT hB hTB ht, ?_, ?_⟩
  · show gsum (gd n (Tof P Q J) (insert n A)) N = n
    rw [gsum_gd, Gd_top n N hT hB hnB hTB]
  · show ∀ k ≤ N, cnt P k ≤ gsum (gd n (Tof P Q J) (insert n A)) k
    simp only [gsum_gd]
    exact (ballot_iff_C hP hPn h0 hn hQ hA hJ hS).2 hC

theorem decode_ok {n N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) (hPn : P.card = n) (h0 : 0 ∈ P)
    (hn : 1 ≤ n) {x : Finset ℕ × Finset ℕ × Finset ℕ} (hx : TripleOK n N P x.1 x.2.1 x.2.2) :
    GapOK n N P (decode n P x) :=
  decode_ok' hP hPn h0 hn hx

theorem decode_encode {n N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) (h0 : 0 ∈ P) (hn : 1 ≤ n)
    {g : ℕ → ℕ} (hg : GapOK n N P g) : decode n P (encode n N P g) = g := by
  have h0T := zero_mem_Tg hP h0 hg
  obtain ⟨hsupp, hsum, -⟩ := hg
  funext t
  show gd n (Tof P ((Tg N g).filter (· ∉ P)) ((((Tg N g).filter (· ∈ P)).image (cnt P)).erase 0))
    (insert n ((Bg N g).erase n)) t = g t
  rw [Tof_encode h0 h0T, Finset.insert_erase (n_mem_Bg hsupp hsum hn)]
  unfold gd
  rw [Gd_encode hsupp hsum, Gd_encode hsupp hsum, gsum_succ]
  omega

theorem encode_decode' {n N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) (hPn : P.card = n) (h0 : 0 ∈ P)
    (hn : 1 ≤ n) {Q A J : Finset ℕ} (hx : TripleOK n N P Q A J) :
    encode n N P (decode n P (Q, A, J)) = (Q, A, J) := by
  obtain ⟨hQ, hA, hJ, hS, -⟩ := hx
  have hQP : ∀ x ∈ Q, x ∉ P := fun x hx => (Finset.mem_filter.1 (hQ hx)).2
  have hnA : n ∉ A := fun h => by
    have := Finset.mem_Icc.1 (hA h)
    omega
  have hT : Tof P Q J ⊆ range N := by
    intro x hx
    unfold Tof at hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact (Finset.mem_filter.1 (hQ hx)).1
    · exact hP (Finset.mem_filter.1 hx).1
  have hB := insert_sub_Icc hn hA
  have hTB : (Tof P Q J).card = (insert n A).card := by
    have h1 := card_Tof hPn h0 hQP hJ
    have h2 := Finset.card_insert_of_notMem hnA
    omega
  have eT : Tg N (decode n P (Q, A, J)) = Tof P Q J := Tg_gd n N hT hB hTB
  have eB : Bg N (decode n P (Q, A, J)) = insert n A := Bg_gd n N hT hB hTB
  have e1 : (Tof P Q J).filter (· ∉ P) = Q := by
    ext x
    unfold Tof
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxP⟩
      · exact hx
      · exact absurd hx.1 hxP
    · intro hx
      exact ⟨Or.inl hx, hQP x hx⟩
  have e2 : (Tof P Q J).filter (· ∈ P) = P.filter (fun t => t = 0 ∨ cnt P t ∈ J) := by
    ext x
    unfold Tof
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxP⟩
      · exact absurd hxP (hQP x hx)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hx.1⟩
  have h0J : 0 ∉ J := fun h => by
    have := Finset.mem_Icc.1 (hJ h)
    omega
  unfold encode
  rw [eT, eB, Finset.erase_insert hnA, e1, e2, image_Pfilter hPn h0 hJ, Finset.erase_insert h0J]

theorem encode_decode {n N : ℕ} {P : Finset ℕ} (hP : P ⊆ range N) (hPn : P.card = n) (h0 : 0 ∈ P)
    (hn : 1 ≤ n) {x : Finset ℕ × Finset ℕ × Finset ℕ} (hx : TripleOK n N P x.1 x.2.1 x.2.2) :
    encode n N P (decode n P x) = x :=
  encode_decode' hP hPn h0 hn hx

/-- The complement involution `(A, J) ↦ ([1, n-1] \ J, [1, n-1] \ A)` preserves validity. -/
theorem tripleOK_swap {n N : ℕ} {P Q A J : Finset ℕ} (h : TripleOK n N P Q A J) :
    TripleOK n N P Q (Icc 1 (n - 1) \ J) (Icc 1 (n - 1) \ A) := by
  obtain ⟨hQ, hA, hJ, hS, hC⟩ := h
  have hcA : (Icc 1 (n - 1) \ A).card = n - 1 - A.card := by
    rw [Finset.card_sdiff_of_subset hA, Nat.card_Icc]
    omega
  have hcJ : (Icc 1 (n - 1) \ J).card = n - 1 - J.card := by
    rw [Finset.card_sdiff_of_subset hJ, Nat.card_Icc]
    omega
  have hAle : A.card ≤ n - 1 := by
    have := Finset.card_le_card hA
    rw [Nat.card_Icc] at this
    omega
  have hJle : J.card ≤ n - 1 := by
    have := Finset.card_le_card hJ
    rw [Nat.card_Icc] at this
    omega
  refine ⟨hQ, Finset.sdiff_subset, Finset.sdiff_subset, by omega, ?_⟩
  intro s hs
  have hfs : ∀ X : Finset ℕ, X ⊆ Icc 1 (n - 1) →
      ((Icc 1 (n - 1) \ X).filter (· ≤ s)).card = s - (X.filter (· ≤ s)).card := by
    intro X hX
    have hU : (Icc 1 (n - 1)).filter (· ≤ s) = Icc 1 s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have e : (Icc 1 (n - 1) \ X).filter (· ≤ s) = (Icc 1 (n - 1)).filter (· ≤ s) \ X.filter (· ≤ s) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    have hsub : X.filter (· ≤ s) ⊆ (Icc 1 (n - 1)).filter (· ≤ s) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hX hx.1, hx.2⟩
    rw [e, Finset.card_sdiff_of_subset hsub, hU, Nat.card_Icc]
    omega
  have hle : ∀ X : Finset ℕ, X ⊆ Icc 1 (n - 1) → (X.filter (· ≤ s)).card ≤ s := by
    intro X hX
    have hsub : X.filter (· ≤ s) ⊆ Icc 1 s := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := Finset.mem_Icc.1 (hX hx.1)
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have := hC s hs
  have hA' := hle A hA
  have hJ' := hle J hJ
  rw [hfs J hJ, hfs A hA]
  omega

end Core

/-! ## The decomposition of ballot words -/

section Decomposition

variable {d n : ℕ}

/-- Positions of the letter `1` in the skeleton `v`. -/
def Ypos (v : List (Fin d)) : Finset ℕ := (range v.length).filter (fun t => v[t]?.map Fin.val = some 1)

lemma Ypos_sub (v : List (Fin d)) : Ypos v ⊆ range v.length := Finset.filter_subset _ _

lemma lt_length_of_isY {v : List (Fin d)} {t : ℕ} (h : v[t]?.map Fin.val = some 1) : t < v.length := by
  by_contra h'
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

lemma yCount_eq_card (v : List (Fin d)) :
    ∀ k, yCount v k = ((range k).filter (fun t => v[t]?.map Fin.val = some 1)).card := by
  induction v with
  | nil => intro k; simp [yCount]
  | cons a v ih =>
    intro k
    cases k with
    | zero => simp [yCount]
    | succ k =>
      rw [yCount_succ_cons, ih k, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
      omega

lemma cnt_Ypos (v : List (Fin d)) (k : ℕ) : cnt (Ypos v) k = yCount v k := by
  rw [yCount_eq_card]
  unfold cnt Ypos
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hk⟩
    exact ⟨hk, h⟩
  · rintro ⟨hk, h⟩
    exact ⟨⟨lt_length_of_isY h, h⟩, hk⟩

lemma countP_val_eq (w : BallotWord d n) (c : ℕ) (hc : c < d) :
    w.1.countP (fun a => a.val = c) = n := by
  have h := count_eq_countP_val (⟨c, hc⟩ : Fin d) w.1
  exact h.symm.trans (w.2.2.1 _)

lemma Ypos_card (hd : 2 ≤ d) {v : List (Fin d)} (hv : IsSkeleton d n v) : (Ypos v).card = n := by
  have h1 : cnt (Ypos v) v.length = (Ypos v).card :=
    cnt_eq_card _ (fun t ht => Finset.mem_range.1 (Finset.mem_filter.1 ht).1)
  rw [← h1, cnt_Ypos]
  unfold yCount
  rw [List.take_length]
  have h := count_eq_countP_val (⟨1, by omega⟩ : Fin d) v
  exact h.symm.trans (hv.2.2.1 _ (by simp))

lemma zero_mem_Ypos (hd : 2 ≤ d) (hn : 1 ≤ n) {v : List (Fin d)} (hv : IsSkeleton d n v) :
    0 ∈ Ypos v := by
  obtain ⟨h0, hlen, -, hdom⟩ := hv
  have hpos : 0 < v.length := by
    rw [hlen]
    exact Nat.mul_pos (by omega) (by omega)
  cases v with
  | nil => simp at hpos
  | cons a v =>
    have ha0 := h0 a (by simp)
    have ha1 : a.val = 1 := by
      by_contra h1
      have h2 : 2 ≤ a.val := by omega
      have := hdom ⟨a.val - 1, by omega⟩ a (by simp only; omega)
        (by simp only; omega) 1
      have e1 : ([a] : List (Fin d)).count a = 1 := List.count_singleton_self
      have e2 : ([a] : List (Fin d)).count ⟨a.val - 1, by omega⟩ = 0 :=
        List.count_eq_zero.2 (by simp only [List.mem_singleton, Fin.ext_iff]; omega)
      rw [show (a :: v).take 1 = [a] from rfl, e1, e2] at this
      omega
    simp [Ypos, ha1]

lemma gapOK_of_ballot {v : List (Fin d)} {g : ℕ → ℕ} (hsupp : ∀ t, v.length ≤ t → g t = 0)
    (hsum : gsum g v.length = n) (hbal : ∀ k ≤ v.length, yCount v k ≤ gsum g k) :
    GapOK n v.length (Ypos v) g :=
  ⟨hsupp, hsum, fun k hk => by rw [cnt_Ypos]; exact hbal k hk⟩

theorem ballot_data (hd : 2 ≤ d) {w : List (Fin d)} (hw : IsBallotWord d n w) :
    IsSkeleton d n (nzSub w) ∧ GapOK n (nzSub w).length (Ypos (nzSub w)) (gapsOf w) := by
  have hv : ∀ a ∈ nzSub w, a.val ≠ 0 := fun a ha => by
    unfold nzSub at ha
    rw [List.mem_filter] at ha
    simpa using ha.2
  have hb := build_gapsOf w (notEndZero_of_ballot hd hw)
  have h := (ballot_build_iff hd n _ hv (gapsOf w)).1 (by rw [hb]; exact hw)
  have hsupp : ∀ t, (nzSub w).length ≤ t → gapsOf w t = 0 := by
    intro t ht
    have := gapsOf_build _ hv (gapsOf w) t
    rw [hb, if_neg (show ¬ t < (nzSub w).length by omega)] at this
    exact this
  exact ⟨h.1, gapOK_of_ballot hsupp h.2.1 h.2.2⟩

/-- Data `(v, (Q, A, J))`: a skeleton `v` and a valid triple for it. -/
abbrev ValidTriple (d n : ℕ) :=
  {x : List (Fin d) × (Finset ℕ × Finset ℕ × Finset ℕ) //
    IsSkeleton d n x.1 ∧ TripleOK n x.1.length (Ypos x.1) x.2.1 x.2.2.1 x.2.2.2}

/-- The skeleton component of a valid triple. -/
def skelOf (x : ValidTriple d n) : List (Fin d) := x.1.1
/-- The `Q` component: positions in `v` of letters `≥ 2` immediately preceded by `0`. -/
def Qof (x : ValidTriple d n) : Finset ℕ := x.1.2.1
/-- The `A` component. -/
def Aof (x : ValidTriple d n) : Finset ℕ := x.1.2.2.1
/-- The `J` component. -/
def Jof (x : ValidTriple d n) : Finset ℕ := x.1.2.2.2

/-- Word to data. -/
def toTriple (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) : ValidTriple d n :=
  ⟨(nzSub w.1, encode n (nzSub w.1).length (Ypos (nzSub w.1)) (gapsOf w.1)),
    (ballot_data hd w.2).1,
    encode_ok (Ypos_sub _) (Ypos_card hd (ballot_data hd w.2).1)
      (zero_mem_Ypos hd hn (ballot_data hd w.2).1) hn (ballot_data hd w.2).2⟩

lemma ofTriple_ok (hd : 2 ≤ d) (hn : 1 ≤ n) (x : ValidTriple d n) :
    IsBallotWord d n (build x.1.1 (decode n (Ypos x.1.1) x.1.2)) := by
  have hg := decode_ok (Ypos_sub x.1.1) (Ypos_card hd x.2.1) (zero_mem_Ypos hd hn x.2.1) hn x.2.2
  obtain ⟨-, hsum, hbal⟩ := hg
  refine (ballot_build_iff hd n x.1.1 x.2.1.1 _).2 ⟨x.2.1, hsum, fun k hk => ?_⟩
  rw [← cnt_Ypos]
  exact hbal k hk

/-- Data to word. -/
def ofTriple (hd : 2 ≤ d) (hn : 1 ≤ n) (x : ValidTriple d n) : BallotWord d n :=
  ⟨build x.1.1 (decode n (Ypos x.1.1) x.1.2), ofTriple_ok hd hn x⟩

/-- The decomposition bijection between ballot words and valid triples `(v, Q, (A, J))`. -/
def decomp (hd : 2 ≤ d) (hn : 1 ≤ n) : BallotWord d n ≃ ValidTriple d n where
  toFun := toTriple hd hn
  invFun := ofTriple hd hn
  left_inv w := by
    apply Subtype.ext
    have hdat := ballot_data hd w.2
    show build (nzSub w.1)
      (decode n (Ypos (nzSub w.1)) (encode n (nzSub w.1).length (Ypos (nzSub w.1)) (gapsOf w.1))) = w.1
    rw [decode_encode (Ypos_sub _) (zero_mem_Ypos hd hn hdat.1) hn hdat.2]
    exact build_gapsOf w.1 (notEndZero_of_ballot hd w.2)
  right_inv x := by
    apply Subtype.ext
    have hskel := x.2.1
    have hT := x.2.2
    have hg := decode_ok (Ypos_sub x.1.1) (Ypos_card hd hskel) (zero_mem_Ypos hd hn hskel) hn hT
    have hgap : gapsOf (build x.1.1 (decode n (Ypos x.1.1) x.1.2)) = decode n (Ypos x.1.1) x.1.2 := by
      funext s
      rw [gapsOf_build x.1.1 hskel.1]
      split_ifs with hs
      · rfl
      · exact (hg.1 s (by omega)).symm
    refine Prod.ext ?_ ?_
    · exact filter_build x.1.1 hskel.1 _
    · show encode n (nzSub (build x.1.1 (decode n (Ypos x.1.1) x.1.2))).length
          (Ypos (nzSub (build x.1.1 (decode n (Ypos x.1.1) x.1.2))))
          (gapsOf (build x.1.1 (decode n (Ypos x.1.1) x.1.2))) = x.1.2
      rw [filter_build x.1.1 hskel.1, hgap]
      exact encode_decode (Ypos_sub x.1.1) (Ypos_card hd hskel) (zero_mem_Ypos hd hn hskel) hn hT

lemma decomp_apply (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) : decomp hd hn w = toTriple hd hn w :=
  rfl

/-- The skeleton of `decomp w` is the nonzero subword of `w`. -/
theorem skelOf_decomp (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    skelOf (decomp hd hn w) = nzSub w.1 := rfl

/-- `Q` of `decomp w` consists of the positions `t` of letters `≥ 2` of `v` with `0` right before. -/
theorem Qof_decomp (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    Qof (decomp hd hn w) =
      (range (nzSub w.1).length).filter (fun t => 0 < gapsOf w.1 t ∧ t ∉ Ypos (nzSub w.1)) := by
  show (Tg (nzSub w.1).length (gapsOf w.1)).filter (· ∉ Ypos (nzSub w.1)) = _
  unfold Tg
  rw [Finset.filter_filter]

theorem count12_eq_card (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    count12 w.1 = (Jof (decomp hd hn w)).card + 1 := by
  have hdat := ballot_data hd w.2
  have hb := build_gapsOf w.1 (notEndZero_of_ballot hd w.2)
  have h0 := zero_mem_Ypos hd hn hdat.1
  have h0T := zero_mem_Tg (Ypos_sub _) h0 hdat.2
  have e1 : count12 w.1 =
      ((Tg (nzSub w.1).length (gapsOf w.1)).filter (· ∈ Ypos (nzSub w.1))).card := by
    calc count12 w.1 = count12 (build (nzSub w.1) (gapsOf w.1)) := by rw [hb]
      _ = _ := by
        rw [count12_build _ hdat.1.1]
        simp only [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext t
        simp only [Tg, Ypos, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ht, hg, hy⟩
          exact ⟨⟨ht, hg⟩, ht, hy⟩
        · rintro ⟨⟨ht, hg⟩, -, hy⟩
          exact ⟨ht, hg, hy⟩
  have hsub : (Tg (nzSub w.1).length (gapsOf w.1)).filter (· ∈ Ypos (nzSub w.1)) ⊆ Ypos (nzSub w.1) :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have hinj := Set.InjOn.mono (Finset.coe_subset.2 hsub) (rank_injOn (Ypos (nzSub w.1)))
  have hmem0 : 0 ∈ (Tg (nzSub w.1).length (gapsOf w.1)).filter (· ∈ Ypos (nzSub w.1)) :=
    Finset.mem_filter.2 ⟨h0T, h0⟩
  have hmem : 0 ∈ ((Tg (nzSub w.1).length (gapsOf w.1)).filter (· ∈ Ypos (nzSub w.1))).image
      (cnt (Ypos (nzSub w.1))) :=
    Finset.mem_image.2 ⟨0, hmem0, cnt_zero _⟩
  have hc := Finset.card_erase_of_mem hmem
  rw [Finset.card_image_of_injOn hinj] at hc
  have hpos := Finset.card_pos.2 ⟨0, hmem0⟩
  rw [decomp_apply]
  show count12 w.1 = ((((Tg (nzSub w.1).length (gapsOf w.1)).filter (· ∈ Ypos (nzSub w.1))).image
    (cnt (Ypos (nzSub w.1)))).erase 0).card + 1
  omega

theorem peaks_eq_card (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    peaks w.1 = (Aof (decomp hd hn w)).card + 1 := by
  have hdat := ballot_data hd w.2
  have hb := build_gapsOf w.1 (notEndZero_of_ballot hd w.2)
  have h0 := zero_mem_Ypos hd hn hdat.1
  have h0T := zero_mem_Tg (Ypos_sub _) h0 hdat.2
  have hsupp := hdat.2.1
  have hnB := n_mem_Bg hsupp hdat.2.2.1 hn
  have e1 : peaks w.1 = (Tg (nzSub w.1).length (gapsOf w.1)).card := by
    calc peaks w.1 = peaks (build (nzSub w.1) (gapsOf w.1)) := by rw [hb]
      _ = _ := by
        rw [peaks_build _ hdat.1.1]
        simp only [Finset.sum_boole, Nat.cast_id]
        rfl
  have hc := Finset.card_erase_of_mem hnB
  rw [Bg_card hsupp] at hc
  have hpos := Finset.card_pos.2 ⟨0, h0T⟩
  rw [decomp_apply]
  show peaks w.1 = ((Bg (nzSub w.1).length (gapsOf w.1)).erase n).card + 1
  omega

lemma Aof_sub (x : ValidTriple d n) : Aof x ⊆ Icc 1 (n - 1) := x.2.2.2.1
lemma Jof_sub (x : ValidTriple d n) : Jof x ⊆ Icc 1 (n - 1) := x.2.2.2.2.1
lemma Aof_card (x : ValidTriple d n) : (Aof x).card = (Jof x).card + (Qof x).card := x.2.2.2.2.2.1

lemma card_le_pred {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Icc 1 (n - 1)) : X.card ≤ n - 1 := by
  have := Finset.card_le_card hX
  rw [Nat.card_Icc] at this
  omega

/-- `peaks w = n - count11 w` for every ballot word. -/
theorem peaks_eq_n_sub_count11 (hd : 2 ≤ d) (w : BallotWord d n) : peaks w.1 = n - count11 w.1 := by
  have h1 := peaks_add_count11 w.1
  have h2 := countP_val_eq w 0 (by omega)
  omega

/-- `duckParam w = n - count12 w` for every ballot word (in particular for `d = 3`). -/
theorem duckParam_eq (hd : 2 ≤ d) (w : BallotWord d n) : duckParam w.1 = n - count12 w.1 := by
  have h1 := duckParam_add_count12 w.1
  have h2 := countP_val_eq w 1 (by omega)
  omega

theorem count12_pos (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) : 1 ≤ count12 w.1 := by
  have := count12_eq_card hd hn w
  omega

theorem count12_le (hd : 2 ≤ d) (w : BallotWord d n) : count12 w.1 ≤ n := by
  have h1 := duckParam_add_count12 w.1
  have h2 := countP_val_eq w 1 (by omega)
  omega

theorem peaks_pos (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) : 1 ≤ peaks w.1 := by
  have := peaks_eq_card hd hn w
  omega

theorem peaks_le (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) : peaks w.1 ≤ n := by
  have h1 := peaks_eq_card hd hn w
  have h2 := card_le_pred (Aof_sub (decomp hd hn w))
  omega

/-- `peaks = #(01) + #(0b, b ≥ 2)`: every run of `0`s is followed by a nonzero letter. -/
theorem peaks_eq_count12_add_Q (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    peaks w.1 = count12 w.1 + (Qof (decomp hd hn w)).card := by
  have h1 := peaks_eq_card hd hn w
  have h2 := count12_eq_card hd hn w
  have h3 := Aof_card (decomp hd hn w)
  omega

/-! ## The involution -/

/-- `(v, Q, A, J) ↦ (v, Q, [1, n-1] \ J, [1, n-1] \ A)`. -/
def swapT (x : ValidTriple d n) : ValidTriple d n :=
  ⟨(x.1.1, (x.1.2.1, Icc 1 (n - 1) \ x.1.2.2.2, Icc 1 (n - 1) \ x.1.2.2.1)), x.2.1, tripleOK_swap x.2.2⟩

lemma swapT_swapT (x : ValidTriple d n) : swapT (swapT x) = x := by
  have hA : x.1.2.2.1 ⊆ Icc 1 (n - 1) := x.2.2.2.1
  have hJ : x.1.2.2.2 ⊆ Icc 1 (n - 1) := x.2.2.2.2.1
  apply Subtype.ext
  show (x.1.1, (x.1.2.1, Icc 1 (n - 1) \ (Icc 1 (n - 1) \ x.1.2.2.1),
    Icc 1 (n - 1) \ (Icc 1 (n - 1) \ x.1.2.2.2))) = x.1
  rw [Finset.sdiff_sdiff_eq_self hA, Finset.sdiff_sdiff_eq_self hJ]

/-- The explicit involution on `d`-dimensional balanced ballot words. -/
def phi (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) : BallotWord d n :=
  (decomp hd hn).symm (swapT (decomp hd hn w))

theorem decomp_phi (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    decomp hd hn (phi hd hn w) = swapT (decomp hd hn w) :=
  Equiv.apply_symm_apply _ _

theorem phi_involutive (hd : 2 ≤ d) (hn : 1 ≤ n) : Function.Involutive (phi hd hn) := by
  intro w
  unfold phi
  rw [Equiv.apply_symm_apply, swapT_swapT, Equiv.symm_apply_apply]

/-- `phi` keeps the subword of nonzero letters and the set `Q`. -/
theorem phi_preserves_v_Q (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    nzSub (phi hd hn w).1 = nzSub w.1 ∧ Qof (decomp hd hn (phi hd hn w)) = Qof (decomp hd hn w) := by
  constructor
  · rw [← skelOf_decomp hd hn (phi hd hn w), decomp_phi]
    rfl
  · rw [decomp_phi]
    rfl

/-- `phi` exchanges `#(01)` and `#(00) + 1`. -/
theorem phi_swaps_11_12 (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    count12 (phi hd hn w).1 = count11 w.1 + 1 ∧ count11 (phi hd hn w).1 + 1 = count12 w.1 := by
  have h12 := count12_eq_card hd hn (phi hd hn w)
  have hpk := peaks_eq_card hd hn (phi hd hn w)
  have h12w := count12_eq_card hd hn w
  have hpkw := peaks_eq_card hd hn w
  rw [decomp_phi] at h12 hpk
  have c11 := peaks_eq_n_sub_count11 hd w
  have c11' := peaks_eq_n_sub_count11 hd (phi hd hn w)
  have hle11 : count11 w.1 ≤ n := by
    have := peaks_add_count11 w.1
    have := countP_val_eq w 0 (by omega)
    omega
  have hle11' : count11 (phi hd hn w).1 ≤ n := by
    have := peaks_add_count11 (phi hd hn w).1
    have := countP_val_eq (phi hd hn w) 0 (by omega)
    omega
  have hA := Aof_sub (decomp hd hn w)
  have hJ := Jof_sub (decomp hd hn w)
  have e1 : (Jof (swapT (decomp hd hn w))).card = n - 1 - (Aof (decomp hd hn w)).card := by
    show (Icc 1 (n - 1) \ Aof (decomp hd hn w)).card = _
    rw [Finset.card_sdiff_of_subset hA, Nat.card_Icc]
    omega
  have e2 : (Aof (swapT (decomp hd hn w))).card = n - 1 - (Jof (decomp hd hn w)).card := by
    show (Icc 1 (n - 1) \ Jof (decomp hd hn w)).card = _
    rw [Finset.card_sdiff_of_subset hJ, Nat.card_Icc]
    omega
  have hAle := card_le_pred hA
  have hJle := card_le_pred hJ
  omega

/-- `peaks (phi w) = n + 1 - count12 w`. -/
theorem phi_peaks (hd : 2 ≤ d) (hn : 1 ≤ n) (w : BallotWord d n) :
    peaks (phi hd hn w).1 = n + 1 - count12 w.1 := by
  have h1 := (phi_swaps_11_12 hd hn w).2
  have h2 := peaks_eq_n_sub_count11 hd (phi hd hn w)
  have h3 := count12_le hd w
  omega

/-- `phi` as a permutation. -/
def phiPerm (hd : 2 ≤ d) (hn : 1 ≤ n) : Equiv.Perm (BallotWord d n) :=
  Function.Involutive.toPerm (phi hd hn) (phi_involutive hd hn)

/-- All dimensions: words with `n - #(01) = i` correspond to words with `i + 1` peaks. -/
def ballotPeakEquiv (hd : 2 ≤ d) (hn : 1 ≤ n) (i : ℕ) :
    {w : BallotWord d n // n - count12 w.1 = i} ≃ {w : BallotWord d n // peaks w.1 = i + 1} :=
  (phiPerm hd hn).subtypeEquiv (fun w => by
    show n - count12 w.1 = i ↔ peaks (phi hd hn w).1 = i + 1
    have h1 := phi_peaks hd hn w
    have h2 := count12_pos hd hn w
    have h3 := count12_le hd w
    omega)

theorem ballot_card_symm (hd : 2 ≤ d) (hn : 1 ≤ n) (i : ℕ) :
    Fintype.card {w : BallotWord d n // n - count12 w.1 = i} =
      Fintype.card {w : BallotWord d n // peaks w.1 = i + 1} :=
  Fintype.card_congr (ballotPeakEquiv hd hn i)

end Decomposition

/-! ## Open Problem 6.1 -/

theorem two_le_three : 2 ≤ 3 := by norm_num

theorem two_le_two : 2 ≤ 2 := le_rfl

/-- **Open Problem 6.1** (with `ℓ = i + 1`): an explicit bijection from the `(n, i)`-Duck words to
the 3-dimensional Balanced ballot paths with `3n` steps and `i + 1` peaks. -/
def inagaki_open_problem_6_1_bijection (n i : ℕ) (hn : 1 ≤ n) :
    {w : BallotWord 3 n // duckParam w.1 = i} ≃ {w : BallotWord 3 n // peaks w.1 = i + 1} :=
  (phiPerm two_le_three hn).subtypeEquiv (fun w => by
    show duckParam w.1 = i ↔ peaks (phi two_le_three hn w).1 = i + 1
    have h1 := duckParam_eq two_le_three w
    have h2 := phi_peaks two_le_three hn w
    have h3 := count12_pos two_le_three hn w
    have h4 := count12_le two_le_three w
    omega)

/-- The bijection of Open Problem 6.1 is the involution `phi`. -/
theorem inagaki_open_problem_6_1_bijection_apply (n i : ℕ) (hn : 1 ≤ n)
    (w : {w : BallotWord 3 n // duckParam w.1 = i}) :
    (inagaki_open_problem_6_1_bijection n i hn w).1 = phi two_le_three hn w.1 := rfl

/-- `Duck(n, i) = N_{3, i+1, n}`. -/
theorem inagaki_open_problem_6_1_card (n i : ℕ) (hn : 1 ≤ n) :
    Fintype.card {w : BallotWord 3 n // duckParam w.1 = i} =
      Fintype.card {w : BallotWord 3 n // peaks w.1 = i + 1} :=
  Fintype.card_congr (inagaki_open_problem_6_1_bijection n i hn)

/-- The `(1, 0)`-Duck word `XYZ`. -/
theorem duck_word_one_zero : IsBallotWord 3 1 [0, 1, 2] ∧ duckParam ([0, 1, 2] : List (Fin 3)) = 0 := by
  decide

/-- No ballot path with `n ≥ 1` has `0` peaks. -/
theorem no_path_with_zero_peaks (n : ℕ) (hn : 1 ≤ n) (w : BallotWord 3 n) : peaks w.1 ≠ 0 := by
  have := peaks_pos two_le_three hn w
  omega

/-- The literal indexing `ℓ = i` fails at `n = 1`: there is a `(1, 0)`-Duck word but no path with
`0` peaks. -/
theorem literal_open_problem_6_1_off_by_one :
    Fintype.card {w : BallotWord 3 1 // duckParam w.1 = 0} ≠
      Fintype.card {w : BallotWord 3 1 // peaks w.1 = 0} := by
  have h1 : 0 < Fintype.card {w : BallotWord 3 1 // duckParam w.1 = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨⟨[0, 1, 2], duck_word_one_zero.1⟩, duck_word_one_zero.2⟩⟩
  have h2 : Fintype.card {w : BallotWord 3 1 // peaks w.1 = 0} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun w => no_path_with_zero_peaks 1 le_rfl w.1 w.2⟩
  omega

/-! ## Narayana symmetry (`d = 2`) -/

/-- For Dyck words every run of `0`s is followed by `1`, so `#(01) = peaks`. -/
theorem count12_eq_peaks_d2 {n : ℕ} (hn : 1 ≤ n) (w : BallotWord 2 n) : count12 w.1 = peaks w.1 := by
  have h1 := peaks_eq_count12_add_Q two_le_two hn w
  have hQ : Qof (decomp two_le_two hn w) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    have hQs : Qof (decomp two_le_two hn w) ⊆
        (range (skelOf (decomp two_le_two hn w)).length).filter
          (· ∉ Ypos (skelOf (decomp two_le_two hn w))) := (decomp two_le_two hn w).2.2.1
    have hnz : ∀ a ∈ skelOf (decomp two_le_two hn w), a.val ≠ 0 := (decomp two_le_two hn w).2.1.1
    have h := Finset.mem_filter.1 (hQs ht)
    have htl := Finset.mem_range.1 h.1
    apply h.2
    have hmem := List.getElem_mem htl
    have hv := hnz _ hmem
    have hlt := (skelOf (decomp two_le_two hn w))[t].isLt
    have h1' : ((skelOf (decomp two_le_two hn w))[t]).val = 1 := by omega
    simp only [Ypos, Finset.mem_filter, Finset.mem_range]
    exact ⟨htl, by rw [List.getElem?_eq_getElem htl]; simp [h1']⟩
  rw [hQ, Finset.card_empty] at h1
  omega

/-- Narayana symmetry: Dyck words with `ℓ` peaks and with `n + 1 - ℓ` peaks are equinumerous,
via the same involution `phi`. -/
theorem narayana_symmetry_d2 (n ℓ : ℕ) (hn : 1 ≤ n) :
    Fintype.card {w : BallotWord 2 n // peaks w.1 = ℓ} =
      Fintype.card {w : BallotWord 2 n // peaks w.1 = n + 1 - ℓ} :=
  Fintype.card_congr ((phiPerm two_le_two hn).subtypeEquiv (fun w => by
    show peaks w.1 = ℓ ↔ peaks (phi two_le_two hn w).1 = n + 1 - ℓ
    have h1 := phi_peaks two_le_two hn w
    have h2 := count12_eq_peaks_d2 hn w
    have h3 := peaks_pos two_le_two hn w
    have h4 := peaks_le two_le_two hn w
    omega))

end InagakiDuckWords
