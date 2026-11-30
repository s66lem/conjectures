import Mathlib

/-!
# 1,2-efficient sets in grid graphs

J. T. Hedetniemi, K. D. Hedetniemi, S. M. Hedetniemi and S. T. Hedetniemi, *1,2-efficiency in
grid graphs*, Utilitas Math. 124 (2025) 171–187, doi:10.61091/um124-11.

A set `D` of vertices of `G` is *1,2-efficient* if every vertex outside `D` has exactly one
neighbour in `D` and every vertex of `D` has at most one neighbour in `D`. `G_{m,n}` is the grid
graph `P_m □ P_n`.

Main results:

* `hedetniemi_conjecture_7_3`: `G_{m,n}` is 1,2-efficient whenever `m, n ≥ 1` and `m` or `n` is
  even. `hedetniemi_conjecture_7_2`, `hedetniemi_problem_6_1` (all `G_{2m,2n}`) and
  `hedetniemi_problem_5_10` (all `G_{6,n}`) follow.
* `hedetniemi_conjecture_7_6`: `G_{4k+1,4k+1}` is 1,2-efficient for every `k` (including `k = 0`).
* `hedetniemi_conjecture_7_4_inconsistent`: Conjecture 7.4 as stated contradicts the symmetry
  `G_{7,11} ≅ G_{11,7}` (`is12Efficient_comm`).
* `hedetniemi_conjecture_7_5_false`: Conjecture 7.5 as stated (case `k = 0`) says `G_{5,5}` is not
  1,2-efficient, but it is.

Method. Sets are modelled as `ℕ → ℕ → Bool` with 0-indexed cells, and `Eff m n D` counts the
neighbours of each cell arithmetically; `is12EfficientSet_toFin_iff` shows this is exactly
`Is12EfficientSet (gridGraph m n)` for the induced `Finset`. Two inductive steps build all sets:

* `two_row_extension`: if the bottom row of a 1,2-efficient set on `G_{m,n}` (`n` even) follows
  the period-4 word `0110` with even phase, append an empty row and the complementary row.
* `frame_extension`: if the clockwise boundary of a 1,2-efficient set on `G_{a,b}` follows the
  word `0110`, surround it by an empty ring and a `0110` ring to get `G_{a+4,b+4}`.

The starting sets on `G_{2,2}`, `G_{2,4}`, `G_{5,5}` are checked by `decide +kernel`.
-/

namespace HedetniemiGrid12Efficiency

open Finset

/-! ## Grid graphs and 1,2-efficient sets -/

/-- The grid graph `G_{m,n} = P_m □ P_n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n

theorem gridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (gridGraph m n).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2.val = v.2.val) ∨
        ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1.val = v.1.val) := by
  simp only [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

instance (m n : ℕ) : DecidableRel (gridGraph m n).Adj := fun _ _ =>
  decidable_of_iff _ gridGraph_adj.symm

/-- `D` is a 1,2-efficient set of `G`: every vertex outside `D` has exactly one neighbour in `D`,
and every vertex of `D` has at most one neighbour in `D`. -/
def Is12EfficientSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ v : V, (v ∉ D → (G.neighborFinset v ∩ D).card = 1) ∧
    (v ∈ D → (G.neighborFinset v ∩ D).card ≤ 1)

/-- The grid graph `G_{m,n}` has a 1,2-efficient set. -/
def Is12Efficient (m n : ℕ) : Prop :=
  ∃ D : Finset (Fin m × Fin n), Is12EfficientSet (gridGraph m n) D

/-! ## Arithmetic model on `ℕ × ℕ` -/

/-- `1` for `true` and `0` for `false`. -/
def bn : Bool → ℕ
  | true => 1
  | false => 0

@[simp] theorem bn_true : bn true = 1 := rfl
@[simp] theorem bn_false : bn false = 0 := rfl

/-- Number of grid neighbours of the cell `(i, j)` of `G_{m,n}` lying in `D`
(cells are 0-indexed). -/
def cnt (m n : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) : ℕ :=
  (if 0 < i then bn (D (i - 1) j) else 0) + (if i + 1 < m then bn (D (i + 1) j) else 0) +
    (if 0 < j then bn (D i (j - 1)) else 0) + (if j + 1 < n then bn (D i (j + 1)) else 0)

/-- `D` is 1,2-efficient on `G_{m,n}`: every cell has at most one neighbour in `D`, and a cell
outside `D` has at least one. -/
def Eff (m n : ℕ) (D : ℕ → ℕ → Bool) : Prop :=
  ∀ i < m, ∀ j < n, cnt m n D i j ≤ 1 ∧ 1 ≤ cnt m n D i j + bn (D i j)

instance (m n : ℕ) (D : ℕ → ℕ → Bool) : Decidable (Eff m n D) :=
  inferInstanceAs (Decidable (∀ i < m, ∀ j < n, cnt m n D i j ≤ 1 ∧ 1 ≤ cnt m n D i j + bn (D i j)))

/-- The `Finset` of cells of `G_{m,n}` selected by `D`. -/
def toFin (m n : ℕ) (D : ℕ → ℕ → Bool) : Finset (Fin m × Fin n) :=
  univ.filter (fun u => D u.1.val u.2.val = true)

/-- The indicator of a `Finset` of cells. -/
def ofFin {m n : ℕ} (S : Finset (Fin m × Fin n)) (i j : ℕ) : Bool :=
  if h : i < m ∧ j < n then decide ((⟨i, h.1⟩, ⟨j, h.2⟩) ∈ S) else false

theorem mem_toFin {m n : ℕ} {D : ℕ → ℕ → Bool} {u : Fin m × Fin n} :
    u ∈ toFin m n D ↔ D u.1.val u.2.val = true := by
  simp [toFin]

theorem toFin_ofFin {m n : ℕ} (S : Finset (Fin m × Fin n)) : toFin m n (ofFin S) = S := by
  ext u
  simp [toFin, ofFin]

theorem sum_point (m n : ℕ) (D : ℕ → ℕ → Bool) (a b : ℕ) :
    ∑ u : Fin m × Fin n, (if u.1.val = a ∧ u.2.val = b then bn (D u.1.val u.2.val) else 0) =
      if a < m ∧ b < n then bn (D a b) else 0 := by
  by_cases h : a < m ∧ b < n
  · rw [if_pos h, Finset.sum_eq_single (⟨⟨a, h.1⟩, ⟨b, h.2⟩⟩ : Fin m × Fin n)]
    · simp
    · intro u _ hu
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hu (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by have := u.1.isLt; omega, by have := u.2.isLt; omega⟩

theorem sum_point' (m n : ℕ) (D : ℕ → ℕ → Bool) (a b : ℕ) (Q : Prop) [Decidable Q] :
    ∑ u : Fin m × Fin n,
        (if u.1.val = a ∧ u.2.val = b ∧ Q then bn (D u.1.val u.2.val) else 0) =
      if a < m ∧ b < n ∧ Q then bn (D a b) else 0 := by
  by_cases h : a < m ∧ b < n ∧ Q
  · rw [if_pos h, Finset.sum_eq_single (⟨⟨a, h.1⟩, ⟨b, h.2.1⟩⟩ : Fin m × Fin n)]
    · simp [h.2.2]
    · intro u _ hu
      rw [if_neg]
      rintro ⟨h1, h2, -⟩
      exact hu (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨by have := u.1.isLt; omega, by have := u.2.isLt; omega, h3⟩

theorem adj_key (x y i j e : ℕ) :
    (if ((i + 1 = x ∨ x + 1 = i) ∧ j = y) ∨ ((j + 1 = y ∨ y + 1 = j) ∧ i = x) then e else 0) =
      (if x = i - 1 ∧ y = j ∧ 0 < i then e else 0) + (if x = i + 1 ∧ y = j then e else 0) +
        (if x = i ∧ y = j - 1 ∧ 0 < j then e else 0) + (if x = i ∧ y = j + 1 then e else 0) := by
  split_ifs <;> omega

/-- The neighbour count of the graph `G_{m,n}` agrees with the arithmetic count `cnt`. -/
theorem card_eq_cnt (m n : ℕ) (D : ℕ → ℕ → Bool) (v : Fin m × Fin n) :
    ((gridGraph m n).neighborFinset v ∩ toFin m n D).card = cnt m n D v.1.val v.2.val := by
  have h1 : (gridGraph m n).neighborFinset v ∩ toFin m n D =
      univ.filter (fun u => (gridGraph m n).Adj v u ∧ D u.1.val u.2.val = true) := by
    ext u
    simp [toFin, SimpleGraph.mem_neighborFinset]
  have h2 : ∀ u : Fin m × Fin n,
      (if (gridGraph m n).Adj v u ∧ D u.1.val u.2.val = true then 1 else 0) =
        (if u.1.val = v.1.val - 1 ∧ u.2.val = v.2.val ∧ 0 < v.1.val then
            bn (D u.1.val u.2.val) else 0) +
          (if u.1.val = v.1.val + 1 ∧ u.2.val = v.2.val then bn (D u.1.val u.2.val) else 0) +
          (if u.1.val = v.1.val ∧ u.2.val = v.2.val - 1 ∧ 0 < v.2.val then
            bn (D u.1.val u.2.val) else 0) +
          (if u.1.val = v.1.val ∧ u.2.val = v.2.val + 1 then bn (D u.1.val u.2.val) else 0) := by
    intro u
    rw [← adj_key]
    simp only [gridGraph_adj]
    cases D u.1.val u.2.val <;> simp
  rw [h1, card_filter]
  simp only [h2, sum_add_distrib]
  rw [sum_point' m n D (v.1.val - 1) v.2.val (0 < v.1.val), sum_point m n D (v.1.val + 1) v.2.val,
    sum_point' m n D v.1.val (v.2.val - 1) (0 < v.2.val), sum_point m n D v.1.val (v.2.val + 1)]
  unfold cnt
  have := v.1.isLt
  have := v.2.isLt
  split_ifs <;> omega

/-- The arithmetic predicate `Eff` is exactly 1,2-efficiency in `G_{m,n}`. -/
theorem is12EfficientSet_toFin_iff (m n : ℕ) (D : ℕ → ℕ → Bool) :
    Is12EfficientSet (gridGraph m n) (toFin m n D) ↔ Eff m n D := by
  constructor
  · intro h i hi j hj
    have h1 := (h (⟨i, hi⟩, ⟨j, hj⟩)).1
    have h2 := (h (⟨i, hi⟩, ⟨j, hj⟩)).2
    simp only [card_eq_cnt, mem_toFin] at h1 h2
    by_cases hD : D i j = true
    · have := h2 hD
      rw [hD, bn_true]
      exact ⟨this, by omega⟩
    · have := h1 hD
      exact ⟨by omega, by omega⟩
  · intro h v
    have hv := h v.1.val v.1.isLt v.2.val v.2.isLt
    rw [card_eq_cnt, mem_toFin]
    constructor
    · intro hD
      simp only [Bool.not_eq_true] at hD
      rw [hD, bn_false] at hv
      omega
    · intro _
      exact hv.1

theorem is12Efficient_iff (m n : ℕ) : Is12Efficient m n ↔ ∃ D, Eff m n D := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨ofFin S, (is12EfficientSet_toFin_iff m n _).1 ?_⟩
    rwa [toFin_ofFin]
  · rintro ⟨D, hD⟩
    exact ⟨toFin m n D, (is12EfficientSet_toFin_iff m n D).2 hD⟩

/-! ## Transposition -/

/-- The transpose of a set of cells. -/
def tr (D : ℕ → ℕ → Bool) (i j : ℕ) : Bool := D j i

theorem eff_tr {m n : ℕ} {D : ℕ → ℕ → Bool} (h : Eff m n D) : Eff n m (tr D) := by
  intro i hi j hj
  have hs := h j hj i hi
  unfold cnt at hs ⊢
  simp only [tr]
  split_ifs at hs ⊢ <;> omega

/-- `G_{m,n} ≅ G_{n,m}`: transposing the grid. -/
theorem is12Efficient_comm (m n : ℕ) : Is12Efficient m n ↔ Is12Efficient n m := by
  rw [is12Efficient_iff, is12Efficient_iff]
  exact ⟨fun ⟨D, hD⟩ => ⟨tr D, eff_tr hD⟩, fun ⟨D, hD⟩ => ⟨tr D, eff_tr hD⟩⟩

/-! ## The word `0110` -/

/-- The period-4 word `w = 0110 0110 …`: `w s` holds iff `s ≡ 1, 2 (mod 4)`. -/
def w (s : ℕ) : Bool := decide (s % 4 = 1 ∨ s % 4 = 2)

theorem bn_w (s : ℕ) : bn (w s) = if s % 4 = 1 ∨ s % 4 = 2 then 1 else 0 := by
  unfold w
  by_cases h : s % 4 = 1 ∨ s % 4 = 2
  · rw [if_pos h, decide_eq_true h, bn_true]
  · rw [if_neg h, decide_eq_false h, bn_false]

/-! ## Row extension -/

/-- Rows `0..m` of `D`, then an empty row `m+1`, then row `m+2` given by `w (j + ψ + 2)`. -/
def extRows (m ψ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if i ≤ m then D i j else if i = m + 2 then w (j + ψ + 2) else false

theorem extRows_old (m ψ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) (h : i ≤ m) :
    extRows m ψ D i j = D i j := by
  unfold extRows
  rw [if_pos h]

theorem extRows_gap (m ψ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) (h : i = m + 1) :
    extRows m ψ D i j = false := by
  unfold extRows
  rw [if_neg (show ¬ i ≤ m by omega), if_neg (show ¬ i = m + 2 by omega)]

theorem extRows_new (m ψ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) (h : i = m + 2) :
    extRows m ψ D i j = w (j + ψ + 2) := by
  unfold extRows
  rw [if_neg (show ¬ i ≤ m by omega), if_pos h]

theorem two_row_core {m n ψ : ℕ} {D : ℕ → ℕ → Bool} (hn : n % 2 = 0) (hψ : ψ % 2 = 0)
    (hD : Eff (m + 1) n D) (hrow : ∀ j < n, D m j = w (j + ψ)) :
    Eff (m + 1 + 2) n (extRows m ψ D) := by
  have hrow' : ∀ x y, x = m → y < n → D x y = w (y + ψ) := by
    intro x y hx hy
    rw [hx]
    exact hrow y hy
  intro i hi j hj
  rcases (show i < m ∨ i = m ∨ i = m + 1 ∨ i = m + 2 by omega) with _ | _ | _ | _
  · have hs := hD i (by omega) j hj
    unfold cnt at hs ⊢
    simp (disch := omega) only [extRows_old, if_pos] at hs ⊢
    split_ifs at hs ⊢ <;> omega
  · have hs := hD i (by omega) j hj
    unfold cnt at hs ⊢
    simp (disch := omega) only [extRows_old, extRows_gap, bn_false, if_pos, if_neg] at hs ⊢
    split_ifs at hs ⊢ <;> omega
  · unfold cnt
    simp (disch := omega) only [extRows_old, extRows_gap, extRows_new, hrow', bn_w, bn_false,
      if_pos]
    split_ifs <;> omega
  · unfold cnt
    simp (disch := omega) only [extRows_old, extRows_gap, extRows_new, bn_w, bn_false,
      if_pos, if_neg]
    split_ifs <;> omega

/-- Arithmetic form of `two_row_extension`. -/
theorem two_row_step {m n ψ : ℕ} {D : ℕ → ℕ → Bool} (hm : 1 ≤ m) (hn : n % 2 = 0)
    (hψ : ψ % 2 = 0) (hD : Eff m n D) (hrow : ∀ j < n, D (m - 1) j = w (j + ψ)) :
    Eff (m + 2) n (extRows (m - 1) ψ D) ∧
      ∀ j < n, extRows (m - 1) ψ D (m + 1) j = w (j + ψ + 2) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hrow ⊢
  exact ⟨two_row_core hn hψ hD hrow, fun j _ => extRows_new m ψ D _ j (by omega)⟩

/-- The single row `A_n = w` on `G_{1,n}`. -/
def row0 (i j : ℕ) : Bool := if i = 0 then w j else false

theorem row0_eff {n : ℕ} (hn : n % 2 = 0) : Eff 1 n row0 := by
  have h0 : ∀ x y, x = 0 → row0 x y = w y := by
    intro x y hx
    unfold row0
    rw [if_pos hx]
  intro i hi j hj
  unfold cnt
  simp (disch := omega) only [h0, bn_w, if_pos, if_neg]
  split_ifs <;> omega

theorem row0_bottom (n : ℕ) : ∀ j < n, row0 (1 - 1) j = w (j + 0) := by
  intro j _
  simp [row0]

theorem rows_iter {n : ℕ} (hn : n % 2 = 0) :
    ∀ (k h : ℕ) (D : ℕ → ℕ → Bool) (ψ : ℕ), 1 ≤ h → ψ % 2 = 0 → Eff h n D →
      (∀ j < n, D (h - 1) j = w (j + ψ)) → ∃ E, Eff (h + 2 * k) n E := by
  intro k
  induction k with
  | zero =>
    intro h D ψ _ _ hD _
    exact ⟨D, by simpa using hD⟩
  | succ k ih =>
    intro h D ψ hh hψ hD hrow
    obtain ⟨h1, h2⟩ := two_row_step hh hn hψ hD hrow
    obtain ⟨E, hE⟩ := ih (h + 2) _ (ψ + 2) (by omega) (by omega) h1 (fun j hj => by
      rw [show h + 2 - 1 = h + 1 by omega, h2 j hj, Nat.add_assoc])
    exact ⟨E, by rwa [show h + 2 * (k + 1) = h + 2 + 2 * k by ring]⟩

/-! ## Frame extension -/

/-- Position of a boundary cell of `G_{A,B}` on the clockwise boundary cycle starting at
`(0, 0)` and running along row `0`. -/
def pos (A B i j : ℕ) : ℕ :=
  if i = 0 then j
  else if j + 1 = B then B - 1 + i
  else if i + 1 = A then (B - 1) + (A - 1) + (B - 1 - j)
  else 2 * (B - 1) + (A - 1) + (A - 1 - i)

theorem pos_top (A B i j : ℕ) (h : i = 0) : pos A B i j = j := by
  unfold pos
  rw [if_pos h]

theorem pos_right (A B i j : ℕ) (h : j + 1 = B) : pos A B i j = B - 1 + i := by
  unfold pos
  split_ifs <;> omega

theorem pos_bot (A B i j : ℕ) (h0 : i ≠ 0) (h : i + 1 = A) (hj : j + 1 ≤ B) :
    pos A B i j = (B - 1) + (A - 1) + (B - 1 - j) := by
  unfold pos
  split_ifs <;> omega

theorem pos_left (A B i j : ℕ) (h0 : i ≠ 0) (hj : j = 0) (hB : 2 ≤ B) (hi : i + 1 ≤ A) :
    pos A B i j = 2 * (B - 1) + (A - 1) + (A - 1 - i) := by
  unfold pos
  split_ifs <;> omega

/-! The value of `w` at a boundary position depends only on the position mod 4; these forms
avoid truncated subtraction. -/

theorem wpos_top (A B i j φ : ℕ) (h : i = 0) : w (pos A B i j + φ) = w (j + φ) := by
  rw [pos_top A B i j h]

theorem wpos_right (A B i j φ : ℕ) (h : j + 1 = B) :
    w (pos A B i j + φ) = w (B + 3 + i + φ) := by
  rw [pos_right A B i j h]
  unfold w
  rw [decide_eq_decide]
  constructor <;> intro h' <;> omega

theorem wpos_bot (A B i j φ : ℕ) (h0 : i ≠ 0) (h : i + 1 = A) (hj : j + 1 ≤ B) :
    w (pos A B i j + φ) = w (2 * B + A + 1 + 3 * j + φ) := by
  rw [pos_bot A B i j h0 h hj]
  unfold w
  rw [decide_eq_decide]
  constructor <;> intro h' <;> omega

theorem wpos_left (A B i j φ : ℕ) (h0 : i ≠ 0) (hj : j = 0) (hB : 2 ≤ B) (hi : i + 1 ≤ A) :
    w (pos A B i j + φ) = w (2 * B + 2 * A + 3 * i + φ) := by
  rw [pos_left A B i j h0 hj hB hi]
  unfold w
  rw [decide_eq_decide]
  constructor <;> intro h' <;> omega

/-- `D` is ringed with phase `φ` on `G_{a,b}`: the boundary cycle has length divisible by 4 and
the boundary cell at position `s` lies in `D` iff `w (s + φ)`. -/
def Ringed (a b φ : ℕ) (D : ℕ → ℕ → Bool) : Prop :=
  (a + b) % 2 = 0 ∧ ∀ i < a, ∀ j < b, (i = 0 ∨ i + 1 = a ∨ j = 0 ∨ j + 1 = b) →
    D i j = w (pos a b i j + φ)

instance (a b φ : ℕ) (D : ℕ → ℕ → Bool) : Decidable (Ringed a b φ D) :=
  inferInstanceAs (Decidable ((a + b) % 2 = 0 ∧ ∀ i < a, ∀ j < b,
    (i = 0 ∨ i + 1 = a ∨ j = 0 ∨ j + 1 = b) → D i j = w (pos a b i j + φ)))

/-- `D` shifted by `(2, 2)` inside `G_{a+4,b+4}`, an empty second ring, and the word `w` with
phase `φ` on the outer boundary. -/
def frameSet (a b φ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if 2 ≤ i ∧ i < a + 2 ∧ 2 ≤ j ∧ j < b + 2 then D (i - 2) (j - 2)
  else if i = 0 ∨ i = a + 3 ∨ j = 0 ∨ j = b + 3 then w (pos (a + 4) (b + 4) i j + φ)
  else false

theorem fs_in (a b φ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) (h1 : 2 ≤ i) (h2 : i < a + 2)
    (h3 : 2 ≤ j) (h4 : j < b + 2) : frameSet a b φ D i j = D (i - 2) (j - 2) := by
  unfold frameSet
  rw [if_pos (show 2 ≤ i ∧ i < a + 2 ∧ 2 ≤ j ∧ j < b + 2 from ⟨h1, h2, h3, h4⟩)]

theorem fs_ring (a b φ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ a + 2)
    (h3 : 1 ≤ j) (h4 : j ≤ b + 2) (h5 : i = 1 ∨ i = a + 2 ∨ j = 1 ∨ j = b + 2) :
    frameSet a b φ D i j = false := by
  unfold frameSet
  rw [if_neg (show ¬ (2 ≤ i ∧ i < a + 2 ∧ 2 ≤ j ∧ j < b + 2) by omega),
    if_neg (show ¬ (i = 0 ∨ i = a + 3 ∨ j = 0 ∨ j = b + 3) by omega)]

theorem fs_bd (a b φ : ℕ) (D : ℕ → ℕ → Bool) (i j : ℕ)
    (h : i = 0 ∨ i = a + 3 ∨ j = 0 ∨ j = b + 3) :
    frameSet a b φ D i j = w (pos (a + 4) (b + 4) i j + φ) := by
  unfold frameSet
  rw [if_neg (show ¬ (2 ≤ i ∧ i < a + 2 ∧ 2 ≤ j ∧ j < b + 2) by omega), if_pos h]

theorem frame_ringed {a b φ : ℕ} {D : ℕ → ℕ → Bool} (hR : Ringed a b φ D) :
    Ringed (a + 4) (b + 4) φ (frameSet a b φ D) :=
  ⟨by have := hR.1; omega, fun i _ j _ h => fs_bd a b φ D i j (by omega)⟩

theorem frame_inner {a b φ : ℕ} {D : ℕ → ℕ → Bool} (hD : Eff a b D) {i j : ℕ}
    (hin : 2 ≤ i ∧ i < a + 2 ∧ 2 ≤ j ∧ j < b + 2) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hin
  have hs := hD (i - 2) (by omega) (j - 2) (by omega)
  have hu : bn (frameSet a b φ D (i - 1) j) =
      if 0 < i - 2 then bn (D (i - 2 - 1) (j - 2)) else 0 := by
    by_cases h : 0 < i - 2
    · rw [if_pos h, fs_in a b φ D (i - 1) j (by omega) (by omega) h3 h4,
        show i - 1 - 2 = i - 2 - 1 by omega]
    · rw [if_neg h, fs_ring a b φ D (i - 1) j (by omega) (by omega) (by omega) (by omega)
        (by omega), bn_false]
  have hd : bn (frameSet a b φ D (i + 1) j) =
      if i - 2 + 1 < a then bn (D (i - 2 + 1) (j - 2)) else 0 := by
    by_cases h : i - 2 + 1 < a
    · rw [if_pos h, fs_in a b φ D (i + 1) j (by omega) (by omega) h3 h4,
        show i + 1 - 2 = i - 2 + 1 by omega]
    · rw [if_neg h, fs_ring a b φ D (i + 1) j (by omega) (by omega) (by omega) (by omega)
        (by omega), bn_false]
  have hl : bn (frameSet a b φ D i (j - 1)) =
      if 0 < j - 2 then bn (D (i - 2) (j - 2 - 1)) else 0 := by
    by_cases h : 0 < j - 2
    · rw [if_pos h, fs_in a b φ D i (j - 1) h1 h2 (by omega) (by omega),
        show j - 1 - 2 = j - 2 - 1 by omega]
    · rw [if_neg h, fs_ring a b φ D i (j - 1) (by omega) (by omega) (by omega) (by omega)
        (by omega), bn_false]
  have hr : bn (frameSet a b φ D i (j + 1)) =
      if j - 2 + 1 < b then bn (D (i - 2) (j - 2 + 1)) else 0 := by
    by_cases h : j - 2 + 1 < b
    · rw [if_pos h, fs_in a b φ D i (j + 1) h1 h2 (by omega) (by omega),
        show j + 1 - 2 = j - 2 + 1 by omega]
    · rw [if_neg h, fs_ring a b φ D i (j + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega), bn_false]
  have ho : frameSet a b φ D i j = D (i - 2) (j - 2) := fs_in a b φ D i j h1 h2 h3 h4
  unfold cnt at hs ⊢
  rw [hu, hd, hl, hr, ho, if_pos (show 0 < i by omega), if_pos (show i + 1 < a + 4 by omega),
    if_pos (show 0 < j by omega), if_pos (show j + 1 < b + 4 by omega)]
  exact hs

/-- Cells of row `0` of `G_{a+4,b+4}`. -/
theorem frame_cell_0 {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : (a + b) % 2 = 0)
    (hring : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ))
    {i j : ℕ} (hj : j < b + 4) (hi : i = 0) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  subst hi
  unfold cnt
  rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < b + 2) ∨ j = b + 2 ∨ j = b + 3 by omega)
    with rfl | rfl | _ | rfl | rfl <;>
  (simp (disch := omega) only [fs_in, fs_ring, fs_bd, hring, wpos_top, wpos_right,
      wpos_left, bn_false, if_pos, if_neg]
   simp only [bn_w]
   split_ifs <;> omega)

/-- Cells of row `1`. -/
theorem frame_cell_1 {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : (a + b) % 2 = 0)
    (hring : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ))
    {i j : ℕ} (hj : j < b + 4) (hi : i = 1) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  subst hi
  unfold cnt
  rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < b + 2) ∨ j = b + 2 ∨ j = b + 3 by omega)
    with rfl | rfl | _ | rfl | rfl <;>
  (simp (disch := omega) only [fs_in, fs_ring, fs_bd, hring, wpos_top, wpos_right,
      wpos_left, bn_false, if_pos, if_neg]
   simp only [bn_w]
   split_ifs <;> omega)

/-- Non-inner cells of row `2`. -/
theorem frame_cell_2 {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : (a + b) % 2 = 0)
    (hring : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ))
    {i j : ℕ} (hj : j = 0 ∨ j = 1 ∨ j = b + 2 ∨ j = b + 3) (hi : i = 2) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  subst hi
  unfold cnt
  rcases hj with rfl | rfl | rfl | rfl <;>
  (simp (disch := omega) only [fs_in, fs_ring, fs_bd, hring, wpos_top, wpos_right,
      wpos_left, bn_false, if_pos, if_neg]
   simp only [bn_w]
   split_ifs <;> omega)

/-- Non-inner cells of rows `3..a+1`. -/
theorem frame_cell_mid {a b φ : ℕ} {D : ℕ → ℕ → Bool} (hb : 2 ≤ b)
    (hab : (a + b) % 2 = 0)
    (hring : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ))
    {i j : ℕ} (hj : j = 0 ∨ j = 1 ∨ j = b + 2 ∨ j = b + 3) (hi : 3 ≤ i ∧ i < a + 2) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  unfold cnt
  rcases hj with rfl | rfl | rfl | rfl <;>
  (simp (disch := omega) only [fs_in, fs_ring, fs_bd, hring, wpos_top, wpos_right,
      wpos_left, bn_false, if_pos, if_neg]
   simp only [bn_w]
   split_ifs <;> omega)

/-- Cells of row `a+2`. -/
theorem frame_cell_a2 {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : (a + b) % 2 = 0)
    (hring : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ))
    {i j : ℕ} (hj : j < b + 4) (hi : i = a + 2) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  subst hi
  unfold cnt
  rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < b + 2) ∨ j = b + 2 ∨ j = b + 3 by omega)
    with rfl | rfl | _ | rfl | rfl <;>
  (simp (disch := omega) only [fs_in, fs_ring, fs_bd, hring, wpos_top, wpos_right, wpos_bot,
      wpos_left, bn_false, if_pos, if_neg]
   simp only [bn_w]
   split_ifs <;> omega)

/-- Cells of row `a+3`. -/
theorem frame_cell_a3 {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : (a + b) % 2 = 0)
    (hring : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ))
    {i j : ℕ} (hj : j < b + 4) (hi : i = a + 3) :
    cnt (a + 4) (b + 4) (frameSet a b φ D) i j ≤ 1 ∧
      1 ≤ cnt (a + 4) (b + 4) (frameSet a b φ D) i j + bn (frameSet a b φ D i j) := by
  subst hi
  unfold cnt
  rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < b + 2) ∨ j = b + 2 ∨ j = b + 3 by omega)
    with rfl | rfl | _ | rfl | rfl <;>
  (simp (disch := omega) only [fs_in, fs_ring, fs_bd, hring, wpos_top, wpos_right, wpos_bot,
      wpos_left, bn_false, if_pos, if_neg]
   simp only [bn_w]
   split_ifs <;> omega)

theorem frame_core {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hR : Ringed a b φ D) (hD : Eff a b D) : Eff (a + 4) (b + 4) (frameSet a b φ D) := by
  obtain ⟨hab, hring⟩ := hR
  have hring' : ∀ x y, x < a → y < b → (x = 0 ∨ x + 1 = a ∨ y = 0 ∨ y + 1 = b) →
      D x y = w (pos a b x y + φ) := fun x y hx hy h => hring x hx y hy h
  intro i hi j hj
  by_cases hin : 2 ≤ i ∧ i < a + 2 ∧ 2 ≤ j ∧ j < b + 2
  · exact frame_inner hD hin
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i < a + 2) ∨ i = a + 2 ∨ i = a + 3 by omega)
      with h | h | h | h | h | h
    · exact frame_cell_0 ha hb hab hring' hj h
    · exact frame_cell_1 ha hb hab hring' hj h
    · exact frame_cell_2 ha hb hab hring' (by omega) h
    · exact frame_cell_mid hb hab hring' (by omega) h
    · exact frame_cell_a2 ha hb hab hring' hj h
    · exact frame_cell_a3 ha hb hab hring' hj h

theorem frame_iter {a b φ : ℕ} {D : ℕ → ℕ → Bool} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hR : Ringed a b φ D) (hD : Eff a b D) (t : ℕ) :
    ∃ E, Ringed (a + 4 * t) (b + 4 * t) φ E ∧ Eff (a + 4 * t) (b + 4 * t) E := by
  induction t with
  | zero => exact ⟨D, by simpa using hR, by simpa using hD⟩
  | succ t ih =>
    obtain ⟨E, hE1, hE2⟩ := ih
    refine ⟨frameSet (a + 4 * t) (b + 4 * t) φ E, ?_, ?_⟩
    · rw [show a + 4 * (t + 1) = a + 4 * t + 4 by ring, show b + 4 * (t + 1) = b + 4 * t + 4 by ring]
      exact frame_ringed hE1
    · rw [show a + 4 * (t + 1) = a + 4 * t + 4 by ring, show b + 4 * (t + 1) = b + 4 * t + 4 by ring]
      exact frame_core (by omega) (by omega) hE1 hE2

/-- The bottom row of a ringed set follows `w` with an even phase when `A + φ` is even. -/
theorem ringed_bottom {A B φ : ℕ} {D : ℕ → ℕ → Bool} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hR : Ringed A B φ D) (hAφ : (A + φ) % 2 = 0) :
    ∃ ψ, ψ % 2 = 0 ∧ ∀ j < B, D (A - 1) j = w (j + ψ) := by
  refine ⟨(18 - (2 * B + A + φ) % 4) % 4, by omega, fun j hj => ?_⟩
  rw [hR.2 (A - 1) (by omega) j hj (by omega), pos_bot A B (A - 1) j (by omega) (by omega)
    (by omega)]
  unfold w
  rw [decide_eq_decide]
  constructor <;> intro h <;> omega

/-! ## Starting sets -/

/-- The indicator of a list of cells. -/
def ofList (L : List (ℕ × ℕ)) (i j : ℕ) : Bool := decide ((i, j) ∈ L)

/-- Starting set on `G_{2,2}` (ringed with phase 0). -/
def B22 : ℕ → ℕ → Bool := ofList [(0, 1), (1, 1)]

/-- Starting set on `G_{2,4}` (ringed with phase 2). -/
def B24 : ℕ → ℕ → Bool := ofList [(0, 0), (1, 0), (0, 3), (1, 3)]

/-- Starting set on `G_{5,5}` (ringed with phase 1). -/
def B55 : ℕ → ℕ → Bool :=
  ofList [(0, 0), (0, 1), (0, 4), (1, 4), (2, 2), (3, 0), (4, 0), (4, 3), (4, 4)]

theorem B22_eff : Eff 2 2 B22 := by decide +kernel
theorem B22_ringed : Ringed 2 2 0 B22 := by decide +kernel
theorem B24_eff : Eff 2 4 B24 := by decide +kernel
theorem B24_ringed : Ringed 2 4 2 B24 := by decide +kernel
theorem B55_eff : Eff 5 5 B55 := by decide +kernel
theorem B55_ringed : Ringed 5 5 1 B55 := by decide +kernel

/-! ## Graph-level forms of the two extension lemmas -/

/-- The bottom row of `S` (row `m - 1`) follows the word `w` with phase `ψ`. -/
def BottomRowPattern {m n : ℕ} (S : Finset (Fin m × Fin n)) (ψ : ℕ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), i.val + 1 = m → ((i, j) ∈ S ↔ w (j.val + ψ) = true)

/-- The boundary cycle of `G_{a,b}` has length divisible by 4 and, read clockwise from the
corner `(0, 0)`, the cell at position `s` lies in `S` iff `w (s + φ)`. -/
def BoundaryPattern {a b : ℕ} (S : Finset (Fin a × Fin b)) (φ : ℕ) : Prop :=
  (a + b) % 2 = 0 ∧ ∀ (i : Fin a) (j : Fin b),
    (i.val = 0 ∨ i.val + 1 = a ∨ j.val = 0 ∨ j.val + 1 = b) →
      ((i, j) ∈ S ↔ w (pos a b i.val j.val + φ) = true)

theorem bottom_toFin {m n ψ : ℕ} (hm : 1 ≤ m) (D : ℕ → ℕ → Bool) :
    BottomRowPattern (toFin m n D) ψ ↔ ∀ j < n, D (m - 1) j = w (j + ψ) := by
  constructor
  · intro h j hj
    have := h ⟨m - 1, by omega⟩ ⟨j, hj⟩ (by show m - 1 + 1 = m; omega)
    rw [mem_toFin] at this
    exact Bool.eq_iff_iff.2 this
  · intro h i j hi
    simp only [mem_toFin]
    rw [show (i : ℕ) = m - 1 by omega, h j.val j.isLt]

theorem boundary_toFin {a b φ : ℕ} (D : ℕ → ℕ → Bool) :
    BoundaryPattern (toFin a b D) φ ↔ Ringed a b φ D := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun i hi j hj hij => ?_⟩
    have := h ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [mem_toFin] at this
    exact Bool.eq_iff_iff.2 this
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun i j hij => ?_⟩
    simp only [mem_toFin]
    rw [h i.val i.isLt j.val j.isLt hij]

/-- **Two-row extension.** If `n` is even and a 1,2-efficient set of `G_{m,n}` has bottom row
following `w` with even phase `ψ` (the pattern `0110…` for `ψ ≡ 0` and its complement for
`ψ ≡ 2 (mod 4)`), then `G_{m+2,n}` has a 1,2-efficient set whose bottom row follows the
complementary pattern `ψ + 2`. -/
theorem two_row_extension {m n ψ : ℕ} (hm : 1 ≤ m) (hn : Even n) (hψ : ψ % 2 = 0)
    (S : Finset (Fin m × Fin n)) (hS : Is12EfficientSet (gridGraph m n) S)
    (hrow : BottomRowPattern S ψ) :
    ∃ S' : Finset (Fin (m + 2) × Fin n),
      Is12EfficientSet (gridGraph (m + 2) n) S' ∧ BottomRowPattern S' (ψ + 2) := by
  rw [← toFin_ofFin S] at hS hrow
  rw [is12EfficientSet_toFin_iff] at hS
  rw [bottom_toFin hm] at hrow
  obtain ⟨h1, h2⟩ := two_row_step hm (Nat.even_iff.mp hn) hψ hS hrow
  refine ⟨toFin (m + 2) n (extRows (m - 1) ψ (ofFin S)),
    (is12EfficientSet_toFin_iff _ _ _).2 h1, ?_⟩
  rw [bottom_toFin (by omega)]
  intro j hj
  rw [show m + 2 - 1 = m + 1 by omega, h2 j hj, Nat.add_assoc]

/-- Iterating `two_row_extension`: `G_{m+2k,n}` is 1,2-efficient for every `k`. -/
theorem two_row_extension_iter {m n ψ : ℕ} (hm : 1 ≤ m) (hn : Even n) (hψ : ψ % 2 = 0)
    (S : Finset (Fin m × Fin n)) (hS : Is12EfficientSet (gridGraph m n) S)
    (hrow : BottomRowPattern S ψ) (k : ℕ) : Is12Efficient (m + 2 * k) n := by
  rw [← toFin_ofFin S] at hS hrow
  rw [is12EfficientSet_toFin_iff] at hS
  rw [bottom_toFin hm] at hrow
  rw [is12Efficient_iff]
  exact rows_iter (Nat.even_iff.mp hn) k m _ ψ hm hψ hS hrow

/-- **Frame extension.** If a 1,2-efficient set of `G_{a,b}` (`a, b ≥ 2`) has clockwise boundary
following `w` with phase `φ`, then `G_{a+4,b+4}` has a 1,2-efficient set with the same
boundary property. -/
theorem frame_extension {a b φ : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (Fin a × Fin b))
    (hS : Is12EfficientSet (gridGraph a b) S) (hR : BoundaryPattern S φ) :
    ∃ S' : Finset (Fin (a + 4) × Fin (b + 4)),
      Is12EfficientSet (gridGraph (a + 4) (b + 4)) S' ∧ BoundaryPattern S' φ := by
  rw [← toFin_ofFin S] at hS hR
  rw [is12EfficientSet_toFin_iff] at hS
  rw [boundary_toFin] at hR
  exact ⟨toFin (a + 4) (b + 4) (frameSet a b φ (ofFin S)),
    (is12EfficientSet_toFin_iff _ _ _).2 (frame_core ha hb hR hS),
    (boundary_toFin _).2 (frame_ringed hR)⟩

/-- Iterating `frame_extension`: `G_{a+4k,b+4k}` has such a set for every `k`. -/
theorem frame_extension_iter {a b φ : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (Fin a × Fin b))
    (hS : Is12EfficientSet (gridGraph a b) S) (hR : BoundaryPattern S φ) (k : ℕ) :
    ∃ S' : Finset (Fin (a + 4 * k) × Fin (b + 4 * k)),
      Is12EfficientSet (gridGraph (a + 4 * k) (b + 4 * k)) S' ∧ BoundaryPattern S' φ := by
  rw [← toFin_ofFin S] at hS hR
  rw [is12EfficientSet_toFin_iff] at hS
  rw [boundary_toFin] at hR
  obtain ⟨E, hE1, hE2⟩ := frame_iter ha hb hR hS k
  exact ⟨toFin _ _ E, (is12EfficientSet_toFin_iff _ _ _).2 hE2, (boundary_toFin _).2 hE1⟩

/-- The starting sets as `Finset`s of the graphs `G_{2,2}`, `G_{2,4}`, `G_{5,5}`. -/
theorem starting_sets :
    (Is12EfficientSet (gridGraph 2 2) (toFin 2 2 B22) ∧ BoundaryPattern (toFin 2 2 B22) 0) ∧
    (Is12EfficientSet (gridGraph 2 4) (toFin 2 4 B24) ∧ BoundaryPattern (toFin 2 4 B24) 2) ∧
    (Is12EfficientSet (gridGraph 5 5) (toFin 5 5 B55) ∧ BoundaryPattern (toFin 5 5 B55) 1) :=
  ⟨⟨(is12EfficientSet_toFin_iff _ _ _).2 B22_eff, (boundary_toFin _).2 B22_ringed⟩,
    ⟨(is12EfficientSet_toFin_iff _ _ _).2 B24_eff, (boundary_toFin _).2 B24_ringed⟩,
    ⟨(is12EfficientSet_toFin_iff _ _ _).2 B55_eff, (boundary_toFin _).2 B55_ringed⟩⟩

/-! ## Assembling all grids with an even side -/

theorem even_base {n : ℕ} (hn2 : 2 ≤ n) (hn : n % 2 = 0) :
    ∃ h, 1 ≤ h ∧ h ≤ n ∧ h % 2 = 0 ∧
      ∃ D ψ, ψ % 2 = 0 ∧ Eff h n D ∧ ∀ j < n, D (h - 1) j = w (j + ψ) := by
  rcases (show n % 4 = 2 ∨ n % 4 = 0 by omega) with h4 | h4
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 + 4 * t := ⟨n / 4, by omega⟩
    obtain ⟨E, hR, hE⟩ := frame_iter (by norm_num) (by norm_num) B22_ringed B22_eff t
    obtain ⟨ψ, hψ, hrow⟩ := ringed_bottom (by omega) (by omega) hR (by omega)
    exact ⟨2 + 4 * t, by omega, le_refl _, by omega, E, ψ, hψ, hE, hrow⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4 + 4 * t := ⟨n / 4 - 1, by omega⟩
    obtain ⟨E, hR, hE⟩ := frame_iter (by norm_num) (by norm_num) B24_ringed B24_eff t
    obtain ⟨ψ, hψ, hrow⟩ := ringed_bottom (by omega) (by omega) hR (by omega)
    exact ⟨2 + 4 * t, by omega, by omega, by omega, E, ψ, hψ, hE, hrow⟩

theorem eff_even_width {m n : ℕ} (hm : 1 ≤ m) (hn2 : 2 ≤ n) (hn : n % 2 = 0)
    (hc : m % 2 = 1 ∨ n ≤ m) : ∃ D, Eff m n D := by
  by_cases hm2 : m % 2 = 1
  · obtain ⟨E, hE⟩ := rows_iter hn ((m - 1) / 2) 1 row0 0 le_rfl rfl (row0_eff hn) (row0_bottom n)
    exact ⟨E, by rwa [show 1 + 2 * ((m - 1) / 2) = m by omega] at hE⟩
  · obtain ⟨h, hh1, hhn, hh2, D, ψ, hψ, hD, hrow⟩ := even_base hn2 hn
    obtain ⟨E, hE⟩ := rows_iter hn ((m - h) / 2) h D ψ hh1 hψ hD hrow
    exact ⟨E, by rwa [show h + 2 * ((m - h) / 2) = m by omega] at hE⟩

theorem eff_of_even_side {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m % 2 = 0 ∨ n % 2 = 0) :
    ∃ D, Eff m n D := by
  by_cases hn2 : n % 2 = 0
  · by_cases hc : m % 2 = 1 ∨ n ≤ m
    · exact eff_even_width hm (by omega) hn2 hc
    · obtain ⟨D, hD⟩ := eff_even_width (m := n) (n := m) hn (by omega) (by omega) (by omega)
      exact ⟨tr D, eff_tr hD⟩
  · obtain ⟨D, hD⟩ := eff_even_width (m := n) (n := m) hn (by omega) (by omega) (by omega)
    exact ⟨tr D, eff_tr hD⟩

theorem eff_square (k : ℕ) : ∃ D, Eff (4 * k + 1) (4 * k + 1) D := by
  cases k with
  | zero => exact ⟨fun _ _ => true, by decide +kernel⟩
  | succ t =>
    obtain ⟨E, -, hE⟩ := frame_iter (by norm_num) (by norm_num) B55_ringed B55_eff t
    exact ⟨E, by rwa [show 4 * (t + 1) + 1 = 5 + 4 * t by ring]⟩

/-! ## The conjectures and problems of Hedetniemi et al. -/

/-- **Conjecture 7.3.** For all `m, n ≥ 1`, `G_{m,n}` is 1,2-efficient if either `m` or `n` is
even. -/
theorem hedetniemi_conjecture_7_3 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Even m ∨ Even n) :
    Is12Efficient m n := by
  rw [is12Efficient_iff]
  apply eff_of_even_side hm hn
  rcases h with h | h
  · exact Or.inl (Nat.even_iff.mp h)
  · exact Or.inr (Nat.even_iff.mp h)

/-- **Conjecture 7.2.** For all `m, n ≥ 1`, `G_{2m,2n}` is 1,2-efficient. -/
theorem hedetniemi_conjecture_7_2 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Is12Efficient (2 * m) (2 * n) :=
  hedetniemi_conjecture_7_3 _ _ (by omega) (by omega) (Or.inl (even_two_mul m))

theorem hedetniemi_conjectures_7_2_and_7_3 :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Is12Efficient (2 * m) (2 * n)) ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (Even m ∨ Even n) → Is12Efficient m n) :=
  ⟨hedetniemi_conjecture_7_2, hedetniemi_conjecture_7_3⟩

/-- **Problem 6.1.** All even-by-even grid graphs `G_{2m,2n}` are 1,2-efficient. -/
theorem hedetniemi_problem_6_1 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Is12Efficient (2 * m) (2 * n) :=
  hedetniemi_conjecture_7_2 m n hm hn

/-- Every `G_{6,n}`, `n ≥ 1`, is 1,2-efficient. -/
theorem six_by_n (n : ℕ) (hn : 1 ≤ n) : Is12Efficient 6 n :=
  hedetniemi_conjecture_7_3 6 n (by norm_num) hn (Or.inl ⟨3, rfl⟩)

/-- **Problem 5.10.** `G_{6,7k+3}` and `G_{6,7k+5}` are 1,2-efficient for every `k`. -/
theorem hedetniemi_problem_5_10 (k : ℕ) :
    Is12Efficient 6 (7 * k + 3) ∧ Is12Efficient 6 (7 * k + 5) :=
  ⟨six_by_n _ (by omega), six_by_n _ (by omega)⟩

/-- **Conjecture 7.6.** `G_{4k+1,4k+1}` is 1,2-efficient for every `k` (the paper states
`k ≥ 1`; `k = 0` is `G_{1,1}`). -/
theorem hedetniemi_conjecture_7_6 (k : ℕ) : Is12Efficient (4 * k + 1) (4 * k + 1) :=
  (is12Efficient_iff _ _).2 (eff_square k)

theorem five_by_five : Is12Efficient 5 5 :=
  (is12Efficient_iff 5 5).2 ⟨B55, B55_eff⟩

/-- Conjecture 7.4 as stated: for odd `m = 3 + 4k`, `G_{m,n}` is 1,2-efficient iff
`n ∉ {3 + 4k + 2(j - 1) : 1 ≤ j ≤ 2(k + 1)}`. -/
def Conjecture74 : Prop :=
  ∀ k n : ℕ, 1 ≤ n → (Is12Efficient (3 + 4 * k) n ↔
    ¬ ∃ j, 1 ≤ j ∧ j ≤ 2 * (k + 1) ∧ n = 3 + 4 * k + 2 * (j - 1))

/-- Conjecture 7.5 as stated: for odd `m = 5 + 4k`, `G_{m,n}` is 1,2-efficient iff
`n ∉ {5 + 4k + 2(j - 1) : 1 ≤ j ≤ 2(k + 1) - 1}`. -/
def Conjecture75 : Prop :=
  ∀ k n : ℕ, 1 ≤ n → (Is12Efficient (5 + 4 * k) n ↔
    ¬ ∃ j, 1 ≤ j ∧ j ≤ 2 * (k + 1) - 1 ∧ n = 5 + 4 * k + 2 * (j - 1))

/-- Conjecture 7.4 is inconsistent: with `k = 1` it says `G_{7,11}` is not 1,2-efficient, with
`k = 2` it says `G_{11,7}` is, and the two graphs are isomorphic. -/
theorem hedetniemi_conjecture_7_4_inconsistent : ¬ Conjecture74 := by
  intro h
  have h7 : ¬ Is12Efficient 7 11 := fun he =>
    (h 1 11 (by norm_num)).1 he ⟨3, by norm_num, by norm_num, by norm_num⟩
  have h11 : Is12Efficient 11 7 :=
    (h 2 7 (by norm_num)).2 (by rintro ⟨j, -, -, hj⟩; omega)
  exact h7 ((is12Efficient_comm 11 7).1 h11)

/-- Conjecture 7.5 is false: with `k = 0` it says `G_{5,5}` is not 1,2-efficient. -/
theorem hedetniemi_conjecture_7_5_false : ¬ Conjecture75 := fun h =>
  (h 0 5 (by norm_num)).1 five_by_five ⟨1, by norm_num, by norm_num, by norm_num⟩

end HedetniemiGrid12Efficiency
