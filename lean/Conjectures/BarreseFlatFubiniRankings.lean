import Mathlib

/-!
# Flattened Fubini rankings: Conjectures 4.3 and 4.4 of Barrese–Elder–Harris–Simpson

K. Barrese, J. Elder, P. E. Harris, A. Simpson, *Enumerating flat Fubini rankings*,
Art Discrete Appl. Math. (accepted manuscript 1883, 2026), arXiv:2504.06466.

A Fubini ranking of `n` competitors is a word `w` of length `n` in which every entry equals one
plus the number of entries strictly smaller than it (`IsFubini`). Its runs are its maximal
strictly increasing factors (`runs`, characterized by `runs_spec`); `w` is flattened if the
leading terms of its runs are strictly increasing (`IsFlat`). `s n m` counts flattened Fubini
rankings of length `n` with `m` runs and `sTot n = ∑ₘ s n m` (the paper's `s_n`).

Main results:
* `conj_4_3_literal_false`, `conj_4_4_literal_false`: the printed statements fail at `n = 2`
  and `j = 2`.
* `theoremA`, `flatGF_eq`: the bivariate generating function of `s n m`.
* `conj_4_3_corrected`: `∑ sₙ xⁿ = 1 + x A(x)`, where `A` is the A338793 series;
  `conj_4_3_corrected_tsum`: `s_{n+1} = ∑_N 2^{-(N+1)} [xⁿ] ∏_{i=1}^{N} (1 + x(1+x)^i)`.
* `theoremB`: a flattened ranking with `m ≥ 1` runs has length at least `2m - 1`, and
  `s (2m-1) m = ∑ᵢ E₂(m-1, i) 2ⁱ` with `E₂` the second-order Eulerian numbers (A340556).
-/

open Finset

namespace BarreseFlatFubini

/-! ## Words, Fubini rankings and runs -/

/-- Words of length `n` over the alphabet `{0, …, N - 1}`. -/
def words : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, N => (range N ×ˢ words n N).image fun p => p.1 :: p.2

theorem words_succ (n N : ℕ) :
    words (n + 1) N = (range N ×ˢ words n N).image fun p => p.1 :: p.2 := rfl

theorem mem_words {n N : ℕ} {w : List ℕ} :
    w ∈ words n N ↔ w.length = n ∧ ∀ a ∈ w, a < N := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    rw [words_succ]
    cases w with
    | nil => simp
    | cons a w =>
      constructor
      · intro h
        obtain ⟨⟨b, v⟩, hbv, he⟩ := mem_image.1 h
        obtain ⟨hb, hv⟩ := mem_product.1 hbv
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hv1, hv2⟩ := ih.1 hv
        refine ⟨by simp [hv1], ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact mem_range.1 hb
        · exact hv2 x hx
      · rintro ⟨hl, hw⟩
        apply mem_image.2
        refine ⟨(a, w), mem_product.2 ⟨mem_range.2 (hw a (by simp)),
          ih.2 ⟨by simpa using hl, fun x hx => hw x (by simp [hx])⟩⟩, rfl⟩

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n N : ℕ) (f : List ℕ → M) :
    ∑ w ∈ words (n + 1) N, f w = ∑ a ∈ range N, ∑ w ∈ words n N, f (a :: w) := by
  rw [words_succ, sum_image, sum_product]
  rintro ⟨a, v⟩ _ ⟨b, u⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

/-- A Fubini ranking (ranking with ties): every entry is one more than the number of entries
strictly smaller than it. -/
def IsFubini (w : List ℕ) : Prop := ∀ a ∈ w, a = 1 + w.countP (· < a)

instance : DecidablePred IsFubini := fun w => by unfold IsFubini; infer_instance

/-- Fubini rankings of length `n` (their entries lie in `{1, …, n}`, see `mem_FR`). -/
def FR (n : ℕ) : Finset (List ℕ) := (words n (n + 1)).filter IsFubini

/-- Prepend a letter to a factorization into runs. -/
def consRun (a : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[a]]
  | [] :: S => [a] :: [] :: S
  | (b :: r) :: S => if a < b then (a :: b :: r) :: S else [a] :: (b :: r) :: S

/-- The runs of a word: its maximal strictly increasing factors, left to right (`runs_spec`). -/
def runs : List ℕ → List (List ℕ)
  | [] => []
  | a :: w => consRun a (runs w)

/-- The leading terms of the runs. -/
def leaders (w : List ℕ) : List ℕ := (runs w).map fun r => r.headD 0

/-- A word is flattened if the leading terms of its runs are strictly increasing. -/
def IsFlat (w : List ℕ) : Prop := (leaders w).Pairwise (· < ·)

instance : DecidablePred IsFlat := fun w => by unfold IsFlat; infer_instance

/-- `s n m`: the number of flattened Fubini rankings of length `n` with exactly `m` runs. -/
def s (n m : ℕ) : ℕ := ((FR n).filter fun w => IsFlat w ∧ (runs w).length = m).card

/-- `sTot n` (the paper's `s_n`): the number of flattened Fubini rankings of length `n`. -/
def sTot (n : ℕ) : ℕ := ((FR n).filter IsFlat).card

/-! ### Basic facts about runs -/

theorem runs_cons_head (b : ℕ) (w : List ℕ) : ∃ r S, runs (b :: w) = (b :: r) :: S := by
  induction w generalizing b with
  | nil => exact ⟨[], [], rfl⟩
  | cons c w ih =>
    obtain ⟨r, S, h⟩ := ih c
    have e : runs (b :: c :: w) = consRun b ((c :: r) :: S) := by
      rw [← h]; rfl
    by_cases hbc : b < c
    · exact ⟨c :: r, S, by rw [e]; simp [consRun, hbc]⟩
    · exact ⟨[], (c :: r) :: S, by rw [e]; simp [consRun, hbc]⟩

theorem runs_cons_of {a b : ℕ} {w r : List ℕ} {S : List (List ℕ)}
    (h : runs (b :: w) = (b :: r) :: S) :
    runs (a :: b :: w) = if a < b then (a :: b :: r) :: S else [a] :: (b :: r) :: S := by
  show consRun a (runs (b :: w)) = _
  rw [h]; rfl

theorem flatten_runs : ∀ w : List ℕ, (runs w).flatten = w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    obtain ⟨r, S, hr⟩ := runs_cons_head b w
    have ih := flatten_runs (b :: w)
    rw [hr] at ih
    rw [runs_cons_of hr]
    split_ifs <;> simpa using ih

/-- Runs are nonempty and strictly increasing. -/
theorem runs_seg : ∀ (w : List ℕ), ∀ r ∈ runs w, r ≠ [] ∧ r.Pairwise (· < ·)
  | [] => by simp [runs]
  | [a] => by simp [runs, consRun]
  | a :: b :: w => by
    obtain ⟨r, S, hr⟩ := runs_cons_head b w
    have ih := runs_seg (b :: w)
    rw [hr] at ih
    rw [runs_cons_of hr]
    have hb := (ih (b :: r) (by simp)).2
    split_ifs with hab
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨by simp, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨?_, hb⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hab
        · exact lt_trans hab ((List.pairwise_cons.1 hb).1 y hy)
      · exact ih x (List.mem_cons_of_mem _ hx)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact ih x hx

theorem runs_length_le : ∀ w : List ℕ, (runs w).length ≤ w.length
  | [] => le_rfl
  | [_] => by simp [runs, consRun]
  | a :: b :: w => by
    obtain ⟨r, S, hr⟩ := runs_cons_head b w
    have ih := runs_length_le (b :: w)
    rw [hr] at ih
    rw [runs_cons_of hr]
    split_ifs <;> simp at ih ⊢ <;> omega

theorem runs_ne_nil {w : List ℕ} (hw : w ≠ []) : runs w ≠ [] := by
  intro h
  apply hw
  rw [← flatten_runs w, h]
  rfl

theorem mem_of_mem_runs {w r : List ℕ} (hr : r ∈ runs w) {x : ℕ} (hx : x ∈ r) : x ∈ w := by
  rw [← flatten_runs w]
  exact List.mem_flatten.2 ⟨r, hr, hx⟩

theorem mem_of_mem_leaders {w : List ℕ} {x : ℕ} (hx : x ∈ leaders w) : x ∈ w := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hne, -⟩ := runs_seg w r hr
  cases r with
  | nil => exact absurd rfl hne
  | cons y r => exact mem_of_mem_runs hr (by simp)

/-! ### Consecutive relations -/

/-- Consecutive entries of a list are related by `R`. -/
def Adj {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ Adj R (b :: l)

theorem adj_cons_cons {α : Type*} {R : α → α → Prop} {a b : α} {l : List α} :
    Adj R (a :: b :: l) ↔ R a b ∧ Adj R (b :: l) := Iff.rfl

theorem adj_iff {α : Type*} {R : α → α → Prop} : ∀ {l : List α},
    Adj R l ↔ ∀ i (h : i + 1 < l.length), R l[i] l[i + 1]
  | [] => by simp [Adj]
  | [_] => by simp [Adj]
  | a :: b :: l => by
    rw [adj_cons_cons, adj_iff]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact h1 i (by simp at hi ⊢; omega)
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      exact h (i + 1) (by simp at hi ⊢; omega)

theorem Adj.imp_of_mem {α : Type*} {R R' : α → α → Prop} : ∀ {l : List α},
    (∀ a ∈ l, ∀ b ∈ l, R a b → R' a b) → Adj R l → Adj R' l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, H, h => by
    rw [adj_cons_cons] at h ⊢
    exact ⟨H a (by simp) b (by simp) h.1, Adj.imp_of_mem (fun x hx y hy =>
      H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h.2⟩

theorem adj_map {α β : Type*} {R : β → β → Prop} {f : α → β} : ∀ {l : List α},
    Adj R (l.map f) ↔ Adj (fun a b => R (f a) (f b)) l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, adj_cons_cons, adj_cons_cons, ← List.map_cons, adj_map]

theorem Adj.tail {α : Type*} {R : α → α → Prop} {a : α} : ∀ {l : List α},
    Adj R (a :: l) → Adj R l
  | [], _ => trivial
  | _ :: _, h => (adj_cons_cons.1 h).2

theorem pairwise_lt_iff_adj : ∀ {l : List ℕ}, l.Pairwise (· < ·) ↔ Adj (· < ·) l
  | [] => by simp [Adj]
  | [_] => by simp [Adj]
  | a :: b :: l => by
    rw [List.pairwise_cons, adj_cons_cons, ← pairwise_lt_iff_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 b (by simp), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact lt_trans h1 ((List.pairwise_cons.1 h2).1 x hx)

/-- Two consecutive runs cannot be merged: some letter of the first is at least some letter of
the second (for increasing lists: the last letter of `r` is `≥` the first letter of `r'`). -/
abbrev MaxR (r r' : List ℕ) : Prop := ∃ x ∈ r, ∃ y ∈ r', y ≤ x

/-- Every letter of `r'` exceeds some letter of `r`. -/
abbrev LeadR (r r' : List ℕ) : Prop := ∀ y ∈ r', ∃ x ∈ r, x < y

theorem runs_max : ∀ w : List ℕ, Adj MaxR (runs w)
  | [] => trivial
  | [_] => trivial
  | a :: b :: w => by
    obtain ⟨r, S, hr⟩ := runs_cons_head b w
    have ih := runs_max (b :: w)
    rw [hr] at ih
    rw [runs_cons_of hr]
    split_ifs with hab
    · cases S with
      | nil => trivial
      | cons r' S =>
        rw [adj_cons_cons] at ih ⊢
        obtain ⟨⟨x, hx, y, hy, hxy⟩, h2⟩ := ih
        exact ⟨⟨x, List.mem_cons_of_mem _ hx, y, hy, hxy⟩, h2⟩
    · rw [adj_cons_cons]
      exact ⟨⟨a, by simp, b, by simp, by omega⟩, ih⟩

theorem headD_lt_iff_lead {r r' : List ℕ} (hr : r ≠ [] ∧ r.Pairwise (· < ·))
    (hr' : r' ≠ [] ∧ r'.Pairwise (· < ·)) : r.headD 0 < r'.headD 0 ↔ LeadR r r' := by
  obtain ⟨hne, hs⟩ := hr
  obtain ⟨hne', hs'⟩ := hr'
  cases r with
  | nil => exact absurd rfl hne
  | cons a r =>
    cases r' with
    | nil => exact absurd rfl hne'
    | cons c r' =>
      simp only [List.headD_cons]
      constructor
      · intro h y hy
        refine ⟨a, by simp, ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h
        · exact lt_trans h ((List.pairwise_cons.1 hs').1 y hy)
      · intro h
        obtain ⟨x, hx, hxc⟩ := h c (by simp)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hxc
        · exact lt_trans ((List.pairwise_cons.1 hs).1 x hx) hxc

theorem isFlat_iff_lead (w : List ℕ) : IsFlat w ↔ Adj LeadR (runs w) := by
  unfold IsFlat leaders
  rw [pairwise_lt_iff_adj, adj_map]
  constructor
  · exact Adj.imp_of_mem fun r hr r' hr' h =>
      (headD_lt_iff_lead (runs_seg w r hr) (runs_seg w r' hr')).1 h
  · exact Adj.imp_of_mem fun r hr r' hr' h =>
      (headD_lt_iff_lead (runs_seg w r hr) (runs_seg w r' hr')).2 h

theorem runs_append : ∀ (r : List ℕ), r ≠ [] → r.Pairwise (· < ·) → ∀ (w : List ℕ),
    (∀ y ∈ w.head?, ∃ x ∈ r, y ≤ x) → runs (r ++ w) = r :: runs w
  | [], h, _, _, _ => absurd rfl h
  | [a], _, _, w, hw => by
    cases w with
    | nil => rfl
    | cons b w =>
      obtain ⟨r, S, hr⟩ := runs_cons_head b w
      have hba : b ≤ a := by
        obtain ⟨x, hx, hbx⟩ := hw b (by simp)
        simp only [List.mem_singleton] at hx
        omega
      show runs (a :: b :: w) = [a] :: runs (b :: w)
      rw [runs_cons_of hr, if_neg (by omega), hr]
  | a :: a' :: r, _, hs, w, hw => by
    have hs' := List.pairwise_cons.1 hs
    have ih := runs_append (a' :: r) (by simp) hs'.2 w (fun y hy => by
      obtain ⟨x, hx, hyx⟩ := hw y hy
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨a', by simp, le_trans hyx (le_of_lt (hs'.1 a' (by simp)))⟩
      · exact ⟨x, hx, hyx⟩)
    have ih' : runs (a' :: (r ++ w)) = (a' :: r) :: runs w := ih
    show runs (a :: a' :: (r ++ w)) = (a :: a' :: r) :: runs w
    rw [runs_cons_of ih', if_pos (hs'.1 a' (by simp))]

theorem runs_flatten : ∀ (S : List (List ℕ)), (∀ r ∈ S, r ≠ [] ∧ r.Pairwise (· < ·)) →
    Adj MaxR S → runs S.flatten = S
  | [], _, _ => rfl
  | [r], h, _ => by
    have := runs_append r (h r (by simp)).1 (h r (by simp)).2 [] (by simp)
    simpa [runs] using this
  | r :: r' :: S, h, hA => by
    rw [adj_cons_cons] at hA
    obtain ⟨⟨x, hx, y, hy, hyx⟩, hA'⟩ := hA
    have ih := runs_flatten (r' :: S) (fun q hq => h q (List.mem_cons_of_mem _ hq)) hA'
    rw [List.flatten_cons, runs_append r (h r (by simp)).1 (h r (by simp)).2, ih]
    intro z hz
    obtain ⟨hne', hs'⟩ := h r' (by simp)
    cases r' with
    | nil => exact absurd rfl hne'
    | cons c r'' =>
      simp only [List.flatten_cons, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hz
      subst hz
      refine ⟨x, hx, le_trans ?_ hyx⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.1 hs').1 y hy)

/-- `runs w` is the unique factorization of `w` into nonempty strictly increasing factors no
two consecutive of which can be merged into one increasing factor. -/
theorem runs_spec (w : List ℕ) (S : List (List ℕ)) :
    runs w = S ↔ S.flatten = w ∧ (∀ r ∈ S, r ≠ [] ∧ r.Pairwise (· < ·)) ∧ Adj MaxR S := by
  constructor
  · rintro rfl
    exact ⟨flatten_runs w, runs_seg w, runs_max w⟩
  · rintro ⟨rfl, h1, h2⟩
    exact runs_flatten S h1 h2

/-! ### Order-preserving relabelling -/

/-- `f` preserves and reflects the strict order on the letters of `w`. -/
def OrdPres (f : ℕ → ℕ) (w : List ℕ) : Prop := ∀ a ∈ w, ∀ b ∈ w, (f a < f b ↔ a < b)

theorem OrdPres.inj {f : ℕ → ℕ} {w : List ℕ} (hf : OrdPres f w) {x y : ℕ} (hx : x ∈ w)
    (hy : y ∈ w) (h : f x = f y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := (hf x hx y hy).2 hlt; omega
  · exact heq
  · have := (hf y hy x hx).2 hgt; omega

theorem OrdPres.tail {f : ℕ → ℕ} {a : ℕ} {w : List ℕ} (hf : OrdPres f (a :: w)) :
    OrdPres f w :=
  fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

theorem runs_map {f : ℕ → ℕ} : ∀ {w : List ℕ}, OrdPres f w →
    runs (w.map f) = (runs w).map (List.map f)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: w, h => by
    obtain ⟨r, S, hr⟩ := runs_cons_head b w
    have ih := runs_map h.tail
    rw [hr] at ih
    have h1 : runs (f b :: w.map f) = (f b :: r.map f) :: S.map (List.map f) := by
      simpa using ih
    rw [List.map_cons, List.map_cons, runs_cons_of h1, runs_cons_of hr]
    have hab := h a (by simp) b (by simp)
    by_cases h2 : a < b
    · rw [if_pos (hab.2 h2), if_pos h2]; simp
    · rw [if_neg (fun h3 => h2 (hab.1 h3)), if_neg h2]; simp

theorem leaders_map {f : ℕ → ℕ} {w : List ℕ} (hf : OrdPres f w) :
    leaders (w.map f) = (leaders w).map f := by
  unfold leaders
  rw [runs_map hf, List.map_map, List.map_map]
  apply List.map_congr_left
  intro r hr
  obtain ⟨hne, -⟩ := runs_seg w r hr
  cases r with
  | nil => exact absurd rfl hne
  | cons x r => rfl

theorem isFlat_map {f : ℕ → ℕ} {w : List ℕ} (hf : OrdPres f w) :
    IsFlat (w.map f) ↔ IsFlat w := by
  unfold IsFlat
  rw [leaders_map hf, List.pairwise_map]
  constructor
  · exact List.Pairwise.imp_of_mem fun hx hy h =>
      (hf _ (mem_of_mem_leaders hx) _ (mem_of_mem_leaders hy)).1 h
  · exact List.Pairwise.imp_of_mem fun hx hy h =>
      (hf _ (mem_of_mem_leaders hx) _ (mem_of_mem_leaders hy)).2 h

theorem runs_length_map {f : ℕ → ℕ} {w : List ℕ} (hf : OrdPres f w) :
    (runs (w.map f)).length = (runs w).length := by
  rw [runs_map hf, List.length_map]

theorem countP_le_of_le (u : List ℕ) {a b : ℕ} (h : a ≤ b) :
    u.countP (· < a) ≤ u.countP (· < b) :=
  List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega

theorem countP_lt_of_mem : ∀ (u : List ℕ) {a b : ℕ}, a ∈ u → a < b →
    u.countP (· < a) < u.countP (· < b)
  | [], _, _, h, _ => by simp at h
  | c :: u, a, b, h, hab => by
    have h1 := countP_le_of_le u hab.le
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.countP_cons]
      simp [hab]
      omega
    · have h2 := countP_lt_of_mem u h hab
      simp only [List.countP_cons]
      by_cases hc : c < a
      · simp [hc, show c < b by omega]
        omega
      · by_cases hcb : c < b <;> simp [hc, hcb] <;> omega

theorem countP_lt_length {u : List ℕ} {a : ℕ} (ha : a ∈ u) : u.countP (· < a) < u.length :=
  lt_of_lt_of_le (countP_lt_of_mem u ha (Nat.lt_succ_self a)) List.countP_le_length

theorem mem_FR {n : ℕ} {r : List ℕ} : r ∈ FR n ↔ r.length = n ∧ IsFubini r := by
  unfold FR
  rw [mem_filter, mem_words]
  constructor
  · rintro ⟨⟨hl, -⟩, hf⟩
    exact ⟨hl, hf⟩
  · rintro ⟨hl, hf⟩
    refine ⟨⟨hl, fun a ha => ?_⟩, hf⟩
    have h1 := hf a ha
    have h2 := countP_lt_length ha
    omega

/-- The rank normalization `a ↦ 1 + #{entries < a}`. -/
def rankMap (u : List ℕ) (a : ℕ) : ℕ := 1 + u.countP (· < a)

def rank (u : List ℕ) : List ℕ := u.map (rankMap u)

/-- The packing `a ↦ #{distinct letters < a}`. -/
def packMap (u : List ℕ) (a : ℕ) : ℕ := (u.toFinset.filter (· < a)).card

def pack (u : List ℕ) : List ℕ := u.map (packMap u)

theorem ordPres_rankMap (u : List ℕ) : OrdPres (rankMap u) u := by
  intro a ha b hb
  unfold rankMap
  constructor
  · intro h
    by_contra h'
    have := countP_le_of_le u (not_lt.1 h')
    omega
  · intro h
    have := countP_lt_of_mem u ha h
    omega

theorem countP_map_lt {f : ℕ → ℕ} {u : List ℕ} (hf : OrdPres f u) {a : ℕ} (ha : a ∈ u) :
    (u.map f).countP (· < f a) = u.countP (· < a) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro x hx
  simpa using hf x hx a ha

theorem rank_map {f : ℕ → ℕ} {u : List ℕ} (hf : OrdPres f u) : rank (u.map f) = rank u := by
  simp only [rank, List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, rankMap, countP_map_lt hf ha]

theorem isFubini_rank (u : List ℕ) : IsFubini (rank u) := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
  rw [rank, countP_map_lt (ordPres_rankMap u) ha]
  rfl

theorem rank_of_isFubini {r : List ℕ} (h : IsFubini r) : rank r = r := by
  conv_rhs => rw [← List.map_id r]
  exact List.map_congr_left fun a ha => (h a ha).symm

theorem ordPres_packMap (u : List ℕ) : OrdPres (packMap u) u := by
  intro a ha b hb
  unfold packMap
  constructor
  · intro h
    by_contra h'
    have hsub : u.toFinset.filter (· < b) ⊆ u.toFinset.filter (· < a) := by
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have := card_le_card hsub
    omega
  · intro h
    apply card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
    · have := hsub (by simp [ha, h] : a ∈ u.toFinset.filter (· < b))
      simp at this

theorem packMap_map {f : ℕ → ℕ} {u : List ℕ} (hf : OrdPres f u) {a : ℕ} (ha : a ∈ u) :
    packMap (u.map f) (f a) = packMap u a := by
  unfold packMap
  have hS : (u.map f).toFinset.filter (· < f a) = (u.toFinset.filter (· < a)).image f := by
    ext x
    simp only [mem_filter, List.mem_toFinset, List.mem_map, mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
      exact ⟨y, ⟨hy, (hf y hy a ha).1 hlt⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (hf y hy a ha).2 hlt⟩
  rw [hS, card_image_of_injOn]
  intro x hx z hz hxz
  rw [mem_coe, mem_filter, List.mem_toFinset] at hx hz
  exact hf.inj hx.1 hz.1 hxz

theorem pack_map {f : ℕ → ℕ} {u : List ℕ} (hf : OrdPres f u) : pack (u.map f) = pack u := by
  simp only [pack, List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, packMap_map hf ha]

theorem toFinset_map_eq (f : ℕ → ℕ) (u : List ℕ) : (u.map f).toFinset = u.toFinset.image f := by
  ext x
  simp

theorem toFinset_card_map {f : ℕ → ℕ} {u : List ℕ} (hf : OrdPres f u) :
    (u.map f).toFinset.card = u.toFinset.card := by
  rw [toFinset_map_eq, card_image_of_injOn]
  intro x hx z hz hxz
  exact hf.inj (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hz) hxz

/-- `u` uses exactly the letters `0, …, k - 1`. -/
def Packed (k : ℕ) (u : List ℕ) : Prop := ∀ j, j ∈ u ↔ j < k

theorem packed_toFinset {k : ℕ} {u : List ℕ} (h : Packed k u) : u.toFinset = range k := by
  ext j
  simp [h j]

theorem packed_card {k : ℕ} {u : List ℕ} (h : Packed k u) : u.toFinset.card = k := by
  rw [packed_toFinset h, card_range]

theorem packMap_lt_card {u : List ℕ} {a : ℕ} (ha : a ∈ u) : packMap u a < u.toFinset.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h (List.mem_toFinset.2 ha)
  simp at this

theorem packed_pack (u : List ℕ) : Packed u.toFinset.card (pack u) := by
  intro j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    exact packMap_lt_card ha
  · intro hj
    have himg : u.toFinset.image (packMap u) = range u.toFinset.card := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (packMap_lt_card (List.mem_toFinset.1 ha))
      · rw [card_range, card_image_of_injOn]
        intro x hx z hz hxz
        exact (ordPres_packMap u).inj (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hz) hxz
    have : j ∈ u.toFinset.image (packMap u) := by
      rw [himg]
      exact mem_range.2 hj
    obtain ⟨a, ha, rfl⟩ := mem_image.1 this
    exact List.mem_map.2 ⟨a, List.mem_toFinset.1 ha, rfl⟩

theorem pack_of_packed {k : ℕ} {u : List ℕ} (h : Packed k u) : pack u = u := by
  conv_rhs => rw [← List.map_id u]
  apply List.map_congr_left
  intro a ha
  have hak : a < k := (h a).1 ha
  show (u.toFinset.filter (· < a)).card = a
  have : u.toFinset.filter (· < a) = range a := by
    ext x
    simp only [mem_filter, List.mem_toFinset, mem_range, h x]
    exact ⟨fun hx => hx.2, fun hx => ⟨by omega, hx⟩⟩
  rw [this, card_range]

/-- Packed flattened words of length `n` with `m` runs using exactly the letters `< k`. -/
def pkset (n m k : ℕ) : Finset (List ℕ) :=
  (words n k).filter fun u => (∀ j < k, j ∈ u) ∧ IsFlat u ∧ (runs u).length = m

theorem packed_of_mem_words {n k : ℕ} {u : List ℕ} (hu : u ∈ words n k) (h : ∀ j < k, j ∈ u) :
    Packed k u := fun j => ⟨fun hj => (mem_words.1 hu).2 j hj, h j⟩

/-- Reduction to packed words: `s n m = ∑ₖ #(pkset n m k)`. -/
theorem s_eq_sum_pk (n m : ℕ) : s n m = ∑ k ∈ range (n + 1), (pkset n m k).card := by
  unfold s
  rw [card_eq_sum_card_fiberwise (f := fun r => r.toFinset.card) (t := range (n + 1))]
  · apply sum_congr rfl
    intro k _
    apply card_nbij' pack rank
    · intro r hr
      rw [mem_coe, mem_filter, mem_filter] at hr
      rw [mem_coe, pkset, mem_filter]
      obtain ⟨⟨hrF, hflat, hm⟩, hk⟩ := hr
      obtain ⟨hlen, hfub⟩ := mem_FR.1 hrF
      have hP := packed_pack r
      have hk' : r.toFinset.card = k := hk
      rw [hk'] at hP
      refine ⟨mem_words.2 ⟨by simp [pack, hlen], fun a ha => (hP a).1 ha⟩,
        fun j hj => (hP j).2 hj, ?_, ?_⟩
      · exact (isFlat_map (ordPres_packMap r)).2 hflat
      · rw [pack, runs_length_map (ordPres_packMap r), hm]
    · intro u hu
      rw [mem_coe, pkset, mem_filter] at hu
      rw [mem_coe, mem_filter, mem_filter]
      obtain ⟨hw, hall, hflat, hm⟩ := hu
      have hP := packed_of_mem_words hw hall
      have hlen := (mem_words.1 hw).1
      refine ⟨⟨mem_FR.2 ⟨by simp [rank, hlen], isFubini_rank u⟩, ?_, ?_⟩, ?_⟩
      · exact (isFlat_map (ordPres_rankMap u)).2 hflat
      · rw [rank, runs_length_map (ordPres_rankMap u), hm]
      · show (rank u).toFinset.card = k
        rw [rank, toFinset_card_map (ordPres_rankMap u), packed_card hP]
    · intro r hr
      rw [mem_coe, mem_filter, mem_filter] at hr
      obtain ⟨⟨hrF, -, -⟩, -⟩ := hr
      show rank (pack r) = r
      rw [pack, rank_map (ordPres_packMap r), rank_of_isFubini (mem_FR.1 hrF).2]
    · intro u hu
      rw [mem_coe, pkset, mem_filter] at hu
      obtain ⟨hw, hall, -, -⟩ := hu
      show pack (rank u) = u
      rw [rank, pack_map (ordPres_rankMap u), pack_of_packed (packed_of_mem_words hw hall)]
  · intro r hr
    rw [mem_coe, mem_filter] at hr
    rw [mem_coe, mem_range]
    show r.toFinset.card < n + 1
    have := (mem_FR.1 hr.1).1
    have := List.toFinset_card_le r
    omega

theorem s_eq_zero_of_lt {n m : ℕ} (h : n < m) : s n m = 0 := by
  unfold s
  rw [card_eq_zero, filter_eq_empty_iff]
  intro r hr ⟨_, hm⟩
  have := runs_length_le r
  rw [(mem_FR.1 hr).1, hm] at this
  omega

theorem sTot_eq_sum (n : ℕ) : sTot n = ∑ m ∈ range (n + 1), s n m := by
  unfold sTot s
  rw [card_eq_sum_card_fiberwise (f := fun r => (runs r).length) (t := range (n + 1))]
  · apply sum_congr rfl
    intro m _
    congr 1
    ext r
    simp [and_assoc]
  · intro r hr
    rw [mem_coe, mem_filter] at hr
    rw [mem_coe, mem_range]
    show (runs r).length < n + 1
    have := runs_length_le r
    have := (mem_FR.1 hr.1).1
    omega


/-! ## Run matrices -/

theorem nodup_of_pairwise_lt {r : List ℕ} (h : r.Pairwise (· < ·)) : r.Nodup :=
  h.imp ne_of_lt

/-- The 0-1 matrix of a list of runs: an entry `(t, v)` for each letter `v` of run `t`. -/
def toMat : List (List ℕ) → Finset (ℕ × ℕ)
  | [] => ∅
  | r :: S => r.toFinset.image (fun v => (0, v)) ∪ (toMat S).image fun e => (e.1 + 1, e.2)

theorem mem_toMat : ∀ {S : List (List ℕ)} {t v : ℕ},
    (t, v) ∈ toMat S ↔ ∃ h : t < S.length, v ∈ S[t]
  | [], t, v => by simp [toMat]
  | r :: S, t, v => by
    simp only [toMat, mem_union, mem_image, List.mem_toFinset, Prod.mk.injEq]
    cases t with
    | zero =>
      constructor
      · rintro (⟨x, hx, -, rfl⟩ | ⟨e, -, h1, -⟩)
        · exact ⟨by simp, by simpa using hx⟩
        · omega
      · rintro ⟨_, hv⟩
        exact Or.inl ⟨v, by simpa using hv, rfl, rfl⟩
    | succ t =>
      constructor
      · rintro (⟨x, -, h1, -⟩ | ⟨⟨t', v'⟩, he, h1, h2⟩)
        · omega
        · simp only at h1 h2
          obtain rfl : t' = t := by omega
          subst h2
          obtain ⟨h, hv⟩ := mem_toMat.1 he
          exact ⟨by simp; omega, by simpa using hv⟩
      · rintro ⟨h, hv⟩
        exact Or.inr ⟨(t, v), mem_toMat.2 ⟨by simp at h; omega, by simpa using hv⟩, rfl, rfl⟩

theorem card_toMat : ∀ {S : List (List ℕ)}, (∀ r ∈ S, r.Nodup) →
    (toMat S).card = S.flatten.length
  | [], _ => by simp [toMat]
  | r :: S, h => by
    have hd : Disjoint (r.toFinset.image fun v => ((0 : ℕ), v))
        ((toMat S).image fun e => (e.1 + 1, e.2)) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨x, -, rfl⟩ := mem_image.1 he
      obtain ⟨e', -, he'⟩ := mem_image.1 he'
      simp only [Prod.mk.injEq] at he'
      omega
    have hi1 : Function.Injective fun v : ℕ => ((0 : ℕ), v) := fun x y hxy => by
      simpa using hxy
    have hi2 : Function.Injective fun e : ℕ × ℕ => (e.1 + 1, e.2) := fun e e' hee => by
      simp only [Prod.mk.injEq] at hee
      exact Prod.ext (by omega) hee.2
    rw [toMat, card_union_of_disjoint hd, card_image_of_injective _ hi1,
      card_image_of_injective _ hi2,
      card_toMat (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')),
      List.toFinset_card_of_nodup (h r (by simp)), List.flatten_cons, List.length_append]

/-- One more than the largest row index of `P` (`0` for the empty matrix). -/
def rowsOf (P : Finset (ℕ × ℕ)) : ℕ := P.sup fun e => e.1 + 1

theorem lt_rowsOf {P : Finset (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ P) : e.1 < rowsOf P :=
  Nat.lt_of_succ_le (le_sup (f := fun e : ℕ × ℕ => e.1 + 1) he)

theorem rowsOf_le {P : Finset (ℕ × ℕ)} {b : ℕ} (h : ∀ e ∈ P, e.1 < b) : rowsOf P ≤ b :=
  Finset.sup_le fun e he => h e he

theorem rowsOf_mono {P Q : Finset (ℕ × ℕ)} (h : P ⊆ Q) : rowsOf P ≤ rowsOf Q := sup_mono h

theorem rowsOf_empty : rowsOf ∅ = 0 := rfl

theorem exists_last_row {P : Finset (ℕ × ℕ)} (h : 0 < rowsOf P) :
    ∃ e ∈ P, e.1 + 1 = rowsOf P := by
  have hP : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp [rowsOf] at h
  obtain ⟨e, he, h'⟩ := exists_mem_eq_sup P hP fun e => e.1 + 1
  exact ⟨e, he, h'.symm⟩

theorem rowsOf_toMat {S : List (List ℕ)} (hS : ∀ r ∈ S, r ≠ []) :
    rowsOf (toMat S) = S.length := by
  apply le_antisymm
  · apply rowsOf_le
    rintro ⟨t, v⟩ he
    obtain ⟨h, -⟩ := mem_toMat.1 he
    exact h
  · rcases Nat.eq_zero_or_pos S.length with h | h
    · omega
    · have hmem : S[S.length - 1] ∈ S := List.getElem_mem _
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hS _ hmem)
      have := lt_rowsOf (mem_toMat.2 ⟨(by omega : S.length - 1 < S.length), hx⟩)
      simp only at this
      omega

theorem rowsOf_union_of_lt {P Q : Finset (ℕ × ℕ)} (hQ : ∀ e ∈ Q, e.1 < rowsOf P) :
    rowsOf (P ∪ Q) = rowsOf P := by
  apply le_antisymm
  · apply rowsOf_le
    intro e he
    rcases mem_union.1 he with he | he
    · exact lt_rowsOf he
    · exact hQ e he
  · exact rowsOf_mono subset_union_left

theorem rowsOf_union_single {P : Finset (ℕ × ℕ)} {p k : ℕ} (hP : ∀ e ∈ P, e.1 < p) :
    rowsOf (P ∪ {(p, k)}) = p + 1 := by
  apply le_antisymm
  · apply rowsOf_le
    intro e he
    rcases mem_union.1 he with he | he
    · have := hP e he
      omega
    · obtain rfl := mem_singleton.1 he
      simp
  · have := lt_rowsOf (P := P ∪ {(p, k)}) (e := (p, k))
      (mem_union_right _ (mem_singleton_self _))
    exact this

/-- Leader condition: every entry of a row `t ≥ 1` has an entry of row `t - 1` to its left. -/
def CondL (P : Finset (ℕ × ℕ)) : Prop := ∀ e ∈ P, e.1 ≠ 0 → ∃ v < e.2, (e.1 - 1, v) ∈ P

/-- Every column `v < k` is occupied. -/
def CondC (k : ℕ) (P : Finset (ℕ × ℕ)) : Prop := ∀ v < k, ∃ e ∈ P, e.2 = v

/-- Row `t` lies strictly to the left of row `t + 1` (the run `t` is not maximal). -/
def Viol (P : Finset (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∀ e ∈ P, ∀ e' ∈ P, e.1 = t → e'.1 = t + 1 → e.2 < e'.2

/-- All runs are maximal. -/
def CondM (P : Finset (ℕ × ℕ)) : Prop := ∀ t < rowsOf P - 1, ¬ Viol P t

instance (P : Finset (ℕ × ℕ)) : Decidable (CondL P) := by unfold CondL; infer_instance
instance (k : ℕ) (P : Finset (ℕ × ℕ)) : Decidable (CondC k P) := by
  unfold CondC; infer_instance
instance (P : Finset (ℕ × ℕ)) (t : ℕ) : Decidable (Viol P t) := by unfold Viol; infer_instance
instance (P : Finset (ℕ × ℕ)) : Decidable (CondM P) := by unfold CondM; infer_instance

/-- Run matrices of flattened packed words on `k` columns. -/
def FlatMat (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (range k ×ˢ range k).powerset.filter fun P => CondL P ∧ CondC k P ∧ CondM P

theorem row_le_col {P : Finset (ℕ × ℕ)} (hL : CondL P) {e : ℕ × ℕ} (he : e ∈ P) :
    e.1 ≤ e.2 := by
  suffices ∀ t, ∀ e ∈ P, e.1 = t → t ≤ e.2 from this _ e he rfl
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro e he het
    obtain ⟨v, hv, hv'⟩ := hL e he (by omega)
    have h3 : t ≤ v := ih _ hv' (by simp [het])
    omega

theorem row_nonempty {P : Finset (ℕ × ℕ)} (hL : CondL P) {t : ℕ} (ht : t < rowsOf P) :
    ∃ v, (t, v) ∈ P := by
  obtain ⟨e, he, he'⟩ := exists_last_row (by omega : 0 < rowsOf P)
  suffices ∀ d, ∀ e ∈ P, e.1 = t + d → ∃ v, (t, v) ∈ P from this (e.1 - t) e he (by omega)
  intro d
  induction d with
  | zero =>
    rintro ⟨a, b⟩ he h
    simp only [add_zero] at h
    subst h
    exact ⟨b, he⟩
  | succ d ih =>
    intro e he h
    obtain ⟨v, -, hv⟩ := hL e he (by omega)
    exact ih _ hv (by simp only; omega)

/-- The increasing listing of row `t`. -/
def rowList (P : Finset (ℕ × ℕ)) (t : ℕ) : List ℕ :=
  ((P.filter fun e => e.1 = t).image Prod.snd).sort (· ≤ ·)

def rowsList (P : Finset (ℕ × ℕ)) : List (List ℕ) := (List.range (rowsOf P)).map (rowList P)

/-- The word read off a run matrix, row by row. -/
def fromMat (P : Finset (ℕ × ℕ)) : List ℕ := (rowsList P).flatten

theorem mem_rowList {P : Finset (ℕ × ℕ)} {t v : ℕ} : v ∈ rowList P t ↔ (t, v) ∈ P := by
  simp only [rowList, mem_sort, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, h1⟩, h2⟩
    simp only at h1 h2
    subst h1
    subst h2
    exact h
  · intro h
    exact ⟨(t, v), ⟨h, rfl⟩, rfl⟩

theorem rowList_sorted (P : Finset (ℕ × ℕ)) (t : ℕ) : (rowList P t).Pairwise (· < ·) :=
  ((pairwise_sort _ (· ≤ ·)).and (sort_nodup _ (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

theorem rowsList_length (P : Finset (ℕ × ℕ)) : (rowsList P).length = rowsOf P := by
  simp [rowsList]

theorem rowsList_getElem (P : Finset (ℕ × ℕ)) {i : ℕ} (h : i < (rowsList P).length) :
    (rowsList P)[i] = rowList P i := by
  simp [rowsList]

theorem rowsList_seg {P : Finset (ℕ × ℕ)} (hL : CondL P) :
    ∀ r ∈ rowsList P, r ≠ [] ∧ r.Pairwise (· < ·) := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  rw [List.mem_range] at ht
  refine ⟨?_, rowList_sorted P t⟩
  obtain ⟨v, hv⟩ := row_nonempty hL ht
  exact List.ne_nil_of_mem (mem_rowList.2 hv)

theorem toMat_rowsList (P : Finset (ℕ × ℕ)) : toMat (rowsList P) = P := by
  ext ⟨t, v⟩
  rw [mem_toMat]
  constructor
  · rintro ⟨h, hv⟩
    rw [rowsList_getElem] at hv
    exact mem_rowList.1 hv
  · intro h
    have ht : t < (rowsList P).length := by
      rw [rowsList_length]
      exact lt_rowsOf h
    exact ⟨ht, by rw [rowsList_getElem]; exact mem_rowList.2 h⟩

theorem rowsList_toMat {S : List (List ℕ)} (hS : ∀ r ∈ S, r ≠ [] ∧ r.Pairwise (· < ·)) :
    rowsList (toMat S) = S := by
  apply List.ext_getElem
  · rw [rowsList_length, rowsOf_toMat (fun r hr => (hS r hr).1)]
  · intro i h1 h2
    rw [rowsList_getElem]
    have hsS : (S[i]).Pairwise (· < ·) := (hS _ (List.getElem_mem h2)).2
    have hset : ((toMat S).filter fun e => e.1 = i).image Prod.snd = S[i].toFinset := by
      ext v
      simp only [mem_image, mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨he, ha⟩, hb⟩
        simp only at ha hb
        subst ha
        subst hb
        obtain ⟨_, hv⟩ := mem_toMat.1 he
        exact hv
      · intro hv
        exact ⟨(i, v), ⟨mem_toMat.2 ⟨h2, hv⟩, rfl⟩, rfl⟩
    rw [rowList, hset]
    exact (List.toFinset_sort (· ≤ ·) (nodup_of_pairwise_lt hsS)).2 (hsS.imp le_of_lt)

theorem condL_toMat {S : List (List ℕ)} (h : Adj LeadR S) : CondL (toMat S) := by
  rintro ⟨t, v⟩ he ht
  obtain ⟨hlt, hv⟩ := mem_toMat.1 he
  simp only at ht ⊢
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨x, hx, hxv⟩ := (adj_iff.1 h) t' hlt v hv
  exact ⟨x, hxv, mem_toMat.2 ⟨by omega, by simpa using hx⟩⟩

theorem condM_toMat {S : List (List ℕ)} (hS : ∀ r ∈ S, r ≠ []) (h : Adj MaxR S) :
    CondM (toMat S) := by
  intro t ht hV
  rw [rowsOf_toMat hS] at ht
  obtain ⟨x, hx, y, hy, hyx⟩ := (adj_iff.1 h) t (by omega)
  have := hV (t, x) (mem_toMat.2 ⟨by omega, hx⟩) (t + 1, y) (mem_toMat.2 ⟨by omega, hy⟩) rfl rfl
  simp only at this
  omega

theorem condC_toMat {u : List ℕ} {k : ℕ} (h : ∀ j < k, j ∈ u) : CondC k (toMat (runs u)) := by
  intro v hv
  have hu := h v hv
  rw [← flatten_runs u] at hu
  obtain ⟨r, hr, hvr⟩ := List.mem_flatten.1 hu
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hr
  exact ⟨(t, v), mem_toMat.2 ⟨ht, hvr⟩, rfl⟩

theorem toMat_sub {u : List ℕ} {k : ℕ} (hu : ∀ a ∈ u, a < k) (hL : CondL (toMat (runs u))) :
    toMat (runs u) ⊆ range k ×ˢ range k := by
  rintro ⟨t, v⟩ he
  have h1 := row_le_col hL he
  obtain ⟨ht, hv⟩ := mem_toMat.1 he
  have h2 := hu v (mem_of_mem_runs (List.getElem_mem ht) hv)
  simp only at h1
  exact mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 h2⟩

theorem adj_lead_rowsList {P : Finset (ℕ × ℕ)} (hL : CondL P) : Adj LeadR (rowsList P) := by
  rw [adj_iff]
  intro i hi y hy
  simp only [rowsList, List.getElem_map, List.getElem_range] at hy ⊢
  obtain ⟨v, hv, hv'⟩ := hL (i + 1, y) (mem_rowList.1 hy) (by simp)
  exact ⟨v, mem_rowList.2 (by simpa using hv'), hv⟩

theorem adj_max_rowsList {P : Finset (ℕ × ℕ)} (hM : CondM P) : Adj MaxR (rowsList P) := by
  rw [adj_iff]
  intro i hi
  simp only [rowsList, List.length_map, List.length_range] at hi
  simp only [rowsList, List.getElem_map, List.getElem_range]
  have hV := hM i (by omega)
  unfold Viol at hV
  push Not at hV
  obtain ⟨e, he, e', he', h1, h2, h3⟩ := hV
  refine ⟨e.2, mem_rowList.2 ?_, e'.2, mem_rowList.2 ?_, h3⟩
  · rw [← h1]
    exact he
  · rw [← h2]
    exact he'

theorem mem_FlatMat {k : ℕ} {P : Finset (ℕ × ℕ)} :
    P ∈ FlatMat k ↔ P ⊆ range k ×ˢ range k ∧ CondL P ∧ CondC k P ∧ CondM P := by
  simp [FlatMat]

/-- Words ↔ run matrices. -/
theorem card_pkset (n m k : ℕ) :
    (pkset n m k).card = ((FlatMat k).filter fun P => P.card = n ∧ rowsOf P = m).card := by
  apply card_nbij' (fun u => toMat (runs u)) fromMat
  · intro u hu
    rw [mem_coe, pkset, mem_filter] at hu
    rw [mem_coe, mem_filter]
    obtain ⟨hw, hall, hflat, hm⟩ := hu
    obtain ⟨hlen, hlet⟩ := mem_words.1 hw
    have hseg := runs_seg u
    have hL := condL_toMat ((isFlat_iff_lead u).1 hflat)
    refine ⟨mem_FlatMat.2 ⟨toMat_sub hlet hL, hL, condC_toMat hall,
      condM_toMat (fun r hr => (hseg r hr).1) (runs_max u)⟩, ?_, ?_⟩
    · rw [card_toMat (fun r hr => nodup_of_pairwise_lt (hseg r hr).2), flatten_runs, hlen]
    · rw [rowsOf_toMat (fun r hr => (hseg r hr).1), hm]
  · intro P hP
    rw [mem_coe, mem_filter] at hP
    obtain ⟨hPF, hcard, hrows⟩ := hP
    obtain ⟨hdom, hL, hC, hM⟩ := mem_FlatMat.1 hPF
    have hseg := rowsList_seg hL
    have hruns : runs (fromMat P) = rowsList P := runs_flatten _ hseg (adj_max_rowsList hM)
    rw [mem_coe, pkset, mem_filter]
    refine ⟨mem_words.2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have := card_toMat (S := rowsList P) (fun r hr => nodup_of_pairwise_lt (hseg r hr).2)
      rw [toMat_rowsList] at this
      rw [fromMat, ← this, hcard]
    · intro a ha
      obtain ⟨r, hr, har⟩ := List.mem_flatten.1 ha
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
      have := hdom (mem_rowList.1 har)
      exact mem_range.1 (mem_product.1 this).2
    · intro j hj
      obtain ⟨⟨t, v⟩, he, rfl⟩ := hC j hj
      refine List.mem_flatten.2 ⟨rowList P t, List.mem_map.2 ⟨t, ?_, rfl⟩, mem_rowList.2 he⟩
      exact List.mem_range.2 (lt_rowsOf he)
    · rw [isFlat_iff_lead, hruns]
      exact adj_lead_rowsList hL
    · rw [hruns, rowsList_length, hrows]
  · intro u _
    show (rowsList (toMat (runs u))).flatten = u
    rw [rowsList_toMat (runs_seg u), flatten_runs]
  · intro P hP
    rw [mem_coe, mem_filter] at hP
    obtain ⟨hdom, hL, hC, hM⟩ := mem_FlatMat.1 hP.1
    show toMat (runs (rowsList P).flatten) = P
    rw [runs_flatten _ (rowsList_seg hL) (adj_max_rowsList hM), toMat_rowsList]

open PowerSeries (X)

/-! ## Inclusion–exclusion and the column recursion -/

/-- Pairs `(P, D)` on `k` columns: `P` satisfies the leader and covering conditions and `D` is a
set of runs that are not maximal. -/
def Obj (k : ℕ) : Finset (Finset (ℕ × ℕ) × Finset ℕ) :=
  ((range k ×ˢ range k).powerset ×ˢ (range k).powerset).filter fun x =>
    CondL x.1 ∧ CondC k x.1 ∧ ∀ t ∈ x.2, t + 1 < rowsOf x.1 ∧ Viol x.1 t

theorem mem_Obj {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} :
    x ∈ Obj k ↔ (∀ e ∈ x.1, e.1 < k ∧ e.2 < k) ∧ (∀ t ∈ x.2, t < k) ∧ CondL x.1 ∧
      CondC k x.1 ∧ ∀ t ∈ x.2, t + 1 < rowsOf x.1 ∧ Viol x.1 t := by
  rw [Obj, mem_filter, mem_product, mem_powerset, mem_powerset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e he => ⟨mem_range.1 (mem_product.1 (h1 he)).1,
      mem_range.1 (mem_product.1 (h1 he)).2⟩, fun t ht => mem_range.1 (h2 ht), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun e he => mem_product.2 ⟨mem_range.2 (h1 e he).1, mem_range.2 (h1 e he).2⟩,
      fun t ht => mem_range.2 (h2 t ht)⟩, h3⟩

/-- The coefficient ring `ℤ[y]⟦x⟧`. -/
abbrev Rg := PowerSeries (Polynomial ℤ)

/-- The variable `y` marking runs. -/
noncomputable def Y : Rg := PowerSeries.C Polynomial.X

noncomputable def X1 : Rg := 1 + X

/-- The weight `x^{|P|} y^{#rows}` of a run matrix. -/
noncomputable def wt (P : Finset (ℕ × ℕ)) : Rg := X ^ P.card * Y ^ rowsOf P

/-- Signed weight of a pair `(P, D)`. -/
noncomputable def sw (x : Finset (ℕ × ℕ) × Finset ℕ) : Rg := (-1) ^ x.2.card * wt x.1

/-- The number of rows still open for new letters. -/
def qOf (x : Finset (ℕ × ℕ) × Finset ℕ) : ℕ := rowsOf x.1 - x.2.card

/-- `wq q = (1+x)^{q+1} - 1 - x y (1+x)^q`. -/
noncomputable def wq (q : ℕ) : Rg := X1 ^ (q + 1) - 1 - X * Y * X1 ^ q

/-- The column recursion. -/
noncomputable def G : ℕ → ℕ → Rg
  | 0, q => if q = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, q + 1 => wq q * G k (q + 1) + X * Y * X1 ^ q * G k q

theorem G_zero_left (q : ℕ) : G 0 q = if q = 0 then 1 else 0 := by simp [G]

theorem G_succ_zero (k : ℕ) : G (k + 1) 0 = 0 := by simp [G]

theorem G_succ_succ (k q : ℕ) :
    G (k + 1) (q + 1) = wq q * G k (q + 1) + X * Y * X1 ^ q * G k q := by simp [G]

theorem G_eq_zero : ∀ {k q : ℕ}, k < q → G k q = 0
  | 0, q, h => by rw [G_zero_left, if_neg (by omega)]
  | k + 1, 0, h => absurd h (by omega)
  | k + 1, q + 1, h => by
    rw [G_succ_succ, G_eq_zero (by omega : k < q + 1), G_eq_zero (by omega : k < q)]
    ring

/-- The transfer operator on test functions. -/
noncomputable def T (φ : ℕ → Rg) (q : ℕ) : Rg :=
  (X1 ^ q - 1) * φ q + X * Y * X1 ^ q * φ (q + 1) -
    if q = 0 then 0 else X * Y * X1 ^ (q - 1) * φ q

theorem G_shift (k : ℕ) (φ : ℕ → Rg) :
    ∑ q ∈ range (k + 1), G k q * T φ q = ∑ q ∈ range (k + 2), G (k + 1) q * φ q := by
  set a : ℕ → Rg := fun q =>
    G k q * ((X1 ^ q - 1) * φ q - if q = 0 then 0 else X * Y * X1 ^ (q - 1) * φ q) with ha
  set b : ℕ → Rg := fun q => G k q * (X * Y * X1 ^ q * φ (q + 1)) with hb
  have hab : ∀ q, G k q * T φ q = b q + a q := by
    intro q
    simp only [ha, hb, T]
    ring
  have ha0 : a 0 = 0 := by simp [ha]
  have haS : ∀ q, a (q + 1) = wq q * G k (q + 1) * φ (q + 1) := by
    intro q
    simp only [ha, wq, add_tsub_cancel_right, Nat.add_one_ne_zero, if_false]
    ring
  have hR : ∀ q, G (k + 1) (q + 1) * φ (q + 1) = wq q * G k (q + 1) * φ (q + 1) + b q := by
    intro q
    rw [G_succ_succ]
    simp only [hb]
    ring
  rw [sum_congr rfl fun q _ => hab q, sum_add_distrib, sum_range_succ' a, ha0, add_zero,
    sum_range_succ' (fun q => G (k + 1) q * φ q), G_succ_zero, zero_mul, add_zero]
  simp only [hR, sum_add_distrib]
  rw [sum_range_succ (fun q => wq q * G k (q + 1) * φ (q + 1)), G_eq_zero (by omega : k < k + 1)]
  simp only [haS, mul_zero, zero_mul, add_zero]
  ring

/-- Rows still open: below `rowsOf` and not in `D`. -/
def allowed (x : Finset (ℕ × ℕ) × Finset ℕ) : Finset ℕ := (range (rowsOf x.1)).filter (· ∉ x.2)

/-- Add column `k`: the letter `k` to the rows in `e.1`, and for `e.2 ≠ 0` a new row `{k}`;
for `e.2 = 2` the previous last row is marked as not maximal. -/
def extend (k : ℕ) (x : Finset (ℕ × ℕ) × Finset ℕ) (e : Finset ℕ × ℕ) :
    Finset (ℕ × ℕ) × Finset ℕ :=
  (x.1 ∪ e.1 ×ˢ {k} ∪ (if e.2 = 0 then ∅ else {(rowsOf x.1, k)}),
    if e.2 = 2 then insert (rowsOf x.1 - 1) x.2 else x.2)

/-- Admissible column data. -/
def Ext (x : Finset (ℕ × ℕ) × Finset ℕ) : Finset (Finset ℕ × ℕ) :=
  ((allowed x).powerset ×ˢ range 3).filter fun e =>
    (e.2 = 0 → e.1 ≠ ∅) ∧ (e.2 = 2 → rowsOf x.1 ≠ 0 ∧ rowsOf x.1 - 1 ∉ e.1)

theorem mem_Ext {x : Finset (ℕ × ℕ) × Finset ℕ} {e : Finset ℕ × ℕ} :
    e ∈ Ext x ↔ (e.1 ⊆ allowed x ∧ e.2 < 3) ∧ (e.2 = 0 → e.1 ≠ ∅) ∧
      (e.2 = 2 → rowsOf x.1 ≠ 0 ∧ rowsOf x.1 - 1 ∉ e.1) := by
  simp only [Ext, mem_filter, mem_product, mem_powerset, mem_range]

/-- Number of rows before column `k`. -/
def pOf (k : ℕ) (x : Finset (ℕ × ℕ) × Finset ℕ) : ℕ := rowsOf (x.1.filter (·.2 < k))

/-- Delete column `k`. -/
def restr (k : ℕ) (x : Finset (ℕ × ℕ) × Finset ℕ) : Finset (ℕ × ℕ) × Finset ℕ :=
  (x.1.filter (·.2 < k), x.2.filter fun t => t + 1 < pOf k x)

/-- Rows meeting column `k` among the first `pOf k x` rows. -/
def dataC (k : ℕ) (x : Finset (ℕ × ℕ) × Finset ℕ) : Finset ℕ :=
  (range (pOf k x)).filter fun t => (t, k) ∈ x.1

/-- Type of column `k`: `0` no new row, `1` a new row, `2` a new row with the previous row
marked. -/
def dataF (k : ℕ) (x : Finset (ℕ × ℕ) × Finset ℕ) : ℕ :=
  if (pOf k x, k) ∈ x.1 then (if pOf k x ≠ 0 ∧ pOf k x - 1 ∈ x.2 then 2 else 1) else 0

/-- The column data of column `k`. -/
def dataOf (k : ℕ) (x : Finset (ℕ × ℕ) × Finset ℕ) : Finset ℕ × ℕ := (dataC k x, dataF k x)
theorem mem_allowed {x : Finset (ℕ × ℕ) × Finset ℕ} {t : ℕ} :
    t ∈ allowed x ↔ t < rowsOf x.1 ∧ t ∉ x.2 := by
  simp [allowed]

theorem restr_mem {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj (k + 1)) :
    restr k x ∈ Obj k := by
  obtain ⟨hdom, -, hL, hC, hV⟩ := mem_Obj.1 hx
  have hL' : CondL (x.1.filter (·.2 < k)) := by
    intro e he h0
    rw [mem_filter] at he
    obtain ⟨v, hv, hv'⟩ := hL e he.1 h0
    exact ⟨v, hv, mem_filter.2 ⟨hv', by simp only; omega⟩⟩
  have hrow : ∀ e ∈ x.1.filter (·.2 < k), e.1 < k := fun e he => by
    have h1 := row_le_col hL' he
    have h2 := (mem_filter.1 he).2
    omega
  apply mem_Obj.2
  refine ⟨fun e he => ⟨hrow e he, (mem_filter.1 he).2⟩, ?_, hL', ?_, ?_⟩
  · intro t ht
    have h1 : t + 1 < pOf k x := (mem_filter.1 ht).2
    have h2 : pOf k x ≤ k := rowsOf_le hrow
    omega
  · intro v hv
    obtain ⟨e, he, rfl⟩ := hC v (by omega)
    exact ⟨e, mem_filter.2 ⟨he, hv⟩, rfl⟩
  · intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    exact ⟨ht2, fun e he e' he' h1 h2 =>
      (hV t ht1).2 e (mem_filter.1 he).1 e' (mem_filter.1 he').1 h1 h2⟩

/-- Facts about a pair on `k + 1` columns relative to its restriction. -/
theorem col_rows {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj (k + 1)) :
    (∀ e ∈ x.1, e.2 = k → e.1 ≤ pOf k x) ∧
    rowsOf x.1 = pOf k x + (if (pOf k x, k) ∈ x.1 then 1 else 0) := by
  obtain ⟨hdom, -, hL, -, -⟩ := mem_Obj.1 hx
  have h1 : ∀ e ∈ x.1, e.2 = k → e.1 ≤ pOf k x := by
    intro e he hek
    by_cases h0 : e.1 = 0
    · omega
    · obtain ⟨v, hv, hv'⟩ := hL e he h0
      have hmem : (e.1 - 1, v) ∈ x.1.filter (·.2 < k) :=
        mem_filter.2 ⟨hv', by simp only; omega⟩
      have : e.1 - 1 < pOf k x := lt_rowsOf hmem
      omega
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · apply rowsOf_le
    intro e he
    by_cases hek : e.2 < k
    · have : e.1 < pOf k x := lt_rowsOf (P := x.1.filter (·.2 < k)) (mem_filter.2 ⟨he, hek⟩)
      omega
    · have hek' : e.2 = k := by have := (hdom e he).2; omega
      have := h1 e he hek'
      by_cases hep : e.1 = pOf k x
      · have : (pOf k x, k) ∈ x.1 := by rw [← hep, ← hek']; exact he
        rw [if_pos this]
        omega
      · omega
  · have hm : pOf k x ≤ rowsOf x.1 := rowsOf_mono (filter_subset _ _)
    split_ifs with h
    · exact lt_rowsOf h
    · omega
theorem extend_fst_filter {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hcol : ∀ e ∈ x.1, e.2 < k)
    (e : Finset ℕ × ℕ) : (extend k x e).1.filter (·.2 < k) = x.1 := by
  ext ⟨a, b⟩
  simp only [extend, mem_filter, mem_union, mem_product, mem_singleton]
  constructor
  · rintro ⟨(h | ⟨-, rfl⟩) | h, hb⟩
    · exact h
    · omega
    · split_ifs at h
      · simp at h
      · simp only [mem_singleton, Prod.mk.injEq] at h
        omega
  · intro h
    exact ⟨Or.inl (Or.inl h), hcol _ h⟩

theorem rows_extend {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} {e : Finset ℕ × ℕ}
    (hC : ∀ t ∈ e.1, t < rowsOf x.1) :
    rowsOf (extend k x e).1 = rowsOf x.1 + if e.2 = 0 then 0 else 1 := by
  have h1 : rowsOf (x.1 ∪ e.1 ×ˢ {k}) = rowsOf x.1 :=
    rowsOf_union_of_lt fun e' he' => hC e'.1 (mem_product.1 he').1
  simp only [extend]
  split_ifs with h
  · rw [union_empty, h1, add_zero]
  · rw [rowsOf_union_single]
    intro e' he'
    rcases mem_union.1 he' with he' | he'
    · exact lt_rowsOf he'
    · exact hC e'.1 (mem_product.1 he').1

theorem card_extend {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} {e : Finset ℕ × ℕ}
    (hcol : ∀ e ∈ x.1, e.2 < k) (hC : ∀ t ∈ e.1, t < rowsOf x.1) :
    (extend k x e).1.card = x.1.card + e.1.card + if e.2 = 0 then 0 else 1 := by
  have hd1 : Disjoint x.1 (e.1 ×ˢ {k}) := by
    rw [disjoint_left]
    intro a ha hb
    have h1 := hcol a ha
    have h2 := mem_singleton.1 (mem_product.1 hb).2
    omega
  have h1 : (x.1 ∪ e.1 ×ˢ {k}).card = x.1.card + e.1.card := by
    rw [card_union_of_disjoint hd1, card_product, card_singleton, mul_one]
  simp only [extend]
  split_ifs with h
  · rw [union_empty, h1, add_zero]
  · have hd2 : Disjoint (x.1 ∪ e.1 ×ˢ {k}) {(rowsOf x.1, k)} := by
      rw [disjoint_singleton_right]
      intro hm
      rcases mem_union.1 hm with hm | hm
      · have := lt_rowsOf hm
        simp at this
      · have := hC _ (mem_product.1 hm).1
        simp at this
    rw [card_union_of_disjoint hd2, h1, card_singleton]

theorem restr_extend {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj k)
    {e : Finset ℕ × ℕ} : restr k (extend k x e) = x := by
  obtain ⟨hdom, -, -, -, hV⟩ := mem_Obj.1 hx
  have hf := extend_fst_filter (fun e he => (hdom e he).2) e
  unfold restr pOf
  rw [hf]
  refine Prod.ext rfl ?_
  ext t
  simp only [mem_filter, extend]
  constructor
  · rintro ⟨h, ht⟩
    split_ifs at h
    · rcases mem_insert.1 h with rfl | h
      · omega
      · exact h
    · exact h
  · intro h
    refine ⟨?_, (hV t h).1⟩
    split_ifs
    · exact mem_insert_of_mem h
    · exact h

theorem extend_mem {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj k)
    {e : Finset ℕ × ℕ} (he : e ∈ Ext x) : extend k x e ∈ Obj (k + 1) := by
  obtain ⟨hdom, hDk, hL, hC, hV⟩ := mem_Obj.1 hx
  obtain ⟨⟨hCA, hf3⟩, h0, h2⟩ := mem_Ext.1 he
  set p := rowsOf x.1 with hp
  have hrow : ∀ e ∈ x.1, e.1 < p := fun e he => lt_rowsOf he
  have hpk : p ≤ k := rowsOf_le fun e he => (hdom e he).1
  have hCp : ∀ t ∈ e.1, t < p ∧ t ∉ x.2 := fun t ht => mem_allowed.1 (hCA ht)
  have hrows := rows_extend (k := k) (x := x) (e := e) fun t ht => (hCp t ht).1
  have hnon : ∀ t, t < p → ∃ v < k, (t, v) ∈ x.1 := by
    intro t ht
    obtain ⟨v, hv⟩ := row_nonempty hL ht
    exact ⟨v, (hdom _ hv).2, hv⟩
  have hmemP : ∀ a b, (a, b) ∈ (extend k x e).1 ↔
      (a, b) ∈ x.1 ∨ (a ∈ e.1 ∧ b = k) ∨ (e.2 ≠ 0 ∧ a = p ∧ b = k) := by
    intro a b
    simp only [extend, mem_union, mem_product, mem_singleton]
    split_ifs with h
    · simp [h]
    · simp [h, or_assoc, hp]
  apply mem_Obj.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    rcases (hmemP a b).1 hab with h | ⟨h1, rfl⟩ | ⟨-, rfl, rfl⟩
    · have := hdom _ h
      exact ⟨by simp only at this ⊢; omega, by simp only at this ⊢; omega⟩
    · exact ⟨by have := (hCp a h1).1; simp only; omega, by simp⟩
    · exact ⟨by simp only; omega, by simp⟩
  · intro t ht
    simp only [extend] at ht
    split_ifs at ht
    · rcases mem_insert.1 ht with rfl | ht
      · omega
      · have := hDk t ht
        omega
    · have := hDk t ht
      omega
  · rintro ⟨a, b⟩ hab ha0
    simp only at ha0 ⊢
    rcases (hmemP a b).1 hab with h | ⟨h1, rfl⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨v, hv, hv'⟩ := hL _ h ha0
      exact ⟨v, hv, (hmemP _ _).2 (Or.inl hv')⟩
    · obtain ⟨v, hv, hv'⟩ := hnon (a - 1) (by have := (hCp a h1).1; omega)
      exact ⟨v, hv, (hmemP _ _).2 (Or.inl hv')⟩
    · obtain ⟨v, hv, hv'⟩ := hnon (p - 1) (by omega)
      exact ⟨v, hv, (hmemP _ _).2 (Or.inl hv')⟩
  · intro v hv
    by_cases hvk : v < k
    · obtain ⟨e', he', rfl⟩ := hC v hvk
      exact ⟨e', (hmemP e'.1 e'.2).2 (Or.inl he'), rfl⟩
    · have hvk' : v = k := by omega
      subst hvk'
      by_cases hf0 : e.2 = 0
      · obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.2 (h0 hf0)
        exact ⟨(t, v), (hmemP t v).2 (Or.inr (Or.inl ⟨ht, rfl⟩)), rfl⟩
      · exact ⟨(p, v), (hmemP p v).2 (Or.inr (Or.inr ⟨hf0, rfl, rfl⟩)), rfl⟩
  · intro t ht
    have hrP : rowsOf (extend k x e).1 = p + if e.2 = 0 then 0 else 1 := hrows
    have hcases : t ∈ x.2 ∨ (e.2 = 2 ∧ t = p - 1) := by
      simp only [extend] at ht
      split_ifs at ht with hf2
      · rcases mem_insert.1 ht with rfl | ht
        · exact Or.inr ⟨hf2, rfl⟩
        · exact Or.inl ht
      · exact Or.inl ht
    rcases hcases with htD | ⟨hf2, rfl⟩
    · obtain ⟨ht1, ht2⟩ := hV t htD
      refine ⟨by rw [hrP]; split_ifs <;> omega, ?_⟩
      rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h1 h2
      simp only at h1 h2 ⊢
      subst h1
      subst h2
      rcases (hmemP a b).1 hab with h | ⟨h1, rfl⟩ | ⟨-, h1, rfl⟩
      · rcases (hmemP (a + 1) b').1 hab' with h' | ⟨-, rfl⟩ | ⟨-, h1', rfl⟩
        · exact ht2 _ h _ h' rfl rfl
        · exact (hdom _ h).2
        · exact (hdom _ h).2
      · exact absurd htD (hCp a h1).2
      · omega
    · obtain ⟨hp0, hpC⟩ := h2 hf2
      refine ⟨by rw [hrP, if_neg (by omega)]; omega, ?_⟩
      rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h1 h2'
      simp only at h1 h2' ⊢
      subst h1
      rcases (hmemP (p - 1) b).1 hab with h | ⟨h1, rfl⟩ | ⟨-, h1, rfl⟩
      · rcases (hmemP a' b').1 hab' with h' | ⟨h1', rfl⟩ | ⟨-, -, rfl⟩
        · have := hrow _ h'
          simp only at this
          omega
        · have := (hCp a' h1').1
          omega
        · exact (hdom _ h).2
      · exact absurd h1 hpC
      · omega

theorem dataOf_extend {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj k)
    {e : Finset ℕ × ℕ} (he : e ∈ Ext x) : dataOf k (extend k x e) = e := by
  obtain ⟨hdom, -, -, -, hV⟩ := mem_Obj.1 hx
  obtain ⟨⟨hCA, hf3⟩, -, h2⟩ := mem_Ext.1 he
  have hp : pOf k (extend k x e) = rowsOf x.1 := by
    unfold pOf
    rw [extend_fst_filter (fun e he => (hdom e he).2) e]
  have hCp : ∀ t ∈ e.1, t < rowsOf x.1 ∧ t ∉ x.2 := fun t ht => mem_allowed.1 (hCA ht)
  have hmem : ∀ a, (a, k) ∈ (extend k x e).1 ↔ a ∈ e.1 ∨ (e.2 ≠ 0 ∧ a = rowsOf x.1) := by
    intro a
    simp only [extend, mem_union, mem_product, mem_singleton, and_true]
    split_ifs with h
    · simp only [notMem_empty, or_false, h, ne_eq, not_true_eq_false, false_and]
      constructor
      · rintro (h' | h')
        · have := (hdom _ h').2
          simp at this
        · exact h'
      · intro h'
        exact Or.inr h'
    · simp only [mem_singleton, Prod.mk.injEq, and_true, h, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ((h' | h') | h')
        · have := (hdom _ h').2
          simp at this
        · exact Or.inl h'
        · exact Or.inr h'
      · rintro (h' | h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  obtain ⟨C, f⟩ := e
  have hf3' : f < 3 := hf3
  refine Prod.ext ?_ ?_
  · show dataC k (extend k x (C, f)) = C
    unfold dataC
    rw [hp]
    ext t
    rw [mem_filter, mem_range, hmem]
    constructor
    · rintro ⟨ht, h' | ⟨-, h'⟩⟩
      · exact h'
      · omega
    · intro ht
      exact ⟨(hCp t ht).1, Or.inl ht⟩
  · show dataF k (extend k x (C, f)) = f
    unfold dataF
    rw [hp]
    have hpC : rowsOf x.1 ∉ C := fun h => by have := (hCp _ h).1; omega
    by_cases hf0 : f = 0
    · subst hf0
      rw [if_neg (fun h => ((hmem _).1 h).elim hpC (fun h' => h'.1 rfl))]
    · rw [if_pos ((hmem _).2 (Or.inr ⟨hf0, rfl⟩))]
      by_cases hf2 : f = 2
      · subst hf2
        obtain ⟨hp0, -⟩ := h2 rfl
        have hm : rowsOf x.1 - 1 ∈ (extend k x (C, 2)).2 := by
          show rowsOf x.1 - 1 ∈ (if (2 : ℕ) = 2 then insert (rowsOf x.1 - 1) x.2 else x.2)
          rw [if_pos rfl]
          exact mem_insert_self _ _
        rw [if_pos ⟨hp0, hm⟩]
      · have hn : ¬ (rowsOf x.1 ≠ 0 ∧ rowsOf x.1 - 1 ∈ (extend k x (C, f)).2) := by
          rintro ⟨-, hm⟩
          change rowsOf x.1 - 1 ∈ (if f = 2 then insert (rowsOf x.1 - 1) x.2 else x.2) at hm
          rw [if_neg hf2] at hm
          have := (hV _ hm).1
          omega
        rw [if_neg hn]
        omega

theorem dataOf_mem {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj (k + 1)) :
    dataOf k x ∈ Ext (restr k x) := by
  obtain ⟨-, -, -, hC, hV⟩ := mem_Obj.1 hx
  obtain ⟨h1, -⟩ := col_rows hx
  obtain ⟨-, -, hL', -, -⟩ := mem_Obj.1 (restr_mem hx)
  have hrr : rowsOf (restr k x).1 = pOf k x := rfl
  rw [mem_Ext, hrr]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ dataC k x := ht
    rw [dataC, mem_filter, mem_range] at ht'
    rw [mem_allowed, hrr]
    refine ⟨ht'.1, fun htD => ?_⟩
    have htD' : t ∈ x.2 ∧ t + 1 < pOf k x := mem_filter.1 htD
    obtain ⟨v, hv⟩ := row_nonempty hL' (show t + 1 < rowsOf (restr k x).1 from htD'.2)
    have hv' : (t + 1, v) ∈ x.1 ∧ v < k := mem_filter.1 hv
    have := (hV t htD'.1).2 (t, k) ht'.2 (t + 1, v) hv'.1 rfl rfl
    simp only at this
    omega
  · show dataF k x < 3
    unfold dataF
    split_ifs <;> omega
  · intro hf0
    have hf0' : dataF k x = 0 := hf0
    have hpk : (pOf k x, k) ∉ x.1 := by
      intro h
      unfold dataF at hf0'
      rw [if_pos h] at hf0'
      by_cases hc : pOf k x ≠ 0 ∧ pOf k x - 1 ∈ x.2
      · rw [if_pos hc] at hf0'
        omega
      · rw [if_neg hc] at hf0'
        omega
    obtain ⟨e, he, hek⟩ := hC k (by omega)
    have hle := h1 e he hek
    have hne : e.1 ≠ pOf k x := fun h => hpk (by rw [← h, ← hek]; exact he)
    intro hempty
    have hmem : e.1 ∈ dataC k x := by
      rw [dataC, mem_filter, mem_range]
      exact ⟨by omega, by rw [← hek]; exact he⟩
    have : e.1 ∈ (dataOf k x).1 := hmem
    rw [hempty] at this
    simp at this
  · intro hf2
    have hf2' : dataF k x = 2 := hf2
    unfold dataF at hf2'
    by_cases hpk : (pOf k x, k) ∈ x.1
    · rw [if_pos hpk] at hf2'
      by_cases hD : pOf k x ≠ 0 ∧ pOf k x - 1 ∈ x.2
      · refine ⟨hD.1, fun hmem => ?_⟩
        have hmem' : pOf k x - 1 ∈ dataC k x := hmem
        rw [dataC, mem_filter] at hmem'
        have := (hV _ hD.2).2 _ hmem'.2 _ hpk rfl (by simp only; omega)
        simp at this
      · rw [if_neg hD] at hf2'
        omega
    · rw [if_neg hpk] at hf2'
      omega

theorem extend_dataOf {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj (k + 1)) :
    extend k (restr k x) (dataOf k x) = x := by
  obtain ⟨hdom, -, -, -, hV⟩ := mem_Obj.1 hx
  obtain ⟨h1, hrows⟩ := col_rows hx
  have hrr : rowsOf (restr k x).1 = pOf k x := rfl
  have hf1 : ∀ a b, (a, b) ∈ (restr k x).1 ↔ (a, b) ∈ x.1 ∧ b < k := fun a b => mem_filter
  refine Prod.ext ?_ ?_
  · show (restr k x).1 ∪ dataC k x ×ˢ {k} ∪
      (if dataF k x = 0 then ∅ else {(rowsOf (restr k x).1, k)}) = x.1
    rw [hrr]
    ext ⟨a, b⟩
    rw [mem_union, mem_union, hf1, mem_product, mem_singleton, dataC, mem_filter, mem_range]
    dsimp only
    constructor
    · rintro ((h | ⟨⟨-, h⟩, hb⟩) | h)
      · exact h.1
      · rw [hb]
        exact h
      · by_cases h0 : dataF k x = 0
        · rw [if_pos h0] at h
          simp at h
        · rw [if_neg h0, mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          by_contra hpk
          exact h0 (by unfold dataF; rw [if_neg hpk])
    · intro h
      by_cases hb : b < k
      · exact Or.inl (Or.inl ⟨h, hb⟩)
      · have hbk : b = k := by have := (hdom _ h).2; simp only at this; omega
        rw [hbk] at h ⊢
        have hle := h1 _ h rfl
        simp only at hle
        by_cases hap : a < pOf k x
        · exact Or.inl (Or.inr ⟨⟨hap, h⟩, rfl⟩)
        · have hap' : a = pOf k x := by omega
          rw [hap'] at h ⊢
          right
          have h0 : dataF k x ≠ 0 := by
            unfold dataF
            rw [if_pos h]
            split_ifs <;> omega
          rw [if_neg h0]
          exact mem_singleton_self _
  · show (if dataF k x = 2 then insert (rowsOf (restr k x).1 - 1) (restr k x).2
      else (restr k x).2) = x.2
    rw [hrr]
    have hD' : ∀ t, t ∈ (restr k x).2 ↔ t ∈ x.2 ∧ t + 1 < pOf k x := fun t => mem_filter
    by_cases hf2 : dataF k x = 2
    · rw [if_pos hf2]
      have hc : (pOf k x, k) ∈ x.1 ∧ pOf k x ≠ 0 ∧ pOf k x - 1 ∈ x.2 := by
        unfold dataF at hf2
        by_cases hpk : (pOf k x, k) ∈ x.1
        · rw [if_pos hpk] at hf2
          by_cases hD : pOf k x ≠ 0 ∧ pOf k x - 1 ∈ x.2
          · exact ⟨hpk, hD⟩
          · rw [if_neg hD] at hf2
            omega
        · rw [if_neg hpk] at hf2
          omega
      ext t
      rw [mem_insert, hD']
      constructor
      · rintro (rfl | ⟨h, -⟩)
        · exact hc.2.2
        · exact h
      · intro ht
        have := (hV t ht).1
        rw [hrows, if_pos hc.1] at this
        by_cases htp : t + 1 < pOf k x
        · exact Or.inr ⟨ht, htp⟩
        · exact Or.inl (by omega)
    · rw [if_neg hf2]
      ext t
      rw [hD']
      constructor
      · exact fun h => h.1
      · intro ht
        refine ⟨ht, ?_⟩
        have := (hV t ht).1
        by_contra htp
        apply hf2
        have hpk : (pOf k x, k) ∈ x.1 := by
          by_contra hpk
          rw [hrows, if_neg hpk] at this
          omega
        rw [hrows, if_pos hpk] at this
        unfold dataF
        rw [if_pos hpk, if_pos ⟨by omega, by rw [show pOf k x - 1 = t by omega]; exact ht⟩]
theorem fiber_sum {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj k)
    (F : Finset (ℕ × ℕ) × Finset ℕ → Rg) :
    ∑ y ∈ (Obj (k + 1)).filter (fun y => restr k y = x), F y =
      ∑ e ∈ Ext x, F (extend k x e) := by
  symm
  apply sum_nbij' (extend k x) (dataOf k)
  · intro e he
    exact mem_filter.2 ⟨extend_mem hx he, restr_extend hx⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    rw [← hy2]
    exact dataOf_mem hy1
  · intro e he
    exact dataOf_extend hx he
  · intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    subst hy2
    exact extend_dataOf hy1
  · intro e _
    rfl


/-- Signed weight times a test function of the number of open rows. -/
noncomputable def Fw (φ : ℕ → Rg) (y : Finset (ℕ × ℕ) × Finset ℕ) : Rg := sw y * φ (qOf y)

theorem sum_powerset_X (B : Finset ℕ) :
    ∑ C ∈ B.powerset, (X : Rg) ^ C.card = X1 ^ B.card := by
  have := sum_pow_mul_eq_add_pow (X : Rg) 1 B
  simp only [one_pow, mul_one] at this
  rw [this, X1, add_comm]

theorem ext_sum {k : ℕ} {x : Finset (ℕ × ℕ) × Finset ℕ} (hx : x ∈ Obj k) (φ : ℕ → Rg) :
    ∑ e ∈ Ext x, Fw φ (extend k x e) = sw x * T φ (qOf x) := by
  obtain ⟨hdom, -, -, -, hV⟩ := mem_Obj.1 hx
  have hcol : ∀ e ∈ x.1, e.2 < k := fun e he => (hdom e he).2
  have hDp : x.2 ⊆ range (rowsOf x.1) := fun t ht =>
    mem_range.2 (by have := (hV t ht).1; omega)
  have hcardA : (allowed x).card = qOf x := by
    have hAeq : allowed x = range (rowsOf x.1) \ x.2 := by
      ext t
      simp [allowed]
    rw [hAeq, card_sdiff_of_subset hDp, card_range]
    rfl
  have hDle : x.2.card ≤ rowsOf x.1 := by
    have := card_le_card hDp
    rwa [card_range] at this
  have hp1 : rowsOf x.1 - 1 ∉ x.2 := fun h => by have := (hV _ h).1; omega
  have hsub : ∀ C ∈ (allowed x).powerset, ∀ t ∈ C, t < rowsOf x.1 := fun C hC t ht =>
    (mem_allowed.1 (mem_powerset.1 hC ht)).1
  have hval0 : ∀ C ∈ (allowed x).powerset,
      Fw φ (extend k x (C, 0)) = sw x * φ (qOf x) * X ^ C.card := by
    intro C hC
    have hc := card_extend (k := k) (x := x) (e := (C, 0)) hcol (hsub C hC)
    have hr := rows_extend (k := k) (x := x) (e := (C, 0)) (hsub C hC)
    have hd : (extend k x (C, 0)).2 = x.2 := by simp [extend]
    simp only [if_true, add_zero] at hc hr
    simp only [Fw, sw, wt, qOf, hc, hr, hd, pow_add]
    ring
  have hval1 : ∀ C ∈ (allowed x).powerset,
      Fw φ (extend k x (C, 1)) = sw x * φ (qOf x + 1) * (X * Y) * X ^ C.card := by
    intro C hC
    have hc := card_extend (k := k) (x := x) (e := (C, 1)) hcol (hsub C hC)
    have hr := rows_extend (k := k) (x := x) (e := (C, 1)) (hsub C hC)
    have hd : (extend k x (C, 1)).2 = x.2 := by simp [extend]
    simp only [one_ne_zero, if_false] at hc hr
    have hq : rowsOf x.1 + 1 - x.2.card = qOf x + 1 := by unfold qOf; omega
    simp only [Fw, sw, wt, qOf] at hq ⊢
    rw [hc, hr, hd, hq, pow_add, pow_succ, pow_succ]
    ring
  have hval2 : ∀ C ∈ (allowed x).powerset,
      Fw φ (extend k x (C, 2)) = -(sw x * φ (qOf x) * (X * Y) * X ^ C.card) := by
    intro C hC
    have hc := card_extend (k := k) (x := x) (e := (C, 2)) hcol (hsub C hC)
    have hr := rows_extend (k := k) (x := x) (e := (C, 2)) (hsub C hC)
    have hd : (extend k x (C, 2)).2.card = x.2.card + 1 := by
      simp only [extend, if_true]
      rw [card_insert_of_notMem hp1]
    simp only [OfNat.ofNat_ne_zero, if_false] at hc hr
    have hq : rowsOf x.1 + 1 - (x.2.card + 1) = qOf x := by unfold qOf; omega
    simp only [Fw, sw, wt, qOf] at hq ⊢
    rw [hc, hr, hd, hq, pow_add, pow_succ, pow_succ, pow_succ]
    ring
  have hsplit : ∑ e ∈ Ext x, Fw φ (extend k x e) = ∑ C ∈ (allowed x).powerset,
      ((if C ≠ ∅ then Fw φ (extend k x (C, 0)) else 0) + Fw φ (extend k x (C, 1)) +
        (if rowsOf x.1 ≠ 0 ∧ rowsOf x.1 - 1 ∉ C then Fw φ (extend k x (C, 2)) else 0)) := by
    rw [Ext, sum_filter, sum_product]
    apply sum_congr rfl
    intro C _
    simp [sum_range_succ]
  have h0 : ∑ C ∈ (allowed x).powerset, (if C ≠ ∅ then Fw φ (extend k x (C, 0)) else 0) =
      sw x * φ (qOf x) * (X1 ^ qOf x - 1) := by
    have : ∀ C ∈ (allowed x).powerset, (if C ≠ ∅ then Fw φ (extend k x (C, 0)) else 0) =
        sw x * φ (qOf x) * (X ^ C.card - if C = ∅ then 1 else 0) := by
      intro C hC
      rw [hval0 C hC]
      by_cases h : C = ∅
      · subst h
        simp
      · rw [if_pos h, if_neg h, sub_zero]
    rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, sum_powerset_X,
      sum_ite_eq' (allowed x).powerset ∅ (fun _ => (1 : Rg)),
      if_pos (empty_mem_powerset _), hcardA]
  have h1 : ∑ C ∈ (allowed x).powerset, Fw φ (extend k x (C, 1)) =
      sw x * φ (qOf x + 1) * (X * Y) * X1 ^ qOf x := by
    rw [sum_congr rfl hval1, ← mul_sum, sum_powerset_X, hcardA]
  have h2 : ∑ C ∈ (allowed x).powerset,
      (if rowsOf x.1 ≠ 0 ∧ rowsOf x.1 - 1 ∉ C then Fw φ (extend k x (C, 2)) else 0) =
      if qOf x = 0 then 0 else -(sw x * φ (qOf x) * (X * Y) * X1 ^ (qOf x - 1)) := by
    by_cases hp0 : rowsOf x.1 = 0
    · have hq0 : qOf x = 0 := by unfold qOf; omega
      rw [if_pos hq0]
      apply sum_eq_zero
      intro C _
      rw [if_neg (fun h => h.1 hp0)]
    · have hpA : rowsOf x.1 - 1 ∈ allowed x := mem_allowed.2 ⟨by omega, hp1⟩
      have hq0 : qOf x ≠ 0 := by
        rw [← hcardA]
        exact (card_pos.2 ⟨_, hpA⟩).ne'
      rw [if_neg hq0]
      have hfilt : (allowed x).powerset.filter (fun C => rowsOf x.1 - 1 ∉ C) =
          ((allowed x).erase (rowsOf x.1 - 1)).powerset := by
        ext C
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨h1, h2⟩ c hc
          exact mem_erase.2 ⟨fun h => h2 (h ▸ hc), h1 hc⟩
        · intro h
          exact ⟨fun c hc => (mem_erase.1 (h hc)).2, fun hc => (mem_erase.1 (h hc)).1 rfl⟩
      have hstep : ∀ C ∈ (allowed x).powerset,
          (if rowsOf x.1 ≠ 0 ∧ rowsOf x.1 - 1 ∉ C then Fw φ (extend k x (C, 2)) else 0) =
          if rowsOf x.1 - 1 ∉ C then -(sw x * φ (qOf x) * (X * Y)) * X ^ C.card else 0 := by
        intro C hC
        by_cases hc : rowsOf x.1 - 1 ∈ C
        · rw [if_neg (fun h => h.2 hc), if_neg (not_not.2 hc)]
        · rw [if_pos ⟨hp0, hc⟩, if_pos hc, hval2 C hC]
          ring
      rw [sum_congr rfl hstep, ← sum_filter, hfilt, ← mul_sum, sum_powerset_X,
        card_erase_of_mem hpA, hcardA]
      ring
  rw [hsplit, sum_add_distrib, sum_add_distrib, h0, h1, h2]
  unfold T
  split_ifs <;> ring

theorem step (k : ℕ) (φ : ℕ → Rg) :
    ∑ y ∈ Obj (k + 1), Fw φ y = ∑ x ∈ Obj k, Fw (T φ) x := by
  rw [← sum_fiberwise_of_maps_to (g := restr k) (t := Obj k) (fun y hy => restr_mem hy)]
  apply sum_congr rfl
  intro x hx
  rw [fiber_sum hx, ext_sum hx]
  rfl

theorem Obj_zero : Obj 0 = {(∅, ∅)} := by
  ext ⟨P, D⟩
  simp only [Obj, mem_filter, mem_product, mem_powerset, range_zero, product_empty,
    subset_empty, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, -⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, by simp [CondL], by simp [CondC], by simp⟩

theorem comb : ∀ (k : ℕ) (φ : ℕ → Rg),
    ∑ x ∈ Obj k, Fw φ x = ∑ q ∈ range (k + 1), G k q * φ q
  | 0, φ => by
    rw [Obj_zero, sum_singleton]
    simp [Fw, sw, wt, qOf, rowsOf_empty, G_zero_left]
  | k + 1, φ => by
    rw [step, comb k (T φ), G_shift]

/-- Inclusion–exclusion over the set of non-maximal runs. -/
theorem sum_Obj (k : ℕ) : ∑ x ∈ Obj k, sw x = ∑ P ∈ FlatMat k, wt P := by
  rw [Obj, sum_filter, sum_product, FlatMat, sum_filter]
  apply sum_congr rfl
  intro P hP
  rw [mem_powerset] at hP
  have hrk : rowsOf P ≤ k := rowsOf_le fun e he => mem_range.1 (mem_product.1 (hP he)).1
  dsimp only
  by_cases hLC : CondL P ∧ CondC k P
  · set V := (range k).filter fun t => t + 1 < rowsOf P ∧ Viol P t with hVdef
    have hfilt : ((range k).powerset.filter fun D => CondL P ∧ CondC k P ∧
          ∀ t ∈ D, t + 1 < rowsOf P ∧ Viol P t) = V.powerset := by
      ext D
      simp only [hVdef, mem_filter, mem_powerset, subset_iff, mem_range, hLC.1, hLC.2,
        true_and]
      constructor
      · rintro ⟨h1, h2⟩ t ht
        exact ⟨h1 ht, h2 t ht⟩
      · intro h
        exact ⟨fun t ht => (h ht).1, fun t ht => (h ht).2⟩
    have hIE : ∑ D ∈ V.powerset, sw (P, D) = if V = ∅ then wt P else 0 := by
      simp only [sw]
      rw [← sum_mul]
      have h := congrArg (fun z : ℤ => (z : Rg)) (sum_powerset_neg_one_pow_card (x := V))
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ite,
        Int.cast_zero] at h
      rw [h]
      split_ifs <;> simp
    have hVM : V = ∅ ↔ CondM P := by
      rw [hVdef, filter_eq_empty_iff]
      constructor
      · intro h t ht hv
        exact h (mem_range.2 (by omega)) ⟨by omega, hv⟩
      · rintro h t - ⟨h1, h2⟩
        exact h t (by omega) h2
    rw [← sum_filter, hfilt, hIE]
    simp only [hLC.1, hLC.2, true_and, hVM]
  · rw [if_neg (fun h => hLC ⟨h.1, h.2.1⟩)]
    apply sum_eq_zero
    intro D _
    rw [if_neg (fun h => hLC ⟨h.1, h.2.1⟩)]

theorem flat_sum_eq_G (k : ℕ) : ∑ P ∈ FlatMat k, wt P = ∑ q ∈ range (k + 1), G k q := by
  rw [← sum_Obj]
  have := comb k (fun _ => 1)
  simp only [Fw, mul_one] at this
  exact this

/-! ## The generating function -/

theorem coeff_wt (n : ℕ) (P : Finset (ℕ × ℕ)) :
    PowerSeries.coeff n (wt P) = if n = P.card then Polynomial.X ^ rowsOf P else 0 := by
  rw [wt, Y, ← map_pow, mul_comm, PowerSeries.coeff_C_mul_X_pow]

theorem rows_le_card {k : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ FlatMat k) :
    rowsOf P ≤ P.card := by
  obtain ⟨hdom, -, hC, -⟩ := mem_FlatMat.1 hP
  have h1 : rowsOf P ≤ k := rowsOf_le fun e he => mem_range.1 (mem_product.1 (hdom he)).1
  have h2 : range k ⊆ P.image Prod.snd := fun v hv => by
    obtain ⟨e, he, rfl⟩ := hC v (mem_range.1 hv)
    exact mem_image_of_mem _ he
  have h3 := card_le_card h2
  rw [card_range] at h3
  have h4 := card_image_le (s := P) (f := Prod.snd)
  omega

theorem coeff_flat_sum (n k : ℕ) :
    PowerSeries.coeff n (∑ P ∈ FlatMat k, wt P) =
      ∑ m ∈ range (n + 1), ((pkset n m k).card : Polynomial ℤ) * Polynomial.X ^ m := by
  rw [map_sum]
  simp only [coeff_wt]
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := rowsOf) (t := range (n + 1))]
  · apply sum_congr rfl
    intro m _
    rw [card_pkset, filter_filter]
    rw [sum_congr rfl (g := fun _ => (Polynomial.X : Polynomial ℤ) ^ m)]
    · rw [sum_const, nsmul_eq_mul]
      congr 3
      ext P
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2.symm, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2.symm, h3⟩
    · intro P hP
      rw [(mem_filter.1 hP).2.2]
  · intro P hP
    obtain ⟨hPF, hc⟩ := mem_filter.1 hP
    exact mem_range.2 (by have := rows_le_card hPF; omega)

theorem sum_s_eq (n : ℕ) :
    (∑ m ∈ range (n + 1), (s n m : Polynomial ℤ) * Polynomial.X ^ m) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff n (∑ P ∈ FlatMat k, wt P) := by
  simp only [coeff_flat_sum, s_eq_sum_pk, Nat.cast_sum, sum_mul]
  exact sum_comm

/-- `D q = 2 - (1+x)^{q+1} + x y (1+x)^q`, the `(q+1)`-st denominator factor. -/
noncomputable def Dq (q : ℕ) : Rg := 2 - X1 ^ (q + 1) + X * Y * X1 ^ q

theorem constantCoeff_Dq (q : ℕ) : PowerSeries.constantCoeff (Dq q) = 1 := by
  simp [Dq, X1, Y]
  rw [map_ofNat]
  norm_num

noncomputable def Dinv (q : ℕ) : Rg := PowerSeries.invOfUnit (Dq q) 1

theorem Dq_mul_Dinv (q : ℕ) : Dq q * Dinv q = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by rw [constantCoeff_Dq, Units.val_one])

/-- The `j`-th summand `(xy)ʲ (1+x)^{j(j-1)/2} / ∏_{q=1}^{j} (2 - (1+x)^q + xy (1+x)^{q-1})`. -/
noncomputable def term (j : ℕ) : Rg := (X * Y) ^ j * X1 ^ (j.choose 2) * ∏ i ∈ range j, Dinv i

theorem choose_two_succ (q : ℕ) : (q + 1).choose 2 = q.choose 2 + q := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
  omega

theorem term_succ_mul (q : ℕ) : term (q + 1) * Dq q = X * Y * X1 ^ q * term q := by
  unfold term
  rw [choose_two_succ, prod_range_succ, pow_add, pow_succ]
  linear_combination ((X * Y) ^ q * (X * Y) * (X1 ^ q.choose 2 * X1 ^ q) *
    ∏ i ∈ range q, Dinv i) * Dq_mul_Dinv q

theorem X_dvd_wq (q : ℕ) : (X : Rg) ∣ wq q := by
  rw [PowerSeries.X_dvd_iff]
  simp [wq, X1]

theorem X_pow_dvd_G : ∀ k q : ℕ, (X : Rg) ^ k ∣ G k q
  | 0, q => by simp
  | k + 1, 0 => by rw [G_succ_zero]; exact dvd_zero _
  | k + 1, q + 1 => by
    rw [G_succ_succ, pow_succ']
    apply dvd_add
    · exact mul_dvd_mul (X_dvd_wq q) (X_pow_dvd_G k (q + 1))
    · have h := X_pow_dvd_G k q
      rw [show X * Y * X1 ^ q * G k q = X * (Y * X1 ^ q * G k q) by ring]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right h _)

noncomputable def H (N q : ℕ) : Rg := ∑ k ∈ range N, G k q

theorem H_zero {N : ℕ} (hN : 0 < N) : H N 0 = 1 := by
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [H, sum_range_succ']
  simp [G_succ_zero, G_zero_left]

theorem H_succ_rec (N q : ℕ) :
    H N (q + 1) * Dq q = X * Y * X1 ^ q * H N q - G N (q + 1) := by
  have h1 : H (N + 1) (q + 1) = wq q * H N (q + 1) + X * Y * X1 ^ q * H N q := by
    rw [H, sum_range_succ', G_zero_left, if_neg (Nat.add_one_ne_zero q), add_zero]
    simp only [G_succ_succ]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    rfl
  have h2 : H (N + 1) (q + 1) = H N (q + 1) + G N (q + 1) := by
    rw [H, sum_range_succ]
    rfl
  have h3 : Dq q = 1 - wq q := by
    unfold Dq wq
    ring
  rw [h3]
  linear_combination h1 - h2

theorem H_sub_term (q : ℕ) : ∀ N, (X : Rg) ^ N ∣ H N q - term q := by
  induction q with
  | zero =>
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [H_zero hN]
      simp [term]
  | succ q ih =>
    intro N
    have key : (H N (q + 1) - term (q + 1)) * Dq q =
        X * Y * X1 ^ q * (H N q - term q) - G N (q + 1) := by
      rw [sub_mul, H_succ_rec, term_succ_mul]
      ring
    have hdvd : (X : Rg) ^ N ∣ (H N (q + 1) - term (q + 1)) * Dq q := by
      rw [key]
      exact dvd_sub (dvd_mul_of_dvd_right (ih N) _) (X_pow_dvd_G N (q + 1))
    have : H N (q + 1) - term (q + 1) = (H N (q + 1) - term (q + 1)) * Dq q * Dinv q := by
      rw [mul_assoc, Dq_mul_Dinv, mul_one]
    rw [this]
    exact dvd_mul_of_dvd_left hdvd _

theorem coeff_term_eq_zero {n j : ℕ} (h : n < j) : PowerSeries.coeff n (term j) = 0 := by
  rw [term, mul_pow, mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-- **Theorem A.** For every `n`, `∑ₘ s(n,m) yᵐ` is the coefficient of `xⁿ` in
`∑_{j ≥ 0} (xy)ʲ (1+x)^{j(j-1)/2} / ∏_{q=1}^{j} (2 - (1+x)^q + xy (1+x)^{q-1})`; the terms with
`j > n` do not contribute (`coeff_term_eq_zero`). -/
theorem theoremA (n : ℕ) :
    (∑ m ∈ range (n + 1), (s n m : Polynomial ℤ) * Polynomial.X ^ m) =
      PowerSeries.coeff n (∑ j ∈ range (n + 1), term j) := by
  rw [sum_s_eq, ← map_sum]
  have h1 : ∑ k ∈ range (n + 1), ∑ P ∈ FlatMat k, wt P = ∑ q ∈ range (n + 1), H (n + 1) q := by
    simp only [flat_sum_eq_G, H]
    have : ∀ k ∈ range (n + 1), ∑ q ∈ range (k + 1), G k q = ∑ q ∈ range (n + 1), G k q := by
      intro k hk
      apply sum_subset
      · intro q hq
        simp only [mem_range] at hq hk ⊢
        omega
      · intro q hq hq'
        simp only [mem_range] at hq hq'
        exact G_eq_zero (by omega)
    rw [sum_congr rfl this, sum_comm]
  rw [h1, map_sum, map_sum]
  apply sum_congr rfl
  intro q _
  have h := (PowerSeries.X_pow_dvd_iff.1 (H_sub_term q (n + 1))) n (by omega)
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- The bivariate generating function `∑_{n,m} s(n,m) xⁿ yᵐ ∈ ℤ[y]⟦x⟧`. -/
noncomputable def flatGF : Rg :=
  PowerSeries.mk fun n => ∑ m ∈ range (n + 1), (s n m : Polynomial ℤ) * Polynomial.X ^ m

/-- The closed form `1 + ∑_{j ≥ 1} (xy)ʲ (1+x)^{j(j-1)/2} / ∏_{q=1}^{j} (…)`, summed
`x`-adically. -/
noncomputable def closedGF : Rg :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∑ j ∈ range (n + 1), term j)

theorem flatGF_eq : flatGF = closedGF := by
  ext n
  rw [flatGF, closedGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk, theoremA]

/-! ## Conjecture 4.3 -/

/-- Evaluation at `y = 1`. -/
noncomputable def ev : Rg →+* PowerSeries ℤ := PowerSeries.map (Polynomial.evalRingHom 1)

/-- The `j`-th summand of Hanna's form of A338793: `xʲ (1+x)^{j(j+1)/2} / ∏_{i=1}^{j} (2-(1+x)^i)`. -/
noncomputable def qterm (j : ℕ) : PowerSeries ℤ :=
  X ^ j * (1 + X) ^ ((j + 1).choose 2) *
    ∏ i ∈ range j, PowerSeries.invOfUnit (2 - (1 + X) ^ (i + 1)) 1

/-- The series `A(x) = ∑ⱼ xʲ (1+x)^{j(j+1)/2} / ∏_{i=1}^{j} (2 - (1+x)^i)` (OEIS A338793). -/
noncomputable def A338793 : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∑ j ∈ range (n + 1), qterm j)

theorem ev_X : ev X = X := PowerSeries.map_X _

theorem ev_Y : ev Y = 1 := by
  rw [ev, Y, PowerSeries.map_C]
  simp

theorem ev_X1 : ev X1 = 1 + X := by
  rw [X1, map_add, map_one, ev_X]

theorem ev_Dq (i : ℕ) : ev (Dq i) = 2 - (1 + X) ^ i := by
  rw [Dq, map_add, map_sub, map_mul, map_mul, map_pow, map_pow, ev_X, ev_Y, ev_X1, map_ofNat]
  ring

theorem inv_unique {a b c : PowerSeries ℤ} (h1 : a * b = 1) (h2 : a * c = 1) : b = c := by
  calc b = b * (a * c) := by rw [h2, mul_one]
    _ = (a * b) * c := by ring
    _ = c := by rw [h1, one_mul]

theorem ev_Dinv (i : ℕ) : ev (Dinv i) = PowerSeries.invOfUnit (2 - (1 + X) ^ i) 1 := by
  apply inv_unique (a := ev (Dq i))
  · rw [← map_mul, Dq_mul_Dinv, map_one]
  · rw [ev_Dq]
    exact PowerSeries.mul_invOfUnit _ _ (by simp; rw [map_ofNat]; norm_num)

theorem ev_Dinv_zero : ev (Dinv 0) = 1 := by
  apply inv_unique (a := ev (Dq 0))
  · rw [← map_mul, Dq_mul_Dinv, map_one]
  · rw [ev_Dq]
    norm_num

theorem ev_term_zero : ev (term 0) = 1 := by
  simp [term]

theorem ev_term_succ (j : ℕ) : ev (term (j + 1)) = X * qterm j := by
  rw [term, map_mul, map_mul, map_pow, map_pow, map_mul, ev_X, ev_Y, ev_X1, map_prod,
    prod_range_succ', ev_Dinv_zero, mul_one, qterm]
  simp only [ev_Dinv]
  ring

theorem sTot_cast (n : ℕ) :
    (sTot n : ℤ) = PowerSeries.coeff n (∑ j ∈ range (n + 1), ev (term j)) := by
  rw [← map_sum, ev, PowerSeries.coeff_map, ← theoremA, sTot_eq_sum]
  simp

/-- **Corrected Conjecture 4.3.** `∑ₙ sₙ xⁿ = 1 + x A(x)`: `s_{n+1}` is the `n`-th term of
A338793. -/
theorem conj_4_3_corrected : PowerSeries.mk (fun n => (sTot n : ℤ)) = 1 + X * A338793 := by
  ext n
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [sTot_cast]
    simp [ev_term_zero]
  | succ n =>
    rw [sTot_cast, sum_range_succ', ev_term_zero]
    simp only [ev_term_succ, ← mul_sum]
    rw [map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      A338793, PowerSeries.coeff_mk]
    simp


/-! ## Theorem B: shortest flattened rankings -/

/-- Second-order Eulerian numbers, indexed as in OEIS A340556:
`E₂(0,0) = 1` and `E₂(n+1,k) = k E₂(n,k) + (2n+2-k) E₂(n,k-1)`. -/
def E2 : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * E2 n (k + 1) + (2 * n + 1 - k) * E2 n k

theorem E2_zero_left (k : ℕ) : E2 0 k = if k = 0 then 1 else 0 := by simp [E2]

theorem E2_succ_zero (n : ℕ) : E2 (n + 1) 0 = 0 := by simp [E2]

theorem E2_succ_succ (n k : ℕ) :
    E2 (n + 1) (k + 1) = (k + 1) * E2 n (k + 1) + (2 * n + 1 - k) * E2 n k := by simp [E2]

theorem E2_eq_zero : ∀ {n k : ℕ}, n < k → E2 n k = 0
  | 0, k, h => by rw [E2_zero_left, if_neg (by omega)]
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rw [E2_succ_succ, E2_eq_zero (by omega : n < k + 1), E2_eq_zero (by omega : n < k)]
    ring

theorem E2_self : ∀ n : ℕ, E2 n n = n.factorial
  | 0 => by simp [E2_zero_left]
  | n + 1 => by
    rw [E2_succ_succ, E2_eq_zero (by omega : n < n + 1), E2_self n, Nat.factorial_succ]
    rw [show 2 * n + 1 - n = n + 1 by omega]
    ring

/-- Unsigned Stirling numbers of the first kind `[n, k]`. -/
def cyc : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => n * cyc n (k + 1) + cyc n k

/-- `esym t j = e_j(1, 2, …, t)`. -/
def esym : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, j + 1 => esym t (j + 1) + (t + 1) * esym t j

theorem esym_succ_succ (t j : ℕ) : esym (t + 1) (j + 1) = esym t (j + 1) + (t + 1) * esym t j := by
  simp [esym]

theorem esym_zero_right (t : ℕ) : esym t 0 = 1 := by
  cases t <;> rfl

theorem esym_eq_zero : ∀ {t j : ℕ}, t < j → esym t j = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => by simp [esym]
  | _ + 1, 0, h => absurd h (by omega)
  | t + 1, j + 1, h => by
    rw [esym_succ_succ, esym_eq_zero (by omega : t < j + 1), esym_eq_zero (by omega : t < j)]
    ring

theorem cyc_succ_succ (n k : ℕ) : cyc (n + 1) (k + 1) = n * cyc n (k + 1) + cyc n k := by
  simp [cyc]

theorem cyc_eq_zero : ∀ {n k : ℕ}, n < k → cyc n k = 0
  | 0, k, h => by simp [cyc]; omega
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rw [cyc_succ_succ, cyc_eq_zero (by omega : n < k + 1), cyc_eq_zero (by omega : n < k)]
    ring

theorem cyc_self : ∀ n : ℕ, cyc n n = 1
  | 0 => by simp [cyc]
  | n + 1 => by rw [cyc_succ_succ, cyc_eq_zero (by omega : n < n + 1), cyc_self n]; ring

/-- `[t+1, t+1-j] = e_j(1, …, t)`. -/
theorem cyc_eq_esym : ∀ t j : ℕ, j ≤ t + 1 → cyc (t + 1) (t + 1 - j) = esym t j
  | t, 0, _ => by rw [Nat.sub_zero, cyc_self]; simp [esym]
  | 0, j + 1, h => by
    rw [show 0 + 1 - (j + 1) = 0 by omega]
    simp [cyc, esym]
  | t + 1, j + 1, h => by
    rcases Nat.lt_or_ge t j with htj | htj
    · have hj : j = t + 1 := by omega
      subst hj
      rw [show t + 1 + 1 - (t + 1 + 1) = 0 by omega, esym_succ_succ,
        esym_eq_zero (by omega : t < t + 1 + 1), esym_eq_zero (by omega : t < t + 1)]
      simp [cyc]
    · rw [show t + 1 + 1 - (j + 1) = (t - j) + 1 by omega, cyc_succ_succ, esym_succ_succ,
        show t - j + 1 = t + 1 - j by omega, cyc_eq_esym t j (by omega),
        show t - j = t + 1 - (j + 1) by omega, cyc_eq_esym t (j + 1) (by omega)]
      ring

theorem esym_sum (j : ℕ) : ∀ T, esym T (j + 1) = ∑ t ∈ range T, (t + 1) * esym t j
  | 0 => by simp [esym]
  | T + 1 => by rw [esym_succ_succ, esym_sum j T, sum_range_succ]

theorem gkp_term (t n i : ℕ) (hi : i ≤ n) :
    i * (t + i).choose (2 * n + 1) + (2 * n + 1 - i) * (t + i + 1).choose (2 * n + 1) =
      (t + 1) * (t + i).choose (2 * n) := by
  have h1 : (t + i + 1).choose (2 * n + 1) =
      (t + i).choose (2 * n) + (t + i).choose (2 * n + 1) := Nat.choose_succ_succ' _ _
  have h2 : (t + i).choose (2 * n + 1) * (2 * n + 1) =
      (t + i).choose (2 * n) * (t + i - 2 * n) := Nat.choose_succ_right_eq _ _
  rw [h1]
  rcases Nat.lt_or_ge (t + i) (2 * n) with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : t + i < 2 * n + 1)]
    ring
  · zify [h, (by omega : i ≤ 2 * n + 1)] at h2 ⊢
    linear_combination h2

/-- GKP (6.44) in the form `e_n(1, …, t) = ∑ₖ E₂(n,k) C(t+k, 2n)`. -/
theorem esym_eq_E2 (n : ℕ) :
    ∀ t, esym t n = ∑ k ∈ range (n + 1), E2 n k * (t + k).choose (2 * n) := by
  induction n with
  | zero => intro t; simp [esym, E2_zero_left]
  | succ n ih =>
    intro t
    induction t with
    | zero =>
      rw [esym_eq_zero (by omega : 0 < n + 1)]
      symm
      apply sum_eq_zero
      intro k hk
      rw [Nat.choose_eq_zero_of_lt (by simp at hk ⊢; omega), mul_zero]
    | succ t iht =>
      rw [esym_succ_succ, iht, ih t]
      have hP : ∀ k, E2 (n + 1) k * (t + 1 + k).choose (2 * (n + 1)) =
          E2 (n + 1) k * (t + k).choose (2 * n + 1) +
            E2 (n + 1) k * (t + k).choose (2 * (n + 1)) := by
        intro k
        rw [show t + 1 + k = t + k + 1 by ring, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
          Nat.choose_succ_succ', mul_add]
      have hA : ∑ k ∈ range (n + 1), (k + 1) * E2 n (k + 1) * (t + (k + 1)).choose (2 * n + 1) =
          ∑ k ∈ range (n + 1), k * E2 n k * (t + k).choose (2 * n + 1) := by
        have h1 := sum_range_succ' (fun k => k * E2 n k * (t + k).choose (2 * n + 1)) (n + 1)
        have h2 := sum_range_succ (fun k => k * E2 n k * (t + k).choose (2 * n + 1)) (n + 1)
        simp only [E2_eq_zero (by omega : n < n + 1), mul_zero, zero_mul, add_zero] at h2
        simp only [zero_mul, add_zero] at h1
        rw [← h1, h2]
      have hR : ∑ k ∈ range (n + 1 + 1), E2 (n + 1) k * (t + k).choose (2 * n + 1) =
          ∑ k ∈ range (n + 1), E2 n k * (k * (t + k).choose (2 * n + 1) +
            (2 * n + 1 - k) * (t + k + 1).choose (2 * n + 1)) := by
        rw [sum_range_succ' (fun k => E2 (n + 1) k * (t + k).choose (2 * n + 1))]
        simp only [E2_succ_zero, zero_mul, add_zero]
        calc ∑ k ∈ range (n + 1), E2 (n + 1) (k + 1) * (t + (k + 1)).choose (2 * n + 1)
            = ∑ k ∈ range (n + 1), ((k + 1) * E2 n (k + 1) * (t + (k + 1)).choose (2 * n + 1) +
                (2 * n + 1 - k) * E2 n k * (t + k + 1).choose (2 * n + 1)) := by
              apply sum_congr rfl
              intro k _
              rw [E2_succ_succ, show t + (k + 1) = t + k + 1 by ring]
              ring
          _ = _ := by
              rw [sum_add_distrib, hA, ← sum_add_distrib]
              apply sum_congr rfl
              intro k _
              ring
      have key : (t + 1) * ∑ k ∈ range (n + 1), E2 n k * (t + k).choose (2 * n) =
          ∑ k ∈ range (n + 1 + 1), E2 (n + 1) k * (t + k).choose (2 * n + 1) := by
        rw [hR, mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [gkp_term t n k (by rw [mem_range] at hk; omega)]
        ring
      rw [sum_congr rfl fun k _ => hP k, sum_add_distrib, ← key]
      ring
/-- **GKP (6.44).** `[x, x-n] = ∑ₖ E₂(n,k) C(x+k-1, 2n)` for `n < x`. -/
theorem gkp_6_44 {x n : ℕ} (h : n < x) :
    cyc x (x - n) = ∑ k ∈ range (n + 1), E2 n k * (x + k - 1).choose (2 * n) := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  rw [cyc_eq_esym t n (by omega), esym_eq_E2]
  apply sum_congr rfl
  intro k _
  rw [show t + 1 + k - 1 = t + k by omega]

/-- Words `l₁ r₁ l₂ r₂ ⋯ r_{m-1} l_m` with `lᵢ < rᵢ`, `l_{i+1} ≤ rᵢ` and `lᵢ < l_{i+1}`. -/
def Alt : List ℕ → Prop
  | [] => False
  | [_] => True
  | [_, _] => False
  | a :: b :: c :: w => a < b ∧ c ≤ b ∧ a < c ∧ Alt (c :: w)

def decAlt : (w : List ℕ) → Decidable (Alt w)
  | [] => isFalse fun h => h
  | [_] => isTrue trivial
  | [_, _] => isFalse fun h => h
  | a :: b :: c :: w =>
    haveI := decAlt (c :: w)
    decidable_of_iff (a < b ∧ c ≤ b ∧ a < c ∧ Alt (c :: w)) Iff.rfl

instance : DecidablePred Alt := decAlt

theorem alt_cons {a b c : ℕ} {w : List ℕ} :
    Alt (a :: b :: c :: w) ↔ a < b ∧ c ≤ b ∧ a < c ∧ Alt (c :: w) := Iff.rfl

/-- Non-final runs of a flattened word have at least two letters. -/
theorem adj_two_le {S : List (List ℕ)} (hM : Adj MaxR S) (hL : Adj LeadR S) :
    Adj (fun r _ => 2 ≤ r.length) S := by
  rw [adj_iff] at hM hL ⊢
  intro i hi
  obtain ⟨x, hx, y, hy, hyx⟩ := hM i hi
  obtain ⟨x', hx', hxy⟩ := hL i hi y hy
  have hne : x ≠ x' := by omega
  by_contra hlt
  rcases h : S[i] with _ | ⟨z, _ | ⟨z', r⟩⟩
  · rw [h] at hx; simp at hx
  · rw [h] at hx hx'
    simp only [List.mem_singleton] at hx hx'
    exact hne (hx.trans hx'.symm)
  · rw [h] at hlt; simp at hlt

theorem len_flatten_ge : ∀ {S : List (List ℕ)}, S ≠ [] → (∀ r ∈ S, r ≠ []) →
    Adj (fun r _ => 2 ≤ r.length) S → 2 * S.length ≤ S.flatten.length + 1
  | [], h, _, _ => absurd rfl h
  | [r], _, h, _ => by
    have := List.length_pos_of_ne_nil (h r (by simp))
    simp
    omega
  | r :: r' :: S, _, h, hA => by
    rw [adj_cons_cons] at hA
    have ih := len_flatten_ge (S := r' :: S) (by simp)
      (fun q hq => h q (List.mem_cons_of_mem _ hq)) hA.2
    simp only [List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    have := hA.1
    omega

theorem alt_of_len : ∀ {S : List (List ℕ)}, S ≠ [] → (∀ r ∈ S, r ≠ [] ∧ r.Pairwise (· < ·)) →
    Adj MaxR S → Adj LeadR S → S.flatten.length + 1 = 2 * S.length → Alt S.flatten
  | [], h, _, _, _, _ => absurd rfl h
  | [r], _, _, _, _, hlen => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
      List.length_nil] at hlen ⊢
    rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
    · exact absurd hlen (by simp)
    · trivial
    · exact absurd hlen (by simp only [List.length_cons]; omega)
  | r :: r' :: S, _, h, hM, hL, hlen => by
    have h2 := adj_two_le hM hL
    rw [adj_cons_cons] at hM hL h2
    have hseg' : ∀ q ∈ r' :: S, q ≠ [] ∧ q.Pairwise (· < ·) :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hge := len_flatten_ge (S := r' :: S) (by simp) (fun q hq => (hseg' q hq).1)
      (adj_two_le hM.2 hL.2)
    have hr2 := h2.1
    simp only [List.flatten_cons, List.length_append, List.length_cons] at hlen hge
    have hr : r.length = 2 := by omega
    have ih := alt_of_len (S := r' :: S) (by simp) hseg' hM.2 hL.2
      (by simp only [List.flatten_cons, List.length_append, List.length_cons]; omega)
    obtain ⟨-, hs⟩ := h r (by simp)
    obtain ⟨hne', hs'⟩ := hseg' r' (by simp)
    rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨d, r⟩⟩⟩
    · exact absurd hr (by simp)
    · exact absurd hr (by simp)
    · rcases r' with _ | ⟨c, r'⟩
      · exact absurd rfl hne'
      · simp only [List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
        obtain ⟨x, hx, y, hy, hyx⟩ := hM.1
        obtain ⟨x', hx', hx'c⟩ := hL.1 c (by simp)
        have hab : a < b := (List.pairwise_cons.1 hs).1 b (by simp)
        have hcy : c ≤ y := by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.1 hs').1 y hy)
        have hac : a < c := by
          rcases List.mem_cons.1 hx' with rfl | hx'
          · exact hx'c
          · rw [List.mem_singleton] at hx'
            subst hx'
            omega
        have hcb : c ≤ b := by
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · rw [List.mem_singleton] at hx
            subst hx
            omega
        exact alt_cons.2 ⟨hab, hcb, hac, ih⟩
    · exact absurd hr (by simp only [List.length_cons]; omega)

theorem runs_of_alt : ∀ {u : List ℕ}, Alt u →
    IsFlat u ∧ 2 * (runs u).length = u.length + 1
  | [], h => False.elim h
  | [a], _ => by
    refine ⟨?_, rfl⟩
    simp [IsFlat, leaders, runs, consRun]
  | [_, _], h => False.elim h
  | a :: b :: c :: w, h => by
    obtain ⟨hab, hcb, hac, h'⟩ := alt_cons.1 h
    obtain ⟨ihf, ihl⟩ := runs_of_alt h'
    obtain ⟨r, S, hr⟩ := runs_cons_head c w
    have h1 : runs (b :: c :: w) = [b] :: (c :: r) :: S := by
      rw [runs_cons_of hr, if_neg (by omega)]
    have h2 : runs (a :: b :: c :: w) = [a, b] :: (c :: r) :: S := by
      rw [runs_cons_of h1, if_pos hab]
    rw [hr] at ihl
    refine ⟨?_, ?_⟩
    · unfold IsFlat leaders at ihf ⊢
      rw [hr] at ihf
      rw [h2]
      simp only [List.map_cons, List.headD_cons] at ihf ⊢
      rw [List.pairwise_cons]
      refine ⟨?_, ihf⟩
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hac
      · exact lt_trans hac ((List.pairwise_cons.1 ihf).1 l hl)
    · rw [h2]
      simp only [List.length_cons] at ihl ⊢
      omega

/-- Extremal flattened words: length `2m - 1` with `m` runs are exactly the `Alt` words. -/
theorem flat_iff_alt {m : ℕ} {u : List ℕ} (hu : u.length = 2 * m + 1) :
    (IsFlat u ∧ (runs u).length = m + 1) ↔ Alt u := by
  constructor
  · rintro ⟨hflat, hm⟩
    have h := alt_of_len (S := runs u) (runs_ne_nil (by rintro rfl; simp at hu))
      (runs_seg u) (runs_max u) ((isFlat_iff_lead u).1 hflat)
      (by rw [flatten_runs, hu, hm]; ring)
    rwa [flatten_runs] at h
  · intro h
    obtain ⟨hf, hl⟩ := runs_of_alt h
    exact ⟨hf, by omega⟩

/-- Flattened words with `m` runs have length at least `2m - 1`. -/
theorem two_mul_le_length {u : List ℕ} (hflat : IsFlat u) (hu : u ≠ []) :
    2 * (runs u).length ≤ u.length + 1 := by
  have := len_flatten_ge (S := runs u) (runs_ne_nil hu) (fun r hr => (runs_seg u r hr).1)
    (adj_two_le (runs_max u) ((isFlat_iff_lead u).1 hflat))
  rwa [flatten_runs] at this

theorem s_eq_zero_of_short {n m : ℕ} (hm : 1 ≤ m) (h : n + 1 < 2 * m) : s n m = 0 := by
  unfold s
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro r hr ⟨hflat, hrm⟩
  have hlen := (mem_FR.1 hr).1
  have hne : r ≠ [] := by
    rintro rfl
    simp [runs] at hrm
    omega
  have := two_mul_le_length hflat hne
  omega

theorem map_inj_of {g : ℕ → ℕ} : ∀ {u u' : List ℕ},
    (∀ a ∈ u, ∀ b ∈ u', g a = g b → a = b) → u.map g = u'.map g → u = u'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | a :: u, b :: u', H, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [H a (by simp) b (by simp) h.1, map_inj_of (fun x hx y hy =>
      H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h.2]

theorem packMap_eq_of_toFinset {u u' : List ℕ} (h : u.toFinset = u'.toFinset) :
    packMap u = packMap u' := by
  funext a
  rw [packMap, packMap, h]

theorem sort_pairwise_lt (U : Finset ℕ) : (U.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((pairwise_sort _ (· ≤ ·)).and (sort_nodup _ (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Words over `N` letters with a given packing `v` (using `K` letters): `C(N, K)` of them. -/
theorem card_pack_fiber {n m N K : ℕ} {v : List ℕ} (hv : v ∈ pkset n m K) :
    ((words n N).filter fun u => (IsFlat u ∧ (runs u).length = m) ∧ pack u = v).card =
      N.choose K := by
  rw [pkset, mem_filter] at hv
  obtain ⟨hvw, hall, hflat, hm⟩ := hv
  have hP := packed_of_mem_words hvw hall
  rw [show N.choose K = (powersetCard K (range N)).card by rw [card_powersetCard, card_range]]
  apply card_bij (fun u _ => u.toFinset)
  · intro u hu
    rw [mem_filter] at hu
    obtain ⟨hw, -, hpu⟩ := hu
    rw [mem_powersetCard]
    refine ⟨fun a ha => mem_range.2 ((mem_words.1 hw).2 a (List.mem_toFinset.1 ha)), ?_⟩
    rw [← toFinset_card_map (ordPres_packMap u), ← pack, hpu, packed_card hP]
  · intro u₁ hu₁ u₂ hu₂ h
    rw [mem_filter] at hu₁ hu₂
    have hp : u₁.map (packMap u₂) = u₂.map (packMap u₂) := by
      have h12 := hu₁.2.2.trans hu₂.2.2.symm
      unfold pack at h12
      rwa [packMap_eq_of_toFinset h] at h12
    refine map_inj_of (fun a ha b hb hab => ?_) hp
    have ha' : a ∈ u₂ := by
      rw [← List.mem_toFinset, ← h, List.mem_toFinset]
      exact ha
    exact (ordPres_packMap u₂).inj ha' hb hab
  · intro U hU
    rw [mem_powersetCard] at hU
    obtain ⟨hUN, hUK⟩ := hU
    set l := U.sort (· ≤ ·) with hl
    have hls : l.Pairwise (· < ·) := sort_pairwise_lt U
    have hll : l.length = K := by rw [hl, length_sort, hUK]
    have hlU : ∀ x, x ∈ l ↔ x ∈ U := fun x => mem_sort _
    set g : ℕ → ℕ := fun j => l.getD j 0 with hg
    have hgv : ∀ j (hj : j < K), g j = l[j]'(by rw [hll]; exact hj) :=
      fun j _ => List.getD_eq_getElem _ _ _
    have hord : OrdPres g v := by
      intro a ha b hb
      have ha' := (hP a).1 ha
      have hb' := (hP b).1 hb
      rw [hgv a ha', hgv b hb']
      have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
        fun i j hi hj hij => List.pairwise_iff_getElem.1 hls i j hi hj hij
      constructor
      · intro h
        by_contra hab
        rcases Nat.lt_or_ge b a with hba | hba
        · have := key b a (by omega) (by omega) hba
          omega
        · have : a = b := by omega
          subst this
          omega
      · intro h
        exact key a b (by omega) (by omega) h
    refine ⟨v.map g, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_words.2 ⟨by rw [List.length_map]; exact (mem_words.1 hvw).1, ?_⟩,
        ⟨(isFlat_map hord).2 hflat, by rw [runs_length_map hord, hm]⟩, ?_⟩
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        have hjK := (hP j).1 hj
        rw [hgv j hjK]
        exact mem_range.1 (hUN ((hlU _).1 (List.getElem_mem _)))
      · rw [pack_map hord, pack_of_packed hP]
    · rw [toFinset_map_eq, packed_toFinset hP]
      ext x
      rw [mem_image, ← hlU, List.mem_iff_getElem]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' := mem_range.1 hj
        exact ⟨j, by omega, (hgv j hj').symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, mem_range.2 (by omega), hgv j (by omega)⟩

/-- Compression: words over `N` letters versus packed words. -/
theorem compress (n m N : ℕ) :
    ((words n N).filter fun u => IsFlat u ∧ (runs u).length = m).card =
      ∑ K ∈ range (n + 1), N.choose K * (pkset n m K).card := by
  rw [card_eq_sum_card_fiberwise (f := fun u => u.toFinset.card) (t := range (n + 1))]
  · apply sum_congr rfl
    intro K _
    rw [card_eq_sum_card_fiberwise (f := pack) (t := pkset n m K)]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro v hv
      rw [← card_pack_fiber (N := N) hv]
      congr 1
      ext u
      rw [mem_filter, mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨⟨hw, hq⟩, -⟩, hp⟩
        exact ⟨hw, hq, hp⟩
      · rintro ⟨hw, hq, hp⟩
        refine ⟨⟨⟨hw, hq⟩, ?_⟩, hp⟩
        have hv' := hv
        rw [pkset, mem_filter] at hv'
        have hP := packed_of_mem_words hv'.1 hv'.2.1
        show u.toFinset.card = K
        rw [← toFinset_card_map (ordPres_packMap u), ← pack, hp, packed_card hP]
    · intro u hu
      rw [mem_coe, mem_filter, mem_filter] at hu
      obtain ⟨⟨hw, hflat, hm⟩, hK⟩ := hu
      have hK' : u.toFinset.card = K := hK
      rw [mem_coe, pkset, mem_filter]
      have hP := packed_pack u
      rw [hK'] at hP
      refine ⟨mem_words.2 ⟨by rw [pack, List.length_map]; exact (mem_words.1 hw).1,
        fun a ha => (hP a).1 ha⟩, fun j hj => (hP j).2 hj, (isFlat_map (ordPres_packMap u)).2 hflat,
        by rw [pack, runs_length_map (ordPres_packMap u), hm]⟩
  · intro u hu
    rw [mem_coe, mem_filter] at hu
    rw [mem_coe, mem_range]
    show u.toFinset.card < n + 1
    have := (mem_words.1 hu.1).1
    have := List.toFinset_card_le u
    omega

theorem sum_words_two {M : Type*} [AddCommMonoid M] (n N : ℕ) (f : List ℕ → M) :
    ∑ w ∈ words (n + 2) N, f w =
      ∑ a ∈ range N, ∑ b ∈ range N, ∑ w ∈ words n N, f (a :: b :: w) := by
  rw [sum_words_succ]
  apply sum_congr rfl
  intro a _
  rw [sum_words_succ]

/-- `Alt` words of length `2j+1` over `N` letters with first letter `l`. -/
def altCount (N j l : ℕ) : ℕ :=
  ((words (2 * j + 1) N).filter fun u => Alt u ∧ u.headD 0 = l).card

theorem altCount_zero {N l : ℕ} (hl : l < N) : altCount N 0 l = 1 := by
  unfold altCount
  rw [card_eq_one]
  refine ⟨[l], ?_⟩
  ext u
  rw [mem_filter, mem_words, mem_singleton]
  constructor
  · rintro ⟨⟨hlen, -⟩, -, hh⟩
    rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · exact absurd hlen (by simp)
    · rw [List.headD_cons] at hh
      rw [hh]
    · exact absurd hlen (by simp)
  · rintro rfl
    exact ⟨⟨rfl, fun a ha => by rw [List.mem_singleton] at ha; omega⟩, trivial, rfl⟩

theorem altCount_succ {N l : ℕ} (hl : l < N) (j : ℕ) :
    altCount N (j + 1) l = ∑ c ∈ range N, if l < c then (N - c) * altCount N j c else 0 := by
  unfold altCount
  rw [card_filter, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, sum_words_two,
    sum_eq_single l]
  · have hR : ∀ c ∈ range N, (if l < c then (N - c) * ((words (2 * j + 1) N).filter
          fun u => Alt u ∧ u.headD 0 = c).card else 0) =
        ∑ w ∈ words (2 * j + 1) N, if Alt w ∧ w.headD 0 = c ∧ l < c then N - c else 0 := by
      intro c _
      rw [card_filter, mul_sum]
      by_cases hlc : l < c
      · rw [if_pos hlc]
        apply sum_congr rfl
        intro w _
        by_cases hw : Alt w ∧ w.headD 0 = c
        · rw [if_pos hw, if_pos ⟨hw.1, hw.2, hlc⟩, mul_one]
        · rw [if_neg hw, if_neg (fun h => hw ⟨h.1, h.2.1⟩), mul_zero]
      · rw [if_neg hlc]
        symm
        apply sum_eq_zero
        intro w _
        rw [if_neg (fun h => hlc h.2.2)]
    rw [sum_congr rfl hR]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    obtain ⟨hlen, hlet⟩ := mem_words.1 hw
    obtain ⟨c, w', rfl⟩ : ∃ c w', w = c :: w' := by
      cases w with
      | nil => exact absurd hlen (by simp)
      | cons c w' => exact ⟨c, w', rfl⟩
    have hc : c < N := hlet c (by simp)
    have hRc : ∑ c' ∈ range N, (if Alt (c :: w') ∧ (c :: w').headD 0 = c' ∧ l < c' then N - c'
        else 0) = if Alt (c :: w') ∧ l < c then N - c else 0 := by
      rw [sum_eq_single c]
      · by_cases hA : Alt (c :: w') ∧ l < c
        · rw [if_pos ⟨hA.1, rfl, hA.2⟩, if_pos hA]
        · rw [if_neg (fun h => hA ⟨h.1, h.2.2⟩), if_neg hA]
      · intro c' _ hne
        rw [if_neg (fun h => hne h.2.1.symm)]
      · intro h
        exact absurd (mem_range.2 hc) h
    rw [hRc]
    by_cases hA : Alt (c :: w') ∧ l < c
    · rw [if_pos hA]
      have hb : ∀ b ∈ range N, (if Alt (l :: b :: c :: w') ∧ (l :: b :: c :: w').headD 0 = l
          then 1 else 0) = if c ≤ b then 1 else 0 := by
        intro b _
        by_cases hcb : c ≤ b
        · rw [if_pos ⟨alt_cons.2 ⟨by omega, hcb, hA.2, hA.1⟩, rfl⟩, if_pos hcb]
        · rw [if_neg (fun h => hcb (alt_cons.1 h.1).2.1), if_neg hcb]
      rw [sum_congr rfl hb, ← card_filter]
      have hI : (range N).filter (fun b => c ≤ b) = Ico c N := by
        ext b
        rw [mem_filter, mem_range, mem_Ico]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [hI, Nat.card_Ico]
    · rw [if_neg hA]
      apply sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      obtain ⟨-, -, h3, h4⟩ := alt_cons.1 h.1
      exact hA ⟨h4, h3⟩
  · intro a _ hal
    apply sum_eq_zero
    intro b _
    apply sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    exact hal h.2
  · intro h
    exact absurd (mem_range.2 hl) h

theorem altCount_eq (N : ℕ) : ∀ j l, l < N → altCount N j l = esym (N - 1 - l) j
  | 0, l, hl => by
    rw [altCount_zero hl, esym_zero_right]
  | j + 1, l, hl => by
    rw [altCount_succ hl, esym_sum]
    have h1 : ∀ c ∈ range N, (if l < c then (N - c) * altCount N j c else 0) =
        (fun t => if t < N - 1 - l then (t + 1) * esym t j else 0) (N - 1 - c) := by
      intro c hc
      have hc' := mem_range.1 hc
      show _ = if N - 1 - c < N - 1 - l then (N - 1 - c + 1) * esym (N - 1 - c) j else 0
      by_cases hlc : l < c
      · rw [if_pos hlc, if_pos (by omega), altCount_eq N j c hc',
          show N - 1 - c + 1 = N - c by omega]
      · rw [if_neg hlc, if_neg (by omega)]
    rw [sum_congr rfl h1,
      sum_range_reflect (fun t => if t < N - 1 - l then (t + 1) * esym t j else 0) N,
      ← sum_filter]
    congr 1
    ext t
    rw [mem_filter, mem_range, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem card_alt (N j : ℕ) :
    ((words (2 * j + 1) N).filter Alt).card = ∑ t ∈ range N, esym t j := by
  rw [card_eq_sum_card_fiberwise (f := fun u => u.headD 0) (t := range N)]
  · rw [← sum_range_reflect (fun t => esym t j) N]
    apply sum_congr rfl
    intro l hl
    show _ = esym (N - 1 - l) j
    rw [filter_filter, ← altCount_eq N j l (mem_range.1 hl)]
    rfl
  · intro u hu
    rw [mem_coe, mem_filter] at hu
    rw [mem_coe, mem_range]
    obtain ⟨hlen, hlet⟩ := mem_words.1 hu.1
    cases u with
    | nil => exact absurd hlen (by simp)
    | cons a u => exact hlet a (by simp)

theorem hockey (k r : ℕ) : ∀ N,
    ∑ t ∈ range N, (t + k).choose r + k.choose (r + 1) = (N + k).choose (r + 1)
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, add_right_comm, hockey k r N, show N + 1 + k = N + k + 1 by ring,
      Nat.choose_succ_succ']
    ring

theorem binom_unique (D : ℕ) (a b : ℕ → ℕ)
    (h : ∀ N : ℕ, ∑ K ∈ range (D + 1), N.choose K * a K = ∑ K ∈ range (D + 1), N.choose K * b K) :
    ∀ K ≤ D, a K = b K := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK
    have e : ∀ c : ℕ → ℕ, ∑ K' ∈ range (D + 1), K.choose K' * c K' =
        ∑ K' ∈ range K, K.choose K' * c K' + c K := by
      intro c
      rw [← sum_subset (fun x hx => mem_range.2 (by have := mem_range.1 hx; omega) :
          range (K + 1) ⊆ range (D + 1)), sum_range_succ, Nat.choose_self, one_mul]
      intro K' _ hK''
      rw [mem_range, not_lt] at hK''
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    have hN := h K
    rw [e, e] at hN
    have hlow : ∑ K' ∈ range K, K.choose K' * a K' = ∑ K' ∈ range K, K.choose K' * b K' :=
      sum_congr rfl fun K' hK' => by
        rw [ih K' (mem_range.1 hK') (by have := mem_range.1 hK'; omega)]
    omega

theorem s_extremal (n : ℕ) : s (2 * n + 1) (n + 1) = ∑ k ∈ range (n + 1), E2 n k * 2 ^ k := by
  have hF : ∀ N : ℕ, ∑ K ∈ range (2 * n + 1 + 1), N.choose K * (pkset (2 * n + 1) (n + 1) K).card =
      ∑ K ∈ range (2 * n + 1 + 1), N.choose K *
        ∑ k ∈ range (n + 1), E2 n k * k.choose (2 * n + 1 - K) := by
    intro N
    rw [← compress]
    have h1 : ((words (2 * n + 1) N).filter fun u => IsFlat u ∧ (runs u).length = n + 1) =
        (words (2 * n + 1) N).filter Alt := by
      ext u
      rw [mem_filter, mem_filter]
      constructor
      · rintro ⟨hw, h⟩
        exact ⟨hw, (flat_iff_alt (mem_words.1 hw).1).1 h⟩
      · rintro ⟨hw, h⟩
        exact ⟨hw, (flat_iff_alt (mem_words.1 hw).1).2 h⟩
    have hv : ∀ k, (N + k).choose (2 * n + 1) =
        ∑ K ∈ range (2 * n + 1 + 1), N.choose K * k.choose (2 * n + 1 - K) := by
      intro k
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => N.choose i * k.choose j)]
    have hk : ∀ k ∈ range (n + 1), ∑ t ∈ range N, E2 n k * (t + k).choose (2 * n) =
        ∑ K ∈ range (2 * n + 1 + 1), E2 n k * (N.choose K * k.choose (2 * n + 1 - K)) := by
      intro k hk
      rw [← mul_sum, ← mul_sum, ← hv]
      congr 1
      have := hockey k (2 * n) N
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega : k < 2 * n + 1),
        add_zero] at this
      exact this
    rw [h1, card_alt]
    simp only [esym_eq_E2]
    rw [sum_comm, sum_congr rfl hk, sum_comm]
    apply sum_congr rfl
    intro K _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  have hcγ := binom_unique (2 * n + 1) _ _ hF
  rw [s_eq_sum_pk, sum_congr rfl fun K hK => hcγ K (by rw [mem_range] at hK; omega), sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← mul_sum]
  congr 1
  have hk' : k ≤ n := by rw [mem_range] at hk; omega
  have hr := sum_range_reflect (fun i => k.choose i) (2 * n + 1 + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr, ← Nat.sum_range_choose k]
  symm
  apply sum_subset
  · intro i hi
    rw [mem_range] at hi ⊢
    omega
  · intro i _ hi
    rw [mem_range, not_lt] at hi
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- **Theorem B.** For `m ≥ 1`, every flattened ranking with `m` runs has length at least
`2m - 1`, the bound is attained, and `s (2m-1) m = ∑_{i<m} E₂(m-1, i) 2ⁱ` (OEIS A112487). -/
theorem theoremB {m : ℕ} (hm : 1 ≤ m) :
    (∀ n, s n m ≠ 0 → 2 * m - 1 ≤ n) ∧
      s (2 * m - 1) m = ∑ i ∈ range m, E2 (m - 1) i * 2 ^ i ∧ s (2 * m - 1) m ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel, s_extremal]
  refine ⟨fun n' hn' => ?_, rfl, ?_⟩
  · by_contra hlt
    exact hn' (s_eq_zero_of_short (by omega) (by omega))
  · apply Nat.pos_iff_ne_zero.1
    refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => Nat.zero_le (E2 n i * 2 ^ i))
      (mem_range.2 (Nat.lt_succ_self n)))
    rw [E2_self]
    positivity

/-! ## The conjectures as printed -/

/-- `∏_{i=1}^{N} (1 + x(1+x)^i)`. -/
noncomputable def hannaProd (N : ℕ) : PowerSeries ℤ := ∏ i ∈ range N, (1 + X * (1 + X) ^ (i + 1))

theorem coeff_one_add_X_pow (M : ℕ) :
    PowerSeries.coeff 0 ((1 + X : PowerSeries ℤ) ^ M) = 1 ∧
      PowerSeries.coeff 1 ((1 + X : PowerSeries ℤ) ^ M) = M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, mul_add, mul_one, map_add, map_add, PowerSeries.coeff_zero_mul_X,
      PowerSeries.coeff_succ_mul_X, ih.1, ih.2]
    exact ⟨by norm_num, by norm_num⟩

theorem coeff_hannaProd (N : ℕ) :
    PowerSeries.coeff 0 (hannaProd N) = 1 ∧ PowerSeries.coeff 1 (hannaProd N) = N ∧
      PowerSeries.coeff 2 (hannaProd N) = (N : ℤ) ^ 2 := by
  induction N with
  | zero => simp [hannaProd]
  | succ N ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    obtain ⟨q0, q1⟩ := coeff_one_add_X_pow (N + 1)
    have g0 : PowerSeries.coeff 0 (1 + X * (1 + X) ^ (N + 1) : PowerSeries ℤ) = 1 := by
      rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_zero_one]
    have g1 : PowerSeries.coeff 1 (1 + X * (1 + X) ^ (N + 1) : PowerSeries ℤ) = 1 := by
      rw [map_add, PowerSeries.coeff_succ_X_mul, q0, PowerSeries.coeff_one, if_neg one_ne_zero,
        zero_add]
    have g2 : PowerSeries.coeff 2 (1 + X * (1 + X) ^ (N + 1) : PowerSeries ℤ) = N + 1 := by
      rw [map_add, PowerSeries.coeff_succ_X_mul, q1, PowerSeries.coeff_one,
        if_neg two_ne_zero, zero_add]
      push_cast
      rfl
    have hP : hannaProd (N + 1) = hannaProd N * (1 + X * (1 + X) ^ (N + 1)) := by
      rw [hannaProd, prod_range_succ]
      rfl
    rw [hP]
    refine ⟨?_, ?_, ?_⟩
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_one, h0, g0, mul_one]
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ, sum_range_one]
      show PowerSeries.coeff 0 (hannaProd N) * PowerSeries.coeff 1 _ +
        PowerSeries.coeff 1 (hannaProd N) * PowerSeries.coeff 0 _ = _
      rw [h0, h1, g0, g1]
      push_cast
      ring
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ, sum_range_succ, sum_range_one]
      show PowerSeries.coeff 0 (hannaProd N) * PowerSeries.coeff 2 _ +
        PowerSeries.coeff 1 (hannaProd N) * PowerSeries.coeff 1 _ +
        PowerSeries.coeff 2 (hannaProd N) * PowerSeries.coeff 0 _ = _
      rw [h0, h1, h2, g0, g1, g2]
      push_cast
      ring

theorem hasSum_sq_div : HasSum (fun N : ℕ => ((N : ℝ) ^ 2) / 2 ^ (N + 1)) 3 := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 := hasSum_choose_mul_geometric_of_norm_lt_one 0 hr
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have h := (((h2.mul_left 2).sub (h1.mul_left 3)).add h0).mul_left (1 / 2)
  have e : (fun N : ℕ => ((N : ℝ) ^ 2) / 2 ^ (N + 1)) = fun i : ℕ => (1 / 2 : ℝ) *
      (2 * (((i + 2).choose 2 : ℕ) * (1 / 2) ^ i) - 3 * (((i + 1).choose 1 : ℕ) * (1 / 2) ^ i) +
        ((i + 0).choose 0 : ℕ) * (1 / 2) ^ i) := by
    funext N
    have hc : (((N + 2).choose 2 : ℕ) : ℝ) = (N + 2) * (N + 1) / 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hc, Nat.choose_one_right, add_zero, Nat.choose_zero_right, div_pow, one_pow]
    push_cast
    field_simp
    ring
  have hv : (3 : ℝ) = 1 / 2 * (2 * (1 / (1 - 1 / 2) ^ (2 + 1)) - 3 * (1 / (1 - 1 / 2) ^ (1 + 1)) +
      1 / (1 - 1 / 2) ^ (0 + 1)) := by norm_num
  rw [← hv] at h
  rw [e]
  exact h

theorem sTot_two : sTot 2 = 1 := by decide

/-- Conjecture 4.3 as printed, `∑ₙ sₙ xⁿ = ∑_{N ≥ 0} 2^{-(N+1)} ∏_{i=1}^{N} (1 + x(1+x)^i)`
coefficientwise, is false: at `n = 2` the left side is `s₂ = 1` and the right side is
`∑_N N²/2^{N+1} = 3`. -/
theorem conj_4_3_literal_false :
    ¬ ∀ n : ℕ, HasSum (fun N : ℕ => ((PowerSeries.coeff n (hannaProd N) : ℤ) : ℝ) / 2 ^ (N + 1))
      (sTot n) := by
  intro h
  have h2 := h 2
  have e : (fun N : ℕ => ((PowerSeries.coeff 2 (hannaProd N) : ℤ) : ℝ) / 2 ^ (N + 1)) =
      fun N : ℕ => ((N : ℝ) ^ 2) / 2 ^ (N + 1) := by
    funext N
    rw [(coeff_hannaProd N).2.2, Int.cast_pow, Int.cast_natCast]
  rw [e, sTot_two, Nat.cast_one] at h2
  have := h2.unique hasSum_sq_div
  norm_num at this

theorem pairwise_of_runs_one {u : List ℕ} (h : (runs u).length = 1) : u.Pairwise (· < ·) := by
  have hu := flatten_runs u
  have hs := runs_seg u
  rcases hR : runs u with _ | ⟨r, _ | ⟨r', S⟩⟩
  · rw [hR] at h
    exact absurd h (by simp)
  · rw [hR] at hu hs
    rw [List.flatten_cons, List.flatten_nil, List.append_nil] at hu
    rw [← hu]
    exact (hs r (List.mem_singleton_self r)).2
  · rw [hR] at h
    exact absurd h (by simp)

theorem eq_range_of {u : List ℕ} {k : ℕ} (hP : Packed k u) (hs : u.Pairwise (· < ·)) :
    u = List.range k := by
  have h1 : u.toFinset.sort (· ≤ ·) = u :=
    (List.toFinset_sort (· ≤ ·) (nodup_of_pairwise_lt hs)).2 (hs.imp le_of_lt)
  have h2 : (List.range k).toFinset.sort (· ≤ ·) = List.range k :=
    (List.toFinset_sort (· ≤ ·) List.nodup_range).2 (List.pairwise_lt_range.imp le_of_lt)
  have h3 : u.toFinset = (List.range k).toFinset := by
    rw [packed_toFinset hP]
    ext j
    rw [mem_range, List.mem_toFinset, List.mem_range]
  rw [← h1, ← h2, h3]

theorem pkset_one {n k : ℕ} (hn : 1 ≤ n) : (pkset n 1 k).card = if k = n then 1 else 0 := by
  split_ifs with hk
  · subst hk
    rw [card_eq_one]
    refine ⟨List.range k, ?_⟩
    ext u
    rw [pkset, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hw, hall, -, hm⟩
      exact eq_range_of (packed_of_mem_words hw hall) (pairwise_of_runs_one hm)
    · rintro rfl
      have hne : List.range k ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_range, List.length_nil] at this
        omega
      have hR : runs (List.range k) = [List.range k] := by
        have := runs_flatten [List.range k] (fun r hr => by
          rw [List.mem_singleton] at hr
          subst hr
          exact ⟨hne, List.pairwise_lt_range⟩) trivial
        rwa [List.flatten_cons, List.flatten_nil, List.append_nil] at this
      refine ⟨mem_words.2 ⟨List.length_range, fun a ha => List.mem_range.1 ha⟩,
        fun j hj => List.mem_range.2 hj, ?_, by rw [hR]; rfl⟩
      unfold IsFlat leaders
      rw [hR, List.map_cons, List.map_nil]
      exact List.pairwise_singleton _ _
  · rw [card_eq_zero, pkset, filter_eq_empty_iff]
    rintro u hu ⟨hall, -, hm⟩
    apply hk
    have hP := packed_of_mem_words hu hall
    have := eq_range_of hP (pairwise_of_runs_one hm)
    have hlen := (mem_words.1 hu).1
    rw [this, List.length_range] at hlen
    exact hlen

theorem s_one {n : ℕ} (hn : 1 ≤ n) : s n 1 = 1 := by
  rw [s_eq_sum_pk, sum_congr rfl fun k _ => pkset_one hn,
    sum_ite_eq' (range (n + 1)) n (fun _ => 1), if_pos (mem_range.2 (by omega))]

/-- Conjecture 4.4 as printed, `s(2j+1, j-1) = ∑_{i<j} E₂(2j+1, i) 2ⁱ`, is false at `j = 2`:
`s(5,1) = 1` while the right side is `E₂(5,0) + 2 E₂(5,1) = 2`. -/
theorem conj_4_4_literal_false :
    ¬ ∀ j : ℕ, 1 ≤ j → s (2 * j + 1) (j - 1) = ∑ i ∈ range j, E2 (2 * j + 1) i * 2 ^ i := by
  intro h
  have h2 := h 2 (by norm_num)
  rw [show 2 * 2 + 1 = 5 by norm_num, show 2 - 1 = 1 by norm_num, s_one (by norm_num)] at h2
  revert h2
  decide

/-! ## Hanna's form of A338793 -/

/-- `Eh j N = e_j((1+x), (1+x)^2, …, (1+x)^N)` with natural coefficients. -/
noncomputable def Eh : ℕ → ℕ → PowerSeries ℕ
  | j, 0 => if j = 0 then 1 else 0
  | 0, N + 1 => Eh 0 N
  | j + 1, N + 1 => (1 + X) ^ (j + 1) * (Eh (j + 1) N + Eh j N)

theorem Eh_zero_right (j : ℕ) : Eh j 0 = if j = 0 then 1 else 0 := by
  cases j <;> rfl

theorem Eh_zero_left : ∀ N, Eh 0 N = 1
  | 0 => rfl
  | N + 1 => by rw [show Eh 0 (N + 1) = Eh 0 N from rfl, Eh_zero_left N]

theorem Eh_succ_succ (j N : ℕ) :
    Eh (j + 1) (N + 1) = (1 + X) ^ (j + 1) * (Eh (j + 1) N + Eh j N) := rfl

theorem Eh_eq_zero : ∀ {j N : ℕ}, N < j → Eh j N = 0
  | j, 0, h => by rw [Eh_zero_right, if_neg (by omega)]
  | 0, _ + 1, h => absurd h (by omega)
  | j + 1, N + 1, h => by
    rw [Eh_succ_succ, Eh_eq_zero (by omega : N < j + 1), Eh_eq_zero (by omega : N < j)]
    simp

theorem prod_expand : ∀ (N : ℕ) (c : PowerSeries ℕ),
    ∏ i ∈ range N, (1 + c * (1 + X) ^ (i + 1)) = ∑ j ∈ range (N + 1), c ^ j * Eh j N
  | 0, c => by simp [Eh_zero_right]
  | N + 1, c => by
    rw [prod_range_succ', sum_range_succ', Eh_zero_left]
    have h1 : ∏ i ∈ range N, (1 + c * (1 + X) ^ (i + 1 + 1)) =
        ∏ i ∈ range N, (1 + c * (1 + X) * (1 + X) ^ (i + 1)) :=
      prod_congr rfl fun i _ => by ring
    rw [h1, prod_expand N (c * (1 + X))]
    have hA : ∑ j ∈ range (N + 1), (c * (1 + X)) ^ j * Eh j N =
        1 + ∑ j ∈ range (N + 1), (c * (1 + X)) ^ (j + 1) * Eh (j + 1) N := by
      rw [sum_range_succ', Eh_zero_left,
        sum_range_succ (fun j => (c * (1 + X)) ^ (j + 1) * Eh (j + 1) N),
        Eh_eq_zero (by omega : N < N + 1)]
      ring
    have hB : (∑ j ∈ range (N + 1), (c * (1 + X)) ^ j * Eh j N) * (c * (1 + X)) =
        ∑ j ∈ range (N + 1), (c * (1 + X)) ^ (j + 1) * Eh j N := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    have hR : ∑ j ∈ range (N + 1), c ^ (j + 1) * Eh (j + 1) (N + 1) =
        ∑ j ∈ range (N + 1), (c * (1 + X)) ^ (j + 1) * Eh (j + 1) N +
          ∑ j ∈ range (N + 1), (c * (1 + X)) ^ (j + 1) * Eh j N := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [Eh_succ_succ, mul_pow]; ring
    rw [hR, ← hB, hA]
    ring

/-- Cast to real coefficients. -/
noncomputable def cN (j n N : ℕ) : ℝ := ((PowerSeries.coeff n (Eh j N) : ℕ) : ℝ)

theorem cN_nonneg (j n N : ℕ) : 0 ≤ cN j n N := Nat.cast_nonneg _

theorem hasSum_of_rec {a R : ℕ → ℝ} {ρ : ℝ} (hR0 : ∀ M, 0 ≤ R M) (ha0 : a 0 = 0)
    (ha : ∀ N, a (N + 1) = a N + R N) (hR : HasSum (fun M => R M / 2 ^ (M + 1)) ρ) :
    HasSum (fun N => a N / 2 ^ (N + 1)) ρ := by
  have hanon : ∀ N, 0 ≤ a N := by
    intro N
    induction N with
    | zero => rw [ha0]
    | succ N ih => rw [ha]; linarith [hR0 N]
  have hP : ∀ K, ∑ N ∈ range K, a N / 2 ^ (N + 1) + a K / 2 ^ K =
      ∑ M ∈ range K, R M / 2 ^ (M + 1) := by
    intro K
    induction K with
    | zero => simp [ha0]
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ, ← ih, ha, pow_succ]
      field_simp
      ring
  have hsum : Summable fun N => a N / 2 ^ (N + 1) := by
    apply summable_of_sum_range_le (c := ρ)
    · intro N
      exact div_nonneg (hanon N) (by positivity)
    · intro K
      have h1 := hP K
      have h2 : ∑ M ∈ range K, R M / 2 ^ (M + 1) ≤ ρ :=
        sum_le_hasSum _ (fun M _ => div_nonneg (hR0 M) (by positivity)) hR
      have h3 : 0 ≤ a K / 2 ^ K := div_nonneg (hanon K) (by positivity)
      linarith
  have hshift := hsum.tsum_eq_zero_add
  obtain ⟨T, hT⟩ := hsum
  rw [hT.tsum_eq] at hshift
  have hsplit : ∀ N, a (N + 1) / 2 ^ (N + 1 + 1) =
      (1 / 2) * (a N / 2 ^ (N + 1)) + (1 / 2) * (R N / 2 ^ (N + 1)) := by
    intro N
    rw [ha, pow_succ]
    field_simp
  have hT2 : HasSum (fun N => a (N + 1) / 2 ^ (N + 1 + 1)) ((1 / 2) * T + (1 / 2) * ρ) := by
    simp only [hsplit]
    exact (hT.mul_left _).add (hR.mul_left _)
  rw [hT2.tsum_eq, ha0, zero_div, zero_add] at hshift
  have : T = ρ := by linarith
  rw [← this]
  exact hT

theorem coeff_zero_one_add_X_pow (m : ℕ) : PowerSeries.coeff 0 ((1 + X : PowerSeries ℕ) ^ m) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- One step of the recursion for the coefficients of `Eh`. -/
theorem cN_succ (j n N : ℕ) : cN (j + 1) n (N + 1) = cN (j + 1) n N +
    (∑ p ∈ antidiagonal n, ((PowerSeries.coeff p.1 ((1 + X : PowerSeries ℕ) ^ (j + 1)) : ℕ) : ℝ) * cN j p.2 N +
      ∑ p ∈ (antidiagonal n).erase (0, n),
        ((PowerSeries.coeff p.1 ((1 + X : PowerSeries ℕ) ^ (j + 1)) : ℕ) : ℝ) * cN (j + 1) p.2 N) := by
  unfold cN
  rw [Eh_succ_succ, PowerSeries.coeff_mul, Nat.cast_sum]
  simp only [map_add, Nat.cast_mul, Nat.cast_add, mul_add, sum_add_distrib]
  rw [← add_sum_erase _ _ (show ((0 : ℕ), n) ∈ antidiagonal n from
    HasAntidiagonal.mem_antidiagonal.2 (zero_add n)), coeff_zero_one_add_X_pow,
    Nat.cast_one, one_mul]
  ring

theorem summable_cN : ∀ j n, Summable fun N => cN j n N / 2 ^ (N + 1) := by
  intro j
  induction j with
  | zero =>
    intro n
    have h : (fun N => cN 0 n N / 2 ^ (N + 1)) = fun N => cN 0 n 0 / 2 / 2 ^ N := by
      funext N
      unfold cN
      rw [Eh_zero_left, Eh_zero_right, if_pos rfl, pow_succ]
      ring
    rw [h]
    exact (hasSum_geometric_two' _).summable
  | succ j ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      set R : ℕ → ℝ := fun N => ∑ p ∈ antidiagonal n,
          ((PowerSeries.coeff p.1 ((1 + X : PowerSeries ℕ) ^ (j + 1)) : ℕ) : ℝ) * cN j p.2 N +
        ∑ p ∈ (antidiagonal n).erase (0, n),
          ((PowerSeries.coeff p.1 ((1 + X : PowerSeries ℕ) ^ (j + 1)) : ℕ) : ℝ) * cN (j + 1) p.2 N
        with hRdef
      have hR0 : ∀ N, 0 ≤ R N := fun N => by
        rw [hRdef]
        exact add_nonneg (sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (cN_nonneg _ _ _))
          (sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (cN_nonneg _ _ _))
      have hRs : Summable fun N => R N / 2 ^ (N + 1) := by
        have e : (fun N => R N / 2 ^ (N + 1)) = fun N =>
            ∑ p ∈ antidiagonal n, ((PowerSeries.coeff p.1 ((1 + X : PowerSeries ℕ) ^ (j + 1)) : ℕ) : ℝ) *
              (cN j p.2 N / 2 ^ (N + 1)) +
            ∑ p ∈ (antidiagonal n).erase (0, n),
              ((PowerSeries.coeff p.1 ((1 + X : PowerSeries ℕ) ^ (j + 1)) : ℕ) : ℝ) *
                (cN (j + 1) p.2 N / 2 ^ (N + 1)) := by
          funext N
          rw [hRdef, add_div, sum_div, sum_div]
          congr 1 <;> apply sum_congr rfl <;> intro p _ <;> ring
        rw [e]
        apply Summable.add
        · exact summable_sum fun p _ => (ih p.2).mul_left _
        · refine summable_sum fun p hp => ((ihn p.2 ?_).mul_left _)
          obtain ⟨hne, hp⟩ := mem_erase.1 hp
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          rcases p with ⟨a, b⟩
          simp only at hp ⊢
          by_contra hb
          apply hne
          rw [Prod.mk.injEq]
          omega
      obtain ⟨ρ, hρ⟩ := hRs
      have ha0 : cN (j + 1) n 0 = 0 := by
        unfold cN
        rw [Eh_zero_right, if_neg (Nat.succ_ne_zero j), map_zero, Nat.cast_zero]
      exact (hasSum_of_rec hR0 ha0 (fun N => cN_succ j n N) hρ).summable

/-- Coefficientwise sum `∑_N 2^{-(N+1)} Eh j N`. -/
noncomputable def Sh (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑' N, cN j n N / 2 ^ (N + 1)

theorem coeff_Sh (j n : ℕ) : PowerSeries.coeff n (Sh j) = ∑' N, cN j n N / 2 ^ (N + 1) := by
  rw [Sh, PowerSeries.coeff_mk]

noncomputable def toR : PowerSeries ℕ →+* PowerSeries ℝ := PowerSeries.map (Nat.castRingHom ℝ)

noncomputable def ZtoR : PowerSeries ℤ →+* PowerSeries ℝ := PowerSeries.map (Int.castRingHom ℝ)

theorem coeff_ZtoR (n : ℕ) (φ : PowerSeries ℤ) :
    PowerSeries.coeff n (ZtoR φ) = ((PowerSeries.coeff n φ : ℤ) : ℝ) :=
  PowerSeries.coeff_map _ _ _

theorem ZtoR_X : ZtoR X = X := PowerSeries.map_X _


theorem coeff_toR (n : ℕ) (φ : PowerSeries ℕ) :
    PowerSeries.coeff n (toR φ) = ((PowerSeries.coeff n φ : ℕ) : ℝ) := by
  rw [toR, PowerSeries.coeff_map]
  rfl

theorem toR_one_add_X_pow (m : ℕ) : toR ((1 + X) ^ m) = (1 + X) ^ m := by
  rw [map_pow, map_add, map_one, toR, PowerSeries.map_X]

theorem cN_succ' (j n N : ℕ) : cN (j + 1) n (N + 1) = ∑ p ∈ antidiagonal n,
    PowerSeries.coeff p.1 ((1 + X : PowerSeries ℝ) ^ (j + 1)) * (cN (j + 1) p.2 N + cN j p.2 N) := by
  unfold cN
  rw [Eh_succ_succ, PowerSeries.coeff_mul, Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  rw [← toR_one_add_X_pow, coeff_toR, map_add, Nat.cast_mul, Nat.cast_add]

theorem Sh_zero : Sh 0 = 1 := by
  ext n
  rw [coeff_Sh]
  have e : ∀ N, cN 0 n N / 2 ^ (N + 1) = cN 0 n 0 / 2 / 2 ^ N := by
    intro N
    unfold cN
    rw [Eh_zero_left, Eh_zero_right, if_pos rfl, pow_succ]
    ring
  rw [tsum_congr e, (hasSum_geometric_two' _).tsum_eq]
  unfold cN
  rw [Eh_zero_right, if_pos rfl, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs <;> simp

theorem Sh_succ (j : ℕ) :
    Sh (j + 1) = PowerSeries.C (1 / 2 : ℝ) * ((1 + X) ^ (j + 1) * (Sh (j + 1) + Sh j)) := by
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, coeff_Sh,
    (summable_cN (j + 1) n).tsum_eq_zero_add]
  have h0 : cN (j + 1) n 0 / 2 ^ (0 + 1) = 0 := by
    unfold cN
    rw [Eh_zero_right, if_neg (Nat.succ_ne_zero j), map_zero, Nat.cast_zero, zero_div]
  rw [h0, zero_add]
  have e : ∀ N, cN (j + 1) n (N + 1) / 2 ^ (N + 1 + 1) = 1 / 2 * ∑ p ∈ antidiagonal n,
      PowerSeries.coeff p.1 ((1 + X : PowerSeries ℝ) ^ (j + 1)) *
        (cN (j + 1) p.2 N / 2 ^ (N + 1) + cN j p.2 N / 2 ^ (N + 1)) := by
    intro N
    rw [cN_succ', mul_sum, sum_div]
    apply sum_congr rfl
    intro p _
    rw [show (2 : ℝ) ^ (N + 1 + 1) = 2 ^ (N + 1) * 2 from pow_succ _ _]
    ring
  rw [tsum_congr e, tsum_mul_left, Summable.tsum_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro p _
    rw [tsum_mul_left, Summable.tsum_add (summable_cN _ _) (summable_cN _ _), map_add,
      coeff_Sh, coeff_Sh]
  · intro p _
    exact ((summable_cN _ _).add (summable_cN _ _)).mul_left _

/-- `Vq j = (1+x)^{j(j+1)/2} / ∏_{i=1}^{j} (2 - (1+x)^i)`, so that `qterm j = xʲ Vq j`. -/
noncomputable def Vq (j : ℕ) : PowerSeries ℤ :=
  (1 + X) ^ ((j + 1).choose 2) * ∏ i ∈ range j, PowerSeries.invOfUnit (2 - (1 + X) ^ (i + 1)) 1

theorem qterm_eq (j : ℕ) : qterm j = X ^ j * Vq j := by
  rw [qterm, Vq, mul_assoc]

theorem Sh_eq : ∀ j, Sh j = ZtoR (Vq j)
  | 0 => by rw [Sh_zero, Vq]; simp
  | j + 1 => by
    have hI : (2 - (1 + X) ^ (j + 1) : PowerSeries ℤ) *
        PowerSeries.invOfUnit (2 - (1 + X) ^ (j + 1)) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ _ (by simp; rw [map_ofNat]; norm_num)
    have hIR : (2 - (1 + X) ^ (j + 1) : PowerSeries ℝ) *
        ZtoR (PowerSeries.invOfUnit (2 - (1 + X) ^ (j + 1)) 1) = 1 := by
      have := congrArg ZtoR hI
      rwa [map_mul, map_one, map_sub, map_pow, map_add, map_one, map_ofNat, ZtoR_X] at this
    have h2 : (2 : PowerSeries ℝ) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]
      norm_num
    have hs := Sh_succ j
    have key : Sh (j + 1) * (2 - (1 + X) ^ (j + 1)) = (1 + X) ^ (j + 1) * Sh j := by
      linear_combination 2 * hs + ((1 + X) ^ (j + 1) * (Sh (j + 1) + Sh j)) * h2
    have hV : Vq (j + 1) = (1 + X) ^ (j + 1) * Vq j *
        PowerSeries.invOfUnit (2 - (1 + X) ^ (j + 1)) 1 := by
      rw [Vq, Vq, choose_two_succ (j + 1), prod_range_succ, pow_add]
      ring
    calc Sh (j + 1) = Sh (j + 1) * (2 - (1 + X) ^ (j + 1)) *
          ZtoR (PowerSeries.invOfUnit (2 - (1 + X) ^ (j + 1)) 1) := by
          rw [mul_assoc, hIR, mul_one]
      _ = ZtoR (Vq (j + 1)) := by
          rw [key, Sh_eq j, hV, map_mul, map_mul, map_pow, map_add, map_one, ZtoR_X]

theorem coeff_hannaProd_eq (n N : ℕ) :
    ((PowerSeries.coeff n (hannaProd N) : ℤ) : ℝ) = ∑ j ∈ range (n + 1), cN j (n - j) N := by
  have hmap : hannaProd N = PowerSeries.map (Nat.castRingHom ℤ)
      (∏ i ∈ range N, (1 + X * (1 + X) ^ (i + 1))) := by
    rw [hannaProd, map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_add, map_one, map_mul, map_pow, map_add, map_one, PowerSeries.map_X]
  have hg : ∑ j ∈ range (N + 1), (if j ≤ n then PowerSeries.coeff (n - j) (Eh j N) else 0) =
      ∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) (Eh j N) := by
    have h1 : ∑ j ∈ range (N + 1), (if j ≤ n then PowerSeries.coeff (n - j) (Eh j N) else 0) =
        ∑ j ∈ range (n + N + 1), (if j ≤ n then PowerSeries.coeff (n - j) (Eh j N) else 0) := by
      apply sum_subset
      · intro j hj
        rw [mem_range] at hj ⊢
        omega
      · intro j _ hj
        rw [mem_range, not_lt] at hj
        rw [Eh_eq_zero (by omega : N < j), map_zero, ite_self]
    have h2 : ∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) (Eh j N) =
        ∑ j ∈ range (n + N + 1), (if j ≤ n then PowerSeries.coeff (n - j) (Eh j N) else 0) := by
      rw [← sum_filter]
      congr 1
      ext j
      rw [mem_range, mem_filter, mem_range]
      omega
    rw [h1, h2]
  rw [hmap, PowerSeries.coeff_map, prod_expand, map_sum]
  simp only [PowerSeries.coeff_X_pow_mul', Nat.coe_castRingHom, Int.cast_natCast]
  rw [hg, Nat.cast_sum]
  rfl

/-- Hanna's form of A338793: `[xⁿ] ∑_N 2^{-(N+1)} ∏_{i=1}^{N} (1 + x(1+x)^i) = [xⁿ] A(x)`. -/
theorem hanna_hasSum (n : ℕ) :
    HasSum (fun N : ℕ => ((PowerSeries.coeff n (hannaProd N) : ℤ) : ℝ) / 2 ^ (N + 1))
      ((PowerSeries.coeff n (∑ j ∈ range (n + 1), qterm j) : ℤ) : ℝ) := by
  have e : (fun N : ℕ => ((PowerSeries.coeff n (hannaProd N) : ℤ) : ℝ) / 2 ^ (N + 1)) =
      fun N => ∑ j ∈ range (n + 1), cN j (n - j) N / 2 ^ (N + 1) := by
    funext N
    rw [coeff_hannaProd_eq, sum_div]
  have hval : ((PowerSeries.coeff n (∑ j ∈ range (n + 1), qterm j) : ℤ) : ℝ) =
      ∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) (Sh j) := by
    rw [← coeff_ZtoR, map_sum, map_sum]
    apply sum_congr rfl
    intro j hj
    rw [qterm_eq, map_mul, map_pow, ZtoR_X, PowerSeries.coeff_X_pow_mul',
      if_pos (by rw [mem_range] at hj; omega), Sh_eq]
  rw [e, hval]
  apply hasSum_sum
  intro j _
  rw [coeff_Sh]
  exact (summable_cN j (n - j)).hasSum

/-- **Corrected Conjecture 4.3, in the printed form with the index shifted.** For every `n`,
`s_{n+1} = ∑_{N ≥ 0} 2^{-(N+1)} [xⁿ] ∏_{i=1}^{N} (1 + x(1+x)^i)`. -/
theorem conj_4_3_corrected_tsum (n : ℕ) :
    HasSum (fun N : ℕ => ((PowerSeries.coeff n (hannaProd N) : ℤ) : ℝ) / 2 ^ (N + 1))
      (sTot (n + 1)) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) conj_4_3_corrected
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul, A338793, PowerSeries.coeff_mk,
    PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add] at h
  have := hanna_hasSum n
  rw [← h, Int.cast_natCast] at this
  exact this

end BarreseFlatFubini
