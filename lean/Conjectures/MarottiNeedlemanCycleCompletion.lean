import Mathlib

/-!
# Minimum edge completion of consecutive cycle sums

J. Marotti and J. Needleman, *Consecutive Cycle Sums*, arXiv:2610.08889, Section 5.

The labelled `n`-cycle has vertices `0, …, n - 1` on `Fin n`; vertex `v` carries the label
`v.val + 1`, and `i` is adjacent to `i + 1 mod n` (`cycleGraph`). A graph `G` on `Fin n` is
*complete* (`IsSumComplete`) if every integer `s` with `1 ≤ s ≤ n (n + 1) / 2` is the label sum
of a nonempty vertex set inducing a connected subgraph. `mEC n` is the least number of edges
that must be added to the `n`-cycle to obtain a complete graph.

Main results:
* `single_chord_completes`: for every `n ≥ 8` there is a `c` with `3 ≤ c ≤ n - 1` such that the
  cycle plus the single chord between the vertices labelled `1` and `c` is complete;
  `chord_new_edge` shows that this chord is the only edge not in the cycle.
* `mEC_le_one`: `mEC n ≤ 1` for every `n ≥ 8`.
* `mEC_eq_one_iff`: for `n ≥ 8`, `mEC n = 1` if and only if the bare `n`-cycle is not complete.
* `mEC_eq_one_of_incomplete`: the bare `n`-cycle being incomplete gives `mEC n = 1`.

Theorem 1 of Marotti–Needleman states that the bare `n`-cycle is incomplete for every `n ≥ 8`.
Its published proof uses explicit prime-counting bounds of Dusart and a computer check for
`n ≤ 599`; it is cited, not reproved, in this file. Together with `mEC_eq_one_of_incomplete` it
gives `mEC n = 1` for every `n ≥ 8`.

Proof structure of the upper bound (see `PROOF.md` of the result package):
* `good_witness`: interval sums (`IsArc`) and the chord sets
  `[1, i] ∪ [i' + 1, b] ∪ [n - t + 1, n]` with `i' < c ≤ b` (`IsChord`) are label sums of
  connected sets of `chordGraph n c`.
* `row_lemma`, `inY_of_V`, `arc_of_pow_mul_odd`, `V_of_pow`: arithmetic covering lemmas.
* `good_large`: two infinite families of chords `c = 4·4^a + 1` and `c = 8·4^a + 3·2^a`
  cover every `n ≥ 1040`.
* `good_base`: `8 ≤ n ≤ 1039` by the same row lemma with eight `(c, B)` pairs, whose finite
  hypotheses are checked by Boolean functions evaluated with `decide +kernel`, plus a direct
  check for `n = 14, 15`.
-/

namespace MarottiNeedlemanCycleCompletion

open Finset

/-! ## Triangular numbers -/

/-- The triangular number `T m = 1 + 2 + ⋯ + m`. -/
def T (m : ℕ) : ℕ := m * (m + 1) / 2

theorem two_mul_T (m : ℕ) : 2 * T m = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

theorem T_succ (m : ℕ) : T (m + 1) = T m + (m + 1) := by
  have h1 := two_mul_T m
  have h2 := two_mul_T (m + 1)
  have h3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  omega

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

theorem le_T (x : ℕ) : x ≤ T x := by
  have h := two_mul_T x
  have h2 : x * 1 ≤ x * x ∨ x = 0 := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (Nat.mul_le_mul_left x h0)
  have h3 : x * (x + 1) = x * x + x := by ring
  omega

theorem sum_range_T (m : ℕ) : ∑ k ∈ range m, (k + 1) = T m := by
  induction m with
  | zero => simp [T]
  | succ m ih => rw [sum_range_succ, ih, T_succ]

theorem sum_Ico_T {a b : ℕ} (h : a ≤ b) : ∑ k ∈ Ico a b, (k + 1) + T a = T b := by
  have := Finset.sum_range_add_sum_Ico (fun k => k + 1) h
  simp only [sum_range_T] at this
  omega

theorem T_add_of {x L g : ℕ} (h : L * (2 * x + L + 1) = 2 * g) : T (x + L) = g + T x := by
  have h1 := two_mul_T x
  have h2 := two_mul_T (x + L)
  have h3 : (x + L) * (x + L + 1) = x * (x + 1) + L * (2 * x + L + 1) := by ring
  omega

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem pow_lt_two_mul {v p : ℕ} (h : 2 ^ v < 2 ^ p) : 2 * 2 ^ v ≤ 2 ^ p := by
  have hvp : v < p := by
    by_contra hc
    exact absurd (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)) (not_le.2 h)
  calc 2 * 2 ^ v = 2 ^ (v + 1) := by ring
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hvp

theorem pow_le_or (v a : ℕ) : 2 ^ v ≤ 2 ^ a ∨ 2 * 2 ^ a ≤ 2 ^ v := by
  rcases Nat.lt_or_ge a v with h | h
  · right
    calc 2 * 2 ^ a = 2 ^ (a + 1) := by ring
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) h
  · exact Or.inl (Nat.pow_le_pow_right (by norm_num) h)

/-! ## Graphs -/

/-- The labelled `n`-cycle on `Fin n`: vertex `i` carries the label `i.val + 1`, and `i` is
adjacent to `i + 1 mod n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => j.val = (i.val + 1) % n

/-- `G` is complete in the sense of Marotti–Needleman: every `s` with `1 ≤ s ≤ n (n + 1) / 2`
is the label sum of a nonempty vertex set that induces a connected subgraph. -/
def IsSumComplete {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ n * (n + 1) / 2 →
    ∃ S : Finset (Fin n), S.Nonempty ∧ (G.induce (S : Set (Fin n))).Connected ∧
      ∑ v ∈ S, (v.val + 1) = s

open Classical in
/-- The minimum edge completion number: the least number of edges that must be added to the
labelled `n`-cycle to make it complete. -/
noncomputable def mEC (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), cycleGraph n ≤ G ∧
    (G.edgeFinset \ (cycleGraph n).edgeFinset).card = k ∧ IsSumComplete G}

open Classical in
/-- The set whose infimum is `mEC n`. -/
def completionCounts (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ G : SimpleGraph (Fin n), cycleGraph n ≤ G ∧
    (G.edgeFinset \ (cycleGraph n).edgeFinset).card = k ∧ IsSumComplete G}

theorem mEC_eq_sInf (n : ℕ) : mEC n = sInf (completionCounts n) := rfl

/-- The labelled `n`-cycle plus the chord between the vertices labelled `1` and `c`. -/
def chordGraph (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => j.val = (i.val + 1) % n ∨ (i.val = 0 ∧ j.val + 1 = c)

theorem cycle_le_chord (n c : ℕ) : cycleGraph n ≤ chordGraph n c := by
  intro u v h
  rw [cycleGraph, SimpleGraph.fromRel_adj] at h
  rw [chordGraph, SimpleGraph.fromRel_adj]
  exact ⟨h.1, h.2.imp Or.inl Or.inl⟩

theorem succ_mod_eq {a n : ℕ} (h : a < n) :
    (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
  split_ifs with h'
  · rw [h', Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The only edge of `chordGraph n c` that is not an edge of the cycle is the chord between the
vertices labelled `1` and `c`. -/
theorem chord_new_edge {n c : ℕ} (hc : 3 ≤ c) (hcn : c + 1 ≤ n) (x y : Fin n) :
    ((chordGraph n c).Adj x y ∧ ¬ (cycleGraph n).Adj x y) ↔
      s(x, y) = s((⟨0, by omega⟩ : Fin n), ⟨c - 1, by omega⟩) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [chordGraph, cycleGraph, SimpleGraph.fromRel_adj, Sym2.eq_iff, Fin.ext_iff, ne_eq,
    succ_mod_eq hx, succ_mod_eq hy]
  split_ifs <;> constructor <;> intro h <;> omega

theorem chord_adj_succ {n c : ℕ} {u v : Fin n} (h : v.val = u.val + 1) :
    (chordGraph n c).Adj u v := by
  have hv := v.isLt
  rw [chordGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun e => by subst e; omega, Or.inl (Or.inl ?_)⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  exact h

theorem chord_adj_wrap {n c : ℕ} {u v : Fin n} (hn : 2 ≤ n) (hu : u.val + 1 = n)
    (hv : v.val = 0) : (chordGraph n c).Adj u v := by
  rw [chordGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun e => by subst e; omega, Or.inl (Or.inl ?_)⟩
  rw [hu, Nat.mod_self, hv]

theorem chord_adj_chord {n c : ℕ} {u v : Fin n} (hc : 2 ≤ c) (hu : u.val = 0)
    (hv : v.val + 1 = c) : (chordGraph n c).Adj u v := by
  rw [chordGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun e => by subst e; omega, Or.inl (Or.inr ⟨hu, hv⟩)⟩

theorem chord_adj_pred {n c : ℕ} {u v : Fin n} (h : u.val = v.val + 1) :
    (chordGraph n c).Adj u v :=
  (chord_adj_succ h).symm

theorem chord_adj_chord' {n c : ℕ} {u v : Fin n} (hc : 2 ≤ c) (hu : u.val + 1 = c)
    (hv : v.val = 0) : (chordGraph n c).Adj u v :=
  (chord_adj_chord hc hv hu).symm

/-! ## Connected witness sets -/

/-- If every vertex of `S` other than `r` has a neighbour in `S` with smaller `f`-value, then
`S` induces a connected subgraph. -/
theorem induce_connected_of_parent {V : Type*} (G : SimpleGraph V) (S : Set V) (r : V)
    (hr : r ∈ S) (f : V → ℕ) (h : ∀ v ∈ S, v ≠ r → ∃ w ∈ S, G.Adj v w ∧ f w < f v) :
    (G.induce S).Connected := by
  have key : ∀ k, ∀ v (hv : v ∈ S), f v = k →
      (G.induce S).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv hk
      by_cases hvr : v = r
      · subst hvr
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨w, hw, hadj, hlt⟩ := h v hv hvr
        exact (ih (f w) (by omega) w hw rfl).trans
          (SimpleGraph.Adj.reachable
            (show (G.induce S).Adj ⟨w, hw⟩ ⟨v, hv⟩ from hadj.symm))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨r, hr⟩, fun ⟨v, hv⟩ => key _ v hv rfl⟩

/-- Vertices whose value satisfies `p`. -/
def vset (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : Finset (Fin n) :=
  univ.filter fun v => p v.val

theorem mem_vset' {n : ℕ} {p : ℕ → Prop} [DecidablePred p] {v : Fin n} :
    v ∈ vset n p ↔ p v.val := by
  simp [vset]

theorem mem_vset {n : ℕ} {p : ℕ → Prop} [DecidablePred p] {v : Fin n} :
    v ∈ (vset n p : Set (Fin n)) ↔ p v.val :=
  Finset.mem_coe.trans mem_vset'

theorem sum_vset (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ v ∈ vset n p, (v.val + 1) = ∑ k ∈ (range n).filter p, (k + 1) := by
  rw [vset, sum_filter, sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if p k then k + 1 else 0) n

/-- The labels `x + 1, …, x + L`. -/
def arcSet (n x L : ℕ) : Finset (Fin n) := vset n fun k => x ≤ k ∧ k < x + L

/-- The labels `[1, i] ∪ [i' + 1, b] ∪ [n - t + 1, n]`. -/
def chordSet (n i i' b t : ℕ) : Finset (Fin n) :=
  vset n fun k => k < i ∨ (i' ≤ k ∧ k < b) ∨ n - t ≤ k

theorem arc_connected {n c x L : ℕ} (hL : 1 ≤ L) (hxL : x + L ≤ n) :
    ((chordGraph n c).induce (arcSet n x L : Set (Fin n))).Connected := by
  refine induce_connected_of_parent _ _ ⟨x, by omega⟩
    (mem_vset.2 (show x ≤ x ∧ x < x + L from ⟨le_refl _, by omega⟩)) (fun v => v.val - x) ?_
  intro v hv hne
  have hv' : x ≤ v.val ∧ v.val < x + L := mem_vset.1 hv
  have hx : x < v.val := by
    rcases Nat.lt_or_ge x v.val with h | h
    · exact h
    · exact absurd (Fin.ext (show v.val = x by omega)) hne
  refine ⟨⟨v.val - 1, by omega⟩,
    mem_vset.2 (show x ≤ v.val - 1 ∧ v.val - 1 < x + L from ⟨by omega, by omega⟩),
    chord_adj_pred (show v.val = v.val - 1 + 1 by omega),
    show v.val - 1 - x < v.val - x by omega⟩

/-- Distance-to-root used for the chord sets. -/
def chordRank (n c i b k : ℕ) : ℕ :=
  if k < i then k else if k < b then
    (if c - 1 ≤ k then k - (c - 1) else c - 1 - k) + 1 else n - k

theorem chordSet_connected {n c i i' b t : ℕ} (hn : 2 ≤ n) (hc : 2 ≤ c) (hi : 1 ≤ i)
    (hii : i ≤ i') (hic : i' < c) (hcb : c ≤ b) (hbt : b + t ≤ n) :
    ((chordGraph n c).induce (chordSet n i i' b t : Set (Fin n))).Connected := by
  refine induce_connected_of_parent _ _ ⟨0, by omega⟩
    (mem_vset.2 (show 0 < i ∨ (i' ≤ 0 ∧ 0 < b) ∨ n - t ≤ 0 from Or.inl (by omega)))
    (fun v => chordRank n c i b v.val) ?_
  intro v hv hne
  have hv' : v.val < i ∨ (i' ≤ v.val ∧ v.val < b) ∨ n - t ≤ v.val := mem_vset.1 hv
  have hv0 : v.val ≠ 0 := fun h => hne (Fin.ext h)
  have hvn := v.isLt
  by_cases h1 : v.val < i
  · refine ⟨⟨v.val - 1, by omega⟩,
      mem_vset.2 (show v.val - 1 < i ∨ (i' ≤ v.val - 1 ∧ v.val - 1 < b) ∨ n - t ≤ v.val - 1 from
        Or.inl (by omega)),
      chord_adj_pred (show v.val = v.val - 1 + 1 by omega),
      show chordRank n c i b (v.val - 1) < chordRank n c i b v.val by
        unfold chordRank; split_ifs <;> omega⟩
  by_cases h2 : v.val < b
  · have hmid : i' ≤ v.val := by omega
    rcases Nat.lt_trichotomy (v.val + 1) c with h3 | h3 | h3
    · exact ⟨⟨v.val + 1, by omega⟩,
        mem_vset.2 (show v.val + 1 < i ∨ (i' ≤ v.val + 1 ∧ v.val + 1 < b) ∨ n - t ≤ v.val + 1
          from Or.inr (Or.inl ⟨by omega, by omega⟩)),
        chord_adj_succ rfl,
        show chordRank n c i b (v.val + 1) < chordRank n c i b v.val by
          unfold chordRank; split_ifs <;> omega⟩
    · exact ⟨⟨0, by omega⟩,
        mem_vset.2 (show 0 < i ∨ (i' ≤ 0 ∧ 0 < b) ∨ n - t ≤ 0 from Or.inl (by omega)),
        chord_adj_chord' hc h3 rfl,
        show chordRank n c i b 0 < chordRank n c i b v.val by
          unfold chordRank; split_ifs <;> omega⟩
    · exact ⟨⟨v.val - 1, by omega⟩,
        mem_vset.2 (show v.val - 1 < i ∨ (i' ≤ v.val - 1 ∧ v.val - 1 < b) ∨ n - t ≤ v.val - 1
          from Or.inr (Or.inl ⟨by omega, by omega⟩)),
        chord_adj_pred (show v.val = v.val - 1 + 1 by omega),
        show chordRank n c i b (v.val - 1) < chordRank n c i b v.val by
          unfold chordRank; split_ifs <;> omega⟩
  · have hsuf : n - t ≤ v.val := by omega
    rcases Nat.lt_or_ge (v.val + 1) n with h3 | h3
    · exact ⟨⟨v.val + 1, h3⟩,
        mem_vset.2 (show v.val + 1 < i ∨ (i' ≤ v.val + 1 ∧ v.val + 1 < b) ∨ n - t ≤ v.val + 1
          from Or.inr (Or.inr (by omega))),
        chord_adj_succ rfl,
        show chordRank n c i b (v.val + 1) < chordRank n c i b v.val by
          unfold chordRank; split_ifs <;> omega⟩
    · exact ⟨⟨0, by omega⟩,
        mem_vset.2 (show 0 < i ∨ (i' ≤ 0 ∧ 0 < b) ∨ n - t ≤ 0 from Or.inl (by omega)),
        chord_adj_wrap hn (by omega) rfl,
        show chordRank n c i b 0 < chordRank n c i b v.val by
          unfold chordRank; split_ifs <;> omega⟩

theorem arcSet_sum {n x L : ℕ} (hxL : x + L ≤ n) :
    2 * ∑ v ∈ arcSet n x L, (v.val + 1) = L * (2 * x + L + 1) := by
  rw [arcSet, sum_vset]
  have hset : (range n).filter (fun k => x ≤ k ∧ k < x + L) = Ico x (x + L) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    constructor <;> intro h <;> omega
  rw [hset]
  have h1 := sum_Ico_T (show x ≤ x + L by omega)
  have h2 := two_mul_T x
  have h3 := two_mul_T (x + L)
  have h4 : (x + L) * (x + L + 1) = x * (x + 1) + L * (2 * x + L + 1) := by ring
  omega

theorem chordSet_sum {n i i' b t : ℕ} (hii : i ≤ i') (hib : i' ≤ b) (hbt : b + t ≤ n) :
    ∑ v ∈ chordSet n i i' b t, (v.val + 1) + T i' + T (n - t) = T i + T b + T n := by
  rw [chordSet, sum_vset]
  have hset : (range n).filter (fun k => k < i ∨ (i' ≤ k ∧ k < b) ∨ n - t ≤ k) =
      (range i ∪ Ico i' b) ∪ Ico (n - t) n := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor <;> intro h <;> omega
  rw [hset, sum_union, sum_union, sum_range_T]
  · have h1 := sum_Ico_T hib
    have h2 := sum_Ico_T (show n - t ≤ n by omega)
    omega
  all_goals
    exact disjoint_left.2 fun k hk1 hk2 => by
      simp at hk1 hk2
      omega

/-! ## Witness families -/

/-- `m` is a sum of consecutive labels `x + 1, …, x + L` inside `[1, n]`. -/
abbrev IsArc (n m : ℕ) : Prop := ∃ x L, 1 ≤ L ∧ x + L ≤ n ∧ L * (2 * x + L + 1) = 2 * m

/-- `m` is the label sum of `[1, i] ∪ [i' + 1, b] ∪ [n - t + 1, n]` with `i' < c ≤ b`. -/
abbrev IsChord (n c m : ℕ) : Prop := ∃ i i' b t, 1 ≤ i ∧ i ≤ i' ∧ i' < c ∧ c ≤ b ∧ b + t ≤ n ∧
  m + T i' + T (n - t) = T i + T b + T n

/-- `m` has a witness from one of the two families. -/
abbrev Good (n c m : ℕ) : Prop := IsArc n m ∨ IsChord n c m

theorem good_witness {n c m : ℕ} (hn : 2 ≤ n) (hc : 2 ≤ c) (h : Good n c m) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ ((chordGraph n c).induce (S : Set (Fin n))).Connected ∧
      ∑ v ∈ S, (v.val + 1) = m := by
  rcases h with ⟨x, L, hL, hxL, he⟩ | ⟨i, i', b, t, hi, hii, hic, hcb, hbt, he⟩
  · refine ⟨arcSet n x L, ⟨⟨x, by omega⟩, ?_⟩, arc_connected hL hxL, ?_⟩
    · exact mem_vset'.2 (show x ≤ x ∧ x < x + L from ⟨le_refl _, by omega⟩)
    · have := arcSet_sum (n := n) hxL
      omega
  · refine ⟨chordSet n i i' b t, ⟨⟨0, by omega⟩, ?_⟩,
      chordSet_connected hn hc hi hii hic hcb hbt, ?_⟩
    · exact mem_vset'.2 (show 0 < i ∨ (i' ≤ 0 ∧ 0 < b) ∨ n - t ≤ 0 from Or.inl (by omega))
    · have := chordSet_sum (n := n) hii (by omega) hbt
      omega

theorem complete_of_good {n c : ℕ} (hn : 2 ≤ n) (hc : 2 ≤ c)
    (h : ∀ m, 1 ≤ m → m ≤ T n → Good n c m) : IsSumComplete (chordGraph n c) :=
  fun s hs1 hs2 => good_witness hn hc (h s hs1 hs2)

/-! ## Arithmetic covering lemmas -/

/-- `g` is a sum of consecutive integers inside `[2, c - 1]`, or `g = 0`. -/
abbrev InV (c g : ℕ) : Prop := ∃ i i', 1 ≤ i ∧ i ≤ i' ∧ i' < c ∧ T i' = g + T i

/-- `r = T b - g` with `c ≤ b ≤ B` and `g` as in `InV`. -/
abbrev InY (c B r : ℕ) : Prop := ∃ b, c ≤ b ∧ b ≤ B ∧ r ≤ T b ∧ InV c (T b - r)

theorem inV_of_arc {c g x L : ℕ} (hx : 1 ≤ x) (hc : x + L + 1 ≤ c)
    (h : L * (2 * x + L + 1) = 2 * g) : InV c g :=
  ⟨x, x + L, hx, by omega, by omega, T_add_of h⟩

theorem inV_zero {c : ℕ} (hc : 2 ≤ c) : InV c 0 :=
  ⟨1, 1, le_refl _, le_refl _, by omega, (zero_add _).symm⟩

theorem InY.isChord {n c B r : ℕ} (hBn : B ≤ n) (h : InY c B r) : IsChord n c r := by
  obtain ⟨b, hcb, hbB, hrb, i, i', hi, hii, hic, he⟩ := h
  refine ⟨i, i', b, 0, hi, hii, hic, hcb, by omega, ?_⟩
  rw [Nat.sub_zero]
  omega

/-- Every `m ≤ 2n` that is not a power of two is a sum of consecutive labels in `[1, n]`. -/
theorem arc_of_pow_mul_odd {n m v r : ℕ} (hm : m = 2 ^ v * (2 * r + 1)) (hr : 1 ≤ r)
    (hm2 : m ≤ 2 * n) : IsArc n m := by
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    rw [pow_zero, one_mul] at hm
    exact ⟨r - 1, 2, by norm_num, by omega, by omega⟩
  · have hw2 : 2 ≤ 2 ^ v :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    have key : 2 ^ v + r ≤ n := by nlinarith
    rcases Nat.lt_or_ge r (2 ^ v) with h | h
    · refine ⟨2 ^ v - r - 1, 2 * r + 1, by omega, by omega, ?_⟩
      have e : 2 * (2 ^ v - r - 1) + (2 * r + 1) + 1 = 2 * 2 ^ v := by omega
      rw [e, hm]
      ring
    · refine ⟨r - 2 ^ v, 2 * 2 ^ v, by omega, by omega, ?_⟩
      have e : 2 * (r - 2 ^ v) + 2 * 2 ^ v + 1 = 2 * r + 1 := by omega
      rw [e, hm]
      ring

/-- Row lemma: under the window condition and a full run of `InY`, every `m` between
`T (c - 1)` and `T n - 2` is a chord-set sum. -/
theorem row_lemma {n c B m : ℕ} (hcB : c ≤ B) (hBn : B ≤ n)
    (hR : n + T (c - 1) + 2 ≤ T B) (hY : ∀ r, T (c - 1) < r → r + 2 ≤ T B → InY c B r)
    (hm1 : T (c - 1) < m) (hm2 : m + 2 ≤ T n) : IsChord n c m := by
  classical
  have hP0 : T n + T (c - 1) < m + T (n - 0) := by rw [Nat.sub_zero]; omega
  set t := Nat.findGreatest (fun t => T n + T (c - 1) < m + T (n - t)) (n - B)
  have hPt : T n + T (c - 1) < m + T (n - t) :=
    Nat.findGreatest_spec (P := fun t => T n + T (c - 1) < m + T (n - t)) (n := n - B)
      (Nat.zero_le _) hP0
  have htle : t ≤ n - B := Nat.findGreatest_le _
  have hmono : T (n - t) ≤ T n := T_mono (Nat.sub_le n t)
  have hr_up : m + T (n - t) - T n + 2 ≤ T B := by
    rcases Nat.lt_or_ge t (n - B) with hlt | hge
    · have hnot : ¬ (T n + T (c - 1) < m + T (n - (t + 1))) :=
        Nat.findGreatest_is_greatest (P := fun t => T n + T (c - 1) < m + T (n - t))
          (n := n - B) (by omega) (by omega)
      have hs := T_succ (n - t - 1)
      rw [show n - t - 1 + 1 = n - t by omega] at hs
      rw [show n - (t + 1) = n - t - 1 by omega] at hnot
      omega
    · have h' : n - t = B := by omega
      rw [h'] at hmono ⊢
      omega
  obtain ⟨b, hcb, hbB, hrb, i, i', hi, hii, hic, he⟩ :=
    hY (m + T (n - t) - T n) (by omega) hr_up
  exact ⟨i, i', b, t, hi, hii, hic, hcb, by omega, by omega⟩

theorem good_of_row {n c B : ℕ} (hc : 3 ≤ c) (hcB : c ≤ B) (hBn : B ≤ n)
    (hR : n + T (c - 1) + 2 ≤ T B) (hY : ∀ r, T (c - 1) < r → r + 2 ≤ T B → InY c B r)
    (hLow : ∀ m, n < m → m ≤ T (c - 1) → Good n c m) :
    ∀ m, 1 ≤ m → m ≤ T n → Good n c m := by
  intro m hm1 hm2
  have hTn := two_mul_T n
  by_cases h1 : m ≤ n
  · exact Or.inl ⟨m - 1, 1, le_refl _, by omega, by omega⟩
  by_cases h2 : m ≤ T (c - 1)
  · exact hLow m (by omega) h2
  by_cases h3 : m + 2 ≤ T n
  · exact Or.inr (row_lemma hcB hBn hR hY (by omega) h3)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : (k + 1) * (k + 1 + 1) = k * (2 * 1 + k + 1) + 2 := by ring
  have e2 : (k + 1) * (2 * 0 + (k + 1) + 1) = (k + 1) * (k + 1 + 1) := by ring
  rcases (show m + 1 = T (k + 1) ∨ m = T (k + 1) by omega) with h | h
  · exact Or.inl ⟨1, k, by omega, by omega, by omega⟩
  · exact Or.inl ⟨0, k + 1, by omega, by omega, by omega⟩

theorem low_of_lemma2 {n c B : ℕ} (hBn : B ≤ n) (h2 : T (c - 1) ≤ 2 * n)
    (hpow : ∀ e, n < 2 ^ e → 2 ^ e ≤ T (c - 1) → InY c B (2 ^ e)) :
    ∀ m, n < m → m ≤ T (c - 1) → Good n c m := by
  intro m hm1 hm2
  obtain ⟨v, q, ⟨r, rfl⟩, hmq⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    rw [mul_zero, zero_add, mul_one] at hmq
    subst hmq
    exact Or.inr ((hpow v hm1 hm2).isChord hBn)
  · exact Or.inl (arc_of_pow_mul_odd hmq hr (by omega))

/-- If `[2, B + 1]` consists of sums of consecutive integers inside `[2, c - 1]`, the `InY`
run holds. -/
theorem inY_of_V {c B : ℕ} (hc : 3 ≤ c) (hcB : c ≤ B)
    (hV : ∀ d, 2 ≤ d → d ≤ B + 1 → InV c d) :
    ∀ r, T (c - 1) < r → r + 2 ≤ T B → InY c B r := by
  classical
  intro r hr1 hr2
  have hex : ∃ b, c ≤ b ∧ r ≤ T b := ⟨B, hcB, by omega⟩
  have hb : c ≤ Nat.find hex ∧ r ≤ T (Nat.find hex) := Nat.find_spec hex
  have hbB : Nat.find hex ≤ B := Nat.find_min' hex ⟨hcB, by omega⟩
  have hprev : T (Nat.find hex - 1) < r := by
    rcases Nat.lt_or_ge c (Nat.find hex) with h | h
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simp only [not_and, not_le] at this
      exact this (by omega)
    · have h' : Nat.find hex = c := by omega
      rw [h']
      exact hr1
  generalize Nat.find hex = b at hb hbB hprev
  have hs := T_succ (b - 1)
  rw [show b - 1 + 1 = b by omega] at hs
  by_cases hg0 : T b - r = 0
  · exact ⟨b, hb.1, hbB, hb.2, by rw [hg0]; exact inV_zero (by omega)⟩
  by_cases hg1 : T b - r = 1
  · have hbB' : b + 1 ≤ B := by
      rcases Nat.lt_or_ge b B with h | h
      · omega
      · have h' : b = B := by omega
        rw [h'] at hg1 hb
        omega
    have hs2 := T_succ b
    exact ⟨b + 1, by omega, hbB', by omega, hV _ (by omega) (by omega)⟩
  · exact ⟨b, hb.1, hbB, hb.2, hV _ (by omega) (by omega)⟩

/-- Interval-sum lemma for the regimes: if `c - 1 ≥ 2^(p-1)`, `B + 1 < 2^p`, and the two
special values `2^v (2^(v+1) ∓ 1)` avoid `[c, B + 1]`, then every `d ∈ [2, B + 1]` is a sum of
consecutive integers inside `[2, c - 1]`. -/
theorem V_of_pow {p c B : ℕ} (hc5 : 5 ≤ c) (hPc : 2 ^ p + 2 ≤ 2 * c) (hBP : B + 2 ≤ 2 ^ p)
    (hspec : ∀ v q, (q + 1 = 2 * 2 ^ v ∨ q = 2 * 2 ^ v + 1) → c ≤ 2 ^ v * q →
      B + 1 < 2 ^ v * q) :
    ∀ d, 2 ≤ d → d ≤ B + 1 → InV c d := by
  intro d hd2 hdB
  by_cases hdc : d + 1 ≤ c
  · exact inV_of_arc (x := d - 1) (L := 1) (by omega) (by omega) (by omega)
  obtain ⟨v, q, ⟨r, rfl⟩, hdq⟩ := Nat.exists_eq_two_pow_mul_odd (show d ≠ 0 by omega)
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    rw [pow_zero, one_mul] at hdq
    exact inV_of_arc (x := r - 1) (L := 2) (by omega) (by omega) (by omega)
  have hw2 : 2 ≤ 2 ^ v :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
  have hdP : 2 ^ v * (2 * r + 1) < 2 ^ p := by omega
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      have := pow_lt_two_mul (show 2 ^ v < 2 ^ p by omega)
      omega
    · exact h0
  rcases Nat.lt_or_ge r (2 ^ v + 1) with h1 | h1
  · rcases Nat.lt_or_ge (r + 1) (2 ^ v) with h2 | h2
    · have h3 := Nat.mul_le_mul_left (2 ^ v) (show 3 ≤ 2 * r + 1 by omega)
      have h4w := pow_lt_two_mul (show 2 ^ (v + 1) < 2 ^ p by rw [pow_succ]; omega)
      rw [pow_succ] at h4w
      refine inV_of_arc (x := 2 ^ v - r - 1) (L := 2 * r + 1) (by omega) (by omega) ?_
      have e : 2 * (2 ^ v - r - 1) + (2 * r + 1) + 1 = 2 * 2 ^ v := by omega
      rw [e, hdq]
      ring
    · exfalso
      have := hspec v (2 * r + 1) (by omega) (by omega)
      omega
  · have hmul := Nat.mul_le_mul_right (2 * r + 1) hw2
    refine inV_of_arc (x := r - 2 ^ v) (L := 2 * 2 ^ v) (by omega) (by omega) ?_
    have e : 2 * (r - 2 ^ v) + 2 * 2 ^ v + 1 = 2 * r + 1 := by omega
    rw [e, hdq]
    ring

/-! ## The two infinite regimes -/

/-- Regime `O(m)`, `m = 2^a`, `X = m²`: chord `c = 4X + 1`, row length `B = 8X - 2m - 2`. -/
theorem regimeO {a m X n : ℕ} (ha : 2 ≤ a) (hm : m = 2 ^ a) (hX : X = m * m)
    (hlow : T (4 * X) ≤ 2 * n) (hup : n + T (4 * X) + 2 ≤ T (8 * X - 2 * m - 2)) :
    ∀ s, 1 ≤ s → s ≤ T n → Good n (4 * X + 1) s := by
  have hm4 : 4 ≤ m := by
    rw [hm]
    exact (show (4 : ℕ) ≤ 2 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) ha)
  have hXm : 4 * m ≤ X := by rw [hX]; exact Nat.mul_le_mul_right m hm4
  have hc1 : 4 * X + 1 - 1 = 4 * X := by omega
  have hTX := two_mul_T (4 * X)
  have hXX : 4 * X * (4 * X + 1) = 16 * (X * X) + 4 * X := by ring
  have hXX16 : 16 * X ≤ X * X := Nat.mul_le_mul_right X (by omega)
  have hBn : 8 * X - 2 * m - 2 ≤ n := by omega
  have hP : 2 ^ (2 * a + 3) = 8 * X := by rw [hX, hm]; ring
  intro s hs1 hs2
  refine good_of_row (B := 8 * X - 2 * m - 2) (by omega) (by omega) hBn
    (by rw [hc1]; exact hup) ?_ ?_ s hs1 hs2
  · refine inY_of_V (by omega) (by omega)
      (V_of_pow (p := 2 * a + 3) (by omega) (by rw [hP]; omega) (by rw [hP]; omega) ?_)
    intro v q hq hcq
    rcases pow_le_or v a with hva | hva
    · exfalso
      rw [← hm] at hva
      have h1 : 2 ^ v * q ≤ 2 ^ v * (2 * 2 ^ v + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 ^ v * (2 * 2 ^ v + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul hva (by omega)
      have h3 : m * (2 * m + 1) = 2 * X + m := by rw [hX]; ring
      omega
    · rw [← hm] at hva
      obtain ⟨δ, hδ⟩ : ∃ δ, 2 ^ v = 2 * m + δ := ⟨2 ^ v - 2 * m, by omega⟩
      rw [hδ] at hq ⊢
      have hq1 : 2 * (2 * m + δ) ≤ q + 1 := by omega
      have h1 := Nat.mul_le_mul_left (2 * m + δ) hq1
      suffices h : 8 * X ≤ (2 * m + δ) * q + 2 * m by omega
      rw [hX]
      nlinarith [Nat.zero_le δ, Nat.zero_le (m * δ), Nat.zero_le (δ * δ)]
  · refine low_of_lemma2 hBn (by rw [hc1]; exact hlow) ?_
    intro e he1 he2
    rw [hc1] at he2
    have hp2 : 2 ^ (4 * a + 2) = 4 * (X * X) := by rw [hX, hm]; ring
    have hp3 : 2 ^ (4 * a + 3) = 8 * (X * X) := by rw [hX, hm]; ring
    have hlt : 2 ^ (4 * a + 2) < 2 ^ e := by rw [hp2]; omega
    have hge := pow_lt_two_mul hlt
    rw [hp2] at hge
    have heq : 2 ^ e = 8 * (X * X) := by
      rcases Nat.lt_or_ge (8 * (X * X)) (2 ^ e) with h | h
      · exfalso
        have h' := pow_lt_two_mul (show 2 ^ (4 * a + 3) < 2 ^ e by rw [hp3]; exact h)
        rw [hp3] at h'
        omega
      · omega
    rw [heq]
    obtain ⟨u, hu⟩ : ∃ u, u + 1 = 3 * X := ⟨3 * X - 1, by omega⟩
    have hb := two_mul_T (4 * X + 1)
    have hb' : (4 * X + 1) * (4 * X + 1 + 1) = 2 * (8 * (X * X) + 6 * X + 1) := by ring
    have hs1 := T_succ u
    have hs2 := T_succ (u + 1)
    exact ⟨4 * X + 1, le_refl _, by omega, by omega, u, u + 1 + 1, by omega, by omega, by omega,
      by omega⟩

/-- Regime `E(k)`, `k = 2^a`, `X = k²`: chord `c = 8X + 3k`, row length `B = 16X - 2`. -/
theorem regimeE {a k X n : ℕ} (ha : 2 ≤ a) (hk : k = 2 ^ a) (hX : X = k * k)
    (hlow : T (8 * X + 3 * k - 1) ≤ 2 * n)
    (hup : n + T (8 * X + 3 * k - 1) + 2 ≤ T (16 * X - 2)) :
    ∀ s, 1 ≤ s → s ≤ T n → Good n (8 * X + 3 * k) s := by
  have hk4 : 4 ≤ k := by
    rw [hk]
    exact (show (4 : ℕ) ≤ 2 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) ha)
  have hXk : 4 * k ≤ X := by rw [hX]; exact Nat.mul_le_mul_right k hk4
  have hXle : X ≤ X * X := Nat.le_mul_self X
  have hT8 := T_mono (show 8 * X ≤ 8 * X + 3 * k - 1 by omega)
  have hT8' := two_mul_T (8 * X)
  have hT8'' : 8 * X * (8 * X + 1) = 64 * (X * X) + 8 * X := by ring
  have hBn : 16 * X - 2 ≤ n := by omega
  have hP : 2 ^ (2 * a + 4) = 16 * X := by rw [hX, hk]; ring
  intro s hs1 hs2
  refine good_of_row (B := 16 * X - 2) (by omega) (by omega) hBn hup ?_ ?_ s hs1 hs2
  · refine inY_of_V (by omega) (by omega)
      (V_of_pow (p := 2 * a + 4) (by omega) (by rw [hP]; omega) (by rw [hP]; omega) ?_)
    intro v q hq hcq
    have e : 2 ^ (a + 1) = 2 * k := by rw [hk]; ring
    rcases pow_le_or v a with hva | hva
    · exfalso
      rw [← hk] at hva
      have h1 : 2 ^ v * q ≤ 2 ^ v * (2 * 2 ^ v + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 ^ v * (2 * 2 ^ v + 1) ≤ k * (2 * k + 1) := Nat.mul_le_mul hva (by omega)
      have h3 : k * (2 * k + 1) = 2 * X + k := by rw [hX]; ring
      omega
    · rcases pow_le_or v (a + 1) with hva' | hva'
      · exfalso
        rw [e] at hva'
        rw [← hk] at hva
        have hw : 2 ^ v = 2 * k := by omega
        rw [hw] at hq hcq
        have h1 : 2 * k * q ≤ 2 * k * (2 * (2 * k) + 1) := Nat.mul_le_mul_left _ (by omega)
        have h3 : 2 * k * (2 * (2 * k) + 1) = 8 * X + 2 * k := by rw [hX]; ring
        omega
      · rw [e] at hva'
        obtain ⟨δ, hδ⟩ : ∃ δ, 2 ^ v = 4 * k + δ := ⟨2 ^ v - 4 * k, by omega⟩
        rw [hδ] at hq ⊢
        have hq1 : 2 * (4 * k + δ) ≤ q + 1 := by omega
        have h1 := Nat.mul_le_mul_left (4 * k + δ) hq1
        suffices h : 16 * X ≤ (4 * k + δ) * q by omega
        rw [hX]
        nlinarith [Nat.zero_le δ, Nat.zero_le (k * δ), Nat.zero_le (δ * δ)]
  · refine low_of_lemma2 hBn hlow ?_
    intro e he1 he2
    have hp4 : 2 ^ (4 * a + 4) = 16 * (X * X) := by rw [hX, hk]; ring
    have hp5 : 2 ^ (4 * a + 5) = 32 * (X * X) := by rw [hX, hk]; ring
    have hy1 : 8 * X + 3 * k - 1 ≤ 9 * X := by omega
    have hy2 : 8 * X + 3 * k - 1 + 1 ≤ 9 * X := by omega
    have hy := Nat.mul_le_mul hy1 hy2
    have hy' := two_mul_T (8 * X + 3 * k - 1)
    have h9 : 9 * X * (9 * X) = 81 * (X * X) := by ring
    have hlt : 2 ^ (4 * a + 4) < 2 ^ e := by rw [hp4]; omega
    have hge := pow_lt_two_mul hlt
    rw [hp4] at hge
    have heq : 2 ^ e = 32 * (X * X) := by
      rcases Nat.lt_or_ge (32 * (X * X)) (2 ^ e) with h | h
      · exfalso
        have h' := pow_lt_two_mul (show 2 ^ (4 * a + 5) < 2 ^ e by rw [hp5]; exact h)
        rw [hp5] at h'
        omega
      · omega
    rw [heq]
    obtain ⟨u, hu⟩ : ∃ u, u + k + 1 = 8 * X := ⟨8 * X - k - 1, by omega⟩
    have key : (u + 5 * k) * (u + 5 * k + 1) + u * (u + 1) =
        64 * (X * X) + (u + 4 * k) * (u + 4 * k + 1) := by
      have h2 : (X : ℤ) = (k : ℤ) * k := by rw [hX]; push_cast; ring
      have h1 : (u : ℤ) = 8 * ((k : ℤ) * k) - k - 1 := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) hu
        push_cast at h
        linarith
      zify
      rw [h1, h2]
      ring
    have hb1 := two_mul_T (u + 5 * k)
    have hb2 := two_mul_T u
    have hb3 := two_mul_T (u + 4 * k)
    have hmono := T_mono (show u ≤ u + 4 * k by omega)
    exact ⟨u + 5 * k, by omega, by omega, by omega, u, u + 4 * k, by omega, by omega, by omega,
      by omega⟩

theorem chainO {m X : ℕ} (hm : 4 ≤ m) (hX : X = m * m) :
    T (8 * X + 3 * m - 1) + 2 * T (4 * X) + 2 ≤ 2 * T (8 * X - 2 * m - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
  have h8 : 8 * X = 8 * (t * t) + 64 * t + 128 := by rw [hX]; ring
  have h4 : 4 * X = 4 * (t * t) + 32 * t + 64 := by rw [hX]; ring
  rw [show 8 * X + 3 * (t + 4) - 1 = 8 * (t * t) + 67 * t + 139 by omega,
    show 8 * X - 2 * (t + 4) - 2 = 8 * (t * t) + 62 * t + 118 by omega, h4]
  have e1 := two_mul_T (8 * (t * t) + 67 * t + 139)
  have e2 := two_mul_T (4 * (t * t) + 32 * t + 64)
  have e3 := two_mul_T (8 * (t * t) + 62 * t + 118)
  have key : (8 * (t * t) + 62 * t + 118) * (8 * (t * t) + 62 * t + 118 + 1) * 2 =
      (8 * (t * t) + 67 * t + 139) * (8 * (t * t) + 67 * t + 139 + 1) +
      2 * ((4 * (t * t) + 32 * t + 64) * (4 * (t * t) + 32 * t + 64 + 1)) + 4 +
      (32 * (t * t * t * t) + 400 * (t * t * t) + 1679 * (t * t) + 2439 * t + 300) := by ring
  omega

theorem chainE {k X : ℕ} (hk : 4 ≤ k) (hX : X = k * k) :
    T (16 * X) + 2 * T (8 * X + 3 * k - 1) + 2 ≤ 2 * T (16 * X - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 4 := ⟨k - 4, by omega⟩
  have h16 : 16 * X = 16 * (t * t) + 128 * t + 256 := by rw [hX]; ring
  have h8 : 8 * X = 8 * (t * t) + 64 * t + 128 := by rw [hX]; ring
  rw [show 8 * X + 3 * (t + 4) - 1 = 8 * (t * t) + 67 * t + 139 by omega,
    show 16 * X - 2 = 16 * (t * t) + 128 * t + 254 by omega, h16]
  have e1 := two_mul_T (16 * (t * t) + 128 * t + 256)
  have e2 := two_mul_T (8 * (t * t) + 67 * t + 139)
  have e3 := two_mul_T (16 * (t * t) + 128 * t + 254)
  have key : (16 * (t * t) + 128 * t + 254) * (16 * (t * t) + 128 * t + 254 + 1) * 2 =
      (16 * (t * t) + 128 * t + 256) * (16 * (t * t) + 128 * t + 256 + 1) +
      2 * ((8 * (t * t) + 67 * t + 139) * (8 * (t * t) + 67 * t + 139 + 1)) + 4 +
      (128 * (t * t * t * t) + 1952 * (t * t * t) + 11022 * (t * t) + 27254 * t + 24824) := by
    ring
  omega

/-- A chord `{1, c}` with `3 ≤ c ≤ n - 1` all of whose sums in `[1, T n]` have witnesses. -/
abbrev HasChord (n : ℕ) : Prop := ∃ c, 3 ≤ c ∧ c + 1 ≤ n ∧ ∀ s, 1 ≤ s → s ≤ T n → Good n c s

/-- Every `n ≥ 1040` lies in a window of one of the two regimes. -/
theorem good_large (n : ℕ) (hn : 1040 ≤ n) : HasChord n := by
  classical
  have hP2 : T (4 * (2 ^ 2 * 2 ^ 2)) ≤ 2 * n := by norm_num [T]; omega
  set a := Nat.findGreatest (fun a => T (4 * (2 ^ a * 2 ^ a)) ≤ 2 * n) (2 * n)
  have hPa : T (4 * (2 ^ a * 2 ^ a)) ≤ 2 * n :=
    Nat.findGreatest_spec (P := fun a => T (4 * (2 ^ a * 2 ^ a)) ≤ 2 * n) (n := 2 * n)
      (by omega) hP2
  have ha2 : 2 ≤ a :=
    Nat.le_findGreatest (P := fun a => T (4 * (2 ^ a * 2 ^ a)) ≤ 2 * n) (n := 2 * n)
      (by omega) hP2
  have hPa1 : ¬ (T (4 * (2 ^ (a + 1) * 2 ^ (a + 1))) ≤ 2 * n) := by
    rcases Nat.lt_or_ge (2 * n) (a + 1) with h | h
    · intro hP
      have h1 := lt_two_pow' (a + 1)
      have h3 : 2 ^ (a + 1) ≤ 2 ^ (a + 1) * 2 ^ (a + 1) := Nat.le_mul_self _
      have h4 := le_T (4 * (2 ^ (a + 1) * 2 ^ (a + 1)))
      omega
    · exact Nat.findGreatest_is_greatest (P := fun a => T (4 * (2 ^ a * 2 ^ a)) ≤ 2 * n)
        (n := 2 * n) (by omega) h
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ a := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = m * m := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by
    rw [hm]
    exact (show (4 : ℕ) ≤ 2 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) ha2)
  have hXm : 4 * m ≤ X := by rw [hX]; exact Nat.mul_le_mul_right m hm4
  have hXle : X ≤ X * X := Nat.le_mul_self X
  have hlowO : T (4 * X) ≤ 2 * n := by rw [hX, hm]; exact hPa
  have hnext : 2 * n < T (16 * X) := by
    have e : 4 * (2 ^ (a + 1) * 2 ^ (a + 1)) = 16 * X := by rw [hX, hm]; ring
    rw [e] at hPa1
    omega
  by_cases hcase : 2 * n < T (8 * X + 3 * m - 1)
  · have hTX := two_mul_T (4 * X)
    have hXX : 4 * X * (4 * X + 1) = 16 * (X * X) + 4 * X := by ring
    have hch := chainO hm4 hX
    exact ⟨4 * X + 1, by omega, by omega, regimeO ha2 hm hX hlowO (by omega)⟩
  · have hT8 := T_mono (show 8 * X ≤ 8 * X + 3 * m - 1 by omega)
    have hT8' := two_mul_T (8 * X)
    have hT8'' : 8 * X * (8 * X + 1) = 64 * (X * X) + 8 * X := by ring
    have hch := chainE hm4 hX
    exact ⟨8 * X + 3 * m, by omega, by omega, regimeE ha2 hm hX (by omega) (by omega)⟩

/-! ## Boolean checkers for `8 ≤ n ≤ 1039` -/

/-- Searches for an interval of consecutive integers inside `[2, c - 1]` with sum `g`. -/
def inVb (c g : ℕ) : Bool :=
  g == 0 || (List.range c).any fun L0 =>
    let L := L0 + 1
    let x := (2 * g / L - L - 1) / 2
    L * (2 * x + L + 1) == 2 * g && decide (1 ≤ x) && decide (x + L + 1 ≤ c)

theorem inVb_sound {c g : ℕ} (hc : 2 ≤ c) (h : inVb c g = true) : InV c g := by
  simp only [inVb, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | ⟨L0, -, ⟨he, hx⟩, hxc⟩
  · rw [h0]
    exact inV_zero hc
  · exact inV_of_arc hx hxc he

def inYb (c B r : ℕ) : Bool :=
  (List.range (B + 1 - c)).any fun j =>
    decide (r ≤ T (c + j)) && decide (T (c + j) ≤ r + T (c - 1)) && inVb c (T (c + j) - r)

theorem inYb_sound {c B r : ℕ} (hc : 2 ≤ c) (h : inYb c B r = true) : InY c B r := by
  simp only [inYb, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, ⟨hr, -⟩, hv⟩ := h
  exact ⟨c + j, by omega, by omega, hr, inVb_sound hc hv⟩

def checkY (c B : ℕ) : Bool :=
  (List.range (T B - 2 - T (c - 1))).all fun k => inYb c B (T (c - 1) + 1 + k)

theorem checkY_sound {c B : ℕ} (hc : 2 ≤ c) (h : checkY c B = true) :
    ∀ r, T (c - 1) < r → r + 2 ≤ T B → InY c B r := by
  intro r hr1 hr2
  simp only [checkY, List.all_eq_true, List.mem_range] at h
  have h' := h (r - T (c - 1) - 1) (by omega)
  rw [show T (c - 1) + 1 + (r - T (c - 1) - 1) = r by omega] at h'
  exact inYb_sound hc h'

def checkPow (lo c B : ℕ) : Bool :=
  (List.range 12).all fun e =>
    !(decide (lo < 2 ^ e) && decide (2 ^ e ≤ T (c - 1))) || inYb c B (2 ^ e)

theorem checkPow_sound {lo c B n : ℕ} (hc : 2 ≤ c) (hT : T (c - 1) < 4096)
    (h : checkPow lo c B = true) (hn : lo ≤ n) :
    ∀ e, n < 2 ^ e → 2 ^ e ≤ T (c - 1) → InY c B (2 ^ e) := by
  intro e he1 he2
  have he : e < 12 := by
    by_contra hcon
    have h12 := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (not_lt.1 hcon)
    have h4096 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    omega
  simp only [checkPow, List.all_eq_true, List.mem_range] at h
  have h' := h e he
  have h1 : decide (lo < 2 ^ e) = true := decide_eq_true (by omega)
  have h2 : decide (2 ^ e ≤ T (c - 1)) = true := decide_eq_true he2
  rw [h1, h2] at h'
  exact inYb_sound hc (by simpa using h')

def arcb (n m Lmax : ℕ) : Bool :=
  (List.range (min n Lmax)).any fun L0 =>
    let L := L0 + 1
    let x := (2 * m / L - L - 1) / 2
    L * (2 * x + L + 1) == 2 * m && decide (x + L ≤ n)

theorem arcb_sound {n m Lmax : ℕ} (h : arcb n m Lmax = true) : IsArc n m := by
  simp only [arcb, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨L0, -, he, hxL⟩ := h
  exact ⟨_, L0 + 1, by omega, hxL, he⟩

def chordb (n c m tm bm : ℕ) : Bool :=
  (List.range (tm + 1)).any fun t =>
    (List.range (bm + 1 - c)).any fun j =>
      decide (c + j + t ≤ n) && decide (m ≤ T (c + j) + (T n - T (n - t))) &&
        inVb c (T (c + j) + (T n - T (n - t)) - m)

theorem chordb_sound {n c m tm bm : ℕ} (hc : 2 ≤ c) (h : chordb n c m tm bm = true) :
    IsChord n c m := by
  simp only [chordb, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨t, -, j, -, ⟨hbt, hm⟩, hv⟩ := h
  obtain ⟨i, i', hi, hii, hic, he⟩ := inVb_sound hc hv
  have hmono := T_mono (Nat.sub_le n t)
  exact ⟨i, i', c + j, t, hi, hii, hic, by omega, hbt, by omega⟩

def goodb (n c m Lmax tm bm : ℕ) : Bool := arcb n m Lmax || chordb n c m tm bm

theorem goodb_sound {n c m Lmax tm bm : ℕ} (hc : 2 ≤ c) (h : goodb n c m Lmax tm bm = true) :
    Good n c m := by
  simp only [goodb, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (arcb_sound h)
  · exact Or.inr (chordb_sound hc h)

def checkLow (lo hi c Lmax tm bm : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun j =>
    (List.range (T (c - 1) - (lo + j))).all fun k => goodb (lo + j) c (lo + j + 1 + k) Lmax tm bm

theorem checkLow_sound {lo hi c Lmax tm bm : ℕ} (hc : 2 ≤ c)
    (h : checkLow lo hi c Lmax tm bm = true) {n : ℕ} (h1 : lo ≤ n) (h2 : n ≤ hi) :
    ∀ m, n < m → m ≤ T (c - 1) → Good n c m := by
  intro m hm1 hm2
  simp only [checkLow, List.all_eq_true, List.mem_range] at h
  have h' := h (n - lo) (by omega) (m - n - 1) (by omega)
  rw [show lo + (n - lo) = n by omega, show n + 1 + (m - n - 1) = m by omega] at h'
  exact goodb_sound hc h'

def checkAll (n c : ℕ) : Bool := (List.range (T n)).all fun k => goodb n c (k + 1) n n n

theorem checkAll_sound {n c : ℕ} (hc : 2 ≤ c) (h : checkAll n c = true) :
    ∀ m, 1 ≤ m → m ≤ T n → Good n c m := by
  intro m hm1 hm2
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  have h' := h (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at h'
  exact goodb_sound hc h'

theorem block_L2 {lo hi c B : ℕ} (hc : 3 ≤ c) (hcB : c + 1 ≤ B) (hBlo : B ≤ lo)
    (hhi : hi + T (c - 1) + 2 ≤ T B) (h2 : T (c - 1) ≤ 2 * lo) (hT : T (c - 1) < 4096)
    (hY : checkY c B = true) (hP : checkPow lo c B = true) :
    ∀ n, lo ≤ n → n ≤ hi → HasChord n := by
  intro n hn1 hn2
  exact ⟨c, hc, by omega, good_of_row hc (by omega) (by omega) (by omega)
    (checkY_sound (by omega) hY)
    (low_of_lemma2 (by omega) (by omega) (checkPow_sound (by omega) hT hP hn1))⟩

theorem block_low {lo hi c B Lmax tm bm : ℕ} (hc : 3 ≤ c) (hcB : c + 1 ≤ B) (hBlo : B ≤ lo)
    (hhi : hi + T (c - 1) + 2 ≤ T B) (hY : checkY c B = true)
    (hL : checkLow lo hi c Lmax tm bm = true) :
    ∀ n, lo ≤ n → n ≤ hi → HasChord n := by
  intro n hn1 hn2
  exact ⟨c, hc, by omega, good_of_row hc (by omega) (by omega) (by omega)
    (checkY_sound (by omega) hY) (checkLow_sound (by omega) hL hn1 hn2)⟩

theorem checkY_5_6 : checkY 5 6 = true := by decide +kernel
theorem checkY_7_8 : checkY 7 8 = true := by decide +kernel
theorem checkY_9_10 : checkY 9 10 = true := by decide +kernel
theorem checkY_11_13 : checkY 11 13 = true := by decide +kernel
theorem checkY_11_14 : checkY 11 14 = true := by decide +kernel
theorem checkY_17_20 : checkY 17 20 = true := by decide +kernel
theorem checkY_17_28 : checkY 17 28 = true := by decide +kernel
theorem checkY_33_56 : checkY 33 56 = true := by decide +kernel

theorem base_8_9 : ∀ n, 8 ≤ n → n ≤ 9 → HasChord n :=
  block_L2 (c := 5) (B := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T])
    (by norm_num [T]) (by norm_num [T]) checkY_5_6 (by decide +kernel)

theorem base_10 : ∀ n, 10 ≤ n → n ≤ 10 → HasChord n :=
  block_low (c := 7) (B := 8) (Lmax := 20) (tm := 3) (bm := 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [T]) checkY_7_8 (by decide +kernel)

theorem base_11_13 : ∀ n, 11 ≤ n → n ≤ 13 → HasChord n :=
  block_L2 (c := 7) (B := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T])
    (by norm_num [T]) (by norm_num [T]) checkY_7_8 (by decide +kernel)

theorem base_14 : HasChord 14 :=
  ⟨5, by norm_num, by norm_num, checkAll_sound (by norm_num) (by decide +kernel)⟩

theorem base_15 : HasChord 15 :=
  ⟨5, by norm_num, by norm_num, checkAll_sound (by norm_num) (by decide +kernel)⟩

theorem base_16_17 : ∀ n, 16 ≤ n → n ≤ 17 → HasChord n :=
  block_low (c := 9) (B := 10) (Lmax := 20) (tm := 3) (bm := 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [T]) checkY_9_10 (by decide +kernel)

theorem base_18_27 : ∀ n, 18 ≤ n → n ≤ 27 → HasChord n :=
  block_low (c := 11) (B := 13) (Lmax := 20) (tm := 3) (bm := 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [T]) checkY_11_13 (by decide +kernel)

theorem base_28_48 : ∀ n, 28 ≤ n → n ≤ 48 → HasChord n :=
  block_L2 (c := 11) (B := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T])
    (by norm_num [T]) (by norm_num [T]) checkY_11_14 (by decide +kernel)

theorem base_49_67 : ∀ n, 49 ≤ n → n ≤ 67 → HasChord n :=
  block_low (c := 17) (B := 20) (Lmax := 20) (tm := 3) (bm := 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [T]) checkY_17_20 (by decide +kernel)

theorem base_68_268 : ∀ n, 68 ≤ n → n ≤ 268 → HasChord n :=
  block_L2 (c := 17) (B := 28) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T])
    (by norm_num [T]) (by norm_num [T]) checkY_17_28 (by decide +kernel)

theorem base_269_1039 : ∀ n, 269 ≤ n → n ≤ 1039 → HasChord n :=
  block_L2 (c := 33) (B := 56) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T])
    (by norm_num [T]) (by norm_num [T]) checkY_33_56 (by decide +kernel)

theorem good_base (n : ℕ) (h1 : 8 ≤ n) (h2 : n ≤ 1039) : HasChord n := by
  rcases Nat.lt_or_ge n 10 with h | h
  · exact base_8_9 n h1 (by omega)
  rcases Nat.lt_or_ge n 11 with h' | h'
  · exact base_10 n h (by omega)
  rcases Nat.lt_or_ge n 14 with h | h
  · exact base_11_13 n h' (by omega)
  rcases Nat.lt_or_ge n 15 with h' | h'
  · rw [show n = 14 by omega]; exact base_14
  rcases Nat.lt_or_ge n 16 with h | h
  · rw [show n = 15 by omega]; exact base_15
  rcases Nat.lt_or_ge n 18 with h' | h'
  · exact base_16_17 n h (by omega)
  rcases Nat.lt_or_ge n 28 with h | h
  · exact base_18_27 n h' (by omega)
  rcases Nat.lt_or_ge n 49 with h' | h'
  · exact base_28_48 n h (by omega)
  rcases Nat.lt_or_ge n 68 with h | h
  · exact base_49_67 n h' (by omega)
  rcases Nat.lt_or_ge n 269 with h' | h'
  · exact base_68_268 n h (by omega)
  · exact base_269_1039 n h' h2

/-! ## Main theorems -/

theorem hasChord (n : ℕ) (hn : 8 ≤ n) : HasChord n := by
  rcases Nat.lt_or_ge n 1040 with h | h
  · exact good_base n hn (by omega)
  · exact good_large n h

/-- For every `n ≥ 8`, the labelled `n`-cycle plus one chord between the vertices labelled `1`
and `c` (with `3 ≤ c ≤ n - 1`, so the chord is not a cycle edge) is complete. -/
theorem single_chord_completes (n : ℕ) (hn : 8 ≤ n) :
    ∃ c, 3 ≤ c ∧ c + 1 ≤ n ∧ cycleGraph n ≤ chordGraph n c ∧
      IsSumComplete (chordGraph n c) := by
  obtain ⟨c, hc, hcn, hgood⟩ := hasChord n hn
  exact ⟨c, hc, hcn, cycle_le_chord n c, complete_of_good (by omega) (by omega) hgood⟩

theorem one_mem_completionCounts (n : ℕ) (hn : 8 ≤ n) : 1 ∈ completionCounts n := by
  obtain ⟨c, hc, hcn, hgood⟩ := hasChord n hn
  rw [completionCounts, Set.mem_ofPred_eq]
  refine ⟨chordGraph n c, cycle_le_chord n c, ?_, complete_of_good (by omega) (by omega) hgood⟩
  rw [Finset.card_eq_one]
  refine ⟨s((⟨0, by omega⟩ : Fin n), ⟨c - 1, by omega⟩), ?_⟩
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mem_singleton]
    exact chord_new_edge hc hcn x y

theorem complete_of_zero_mem {n : ℕ} (h : 0 ∈ completionCounts n) :
    IsSumComplete (cycleGraph n) := by
  rw [completionCounts, Set.mem_ofPred_eq] at h
  obtain ⟨G, hle, hcard, hG⟩ := h
  have hsub := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hcard)
  have hGle : G ≤ cycleGraph n := by
    intro u v huv
    simpa using @hsub s(u, v) (by simpa using huv)
  rwa [le_antisymm hGle hle] at hG

theorem zero_mem_of_complete {n : ℕ} (h : IsSumComplete (cycleGraph n)) :
    0 ∈ completionCounts n := by
  rw [completionCounts, Set.mem_ofPred_eq]
  exact ⟨cycleGraph n, le_refl _, by simp, h⟩

/-- `mEC n ≤ 1` for every `n ≥ 8`: one chord suffices. -/
theorem mEC_le_one (n : ℕ) (hn : 8 ≤ n) : mEC n ≤ 1 := by
  rw [mEC_eq_sInf]
  exact Nat.sInf_le (one_mem_completionCounts n hn)

/-- If the bare `n`-cycle is incomplete, at least one edge must be added. -/
theorem one_le_mEC_of_incomplete (n : ℕ) (hn : 8 ≤ n) (h : ¬ IsSumComplete (cycleGraph n)) :
    1 ≤ mEC n := by
  rw [mEC_eq_sInf]
  rcases Nat.eq_zero_or_pos (sInf (completionCounts n)) with h0 | h0
  · exfalso
    rcases Nat.sInf_eq_zero.1 h0 with h0' | h0'
    · exact h (complete_of_zero_mem h0')
    · have h1 := one_mem_completionCounts n hn
      rw [h0'] at h1
      simp at h1
  · exact h0

/-- For `n ≥ 8`, `mEC n = 1` exactly when the bare `n`-cycle is incomplete. -/
theorem mEC_eq_one_iff (n : ℕ) (hn : 8 ≤ n) :
    mEC n = 1 ↔ ¬ IsSumComplete (cycleGraph n) := by
  constructor
  · intro h1 hc
    have h0 : mEC n ≤ 0 := by
      rw [mEC_eq_sInf]
      exact Nat.sInf_le (zero_mem_of_complete hc)
    omega
  · intro h
    exact le_antisymm (mEC_le_one n hn) (one_le_mEC_of_incomplete n hn h)

/-- Conditional headline: Marotti–Needleman's Theorem 1 (the bare `n`-cycle is incomplete for
`n ≥ 8`, proved in arXiv:2610.08889 with Dusart's prime bounds) gives `mEC n = 1`. -/
theorem mEC_eq_one_of_incomplete (n : ℕ) (hn : 8 ≤ n) (h : ¬ IsSumComplete (cycleGraph n)) :
    mEC n = 1 :=
  (mEC_eq_one_iff n hn).2 h

/-- The same statement for all `n ≥ 8` at once, with Theorem 1 as the hypothesis. -/
theorem marotti_needleman_mEC_eq_one
    (theorem1 : ∀ n, 8 ≤ n → ¬ IsSumComplete (cycleGraph n)) :
    ∀ n, 8 ≤ n → mEC n = 1 :=
  fun n hn => mEC_eq_one_of_incomplete n hn (theorem1 n hn)

end MarottiNeedlemanCycleCompletion
