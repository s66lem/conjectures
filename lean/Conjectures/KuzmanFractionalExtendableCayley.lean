import Mathlib

/-!
# Kuzman–Šparl, Question 21: fractional 2-extendable but not 2½-extendable

B. Kuzman and P. Šparl, *On the fractional matching extendability of Cayley graphs of Abelian
groups*, Electron. J. Combin. 32(3) (2025) #P3.9 (arXiv:2409.01729), Question 21: does there exist
`t ≥ 2` and a connected Cayley graph of an Abelian group of odd order that is fractional
`t`-extendable but not `t½`-extendable, and what is the smallest such `t`?

Answer: yes, with `t = 2`, the least value the question allows. The witness is
`Γ₁₃ = Circ(13; {±2, ±3}) = Cay(ℤ₁₃; {±2, ±3})`.

Definitions (Sections 2 and 4 of the paper).
* `circ n D`: `a ~ b` iff `a ≠ b` and `b - a ∈ D` or `a - b ∈ D`, i.e. `Circ(n; ±D)`.
  `cayleyGraph S` is the Cayley graph of an additive group with a symmetric connection set
  `S ∌ 0`; `circ_isCayley` shows `circ n D = cayleyGraph (D ∪ -D)`.
* `IsFPM G f`: `f : Sym2 V → ℚ` is nonnegative, vanishes off `E(G)`, and has incident sum `1` at
  every vertex. The incident sum is written `∑ w, f s(v, w)`; since `f` vanishes off edges this is
  the sum over the edges at `v`.
* `IsTMatching G M t`: `M` is a set of `t` pairwise vertex-disjoint edges of `G`.
* `IsFracTExtendable G t`: `|V| ≥ 2t + 1`, `G` has a `t`-matching, and every `t`-matching `M`
  extends to an FPM `f` of `G` with `f e = 1` on `M`.
* `IsTExtendable G t`: `|V|` even, `|V| ≥ 2t + 2`, `G` connected, `G` has a `t`-matching, and every
  `t`-matching lies in a perfect matching. `IsTHalfExtendable G t` (Yu): `|V|` odd,
  `|V| ≥ 2t + 3`, and `G - v` is `t`-extendable for every `v`.

Main results.
* `extend_of_hasFPM_induce`: if `G - V(M)` has an FPM then `M` extends to an FPM of `G`
  (weight `1` on `M`, the given weights inside `G - V(M)`, `0` elsewhere).
* `isFPM_permWeight`: a permutation `σ` with `w ~ σ w` for all `w` gives the FPM
  `f s(v, u) = ([σ v = u] + [σ u = v]) / 2`.
* `circ23_connected`: `Circ(n; {±2, ±3})` is connected for odd `n ≥ 3`.
* `circ23_not_twoHalfExtendable`: `Circ(n; {±2, ±3})` is not `2½`-extendable for every `n ≥ 8`
  (witness `v = 0`, `M = {{-1, 1}, {4, 6}}`: vertices `2` and `3` must both be matched to `5`).
* `circ13_fracTwoExtendable`: `Circ(13; {±2, ±3})` is fractional 2-extendable. Translations reduce
  to the 76 two-matchings with an edge at `0`; each has a permutation certificate in `certs`,
  checked by `decide +kernel`.
* `kuzman_sparl_question_21`: the answer to Question 21.
* `circ23_triangleFree`: `Circ(n; {±2, ±3})` is triangle-free for `n ≥ 10`, one of the invariants
  that separate `Circ(n; {±2, ±3})` from the exceptions of the paper's Theorem 19. The other
  invariants (exactly `n` four-cycles for `n ≥ 13`, five-cycles) and the deduction of fractional
  2-extendability for all odd `n ≥ 13`, `n ≠ 15`, from Theorem 19 are not formalized here.
-/

namespace KuzmanFractionalExtendableCayley

open Finset

/-! ## Circulants and Cayley graphs -/

/-- `Circ(n; ±D)`: `a ~ b` iff `a ≠ b` and `b - a ∈ D` or `a - b ∈ D`. -/
def circ (n : ℕ) (D : Finset (ZMod n)) : SimpleGraph (ZMod n) where
  Adj a b := a ≠ b ∧ (b - a ∈ D ∨ a - b ∈ D)
  symm := ⟨fun _ _ (h : _ ≠ _ ∧ _) => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ (h : _ ≠ _ ∧ _) => h.1 rfl⟩

theorem circ_adj {n : ℕ} {D : Finset (ZMod n)} {a b : ZMod n} :
    (circ n D).Adj a b ↔ a ≠ b ∧ (b - a ∈ D ∨ a - b ∈ D) := Iff.rfl

instance (n : ℕ) (D : Finset (ZMod n)) : DecidableRel (circ n D).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (b - a ∈ D ∨ a - b ∈ D)))

/-- The Cayley graph `Cay(G; S)` of an additive group for a symmetric connection set `S ∌ 0`. -/
def cayleyGraph {G : Type*} [AddCommGroup G] (S : Set G) (hS : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : G) ∉ S) : SimpleGraph G where
  Adj a b := b - a ∈ S
  symm := ⟨fun a b (h : b - a ∈ S) => show a - b ∈ S by rw [← neg_sub]; exact hS _ h⟩
  loopless := ⟨fun a (h : a - a ∈ S) => h0 (by rw [sub_self] at h; exact h)⟩

/-- `circ n D` is the Cayley graph of `ℤₙ` with connection set `D ∪ -D`. -/
theorem circ_isCayley (n : ℕ) (D : Finset (ZMod n)) (h0 : (0 : ZMod n) ∉ D) :
    ∃ (hS : ∀ s ∈ (↑D ∪ -↑D : Set (ZMod n)), -s ∈ (↑D ∪ -↑D : Set (ZMod n)))
      (h0' : (0 : ZMod n) ∉ (↑D ∪ -↑D : Set (ZMod n))), circ n D = cayleyGraph _ hS h0' := by
  refine ⟨fun s hs => ?_, fun h => ?_, ?_⟩
  · rcases hs with hs | hs
    · exact Or.inr (show - -s ∈ D by rw [neg_neg]; exact hs)
    · exact Or.inl hs
  · rcases h with h | h
    · exact h0 h
    · exact h0 (show (0 : ZMod n) ∈ D by rw [← neg_zero]; exact h)
  · ext a b
    show (a ≠ b ∧ (b - a ∈ D ∨ a - b ∈ D)) ↔ (b - a ∈ D ∨ -(b - a) ∈ D)
    rw [neg_sub]
    refine ⟨fun h => h.2, fun h => ⟨fun hab => h0 ?_, h⟩⟩
    rw [hab, sub_self, or_self] at h
    exact h

theorem circ_adj_add {n : ℕ} {D : Finset (ZMod n)} (a : ZMod n) {d : ZMod n} (hd : d ∈ D)
    (hd0 : d ≠ 0) : (circ n D).Adj a (a + d) :=
  ⟨fun h => hd0 (by linear_combination -h), Or.inl (by rw [add_sub_cancel_left]; exact hd)⟩

theorem circ_adj_of_eq_add {n : ℕ} {D : Finset (ZMod n)} {a b d : ZMod n} (hd : d ∈ D)
    (hd0 : d ≠ 0) (h : b = a + d) : (circ n D).Adj a b := by
  rw [h]; exact circ_adj_add a hd hd0

/-- Translations are automorphisms of `circ n D`. -/
theorem circ_adj_add_iff {n : ℕ} {D : Finset (ZMod n)} (u w a : ZMod n) :
    (circ n D).Adj (u + a) (w + a) ↔ (circ n D).Adj u w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]), ?_⟩
    rwa [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (add_right_cancel h), ?_⟩
    rwa [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

theorem natCast_ne_zero {n k : ℕ} (h0 : 0 < k) (hk : k < n) : ((k : ℕ) : ZMod n) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hk] at this
  omega

theorem zne {n : ℕ} {a b k : ZMod n} (hk : k ≠ 0) (h : a - b = k) : a ≠ b :=
  fun e => hk (by rw [← h, e, sub_self])

theorem mem23_two {n : ℕ} : (2 : ZMod n) ∈ ({2, 3} : Finset (ZMod n)) := mem_insert_self _ _

theorem mem23_three {n : ℕ} : (3 : ZMod n) ∈ ({2, 3} : Finset (ZMod n)) :=
  mem_insert_of_mem (mem_singleton_self _)

theorem circ23_nbrs {n : ℕ} {a w : ZMod n} (h : (circ n {2, 3}).Adj a w) :
    w = a + 2 ∨ w = a + 3 ∨ w = a - 2 ∨ w = a - 3 := by
  obtain ⟨-, h | h⟩ := circ_adj.mp h
  · rcases mem_insert.mp h with h | h
    · left; linear_combination h
    · rw [mem_singleton] at h; right; left; linear_combination h
  · rcases mem_insert.mp h with h | h
    · right; right; left; linear_combination -h
    · rw [mem_singleton] at h; right; right; right; linear_combination -h

/-! ## Matchings, fractional perfect matchings and extendability -/

variable {V : Type*}

/-- `M` is a `t`-matching of `G`: `t` pairwise vertex-disjoint edges of `G`. -/
def IsTMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) (t : ℕ) : Prop :=
  M.card = t ∧ (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v ∈ e, v ∉ e'

/-- A fractional perfect matching: nonnegative rational edge weights, zero off `E(G)`, with
incident sum `1` at every vertex. -/
def IsFPM [Fintype V] (G : SimpleGraph V) (f : Sym2 V → ℚ) : Prop :=
  (∀ e, 0 ≤ f e) ∧ (∀ e, f e ≠ 0 → e ∈ G.edgeSet) ∧ ∀ v, ∑ w, f s(v, w) = 1

/-- `G` has a fractional perfect matching. -/
def HasFPM [Fintype V] (G : SimpleGraph V) : Prop := ∃ f, IsFPM G f

/-- Fractional `t`-extendability (primary definition of the paper, Section 2). -/
def IsFracTExtendable [Fintype V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  2 * t + 1 ≤ Fintype.card V ∧ (∃ M, IsTMatching G M t) ∧
    ∀ M, IsTMatching G M t → ∃ f, IsFPM G f ∧ ∀ e ∈ M, f e = 1

/-- Classical `t`-extendability. -/
def IsTExtendable [Fintype V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  Even (Fintype.card V) ∧ 2 * t + 2 ≤ Fintype.card V ∧ G.Connected ∧ (∃ M, IsTMatching G M t) ∧
    ∀ M, IsTMatching G M t → ∃ P : G.Subgraph, P.IsPerfectMatching ∧ ∀ e ∈ M, e ∈ P.edgeSet

/-- Yu's `t½`-extendability: odd order at least `2t + 3` and `G - v` is `t`-extendable for all
`v`. -/
def IsTHalfExtendable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  Odd (Fintype.card V) ∧ 2 * t + 3 ≤ Fintype.card V ∧ ∀ v, IsTExtendable (G.induce {w | w ≠ v}) t

theorem isTMatching_pair [DecidableEq V] {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b)
    (hcd : G.Adj c d) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    IsTMatching G {s(a, b), s(c, d)} 2 := by
  have key : ∀ v, v ∈ s(a, b) → v ∉ s(c, d) := by
    intro v hv hv'
    rcases Sym2.mem_iff.mp hv with h1 | h1 <;> rcases Sym2.mem_iff.mp hv' with h2 | h2
    · exact hca (h2.symm.trans h1)
    · exact hda (h2.symm.trans h1)
    · exact hcb (h2.symm.trans h1)
    · exact hdb (h2.symm.trans h1)
  have hne : s(a, b) ≠ s(c, d) := fun h =>
    key c (by rw [h]; exact Sym2.mem_mk_left c d) (Sym2.mem_mk_left c d)
  refine ⟨card_pair hne, ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact (SimpleGraph.mem_edgeSet _).mpr hab
    · rw [mem_singleton.mp he]; exact (SimpleGraph.mem_edgeSet _).mpr hcd
  · intro e he e' he' hee' v hv hv'
    rw [mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact hee' rfl
    · exact key v hv hv'
    · exact key v hv' hv
    · exact hee' rfl

/-! ## From an FPM of `G - V(M)` to an FPM of `G` extending `M` -/

/-- Extension by zero of edge weights of `G.induce U` to `Sym2 V`. -/
def liftInduced (U : Set V) [DecidablePred (· ∈ U)] (g : Sym2 U → ℚ) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun a b => if ha : a ∈ U then if hb : b ∈ U then g s(⟨a, ha⟩, ⟨b, hb⟩) else 0 else 0,
    fun a b => by
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · simp only [dif_pos ha, dif_pos hb]; exact congrArg g Sym2.eq_swap
      · simp only [dif_pos ha, dif_neg hb]
      · simp only [dif_neg ha, dif_pos hb]
      · simp only [dif_neg ha, dif_neg hb]⟩

theorem liftInduced_mk (U : Set V) [DecidablePred (· ∈ U)] (g : Sym2 U → ℚ) (a b : V) :
    liftInduced U g s(a, b) =
      if ha : a ∈ U then if hb : b ∈ U then g s(⟨a, ha⟩, ⟨b, hb⟩) else 0 else 0 := rfl

/-- The weight `1` on `M` plus the extension by zero of `g`. -/
def extendWeight [DecidableEq V] (M : Finset (Sym2 V)) (U : Set V) [DecidablePred (· ∈ U)]
    (g : Sym2 U → ℚ) (e : Sym2 V) : ℚ :=
  (if e ∈ M then 1 else 0) + liftInduced U g e

theorem extendWeight_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {t : ℕ} (hM : IsTMatching G M t) (U : Set V) [DecidablePred (· ∈ U)] [Fintype U]
    (hU : ∀ v, v ∈ U ↔ ∀ e ∈ M, v ∉ e) {g : Sym2 U → ℚ} (hg : IsFPM (G.induce U) g) :
    IsFPM G (extendWeight M U g) ∧ ∀ e ∈ M, extendWeight M U g e = 1 := by
  obtain ⟨-, hedge, hdisj⟩ := hM
  obtain ⟨hg0, hgE, hgV⟩ := hg
  have hL0 : ∀ e, 0 ≤ liftInduced U g e := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      rw [liftInduced_mk]
      split_ifs
      · exact hg0 _
      · exact le_refl _
      · exact le_refl _
  have hLE : ∀ e, liftInduced U g e ≠ 0 → e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro hne
      rw [liftInduced_mk] at hne
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · rw [dif_pos ha, dif_pos hb] at hne
          exact (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.mem_edgeSet _).mp (hgE _ hne))
        · rw [dif_pos ha, dif_neg hb] at hne; exact absurd rfl hne
      · rw [dif_neg ha] at hne; exact absurd rfl hne
  have hLM : ∀ e ∈ M, liftInduced U g e = 0 := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      rw [liftInduced_mk, dif_neg (fun ha : a ∈ U => (hU a).mp ha _ he (Sym2.mem_mk_left a b))]
  refine ⟨⟨fun e => ?_, fun e he => ?_, fun v => ?_⟩, fun e he => ?_⟩
  · have : (0 : ℚ) ≤ if e ∈ M then 1 else 0 := by split_ifs <;> norm_num
    exact add_nonneg this (hL0 e)
  · by_cases hM : e ∈ M
    · exact hedge e hM
    · refine hLE e fun h => he ?_
      rw [extendWeight, if_neg hM, h, add_zero]
  · unfold extendWeight
    rw [sum_add_distrib]
    by_cases hv : v ∈ U
    · have h1 : ∑ w, (if s(v, w) ∈ M then (1 : ℚ) else 0) = 0 :=
        sum_eq_zero fun w _ => if_neg fun h => (hU v).mp hv _ h (Sym2.mem_mk_left v w)
      have h2 : ∑ w, liftInduced U g s(v, w) =
          ∑ w, (if hw : w ∈ U then g s(⟨v, hv⟩, ⟨w, hw⟩) else 0) :=
        sum_congr rfl fun w _ => by rw [liftInduced_mk, dif_pos hv]
      have h3 : ∑ w, (if hw : w ∈ U then g s(⟨v, hv⟩, ⟨w, hw⟩) else 0) =
          ∑ w ∈ univ.filter (· ∈ U), (if hw : w ∈ U then g s(⟨v, hv⟩, ⟨w, hw⟩) else 0) := by
        refine (sum_filter_of_ne fun w _ h => ?_).symm
        by_contra hw
        exact h (dif_neg hw)
      have h4 : ∑ w ∈ univ.filter (· ∈ U), (if hw : w ∈ U then g s(⟨v, hv⟩, ⟨w, hw⟩) else 0) =
          ∑ w : U, (if hw : w.1 ∈ U then g s(⟨v, hv⟩, ⟨w.1, hw⟩) else 0) :=
        sum_subtype _ (fun w => by rw [mem_filter]; exact and_iff_right (mem_univ w)) _
      have h5 : ∑ w : U, (if hw : w.1 ∈ U then g s(⟨v, hv⟩, ⟨w.1, hw⟩) else 0) =
          ∑ w : U, g s(⟨v, hv⟩, w) :=
        sum_congr rfl fun w _ => dif_pos w.2
      rw [h1, h2, h3, h4, h5, hgV ⟨v, hv⟩, zero_add]
    · have hv' : ∃ e ∈ M, v ∈ e := by
        by_contra hcon
        exact hv ((hU v).mpr fun e he hve => hcon ⟨e, he, hve⟩)
      obtain ⟨e0, he0, hve0⟩ := hv'
      obtain ⟨w0, rfl⟩ := Sym2.mem_iff_exists.mp hve0
      have h1 : ∑ w, (if s(v, w) ∈ M then (1 : ℚ) else 0) =
          ∑ w, (if w = w0 then (1 : ℚ) else 0) := by
        refine sum_congr rfl fun w _ => if_congr ⟨fun h => ?_, fun h => h ▸ he0⟩ rfl rfl
        by_contra hw
        have hne : s(v, w) ≠ s(v, w0) := fun h' => hw (Sym2.congr_right.mp h')
        exact hdisj _ h _ he0 hne v (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v w0)
      have h2 : ∑ w, liftInduced U g s(v, w) = 0 :=
        sum_eq_zero fun w _ => by rw [liftInduced_mk, dif_neg hv]
      rw [h1, h2, sum_ite_eq', if_pos (mem_univ _), add_zero]
  · rw [extendWeight, if_pos he, hLM e he, add_zero]

/-- If `G - V(M)` has a fractional perfect matching, then `M` extends to one of `G`. -/
theorem extend_of_hasFPM_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {t : ℕ} (hM : IsTMatching G M t)
    (h : HasFPM (G.induce {v | ∀ e ∈ M, v ∉ e})) : ∃ f, IsFPM G f ∧ ∀ e ∈ M, f e = 1 := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, extendWeight_spec hM {v | ∀ e ∈ M, v ∉ e} (fun _ => Iff.rfl) hg⟩

/-- Fractional `t`-extendability through `G - V(M)` (the direction of the paper's Proposition 4
used here). -/
theorem isFracTExtendable_of_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    (hcard : 2 * t + 1 ≤ Fintype.card V) (hex : ∃ M, IsTMatching G M t)
    (h : ∀ M, IsTMatching G M t → HasFPM (G.induce {v | ∀ e ∈ M, v ∉ e})) :
    IsFracTExtendable G t :=
  ⟨hcard, hex, fun M hM => extend_of_hasFPM_induce hM (h M hM)⟩

/-! ## FPMs from permutations along edges -/

/-- `f s(v, u) = ([σ v = u] + [σ u = v]) / 2`: each 2-cycle `(v u)` of `σ` gives weight `1` on
`vu`, and each edge of a longer cycle gets `1/2`. -/
def permWeight [DecidableEq V] (σ : Equiv.Perm V) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun v u => (1 / 2) * ((if σ v = u then 1 else 0) + (if σ u = v then 1 else 0)),
    fun v u => by beta_reduce; rw [add_comm]⟩

theorem permWeight_mk [DecidableEq V] (σ : Equiv.Perm V) (v u : V) :
    permWeight σ s(v, u) = (1 / 2) * ((if σ v = u then 1 else 0) + (if σ u = v then 1 else 0)) :=
  rfl

theorem isFPM_permWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V) (σ : Equiv.Perm V)
    (hσ : ∀ w, G.Adj w (σ w)) : IsFPM G (permWeight σ) := by
  refine ⟨fun e => ?_, fun e => ?_, fun v => ?_⟩
  · induction e using Sym2.ind with
    | h v u =>
      rw [permWeight_mk]
      split_ifs <;> norm_num
  · induction e using Sym2.ind with
    | h v u =>
      intro h
      rw [permWeight_mk] at h
      rw [SimpleGraph.mem_edgeSet]
      by_cases h1 : σ v = u
      · rw [← h1]; exact hσ v
      · by_cases h2 : σ u = v
        · rw [← h2]; exact (hσ u).symm
        · rw [if_neg h1, if_neg h2] at h; norm_num at h
  · have h1 : ∑ w, (if σ v = w then (1 : ℚ) else 0) = 1 := by
      rw [sum_ite_eq, if_pos (mem_univ _)]
    have h2 : ∑ w, (if σ w = v then (1 : ℚ) else 0) = 1 :=
      (Equiv.sum_comp σ (fun x => if x = v then (1 : ℚ) else 0)).trans
        (by rw [sum_ite_eq', if_pos (mem_univ _)])
    simp only [permWeight_mk]
    rw [← mul_sum, sum_add_distrib, h1, h2]
    norm_num

/-- A permutation `σ` of the vertices with `w ~ σ w` for every `w` gives an FPM. -/
theorem hasFPM_of_adj_perm [Fintype V] [DecidableEq V] (G : SimpleGraph V) (σ : Equiv.Perm V)
    (hσ : ∀ w, G.Adj w (σ w)) : HasFPM G :=
  ⟨_, isFPM_permWeight G σ hσ⟩

theorem permWeight_swap [DecidableEq V] (σ : Equiv.Perm V) {a b : V} (hab : σ a = b)
    (hba : σ b = a) : permWeight σ s(a, b) = 1 := by
  rw [permWeight_mk, if_pos hab, if_pos hba]; norm_num

/-! ## Connectivity and the failure of 2½-extendability -/

/-- `Circ(n; {±2, ±3})` is connected for odd `n ≥ 3`: the step `2` generates `ℤₙ`. -/
theorem circ23_connected (n : ℕ) [NeZero n] (ho : Odd n) (hn : 3 ≤ n) :
    (circ n {2, 3}).Connected := by
  have h2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero (k := 2) (by norm_num) hn
  obtain ⟨k, hk⟩ := ho
  have hk' : 2 * (k : ZMod n) + 1 = 0 := by
    have : ((2 * k + 1 : ℕ) : ZMod n) = 0 := by rw [← hk]; exact ZMod.natCast_self n
    push_cast at this
    exact this
  have reach : ∀ j : ℕ, (circ n {2, 3}).Reachable 0 (2 * (j : ZMod n)) := by
    intro j
    induction j with
    | zero => rw [Nat.cast_zero, mul_zero]
    | succ j ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      exact circ_adj_of_eq_add mem23_two h2 (by push_cast; ring)
  have hall : ∀ m : ℕ, (circ n {2, 3}).Reachable 0 (m : ZMod n) := by
    intro m
    have e : (m : ZMod n) = 2 * (((k + 1) * m : ℕ) : ZMod n) := by
      push_cast; linear_combination (-(m : ZMod n)) * hk'
    rw [e]; exact reach _
  have hw : ∀ w : ZMod n, (circ n {2, 3}).Reachable 0 w := fun w => by
    rw [← ZMod.natCast_zmod_val w]; exact hall _
  have : Nonempty (ZMod n) := ⟨0⟩
  exact ⟨fun u v => (hw u).symm.trans (hw v)⟩

/-- In a perfect matching `P` containing `aa'` and `bb'`, a vertex `x` with neighbours in
`{a, b, y}` and a vertex `x'` with neighbours in `{a', b', y}` would both be matched to `y`. -/
theorem no_perfect_extension {W : Type*} {H : SimpleGraph W} (P : H.Subgraph)
    (hP : P.IsPerfectMatching) {a a' b b' x x' y : W} (ha : P.Adj a a') (hb : P.Adj b b')
    (hx : ∀ w, H.Adj x w → w = a ∨ w = b ∨ w = y)
    (hx' : ∀ w, H.Adj x' w → w = a' ∨ w = b' ∨ w = y)
    (h1 : x ≠ a') (h2 : x ≠ b') (h3 : x' ≠ a) (h4 : x' ≠ b) (h5 : x ≠ x') : False := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hP
  have uniq : ∀ {u v w : W}, P.Adj u v → P.Adj u w → v = w := fun hv hw => (hP _).unique hv hw
  obtain ⟨w, hw, -⟩ := hP x
  obtain ⟨w', hw', -⟩ := hP x'
  have hy : P.Adj x y := by
    rcases hx w (P.adj_sub hw) with rfl | rfl | rfl
    · exact absurd (uniq ha hw.symm).symm h1
    · exact absurd (uniq hb hw.symm).symm h2
    · exact hw
  have hy' : P.Adj x' y := by
    rcases hx' w' (P.adj_sub hw') with rfl | rfl | rfl
    · exact absurd (uniq ha.symm hw'.symm).symm h3
    · exact absurd (uniq hb.symm hw'.symm).symm h4
    · exact hw'
  exact h5 (uniq hy.symm hy'.symm)

/-- `Circ(n; {±2, ±3})` is not `2½`-extendable for any `n ≥ 8` (in particular for every odd
`n ≥ 9`): in `Γ - 0` the 2-matching `{{-1, 1}, {4, 6}}` leaves `2` and `3` with the single common
neighbour `5`. -/
theorem circ23_not_twoHalfExtendable (n : ℕ) [NeZero n] (hn : 8 ≤ n) :
    ¬ IsTHalfExtendable (circ n {2, 3}) 2 := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, -, -, -, hext⟩ := h 0
  have hk : ∀ k : ℕ, 0 < k → k < 8 → ((k : ℕ) : ZMod n) ≠ 0 :=
    fun k h0 hk => natCast_ne_zero h0 (by omega)
  have h1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast hk 1 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast hk 2 (by norm_num) (by norm_num)
  have h3 : (3 : ZMod n) ≠ 0 := by exact_mod_cast hk 3 (by norm_num) (by norm_num)
  have h4 : (4 : ZMod n) ≠ 0 := by exact_mod_cast hk 4 (by norm_num) (by norm_num)
  have h5 : (5 : ZMod n) ≠ 0 := by exact_mod_cast hk 5 (by norm_num) (by norm_num)
  have h6 : (6 : ZMod n) ≠ 0 := by exact_mod_cast hk 6 (by norm_num) (by norm_num)
  have h7 : (7 : ZMod n) ≠ 0 := by exact_mod_cast hk 7 (by norm_num) (by norm_num)
  have hm1 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h1
  have sne : ∀ {x y : ↥{w : ZMod n | w ≠ 0}}, x.1 ≠ y.1 → x ≠ y :=
    fun h e => h (congrArg Subtype.val e)
  have n41 : (4 : ZMod n) ≠ -1 := zne h5 (by ring)
  have n43 : (4 : ZMod n) ≠ 1 := zne h3 (by ring)
  have n61 : (6 : ZMod n) ≠ -1 := zne h7 (by ring)
  have n62 : (6 : ZMod n) ≠ 1 := zne h5 (by ring)
  have n21 : (2 : ZMod n) ≠ 1 := zne h1 (by ring)
  have n26 : (2 : ZMod n) ≠ 6 := (zne h4 (by ring)).symm
  have n3m : (3 : ZMod n) ≠ -1 := zne h4 (by ring)
  have n34 : (3 : ZMod n) ≠ 4 := (zne h1 (by ring)).symm
  have n23 : (2 : ZMod n) ≠ 3 := (zne h1 (by ring)).symm
  have adj1 : (circ n {2, 3}).Adj (-1) 1 := circ_adj_of_eq_add mem23_two h2 (by ring)
  have adj2 : (circ n {2, 3}).Adj 4 6 := circ_adj_of_eq_add mem23_two h2 (by ring)
  have hM := isTMatching_pair (G := (circ n {2, 3}).induce {w | w ≠ 0})
    (a := ⟨-1, hm1⟩) (b := ⟨1, h1⟩) (c := ⟨4, h4⟩) (d := ⟨6, h6⟩) adj1 adj2
    (sne n41) (sne n43) (sne n61) (sne n62)
  obtain ⟨P, hP, hPM⟩ := hext _ hM
  have hPa := SimpleGraph.Subgraph.mem_edgeSet.mp (hPM _ (mem_insert_self _ _))
  have hPb := SimpleGraph.Subgraph.mem_edgeSet.mp
    (hPM _ (mem_insert_of_mem (mem_singleton_self _)))
  refine no_perfect_extension P hP (x := ⟨2, h2⟩) (x' := ⟨3, h3⟩) (y := ⟨5, h5⟩) hPa hPb ?_ ?_
    (sne n21) (sne n26) (sne n3m) (sne n34) (sne n23)
  · intro w hw
    rcases circ23_nbrs (show (circ n {2, 3}).Adj 2 w.1 from hw) with h | h | h | h
    · exact Or.inr (Or.inl (Subtype.ext (h.trans (by norm_num : (2 : ZMod n) + 2 = 4))))
    · exact Or.inr (Or.inr (Subtype.ext (h.trans (by norm_num : (2 : ZMod n) + 3 = 5))))
    · exact absurd (h.trans (sub_self 2)) w.2
    · exact Or.inl (Subtype.ext (h.trans (by norm_num : (2 : ZMod n) - 3 = -1)))
  · intro w hw
    rcases circ23_nbrs (show (circ n {2, 3}).Adj 3 w.1 from hw) with h | h | h | h
    · exact Or.inr (Or.inr (Subtype.ext (h.trans (by norm_num : (3 : ZMod n) + 2 = 5))))
    · exact Or.inr (Or.inl (Subtype.ext (h.trans (by norm_num : (3 : ZMod n) + 3 = 6))))
    · exact Or.inl (Subtype.ext (h.trans (by norm_num : (3 : ZMod n) - 2 = 1)))
    · exact absurd (h.trans (sub_self 3)) w.2

/-! ## `Circ(13; {±2, ±3})` is fractional 2-extendable -/

/-- A map `ℤ₁₃ → ℤ₁₃` stored as the list of images of `0, …, 12`. -/
def sigmaOf (l : List (ZMod 13)) (w : ZMod 13) : ZMod 13 := l.getD w.val 0

/-- One permutation certificate for each 2-matching `{0x, cd}` of `Circ(13; {±2, ±3})`
(found by bipartite matching on the remaining 9 vertices). -/
def certs : List (List (ZMod 13)) := [
  [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 12, 8, 9],
  [2, 4, 0, 6, 1, 7, 3, 5, 10, 11, 12, 8, 9],
  [2, 11, 0, 5, 6, 7, 3, 4, 10, 12, 8, 1, 9],
  [2, 12, 0, 5, 6, 3, 4, 9, 10, 11, 7, 8, 1],
  [2, 12, 0, 5, 6, 3, 4, 9, 10, 11, 7, 8, 1],
  [2, 4, 0, 6, 7, 8, 3, 5, 10, 11, 12, 9, 1],
  [2, 11, 0, 5, 6, 3, 4, 9, 10, 7, 12, 8, 1],
  [2, 11, 0, 5, 7, 3, 9, 4, 10, 6, 12, 8, 1],
  [2, 4, 0, 6, 1, 7, 3, 5, 10, 11, 12, 8, 9],
  [2, 4, 0, 6, 7, 8, 3, 10, 5, 11, 12, 9, 1],
  [2, 4, 0, 5, 7, 3, 8, 10, 6, 11, 12, 9, 1],
  [2, 4, 0, 5, 7, 3, 9, 10, 11, 6, 12, 8, 1],
  [2, 11, 0, 5, 6, 3, 4, 9, 10, 7, 12, 8, 1],
  [2, 4, 0, 5, 6, 3, 9, 10, 11, 12, 7, 8, 1],
  [2, 12, 0, 5, 6, 7, 3, 4, 10, 11, 8, 9, 1],
  [2, 4, 0, 5, 6, 3, 9, 10, 11, 12, 7, 8, 1],
  [2, 3, 0, 5, 6, 7, 8, 4, 10, 11, 12, 9, 1],
  [2, 11, 0, 5, 6, 3, 8, 4, 10, 12, 7, 1, 9],
  [2, 4, 0, 5, 6, 3, 8, 9, 11, 7, 12, 1, 10],
  [3, 4, 5, 0, 1, 7, 9, 10, 6, 11, 12, 8, 2],
  [3, 11, 5, 0, 6, 7, 4, 9, 10, 12, 8, 1, 2],
  [3, 12, 5, 0, 6, 2, 4, 9, 10, 11, 7, 8, 1],
  [3, 11, 4, 0, 2, 7, 9, 10, 5, 6, 12, 8, 1],
  [3, 12, 5, 0, 6, 2, 4, 9, 10, 11, 7, 8, 1],
  [3, 4, 12, 0, 6, 8, 9, 5, 10, 11, 7, 1, 2],
  [3, 12, 5, 0, 6, 2, 4, 9, 10, 11, 7, 8, 1],
  [3, 11, 5, 0, 7, 2, 9, 4, 10, 6, 12, 8, 1],
  [3, 11, 4, 0, 2, 7, 9, 5, 10, 6, 12, 8, 1],
  [3, 11, 12, 0, 2, 8, 4, 10, 5, 6, 7, 9, 1],
  [3, 4, 5, 0, 2, 7, 8, 10, 6, 11, 12, 9, 1],
  [3, 11, 4, 0, 2, 7, 9, 10, 5, 6, 12, 8, 1],
  [3, 11, 5, 0, 6, 2, 4, 9, 10, 7, 12, 8, 1],
  [3, 12, 4, 0, 6, 2, 9, 10, 5, 11, 7, 8, 1],
  [3, 11, 12, 0, 2, 7, 4, 5, 10, 6, 8, 9, 1],
  [3, 4, 5, 0, 2, 7, 9, 10, 11, 6, 12, 8, 1],
  [3, 12, 5, 0, 2, 7, 4, 10, 6, 11, 8, 9, 1],
  [3, 11, 5, 0, 2, 7, 4, 10, 6, 12, 8, 1, 9],
  [3, 11, 4, 0, 2, 7, 8, 9, 5, 6, 12, 1, 10],
  [11, 3, 5, 1, 6, 7, 4, 9, 10, 12, 8, 0, 2],
  [11, 4, 12, 5, 1, 3, 8, 9, 10, 6, 7, 0, 2],
  [11, 12, 4, 5, 2, 3, 8, 9, 10, 6, 7, 0, 1],
  [11, 12, 4, 5, 2, 3, 9, 10, 6, 7, 8, 0, 1],
  [11, 4, 5, 6, 7, 2, 3, 9, 10, 12, 8, 0, 1],
  [11, 4, 12, 5, 1, 3, 8, 9, 10, 6, 7, 0, 2],
  [11, 12, 4, 5, 2, 3, 8, 9, 10, 6, 7, 0, 1],
  [11, 4, 5, 6, 2, 7, 3, 9, 10, 12, 8, 0, 1],
  [11, 3, 12, 5, 6, 2, 4, 9, 10, 7, 8, 0, 1],
  [11, 3, 12, 5, 7, 2, 9, 4, 10, 6, 8, 0, 1],
  [11, 3, 4, 6, 2, 7, 9, 5, 10, 12, 8, 0, 1],
  [11, 3, 4, 6, 2, 8, 9, 10, 5, 7, 12, 0, 1],
  [11, 3, 4, 5, 1, 2, 8, 10, 6, 12, 7, 0, 9],
  [11, 3, 12, 5, 7, 2, 9, 4, 10, 6, 8, 0, 1],
  [11, 12, 5, 6, 2, 3, 4, 9, 10, 7, 8, 0, 1],
  [11, 3, 4, 5, 2, 8, 9, 10, 6, 12, 7, 0, 1],
  [11, 12, 4, 5, 2, 7, 3, 9, 10, 6, 8, 0, 1],
  [11, 3, 4, 5, 1, 2, 8, 10, 6, 12, 7, 0, 9],
  [11, 3, 4, 1, 2, 7, 8, 9, 5, 6, 12, 0, 10],
  [10, 3, 12, 1, 6, 7, 4, 9, 5, 11, 0, 8, 2],
  [10, 4, 12, 6, 1, 3, 8, 5, 11, 7, 0, 9, 2],
  [10, 11, 4, 6, 7, 3, 8, 9, 5, 12, 0, 1, 2],
  [10, 12, 4, 5, 6, 2, 3, 9, 11, 7, 0, 8, 1],
  [10, 12, 4, 5, 2, 7, 3, 9, 11, 6, 0, 8, 1],
  [10, 4, 5, 6, 7, 2, 3, 9, 11, 12, 0, 8, 1],
  [10, 4, 12, 5, 6, 3, 8, 9, 11, 7, 0, 1, 2],
  [10, 11, 12, 5, 2, 3, 4, 9, 6, 7, 0, 8, 1],
  [10, 4, 12, 6, 2, 7, 3, 9, 5, 11, 0, 8, 1],
  [10, 3, 12, 5, 6, 2, 4, 9, 11, 7, 0, 8, 1],
  [10, 3, 12, 5, 7, 2, 9, 4, 6, 11, 0, 8, 1],
  [10, 3, 4, 6, 2, 7, 9, 5, 11, 12, 0, 8, 1],
  [10, 11, 12, 6, 2, 8, 3, 4, 5, 7, 0, 9, 1],
  [10, 11, 12, 5, 2, 3, 8, 4, 6, 7, 0, 9, 1],
  [10, 3, 12, 5, 7, 2, 9, 4, 11, 6, 0, 8, 1],
  [10, 12, 4, 5, 6, 2, 3, 9, 11, 7, 0, 8, 1],
  [10, 12, 4, 5, 2, 7, 3, 9, 11, 6, 0, 8, 1],
  [10, 3, 12, 5, 2, 7, 8, 4, 6, 11, 0, 9, 1],
  [10, 3, 5, 6, 2, 7, 8, 4, 11, 12, 0, 1, 9]]

theorem certs_adj : ∀ l ∈ certs, ∀ w : ZMod 13, (circ 13 {2, 3}).Adj w (sigmaOf l w) := by
  decide +kernel

theorem certs_inj : ∀ l ∈ certs, ∀ u w : ZMod 13, sigmaOf l u = sigmaOf l w → u = w := by
  decide +kernel

/-- The certificate condition for the 2-matching `{0x, cd}`: some entry of `certs` swaps `0 ↔ x`
and `c ↔ d`. -/
def CertOK (x c d : ZMod 13) : Prop :=
  (circ 13 {2, 3}).Adj 0 x → (circ 13 {2, 3}).Adj c d → c ≠ 0 → c ≠ x → d ≠ 0 → d ≠ x →
    certs.any (fun l => sigmaOf l 0 == x && sigmaOf l x == 0 && sigmaOf l c == d &&
      sigmaOf l d == c) = true

instance (x c d : ZMod 13) : Decidable (CertOK x c d) :=
  inferInstanceAs (Decidable ((circ 13 {2, 3}).Adj 0 x → (circ 13 {2, 3}).Adj c d → c ≠ 0 →
    c ≠ x → d ≠ 0 → d ≠ x → certs.any (fun l => sigmaOf l 0 == x && sigmaOf l x == 0 &&
      sigmaOf l c == d && sigmaOf l d == c) = true))

/-- Every 2-matching `{0x, cd}` of `Circ(13; {±2, ±3})` has a certificate. -/
theorem cert_ok : ∀ x c d : ZMod 13, CertOK x c d := by
  decide +kernel

/-- `Circ(13; {±2, ±3})` is fractional 2-extendable. -/
theorem circ13_fracTwoExtendable : IsFracTExtendable (circ 13 {2, 3}) 2 := by
  refine ⟨by rw [ZMod.card]; norm_num,
    ⟨_, isTMatching_pair (a := (0 : ZMod 13)) (b := 2) (c := 3) (d := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro M ⟨hcard, hedge, hdisj⟩
  obtain ⟨e1, e2, hne, rfl⟩ := card_eq_two.mp hcard
  induction e1 using Sym2.ind with
  | h a b =>
    induction e2 using Sym2.ind with
    | h c d =>
      have hm1 : s(a, b) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (ZMod 13))) := mem_insert_self _ _
      have hm2 : s(c, d) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (ZMod 13))) :=
        mem_insert_of_mem (mem_singleton_self _)
      have hab := (SimpleGraph.mem_edgeSet _).mp (hedge _ hm1)
      have hcd := (SimpleGraph.mem_edgeSet _).mp (hedge _ hm2)
      have hdj : ∀ v, v ∈ s(c, d) → v ∉ s(a, b) := fun v hv => hdisj _ hm2 _ hm1 hne.symm v hv
      have hca : c ≠ a := fun h =>
        hdj c (Sym2.mem_mk_left c d) (by rw [h]; exact Sym2.mem_mk_left a b)
      have hcb : c ≠ b := fun h =>
        hdj c (Sym2.mem_mk_left c d) (by rw [h]; exact Sym2.mem_mk_right a b)
      have hda : d ≠ a := fun h =>
        hdj d (Sym2.mem_mk_right c d) (by rw [h]; exact Sym2.mem_mk_left a b)
      have hdb : d ≠ b := fun h =>
        hdj d (Sym2.mem_mk_right c d) (by rw [h]; exact Sym2.mem_mk_right a b)
      -- translate the edge `ab` to `0 (b - a)`
      obtain ⟨l, hl, hbool⟩ := List.any_eq_true.mp (cert_ok (b - a) (c - a) (d - a)
        ((circ_adj_add_iff 0 (b - a) a).mp (by rwa [zero_add, sub_add_cancel]))
        ((circ_adj_add_iff (c - a) (d - a) a).mp (by rwa [sub_add_cancel, sub_add_cancel]))
        (sub_ne_zero.mpr hca) (fun h => hcb (sub_left_inj.mp h))
        (sub_ne_zero.mpr hda) (fun h => hdb (sub_left_inj.mp h)))
      simp only [Bool.and_eq_true, beq_iff_eq] at hbool
      obtain ⟨⟨⟨h0, hx⟩, hc⟩, hd⟩ := hbool
      have hinj : Function.Injective fun v => sigmaOf l (v - a) + a := fun u w h =>
        sub_left_inj.mp (certs_inj l hl _ _ (add_right_cancel h))
      let σ : Equiv.Perm (ZMod 13) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
      have hσ : ∀ v, σ v = sigmaOf l (v - a) + a := fun _ => rfl
      refine ⟨permWeight σ, isFPM_permWeight _ σ fun v => ?_, fun e he => ?_⟩
      · have := (circ_adj_add_iff (v - a) (sigmaOf l (v - a)) a).mpr (certs_adj l hl (v - a))
        rw [sub_add_cancel] at this
        rwa [hσ]
      · rcases mem_insert.mp he with rfl | he
        · exact permWeight_swap σ (by rw [hσ, sub_self, h0, sub_add_cancel])
            (by rw [hσ, hx, zero_add])
        · rw [mem_singleton.mp he]
          exact permWeight_swap σ (by rw [hσ, hc, sub_add_cancel]) (by rw [hσ, hd, sub_add_cancel])

/-! ## Question 21 -/

/-- **Kuzman–Šparl, Question 21.** There is a connected Cayley graph of an Abelian group of odd
order that is fractional 2-extendable but not 2½-extendable: `Circ(13; {±2, ±3})`. Since the
question asks for `t ≥ 2`, the smallest such `t` is `2`. -/
theorem kuzman_sparl_question_21 :
    ∃ (n : ℕ) (_ : NeZero n) (D : Finset (ZMod n)), Odd n ∧
      (∃ (S : Set (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) (h0 : (0 : ZMod n) ∉ S),
        circ n D = cayleyGraph S hS h0) ∧
      (circ n D).Connected ∧ IsFracTExtendable (circ n D) 2 ∧ ¬ IsTHalfExtendable (circ n D) 2 :=
  ⟨13, inferInstance, {2, 3}, ⟨6, rfl⟩, ⟨_, circ_isCayley 13 {2, 3} (by decide)⟩,
    circ23_connected 13 ⟨6, rfl⟩ (by norm_num), circ13_fracTwoExtendable,
    circ23_not_twoHalfExtendable 13 (by norm_num)⟩

/-! ## An invariant for the comparison with Theorem 19 -/

theorem circ23_diff {n : ℕ} {a w : ZMod n} (h : (circ n {2, 3}).Adj a w) :
    ∃ d ∈ ({2, 3, -2, -3} : Finset ℤ), w - a = (d : ZMod n) := by
  rcases circ23_nbrs h with h | h | h | h
  · exact ⟨2, by decide, by rw [h]; push_cast; ring⟩
  · exact ⟨3, by decide, by rw [h]; push_cast; ring⟩
  · exact ⟨-2, by decide, by rw [h]; push_cast; ring⟩
  · exact ⟨-3, by decide, by rw [h]; push_cast; ring⟩

/-- `Circ(n; {±2, ±3})` is triangle-free for `n ≥ 10`: a sum of three elements of `{±2, ±3}` is a
nonzero integer of absolute value at most `9`. -/
theorem circ23_triangleFree (n : ℕ) (hn : 10 ≤ n) : (circ n {2, 3}).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨d1, hd1, e1⟩ := circ23_diff hab
  obtain ⟨d2, hd2, e2⟩ := circ23_diff hbc
  obtain ⟨d3, hd3, e3⟩ := circ23_diff hac.symm
  have key : ∀ x ∈ ({2, 3, -2, -3} : Finset ℤ), ∀ y ∈ ({2, 3, -2, -3} : Finset ℤ),
      ∀ z ∈ ({2, 3, -2, -3} : Finset ℤ), x + y + z ≠ 0 ∧ -9 ≤ x + y + z ∧ x + y + z ≤ 9 := by
    decide
  obtain ⟨hne, hlo, hhi⟩ := key d1 hd1 d2 hd2 d3 hd3
  have hsum : ((d1 + d2 + d3 : ℤ) : ZMod n) = 0 := by
    push_cast; rw [← e1, ← e2, ← e3]; ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hsum
  have hn' : (10 : ℤ) ≤ n := by exact_mod_cast hn
  exact hne (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩))

end KuzmanFractionalExtendableCayley
