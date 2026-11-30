import Mathlib

/-!
# 4-regular graphs without a cut vertex that are not doubly Eulerian
(Erskine–Griggs–Lewis–Tuite, Problem 6.9)

G. Erskine, T. S. Griggs, R. Lewis and J. Tuite, *Mutually avoiding Eulerian circuits*,
Ars Math. Contemp. 26 (2026) #P3.09, arXiv:2304.11021. Let `G` be an Eulerian graph with `m`
edges. Two Eulerian circuits `C₁ = u, v₁, …, v_{m-1}, u` and `C₂ = u, w₁, …, w_{m-1}, u` are
*avoiding* if `vᵢ ≠ wᵢ` and `vᵢ` is not adjacent to `wᵢ` for `1 ≤ i ≤ m - 1`. The graph `G` is
*doubly Eulerian* if it has a pair of avoiding Eulerian circuits starting from every vertex.
Problem 6.9 of the paper asks whether for every `n ≥ 14` there is a 4-regular graph of order `n`
that is not doubly Eulerian and has no cut vertex.

This file answers the question affirmatively for every order `n ≥ 15`
(`erskine_problem_6_9_ge_fifteen`). The single order `n = 14` is not covered and remains open.

## Construction

`K = K₅ − e` has two attachment vertices `α, ω` of degree 3. `F_r` is the circulant `C_r(1, 2)`
minus the edge `{0, 1}` (attachments `0` and `1`). The ring `ring(B₀, K^b, C, F_r, K^d)` joins
the blocks `B₀ = K`, `b` copies of `K`, `C = K`, `F_r` and `d` copies of `K` cyclically by single
edges `ω_i α_{i+1}`. It is simple, 4-regular, has no cut vertex and has order
`10 + 5(b + d) + r`. For `d ≥ 0`, `b ∈ {d, d + 1}` and `5 ≤ r ≤ 9` these orders are exactly the
integers `n ≥ 15`.

Labelling (`ringGraphK K r` on `Fin (K + r)`, `K = 10 + 5(b + d)`): the `K₅ − e` blocks occupy
`5j, …, 5j + 4` with `α = 5j` and `ω = 5j + 4`, in ring order `K^d, B₀, K^b, C`, and `F_r`
occupies `K, …, K + r - 1`. Inside `F_r` the label `K + i` is the circulant vertex `0` for
`i = 0`, `1` for `i = r - 1` and `i + 1` otherwise, so that its Hamiltonian path
`0, 2, 3, …, r - 1, 1` reads `K, K + 1, …, K + r - 1`. With this labelling `0, 1, …, K + r - 1, 0`
is a Hamiltonian cycle, which gives the absence of cut vertices directly.

## Obstruction

No avoiding pair starts at `s = α(B₀)`. The key general fact is `two_edge_cut_contiguous`: in a
4-regular graph, an Eulerian circuit that starts outside a vertex set `S` with exactly two boundary
edges is inside `S` during one interval of `2|S|` steps. Applied to `B₀`, the blocks around `C`
and `C` itself, it pins the entry times of the two walkers into `C` to `10b + 10` and
`10d + 2r + 1`. Their difference lies in `[-9, 9]`, and two walkers inside `C = K₅ − e` at
consecutive times always meet or are adjacent (`k5_minus_e_no_consec_avoid`).

Main results:
* `ringGraph_fourRegular`, `ringGraph_noCutVertex`, `ringGraph_not_doublyEulerian`;
* `erskine_problem_6_9_ge_fifteen`: for every `n ≥ 15` there is a 4-regular graph on `Fin n` with
  no cut vertex that is not doubly Eulerian.

The definitions `IsEulerianCircuit`, `AreAvoiding`, `HasAvoidingPairAt` and `IsDoublyEulerian`
are those of `Conjectures.ErskineDoublyEulerianGamma`.
-/

namespace ErskineDoublyEulerianNoCutVertex

open SimpleGraph Finset

section Definitions

variable {V : Type*}

/-- `p` is an Eulerian circuit of `G` from `x` with `m` steps: the closed walk
`p 0, p 1, …, p m` starts and ends at `x`, consecutive vertices are adjacent, and
`t ↦ s(p t, p (t + 1))` is a bijection from `{t | t < m}` onto the edge set of `G`. -/
structure IsEulerianCircuit (G : SimpleGraph V) (x : V) (m : ℕ) (p : ℕ → V) : Prop where
  start : p 0 = x
  finish : p m = x
  adj : ∀ t < m, G.Adj (p t) (p (t + 1))
  inj : ∀ s < m, ∀ t < m, s(p s, p (s + 1)) = s(p t, p (t + 1)) → s = t
  surj : ∀ e ∈ G.edgeSet, ∃ t < m, s(p t, p (t + 1)) = e

/-- Two circuits with `m` steps are avoiding: at every time `0 < t < m` the walkers are at
distinct, non-adjacent vertices. -/
def AreAvoiding (G : SimpleGraph V) (m : ℕ) (p q : ℕ → V) : Prop :=
  ∀ t, 0 < t → t < m → p t ≠ q t ∧ ¬G.Adj (p t) (q t)

/-- `G` has a pair of avoiding Eulerian circuits starting and ending at `x`. -/
def HasAvoidingPairAt (G : SimpleGraph V) (x : V) : Prop :=
  ∃ m p q, IsEulerianCircuit G x m p ∧ IsEulerianCircuit G x m q ∧ AreAvoiding G m p q

/-- `G` is doubly Eulerian: it has a pair of avoiding Eulerian circuits from every vertex. -/
def IsDoublyEulerian (G : SimpleGraph V) : Prop :=
  ∀ x, HasAvoidingPairAt G x

open Classical in
/-- Every vertex of `G` has degree 4. -/
def IsFourRegular [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v, G.degree v = 4

/-- `G` is connected and stays connected after deleting any single vertex. -/
def HasNoCutVertex (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v, (G.induce {w | w ≠ v}).Connected

theorem AreAvoiding.symm {G : SimpleGraph V} {m : ℕ} {p q : ℕ → V} (h : AreAvoiding G m p q) :
    AreAvoiding G m q p := fun t h0 h1 =>
  ⟨(h t h0 h1).1.symm, fun hadj => (h t h0 h1).2 hadj.symm⟩

theorem degree_eq_natCard {G : SimpleGraph V} {v : V} {inst : Fintype (G.neighborSet v)} :
    @SimpleGraph.degree V G v inst = Nat.card (G.neighborSet v) := by
  rw [← card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

theorem isFourRegular_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFourRegular G ↔ ∀ v, G.degree v = 4 := by
  unfold IsFourRegular
  simp only [degree_eq_natCard]

end Definitions

/-! ### Counting visits of an Eulerian circuit -/

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : V} {m : ℕ} {p : ℕ → V}

omit [Fintype V] [DecidableRel G.Adj] in
/-- Along a closed walk, departures from `v` and arrivals at `v` are equinumerous. -/
theorem card_arrivals_eq (hp : IsEulerianCircuit G x m p) (v : V) :
    #((Finset.range m).filter fun t => p (t + 1) = v) =
      #((Finset.range m).filter fun t => p t = v) := by
  have h0 : p 0 = p m := hp.start.trans hp.finish.symm
  have e1 := Finset.sum_range_succ (fun t => if p t = v then 1 else 0) m
  have e2 := Finset.sum_range_succ' (fun t => if p t = v then 1 else 0) m
  rw [h0] at e2
  rw [Finset.card_filter, Finset.card_filter]
  omega

/-- The degree of `v` is twice the number of departures from `v`. -/
theorem degree_eq_visits (hp : IsEulerianCircuit G x m p) (v : V) :
    G.degree v = 2 * #((Finset.range m).filter fun t => p t = v) := by
  have hmem : ∀ e : Sym2 V, e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := fun e => by
    rw [mem_incidenceFinset]
    exact Iff.rfl
  rw [← card_incidenceFinset_eq_degree]
  have hbij : #((Finset.range m).filter fun t => v ∈ s(p t, p (t + 1))) =
      #(G.incidenceFinset v) := by
    refine Finset.card_bij (fun t _ => s(p t, p (t + 1))) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [hmem, SimpleGraph.mem_edgeSet]
      exact ⟨hp.adj t ht.1, ht.2⟩
    · intro t₁ h₁ t₂ h₂ h
      rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂
      exact hp.inj t₁ h₁.1 t₂ h₂.1 h
    · intro e he
      rw [hmem] at he
      obtain ⟨t, ht, rfl⟩ := hp.surj e he.1
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, he.2⟩, rfl⟩
  have hsplit : ((Finset.range m).filter fun t => v ∈ s(p t, p (t + 1))) =
      ((Finset.range m).filter fun t => p t = v) ∪
        ((Finset.range m).filter fun t => p (t + 1) = v) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
    constructor
    · rintro ⟨ht, h | h⟩
      · exact Or.inl ⟨ht, h.symm⟩
      · exact Or.inr ⟨ht, h.symm⟩
    · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
      · exact ⟨ht, Or.inl h.symm⟩
      · exact ⟨ht, Or.inr h.symm⟩
  have hdisj : Disjoint ((Finset.range m).filter fun t => p t = v)
      ((Finset.range m).filter fun t => p (t + 1) = v) := by
    rw [Finset.disjoint_filter]
    intro t ht h1 h2
    exact (hp.adj t (Finset.mem_range.1 ht)).ne (h1.trans h2.symm)
  rw [← hbij, hsplit, Finset.card_union_of_disjoint hdisj, card_arrivals_eq hp]
  omega

/-- In a 4-regular graph an Eulerian circuit departs from every vertex exactly twice. -/
theorem visits_eq_two (hp : IsEulerianCircuit G x m p) (hreg : ∀ v, G.degree v = 4) (v : V) :
    #((Finset.range m).filter fun t => p t = v) = 2 := by
  have h := degree_eq_visits hp v
  rw [hreg] at h
  omega

/-- In a 4-regular graph an Eulerian circuit spends `2|S|` of its departure times in `S`. -/
theorem card_times (hp : IsEulerianCircuit G x m p) (hreg : ∀ v, G.degree v = 4)
    (S : V → Prop) [DecidablePred S] :
    #((Finset.range m).filter fun t => S (p t)) = 2 * #(Finset.univ.filter S) := by
  have hfib : ∀ v ∈ Finset.univ.filter S,
      #(((Finset.range m).filter fun t => S (p t)).filter fun t => p t = v) = 2 := by
    intro v hv
    rw [Finset.filter_filter, ← visits_eq_two hp hreg v]
    congr 1
    refine Finset.filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h]
    exact (Finset.mem_filter.1 hv).2
  rw [Finset.card_eq_sum_card_fiberwise (f := p) (s := (Finset.range m).filter fun t => S (p t))
      (t := Finset.univ.filter S)
      (fun t ht => by
        rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, ht.2⟩),
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- An Eulerian circuit of a 4-regular graph has `2|V|` steps. -/
theorem IsEulerianCircuit.length_eq (hp : IsEulerianCircuit G x m p)
    (hreg : ∀ v, G.degree v = 4) : m = 2 * Fintype.card V := by
  have h := card_times hp hreg (fun _ => True)
  simp only [Finset.filter_true, Finset.card_range, Finset.card_univ] at h
  exact h

end Counting

/-! ### Two-edge cuts -/

/-- **Two-edge cut lemma.** Let `G` be 4-regular on `Fin n` and let `S` be a set of labels whose
boundary edges are among `{i₁, o₁}` and `{i₂, o₂}` (inside endpoint first). An Eulerian circuit
starting outside `S` is in `S` exactly at the times `a < t ≤ c`, where `c - a = 2|S|`; it enters
through one boundary edge at step `a` and leaves through the other at step `c`. -/
theorem two_edge_cut_contiguous {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x : Fin n} {m : ℕ} {p : ℕ → Fin n} (hp : IsEulerianCircuit G x m p)
    (hreg : ∀ v, G.degree v = 4) (S : ℕ → Prop) [DecidablePred S] (hx : ¬S x.val)
    (i₁ o₁ i₂ o₂ : ℕ)
    (hcut : ∀ u v : Fin n, S u.val → ¬S v.val → G.Adj u v →
      (u.val = i₁ ∧ v.val = o₁) ∨ (u.val = i₂ ∧ v.val = o₂))
    (hne : ∃ v : Fin n, S v.val) (N : ℕ)
    (hN : #(Finset.univ.filter fun v : Fin n => S v.val) = N) :
    ∃ a c, c < m ∧ c = a + 2 * N ∧ (∀ t ≤ m, S (p t).val ↔ a < t ∧ t ≤ c) ∧
      (((p (a + 1)).val = i₁ ∧ (p a).val = o₁ ∧ (p c).val = i₂ ∧ (p (c + 1)).val = o₂) ∨
        ((p (a + 1)).val = i₂ ∧ (p a).val = o₂ ∧ (p c).val = i₁ ∧ (p (c + 1)).val = o₁)) := by
  have h0 : ¬S (p 0).val := by rw [hp.start]; exact hx
  have hmS : ¬S (p m).val := by rw [hp.finish]; exact hx
  have same : ∀ s < m, ∀ t < m, (p s).val = (p t).val → (p (s + 1)).val = (p (t + 1)).val →
      s = t := fun s hs t ht h1 h2 => hp.inj s hs t ht (by rw [Fin.ext h1, Fin.ext h2])
  have same' : ∀ s < m, ∀ t < m, (p s).val = (p (t + 1)).val → (p (s + 1)).val = (p t).val →
      s = t := fun s hs t ht h1 h2 =>
    hp.inj s hs t ht (by rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap])
  obtain ⟨v, hv⟩ := hne
  obtain ⟨t0, ht0, hpt0⟩ : ∃ t0 < m, p t0 = v := by
    have h2 := visits_eq_two hp hreg v
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < #((Finset.range m).filter fun t => p t = v))
    rw [Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨t, ht.1, ht.2⟩
  have ht0pos : t0 ≠ 0 := by
    rintro rfl
    exact h0 (hpt0 ▸ hv)
  have hexA : ∃ a, S (p (a + 1)).val :=
    ⟨t0 - 1, by rw [Nat.sub_add_cancel (by omega), hpt0]; exact hv⟩
  obtain ⟨a, haS, haMin⟩ : ∃ a, S (p (a + 1)).val ∧ ∀ t < a, ¬S (p (t + 1)).val :=
    ⟨Nat.find hexA, Nat.find_spec hexA, fun t ht => Nat.find_min hexA ht⟩
  have haLe : a + 1 ≤ t0 := by
    by_contra h
    exact haMin (t0 - 1) (by omega) (by rw [Nat.sub_add_cancel (by omega), hpt0]; exact hv)
  have before : ∀ t ≤ a, ¬S (p t).val := by
    intro t ht
    cases t with
    | zero => exact h0
    | succ t => exact haMin t (by omega)
  have hexC : ∃ c, a < c ∧ ¬S (p (c + 1)).val :=
    ⟨m - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hmS⟩
  obtain ⟨c, ⟨hac, hcS⟩, hcMin⟩ :
      ∃ c, (a < c ∧ ¬S (p (c + 1)).val) ∧ ∀ t < c, ¬(a < t ∧ ¬S (p (t + 1)).val) :=
    ⟨Nat.find hexC, Nat.find_spec hexC, fun t ht => Nat.find_min hexC ht⟩
  have hcm : c < m := by
    by_contra h
    exact hcMin (m - 1) (by omega) ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hmS⟩
  have during : ∀ t, a < t → t ≤ c → S (p t).val := by
    intro t h1 h2
    by_cases ht : t = a + 1
    · rw [ht]; exact haS
    · by_contra hS
      exact hcMin (t - 1) (by omega) ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hS⟩
  have hcS' : S (p c).val := during c hac le_rfl
  have crossA := hcut _ _ haS (before a le_rfl) (hp.adj a (by omega)).symm
  have crossC := hcut _ _ hcS' hcS (hp.adj c hcm)
  have after : ∀ t, c < t → t ≤ m → ¬S (p t).val := by
    intro t h1 h2 hS
    by_cases ht : t = c + 1
    · subst ht; exact hcS hS
    have hexE : ∃ e, c < e ∧ S (p (e + 1)).val :=
      ⟨t - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hS⟩
    obtain ⟨e, ⟨hce, heS⟩, heMin⟩ :
        ∃ e, (c < e ∧ S (p (e + 1)).val) ∧ ∀ s < e, ¬(c < s ∧ S (p (s + 1)).val) :=
      ⟨Nat.find hexE, Nat.find_spec hexE, fun s hs => Nat.find_min hexE hs⟩
    have hem : e < m := by
      by_contra h
      exact heMin (t - 1) (by omega) ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hS⟩
    have heOut : ¬S (p e).val := by
      by_cases he1 : e = c + 1
      · rw [he1]; exact hcS
      · intro hh
        exact heMin (e - 1) (by omega) ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hh⟩
    have crossE := hcut _ _ heS heOut (hp.adj e hem).symm
    rcases crossA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases crossC with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      rcases crossE with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      first
        | exact absurd (same a (by omega) e hem (by omega) (by omega)) (by omega)
        | exact absurd (same' a (by omega) c hcm (by omega) (by omega)) (by omega)
        | exact absurd (same' c hcm e hem (by omega) (by omega)) (by omega)
  have charac : ∀ t ≤ m, S (p t).val ↔ a < t ∧ t ≤ c := by
    intro t ht
    constructor
    · intro hS
      by_contra hcon
      rcases Nat.lt_or_ge a t with h | h
      · exact after t (by omega) ht hS
      · exact before t h hS
    · rintro ⟨h1, h2⟩
      exact during t h1 h2
  have hcount : #((Finset.range m).filter fun t => S (p t).val) = c - a := by
    have h : ((Finset.range m).filter fun t => S (p t).val) = Finset.Ioc a c := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact (charac t h1.le).1 h2
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, (charac t (by omega)).2 ⟨h1, h2⟩⟩
    rw [h, Nat.card_Ioc]
  have htimes : #((Finset.range m).filter fun t => S (p t).val) =
      2 * #(Finset.univ.filter fun v : Fin n => S v.val) :=
    card_times hp hreg (fun v : Fin n => S v.val)
  rw [hN] at htimes
  refine ⟨a, c, hcm, by omega, charac, ?_⟩
  rcases crossA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases crossC with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact absurd (same' a (by omega) c hcm (by omega) (by omega)) (by omega)
  · exact Or.inl ⟨a1, a2, c1, c2⟩
  · exact Or.inr ⟨a1, a2, c1, c2⟩
  · exact absurd (same' a (by omega) c hcm (by omega) (by omega)) (by omega)

theorem card_interval {n : ℕ} (lo hi : ℕ) (hhi : hi ≤ n) :
    #(Finset.univ.filter fun v : Fin n => lo ≤ v.val ∧ v.val < hi) = hi - lo := by
  rw [← Nat.card_Ico lo hi]
  refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact Finset.mem_Ico.2 hv.2
  · intro v₁ _ v₂ _ h
    exact Fin.ext h
  · intro k hk
    rw [Finset.mem_Ico] at hk
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩

theorem card_interval_compl {n : ℕ} (lo hi : ℕ) (hhi : hi ≤ n) :
    #(Finset.univ.filter fun v : Fin n => ¬(lo ≤ v.val ∧ v.val < hi)) = n - (hi - lo) := by
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.card_univ, Fintype.card_fin, card_interval lo hi hhi]

/-! ### Graphs with a Hamiltonian cycle `0, 1, …, n - 1, 0` have no cut vertex -/

/-- The label `k + 1` steps after `v` along the cycle `0, 1, …, n - 1, 0`. -/
def cyc (n v k : ℕ) : ℕ := if v + 1 + k < n then v + 1 + k else v + 1 + k - n

theorem hasNoCutVertex_of_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hsucc : ∀ u w : Fin n, (w.val = u.val + 1 ∨ (u.val = n - 1 ∧ w.val = 0)) → G.Adj u w) :
    HasNoCutVertex G := by
  refine ⟨?_, fun v => ?_⟩
  · have key : ∀ k (hk : k < n), G.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (hsucc ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Or.inl rfl)).reachable
    rw [connected_iff_exists_forall_reachable]
    exact ⟨⟨0, by omega⟩, fun w => key w.val w.isLt⟩
  · have hv := v.isLt
    have hlt : ∀ k, k + 2 ≤ n → cyc n v.val k < n := fun k hk => by
      unfold cyc
      split_ifs <;> omega
    have hne : ∀ k (hk : k + 2 ≤ n), (⟨cyc n v.val k, hlt k hk⟩ : Fin n) ∈ {w : Fin n | w ≠ v} :=
      fun k hk h => by
        have h' := congrArg Fin.val h
        dsimp only at h'
        unfold cyc at h'
        split_ifs at h' <;> omega
    have hreach : ∀ k (hk : k + 2 ≤ n), (G.induce {w : Fin n | w ≠ v}).Reachable
        ⟨⟨cyc n v.val 0, hlt 0 (by omega)⟩, hne 0 (by omega)⟩
        ⟨⟨cyc n v.val k, hlt k hk⟩, hne k hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (Adj.reachable ?_)
        rw [induce_adj]
        apply hsucc
        show cyc n v.val (k + 1) = cyc n v.val k + 1 ∨
          (cyc n v.val k = n - 1 ∧ cyc n v.val (k + 1) = 0)
        unfold cyc
        split_ifs <;> omega
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨⟨cyc n v.val 0, hlt 0 (by omega)⟩, hne 0 (by omega)⟩, ?_⟩
    rintro ⟨w, hw⟩
    have hw' : w.val ≠ v.val := fun h => hw (Fin.ext h)
    have hwlt := w.isLt
    obtain ⟨k, hkdef⟩ : ∃ k, k = if v.val < w.val then w.val - v.val - 1
        else w.val + n - v.val - 1 := ⟨_, rfl⟩
    have hk2 : k + 2 ≤ n := by split_ifs at hkdef <;> omega
    have hcyc : w.val = cyc n v.val k := by
      unfold cyc
      split_ifs at hkdef ⊢ <;> omega
    have e : (⟨w, hw⟩ : ↥{w : Fin n | w ≠ v}) = ⟨⟨cyc n v.val k, hlt k hk2⟩, hne k hk2⟩ :=
      Subtype.ext (Fin.ext hcyc)
    rw [e]
    exact hreach k hk2

/-! ### The graph `K₅ − e` -/

/-- `K₅ − e` on `Fin 5`, with attachments `α = 0`, `ω = 4` and missing edge `{0, 4}`. -/
def K5e : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬(i.val = 0 ∧ j.val = 4) ∧ ¬(i.val = 4 ∧ j.val = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem k5e_adj_iff {i j : Fin 5} :
    K5e.Adj i j ↔ i.val ≠ j.val ∧ ¬(i.val = 0 ∧ j.val = 4) ∧ ¬(i.val = 4 ∧ j.val = 0) := by
  show (i ≠ j ∧ _) ↔ _
  rw [Fin.ne_iff_vne]

/-- **Rigidity of `K₅ − e`.** If two walkers inside `K₅ − e` are at distinct non-adjacent
vertices, then after one more step inside the block they are equal or adjacent: the only
non-adjacent pair is `{α, ω}`, whose neighbours in the block are the three full vertices. -/
theorem k5_minus_e_no_consec_avoid (i i' j j' : Fin 5) (_hi : K5e.Adj i i') (hj : K5e.Adj j j')
    (hij : i ≠ j) (hn : ¬K5e.Adj i j) : i' = j' ∨ K5e.Adj i' j' := by
  rw [k5e_adj_iff] at hj hn ⊢
  rw [Fin.ext_iff]
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have := i.isLt
  have := i'.isLt
  have := j.isLt
  have := j'.isLt
  omega

/-! ### The ring graph -/

/-- Directed edge relation of the ring on labels. `K` labels form the `K₅ − e` blocks and
`K, …, K + r - 1` form `F_r`. The disjuncts are: the Hamiltonian path, the closing edge
`{0, K + r - 1}`, the chords of offsets 2 and 3 inside a `K₅ − e` block, and the remaining
chords of `F_r`. -/
def RStep (K r u v : ℕ) : Prop :=
  (v = u + 1 ∧ v < K + r) ∨ (u = 0 ∧ v = K + r - 1 ∧ 0 < v) ∨
    (v < K ∧ v = u + 2 ∧ u % 5 ≤ 2) ∨ (v < K ∧ v = u + 3 ∧ u % 5 ≤ 1) ∨
    (K + 1 ≤ u ∧ u + 4 ≤ K + r ∧ v = u + 2) ∨ (5 ≤ r ∧ u = K ∧ v = K + r - 2) ∨
    (5 ≤ r ∧ u = K ∧ v = K + r - 3) ∨ (5 ≤ r ∧ u = K + 1 ∧ v = K + r - 1) ∨
    (5 ≤ r ∧ u = K + 2 ∧ v = K + r - 1)

instance (K r u v : ℕ) : Decidable (RStep K r u v) := by
  unfold RStep
  infer_instance

/-- The ring of `K / 5` blocks `K₅ − e` followed by `F_r`, on `Fin (K + r)`. -/
def ringGraphK (K r : ℕ) : SimpleGraph (Fin (K + r)) where
  Adj x y := RStep K r x.val y.val ∨ RStep K r y.val x.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by unfold RStep at h; omega⟩

instance (K r : ℕ) : DecidableRel (ringGraphK K r).Adj := fun x y =>
  inferInstanceAs (Decidable (RStep K r x.val y.val ∨ RStep K r y.val x.val))

/-- `ring(B₀, K^b, C, F_r, K^d)`, of order `10 + 5(b + d) + r`. Block `j ≤ d - 1` is the `j`-th
copy in `K^d`, block `d` is `B₀`, blocks `d + 1, …, d + b` form `K^b`, block `d + b + 1` is `C`,
and `F_r` comes last. -/
abbrev ringGraph (b d r : ℕ) : SimpleGraph (Fin (10 + 5 * (b + d) + r)) :=
  ringGraphK (10 + 5 * (b + d)) r

theorem ringGraphK_adj {K r : ℕ} {x y : Fin (K + r)} :
    (ringGraphK K r).Adj x y ↔ RStep K r x.val y.val ∨ RStep K r y.val x.val := Iff.rfl

/-- Pick a true directed disjunct of an unfolded `RStep`. -/
syntax "edenc_pick" : tactic
macro_rules
  | `(tactic| edenc_pick) => `(tactic| first | (left; omega) | (right; edenc_pick) | omega)

/-- Prove an unfolded adjacency `RStep K r u v ∨ RStep K r v u`. -/
macro "edenc_adj" : tactic => `(tactic| first | (left; edenc_pick) | (right; edenc_pick))

/-- Prove `∀ w, Adj v w ↔ w ∈ {a, b, c, e}` for the ring graph. -/
macro "edenc_nbr" : tactic =>
  `(tactic| (intro w; rw [ringGraphK_adj]; unfold RStep; refine ⟨fun h => ?_, fun h => ?_⟩;
              omega; rcases h with h | h | h | h <;> edenc_adj))

theorem degree_eq_four_of {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (u : Fin n)
    (a b c e : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e)
    (h : ∀ w : Fin n, G.Adj u w ↔ (w.val = a ∨ w.val = b ∨ w.val = c ∨ w.val = e)) :
    G.degree u = 4 := by
  rw [← card_neighborFinset_eq_degree]
  have hN : G.neighborFinset u = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨e, he⟩} := by
    ext w
    rw [mem_neighborFinset, h]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have h1 : (⟨a, ha⟩ : Fin n) ∉ ({⟨b, hb⟩, ⟨c, hc⟩, ⟨e, he⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    omega
  have h2 : (⟨b, hb⟩ : Fin n) ∉ ({⟨c, hc⟩, ⟨e, he⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    omega
  have h3 : (⟨c, hc⟩ : Fin n) ≠ ⟨e, he⟩ := by
    simp only [ne_eq, Fin.mk.injEq]
    omega
  have h4 := Finset.card_pair_eq_two_iff.2 h3
  rw [hN, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  omega

theorem degree_zero {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h0 : v.val = 0) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v 1 2 3 (K + r - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_mod01 {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_hvK : v.val < K) (_h0 : v.val ≠ 0) (_h : v.val % 5 ≤ 1) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (v.val - 1) (v.val + 1) (v.val + 2) (v.val + 3) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_mod2 {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_hvK : v.val < K) (_h : v.val % 5 = 2) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (v.val - 2) (v.val - 1) (v.val + 1) (v.val + 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_mod34 {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_hvK : v.val < K) (_h : 3 ≤ v.val % 5) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (v.val - 3) (v.val - 2) (v.val - 1) (v.val + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_fA {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h : v.val = K) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (K - 1) (K + 1) (K + r - 2) (K + r - 3) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_fB {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h : v.val = K + 1) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v K (K + 2) (K + 3) (K + r - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_fOmega {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (hr : 5 ≤ r)
    (v : Fin (K + r)) (h : v.val = K + r - 1) :
    (ringGraphK K r).degree v = 4 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 5 := ⟨r - 5, by omega⟩
  have e1 : K + (t + 5) - 1 = K + t + 4 := by omega
  have e2 : K + (t + 5) - 2 = K + t + 3 := by omega
  have e3 : K + (t + 5) - 3 = K + t + 2 := by omega
  rw [e1] at h
  refine degree_eq_four_of v (K + t + 3) (K + 1) (K + 2) 0 (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_
  intro w
  rw [ringGraphK_adj]
  unfold RStep
  rw [e1, e2, e3]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rcases hw with hw | hw <;> rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw <;> omega
  · rcases hw with hw | hw | hw | hw <;> edenc_adj

theorem degree_fMid {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h3 : K + 3 ≤ v.val) (_h4 : v.val + 4 ≤ K + r) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (v.val - 2) (v.val - 1) (v.val + 1) (v.val + 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_fEnd {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h3 : K + 3 ≤ v.val) (_h4 : K + r < v.val + 4) (_h2 : v.val ≤ K + r - 2) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (v.val - 2) (v.val - 1) (v.val + 1) K (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_fTwo {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h : v.val = K + 2) (_h4 : v.val + 4 ≤ K + r) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (K + 1) (K + 3) (K + r - 1) (K + 4) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem degree_fTwo5 {K r : ℕ} (_hK : K % 5 = 0) (_hK10 : 10 ≤ K) (_hr : 5 ≤ r)
    (v : Fin (K + r)) (_h : v.val = K + 2) (_h4 : K + r < v.val + 4) :
    (ringGraphK K r).degree v = 4 := by
  refine degree_eq_four_of v (K + 1) (K + 3) (K + 4) K (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  edenc_nbr

theorem ringGraphK_degree {K r : ℕ} (hK : K % 5 = 0) (hK10 : 10 ≤ K) (hr : 5 ≤ r)
    (v : Fin (K + r)) : (ringGraphK K r).degree v = 4 := by
  have hv := v.isLt
  rcases Nat.lt_or_ge v.val K with hvK | hvK
  · by_cases h0 : v.val = 0
    · exact degree_zero hK hK10 hr v h0
    · rcases (by omega : v.val % 5 ≤ 1 ∨ v.val % 5 = 2 ∨ 3 ≤ v.val % 5) with h | h | h
      · exact degree_mod01 hK hK10 hr v hvK h0 h
      · exact degree_mod2 hK hK10 hr v hvK h
      · exact degree_mod34 hK hK10 hr v hvK h
  · rcases (by omega : v.val = K ∨ v.val = K + 1 ∨ v.val = K + r - 1 ∨
        (K + 2 ≤ v.val ∧ v.val ≤ K + r - 2)) with h | h | h | ⟨h1, h2⟩
    · exact degree_fA hK hK10 hr v h
    · exact degree_fB hK hK10 hr v h
    · exact degree_fOmega hK hK10 hr v h
    · by_cases h3 : K + 3 ≤ v.val <;> by_cases h4 : v.val + 4 ≤ K + r
      · exact degree_fMid hK hK10 hr v h3 h4
      · exact degree_fEnd hK hK10 hr v h3 (by omega) h2
      · exact degree_fTwo hK hK10 hr v (by omega) h4
      · exact degree_fTwo5 hK hK10 hr v (by omega) (by omega)

theorem ringGraphK_noCutVertex {K r : ℕ} (hK10 : 10 ≤ K) : HasNoCutVertex (ringGraphK K r) :=
  hasNoCutVertex_of_cycle _ (by omega) fun u w h => by
    rw [ringGraphK_adj]
    unfold RStep
    have hu := u.isLt
    have hw := w.isLt
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨h, hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, by omega⟩))

/-! ### Local structure used by the obstruction -/

section Local

variable {K r : ℕ}

/-- Edges leaving a block-aligned interval `[lo, hi)` of `K₅ − e` labels are the two ring edges
at its ends; `Pl` is the label before `lo` on the ring. -/
theorem interval_boundary {lo hi Pl : ℕ} (hK5 : K % 5 = 0) (hr : 5 ≤ r) (hlo : lo % 5 = 0)
    (hhi : hi % 5 = 0) (hlohi : lo < hi) (hhiK : hi ≤ K)
    (hPl : (lo = 0 ∧ Pl = K + r - 1) ∨ (0 < lo ∧ Pl = lo - 1)) (u w : Fin (K + r))
    (hu : lo ≤ u.val ∧ u.val < hi) (hw : ¬(lo ≤ w.val ∧ w.val < hi))
    (h : (ringGraphK K r).Adj u w) :
    (u.val = lo ∧ w.val = Pl) ∨ (u.val = hi - 1 ∧ w.val = hi) := by
  rw [ringGraphK_adj] at h
  unfold RStep at h
  omega

theorem compl_boundary {lo hi Pl : ℕ} (hK5 : K % 5 = 0) (hr : 5 ≤ r) (hlo : lo % 5 = 0)
    (hhi : hi % 5 = 0) (hlohi : lo < hi) (hhiK : hi ≤ K)
    (hPl : (lo = 0 ∧ Pl = K + r - 1) ∨ (0 < lo ∧ Pl = lo - 1)) (u w : Fin (K + r))
    (hu : ¬(lo ≤ u.val ∧ u.val < hi)) (hw : lo ≤ w.val ∧ w.val < hi)
    (h : (ringGraphK K r).Adj u w) :
    (u.val = Pl ∧ w.val = lo) ∨ (u.val = hi ∧ w.val = hi - 1) := by
  have := interval_boundary hK5 hr hlo hhi hlohi hhiK hPl w u hw hu h.symm
  omega

/-- Two-edge cut lemma for the complement of a block-aligned interval of `K₅ − e` labels. -/
theorem cut_compl {lo hi Pl m : ℕ} {x : Fin (K + r)} {p : ℕ → Fin (K + r)}
    (hK5 : K % 5 = 0) (hK10 : 10 ≤ K) (hr : 5 ≤ r) (hlo : lo % 5 = 0) (hhi : hi % 5 = 0)
    (hlohi : lo < hi) (hhiK : hi ≤ K) (hPl : (lo = 0 ∧ Pl = K + r - 1) ∨ (0 < lo ∧ Pl = lo - 1))
    (hp : IsEulerianCircuit (ringGraphK K r) x m p) (hx : lo ≤ x.val ∧ x.val < hi) :
    ∃ a c, c < m ∧ c = a + 2 * (K + r - (hi - lo)) ∧
      (∀ t ≤ m, ¬(lo ≤ (p t).val ∧ (p t).val < hi) ↔ a < t ∧ t ≤ c) ∧
      (((p (a + 1)).val = Pl ∧ (p a).val = lo ∧ (p c).val = hi ∧ (p (c + 1)).val = hi - 1) ∨
        ((p (a + 1)).val = hi ∧ (p a).val = hi - 1 ∧ (p c).val = Pl ∧ (p (c + 1)).val = lo)) :=
  two_edge_cut_contiguous hp (ringGraphK_degree hK5 hK10 hr) (fun u => ¬(lo ≤ u ∧ u < hi))
    (fun h => h hx) Pl lo hi (hi - 1)
    (fun u w hu hw h => compl_boundary hK5 hr hlo hhi hlohi hhiK hPl u w hu (not_not.1 hw) h)
    ⟨⟨K, by omega⟩, fun h => absurd h.2 (show ¬(K < hi) by omega)⟩ (K + r - (hi - lo))
    (card_interval_compl lo hi (by omega))

/-- Two-edge cut lemma for a block-aligned interval of `K₅ − e` labels not containing `0`. -/
theorem cut_interval {lo hi m : ℕ} {x : Fin (K + r)} {p : ℕ → Fin (K + r)}
    (hK5 : K % 5 = 0) (hK10 : 10 ≤ K) (hr : 5 ≤ r) (hlo : lo % 5 = 0) (hhi : hi % 5 = 0)
    (hlo0 : 0 < lo) (hlohi : lo < hi) (hhiK : hi ≤ K)
    (hp : IsEulerianCircuit (ringGraphK K r) x m p) (hx : ¬(lo ≤ x.val ∧ x.val < hi)) :
    ∃ a c, c < m ∧ c = a + 2 * (hi - lo) ∧
      (∀ t ≤ m, (lo ≤ (p t).val ∧ (p t).val < hi) ↔ a < t ∧ t ≤ c) ∧
      (((p (a + 1)).val = lo ∧ (p a).val = lo - 1 ∧ (p c).val = hi - 1 ∧ (p (c + 1)).val = hi) ∨
        ((p (a + 1)).val = hi - 1 ∧ (p a).val = hi ∧ (p c).val = lo ∧
          (p (c + 1)).val = lo - 1)) :=
  two_edge_cut_contiguous hp (ringGraphK_degree hK5 hK10 hr) (fun u => lo ≤ u ∧ u < hi) hx
    lo (lo - 1) (hi - 1) hi
    (fun u w hu hw h =>
      interval_boundary (Pl := lo - 1) hK5 hr hlo hhi hlohi hhiK (Or.inr ⟨hlo0, rfl⟩) u w hu hw h)
    ⟨⟨lo, by omega⟩, ⟨le_refl _, hlohi⟩⟩ (hi - lo) (card_interval lo hi (by omega))

/-- The neighbours of `s = α(B₀) = 5d` are the three full vertices of `B₀` and `P`, the ring
neighbour `ω` of the previous block. -/
theorem nbr_s {d P : ℕ} (hdK : 5 * d + 5 ≤ K)
    (hP : (d = 0 ∧ P = K + r - 1) ∨ (0 < d ∧ P = 5 * d - 1)) (s w : Fin (K + r))
    (hs : s.val = 5 * d) (h : (ringGraphK K r).Adj s w) :
    (5 * d + 1 ≤ w.val ∧ w.val ≤ 5 * d + 3) ∨ w.val = P := by
  rw [ringGraphK_adj] at h
  unfold RStep at h
  omega

/-- The full vertices of `B₀` are pairwise adjacent. -/
theorem full_adj {d : ℕ} (hdK : 5 * d + 5 ≤ K) (u w : Fin (K + r))
    (hu : 5 * d + 1 ≤ u.val ∧ u.val ≤ 5 * d + 3) (hw : 5 * d + 1 ≤ w.val ∧ w.val ≤ 5 * d + 3)
    (huw : u ≠ w) : (ringGraphK K r).Adj u w := by
  have huw' : u.val ≠ w.val := fun h => huw (Fin.ext h)
  rw [ringGraphK_adj]
  unfold RStep
  rcases (by omega : w.val = u.val + 1 ∨ w.val = u.val + 2 ∨ u.val = w.val + 1 ∨
      u.val = w.val + 2) with h | h | h | h <;> edenc_adj

/-- A neighbour of `s` inside `B₀` is a full vertex. -/
theorem B0_inner {d P : ℕ} (hdK : 5 * d + 10 ≤ K)
    (hP : (d = 0 ∧ P = K + r - 1) ∨ (0 < d ∧ P = 5 * d - 1)) (u s : Fin (K + r))
    (hs : s.val = 5 * d) (hu : 5 * d ≤ u.val ∧ u.val < 5 * d + 5)
    (h : (ringGraphK K r).Adj u s) : 5 * d + 1 ≤ u.val ∧ u.val ≤ 5 * d + 3 := by
  have := nbr_s (by omega) hP s u hs h.symm
  omega

/-- Inside the block `C = [K - 5, K)` the ring graph is `K₅ − e`. -/
theorem adj_C_iff (hK5 : K % 5 = 0) (hK10 : 10 ≤ K) (u w : Fin (K + r))
    (hu : K - 5 ≤ u.val ∧ u.val < K) (hw : K - 5 ≤ w.val ∧ w.val < K) :
    (ringGraphK K r).Adj u w ↔
      K5e.Adj ⟨u.val - (K - 5), by omega⟩ ⟨w.val - (K - 5), by omega⟩ := by
  rw [ringGraphK_adj, k5e_adj_iff]
  unfold RStep
  dsimp only
  constructor
  · intro h
    omega
  · intro h
    rcases (by omega : w.val = u.val + 1 ∨ w.val = u.val + 2 ∨ w.val = u.val + 3 ∨
        u.val = w.val + 1 ∨ u.val = w.val + 2 ∨ u.val = w.val + 3) with
      h' | h' | h' | h' | h' | h' <;> edenc_adj

/-- Two walkers that are inside `C` at two consecutive times and apart at the first time are
equal or adjacent at the second time. -/
theorem block_C_rigid (hK5 : K % 5 = 0) (hK10 : 10 ≤ K) (u u' w w' : Fin (K + r))
    (hu : K - 5 ≤ u.val ∧ u.val < K) (hu' : K - 5 ≤ u'.val ∧ u'.val < K)
    (hw : K - 5 ≤ w.val ∧ w.val < K) (hw' : K - 5 ≤ w'.val ∧ w'.val < K)
    (huu' : (ringGraphK K r).Adj u u') (hww' : (ringGraphK K r).Adj w w') (hne : u ≠ w)
    (hnadj : ¬(ringGraphK K r).Adj u w) : u' = w' ∨ (ringGraphK K r).Adj u' w' := by
  rw [adj_C_iff hK5 hK10 u u' hu hu'] at huu'
  rw [adj_C_iff hK5 hK10 w w' hw hw'] at hww'
  rw [adj_C_iff hK5 hK10 u w hu hw] at hnadj
  rw [adj_C_iff hK5 hK10 u' w' hu' hw']
  have hne' : (⟨u.val - (K - 5), by omega⟩ : Fin 5) ≠ ⟨w.val - (K - 5), by omega⟩ := by
    intro h
    apply hne
    apply Fin.ext
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega
  rcases k5_minus_e_no_consec_avoid _ _ _ _ huu' hww' hne' hnadj with h | h
  · left
    apply Fin.ext
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega
  · exact Or.inr h

end Local

/-! ### The obstruction at `s = α(B₀)` -/

/-- One circuit `q` leaves `s` towards the previous block. Then the two walkers meet inside `C`
or at an attachment of `C`. -/
theorem zw_contra {K b d r P m : ℕ} (hK : K = 10 + 5 * (b + d)) (hr5 : 5 ≤ r) (hr9 : r ≤ 9)
    (hb : b = d ∨ b = d + 1) (hP : (d = 0 ∧ P = K + r - 1) ∨ (0 < d ∧ P = 5 * d - 1))
    {s : Fin (K + r)} (hs : s.val = 5 * d) (hm : m = 2 * (K + r)) {p q : ℕ → Fin (K + r)}
    (hp : IsEulerianCircuit (ringGraphK K r) s m p)
    (hq : IsEulerianCircuit (ringGraphK K r) s m q) (hav : AreAvoiding (ringGraphK K r) m p q)
    (hq1 : (q 1).val = P) : False := by
  have hK5 : K % 5 = 0 := by omega
  have hK10 : 10 ≤ K := by omega
  have hdK : 5 * d + 5 ≤ K := by omega
  have hP0 : (5 * d = 0 ∧ P = K + r - 1) ∨ (0 < 5 * d ∧ P = 5 * d - 1) := by omega
  have hspm : (p m).val = 5 * d := by rw [hp.finish]; exact hs
  have hsq0 : (q 0).val = 5 * d := by rw [hq.start]; exact hs
  have hpm1 : (ringGraphK K r).Adj (p (m - 1)) s := by
    have h := hp.adj (m - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), hp.finish] at h
  have hqm1 : (ringGraphK K r).Adj (q (m - 1)) s := by
    have h := hq.adj (m - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), hq.finish] at h
  -- `q` is outside `B₀` exactly at the times `1, …, m - 10`.
  obtain ⟨aZ, cZ, -, hcZ, chZ, -⟩ := cut_compl (lo := 5 * d) (hi := 5 * d + 5) (Pl := P) hK5
    hK10 hr5 (by omega) (by omega) (by omega) (by omega) hP0 hq (by omega)
  have hZ1 := chZ 1 (by omega)
  have hZm1 := chZ (m - 1) (by omega)
  have hqin : 5 * d ≤ (q (m - 1)).val ∧ (q (m - 1)).val < 5 * d + 5 := by omega
  clear hZ1 hZm1 chZ hcZ
  have hqfull := B0_inner (by omega) hP (q (m - 1)) s hs hqin hqm1
  -- `p` also ends inside `B₀` unless its last step comes from `P`.
  obtain ⟨aW, cW, hcWm, hcW, chW, crW⟩ := cut_compl (lo := 5 * d) (hi := 5 * d + 5) (Pl := P)
    hK5 hK10 hr5 (by omega) (by omega) (by omega) (by omega) hP0 hp (by omega)
  have hcW1 : cW = m - 1 := by
    by_contra hne
    have hWm1 := chW (m - 1) (by omega)
    have hpin : 5 * d ≤ (p (m - 1)).val ∧ (p (m - 1)).val < 5 * d + 5 := by omega
    have hpfull := B0_inner (by omega) hP (p (m - 1)) s hs hpin hpm1
    obtain ⟨hne1, hnadj1⟩ := hav (m - 1) (by omega) (by omega)
    exact hnadj1 (full_adj hdK _ _ hpfull hqfull hne1)
  have hpP : (p (m - 1)).val = P := by
    have e1 : (p (cW + 1)).val = (p m).val := congrArg Fin.val (congrArg p (by omega))
    have e2 : (p cW).val = (p (m - 1)).val := congrArg Fin.val (congrArg p hcW1)
    omega
  clear chW crW hcW hcWm
  -- `p` enters `C` at time `a' + 1 = 10b + 10` through `α(C) = K - 5`.
  obtain ⟨a', c', hc'm, hc', ch', cr'⟩ := cut_compl (lo := 5 * d) (hi := K - 5) (Pl := P) hK5
    hK10 hr5 (by omega) (by omega) (by omega) (by omega) hP0 hp (by omega)
  have h'm1 := ch' (m - 1) (by omega)
  have hc'1 : c' = m - 1 := by omega
  have ha' : a' = 10 * b + 9 := by omega
  have hx : (p (a' + 1)).val = K - 5 ∧ (p a').val = K - 6 := by
    have e1 : (p (c' + 1)).val = (p m).val := congrArg Fin.val (congrArg p (by omega))
    omega
  clear h'm1 ch' cr' hc' hc'm hc'1
  -- `q` enters `C` at time `cR + 1 = 10d + 2r + 1` through `ω(C) = K - 1`.
  obtain ⟨aR, cR, hcRm, hcR, chR, crR⟩ := cut_compl (lo := 5 * d) (hi := K) (Pl := P) hK5 hK10
    hr5 (by omega) (by omega) (by omega) (by omega) hP0 hq (by omega)
  have hR1 := chR 1 (by omega)
  have haR : aR = 0 := by omega
  have hcR' : cR = 10 * d + 2 * r := by omega
  have hy : (q (cR + 1)).val = K - 1 ∧ (q cR).val = K := by
    have e1 : (q aR).val = (q 0).val := congrArg Fin.val (congrArg q haR)
    omega
  clear hR1 chR crR hcR hcRm
  -- The visits of `p` and `q` to `C` last ten time units each.
  obtain ⟨aC, cC, hcCm, hcC, chC, crC⟩ := cut_interval (lo := K - 5) (hi := K) hK5 hK10 hr5
    (by omega) (by omega) (by omega) (by omega) (by omega) hp (by omega)
  have hpa := chC (a' + 1) (by omega)
  have hpa0 := chC a' (by omega)
  have haC : aC = a' := by omega
  clear hpa hpa0
  subst aC
  have hpC : (p cC).val = K - 1 ∧ cC = a' + 10 := by omega
  clear crC
  obtain ⟨aD, cD, hcDm, hcD, chD, crD⟩ := cut_interval (lo := K - 5) (hi := K) hK5 hK10 hr5
    (by omega) (by omega) (by omega) (by omega) (by omega) hq (by omega)
  have hqa := chD (cR + 1) (by omega)
  have hqa0 := chD cR (by omega)
  have haD : aD = cR := by omega
  clear hqa hqa0
  subst aD
  have hqC : (q cD).val = K - 5 ∧ cD = cR + 10 := by omega
  clear crD
  have hxy : (a' + 1 ≤ cR + 9 ∧ cR + 1 ≤ a' + 9) ∨ cR = a' + 9 ∨ a' = cR + 9 := by omega
  rcases hxy with ⟨h1, h2⟩ | h | h
  · obtain ⟨t, ht1, ht2, ht3, ht4⟩ :
        ∃ t, a' + 1 ≤ t ∧ cR + 1 ≤ t ∧ t + 1 ≤ a' + 10 ∧ t + 1 ≤ cR + 10 := by
      rcases le_total a' cR with h | h
      · exact ⟨cR + 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨a' + 1, by omega, by omega, by omega, by omega⟩
    have p0 := chC t (by omega)
    have p1 := chC (t + 1) (by omega)
    have q0 := chD t (by omega)
    have q1 := chD (t + 1) (by omega)
    obtain ⟨hne0, hnadj0⟩ := hav t (by omega) (by omega)
    obtain ⟨hne1, hnadj1⟩ := hav (t + 1) (by omega) (by omega)
    rcases block_C_rigid hK5 hK10 (p t) (p (t + 1)) (q t) (q (t + 1)) (by omega) (by omega)
        (by omega) (by omega) (hp.adj t (by omega)) (hq.adj t (by omega)) hne0 hnadj0 with h | h
    · exact hne1 h
    · exact hnadj1 h
  · obtain ⟨hne, -⟩ := hav (cR + 1) (by omega) (by omega)
    have e : (p cC).val = (p (cR + 1)).val := congrArg Fin.val (congrArg p (by omega))
    exact hne (Fin.ext (by omega))
  · obtain ⟨hne, -⟩ := hav (a' + 1) (by omega) (by omega)
    have e : (q cD).val = (q (a' + 1)).val := congrArg Fin.val (congrArg q (by omega))
    exact hne (Fin.ext (by omega))

/-- No pair of avoiding Eulerian circuits starts at `s = α(B₀)`. -/
theorem not_hasAvoidingPairAt {K b d r : ℕ} (hK : K = 10 + 5 * (b + d)) (hr5 : 5 ≤ r)
    (hr9 : r ≤ 9) (hb : b = d ∨ b = d + 1) (s : Fin (K + r)) (hs : s.val = 5 * d) :
    ¬HasAvoidingPairAt (ringGraphK K r) s := by
  rintro ⟨m, p, q, hp, hq, hav⟩
  have hK5 : K % 5 = 0 := by omega
  have hK10 : 10 ≤ K := by omega
  have hdK : 5 * d + 5 ≤ K := by omega
  obtain ⟨P, hP⟩ : ∃ P, (d = 0 ∧ P = K + r - 1) ∨ (0 < d ∧ P = 5 * d - 1) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have hm : m = 2 * (K + r) := by
    have h := hp.length_eq (ringGraphK_degree hK5 hK10 hr5)
    rwa [Fintype.card_fin] at h
  have h1p : (ringGraphK K r).Adj s (p 1) := by
    have h := hp.adj 0 (by omega)
    rwa [hp.start] at h
  have h1q : (ringGraphK K r).Adj s (q 1) := by
    have h := hq.adj 0 (by omega)
    rwa [hq.start] at h
  have np := nbr_s hdK hP s (p 1) hs h1p
  have nq := nbr_s hdK hP s (q 1) hs h1q
  obtain ⟨hne1, hnadj1⟩ := hav 1 (by norm_num) (by omega)
  rcases np with np | np <;> rcases nq with nq | nq
  · exact hnadj1 (full_adj hdK _ _ np nq hne1)
  · exact zw_contra hK hr5 hr9 hb hP hs hm hp hq hav nq
  · exact zw_contra hK hr5 hr9 hb hP hs hm hq hp hav.symm np
  · exact hne1 (Fin.ext (by omega))

/-! ### Main results -/

theorem ringGraph_fourRegular {b d r : ℕ} (hr : 5 ≤ r) : IsFourRegular (ringGraph b d r) :=
  (isFourRegular_iff _).2 (ringGraphK_degree (by omega) (by omega) hr)

theorem ringGraph_noCutVertex {b d r : ℕ} : HasNoCutVertex (ringGraph b d r) :=
  ringGraphK_noCutVertex (by omega)

/-- `ring(B₀, K^b, C, F_r, K^d)` has no pair of avoiding Eulerian circuits from `α(B₀)`. -/
theorem ringGraph_not_hasAvoidingPairAt {b d r : ℕ} (hr5 : 5 ≤ r) (hr9 : r ≤ 9)
    (hb : b = d ∨ b = d + 1) : ¬HasAvoidingPairAt (ringGraph b d r) ⟨5 * d, by omega⟩ :=
  not_hasAvoidingPairAt rfl hr5 hr9 hb _ rfl

theorem ringGraph_not_doublyEulerian {b d r : ℕ} (hr5 : 5 ≤ r) (hr9 : r ≤ 9)
    (hb : b = d ∨ b = d + 1) : ¬IsDoublyEulerian (ringGraph b d r) := fun h =>
  ringGraph_not_hasAvoidingPairAt hr5 hr9 hb (h _)

/-- **Problem 6.9 for `n ≥ 15`.** For every `n ≥ 15` there is a simple 4-regular graph of order
`n` without a cut vertex that is not doubly Eulerian. The order `n = 14` is not covered. -/
theorem erskine_problem_6_9_ge_fifteen :
    ∀ n : ℕ, 15 ≤ n → ∃ G : SimpleGraph (Fin n),
      IsFourRegular G ∧ HasNoCutVertex G ∧ ¬IsDoublyEulerian G := by
  intro n hn
  obtain ⟨b, d, r, hr5, hr9, hb, rfl⟩ : ∃ b d r, 5 ≤ r ∧ r ≤ 9 ∧ (b = d ∨ b = d + 1) ∧
      10 + 5 * (b + d) + r = n := by
    rcases (by omega : (n - 15) % 10 < 5 ∨ 5 ≤ (n - 15) % 10) with h | h
    · exact ⟨(n - 15) / 10, (n - 15) / 10, 5 + (n - 15) % 10, by omega, by omega, Or.inl rfl,
        by omega⟩
    · exact ⟨(n - 15) / 10 + 1, (n - 15) / 10, (n - 15) % 10, by omega, by omega, Or.inr rfl,
        by omega⟩
  exact ⟨ringGraph b d r, ringGraph_fourRegular hr5, ringGraph_noCutVertex,
    ringGraph_not_doublyEulerian hr5 hr9 hb⟩

end ErskineDoublyEulerianNoCutVertex
