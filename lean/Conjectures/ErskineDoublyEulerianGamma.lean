import Mathlib

/-!
# Doubly Eulerian graphs `Γ(a, b, c)` (Erskine–Griggs–Lewis–Tuite, Problem 6.8)

G. Erskine, T. S. Griggs, R. Lewis and J. Tuite, *Mutually avoiding Eulerian circuits*,
Ars Math. Contemp. 26 (2026) #P3.09, arXiv:2304.11021. Let `G` be an Eulerian graph with `m`
edges. Two Eulerian circuits `C₁ = u, v₁, …, v_{m-1}, u` and `C₂ = u, w₁, …, w_{m-1}, u` are
*avoiding* if `vᵢ ≠ wᵢ` and `vᵢ` is not adjacent to `wᵢ` for `1 ≤ i ≤ m - 1`. The graph `G` is
*doubly Eulerian* if it has a pair of avoiding Eulerian circuits starting from every vertex.

`Γ(a, b, c)` is the Hamiltonian cycle `u A v B w C u`, whose segments `A`, `B`, `C` have `a`, `b`,
`c` internal vertices, together with the triangle `uv`, `vw`, `wu`. Problem 6.8 of the paper asks
for necessary and sufficient conditions on `a`, `b`, `c` for `Γ(a, b, c)` to be doubly Eulerian,
and for a Hamiltonian edge-minimal doubly Eulerian graph of edge excess 3 for every odd `n ≥ 15`.

Main results:
* `isDoublyEulerian_gamma_iff`: for `a, b, c ≥ 1`, `Γ(a, b, c)` is doubly Eulerian iff `a`, `b`,
  `c` are even, `min a (min b c) ≥ 4` and `max a (max b c) - min a (min b c) ≤ 2`;
* `exists_doublyEulerian_gamma_iff`: some `Γ(a, b, c)` of order `n` is doubly Eulerian iff `n` is
  odd and `n ≥ 15`;
* `existsUnique_doublyEulerian_gamma`: for odd `n ≥ 15` exactly one sorted triple `a ≤ b ≤ c`
  of order `n` gives a doubly Eulerian `Γ(a, b, c)`; `doublyEulerian_gamma_family` lists it.

Vertices are `Fin (a + b + c + 3)` with `u = 0`, `A = 1, …, a`, `v = a + 1`,
`B = a + 2, …, a + b + 1`, `w = a + b + 2` and `C = a + b + 3, …, a + b + c + 2`. A walk is a
function `ℕ → V`; only its values at times `0, …, m` matter.
-/

namespace ErskineDoublyEulerianGamma

open SimpleGraph

section General

variable {V W : Type*}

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

/-- The length of an Eulerian circuit is the number of edges. -/
theorem IsEulerianCircuit.card_edgeSet {G : SimpleGraph V} {x : V} {m : ℕ} {p : ℕ → V}
    (h : IsEulerianCircuit G x m p) : Nat.card G.edgeSet = m := by
  let F : Fin m → G.edgeSet := fun i =>
    ⟨s(p i, p (i + 1)), by rw [SimpleGraph.mem_edgeSet]; exact h.adj i i.2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun i j hij => Fin.ext (h.inj i i.2 j j.2 (congrArg Subtype.val hij)), ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨t, ht, rfl⟩ := h.surj e he
    exact ⟨⟨t, ht⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem AreAvoiding.symm {G : SimpleGraph V} {m : ℕ} {p q : ℕ → V} (h : AreAvoiding G m p q) :
    AreAvoiding G m q p := fun t h0 h1 =>
  ⟨(h t h0 h1).1.symm, fun hadj => (h t h0 h1).2 hadj.symm⟩

/-- A graph isomorphism transports avoiding pairs. -/
theorem HasAvoidingPairAt.map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {x : V}
    (h : HasAvoidingPairAt G x) : HasAvoidingPairAt H (φ x) := by
  obtain ⟨m, p, q, hp, hq, hav⟩ := h
  have hE : ∀ {r : ℕ → V}, IsEulerianCircuit G x m r →
      IsEulerianCircuit H (φ x) m (fun t => φ (r t)) := by
    intro r hr
    refine ⟨by simp [hr.start], by simp [hr.finish], fun t ht => φ.map_adj_iff.2 (hr.adj t ht),
      fun s hs t ht hst => hr.inj s hs t ht ?_, fun e he => ?_⟩
    · rw [Sym2.eq_iff] at hst ⊢
      simpa only [φ.injective.eq_iff] using hst
    · induction e using Sym2.ind with
      | h u w =>
        have hadj : G.Adj (φ.symm u) (φ.symm w) := by
          rw [← φ.map_adj_iff]
          simpa using he
        obtain ⟨t, ht, hte⟩ := hr.surj s(φ.symm u, φ.symm w) (by rw [SimpleGraph.mem_edgeSet]; exact hadj)
        refine ⟨t, ht, ?_⟩
        rw [Sym2.eq_iff] at hte ⊢
        rcases hte with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [h1, h2]
        · right; simp [h1, h2]
  exact ⟨m, _, _, hE hp, hE hq, fun t h0 h1 =>
    ⟨fun he => (hav t h0 h1).1 (φ.injective he), fun he => (hav t h0 h1).2 (φ.map_adj_iff.1 he)⟩⟩

theorem IsDoublyEulerian.map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (h : IsDoublyEulerian G) : IsDoublyEulerian H := fun y => by
  simpa using (h (φ.symm y)).map φ

end General

/-! ### The graph `Γ(a, b, c)` -/

/-- Directed form of the edge relation of `Γ(a, b, c)` on vertex labels. -/
abbrev GStep (a b c x y : ℕ) : Prop :=
  y = x + 1 ∨ (x = a + b + c + 2 ∧ y = 0) ∨ (x = 0 ∧ y = a + 1) ∨
    (x = a + 1 ∧ y = a + b + 2) ∨ (x = a + b + 2 ∧ y = 0)

/-- `Γ(a, b, c)`: the cycle `0, 1, …, a + b + c + 2, 0` with chords `uv`, `vw`, `wu`, where
`u = 0`, `v = a + 1` and `w = a + b + 2`. -/
def Gamma (a b c : ℕ) : SimpleGraph (Fin (a + b + c + 3)) where
  Adj x y := GStep a b c x y ∨ GStep a b c y x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    have h' : GStep a b c x x ∨ GStep a b c x x := h
    unfold GStep at h'
    omega⟩

theorem gamma_adj {a b c : ℕ} {x y : Fin (a + b + c + 3)} :
    (Gamma a b c).Adj x y ↔ GStep a b c x.val y.val ∨ GStep a b c y.val x.val := Iff.rfl

/-- Close a goal `GStep a b c x y ∨ GStep a b c y x` (with `GStep` unfolded) by trying each of
its ten disjuncts with `omega`. -/
macro "adj_tac" : tactic => `(tactic| first
  | exact Or.inl (Or.inl (by omega))
  | exact Or.inl (Or.inr (Or.inl (by omega)))
  | exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))
  | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  | exact Or.inr (Or.inl (by omega))
  | exact Or.inr (Or.inr (Or.inl (by omega)))
  | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

/-! ### Walks given by label sequences -/

/-- Read a label sequence as a walk in `Γ(a, b, c)`; labels are clamped into range. -/
def lift (a b c : ℕ) (f : ℕ → ℕ) (t : ℕ) : Fin (a + b + c + 3) :=
  ⟨min (f t) (a + b + c + 2), by omega⟩

theorem lift_val {a b c : ℕ} (f : ℕ → ℕ) (t : ℕ) :
    (lift a b c f t).val = min (f t) (a + b + c + 2) := rfl

theorem lift_eq {a b c : ℕ} {f : ℕ → ℕ} {t : ℕ} (h : f t < a + b + c + 3) :
    (lift a b c f t).val = f t := by
  rw [lift_val]; omega

theorem sym2_lift {a b c : ℕ} {f : ℕ → ℕ} {t : ℕ} {x y : Fin (a + b + c + 3)}
    (h : (f t = x.val ∧ f (t + 1) = y.val) ∨ (f t = y.val ∧ f (t + 1) = x.val)) :
    s(lift a b c f t, lift a b c f (t + 1)) = s(x, y) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Sym2.eq_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext (by rw [lift_val]; omega), Fin.ext (by rw [lift_val]; omega)⟩
  · exact Or.inr ⟨Fin.ext (by rw [lift_val]; omega), Fin.ext (by rw [lift_val]; omega)⟩

theorem trail_lift {a b c : ℕ} (f : ℕ → ℕ)
    (hadj : ∀ t < a + b + c + 6, f t < a + b + c + 3 ∧ f (t + 1) < a + b + c + 3 ∧
      (GStep a b c (f t) (f (t + 1)) ∨ GStep a b c (f (t + 1)) (f t)))
    (hinj : ∀ s < a + b + c + 6, ∀ t < a + b + c + 6,
      (f s = f t ∧ f (s + 1) = f (t + 1)) ∨ (f s = f (t + 1) ∧ f (s + 1) = f t) → s = t) :
    (∀ t < a + b + c + 6, (Gamma a b c).Adj (lift a b c f t) (lift a b c f (t + 1))) ∧
    (∀ s < a + b + c + 6, ∀ t < a + b + c + 6,
      s(lift a b c f s, lift a b c f (s + 1)) = s(lift a b c f t, lift a b c f (t + 1)) →
        s = t) := by
  refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hadj t ht
    rw [gamma_adj, lift_eq h1, lift_eq h2]
    exact h3
  · obtain ⟨a1, a2, -⟩ := hadj s hs
    obtain ⟨b1, b2, -⟩ := hadj t ht
    apply hinj s hs t ht
    rw [Sym2.eq_iff] at hst
    rcases hst with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e1' := congrArg Fin.val e1
      have e2' := congrArg Fin.val e2
      rw [lift_eq a1, lift_eq b1] at e1'
      rw [lift_eq a2, lift_eq b2] at e2'
      exact Or.inl ⟨e1', e2'⟩
    · have e1' := congrArg Fin.val e1
      have e2' := congrArg Fin.val e2
      rw [lift_eq a1, lift_eq b2] at e1'
      rw [lift_eq a2, lift_eq b1] at e2'
      exact Or.inr ⟨e1', e2'⟩

theorem euler_lift_aux {a b c : ℕ} (f : ℕ → ℕ) (x : Fin (a + b + c + 3))
    (h0 : f 0 = x.val) (hM : f (a + b + c + 6) = x.val)
    (hadj : ∀ t < a + b + c + 6, f t < a + b + c + 3 ∧ f (t + 1) < a + b + c + 3 ∧
      (GStep a b c (f t) (f (t + 1)) ∨ GStep a b c (f (t + 1)) (f t)))
    (hinj : ∀ s < a + b + c + 6, ∀ t < a + b + c + 6,
      (f s = f t ∧ f (s + 1) = f (t + 1)) ∨ (f s = f (t + 1) ∧ f (s + 1) = f t) → s = t)
    (hsurj : ∀ e ∈ (Gamma a b c).edgeSet, ∃ t < a + b + c + 6,
      s(lift a b c f t, lift a b c f (t + 1)) = e) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c f) := by
  have hx := x.isLt
  obtain ⟨hA, hI⟩ := trail_lift f hadj hinj
  exact ⟨Fin.ext (by rw [lift_val]; omega), Fin.ext (by rw [lift_val]; omega), hA, hI, hsurj⟩

/-- The parameter region of the main theorem: all even, at least `4`, pairwise within `2`. -/
def Reg (a b c : ℕ) : Prop :=
  a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ 4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c ∧
    a ≤ b + 2 ∧ b ≤ a + 2 ∧ b ≤ c + 2 ∧ c ≤ b + 2 ∧ a ≤ c + 2 ∧ c ≤ a + 2

/-- Label sequence `wU1` of an explicit circuit (see `PROOF.md`). -/
def wU1 (a b c t : ℕ) : ℕ :=
  if t < a + b + c + 3 then t else if t = a + b + c + 3 then 0
  else if t = a + b + c + 4 then a + 1 else if t = a + b + c + 5 then a + b + 2 else 0

/-- Label sequence `wU2` of an explicit circuit (see `PROOF.md`). -/
def wU2 (a b c t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 1 then a + 1 else if t = 2 then a + b + 2
  else if t < a + b + c + 6 then t - 3 else 0

/-- Label sequence `wA1` of an explicit circuit (see `PROOF.md`). -/
def wA1 (a b c i t : ℕ) : ℕ :=
  if t ≤ a + b + 2 - i then i + t else if t = a + b + 3 - i then 0
  else if t ≤ a + b + c + 4 - i then 2 * a + 2 * b + c + 6 - i - t
  else if t = a + b + c + 5 - i then a + 1 else t + i - (a + b + c + 6)

/-- Label sequence `wA2` of an explicit circuit (see `PROOF.md`). -/
def wA2 (a b c i t : ℕ) : ℕ :=
  if t ≤ i then i - t else if t = i + 1 then a + 1 else if t ≤ i + b + 2 then a + t - i
  else if t = i + b + 3 then 0 else if t ≤ i + b + c + 4 then a + 2 * b + c + 6 + i - t
  else a + b + c + i + 6 - t

/-- Label sequence `wH1` of an explicit circuit (see `PROOF.md`). -/
def wH1 (a b c h t : ℕ) : ℕ :=
  if t ≤ h then h - t else if t ≤ h + b + c + 2 then a + b + c + h + 3 - t
  else if t = h + b + c + 3 then 0 else if t = h + b + c + 4 then a + b + 2
  else a + b + c + h + 6 - t

/-- Label sequence `wH2` of an explicit circuit (see `PROOF.md`). -/
def wH2 (a b c h t : ℕ) : ℕ :=
  if t ≤ h + 1 then h + t else if t = h + 2 then 0 else if t = h + 3 then a + b + 2
  else if t ≤ h + b + 4 then a + b + h + 5 - t else if t = h + b + 5 then a + b + 2
  else if t ≤ h + b + c + 5 then a + t - h - 3 else t - (h + b + c + 6)

theorem seg_wU1 {a b c t : ℕ} (ht : t < a + b + c + 6) :
    (t ≤ a + b + c + 1 ∧ wU1 a b c t = t ∧ wU1 a b c (t + 1) = t + 1) ∨
    (t = a + b + c + 2 ∧ wU1 a b c t = a + b + c + 2 ∧ wU1 a b c (t + 1) = 0) ∨
    (t = a + b + c + 3 ∧ wU1 a b c t = 0 ∧ wU1 a b c (t + 1) = a + 1) ∨
    (t = a + b + c + 4 ∧ wU1 a b c t = a + 1 ∧ wU1 a b c (t + 1) = a + b + 2) ∨
    (t = a + b + c + 5 ∧ wU1 a b c t = a + b + 2 ∧ wU1 a b c (t + 1) = 0) := by
  rcases (by omega : t ≤ a + b + c + 1 ∨ t = a + b + c + 2 ∨ t = a + b + c + 3 ∨ t = a + b + c + 4 ∨ t = a + b + c + 5) with h | h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> unfold wU1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> unfold wU1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> unfold wU1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))) <;> unfold wU1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_, ?_⟩)))) <;> unfold wU1 <;> (repeat' split) <;> omega

theorem bnd_wU1 {a b c t : ℕ} (ht : t < a + b + c + 6) :
    wU1 a b c t < a + b + c + 3 := by
  rcases seg_wU1 ht with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> omega

theorem seg_wU2 {a b c t : ℕ} (ht : t < a + b + c + 6) :
    (t = 0 ∧ wU2 a b c t = 0 ∧ wU2 a b c (t + 1) = a + 1) ∨
    (t = 1 ∧ wU2 a b c t = a + 1 ∧ wU2 a b c (t + 1) = a + b + 2) ∨
    (t = 2 ∧ wU2 a b c t = a + b + 2 ∧ wU2 a b c (t + 1) = 0) ∨
    ((3 ≤ t ∧ t ≤ a + b + c + 4) ∧ wU2 a b c t = t - 3 ∧ wU2 a b c (t + 1) = t - 2) ∨
    (t = a + b + c + 5 ∧ wU2 a b c t = a + b + c + 2 ∧ wU2 a b c (t + 1) = 0) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t ≤ a + b + c + 4) ∨ t = a + b + c + 5) with h | h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> unfold wU2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> unfold wU2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> unfold wU2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))) <;> unfold wU2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_, ?_⟩)))) <;> unfold wU2 <;> (repeat' split) <;> omega

theorem bnd_wU2 {a b c t : ℕ} (ht : t < a + b + c + 6) :
    wU2 a b c t < a + b + c + 3 := by
  rcases seg_wU2 ht with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> omega

theorem seg_wA1 {a b c i t : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ a) (ht : t < a + b + c + 6) :
    (t ≤ a + b + 1 - i ∧ wA1 a b c i t = i + t ∧ wA1 a b c i (t + 1) = i + t + 1) ∨
    (t = a + b + 2 - i ∧ wA1 a b c i t = a + b + 2 ∧ wA1 a b c i (t + 1) = 0) ∨
    (t = a + b + 3 - i ∧ wA1 a b c i t = 0 ∧ wA1 a b c i (t + 1) = a + b + c + 2) ∨
    ((a + b + 4 - i ≤ t ∧ t ≤ a + b + c + 3 - i) ∧ wA1 a b c i t = 2 * a + 2 * b + c + 6 - i - t ∧ wA1 a b c i (t + 1) = 2 * a + 2 * b + c + 5 - i - t) ∨
    (t = a + b + c + 4 - i ∧ wA1 a b c i t = a + b + 2 ∧ wA1 a b c i (t + 1) = a + 1) ∨
    (t = a + b + c + 5 - i ∧ wA1 a b c i t = a + 1 ∧ wA1 a b c i (t + 1) = 0) ∨
    (a + b + c + 6 - i ≤ t ∧ wA1 a b c i t = t + i - (a + b + c + 6) ∧ wA1 a b c i (t + 1) = t + i + 1 - (a + b + c + 6)) := by
  rcases (by omega : t ≤ a + b + 1 - i ∨ t = a + b + 2 - i ∨ t = a + b + 3 - i ∨ (a + b + 4 - i ≤ t ∧ t ≤ a + b + c + 3 - i) ∨ t = a + b + c + 4 - i ∨ t = a + b + c + 5 - i ∨ a + b + c + 6 - i ≤ t) with h | h | h | h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> unfold wA1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> unfold wA1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> unfold wA1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))) <;> unfold wA1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)))) <;> unfold wA1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))))) <;> unfold wA1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_, ?_⟩)))))) <;> unfold wA1 <;> (repeat' split) <;> omega

theorem bnd_wA1 {a b c i t : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ a) (ht : t < a + b + c + 6) :
    wA1 a b c i t < a + b + c + 3 := by
  rcases seg_wA1 hi1 hi2 ht with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> omega

theorem seg_wA2 {a b c i t : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ a) (ht : t < a + b + c + 6) :
    (t + 1 ≤ i ∧ wA2 a b c i t = i - t ∧ wA2 a b c i (t + 1) = i - t - 1) ∨
    (t = i ∧ wA2 a b c i t = 0 ∧ wA2 a b c i (t + 1) = a + 1) ∨
    ((i + 1 ≤ t ∧ t ≤ i + b + 1) ∧ wA2 a b c i t = a + t - i ∧ wA2 a b c i (t + 1) = a + t - i + 1) ∨
    (t = i + b + 2 ∧ wA2 a b c i t = a + b + 2 ∧ wA2 a b c i (t + 1) = 0) ∨
    (t = i + b + 3 ∧ wA2 a b c i t = 0 ∧ wA2 a b c i (t + 1) = a + b + c + 2) ∨
    ((i + b + 4 ≤ t ∧ t ≤ i + b + c + 3) ∧ wA2 a b c i t = a + 2 * b + c + 6 + i - t ∧ wA2 a b c i (t + 1) = a + 2 * b + c + 5 + i - t) ∨
    (t = i + b + c + 4 ∧ wA2 a b c i t = a + b + 2 ∧ wA2 a b c i (t + 1) = a + 1) ∨
    (i + b + c + 5 ≤ t ∧ wA2 a b c i t = a + b + c + i + 6 - t ∧ wA2 a b c i (t + 1) = a + b + c + i + 5 - t) := by
  rcases (by omega : t + 1 ≤ i ∨ t = i ∨ (i + 1 ≤ t ∧ t ≤ i + b + 1) ∨ t = i + b + 2 ∨ t = i + b + 3 ∨ (i + b + 4 ≤ t ∧ t ≤ i + b + c + 3) ∨ t = i + b + c + 4 ∨ i + b + c + 5 ≤ t) with h | h | h | h | h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))) <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)))) <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))))) <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)))))) <;> unfold wA2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_, ?_⟩))))))) <;> unfold wA2 <;> (repeat' split) <;> omega

theorem bnd_wA2 {a b c i t : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ a) (ht : t < a + b + c + 6) :
    wA2 a b c i t < a + b + c + 3 := by
  rcases seg_wA2 hi1 hi2 ht with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> omega

theorem seg_wH1 {a b c h t : ℕ} (hh : a = 2 * h) (hh1 : 1 ≤ h) (ht : t < a + b + c + 6) :
    (t + 1 ≤ h ∧ wH1 a b c h t = h - t ∧ wH1 a b c h (t + 1) = h - t - 1) ∨
    (t = h ∧ wH1 a b c h t = 0 ∧ wH1 a b c h (t + 1) = a + b + c + 2) ∨
    ((h + 1 ≤ t ∧ t ≤ h + b + c + 1) ∧ wH1 a b c h t = a + b + c + h + 3 - t ∧ wH1 a b c h (t + 1) = a + b + c + h + 2 - t) ∨
    (t = h + b + c + 2 ∧ wH1 a b c h t = a + 1 ∧ wH1 a b c h (t + 1) = 0) ∨
    (t = h + b + c + 3 ∧ wH1 a b c h t = 0 ∧ wH1 a b c h (t + 1) = a + b + 2) ∨
    (t = h + b + c + 4 ∧ wH1 a b c h t = a + b + 2 ∧ wH1 a b c h (t + 1) = a + 1) ∨
    (h + b + c + 5 ≤ t ∧ wH1 a b c h t = a + b + c + h + 6 - t ∧ wH1 a b c h (t + 1) = a + b + c + h + 5 - t) := by
  rcases (by omega : t + 1 ≤ h ∨ t = h ∨ (h + 1 ≤ t ∧ t ≤ h + b + c + 1) ∨ t = h + b + c + 2 ∨ t = h + b + c + 3 ∨ t = h + b + c + 4 ∨ h + b + c + 5 ≤ t) with h | h | h | h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> unfold wH1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> unfold wH1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> unfold wH1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))) <;> unfold wH1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)))) <;> unfold wH1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))))) <;> unfold wH1 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_, ?_⟩)))))) <;> unfold wH1 <;> (repeat' split) <;> omega

theorem bnd_wH1 {a b c h t : ℕ} (hh : a = 2 * h) (hh1 : 1 ≤ h) (ht : t < a + b + c + 6) :
    wH1 a b c h t < a + b + c + 3 := by
  rcases seg_wH1 hh hh1 ht with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> omega

theorem seg_wH2 {a b c h t : ℕ} (hh : a = 2 * h) (hh1 : 1 ≤ h) (_ht : t < a + b + c + 6) :
    (t ≤ h ∧ wH2 a b c h t = h + t ∧ wH2 a b c h (t + 1) = h + t + 1) ∨
    (t = h + 1 ∧ wH2 a b c h t = a + 1 ∧ wH2 a b c h (t + 1) = 0) ∨
    (t = h + 2 ∧ wH2 a b c h t = 0 ∧ wH2 a b c h (t + 1) = a + b + 2) ∨
    ((h + 3 ≤ t ∧ t ≤ h + b + 3) ∧ wH2 a b c h t = a + b + h + 5 - t ∧ wH2 a b c h (t + 1) = a + b + h + 4 - t) ∨
    (t = h + b + 4 ∧ wH2 a b c h t = a + 1 ∧ wH2 a b c h (t + 1) = a + b + 2) ∨
    ((h + b + 5 ≤ t ∧ t ≤ h + b + c + 4) ∧ wH2 a b c h t = a + t - h - 3 ∧ wH2 a b c h (t + 1) = a + t - h - 2) ∨
    (t = h + b + c + 5 ∧ wH2 a b c h t = a + b + c + 2 ∧ wH2 a b c h (t + 1) = 0) ∨
    (h + b + c + 6 ≤ t ∧ wH2 a b c h t = t - (h + b + c + 6) ∧ wH2 a b c h (t + 1) = t + 1 - (h + b + c + 6)) := by
  rcases (by omega : t ≤ h ∨ t = h + 1 ∨ t = h + 2 ∨ (h + 3 ≤ t ∧ t ≤ h + b + 3) ∨ t = h + b + 4 ∨ (h + b + 5 ≤ t ∧ t ≤ h + b + c + 4) ∨ t = h + b + c + 5 ∨ h + b + c + 6 ≤ t) with h | h | h | h | h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_⟩ <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩) <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)) <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))) <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)))) <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩))))) <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_⟩)))))) <;> unfold wH2 <;> (repeat' split) <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_, ?_⟩))))))) <;> unfold wH2 <;> (repeat' split) <;> omega

theorem bnd_wH2 {a b c h t : ℕ} (hh : a = 2 * h) (hh1 : 1 ≤ h) (ht : t < a + b + c + 6) :
    wH2 a b c h t < a + b + c + 3 := by
  rcases seg_wH2 hh hh1 ht with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> omega

theorem surj_wU1 {a b c : ℕ} {x y : Fin (a + b + c + 3)} (T : ℕ) (hT : T < a + b + c + 6)
    (h : (wU1 a b c T = x.val ∧ wU1 a b c (T + 1) = y.val) ∨
      (wU1 a b c T = y.val ∧ wU1 a b c (T + 1) = x.val)) :
    ∃ t < a + b + c + 6, s(lift a b c (wU1 a b c) t, lift a b c (wU1 a b c) (t + 1)) = s(x, y) :=
  ⟨T, hT, sym2_lift h⟩

/-! ### The six explicit Eulerian circuits -/

theorem euler_wU1 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : Fin (a + b + c + 3)) (hx : x.val = 0) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c (wU1 a b c)) := by
  apply euler_lift_aux _ x
  · unfold wU1; (repeat' split) <;> omega
  · unfold wU1; (repeat' split) <;> omega
  · intro t ht
    rcases seg_wU1 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩
    all_goals (refine ⟨by omega, by omega, ?_⟩; unfold GStep; adj_tac)
  · intro s hs t ht hst
    rcases seg_wU1 hs with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      rcases seg_wU1 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> omega
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet, gamma_adj] at he
      have hx := x.isLt
      have hy := y.isLt
      unfold GStep at he
      rcases he with (h | h | h | h | h) | (h | h | h | h | h)
      · exact surj_wU1 (x.val) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := x.val) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 2) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 2) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 3) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 3) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 4) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 4) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 5) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 5) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (y.val) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := y.val) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 2) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 2) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 3) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 3) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 4) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 4) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)
      · exact surj_wU1 (a + b + c + 5) (by omega) (by
          rcases seg_wU1 (a := a) (b := b) (c := c) (t := a + b + c + 5) (by omega) with ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩ <;> omega)

/-- The number of edges of `Γ(a, b, c)` is `a + b + c + 6`. -/
theorem card_edgeSet_gamma {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Nat.card (Gamma a b c).edgeSet = a + b + c + 6 :=
  (euler_wU1 ha hb hc ⟨0, by omega⟩ rfl).card_edgeSet

/-- A label sequence of length `a + b + c + 6` that steps along edges and never repeats an edge is
an Eulerian circuit (surjectivity follows from `card_edgeSet_gamma`). -/
theorem euler_lift {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (f : ℕ → ℕ)
    (x : Fin (a + b + c + 3)) (h0 : f 0 = x.val) (hM : f (a + b + c + 6) = x.val)
    (hadj : ∀ t < a + b + c + 6, f t < a + b + c + 3 ∧ f (t + 1) < a + b + c + 3 ∧
      (GStep a b c (f t) (f (t + 1)) ∨ GStep a b c (f (t + 1)) (f t)))
    (hinj : ∀ s < a + b + c + 6, ∀ t < a + b + c + 6,
      (f s = f t ∧ f (s + 1) = f (t + 1)) ∨ (f s = f (t + 1) ∧ f (s + 1) = f t) → s = t) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c f) := by
  obtain ⟨hA, hI⟩ := trail_lift f hadj hinj
  refine euler_lift_aux f x h0 hM hadj hinj fun e he => ?_
  let F : Fin (a + b + c + 6) → (Gamma a b c).edgeSet := fun i =>
    ⟨s(lift a b c f i, lift a b c f (i + 1)), by rw [SimpleGraph.mem_edgeSet]; exact hA i i.2⟩
  have hF : Function.Injective F := fun i j hij =>
    Fin.ext (hI i i.2 j j.2 (congrArg Subtype.val hij))
  have hbij := hF.bijective_of_nat_card_le
    (by rw [card_edgeSet_gamma ha hb hc, Nat.card_eq_fintype_card, Fintype.card_fin])
  obtain ⟨i, hi⟩ := hbij.2 ⟨e, he⟩
  exact ⟨i, i.2, congrArg Subtype.val hi⟩

theorem euler_wU2 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : Fin (a + b + c + 3)) (hx : x.val = 0) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c (wU2 a b c)) := by
  apply euler_lift ha hb hc _ x
  · unfold wU2; (repeat' split) <;> omega
  · unfold wU2; (repeat' split) <;> omega
  · intro t ht
    rcases seg_wU2 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩
    all_goals (refine ⟨by omega, by omega, ?_⟩; unfold GStep; adj_tac)
  · intro s hs t ht hst
    rcases seg_wU2 hs with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      rcases seg_wU2 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> omega

theorem euler_wA1 {a b c i : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hi2 : i ≤ a)
    (x : Fin (a + b + c + 3)) (hx : x.val = i) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c (wA1 a b c i)) := by
  apply euler_lift ha hb hc _ x
  · unfold wA1; (repeat' split) <;> omega
  · unfold wA1; (repeat' split) <;> omega
  · intro t ht
    rcases seg_wA1 hi1 hi2 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩
    all_goals (refine ⟨by omega, by omega, ?_⟩; unfold GStep; adj_tac)
  · intro s hs t ht hst
    rcases seg_wA1 hi1 hi2 hs with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      rcases seg_wA1 hi1 hi2 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> omega

theorem euler_wA2 {a b c i : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi1 : 1 ≤ i) (hi2 : i ≤ a)
    (x : Fin (a + b + c + 3)) (hx : x.val = i) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c (wA2 a b c i)) := by
  apply euler_lift ha hb hc _ x
  · unfold wA2; (repeat' split) <;> omega
  · unfold wA2; (repeat' split) <;> omega
  · intro t ht
    rcases seg_wA2 hi1 hi2 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩
    all_goals (refine ⟨by omega, by omega, ?_⟩; unfold GStep; adj_tac)
  · intro s hs t ht hst
    rcases seg_wA2 hi1 hi2 hs with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      rcases seg_wA2 hi1 hi2 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> omega

theorem euler_wH1 {a b c h : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hh : a = 2 * h) (hh1 : 1 ≤ h)
    (x : Fin (a + b + c + 3)) (hx : x.val = h) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c (wH1 a b c h)) := by
  apply euler_lift ha hb hc _ x
  · unfold wH1; (repeat' split) <;> omega
  · unfold wH1; (repeat' split) <;> omega
  · intro t ht
    rcases seg_wH1 hh hh1 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩
    all_goals (refine ⟨by omega, by omega, ?_⟩; unfold GStep; adj_tac)
  · intro s hs t ht hst
    rcases seg_wH1 hh hh1 hs with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      rcases seg_wH1 hh hh1 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> omega

theorem euler_wH2 {a b c h : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hh : a = 2 * h) (hh1 : 1 ≤ h)
    (x : Fin (a + b + c + 3)) (hx : x.val = h) :
    IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) (lift a b c (wH2 a b c h)) := by
  apply euler_lift ha hb hc _ x
  · unfold wH2; (repeat' split) <;> omega
  · unfold wH2; (repeat' split) <;> omega
  · intro t ht
    rcases seg_wH2 hh hh1 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩
    all_goals (refine ⟨by omega, by omega, ?_⟩; unfold GStep; adj_tac)
  · intro s hs t ht hst
    rcases seg_wH2 hh hh1 hs with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
      rcases seg_wH2 hh hh1 ht with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> omega

/-! ### Avoidance of the explicit pairs -/

theorem avoid_U_0 {a b c t : ℕ} (hr : Reg a b c) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t ≤ a + b + c + 1 ∧ wU1 a b c t = t) :
    wU1 a b c t ≠ wU2 a b c t ∧
      ¬(GStep a b c (wU1 a b c t) (wU2 a b c t) ∨
        GStep a b c (wU2 a b c t) (wU1 a b c t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wU2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_U_1 {a b c t : ℕ} (hr : Reg a b c) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + c + 2 ∧ wU1 a b c t = a + b + c + 2) :
    wU1 a b c t ≠ wU2 a b c t ∧
      ¬(GStep a b c (wU1 a b c t) (wU2 a b c t) ∨
        GStep a b c (wU2 a b c t) (wU1 a b c t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wU2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_U_2 {a b c t : ℕ} (hr : Reg a b c) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + c + 3 ∧ wU1 a b c t = 0) :
    wU1 a b c t ≠ wU2 a b c t ∧
      ¬(GStep a b c (wU1 a b c t) (wU2 a b c t) ∨
        GStep a b c (wU2 a b c t) (wU1 a b c t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wU2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_U_3 {a b c t : ℕ} (hr : Reg a b c) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + c + 4 ∧ wU1 a b c t = a + 1) :
    wU1 a b c t ≠ wU2 a b c t ∧
      ¬(GStep a b c (wU1 a b c t) (wU2 a b c t) ∨
        GStep a b c (wU2 a b c t) (wU1 a b c t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wU2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_U_4 {a b c t : ℕ} (hr : Reg a b c) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + c + 5 ∧ wU1 a b c t = a + b + 2) :
    wU1 a b c t ≠ wU2 a b c t ∧
      ¬(GStep a b c (wU1 a b c t) (wU2 a b c t) ∨
        GStep a b c (wU2 a b c t) (wU1 a b c t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wU2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_U {a b c : ℕ} (hr : Reg a b c) :
    ∀ t, 0 < t → t < a + b + c + 6 → wU1 a b c t ≠ wU2 a b c t ∧
      ¬(GStep a b c (wU1 a b c t) (wU2 a b c t) ∨
        GStep a b c (wU2 a b c t) (wU1 a b c t)) := by
  intro t h0 h1
  rcases seg_wU1 h1 with ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩
  · exact avoid_U_0 hr h0 h1 ⟨g1, g2⟩
  · exact avoid_U_1 hr h0 h1 ⟨g1, g2⟩
  · exact avoid_U_2 hr h0 h1 ⟨g1, g2⟩
  · exact avoid_U_3 hr h0 h1 ⟨g1, g2⟩
  · exact avoid_U_4 hr h0 h1 ⟨g1, g2⟩

theorem avoid_A_0 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t ≤ a + b + 1 - i ∧ wA1 a b c i t = i + t) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A_1 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + 2 - i ∧ wA1 a b c i t = a + b + 2) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A_2 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + 3 - i ∧ wA1 a b c i t = 0) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A_3 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : (a + b + 4 - i ≤ t ∧ t ≤ a + b + c + 3 - i) ∧ wA1 a b c i t = 2 * a + 2 * b + c + 6 - i - t) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A_4 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + c + 4 - i ∧ wA1 a b c i t = a + b + 2) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A_5 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = a + b + c + 5 - i ∧ wA1 a b c i t = a + 1) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A_6 {a b c i t : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : a + b + c + 6 - i ≤ t ∧ wA1 a b c i t = t + i - (a + b + c + 6)) :
    wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wA2 hi1 hi2 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_A {a b c i : ℕ} (hr : Reg a b c) (hi1 : 1 ≤ i) (hi2 : i ≤ a) (hi3 : 2 * i + 2 ≤ a) :
    ∀ t, 0 < t → t < a + b + c + 6 → wA1 a b c i t ≠ wA2 a b c i t ∧
      ¬(GStep a b c (wA1 a b c i t) (wA2 a b c i t) ∨
        GStep a b c (wA2 a b c i t) (wA1 a b c i t)) := by
  intro t h0 h1
  rcases seg_wA1 hi1 hi2 h1 with ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩
  · exact avoid_A_0 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩
  · exact avoid_A_1 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩
  · exact avoid_A_2 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩
  · exact avoid_A_3 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩
  · exact avoid_A_4 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩
  · exact avoid_A_5 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩
  · exact avoid_A_6 hr hi1 hi2 hi3 h0 h1 ⟨g1, g2⟩

theorem avoid_H_0 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t + 1 ≤ h ∧ wH1 a b c h t = h - t) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H_1 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = h ∧ wH1 a b c h t = 0) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H_2 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : (h + 1 ≤ t ∧ t ≤ h + b + c + 1) ∧ wH1 a b c h t = a + b + c + h + 3 - t) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H_3 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = h + b + c + 2 ∧ wH1 a b c h t = a + 1) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H_4 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = h + b + c + 3 ∧ wH1 a b c h t = 0) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H_5 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : t = h + b + c + 4 ∧ wH1 a b c h t = a + b + 2) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H_6 {a b c h t : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) (_h0 : 0 < t)
    (h1 : t < a + b + c + 6) (hk : h + b + c + 5 ≤ t ∧ wH1 a b c h t = a + b + c + h + 6 - t) :
    wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  obtain ⟨pa, pb, pc, ha, hb, hc, r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨hk1, hk2⟩ := hk
  rcases seg_wH2 hh hh1 h1 with ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ | ⟨_, f1, f2⟩ <;>
    (refine ⟨by omega, ?_⟩; unfold GStep; omega)

theorem avoid_H {a b c h : ℕ} (hr : Reg a b c) (hh : a = 2 * h) (hh1 : 1 ≤ h) :
    ∀ t, 0 < t → t < a + b + c + 6 → wH1 a b c h t ≠ wH2 a b c h t ∧
      ¬(GStep a b c (wH1 a b c h t) (wH2 a b c h t) ∨
        GStep a b c (wH2 a b c h t) (wH1 a b c h t)) := by
  intro t h0 h1
  rcases seg_wH1 hh hh1 h1 with ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩
  · exact avoid_H_0 hr hh hh1 h0 h1 ⟨g1, g2⟩
  · exact avoid_H_1 hr hh hh1 h0 h1 ⟨g1, g2⟩
  · exact avoid_H_2 hr hh hh1 h0 h1 ⟨g1, g2⟩
  · exact avoid_H_3 hr hh hh1 h0 h1 ⟨g1, g2⟩
  · exact avoid_H_4 hr hh hh1 h0 h1 ⟨g1, g2⟩
  · exact avoid_H_5 hr hh hh1 h0 h1 ⟨g1, g2⟩
  · exact avoid_H_6 hr hh hh1 h0 h1 ⟨g1, g2⟩

/-! ### Avoiding pairs from `u` and from the first half of `A` -/

theorem avoid_lift {a b c : ℕ} {f g : ℕ → ℕ} (hf : ∀ t < a + b + c + 6, f t < a + b + c + 3)
    (hg : ∀ t < a + b + c + 6, g t < a + b + c + 3)
    (h : ∀ t, 0 < t → t < a + b + c + 6 → f t ≠ g t ∧
      ¬(GStep a b c (f t) (g t) ∨ GStep a b c (g t) (f t))) :
    AreAvoiding (Gamma a b c) (a + b + c + 6) (lift a b c f) (lift a b c g) := by
  intro t h0 h1
  obtain ⟨n1, n2⟩ := h t h0 h1
  refine ⟨fun he => n1 ?_, ?_⟩
  · have := congrArg Fin.val he
    rwa [lift_eq (hf t h1), lift_eq (hg t h1)] at this
  · rw [gamma_adj, lift_eq (hf t h1), lift_eq (hg t h1)]
    exact n2

theorem pair_u {a b c : ℕ} (hr : Reg a b c) (x : Fin (a + b + c + 3)) (hx : x.val = 0) :
    HasAvoidingPairAt (Gamma a b c) x := by
  obtain ⟨-, -, -, ha, hb, hc, -⟩ := id hr
  exact ⟨_, _, _, euler_wU1 (by omega) (by omega) (by omega) x hx,
    euler_wU2 (by omega) (by omega) (by omega) x hx,
    avoid_lift (fun t ht => bnd_wU1 ht) (fun t ht => bnd_wU2 ht) (avoid_U hr)⟩

theorem pair_A {a b c : ℕ} (hr : Reg a b c) (i : ℕ) (x : Fin (a + b + c + 3)) (hi1 : 1 ≤ i)
    (hi3 : 2 * i + 2 ≤ a) (hx : x.val = i) : HasAvoidingPairAt (Gamma a b c) x := by
  obtain ⟨-, -, -, ha, hb, hc, -⟩ := id hr
  exact ⟨_, _, _, euler_wA1 (by omega) (by omega) (by omega) hi1 (by omega) x hx,
    euler_wA2 (by omega) (by omega) (by omega) hi1 (by omega) x hx,
    avoid_lift (fun t ht => bnd_wA1 hi1 (by omega) ht) (fun t ht => bnd_wA2 hi1 (by omega) ht)
      (avoid_A hr hi1 (by omega) hi3)⟩

theorem pair_H {a b c : ℕ} (hr : Reg a b c) (h : ℕ) (x : Fin (a + b + c + 3)) (hh : a = 2 * h)
    (hx : x.val = h) : HasAvoidingPairAt (Gamma a b c) x := by
  obtain ⟨-, -, -, ha, hb, hc, -⟩ := id hr
  exact ⟨_, _, _, euler_wH1 (by omega) (by omega) (by omega) hh (by omega) x hx,
    euler_wH2 (by omega) (by omega) (by omega) hh (by omega) x hx,
    avoid_lift (fun t ht => bnd_wH1 hh (by omega) ht) (fun t ht => bnd_wH2 hh (by omega) ht)
      (avoid_H hr hh (by omega))⟩

/-! ### Symmetries: rotation `Γ(a, b, c) ≅ Γ(b, c, a)` and reflection `Γ(a, b, c) ≅ Γ(a, c, b)` -/

/-- Rotation of labels taking `v` to `0`. -/
def rotN (a b c x : ℕ) : ℕ := if a + 1 ≤ x then x - (a + 1) else x + b + c + 2

/-- Reflection of labels fixing the segment `A` setwise and swapping `u` and `v`. -/
def reflN (a b c x : ℕ) : ℕ := if x ≤ a + 1 then a + 1 - x else 2 * a + b + c + 4 - x

theorem rotN_lt {a b c x : ℕ} (hx : x < a + b + c + 3) : rotN a b c x < b + c + a + 3 := by
  unfold rotN; split_ifs <;> omega

theorem rotN_three {a b c x : ℕ} (hx : x < a + b + c + 3) :
    rotN c a b (rotN b c a (rotN a b c x)) = x := by
  unfold rotN; split_ifs <;> omega

theorem reflN_lt {a b c x : ℕ} (hx : x < a + b + c + 3) : reflN a b c x < a + c + b + 3 := by
  unfold reflN; split_ifs <;> omega

theorem reflN_two {a b c x : ℕ} (hx : x < a + b + c + 3) : reflN a c b (reflN a b c x) = x := by
  unfold reflN; split_ifs <;> omega

theorem rotN_step {a b c x y : ℕ} (h : GStep a b c x y) :
    GStep b c a (rotN a b c x) (rotN a b c y) ∨ GStep b c a (rotN a b c y) (rotN a b c x) := by
  unfold rotN GStep at *
  rcases h with h | h | h | h | h <;> split_ifs <;> adj_tac

theorem rotN_adj {a b c x y : ℕ} (h : GStep a b c x y ∨ GStep a b c y x) :
    GStep b c a (rotN a b c x) (rotN a b c y) ∨ GStep b c a (rotN a b c y) (rotN a b c x) := by
  rcases h with h | h
  · exact rotN_step h
  · exact (rotN_step h).symm

theorem reflN_step {a b c x y : ℕ} (hx : x < a + b + c + 3) (hy : y < a + b + c + 3)
    (h : GStep a b c x y) :
    GStep a c b (reflN a b c x) (reflN a b c y) ∨ GStep a c b (reflN a b c y) (reflN a b c x) := by
  unfold reflN GStep at *
  rcases h with h | h | h | h | h <;> split_ifs <;> adj_tac

theorem reflN_adj {a b c x y : ℕ} (hx : x < a + b + c + 3) (hy : y < a + b + c + 3)
    (h : GStep a b c x y ∨ GStep a b c y x) :
    GStep a c b (reflN a b c x) (reflN a b c y) ∨ GStep a c b (reflN a b c y) (reflN a b c x) := by
  rcases h with h | h
  · exact reflN_step hx hy h
  · exact (reflN_step hy hx h).symm

/-- The rotation as an equivalence of vertex types. -/
def rotEquiv (a b c : ℕ) : Fin (a + b + c + 3) ≃ Fin (b + c + a + 3) where
  toFun x := ⟨rotN a b c x, rotN_lt x.isLt⟩
  invFun y := ⟨rotN c a b (rotN b c a y), rotN_lt (rotN_lt y.isLt)⟩
  left_inv x := Fin.ext (rotN_three x.isLt)
  right_inv y := Fin.ext (rotN_three y.isLt)

/-- The reflection as an equivalence of vertex types. -/
def reflEquiv (a b c : ℕ) : Fin (a + b + c + 3) ≃ Fin (a + c + b + 3) where
  toFun x := ⟨reflN a b c x, reflN_lt x.isLt⟩
  invFun y := ⟨reflN a c b y, reflN_lt y.isLt⟩
  left_inv x := Fin.ext (reflN_two x.isLt)
  right_inv y := Fin.ext (reflN_two y.isLt)

/-- `Γ(a, b, c) ≅ Γ(b, c, a)`. -/
def rotIso (a b c : ℕ) : Gamma a b c ≃g Gamma b c a where
  toEquiv := rotEquiv a b c
  map_rel_iff' {x y} := by
    have hx := x.isLt
    have hy := y.isLt
    show GStep b c a (rotN a b c x) (rotN a b c y) ∨ GStep b c a (rotN a b c y) (rotN a b c x) ↔
      GStep a b c x y ∨ GStep a b c y x
    constructor
    · intro h
      have h2 := rotN_adj h
      have h3 := rotN_adj h2
      rwa [rotN_three hx, rotN_three hy] at h3
    · exact rotN_adj

/-- `Γ(a, b, c) ≅ Γ(a, c, b)`. -/
def reflIso (a b c : ℕ) : Gamma a b c ≃g Gamma a c b where
  toEquiv := reflEquiv a b c
  map_rel_iff' {x y} := by
    have hx := x.isLt
    have hy := y.isLt
    show GStep a c b (reflN a b c x) (reflN a b c y) ∨ GStep a c b (reflN a b c y) (reflN a b c x) ↔
      GStep a b c x y ∨ GStep a b c y x
    constructor
    · intro h
      have h2 := reflN_adj (reflN_lt hx) (reflN_lt hy) h
      rwa [reflN_two hx, reflN_two hy] at h2
    · exact reflN_adj hx hy

/-! ### Sufficiency -/

theorem suff_half {a b c : ℕ} (hr : Reg a b c) (x : Fin (a + b + c + 3)) (hx : 2 * x.val ≤ a) :
    HasAvoidingPairAt (Gamma a b c) x := by
  obtain ⟨pa, -⟩ := id hr
  rcases Nat.eq_zero_or_pos x.val with h0 | hpos
  · exact pair_u hr x h0
  · by_cases hmid : a = 2 * x.val
    · exact pair_H hr x.val x hmid rfl
    · exact pair_A hr x.val x hpos (by omega) rfl

theorem suff_A {a b c : ℕ} (hr : Reg a b c) (x : Fin (a + b + c + 3)) (hx : x.val ≤ a) :
    HasAvoidingPairAt (Gamma a b c) x := by
  by_cases h2 : 2 * x.val ≤ a
  · exact suff_half hr x h2
  · have hr2 : Reg a c b := by unfold Reg at *; omega
    obtain ⟨pa, -⟩ := id hr
    have hy := suff_half hr2 ⟨a + 1 - x.val, by omega⟩ (by show 2 * (a + 1 - x.val) ≤ a; omega)
    have := hy.map (reflIso a c b)
    have e : reflIso a c b ⟨a + 1 - x.val, by omega⟩ = x :=
      Fin.ext (by show reflN a c b (a + 1 - x.val) = x.val; unfold reflN; split_ifs <;> omega)
    rwa [e] at this

theorem suff {a b c : ℕ} (hr : Reg a b c) (x : Fin (a + b + c + 3)) :
    HasAvoidingPairAt (Gamma a b c) x := by
  have hx := x.isLt
  by_cases h1 : x.val ≤ a
  · exact suff_A hr x h1
  by_cases h2 : x.val ≤ a + b + 1
  · have hr2 : Reg b c a := by unfold Reg at *; omega
    have hy := suff_A hr2 ⟨x.val - (a + 1), by omega⟩ (by show x.val - (a + 1) ≤ b; omega)
    have := (hy.map (rotIso b c a)).map (rotIso c a b)
    have e : rotIso c a b (rotIso b c a ⟨x.val - (a + 1), by omega⟩) = x := Fin.ext (by
      show rotN c a b (rotN b c a (x.val - (a + 1))) = x.val
      unfold rotN; split_ifs <;> omega)
    rwa [e] at this
  · have hr2 : Reg c a b := by unfold Reg at *; omega
    have hy := suff_A hr2 ⟨x.val - (a + b + 2), by omega⟩ (by show x.val - (a + b + 2) ≤ c; omega)
    have := hy.map (rotIso c a b)
    have e : rotIso c a b ⟨x.val - (a + b + 2), by omega⟩ = x := Fin.ext (by
      show rotN c a b (x.val - (a + b + 2)) = x.val
      unfold rotN; split_ifs <;> omega)
    rwa [e] at this

/-! ### Forced moves in an arbitrary Eulerian circuit -/

theorem IsEulerianCircuit.length_eq {a b c m : ℕ} {x : Fin (a + b + c + 3)}
    {p : ℕ → Fin (a + b + c + 3)} (h : IsEulerianCircuit (Gamma a b c) x m p) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) : m = a + b + c + 6 := by
  rw [← h.card_edgeSet, card_edgeSet_gamma ha hb hc]

section Forced

variable {a b c m : ℕ} {x : Fin (a + b + c + 3)} {p q : ℕ → Fin (a + b + c + 3)}

theorem adj_val (hE : IsEulerianCircuit (Gamma a b c) x m p) (t1 t2 : ℕ) (h : t2 = t1 + 1)
    (ht : t2 ≤ m) : GStep a b c (p t1).val (p t2).val ∨ GStep a b c (p t2).val (p t1).val := by
  subst h
  exact hE.adj t1 (by omega)

theorem edge_ne (hE : IsEulerianCircuit (Gamma a b c) x m p) (s1 s2 t1 t2 : ℕ) (hs : s2 = s1 + 1)
    (ht : t2 = t1 + 1) (hs2 : s2 ≤ m) (ht2 : t2 ≤ m) (hne : s1 ≠ t1) :
    ¬(((p s1).val = (p t1).val ∧ (p s2).val = (p t2).val) ∨
      ((p s1).val = (p t2).val ∧ (p s2).val = (p t1).val)) := by
  subst hs ht
  intro h
  apply hne
  apply hE.inj s1 (by omega) t1 (by omega)
  rw [Sym2.eq_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

theorem av_val (hav : AreAvoiding (Gamma a b c) m p q) (t : ℕ) (h0 : 0 < t) (h1 : t < m) :
    (p t).val ≠ (q t).val ∧
      ¬(GStep a b c (p t).val (q t).val ∨ GStep a b c (q t).val (p t).val) :=
  ⟨fun h => (hav t h0 h1).1 (Fin.ext h), (hav t h0 h1).2⟩

/-- A vertex of degree `2` not adjacent to the wrap-around edge. -/
def Interior (a b c y : ℕ) : Prop := 1 ≤ y ∧ y + 2 ≤ a + b + c + 3 ∧ y ≠ a + 1 ∧ y ≠ a + b + 2

/-- A circuit passing through an interior vertex continues in the same direction. -/
theorem pass (hE : IsEulerianCircuit (Gamma a b c) x m p) (t1 t2 t3 : ℕ) (h12 : t2 = t1 + 1)
    (h23 : t3 = t2 + 1) (ht : t3 ≤ m) (hi : Interior a b c (p t2).val) :
    ((p t1).val + 1 = (p t2).val ∧ (p t3).val = (p t2).val + 1) ∨
      ((p t1).val = (p t2).val + 1 ∧ (p t3).val + 1 = (p t2).val) := by
  have E := edge_ne hE t1 t2 t2 t3 h12 h23 (by omega) ht (by omega)
  unfold Interior at hi
  have B1 : (p t1).val + 1 = (p t2).val ∨ (p t1).val = (p t2).val + 1 := by
    have A1 := adj_val hE t1 t2 h12 (by omega)
    unfold GStep at A1
    clear E
    omega
  have B2 : (p t3).val = (p t2).val + 1 ∨ (p t3).val + 1 = (p t2).val := by
    have A2 := adj_val hE t2 t3 h23 ht
    unfold GStep at A2
    clear E B1
    omega
  omega

theorem run_up (hE : IsEulerianCircuit (Gamma a b c) x m p) (T X L : ℕ) (hL : T + L ≤ m)
    (h0 : (p T).val = X) (T1 : ℕ) (hT1 : T1 = T + 1) (h1 : (p T1).val = X + 1)
    (hint : ∀ j, 1 ≤ j → j < L → Interior a b c (X + j)) :
    ∀ j t, j ≤ L → t = T + j → (p t).val = X + j := by
  have key : ∀ j, j + 1 ≤ L → (p (T + j)).val = X + j ∧ (p (T + j + 1)).val = X + j + 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      subst hT1
      exact ⟨by simpa using h0, by simpa using h1⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2⟩ := ih (by omega)
      have hi : Interior a b c (p (T + j + 1)).val := by
        have := hint (j + 1) (by omega) (by omega)
        rw [e2]; unfold Interior at this ⊢; omega
      have := pass hE (T + j) (T + j + 1) (T + j + 1 + 1) rfl rfl (by omega) hi
      rw [show T + (j + 1) = T + j + 1 by omega]
      omega
  intro j t hj ht
  subst ht
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simpa using h0
  · obtain ⟨-, e2⟩ := key (j - 1) (by omega)
    rw [show T + (j - 1) + 1 = T + j by omega] at e2
    omega

theorem run_dn (hE : IsEulerianCircuit (Gamma a b c) x m p) (T X L : ℕ) (hL : T + L ≤ m)
    (h0 : (p T).val = X) (T1 : ℕ) (hT1 : T1 = T + 1) (h1 : (p T1).val + 1 = X)
    (hint : ∀ j, 1 ≤ j → j < L → Interior a b c (X - j)) (hXL : L ≤ X) :
    ∀ j t, j ≤ L → t = T + j → (p t).val + j = X := by
  have key : ∀ j, j + 1 ≤ L → (p (T + j)).val + j = X ∧ (p (T + j + 1)).val + j + 1 = X := by
    intro j
    induction j with
    | zero =>
      intro _
      subst hT1
      exact ⟨by simpa using h0, by simpa using h1⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2⟩ := ih (by omega)
      have hi : Interior a b c (p (T + j + 1)).val := by
        have := hint (j + 1) (by omega) (by omega)
        unfold Interior at this ⊢; omega
      have := pass hE (T + j) (T + j + 1) (T + j + 1 + 1) rfl rfl (by omega) hi
      rw [show T + (j + 1) = T + j + 1 by omega]
      omega
  intro j t hj ht
  subst ht
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simpa using h0
  · obtain ⟨-, e2⟩ := key (j - 1) (by omega)
    rw [show T + (j - 1) + 1 = T + j by omega] at e2
    omega

theorem run_bwd_up (hE : IsEulerianCircuit (Gamma a b c) x m p) (T X L : ℕ) (hT : T ≤ m)
    (hLT : L ≤ T) (h0 : (p T).val = X) (T1 : ℕ) (hT1 : T1 + 1 = T) (h1 : (p T1).val = X + 1)
    (hint : ∀ j, 1 ≤ j → j < L → Interior a b c (X + j)) :
    ∀ j t, j ≤ L → t + j = T → (p t).val = X + j := by
  have key : ∀ j, j + 1 ≤ L → (p (T - j)).val = X + j ∧ (p (T - j - 1)).val = X + j + 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show T - 0 = T by omega, show T - 1 = T1 by omega]
      exact ⟨by simpa using h0, by simpa using h1⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2⟩ := ih (by omega)
      have hi : Interior a b c (p (T - j - 1)).val := by
        have := hint (j + 1) (by omega) (by omega)
        rw [e2]; unfold Interior at this ⊢; omega
      have := pass hE (T - j - 1 - 1) (T - j - 1) (T - j) (by omega) (by omega) (by omega) hi
      rw [show T - (j + 1) = T - j - 1 by omega]
      omega
  intro j t hj ht
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [show t = T by omega]
    simpa using h0
  · obtain ⟨-, e2⟩ := key (j - 1) (by omega)
    rw [show T - (j - 1) - 1 = t by omega] at e2
    omega

theorem run_bwd_dn (hE : IsEulerianCircuit (Gamma a b c) x m p) (T X L : ℕ) (hT : T ≤ m)
    (hLT : L ≤ T) (h0 : (p T).val = X) (T1 : ℕ) (hT1 : T1 + 1 = T) (h1 : (p T1).val + 1 = X)
    (hint : ∀ j, 1 ≤ j → j < L → Interior a b c (X - j)) (hXL : L ≤ X) :
    ∀ j t, j ≤ L → t + j = T → (p t).val + j = X := by
  have key : ∀ j, j + 1 ≤ L → (p (T - j)).val + j = X ∧ (p (T - j - 1)).val + j + 1 = X := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show T - 0 = T by omega, show T - 1 = T1 by omega]
      exact ⟨by simpa using h0, by simpa using h1⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2⟩ := ih (by omega)
      have hi : Interior a b c (p (T - j - 1)).val := by
        have := hint (j + 1) (by omega) (by omega)
        unfold Interior at this ⊢; omega
      have := pass hE (T - j - 1 - 1) (T - j - 1) (T - j) (by omega) (by omega) (by omega) hi
      rw [show T - (j + 1) = T - j - 1 by omega]
      omega
  intro j t hj ht
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [show t = T by omega]
    simpa using h0
  · obtain ⟨-, e2⟩ := key (j - 1) (by omega)
    rw [show T - (j - 1) - 1 = t by omega] at e2
    omega

end Forced

/-! ### Necessity -/

/-- If `a` is odd, the circuits from the middle of `A` reach `u` and `v` at the same time. -/
theorem not_de_of_odd {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hodd : a % 2 = 1) :
    ¬IsDoublyEulerian (Gamma a b c) := by
  intro hDE
  obtain ⟨h, hah⟩ : ∃ h, a = 2 * h + 1 := ⟨a / 2, by omega⟩
  have key : ∀ (m : ℕ) (p q : ℕ → Fin (a + b + c + 3)),
      IsEulerianCircuit (Gamma a b c) ⟨h + 1, by omega⟩ m p →
      IsEulerianCircuit (Gamma a b c) ⟨h + 1, by omega⟩ m q →
      AreAvoiding (Gamma a b c) m p q → (p 1).val = h → (q 1).val = h + 2 → False := by
    intro m p q hp hq hav hp1 hq1
    have hm := hp.length_eq ha hb hc
    have hp0 : (p 0).val = h + 1 := by rw [hp.start]
    have hq0 : (q 0).val = h + 1 := by rw [hq.start]
    have P := run_dn hp 0 (h + 1) (h + 1) (by omega) hp0 1 (by omega) (by omega)
      (fun j h1 h2 => by unfold Interior; omega) (by omega)
    have Q := run_up hq 0 (h + 1) (h + 1) (by omega) hq0 1 (by omega) (by omega)
      (fun j h1 h2 => by unfold Interior; omega)
    have e1 := P (h + 1) (h + 1) le_rfl (by omega)
    have e2 := Q (h + 1) (h + 1) le_rfl (by omega)
    exact (av_val hav (h + 1) (by omega) (by omega)).2
      (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  obtain ⟨m, p, q, hp, hq, hav⟩ := hDE ⟨h + 1, by omega⟩
  have hm := hp.length_eq ha hb hc
  have hp0 : (p 0).val = h + 1 := by rw [hp.start]
  have hq0 : (q 0).val = h + 1 := by rw [hq.start]
  have V := (av_val hav 1 (by omega) (by omega)).1
  have A := adj_val hp 0 1 rfl (by omega)
  have hA : (p 1).val = h ∨ (p 1).val = h + 2 := by unfold GStep at A; omega
  clear A
  have B := adj_val hq 0 1 rfl (by omega)
  have hB : (q 1).val = h ∨ (q 1).val = h + 2 := by unfold GStep at B; omega
  clear B
  rcases hA with hA | hA
  · exact key m p q hp hq hav hA (by omega)
  · exact key m q p hq hp hav.symm (by omega) hA

section Balance

variable {a b c h m : ℕ} {hs : h + 1 < a + b + c + 3} {p q : ℕ → Fin (a + b + c + 3)}

/-- Start of the balance argument: from `A_{h+1}` the first walker reaches `v` at time `h` and
must then enter `B`; the second walker reaches `u` at time `h + 1`. -/
theorem unbal_front (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hah : a = 2 * h)
    (hp : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m p)
    (hq : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m q) (hav : AreAvoiding (Gamma a b c) m p q)
    (hp1 : (p 1).val = h + 2) (hq1 : (q 1).val = h) :
    (p h).val = a + 1 ∧ (p (h + 1)).val = a + 2 := by
  have hm := hp.length_eq ha hb hc
  have hp0 : (p 0).val = h + 1 := by rw [hp.start]
  have hq0 : (q 0).val = h + 1 := by rw [hq.start]
  have P1 := run_up hp 0 (h + 1) h (by omega) hp0 1 (by omega) (by omega)
    (fun j h1 h2 => by unfold Interior; omega)
  have ePv : (p h).val = a + 1 := by have := P1 h h le_rfl (by omega); omega
  have ePa : (p (h - 1)).val = a := by have := P1 (h - 1) (h - 1) (by omega) (by omega); omega
  have Q1 := run_dn hq 0 (h + 1) (h + 1) (by omega) hq0 1 (by omega) (by omega)
    (fun j h1 h2 => by unfold Interior; omega) (by omega)
  have eQu : (q (h + 1)).val = 0 := by have := Q1 (h + 1) (h + 1) le_rfl (by omega); omega
  refine ⟨ePv, ?_⟩
  have A' : (p (h + 1)).val = a ∨ (p (h + 1)).val = a + 2 ∨ (p (h + 1)).val = 0 ∨
      (p (h + 1)).val = a + b + 2 := by
    have A := adj_val hp h (h + 1) rfl (by omega)
    unfold GStep at A
    omega
  have E := edge_ne hp (h - 1) h h (h + 1) (by omega) rfl (by omega) (by omega) (by omega)
  have V := av_val hav (h + 1) (by omega) (by omega)
  have nw : (p (h + 1)).val ≠ a + b + 2 := fun he =>
    V.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨he, eQu⟩)))))
  have n0 := V.1
  clear V P1 Q1
  omega

/-- The first walker returns to `A_{h+1}` from `u`, so it is at `u` at time `m - h - 1`. -/
theorem unbal_back_p (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hah : a = 2 * h)
    (hp : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m p) (hp1 : (p 1).val = h + 2) :
    (p (h + b + c + 5)).val = 0 := by
  obtain rfl := hp.length_eq ha hb hc
  have hp0 : (p 0).val = h + 1 := by rw [hp.start]
  have hpm : (p (a + b + c + 6)).val = h + 1 := by rw [hp.finish]
  have A' : (p (a + b + c + 5)).val = h ∨ (p (a + b + c + 5)).val = h + 2 := by
    have A := adj_val hp (a + b + c + 5) (a + b + c + 6) rfl le_rfl
    unfold GStep at A
    omega
  have E := edge_ne hp 0 1 (a + b + c + 5) (a + b + c + 6) rfl rfl (by omega) le_rfl (by omega)
  have ePe : (p (a + b + c + 5)).val + 1 = h + 1 := by omega
  clear A' E
  have P3 := run_bwd_dn hp (a + b + c + 6) (h + 1) (h + 1) le_rfl (by omega) hpm (a + b + c + 5)
    rfl ePe (fun j h1 h2 => by unfold Interior; omega) (by omega)
  have := P3 (h + 1) (h + b + c + 5) le_rfl (by omega)
  omega

/-- End of the balance argument: the second walker returns to `A_{h+1}` from `v`, and it arrives
at `v` (time `m - h = h + b + c + 6`) along `B`. -/
theorem unbal_back (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hah : a = 2 * h)
    (hp : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m p)
    (hq : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m q) (hav : AreAvoiding (Gamma a b c) m p q)
    (hp1 : (p 1).val = h + 2) (hq1 : (q 1).val = h) :
    (q (h + b + c + 6)).val = a + 1 ∧ (q (h + b + c + 5)).val = a + 2 := by
  have ePu := unbal_back_p ha hb hc hah hp hp1
  obtain rfl := hp.length_eq ha hb hc
  clear hp
  have hq0 : (q 0).val = h + 1 := by rw [hq.start]
  have hqm : (q (a + b + c + 6)).val = h + 1 := by rw [hq.finish]
  have A' : (q (a + b + c + 5)).val = h ∨ (q (a + b + c + 5)).val = h + 2 := by
    have A := adj_val hq (a + b + c + 5) (a + b + c + 6) rfl le_rfl
    unfold GStep at A
    omega
  have E := edge_ne hq 0 1 (a + b + c + 5) (a + b + c + 6) rfl rfl (by omega) le_rfl (by omega)
  have eQe : (q (a + b + c + 5)).val = h + 1 + 1 := by omega
  clear A' E
  have Q3 := run_bwd_up hq (a + b + c + 6) (h + 1) h le_rfl (by omega) hqm (a + b + c + 5) rfl
    eQe (fun j h1 h2 => by unfold Interior; omega)
  have eQv : (q (h + b + c + 6)).val = a + 1 := by
    have := Q3 h (h + b + c + 6) le_rfl (by omega); omega
  have eQa : (q (h + b + c + 7)).val = a := by
    have := Q3 (h - 1) (h + b + c + 7) (by omega) (by omega); omega
  clear Q3 eQe hqm hq0
  refine ⟨eQv, ?_⟩
  have A' : (q (h + b + c + 5)).val = a ∨ (q (h + b + c + 5)).val = a + 2 ∨
      (q (h + b + c + 5)).val = 0 ∨ (q (h + b + c + 5)).val = a + b + 2 := by
    have A := adj_val hq (h + b + c + 5) (h + b + c + 6) rfl (by omega)
    unfold GStep at A
    omega
  have E := edge_ne hq (h + b + c + 5) (h + b + c + 6) (h + b + c + 6) (h + b + c + 7) rfl rfl
    (by omega) (by omega) (by omega)
  have V := av_val hav (h + b + c + 5) (by omega) (by omega)
  have nw : (q (h + b + c + 5)).val ≠ a + b + 2 := fun he =>
    V.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨he, ePu⟩)))))
  have n0 := V.1
  clear V
  omega

/-- The two traversals of `B` meet in its middle. -/
theorem unbal_key {d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hah : a = 2 * h)
    (hd : b = c + 2 * d) (hd2 : 2 ≤ d)
    (hp : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m p)
    (hq : IsEulerianCircuit (Gamma a b c) ⟨h + 1, hs⟩ m q) (hav : AreAvoiding (Gamma a b c) m p q)
    (hp1 : (p 1).val = h + 2) (hq1 : (q 1).val = h) : False := by
  have hm := hp.length_eq ha hb hc
  obtain ⟨ePv, eP2⟩ := unbal_front ha hb hc hah hp hq hav hp1 hq1
  obtain ⟨eQv, eQ2⟩ := unbal_back ha hb hc hah hp hq hav hp1 hq1
  have P2 := run_up hp h (a + 1) (b + 1) (by omega) ePv (h + 1) rfl (by omega)
    (fun j h1 h2 => by unfold Interior; omega)
  have Q4 := run_bwd_up hq (h + b + c + 6) (a + 1) (b + 1) (by omega) (by omega) eQv
    (h + b + c + 5) rfl (by omega) (fun j h1 h2 => by unfold Interior; omega)
  have e1 := P2 (c + d + 3) (h + (c + d + 3)) (by omega) rfl
  have e2 := Q4 (c + d + 3) (h + (c + d + 3)) (by omega) (by omega)
  exact (av_val hav (h + (c + d + 3)) (by omega) (by omega)).1 (by omega)

end Balance

/-- Balance: if `a` is even and `b ≥ c + 4` with `b ≡ c (mod 2)`, the two circuits from
`A_{a/2+1}` traverse `B` in opposite directions and meet in its middle. -/
theorem not_de_of_unbal {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hae : a % 2 = 0)
    (hbc : b % 2 = c % 2) (hlt : c + 4 ≤ b) : ¬IsDoublyEulerian (Gamma a b c) := by
  intro hDE
  obtain ⟨h, hah⟩ : ∃ h, a = 2 * h := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = c + 2 * d := ⟨(b - c) / 2, by omega⟩
  obtain ⟨m, p, q, hp, hq, hav⟩ := hDE ⟨h + 1, by omega⟩
  have hm := hp.length_eq ha hb hc
  have hp0 : (p 0).val = h + 1 := by rw [hp.start]
  have hq0 : (q 0).val = h + 1 := by rw [hq.start]
  have V := (av_val hav 1 (by omega) (by omega)).1
  have hA : (p 1).val = h ∨ (p 1).val = h + 2 := by
    have A := adj_val hp 0 1 rfl (by omega)
    unfold GStep at A
    omega
  have hB : (q 1).val = h ∨ (q 1).val = h + 2 := by
    have B := adj_val hq 0 1 rfl (by omega)
    unfold GStep at B
    omega
  rcases hA with hA | hA
  · exact unbal_key ha hb hc hah hd (by omega) hq hp hav.symm (by omega) hA
  · exact unbal_key ha hb hc hah hd (by omega) hp hq hav hA (by omega)

/-! ### The three exceptional graphs, by a certified exhaustive search -/

/-- Boolean adjacency on labels. -/
def adjB (a b c x y : ℕ) : Bool := decide (GStep a b c x y ∨ GStep a b c y x)

/-- Whether the edge `{u, v}` occurs between consecutive entries of a reversed walk. -/
def usedB : List ℕ → ℕ → ℕ → Bool
  | x :: y :: r, u, v => (x == u && y == v) || (x == v && y == u) || usedB (y :: r) u v
  | _, _, _ => false

/-- Neighbours of a label. -/
def nbrs (a b c x : ℕ) : List ℕ := (List.range (a + b + c + 3)).filter (adjB a b c x)

/-- Constraint on the positions at time `t + 1`. -/
def okB (a b c s m t x y : ℕ) : Bool :=
  if t + 1 < m then !(x == y) && !adjB a b c x y else x == s && y == s

/-- All one-step extensions of pairs of reversed trails. -/
def extend (a b c s m t : ℕ) (S : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  S.flatMap fun st =>
    ((nbrs a b c (st.1.headD 0)).filter fun x => !usedB st.1 (st.1.headD 0) x).flatMap fun x =>
      ((nbrs a b c (st.2.headD 0)).filter fun y =>
          !usedB st.2 (st.2.headD 0) y && okB a b c s m t x y).map fun y => (x :: st.1, y :: st.2)

/-- Pairs of trails from `s` of length `t` that avoid each other at times `1, …, t`. -/
def level (a b c s m : ℕ) : ℕ → List (List ℕ × List ℕ)
  | 0 => [([s], [s])]
  | t + 1 => extend a b c s m t (level a b c s m t)

/-- The reversed prefix `f t, f (t - 1), …, f 0`. -/
def pre (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [f 0]
  | t + 1 => f (t + 1) :: pre f t

theorem pre_eq (f : ℕ → ℕ) (t : ℕ) : ∃ r, pre f t = f t :: r := by
  cases t with
  | zero => exact ⟨[], rfl⟩
  | succ t => exact ⟨pre f t, rfl⟩

theorem pre_head (f : ℕ → ℕ) (t : ℕ) : (pre f t).headD 0 = f t := by
  cases t <;> rfl

theorem usedB_pre (f : ℕ → ℕ) (u v : ℕ) : ∀ t, usedB (pre f t) u v = true →
    ∃ i < t, (f (i + 1) = u ∧ f i = v) ∨ (f (i + 1) = v ∧ f i = u)
  | 0, h => by simp [pre, usedB] at h
  | t + 1, h => by
    obtain ⟨r, hr⟩ := pre_eq f t
    rw [show pre f (t + 1) = f (t + 1) :: f t :: r by rw [← hr]; rfl] at h
    simp only [usedB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
    · exact ⟨t, by omega, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨t, by omega, Or.inr ⟨h1, h2⟩⟩
    · rw [← hr] at h
      obtain ⟨i, hi, h⟩ := usedB_pre f u v t h
      exact ⟨i, by omega, h⟩

/-- Soundness of the search: every avoiding pair appears in `level`. -/
theorem sound_nat (a b c s m : ℕ) (fp fq : ℕ → ℕ) (hp0 : fp 0 = s) (hq0 : fq 0 = s)
    (hpm : fp m = s) (hqm : fq m = s)
    (hpa : ∀ t < m, fp (t + 1) < a + b + c + 3 ∧ adjB a b c (fp t) (fp (t + 1)) = true)
    (hqa : ∀ t < m, fq (t + 1) < a + b + c + 3 ∧ adjB a b c (fq t) (fq (t + 1)) = true)
    (hpi : ∀ i t, i < t → t < m →
      ¬((fp (i + 1) = fp t ∧ fp i = fp (t + 1)) ∨ (fp (i + 1) = fp (t + 1) ∧ fp i = fp t)))
    (hqi : ∀ i t, i < t → t < m →
      ¬((fq (i + 1) = fq t ∧ fq i = fq (t + 1)) ∨ (fq (i + 1) = fq (t + 1) ∧ fq i = fq t)))
    (hav : ∀ t, 0 < t → t < m → fp t ≠ fq t ∧ adjB a b c (fp t) (fq t) = false) :
    ∀ t ≤ m, (pre fp t, pre fq t) ∈ level a b c s m t := by
  intro t
  induction t with
  | zero => intro _; simp [pre, level, hp0, hq0]
  | succ t ih =>
    intro ht
    have hst := ih (by omega)
    have used_p : usedB (pre fp t) (fp t) (fp (t + 1)) = false := by
      cases h : usedB (pre fp t) (fp t) (fp (t + 1)) with
      | false => rfl
      | true =>
        obtain ⟨i, hi, hh⟩ := usedB_pre fp _ _ t h
        exact absurd hh (hpi i t hi (by omega))
    have used_q : usedB (pre fq t) (fq t) (fq (t + 1)) = false := by
      cases h : usedB (pre fq t) (fq t) (fq (t + 1)) with
      | false => rfl
      | true =>
        obtain ⟨i, hi, hh⟩ := usedB_pre fq _ _ t h
        exact absurd hh (hqi i t hi (by omega))
    have hok : okB a b c s m t (fp (t + 1)) (fq (t + 1)) = true := by
      unfold okB
      split_ifs with h
      · obtain ⟨h1, h2⟩ := hav (t + 1) (by omega) h
        simp [h1, h2]
      · have : t + 1 = m := by omega
        subst this
        simp [hpm, hqm]
    show (fp (t + 1) :: pre fp t, fq (t + 1) :: pre fq t) ∈
      extend a b c s m t (level a b c s m t)
    unfold extend
    rw [List.mem_flatMap]
    refine ⟨(pre fp t, pre fq t), hst, ?_⟩
    dsimp only
    rw [pre_head, pre_head, List.mem_flatMap]
    refine ⟨fp (t + 1), ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, by simp [used_p]⟩
      unfold nbrs
      rw [List.mem_filter, List.mem_range]
      exact ⟨(hpa t (by omega)).1, (hpa t (by omega)).2⟩
    · rw [List.mem_map]
      refine ⟨fq (t + 1), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp [used_q, hok]⟩
      unfold nbrs
      rw [List.mem_filter, List.mem_range]
      exact ⟨(hqa t (by omega)).1, (hqa t (by omega)).2⟩

/-- If the search from `x` comes back empty, there is no avoiding pair from `x`. -/
theorem no_pair_of_level {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : Fin (a + b + c + 3)) (s : ℕ) (hs : x.val = s)
    (hlev : level a b c s (a + b + c + 6) (a + b + c + 6) = []) :
    ¬HasAvoidingPairAt (Gamma a b c) x := by
  subst hs
  rintro ⟨m, p, q, hp, hq, hav⟩
  obtain rfl := hp.length_eq ha hb hc
  have bridge_adj : ∀ {r : ℕ → Fin (a + b + c + 3)},
      IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) r →
      ∀ t < a + b + c + 6, (r (t + 1)).val < a + b + c + 3 ∧
        adjB a b c (r t).val (r (t + 1)).val = true := fun {r} hr t ht =>
    ⟨(r (t + 1)).isLt, by unfold adjB; exact decide_eq_true (hr.adj t ht)⟩
  have bridge_inj : ∀ {r : ℕ → Fin (a + b + c + 3)},
      IsEulerianCircuit (Gamma a b c) x (a + b + c + 6) r → ∀ i t, i < t → t < a + b + c + 6 →
      ¬(((r (i + 1)).val = (r t).val ∧ (r i).val = (r (t + 1)).val) ∨
        ((r (i + 1)).val = (r (t + 1)).val ∧ (r i).val = (r t).val)) := by
    intro r hr i t hit htm h
    apply edge_ne hr i (i + 1) t (t + 1) rfl rfl (by omega) (by omega) (by omega)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have hmem := sound_nat a b c x.val (a + b + c + 6) (fun i => (p i).val) (fun i => (q i).val)
    (congrArg Fin.val hp.start) (congrArg Fin.val hq.start) (congrArg Fin.val hp.finish)
    (congrArg Fin.val hq.finish) (bridge_adj hp) (bridge_adj hq) (bridge_inj hp) (bridge_inj hq)
    (fun t h0 h1 => ⟨fun h => (hav t h0 h1).1 (Fin.ext h),
      by unfold adjB; exact decide_eq_false (hav t h0 h1).2⟩) _ le_rfl
  rw [hlev] at hmem
  simp at hmem

theorem not_de_222 : ¬IsDoublyEulerian (Gamma 2 2 2) := fun h =>
  no_pair_of_level (by norm_num) (by norm_num) (by norm_num) ⟨1, by norm_num⟩ 1 rfl
    (by decide +kernel) (h _)

theorem not_de_224 : ¬IsDoublyEulerian (Gamma 2 2 4) := fun h =>
  no_pair_of_level (by norm_num) (by norm_num) (by norm_num) ⟨8, by norm_num⟩ 8 rfl
    (by decide +kernel) (h _)

theorem not_de_244 : ¬IsDoublyEulerian (Gamma 2 4 4) := fun h =>
  no_pair_of_level (by norm_num) (by norm_num) (by norm_num) ⟨5, by norm_num⟩ 5 rfl
    (by decide +kernel) (h _)

/-! ### Main theorems -/

theorem necessity {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hDE : IsDoublyEulerian (Gamma a b c)) : Reg a b c := by
  have d1 : IsDoublyEulerian (Gamma b c a) := hDE.map (rotIso a b c)
  have d2 : IsDoublyEulerian (Gamma c a b) := d1.map (rotIso b c a)
  have d3 : IsDoublyEulerian (Gamma a c b) := hDE.map (reflIso a b c)
  have d4 : IsDoublyEulerian (Gamma b a c) := d1.map (reflIso b c a)
  have d5 : IsDoublyEulerian (Gamma c b a) := d2.map (reflIso c a b)
  have pa : a % 2 = 0 := by
    by_contra hne; exact not_de_of_odd ha hb hc (by omega) hDE
  have pb : b % 2 = 0 := by
    by_contra hne; exact not_de_of_odd hb hc ha (by omega) d1
  have pc : c % 2 = 0 := by
    by_contra hne; exact not_de_of_odd hc ha hb (by omega) d2
  have i1 : b ≤ c + 2 := by
    by_contra hne; exact not_de_of_unbal ha hb hc pa (by omega) (by omega) hDE
  have i2 : c ≤ b + 2 := by
    by_contra hne; exact not_de_of_unbal ha hc hb pa (by omega) (by omega) d3
  have i3 : c ≤ a + 2 := by
    by_contra hne; exact not_de_of_unbal hb hc ha pb (by omega) (by omega) d1
  have i4 : a ≤ c + 2 := by
    by_contra hne; exact not_de_of_unbal hb ha hc pb (by omega) (by omega) d4
  have i5 : a ≤ b + 2 := by
    by_contra hne; exact not_de_of_unbal hc ha hb pc (by omega) (by omega) d2
  have i6 : b ≤ a + 2 := by
    by_contra hne; exact not_de_of_unbal hc hb ha pc (by omega) (by omega) d5
  have h4 : 4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c := by
    by_contra hcon
    have ha' : a = 2 ∨ a = 4 := by omega
    have hb' : b = 2 ∨ b = 4 := by omega
    have hc' : c = 2 ∨ c = 4 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact not_de_222 hDE
    · exact not_de_224 hDE
    · exact not_de_224 d2
    · exact not_de_244 hDE
    · exact not_de_224 d1
    · exact not_de_244 d1
    · exact not_de_244 d2
    · omega
  exact ⟨pa, pb, pc, h4.1, h4.2.1, h4.2.2, i5, i6, i1, i2, i4, i3⟩

/-- **Problem 6.8, main part.** For `a, b, c ≥ 1`, `Γ(a, b, c)` is doubly Eulerian iff `a`, `b`, `c`
are even, the smallest is at least `4`, and the largest exceeds the smallest by at most `2`. -/
theorem isDoublyEulerian_gamma_iff {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsDoublyEulerian (Gamma a b c) ↔
      Even a ∧ Even b ∧ Even c ∧ 4 ≤ min a (min b c) ∧
        max a (max b c) - min a (min b c) ≤ 2 := by
  simp only [Nat.even_iff]
  constructor
  · intro h
    have := necessity ha hb hc h
    unfold Reg at this
    omega
  · intro h
    exact fun x => suff (by unfold Reg; omega) x

theorem isDoublyEulerian_gamma_iff_sorted {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    IsDoublyEulerian (Gamma a b c) ↔
      a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ 4 ≤ a ∧ c ≤ a + 2 := by
  rw [isDoublyEulerian_gamma_iff ha (by omega) (by omega), Nat.even_iff, Nat.even_iff,
    Nat.even_iff]
  constructor <;> intro h <;> omega

/-- No `Γ(a, b, c)` of even order or of order at most `13` is doubly Eulerian. -/
theorem not_isDoublyEulerian_gamma_of_order {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : Even (a + b + c + 3) ∨ a + b + c + 3 ≤ 13) : ¬IsDoublyEulerian (Gamma a b c) := by
  rw [isDoublyEulerian_gamma_iff ha hb hc, Nat.even_iff, Nat.even_iff, Nat.even_iff]
  rw [Nat.even_iff] at h
  omega

/-- The doubly Eulerian `Γ` of order `6k + 3`, `6k + 5` and `6k + 7` (`k ≥ 2`). -/
theorem doublyEulerian_gamma_family (k : ℕ) (hk : 2 ≤ k) :
    IsDoublyEulerian (Gamma (2 * k) (2 * k) (2 * k)) ∧
      IsDoublyEulerian (Gamma (2 * k) (2 * k) (2 * k + 2)) ∧
      IsDoublyEulerian (Gamma (2 * k) (2 * k + 2) (2 * k + 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (isDoublyEulerian_gamma_iff_sorted (by omega) (by omega) (by omega)).2 (by omega)

/-- **Problem 6.8, existence part.** Some `Γ(a, b, c)` of order `n` is doubly Eulerian iff `n` is odd
and `n ≥ 15`. -/
theorem exists_doublyEulerian_gamma_iff (n : ℕ) :
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c + 3 = n ∧ IsDoublyEulerian (Gamma a b c)) ↔
      Odd n ∧ 15 ≤ n := by
  rw [Nat.odd_iff]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hn, h⟩
    rw [isDoublyEulerian_gamma_iff ha hb hc, Nat.even_iff, Nat.even_iff, Nat.even_iff] at h
    omega
  · rintro ⟨h1, h2⟩
    rcases (by omega : (n - 3) % 6 = 0 ∨ (n - 3) % 6 = 2 ∨ (n - 3) % 6 = 4) with r | r | r
    · exact ⟨2 * ((n - 3) / 6), 2 * ((n - 3) / 6), 2 * ((n - 3) / 6), by omega, by omega,
        by omega, by omega,
        (isDoublyEulerian_gamma_iff_sorted (by omega) (by omega) (by omega)).2 (by omega)⟩
    · exact ⟨2 * ((n - 3) / 6), 2 * ((n - 3) / 6), 2 * ((n - 3) / 6) + 2, by omega, by omega,
        by omega, by omega,
        (isDoublyEulerian_gamma_iff_sorted (by omega) (by omega) (by omega)).2 (by omega)⟩
    · exact ⟨2 * ((n - 3) / 6), 2 * ((n - 3) / 6) + 2, 2 * ((n - 3) / 6) + 2, by omega,
        by omega, by omega, by omega,
        (isDoublyEulerian_gamma_iff_sorted (by omega) (by omega) (by omega)).2 (by omega)⟩

/-- **Uniqueness.** For odd `n ≥ 15` exactly one sorted triple `a ≤ b ≤ c` with
`a + b + c + 3 = n` gives a doubly Eulerian `Γ(a, b, c)`. -/
theorem existsUnique_doublyEulerian_gamma {n : ℕ} (hn : Odd n) (h15 : 15 ≤ n) :
    ∃! t : ℕ × ℕ × ℕ, 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 + 3 = n ∧
      IsDoublyEulerian (Gamma t.1 t.2.1 t.2.2) := by
  rw [Nat.odd_iff] at hn
  have uniq : ∀ t : ℕ × ℕ × ℕ, (1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 + t.2.1 + t.2.2 + 3 = n ∧ IsDoublyEulerian (Gamma t.1 t.2.1 t.2.2)) →
      t.1 % 2 = 0 ∧ t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0 ∧ 4 ≤ t.1 ∧ t.2.2 ≤ t.1 + 2 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 + 3 = n := by
    rintro t ⟨h1, h2, h3, h4, h5⟩
    have := (isDoublyEulerian_gamma_iff_sorted h1 h2 h3).1 h5
    omega
  have mk : ∀ x y z : ℕ, 1 ≤ x → x ≤ y → y ≤ z → x + y + z + 3 = n → x % 2 = 0 → y % 2 = 0 →
      z % 2 = 0 → 4 ≤ x → z ≤ x + 2 → ∃! t : ℕ × ℕ × ℕ, 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧
        t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 + 3 = n ∧ IsDoublyEulerian (Gamma t.1 t.2.1 t.2.2) := by
    intro x y z h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨(x, y, z), ⟨h1, h2, h3, h4,
      (isDoublyEulerian_gamma_iff_sorted h1 h2 h3).2 ⟨h5, h6, h7, h8, h9⟩⟩, ?_⟩
    rintro ⟨x', y', z'⟩ ht
    have := uniq _ ht
    simp only at this
    simp only [Prod.mk.injEq]
    omega
  rcases (by omega : (n - 3) % 6 = 0 ∨ (n - 3) % 6 = 2 ∨ (n - 3) % 6 = 4) with r | r | r
  · exact mk (2 * ((n - 3) / 6)) (2 * ((n - 3) / 6)) (2 * ((n - 3) / 6)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact mk (2 * ((n - 3) / 6)) (2 * ((n - 3) / 6)) (2 * ((n - 3) / 6) + 2) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact mk (2 * ((n - 3) / 6)) (2 * ((n - 3) / 6) + 2) (2 * ((n - 3) / 6) + 2) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end ErskineDoublyEulerianGamma
