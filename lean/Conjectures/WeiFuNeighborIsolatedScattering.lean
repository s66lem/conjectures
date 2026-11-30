import Mathlib

/-!
# Wei–Fu Conjecture 2.10 on the neighbor-isolated scattering number is false

Z. Wei, W. Fu, *Neighbor-isolated scattering number of graphs*, Utilitas Math. 126 (2026)
159–169, doi:10.61091/um126-07.

For a vertex set `S` (a *subversion strategy*) the survival subgraph is `G/S = G - N[S]`,
where `N[S] = S ∪ N(S)`. The paper defines, for a connected non-complete graph `G`,
`NIS(G) = max { i(G/S) - |S| : i(G/S) ≥ 1 }` over cut strategies `S` such that every component
of `G/S` is a clique, where `i(G/S)` is the number of components.

Conjecture 2.10: if `G` is connected, non-complete and of order `n`, then
`NIS(G) ≥ 2 - ⌊√n⌋` when `⌊√n⌋² ≤ n < ⌊√n⌋⌈√n⌉`, and `NIS(G) ≥ 2 - ⌈√n⌉` when
`⌊√n⌋⌈√n⌉ ≤ n < ⌈√n⌉²`.

The windmill of hexagons `W q = K₁ ∨ q C₆` has order `6q + 1` and `NIS (W q) = -q`
(`NIS_W`), which is below the conjectured bound for every `q ≥ 3`
(`wei_fu_conjecture_2_10_false_infinite`); `W 3` (`n = 19`) gives `-3 < -2`
(`wei_fu_conjecture_2_10_false_n19`, `not_conjecture_2_10`).
-/

namespace WeiFuNeighborIsolatedScattering

open SimpleGraph Finset

section General

variable {V : Type*}

/-- The closed neighbourhood `N[S] = S ∪ N(S)`. -/
def closedNbhd (G : SimpleGraph V) (S : Finset V) : Set V :=
  {v | v ∈ S ∨ ∃ s ∈ S, G.Adj s v}

/-- The vertex set `V \ N[S]` of the survival subgraph `G/S`. -/
def survivalSet (G : SimpleGraph V) (S : Finset V) : Set V :=
  (closedNbhd G S)ᶜ

/-- The survival subgraph `G/S = G - N[S]`. -/
abbrev survivalGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph (survivalSet G S) :=
  G.induce (survivalSet G S)

/-- `S` is admissible: `G/S` is nonempty and each of its connected components is a clique. -/
def IsAdmissible (G : SimpleGraph V) (S : Finset V) : Prop :=
  (survivalSet G S).Nonempty ∧
    ∀ C : (survivalGraph G S).ConnectedComponent, (survivalGraph G S).IsClique C.supp

/-- The paper's cut strategy: `G/S` is disconnected, a clique, or empty. -/
def IsCutStrategy (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ (survivalGraph G S).Connected ∨ G.IsClique (survivalSet G S) ∨ survivalSet G S = ∅

/-- The number `i(G/S)` of connected components of `G/S`. -/
noncomputable def compCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (survivalGraph G S).ConnectedComponent

/-- The quantity `i(G/S) - |S|`. -/
noncomputable def nisValue (G : SimpleGraph V) (S : Finset V) : ℤ :=
  (compCount G S : ℤ) - S.card

open Classical in
/-- `NIS(G)`: the maximum of `i(G/S) - |S|` over admissible `S` (`⊥` if there is none). -/
noncomputable def NIS [Fintype V] (G : SimpleGraph V) : WithBot ℤ :=
  (Finset.univ.filter fun S : Finset V => IsAdmissible G S).sup
    fun S => ((nisValue G S : ℤ) : WithBot ℤ)

variable {G : SimpleGraph V} {S : Finset V}

theorem mem_survivalSet {v : V} :
    v ∈ survivalSet G S ↔ ¬ (v ∈ S ∨ ∃ s ∈ S, G.Adj s v) := Iff.rfl

theorem survival_adj {u v : survivalSet G S} :
    (survivalGraph G S).Adj u v ↔ G.Adj u v := Iff.rfl

theorem le_NIS [Fintype V] (h : IsAdmissible G S) : ((nisValue G S : ℤ) : WithBot ℤ) ≤ NIS G := by
  unfold NIS
  exact Finset.le_sup (f := fun S => ((nisValue G S : ℤ) : WithBot ℤ)) (by simpa using h)

theorem NIS_le [Fintype V] {b : WithBot ℤ} (h : ∀ S, IsAdmissible G S → ((nisValue G S : ℤ) : WithBot ℤ) ≤ b) :
    NIS G ≤ b := by
  unfold NIS
  exact Finset.sup_le fun S hS => h S (by simpa using hS)

/-- Components are cliques iff any two distinct mutually reachable survivors are adjacent. -/
theorem isAdmissible_iff : IsAdmissible G S ↔ (survivalSet G S).Nonempty ∧
    ∀ u v : survivalSet G S, (survivalGraph G S).Reachable u v → u ≠ v → G.Adj u v := by
  unfold IsAdmissible
  refine and_congr_right fun _ => ⟨fun h u v huv hne => ?_, fun h C u hu v hv hne => ?_⟩
  · exact h ((survivalGraph G S).connectedComponentMk u) ((ConnectedComponent.mem_supp_iff _ _).2 rfl)
      ((ConnectedComponent.mem_supp_iff _ _).2 (ConnectedComponent.sound huv).symm) hne
  · rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact h u v (ConnectedComponent.exact (hu.trans hv.symm)) hne

theorem IsAdmissible.adj_of_adj_adj (h : IsAdmissible G S) {u v w : V}
    (hu : u ∈ survivalSet G S) (hv : v ∈ survivalSet G S) (hw : w ∈ survivalSet G S)
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) : G.Adj u w :=
  (isAdmissible_iff.1 h).2 ⟨u, hu⟩ ⟨w, hw⟩
    ((Adj.reachable (G := survivalGraph G S) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv).trans
      (Adj.reachable (G := survivalGraph G S) (u := ⟨v, hv⟩) (v := ⟨w, hw⟩) hvw))
    fun e => huw (congrArg Subtype.val e)

theorem eq_or_adj_of_walk
    (h : ∀ u v w : survivalSet G S, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w)
    {u v : survivalSet G S} (p : (survivalGraph G S).Walk u v) : u = v ∨ G.Adj u v := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c hab _ ih =>
    rcases ih with rfl | hbc
    · exact Or.inr hab
    · by_cases hac : a = c
      · exact Or.inl hac
      · exact Or.inr (h a b c hab hbc hac)

/-- Equivalent form: `G/S` is nonempty and has no induced path on three vertices. -/
theorem isAdmissible_iff_p3Free : IsAdmissible G S ↔ (survivalSet G S).Nonempty ∧
    ∀ u ∈ survivalSet G S, ∀ v ∈ survivalSet G S, ∀ w ∈ survivalSet G S,
      G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  refine ⟨fun h => ⟨h.1, fun u hu v hv w hw => h.adj_of_adj_adj hu hv hw⟩, fun ⟨hne, h⟩ => ?_⟩
  refine isAdmissible_iff.2 ⟨hne, fun u v huv huv' => ?_⟩
  obtain ⟨p⟩ := huv
  refine (eq_or_adj_of_walk (fun a b c hab hbc hac => ?_) p).resolve_left huv'
  exact h a a.2 b b.2 c c.2 hab hbc fun e => hac (Subtype.ext e)

/-- Equivalent form matching the paper word for word: `S` is a cut strategy, every component of
`G/S` is a clique, and `i(G/S) ≥ 1`. -/
theorem isAdmissible_iff_paper [Finite V] : IsAdmissible G S ↔ IsCutStrategy G S ∧
    (∀ C : (survivalGraph G S).ConnectedComponent, (survivalGraph G S).IsClique C.supp) ∧
    1 ≤ compCount G S := by
  constructor
  · intro h
    refine ⟨?_, h.2, ?_⟩
    · by_cases hc : (survivalGraph G S).Connected
      · refine Or.inr (Or.inl fun u hu v hv hne => ?_)
        exact (isAdmissible_iff.1 h).2 ⟨u, hu⟩ ⟨v, hv⟩ (hc.preconnected _ _)
          fun e => hne (congrArg Subtype.val e)
      · exact Or.inl hc
    · obtain ⟨v, hv⟩ := h.1
      have : Nonempty (survivalGraph G S).ConnectedComponent :=
        ⟨(survivalGraph G S).connectedComponentMk ⟨v, hv⟩⟩
      exact Nat.card_pos
  · rintro ⟨-, hcl, hpos⟩
    refine ⟨?_, hcl⟩
    obtain ⟨c⟩ := (Nat.card_pos_iff.1 hpos).1
    obtain ⟨⟨v, hv⟩, -⟩ := Quot.exists_rep c
    exact ⟨v, hv⟩

section Iso

variable {V' : Type*} {H : SimpleGraph V'}

theorem mem_survivalSet_map (e : G ≃g H) (S : Finset V) (v : V) :
    v ∈ survivalSet G S ↔ e v ∈ survivalSet H (S.map e.toEquiv.toEmbedding) := by
  rw [mem_survivalSet, mem_survivalSet]
  refine not_congr ⟨?_, ?_⟩
  · rintro (h | ⟨s, hs, hadj⟩)
    · exact Or.inl (Finset.mem_map_of_mem e.toEquiv.toEmbedding h)
    · exact Or.inr ⟨e s, Finset.mem_map_of_mem e.toEquiv.toEmbedding hs, e.map_adj_iff.2 hadj⟩
  · rintro (h | ⟨s, hs, hadj⟩)
    · exact Or.inl ((Finset.mem_map' e.toEquiv.toEmbedding).1 h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hs
      exact Or.inr ⟨a, ha, (e.map_adj_iff (v := a) (w := v)).1 hadj⟩

/-- A graph isomorphism induces an isomorphism of survival subgraphs. -/
def survivalIso (e : G ≃g H) (S : Finset V) :
    survivalGraph G S ≃g survivalGraph H (S.map e.toEquiv.toEmbedding) where
  toEquiv := e.toEquiv.subtypeEquiv fun v => mem_survivalSet_map e S v
  map_rel_iff' := fun {a b} => e.map_adj_iff (v := a.1) (w := b.1)

theorem isAdmissible_map (e : G ≃g H) (h : IsAdmissible G S) :
    IsAdmissible H (S.map e.toEquiv.toEmbedding) := by
  obtain ⟨⟨v, hv⟩, hcl⟩ := isAdmissible_iff.1 h
  refine isAdmissible_iff.2 ⟨⟨e v, (mem_survivalSet_map e S v).1 hv⟩, fun u' w' hr hne => ?_⟩
  obtain ⟨u, rfl⟩ := (survivalIso e S).surjective u'
  obtain ⟨w, rfl⟩ := (survivalIso e S).surjective w'
  have hr' : (survivalGraph G S).Reachable u w := Iso.reachable_iff.1 hr
  exact e.map_adj_iff.2 (hcl u w hr' fun h => hne (by rw [h]))

theorem nisValue_map (e : G ≃g H) (S : Finset V) :
    nisValue H (S.map e.toEquiv.toEmbedding) = nisValue G S := by
  unfold nisValue compCount
  rw [Finset.card_map, Nat.card_congr (survivalIso e S).connectedComponentEquiv.symm]

theorem NIS_le_of_iso [Fintype V] [Fintype V'] (e : G ≃g H) : NIS G ≤ NIS H :=
  NIS_le fun S hS => nisValue_map e S ▸ le_NIS (isAdmissible_map e hS)

theorem NIS_eq_of_iso [Fintype V] [Fintype V'] (e : G ≃g H) : NIS G = NIS H :=
  le_antisymm (NIS_le_of_iso e) (NIS_le_of_iso e.symm)

theorem ne_top_of_iso (e : G ≃g H) (hG : G ≠ ⊤) : H ≠ ⊤ := by
  intro hH
  apply hG
  ext x y
  rw [top_adj]
  refine ⟨G.ne_of_adj, fun hxy => ?_⟩
  have h1 : (⊤ : SimpleGraph V').Adj (e x) (e y) := (top_adj _ _).2 (e.injective.ne hxy)
  rw [← hH] at h1
  exact e.map_adj_iff.1 h1

end Iso

end General

/-! ### The conjectured bound -/

/-- `⌈√n⌉`. -/
def ceilSqrt (n : ℕ) : ℕ :=
  if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1

theorem ceilSqrt_le_iff {n m : ℕ} : ceilSqrt n ≤ m ↔ n ≤ m * m := by
  constructor
  · intro h
    refine le_trans ?_ (Nat.mul_le_mul h h)
    unfold ceilSqrt
    split_ifs with hs
    · exact hs.ge
    · exact (Nat.lt_succ_sqrt n).le
  · intro h
    unfold ceilSqrt
    split_ifs with hs
    · exact (Nat.sqrt_le_sqrt h).trans (Nat.sqrt_eq m).le
    · by_contra hc
      have hm : m ≤ Nat.sqrt n := by omega
      exact hs (le_antisymm (Nat.sqrt_le n) (h.trans (Nat.mul_le_mul hm hm)))

theorem sqrt_le_ceilSqrt (n : ℕ) : Nat.sqrt n ≤ ceilSqrt n := by
  unfold ceilSqrt; split_ifs <;> omega

/-- The lower bound of Conjecture 2.10 for order `n`: `2 - ⌊√n⌋` if
`⌊√n⌋² ≤ n < ⌊√n⌋⌈√n⌉`, and `2 - ⌈√n⌉` otherwise. For a perfect square `n = m²` both ranges of
the paper are empty and both formulas give `2 - m`, which is the value used. -/
def conjBound (n : ℕ) : ℤ :=
  if Nat.sqrt n * Nat.sqrt n ≤ n ∧ n < Nat.sqrt n * ceilSqrt n then 2 - (Nat.sqrt n : ℤ)
  else 2 - (ceilSqrt n : ℤ)

theorem conjBound_of_lower {n : ℕ} (h1 : Nat.sqrt n * Nat.sqrt n ≤ n)
    (h2 : n < Nat.sqrt n * ceilSqrt n) : conjBound n = 2 - Nat.sqrt n := by
  rw [conjBound, if_pos ⟨h1, h2⟩]

theorem conjBound_of_upper {n : ℕ} (h1 : Nat.sqrt n * ceilSqrt n ≤ n) :
    conjBound n = 2 - ceilSqrt n := by
  rw [conjBound, if_neg fun h => absurd h.2 (not_lt.2 h1)]

theorem conjBound_sq (m : ℕ) : conjBound (m * m) = 2 - m := by
  simp [conjBound, ceilSqrt, Nat.sqrt_eq]

theorem conjBound_ge (n : ℕ) : 2 - (ceilSqrt n : ℤ) ≤ conjBound n := by
  have := sqrt_le_ceilSqrt n
  unfold conjBound
  split_ifs <;> omega

theorem sqrt_19 : Nat.sqrt 19 = 4 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm

theorem conjBound_19 : conjBound 19 = -2 := by
  have hc : ceilSqrt 19 = 5 := by simp [ceilSqrt, sqrt_19]
  rw [conjBound_of_lower] <;> simp [sqrt_19, hc]

/-- Conjecture 2.10 as stated, for graphs on `Fin n`. -/
def Conjecture_2_10 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G ≠ ⊤ →
    (Nat.sqrt n * Nat.sqrt n ≤ n ∧ n < Nat.sqrt n * ceilSqrt n →
        (((2 - Nat.sqrt n : ℤ)) : WithBot ℤ) ≤ NIS G) ∧
      (Nat.sqrt n * ceilSqrt n ≤ n ∧ n < ceilSqrt n * ceilSqrt n →
        (((2 - ceilSqrt n : ℤ)) : WithBot ℤ) ≤ NIS G)

/-! ### The hexagon lemma -/

/-- The vertices of `C₆ = ZMod 6` outside the closed neighbourhood of `T`. -/
def hexSurv (T : Finset (ZMod 6)) : Finset (ZMod 6) :=
  Finset.univ.filter fun x => x ∉ T ∧ x - 1 ∉ T ∧ x + 1 ∉ T

/-- In `C₆`, if `C₆ - N[T]` has no three consecutive vertices (equivalently, no induced `P₃`),
then `T ≠ ∅`, the survivors are pairwise adjacent (at most one component), and a survivor forces
`|T| ≥ 2`. Hence the survivors have at most `|T| - 1` components. -/
theorem hexagon_lemma : ∀ T : Finset (ZMod 6),
    (∀ x, ¬ (x ∈ hexSurv T ∧ x + 1 ∈ hexSurv T ∧ x + 2 ∈ hexSurv T)) →
      T.Nonempty ∧ (∀ x ∈ hexSurv T, ∀ y ∈ hexSurv T, x ≠ y → y = x + 1 ∨ x = y + 1) ∧
        ((hexSurv T).Nonempty → 2 ≤ T.card) := by
  decide +kernel

theorem hexSurv_zero_one : hexSurv {0, 1} = {3, 4} := by decide +kernel

theorem hexFacts : ∀ x : ZMod 6,
    x + 2 = x + 1 + 1 ∧ x ≠ x + 2 ∧ ¬ (x + 2 = x + 1 ∨ x = x + 2 + 1) := by
  decide +kernel

theorem threeFour : ∀ x y : ZMod 6, (x = 3 ∨ x = 4) → (y = 3 ∨ y = 4) → x ≠ y →
    y = x + 1 ∨ x = y + 1 := by
  decide +kernel

/-! ### The windmill of hexagons `W q = K₁ ∨ q C₆` -/

/-- Adjacency of `W q`: hub `none`; hexagon `j` has vertices `some (j, a)` in cyclic order. -/
def wAdj (q : ℕ) : Option (Fin q × ZMod 6) → Option (Fin q × ZMod 6) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some (i, a), some (j, b) => i = j ∧ (b = a + 1 ∨ a = b + 1)

/-- The windmill of hexagons `K₁ ∨ q C₆`, of order `6q + 1`. -/
def W (q : ℕ) : SimpleGraph (Option (Fin q × ZMod 6)) where
  Adj := wAdj q
  symm := ⟨fun x y h => by
    rcases x with _ | ⟨i, a⟩ <;> rcases y with _ | ⟨j, b⟩
    · exact h
    · exact True.intro
    · exact True.intro
    · obtain ⟨h1, h2⟩ := h
      exact And.intro h1.symm h2.symm⟩
  loopless := ⟨fun x h => by
    rcases x with _ | ⟨i, a⟩
    · exact h
    · obtain ⟨-, h2⟩ := h
      revert h2 a
      decide +kernel⟩

variable {q : ℕ}

@[simp] theorem W_adj_none_some (p : Fin q × ZMod 6) : (W q).Adj none (some p) := True.intro

@[simp] theorem W_adj_some_none (p : Fin q × ZMod 6) : (W q).Adj (some p) none := True.intro

theorem W_adj_some_some {i j : Fin q} {a b : ZMod 6} :
    (W q).Adj (some (i, a)) (some (j, b)) ↔ i = j ∧ (b = a + 1 ∨ a = b + 1) := Iff.rfl

theorem W_card (q : ℕ) : Fintype.card (Option (Fin q × ZMod 6)) = 6 * q + 1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring

theorem W_connected (q : ℕ) : (W q).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨none, fun v => ?_⟩
  rcases v with _ | p
  · exact Reachable.rfl
  · exact (W_adj_none_some p).reachable

theorem W_not_complete (hq : 0 < q) : W q ≠ ⊤ := by
  intro h
  have hne : (some (⟨0, hq⟩, 0) : Option (Fin q × ZMod 6)) ≠ some (⟨0, hq⟩, 3) :=
    fun e => absurd (congrArg Prod.snd (Option.some.inj e)) (show ¬ ((0 : ZMod 6) = 3) by decide)
  have hadj : (W q).Adj (some (⟨0, hq⟩, 0)) (some (⟨0, hq⟩, 3)) := by
    rw [h]; exact (top_adj _ _).2 hne
  exact absurd (W_adj_some_some.1 hadj).2 (by decide)

/-- The indices `a` with `some (j, a) ∈ S` (the trace `T_j` of `S` on hexagon `j`). -/
def fiber (S : Finset (Option (Fin q × ZMod 6))) (j : Fin q) : Finset (ZMod 6) :=
  Finset.univ.filter fun a => some (j, a) ∈ S

/-- Hexagons that keep a survivor. -/
def liveIdx (S : Finset (Option (Fin q × ZMod 6))) : Finset (Fin q) :=
  Finset.univ.filter fun j => (hexSurv (fiber S j)).Nonempty

/-- Hexagon index of a vertex; the hub is sent to `j₀`. -/
def hexIdx (j₀ : Fin q) (v : Option (Fin q × ZMod 6)) : Fin q :=
  (v.map Prod.fst).getD j₀

theorem hub_not_mem {S : Finset (Option (Fin q × ZMod 6))} (hS : IsAdmissible (W q) S) :
    none ∉ S := by
  intro hn
  obtain ⟨v, hv⟩ := hS.1
  rcases v with _ | p
  · exact mem_survivalSet.1 hv (Or.inl hn)
  · exact mem_survivalSet.1 hv (Or.inr ⟨none, hn, W_adj_none_some p⟩)

theorem hub_not_survival {S : Finset (Option (Fin q × ZMod 6))} {p : Fin q × ZMod 6}
    (hp : some p ∈ S) : none ∉ survivalSet (W q) S :=
  fun h => mem_survivalSet.1 h (Or.inr ⟨some p, hp, W_adj_some_none p⟩)

theorem mem_survival_some_iff {S : Finset (Option (Fin q × ZMod 6))} (hn : none ∉ S)
    {j : Fin q} {x : ZMod 6} :
    some (j, x) ∈ survivalSet (W q) S ↔ x ∈ hexSurv (fiber S j) := by
  simp only [hexSurv, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_survivalSet]
  constructor
  · intro h
    refine ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr ⟨_, h2, ?_⟩),
      fun h3 => h (Or.inr ⟨_, h3, ?_⟩)⟩
    · exact W_adj_some_some.2 ⟨rfl, Or.inl (sub_add_cancel x 1).symm⟩
    · exact W_adj_some_some.2 ⟨rfl, Or.inr rfl⟩
  · rintro ⟨h1, h2, h3⟩ (h | ⟨s, hs, hadj⟩)
    · exact h1 h
    · rcases s with _ | ⟨i, a⟩
      · exact hn hs
      · obtain ⟨rfl, h | h⟩ := W_adj_some_some.1 hadj
        · subst h
          exact h2 (by simpa using hs)
        · subst h
          exact h3 hs

/-- Each hexagon of an admissible `S` satisfies the hypothesis of the hexagon lemma. -/
theorem hex_of_admissible {S : Finset (Option (Fin q × ZMod 6))} (hS : IsAdmissible (W q) S)
    (hn : none ∉ S) (j : Fin q) :
    (fiber S j).Nonempty ∧
      (∀ x ∈ hexSurv (fiber S j), ∀ y ∈ hexSurv (fiber S j), x ≠ y → y = x + 1 ∨ x = y + 1) ∧
      ((hexSurv (fiber S j)).Nonempty → 2 ≤ (fiber S j).card) := by
  refine hexagon_lemma _ fun x ⟨h0, h1, h2⟩ => ?_
  obtain ⟨e1, e2, e3⟩ := hexFacts x
  have hadj := hS.adj_of_adj_adj ((mem_survival_some_iff hn).2 h0)
    ((mem_survival_some_iff hn).2 h1) ((mem_survival_some_iff hn).2 h2)
    (W_adj_some_some.2 ⟨rfl, Or.inl rfl⟩) (W_adj_some_some.2 ⟨rfl, Or.inl e1⟩)
    fun he => e2 (congrArg Prod.snd (Option.some.inj he))
  exact e3 (W_adj_some_some.1 hadj).2

theorem hexIdx_eq_of_walk {S : Finset (Option (Fin q × ZMod 6))}
    (h : none ∉ survivalSet (W q) S) (j₀ : Fin q) {u v : survivalSet (W q) S}
    (p : (survivalGraph (W q) S).Walk u v) : hexIdx j₀ u.1 = hexIdx j₀ v.1 := by
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rw [← ih]
    obtain ⟨_ | ⟨i, x⟩, ha⟩ := a
    · exact absurd ha h
    obtain ⟨_ | ⟨k, y⟩, hb⟩ := b
    · exact absurd hb h
    exact (W_adj_some_some.1 (survival_adj.1 hab)).1

/-- The hexagon index of a component of `W q / S` (the hub does not survive). -/
def compIdx (j₀ : Fin q) (S : Finset (Option (Fin q × ZMod 6)))
    (h : none ∉ survivalSet (W q) S) : (survivalGraph (W q) S).ConnectedComponent → Fin q :=
  ConnectedComponent.lift (fun v => hexIdx j₀ v.1) fun _ _ p _ => hexIdx_eq_of_walk h j₀ p

theorem compIdx_injective {S : Finset (Option (Fin q × ZMod 6))} (hS : IsAdmissible (W q) S)
    (h : none ∉ survivalSet (W q) S) (j₀ : Fin q) : Function.Injective (compIdx j₀ S h) := by
  have hn := hub_not_mem hS
  intro c d
  refine ConnectedComponent.ind₂ (fun u v hcd => ?_) c d
  obtain ⟨_ | ⟨i, x⟩, hu⟩ := u
  · exact absurd hu h
  obtain ⟨_ | ⟨k, y⟩, hv⟩ := v
  · exact absurd hv h
  change i = k at hcd
  subst hcd
  by_cases hxy : x = y
  · subst hxy; rfl
  · refine ConnectedComponent.sound (Adj.reachable ?_)
    exact W_adj_some_some.2 ⟨rfl, (hex_of_admissible hS hn i).2.1 x
      ((mem_survival_some_iff hn).1 hu) y ((mem_survival_some_iff hn).1 hv) hxy⟩

theorem compCount_le {S : Finset (Option (Fin q × ZMod 6))} (hS : IsAdmissible (W q) S)
    (h : none ∉ survivalSet (W q) S) (j₀ : Fin q) : compCount (W q) S ≤ (liveIdx S).card := by
  have hn := hub_not_mem hS
  have hmem : ∀ c, compIdx j₀ S h c ∈ liveIdx S := by
    intro c
    refine ConnectedComponent.ind (fun v => ?_) c
    obtain ⟨_ | ⟨i, x⟩, hv⟩ := v
    · exact absurd hv h
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, (mem_survival_some_iff hn).1 hv⟩
  have := Nat.card_le_card_of_injective (fun c => (⟨compIdx j₀ S h c, hmem c⟩ : liveIdx S))
    fun c d hcd => compIdx_injective hS h j₀ (congrArg Subtype.val hcd)
  rwa [Nat.card_eq_finsetCard] at this

theorem card_eq_sum_fiber {S : Finset (Option (Fin q × ZMod 6))} (hn : none ∉ S) (j₀ : Fin q) :
    S.card = ∑ j, (fiber S j).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := hexIdx j₀) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (Finset.card_map ⟨fun a => some (j, a), fun a b h => by simpa using h⟩)
  refine congrArg Finset.card (Finset.ext fun v => ?_)
  rcases v with _ | ⟨i, a⟩
  · simp [hn]
  · rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hs, rfl⟩
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, rfl⟩
    · rintro ⟨b, hb, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he : some (j, b) = some (i, a)))
      exact ⟨(Finset.mem_filter.1 hb).2, rfl⟩

theorem sum_fiber_ge {S : Finset (Option (Fin q × ZMod 6))} (hS : IsAdmissible (W q) S)
    (hn : none ∉ S) : q + (liveIdx S).card ≤ ∑ j, (fiber S j).card := by
  have hq : ∑ j : Fin q, (1 + if (hexSurv (fiber S j)).Nonempty then 1 else 0) =
      q + (liveIdx S).card := by
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    simp [liveIdx]
  rw [← hq]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨h1, -, h3⟩ := hex_of_admissible hS hn j
  split_ifs with hj
  · exact h3 hj
  · have := h1.card_pos
    omega

/-- Upper bound: every admissible `S` has `i(W q / S) - |S| ≤ -q`. -/
theorem nisValue_W_le (hq : 0 < q) {S : Finset (Option (Fin q × ZMod 6))}
    (hS : IsAdmissible (W q) S) : nisValue (W q) S ≤ -q := by
  have hn := hub_not_mem hS
  obtain ⟨a, ha⟩ := (hex_of_admissible hS hn ⟨0, hq⟩).1
  have h : none ∉ survivalSet (W q) S := hub_not_survival (Finset.mem_filter.1 ha).2
  have h1 := compCount_le hS h ⟨0, hq⟩
  have h2 := card_eq_sum_fiber hn ⟨0, hq⟩
  have h3 := sum_fiber_ge hS hn
  unfold nisValue
  omega

/-! ### The optimal strategy `T_j = {0, 1}` -/

/-- `S* = {(j, 0), (j, 1) : j < q}`. -/
def Sstar (q : ℕ) : Finset (Option (Fin q × ZMod 6)) :=
  (Finset.univ.filter fun p : Fin q × ZMod 6 => p.2 = 0 ∨ p.2 = 1).map Function.Embedding.some

theorem none_not_mem_Sstar : none ∉ Sstar q := by simp [Sstar]

theorem fiber_Sstar (j : Fin q) : fiber (Sstar q) j = {0, 1} := by
  ext a; simp [fiber, Sstar]

theorem Sstar_card (hq : 0 < q) : (Sstar q).card = 2 * q := by
  have h2 : ({0, 1} : Finset (ZMod 6)).card = 2 := by decide +kernel
  rw [card_eq_sum_fiber none_not_mem_Sstar ⟨0, hq⟩]
  simp only [fiber_Sstar, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem mem_survival_Sstar (j : Fin q) (x : ZMod 6) :
    some (j, x) ∈ survivalSet (W q) (Sstar q) ↔ x = 3 ∨ x = 4 := by
  rw [mem_survival_some_iff none_not_mem_Sstar, fiber_Sstar, hexSurv_zero_one]
  simp

theorem hub_not_survival_Sstar (hq : 0 < q) : none ∉ survivalSet (W q) (Sstar q) :=
  hub_not_survival (p := (⟨0, hq⟩, 0)) (by simp [Sstar])

theorem Sstar_admissible (hq : 0 < q) : IsAdmissible (W q) (Sstar q) := by
  have h := hub_not_survival_Sstar hq
  refine isAdmissible_iff.2 ⟨⟨some (⟨0, hq⟩, 3), (mem_survival_Sstar _ _).2 (Or.inl rfl)⟩, ?_⟩
  intro u v huv hne
  have hidx := congrArg (compIdx ⟨0, hq⟩ _ h) (ConnectedComponent.sound huv)
  obtain ⟨_ | ⟨i, x⟩, hu⟩ := u
  · exact absurd hu h
  obtain ⟨_ | ⟨k, y⟩, hv⟩ := v
  · exact absurd hv h
  change i = k at hidx
  subst hidx
  have hxy : x ≠ y := fun e => hne (by subst e; rfl)
  exact W_adj_some_some.2 ⟨rfl, threeFour x y ((mem_survival_Sstar _ _).1 hu)
    ((mem_survival_Sstar _ _).1 hv) hxy⟩

theorem Sstar_compCount (hq : 0 < q) : q ≤ compCount (W q) (Sstar q) := by
  have h := hub_not_survival_Sstar hq
  have hmem : ∀ j : Fin q, some (j, 3) ∈ survivalSet (W q) (Sstar q) :=
    fun j => (mem_survival_Sstar j 3).2 (Or.inl rfl)
  have := Nat.card_le_card_of_injective
    (fun j : Fin q => (survivalGraph (W q) (Sstar q)).connectedComponentMk ⟨some (j, 3), hmem j⟩)
    fun j k hjk => congrArg (compIdx ⟨0, hq⟩ _ h) hjk
  rwa [Nat.card_fin] at this

theorem Sstar_nisValue (hq : 0 < q) : -(q : ℤ) ≤ nisValue (W q) (Sstar q) := by
  have h1 := Sstar_card hq
  have h2 := Sstar_compCount hq
  unfold nisValue
  omega

/-- `NIS (K₁ ∨ q C₆) = -q` for every `q ≥ 1`. -/
theorem NIS_W (hq : 0 < q) : NIS (W q) = ((-(q : ℤ) : ℤ) : WithBot ℤ) :=
  le_antisymm (NIS_le fun _ hS => WithBot.coe_le_coe.2 (nisValue_W_le hq hS))
    ((WithBot.coe_le_coe.2 (Sstar_nisValue hq)).trans (le_NIS (Sstar_admissible hq)))

/-! ### Comparison with the conjectured bound -/

theorem neg_lt_conjBound (hq : 3 ≤ q) : -(q : ℤ) < conjBound (6 * q + 1) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq4
  · norm_num [conjBound_19]
  · have h4 : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq4
    have hc : ceilSqrt (6 * q + 1) ≤ q + 1 := ceilSqrt_le_iff.2 (by nlinarith)
    have := conjBound_ge (6 * q + 1)
    omega

/-- **Conjecture 2.10 fails for every `q ≥ 3`**: `W q` is connected, non-complete, of order
`6q + 1`, and `NIS (W q) = -q < conjBound (6q + 1)`. -/
theorem wei_fu_conjecture_2_10_false_infinite (hq : 3 ≤ q) :
    (W q).Connected ∧ W q ≠ ⊤ ∧ Fintype.card (Option (Fin q × ZMod 6)) = 6 * q + 1 ∧
      NIS (W q) = ((-(q : ℤ) : ℤ) : WithBot ℤ) ∧
      NIS (W q) < ((conjBound (6 * q + 1) : ℤ) : WithBot ℤ) := by
  have h := NIS_W (q := q) (by omega)
  refine ⟨W_connected q, W_not_complete (by omega), W_card q, h, ?_⟩
  rw [h]
  exact WithBot.coe_lt_coe.2 (neg_lt_conjBound hq)

/-- The gap between the conjectured bound and `NIS (W q) = -q` is unbounded. -/
theorem W_gap_unbounded (k : ℕ) : ∃ q : ℕ, 3 ≤ q ∧ NIS (W q) = ((-(q : ℤ) : ℤ) : WithBot ℤ) ∧
    -(q : ℤ) + k ≤ conjBound (6 * q + 1) := by
  refine ⟨6 * (k + 1) * (k + 1), by nlinarith, NIS_W (by positivity), ?_⟩
  have hc : ceilSqrt (6 * (6 * (k + 1) * (k + 1)) + 1) ≤ 6 * (k + 1) + 1 :=
    ceilSqrt_le_iff.2 (by nlinarith)
  have hc' : (ceilSqrt (6 * (6 * (k + 1) * (k + 1)) + 1) : ℤ) ≤ 6 * ((k : ℤ) + 1) + 1 := by
    exact_mod_cast hc
  have := conjBound_ge (6 * (6 * (k + 1) * (k + 1)) + 1)
  push_cast
  nlinarith [sq_nonneg (k : ℤ), (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]

/-! ### The order-19 counterexample on `Fin 19` -/

/-- A bijection `V(W 3) ≃ Fin 19`. -/
noncomputable def equiv19 : Option (Fin 3 × ZMod 6) ≃ Fin 19 :=
  Fintype.equivFinOfCardEq (by rw [W_card])

/-- `W 3` transported to `Fin 19`. -/
noncomputable def W19 : SimpleGraph (Fin 19) := (W 3).map equiv19

noncomputable def isoW19 : W 3 ≃g W19 := SimpleGraph.Iso.map equiv19 (W 3)

theorem W19_connected : W19.Connected := isoW19.connected_iff.1 (W_connected 3)

theorem W19_ne_top : W19 ≠ ⊤ := ne_top_of_iso isoW19 (W_not_complete (by norm_num))

theorem NIS_W19 : NIS W19 = ((-3 : ℤ) : WithBot ℤ) := by
  rw [← NIS_eq_of_iso isoW19, NIS_W (by norm_num)]
  rfl

/-- **Conjecture 2.10 fails at `n = 19`**: there is a connected non-complete graph on `Fin 19`
with `NIS = -3 < -2 = conjBound 19`. -/
theorem wei_fu_conjecture_2_10_false_n19 :
    ¬ ∀ G : SimpleGraph (Fin 19), G.Connected → G ≠ ⊤ →
      ((conjBound 19 : ℤ) : WithBot ℤ) ≤ NIS G := by
  intro h
  have h1 := h W19 W19_connected W19_ne_top
  rw [NIS_W19, conjBound_19] at h1
  exact absurd (WithBot.coe_le_coe.1 h1) (by norm_num)

/-- The literal statement of Conjecture 2.10 is false. -/
theorem not_conjecture_2_10 : ¬ Conjecture_2_10 := by
  intro h
  have h1 := (h 19 W19 W19_connected W19_ne_top).1
    ⟨by norm_num [sqrt_19], by norm_num [sqrt_19, ceilSqrt]⟩
  rw [NIS_W19, sqrt_19] at h1
  exact absurd (WithBot.coe_le_coe.1 h1) (by norm_num)

end WeiFuNeighborIsolatedScattering
