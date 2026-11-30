import Mathlib

/-!
# Bootstrap percolation in direct products: Problems 3 and 4 of Brešar–Hedžet–Herrman

B. Brešar, J. Hedžet, R. Herrman, *Bootstrap percolation and `P₃`-hull number in direct products
of graphs*, Discuss. Math. Graph Theory 46 (2026) 257–278, doi:10.7151/dmgt.2603
(arXiv:2403.10957). For `r ≥ 2`, `m(G, r)` is the least size of a set from which `r`-neighbour
bootstrap percolation infects every vertex.

* Problem 3 asks whether `m(G × H, r) ≤ m(G, r) m(H, r)` for connected `G, H`, one of them
  non-bipartite. Problem 4 asks whether `min (m(G, r), m(H, r)) ≤ m(G × H, r)`.
* Both answers are negative.

Main results.

* `layer_percolates` (Prop. 3 of the paper): if `δ(G) ≥ r` and `H` is connected, a `G`-layer
  percolates `G × H`.
* `directProd_percNum_eq_r` (Theorem 1): if `G, H` are connected, contain `K_{r+1}`, and
  `δ(G) ≥ r`, then `m(G × H, r) = r`.
* `cliqueChain r t`: `t` copies of `K_{r+1}` joined in a path by single edges.
  `cliqueChain_percNum_ge_block` gives `m ≥ (r - 1) t + 1` and `cliqueChain_percNum_ge` the
  potential form `r m ≥ t (r (r + 1) / 2 - 1) + 1`; `cliqueChain_two_percNum` gives
  `m(cliqueChain 2 t, 2) = t + 1`.
* `problem_4_false_all_r`, `problem_4_smallest`: Problem 4 fails for every `r ≥ 2` with an
  unbounded gap, already for `G = H`.
* `starGraph_percNum`, `Ht_percNum`, `problem_3_theorem_2`:
  `m(K_{1,k} × H_t, 2) = k (5 t - 2) + t` while `m(K_{1,k}, 2) m(H_t, 2) = k (5 t - 2)`.
* `problem_3_false_unbounded_gap`, `problem_3_smallest`: Problem 3 fails with an unbounded
  additive gap; the smallest instance is `P₃ × H₁` with `7 > 6`.

Lower bounds use an infection-time function (`exists_time`): every vertex outside the seed set
has `r` neighbours infected strictly earlier.
-/

namespace BresarDirectProductPercolation

open Finset

/-! ## Definitions and generic lemmas -/

section General

variable {V W : Type*}

/-- The direct (tensor) product `G × H`. -/
def directProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

@[simp] theorem directProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (directProd G H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl

/-- The `r`-neighbour bootstrap closure of `S`. -/
inductive Reach (G : SimpleGraph V) (r : ℕ) (S : Finset V) : V → Prop
  | base {v : V} : v ∈ S → Reach G r S v
  | step {v : V} (T : Finset V) : r ≤ T.card → (∀ u ∈ T, G.Adj v u) →
      (∀ u ∈ T, Reach G r S u) → Reach G r S v

/-- `S` is an `r`-percolating set of `G`. -/
def Percolates (G : SimpleGraph V) (r : ℕ) (S : Finset V) : Prop := ∀ v, Reach G r S v

/-- The `r`-percolation number `m(G, r)`. -/
noncomputable def percNum (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset V, Percolates G r S ∧ S.card = k}

/-- `G` has no proper 2-colouring. -/
def IsNonBipartite (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v

theorem isNonBipartite_of_triangle {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : G.Adj a c) : IsNonBipartite G := by
  rintro ⟨f, hf⟩
  have h1 := hf _ _ hab
  have h2 := hf _ _ hbc
  have h3 := hf _ _ hac
  revert h1 h2 h3
  cases f a <;> cases f b <;> cases f c <;> decide

theorem percolates_univ [Fintype V] (G : SimpleGraph V) (r : ℕ) : Percolates G r univ :=
  fun v => Reach.base (mem_univ v)

theorem percNum_le {G : SimpleGraph V} {r : ℕ} {S : Finset V} (h : Percolates G r S) :
    percNum G r ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem le_percNum [Fintype V] {G : SimpleGraph V} {r b : ℕ}
    (h : ∀ S : Finset V, Percolates G r S → b ≤ S.card) : b ≤ percNum G r := by
  obtain ⟨T, hT, hTc⟩ := Nat.sInf_mem
    (s := {k | ∃ S : Finset V, Percolates G r S ∧ S.card = k}) ⟨_, univ, percolates_univ G r, rfl⟩
  unfold percNum
  rw [← hTc]
  exact h T hT

/-- Closure is transitive. -/
theorem Reach.trans' {G : SimpleGraph V} {r : ℕ} {S S' : Finset V}
    (hS : ∀ u ∈ S', Reach G r S u) {v : V} (h : Reach G r S' v) : Reach G r S v := by
  induction h with
  | base hv => exact hS _ hv
  | step T hT hadj _ ih => exact Reach.step T hT hadj ih

/-- Fewer than `r` infected vertices infect nothing. -/
theorem mem_of_reach_of_card_lt {G : SimpleGraph V} {r : ℕ} {S : Finset V} (hS : S.card < r)
    {v : V} (h : Reach G r S v) : v ∈ S := by
  induction h with
  | base hv => exact hv
  | step T hT _ _ ih => exact absurd (hT.trans (card_le_card fun u hu => ih u hu)) (not_le.2 hS)

theorem r_le_percNum [Fintype V] {G : SimpleGraph V} {r : ℕ} (h : r ≤ Fintype.card V) :
    r ≤ percNum G r := by
  refine le_percNum fun S hS => ?_
  by_contra hlt
  have hsub : (univ : Finset V) ⊆ S := fun v _ => mem_of_reach_of_card_lt (not_le.1 hlt) (hS v)
  have := card_le_card hsub
  rw [card_univ] at this
  omega

/-- A vertex all of whose neighbours lie in a set of fewer than `r` vertices is a seed. -/
theorem mem_of_few_nbrs {G : SimpleGraph V} {r : ℕ} {S : Finset V} {v : V} (N : Finset V)
    (hN : N.card < r) (hv : ∀ u, G.Adj v u → u ∈ N) (h : Reach G r S v) : v ∈ S := by
  cases h with
  | base h => exact h
  | step T hT hadj _ =>
    exact absurd (hT.trans (card_le_card fun u hu => hv u (hadj u hu))) (not_le.2 hN)

theorem mem_of_unique_nbr {G : SimpleGraph V} {S : Finset V} {v w : V}
    (hS : Percolates G 2 S) (hv : ∀ u, G.Adj v u → u = w) : v ∈ S :=
  mem_of_few_nbrs {w} (by simp) (fun u hu => mem_singleton.2 (hv u hu)) (hS v)

theorem reach_two [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) (r₁ : Reach G 2 S u₁)
    (r₂ : Reach G 2 S u₂) : Reach G 2 S v := by
  refine Reach.step {u₁, u₂} (card_pair hne).ge ?_ ?_
  · intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact h₁
    · rw [mem_singleton.1 hu]; exact h₂
  · intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact r₁
    · rw [mem_singleton.1 hu]; exact r₂

theorem reachable_induction {G : SimpleGraph V} (P : V → Prop) {a b : V}
    (hab : G.Reachable a b) (ha : P a) (hstep : ∀ x y, G.Adj x y → P x → P y) : P b := by
  obtain ⟨w⟩ := hab
  revert ha
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (hstep _ _ h ha)

/-! ### Infection times -/

/-- Closure with an explicit round bound. -/
inductive ReachIn (G : SimpleGraph V) (r : ℕ) (S : Finset V) : ℕ → V → Prop
  | base {n : ℕ} {v : V} : v ∈ S → ReachIn G r S n v
  | step {n : ℕ} {v : V} (T : Finset V) : r ≤ T.card → (∀ u ∈ T, G.Adj v u) →
      (∀ u ∈ T, ReachIn G r S n u) → ReachIn G r S (n + 1) v

theorem ReachIn.mono {G : SimpleGraph V} {r : ℕ} {S : Finset V} {n : ℕ} {v : V}
    (h : ReachIn G r S n v) : ∀ m, n ≤ m → ReachIn G r S m v := by
  induction h with
  | base hv => exact fun _ _ => ReachIn.base hv
  | step T hT hadj _ ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ReachIn.step T hT hadj fun u hu => ih u hu m (by omega)

theorem Reach.exists_reachIn {G : SimpleGraph V} {r : ℕ} {S : Finset V} {v : V}
    (h : Reach G r S v) : ∃ n, ReachIn G r S n v := by
  induction h with
  | base hv => exact ⟨0, ReachIn.base hv⟩
  | step T hT hadj _ ih =>
    choose f hf using ih
    refine ⟨T.attach.sup (fun u => f u.1 u.2) + 1, ReachIn.step T hT hadj fun u hu => ?_⟩
    exact (hf u hu).mono _ (le_sup (f := fun u : T => f u.1 u.2) (mem_attach T ⟨u, hu⟩))

/-- Every non-seed has `r` neighbours infected strictly earlier. -/
theorem exists_time {G : SimpleGraph V} {r : ℕ} {S : Finset V} (hS : Percolates G r S) :
    ∃ τ : V → ℕ, ∀ v, v ∉ S → ∃ T : Finset V, r ≤ T.card ∧ ∀ u ∈ T, G.Adj v u ∧ τ u < τ v := by
  refine ⟨fun v => sInf {n | ReachIn G r S n v}, fun v hv => ?_⟩
  obtain ⟨N, hN, hmem⟩ : ∃ N, sInf {n | ReachIn G r S n v} = N ∧ ReachIn G r S N v :=
    ⟨_, rfl, Nat.sInf_mem (hS v).exists_reachIn⟩
  cases hmem with
  | base h => exact absurd h hv
  | step T hT hadj hr =>
    refine ⟨T, hT, fun u hu => ⟨hadj u hu, ?_⟩⟩
    have := Nat.sInf_le (s := {n | ReachIn G r S n u}) (hr u hu)
    show sInf {n | ReachIn G r S n u} < sInf {n | ReachIn G r S n v}
    omega

/-- `τ` is an infection order for `S` under the 2-neighbour rule. -/
def Timed (G : SimpleGraph V) (S : Finset V) (τ : V → ℕ) : Prop :=
  ∀ v, v ∉ S → ∃ u₁ u₂, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ τ u₁ < τ v ∧ τ u₂ < τ v

theorem exists_timed {G : SimpleGraph V} {S : Finset V} (hS : Percolates G 2 S) :
    ∃ τ, Timed G S τ := by
  obtain ⟨τ, hτ⟩ := exists_time hS
  refine ⟨τ, fun v hv => ?_⟩
  obtain ⟨T, hT, hT'⟩ := hτ v hv
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := one_lt_card.1 hT
  exact ⟨u₁, u₂, hne, (hT' u₁ hu₁).1, (hT' u₂ hu₂).1, (hT' u₁ hu₁).2, (hT' u₂ hu₂).2⟩

end General

/-! ## Problem 4: Theorem 1 -/

section TheoremOne

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}

/-- Prop. 3 of the paper: with `δ(G) ≥ r` and `H` connected, a `G`-layer percolates `G × H`. -/
theorem layer_percolates {r : ℕ} (hδ : ∀ v, r ≤ G.degree v) (hH : H.Connected)
    (h₀ : W) : Percolates (directProd G H) r (univ ×ˢ {h₀}) := by
  classical
  rintro ⟨g, h⟩
  refine reachable_induction (G := H)
    (fun h => ∀ g, Reach (directProd G H) r (univ ×ˢ {h₀}) (g, h)) (hH.preconnected h₀ h)
    (fun g => Reach.base (by simp)) (fun h h' hhh' ih g => ?_) g
  refine Reach.step ((G.neighborFinset g).image fun g' => (g', h)) ?_ ?_ ?_
  · have h1 := card_image_of_injective (G.neighborFinset g) (f := fun g' => (g', h))
      (fun a b hab => congrArg Prod.fst hab)
    rw [h1, SimpleGraph.card_neighborFinset_eq_degree]
    exact hδ g
  · intro u hu
    obtain ⟨g', hg', rfl⟩ := mem_image.1 hu
    exact ⟨(G.mem_neighborFinset g g').1 hg', hhh'.symm⟩
  · intro u hu
    obtain ⟨g', -, rfl⟩ := mem_image.1 hu
    exact ih g'

theorem clique_injective {X : Type*} {K : SimpleGraph X} {r : ℕ} {f : Fin (r + 1) → X}
    (hf : ∀ i j, i ≠ j → K.Adj (f i) (f j)) : Function.Injective f := fun i j h => by
  by_contra hne
  exact (hf i j hne).ne h

/-- **Theorem 1.** If `G, H` are connected and contain `K_{r+1}`, and `δ(G) ≥ r`, then
`m(G × H, r) = r`. -/
theorem directProd_percNum_eq_r [Fintype W] {r : ℕ} (hr : 2 ≤ r) (hG : G.Connected)
    (hδ : ∀ v, r ≤ G.degree v) (f : Fin (r + 1) → V) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (hH : H.Connected) (p : Fin (r + 1) → W) (hp : ∀ i j, i ≠ j → H.Adj (p i) (p j)) :
    percNum (directProd G H) r = r := by
  classical
  have hfi := clique_injective hf
  have hpi := clique_injective hp
  apply le_antisymm
  · set S : Finset (V × W) := univ.image fun i : Fin r => (f 0, p i.castSucc)
    have hS : S.card = r := by
      have h1 := card_image_of_injective (univ : Finset (Fin r))
        (f := fun i : Fin r => (f 0, p i.castSucc))
        (fun a b hab => Fin.castSucc_injective _ (hpi (congrArg Prod.snd hab)))
      rw [card_univ, Fintype.card_fin] at h1
      exact h1
    have hseed : ∀ i : Fin r, Reach (directProd G H) r S (f 0, p i.castSucc) :=
      fun i => Reach.base (mem_image.2 ⟨i, mem_univ _, rfl⟩)
    -- (A): `(x, p_{r+1})` for `x ∈ K \ {a}`.
    have hA : ∀ m : Fin (r + 1), m ≠ 0 → Reach (directProd G H) r S (f m, p (Fin.last r)) := by
      intro m hm
      refine Reach.step S hS.ge ?_ fun u hu => Reach.base hu
      intro u hu
      obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      exact ⟨hf m 0 hm, hp _ _ (Fin.castSucc_lt_last i).ne'⟩
    -- (B): `(x, p_i)` for `x ∈ K \ {a}`, `i ≤ r`.
    have hB : ∀ m : Fin (r + 1), m ≠ 0 → ∀ i : Fin r,
        Reach (directProd G H) r S (f m, p i.castSucc) := by
      intro m hm i
      obtain ⟨m', hm'0, hm'm⟩ : ∃ m' : Fin (r + 1), m' ≠ 0 ∧ m' ≠ m := by
        by_cases h1 : m.val = 1
        · refine ⟨⟨2, by omega⟩, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
          · simp
          · show 2 ≠ m.val
            omega
        · refine ⟨⟨1, by omega⟩, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
          · simp
          · show 1 ≠ m.val
            omega
      have hT : r ≤ (insert (f m', p (Fin.last r))
          ((univ.erase i).image fun j : Fin r => (f 0, p j.castSucc))).card := by
        have hnot : (f m', p (Fin.last r)) ∉
            (univ.erase i).image fun j : Fin r => (f 0, p j.castSucc) := by
          intro hmem
          obtain ⟨j, -, hj⟩ := mem_image.1 hmem
          exact hm'0 (hfi (congrArg Prod.fst hj)).symm
        have h1 := card_image_of_injective (univ.erase i)
          (f := fun j : Fin r => (f 0, p j.castSucc))
          (fun a b hab => Fin.castSucc_injective _ (hpi (congrArg Prod.snd hab)))
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
        rw [card_insert_of_notMem hnot, h1]
        omega
      refine Reach.step _ hT ?_ ?_
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact ⟨hf m m' (Ne.symm hm'm), hp _ _ (Fin.castSucc_lt_last i).ne⟩
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
          exact ⟨hf m 0 hm, hp _ _ fun h => (mem_erase.1 hj).1 (Fin.castSucc_injective _ h).symm⟩
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact hA m' hm'0
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hu
          exact hseed j
    -- (C): `(a, p_{r+1})`.
    have hone : (⟨1, by omega⟩ : Fin (r + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have hC : Reach (directProd G H) r S (f 0, p (Fin.last r)) := by
      refine Reach.step (univ.image fun i : Fin r => (f ⟨1, by omega⟩, p i.castSucc)) ?_ ?_ ?_
      · have h1 := card_image_of_injective (univ : Finset (Fin r))
          (f := fun i : Fin r => (f ⟨1, by omega⟩, p i.castSucc))
          (fun a b hab => Fin.castSucc_injective _ (hpi (congrArg Prod.snd hab)))
        rw [card_univ, Fintype.card_fin] at h1
        rw [h1]
      · intro u hu
        obtain ⟨i, -, rfl⟩ := mem_image.1 hu
        exact ⟨hf 0 _ hone.symm, hp _ _ (Fin.castSucc_lt_last i).ne'⟩
      · intro u hu
        obtain ⟨i, -, rfl⟩ := mem_image.1 hu
        exact hB _ hone i
    have hK : ∀ m i, Reach (directProd G H) r S (f m, p i) := by
      intro m i
      induction i using Fin.lastCases with
      | last =>
        by_cases hm : m = 0
        · subst hm; exact hC
        · exact hA m hm
      | cast i =>
        by_cases hm : m = 0
        · subst hm; exact hseed i
        · exact hB m hm i
    -- (D): spread along `G`.
    have hD : ∀ g, ∀ i, Reach (directProd G H) r S (g, p i) := by
      intro g
      refine reachable_induction (G := G) (fun g => ∀ i, Reach (directProd G H) r S (g, p i))
        (hG.preconnected (f 0) g) (hK 0) (fun g g' hgg' ih i => ?_)
      refine Reach.step ((univ.erase i).image fun j => (g, p j)) ?_ ?_ ?_
      · have h1 := card_image_of_injective (univ.erase i) (f := fun j => (g, p j))
          (fun a b hab => hpi (congrArg Prod.snd hab))
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
        rw [h1]
        omega
      · intro u hu
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
        exact ⟨hgg'.symm, hp _ _ (mem_erase.1 hj).1.symm⟩
      · intro u hu
        obtain ⟨j, -, rfl⟩ := mem_image.1 hu
        exact ih j
    have hperc : Percolates (directProd G H) r S := fun x =>
      Reach.trans' (fun u hu => by
        obtain ⟨g, h⟩ := u
        simp only [mem_product, mem_univ, mem_singleton, true_and] at hu
        rw [hu]
        exact hD g 0) (layer_percolates hδ hH (p 0) x)
    exact (percNum_le hperc).trans hS.le
  · refine r_le_percNum ?_
    have hV := Fintype.card_le_of_injective f hfi
    have hW : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨p 0⟩
    rw [Fintype.card_fin] at hV
    rw [Fintype.card_prod]
    nlinarith

end TheoremOne

/-! ## Clique chains -/

section CliqueChain

/-- `t` copies of `K_{r+1}`; vertex `1` of copy `i` is joined to vertex `0` of copy `i + 1`. -/
def cliqueChain (r t : ℕ) : SimpleGraph (Fin t × Fin (r + 1)) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1.val + 1 = y.1.val ∧ x.2.val = 1 ∧ y.2.val = 0) ∨
    (y.1.val + 1 = x.1.val ∧ y.2.val = 1 ∧ x.2.val = 0)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h rfl
    · omega
    · omega⟩

variable {r t : ℕ}

instance : DecidableRel (cliqueChain r t).Adj := fun x y =>
  inferInstanceAs (Decidable ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.1.val + 1 = y.1.val ∧ x.2.val = 1 ∧ y.2.val = 0) ∨
    (y.1.val + 1 = x.1.val ∧ y.2.val = 1 ∧ x.2.val = 0)))

theorem cliqueChain_adj {x y : Fin t × Fin (r + 1)} : (cliqueChain r t).Adj x y ↔
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1.val + 1 = y.1.val ∧ x.2.val = 1 ∧ y.2.val = 0) ∨
    (y.1.val + 1 = x.1.val ∧ y.2.val = 1 ∧ x.2.val = 0) := Iff.rfl

theorem cliqueChain_degree (v : Fin t × Fin (r + 1)) : r ≤ (cliqueChain r t).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 := card_image_of_injective (univ.erase v.2) (f := fun y => (v.1, y))
    (fun a b hab => congrArg Prod.snd hab)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
  have hsub : (univ.erase v.2).image (fun y => (v.1, y)) ⊆ (cliqueChain r t).neighborFinset v := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    rw [SimpleGraph.mem_neighborFinset]
    exact Or.inl ⟨rfl, (mem_erase.1 hy).1.symm⟩
  have := card_le_card hsub
  omega

theorem cliqueChain_connected (hr : 1 ≤ r) (ht : 1 ≤ t) : (cliqueChain r t).Connected := by
  have key : ∀ (n : ℕ) (hn : n < t) (x : Fin (r + 1)),
      (cliqueChain r t).Reachable (⟨0, by omega⟩, 0) (⟨n, hn⟩, x) := by
    intro n
    induction n with
    | zero =>
      intro hn x
      by_cases hx : x = 0
      · subst hx; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Ne.symm hx⟩)
    | succ n ih =>
      intro hn x
      have h0 : (cliqueChain r t).Reachable (⟨0, by omega⟩, 0) (⟨n + 1, hn⟩, 0) :=
        (ih (by omega) ⟨1, by omega⟩).trans
          (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl, by simp⟩)))
      by_cases hx : x = 0
      · subst hx; exact h0
      · exact h0.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Ne.symm hx⟩))
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨(⟨0, by omega⟩, 0), fun ⟨⟨n, hn⟩, x⟩ => key n hn x⟩

theorem cliqueChain_nonBipartite (hr : 2 ≤ r) (ht : 1 ≤ t) : IsNonBipartite (cliqueChain r t) :=
  isNonBipartite_of_triangle (a := (⟨0, ht⟩, ⟨0, by omega⟩)) (b := (⟨0, ht⟩, ⟨1, by omega⟩))
    (c := (⟨0, ht⟩, ⟨2, by omega⟩))
    (Or.inl ⟨rfl, Fin.ne_of_val_ne (by simp)⟩) (Or.inl ⟨rfl, Fin.ne_of_val_ne (by simp)⟩)
    (Or.inl ⟨rfl, Fin.ne_of_val_ne (by simp)⟩)

theorem cliqueChain_clique (ht : 1 ≤ t) (i j : Fin (r + 1)) (hij : i ≠ j) :
    (cliqueChain r t).Adj (⟨0, ht⟩, i) (⟨0, ht⟩, j) :=
  Or.inl ⟨rfl, hij⟩

/-- A vertex has at most one neighbour outside its own block. -/
theorem cliqueChain_ext_unique {v u u' : Fin t × Fin (r + 1)}
    (h : (cliqueChain r t).Adj v u) (hu : u.1 ≠ v.1) (h' : (cliqueChain r t).Adj v u')
    (hu' : u'.1 ≠ v.1) : u = u' := by
  rcases h with ⟨h1, -⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact absurd h1.symm hu
  · rcases h' with ⟨h1, -⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact absurd h1.symm hu'
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · omega
  · rcases h' with ⟨h1, -⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact absurd h1.symm hu'
    · omega
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Seeds in block `i`. -/
def blockSeeds (S : Finset (Fin t × Fin (r + 1))) (i : Fin t) : ℕ :=
  (S.filter fun v => v.1 = i).card

theorem sum_lower_aux {ι : Type*} [Fintype ι] (s : ι → ℕ) (q : ℕ) (hq : 1 ≤ q)
    (h1 : ∀ i, q - 1 ≤ s i) (hD : (univ.filter fun i => s i < q).card + 1 ≤ Fintype.card ι) :
    (q - 1) * Fintype.card ι + 1 ≤ ∑ i, s i := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun i => s i < q) s
  have h1' := card_nsmul_le_sum (univ.filter fun i => s i < q) s (q - 1) (fun i _ => h1 i)
  have h2' := card_nsmul_le_sum (univ.filter fun i => ¬ s i < q) s q
    (fun i hi => by have := (mem_filter.1 hi).2; omega)
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => s i < q)
  rw [card_univ] at hcard
  rw [smul_eq_mul] at h1' h2'
  generalize (univ.filter fun i => s i < q).card = d at h1' hcard hD
  generalize (univ.filter fun i => ¬ s i < q).card = e at h2' hcard
  generalize Fintype.card ι = N at hcard hD ⊢
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1' ⊢
  subst hcard
  nlinarith

/-- Block counting: every block holds at least `r - 1` seeds, and at most `t - 1` blocks hold
fewer than `r`, since each such block is entered through a bridge whose far end was infected
first. -/
theorem cliqueChain_percNum_ge_block (hr : 2 ≤ r) (ht : 1 ≤ t) :
    (r - 1) * t + 1 ≤ percNum (cliqueChain r t) r := by
  classical
  refine le_percNum fun S hS => ?_
  obtain ⟨τ, hτ⟩ := exists_time hS
  have key : ∀ i : Fin t, r - 1 ≤ blockSeeds S i ∧
      (blockSeeds S i < r → ∃ v w : Fin t × Fin (r + 1), v.1 = i ∧
        (cliqueChain r t).Adj v w ∧ w.1 ≠ i ∧ τ w < τ v) := by
    intro i
    unfold blockSeeds
    by_cases hlt : (S.filter fun v => v.1 = i).card < r
    · have hne : (univ.filter fun v : Fin t × Fin (r + 1) => v.1 = i ∧ v ∉ S).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
        have hsub : (univ : Finset (Fin (r + 1))).image (fun y => (i, y)) ⊆
            S.filter fun v => v.1 = i := by
          intro u hu
          obtain ⟨y, -, rfl⟩ := mem_image.1 hu
          refine mem_filter.2 ⟨?_, rfl⟩
          by_contra hy
          exact hemp (mem_univ _) ⟨rfl, hy⟩
        have h1 := card_image_of_injective (univ : Finset (Fin (r + 1))) (f := fun y => (i, y))
          (fun a b hab => congrArg Prod.snd hab)
        rw [card_univ, Fintype.card_fin] at h1
        have := card_le_card hsub
        omega
      obtain ⟨v, hv, hmin⟩ := exists_min_image _ τ hne
      obtain ⟨hvi, hvS⟩ := (mem_filter.1 hv).2
      obtain ⟨T, hT, hT'⟩ := hτ v hvS
      have hin : T.filter (fun u => u.1 = i) ⊆ S.filter fun v => v.1 = i := by
        intro u hu
        obtain ⟨huT, hui⟩ := mem_filter.1 hu
        refine mem_filter.2 ⟨?_, hui⟩
        by_contra huS
        have := hmin u (mem_filter.2 ⟨mem_univ _, hui, huS⟩)
        have := (hT' u huT).2
        omega
      have hout : (T.filter fun u => ¬ u.1 = i).card ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        obtain ⟨haT, hai⟩ := mem_filter.1 ha
        obtain ⟨hbT, hbi⟩ := mem_filter.1 hb
        exact cliqueChain_ext_unique (hT' a haT).1 (by rw [hvi]; exact hai)
          (hT' b hbT).1 (by rw [hvi]; exact hbi)
      have hsplit := card_filter_add_card_filter_not (s := T) (fun u => u.1 = i)
      have hle := card_le_card hin
      refine ⟨by omega, fun _ => ?_⟩
      have hpos : 0 < (T.filter fun u => ¬ u.1 = i).card := by omega
      obtain ⟨w, hw⟩ := card_pos.1 hpos
      obtain ⟨hwT, hwi⟩ := mem_filter.1 hw
      exact ⟨v, w, hvi, (hT' w hwT).1, hwi, (hT' w hwT).2⟩
    · exact ⟨by omega, fun h => absurd h hlt⟩
  have : Nonempty (Fin t × Fin (r + 1)) := ⟨(⟨0, by omega⟩, 0)⟩
  choose! v w hvw using fun i => (key i).2
  have hDle : (univ.filter fun i : Fin t => blockSeeds S i < r).card ≤ t - 1 := by
    have hmaps : Set.MapsTo (fun i : Fin t => if (v i).2.val = 1 then i.val else i.val - 1)
        (univ.filter fun i : Fin t => blockSeeds S i < r) (range (t - 1)) := by
      intro i hi
      obtain ⟨hvi, hadj, hwi, -⟩ := hvw i (mem_filter.1 (Finset.mem_coe.1 hi)).2
      have e1 : (v i).1.val = i.val := congrArg Fin.val hvi
      have := (w i).1.isLt
      have := i.isLt
      refine Finset.mem_coe.2 (mem_range.2 ?_)
      show (if (v i).2.val = 1 then i.val else i.val - 1) < t - 1
      rcases hadj with ⟨h1, -⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · exact absurd (h1.symm.trans hvi) hwi
      · rw [if_pos a2]
        omega
      · rw [if_neg (show ¬ (v i).2.val = 1 by omega)]
        omega
    have hinj : Set.InjOn (fun i : Fin t => if (v i).2.val = 1 then i.val else i.val - 1)
        (univ.filter fun i : Fin t => blockSeeds S i < r) := by
      intro i hi i' hi' heq
      have heq' : (if (v i).2.val = 1 then i.val else i.val - 1) =
          (if (v i').2.val = 1 then i'.val else i'.val - 1) := heq
      obtain ⟨hvi, hadj, hwi, hlt⟩ := hvw i (mem_filter.1 (Finset.mem_coe.1 hi)).2
      obtain ⟨hvi', hadj', hwi', hlt'⟩ := hvw i' (mem_filter.1 (Finset.mem_coe.1 hi')).2
      have e1 : (v i).1.val = i.val := congrArg Fin.val hvi
      have e1' : (v i').1.val = i'.val := congrArg Fin.val hvi'
      rcases hadj with ⟨h1, -⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · exact absurd (h1.symm.trans hvi) hwi
      · rcases hadj' with ⟨h1', -⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · exact absurd (h1'.symm.trans hvi') hwi'
        · rw [if_pos a2, if_pos b2] at heq'
          exact Fin.ext heq'
        · -- each of the two blocks is entered from the other: contradiction
          have hval : i.val + 1 = i'.val := by split_ifs at heq' <;> omega
          have ew : w i = v i' := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          have ew' : w i' = v i := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rw [ew] at hlt
          rw [ew'] at hlt'
          omega
      · rcases hadj' with ⟨h1', -⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · exact absurd (h1'.symm.trans hvi') hwi'
        · have hval : i'.val + 1 = i.val := by split_ifs at heq' <;> omega
          have ew : w i = v i' := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          have ew' : w i' = v i := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rw [ew] at hlt
          rw [ew'] at hlt'
          omega
        · rw [if_neg (show ¬ (v i).2.val = 1 by omega),
            if_neg (show ¬ (v i').2.val = 1 by omega)] at heq'
          exact Fin.ext (by omega)
    have := card_le_card_of_injOn _ hmaps hinj
    rwa [card_range] at this
  have hS' : S.card = ∑ i, blockSeeds S i := by
    unfold blockSeeds
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have := sum_lower_aux (blockSeeds S) r (by omega) (fun i => (key i).1)
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at this
  omega

/-- Potential form of the lower bound: `r m ≥ t (r (r + 1) / 2 - 1) + 1`. -/
theorem cliqueChain_percNum_ge (hr : 2 ≤ r) (ht : 1 ≤ t) :
    t * (r * (r + 1) / 2 - 1) + 1 ≤ r * percNum (cliqueChain r t) r := by
  have hb := cliqueChain_percNum_ge_block hr ht
  have hdiv : r * (r + 1) / 2 - 1 ≤ r * (r - 1) := by
    have : r * (r + 1) / 2 ≤ r * (r - 1) + 1 := by
      apply Nat.div_le_of_le_mul
      obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
      rw [show q + 2 - 1 = q + 1 by omega]
      nlinarith
    omega
  calc t * (r * (r + 1) / 2 - 1) + 1 ≤ t * (r * (r - 1)) + r := by
        have := Nat.mul_le_mul_left t hdiv
        omega
    _ = r * ((r - 1) * t + 1) := by ring
    _ ≤ r * percNum (cliqueChain r t) r := Nat.mul_le_mul_left r hb

/-- For `r = 2` (chains of triangles) the bound is exact. -/
theorem cliqueChain_two_percNum (ht : 1 ≤ t) : percNum (cliqueChain 2 t) 2 = t + 1 := by
  apply le_antisymm
  · set S : Finset (Fin t × Fin 3) := insert (⟨0, ht⟩, 0) (univ.image fun i => (i, 2))
    have hR : ∀ (n : ℕ) (hn : n < t), Reach (cliqueChain 2 t) 2 S (⟨n, hn⟩, 0) ∧
        Reach (cliqueChain 2 t) 2 S (⟨n, hn⟩, 1) ∧ Reach (cliqueChain 2 t) 2 S (⟨n, hn⟩, 2) := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h0 : Reach (cliqueChain 2 t) 2 S (⟨0, hn⟩, 0) := Reach.base (mem_insert_self _ _)
        have h2 : Reach (cliqueChain 2 t) 2 S (⟨0, hn⟩, 2) :=
          Reach.base (mem_insert_of_mem (mem_image.2 ⟨_, mem_univ _, rfl⟩))
        refine ⟨h0, reach_two (u₁ := (⟨0, hn⟩, 0)) (u₂ := (⟨0, hn⟩, 2)) (by simp)
          (Or.inl ⟨rfl, by simp⟩) (Or.inl ⟨rfl, by simp⟩) h0 h2, h2⟩
      | succ n ih =>
        intro hn
        obtain ⟨-, h1, -⟩ := ih (by omega)
        have h2 : Reach (cliqueChain 2 t) 2 S (⟨n + 1, hn⟩, 2) :=
          Reach.base (mem_insert_of_mem (mem_image.2 ⟨_, mem_univ _, rfl⟩))
        have h0 : Reach (cliqueChain 2 t) 2 S (⟨n + 1, hn⟩, 0) :=
          reach_two (u₁ := (⟨n, by omega⟩, 1)) (u₂ := (⟨n + 1, hn⟩, 2)) (by simp) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
            (Or.inl ⟨rfl, by simp⟩) h1 h2
        exact ⟨h0, reach_two (u₁ := (⟨n + 1, hn⟩, 0)) (u₂ := (⟨n + 1, hn⟩, 2)) (by simp)
          (Or.inl ⟨rfl, by simp⟩) (Or.inl ⟨rfl, by simp⟩) h0 h2, h2⟩
    have hperc : Percolates (cliqueChain 2 t) 2 S := by
      rintro ⟨⟨n, hn⟩, x⟩
      obtain ⟨h0, h1, h2⟩ := hR n hn
      fin_cases x
      · exact h0
      · exact h1
      · exact h2
    refine (percNum_le hperc).trans ?_
    refine (card_insert_le _ _).trans ?_
    have := card_image_le (s := (univ : Finset (Fin t))) (f := fun i => (i, (2 : Fin 3)))
    rw [card_univ, Fintype.card_fin] at this
    omega
  · have := cliqueChain_percNum_ge_block (r := 2) le_rfl ht
    simpa using this

/-- **Problem 4 is false for every `r ≥ 2`**, with an unbounded gap, already for `G = H`
connected, non-bipartite and with `δ(G) ≥ r`. -/
theorem problem_4_false_all_r (hr : 2 ≤ r) (M : ℕ) :
    ∃ t, (cliqueChain r t).Connected ∧ IsNonBipartite (cliqueChain r t) ∧
      (∀ v, r ≤ (cliqueChain r t).degree v) ∧
      percNum (directProd (cliqueChain r t) (cliqueChain r t)) r = r ∧
      r + M ≤ percNum (cliqueChain r t) r := by
  have ht : 1 ≤ r + M := by omega
  refine ⟨r + M, cliqueChain_connected (by omega) ht, cliqueChain_nonBipartite hr ht,
    cliqueChain_degree, ?_, ?_⟩
  · exact directProd_percNum_eq_r hr (cliqueChain_connected (by omega) ht) cliqueChain_degree
      (fun i => (⟨0, ht⟩, i)) (cliqueChain_clique ht) (cliqueChain_connected (by omega) ht)
      (fun i => (⟨0, ht⟩, i)) (cliqueChain_clique ht)
  · have hb := cliqueChain_percNum_ge_block hr ht
    have : r + M ≤ (r - 1) * (r + M) := by
      have : 1 ≤ r - 1 := by omega
      nlinarith
    omega

/-- Smallest instance: two triangles joined by an edge, `m(G, 2) = 3 > 2 = m(G × G, 2)`. -/
theorem problem_4_smallest :
    percNum (cliqueChain 2 2) 2 = 3 ∧
      percNum (directProd (cliqueChain 2 2) (cliqueChain 2 2)) 2 = 2 := by
  refine ⟨cliqueChain_two_percNum (by norm_num), ?_⟩
  exact directProd_percNum_eq_r le_rfl (cliqueChain_connected (by norm_num) (by norm_num))
    cliqueChain_degree (fun i => (⟨0, by norm_num⟩, i)) (cliqueChain_clique (by norm_num))
    (cliqueChain_connected (by norm_num) (by norm_num)) (fun i => (⟨0, by norm_num⟩, i))
    (cliqueChain_clique (by norm_num))

end CliqueChain

/-! ## Problem 3: Theorem 2 -/

section TheoremTwo

/-- The star `K_{1,k}`: `none` is the centre. -/
def starGraph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj x y := x.isNone ≠ y.isNone
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

@[simp] theorem starGraph_adj {k : ℕ} {x y : Option (Fin k)} :
    (starGraph k).Adj x y ↔ x.isNone ≠ y.isNone := Iff.rfl

/-- Vertex kinds of a unit of `H_t`: triangle `a b c`, leaves `p q` at `a`, leaf `s` at `b`. -/
inductive UK | a | b | c | p | q | s
  deriving DecidableEq

instance : Fintype UK := ⟨{.a, .b, .c, .p, .q, .s}, fun x => by cases x <;> decide⟩

/-- Vertex kinds of a connector: `y` joined to two consecutive `c`'s, with leaves `u w`. -/
inductive CK | y | u | w
  deriving DecidableEq

instance : Fintype CK := ⟨{.y, .u, .w}, fun x => by cases x <;> decide⟩

/-- Adjacency inside a unit. -/
def UK.adj : UK → UK → Bool
  | .a, .a => false | .a, .b => true | .a, .c => true | .a, .p => true | .a, .q => true
  | .a, .s => false
  | .b, .a => true | .b, .b => false | .b, .c => true | .b, .p => false | .b, .q => false
  | .b, .s => true
  | .c, .a => true | .c, .b => true | .c, .c => false | .c, .p => false | .c, .q => false
  | .c, .s => false
  | .p, .a => true | .p, .b => false | .p, .c => false | .p, .p => false | .p, .q => false
  | .p, .s => false
  | .q, .a => true | .q, .b => false | .q, .c => false | .q, .p => false | .q, .q => false
  | .q, .s => false
  | .s, .a => false | .s, .b => true | .s, .c => false | .s, .p => false | .s, .q => false
  | .s, .s => false

/-- Adjacency inside a connector. -/
def CK.adj : CK → CK → Bool
  | .y, .y => false | .y, .u => true | .y, .w => true
  | .u, .y => true | .u, .u => false | .u, .w => false
  | .w, .y => true | .w, .u => false | .w, .w => false

/-- Vertices of `H_{n+1}`: `n + 1` units and `n` connectors. -/
abbrev HV (n : ℕ) := (Fin (n + 1) × UK) ⊕ (Fin n × CK)

/-- Adjacency of `H_{n+1}`; connector `j` joins the `c`'s of units `j` and `j + 1`. -/
def hAdj {n : ℕ} : HV n → HV n → Prop
  | .inl (i, x), .inl (j, z) => i = j ∧ x.adj z = true
  | .inr (i, x), .inr (j, z) => i = j ∧ x.adj z = true
  | .inl (i, x), .inr (j, z) => x = .c ∧ z = .y ∧ (j.val = i.val ∨ j.val + 1 = i.val)
  | .inr (j, z), .inl (i, x) => x = .c ∧ z = .y ∧ (j.val = i.val ∨ j.val + 1 = i.val)

/-- `H_{n+1}`. -/
def HG (n : ℕ) : SimpleGraph (HV n) where
  Adj := hAdj
  symm := ⟨fun a b h => by
    rcases a with ⟨i, x⟩ | ⟨i, x⟩ <;> rcases b with ⟨j, z⟩ | ⟨j, z⟩ <;>
      simp only [hAdj] at h ⊢
    · exact ⟨h.1.symm, by cases x <;> cases z <;> simp_all [UK.adj]⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, by cases x <;> cases z <;> simp_all [CK.adj]⟩⟩
  loopless := ⟨fun a h => by
    rcases a with ⟨i, x⟩ | ⟨i, x⟩ <;> simp only [hAdj] at h
    · cases x <;> simp [UK.adj] at h
    · cases x <;> simp [CK.adj] at h⟩

@[simp] theorem HG_adj {n : ℕ} {a b : HV n} : (HG n).Adj a b ↔ hAdj a b := Iff.rfl

/-- `H_t` for `t ≥ 1`: `t` units and `t - 1` connectors. -/
def Ht (t : ℕ) : SimpleGraph (HV (t - 1)) := HG (t - 1)

/-- The leaves of `H_{n+1}`. -/
def leafSet (n : ℕ) : Finset (HV n) :=
  (univ ×ˢ {UK.p, UK.q, UK.s}).disjSum (univ ×ˢ {CK.u, CK.w})

theorem card_leafSet (n : ℕ) : (leafSet n).card = 3 * (n + 1) + 2 * n := by
  simp only [leafSet, card_disjSum, card_product, card_univ, Fintype.card_fin]
  have h3 : ({UK.p, UK.q, UK.s} : Finset UK).card = 3 := by decide
  have h2 : ({CK.u, CK.w} : Finset CK).card = 2 := by decide
  rw [h3, h2]
  ring

abbrev PV (k n : ℕ) := Option (Fin k) × HV n

/-- `K_{1,k} × H_{n+1}`. -/
abbrev PG (k n : ℕ) : SimpleGraph (PV k n) := directProd (starGraph k) (HG n)

@[simp] theorem PG_adj {k n : ℕ} {x x' : Option (Fin k)} {h h' : HV n} :
    (PG k n).Adj (x, h) (x', h') ↔ x.isNone ≠ x'.isNone ∧ hAdj h h' := Iff.rfl

/-! ### The factors -/

theorem starGraph_connected (k : ℕ) : (starGraph k).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨none, fun w => ?_⟩
  rcases w with _ | j
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by simp)

theorem starGraph_percNum {k : ℕ} (hk : 2 ≤ k) : percNum (starGraph k) 2 = k := by
  apply le_antisymm
  · have hperc : Percolates (starGraph k) 2 (univ.image some) := by
      rintro (_ | j)
      · exact reach_two (u₁ := some ⟨0, by omega⟩) (u₂ := some ⟨1, by omega⟩) (by simp)
          (by simp) (by simp) (Reach.base (by simp)) (Reach.base (by simp))
      · exact Reach.base (by simp)
    refine (percNum_le hperc).trans_eq ?_
    rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
  · refine le_percNum fun S hS => ?_
    have hsub : univ.image some ⊆ S := by
      intro v hv
      obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      refine mem_of_unique_nbr (w := none) hS fun u hu => ?_
      rcases u with _ | j'
      · rfl
      · simp at hu
    have := card_le_card hsub
    rwa [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin] at this

theorem HG_connected (n : ℕ) : (HG n).Connected := by
  have hc : ∀ i : Fin (n + 1), (HG n).Reachable (.inl (0, .c)) (.inl (i, .c)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      have h1 : (HG n).Adj (.inl (j.castSucc, .c)) (.inr (j, .y)) := by simp [hAdj]
      have h2 : (HG n).Adj (.inr (j, .y)) (.inl (j.succ, .c)) := by simp [hAdj]
      exact ih.trans (h1.reachable.trans h2.reachable)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl (0, .c), ?_⟩
  rintro (⟨i, x⟩ | ⟨j, x⟩)
  · refine (hc i).trans ?_
    have hca : (HG n).Reachable (.inl (i, .c)) (.inl (i, .a)) :=
      SimpleGraph.Adj.reachable (by simp [hAdj, UK.adj])
    have hcb : (HG n).Reachable (.inl (i, .c)) (.inl (i, .b)) :=
      SimpleGraph.Adj.reachable (by simp [hAdj, UK.adj])
    cases x
    · exact hca
    · exact hcb
    · exact SimpleGraph.Reachable.refl _
    · exact hca.trans (SimpleGraph.Adj.reachable (by simp [hAdj, UK.adj]))
    · exact hca.trans (SimpleGraph.Adj.reachable (by simp [hAdj, UK.adj]))
    · exact hcb.trans (SimpleGraph.Adj.reachable (by simp [hAdj, UK.adj]))
  · refine (hc j.castSucc).trans ?_
    have hy : (HG n).Reachable (.inl (j.castSucc, .c)) (.inr (j, .y)) :=
      SimpleGraph.Adj.reachable (by simp [hAdj])
    cases x
    · exact hy
    · exact hy.trans (SimpleGraph.Adj.reachable (by simp [hAdj, CK.adj]))
    · exact hy.trans (SimpleGraph.Adj.reachable (by simp [hAdj, CK.adj]))

theorem HG_nonBipartite (n : ℕ) : IsNonBipartite (HG n) :=
  isNonBipartite_of_triangle (a := .inl (0, .a)) (b := .inl (0, .b)) (c := .inl (0, .c))
    (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj])

/-- Each leaf of `H_{n+1}` has a unique neighbour. -/
theorem HG_leaf_unique {n : ℕ} {v : HV n} (hv : v ∈ leafSet n) :
    ∃ w, ∀ u, (HG n).Adj v u → u = w := by
  rcases v with ⟨i, x⟩ | ⟨j, x⟩
  · simp only [leafSet, inl_mem_disjSum, mem_product, mem_univ, true_and, mem_insert,
      mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · refine ⟨.inl (i, .a), fun u hu => ?_⟩
      rcases u with ⟨i', z⟩ | ⟨j', z⟩ <;> cases z <;> simp_all [hAdj, UK.adj]
    · refine ⟨.inl (i, .a), fun u hu => ?_⟩
      rcases u with ⟨i', z⟩ | ⟨j', z⟩ <;> cases z <;> simp_all [hAdj, UK.adj]
    · refine ⟨.inl (i, .b), fun u hu => ?_⟩
      rcases u with ⟨i', z⟩ | ⟨j', z⟩ <;> cases z <;> simp_all [hAdj, UK.adj]
  · simp only [leafSet, inr_mem_disjSum, mem_product, mem_univ, true_and, mem_insert,
      mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine ⟨.inr (j, .y), fun u hu => ?_⟩
      rcases u with ⟨i', z⟩ | ⟨j', z⟩ <;> cases z <;> simp_all [hAdj, CK.adj]
    · refine ⟨.inr (j, .y), fun u hu => ?_⟩
      rcases u with ⟨i', z⟩ | ⟨j', z⟩ <;> cases z <;> simp_all [hAdj, CK.adj]

theorem HG_percNum (n : ℕ) : percNum (HG n) 2 = 3 * (n + 1) + 2 * n := by
  apply le_antisymm
  · have hseed : ∀ v ∈ leafSet n, Reach (HG n) 2 (leafSet n) v := fun v hv => Reach.base hv
    have hp : ∀ i, Reach (HG n) 2 (leafSet n) (.inl (i, .p)) := fun i => hseed _ (by simp [leafSet])
    have hq : ∀ i, Reach (HG n) 2 (leafSet n) (.inl (i, .q)) := fun i => hseed _ (by simp [leafSet])
    have hs : ∀ i, Reach (HG n) 2 (leafSet n) (.inl (i, .s)) := fun i => hseed _ (by simp [leafSet])
    have hu : ∀ j, Reach (HG n) 2 (leafSet n) (.inr (j, .u)) := fun j => hseed _ (by simp [leafSet])
    have hw : ∀ j, Reach (HG n) 2 (leafSet n) (.inr (j, .w)) := fun j => hseed _ (by simp [leafSet])
    have ha : ∀ i, Reach (HG n) 2 (leafSet n) (.inl (i, .a)) := fun i =>
      reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (hp i) (hq i)
    have hb : ∀ i, Reach (HG n) 2 (leafSet n) (.inl (i, .b)) := fun i =>
      reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (hs i) (ha i)
    have hc : ∀ i, Reach (HG n) 2 (leafSet n) (.inl (i, .c)) := fun i =>
      reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (ha i) (hb i)
    have hy : ∀ j, Reach (HG n) 2 (leafSet n) (.inr (j, .y)) := fun j =>
      reach_two (by simp) (by simp [hAdj, CK.adj]) (by simp [hAdj, CK.adj]) (hu j) (hw j)
    have hperc : Percolates (HG n) 2 (leafSet n) := by
      rintro (⟨i, x⟩ | ⟨j, x⟩)
      · cases x
        · exact ha i
        · exact hb i
        · exact hc i
        · exact hp i
        · exact hq i
        · exact hs i
      · cases x
        · exact hy j
        · exact hu j
        · exact hw j
    exact (percNum_le hperc).trans (card_leafSet n).le
  · refine le_percNum fun S hS => ?_
    have hsub : leafSet n ⊆ S := fun v hv => by
      obtain ⟨w, hw⟩ := HG_leaf_unique hv
      exact mem_of_unique_nbr hS hw
    exact (card_leafSet n).symm.le.trans (card_le_card hsub)

theorem Ht_connected {t : ℕ} : (Ht t).Connected := HG_connected _

theorem Ht_nonBipartite {t : ℕ} : IsNonBipartite (Ht t) := HG_nonBipartite _

theorem Ht_percNum {t : ℕ} (ht : 1 ≤ t) : percNum (Ht t) 2 = 5 * t - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  show percNum (HG n) 2 = _
  rw [HG_percNum]
  omega

/-! ### The product `K_{1,k} × H_{n+1}` -/

variable {k n : ℕ}

/-- Region of a product vertex: `some (inl i)` for the unit region `U_i`, `some (inr j)` for the
connector region `C_j`, `none` for the closure of the leaf seeds. -/
def κ : PV k n → Option (Fin (n + 1) ⊕ Fin n)
  | (some _, .inl (i, .a)) => some (.inl i)
  | (some _, .inl (i, .b)) => some (.inl i)
  | (some _, .inl (_, .c)) => none
  | (some _, .inl (_, .p)) => none
  | (some _, .inl (_, .q)) => none
  | (some _, .inl (_, .s)) => none
  | (none, .inl (_, .a)) => none
  | (none, .inl (_, .b)) => none
  | (none, .inl (i, .c)) => some (.inl i)
  | (none, .inl (i, .p)) => some (.inl i)
  | (none, .inl (i, .q)) => some (.inl i)
  | (none, .inl (i, .s)) => some (.inl i)
  | (some _, .inr (j, .y)) => some (.inr j)
  | (some _, .inr (_, .u)) => none
  | (some _, .inr (_, .w)) => none
  | (none, .inr (_, .y)) => none
  | (none, .inr (j, .u)) => some (.inr j)
  | (none, .inr (j, .w)) => some (.inr j)

theorem kappa_unit {v : PV k n} {i : Fin (n + 1)} (h : κ v = some (.inl i)) :
    v = (none, .inl (i, .c)) ∨ v = (none, .inl (i, .p)) ∨ v = (none, .inl (i, .q)) ∨
      v = (none, .inl (i, .s)) ∨ (∃ j, v = (some j, .inl (i, .a))) ∨
      (∃ j, v = (some j, .inl (i, .b))) := by
  obtain ⟨_ | j, ⟨i', x⟩ | ⟨i', x⟩⟩ := v <;> cases x <;> simp_all [κ]

theorem kappa_conn {v : PV k n} {j' : Fin n} (h : κ v = some (.inr j')) :
    (∃ j, v = (some j, .inr (j', .y))) ∨ v = (none, .inr (j', .u)) ∨
      v = (none, .inr (j', .w)) := by
  obtain ⟨_ | j, ⟨i', x⟩ | ⟨i', x⟩⟩ := v <;> cases x <;> simp_all [κ]

theorem nbr_la {j : Fin k} {i : Fin (n + 1)} {u : PV k n}
    (h : (PG k n).Adj (some j, .inl (i, .a)) u) :
    u = (none, .inl (i, .b)) ∨ κ u = some (.inl i) := by
  obtain ⟨_ | j', ⟨i', x⟩ | ⟨i', x⟩⟩ := u <;> cases x <;> simp_all [hAdj, UK.adj, κ]

theorem nbr_lb {j : Fin k} {i : Fin (n + 1)} {u : PV k n}
    (h : (PG k n).Adj (some j, .inl (i, .b)) u) :
    u = (none, .inl (i, .a)) ∨ κ u = some (.inl i) := by
  obtain ⟨_ | j', ⟨i', x⟩ | ⟨i', x⟩⟩ := u <;> cases x <;> simp_all [hAdj, UK.adj, κ]

theorem nbr_zleaf {i : Fin (n + 1)} {x : UK} (hx : x = .p ∨ x = .q ∨ x = .s) {u : PV k n}
    (h : (PG k n).Adj (none, .inl (i, x)) u) : κ u = some (.inl i) := by
  rcases hx with rfl | rfl | rfl <;>
    obtain ⟨_ | j', ⟨i', z⟩ | ⟨i', z⟩⟩ := u <;> cases z <;> simp_all [hAdj, UK.adj, κ]

theorem nbr_zc {i : Fin (n + 1)} {u : PV k n} (h : (PG k n).Adj (none, .inl (i, .c)) u) :
    κ u = some (.inl i) ∨
      ∃ j i', u = (some j, .inr (i', .y)) ∧ (i'.val = i.val ∨ i'.val + 1 = i.val) := by
  obtain ⟨_ | j', ⟨i', x⟩ | ⟨i', x⟩⟩ := u <;> cases x <;> simp_all [hAdj, UK.adj, κ]

theorem nbr_ly {j : Fin k} {j' : Fin n} {u : PV k n}
    (h : (PG k n).Adj (some j, .inr (j', .y)) u) :
    u = (none, .inl (j'.castSucc, .c)) ∨ u = (none, .inl (j'.succ, .c)) ∨
      (u.1 = none ∧ κ u = some (.inr j')) := by
  obtain ⟨_ | j₂, ⟨i, x⟩ | ⟨i, x⟩⟩ := u <;> cases x <;>
    simp_all [hAdj, CK.adj, κ, Fin.ext_iff]
  omega

theorem nbr_zuw {j' : Fin n} {x : CK} (hx : x ≠ .y) {u : PV k n}
    (h : (PG k n).Adj (none, .inr (j', x)) u) : ∃ j, u = (some j, .inr (j', .y)) := by
  obtain ⟨_ | j, ⟨i, z⟩ | ⟨i, z⟩⟩ := u <;> cases x <;> cases z <;> simp_all [hAdj, CK.adj]

/-- Leaf copies have a unique neighbour. -/
theorem PG_leaf_unique {j : Fin k} {h : HV n} (hh : h ∈ leafSet n) :
    ∃ w, ∀ u, (PG k n).Adj (some j, h) u → u = w := by
  obtain ⟨w, hw⟩ := HG_leaf_unique hh
  refine ⟨(none, w), fun u hu => ?_⟩
  obtain ⟨x, h'⟩ := u
  rcases x with _ | j'
  · rw [hw h' hu.2]
  · simp at hu

theorem kappa_leaf {j : Fin k} {h : HV n} (hh : h ∈ leafSet n) : κ (some j, h) = none := by
  rcases h with ⟨i, x⟩ | ⟨j', x⟩ <;> cases x <;> simp_all [leafSet, κ]

/-- Claim 1: in a seed-free unit region, `(z, c_i)` is infected first. -/
theorem claim_unit {S : Finset (PV k n)} {τ : PV k n → ℕ} (hτ : Timed (PG k n) S τ)
    (i : Fin (n + 1)) (hU : ∀ v, κ v = some (.inl i) → v ∉ S) :
    ∀ v, κ v = some (.inl i) → τ (none, .inl (i, .c)) ≤ τ v := by
  suffices H : ∀ m v, τ v = m → κ v = some (.inl i) → τ (none, .inl (i, .c)) ≤ τ v from
    fun v => H _ v rfl
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih v hvm hκ
  have IH : ∀ u, τ u < τ v → κ u = some (.inl i) → τ (none, .inl (i, .c)) ≤ τ v :=
    fun u hu hκu => (ih (τ u) (by omega) u rfl hκu).trans hu.le
  obtain ⟨u₁, u₂, hne, h₁, h₂, t₁, t₂⟩ := hτ v (hU v hκ)
  rcases kappa_unit hκ with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact le_rfl
  · exact IH u₁ t₁ (nbr_zleaf (Or.inl rfl) h₁)
  · exact IH u₁ t₁ (nbr_zleaf (Or.inr (Or.inl rfl)) h₁)
  · exact IH u₁ t₁ (nbr_zleaf (Or.inr (Or.inr rfl)) h₁)
  · rcases nbr_la h₁ with rfl | k₁
    · rcases nbr_la h₂ with rfl | k₂
      · exact absurd rfl hne
      · exact IH u₂ t₂ k₂
    · exact IH u₁ t₁ k₁
  · rcases nbr_lb h₁ with rfl | k₁
    · rcases nbr_lb h₂ with rfl | k₂
      · exact absurd rfl hne
      · exact IH u₂ t₂ k₂
    · exact IH u₁ t₁ k₁

/-- A seed-free unit region: `(z, c_i)` has two earlier copies of adjacent connector centres. -/
theorem unit_passive {S : Finset (PV k n)} {τ : PV k n → ℕ} (hτ : Timed (PG k n) S τ)
    (i : Fin (n + 1)) (hU : ∀ v, κ v = some (.inl i) → v ∉ S) :
    ∃ j₁ i₁ j₂ i₂, ((some j₁, .inr (i₁, .y)) : PV k n) ≠ (some j₂, .inr (i₂, .y)) ∧
      (i₁.val = i.val ∨ i₁.val + 1 = i.val) ∧ (i₂.val = i.val ∨ i₂.val + 1 = i.val) ∧
      τ (some j₁, .inr (i₁, .y)) < τ (none, .inl (i, .c)) ∧
      τ (some j₂, .inr (i₂, .y)) < τ (none, .inl (i, .c)) := by
  have hc := claim_unit hτ i hU
  obtain ⟨u₁, u₂, hne, h₁, h₂, t₁, t₂⟩ := hτ _ (hU (none, .inl (i, .c)) (by simp [κ]))
  rcases nbr_zc h₁ with k₁ | ⟨j₁, i₁, rfl, e₁⟩
  · exact absurd (hc u₁ k₁) (not_le.2 t₁)
  rcases nbr_zc h₂ with k₂ | ⟨j₂, i₂, rfl, e₂⟩
  · exact absurd (hc u₂ k₂) (not_le.2 t₂)
  exact ⟨j₁, i₁, j₂, i₂, hne, e₁, e₂, t₁, t₂⟩

/-- Claim 2, copy seed: if every vertex of `C_j'` except the copy `(ℓ_{j₀}, y_{j'})` is a
non-seed, every other vertex of `C_j'` is infected after both adjacent `(z, c)`'s. -/
theorem claim_conn_copy {S : Finset (PV k n)} {τ : PV k n → ℕ} (hτ : Timed (PG k n) S τ)
    (j' : Fin n) (j₀ : Fin k)
    (hC : ∀ v, κ v = some (.inr j') → v ≠ (some j₀, .inr (j', .y)) → v ∉ S) :
    ∀ v, κ v = some (.inr j') → v ≠ (some j₀, .inr (j', .y)) →
      τ (none, .inl (j'.castSucc, .c)) < τ v ∧ τ (none, .inl (j'.succ, .c)) < τ v := by
  suffices H : ∀ m v, τ v = m → κ v = some (.inr j') → v ≠ (some j₀, .inr (j', .y)) →
      τ (none, .inl (j'.castSucc, .c)) < τ v ∧ τ (none, .inl (j'.succ, .c)) < τ v from
    fun v => H _ v rfl
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih v hvm hκ hv0
  have IH : ∀ u, τ u < τ v → κ u = some (.inr j') → u ≠ (some j₀, .inr (j', .y)) →
      τ (none, .inl (j'.castSucc, .c)) < τ v ∧ τ (none, .inl (j'.succ, .c)) < τ v := by
    intro u hu hκu hu0
    have := ih (τ u) (by omega) u rfl hκu hu0
    omega
  obtain ⟨u₁, u₂, hne, h₁, h₂, t₁, t₂⟩ := hτ v (hC v hκ hv0)
  -- a centre `(z, u_j')` or `(z, w_j')`
  have hcentre : ∀ x : CK, x ≠ .y → v = (none, .inr (j', x)) →
      τ (none, .inl (j'.castSucc, .c)) < τ v ∧ τ (none, .inl (j'.succ, .c)) < τ v := by
    rintro x hx rfl
    obtain ⟨a₁, rfl⟩ := nbr_zuw hx h₁
    obtain ⟨a₂, rfl⟩ := nbr_zuw hx h₂
    by_cases e : a₁ = j₀
    · subst e
      exact IH _ t₂ (by simp [κ]) (Ne.symm hne)
    · exact IH _ t₁ (by simp [κ]) (by simp [e])
  rcases kappa_conn hκ with ⟨j, rfl⟩ | rfl | rfl
  · have hside : ∀ u, (PG k n).Adj (some j, .inr (j', .y)) u → τ u < τ (some j, .inr (j', .y)) →
        u = (none, .inl (j'.castSucc, .c)) ∨ u = (none, .inl (j'.succ, .c)) ∨
        (τ (none, .inl (j'.castSucc, .c)) < τ (some j, .inr (j', .y)) ∧
          τ (none, .inl (j'.succ, .c)) < τ (some j, .inr (j', .y))) := by
      intro u hu tu
      rcases nbr_ly hu with e | e | ⟨e1, e2⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · refine Or.inr (Or.inr (IH u tu e2 ?_))
        intro e3
        rw [e3] at e1
        simp at e1
    rcases hside u₁ h₁ t₁ with rfl | rfl | d
    · rcases hside u₂ h₂ t₂ with rfl | rfl | d
      · exact absurd rfl hne
      · exact ⟨t₁, t₂⟩
      · exact d
    · rcases hside u₂ h₂ t₂ with rfl | rfl | d
      · exact ⟨t₂, t₁⟩
      · exact absurd rfl hne
      · exact d
    · exact d
  · exact hcentre .u (by decide) rfl
  · exact hcentre .w (by decide) rfl

/-- Claim 2, one exempt vertex `s₀`: every other vertex of `C_j'` is infected after one of the
adjacent `(z, c)`'s. -/
theorem claim_conn_one {S : Finset (PV k n)} {τ : PV k n → ℕ} (hτ : Timed (PG k n) S τ)
    (j' : Fin n) (s₀ : PV k n) (hC : ∀ v, κ v = some (.inr j') → v ≠ s₀ → v ∉ S) :
    ∀ v, κ v = some (.inr j') → v ≠ s₀ →
      min (τ (none, .inl (j'.castSucc, .c))) (τ (none, .inl (j'.succ, .c))) < τ v := by
  suffices H : ∀ m v, τ v = m → κ v = some (.inr j') → v ≠ s₀ →
      min (τ (none, .inl (j'.castSucc, .c))) (τ (none, .inl (j'.succ, .c))) < τ v from
    fun v => H _ v rfl
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih v hvm hκ hv0
  have IH : ∀ u, τ u < τ v → κ u = some (.inr j') → u ≠ s₀ →
      min (τ (none, .inl (j'.castSucc, .c))) (τ (none, .inl (j'.succ, .c))) < τ v := by
    intro u hu hκu hu0
    have := ih (τ u) (by omega) u rfl hκu hu0
    omega
  obtain ⟨u₁, u₂, hne, h₁, h₂, t₁, t₂⟩ := hτ v (hC v hκ hv0)
  have hcentre : ∀ x : CK, x ≠ .y → v = (none, .inr (j', x)) →
      min (τ (none, .inl (j'.castSucc, .c))) (τ (none, .inl (j'.succ, .c))) < τ v := by
    rintro x hx rfl
    obtain ⟨a₁, rfl⟩ := nbr_zuw hx h₁
    obtain ⟨a₂, rfl⟩ := nbr_zuw hx h₂
    by_cases e : (some a₁, Sum.inr (j', CK.y)) = s₀
    · exact IH _ t₂ (by simp [κ]) (fun e' => hne (e.trans e'.symm))
    · exact IH _ t₁ (by simp [κ]) e
  rcases kappa_conn hκ with ⟨j, rfl⟩ | rfl | rfl
  · have hside : ∀ u, (PG k n).Adj (some j, .inr (j', .y)) u → τ u < τ (some j, .inr (j', .y)) →
        u = s₀ ∨ min (τ (none, .inl (j'.castSucc, .c))) (τ (none, .inl (j'.succ, .c))) <
          τ (some j, .inr (j', .y)) := by
      intro u hu tu
      rcases nbr_ly hu with rfl | rfl | ⟨-, e2⟩
      · exact Or.inr (lt_of_le_of_lt (min_le_left _ _) tu)
      · exact Or.inr (lt_of_le_of_lt (min_le_right _ _) tu)
      · by_cases e : u = s₀
        · exact Or.inl e
        · exact Or.inr (IH u tu e2 e)
    rcases hside u₁ h₁ t₁ with e₁ | d
    · rcases hside u₂ h₂ t₂ with e₂ | d
      · exact absurd (e₁.trans e₂.symm) hne
      · exact d
    · exact d
  · exact hcentre .u (by decide) rfl
  · exact hcentre .w (by decide) rfl

/-- Earlier copies of `y_{j'}` before `(z, c_{j'})`. -/
def cntL (τ : PV k n → ℕ) (j' : Fin n) : ℕ :=
  (univ.filter fun j : Fin k => τ (some j, .inr (j', .y)) < τ (none, .inl (j'.castSucc, .c))).card

/-- Earlier copies of `y_{j'}` before `(z, c_{j'+1})`. -/
def cntR (τ : PV k n → ℕ) (j' : Fin n) : ℕ :=
  (univ.filter fun j : Fin k => τ (some j, .inr (j', .y)) < τ (none, .inl (j'.succ, .c))).card

/-- Claim 2: capped contributions of connector `j'` are at most twice its seeds. -/
theorem conn_ineq (hk : 2 ≤ k) {S : Finset (PV k n)} {τ : PV k n → ℕ}
    (hτ : Timed (PG k n) S τ) (j' : Fin n) :
    min (cntL τ j') 2 + min (cntR τ j') 2 ≤ 2 * (S.filter fun v => κ v = some (.inr j')).card := by
  set X := S.filter fun v => κ v = some (.inr j')
  have hL2 : min (cntL τ j') 2 ≤ 2 := min_le_right _ _
  have hR2 : min (cntR τ j') 2 ≤ 2 := min_le_right _ _
  rcases Nat.lt_or_ge X.card 2 with hlt | hge
  · rcases Nat.lt_or_ge X.card 1 with h0 | h1
    · -- no seeds
      have hnone : ∀ v, κ v = some (.inr j') → v ∉ S := by
        intro v hv hvS
        have : v ∈ X := mem_filter.2 ⟨hvS, hv⟩
        have := card_pos.2 ⟨v, this⟩
        omega
      have hcopy : ∀ j : Fin k, τ (none, .inl (j'.castSucc, .c)) < τ (some j, .inr (j', .y)) ∧
          τ (none, .inl (j'.succ, .c)) < τ (some j, .inr (j', .y)) := by
        intro j
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, j₀ ≠ j := by
          by_cases hj : j.val = 0
          · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (show 1 ≠ j.val by omega)⟩
          · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (show 0 ≠ j.val by omega)⟩
        exact claim_conn_copy hτ j' j₀ (fun v hv _ => hnone v hv) _ (by simp [κ])
          (by simp [Ne.symm hj₀])
      have hL : cntL τ j' = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ h => by have := (hcopy j).1; omega)
      have hR : cntR τ j' = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ h => by have := (hcopy j).2; omega)
      rw [hL, hR]
      simp
    · -- exactly one seed
      obtain ⟨s₀, hs₀⟩ := card_eq_one.1 (by omega : X.card = 1)
      have hs₀X : s₀ ∈ X := by rw [hs₀]; exact mem_singleton_self _
      have hκs₀ : κ s₀ = some (.inr j') := (mem_filter.1 hs₀X).2
      have hC : ∀ v, κ v = some (.inr j') → v ≠ s₀ → v ∉ S := by
        intro v hv hne hvS
        have : v ∈ X := mem_filter.2 ⟨hvS, hv⟩
        rw [hs₀, mem_singleton] at this
        exact hne this
      have hX1 : X.card = 1 := by omega
      rw [hX1]
      rcases kappa_conn hκs₀ with ⟨j₀, rfl⟩ | e | e
      · have hcopy : ∀ j : Fin k, j ≠ j₀ →
            τ (none, .inl (j'.castSucc, .c)) < τ (some j, .inr (j', .y)) ∧
            τ (none, .inl (j'.succ, .c)) < τ (some j, .inr (j', .y)) := fun j hj =>
          claim_conn_copy hτ j' j₀ hC _ (by simp [κ]) (by simp [hj])
        have hL : cntL τ j' ≤ 1 := card_le_one.2 fun a ha b hb => by
          have ha' := (mem_filter.1 ha).2
          have hb' := (mem_filter.1 hb).2
          by_contra hab
          by_cases ha0 : a = j₀
          · have := (hcopy b (fun h => hab (ha0.trans h.symm))).1
            omega
          · have := (hcopy a ha0).1
            omega
        have hR : cntR τ j' ≤ 1 := card_le_one.2 fun a ha b hb => by
          have ha' := (mem_filter.1 ha).2
          have hb' := (mem_filter.1 hb).2
          by_contra hab
          by_cases ha0 : a = j₀
          · have := (hcopy b (fun h => hab (ha0.trans h.symm))).2
            omega
          · have := (hcopy a ha0).2
            omega
        omega
      all_goals
        have hcopy : ∀ j : Fin k, min (τ (none, .inl (j'.castSucc, .c)))
            (τ (none, .inl (j'.succ, .c))) < τ (some j, .inr (j', .y)) := fun j =>
          claim_conn_one hτ j' s₀ hC _ (by simp [κ]) (by rw [e]; simp)
        rcases le_total (τ (none, .inl (j'.castSucc, .c))) (τ (none, .inl (j'.succ, .c))) with
          hle | hle
        · have hL : cntL τ j' = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ h => by
            have := hcopy j
            rw [min_eq_left hle] at this
            omega)
          rw [hL]
          omega
        · have hR : cntR τ j' = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ h => by
            have := hcopy j
            rw [min_eq_right hle] at this
            omega)
          rw [hR]
          omega
  · omega

/-- Earlier copies from the connector to the right of unit `i`. -/
def rightCnt (τ : PV k n → ℕ) (i : Fin (n + 1)) : ℕ :=
  (univ.filter fun j : Fin k => ∃ i' : Fin n, i'.val = i.val ∧
    τ (some j, .inr (i', .y)) < τ (none, .inl (i, .c))).card

/-- Earlier copies from the connector to the left of unit `i`. -/
def leftCnt (τ : PV k n → ℕ) (i : Fin (n + 1)) : ℕ :=
  (univ.filter fun j : Fin k => ∃ i' : Fin n, i'.val + 1 = i.val ∧
    τ (some j, .inr (i', .y)) < τ (none, .inl (i, .c))).card

/-- Unit inequality: a unit without seeds receives capped contribution at least 2. -/
theorem unit_ineq {S : Finset (PV k n)} {τ : PV k n → ℕ} (hτ : Timed (PG k n) S τ)
    (i : Fin (n + 1)) :
    2 ≤ 2 * (S.filter fun v => κ v = some (.inl i)).card + min (leftCnt τ i) 2 +
      min (rightCnt τ i) 2 := by
  rcases Nat.eq_zero_or_pos (S.filter fun v => κ v = some (.inl i)).card with h0 | hpos
  · have hU : ∀ v, κ v = some (.inl i) → v ∉ S := by
      intro v hv hvS
      have : v ∈ S.filter fun v => κ v = some (.inl i) := mem_filter.2 ⟨hvS, hv⟩
      rw [card_eq_zero.1 h0] at this
      simp at this
    obtain ⟨j₁, i₁, j₂, i₂, hne, e₁, e₂, t₁, t₂⟩ := unit_passive hτ i hU
    have hRmem : ∀ j i', i'.val = i.val → τ (some j, .inr (i', .y)) < τ (none, .inl (i, .c)) →
        j ∈ univ.filter fun j : Fin k => ∃ i' : Fin n, i'.val = i.val ∧
          τ (some j, .inr (i', .y)) < τ (none, .inl (i, .c)) :=
      fun j i' e t => mem_filter.2 ⟨mem_univ _, i', e, t⟩
    have hLmem : ∀ j i', i'.val + 1 = i.val →
        τ (some j, .inr (i', .y)) < τ (none, .inl (i, .c)) →
        j ∈ univ.filter fun j : Fin k => ∃ i' : Fin n, i'.val + 1 = i.val ∧
          τ (some j, .inr (i', .y)) < τ (none, .inl (i, .c)) :=
      fun j i' e t => mem_filter.2 ⟨mem_univ _, i', e, t⟩
    rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
    · have hii : i₁ = i₂ := Fin.ext (by omega)
      subst hii
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      have : 2 ≤ rightCnt τ i := by
        rw [← card_pair hj]
        exact card_le_card (insert_subset (hRmem _ _ e₁ t₁)
          (singleton_subset_iff.2 (hRmem _ _ e₂ t₂)))
      omega
    · have h1 : 1 ≤ rightCnt τ i := card_pos.2 ⟨_, hRmem _ _ e₁ t₁⟩
      have h2 : 1 ≤ leftCnt τ i := card_pos.2 ⟨_, hLmem _ _ e₂ t₂⟩
      omega
    · have h1 : 1 ≤ leftCnt τ i := card_pos.2 ⟨_, hLmem _ _ e₁ t₁⟩
      have h2 : 1 ≤ rightCnt τ i := card_pos.2 ⟨_, hRmem _ _ e₂ t₂⟩
      omega
    · have hii : i₁ = i₂ := Fin.ext (by omega)
      subst hii
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      have : 2 ≤ leftCnt τ i := by
        rw [← card_pair hj]
        exact card_le_card (insert_subset (hLmem _ _ e₁ t₁)
          (singleton_subset_iff.2 (hLmem _ _ e₂ t₂)))
      omega
  · omega

theorem rightCnt_castSucc (τ : PV k n → ℕ) (j' : Fin n) :
    rightCnt τ j'.castSucc = cntL τ j' := by
  unfold rightCnt cntL
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc]
  constructor
  · rintro ⟨i', e, h⟩
    rwa [Fin.ext e] at h
  · exact fun h => ⟨j', rfl, h⟩

theorem rightCnt_last (τ : PV k n → ℕ) : rightCnt τ (Fin.last n) = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => ?_)
  rintro ⟨i', e, -⟩
  have := i'.isLt
  simp at e
  omega

theorem leftCnt_succ (τ : PV k n → ℕ) (j' : Fin n) : leftCnt τ j'.succ = cntR τ j' := by
  unfold leftCnt cntR
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, Fin.val_succ]
  constructor
  · rintro ⟨i', e, h⟩
    rwa [Fin.ext (by omega : i'.val = j'.val)] at h
  · exact fun h => ⟨j', rfl, h⟩

theorem leftCnt_zero (τ : PV k n → ℕ) : leftCnt τ 0 = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => ?_)
  rintro ⟨i', e, -⟩
  simp at e

/-- Lower bound of Theorem 2. -/
theorem PG_lower (hk : 2 ≤ k) (S : Finset (PV k n)) (hS : Percolates (PG k n) 2 S) :
    k * (3 * (n + 1) + 2 * n) + (n + 1) ≤ S.card := by
  obtain ⟨τ, hτ⟩ := exists_timed hS
  -- forced leaves
  have hF : (univ.image (some : Fin k → Option (Fin k))) ×ˢ leafSet n ⊆
      S.filter fun v => κ v = none := by
    rintro ⟨x, h⟩ hv
    obtain ⟨hx, hh⟩ := mem_product.1 hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    obtain ⟨w, hw⟩ := PG_leaf_unique (k := k) (j := j) hh
    exact mem_filter.2 ⟨mem_of_unique_nbr hS hw, kappa_leaf hh⟩
  have hFcard : ((univ.image (some : Fin k → Option (Fin k))) ×ˢ leafSet n).card = k * (3 * (n + 1) + 2 * n) := by
    rw [card_product, card_image_of_injective _ (Option.some_injective _), card_univ,
      Fintype.card_fin, card_leafSet]
  have hFle : k * (3 * (n + 1) + 2 * n) ≤ (S.filter fun v => κ v = none).card := by
    have := card_le_card hF
    rw [hFcard] at this
    exact this
  -- fibre decomposition
  have hfib : S.card = (S.filter fun v => κ v = none).card +
      (∑ i : Fin (n + 1), (S.filter fun v => κ v = some (.inl i)).card +
        ∑ j : Fin n, (S.filter fun v => κ v = some (.inr j)).card) := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := univ) (f := κ) (fun _ _ => mem_univ _),
      Fintype.sum_option, Fintype.sum_sum_type]
  -- unit and connector inequalities
  have hsum1 : ∑ _i : Fin (n + 1), 2 ≤ ∑ i : Fin (n + 1),
      (2 * (S.filter fun v => κ v = some (.inl i)).card + min (leftCnt τ i) 2 +
        min (rightCnt τ i) 2) :=
    sum_le_sum fun i _ => unit_ineq hτ i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, sum_add_distrib,
    ← mul_sum] at hsum1
  have hR : ∑ i : Fin (n + 1), min (rightCnt τ i) 2 = ∑ j : Fin n, min (cntL τ j) 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [rightCnt_castSucc, rightCnt_last]
  have hL : ∑ i : Fin (n + 1), min (leftCnt τ i) 2 = ∑ j : Fin n, min (cntR τ j) 2 := by
    rw [Fin.sum_univ_succ]
    simp [leftCnt_succ, leftCnt_zero]
  have hsum2 : ∑ j : Fin n, (min (cntL τ j) 2 + min (cntR τ j) 2) ≤
      ∑ j : Fin n, 2 * (S.filter fun v => κ v = some (.inr j)).card :=
    sum_le_sum fun j _ => conn_ineq hk hτ j
  rw [sum_add_distrib, ← mul_sum] at hsum2
  omega

/-- Upper bound of Theorem 2: leaf copies plus one `(z, c_i)` per unit. -/
theorem PG_upper (hk : 2 ≤ k) : percNum (PG k n) 2 ≤ k * (3 * (n + 1) + 2 * n) + (n + 1) := by
  set F := (univ.image (some : Fin k → Option (Fin k))) ×ˢ leafSet n
  set S := F ∪ univ.image fun i : Fin (n + 1) => ((none : Option (Fin k)), (.inl (i, .c) : HV n))
  obtain ⟨j₀, j₁, h01⟩ : ∃ j₀ j₁ : Fin k, j₀ ≠ j₁ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  have hleaf : ∀ j h, h ∈ leafSet n → Reach (PG k n) 2 S (some j, h) := fun j h hh =>
    Reach.base (mem_union_left _ (mem_product.2 ⟨mem_image.2 ⟨j, mem_univ _, rfl⟩, hh⟩))
  have hp : ∀ j i, Reach (PG k n) 2 S (some j, .inl (i, .p)) :=
    fun j i => hleaf _ _ (by simp [leafSet])
  have hq : ∀ j i, Reach (PG k n) 2 S (some j, .inl (i, .q)) :=
    fun j i => hleaf _ _ (by simp [leafSet])
  have hs : ∀ j i, Reach (PG k n) 2 S (some j, .inl (i, .s)) :=
    fun j i => hleaf _ _ (by simp [leafSet])
  have hu : ∀ j i, Reach (PG k n) 2 S (some j, .inr (i, .u)) :=
    fun j i => hleaf _ _ (by simp [leafSet])
  have hw : ∀ j i, Reach (PG k n) 2 S (some j, .inr (i, .w)) :=
    fun j i => hleaf _ _ (by simp [leafSet])
  have zc : ∀ i, Reach (PG k n) 2 S (none, .inl (i, .c)) :=
    fun i => Reach.base (mem_union_right _ (mem_image.2 ⟨i, mem_univ _, rfl⟩))
  have za : ∀ i, Reach (PG k n) 2 S (none, .inl (i, .a)) := fun i =>
    reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (hp j₀ i) (hq j₀ i)
  have zb : ∀ i, Reach (PG k n) 2 S (none, .inl (i, .b)) := fun i =>
    reach_two (by simp [h01]) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (hs j₀ i)
      (hs j₁ i)
  have zy : ∀ i, Reach (PG k n) 2 S (none, .inr (i, .y)) := fun i =>
    reach_two (by simp) (by simp [hAdj, CK.adj]) (by simp [hAdj, CK.adj]) (hu j₀ i) (hw j₀ i)
  have lc : ∀ j i, Reach (PG k n) 2 S (some j, .inl (i, .c)) := fun j i =>
    reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (za i) (zb i)
  have la : ∀ j i, Reach (PG k n) 2 S (some j, .inl (i, .a)) := fun j i =>
    reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (zb i) (zc i)
  have lb : ∀ j i, Reach (PG k n) 2 S (some j, .inl (i, .b)) := fun j i =>
    reach_two (by simp) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (za i) (zc i)
  have zp : ∀ i, Reach (PG k n) 2 S (none, .inl (i, .p)) := fun i =>
    reach_two (by simp [h01]) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (la j₀ i)
      (la j₁ i)
  have zq : ∀ i, Reach (PG k n) 2 S (none, .inl (i, .q)) := fun i =>
    reach_two (by simp [h01]) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (la j₀ i)
      (la j₁ i)
  have zs : ∀ i, Reach (PG k n) 2 S (none, .inl (i, .s)) := fun i =>
    reach_two (by simp [h01]) (by simp [hAdj, UK.adj]) (by simp [hAdj, UK.adj]) (lb j₀ i)
      (lb j₁ i)
  have ly : ∀ j (i : Fin n), Reach (PG k n) 2 S (some j, .inr (i, .y)) := fun j i =>
    reach_two (u₁ := (none, .inl (i.castSucc, .c))) (u₂ := (none, .inl (i.succ, .c)))
      (by simp [Fin.ext_iff]) (by simp [hAdj]) (by simp [hAdj]) (zc _) (zc _)
  have zu : ∀ i, Reach (PG k n) 2 S (none, .inr (i, .u)) := fun i =>
    reach_two (by simp [h01]) (by simp [hAdj, CK.adj]) (by simp [hAdj, CK.adj]) (ly j₀ i)
      (ly j₁ i)
  have zw : ∀ i, Reach (PG k n) 2 S (none, .inr (i, .w)) := fun i =>
    reach_two (by simp [h01]) (by simp [hAdj, CK.adj]) (by simp [hAdj, CK.adj]) (ly j₀ i)
      (ly j₁ i)
  have hperc : Percolates (PG k n) 2 S := by
    rintro ⟨_ | j, ⟨i, x⟩ | ⟨i, x⟩⟩ <;> cases x
    · exact za i
    · exact zb i
    · exact zc i
    · exact zp i
    · exact zq i
    · exact zs i
    · exact zy i
    · exact zu i
    · exact zw i
    · exact la j i
    · exact lb j i
    · exact lc j i
    · exact hp j i
    · exact hq j i
    · exact hs j i
    · exact ly j i
    · exact hu j i
    · exact hw j i
  refine (percNum_le hperc).trans ((card_union_le _ _).trans ?_)
  have h1 : F.card = k * (3 * (n + 1) + 2 * n) := by
    rw [card_product, card_image_of_injective _ (Option.some_injective _), card_univ,
      Fintype.card_fin, card_leafSet]
  have h2 := card_image_le (s := (univ : Finset (Fin (n + 1))))
    (f := fun i : Fin (n + 1) => ((none : Option (Fin k)), (.inl (i, .c) : HV n)))
  rw [card_univ, Fintype.card_fin] at h2
  omega

theorem PG_percNum (hk : 2 ≤ k) : percNum (PG k n) 2 = k * (3 * (n + 1) + 2 * n) + (n + 1) :=
  le_antisymm (PG_upper hk) (le_percNum (PG_lower hk))

/-- **Theorem 2.** `m(K_{1,k} × H_t, 2) = k (5 t - 2) + t` for `k ≥ 2`, `t ≥ 1`. -/
theorem problem_3_theorem_2 {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    percNum (directProd (starGraph k) (Ht t)) 2 = k * (5 * t - 2) + t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  show percNum (PG k n) 2 = _
  rw [PG_percNum hk, show 5 * (n + 1) - 2 = 3 * (n + 1) + 2 * n by omega]

/-- The product of the factor percolation numbers is `k (5 t - 2)`. -/
theorem problem_3_factor_product {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    percNum (starGraph k) 2 * percNum (Ht t) 2 = k * (5 * t - 2) := by
  rw [starGraph_percNum hk, Ht_percNum ht]

/-- **Problem 3 is false** with an unbounded additive gap. -/
theorem problem_3_false_unbounded_gap (M : ℕ) :
    ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W), Finite V ∧ Finite W ∧
      G.Connected ∧ H.Connected ∧ IsNonBipartite H ∧
      percNum G 2 * percNum H 2 + M ≤ percNum (directProd G H) 2 := by
  refine ⟨Option (Fin 2), HV (M + 1 - 1), starGraph 2, Ht (M + 1), inferInstance, inferInstance,
    starGraph_connected 2, Ht_connected, Ht_nonBipartite, ?_⟩
  rw [problem_3_factor_product (k := 2) (t := M + 1) le_rfl (by omega),
    problem_3_theorem_2 (k := 2) (t := M + 1) le_rfl (by omega)]
  omega

/-- Smallest instance: `m(P₃ × H₁, 2) = 7 > 6 = m(P₃, 2) m(H₁, 2)`. -/
theorem problem_3_smallest :
    percNum (directProd (starGraph 2) (Ht 1)) 2 = 7 ∧
      percNum (starGraph 2) 2 * percNum (Ht 1) 2 = 6 := by
  refine ⟨?_, ?_⟩
  · rw [problem_3_theorem_2 le_rfl le_rfl]
  · rw [problem_3_factor_product le_rfl le_rfl]

end TheoremTwo

end BresarDirectProductPercolation
