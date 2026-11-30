import Mathlib

/-!
# Polluted 2-neighbour bootstrap percolation in grids

B. Brešar, J. Hedžet, M. A. Henning, *On polluted bootstrap percolation in Cartesian grids*,
Australas. J. Combin. 96(1) (2026) 27–37 (arXiv:2506.18345).

For a graph `G`, `m(G,2)` is the least size of a set `S` from which 2-neighbour bootstrap
percolation infects every vertex. Polluted vertices `A` are never infected, so the relevant
graph is `G - A`, and `m_k^max(G,2) = max {m(G - A, 2) : |A| = k}`. Theorem 3.7 of the paper
gives `m_k^max(P_m □ P_n, 2) ≥ m(P_m □ P_n, 2) + k` for `k ≤ ⌈(m-2)(n-2)/2⌉`, and §4 asks
whether equality holds.

This file shows that it does not, and that the gap is unbounded.

* `gridGraph m n` is `P_m □ P_n` on `Fin m × Fin n`; `pollutedGrid m n A` is the induced
  subgraph on `{v | v ∉ A}`.
* `Reach H S` is the bootstrap closure, `Percolates H S` says it is everything, `percNum H` is
  `m(H,2)` and `pollutedMaxPercNum m n k` is `m_k^max(P_m □ P_n, 2)`.
* `perimeter_step`, `perimeter_monovariant`, `perimeter_lower_bound`: adding a vertex with
  `d ≥ 2` infected neighbours changes `per X = ∑_{v ∈ X} (4 - deg_X v)` by `4 - 2d`, hence
  `per H ≤ 4 |S|` for any percolating `S`. `leaf_mem`: a vertex with at most one neighbour
  lies in every percolating set. `gadget_bound` refines the perimeter bound.
* `grid_percNum_eq`: `percNum (gridGraph m n) = (m + n + 1) / 2` for `m, n ≥ 1`.
* `counterexample_7x7`: an 8-cell `A` in the 7 × 7 grid with `m(G - A, 2) = 16 > 7 + 8`.
* `counterexample_8x6_k7`: a 7-cell `A` in the 8 × 6 grid with `m(G - A, 2) = 15 > 7 + 7`.
* `unbounded_gap_family`: for every `p ≥ 1`, an `8p`-cell `A` in the `7 × (6p+1)` grid with
  `m(G - A, 2) ≥ m(G, 2) + 8p + p`.
* `open_problem_false`, `pollutedMax_gap_unbounded`: the same in terms of `m_k^max`.
-/

namespace BresarPollutedGridPercolation

open Finset

/-! ## Bootstrap percolation on an arbitrary graph -/

section General

variable {V : Type*}

/-- The 2-neighbour bootstrap closure of `S` in `H`. -/
inductive Reach (H : SimpleGraph V) (S : Finset V) : V → Prop
  | base {v : V} : v ∈ S → Reach H S v
  | step {v u₁ u₂ : V} : u₁ ≠ u₂ → H.Adj v u₁ → H.Adj v u₂ →
      Reach H S u₁ → Reach H S u₂ → Reach H S v

/-- `S` is a 2-percolating set of `H`. -/
def Percolates (H : SimpleGraph V) (S : Finset V) : Prop := ∀ v, Reach H S v

/-- The 2-percolation number `m(H, 2)`. -/
noncomputable def percNum (H : SimpleGraph V) : ℕ :=
  sInf {s : ℕ | ∃ S : Finset V, S.card = s ∧ Percolates H S}

theorem percNum_le {H : SimpleGraph V} {S : Finset V} (h : Percolates H S) :
    percNum H ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, h⟩

theorem le_percNum {H : SimpleGraph V} {b : ℕ} (hne : ∃ S : Finset V, Percolates H S)
    (h : ∀ S : Finset V, Percolates H S → b ≤ S.card) : b ≤ percNum H := by
  obtain ⟨S, hS⟩ := hne
  obtain ⟨T, hT, hTp⟩ := Nat.sInf_mem
    (s := {s : ℕ | ∃ S : Finset V, S.card = s ∧ Percolates H S}) ⟨S.card, S, rfl, hS⟩
  unfold percNum
  rw [← hT]
  exact h T hTp

theorem percolates_univ [Fintype V] (H : SimpleGraph V) : Percolates H univ :=
  fun v => Reach.base (mem_univ v)

theorem percNum_le_card [Fintype V] (H : SimpleGraph V) : percNum H ≤ Fintype.card V :=
  (percNum_le (percolates_univ H)).trans (by simp)

/-- Leaf lemma: a vertex with at most one neighbour is never infected, so it lies in `S`. -/
theorem leaf_mem {H : SimpleGraph V} {S : Finset V} {v : V} (hS : Percolates H S)
    (hv : ∀ u₁ u₂, H.Adj v u₁ → H.Adj v u₂ → u₁ = u₂) : v ∈ S := by
  cases hS v with
  | base h => exact h
  | step hne h1 h2 _ _ => exact absurd (hv _ _ h1 h2) hne

theorem mem_of_unique_nbr {H : SimpleGraph V} {S : Finset V} {x w : V} (hS : Percolates H S)
    (hx : ∀ u, H.Adj x u → u = w) : x ∈ S :=
  leaf_mem hS (fun u₁ u₂ h1 h2 => (hx u₁ h1).trans (hx u₂ h2).symm)

theorem reach_map {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {S : Finset V} {v : V} (h : Reach G S v) :
    Reach G' (S.map e.toEquiv.toEmbedding) (e v) := by
  induction h with
  | base h => exact Reach.base (mem_map_of_mem _ h)
  | step hne h1 h2 _ _ ih1 ih2 =>
    exact Reach.step (fun h => hne (e.injective h)) (e.map_adj_iff.2 h1)
      (e.map_adj_iff.2 h2) ih1 ih2

theorem percolates_map {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {S : Finset V} (h : Percolates G S) : Percolates G' (S.map e.toEquiv.toEmbedding) := by
  intro w
  have := reach_map e (h (e.symm w))
  rwa [RelIso.apply_symm_apply] at this

section Potential

open Classical

/-- Number of neighbours of `v` inside `X`. -/
noncomputable def nb (H : SimpleGraph V) (X : Finset V) (v : V) : ℕ :=
  (X.filter (fun u => H.Adj v u)).card

/-- The perimeter `∑_{v ∈ X} (4 - deg_X v) = 4|X| - 2e(X)`. -/
noncomputable def phi (H : SimpleGraph V) (X : Finset V) : ℤ :=
  ∑ v ∈ X, (4 - (nb H X v : ℤ))

/-- The perimeter of the whole graph. -/
noncomputable def per [Fintype V] (H : SimpleGraph V) : ℤ := phi H univ

/-- Infection one vertex at a time: each added vertex has at least two infected neighbours. -/
inductive Seq (H : SimpleGraph V) (S : Finset V) : Finset V → Prop
  | base : Seq H S S
  | step {X : Finset V} {v : V} : Seq H S X → v ∉ X → 2 ≤ nb H X v → Seq H S (insert v X)

theorem Seq.subset {H : SimpleGraph V} {S X : Finset V} (h : Seq H S X) : S ⊆ X := by
  induction h with
  | base => exact Subset.refl _
  | step _ _ _ ih => exact ih.trans (subset_insert _ _)

/-- A percolating set can be grown to the whole vertex set one vertex at a time. -/
theorem seq_univ [Fintype V] {H : SimpleGraph V} {S : Finset V} (hS : Percolates H S) :
    Seq H S univ := by
  obtain ⟨X, hX, hmax⟩ := exists_max_image (univ.filter (fun X : Finset V => Seq H S X)) card
    ⟨S, mem_filter.2 ⟨mem_univ _, Seq.base⟩⟩
  have hXs : Seq H S X := (mem_filter.1 hX).2
  have key : ∀ v, Reach H S v → v ∈ X := by
    intro v hv
    induction hv with
    | base h => exact Seq.subset hXs h
    | @step v u₁ u₂ hne h1 h2 _ _ ih1 ih2 =>
      by_contra hvX
      have h2le : 2 ≤ nb H X v :=
        one_lt_card.2 ⟨u₁, mem_filter.2 ⟨ih1, h1⟩, u₂, mem_filter.2 ⟨ih2, h2⟩, hne⟩
      have := hmax _ (mem_filter.2 ⟨mem_univ _, Seq.step hXs hvX h2le⟩)
      rw [card_insert_of_notMem hvX] at this
      omega
  have : X = univ := eq_univ_of_forall (fun v => key v (hS v))
  rw [← this]
  exact hXs

/-- Exact perimeter change when a vertex with `d` neighbours in `X` is added: `4 - 2d`. -/
theorem perimeter_step (H : SimpleGraph V) {X : Finset V} {v : V} (hv : v ∉ X) :
    phi H (insert v X) = phi H X + 4 - 2 * nb H X v := by
  have h1 : nb H (insert v X) v = nb H X v := by
    unfold nb
    rw [filter_insert, if_neg (H.irrefl)]
  have h2 : ∀ u ∈ X, (nb H (insert v X) u : ℤ) = nb H X u + if H.Adj u v then 1 else 0 := by
    intro u _
    unfold nb
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun h' => hv (mem_filter.1 h').1)]
      push_cast
      ring
    · simp
  have h3 : ∑ u ∈ X, (if H.Adj u v then (1 : ℤ) else 0) = nb H X v := by
    rw [sum_boole]
    unfold nb
    congr 2
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, H.adj_symm h.2⟩, fun h => ⟨h.1, H.adj_symm h.2⟩⟩
  have h4 : ∑ u ∈ X, (4 - (nb H (insert v X) u : ℤ)) =
      ∑ u ∈ X, (4 - (nb H X u : ℤ)) - ∑ u ∈ X, (if H.Adj u v then (1 : ℤ) else 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun u hu => by rw [h2 u hu]; ring)
  unfold phi
  rw [sum_insert hv, h1, h4, h3]
  ring

theorem psi_le {H : SimpleGraph V} {S : Finset V} (ℓ : ℕ) (W : Finset V)
    (hW : ∀ w ∈ W, ∀ X : Finset V, S ⊆ X → ℓ ≤ nb H X w) {X : Finset V} (h : Seq H S X) :
    phi H X + (2 * ℓ - 4) * ((W ∩ X).card : ℤ) ≤
      phi H S + (2 * ℓ - 4) * ((W ∩ S).card : ℤ) := by
  induction h with
  | base => exact le_refl _
  | @step X v hX hvX h2 ih =>
    have hsub := Seq.subset hX
    rw [perimeter_step H hvX]
    have h2' : (2 : ℤ) ≤ nb H X v := by exact_mod_cast h2
    by_cases hvW : v ∈ W
    · rw [inter_insert_of_mem hvW, card_insert_of_notMem (fun h => hvX (mem_inter.1 h).2)]
      have h3 : (ℓ : ℤ) ≤ nb H X v := by exact_mod_cast hW v hvW X hsub
      push_cast
      linarith
    · rw [inter_insert_of_notMem hvW]
      linarith

/-- Perimeter monovariant: growing the infected set never increases the perimeter. -/
theorem perimeter_monovariant {H : SimpleGraph V} {S X : Finset V} (h : Seq H S X) :
    phi H X ≤ phi H S := by
  have := psi_le (H := H) 0 ∅ (by simp) h
  simpa using this

/-- Perimeter bound with gadgets: each `w ∈ W` with `ℓ` leaf neighbours adds `2ℓ - 4`. -/
theorem gadget_bound [Fintype V] {H : SimpleGraph V} {S : Finset V} (hS : Percolates H S)
    (ℓ : ℕ) (hℓ : ℓ ≤ 4) (W : Finset V)
    (hW : ∀ w ∈ W, ∃ L : Finset V, ℓ ≤ L.card ∧
      ∀ x ∈ L, H.Adj w x ∧ ∀ u, H.Adj x u → u = w) :
    per H + (2 * ℓ - 4) * (W.card : ℤ) ≤ 4 * S.card := by
  have hW' : ∀ w ∈ W, ∀ X : Finset V, S ⊆ X → ℓ ≤ nb H X w := by
    intro w hw X hX
    obtain ⟨L, hL, hLx⟩ := hW w hw
    refine hL.trans (card_le_card ?_)
    intro x hx
    exact mem_filter.2 ⟨hX (mem_of_unique_nbr hS (hLx x hx).2), (hLx x hx).1⟩
  have h1 := psi_le ℓ W hW' (seq_univ hS)
  rw [inter_univ] at h1
  have hsum : ∑ v ∈ W ∩ S, (ℓ : ℤ) ≤ ∑ v ∈ S, (nb H S v : ℤ) :=
    calc ∑ v ∈ W ∩ S, (ℓ : ℤ) ≤ ∑ v ∈ W ∩ S, (nb H S v : ℤ) :=
          sum_le_sum (fun v hv => by exact_mod_cast hW' v (mem_inter.1 hv).1 S (Subset.refl _))
      _ ≤ ∑ v ∈ S, (nb H S v : ℤ) :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  rw [sum_const, nsmul_eq_mul] at hsum
  have h2 : phi H S = 4 * S.card - ∑ v ∈ S, (nb H S v : ℤ) := by
    unfold phi
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have h3 : (0 : ℤ) ≤ ((W ∩ S).card : ℤ) := by positivity
  have h4 : (ℓ : ℤ) ≤ 4 := by exact_mod_cast hℓ
  have h5 : 0 ≤ (4 - (ℓ : ℤ)) * ((W ∩ S).card : ℤ) := mul_nonneg (by linarith) h3
  unfold per
  nlinarith

/-- The perimeter lower bound `per H ≤ 4 |S|` for every percolating set `S`. -/
theorem perimeter_lower_bound [Fintype V] {H : SimpleGraph V} {S : Finset V}
    (hS : Percolates H S) : per H ≤ 4 * S.card := by
  have := gadget_bound hS 0 (by norm_num) ∅ (by simp)
  simpa using this

end Potential

end General

/-! ## Grids -/

/-- Adjacency in `P_m □ P_n`. -/
def gridAdj (m n : ℕ) (a b : Fin m × Fin n) : Prop :=
  (a.1.val = b.1.val ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
    (a.2.val = b.2.val ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

instance (m n : ℕ) : DecidableRel (gridAdj m n) := fun a b =>
  inferInstanceAs (Decidable
    ((a.1.val = b.1.val ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
      (a.2.val = b.2.val ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))))

/-- The grid graph `P_m □ P_n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj := gridAdj m n
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun a h => by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

instance (m n : ℕ) : DecidableRel (gridGraph m n).Adj :=
  inferInstanceAs (DecidableRel (gridAdj m n))

/-- The polluted grid `P_m □ P_n - A`: the subgraph induced on `{v | v ∉ A}`. -/
abbrev pollutedGrid (m n : ℕ) (A : Finset (Fin m × Fin n)) :
    SimpleGraph {v : Fin m × Fin n // v ∉ A} :=
  (gridGraph m n).induce {v | v ∉ A}

/-- `m_k^max(P_m □ P_n, 2)`. -/
noncomputable def pollutedMaxPercNum (m n k : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ A : Finset (Fin m × Fin n), A.card = k ∧ s = percNum (pollutedGrid m n A)}

/-- Interior vertices (degree 4). -/
def interior {m n : ℕ} (v : Fin m × Fin n) : Prop :=
  0 < v.1.val ∧ v.1.val + 1 < m ∧ 0 < v.2.val ∧ v.2.val + 1 < n

instance {m n : ℕ} (v : Fin m × Fin n) : Decidable (interior v) :=
  inferInstanceAs (Decidable (0 < v.1.val ∧ v.1.val + 1 < m ∧ 0 < v.2.val ∧ v.2.val + 1 < n))

section Grid

variable {m n : ℕ}

theorem gridAdj_mk {i j i' j' : ℕ} {hi : i < m} {hj : j < n} {hi' : i' < m} {hj' : j' < n} :
    gridAdj m n (⟨i, hi⟩, ⟨j, hj⟩) (⟨i', hi'⟩, ⟨j', hj'⟩) ↔
      (i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i)) :=
  Iff.rfl

theorem le_pollutedMax {k : ℕ} {A : Finset (Fin m × Fin n)} (hA : A.card = k) :
    percNum (pollutedGrid m n A) ≤ pollutedMaxPercNum m n k := by
  apply le_csSup
  · refine ⟨m * n, ?_⟩
    rintro s ⟨B, -, rfl⟩
    calc percNum (pollutedGrid m n B) ≤ Fintype.card {v : Fin m × Fin n // v ∉ B} :=
          percNum_le_card _
      _ ≤ Fintype.card (Fin m × Fin n) := Fintype.card_subtype_le _
      _ = m * n := by simp
  · exact ⟨A, hA, rfl⟩

/-! ### Degrees and perimeters -/

/-- Degree in the grid. -/
def gdeg (v : Fin m × Fin n) : ℕ := (univ.filter (fun u => gridAdj m n v u)).card

theorem sum_fin_eq (k c : ℕ) :
    ∑ b : Fin k, (if b.val = c then (1 : ℤ) else 0) = if c < k then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x = c then (1 : ℤ) else 0) k]
  simp

theorem sum_fin_succ_eq (k c : ℕ) :
    ∑ b : Fin k, (if b.val + 1 = c then (1 : ℤ) else 0) = if 0 < c ∧ c ≤ k then 1 else 0 := by
  rcases c with _ | c
  · simp
  · have : ∀ b : Fin k, (b.val + 1 = c + 1) = (b.val = c) := fun b => by simp
    simp only [this, sum_fin_eq]
    split_ifs <;> omega

theorem ind_spec (p : Prop) [Decidable p] :
    ∃ x : ℕ, (if p then 1 else 0) = x ∧ ((p ∧ x = 1) ∨ (¬ p ∧ x = 0)) := by
  by_cases h : p
  · exact ⟨1, if_pos h, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨0, if_neg h, Or.inr ⟨h, rfl⟩⟩

theorem card_fin_eq (k c : ℕ) :
    (univ.filter (fun b : Fin k => b.val = c)).card = if c < k then 1 else 0 := by
  rw [card_filter, Fin.sum_univ_eq_sum_range (fun x => if x = c then 1 else 0) k]
  simp

theorem card_fin_succ_eq (k c : ℕ) :
    (univ.filter (fun b : Fin k => b.val + 1 = c)).card = if 0 < c ∧ c ≤ k then 1 else 0 := by
  rcases c with _ | c
  · simp
  · have : univ.filter (fun b : Fin k => b.val + 1 = c + 1) = univ.filter (fun b => b.val = c) := by
      ext b
      simp
    rw [this, card_fin_eq]
    split_ifs <;> omega

theorem sum_prod_ind (P : Fin m → Prop) (Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ v : Fin m × Fin n, (if P v.1 ∧ Q v.2 then 1 else 0) =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [← card_product, ← filter_product, univ_product_univ, card_filter]

theorem gdeg_nat (v : Fin m × Fin n) : gdeg v =
    (univ.filter (fun x : Fin m => x.val = v.1.val)).card *
        (univ.filter (fun y : Fin n => y.val = v.2.val + 1)).card +
      (univ.filter (fun x : Fin m => x.val = v.1.val)).card *
        (univ.filter (fun y : Fin n => y.val + 1 = v.2.val)).card +
      (univ.filter (fun x : Fin m => x.val = v.1.val + 1)).card *
        (univ.filter (fun y : Fin n => y.val = v.2.val)).card +
      (univ.filter (fun x : Fin m => x.val + 1 = v.1.val)).card *
        (univ.filter (fun y : Fin n => y.val = v.2.val)).card := by
  have key : ∀ u : Fin m × Fin n, (if gridAdj m n v u then 1 else 0) =
      (if u.1.val = v.1.val ∧ u.2.val = v.2.val + 1 then 1 else 0) +
      (if u.1.val = v.1.val ∧ u.2.val + 1 = v.2.val then 1 else 0) +
      (if u.1.val = v.1.val + 1 ∧ u.2.val = v.2.val then 1 else 0) +
      (if u.1.val + 1 = v.1.val ∧ u.2.val = v.2.val then 1 else 0) := by
    intro u
    obtain ⟨x0, e0, h0⟩ := ind_spec (gridAdj m n v u)
    obtain ⟨x1, e1, h1⟩ := ind_spec (u.1.val = v.1.val ∧ u.2.val = v.2.val + 1)
    obtain ⟨x2, e2, h2⟩ := ind_spec (u.1.val = v.1.val ∧ u.2.val + 1 = v.2.val)
    obtain ⟨x3, e3, h3⟩ := ind_spec (u.1.val = v.1.val + 1 ∧ u.2.val = v.2.val)
    obtain ⟨x4, e4, h4⟩ := ind_spec (u.1.val + 1 = v.1.val ∧ u.2.val = v.2.val)
    rw [e0, e1, e2, e3, e4]
    unfold gridAdj at h0
    omega
  rw [← sum_prod_ind, ← sum_prod_ind, ← sum_prod_ind, ← sum_prod_ind, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  unfold gdeg
  rw [card_filter]
  exact sum_congr rfl (fun u _ => key u)

theorem gdeg_eq_nat (v : Fin m × Fin n) : gdeg v =
    (if 0 < v.1.val then 1 else 0) + (if v.1.val + 1 < m then 1 else 0) +
      (if 0 < v.2.val then 1 else 0) + (if v.2.val + 1 < n then 1 else 0) := by
  rw [gdeg_nat]
  simp only [card_fin_eq, card_fin_succ_eq]
  have := v.1.isLt
  have := v.2.isLt
  split_ifs <;> omega

theorem gdeg_eq (v : Fin m × Fin n) : (gdeg v : ℤ) =
    (if 0 < v.1.val then 1 else 0) + (if v.1.val + 1 < m then 1 else 0) +
      (if 0 < v.2.val then 1 else 0) + (if v.2.val + 1 < n then 1 else 0) := by
  have := gdeg_eq_nat v
  exact_mod_cast this

theorem gdeg_interior {v : Fin m × Fin n} (h : interior v) : (gdeg v : ℤ) = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [gdeg_eq, if_pos h1, if_pos h2, if_pos h3, if_pos h4]
  norm_num

theorem sum_fst (f : Fin m → ℤ) : ∑ v : Fin m × Fin n, f v.1 = n * ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  simp [mul_sum]

theorem sum_snd (g : Fin n → ℤ) : ∑ v : Fin m × Fin n, g v.2 = m * ∑ y, g y := by
  rw [Fintype.sum_prod_type]
  simp

theorem sum_four_sub_gdeg (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ v : Fin m × Fin n, (4 - (gdeg v : ℤ)) = 2 * ((m : ℤ) + n) := by
  have key : ∀ v : Fin m × Fin n, 4 - (gdeg v : ℤ) =
      (if v.1.val = 0 then (1 : ℤ) else 0) + (if v.1.val + 1 = m then (1 : ℤ) else 0) +
        (if v.2.val = 0 then (1 : ℤ) else 0) + (if v.2.val + 1 = n then (1 : ℤ) else 0) := by
    intro v
    rw [gdeg_eq]
    have := v.1.isLt
    have := v.2.isLt
    split_ifs <;> omega
  rw [sum_congr rfl (fun v _ => key v), sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_fst (fun x : Fin m => if x.val = 0 then (1 : ℤ) else 0),
    sum_fst (fun x : Fin m => if x.val + 1 = m then (1 : ℤ) else 0),
    sum_snd (fun y : Fin n => if y.val = 0 then (1 : ℤ) else 0),
    sum_snd (fun y : Fin n => if y.val + 1 = n then (1 : ℤ) else 0)]
  simp only [sum_fin_eq, sum_fin_succ_eq]
  split_ifs <;> omega

theorem nb_gridGraph (v : Fin m × Fin n) : nb (gridGraph m n) univ v = gdeg v := by
  unfold nb gdeg
  apply congrArg
  ext u
  simp only [mem_filter]
  exact Iff.rfl

/-- `per(P_m □ P_n) = 2(m + n)`. -/
theorem per_gridGraph (hm : 1 ≤ m) (hn : 1 ≤ n) : per (gridGraph m n) = 2 * ((m : ℤ) + n) := by
  unfold per phi
  rw [sum_congr rfl (fun v _ => by rw [nb_gridGraph v])]
  exact sum_four_sub_gdeg hm hn

/-- Number of neighbours of `v` in `A`. -/
def acnt (A : Finset (Fin m × Fin n)) (v : Fin m × Fin n) : ℕ :=
  (A.filter (fun a => gridAdj m n v a)).card

theorem nb_pollutedGrid (A : Finset (Fin m × Fin n)) (v : {v : Fin m × Fin n // v ∉ A}) :
    (nb (pollutedGrid m n A) univ v : ℤ) = gdeg v.1 - acnt A v.1 := by
  have e1 : nb (pollutedGrid m n A) univ v =
      ((univ.filter (fun u => gridAdj m n v.1 u)).filter (fun u => u ∉ A)).card := by
    unfold nb
    refine card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu, u.2⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      exact ⟨⟨b, hb.2⟩, by simp only [mem_filter, mem_univ, true_and]; exact hb.1, rfl⟩
  have e2 := card_filter_add_card_filter_not
    (s := univ.filter (fun u => gridAdj m n v.1 u)) (fun u => u ∈ A)
  have e3 : (univ.filter (fun u => gridAdj m n v.1 u)).filter (fun u => u ∈ A) =
      A.filter (fun a => gridAdj m n v.1 a) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [e3] at e2
  unfold gdeg acnt
  rw [e1]
  omega

/-- Removing an independent set `A` of interior vertices adds `4|A|` to the perimeter. -/
theorem per_pollutedGrid (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Finset (Fin m × Fin n))
    (hint : ∀ a ∈ A, interior a) (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ gridAdj m n a b) :
    per (pollutedGrid m n A) = 2 * ((m : ℤ) + n) + 4 * A.card := by
  have hsum : per (pollutedGrid m n A) =
      ∑ v ∈ univ.filter (fun v => v ∉ A), (4 - (gdeg v : ℤ) + (acnt A v : ℤ)) := by
    unfold per phi
    rw [sum_congr rfl (fun v _ => show 4 - (nb (pollutedGrid m n A) univ v : ℤ) =
      4 - (gdeg v.1 : ℤ) + (acnt A v.1 : ℤ) by rw [nb_pollutedGrid]; ring)]
    exact (sum_subtype (p := fun v => v ∉ A) (univ.filter (fun v => v ∉ A))
      (fun v => by simp) (fun v => 4 - (gdeg v : ℤ) + (acnt A v : ℤ))).symm
  have hsplit := sum_filter_add_sum_filter_not univ (fun v => v ∈ A)
    (fun v => 4 - (gdeg v : ℤ))
  have hA : univ.filter (fun v => v ∈ A) = A := by
    ext v
    simp
  rw [hA, sum_four_sub_gdeg hm hn] at hsplit
  have hzero : ∑ v ∈ A, (4 - (gdeg v : ℤ)) = 0 :=
    sum_eq_zero (fun a ha => by rw [gdeg_interior (hint a ha)]; norm_num)
  have hc : ∑ v ∈ univ.filter (fun v => v ∉ A), acnt A v = ∑ a ∈ A, gdeg a := by
    unfold acnt gdeg
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun a ha => ?_)
    rw [sum_filter]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : v ∈ A
    · have h1 : ¬ gridAdj m n a v := hind a ha v hv
      simp [hv, h1]
    · by_cases h : gridAdj m n v a
      · have h' : gridAdj m n a v := (gridGraph m n).adj_symm h
        simp [hv, h, h']
      · have h' : ¬ gridAdj m n a v := fun h'' => h ((gridGraph m n).adj_symm h'')
        simp [hv, h, h']
  have hc' : ∑ v ∈ univ.filter (fun v => v ∉ A), (acnt A v : ℤ) = 4 * A.card := by
    rw [← Nat.cast_sum, hc]
    push_cast
    rw [sum_congr rfl (fun a ha => gdeg_interior (hint a ha)), sum_const, nsmul_eq_mul]
    ring
  rw [hsum, sum_add_distrib, hc']
  linarith

/-! ### Grid percolation number -/

/-- Seed cells for `m ≤ n`: the diagonal of the left `m × m` square, then one cell in row 0
for every two further columns. -/
def seedFun (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (t : Fin ((m + n + 1) / 2)) :
    Fin m × Fin n :=
  if h : t.val < m then (⟨t.val, h⟩, ⟨t.val, by omega⟩)
  else (⟨0, by omega⟩, ⟨min (2 * t.val - m + 1) (n - 1), by omega⟩)

def seedSet (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : Finset (Fin m × Fin n) :=
  univ.image (seedFun m n hm hmn)

theorem seedSet_card (hm : 1 ≤ m) (hmn : m ≤ n) : (seedSet m n hm hmn).card ≤ (m + n + 1) / 2 :=
  card_image_le.trans (by simp)

theorem diag_mem (hm : 1 ≤ m) (hmn : m ≤ n) (i : ℕ) (hi : i < m) (hi' : i < n) :
    ((⟨i, hi⟩, ⟨i, hi'⟩) : Fin m × Fin n) ∈ seedSet m n hm hmn := by
  refine mem_image.2 ⟨⟨i, by omega⟩, mem_univ _, ?_⟩
  unfold seedFun
  rw [dif_pos hi]

theorem row0_mem (hm : 1 ≤ m) (hmn : m ≤ n) (j : ℕ) (hj : j < n) (hjm : m ≤ j)
    (hodd : (j - m) % 2 = 1 ∨ j + 1 = n) :
    ((⟨0, by omega⟩, ⟨j, hj⟩) : Fin m × Fin n) ∈ seedSet m n hm hmn := by
  refine mem_image.2 ⟨⟨m + (j - m) / 2, by omega⟩, mem_univ _, ?_⟩
  unfold seedFun
  rw [dif_neg (show ¬ (m + (j - m) / 2 < m) by omega)]
  exact Prod.ext rfl (Fin.ext (show min (2 * (m + (j - m) / 2) - m + 1) (n - 1) = j by omega))

theorem reach_upper (hm : 1 ≤ m) (hmn : m ≤ n) : ∀ d i j (hi : i < m) (hj : j < n),
    j < m → j = i + d → Reach (gridGraph m n) (seedSet m n hm hmn) (⟨i, hi⟩, ⟨j, hj⟩) := by
  intro d
  induction d with
  | zero =>
    intro i j hi hj _ h
    obtain rfl : j = i := by omega
    exact Reach.base (diag_mem hm hmn _ _ _)
  | succ d ih =>
    intro i j hi hj hjm h
    refine Reach.step (u₁ := (⟨i, hi⟩, ⟨j - 1, by omega⟩)) (u₂ := (⟨i + 1, by omega⟩, ⟨j, hj⟩))
      ?_ (gridAdj_mk.2 (by omega)) (gridAdj_mk.2 (by omega))
      (ih _ _ _ _ (by omega) (by omega)) (ih _ _ _ _ hjm (by omega))
    intro h'
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
    omega

theorem reach_lower (hm : 1 ≤ m) (hmn : m ≤ n) : ∀ d i j (hi : i < m) (hj : j < n),
    i = j + d → Reach (gridGraph m n) (seedSet m n hm hmn) (⟨i, hi⟩, ⟨j, hj⟩) := by
  intro d
  induction d with
  | zero =>
    intro i j hi hj h
    obtain rfl : i = j := by omega
    exact Reach.base (diag_mem hm hmn _ _ _)
  | succ d ih =>
    intro i j hi hj h
    refine Reach.step (u₁ := (⟨i - 1, by omega⟩, ⟨j, hj⟩)) (u₂ := (⟨i, hi⟩, ⟨j + 1, by omega⟩))
      ?_ (gridAdj_mk.2 (by omega)) (gridAdj_mk.2 (by omega))
      (ih _ _ _ _ (by omega)) (ih _ _ _ _ (by omega))
    intro h'
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
    omega

theorem reach_all (hm : 1 ≤ m) (hmn : m ≤ n) : ∀ j i (hi : i < m) (hj : j < n),
    Reach (gridGraph m n) (seedSet m n hm hmn) (⟨i, hi⟩, ⟨j, hj⟩) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro i hi hj
  by_cases hjm : j < m
  · rcases le_total i j with h | h
    · exact reach_upper hm hmn (j - i) i j hi hj hjm (by omega)
    · exact reach_lower hm hmn (i - j) i j hi hj (by omega)
  · have h0 : Reach (gridGraph m n) (seedSet m n hm hmn) (⟨0, by omega⟩, ⟨j, hj⟩) := by
      by_cases hodd : (j - m) % 2 = 1 ∨ j + 1 = n
      · exact Reach.base (row0_mem hm hmn j hj (by omega) hodd)
      · refine Reach.step (u₁ := (⟨0, by omega⟩, ⟨j - 1, by omega⟩))
          (u₂ := (⟨0, by omega⟩, ⟨j + 1, by omega⟩))
          ?_ (gridAdj_mk.2 (by omega)) (gridAdj_mk.2 (by omega))
          (ihj (j - 1) (by omega) 0 (by omega) (by omega))
          (Reach.base (row0_mem hm hmn (j + 1) (by omega) (by omega) (Or.inl (by omega))))
        intro h'
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
        omega
    induction i with
    | zero => exact h0
    | succ i ih =>
      refine Reach.step (u₁ := (⟨i, by omega⟩, ⟨j, hj⟩)) (u₂ := (⟨i + 1, hi⟩, ⟨j - 1, by omega⟩))
        ?_ (gridAdj_mk.2 (by omega)) (gridAdj_mk.2 (by omega))
        (ih (by omega) h0) (ihj (j - 1) (by omega) (i + 1) hi (by omega))
      intro h'
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
      omega

theorem seedSet_percolates (hm : 1 ≤ m) (hmn : m ≤ n) :
    Percolates (gridGraph m n) (seedSet m n hm hmn) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  exact reach_all hm hmn j i hi hj

/-- Transposition `P_m □ P_n ≅ P_n □ P_m`. -/
def gridSwap (m n : ℕ) : gridGraph m n ≃g gridGraph n m where
  toEquiv := Equiv.prodComm (Fin m) (Fin n)
  map_rel_iff' := by
    intro a b
    show gridAdj n m (a.2, a.1) (b.2, b.1) ↔ gridAdj m n a b
    unfold gridAdj
    exact or_comm

theorem grid_upper (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ S : Finset (Fin m × Fin n), Percolates (gridGraph m n) S ∧ S.card ≤ (m + n + 1) / 2 := by
  rcases le_total m n with hmn | hnm
  · exact ⟨_, seedSet_percolates hm hmn, seedSet_card hm hmn⟩
  · refine ⟨(seedSet n m hn hnm).map (gridSwap m n).symm.toEquiv.toEmbedding,
      percolates_map _ (seedSet_percolates hn hnm), ?_⟩
    rw [card_map]
    have := seedSet_card hn hnm
    omega

/-- `m(P_m □ P_n, 2) = ⌈(m + n)/2⌉`. -/
theorem grid_percNum_eq (hm : 1 ≤ m) (hn : 1 ≤ n) :
    percNum (gridGraph m n) = (m + n + 1) / 2 := by
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := grid_upper hm hn
    exact (percNum_le hS).trans hc
  · refine le_percNum ⟨univ, percolates_univ _⟩ (fun S hS => ?_)
    have := perimeter_lower_bound hS
    rw [per_gridGraph hm hn] at this
    omega

/-! ### Lower bounds for polluted grids -/

/-- Neighbours `u ∉ A` of `w` whose only neighbour outside `A` is `w`. -/
def leafNbrs (A : Finset (Fin m × Fin n)) (w : Fin m × Fin n) : Finset (Fin m × Fin n) :=
  univ.filter (fun u => gridAdj m n w u ∧ u ∉ A ∧ ∀ z, z ∉ A → gridAdj m n u z → z = w)

/-- Perimeter bound for `P_m □ P_n - A` with `A` independent and interior, refined by gadget
centres `w ∈ W` that have `ℓ` leaf neighbours. -/
theorem polluted_gadget_bound (hm : 1 ≤ m) (hn : 1 ≤ n) {A : Finset (Fin m × Fin n)}
    (hint : ∀ a ∈ A, interior a) (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ gridAdj m n a b)
    (ℓ : ℕ) (hℓ : ℓ ≤ 4) (W : Finset (Fin m × Fin n))
    (hW : ∀ w ∈ W, w ∉ A ∧ ℓ ≤ (leafNbrs A w).card)
    {S : Finset {v : Fin m × Fin n // v ∉ A}} (hS : Percolates (pollutedGrid m n A) S) :
    2 * ((m : ℤ) + n) + 4 * A.card + (2 * ℓ - 4) * W.card ≤ 4 * S.card := by
  have hWA : ∀ w ∈ W, w ∉ A := fun w hw => (hW w hw).1
  have hcard : (W.subtype (fun v => v ∉ A)).card = W.card := by
    rw [card_subtype, filter_true_of_mem hWA]
  have := gadget_bound hS ℓ hℓ (W.subtype (fun v => v ∉ A)) ?_
  · rw [per_pollutedGrid hm hn A hint hind, hcard] at this
    exact this
  · intro w hw
    have hw' : w.1 ∈ W := mem_subtype.1 hw
    refine ⟨(leafNbrs A w.1).subtype (fun v => v ∉ A), ?_, ?_⟩
    · rw [card_subtype, filter_true_of_mem (fun u hu => (mem_filter.1 hu).2.2.1)]
      exact (hW _ hw').2
    · intro x hx
      obtain ⟨_, hadj, _, huniq⟩ := mem_filter.1 (mem_subtype.1 hx)
      exact ⟨hadj, fun u hu => Subtype.ext (huniq u.1 u.2 hu)⟩

/-! ### Explicit percolating sets for polluted grids -/

/-- One synchronous round of bootstrap percolation outside `A`. -/
def roundStep (m n : ℕ) (A X : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  X ∪ univ.filter (fun v => v ∉ A ∧ 2 ≤ (X.filter (fun u => gridAdj m n v u)).card)

theorem reach_of_iterate (A S : Finset (Fin m × Fin n)) (hSA : ∀ v ∈ S, v ∉ A) :
    ∀ k, ∀ v ∈ (roundStep m n A)^[k] S,
      ∃ hv : v ∉ A, Reach (pollutedGrid m n A) (S.subtype (fun v => v ∉ A)) ⟨v, hv⟩ := by
  intro k
  induction k with
  | zero =>
    intro v hv
    exact ⟨hSA v hv, Reach.base (mem_subtype.2 hv)⟩
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    unfold roundStep at hv
    rcases mem_union.1 hv with h | h
    · exact ih v h
    · obtain ⟨_, hvA, h2⟩ := mem_filter.1 h
      obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := one_lt_card.1 (lt_of_lt_of_le one_lt_two h2)
      obtain ⟨hu₁X, hadj₁⟩ := mem_filter.1 hu₁
      obtain ⟨hu₂X, hadj₂⟩ := mem_filter.1 hu₂
      obtain ⟨h1A, r1⟩ := ih u₁ hu₁X
      obtain ⟨h2A, r2⟩ := ih u₂ hu₂X
      exact ⟨hvA, Reach.step (u₁ := ⟨u₁, h1A⟩) (u₂ := ⟨u₂, h2A⟩)
        (fun h => hne (congrArg Subtype.val h)) hadj₁ hadj₂ r1 r2⟩

theorem percolates_of_iterate (A S : Finset (Fin m × Fin n)) (hSA : ∀ v ∈ S, v ∉ A) (k : ℕ)
    (h : (roundStep m n A)^[k] S = univ.filter (fun v => v ∉ A)) :
    Percolates (pollutedGrid m n A) (S.subtype (fun v => v ∉ A)) := by
  rintro ⟨v, hv⟩
  obtain ⟨_, hr⟩ := reach_of_iterate A S hSA k v (by rw [h]; exact mem_filter.2 ⟨mem_univ _, hv⟩)
  exact hr

theorem card_subtype_of_disjoint (A S : Finset (Fin m × Fin n)) (hSA : ∀ v ∈ S, v ∉ A) :
    (S.subtype (fun v => v ∉ A)).card = S.card := by
  rw [card_subtype, filter_true_of_mem hSA]

end Grid

/-! ## The 7 × 7 grid with k = 8 -/

/-- The ring of 8 cells around the centre `(3,3)`; the plus pentomino `N[(3,3)]` becomes a
component of `G - A`. -/
def A77 : Finset (Fin 7 × Fin 7) := {(5, 3), (1, 3), (3, 5), (3, 1), (4, 4), (4, 2), (2, 4), (2, 2)}

def S77 : Finset (Fin 7 × Fin 7) :=
  {(0, 0), (0, 4), (0, 6), (1, 2), (2, 0), (2, 3), (2, 5), (3, 2), (3, 4), (4, 1), (4, 3),
    (4, 5), (5, 2), (5, 6), (6, 0), (6, 4)}

theorem A77_card : A77.card = 8 := by decide +kernel
theorem A77_interior : ∀ a ∈ A77, interior a := by decide +kernel
theorem A77_indep : ∀ a ∈ A77, ∀ b ∈ A77, ¬ gridAdj 7 7 a b := by decide +kernel
theorem A77_gadget : ∀ w ∈ ({(3, 3)} : Finset (Fin 7 × Fin 7)),
    w ∉ A77 ∧ 4 ≤ (leafNbrs A77 w).card := by decide +kernel
theorem S77_card : S77.card = 16 := by decide +kernel
theorem S77_disjoint : ∀ v ∈ S77, v ∉ A77 := by decide +kernel
theorem S77_rounds : (roundStep 7 7 A77)^[5] S77 = univ.filter (fun v => v ∉ A77) := by
  decide +kernel

theorem polluted77_percNum : percNum (pollutedGrid 7 7 A77) = 16 := by
  apply le_antisymm
  · have h := percNum_le (percolates_of_iterate A77 S77 S77_disjoint 5 S77_rounds)
    rwa [card_subtype_of_disjoint A77 S77 S77_disjoint, S77_card] at h
  · refine le_percNum ⟨univ, percolates_univ _⟩ (fun S hS => ?_)
    have := polluted_gadget_bound (by norm_num) (by norm_num) A77_interior A77_indep 4
      (by norm_num) {(3, 3)} A77_gadget hS
    rw [A77_card] at this
    simp at this
    omega

/-- Main counterexample: `m(P_7 □ P_7 - A, 2) = 16 > 15 = m(P_7 □ P_7, 2) + 8`, with
`8 ≤ ⌈5 · 5 / 2⌉ = 13`. -/
theorem counterexample_7x7 : ∃ A : Finset (Fin 7 × Fin 7), A.card = 8 ∧
    8 ≤ ((7 - 2) * (7 - 2) + 1) / 2 ∧ percNum (gridGraph 7 7) = 7 ∧
    percNum (pollutedGrid 7 7 A) = 16 ∧
    percNum (gridGraph 7 7) + A.card < percNum (pollutedGrid 7 7 A) := by
  refine ⟨A77, A77_card, by norm_num, ?_, polluted77_percNum, ?_⟩
  · rw [grid_percNum_eq (by norm_num) (by norm_num)]
  · rw [grid_percNum_eq (by norm_num) (by norm_num), polluted77_percNum, A77_card]
    norm_num

/-! ## The 8 × 6 grid with k = 7 (T gadget) -/

/-- Three leaves `(4,2)`, `(2,2)`, `(3,3)` hang off the centre `(3,2)`. -/
def A86 : Finset (Fin 8 × Fin 6) := {(5, 2), (4, 3), (4, 1), (1, 2), (2, 3), (2, 1), (3, 4)}

def S86 : Finset (Fin 8 × Fin 6) :=
  {(0, 0), (0, 4), (1, 1), (1, 3), (2, 2), (2, 4), (3, 0), (3, 3), (3, 5), (4, 2), (5, 0),
    (5, 3), (5, 5), (6, 2), (7, 1)}

theorem A86_card : A86.card = 7 := by decide +kernel
theorem A86_interior : ∀ a ∈ A86, interior a := by decide +kernel
theorem A86_indep : ∀ a ∈ A86, ∀ b ∈ A86, ¬ gridAdj 8 6 a b := by decide +kernel
theorem A86_gadget : ∀ w ∈ ({(3, 2)} : Finset (Fin 8 × Fin 6)),
    w ∉ A86 ∧ 3 ≤ (leafNbrs A86 w).card := by decide +kernel
theorem S86_card : S86.card = 15 := by decide +kernel
theorem S86_disjoint : ∀ v ∈ S86, v ∉ A86 := by decide +kernel
theorem S86_rounds : (roundStep 8 6 A86)^[4] S86 = univ.filter (fun v => v ∉ A86) := by
  decide +kernel

theorem polluted86_percNum : percNum (pollutedGrid 8 6 A86) = 15 := by
  apply le_antisymm
  · have h := percNum_le (percolates_of_iterate A86 S86 S86_disjoint 4 S86_rounds)
    rwa [card_subtype_of_disjoint A86 S86 S86_disjoint, S86_card] at h
  · refine le_percNum ⟨univ, percolates_univ _⟩ (fun S hS => ?_)
    have := polluted_gadget_bound (by norm_num) (by norm_num) A86_interior A86_indep 3
      (by norm_num) {(3, 2)} A86_gadget hS
    rw [A86_card] at this
    simp at this
    omega

/-- Counterexample with `k = 7`: `m(P_8 □ P_6 - A, 2) = 15 > 14 = m(P_8 □ P_6, 2) + 7`, with
`7 ≤ ⌈6 · 4 / 2⌉ = 12`. -/
theorem counterexample_8x6_k7 : ∃ A : Finset (Fin 8 × Fin 6), A.card = 7 ∧
    7 ≤ ((8 - 2) * (6 - 2) + 1) / 2 ∧ percNum (gridGraph 8 6) = 7 ∧
    percNum (pollutedGrid 8 6 A) = 15 ∧
    percNum (gridGraph 8 6) + A.card < percNum (pollutedGrid 8 6 A) := by
  refine ⟨A86, A86_card, by norm_num, ?_, polluted86_percNum, ?_⟩
  · rw [grid_percNum_eq (by norm_num) (by norm_num)]
  · rw [grid_percNum_eq (by norm_num) (by norm_num), polluted86_percNum, A86_card]
    norm_num

/-- The §4 open problem has a negative answer. -/
theorem open_problem_false : ¬ ∀ m n k : ℕ, 1 ≤ m → 1 ≤ n → k ≤ ((m - 2) * (n - 2) + 1) / 2 →
    pollutedMaxPercNum m n k = percNum (gridGraph m n) + k := by
  intro h
  have h1 := h 7 7 8 (by norm_num) (by norm_num) (by norm_num)
  have h2 := le_pollutedMax (k := 8) A77_card
  rw [polluted77_percNum, h1, grid_percNum_eq (by norm_num) (by norm_num)] at h2
  omega

/-! ## Unbounded gap: `p` plus gadgets in the `7 × (6p+1)` grid -/

/-- Ring cells by row `i` and column residue `r = j mod 6`; the centres are `(3, j)` with
`j ≡ 3 (mod 6)`. -/
def famRow (i r : ℕ) : Prop :=
  (r = 3 ∧ (i = 1 ∨ i = 5)) ∨ ((r = 1 ∨ r = 5) ∧ i = 3) ∨ ((r = 2 ∨ r = 4) ∧ (i = 2 ∨ i = 4))

instance (i r : ℕ) : Decidable (famRow i r) :=
  inferInstanceAs (Decidable
    ((r = 3 ∧ (i = 1 ∨ i = 5)) ∨ ((r = 1 ∨ r = 5) ∧ i = 3) ∨ ((r = 2 ∨ r = 4) ∧ (i = 2 ∨ i = 4))))

def famA (p : ℕ) : Finset (Fin 7 × Fin (6 * p + 1)) :=
  univ.filter (fun v => famRow v.1.val (v.2.val % 6))

def famW (p : ℕ) : Finset (Fin 7 × Fin (6 * p + 1)) :=
  univ.filter (fun v => v.1.val = 3 ∧ v.2.val % 6 = 3)

theorem sum_range_mod6 (f : ℕ → ℕ) (p : ℕ) :
    ∑ j ∈ range (6 * p + 1), f (j % 6) = f 0 + p * (f 1 + f 2 + f 3 + f 4 + f 5 + f 0) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 6 * (p + 1) + 1 = (6 * p + 1) + 6 by ring, sum_range_add, ih,
      sum_congr rfl (fun x _ => show f ((6 * p + 1 + x) % 6) = f ((1 + x) % 6) by
        rw [show (6 * p + 1 + x) % 6 = (1 + x) % 6 by omega])]
    simp [sum_range_succ]
    ring

theorem sum_fin_mod6 (f : ℕ → ℕ) (p : ℕ) :
    ∑ j : Fin (6 * p + 1), f (j.val % 6) = f 0 + p * (f 1 + f 2 + f 3 + f 4 + f 5 + f 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j % 6)), sum_range_mod6]

/-- Number of ring cells in a column with residue `r`. -/
def famCnt (r : ℕ) : ℕ := ∑ i : Fin 7, if famRow i.val r then 1 else 0

def centreCnt (r : ℕ) : ℕ := ∑ i : Fin 7, if i.val = 3 ∧ r = 3 then 1 else 0

theorem famA_card (p : ℕ) : (famA p).card = 8 * p := by
  unfold famA
  have hrow : ∀ y : Fin (6 * p + 1),
      (∑ x : Fin 7, if famRow x.val (y.val % 6) then 1 else 0) = famCnt (y.val % 6) :=
    fun _ => rfl
  rw [card_filter, Fintype.sum_prod_type_right, sum_congr rfl (fun y _ => hrow y),
    sum_fin_mod6 famCnt p]
  have h : famCnt 0 = 0 ∧ famCnt 1 = 1 ∧ famCnt 2 = 2 ∧ famCnt 3 = 2 ∧ famCnt 4 = 2 ∧
      famCnt 5 = 1 := by decide +kernel
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  ring

theorem famW_card (p : ℕ) : (famW p).card = p := by
  unfold famW
  have hrow : ∀ y : Fin (6 * p + 1),
      (∑ x : Fin 7, if x.val = 3 ∧ y.val % 6 = 3 then 1 else 0) = centreCnt (y.val % 6) :=
    fun _ => rfl
  rw [card_filter, Fintype.sum_prod_type_right, sum_congr rfl (fun y _ => hrow y),
    sum_fin_mod6 centreCnt p]
  have h : centreCnt 0 = 0 ∧ centreCnt 1 = 0 ∧ centreCnt 2 = 0 ∧ centreCnt 3 = 1 ∧
      centreCnt 4 = 0 ∧ centreCnt 5 = 0 := by decide +kernel
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  ring

theorem famA_interior (p : ℕ) : ∀ a ∈ famA p, interior a := by
  intro a ha
  have h := (mem_filter.1 ha).2
  have := a.1.isLt
  have := a.2.isLt
  unfold famRow at h
  unfold interior
  omega

theorem famA_indep (p : ℕ) : ∀ a ∈ famA p, ∀ b ∈ famA p, ¬ gridAdj 7 (6 * p + 1) a b := by
  intro a ha b hb hab
  have h1 := (mem_filter.1 ha).2
  have h2 := (mem_filter.1 hb).2
  unfold famRow at h1 h2
  unfold gridAdj at hab
  omega

theorem famW_leafNbrs (p : ℕ) (w : Fin 7 × Fin (6 * p + 1)) (hw : w ∈ famW p) :
    leafNbrs (famA p) w = univ.filter (fun u => gridAdj 7 (6 * p + 1) w u) := by
  have hw' := (mem_filter.1 hw).2
  ext u
  simp only [leafNbrs, famA, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro hu
    unfold gridAdj at hu
    refine ⟨hu, ?_, ?_⟩
    · unfold famRow
      omega
    · intro z hz huz
      unfold famRow at hz
      unfold gridAdj at huz
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem famW_gadget (p : ℕ) : ∀ w ∈ famW p, w ∉ famA p ∧ 4 ≤ (leafNbrs (famA p) w).card := by
  intro w hw
  have hw' := (mem_filter.1 hw).2
  have := w.2.isLt
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (mem_filter.1 h).2
    unfold famRow at h1
    omega
  · rw [famW_leafNbrs p w hw]
    have := gdeg_interior (m := 7) (n := 6 * p + 1) (v := w) (by unfold interior; omega)
    unfold gdeg at this
    omega

theorem fam_lower (p : ℕ) {S : Finset {v : Fin 7 × Fin (6 * p + 1) // v ∉ famA p}}
    (hS : Percolates (pollutedGrid 7 (6 * p + 1) (famA p)) S) : 12 * p + 4 ≤ S.card := by
  have := polluted_gadget_bound (by norm_num) (by omega) (famA_interior p) (famA_indep p) 4
    (by norm_num) (famW p) (famW_gadget p) hS
  rw [famA_card, famW_card] at this
  push_cast at this
  omega

/-- For every `p` (meaningful for `p ≥ 1`) there is a polluted set of size `k = 8p ≤ ⌈(m-2)(n-2)/2⌉` with
`m(G - A, 2) ≥ m(G, 2) + k + p`. -/
theorem unbounded_gap_family (p : ℕ) :
    ∃ (m n : ℕ) (A : Finset (Fin m × Fin n)), A.card = 8 * p ∧
      8 * p ≤ ((m - 2) * (n - 2) + 1) / 2 ∧
      percNum (gridGraph m n) + A.card + p ≤ percNum (pollutedGrid m n A) := by
  refine ⟨7, 6 * p + 1, famA p, famA_card p, by omega, ?_⟩
  rw [grid_percNum_eq (by norm_num) (by omega), famA_card]
  refine le_percNum ⟨univ, percolates_univ _⟩ (fun S hS => ?_)
  have := fam_lower p hS
  omega

/-- The gap `m_k^max(P_m □ P_n, 2) - (m(P_m □ P_n, 2) + k)` is unbounded. -/
theorem pollutedMax_gap_unbounded (g : ℕ) : ∃ m n k : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
    k ≤ ((m - 2) * (n - 2) + 1) / 2 ∧
    percNum (gridGraph m n) + k + g ≤ pollutedMaxPercNum m n k := by
  refine ⟨7, 6 * (g + 1) + 1, 8 * (g + 1), by norm_num, by omega, by omega, ?_⟩
  have h2 := le_pollutedMax (m := 7) (n := 6 * (g + 1) + 1) (famA_card (g + 1))
  rw [grid_percNum_eq (by norm_num) (by omega)]
  have h3 : 12 * (g + 1) + 4 ≤ percNum (pollutedGrid 7 (6 * (g + 1) + 1) (famA (g + 1))) :=
    le_percNum ⟨univ, percolates_univ _⟩ (fun S hS => fam_lower (g + 1) hS)
  omega

end BresarPollutedGridPercolation
