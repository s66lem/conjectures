import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Blanco–Zeilberger Conjecture 10.1 (B–Z Constants of Cycle and Path Powers)

We prove Conjecture 10.1 of P. Blanco and D. Zeilberger (*Enumerative Combinatorics and
Applications* 6:3 (2026), #S2R17; Conjecture 10.0.1 in arXiv:2507.03841v3): for every integer
`k ≥ 1`, the limiting expected fraction of leaves in a uniform spanning tree of the `k`-th
power of the `n`-vertex cycle `C_n^k` and the `k`-th power of the `n`-vertex path `P_n^k` both
exist and are equal.

## Structure of the proof
1. **Leaf-count bijection**: `leaf_tree_count` shows `|LeafTree G v| = deg_G(v) · τ(G - v)`.
2. **Exact `k = 1` case**: `BZ_seq (power (cycleGraph n) 1) = 2 / n` and
   `BZ_seq (power (pathGraph n) 1) = 2 / n` for `n ≥ 3`, both tending to `0`.
3. **Matrix-Tree theorem**: Cauchy–Binet applied to the reduced oriented incidence matrix,
   yielding `(groundedLaplacian G o).det = (tau G : ℤ)`.
4. **Effective resistance, single-edge deletion, Dirichlet principle, Rayleigh monotonicity**:
   grounding at `y` gives `reff G x y = ((A G y)⁻¹) x x`, the deletion ratio
   `tau (G - xy) / tau G = 1 - reff G x y`, and `[0, 1]`-valued Dirichlet minimizers.
5. **Telescoping product**: for `k ≥ 2` and a full-star vertex `v`,
   `leafProb G v = 2k ∏_{r=0}^{2k-2} (1 - reff G_r v (v + u_{r+1}))`.
6. **Lemmas A, B, C**: monotone free limit `Rstar` on intervals `H_r[a, b]`, geometric tail
   energy decay `B_{s+k} ≤ (1 - 1/K) B_s` with `K = 1 + k(k+1)/2`, and cycle sandwich
   `reff D_{n,r} → Rstar`.
7. **Main theorem**: `blanco_zeilberger_conjecture_10_1` proves existence and equality of the
   B–Z constants for all `k ≥ 1`.
-/

namespace BlancoZeilbergerBZ

open SimpleGraph Filter Finset Matrix
open scoped Classical Topology

/-! ## Section 1: Spanning Trees, Graph Powers, and Leaf-Count Bijection -/

variable {V W : Type*}

abbrev SpanningTree (G : SimpleGraph V) := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

noncomputable def tau (G : SimpleGraph V) : ℕ := Nat.card (SpanningTree G)

def power (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.edist x y ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem power_one (G : SimpleGraph V) : power G 1 = G := by
  ext x y
  change (x ≠ y ∧ G.edist x y ≤ (1 : ℕ)) ↔ G.Adj x y
  simp only [Nat.cast_one, edist_le_one_iff_adj_or_eq]
  exact ⟨fun ⟨hn, h⟩ => h.resolve_right hn, fun h => ⟨h.ne, Or.inl h⟩⟩

variable [Fintype V] [Fintype W]

abbrev LeafTree (G : SimpleGraph V) (v : V) :=
  {T : SpanningTree G // T.val.degree v = 1}

noncomputable def BZ_seq (G : SimpleGraph V) : ℝ :=
  (∑ T : SpanningTree G, ((univ.filter fun v => T.val.degree v = 1).card : ℝ)) /
    (Fintype.card V * (tau G : ℝ))

noncomputable def leafProb (G : SimpleGraph V) (v : V) : ℝ :=
  (Nat.card (LeafTree G v) : ℝ) / (tau G : ℝ)

omit [Fintype V] in
private lemma le_of_leaf_data {S T : SimpleGraph V} {v : V}
    (hv : ∀ y, S.Adj v y → T.Adj v y)
    (hi : S.induce {v}ᶜ ≤ T.induce {v}ᶜ) : S ≤ T := by
  intro x y h
  by_cases hx : x = v
  · exact hx ▸ hv y (hx ▸ h)
  by_cases hy : y = v
  · exact hy ▸ (hv x (hy ▸ h.symm)).symm
  exact @hi ⟨x, hx⟩ ⟨y, hy⟩ h

private lemma tree_of_induce_leaf {S : SimpleGraph V} {v w : V}
    (hw : S.Adj v w) (hu : ∀ y, S.Adj v y → y = w)
    (ht : (S.induce {v}ᶜ).IsTree) : S.IsTree := by
  let : Nontrivial V := ⟨v, w, hw.ne⟩
  have hconn : S.Connected := by
    refine (connected_iff_exists_forall_reachable _).2 ⟨w, fun x => ?_⟩
    by_cases hx : x = v
    · exact hx ▸ hw.symm.reachable
    exact (ht.connected.preconnected ⟨w, hw.ne.symm⟩ ⟨x, hx⟩).map (Embedding.induce ..).toHom
  refine isTree_of_minimal_connected ⟨hconn, fun H hH hle => ?_⟩
  obtain ⟨z, hz⟩ := (H.degree_pos_iff_exists_adj v).1
    (hH.preconnected.degree_pos_of_nontrivial v)
  have hzw := hu z (hle hz)
  subst z
  have hd : H.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr
    ⟨w, hz, fun y hy => hu y (hle hy)⟩
  exact le_of_leaf_data (fun y hy => hu y hy ▸ hz)
    ((isTree_iff_minimal_connected.mp ht).2
      (hH.induce_compl_singleton_of_degree_eq_one hd) (fun _ _ h => hle h))

private def attach (v w : V) (S : SimpleGraph ({v}ᶜ : Set V)) : SimpleGraph V :=
  S.map (Function.Embedding.subtype _) ⊔ edge v w

omit [Fintype V] in
private lemma attach_at {v w : V} (hne : v ≠ w) (S : SimpleGraph ({v}ᶜ : Set V)) (y : V) :
    (attach v w S).Adj v y ↔ y = w := by
  unfold attach
  rw [sup_adj, SimpleGraph.map_adj (Function.Embedding.subtype _) S, edge_adj]
  simp only [Function.Embedding.subtype_apply]
  grind

omit [Fintype V] in
private lemma attach_induce (v w : V) (S : SimpleGraph ({v}ᶜ : Set V)) :
    (attach v w S).induce {v}ᶜ = S := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  change (attach v w S).Adj x y ↔ _
  have hx' : x ≠ v := hx
  have hy' : y ≠ v := hy
  unfold attach
  rw [sup_adj, edge_adj]
  simp only [hx', hy', false_and, and_false, or_false]
  exact SimpleGraph.map_adj_apply (f := Function.Embedding.subtype _) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

private noncomputable def leafExtension (G : SimpleGraph V) (v : V)
    (p : G.neighborSet v × SpanningTree (G.induce {v}ᶜ)) : LeafTree G v := by
  let w := p.1.val
  let H := attach v w p.2.val
  have hw : G.Adj v w := p.1.property
  have hstar := attach_at hw.ne p.2.val
  have hrest := attach_induce v w p.2.val
  have hle : H ≤ G := le_of_leaf_data (fun y hy => (hstar y).1 hy ▸ hw)
    (hrest ▸ p.2.property.1)
  have htree : H.IsTree := tree_of_induce_leaf ((hstar w).2 rfl)
    (fun y => (hstar y).1) (hrest ▸ p.2.property.2)
  exact ⟨⟨H, hle, htree⟩, degree_eq_one_iff_existsUnique_adj.mpr
    ⟨w, (hstar w).2 rfl, fun y => (hstar y).1⟩⟩

noncomputable def leafEquiv (G : SimpleGraph V) (v : V) :
    (G.neighborSet v × SpanningTree (G.induce {v}ᶜ)) ≃ LeafTree G v := by
  apply Equiv.ofBijective (leafExtension G v)
  constructor
  · rintro ⟨w, S⟩ ⟨z, T⟩ h
    have he : attach v w S.val = attach v z T.val :=
      congrArg (fun q : LeafTree G v => q.val.val) h
    have hw : G.Adj v w := w.property
    have hz : G.Adj v z := z.property
    have hadj := (attach_at hw.ne S.val w).2 rfl
    rw [he] at hadj
    apply Prod.ext
    · exact Subtype.ext ((attach_at hz.ne T.val w).1 hadj)
    · apply Subtype.ext
      simpa only [attach_induce] using congrArg (fun H : SimpleGraph V => H.induce {v}ᶜ) he
  · rintro ⟨⟨T, hle, ht⟩, hd⟩
    obtain ⟨w, hw, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
    let S := T.induce {v}ᶜ
    have hs : S.IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hd,
      ht.isAcyclic.induce _⟩
    refine ⟨(⟨w, hle hw⟩, ⟨S, fun _ _ h => hle h, hs⟩), Subtype.ext (Subtype.ext ?_)⟩
    change attach v w S = T
    have ha := attach_at hw.ne S
    have hi := attach_induce v w S
    exact le_antisymm (le_of_leaf_data (fun y hy => (ha y).1 hy ▸ hw) hi.le)
      (le_of_leaf_data (fun y hy => (ha y).2 (hu y hy)) hi.ge)

theorem leaf_tree_count (G : SimpleGraph V) (v : V) :
    Nat.card (LeafTree G v) = G.degree v * tau (G.induce {v}ᶜ) := by
  rw [← Nat.card_congr (leafEquiv G v), Nat.card_prod, Nat.card_eq_fintype_card
    (α := G.neighborSet v), card_neighborSet_eq_degree]
  rfl

theorem leaf_probability_formula (G : SimpleGraph V) (v : V) :
    leafProb G v = G.degree v * tau (G.induce {v}ᶜ) / tau G := by
  unfold leafProb
  rw [leaf_tree_count, Nat.cast_mul]

private lemma BZ_seq_eq_avg_leafProb (G : SimpleGraph V) :
    BZ_seq G = (∑ v : V, leafProb G v) / (Fintype.card V : ℝ) := by
  unfold BZ_seq leafProb
  have hsum :
      (∑ T : SpanningTree G, ((univ.filter fun v => T.val.degree v = 1).card : ℝ)) =
        ∑ v : V, (Nat.card (LeafTree G v) : ℝ) := by
    have h1 : ∀ T : SpanningTree G,
        ((univ.filter fun v => T.val.degree v = 1).card : ℝ) =
          ∑ v : V, if T.val.degree v = 1 then (1 : ℝ) else 0 := by
      intro T; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  rw [hsum, ← Finset.sum_div]
  ring

private lemma leafProb_bounds (G : SimpleGraph V) (v : V) :
    0 ≤ leafProb G v ∧ leafProb G v ≤ 1 := by
  unfold leafProb
  refine ⟨by positivity, ?_⟩
  by_cases htau : tau G = 0
  · simp [htau]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero htau))]
    exact_mod_cast (by
      rw [Nat.card_eq_fintype_card, tau, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le (fun T : SpanningTree G => T.val.degree v = 1))

private lemma tau_pos_of_connected {G : SimpleGraph V} (hG : G.Connected) : 0 < tau G := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  rw [tau, Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨T, hle, hT⟩⟩

omit [Fintype V] [Fintype W] in
private lemma tau_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    tau G = tau H := by
  unfold tau
  refine Nat.card_congr
    { toFun := fun T => ⟨T.1.map e.toEquiv.toEmbedding,
        fun x y h => by
          obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj e.toEquiv.toEmbedding T.1 x y).mp h
          exact e.map_rel_iff.mpr (T.2.1 hab),
        (SimpleGraph.Iso.map e.toEquiv T.1).isTree_iff.mp T.2.2⟩
      invFun := fun T => ⟨T.1.map e.symm.toEquiv.toEmbedding,
        fun x y h => by
          obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj e.symm.toEquiv.toEmbedding T.1 x y).mp h
          exact e.symm.map_rel_iff.mpr (T.2.1 hab),
        (SimpleGraph.Iso.map e.symm.toEquiv T.1).isTree_iff.mp T.2.2⟩
      left_inv := fun T => by
        apply Subtype.ext
        ext x y
        simp
      right_inv := fun T => by
        apply Subtype.ext
        ext x y
        simp }

private lemma leafProb_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    leafProb G v = leafProb H (e v) := by
  rw [leaf_probability_formula, leaf_probability_formula, tau_congr e]
  have hdeg : G.degree v = H.degree (e v) := (e.degree_eq v).symm
  have hind : (G.induce {v}ᶜ) ≃g (H.induce {e v}ᶜ) :=
    { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩
      invFun := fun y => ⟨e.symm y.1, fun h => y.2 (by simpa using congrArg e h)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} => e.map_rel_iff }
  rw [hdeg, tau_congr hind]

omit [Fintype V] [Fintype W] in
private lemma edist_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    H.edist (e x) (e y) = G.edist x y := by
  apply le_antisymm
  · by_cases htop : G.edist x y = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      calc
        H.edist (e x) (e y) ≤ (p.map e.toHom).length := SimpleGraph.edist_le _
        _ = p.length := by simp
        _ = G.edist x y := hp
  · by_cases htop : H.edist (e x) (e y) = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      let hmap := p.map e.symm.toHom
      have hx : e.symm (e x) = x := e.symm_apply_apply x
      have hy : e.symm (e y) = y := e.symm_apply_apply y
      calc
        G.edist x y = G.edist (e.symm (e x)) (e.symm (e y)) := by rw [hx, hy]
        _ ≤ hmap.length := SimpleGraph.edist_le _
        _ = p.length := by simp [hmap]
        _ = H.edist (e x) (e y) := hp

omit [Fintype V] [Fintype W] in
private def powerIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    power G k ≃g power H k where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change (e x ≠ e y ∧ H.edist (e x) (e y) ≤ k) ↔ (x ≠ y ∧ G.edist x y ≤ k)
    rw [e.injective.ne_iff, edist_congr e]

/-! ## Section 2: Cycle-Power and Path-Power Adjacency Characterizations and `k = 1` -/

private def cycleRotIso (n k : ℕ) (a : Fin n) :
    power (cycleGraph n) k ≃g power (cycleGraph n) k := by
  refine powerIso ?_ k
  match n with
  | 0 => exact SimpleGraph.Iso.refl
  | 1 => exact SimpleGraph.Iso.refl
  | m + 2 =>
    exact
      { toFun := fun x => x + a
        invFun := fun x => x - a
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        map_rel_iff' := fun {x y} => by
          change (cycleGraph (m + 2)).Adj (x + a) (y + a) ↔ (cycleGraph (m + 2)).Adj x y
          simp only [cycleGraph_adj]
          have h1 : (x + a) - (y + a) = x - y := by abel
          have h2 : (y + a) - (x + a) = y - x := by abel
          rw [h1, h2] }

private lemma BZ_seq_cycle_eq_leafProb_zero (n k : ℕ) (hn : 1 ≤ n) :
    BZ_seq (power (cycleGraph n) k) = leafProb (power (cycleGraph n) k) ⟨0, hn⟩ := by
  rw [BZ_seq_eq_avg_leafProb]
  have hconst : ∀ v : Fin n,
      leafProb (power (cycleGraph n) k) v = leafProb (power (cycleGraph n) k) ⟨0, hn⟩ := by
    intro v
    have h := leafProb_congr (cycleRotIso n k v) ⟨0, hn⟩
    have happ : cycleRotIso n k v ⟨0, hn⟩ = v := by
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => exact Fin.ext (by omega)
        | succ m' =>
          change (⟨0, hn⟩ : Fin (m' + 2)) + v = v
          exact zero_add v
    rw [happ] at h
    exact h.symm
  simp_rw [hconst]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp [hnR]

private lemma pathGraph_edist_eq (n : ℕ) (u v : Fin n) :
    (pathGraph n).edist u v = ((Int.natAbs ((u.val : ℤ) - v.val) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · suffices h : ∀ d (a b : Fin n), a.val + d = b.val → (pathGraph n).edist a b ≤ d by
      rcases le_total u.val v.val with huv | hvu
      · have hd : Int.natAbs ((u.val : ℤ) - v.val) = v.val - u.val := by omega
        rw [hd]
        exact h (v.val - u.val) u v (by omega)
      · have hd : Int.natAbs ((u.val : ℤ) - v.val) = u.val - v.val := by omega
        rw [hd, edist_comm]
        exact h (u.val - v.val) v u (by omega)
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro a b hab
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := by
        rw [pathGraph_adj]; left; rfl
      calc
        (pathGraph n).edist a b ≤ (pathGraph n).edist a a' + (pathGraph n).edist a' b :=
          SimpleGraph.edist_triangle
        _ ≤ 1 + (d : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr hadj])
            (ih a' b (by dsimp [a']; omega))
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring
  · have hwalk : ∀ {a b : Fin n} (p : (pathGraph n).Walk a b),
        Int.natAbs ((a.val : ℤ) - b.val) ≤ p.length := by
      intro a b p
      induction p with
      | nil => simp
      | @cons a c b hadj q ih =>
        rw [pathGraph_adj] at hadj
        simp only [Walk.length_cons]
        omega
    by_cases htop : (pathGraph n).edist u v = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      rw [← hp]
      exact_mod_cast hwalk p

private lemma power_pathGraph_adj (n k : ℕ) (u v : Fin n) :
    (power (pathGraph n) k).Adj u v ↔ u ≠ v ∧ Int.natAbs ((u.val : ℤ) - v.val) ≤ k := by
  change (u ≠ v ∧ (pathGraph n).edist u v ≤ (k : ℕ∞)) ↔ _
  rw [pathGraph_edist_eq]
  norm_cast

private lemma cycleGraph_edist_eq (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).edist u v = ((min ((u - v).val) ((v - u).val) : ℕ) : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  apply le_antisymm
  · have hstep : ∀ d (a : Fin (m + 2)),
        (cycleGraph (m + 2)).edist a (a + ⟨d % (m + 2), Nat.mod_lt _ (by omega)⟩) ≤ d := by
      intro d
      induction d with
      | zero => intro a; simp
      | succ d ih =>
        intro a
        let b : Fin (m + 2) := a + ⟨d % (m + 2), Nat.mod_lt _ (by omega)⟩
        let c : Fin (m + 2) := a + ⟨(d + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩
        have hcb : c - b = 1 := by
          dsimp only [b, c]
          have h1 : (a + ⟨(d + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) -
              (a + ⟨d % (m + 2), Nat.mod_lt _ (by omega)⟩) =
              ⟨(d + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ -
              ⟨d % (m + 2), Nat.mod_lt _ (by omega)⟩ := by abel
          rw [h1]
          have h2 : (⟨d % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) + 1 =
              ⟨(d + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            simp [Fin.val_add, Nat.add_mod]
          rw [← h2, add_sub_cancel_left]
        have hadj : (cycleGraph (m + 2)).Adj b c := by
          rw [cycleGraph_adj]; right; exact hcb
        calc
          (cycleGraph (m + 2)).edist a c ≤ (cycleGraph (m + 2)).edist a b + (cycleGraph (m + 2)).edist b c :=
            SimpleGraph.edist_triangle
          _ ≤ (d : ℕ∞) + 1 := add_le_add (ih a) (by rw [edist_eq_one_iff_adj.mpr hadj])
          _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring
    have h1 : (cycleGraph (m + 2)).edist u v ≤ ((v - u).val : ℕ∞) := by
      have h := hstep (v - u).val u
      have heq : u + ⟨(v - u).val % (m + 2), Nat.mod_lt _ (by omega)⟩ = v := by
        have hlt : (v - u).val % (m + 2) = (v - u).val := Nat.mod_eq_of_lt (v - u).isLt
        have : (⟨(v - u).val % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = v - u :=
          Fin.ext hlt
        rw [this, add_sub_cancel]
      rwa [heq] at h
    have h2 : (cycleGraph (m + 2)).edist u v ≤ ((u - v).val : ℕ∞) := by
      rw [SimpleGraph.edist_comm]
      have h := hstep (u - v).val v
      have heq : v + ⟨(u - v).val % (m + 2), Nat.mod_lt _ (by omega)⟩ = u := by
        have hlt : (u - v).val % (m + 2) = (u - v).val := Nat.mod_eq_of_lt (u - v).isLt
        have : (⟨(u - v).val % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = u - v :=
          Fin.ext hlt
        rw [this, add_sub_cancel]
      rwa [heq] at h
    rcases le_total ((u - v).val) ((v - u).val) with hle | hle
    · rw [min_eq_left hle]; exact h2
    · rw [min_eq_right hle]; exact h1
  · have hstep_diff : ∀ t : Fin (m + 2),
        min ((t + 1).val) ((-(t + 1)).val) ≤ min t.val ((-t).val) + 1 ∧
        min t.val ((-t).val) ≤ min ((t + 1).val) ((-(t + 1)).val) + 1 := by
      intro t
      have ht := t.isLt
      have hneg_val : ∀ s : Fin (m + 2), (-s).val = if s.val = 0 then 0 else m + 2 - s.val := by
        intro s
        rw [Fin.val_neg]
        by_cases h0 : s = 0
        · subst h0; simp
        · have h0' : s.val ≠ 0 := fun h => h0 (Fin.ext h)
          simp [h0, h0']
      have h1val : (1 : Fin (m + 2)).val = 1 :=
        show 1 % (m + 2) = 1 from Nat.mod_eq_of_lt (by omega)
      have h1 : (t + 1).val = (t.val + 1) % (m + 2) := by rw [Fin.val_add, h1val]
      rw [hneg_val (t + 1), hneg_val t, h1]
      by_cases ht0 : t.val = 0
      · rw [ht0, Nat.mod_eq_of_lt (by omega)]; simp
      · by_cases hlast : t.val + 1 = m + 2
        · rw [hlast, Nat.mod_self]; simp [ht0]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; simp [ht0]; omega
    have hwalk : ∀ {a b : Fin (m + 2)} (p : (cycleGraph (m + 2)).Walk a b),
        min ((a - b).val) ((b - a).val) ≤ p.length := by
      intro a b p
      induction p with
      | nil => simp
      | @cons a c b hadj q ih =>
        rw [cycleGraph_adj] at hadj
        simp only [Walk.length_cons]
        have hneg_sub : ∀ x y : Fin (m + 2), y - x = -(x - y) := fun x y => by abel
        rcases hadj with h | h
        · have hac : a - b = (c - b) + 1 := by rw [← h]; abel
          have hba : b - a = -((c - b) + 1) := by rw [← hac]; abel
          have hbc : b - c = -(c - b) := by abel
          rw [hac, hba]
          rw [hbc] at ih
          exact le_trans (hstep_diff (c - b)).1 (Nat.add_le_add_right ih 1)
        · have hcb : c - b = (a - b) + 1 := by rw [← h]; abel
          have hbc : b - c = -((a - b) + 1) := by rw [← hcb]; abel
          have hba : b - a = -(a - b) := by abel
          rw [hba]
          rw [hcb, hbc] at ih
          exact le_trans (hstep_diff (a - b)).2 (Nat.add_le_add_right ih 1)
    by_cases htop : (cycleGraph (m + 2)).edist u v = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      rw [← hp]
      exact Nat.cast_le.mpr (hwalk p)

private lemma power_cycleGraph_adj (n k : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (power (cycleGraph n) k).Adj u v ↔ u ≠ v ∧ min ((u - v).val) ((v - u).val) ≤ k := by
  change (u ≠ v ∧ (cycleGraph n).edist u v ≤ (k : ℕ∞)) ↔ _
  rw [cycleGraph_edist_eq n hn, Nat.cast_le]

private lemma pathGraph_isTree (n : ℕ) (hn : 1 ≤ n) : (pathGraph n).IsTree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected m, ?_⟩
  have hcard : (pathGraph (m + 1)).edgeFinset.card = m := by
    let f : Fin m → Sym2 (Fin (m + 1)) := fun i => s(i.castSucc, i.succ)
    have hf_inj : Function.Injective f := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_inj.mp h1
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
        omega
    have himg : (univ : Finset (Fin m)).image f = (pathGraph (m + 1)).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_image, mem_univ, true_and, mem_edgeFinset, mem_edgeSet, pathGraph_adj, f]
        constructor
        · rintro ⟨i, hi⟩
          rw [Sym2.eq_iff] at hi
          rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · rintro (h | h)
          · refine ⟨⟨a.val, by omega⟩, ?_⟩
            rw [Sym2.eq_iff]; left; exact ⟨rfl, Fin.ext h⟩
          · refine ⟨⟨b.val, by omega⟩, ?_⟩
            rw [Sym2.eq_iff]; right; exact ⟨rfl, Fin.ext h⟩
    rw [← himg, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hcoe : Nat.card (pathGraph (m + 1)).edgeSet = (pathGraph (m + 1)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1
  rw [hcoe, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma tau_of_isTree {G : SimpleGraph V} (hT : G.IsTree) : tau G = 1 := by
  rw [tau, Nat.card_eq_fintype_card]
  have huniq : ∀ T : SpanningTree G, T = ⟨G, le_rfl, hT⟩ := fun T =>
    Subtype.ext (le_antisymm T.2.1 ((isTree_iff_minimal_connected.mp hT).2 T.2.2.connected T.2.1))
  have : Unique (SpanningTree G) :=
    { default := ⟨G, le_rfl, hT⟩, uniq := huniq }
  exact Fintype.card_unique

private lemma pathGraph_degree_eq_one_iff (n : ℕ) (hn : 2 ≤ n) (v : Fin n) :
    (pathGraph n).degree v = 1 ↔ v.val = 0 ∨ v.val = n - 1 := by
  have hnb : ∀ w : Fin n, w ∈ (pathGraph n).neighborFinset v ↔
      w.val + 1 = v.val ∨ v.val + 1 = w.val := by
    intro w; simp [pathGraph_adj, or_comm]
  have hv := v.isLt
  by_cases h0 : v.val = 0
  · have hset : (pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
      ext w; have hw := w.isLt; rw [hnb, mem_singleton, Fin.ext_iff]; dsimp; omega
    rw [SimpleGraph.degree, hset, card_singleton]
    simp [h0]
  · by_cases hlast : v.val = n - 1
    · have hset : (pathGraph n).neighborFinset v = {⟨n - 2, by omega⟩} := by
        ext w; have hw := w.isLt; rw [hnb, mem_singleton, Fin.ext_iff]; dsimp; omega
      rw [SimpleGraph.degree, hset, card_singleton]
      simp [hlast]
    · have hset : (pathGraph n).neighborFinset v = {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
        ext w; have hw := w.isLt; rw [hnb, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff]; dsimp; omega
      rw [SimpleGraph.degree, hset, card_pair (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)]
      simp [h0, hlast]

private lemma tau_cycleGraph (n : ℕ) (hn : 3 ≤ n) : tau (cycleGraph n) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1val : (1 : Fin (m + 3)).val = 1 :=
    show 1 % (m + 3) = 1 from Nat.mod_eq_of_lt (by omega)
  let f : Fin (m + 3) → SpanningTree (cycleGraph (m + 3)) := fun i =>
    let H := (cycleGraph (m + 3)).deleteEdges {s(i, i + 1)}
    have hle : H ≤ cycleGraph (m + 3) := deleteEdges_le _
    have hiso : pathGraph (m + 3) ≃g H :=
      { toFun := fun j => i + 1 + j
        invFun := fun x => x - (i + 1)
        left_inv := fun j => add_sub_cancel_left (i + 1) j
        right_inv := fun x => by dsimp only; rw [add_comm (i + 1), sub_add_cancel]
        map_rel_iff' := fun {a b} => by
          change H.Adj (i + 1 + a) (i + 1 + b) ↔ (pathGraph (m + 3)).Adj a b
          dsimp only [H]
          rw [deleteEdges_adj, cycleGraph_adj, pathGraph_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          have hsub1 : (i + 1 + a) - (i + 1 + b) = a - b := by abel
          have hsub2 : (i + 1 + b) - (i + 1 + a) = b - a := by abel
          have ha_lt := a.isLt
          have hb_lt := b.isLt
          have h1ne0 : (1 : Fin (m + 3)) ≠ 0 := fun h => by
            have := congrArg Fin.val h; rw [h1val] at this; exact Nat.one_ne_zero this
          have hneg1 : (-1 : Fin (m + 3)).val = m + 2 := by
            rw [Fin.val_neg, if_neg h1ne0, h1val]; omega
          have h1 : (i + 1 + a = i ∧ i + 1 + b = i + 1) ↔ (a.val = m + 2 ∧ b.val = 0) := by
            constructor
            · rintro ⟨ha, hb⟩
              have ha' : a = -1 := by
                have := congrArg (· - (i + 1)) ha
                have hL : i + 1 + a - (i + 1) = a := by abel
                have hR : i - (i + 1) = -1 := by abel
                rwa [hL, hR] at this
              have hb' : b = 0 := by
                have := congrArg (· - (i + 1)) hb
                have hL : i + 1 + b - (i + 1) = b := by abel
                have hR : i + 1 - (i + 1) = 0 := by abel
                rwa [hL, hR] at this
              rw [ha', hb']; exact ⟨hneg1, rfl⟩
            · rintro ⟨ha, hb⟩
              have ha' : a = -1 := Fin.ext (ha.trans hneg1.symm)
              have hb' : b = 0 := Fin.ext hb
              rw [ha', hb']; constructor <;> abel
          have h2 : (i + 1 + a = i + 1 ∧ i + 1 + b = i) ↔ (a.val = 0 ∧ b.val = m + 2) := by
            constructor
            · rintro ⟨ha, hb⟩
              have ha' : a = 0 := by
                have := congrArg (· - (i + 1)) ha
                have hL : i + 1 + a - (i + 1) = a := by abel
                have hR : i + 1 - (i + 1) = 0 := by abel
                rwa [hL, hR] at this
              have hb' : b = -1 := by
                have := congrArg (· - (i + 1)) hb
                have hL : i + 1 + b - (i + 1) = b := by abel
                have hR : i - (i + 1) = -1 := by abel
                rwa [hL, hR] at this
              rw [ha', hb']; exact ⟨rfl, hneg1⟩
            · rintro ⟨ha, hb⟩
              have ha' : a = 0 := Fin.ext ha
              have hb' : b = -1 := Fin.ext (hb.trans hneg1.symm)
              rw [ha', hb']; constructor <;> abel
          rw [hsub1, hsub2, h1, h2]
          have hdiff : ∀ x y : Fin (m + 3), (x - y = 1) ↔
              (y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = m + 2)) := by
            intro x y
            have hx_lt := x.isLt; have hy_lt := y.isLt
            constructor
            · intro hxy
              have hx : x = y + 1 := by rw [← hxy]; abel
              have hval := congrArg Fin.val hx
              rw [Fin.val_add, h1val] at hval
              by_cases hlast : y.val + 1 = m + 3
              · rw [hlast, Nat.mod_self] at hval; right; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hval; left; omega
            · rintro (h | ⟨hx, hy⟩)
              · have : x = y + 1 := Fin.ext (by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega)
                rw [this]; abel
              · have hx' : x = 0 := Fin.ext hx
                have hy' : y = -1 := Fin.ext (hy.trans hneg1.symm)
                rw [hx', hy']; abel
          rw [hdiff a b, hdiff b a]
          omega }
    ⟨H, hle, hiso.isTree_iff.mp (pathGraph_isTree (m + 3) (by omega))⟩
  rw [tau, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hG : (f i).1 = (f j).1 := congrArg Subtype.val hij
      have hnot : ¬ (f i).1.Adj i (i + 1) := by
        change ¬ ((cycleGraph (m + 3)).deleteEdges {s(i, i + 1)}).Adj i (i + 1)
        simp
      rw [hG] at hnot
      have hnot' : ¬ ((cycleGraph (m + 3)).Adj i (i + 1) ∧ s(i, i + 1) ≠ s(j, j + 1)) := by
        simpa [f, deleteEdges_adj] using hnot
      have hadj : (cycleGraph (m + 3)).Adj i (i + 1) := by
        rw [cycleGraph_adj]; right; abel
      have heq : s(i, i + 1) = s(j, j + 1) := by tauto
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · rfl
      · exfalso
        have h2zero : (1 : Fin (m + 3)) + 1 = 0 := by
          have h3 : i + 1 + 1 = i := by rw [h2, ← h1]
          have := congrArg (· - i) h3
          have hL : i + 1 + 1 - i = (1 : Fin (m + 3)) + 1 := by abel
          have hR : i - i = 0 := by abel
          rwa [hL, hR] at this
        have hval := congrArg Fin.val h2zero
        have h0val : (0 : Fin (m + 3)).val = 0 := rfl
        rw [Fin.val_add, h1val, h0val, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · rintro ⟨T, hle, hT⟩
      have hcardT : T.edgeFinset.card = m + 2 := by
        have := hT.card_edgeFinset
        simp only [Fintype.card_fin] at this
        omega
      have hcardC : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph (m + 3))
        simp_rw [cycleGraph_degree_three_le] at hsum
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        omega
      have hsub : T.edgeFinset ⊆ (cycleGraph (m + 3)).edgeFinset :=
        SimpleGraph.edgeFinset_mono hle
      have hsdiff : ((cycleGraph (m + 3)).edgeFinset \ T.edgeFinset).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hcardC, hcardT]; omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hsdiff
      have he_mem : e ∈ (cycleGraph (m + 3)).edgeFinset \ T.edgeFinset := by rw [he]; simp
      rw [Finset.mem_sdiff] at he_mem
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (cycleGraph (m + 3)).Adj a b := mem_edgeFinset.mp he_mem.1
        rw [cycleGraph_adj] at hadj
        have hex : ∃ i : Fin (m + 3), s(a, b) = s(i, i + 1) := by
          rcases hadj with h | h
          · refine ⟨b, ?_⟩
            have : a = b + 1 := by rw [← h]; abel
            rw [this, Sym2.eq_swap]
          · refine ⟨a, ?_⟩
            have : b = a + 1 := by rw [← h]; abel
            rw [this]
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, Subtype.ext ?_⟩
        ext u v
        have hiff : s(u, v) ∈ T.edgeFinset ↔
            s(u, v) ∈ (cycleGraph (m + 3)).edgeFinset ∧ s(u, v) ≠ s(i, i + 1) := by
          constructor
          · intro hmem
            refine ⟨hsub hmem, fun heq => ?_⟩
            rw [← hi] at heq
            exact he_mem.2 (heq ▸ hmem)
          · rintro ⟨hmem, hne⟩
            by_contra hnot
            have : s(u, v) ∈ (cycleGraph (m + 3)).edgeFinset \ T.edgeFinset :=
              Finset.mem_sdiff.mpr ⟨hmem, hnot⟩
            rw [he, Finset.mem_singleton, hi] at this
            exact hne this
        simpa only [f, deleteEdges_adj, Set.mem_singleton_iff, mem_edgeFinset, mem_edgeSet] using
          hiff.symm
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]

theorem k_one_direct (n : ℕ) (hn : 3 ≤ n) :
    BZ_seq (power (cycleGraph n) 1) = 2 / (n : ℝ) ∧
    BZ_seq (power (pathGraph n) 1) = 2 / (n : ℝ) := by
  constructor
  · rw [BZ_seq_cycle_eq_leafProb_zero n 1 (by omega), power_one, leaf_probability_formula]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h1val : (1 : Fin (m + 3)).val = 1 :=
      show 1 % (m + 3) = 1 from Nat.mod_eq_of_lt (by omega)
    have hdeg : ∀ (v : Fin (m + 3)) [Fintype ((cycleGraph (m + 3)).neighborSet v)],
        (cycleGraph (m + 3)).degree v = 2 := fun v _ => by
      convert cycleGraph_degree_three_le (n := m) (v := v)
    have hind : ((cycleGraph (m + 3)).induce {⟨0, by omega⟩}ᶜ) ≃g pathGraph (m + 2) :=
      { toFun := fun x => ⟨x.1.val - 1, by
          have hne : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h)
          omega⟩
        invFun := fun y => ⟨⟨y.val + 1, by omega⟩, fun h => by
          have := congrArg Fin.val h; simp at this⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have hne : x.1.val ≠ 0 := fun h => x.2 (Fin.ext h)
          dsimp; omega
        right_inv := fun y => Fin.ext (by simp)
        map_rel_iff' := fun {a b} => by
          change (pathGraph (m + 2)).Adj ⟨a.1.val - 1, _⟩ ⟨b.1.val - 1, _⟩ ↔
            (cycleGraph (m + 3)).Adj a.1 b.1
          rw [cycleGraph_adj, pathGraph_adj]
          have ha0 : a.1.val ≠ 0 := fun h => a.2 (Fin.ext h)
          have hb0 : b.1.val ≠ 0 := fun h => b.2 (Fin.ext h)
          have ha := a.1.isLt
          have hb := b.1.isLt
          have hdiff : ∀ x y : Fin (m + 3), x.val ≠ 0 → y.val ≠ 0 →
              (x - y = 1 ↔ y.val + 1 = x.val) := by
            intro x y hx hy
            constructor
            · intro hxy
              have hx' : x = y + 1 := by rw [← hxy]; abel
              have hval := congrArg Fin.val hx'
              rw [Fin.val_add, h1val] at hval
              by_cases hlast : y.val + 1 = m + 3
              · rw [hlast, Nat.mod_self] at hval; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
            · intro h
              have : x = y + 1 := Fin.ext (by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega)
              rw [this]; abel
          rw [hdiff a.1 b.1 ha0 hb0, hdiff b.1 a.1 hb0 ha0]
          dsimp; omega }
    simp only [hdeg]
    rw [ tau_congr hind, tau_of_isTree (pathGraph_isTree (m + 2) (by omega)),
      tau_cycleGraph (m + 3) (by omega)]
    push_cast; ring
  · rw [power_one, BZ_seq_eq_avg_leafProb, Fintype.card_fin]
    have hT : (pathGraph n).IsTree := pathGraph_isTree n (by omega)
    have htau : tau (pathGraph n) = 1 := tau_of_isTree hT
    have huniq : ∀ T : SpanningTree (pathGraph n), T = ⟨pathGraph n, le_rfl, hT⟩ := fun T =>
      Subtype.ext (le_antisymm T.2.1 ((isTree_iff_minimal_connected.mp hT).2 T.2.2.connected T.2.1))
    have hleaf : ∀ v : Fin n, leafProb (pathGraph n) v =
        if v.val = 0 ∨ v.val = n - 1 then (1 : ℝ) else 0 := by
      intro v
      unfold leafProb
      rw [htau, Nat.cast_one, div_one]
      by_cases hv : v.val = 0 ∨ v.val = n - 1
      · rw [if_pos hv]
        have hd : (pathGraph n).degree v = 1 := (pathGraph_degree_eq_one_iff n (by omega) v).mpr hv
        have hcard : Nat.card (LeafTree (pathGraph n) v) = 1 := by
          rw [Nat.card_eq_fintype_card]
          let : Unique (LeafTree (pathGraph n) v) :=
            { default := ⟨⟨pathGraph n, le_rfl, hT⟩, hd⟩
              uniq := fun x => Subtype.ext (huniq x.1) }
          exact Fintype.card_unique
        rw [hcard]; simp
      · rw [if_neg hv]
        have hd : (pathGraph n).degree v ≠ 1 := fun h =>
          hv ((pathGraph_degree_eq_one_iff n (by omega) v).mp h)
        have : IsEmpty (LeafTree (pathGraph n) v) :=
          ⟨fun x => hd (by have hx := x.2; rw [huniq x.1] at hx; exact hx)⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]; simp
    simp_rw [hleaf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (univ.filter fun v : Fin n => v.val = 0 ∨ v.val = n - 1) =
        {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext v; simp [Fin.ext_iff]
    rw [hfilt, card_pair (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)]
    norm_num

theorem k_one_tendsto :
    Tendsto (fun n => BZ_seq (power (cycleGraph n) 1)) atTop (𝓝 0) ∧
    Tendsto (fun n => BZ_seq (power (pathGraph n) 1)) atTop (𝓝 0) := by
  have h2n : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  constructor
  · exact h2n.congr' (eventually_atTop.mpr ⟨3, fun n hn => (k_one_direct n hn).1.symm⟩)
  · exact h2n.congr' (eventually_atTop.mpr ⟨3, fun n hn => (k_one_direct n hn).2.symm⟩)

/-! ## Section 3: Kirchhoff’s theorem by Cauchy–Binet -/

noncomputable def groundedLaplacian (G : SimpleGraph V) (o : V) :
    Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℤ :=
  (G.lapMatrix ℤ).submatrix Subtype.val Subtype.val

/-- Column-multilinear expansion of a rectangular matrix product. -/
private lemma rect_det_sum {I E : Type*} [DecidableEq I] [Fintype I] [Fintype E]
    (A : Matrix I E ℤ) (B : Matrix E I ℤ) :
    (A * B).det = ∑ f : I → E, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    Matrix.submatrix_apply, id_eq, mul_assoc]
  rw [Finset.sum_comm]

private noncomputable def maskedRows {I E : Type*} (S : Finset E) (B : Matrix E I ℤ) : Matrix E I ℤ :=
  Matrix.of fun e i => if e ∈ S then B e i else 0

/-- Cauchy–Binet, with each minor product written as the determinant of its
restricted product. For a choice of as many columns as rows, this is the
product of the two square minors by multiplicativity of the determinant. -/
private lemma cauchy_binet {I E : Type*} [DecidableEq I] [Fintype I] [Fintype E]
    (A : Matrix I E ℤ) (B : Matrix E I ℤ) :
    (A * B).det = ∑ S ∈ (univ : Finset E).powersetCard (Fintype.card I),
      (A * maskedRows S B).det := by
  classical
  simp_rw [rect_det_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  let F := (univ : Finset I).image f
  have hrep (hf : ¬ Function.Injective f) : (A.submatrix id f).det = 0 := by
    obtain ⟨i, j, h, hij⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, exists_prop] using hf
    apply Matrix.det_zero_of_column_eq hij
    intro r
    simp [Matrix.submatrix_apply, h]
  by_cases hf : Function.Injective f
  · have hcard : F.card = Fintype.card I := by simp [F, Finset.card_image_of_injective _ hf]
    have hF : F ∈ (univ : Finset E).powersetCard (Fintype.card I) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    rw [Finset.sum_eq_single_of_mem F hF]
    · congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [maskedRows, F]
    · intro S hS hne
      have hnot : ¬ F ⊆ S := fun h =>
        hne (Finset.eq_of_subset_of_card_le h
          ((Finset.mem_powersetCard.mp hS).2.trans_le hcard.ge)).symm
      obtain ⟨i, hi⟩ : ∃ i, f i ∉ S := by
        by_contra! hall
        apply hnot
        exact Finset.image_subset_iff.mpr fun i _ => hall i
      rw [Finset.prod_eq_zero (i := i) (mem_univ i) (by simp [maskedRows, hi]), mul_zero]
  · simp [hrep hf]

private noncomputable def incidenceColumn (i : V) (e : Sym2 V) : ℤ :=
  (if i = e.out.1 then 1 else 0) - (if i = e.out.2 then 1 else 0)

omit [Fintype V] in
private lemma incidence_product (e : Sym2 V) (hne : ¬ e.IsDiag) (i j : V) :
    incidenceColumn i e * incidenceColumn j e =
    (if i = j then (if i ∈ e then 1 else 0) else (if e = s(i,j) then -1 else 0)) := by
  have hout : s(e.out.1, e.out.2) = e := e.out_eq
  have hd : e.out.1 ≠ e.out.2 := by
    intro h
    exact hne (by rw [← hout, Sym2.mk_isDiag_iff]; exact h)
  unfold incidenceColumn
  conv_rhs => rw [← hout]
  simp only [Sym2.mem_iff, Sym2.eq_iff]
  split_ifs <;> first | rfl | omega | grind

private noncomputable def reducedIncidence (o : V) :
    Matrix {v : V // v ≠ o} (Sym2 V) ℤ :=
  Matrix.of fun i e => incidenceColumn i.1 e

private lemma incidence_gram (G : SimpleGraph V) (o : V) :
    reducedIncidence o * maskedRows G.edgeFinset (reducedIncidence o)ᵀ =
      groundedLaplacian G o := by
  ext i j
  simp only [Matrix.mul_apply, maskedRows, Matrix.of_apply, mul_ite, mul_zero,
    ← Finset.sum_filter, Matrix.transpose_apply, reducedIncidence, groundedLaplacian,
    Matrix.submatrix_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix, Finset.filter_mem_eq_inter, Finset.univ_inter]
  by_cases hij : i.1 = j.1
  · have hs : ∀ e ∈ G.edgeFinset, incidenceColumn i.1 e * incidenceColumn j.1 e =
        if j.1 ∈ e then 1 else 0 := fun e he => by
      rw [incidence_product e (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)), hij, if_pos rfl]
    rw [Finset.sum_congr rfl hs]
    rw [Finset.sum_boole, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]
    simp [hij]
    cases (show i = j from Subtype.ext hij)
    rfl
  · have hs : ∀ e ∈ G.edgeFinset, incidenceColumn i.1 e * incidenceColumn j.1 e =
        if e = s(i.1,j.1) then -1 else 0 := fun e he => by
      rw [incidence_product e (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)), if_neg hij]
    rw [Finset.sum_congr rfl hs]
    by_cases h : G.Adj i.1 j.1 <;> simp [hij,h]

private noncomputable def rootBasis (o v : V) : {i : V // i ≠ o} → ℤ :=
  fun i => if i.1 = v then 1 else 0

omit [Fintype V] in
private lemma incidence_difference (o v w : V) :
    (fun i : {i : V // i ≠ o} => incidenceColumn i.1 s(v,w)) = rootBasis o v - rootBasis o w ∨
    (fun i : {i : V // i ≠ o} => incidenceColumn i.1 s(v,w)) = rootBasis o w - rootBasis o v := by
  have hp : s(s(v,w).out.1, s(v,w).out.2) = s(v,w) := (s(v,w) : Sym2 V).out_eq
  rcases Sym2.eq_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left; ext i; simp [incidenceColumn, rootBasis, h₁, h₂]
  · right; ext i; simp [incidenceColumn, rootBasis, h₁, h₂]

private lemma det_unit_of_connected_columns (H : SimpleGraph V) (o : V) (hc : H.Connected)
    (M : Matrix {i : V // i ≠ o} {i : V // i ≠ o} ℤ)
    (hcol : ∀ v w, H.Adj v w → ∃ j, ∀ i, M i j = incidenceColumn i.1 s(v,w)) :
    IsUnit M.det := by
  let U := LinearMap.range M.mulVecLin
  have hstep {v w : V} (h : H.Adj v w) : rootBasis o v - rootBasis o w ∈ U := by
    obtain ⟨j, hj⟩ := hcol _ _ h
    have hm : (fun i : {i : V // i ≠ o} => incidenceColumn i.1 s(v,w)) ∈ U := by
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hj i
    rcases incidence_difference o v w with h | h
    · rwa [h] at hm
    · rw [h] at hm
      simpa using U.neg_mem hm
  have hpath {v w : V} (p : H.Walk v w) : rootBasis o v - rootBasis o w ∈ U := by
    induction p with
    | nil => simp
    | cons h _ ih => simpa using U.add_mem (hstep h) ih
  have hb (v : {i : V // i ≠ o}) : rootBasis o v.1 ∈ U := by
    obtain ⟨p⟩ := hc.preconnected v.1 o
    have hr : rootBasis o o = 0 := by ext i; simp [rootBasis, i.2]
    simpa [hr] using hpath p
  choose z hz using hb
  let Z : Matrix {i : V // i ≠ o} {i : V // i ≠ o} ℤ := Matrix.of fun i j => z j i
  apply Matrix.isUnit_det_of_right_inverse (B := Z)
  ext i j
  have h := congrFun (hz j) i
  change M i ⬝ᵥ z j = _ at h
  simpa only [Matrix.mul_apply, Z, Matrix.of_apply, dotProduct, rootBasis,
    Matrix.one_apply, Subtype.coe_inj] using h

private lemma singular_of_disconnected (H : SimpleGraph V) (o : V) (hc : ¬ H.Connected) :
    (groundedLaplacian H o).det = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, ¬ H.Reachable o x := by
    by_contra! h
    exact hc ((connected_iff_exists_forall_reachable _).mpr ⟨o,h⟩)
  have hxo : x ≠ o := fun h => hx (h ▸ Reachable.refl _)
  let c : {i : V // i ≠ o} → ℤ := fun i => if H.Reachable o i.1 then 0 else 1
  let B := reducedIncidence o
  let N := maskedRows H.edgeFinset Bᵀ
  rw [← incidence_gram]
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hli
  have hpart (e : Sym2 V) (he : e ∈ H.edgeFinset) :
      ∑ i : {i : V // i ≠ o}, c i * B i e = 0 := by
    induction e using Sym2.ind with | _ a b =>
    have hadj : H.Adj a b := mem_edgeFinset.mp he
    have hab : H.Reachable o a ↔ H.Reachable o b :=
      ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hsum (v : V) : (∑ i : {i : V // i ≠ o}, c i * rootBasis o v i) =
        if H.Reachable o v then 0 else 1 := by
      by_cases hv : v = o
      · subst v; simp [rootBasis, fun i : {i : V // i ≠ o} => i.2]
      · let z : {i : V // i ≠ o} := ⟨v,hv⟩
        have hm (i : {i : V // i ≠ o}) : i.1 = v ↔ i = z := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp [rootBasis, hm, c, z, mul_ite]
    have hform := incidence_difference o a b
    change (∑ i : {i : V // i ≠ o}, c i * ((fun j : {i : V // i ≠ o} => incidenceColumn j.1 s(a,b)) i)) = 0
    rcases hform with h | h <;> rw [h] <;>
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum, hab, sub_self]
  have hzero : ∑ i, c i • (B * N) i = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum,
      Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ H.edgeFinset
    · simp only [← mul_assoc, ← Finset.sum_mul, hpart e he, zero_mul]
    · simp only [N, maskedRows, Matrix.of_apply, if_neg he, mul_zero, Finset.sum_const_zero]
  have hz := Fintype.linearIndependent_iff.mp hli c hzero ⟨x,hxo⟩
  simp [c, hx] at hz

private lemma sparse_matrix_tree (H : SimpleGraph V) (o : V)
    (hs : H.edgeFinset.card ≤ Fintype.card {i : V // i ≠ o}) :
    (groundedLaplacian H o).det = (tau H : ℤ) := by
  by_cases hc : H.Connected
  · have hvc : Fintype.card {i : V // i ≠ o} + 1 = Fintype.card V := by
      rw [Fintype.card_subtype_compl]
      have : Fintype.card {i : V // i = o} = 1 := Fintype.card_unique
      have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
      omega
    have hEdge : Nat.card H.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
    have hlow := hc.card_vert_le_card_edgeSet_add_one
    rw [hEdge, Nat.card_eq_fintype_card] at hlow
    have hT : H.IsTree := isTree_iff_connected_and_card.mpr
      ⟨hc, by rw [hEdge, Nat.card_eq_fintype_card]; omega⟩
    let e : {i : V // i ≠ o} ≃ H.edgeFinset := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; omega)
    let M : Matrix {i : V // i ≠ o} {i : V // i ≠ o} ℤ :=
      Matrix.of fun i j => incidenceColumn i.1 (e j).1
    have hcol (v w : V) (h : H.Adj v w) : ∃ j, ∀ i, M i j = incidenceColumn i.1 s(v,w) := by
      use e.symm ⟨s(v,w), mem_edgeFinset.mpr h⟩
      simp [M]
    have hunit := det_unit_of_connected_columns H o hc M hcol
    have hgram : groundedLaplacian H o = M * Mᵀ := by
      rw [← incidence_gram]
      ext i j
      simp only [Matrix.mul_apply, maskedRows, Matrix.of_apply, mul_ite, mul_zero,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Matrix.transpose_apply,
        reducedIncidence, M]
      rw [← Finset.sum_attach]
      exact (e.sum_comp _).symm
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, tau_of_isTree hT]
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  · have hempty : IsEmpty (SpanningTree H) := ⟨fun T => hc (T.2.2.connected.mono T.2.1)⟩
    simp [singular_of_disconnected H o hc, tau]


private lemma tau_as_sum (G : SimpleGraph V) :
    (tau G : ℤ) = ∑ T : {T : SimpleGraph V // T.IsTree}, if T.1 ≤ G then 1 else 0 := by
  rw [Finset.sum_boole, tau, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact_mod_cast Fintype.card_congr
    (show SpanningTree G ≃ {T : {T : SimpleGraph V // T.IsTree} // T ∈ univ.filter (fun T => T.1 ≤ G)} from
    { toFun := fun T => ⟨⟨T.1, T.2.2⟩, mem_filter.mpr ⟨mem_univ _, T.2.1⟩⟩
      invFun := fun T => ⟨T.1.1, (mem_filter.mp T.2).2, T.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

private def edgeRestriction (G : SimpleGraph V) (S : Finset (Sym2 V)) :=
  SimpleGraph.fromEdgeSet (↑(G.edgeFinset ∩ S) : Set (Sym2 V))

private lemma edgeRestriction_edges (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    (edgeRestriction G S).edgeFinset = G.edgeFinset ∩ S := by
  ext e
  rw [mem_edgeFinset]
  change e ∈ (SimpleGraph.fromEdgeSet _).edgeSet ↔ _
  rw [edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_inter.mp h).1)⟩⟩

private lemma tree_minor_sum (G : SimpleGraph V) (o : V) :
    (∑ S ∈ (univ : Finset (Sym2 V)).powersetCard (Fintype.card {v : V // v ≠ o}),
      (tau (edgeRestriction G S) : ℤ)) = (tau G : ℤ) := by
  simp_rw [tau_as_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hcard : T.1.edgeFinset.card = Fintype.card {v : V // v ≠ o} := by
    have h := T.2.card_edgeFinset
    rw [Fintype.card_subtype_compl]
    have : Fintype.card {v : V // v = o} = 1 := Fintype.card_unique
    omega
  have hcond (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v : V // v ≠ o}) :
      T.1 ≤ edgeRestriction G S ↔ T.1 ≤ G ∧ S = T.1.edgeFinset := by
    simp only [← SimpleGraph.edgeFinset_subset_edgeFinset, edgeRestriction_edges,
      Finset.subset_inter_iff]
    exact and_congr_right fun _ => ⟨fun h => (Finset.eq_of_subset_of_card_le h (hS.trans hcard.symm).le).symm,
      fun h => h ▸ Finset.Subset.rfl⟩
  have hmem : T.1.edgeFinset ∈ (univ : Finset (Sym2 V)).powersetCard (Fintype.card {v : V // v ≠ o}) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp [hcond _ hcard]
  · intro S hS hne
    simp [hcond _ (Finset.mem_powersetCard.mp hS).2, hne]

/-- Kirchhoff's cofactor formula, obtained by Cauchy–Binet for the signed
incidence columns and counting the spanning trees supported on each minor. -/
theorem matrix_tree (G : SimpleGraph V) (o : V) :
    (groundedLaplacian G o).det = (tau G : ℤ) := by
  rw [← incidence_gram, ← tree_minor_sum G o]
  refine (cauchy_binet (reducedIncidence o) (maskedRows G.edgeFinset (reducedIncidence o)ᵀ)).trans ?_
  apply Finset.sum_congr rfl
  intro S hS
  have hsize : (edgeRestriction G S).edgeFinset.card ≤ Fintype.card {i : V // i ≠ o} := by
    rw [edgeRestriction_edges, ← (Finset.mem_powersetCard.mp hS).2]
    exact Finset.card_le_card Finset.inter_subset_right
  rw [← sparse_matrix_tree (edgeRestriction G S) o hsize, ← incidence_gram, edgeRestriction_edges]
  congr 2
  ext e i
  by_cases h : e ∈ S <;> simp [maskedRows, h]


/-! ## Section 4: Energy, Effective Resistance, Single-Edge Deletion, Dirichlet Principle -/

noncomputable def energy (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0

private lemma energy_nonneg (G : SimpleGraph V) (f : V → ℝ) : 0 ≤ energy G f := by
  unfold energy
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs <;> positivity

private lemma energy_eq_lapMatrix_quad (G : SimpleGraph V) (f : V → ℝ) :
    energy G f = dotProduct f ((G.lapMatrix ℝ) *ᵥ f) := by
  unfold energy
  have h1 : dotProduct f ((G.lapMatrix ℝ) *ᵥ f) =
      ∑ u : V, ∑ v : V, if G.Adj u v then f u * (f u - f v) else 0 := by
    simp only [dotProduct, SimpleGraph.lapMatrix_mulVec_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdeg : (G.degree u : ℝ) * f u = ∑ _v ∈ G.neighborFinset u, f u := by
      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hdeg, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp [SimpleGraph.mem_neighborFinset]
  have h2 : ∑ u : V, ∑ v : V, (if G.Adj u v then f u * (f u - f v) else (0 : ℝ)) =
      ∑ u : V, ∑ v : V, (if G.Adj u v then f v * (f v - f u) else (0 : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [G.adj_comm]
  have h3 : (∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else (0 : ℝ)) =
      (∑ u : V, ∑ v : V, if G.Adj u v then f u * (f u - f v) else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then f v * (f v - f u) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h3, ← h2, ← h1]
  ring

private lemma energy_eq_zero_iff_const {G : SimpleGraph V} (hG : G.Connected) (f : V → ℝ) :
    energy G f = 0 ↔ ∀ u v : V, f u = f v := by
  constructor
  · intro he0 u v
    have hsum0 : ∑ a : V, ∑ b : V, (if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ)) = 0 := by
      unfold energy at he0; linarith
    have hadj_eq : ∀ a b : V, G.Adj a b → f a = f b := by
      intro a b hab
      have hterm0 : (if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ)) = 0 := by
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)).mp hsum0 a (mem_univ a)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
          split_ifs <;> positivity)).mp ha0 b (mem_univ b)
      rw [if_pos hab] at hterm0
      nlinarith
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
  · intro hconst
    unfold energy
    have : ∀ u v : V, (if G.Adj u v then (f u - f v) ^ 2 else (0 : ℝ)) = 0 := by
      intro u v; rw [hconst u v]; simp
    simp [this]

noncomputable def groundedLapR (G : SimpleGraph V) (o : V) :
    Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

private lemma groundedLapR_isSymm (G : SimpleGraph V) (o : V) :
    (groundedLapR G o).IsSymm := by
  ext r c
  exact congrFun (congrFun (SimpleGraph.isSymm_lapMatrix (G := G) (R := ℝ)) r.1) c.1

private lemma groundedLapR_det (G : SimpleGraph V) (o : V) :
    (groundedLapR G o).det = (tau G : ℝ) := by
  have hcast : groundedLapR G o = (groundedLaplacian G o).map (Int.castRingHom ℝ) := by
    ext r c
    simp [groundedLapR, groundedLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, Matrix.diagonal_apply]
  rw [hcast, ← RingHom.mapMatrix_apply, ← RingHom.map_det, matrix_tree G o]
  simp

private lemma groundedLapR_det_pos {G : SimpleGraph V} (hG : G.Connected) (o : V) :
    0 < (groundedLapR G o).det := by
  rw [groundedLapR_det]
  exact Nat.cast_pos.mpr (tau_pos_of_connected hG)

private noncomputable def extZero (o : V) (g : {v : V // v ≠ o} → ℝ) : V → ℝ :=
  fun v => if h : v = o then 0 else g ⟨v, h⟩

private lemma groundedLapR_quad_eq_energy (G : SimpleGraph V) (o : V)
    (g : {v : V // v ≠ o} → ℝ) :
    dotProduct g ((groundedLapR G o) *ᵥ g) = energy G (extZero o g) := by
  rw [energy_eq_lapMatrix_quad]
  simp only [dotProduct, Matrix.mulVec, groundedLapR, Matrix.submatrix_apply]
  have hsum : ∀ F : V → ℝ, F o = 0 →
      ∑ v : V, F v = ∑ v : {v : V // v ≠ o}, F v.1 := by
    intro F hFo
    rw [← Finset.add_sum_erase univ F (mem_univ o), hFo, zero_add]
    refine Finset.sum_bij (fun v hv => ⟨v, (mem_erase.mp hv).1⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v _ => ⟨v.1, mem_erase.mpr ⟨v.2, mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
  rw [hsum _ (by simp [extZero])]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [extZero, dif_neg r.2]
  congr 1
  rw [hsum _ (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [dif_neg c.2]

private lemma groundedLapR_quad_pos {G : SimpleGraph V} (hG : G.Connected) (o : V)
    {g : {v : V // v ≠ o} → ℝ} (hg : g ≠ 0) :
    0 < dotProduct g ((groundedLapR G o) *ᵥ g) := by
  rw [groundedLapR_quad_eq_energy]
  have hnn := energy_nonneg G (extZero o g)
  refine lt_of_le_of_ne hnn (fun heq => hg ?_)
  have hconst := (energy_eq_zero_iff_const hG _).mp heq.symm
  ext v
  have hv := hconst v.1 o
  simpa [extZero, dif_neg v.2] using hv

/-- Effective resistance `reff G x y = ((groundedLapR G y)⁻¹) x x` for `x ≠ y`, and `0` if `x = y`. -/
noncomputable def reff (G : SimpleGraph V) (x y : V) : ℝ :=
  if h : x = y then 0 else ((groundedLapR G y)⁻¹) ⟨x, h⟩ ⟨x, h⟩

private lemma reff_pos {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) :
    0 < reff G x y := by
  unfold reff
  rw [dif_neg hxy]
  let A := groundedLapR G y
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt (groundedLapR_det_pos hG y))
  let e : {v : V // v ≠ y} → ℝ := Pi.single ⟨x, hxy⟩ 1
  let v : {v : V // v ≠ y} → ℝ := A⁻¹ *ᵥ e
  have hAv : A *ᵥ v = e := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, Matrix.mulVec_zero] at hAv
    have := congrFun hAv ⟨x, hxy⟩
    simp [e] at this
  have hquad : dotProduct v (A *ᵥ v) = A⁻¹ ⟨x, hxy⟩ ⟨x, hxy⟩ := by
    rw [hAv]
    simp only [dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v, Matrix.mulVec]
  rw [← hquad]
  exact groundedLapR_quad_pos hG y hv_ne

/-- Single-edge deletion identity: `tau (G - xy) / tau G = 1 - reff G x y`. -/
theorem tau_deleteEdge {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hadj : G.Adj x y) :
    (tau (G.deleteEdges {s(x, y)}) : ℝ) / (tau G : ℝ) = 1 - reff G x y := by
  have hxy : x ≠ y := hadj.ne
  let x' : {v : V // v ≠ y} := ⟨x, hxy⟩
  let A := groundedLapR G y
  let A' := groundedLapR (G.deleteEdges {s(x, y)}) y
  have hA' : A' = A.updateRow x' (A x' + (-1 : ℝ) • Pi.single x' 1) := by
    ext r c
    by_cases hr : r = x'
    · subst hr
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
      by_cases hc : c = x'
      · subst hc
        simp only [Pi.single_eq_same, A', A, groundedLapR, Matrix.submatrix_apply,
          SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          Matrix.diagonal_apply, Matrix.of_apply, ↓reduceIte]
        have hnb : (G.deleteEdges {s(x, y)}).neighborFinset x = (G.neighborFinset x).erase y := by
          ext z
          simp only [SimpleGraph.mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
            mem_erase, Sym2.eq_iff]
          constructor
          · rintro ⟨hxz, hne⟩
            exact ⟨fun hzy => hne (by simp [hzy]), hxz⟩
          · rintro ⟨hzy, hxz⟩
            exact ⟨hxz, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hzy h; exact hxy h⟩
        have hdeg : ∀ [Fintype ((G.deleteEdges {s(x, y)}).neighborSet x)] [Fintype (G.neighborSet x)],
            ((G.deleteEdges {s(x, y)}).degree x : ℝ) = (G.degree x : ℝ) - 1 := by
          intro _ _
          have h1 : (G.deleteEdges {s(x, y)}).degree x = ((G.neighborFinset x).erase y).card := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            convert congrArg Finset.card hnb
          have h2 : G.degree x = (G.neighborFinset x).card := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]

          rw [h1, h2, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x y).mpr hadj)]
          have cast_pred (m : ℕ) (hm : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm, Nat.cast_one]
          apply cast_pred
          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩

        have hx'1 : x'.1 = x := rfl
        rw [hx'1, if_neg ((G.deleteEdges {s(x, y)}).loopless.irrefl x),
          if_neg (G.loopless.irrefl x)]
        simp only [sub_zero]
        rw [← sub_eq_add_neg]
        convert hdeg using 1
        exact congrArg (fun t : Fintype ((G.deleteEdges {s(x, y)}).neighborSet x) =>
          ((@SimpleGraph.degree V (G.deleteEdges {s(x, y)}) x t : ℕ) : ℝ)) (Subsingleton.elim _ _)
      · simp only [Pi.single_eq_of_ne hc, neg_zero, add_zero, A', A, groundedLapR,
          Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, Matrix.diagonal_apply, Matrix.of_apply,
          if_neg (Subtype.coe_ne_coe.mpr (Ne.symm hc)), zero_sub]
        have hcy : c.1 ≠ y := c.2
        have hx'1 : x'.1 = x := rfl
        have hne_e : s(x, c.1) ≠ s(x, y) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact hcy h; exact hxy h
        rw [hx'1]; simp [deleteEdges_adj, hne_e]
    · simp only [Matrix.updateRow_ne hr, A', A, groundedLapR, Matrix.submatrix_apply,
        SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.diagonal_apply, Matrix.of_apply]
      have hrx : r.1 ≠ x := Subtype.coe_ne_coe.mpr hr
      have hry : r.1 ≠ y := r.2
      by_cases hrc : r.1 = c.1
      · rw [if_pos hrc, if_pos hrc, hrc, if_neg ((G.deleteEdges {s(x, y)}).loopless.irrefl c.1),
          if_neg (G.loopless.irrefl c.1), sub_zero, sub_zero]
        have hnb : (G.deleteEdges {s(x, y)}).neighborFinset c.1 = G.neighborFinset c.1 := by
          ext z
          simp only [SimpleGraph.mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
            Sym2.eq_iff]
          have hcx : c.1 ≠ x := hrc ▸ hrx
          have hcy : c.1 ≠ y := c.2
          tauto
        congr 1
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        convert congrArg Finset.card hnb
      · rw [if_neg hrc, if_neg hrc, zero_sub, zero_sub]
        have hne_e : s(r.1, c.1) ≠ s(x, y) := by
          intro h; rw [Sym2.eq_iff] at h; tauto
        simp [deleteEdges_adj, hne_e]
  have hdet' : A'.det = A.det - A.adjugate x' x' := by
    rw [hA', Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]
    simp only [Matrix.updateRow_eq_self]
    ring
  have htau_pos : (0 : ℝ) < (tau G : ℝ) := Nat.cast_pos.mpr (tau_pos_of_connected hG)
  have hA_det : A.det = (tau G : ℝ) := groundedLapR_det G y
  have hA'_det : A'.det = (tau (G.deleteEdges {s(x, y)}) : ℝ) := groundedLapR_det _ y
  have hinv : A⁻¹ x' x' = A.det⁻¹ * A.adjugate x' x' := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [← hA'_det, ← hA_det, hdet', reff, dif_neg hxy]
  change (A.det - A.adjugate x' x') / A.det = 1 - A⁻¹ x' x'
  rw [hinv, sub_div, div_self (ne_of_gt (by rwa [hA_det]))]
  ring

/-- Dirichlet lower bound: every function with `f x = 1, f y = 0` has energy at least `(reff G x y)⁻¹`. -/
theorem dirichlet_le {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y)
    {f : V → ℝ} (hfx : f x = 1) (hfy : f y = 0) :
    (reff G x y)⁻¹ ≤ energy G f := by
  let A := groundedLapR G y
  let x' : {v : V // v ≠ y} := ⟨x, hxy⟩
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt (groundedLapR_det_pos hG y))
  have hR_pos : 0 < reff G x y := reff_pos hG hxy
  have hR_eq : reff G x y = A⁻¹ x' x' := by simp [reff, hxy, A, x']
  let u0 : {v : V // v ≠ y} → ℝ := (reff G x y)⁻¹ • (A⁻¹ *ᵥ Pi.single x' 1)
  let fg : {v : V // v ≠ y} → ℝ := fun v => f v.1
  have hfg_ext : extZero y fg = f := by
    ext v; by_cases hv : v = y
    · subst hv; simp [extZero, hfy]
    · simp [extZero, hv, fg]
  have hAu0 : A *ᵥ u0 = (reff G x y)⁻¹ • Pi.single x' 1 := by
    dsimp only [u0]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hu0x : u0 x' = 1 := by
    simp only [u0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hR_eq, inv_mul_cancel₀ (ne_of_gt hR_pos)]
  let h : {v : V // v ≠ y} → ℝ := fg - u0
  have hhx : h x' = 0 := by simp [h, fg, x', hfx, hu0x]
  have hcross1 : dotProduct h (A *ᵥ u0) = 0 := by
    rw [hAu0]
    simp [dotProduct, Pi.single_apply, hhx]
  have hcross2 : dotProduct u0 (A *ᵥ h) = 0 := by
    have hsym : Aᵀ = A := groundedLapR_isSymm G y
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym, hcross1]
  have hu0_en : dotProduct u0 (A *ᵥ u0) = (reff G x y)⁻¹ := by
    rw [hAu0]
    simp [dotProduct, Pi.single_apply, hu0x]
  have hfg_eq : fg = u0 + h := by ext v; simp [h]
  have hquad : energy G f = (reff G x y)⁻¹ + energy G (extZero y h) := by
    rw [← hfg_ext, ← groundedLapR_quad_eq_energy, ← groundedLapR_quad_eq_energy, hfg_eq]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hu0_en, hcross1, hcross2]
    ring
  linarith [energy_nonneg G (extZero y h)]

/-- Existence of a `[0, 1]`-valued Dirichlet minimizer (voltage) achieving `energy G u = (reff G x y)⁻¹`. -/
theorem exists_voltage {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) :
    ∃ u : V → ℝ, u x = 1 ∧ u y = 0 ∧ (∀ v, 0 ≤ u v ∧ u v ≤ 1) ∧
      energy G u = (reff G x y)⁻¹ := by
  let A := groundedLapR G y
  let x' : {v : V // v ≠ y} := ⟨x, hxy⟩
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt (groundedLapR_det_pos hG y))
  have hR_pos : 0 < reff G x y := reff_pos hG hxy
  have hR_eq : reff G x y = A⁻¹ x' x' := by simp [reff, hxy, A, x']
  let u0 : {v : V // v ≠ y} → ℝ := (reff G x y)⁻¹ • (A⁻¹ *ᵥ Pi.single x' 1)
  have hAu0 : A *ᵥ u0 = (reff G x y)⁻¹ • Pi.single x' 1 := by
    dsimp only [u0]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hu0x : u0 x' = 1 := by
    simp only [u0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hR_eq, inv_mul_cancel₀ (ne_of_gt hR_pos)]
  let raw : V → ℝ := extZero y u0
  have hraw_en : energy G raw = (reff G x y)⁻¹ := by
    rw [← groundedLapR_quad_eq_energy, hAu0]
    simp [dotProduct, Pi.single_apply, hu0x]
  let u : V → ℝ := fun v => max 0 (min 1 (raw v))
  have hux : u x = 1 := by
    simp only [u, raw, extZero, dif_neg hxy]
    change max 0 (min 1 (u0 x')) = 1
    rw [hu0x]; norm_num
  have huy : u y = 0 := by simp [u, raw, extZero]
  have hub : ∀ v, 0 ≤ u v ∧ u v ≤ 1 := fun v =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclip : ∀ a b : ℝ, (max 0 (min 1 a) - max 0 (min 1 b)) ^ 2 ≤ (a - b) ^ 2 := by
    intro a b
    have h1 : |min 1 a - min 1 b| ≤ |a - b| := by
      rw [abs_le]
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self]
        exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg (a - b)⟩
      · rw [min_eq_left ha, min_eq_right hb]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_right hb]
        exact ⟨neg_le_of_abs_le le_rfl, le_abs_self _⟩
    have h2 : ∀ s t : ℝ, |max 0 s - max 0 t| ≤ |s - t| := by
      intro s t
      rw [abs_le]
      rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
      · rw [max_eq_right hs, max_eq_right ht]
        exact ⟨neg_le_of_abs_le le_rfl, le_abs_self _⟩
      · rw [max_eq_right hs, max_eq_left ht]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [max_eq_left hs, max_eq_right ht]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [max_eq_left hs, max_eq_left ht, sub_self]
        exact ⟨by linarith [abs_nonneg (s - t)], abs_nonneg (s - t)⟩
    have habs : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := (h2 _ _).trans h1
    nlinarith [sq_abs (max 0 (min 1 a) - max 0 (min 1 b)), sq_abs (a - b),
      abs_nonneg (max 0 (min 1 a) - max 0 (min 1 b)), abs_nonneg (a - b)]
  have hle : energy G u ≤ energy G raw := by
    unfold energy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · exact hclip (raw a) (raw b)
    · exact le_rfl
  exact ⟨u, hux, huy, hub, le_antisymm (hle.trans hraw_en.le) (dirichlet_le hG hxy hux huy)⟩

private lemma reff_ge_inv_degree {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) :
    (G.degree x : ℝ)⁻¹ ≤ reff G x y := by
  let f : V → ℝ := fun v => if v = x then 1 else 0
  have hfx : f x = 1 := by simp [f]
  have hfy : f y = 0 := by simp [f, hxy.symm]
  have hdir := dirichlet_le hG hxy hfx hfy
  have hen : energy G f = (G.degree x : ℝ) := by
    unfold energy
    have hsplit : ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else (0 : ℝ)) =
        2 * (G.degree x : ℝ) := by
      have h1 : ∀ u v : V, (if G.Adj u v then (f u - f v) ^ 2 else (0 : ℝ)) =
          (if u = x ∧ G.Adj x v then (1 : ℝ) else 0) +
          (if v = x ∧ G.Adj u x then (1 : ℝ) else 0) := by
        intro u v
        by_cases hu : u = x <;> by_cases hv : v = x
        · subst hu hv; simp
        · subst hu; by_cases hadj : G.Adj u v <;> simp [f, hv, hadj]
        · subst hv; by_cases hadj : G.Adj u v <;> simp [f, hu, hadj]
        · simp [f, hu, hv]
      simp_rw [h1, Finset.sum_add_distrib]
      have ha : (∑ u : V, ∑ v : V, if u = x ∧ G.Adj x v then (1 : ℝ) else 0) = (G.degree x : ℝ) := by
        rw [Finset.sum_comm]
        simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext a; simp [SimpleGraph.mem_neighborFinset]
      have hb : (∑ u : V, ∑ v : V, if v = x ∧ G.Adj u x then (1 : ℝ) else 0) = (G.degree x : ℝ) := by
        simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [G.adj_comm]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext a; simp [SimpleGraph.mem_neighborFinset]
      rw [ha, hb]; ring
    rw [hsplit]; ring
  have hdeg_pos : (0 : ℝ) < (G.degree x : ℝ) := by
    have : Nontrivial V := ⟨x, y, hxy⟩
    exact Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial x)
  have hR_pos := reff_pos hG hxy
  rw [hen] at hdir
  exact (inv_le_comm₀ hR_pos hdeg_pos).mp hdir

/-- Rayleigh monotonicity for any injective graph homomorphism `φ : H →g G`. -/
theorem rayleigh_mono {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : H.Connected) (hG : G.Connected)
    (φ : W ↪ V) (hmap : ∀ a b : W, H.Adj a b → G.Adj (φ a) (φ b))
    {x y : W} (hxy : x ≠ y) :
    reff G (φ x) (φ y) ≤ reff H x y := by
  have hφxy : φ x ≠ φ y := φ.injective.ne hxy
  obtain ⟨u, hux, huy, _, hu_en⟩ := exists_voltage hG hφxy
  have hdirH := dirichlet_le hH hxy (f := u ∘ φ) hux huy
  have hen_le : energy H (u ∘ φ) ≤ energy G u := by
    unfold energy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h1 : ∑ a : W, ∑ b : W, (if H.Adj a b then (u (φ a) - u (φ b)) ^ 2 else (0 : ℝ)) ≤
        ∑ a : W, ∑ b : W, (if G.Adj (φ a) (φ b) then (u (φ a) - u (φ b)) ^ 2 else (0 : ℝ)) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hab : H.Adj a b
      · rw [if_pos hab, if_pos (hmap a b hab)]
      · rw [if_neg hab]; split_ifs <;> positivity
    refine h1.trans ?_
    have himg1 : ∀ a : W,
        (∑ b : W, if G.Adj (φ a) (φ b) then (u (φ a) - u (φ b)) ^ 2 else (0 : ℝ)) ≤
        (∑ v : V, if G.Adj (φ a) v then (u (φ a) - u v) ^ 2 else (0 : ℝ)) := by
      intro a
      rw [← Finset.sum_image (f := fun v => if G.Adj (φ a) v then (u (φ a) - u v) ^ 2 else (0 : ℝ))
        (g := φ) (fun _ _ _ _ h => φ.injective h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> positivity
    calc
      ∑ a : W, ∑ b : W, (if G.Adj (φ a) (φ b) then (u (φ a) - u (φ b)) ^ 2 else (0 : ℝ))
          ≤ ∑ a : W, ∑ v : V, (if G.Adj (φ a) v then (u (φ a) - u v) ^ 2 else (0 : ℝ)) :=
            Finset.sum_le_sum fun a _ => himg1 a
      _ = ∑ u' ∈ univ.image φ, ∑ v : V, (if G.Adj u' v then (u u' - u v) ^ 2 else (0 : ℝ)) :=
            (Finset.sum_image (f := fun u' => ∑ v : V, if G.Adj u' v then (u u' - u v) ^ 2 else (0 : ℝ))
              (g := φ) (fun _ _ _ _ h => φ.injective h)).symm
      _ ≤ ∑ u' : V, ∑ v : V, (if G.Adj u' v then (u u' - u v) ^ 2 else (0 : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun u' =>
              Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
  have hle_inv : (reff H x y)⁻¹ ≤ (reff G (φ x) (φ y))⁻¹ := hdirH.trans (hen_le.trans hu_en.le)
  exact (inv_le_inv₀ (reff_pos hH hxy) (reff_pos hG hφxy)).mp hle_inv

private lemma reff_congr {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : H.Connected) (hG : G.Connected) (e : H ≃g G) {x y : W} (hxy : x ≠ y) :
    reff G (e x) (e y) = reff H x y := by
  apply le_antisymm
  · exact rayleigh_mono hH hG e.toEquiv.toEmbedding (fun _ _ h => e.map_rel_iff.mpr h) hxy
  · have h := rayleigh_mono hG hH e.symm.toEquiv.toEmbedding (fun _ _ h => e.symm.map_rel_iff.mpr h)
      (e.injective.ne hxy)
    simpa using h

/-! ## Section 5: Telescoping Deletion Product, Strips `H_r[a, b]`, and Cycles `D_{n,r}` -/

private def offsetFn (k : ℕ) (j : Fin (2 * k)) : ℤ :=
  if j.val < k then (j.val : ℤ) - (k : ℤ) else (j.val : ℤ) - (k : ℤ) + 1

private lemma offsetFn_ne_zero (k : ℕ) (j : Fin (2 * k)) : offsetFn k j ≠ 0 := by
  unfold offsetFn; split_ifs <;> omega

private lemma offsetFn_abs_le (k : ℕ) (j : Fin (2 * k)) : Int.natAbs (offsetFn k j) ≤ k := by
  unfold offsetFn; split_ifs <;> omega

private lemma offsetFn_inj (k : ℕ) : Function.Injective (offsetFn k) := by
  intro i j h
  unfold offsetFn at h
  apply Fin.ext
  split_ifs at h <;> omega

private lemma mem_range_offsetFn (k : ℕ) (z : ℤ) :
    (z ≠ 0 ∧ Int.natAbs z ≤ k) ↔ ∃ j : Fin (2 * k), offsetFn k j = z := by
  constructor
  · rintro ⟨hz0, hzk⟩
    by_cases hneg : z < 0
    · refine ⟨⟨(z + k).toNat, by omega⟩, ?_⟩
      simp only [offsetFn]; split_ifs <;> omega
    · refine ⟨⟨(z + k - 1).toNat, by omega⟩, ?_⟩
      simp only [offsetFn]; split_ifs <;> omega
  · rintro ⟨j, rfl⟩
    exact ⟨offsetFn_ne_zero k j, offsetFn_abs_le k j⟩

private def deletedOffsets (k r : ℕ) : Finset ℤ :=
  (univ.filter fun j : Fin (2 * k) => j.val < r).image (offsetFn k)

private lemma mem_deletedOffsets_iff (k r : ℕ) (z : ℤ) :
    z ∈ deletedOffsets k r ↔ ∃ j : Fin (2 * k), j.val < r ∧ offsetFn k j = z := by
  simp [deletedOffsets]

private lemma offsetFn_not_mem_deletedOffsets (k r : ℕ) (hr : r < 2 * k) :
    offsetFn k ⟨r, hr⟩ ∉ deletedOffsets k r := by
  rw [mem_deletedOffsets_iff]
  rintro ⟨j, hj, hEq⟩
  have h1 : j = ⟨r, hr⟩ := offsetFn_inj k hEq
  have h2 : j.val = r := congrArg Fin.val h1
  omega

private lemma deletedOffsets_succ (k r : ℕ) (hr : r < 2 * k) :
    deletedOffsets k (r + 1) = insert (offsetFn k ⟨r, hr⟩) (deletedOffsets k r) := by
  ext z
  simp only [mem_deletedOffsets_iff, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val = r
    · left; congr 1; exact Fin.ext h
    · right; exact ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
    · exact ⟨j, by omega, rfl⟩

/-- Induced subgraph of `Γ_k` on `Icc a b` with star edges `{0, d}` (`d ∈ D`) deleted. -/
abbrev IccV (a b : ℤ) := {z : ℤ // z ∈ Finset.Icc a b}

private def Hgraph (k : ℕ) (a b : ℤ) (D : Finset ℤ) : SimpleGraph (IccV a b) where
  Adj p q :=
    p ≠ q ∧ Int.natAbs (p.1 - q.1) ≤ k ∧
    ¬ ((p.1 = 0 ∧ q.1 ∈ D) ∨ (q.1 = 0 ∧ p.1 ∈ D))
  symm := ⟨fun p q ⟨hne, hle, hnot⟩ =>
    ⟨hne.symm, by rw [← Int.natAbs_neg]; simpa using hle, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma Hgraph_induce_compl_zero_connected {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b) (D : Finset ℤ) :
    ((Hgraph k a b D).induce {(⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩ : IccV a b)}ᶜ).Connected := by
  let z0 : IccV a b := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let z1 : IccV a b := ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hz1 : z1 ≠ z0 := fun h => by have := congrArg Subtype.val h; norm_num [z1, z0] at this
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨z1, hz1⟩, fun v => ?_⟩
  -- Every `v ≠ 0` reaches `1` by stepping by `±1` (and jumping from `-1` to `1` since `k ≥ 2`).
  suffices hstep : ∀ d : ℕ, ∀ u : {p : IccV a b // p ≠ z0},
      Int.natAbs (u.1.1 - 1) = d →
      ((Hgraph k a b D).induce {z0}ᶜ).Reachable ⟨z1, hz1⟩ u from
    hstep _ v rfl
  intro d
  induction d with
  | zero =>
    intro u hu
    have : u = ⟨z1, hz1⟩ := Subtype.ext (Subtype.ext (by dsimp [z1]; omega))
    rw [this]; exact Reachable.refl _
  | succ d ih =>
    intro u hu
    have hu0 : u.1.1 ≠ 0 := fun h => u.2 (Subtype.ext h)
    have huI := mem_Icc.mp u.1.2
    by_cases hgt : 1 < u.1.1
    · let prev : {p : IccV a b // p ≠ z0} :=
        ⟨⟨u.1.1 - 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
         fun h => by have := congrArg Subtype.val h; dsimp [z0] at this; omega⟩
      have hadj : ((Hgraph k a b D).induce {z0}ᶜ).Adj prev u := by
        refine ⟨fun h => by have := congrArg Subtype.val h; dsimp [prev] at this; omega,
          by dsimp [prev]; omega, ?_⟩
        dsimp [prev]; omega
      exact (ih prev (by dsimp [prev]; omega)).trans hadj.reachable
    · by_cases hneg1 : u.1.1 = -1
      · have hadj : ((Hgraph k a b D).induce {z0}ᶜ).Adj ⟨z1, hz1⟩ u := by
          refine ⟨fun h => by have := congrArg Subtype.val h; dsimp [z1] at this; omega,
            by dsimp [z1]; omega, ?_⟩
          dsimp [z1]; omega
        exact hadj.reachable
      · let next : {p : IccV a b // p ≠ z0} :=
          ⟨⟨u.1.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
           fun h => by have := congrArg Subtype.val h; dsimp [z0] at this; omega⟩
        have hadj : ((Hgraph k a b D).induce {z0}ᶜ).Adj next u := by
          refine ⟨fun h => by have := congrArg Subtype.val h; dsimp [next] at this; omega,
            by dsimp [next]; omega, ?_⟩
          dsimp [next]; omega
        exact (ih next (by dsimp [next]; omega)).trans hadj.reachable

private lemma Hgraph_connected {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b) {D : Finset ℤ}
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D) :
    (Hgraph k a b D).Connected := by
  obtain ⟨u, hu0, huk, huD⟩ := hsurv
  let z0 : IccV a b := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let zu : IccV a b := ⟨u, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hzu0 : zu ≠ z0 := fun h => hu0 (congrArg Subtype.val h)
  have hadj0 : (Hgraph k a b D).Adj z0 zu :=
    ⟨hzu0.symm, by dsimp [z0, zu]; omega, by dsimp [z0, zu]; tauto⟩
  have hcompl := Hgraph_induce_compl_zero_connected hk ha hb D
  refine (connected_iff_exists_forall_reachable _).mpr ⟨zu, fun v => ?_⟩
  by_cases hv : v = z0
  · subst hv; exact hadj0.symm.reachable
  · exact (hcompl.preconnected ⟨zu, hzu0⟩ ⟨v, hv⟩).map (Embedding.induce ..).toHom

private def modFin (n : ℕ) (hn : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % (n : ℤ)).toNat, by
    have h1 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
    have h2 : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega⟩

private lemma modFin_sub_val (n : ℕ) (hn : 0 < n) (x y : ℤ) :
    ((modFin n hn x - modFin n hn y).val : ℤ) = (x - y) % (n : ℤ) := by
  have hx0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hx1 : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x (by omega)
  have hy0 : 0 ≤ y % (n : ℤ) := Int.emod_nonneg y (by omega)
  have hy1 : y % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos y (by omega)
  have hfin : (modFin n hn x - modFin n hn y).val =
      ((modFin n hn x).val + (n - (modFin n hn y).val)) % n := by
    rw [Fin.val_sub, add_comm]
  rw [hfin]
  dsimp only [modFin]
  rw [Int.natCast_emod]
  push_cast
  rw [Int.toNat_of_nonneg hx0, Nat.cast_sub (by omega), Int.toNat_of_nonneg hy0]
  have : x % (n : ℤ) + ((n : ℤ) - y % (n : ℤ)) = (x % (n : ℤ) - y % (n : ℤ)) + (n : ℤ) := by ring
  rw [this, Int.add_emod_right, ← Int.sub_emod]

private lemma fin_sub_self_val {n : ℕ} (a : Fin n) : (a - a).val = 0 := by
  rw [Fin.val_sub, Nat.sub_add_cancel (le_of_lt a.isLt), Nat.mod_self]

private lemma modFin_inj_on_Icc (n : ℕ) (hn : 0 < n) (a b : ℤ) (hlen : b - a < n) :
    Function.Injective (fun p : IccV a b => modFin n hn p.1) := by
  intro p q hpq
  dsimp only at hpq
  apply Subtype.ext
  have hsub : ((modFin n hn p.1 - modFin n hn q.1).val : ℤ) = 0 := by
    rw [hpq, fin_sub_self_val]; rfl
  rw [modFin_sub_val] at hsub
  have hpI := mem_Icc.mp p.2
  have hqI := mem_Icc.mp q.2
  have hdvd : (n : ℤ) ∣ (p.1 - q.1) := Int.dvd_of_emod_eq_zero hsub
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c = 0 := by nlinarith
  rw [hc0, mul_zero] at hc
  omega

private def Dcycle (k n : ℕ) (hn : 0 < n) (D : Finset ℤ) : SimpleGraph (Fin n) :=
  (power (cycleGraph n) k).deleteEdges
    (D.image (fun d => s(⟨0, hn⟩, modFin n hn d)) : Set (Sym2 (Fin n)))

private lemma Hgraph_to_Dcycle_hom (k n : ℕ) (hn : 2 * k + 1 ≤ n) (a b : ℤ)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hlen : b - a < n)
    (D : Finset ℤ) (hD : ∀ d ∈ D, d ≠ 0 ∧ Int.natAbs d ≤ k) :
    ∀ p q : IccV a b, (Hgraph k a b D).Adj p q →
      (Dcycle k n (by omega) D).Adj (modFin n (by omega) p.1) (modFin n (by omega) q.1) := by
  intro p q ⟨hne, hle, hnot⟩
  have hn0 : 0 < n := by omega
  have hne_mod : modFin n hn0 p.1 ≠ modFin n hn0 q.1 :=
    (modFin_inj_on_Icc n hn0 a b hlen).ne hne
  have hmod_zero_iff : ∀ r : IccV a b, modFin n hn0 r.1 = ⟨0, hn0⟩ → r.1 = 0 := by
    intro r hr
    have hrI := mem_Icc.mp r.2
    have h0 : r.1 % (n : ℤ) = 0 := by
      have := congrArg Fin.val hr; dsimp [modFin] at this
      have := Int.emod_nonneg r.1 (by omega : (n : ℤ) ≠ 0)
      omega
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    omega
  rw [Dcycle, deleteEdges_adj, power_cycleGraph_adj n k (by omega)]
  refine ⟨⟨hne_mod, ?_⟩, ?_⟩
  · have h1 := modFin_sub_val n hn0 p.1 q.1
    have h2 := modFin_sub_val n hn0 q.1 p.1
    by_cases hpq : q.1 ≤ p.1
    · have hmod : (p.1 - q.1) % (n : ℤ) = p.1 - q.1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod] at h1
      exact le_trans (min_le_left _ _) (by omega)
    · have hmod : (q.1 - p.1) % (n : ℤ) = q.1 - p.1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod] at h2
      exact le_trans (min_le_right _ _) (by omega)
  · simp only [Finset.mem_coe, mem_image, not_exists, not_and]
    intro d hd hEq
    obtain ⟨hd0, hdk⟩ := hD d hd
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨hp0, hqd⟩ | ⟨hq0, hpd⟩
    · have hp_zero : p.1 = 0 := hmod_zero_iff p hp0.symm
      have hqd' : modFin n hn0 q.1 = modFin n hn0 d := hqd.symm
      have hsub := modFin_sub_val n hn0 q.1 d
      rw [hqd', fin_sub_self_val] at hsub
      have hdvd : (n : ℤ) ∣ (q.1 - d) := Int.dvd_of_emod_eq_zero (by simpa using hsub.symm)
      obtain ⟨c, hc⟩ := hdvd
      have hq_abs : Int.natAbs q.1 ≤ k := by simpa [hp_zero] using hle
      have hc0 : c = 0 := by
        by_contra hneC
        have hbig : (n : ℤ).natAbs ≤ ((n : ℤ)*c).natAbs := by
          rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul_left n (show 1 ≤ c.natAbs by omega)
        rw [← hc] at hbig
        omega
      rw [hc0, mul_zero] at hc
      have hqd_eq : q.1 = d := by omega
      exact hnot (Or.inl ⟨hp_zero, hqd_eq ▸ hd⟩)
    · have hq_zero : q.1 = 0 := hmod_zero_iff q hq0.symm
      have hpd' : modFin n hn0 p.1 = modFin n hn0 d := hpd.symm
      have hsub := modFin_sub_val n hn0 p.1 d
      rw [hpd', fin_sub_self_val] at hsub
      have hdvd : (n : ℤ) ∣ (p.1 - d) := Int.dvd_of_emod_eq_zero (by simpa using hsub.symm)
      obtain ⟨c, hc⟩ := hdvd
      have hp_abs : Int.natAbs p.1 ≤ k := by simpa [hq_zero] using hle
      have hc0 : c = 0 := by
        by_contra hneC
        have hbig : (n : ℤ).natAbs ≤ ((n : ℤ)*c).natAbs := by
          rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul_left n (show 1 ≤ c.natAbs by omega)
        rw [← hc] at hbig
        omega
      rw [hc0, mul_zero] at hc
      have hpd_eq : p.1 = d := by omega
      exact hnot (Or.inr ⟨hq_zero, hpd_eq ▸ hd⟩)

private lemma Dcycle_connected {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {D : Finset ℤ} (hD : ∀ d ∈ D, d ≠ 0 ∧ Int.natAbs d ≤ k)
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D) :
    (Dcycle k n (by omega) D).Connected := by
  let a : ℤ := -((n - 1 : ℕ) / 2 : ℤ)
  let b : ℤ := a + (n : ℤ) - 1
  have ha : a ≤ -(k : ℤ) := by dsimp [a]; omega
  have hb : (k : ℤ) ≤ b := by dsimp [a, b]; omega
  have hH := Hgraph_connected hk ha hb hsurv
  have hinj : Function.Injective (fun p : IccV a b => modFin n (by omega) p.1) :=
    modFin_inj_on_Icc n (by omega) a b (by dsimp [b]; omega)
  have hcard : Fintype.card (IccV a b) = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
    dsimp [b]; omega
  have hbij : Function.Bijective (fun p : IccV a b => modFin n (by omega) p.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  have hhom := Hgraph_to_Dcycle_hom k n hn a b (by omega) (by omega) (by dsimp [b]; omega) D hD
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, fun v => ?_⟩
  obtain ⟨p, hp⟩ := hbij.2 ⟨0, by omega⟩
  obtain ⟨q, hq⟩ := hbij.2 v
  rw [← hp, ← hq]
  obtain ⟨w⟩ := hH.preconnected p q
  exact ⟨w.map ⟨fun r => modFin n (by omega) r.1, fun {r s} hrs => hhom r s hrs⟩⟩

/-! ### Telescoping Leaf-Probability Product for `Hgraph` and `Dcycle` -/

private lemma Hgraph_degree_zero_le (k : ℕ) (a b : ℤ) (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b)
    (D : Finset ℤ) :
    (Hgraph k a b D).degree ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩ ≤ 2 * k := by
  let z0 : IccV a b := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsub : (Hgraph k a b D).neighborFinset z0 ⊆
      univ.image (fun j : Fin (2 * k) =>
        (⟨offsetFn k j, mem_Icc.mpr ⟨by have := offsetFn_abs_le k j; omega,
          by have := offsetFn_abs_le k j; omega⟩⟩ : IccV a b)) := by
    intro q hq
    have hadj := (mem_neighborFinset _ _ _).mp hq
    have hne : q.1 ≠ 0 := fun h => hadj.1 (Subtype.ext h.symm)
    have habs : Int.natAbs q.1 ≤ k := by simpa [z0] using hadj.2.1
    obtain ⟨j, hj⟩ := (mem_range_offsetFn k q.1).mp ⟨hne, habs⟩
    exact mem_image.mpr ⟨j, mem_univ j, Subtype.ext hj⟩
  calc
    (Hgraph k a b D).degree z0 = ((Hgraph k a b D).neighborFinset z0).card := rfl
    _ ≤ (univ.image _).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin (2 * k))).card := Finset.card_image_le
    _ = 2 * k := by simp

private lemma Hgraph_degree_zero_empty (k : ℕ) (a b : ℤ) (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b) :
    (Hgraph k a b ∅).degree ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = 2 * k := by
  let z0 : IccV a b := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let f : Fin (2 * k) → IccV a b := fun j =>
    ⟨offsetFn k j, mem_Icc.mpr ⟨by have := offsetFn_abs_le k j; omega,
      by have := offsetFn_abs_le k j; omega⟩⟩
  have hf_inj : Function.Injective f := fun i j h => offsetFn_inj k (congrArg Subtype.val h)
  have hset : (Hgraph k a b ∅).neighborFinset z0 = univ.image f := by
    ext q
    simp only [mem_neighborFinset, mem_image, mem_univ, true_and, f]
    constructor
    · rintro ⟨hne, habs, _⟩
      have hq0 : q.1 ≠ 0 := fun h => hne (Subtype.ext h.symm)
      have hqabs : Int.natAbs q.1 ≤ k := by simpa [z0] using habs
      obtain ⟨j, hj⟩ := (mem_range_offsetFn k q.1).mp ⟨hq0, hqabs⟩
      exact ⟨j, Subtype.ext hj⟩
    · rintro ⟨j, rfl⟩
      refine ⟨fun h => offsetFn_ne_zero k j (congrArg Subtype.val h).symm, ?_, by simp⟩
      simpa [z0] using offsetFn_abs_le k j
  rw [SimpleGraph.degree, hset, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]

private lemma Hgraph_leafProb_telescoping {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b) :
    leafProb (Hgraph k a b ∅) ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩ =
      (2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
        (1 - reff (Hgraph k a b (deletedOffsets k r.val))
          ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
          ⟨offsetFn k ⟨r.val, by omega⟩, mem_Icc.mpr ⟨by have := offsetFn_abs_le k ⟨r.val, by omega⟩; omega,
            by have := offsetFn_abs_le k ⟨r.val, by omega⟩; omega⟩⟩) := by
  let z0 : IccV a b := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let uPt (j : Fin (2 * k)) : IccV a b :=
    ⟨offsetFn k j, mem_Icc.mpr ⟨by have := offsetFn_abs_le k j; omega,
      by have := offsetFn_abs_le k j; omega⟩⟩
  have hconn : ∀ r ≤ 2 * k - 1, (Hgraph k a b (deletedOffsets k r)).Connected := by
    intro r hr
    refine Hgraph_connected hk ha hb ⟨offsetFn k ⟨2 * k - 1, by omega⟩,
      offsetFn_ne_zero k _, offsetFn_abs_le k _, ?_⟩
    rw [mem_deletedOffsets_iff]
    rintro ⟨j, hj, hEq⟩
    have hval := congrArg Fin.val (offsetFn_inj k hEq)
    dsimp at hval
    omega
  have hstep : ∀ r (hr : r < 2 * k - 1),
      (tau (Hgraph k a b (deletedOffsets k (r + 1))) : ℝ) /
        (tau (Hgraph k a b (deletedOffsets k r)) : ℝ) =
      1 - reff (Hgraph k a b (deletedOffsets k r)) z0 (uPt ⟨r, by omega⟩) := by
    intro r hr
    have hdel : Hgraph k a b (deletedOffsets k (r + 1)) =
        (Hgraph k a b (deletedOffsets k r)).deleteEdges {s(z0, uPt ⟨r, by omega⟩)} := by
      ext p q
      simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, Hgraph,
        deletedOffsets_succ k r (by omega), mem_insert]
      constructor
      · rintro ⟨hne, habs, hnot⟩
        refine ⟨⟨hne, habs, fun h => hnot (by tauto)⟩, ?_⟩
        rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
        · exact hnot (Or.inl ⟨congrArg Subtype.val hp, Or.inl (congrArg Subtype.val hq)⟩)
        · exact hnot (Or.inr ⟨congrArg Subtype.val hq, Or.inl (congrArg Subtype.val hp)⟩)
      · rintro ⟨⟨hne, habs, hnot⟩, hne_e⟩
        refine ⟨hne, habs, ?_⟩
        rintro (⟨hp, hq | hq⟩ | ⟨hq, hp | hp⟩)
        · exact hne_e (Or.inl ⟨Subtype.ext hp, Subtype.ext hq⟩)
        · exact hnot (Or.inl ⟨hp, hq⟩)
        · exact hne_e (Or.inr ⟨Subtype.ext hp, Subtype.ext hq⟩)
        · exact hnot (Or.inr ⟨hq, hp⟩)
    have hadj : (Hgraph k a b (deletedOffsets k r)).Adj z0 (uPt ⟨r, by omega⟩) := by
      refine ⟨fun h => offsetFn_ne_zero k ⟨r, by omega⟩ (congrArg Subtype.val h).symm,
        by simpa [z0, uPt] using offsetFn_abs_le k ⟨r, by omega⟩, ?_⟩
      rintro (⟨_, hmem⟩ | ⟨h0, _⟩)
      · exact offsetFn_not_mem_deletedOffsets k r (by omega) hmem
      · exact offsetFn_ne_zero k ⟨r, by omega⟩ h0
    rw [hdel]
    exact tau_deleteEdge (hconn r (by omega)) hadj
  -- Telescoping product over `r = 0 .. 2k - 2`.
  have hprod :
      ∏ r : Fin (2 * k - 1),
        (1 - reff (Hgraph k a b (deletedOffsets k r.val)) z0 (uPt ⟨r.val, by omega⟩)) =
      (tau (Hgraph k a b (deletedOffsets k (2 * k - 1))) : ℝ) /
        (tau (Hgraph k a b (deletedOffsets k 0)) : ℝ) := by
    have htele : ∀ m (hm : m ≤ 2 * k - 1),
        ∏ r ∈ Finset.range m,
          (tau (Hgraph k a b (deletedOffsets k (r + 1))) : ℝ) /
            (tau (Hgraph k a b (deletedOffsets k r)) : ℝ) =
        (tau (Hgraph k a b (deletedOffsets k m)) : ℝ) /
          (tau (Hgraph k a b (deletedOffsets k 0)) : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.prod_empty]
        have hpos : (tau (Hgraph k a b (deletedOffsets k 0)) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (tau_pos_of_connected (hconn 0 (by omega))))
        exact (div_self hpos).symm
      | succ m ih =>
        intro hm
        rw [Finset.prod_range_succ, ih (by omega)]
        have hpos : (tau (Hgraph k a b (deletedOffsets k m)) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (tau_pos_of_connected (hconn m (by omega))))
        field_simp [hpos]
    have hcongr :
        ∏ r : Fin (2 * k - 1),
          (1 - reff (Hgraph k a b (deletedOffsets k r.val)) z0 (uPt ⟨r.val, by omega⟩)) =
        ∏ r ∈ Finset.range (2 * k - 1),
          (tau (Hgraph k a b (deletedOffsets k (r + 1))) : ℝ) /
            (tau (Hgraph k a b (deletedOffsets k r)) : ℝ) :=
      Finset.prod_bij (fun r _ => r.val)
        (fun r _ => mem_range.mpr r.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, mem_range.mp hr⟩, mem_univ _, rfl⟩)
        (fun r _ => (hstep r.val r.isLt).symm)
    exact hcongr.trans (htele (2 * k - 1) le_rfl)
  -- In `Hgraph k a b (deletedOffsets k (2 * k - 1))`, `z0` has degree 1, so every spanning tree
  -- has `z0` as a leaf, giving `tau (Hgraph ... (2k-1)) = tau ((Hgraph ... ∅).induce {z0}ᶜ)`.
  have hlast_tau :
      tau (Hgraph k a b (deletedOffsets k (2 * k - 1))) =
        tau ((Hgraph k a b ∅).induce {z0}ᶜ) := by
    let G_last := Hgraph k a b (deletedOffsets k (2 * k - 1))
    have hdeg1 : G_last.degree z0 = 1 := by
      have hset : G_last.neighborFinset z0 = {uPt ⟨2 * k - 1, by omega⟩} := by
        ext q
        rw [SimpleGraph.mem_neighborFinset, mem_singleton]

        simp only [G_last, Hgraph, mem_deletedOffsets_iff]
        constructor
        · rintro ⟨hne, habs, hnot⟩
          have hq0 : q.1 ≠ 0 := fun h => hne (Subtype.ext h.symm)
          have hqabs : Int.natAbs q.1 ≤ k := by simpa [z0] using habs
          obtain ⟨j, hj⟩ := (mem_range_offsetFn k q.1).mp ⟨hq0, hqabs⟩
          have hge : 2 * k - 1 ≤ j.val := by
            by_contra hlt
            exact hnot (Or.inl ⟨rfl, ⟨j, by omega, hj⟩⟩)
          have hj_eq : j = ⟨2 * k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact Subtype.ext (hj_eq ▸ hj.symm)
        · rintro rfl
          refine ⟨fun h => offsetFn_ne_zero k _ (congrArg Subtype.val h).symm,
            by simpa [z0, uPt] using offsetFn_abs_le k ⟨2 * k - 1, by omega⟩, ?_⟩
          rintro (⟨_, j, hj, hEq⟩ | ⟨h0, _⟩)
          · have hval := congrArg Fin.val (offsetFn_inj k hEq); dsimp at hval; omega
          · exact offsetFn_ne_zero k _ h0
      rw [SimpleGraph.degree, hset, card_singleton]
    have hall_leaf : Nat.card (LeafTree G_last z0) = tau G_last := by
      unfold tau
      refine Nat.card_congr
        { toFun := Subtype.val
          invFun := fun T => ⟨T, by
            have hle : T.1.degree z0 ≤ G_last.degree z0 :=
              SimpleGraph.degree_le_of_le T.2.1
            have : Nontrivial (IccV a b) :=
              ⟨z0, uPt ⟨0, by omega⟩, fun h => offsetFn_ne_zero k _ (congrArg Subtype.val h).symm⟩
            have hpos : 0 < T.1.degree z0 := T.2.2.connected.preconnected.degree_pos_of_nontrivial z0
            omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hind_eq : G_last.induce {z0}ᶜ = (Hgraph k a b ∅).induce {z0}ᶜ := by
      ext p q
      change G_last.Adj p.1 q.1 ↔ (Hgraph k a b ∅).Adj p.1 q.1
      have hp0 : p.1.1 ≠ 0 := fun h => p.2 (Subtype.ext h)
      have hq0 : q.1.1 ≠ 0 := fun h => q.2 (Subtype.ext h)
      simp [G_last, Hgraph, hp0, hq0]
    have hlt := leaf_tree_count G_last z0
    rw [hall_leaf, hdeg1, one_mul, hind_eq] at hlt
    exact hlt
  have hdel0 : deletedOffsets k 0 = ∅ := by ext z; simp [deletedOffsets]
  rw [hprod, hdel0, hlast_tau, leaf_probability_formula, Hgraph_degree_zero_empty k a b ha hb]
  push_cast; ring

private lemma Dcycle_leafProb_telescoping {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    leafProb (power (cycleGraph n) k) ⟨0, by omega⟩ =
      (2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
        (1 - reff (Dcycle k n (by omega) (deletedOffsets k r.val))
          ⟨0, by omega⟩ (modFin n (by omega) (offsetFn k ⟨r.val, by omega⟩))) := by
  have hn0 : 0 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  let uPt (j : Fin (2 * k)) : Fin n := modFin n hn0 (offsetFn k j)
  have hD_spec : ∀ r, ∀ d ∈ deletedOffsets k r, d ≠ 0 ∧ Int.natAbs d ≤ k := by
    intro r d hd
    obtain ⟨j, _, rfl⟩ := (mem_deletedOffsets_iff k r d).mp hd
    exact ⟨offsetFn_ne_zero k j, offsetFn_abs_le k j⟩
  have hconn : ∀ r ≤ 2 * k - 1, (Dcycle k n hn0 (deletedOffsets k r)).Connected := by
    intro r hr
    refine Dcycle_connected hk hn (hD_spec r) ⟨offsetFn k ⟨2 * k - 1, by omega⟩,
      offsetFn_ne_zero k _, offsetFn_abs_le k _, ?_⟩
    rw [mem_deletedOffsets_iff]
    rintro ⟨j, hj, hEq⟩
    have hval := congrArg Fin.val (offsetFn_inj k hEq)
    dsimp at hval
    omega
  have huPt_inj : Function.Injective uPt := by
    intro i j hEq
    dsimp only [uPt] at hEq
    have hsub := modFin_sub_val n hn0 (offsetFn k i) (offsetFn k j)
    rw [hEq, fin_sub_self_val] at hsub
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (by simpa using hsub.symm)
    have hi := offsetFn_abs_le k i
    have hj := offsetFn_abs_le k j
    have hc0 : c = 0 := by
      by_contra hneC
      have hbig : (n : ℤ).natAbs ≤ ((n : ℤ)*c).natAbs := by
        rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul_left n (show 1 ≤ c.natAbs by omega)
      rw [← hc] at hbig
      omega
    rw [hc0, mul_zero] at hc
    exact offsetFn_inj k (by omega)
  have huPt_ne0 : ∀ j : Fin (2 * k), uPt j ≠ z0 := by
    intro j hEq
    dsimp only [uPt] at hEq
    have hsub := modFin_sub_val n hn0 (offsetFn k j) 0
    have hmod0 : modFin n hn0 0 = z0 := Fin.ext (by simp [modFin, z0])
    rw [hmod0, hEq, fin_sub_self_val] at hsub
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (by simpa using hsub.symm)
    have hj := offsetFn_abs_le k j
    have h0 := offsetFn_ne_zero k j
    have hc0 : c = 0 := by
      by_contra hneC
      have hbig : (n : ℤ).natAbs ≤ ((n : ℤ)*c).natAbs := by
        rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul_left n (show 1 ≤ c.natAbs by omega)
      rw [← hc] at hbig
      omega
    rw [hc0, mul_zero] at hc
    omega
  have hstep : ∀ r (hr : r < 2 * k - 1),
      (tau (Dcycle k n hn0 (deletedOffsets k (r + 1))) : ℝ) /
        (tau (Dcycle k n hn0 (deletedOffsets k r)) : ℝ) =
      1 - reff (Dcycle k n hn0 (deletedOffsets k r)) z0 (uPt ⟨r, by omega⟩) := by
    intro r hr
    have hdel : Dcycle k n hn0 (deletedOffsets k (r + 1)) =
        (Dcycle k n hn0 (deletedOffsets k r)).deleteEdges {s(z0, uPt ⟨r, by omega⟩)} := by
      ext p q
      simp only [Dcycle, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_coe,
        deletedOffsets_succ k r (by omega), Finset.image_insert, Finset.mem_insert]
      tauto
    have hadj : (Dcycle k n hn0 (deletedOffsets k r)).Adj z0 (uPt ⟨r, by omega⟩) := by
      rw [Dcycle, deleteEdges_adj, power_cycleGraph_adj n k (by omega)]
      have habs := offsetFn_abs_le k ⟨r, by omega⟩
      have hne0 := offsetFn_ne_zero k ⟨r, by omega⟩
      refine ⟨⟨(huPt_ne0 _).symm, ?_⟩, ?_⟩
      · have hmod0 : modFin n hn0 0 = z0 := Fin.ext (by simp [modFin, z0])
        have h1 := modFin_sub_val n hn0 0 (offsetFn k ⟨r, by omega⟩)
        have h2 := modFin_sub_val n hn0 (offsetFn k ⟨r, by omega⟩) 0
        rw [hmod0, zero_sub] at h1
        rw [hmod0, sub_zero] at h2
        dsimp only [uPt]
        by_cases hpos : 0 < offsetFn k ⟨r, by omega⟩
        · have hmod : (offsetFn k ⟨r, by omega⟩) % (n : ℤ) = offsetFn k ⟨r, by omega⟩ :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod] at h2
          exact le_trans (min_le_right _ _) (by omega)
        · have hmod : (-offsetFn k ⟨r, by omega⟩) % (n : ℤ) = -offsetFn k ⟨r, by omega⟩ :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod] at h1
          exact le_trans (min_le_left _ _) (by omega)
      · simp only [Finset.mem_coe, mem_image, mem_deletedOffsets_iff, not_exists, not_and]
        rintro d ⟨j, hj, rfl⟩ hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
        · have hval := congrArg Fin.val (huPt_inj h2); dsimp at hval; omega
        · exact huPt_ne0 j h2
    rw [hdel]
    exact tau_deleteEdge (hconn r (by omega)) hadj
  have hprod :
      ∏ r : Fin (2 * k - 1),
        (1 - reff (Dcycle k n hn0 (deletedOffsets k r.val)) z0 (uPt ⟨r.val, by omega⟩)) =
      (tau (Dcycle k n hn0 (deletedOffsets k (2 * k - 1))) : ℝ) /
        (tau (Dcycle k n hn0 (deletedOffsets k 0)) : ℝ) := by
    have htele : ∀ m (hm : m ≤ 2 * k - 1),
        ∏ r ∈ Finset.range m,
          (tau (Dcycle k n hn0 (deletedOffsets k (r + 1))) : ℝ) /
            (tau (Dcycle k n hn0 (deletedOffsets k r)) : ℝ) =
        (tau (Dcycle k n hn0 (deletedOffsets k m)) : ℝ) /
          (tau (Dcycle k n hn0 (deletedOffsets k 0)) : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.prod_empty]
        have hpos : (tau (Dcycle k n hn0 (deletedOffsets k 0)) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (tau_pos_of_connected (hconn 0 (by omega))))
        exact (div_self hpos).symm
      | succ m ih =>
        intro hm
        rw [Finset.prod_range_succ, ih (by omega)]
        have hpos : (tau (Dcycle k n hn0 (deletedOffsets k m)) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (tau_pos_of_connected (hconn m (by omega))))
        field_simp [hpos]
    have hcongr :
        ∏ r : Fin (2 * k - 1),
          (1 - reff (Dcycle k n hn0 (deletedOffsets k r.val)) z0 (uPt ⟨r.val, by omega⟩)) =
        ∏ r ∈ Finset.range (2 * k - 1),
          (tau (Dcycle k n hn0 (deletedOffsets k (r + 1))) : ℝ) /
            (tau (Dcycle k n hn0 (deletedOffsets k r)) : ℝ) :=
      Finset.prod_bij (fun r _ => r.val)
        (fun r _ => mem_range.mpr r.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, mem_range.mp hr⟩, mem_univ _, rfl⟩)
        (fun r _ => (hstep r.val r.isLt).symm)
    exact hcongr.trans (htele (2 * k - 1) le_rfl)
  -- Star of `z0` in `power (cycleGraph n) k` is `univ.image uPt` of size `2 * k`.
  have hnb0 : (power (cycleGraph n) k).neighborFinset z0 = univ.image uPt := by
    have : NeZero n := ⟨by omega⟩
    have hz0 : z0 = 0 := Fin.ext rfl
    ext q
    simp only [mem_neighborFinset, power_cycleGraph_adj n k (by omega), mem_image, mem_univ,
      true_and]
    constructor
    · rintro ⟨hne, hmin⟩
      have hq_ne0 : q.val ≠ 0 := fun h => hne (Fin.ext h.symm)
      have hsub1 : (q - z0).val = q.val := by rw [hz0, sub_zero]
      have hsub2 : (z0 - q).val = n - q.val := by
        rw [hz0, zero_sub, Fin.val_neg, if_neg (fun h => hq_ne0 (congrArg Fin.val h))]
      rw [hsub1, hsub2] at hmin
      rcases le_total (n - q.val) q.val with hle | hle
      · have hdist : n - q.val ≤ k := by omega
        let z : ℤ := -((n - q.val : ℕ) : ℤ)
        obtain ⟨j, hj⟩ := (mem_range_offsetFn k z).mp ⟨by omega, by omega⟩
        refine ⟨j, ?_⟩
        apply Fin.ext
        dsimp only [uPt, modFin]
        rw [hj]
        have hmod : z % (n : ℤ) = (q.val : ℤ) := by
          have : z = (q.val : ℤ) - (n : ℤ) := by dsimp [z]; omega
          rw [this, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod]; simp
      · have hdist : q.val ≤ k := by omega
        obtain ⟨j, hj⟩ := (mem_range_offsetFn k (q.val : ℤ)).mp ⟨by omega, by omega⟩
        refine ⟨j, ?_⟩
        apply Fin.ext
        dsimp only [uPt, modFin]
        rw [hj, Int.emod_eq_of_lt (by omega) (by omega)]
        simp
    · rintro ⟨j, rfl⟩
      refine ⟨(huPt_ne0 j).symm, ?_⟩
      have hmod0 : modFin n hn0 0 = z0 := Fin.ext (by simp [modFin, z0])
      have h1 := modFin_sub_val n hn0 0 (offsetFn k j)
      have h2 := modFin_sub_val n hn0 (offsetFn k j) 0
      rw [hmod0, zero_sub] at h1
      rw [hmod0, sub_zero] at h2
      dsimp only [uPt]
      have habs := offsetFn_abs_le k j
      have hne0 := offsetFn_ne_zero k j
      by_cases hpos : 0 < offsetFn k j
      · have hmod : (offsetFn k j) % (n : ℤ) = offsetFn k j :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod] at h2
        exact le_trans (min_le_right _ _) (by omega)
      · have hmod : (-offsetFn k j) % (n : ℤ) = -offsetFn k j :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod] at h1
        exact le_trans (min_le_left _ _) (by omega)
  have hdeg0 : (power (cycleGraph n) k).degree z0 = 2 * k := by
    rw [SimpleGraph.degree, hnb0, card_image_of_injective _ huPt_inj, card_univ, Fintype.card_fin]
  have hlast_tau :
      tau (Dcycle k n hn0 (deletedOffsets k (2 * k - 1))) =
        tau ((power (cycleGraph n) k).induce {z0}ᶜ) := by
    let G_last := Dcycle k n hn0 (deletedOffsets k (2 * k - 1))
    have hdeg1 : G_last.degree z0 = 1 := by
      have hset : G_last.neighborFinset z0 = {uPt ⟨2 * k - 1, by omega⟩} := by
        ext q
        rw [SimpleGraph.mem_neighborFinset, mem_singleton]
        simp only [G_last, Dcycle, deleteEdges_adj, Finset.mem_coe, mem_image, mem_deletedOffsets_iff]
        have hmem_nb : (power (cycleGraph n) k).Adj z0 q ↔ ∃ j : Fin (2 * k), uPt j = q := by
          rw [← mem_neighborFinset, hnb0, mem_image]; simp
        rw [hmem_nb]
        constructor
        · rintro ⟨⟨j, rfl⟩, hnot⟩
          have hge : 2 * k - 1 ≤ j.val := by
            by_contra hlt
            exact hnot ⟨offsetFn k j, ⟨j, by omega, rfl⟩, rfl⟩
          congr 1; exact Fin.ext (by dsimp; omega)
        · rintro rfl
          refine ⟨⟨⟨2 * k - 1, by omega⟩, rfl⟩, ?_⟩
          rintro ⟨d, ⟨j, hj, rfl⟩, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hval := congrArg Fin.val (huPt_inj h2); dsimp at hval; omega
          · exact huPt_ne0 j h2
      rw [SimpleGraph.degree, hset, card_singleton]
    have hall_leaf : Nat.card (LeafTree G_last z0) = tau G_last := by
      unfold tau
      refine Nat.card_congr
        { toFun := Subtype.val
          invFun := fun T => ⟨T, by
            have hle : T.1.degree z0 ≤ G_last.degree z0 :=
              SimpleGraph.degree_le_of_le T.2.1
            have : Nontrivial (Fin n) := ⟨z0, uPt ⟨0, by omega⟩, (huPt_ne0 _).symm⟩
            have hpos : 0 < T.1.degree z0 := T.2.2.connected.preconnected.degree_pos_of_nontrivial z0
            omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hind_eq : G_last.induce {z0}ᶜ = (power (cycleGraph n) k).induce {z0}ᶜ := by
      ext p q
      change G_last.Adj p.1 q.1 ↔ (power (cycleGraph n) k).Adj p.1 q.1
      simp only [G_last, Dcycle, deleteEdges_adj, Finset.mem_coe, mem_image, Sym2.eq_iff]
      have hp0 : p.1 ≠ z0 := p.2
      have hq0 : q.1 ≠ z0 := q.2
      tauto
    have hlt := leaf_tree_count G_last z0
    rw [hall_leaf, hdeg1, one_mul, hind_eq] at hlt
    exact hlt
  have hdel0 : Dcycle k n hn0 (deletedOffsets k 0) = power (cycleGraph n) k := by
    have h0 : deletedOffsets k 0 = ∅ := by ext z; simp [deletedOffsets]
    simp [Dcycle, h0]
  rw [hprod, hdel0, hlast_tau, leaf_probability_formula, hdeg0]
  push_cast; ring

/-! ## Section 6: Lemmas A, B, and C -/

/-- Free infinite-strip resistance limit `Rstar k D x y` over all intervals `[a, b]` containing `[-k, k]`. -/
noncomputable def Rstar (k : ℕ) (D : Finset ℤ) (x y : ℤ) : ℝ :=
  sInf {r : ℝ | ∃ (a b : ℤ) (_ha : a ≤ -(k : ℤ)) (_hb : (k : ℤ) ≤ b)
    (hx : x ∈ Finset.Icc a b) (hy : y ∈ Finset.Icc a b),
    r = reff (Hgraph k a b D) ⟨x, hx⟩ ⟨y, hy⟩}

private lemma Hgraph_reff_mono {k : ℕ} (hk : 2 ≤ k) {D : Finset ℤ}
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D)
    {a a' b b' : ℤ} (haa' : a' ≤ a) (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b) (hbb' : b ≤ b')
    {x y : ℤ} (hx : x ∈ Finset.Icc a b) (hy : y ∈ Finset.Icc a b) (hxy : x ≠ y) :
    reff (Hgraph k a' b' D)
      ⟨x, mem_Icc.mpr ⟨by have := (mem_Icc.mp hx).1; omega, by have := (mem_Icc.mp hx).2; omega⟩⟩
      ⟨y, mem_Icc.mpr ⟨by have := (mem_Icc.mp hy).1; omega, by have := (mem_Icc.mp hy).2; omega⟩⟩ ≤
    reff (Hgraph k a b D) ⟨x, hx⟩ ⟨y, hy⟩ := by
  let φ : IccV a b ↪ IccV a' b' :=
    ⟨fun p => ⟨p.1, mem_Icc.mpr ⟨by have := (mem_Icc.mp p.2).1; omega,
      by have := (mem_Icc.mp p.2).2; omega⟩⟩,
     fun p q h => Subtype.ext (congrArg (Subtype.val : IccV a' b' → ℤ) h)⟩
  exact rayleigh_mono (Hgraph_connected hk ha hb hsurv)
    (Hgraph_connected hk (by omega) (by omega) hsurv)
    φ (fun p q ⟨hne, habs, hnot⟩ => ⟨φ.injective.ne hne, habs, hnot⟩)
    (x := (⟨x, hx⟩ : IccV a b)) (y := (⟨y, hy⟩ : IccV a b))
    (fun h => hxy (congrArg Subtype.val h))

private lemma Rstar_ge_inv_two_k {k : ℕ} (hk : 2 ≤ k) {D : Finset ℤ}
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D)
    {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k) (hxy : x ≠ y) :
    ((2 * k : ℕ) : ℝ)⁻¹ ≤ Rstar k D x y := by
  have hne : {r : ℝ | ∃ (a b : ℤ) (_ha : a ≤ -(k : ℤ)) (_hb : (k : ℤ) ≤ b)
      (hx' : x ∈ Finset.Icc a b) (hy' : y ∈ Finset.Icc a b),
      r = reff (Hgraph k a b D) ⟨x, hx'⟩ ⟨y, hy'⟩}.Nonempty :=
    ⟨_, -(k : ℤ), (k : ℤ), le_rfl, le_rfl, mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  apply le_csInf hne
  rintro r ⟨a, b, ha, hb, hx', hy', rfl⟩
  have hconn := Hgraph_connected hk ha hb hsurv
  have hdeg_le : (Hgraph k a b D).degree ⟨x, hx'⟩ ≤ 2 * k := by
    let f : Fin (2 * k) → ℤ := fun j => x + offsetFn k j
    have hsub : ((Hgraph k a b D).neighborFinset ⟨x, hx'⟩).image Subtype.val ⊆ univ.image f := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      have hadj := (mem_neighborFinset _ _ _).mp hq
      have hne' : q.1 - x ≠ 0 := fun h => hadj.1 (Subtype.ext (by dsimp; omega))
      have habs' : Int.natAbs (q.1 - x) ≤ k := by
        rw [← Int.natAbs_neg]; simpa using hadj.2.1
      obtain ⟨j, hj⟩ := (mem_range_offsetFn k (q.1 - x)).mp ⟨hne', habs'⟩
      exact mem_image.mpr ⟨j, mem_univ j, by dsimp [f]; omega⟩
    calc
      (Hgraph k a b D).degree ⟨x, hx'⟩ = ((Hgraph k a b D).neighborFinset ⟨x, hx'⟩).card := rfl
      _ = (((Hgraph k a b D).neighborFinset ⟨x, hx'⟩).image Subtype.val).card :=
            (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (univ.image f).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin (2 * k))).card := card_image_le
      _ = 2 * k := by simp
  have hdeg_pos : 0 < (Hgraph k a b D).degree ⟨x, hx'⟩ := by
    have : Nontrivial (IccV a b) := ⟨⟨x, hx'⟩, ⟨y, hy'⟩, fun h => hxy (congrArg Subtype.val h)⟩
    exact hconn.preconnected.degree_pos_of_nontrivial _
  have hinv_le : ((2 * k : ℕ) : ℝ)⁻¹ ≤ ((Hgraph k a b D).degree ⟨x, hx'⟩ : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr hdeg_pos)).mpr (by exact_mod_cast hdeg_le)
  exact hinv_le.trans (reff_ge_inv_degree hconn (x := (⟨x, hx'⟩ : IccV a b))
    (y := (⟨y, hy'⟩ : IccV a b)) (fun h => hxy (congrArg Subtype.val h)))

private lemma Rstar_le_Hgraph {k : ℕ} (hk : 2 ≤ k) {D : Finset ℤ}
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D)
    {a b : ℤ} (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b)
    {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k) (hxy : x ≠ y) :
    Rstar k D x y ≤ reff (Hgraph k a b D)
      ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨a', b', ha', hb', hx', hy', rfl⟩
    exact (reff_pos (Hgraph_connected hk ha' hb' hsurv) (fun h => hxy (congrArg Subtype.val h))).le
  · exact ⟨a, b, ha, hb, mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- Lemma A: uniform convergence of `reff (Hgraph k a b D) x y` to `Rstar k D x y`. -/
theorem lemma_A {k : ℕ} (hk : 2 ≤ k) {D : Finset ℤ}
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D)
    {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k) (hxy : x ≠ y) :
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ _hm : k ≤ m, ∀ (a b : ℤ) (ha : a ≤ -(m : ℤ)) (hb : (m : ℤ) ≤ b),
      |reff (Hgraph k a b D)
        ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ -
        Rstar k D x y| ≤ ε := by
  intro ε hε
  have hne : {r : ℝ | ∃ (a b : ℤ) (_ha : a ≤ -(k : ℤ)) (_hb : (k : ℤ) ≤ b)
      (hx' : x ∈ Finset.Icc a b) (hy' : y ∈ Finset.Icc a b),
      r = reff (Hgraph k a b D) ⟨x, hx'⟩ ⟨y, hy'⟩}.Nonempty :=
    ⟨_, -(k : ℤ), (k : ℤ), le_rfl, le_rfl, mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  obtain ⟨r0, ⟨a0, b0, ha0, hb0, hx0, hy0, rfl⟩, hr0⟩ :=
    Real.lt_sInf_add_pos hne hε
  change reff (Hgraph k a0 b0 D) ⟨x, hx0⟩ ⟨y, hy0⟩ < Rstar k D x y + ε at hr0
  let m : ℕ := max k (max (Int.natAbs a0) (Int.natAbs b0))
  refine ⟨m, le_max_left _ _, fun a b ha hb => ?_⟩
  have hlo := Rstar_le_Hgraph hk hsurv (a := a) (b := b) (by omega) (by omega) hx hy hxy
  have hhi : reff (Hgraph k a b D)
      ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ ≤
      reff (Hgraph k a0 b0 D) ⟨x, hx0⟩ ⟨y, hy0⟩ :=
    Hgraph_reff_mono hk hsurv (by dsimp [m] at ha; omega) ha0 hb0 (by dsimp [m] at hb; omega) hx0 hy0 hxy
  rw [abs_le]
  constructor <;> linarith

/-- Tail energy `B_s` on `[s, b]` for a function `u` on `Hgraph k a b D`. -/
private noncomputable def tailEnergy (k : ℕ) (a b : ℤ) (D : Finset ℤ)
    (u : IccV a b → ℝ) (s : ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : IccV a b, ∑ q : IccV a b,
    if s ≤ p.1 ∧ s ≤ q.1 ∧ (Hgraph k a b D).Adj p q then (u p - u q) ^ 2 else 0

private lemma tailEnergy_nonneg (k : ℕ) (a b : ℤ) (D : Finset ℤ)
    (u : IccV a b → ℝ) (s : ℤ) : 0 ≤ tailEnergy k a b D u s := by
  unfold tailEnergy
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
  split_ifs <;> positivity

/-- Lemma B: geometric decay of tail energy `B_{s+k} ≤ (1 - 1/K) B_s` with `K = 1 + k(k+1)/2`. -/
theorem lemma_B {k : ℕ} (hk : 1 ≤ k) {a b : ℤ} (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b)
    (D : Finset ℤ) {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k)
    {u : IccV a b → ℝ}
    (hmin : ∀ g : IccV a b → ℝ,
      g ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      g ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      energy (Hgraph k a b D) u ≤ energy (Hgraph k a b D) g)
    {s : ℤ} (hs : (k : ℤ) + 1 ≤ s) :
    tailEnergy k a b D u (s + (k : ℤ)) ≤
      (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) * tailEnergy k a b D u s := by
  let K : ℝ := 1 + (k : ℝ) * ((k : ℝ) + 1) / 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hθ_nonneg : 0 ≤ 1 - 1 / K := by
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]; have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
      linarith
    rw [sub_nonneg, div_le_one hK_pos]; exact hK_ge1
  by_cases hsb : b < s + (k : ℤ)
  · -- Tail `[s + k, b]` is empty, so `tailEnergy (s + k) = 0`.
    have h0 : tailEnergy k a b D u (s + (k : ℤ)) = 0 := by
      unfold tailEnergy
      have : ∀ p q : IccV a b, ¬ (s + (k : ℤ) ≤ p.1 ∧ s + (k : ℤ) ≤ q.1 ∧ (Hgraph k a b D).Adj p q) := by
        intro p q ⟨hp, _, _⟩
        have := (mem_Icc.mp p.2).2; omega
      simp [this]
    rw [h0]
    exact mul_nonneg hθ_nonneg (tailEnergy_nonneg k a b D u s)
  · -- `s + k ≤ b`, so `s ∈ Icc a b` and `W = [s, s + k - 1]` is a clique in `[s, b]`.
    have hs_mem : s ∈ Finset.Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
    let ps : IccV a b := ⟨s, hs_mem⟩
    let g : IccV a b → ℝ := fun p => if s + (k : ℤ) ≤ p.1 then u ps else u p
    have hgx : g ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
      simp [g, show ¬ s + (k : ℤ) ≤ x by omega]
    have hgy : g ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
      simp [g, show ¬ s + (k : ℤ) ≤ y by omega]
    have hle_full : energy (Hgraph k a b D) u ≤ energy (Hgraph k a b D) g := hmin g hgx hgy
    -- Terms outside `[s, b] × [s, b]` agree for `u` and `g`, because no edge crosses from `< s` to `≥ s + k`.
    have htail_le : tailEnergy k a b D u s ≤ tailEnergy k a b D g s := by
      have hout : ∀ p q : IccV a b, ¬ (s ≤ p.1 ∧ s ≤ q.1) → (Hgraph k a b D).Adj p q →
          (u p - u q) ^ 2 = (g p - g q) ^ 2 := by
        intro p q hnot hadj
        have hp_lt : ¬ (s + (k : ℤ) ≤ p.1) := by
          have := hadj.2.1; omega
        have hq_lt : ¬ (s + (k : ℤ) ≤ q.1) := by
          have := hadj.2.1; omega
        simp [g, hp_lt, hq_lt]
      have hdiff : energy (Hgraph k a b D) u - tailEnergy k a b D u s =
          energy (Hgraph k a b D) g - tailEnergy k a b D g s := by
        unfold energy tailEnergy
        rw [← mul_sub, ← mul_sub]
        congr 1
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases hadj : (Hgraph k a b D).Adj p q
        · by_cases hss : s ≤ p.1 ∧ s ≤ q.1
          · simp [hadj, hss]
          · simp [hadj, hss, hout p q hss hadj]
        · simp [hadj]
      linarith
    -- Define `E_W` (energy inside the clique `W = [s, s + k - 1]`).
    let E_W : ℝ := (1 / 2 : ℝ) * ∑ p : IccV a b, ∑ q : IccV a b,
      if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj p q
      then (u p - u q) ^ 2 else 0
    have hEW_nonneg : 0 ≤ E_W := by
      dsimp [E_W]
      apply mul_nonneg (by norm_num)
      refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
      split_ifs <;> positivity
    -- For every `p ∈ W`, `(u p - u ps)^2 ≤ E_W`.
    have hsq_le_EW : ∀ p : IccV a b, s ≤ p.1 → p.1 < s + (k : ℤ) → (u p - u ps) ^ 2 ≤ E_W := by
      intro p hp1 hp2
      by_cases hpeq : p = ps
      · subst hpeq; simpa using hEW_nonneg
      · have hadj : (Hgraph k a b D).Adj p ps := by
          refine ⟨hpeq, by dsimp [ps]; omega, ?_⟩
          dsimp [ps]; omega
        have hterm : ∀ r t : IccV a b,
            0 ≤ (if s ≤ r.1 ∧ r.1 < s + (k : ℤ) ∧ s ≤ t.1 ∧ t.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj r t
              then (u r - u t) ^ 2 else (0 : ℝ)) := fun r t => by split_ifs <;> positivity
        have h1 : (u p - u ps) ^ 2 ≤ ∑ q : IccV a b,
            if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj p q
            then (u p - u q) ^ 2 else 0 := by
          have hcond : s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s ≤ ps.1 ∧ ps.1 < s + (k : ℤ) ∧
              (Hgraph k a b D).Adj p ps := ⟨hp1, hp2, le_rfl, by dsimp [ps]; omega, hadj⟩
          calc
            (u p - u ps) ^ 2 = (if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s ≤ ps.1 ∧ ps.1 < s + (k : ℤ) ∧
                (Hgraph k a b D).Adj p ps then (u p - u ps) ^ 2 else 0) := by rw [if_pos hcond]
            _ ≤ _ := Finset.single_le_sum (fun q _ => hterm p q) (mem_univ ps)
        have h2 : (u ps - u p) ^ 2 ≤ ∑ q : IccV a b,
            if s ≤ ps.1 ∧ ps.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj ps q
            then (u ps - u q) ^ 2 else 0 := by
          have hcond : s ≤ ps.1 ∧ ps.1 < s + (k : ℤ) ∧ s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧
              (Hgraph k a b D).Adj ps p := ⟨le_rfl, by dsimp [ps]; omega, hp1, hp2, hadj.symm⟩
          calc
            (u ps - u p) ^ 2 = (if s ≤ ps.1 ∧ ps.1 < s + (k : ℤ) ∧ s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧
                (Hgraph k a b D).Adj ps p then (u ps - u p) ^ 2 else 0) := by rw [if_pos hcond]
            _ ≤ _ := Finset.single_le_sum (fun q _ => hterm ps q) (mem_univ p)
        have hpair : (∑ q : IccV a b,
              if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj p q
              then (u p - u q) ^ 2 else 0) +
            (∑ q : IccV a b,
              if s ≤ ps.1 ∧ ps.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj ps q
              then (u ps - u q) ^ 2 else 0) ≤
            ∑ r : IccV a b, ∑ q : IccV a b,
              if s ≤ r.1 ∧ r.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj r q
              then (u r - u q) ^ 2 else 0 := by
          have hsub : ({p, ps} : Finset (IccV a b)) ⊆ univ := subset_univ _
          calc
            _ = ∑ r ∈ ({p, ps} : Finset (IccV a b)), ∑ q : IccV a b,
                  if s ≤ r.1 ∧ r.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj r q
                  then (u r - u q) ^ 2 else 0 := by rw [Finset.sum_pair hpeq]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ =>
                  Finset.sum_nonneg fun q _ => hterm r q)
        have hsq_sym : (u ps - u p) ^ 2 = (u p - u ps) ^ 2 := by ring
        change (u p - u ps) ^ 2 ≤ (1 / 2 : ℝ) * ∑ r : IccV a b, ∑ q : IccV a b,
          if s ≤ r.1 ∧ r.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj r q
          then (u r - u q) ^ 2 else 0
        linarith
    -- Upper bound `tailEnergy g s ≤ K * E_W`:
    -- Split ordered pairs `(p, q)` in `[s, b]²` into `W×W`, `W×T`, `T×W`, `T×T`.
    have hcross_card :
        (((univ : Finset (IccV a b)).product (univ : Finset (IccV a b))).filter
          (fun pq => s ≤ pq.1.1 ∧ pq.1.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ pq.2.1 ∧
            (Hgraph k a b D).Adj pq.1 pq.2)).card ≤ k * (k + 1) / 2 := by
      let S := (Finset.range k).sigma fun d => Finset.range (d + 1)
      have hS_card : S.card = k * (k + 1) / 2 := by
        rw [Finset.card_sigma]
        have hsum := Finset.sum_range_id (k+1)
        rw [Finset.sum_range_succ'] at hsum
        simpa [Nat.mul_comm] using hsum

      let φ : IccV a b × IccV a b → Σ _ : ℕ, ℕ := fun pq =>
        ⟨(pq.1.1 - s).toNat, (pq.2.1 - (s + (k : ℤ))).toNat⟩
      have hmaps : ∀ pq ∈ ((univ : Finset (IccV a b)).product (univ : Finset (IccV a b))).filter
          (fun pq => s ≤ pq.1.1 ∧ pq.1.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ pq.2.1 ∧
            (Hgraph k a b D).Adj pq.1 pq.2), φ pq ∈ S := by
        intro pq hpq
        obtain ⟨hp1, hp2, hq1, hadj⟩ := (mem_filter.mp hpq).2
        have habs := hadj.2.1
        simp only [S, Finset.mem_sigma, Finset.mem_range, φ]
        omega
      have hinj : Set.InjOn φ (((univ : Finset (IccV a b)).product (univ : Finset (IccV a b))).filter
          (fun pq => s ≤ pq.1.1 ∧ pq.1.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ pq.2.1 ∧
            (Hgraph k a b D).Adj pq.1 pq.2)) := by
        intro pq₁ hpq₁ pq₂ hpq₂ hEq
        obtain ⟨hp1, _, hq1, _⟩ := (mem_filter.mp hpq₁).2
        obtain ⟨hp2, _, hq2, _⟩ := (mem_filter.mp hpq₂).2
        have h1 : (pq₁.1.1 - s).toNat = (pq₂.1.1 - s).toNat := congrArg Sigma.fst hEq
        have h2 : (pq₁.2.1 - (s + (k : ℤ))).toNat = (pq₂.2.1 - (s + (k : ℤ))).toNat := by
          have := Sigma.mk.inj_iff.mp hEq
          exact eq_of_heq this.2
        exact Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega))
      calc
        _ ≤ S.card := Finset.card_le_card_of_injOn φ hmaps hinj
        _ = k * (k + 1) / 2 := hS_card
    have hg_bound : tailEnergy k a b D g s ≤ K * E_W := by
      unfold tailEnergy
      have hsplit : ∀ p q : IccV a b,
          (if s ≤ p.1 ∧ s ≤ q.1 ∧ (Hgraph k a b D).Adj p q then (g p - g q) ^ 2 else (0 : ℝ)) =
          (if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj p q
            then (u p - u q) ^ 2 else 0) +
          (if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ q.1 ∧ (Hgraph k a b D).Adj p q
            then (u p - u ps) ^ 2 else 0) +
          (if s + (k : ℤ) ≤ p.1 ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj p q
            then (u ps - u q) ^ 2 else 0) := by
        intro p q
        by_cases hadj : (Hgraph k a b D).Adj p q
        · by_cases hsp : s ≤ p.1 <;> by_cases hsq : s ≤ q.1
          · by_cases hp : s + (k : ℤ) ≤ p.1 <;> by_cases hq : s + (k : ℤ) ≤ q.1
            · simp [g, hadj, hsp, hsq, hp, hq, show ¬ p.1 < s + (k : ℤ) by omega,
                show ¬ q.1 < s + (k : ℤ) by omega]
            · simp [g, hadj, hsp, hsq, hp, hq, show ¬ p.1 < s + (k : ℤ) by omega,
                show q.1 < s + (k : ℤ) by omega]
            · simp [g, hadj, hsp, hsq, hp, hq, show p.1 < s + (k : ℤ) by omega,
                show ¬ q.1 < s + (k : ℤ) by omega]
            · simp [g, hadj, hsp, hsq, hp, hq, show p.1 < s + (k : ℤ) by omega,
                show q.1 < s + (k : ℤ) by omega]
          · simp [hadj, hsp, hsq, show ¬ s + (k : ℤ) ≤ q.1 by omega]
          · simp [hadj, hsp, hsq, show ¬ s + (k : ℤ) ≤ p.1 by omega]
          · simp [hadj, hsp, hsq, show ¬ s + (k : ℤ) ≤ p.1 by omega,
              show ¬ s + (k : ℤ) ≤ q.1 by omega]
        · simp [hadj]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hcross1 :
          (∑ p : IccV a b, ∑ q : IccV a b,
            if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ q.1 ∧ (Hgraph k a b D).Adj p q
            then (u p - u ps) ^ 2 else 0) ≤
          ((k * (k + 1) / 2 : ℕ) : ℝ) * E_W := by
        rw [← Finset.sum_product', ← Finset.sum_filter]
        calc
          _ ≤ ∑ _pq ∈ ((univ : Finset (IccV a b)).product (univ : Finset (IccV a b))).filter
                (fun pq => s ≤ pq.1.1 ∧ pq.1.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ pq.2.1 ∧
                  (Hgraph k a b D).Adj pq.1 pq.2), E_W := by
            refine Finset.sum_le_sum fun pq hpq => ?_
            obtain ⟨hp1, hp2, _, _⟩ := (mem_filter.mp hpq).2
            exact hsq_le_EW pq.1 hp1 hp2
          _ = (((univ : Finset (IccV a b)).product (univ : Finset (IccV a b))).filter
                (fun pq => s ≤ pq.1.1 ∧ pq.1.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ pq.2.1 ∧
                  (Hgraph k a b D).Adj pq.1 pq.2)).card * E_W := by
            simp
          _ ≤ ((k * (k + 1) / 2 : ℕ) : ℝ) * E_W :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcross_card) hEW_nonneg
      have hcross2 :
          (∑ p : IccV a b, ∑ q : IccV a b,
            if s + (k : ℤ) ≤ p.1 ∧ s ≤ q.1 ∧ q.1 < s + (k : ℤ) ∧ (Hgraph k a b D).Adj p q
            then (u ps - u q) ^ 2 else 0) =
          (∑ p : IccV a b, ∑ q : IccV a b,
            if s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ q.1 ∧ (Hgraph k a b D).Adj p q
            then (u p - u ps) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hadj_comm : (Hgraph k a b D).Adj q p ↔ (Hgraph k a b D).Adj p q := (Hgraph k a b D).adj_comm q p
        have hsq : (u ps - u p) ^ 2 = (u p - u ps) ^ 2 := by ring
        by_cases hcond : s ≤ p.1 ∧ p.1 < s + (k : ℤ) ∧ s + (k : ℤ) ≤ q.1 ∧ (Hgraph k a b D).Adj p q
        · rw [if_pos (by exact ⟨hcond.2.2.1, hcond.1, hcond.2.1, hadj_comm.mpr hcond.2.2.2⟩),
            if_pos hcond, hsq]
        · rw [if_neg (by intro h; exact hcond ⟨h.2.1, h.2.2.1, h.1, hadj_comm.mp h.2.2.2⟩),
            if_neg hcond]
      have hhalf : ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
        have hcast : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel heven
        push_cast at hcast
        linarith
      rw [hcross2]
      dsimp [K, E_W] at hcross1 ⊢
      rw [hhalf] at hcross1
      nlinarith
    -- `E_W + tailEnergy u (s + k) ≤ tailEnergy u s`, since `W × W` and `[s+k, b]²` are disjoint subsets of `[s, b]²`.
    have hEW_le : E_W + tailEnergy k a b D u (s + (k : ℤ)) ≤ tailEnergy k a b D u s := by
      dsimp only [E_W, tailEnergy]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      by_cases hadj : (Hgraph k a b D).Adj p q
      · by_cases hp : p.1 < s + (k : ℤ) <;> by_cases hq : q.1 < s + (k : ℤ)
        · by_cases hsp : s ≤ p.1 <;> by_cases hsq : s ≤ q.1 <;>
            simp [hadj, hp, hq, hsp, hsq, show ¬ s + (k : ℤ) ≤ p.1 by omega,
              show ¬ s + (k : ℤ) ≤ q.1 by omega]
        · simp only [hadj, hp, hq, show ¬ s + (k : ℤ) ≤ p.1 by omega, false_and, and_false,
            ↓reduceIte, add_zero]
          split_ifs <;> positivity
        · simp only [hadj, hp, hq, show ¬ s + (k : ℤ) ≤ q.1 by omega, false_and, and_false,
            ↓reduceIte, add_zero]
          split_ifs <;> positivity
        · have hsp : s ≤ p.1 := by omega
          have hsq : s ≤ q.1 := by omega
          simp [hadj, hp, hq, hsp, hsq, show s + (k : ℤ) ≤ p.1 by omega,
            show s + (k : ℤ) ≤ q.1 by omega]
      · simp [hadj]
    -- Combine: `B_s ≤ K * E_W ≤ K * (B_s - B_{s+k})`, so `B_{s+k} ≤ (1 - 1/K) * B_s`.
    have hcomb : tailEnergy k a b D u s ≤ K * (tailEnergy k a b D u s - tailEnergy k a b D u (s + (k : ℤ))) :=
      (htail_le.trans hg_bound).trans (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le)
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    have hdiv : tailEnergy k a b D u s / K ≤ tailEnergy k a b D u s - tailEnergy k a b D u (s + (k : ℤ)) :=
      (div_le_iff₀ hK_pos).mpr (by linarith)
    have hrew : (1 - 1 / K) * tailEnergy k a b D u s =
        tailEnergy k a b D u s - tailEnergy k a b D u s / K := by field_simp [hK_ne]
    linarith

private lemma lemma_B_iter {k : ℕ} (hk : 1 ≤ k) {a b : ℤ} (ha : a ≤ -(k : ℤ)) (hb : (k : ℤ) ≤ b)
    (D : Finset ℤ) {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k)
    {u : IccV a b → ℝ}
    (hmin : ∀ g : IccV a b → ℝ,
      g ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      g ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      energy (Hgraph k a b D) u ≤ energy (Hgraph k a b D) g)
    (m : ℕ) :
    tailEnergy k a b D u ((k : ℤ) + 1 + (m : ℤ) * (k : ℤ)) ≤
      (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ m * energy (Hgraph k a b D) u := by
  let θ : ℝ := 1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    have hK : 1 ≤ 1 + (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
      linarith
    rw [sub_nonneg, div_le_one (by linarith)]; exact hK
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
    unfold tailEnergy energy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    by_cases hadj : (Hgraph k a b D).Adj p q
    · by_cases hcond : (k : ℤ) + 1 ≤ p.1 ∧ (k : ℤ) + 1 ≤ q.1
      · simp [hadj, hcond]
      · simp only [hadj, and_true, if_neg hcond, ↓reduceIte]; positivity
    · simp [hadj]
  | succ m ih =>
    have hstep := lemma_B hk ha hb D hx hy hmin (s := (k : ℤ) + 1 + (m : ℤ) * (k : ℤ)) (by
      have : (0 : ℤ) ≤ (m : ℤ) * (k : ℤ) := by positivity
      omega)
    have harg : (k : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) * (k : ℤ) =
        (k : ℤ) + 1 + (m : ℤ) * (k : ℤ) + (k : ℤ) := by push_cast; ring
    rw [harg, pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hθ_nn)

private lemma tailEnergy_mono_s {k : ℕ} {a b : ℤ} {D : Finset ℤ} {u : IccV a b → ℝ}
    {s₁ s₂ : ℤ} (h : s₁ ≤ s₂) :
    tailEnergy k a b D u s₂ ≤ tailEnergy k a b D u s₁ := by
  unfold tailEnergy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
  by_cases h2 : s₂ ≤ p.1 ∧ s₂ ≤ q.1 ∧ (Hgraph k a b D).Adj p q
  · rw [if_pos h2, if_pos ⟨h.trans h2.1, h.trans h2.2.1, h2.2.2⟩]
  · rw [if_neg h2]; split_ifs <;> positivity

private lemma end_window_osc_right {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    (ha : a ≤ -(k : ℤ)) (hb : 2 * (k : ℤ) ≤ b) (D : Finset ℤ)
    {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k)
    {u : IccV a b → ℝ}
    (hmin : ∀ g : IccV a b → ℝ,
      g ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      g ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      energy (Hgraph k a b D) u ≤ energy (Hgraph k a b D) g)
    (hen : energy (Hgraph k a b D) u ≤ 2 * (k : ℝ))
    {p q : IccV a b} (hp : b - (k : ℤ) + 1 ≤ p.1) (hq : b - (k : ℤ) + 1 ≤ q.1) :
    |u p - u q| ≤
      Real.sqrt (2 * (k : ℝ) * (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ ((b - 2 * (k : ℤ)).toNat / k)) := by
  by_cases hpq : p = q
  · subst hpq; rw [sub_self, abs_zero]; exact Real.sqrt_nonneg _
  · let m : ℕ := (b - 2 * (k : ℤ)).toNat / k
    have hsm : (k : ℤ) + 1 + (m : ℤ) * (k : ℤ) ≤ b - (k : ℤ) + 1 := by
      have hmul : m * k ≤ (b - 2 * (k : ℤ)).toNat := Nat.div_mul_le_self _ _
      omega
    have hadj : (Hgraph k a b D).Adj p q := by
      have hpI := mem_Icc.mp p.2
      have hqI := mem_Icc.mp q.2
      refine ⟨hpq, by omega, ?_⟩
      omega
    have hsq_le : (u p - u q) ^ 2 ≤ tailEnergy k a b D u (b - (k : ℤ) + 1) := by
      unfold tailEnergy
      have hterm : ∀ r t : IccV a b,
          0 ≤ (if b - (k : ℤ) + 1 ≤ r.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj r t
            then (u r - u t) ^ 2 else (0 : ℝ)) := fun r t => by split_ifs <;> positivity
      have h1 : (u p - u q) ^ 2 ≤ ∑ t : IccV a b,
          if b - (k : ℤ) + 1 ≤ p.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj p t
          then (u p - u t) ^ 2 else 0 := by
        calc
          (u p - u q) ^ 2 = (if b - (k : ℤ) + 1 ≤ p.1 ∧ b - (k : ℤ) + 1 ≤ q.1 ∧ (Hgraph k a b D).Adj p q
              then (u p - u q) ^ 2 else 0) := by rw [if_pos ⟨hp, hq, hadj⟩]
          _ ≤ _ := Finset.single_le_sum (fun t _ => hterm p t) (mem_univ q)
      have h2 : (u q - u p) ^ 2 ≤ ∑ t : IccV a b,
          if b - (k : ℤ) + 1 ≤ q.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj q t
          then (u q - u t) ^ 2 else 0 := by
        calc
          (u q - u p) ^ 2 = (if b - (k : ℤ) + 1 ≤ q.1 ∧ b - (k : ℤ) + 1 ≤ p.1 ∧ (Hgraph k a b D).Adj q p
              then (u q - u p) ^ 2 else 0) := by rw [if_pos ⟨hq, hp, hadj.symm⟩]
          _ ≤ _ := Finset.single_le_sum (fun t _ => hterm q t) (mem_univ p)
      have hpair : (∑ t : IccV a b,
            if b - (k : ℤ) + 1 ≤ p.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj p t
            then (u p - u t) ^ 2 else 0) +
          (∑ t : IccV a b,
            if b - (k : ℤ) + 1 ≤ q.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj q t
            then (u q - u t) ^ 2 else 0) ≤
          ∑ r : IccV a b, ∑ t : IccV a b,
            if b - (k : ℤ) + 1 ≤ r.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj r t
            then (u r - u t) ^ 2 else 0 := by
        calc
          _ = ∑ r ∈ ({p, q} : Finset (IccV a b)), ∑ t : IccV a b,
                if b - (k : ℤ) + 1 ≤ r.1 ∧ b - (k : ℤ) + 1 ≤ t.1 ∧ (Hgraph k a b D).Adj r t
                then (u r - u t) ^ 2 else 0 := by rw [Finset.sum_pair hpq]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun r _ _ => Finset.sum_nonneg fun t _ => hterm r t)
      have hsym : (u q - u p) ^ 2 = (u p - u q) ^ 2 := by ring
      linarith
    have hθ_nn : 0 ≤ 1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2) := by
      have hK : 1 ≤ 1 + (k : ℝ) * ((k : ℝ) + 1) / 2 := by nlinarith
      rw [sub_nonneg, div_le_one (by linarith)]; exact hK
    have hbound : (u p - u q) ^ 2 ≤
        2 * (k : ℝ) * (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ m := by
      calc
        (u p - u q) ^ 2 ≤ tailEnergy k a b D u (b - (k : ℤ) + 1) := hsq_le
        _ ≤ tailEnergy k a b D u ((k : ℤ) + 1 + (m : ℤ) * (k : ℤ)) := tailEnergy_mono_s hsm
        _ ≤ (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ m * energy (Hgraph k a b D) u :=
              lemma_B_iter (by omega) ha (by omega) D hx hy hmin m
        _ ≤ (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ m * (2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hen (pow_nonneg hθ_nn m)
        _ = 2 * (k : ℝ) * (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ m := by ring
    exact Real.abs_le_sqrt hbound

private lemma end_window_osc_left {k : ℕ} (hk : 2 ≤ k) {b : ℤ}
    (hb : 2 * (k : ℤ) ≤ b) (D : Finset ℤ)
    {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k)
    {u : IccV (-b) b → ℝ}
    (hmin : ∀ g : IccV (-b) b → ℝ,
      g ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      g ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = u ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      energy (Hgraph k (-b) b D) u ≤ energy (Hgraph k (-b) b D) g)
    (hen : energy (Hgraph k (-b) b D) u ≤ 2 * (k : ℝ))
    {p q : IccV (-b) b} (hp : p.1 ≤ -b + (k : ℤ) - 1) (hq : q.1 ≤ -b + (k : ℤ) - 1) :
    |u p - u q| ≤
      Real.sqrt (2 * (k : ℝ) * (1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)) ^ ((b - 2 * (k : ℤ)).toNat / k)) := by
  -- Reflect `r ↦ -r` on `Icc (-b) b`, carrying `D` to `D.image (-·)`.
  let refl : IccV (-b) b ≃ IccV (-b) b :=
    { toFun := fun r => ⟨-r.1, mem_Icc.mpr ⟨by have := (mem_Icc.mp r.2).2; omega,
        by have := (mem_Icc.mp r.2).1; omega⟩⟩
      invFun := fun r => ⟨-r.1, mem_Icc.mpr ⟨by have := (mem_Icc.mp r.2).2; omega,
        by have := (mem_Icc.mp r.2).1; omega⟩⟩
      left_inv := fun r => Subtype.ext (neg_neg r.1)
      right_inv := fun r => Subtype.ext (neg_neg r.1) }
  let D' : Finset ℤ := D.image (-·)
  have hrefl_val : ∀ z : IccV (-b) b, (refl z).1 = -z.1 := fun _ => rfl
  have hAdj_iff : ∀ r t : IccV (-b) b,
      (Hgraph k (-b) b D').Adj r t ↔ (Hgraph k (-b) b D).Adj (refl r) (refl t) := by
    intro r t
    simp only [Hgraph, D', mem_image, hrefl_val]
    constructor
    · rintro ⟨hne, habs, hnot⟩
      refine ⟨refl.injective.ne hne, ?_, ?_⟩
      · have h1 : -r.1 - -t.1 = -(r.1 - t.1) := by ring
        rw [h1, Int.natAbs_neg]; exact habs
      · rintro (⟨hr0, htD⟩ | ⟨ht0, hrD⟩)
        · exact hnot (Or.inl ⟨by omega, ⟨-t.1, htD, neg_neg t.1⟩⟩)
        · exact hnot (Or.inr ⟨by omega, ⟨-r.1, hrD, neg_neg r.1⟩⟩)
    · rintro ⟨hne, habs, hnot⟩
      refine ⟨fun h => hne (congrArg refl h), ?_, ?_⟩
      · have h1 : -r.1 - -t.1 = -(r.1 - t.1) := by ring
        rw [h1, Int.natAbs_neg] at habs; exact habs
      · rintro (⟨hr0, ⟨d, hd, hdt⟩⟩ | ⟨ht0, ⟨d, hd, hdr⟩⟩)
        · exact hnot (Or.inl ⟨by omega, by simpa only [show -t.1 = d by omega] using hd⟩)
        · exact hnot (Or.inr ⟨by omega, by simpa only [show -r.1 = d by omega] using hd⟩)
  have hen_refl : ∀ f : IccV (-b) b → ℝ,
      energy (Hgraph k (-b) b D') (f ∘ refl) = energy (Hgraph k (-b) b D) f := by
    intro f
    unfold energy
    congr 1
    refine (Fintype.sum_equiv refl _ _ fun r => ?_)
    refine (Fintype.sum_equiv refl _ _ fun t => ?_)
    simp only [Function.comp_apply, hAdj_iff r t]
  have hmin' : ∀ g : IccV (-b) b → ℝ,
      g ⟨-x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = (u ∘ refl) ⟨-x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      g ⟨-y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ = (u ∘ refl) ⟨-y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ →
      energy (Hgraph k (-b) b D') (u ∘ refl) ≤ energy (Hgraph k (-b) b D') g := by
    intro g hgx hgy
    have hcomp : (g ∘ refl) ∘ refl = g := by ext r; simp [refl]
    have hg_eq : energy (Hgraph k (-b) b D') g = energy (Hgraph k (-b) b D) (g ∘ refl) := by
      rw [← hen_refl (g ∘ refl), hcomp]
    rw [hen_refl u, hg_eq]
    refine hmin (g ∘ refl) ?_ ?_
    · simpa [refl] using hgx
    · simpa [refl] using hgy
  have hosc := end_window_osc_right hk (by omega) hb D' (x := -x) (y := -y)
    (by simpa using hx) (by simpa using hy) hmin' (by rwa [hen_refl])
    (p := refl p) (q := refl q) (by dsimp [refl]; omega) (by dsimp [refl]; omega)
  simpa [refl] using hosc

private lemma cycle_arc_energy {n k L : ℕ} {bZ hiZ : ℤ}
    (hhi : hiZ = bZ + (L : ℤ)) (hshort : L < n - k)
    (GZ : SimpleGraph (IccV (-bZ) hiZ)) (fZ : IccV (-bZ) hiZ → ℝ)
    (hGZ_dist : ∀ p q : IccV (-bZ) hiZ, GZ.Adj p q →
        p ≠ q ∧ (Int.natAbs (p.1 - q.1) ≤ k ∨ Int.natAbs (p.1 - q.1) ≥ n - k))
    (hterm2 : ∀ p q : IccV (-bZ) hiZ,
    bZ < p.1 → bZ < q.1 → GZ.Adj p q →
    (fZ p - fZ q) ^ 2 ≤ ((k : ℝ) / ((L : ℝ) + 1)) ^ 2)
    : (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
  if bZ < p.1 ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) ≤
2 * ((k : ℝ) ^ 3 / ((L : ℝ) + 1)) := by
  -- Count ordered adjacent pairs in `(bZ, hiZ]`: at most `L * (2 * k)`.
  have hcount2 : ∀ p : IccV (-bZ) hiZ, bZ < p.1 →
      ((univ : Finset (IccV (-bZ) hiZ)).filter (fun q => bZ < q.1 ∧ GZ.Adj p q)).card ≤ 2 * k := by
    intro p hp
    let S : Finset ℤ := univ.image (fun j : Fin (2 * k) => p.1 + offsetFn k j)
    have hsub : ((univ : Finset (IccV (-bZ) hiZ)).filter (fun q => bZ < q.1 ∧ GZ.Adj p q)).image
        Subtype.val ⊆ S := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      obtain ⟨hqb, hadj⟩ := (mem_filter.mp hq).2
      obtain ⟨hne, hdist⟩ := hGZ_dist p q hadj
      have hpI := mem_Icc.mp p.2
      have hqI := mem_Icc.mp q.2
      have habs : Int.natAbs (q.1 - p.1) ≤ k := by
        rcases hdist with h | h
        · rw [← Int.natAbs_neg]; simpa using h
        · exfalso; omega
      obtain ⟨j, hj⟩ := (mem_range_offsetFn k (q.1 - p.1)).mp
        ⟨fun h => hne (Subtype.ext (by omega)), habs⟩
      exact mem_image.mpr ⟨j, mem_univ j, by omega⟩
    calc
      _ = (((univ : Finset (IccV (-bZ) hiZ)).filter _).image Subtype.val).card :=
            (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ S.card := card_le_card hsub
      _ ≤ (univ : Finset (Fin (2 * k))).card := card_image_le
      _ = 2 * k := by simp
  have hcard_arc : ((univ : Finset (IccV (-bZ) hiZ)).filter (fun p => bZ < p.1)).card ≤ L := by
    have hsub : ((univ : Finset (IccV (-bZ) hiZ)).filter (fun p => bZ < p.1)).image Subtype.val ⊆
        Finset.Icc (bZ + 1) hiZ := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨by have := (mem_filter.mp hp).2; omega, (mem_Icc.mp p.2).2⟩
    calc
      _ = (((univ : Finset (IccV (-bZ) hiZ)).filter _).image Subtype.val).card :=
            (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (Finset.Icc (bZ + 1) hiZ).card := card_le_card hsub
      _ = L := by rw [Int.card_Icc]; omega
  calc
    (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
        if bZ < p.1 ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0)
        = ∑ p ∈ univ.filter (fun p : IccV (-bZ) hiZ => bZ < p.1),
            ∑ q ∈ univ.filter (fun q : IccV (-bZ) hiZ => bZ < q.1 ∧ GZ.Adj p q),
              (fZ p - fZ q) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : bZ < p.1
      · rw [if_pos hp, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => by simp [hp]
      · rw [if_neg hp]; simp [hp]
    _ ≤ ∑ p ∈ univ.filter (fun p : IccV (-bZ) hiZ => bZ < p.1),
          ((2 * k : ℕ) : ℝ) * ((k : ℝ) / ((L : ℝ) + 1)) ^ 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' : bZ < p.1 := (mem_filter.mp hp).2
      calc
        _ ≤ ∑ _q ∈ univ.filter (fun q : IccV (-bZ) hiZ => bZ < q.1 ∧ GZ.Adj p q),
              ((k : ℝ) / ((L : ℝ) + 1)) ^ 2 :=
          Finset.sum_le_sum fun q hq => hterm2 p q hp' (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
        _ = ((univ.filter (fun q : IccV (-bZ) hiZ => bZ < q.1 ∧ GZ.Adj p q)).card : ℝ) *
              ((k : ℝ) / ((L : ℝ) + 1)) ^ 2 := by simp
        _ ≤ ((2 * k : ℕ) : ℝ) * ((k : ℝ) / ((L : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcount2 p hp') (by positivity)
    _ = (((univ : Finset (IccV (-bZ) hiZ)).filter (fun p => bZ < p.1)).card : ℝ) *
          (((2 * k : ℕ) : ℝ) * ((k : ℝ) / ((L : ℝ) + 1)) ^ 2) := by simp
    _ ≤ (L : ℝ) * (((2 * k : ℕ) : ℝ) * ((k : ℝ) / ((L : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_arc) (by positivity)
    _ ≤ 2 * ((k : ℝ) ^ 3 / ((L : ℝ) + 1)) := by
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hfrac : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := (div_le_one hL1).mpr (by linarith)
      push_cast
      have hrew : (L : ℝ) * (2 * (k : ℝ) * ((k : ℝ) / ((L : ℝ) + 1)) ^ 2) =
          ((L : ℝ) / ((L : ℝ) + 1)) * (2 * ((k : ℝ) ^ 3 / ((L : ℝ) + 1))) := by
        field_simp
      rw [hrew]
      exact mul_le_of_le_one_left (by positivity) hfrac

private lemma cycle_junction_count {n k : ℕ} {bZ hiZ : ℤ}
    (hspan : hiZ + bZ = (n : ℤ) - 1) (hwidth : 2 * (k : ℤ) ≤ bZ)
    (GZ : SimpleGraph (IccV (-bZ) hiZ))
    (hGZ_dist : ∀ p q : IccV (-bZ) hiZ, GZ.Adj p q →
        p ≠ q ∧ (Int.natAbs (p.1 - q.1) ≤ k ∨ Int.natAbs (p.1 - q.1) ≥ n - k))
    : (((univ : Finset (IccV (-bZ) hiZ)).product univ).filter
      (fun pq => pq.1.1 ≤ bZ ∧ bZ < pq.2.1 ∧ GZ.Adj pq.1 pq.2)).card ≤ k * (k+1) := by
  let Jset := ((univ : Finset (IccV (-bZ) hiZ)).product (univ : Finset (IccV (-bZ) hiZ))).filter
    (fun pq => pq.1.1 ≤ bZ ∧ bZ < pq.2.1 ∧ GZ.Adj pq.1 pq.2)
  change Jset.card ≤ _
  let S_tri := (Finset.range k).sigma fun d => Finset.range (d + 1)
  have hStri_card : S_tri.card = k * (k + 1) / 2 := by
    rw [Finset.card_sigma]
    have hsum := Finset.sum_range_id (k+1)
    rw [Finset.sum_range_succ'] at hsum
    simpa [Nat.mul_comm] using hsum

  let T := ({false, true} : Finset Bool) ×ˢ S_tri
  let φ : IccV (-bZ) hiZ × IccV (-bZ) hiZ → Bool × (Σ _ : ℕ, ℕ) := fun pq =>
    if pq.2.1 - pq.1.1 ≤ (k : ℤ) then
      (false, ⟨(pq.1.1 - (bZ - (k : ℤ) + 1)).toNat, (pq.2.1 - (bZ + 1)).toNat⟩)
    else
      (true, ⟨(((-bZ + (k : ℤ) - 1) - pq.1.1)).toNat, (hiZ - pq.2.1).toNat⟩)
  have hmaps : ∀ pq ∈ Jset, φ pq ∈ T := by
    intro pq hpq
    obtain ⟨hp, hq, hadj⟩ := (mem_filter.mp hpq).2
    obtain ⟨_, hdist⟩ := hGZ_dist pq.1 pq.2 hadj
    have hpI := mem_Icc.mp pq.1.2
    have hqI := mem_Icc.mp pq.2.2
    dsimp only [φ, T, S_tri]
    split_ifs with hnear
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, true_or,
        Finset.mem_sigma, Finset.mem_range, true_and]
      omega
    · have hwrap : Int.natAbs (pq.1.1 - pq.2.1) ≥ n - k := by
        rcases hdist with h | h
        · omega
        · exact h
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, or_true,
        Finset.mem_sigma, Finset.mem_range, true_and]
      omega
  have hinj : Set.InjOn φ Jset := by
    intro pq₁ hpq₁ pq₂ hpq₂ hEq
    obtain ⟨hp1, hq1, hadj1⟩ := (mem_filter.mp hpq₁).2
    obtain ⟨hp2, hq2, hadj2⟩ := (mem_filter.mp hpq₂).2
    obtain ⟨_, hdist1⟩ := hGZ_dist pq₁.1 pq₁.2 hadj1
    obtain ⟨_, hdist2⟩ := hGZ_dist pq₂.1 pq₂.2 hadj2
    have hp1I := mem_Icc.mp pq₁.1.2
    have hq1I := mem_Icc.mp pq₁.2.2
    have hp2I := mem_Icc.mp pq₂.1.2
    have hq2I := mem_Icc.mp pq₂.2.2
    dsimp only [φ] at hEq
    split_ifs at hEq with h1 h2
    · have hf := congrArg (fun z : Bool × (Σ _ : ℕ, ℕ) => z.2.1) hEq
      have hs := congrArg Prod.snd hEq
      have hs' := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      dsimp only at hf hs'
      exact Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega))
    · exact Bool.noConfusion (congrArg Prod.fst hEq)
    · exact Bool.noConfusion (congrArg Prod.fst hEq)
    · have hwrap1 : Int.natAbs (pq₁.1.1 - pq₁.2.1) ≥ n - k := by
        rcases hdist1 with h | h
        · omega
        · exact h
      have hwrap2 : Int.natAbs (pq₂.1.1 - pq₂.2.1) ≥ n - k := by
        rcases hdist2 with h | h
        · omega
        · exact h
      have hf := congrArg (fun z : Bool × (Σ _ : ℕ, ℕ) => z.2.1) hEq
      have hs := congrArg Prod.snd hEq
      have hs' := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      dsimp only at hf hs'
      exact Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega))
  have hTcard : T.card = k * (k + 1) := by
    dsimp only [T]
    rw [Finset.card_product, Finset.card_pair (by decide), hStri_card]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  calc
    Jset.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = k * (k + 1) := hTcard

private lemma cycle_junction_energy {n k L : ℕ} {bZ hiZ : ℤ}
    (hhi : hiZ = bZ + (L : ℤ)) (hspan : hiZ + bZ = (n : ℤ) - 1)
    (hwidth : 2 * (k : ℤ) ≤ bZ) (GZ : SimpleGraph (IccV (-bZ) hiZ))
    (hGZ_dist : ∀ p q : IccV (-bZ) hiZ, GZ.Adj p q →
        p ≠ q ∧ (Int.natAbs (p.1 - q.1) ≤ k ∨ Int.natAbs (p.1 - q.1) ≥ n - k))
    (u : IccV (-bZ) bZ → ℝ) (ub umb ω : ℝ)
    (hosc_r : ∀ p : IccV (-bZ) bZ, bZ - (k : ℤ) + 1 ≤ p.1 → |u p - ub| ≤ ω)
    (hosc_l : ∀ p : IccV (-bZ) bZ, p.1 ≤ -bZ + (k : ℤ) - 1 → |u p - umb| ≤ ω)
    (hub_diff : |umb - ub| ≤ 1)
    :
    let fZ : IccV (-bZ) hiZ → ℝ := fun p =>
      if h : p.1 ≤ bZ then u ⟨p.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2).1, h⟩⟩
      else ub + ((p.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)
    (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
  if p.1 ≤ bZ ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) ≤
(k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 := by
  intro fZ
  let Jset := ((univ : Finset (IccV (-bZ) hiZ)).product (univ : Finset (IccV (-bZ) hiZ))).filter
    (fun pq => pq.1.1 ≤ bZ ∧ bZ < pq.2.1 ∧ GZ.Adj pq.1 pq.2)
  -- Every pair in `Jset` is either at the right junction (`q - p ≤ k`) or left junction (`q - p ≥ n - k`).
  have hterm3 : ∀ pq ∈ Jset, (fZ pq.1 - fZ pq.2) ^ 2 ≤ ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 := by
    intro pq hpq
    obtain ⟨hp, hq, hadj⟩ := (mem_filter.mp hpq).2
    obtain ⟨_, hdist⟩ := hGZ_dist pq.1 pq.2 hadj
    have hpI := mem_Icc.mp pq.1.2
    have hqI := mem_Icc.mp pq.2.2
    have hpH : pq.1.1 ∈ Finset.Icc (-bZ) bZ := mem_Icc.mpr ⟨hpI.1, hp⟩
    have habs_f : |fZ pq.1 - fZ pq.2| ≤ (k : ℝ) / ((L : ℝ) + 1) + ω := by
      rcases hdist with hnear | hwrap
      · -- Right junction: `bZ - k + 1 ≤ pq.1.1 ≤ bZ` and `bZ + 1 ≤ pq.2.1 ≤ bZ + k`.
        have hp_win : bZ - (k : ℤ) + 1 ≤ pq.1.1 := by omega
        have hq_dist : pq.2.1 - bZ ≤ (k : ℤ) := by omega
        have hfp : fZ pq.1 = u ⟨pq.1.1, hpH⟩ := by simp [fZ, hp]
        have hfq : fZ pq.2 = ub + ((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub) := by
          simp only [fZ, dif_neg (show ¬ pq.2.1 ≤ bZ by omega)]
        have htri : |fZ pq.1 - fZ pq.2| ≤ |u ⟨pq.1.1, hpH⟩ - ub| +
            |((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)| := by
          rw [hfp, hfq]
          have : u ⟨pq.1.1, hpH⟩ - (ub + ((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)) =
              (u ⟨pq.1.1, hpH⟩ - ub) - ((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub) := by ring
          rw [this]; simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (u ⟨pq.1.1, hpH⟩ - ub) (-(((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub))))
        have h1 := hosc_r ⟨pq.1.1, hpH⟩ hp_win
        have h2 : |((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)| ≤ (k : ℝ) / ((L : ℝ) + 1) := by
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 1),
            abs_of_nonneg (show (0 : ℝ) ≤ ((pq.2.1 - bZ : ℤ) : ℝ) by exact_mod_cast (by omega : (0 : ℤ) ≤ pq.2.1 - bZ))]
          have hnum : ((pq.2.1 - bZ : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_dist
          have hdiv : ((pq.2.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) ≤ (k : ℝ) / ((L : ℝ) + 1) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          have hnn : (0 : ℝ) ≤ ((pq.2.1 - bZ : ℤ) : ℝ) := by
            exact_mod_cast (show (0 : ℤ) ≤ pq.2.1 - bZ by omega)
          exact (mul_le_of_le_one_right (div_nonneg hnn (by positivity)) hub_diff).trans hdiv
        linarith
      · -- Left junction: `-bZ ≤ pq.1.1 ≤ -bZ + k - 1` and `hiZ - k + 1 ≤ pq.2.1 ≤ hiZ`.
        have hp_win : pq.1.1 ≤ -bZ + (k : ℤ) - 1 := by omega
        have hq_dist : (L : ℤ) + 1 - (pq.2.1 - bZ) ≤ (k : ℤ) := by omega
        have hfp : fZ pq.1 = u ⟨pq.1.1, hpH⟩ := by simp [fZ, hp]
        have hfq : fZ pq.2 = umb - (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub) := by
          simp only [fZ, dif_neg (show ¬ pq.2.1 ≤ bZ by omega)]
          push_cast
          have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hL1]; ring
        have htri : |fZ pq.1 - fZ pq.2| ≤ |u ⟨pq.1.1, hpH⟩ - umb| +
            |(((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)| := by
          rw [hfp, hfq]
          have : u ⟨pq.1.1, hpH⟩ - (umb - (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)) =
              (u ⟨pq.1.1, hpH⟩ - umb) + (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub) := by ring
          rw [this]; exact abs_add_le _ _
        have h1 := hosc_l ⟨pq.1.1, hpH⟩ hp_win
        have h2 : |(((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)| ≤
            (k : ℝ) / ((L : ℝ) + 1) := by
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 1),
            abs_of_nonneg (show (0 : ℝ) ≤ (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) by exact_mod_cast (by omega : (0 : ℤ) ≤ (L : ℤ) + 1 - (pq.2.1 - bZ)))]
          have hnum : (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_dist
          have hdiv : (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) / ((L : ℝ) + 1) ≤ (k : ℝ) / ((L : ℝ) + 1) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          have hnn : (0 : ℝ) ≤ (((L : ℤ) + 1 - (pq.2.1 - bZ) : ℤ) : ℝ) := by
            exact_mod_cast (show (0 : ℤ) ≤ (L : ℤ) + 1 - (pq.2.1 - bZ) by omega)
          exact (mul_le_of_le_one_right (div_nonneg hnn (by positivity)) hub_diff).trans hdiv
        linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_f 2
  -- Cardinality of `Jset` is at most `2 * (k * (k + 1) / 2) = k * (k + 1)`.
  have hcard3 : Jset.card ≤ k * (k + 1) := by
    exact cycle_junction_count hspan hwidth GZ hGZ_dist

  rw [← Finset.sum_product', ← Finset.sum_filter]
  calc
    _ ≤ ∑ _pq ∈ Jset, ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 :=
          Finset.sum_le_sum fun pq hpq => hterm3 pq hpq
    _ = (Jset.card : ℝ) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 := by simp
    _ ≤ ((k * (k + 1) : ℕ) : ℝ) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard3) (by positivity)
    _ = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 := by push_cast; rfl

/-- Lemma C: convergence of cycle-power resistance `reff (Dcycle k n D) x y` to `Rstar k D x y`. -/
theorem lemma_C {k : ℕ} (hk : 2 ≤ k) {D : Finset ℤ}
    (hD : ∀ d ∈ D, d ≠ 0 ∧ Int.natAbs d ≤ k)
    (hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ D)
    {x y : ℤ} (hx : Int.natAbs x ≤ k) (hy : Int.natAbs y ≤ k) (hxy : x ≠ y) :
    Tendsto (fun n : ℕ =>
      if hn : 0 < n then reff (Dcycle k n hn D) (modFin n hn x) (modFin n hn y) else 0)
      atTop (𝓝 (Rstar k D x y)) := by
  have hRstar_pos : 0 < Rstar k D x y :=
    lt_of_lt_of_le (by positivity) (Rstar_ge_inv_two_k hk hsurv hx hy hxy)
  -- Show `∀ ε > 0, ∀ᶠ n, |f n - Rstar| ≤ ε`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Upper bound via embedding `Hgraph k a (a + n - 1) D ↪ Dcycle k n D`.
  obtain ⟨m, hmk, hm_bound⟩ := lemma_A hk hsurv hx hy hxy (ε / 2) (by linarith)
  -- Step 2: Lower bound via the linear-interpolation test function on `C_n^k`.
  let θ : ℝ := 1 - 1 / (1 + (k : ℝ) * ((k : ℝ) + 1) / 2)
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    have hK : 1 ≤ 1 + (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
      linarith
    rw [sub_nonneg, div_le_one (by linarith)]; exact hK
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]
    have hK : 0 < 1 + (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
    linarith [div_pos one_pos hK]
  let errFn : ℕ → ℝ := fun n =>
    let b : ℕ := n / 4
    let L : ℕ := n - 2 * b - 1
    let ω : ℝ := Real.sqrt (2 * (k : ℝ) * θ ^ ((b - 2 * k) / k))
    (k : ℝ) ^ 3 / ((L : ℝ) + 1) +
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2
  have herr_tendsto : Tendsto errFn atTop (𝓝 0) := by
    have hL_top : Tendsto (fun n : ℕ => ((n - 2 * (n / 4) - 1 : ℕ) : ℝ) + 1) atTop atTop := by
      refine tendsto_atTop_mono (f := fun n : ℕ => ((n / 3 : ℕ) : ℝ)) ?_ ?_
      · intro n; exact_mod_cast (by omega : n / 3 ≤ n - 2 * (n / 4) - 1 + 1)
      · rw [tendsto_atTop_atTop]
        intro M
        refine ⟨3 * (Nat.ceil (max M 0) + 1), fun n hn => ?_⟩
        have h1 : Nat.ceil (max M 0) ≤ n / 3 := by omega
        calc
          M ≤ max M 0 := le_max_left _ _
          _ ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
          _ ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast h1
    have hinvL : Tendsto (fun n : ℕ => (1 : ℝ) / (((n - 2 * (n / 4) - 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL_top
    have hpow_idx : Tendsto (fun n : ℕ => (n / 4 - 2 * k) / k) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨4 * (k * M + 2 * k), fun n hn => ?_⟩
      have h1 : k * M ≤ n / 4 - 2 * k := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
    have hθ_pow : Tendsto (fun n : ℕ => θ ^ ((n / 4 - 2 * k) / k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt1).comp hpow_idx
    have hω_tendsto : Tendsto (fun n : ℕ =>
        Real.sqrt (2 * (k : ℝ) * θ ^ ((n / 4 - 2 * k) / k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (k : ℝ) * θ ^ ((n / 4 - 2 * k) / k)) atTop (𝓝 0) := by
        simpa using hθ_pow.const_mul (2 * (k : ℝ))
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    have hterm1 : Tendsto (fun n : ℕ =>
        (k : ℝ) ^ 3 / (((n - 2 * (n / 4) - 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using hinvL.const_mul ((k : ℝ) ^ 3)
    have hterm2 : Tendsto (fun n : ℕ =>
        (k : ℝ) * ((k : ℝ) + 1) *
          ((k : ℝ) / (((n - 2 * (n / 4) - 1 : ℕ) : ℝ) + 1) +
            Real.sqrt (2 * (k : ℝ) * θ ^ ((n / 4 - 2 * k) / k))) ^ 2) atTop (𝓝 0) := by
      have hkL : Tendsto (fun n : ℕ =>
          (k : ℝ) / (((n - 2 * (n / 4) - 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, one_mul, mul_zero] using hinvL.const_mul (k : ℝ)
      have hsum := hkL.add hω_tendsto
      have hsq := hsum.pow 2
      simpa using hsq.const_mul ((k : ℝ) * ((k : ℝ) + 1))
    simpa [errFn] using hterm1.add hterm2
  -- Choose `δ > 0` so that `(Rstar⁻¹ + δ)⁻¹ ≥ Rstar - ε / 2`.
  let δ : ℝ := (ε / 2) / (Rstar k D x y * (Rstar k D x y + ε / 2))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N_err, hN_err⟩ := (Metric.tendsto_atTop.mp herr_tendsto) δ hδ_pos
  refine ⟨max (max (2 * m + 2) (8 * k + 8)) N_err, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn2k : 2 * k + 1 ≤ n := by omega
  rw [dif_pos hn0, Real.dist_eq, abs_lt]
  -- Upper bound: `reff Dcycle ≤ Rstar + ε / 2 < Rstar + ε`.
  have hupper : reff (Dcycle k n hn0 D) (modFin n hn0 x) (modFin n hn0 y) ≤ Rstar k D x y + ε / 2 := by
    let a : ℤ := -((n - 1 : ℕ) / 2 : ℤ)
    let b : ℤ := a + (n : ℤ) - 1
    have ha_le : a ≤ -(m : ℤ) := by dsimp [a]; omega
    have hb_ge : (m : ℤ) ≤ b := by dsimp [a, b]; omega
    let φ : IccV a b ↪ Fin n :=
      ⟨fun p => modFin n hn0 p.1, modFin_inj_on_Icc n hn0 a b (by dsimp [b]; omega)⟩
    have hmono : reff (Dcycle k n hn0 D) (modFin n hn0 x) (modFin n hn0 y) ≤
        reff (Hgraph k a b D)
          ⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ :=
      rayleigh_mono (Hgraph_connected hk (by omega) (by omega) hsurv)
        (Dcycle_connected hk hn2k hD hsurv)
        φ (Hgraph_to_Dcycle_hom k n hn2k a b (by omega) (by omega) (by dsimp [b]; omega) D hD)
        (x := (⟨x, mem_Icc.mpr ⟨by omega, by omega⟩⟩ : IccV a b))
        (y := (⟨y, mem_Icc.mpr ⟨by omega, by omega⟩⟩ : IccV a b))
        (fun h => hxy (congrArg Subtype.val h))
    have hA := (abs_le.mp (hm_bound a b ha_le hb_ge)).2
    linarith
  -- Lower bound: `Rstar - ε < reff Dcycle`.
  have hlower : Rstar k D x y - ε < reff (Dcycle k n hn0 D) (modFin n hn0 x) (modFin n hn0 y) := by
    let b : ℕ := n / 4
    let bZ : ℤ := (b : ℤ)
    let L : ℕ := n - 2 * b - 1
    have hb_ge : 2 * k ≤ b := by dsimp [b]; omega
    have hL_ge : 2 * k ≤ L := by dsimp [b, L]; omega
    have hHconn : (Hgraph k (-bZ) bZ D).Connected :=
      Hgraph_connected hk (by dsimp [bZ]; omega) (by dsimp [bZ]; omega) hsurv
    have hxH : x ∈ Finset.Icc (-bZ) bZ := mem_Icc.mpr ⟨by dsimp [bZ]; omega, by dsimp [bZ]; omega⟩
    have hyH : y ∈ Finset.Icc (-bZ) bZ := mem_Icc.mpr ⟨by dsimp [bZ]; omega, by dsimp [bZ]; omega⟩
    obtain ⟨u, hux, huy, hub, hu_en⟩ := exists_voltage hHconn
      (x := (⟨x, hxH⟩ : IccV (-bZ) bZ)) (y := (⟨y, hyH⟩ : IccV (-bZ) bZ))
      (fun h => hxy (congrArg Subtype.val h))
    -- Energy of `u` is at most `2 * k`.
    have hu_en_le_2k : energy (Hgraph k (-bZ) bZ D) u ≤ 2 * (k : ℝ) := by
      rw [hu_en]
      have hge := Rstar_ge_inv_two_k hk hsurv hx hy hxy
      have hle := Rstar_le_Hgraph hk hsurv (a := -bZ) (b := bZ)
        (by dsimp [bZ]; omega) (by dsimp [bZ]; omega) hx hy hxy
      have hRpos := reff_pos hHconn (x := (⟨x, hxH⟩ : IccV (-bZ) bZ))
        (y := (⟨y, hyH⟩ : IccV (-bZ) bZ)) (fun h => hxy (congrArg Subtype.val h))
      have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
      have hinv : (reff (Hgraph k (-bZ) bZ D) ⟨x, hxH⟩ ⟨y, hyH⟩)⁻¹ ≤ ((2 * k : ℕ) : ℝ) :=
        (inv_le_comm₀ hRpos h2k_pos).mpr (hge.trans hle)
      push_cast at hinv
      exact hinv
    have hu_min : ∀ g : IccV (-bZ) bZ → ℝ,
        g ⟨x, hxH⟩ = u ⟨x, hxH⟩ → g ⟨y, hyH⟩ = u ⟨y, hyH⟩ →
        energy (Hgraph k (-bZ) bZ D) u ≤ energy (Hgraph k (-bZ) bZ D) g := by
      intro g hgx hgy
      rw [hu_en]
      exact dirichlet_le hHconn (fun h => hxy (congrArg Subtype.val h))
        (hgx.trans hux) (hgy.trans huy)
    -- Index `Fin n` bijectively by `Icc (-bZ) (bZ + L)` via `modFin n hn0`.
    let hiZ : ℤ := bZ + (L : ℤ)
    have hspan : hiZ - (-bZ) = (n : ℤ) - 1 := by dsimp [hiZ, bZ, b, L]; omega
    let eIcc : IccV (-bZ) hiZ ≃ Fin n :=
      Equiv.ofBijective (fun p => modFin n hn0 p.1)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨modFin_inj_on_Icc n hn0 (-bZ) hiZ (by omega),
           by rw [Fintype.card_coe, Int.card_Icc, Fintype.card_fin]; omega⟩)
    let ub : ℝ := u ⟨bZ, mem_Icc.mpr ⟨by dsimp [bZ]; omega, le_rfl⟩⟩
    let umb : ℝ := u ⟨-bZ, mem_Icc.mpr ⟨le_rfl, by dsimp [bZ]; omega⟩⟩
    let fZ : IccV (-bZ) hiZ → ℝ := fun p =>
      if h : p.1 ≤ bZ then u ⟨p.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2).1, h⟩⟩
      else ub + ((p.1 - bZ : ℤ) : ℝ) / ((L : ℝ) + 1) * (umb - ub)
    let f : Fin n → ℝ := fun v => fZ (eIcc.symm v)
    have hf_eq : ∀ p : IccV (-bZ) hiZ, f (modFin n hn0 p.1) = fZ p := by
      intro p
      change fZ (eIcc.symm (eIcc p)) = fZ p
      rw [eIcc.symm_apply_apply]
    have hfx : f (modFin n hn0 x) = 1 := by
      have hx' : x ∈ Finset.Icc (-bZ) hiZ := mem_Icc.mpr ⟨by dsimp [bZ]; omega, by dsimp [hiZ, bZ]; omega⟩
      rw [hf_eq ⟨x, hx'⟩]
      simp [fZ, show x ≤ bZ by dsimp [bZ]; omega, hux]
    have hfy : f (modFin n hn0 y) = 0 := by
      have hy' : y ∈ Finset.Icc (-bZ) hiZ := mem_Icc.mpr ⟨by dsimp [bZ]; omega, by dsimp [hiZ, bZ]; omega⟩
      rw [hf_eq ⟨y, hy'⟩]
      simp [fZ, show y ≤ bZ by dsimp [bZ]; omega, huy]
    have hDconn := Dcycle_connected hk hn2k hD hsurv
    have hxy_mod : modFin n hn0 x ≠ modFin n hn0 y :=
      (modFin_inj_on_Icc n hn0 (-bZ) hiZ (by omega)).ne
        (a₁ := (⟨x, mem_Icc.mpr ⟨by dsimp [bZ]; omega, by dsimp [hiZ, bZ]; omega⟩⟩ : IccV (-bZ) hiZ))
        (a₂ := (⟨y, mem_Icc.mpr ⟨by dsimp [bZ]; omega, by dsimp [hiZ, bZ]; omega⟩⟩ : IccV (-bZ) hiZ))
        (fun h => hxy (congrArg Subtype.val h))
    have hdir := dirichlet_le hDconn hxy_mod hfx hfy
    -- Bound `energy (Dcycle k n hn0 D) f ≤ energy H u + errFn n`.
    let ω : ℝ := Real.sqrt (2 * (k : ℝ) * θ ^ ((b - 2 * k) / k))
    have hω_nn : 0 ≤ ω := Real.sqrt_nonneg _
    have hosc_r : ∀ p : IccV (-bZ) bZ, bZ - (k : ℤ) + 1 ≤ p.1 → |u p - ub| ≤ ω := by
      intro p hp
      have h := end_window_osc_right hk (by dsimp [bZ]; omega) (by dsimp [bZ]; omega) D hx hy
        hu_min hu_en_le_2k hp (q := ⟨bZ, mem_Icc.mpr ⟨by dsimp [bZ]; omega, le_rfl⟩⟩) (by dsimp [bZ]; omega)
      have htoNat : (bZ - 2 * (k : ℤ)).toNat = b - 2 * k := by dsimp [bZ]; omega
      simpa [ω, θ, htoNat, ub] using h
    have hosc_l : ∀ p : IccV (-bZ) bZ, p.1 ≤ -bZ + (k : ℤ) - 1 → |u p - umb| ≤ ω := by
      intro p hp
      have h := end_window_osc_left hk (by dsimp [bZ]; omega) D hx hy hu_min hu_en_le_2k
        hp (q := ⟨-bZ, mem_Icc.mpr ⟨le_rfl, by dsimp [bZ]; omega⟩⟩) (by dsimp [bZ]; omega)
      have htoNat : (bZ - 2 * (k : ℤ)).toNat = b - 2 * k := by dsimp [bZ]; omega
      simpa [ω, θ, htoNat, umb] using h
    have hub_diff : |umb - ub| ≤ 1 := by
      have h1 := hub ⟨bZ, mem_Icc.mpr ⟨by dsimp [bZ]; omega, le_rfl⟩⟩
      have h2 := hub ⟨-bZ, mem_Icc.mpr ⟨le_rfl, by dsimp [bZ]; omega⟩⟩
      rw [abs_le]; constructor <;> linarith
    -- Rewrite `energy (Dcycle ...) f` as a sum over `IccV (-bZ) hiZ × IccV (-bZ) hiZ`.
    let GZ : SimpleGraph (IccV (-bZ) hiZ) :=
      { Adj := fun p q => (Dcycle k n hn0 D).Adj (eIcc p) (eIcc q)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => (Dcycle k n hn0 D).loopless.irrefl _ h⟩ }
    have hen_eq_GZ : energy (Dcycle k n hn0 D) f = energy GZ fZ := by
      unfold energy
      congr 1
      refine (Fintype.sum_equiv eIcc.symm _ _ fun v => ?_)
      refine (Fintype.sum_equiv eIcc.symm _ _ fun w => ?_)
      simp [GZ, f]
    -- Characterize adjacency in `GZ` (mod `n` distance `≤ k`).
    have hGZ_dist : ∀ p q : IccV (-bZ) hiZ, GZ.Adj p q →
        p ≠ q ∧ (Int.natAbs (p.1 - q.1) ≤ k ∨ Int.natAbs (p.1 - q.1) ≥ n - k) := by
      intro p q hadj
      have hne : p ≠ q := fun h => hadj.ne h
      have hcyc : (power (cycleGraph n) k).Adj (modFin n hn0 p.1) (modFin n hn0 q.1) := hadj.1
      rw [power_cycleGraph_adj n k (by omega)] at hcyc
      have h1 := modFin_sub_val n hn0 p.1 q.1
      have h2 := modFin_sub_val n hn0 q.1 p.1
      have hpI := mem_Icc.mp p.2
      have hqI := mem_Icc.mp q.2
      refine ⟨hne, ?_⟩
      rcases le_total ((modFin n hn0 p.1 - modFin n hn0 q.1).val)
          ((modFin n hn0 q.1 - modFin n hn0 p.1).val) with hle | hle
      · have hval : (modFin n hn0 p.1 - modFin n hn0 q.1).val ≤ k := by omega
        by_cases hpq : q.1 ≤ p.1
        · have hmod : (p.1 - q.1) % (n : ℤ) = p.1 - q.1 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod] at h1; left; omega
        · have hmod : (p.1 - q.1) % (n : ℤ) = p.1 - q.1 + (n : ℤ) := by
            rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod] at h1; right; omega
      · have hval : (modFin n hn0 q.1 - modFin n hn0 p.1).val ≤ k := by omega
        by_cases hpq : p.1 ≤ q.1
        · have hmod : (q.1 - p.1) % (n : ℤ) = q.1 - p.1 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod] at h2; left; omega
        · have hmod : (q.1 - p.1) % (n : ℤ) = q.1 - p.1 + (n : ℤ) := by
            rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod] at h2; right; omega
    -- Inside `[-bZ, bZ]`, `GZ.Adj p q ↔ (Hgraph k (-bZ) bZ D).Adj p q`.
    have hGZ_inside : ∀ p q : IccV (-bZ) hiZ,
        (hp : p.1 ≤ bZ) → (hq : q.1 ≤ bZ) →
        (GZ.Adj p q ↔ (Hgraph k (-bZ) bZ D).Adj
          ⟨p.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2).1, hp⟩⟩
          ⟨q.1, mem_Icc.mpr ⟨(mem_Icc.mp q.2).1, hq⟩⟩) := by
      intro p q hp hq
      constructor
      · intro hadj
        obtain ⟨hne, hdist⟩ := hGZ_dist p q hadj
        have hpI := mem_Icc.mp p.2
        have hqI := mem_Icc.mp q.2
        have habs : Int.natAbs (p.1 - q.1) ≤ k := by
          rcases hdist with h | h
          · exact h
          · exfalso; dsimp [bZ, b] at hp hq hpI hqI; omega
        refine ⟨fun h => hne (Subtype.ext (congrArg (Subtype.val : IccV (-bZ) bZ → ℤ) h)), habs, ?_⟩
        rintro (⟨hp0, hqD⟩ | ⟨hq0, hpD⟩)
        · apply (deleteEdges_adj.mp (show (Dcycle k n hn0 D).Adj (eIcc p) (eIcc q) from hadj)).2
          change s(eIcc p, eIcc q) ∈ (D.image (fun d => s(⟨0, hn0⟩, modFin n hn0 d)) : Finset (Sym2 (Fin n)))
          refine Finset.mem_image.mpr ⟨q.1, hqD, ?_⟩
          have hmod0 : modFin n hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [modFin])
          change s(⟨0, hn0⟩, modFin n hn0 q.1) = s(modFin n hn0 p.1, modFin n hn0 q.1)
          rw [hp0, hmod0]
        · apply (deleteEdges_adj.mp (show (Dcycle k n hn0 D).Adj (eIcc p) (eIcc q) from hadj)).2
          change s(eIcc p, eIcc q) ∈ (D.image (fun d => s(⟨0, hn0⟩, modFin n hn0 d)) : Finset (Sym2 (Fin n)))
          refine Finset.mem_image.mpr ⟨p.1, hpD, ?_⟩
          have hmod0 : modFin n hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [modFin])
          change s(⟨0, hn0⟩, modFin n hn0 p.1) = s(modFin n hn0 p.1, modFin n hn0 q.1)
          rw [hq0, hmod0, Sym2.eq_swap]
      · intro hadj
        exact Hgraph_to_Dcycle_hom k n hn2k (-bZ) bZ (by dsimp [bZ]; omega)
          (by dsimp [bZ]; omega) (by dsimp [bZ, b]; omega) D hD _ _ hadj
    -- Split `energy GZ fZ` into: (1) inside `[-bZ, bZ]`, (2) inside arc `(bZ, hiZ]`,
    -- (3) crossing `[-bZ, bZ] × (bZ, hiZ]` and its symmetric `(bZ, hiZ] × [-bZ, bZ]`.
    have hen_split : energy GZ fZ ≤ energy (Hgraph k (-bZ) bZ D) u + errFn n := by
      unfold energy
      have hterm_split : ∀ p q : IccV (-bZ) hiZ,
          (if GZ.Adj p q then (fZ p - fZ q) ^ 2 else (0 : ℝ)) =
          (if p.1 ≤ bZ ∧ q.1 ≤ bZ ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) +
          (if bZ < p.1 ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) +
          (if p.1 ≤ bZ ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) +
          (if bZ < p.1 ∧ q.1 ≤ bZ ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) := by
        intro p q
        by_cases hadj : GZ.Adj p q
        · by_cases hp : p.1 ≤ bZ <;> by_cases hq : q.1 ≤ bZ <;>
            simp [hadj, hp, hq, show bZ < p.1 ↔ ¬ p.1 ≤ bZ by omega,
              show bZ < q.1 ↔ ¬ q.1 ≤ bZ by omega]
        · simp [hadj]
      simp_rw [hterm_split, Finset.sum_add_distrib]
      -- Part (1): inside `[-bZ, bZ]` equals `2 * energy H u`.
      have hpart1 :
          (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
            if p.1 ≤ bZ ∧ q.1 ≤ bZ ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) =
          ∑ p : IccV (-bZ) bZ, ∑ q : IccV (-bZ) bZ,
            if (Hgraph k (-bZ) bZ D).Adj p q then (u p - u q) ^ 2 else 0 := by
        let incl : IccV (-bZ) bZ → IccV (-bZ) hiZ := fun p =>
          ⟨p.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2).1, by have := (mem_Icc.mp p.2).2; dsimp [hiZ]; omega⟩⟩
        have hsum1 : ∀ F : IccV (-bZ) hiZ → ℝ,
            (∑ p : IccV (-bZ) hiZ, if p.1 ≤ bZ then F p else 0) =
            ∑ p : IccV (-bZ) bZ, F (incl p) := by
          intro F
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun p _ => incl p)
            (fun p _ => mem_filter.mpr ⟨mem_univ _, (mem_Icc.mp p.2).2⟩)
            (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : IccV (-bZ) hiZ → ℤ) h))
            (fun p hp => ⟨⟨p.1, mem_Icc.mpr ⟨(mem_Icc.mp p.2).1, (mem_filter.mp hp).2⟩⟩,
              mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        have hrew1 : (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
            if p.1 ≤ bZ ∧ q.1 ≤ bZ ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) =
            ∑ p : IccV (-bZ) hiZ, if p.1 ≤ bZ then
              ∑ q : IccV (-bZ) hiZ, if q.1 ≤ bZ then
                if GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0 else 0 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p.1 ≤ bZ
          · rw [if_pos hp]; refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1 ≤ bZ <;> simp [hp, hq]
          · rw [if_neg hp]; simp [hp]
        rw [hrew1, hsum1]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hsum1]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hp := (mem_Icc.mp p.2).2
        have hq := (mem_Icc.mp q.2).2
        rw [hGZ_inside (incl p) (incl q) hp hq]
        simp [fZ, incl, hp, hq]
      -- Part (2): inside arc `(bZ, hiZ]` contributes at most `2 * k^3 / (L + 1)`.
      have hpart2 :
          (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
            if bZ < p.1 ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) ≤
          2 * ((k : ℝ) ^ 3 / ((L : ℝ) + 1)) := by
        have hterm2 : ∀ p q : IccV (-bZ) hiZ,
            bZ < p.1 → bZ < q.1 → GZ.Adj p q →
            (fZ p - fZ q) ^ 2 ≤ ((k : ℝ) / ((L : ℝ) + 1)) ^ 2 := by
          intro p q hp hq hadj
          obtain ⟨_, hdist⟩ := hGZ_dist p q hadj
          have hpI := mem_Icc.mp p.2
          have hqI := mem_Icc.mp q.2
          have habs_int : Int.natAbs (p.1 - q.1) ≤ k := by
            rcases hdist with h | h
            · exact h
            · exfalso; dsimp [hiZ, bZ, b, L] at hp hq hpI hqI; omega
          have hdiff : fZ p - fZ q = (((p.1 - q.1 : ℤ) : ℝ) / ((L : ℝ) + 1)) * (umb - ub) := by
            simp only [fZ, dif_neg (show ¬ p.1 ≤ bZ by omega), dif_neg (show ¬ q.1 ≤ bZ by omega)]
            push_cast; ring
          have habs_f : |fZ p - fZ q| ≤ (k : ℝ) / ((L : ℝ) + 1) := by
            rw [hdiff, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
            have h1 : |((p.1 - q.1 : ℤ) : ℝ)| ≤ (k : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast habs_int
            have h2 : |((p.1 - q.1 : ℤ) : ℝ)| / ((L : ℝ) + 1) ≤ (k : ℝ) / ((L : ℝ) + 1) :=
              div_le_div_of_nonneg_right h1 (by positivity)
            exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by positivity)) hub_diff).trans h2
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_f 2
        exact cycle_arc_energy (hhi := rfl) (hshort := by dsimp [L, b]; omega) GZ fZ hGZ_dist hterm2

      -- Part (3): crossing `[-bZ, bZ] × (bZ, hiZ]` (both junctions together have at most `k(k+1)` edges).
      have hpart3 :
          (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
            if p.1 ≤ bZ ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) ≤
          (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 := by
        exact cycle_junction_energy rfl (by omega)
          (by dsimp [bZ]; omega) GZ hGZ_dist u ub umb ω hosc_r hosc_l hub_diff

      -- Part (4) equals Part (3) by symmetry of `GZ.Adj`.
      have hpart4 :
          (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
            if bZ < p.1 ∧ q.1 ≤ bZ ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) =
          (∑ p : IccV (-bZ) hiZ, ∑ q : IccV (-bZ) hiZ,
            if p.1 ≤ bZ ∧ bZ < q.1 ∧ GZ.Adj p q then (fZ p - fZ q) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hadj : GZ.Adj q p ↔ GZ.Adj p q := GZ.adj_comm q p
        have hsq : (fZ q - fZ p) ^ 2 = (fZ p - fZ q) ^ 2 := by ring
        by_cases hcond : p.1 ≤ bZ ∧ bZ < q.1 ∧ GZ.Adj p q
        · rw [if_pos ⟨hcond.2.1, hcond.1, hadj.mpr hcond.2.2⟩, if_pos hcond, hsq]
        · rw [if_neg (by intro h; exact hcond ⟨h.2.1, h.1, hadj.mp h.2.2⟩), if_neg hcond]
      rw [hpart1, hpart4]
      have herr : errFn n = (k : ℝ) ^ 3 / ((L : ℝ) + 1) +
          (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) / ((L : ℝ) + 1) + ω) ^ 2 := rfl
      rw [herr]
      linarith only [hpart2, hpart3]
    -- Combine: `(reff Dcycle)⁻¹ ≤ energy H u + errFn n ≤ Rstar⁻¹ + δ`.
    have hH_le_Rstar_inv : energy (Hgraph k (-bZ) bZ D) u ≤ (Rstar k D x y)⁻¹ := by
      rw [hu_en]
      have hle := Rstar_le_Hgraph hk hsurv (a := -bZ) (b := bZ)
        (by dsimp [bZ]; omega) (by dsimp [bZ]; omega) hx hy hxy
      exact (inv_le_inv₀ (reff_pos hHconn (fun h => hxy (congrArg Subtype.val h))) hRstar_pos).mpr hle
    have herr_lt : errFn n < δ := by
      have h := hN_err n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_lt] at h
      exact h.2
    have hinv_D : (reff (Dcycle k n hn0 D) (modFin n hn0 x) (modFin n hn0 y))⁻¹ <
        (Rstar k D x y)⁻¹ + δ := by
      rw [hen_eq_GZ] at hdir
      linarith
    have hD_pos : 0 < reff (Dcycle k n hn0 D) (modFin n hn0 x) (modFin n hn0 y) :=
      reff_pos hDconn hxy_mod
    have hRinv_pos : 0 < (Rstar k D x y)⁻¹ + δ := by positivity
    have hrec : ((Rstar k D x y)⁻¹ + δ)⁻¹ <
        reff (Dcycle k n hn0 D) (modFin n hn0 x) (modFin n hn0 y) :=
      (inv_lt_comm₀ hD_pos hRinv_pos).mp hinv_D
    have halg : Rstar k D x y - ε < ((Rstar k D x y)⁻¹ + δ)⁻¹ := by
      have hRne : Rstar k D x y ≠ 0 := ne_of_gt hRstar_pos
      have hden_pos : 0 < Rstar k D x y + ε / 2 := by linarith
      have h1 : (Rstar k D x y)⁻¹ + δ = (Rstar k D x y + ε) /
          (Rstar k D x y * (Rstar k D x y + ε / 2)) := by
        dsimp [δ]; field_simp [hRne, ne_of_gt hden_pos]; ring
      -- Clearing the positive denominator leaves Rstar * ε / 2 + ε².
      rw [h1, inv_div]
      rw [lt_div_iff₀ (by linarith : 0 < Rstar k D x y + ε)]
      nlinarith
    exact halg.trans hrec
  constructor <;> linarith

/-! ## Section 7: Main Theorem — Blanco–Zeilberger Conjecture 10.1 for All `k ≥ 1` -/

/-- Limiting B–Z constant `β_k` for `k ≥ 2` (and `0` for `k = 1`). -/
noncomputable def bzLimit (k : ℕ) : ℝ :=
  if k ≤ 1 then 0
  else (2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
    (1 - Rstar k (deletedOffsets k r.val) 0 (offsetFn k ⟨r.val, by omega⟩))

theorem bz_cycle_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => BZ_seq (power (cycleGraph n) k)) atTop (𝓝 (bzLimit k)) := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa [bzLimit] using k_one_tendsto.1
  · have hk2 : 2 ≤ k := by omega
    have hlim_eq : bzLimit k = (2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
        (1 - Rstar k (deletedOffsets k r.val) 0 (offsetFn k ⟨r.val, by omega⟩)) := by
      simp [bzLimit, show ¬ k ≤ 1 by omega]
    rw [hlim_eq]
    have hprod_tendsto :
        Tendsto (fun n : ℕ =>
          (2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
            (1 - if hn : 0 < n then
              reff (Dcycle k n hn (deletedOffsets k r.val))
                (modFin n hn 0) (modFin n hn (offsetFn k ⟨r.val, by omega⟩))
            else 0))
          atTop
          (𝓝 ((2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
            (1 - Rstar k (deletedOffsets k r.val) 0 (offsetFn k ⟨r.val, by omega⟩)))) := by
      refine Tendsto.const_mul (2 * k : ℝ) ?_
      refine tendsto_finsetProd univ fun r _ => ?_
      refine tendsto_const_nhds.sub ?_
      have hD : ∀ d ∈ deletedOffsets k r.val, d ≠ 0 ∧ Int.natAbs d ≤ k := by
        intro d hd
        obtain ⟨j, _, rfl⟩ := (mem_deletedOffsets_iff k r.val d).mp hd
        exact ⟨offsetFn_ne_zero k j, offsetFn_abs_le k j⟩
      have hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ deletedOffsets k r.val :=
        ⟨offsetFn k ⟨2 * k - 1, by omega⟩, offsetFn_ne_zero k _, offsetFn_abs_le k _, by
          rw [mem_deletedOffsets_iff]
          rintro ⟨j, hj, hEq⟩
          have hval := congrArg Fin.val (offsetFn_inj k hEq); dsimp at hval; omega⟩
      exact lemma_C hk2 hD hsurv (by simp) (offsetFn_abs_le k _) (offsetFn_ne_zero k _).symm
    refine hprod_tendsto.congr' (eventually_atTop.mpr ⟨2 * k + 1, fun n hn => ?_⟩)
    dsimp only
    have hn0 : 0 < n := by omega
    have hmod0 : modFin n hn0 0 = ⟨0, hn0⟩ := Fin.ext (by simp [modFin])
    rw [BZ_seq_cycle_eq_leafProb_zero n k (by omega), Dcycle_leafProb_telescoping hk2 hn]
    simp [hn0, hmod0]

theorem bz_path_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => BZ_seq (power (pathGraph n) k)) atTop (𝓝 (bzLimit k)) := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa [bzLimit] using k_one_tendsto.2
  · have hk2 : 2 ≤ k := by omega
    have hlim_eq : bzLimit k = (2 * k : ℝ) * ∏ r : Fin (2 * k - 1),
        (1 - Rstar k (deletedOffsets k r.val) 0 (offsetFn k ⟨r.val, by omega⟩)) := by
      simp [bzLimit, show ¬ k ≤ 1 by omega]
    -- First deduce `0 ≤ bzLimit k ≤ 1` from `bz_cycle_tendsto`.
    have hβ_bounds : 0 ≤ bzLimit k ∧ bzLimit k ≤ 1 := by
      have hcyc := bz_cycle_tendsto k hk
      have h0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ BZ_seq (power (cycleGraph n) k) :=
        eventually_atTop.mpr ⟨1, fun n hn => by
          rw [BZ_seq_cycle_eq_leafProb_zero n k hn]; exact (leafProb_bounds _ _).1⟩
      have h1 : ∀ᶠ n : ℕ in atTop, BZ_seq (power (cycleGraph n) k) ≤ 1 :=
        eventually_atTop.mpr ⟨1, fun n hn => by
          rw [BZ_seq_cycle_eq_leafProb_zero n k hn]; exact (leafProb_bounds _ _).2⟩
      exact ⟨ge_of_tendsto hcyc h0, le_of_tendsto hcyc h1⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Continuity of the finite product `F(y) = 2k * ∏ (1 - y r)` at `y0 r = Rstar ...`.
    let F : (Fin (2 * k - 1) → ℝ) → ℝ := fun y => (2 * k : ℝ) * ∏ r : Fin (2 * k - 1), (1 - y r)
    let y0 : Fin (2 * k - 1) → ℝ := fun r =>
      Rstar k (deletedOffsets k r.val) 0 (offsetFn k ⟨r.val, by omega⟩)
    have hF_cont : Continuous F := by
      dsimp [F]
      exact continuous_const.mul (continuous_finsetProd univ fun r _ =>
        continuous_const.sub (continuous_apply r))
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := y0))
      (ε / 2) (by linarith)
    -- Uniform `m` across all `r : Fin (2 * k - 1)` from Lemma A with tolerance `δ / 2`.
    have hA_all : ∀ r : Fin (2 * k - 1), ∃ m : ℕ, ∃ _hm : k ≤ m,
        ∀ (a b : ℤ) (ha : a ≤ -(m : ℤ)) (hb : (m : ℤ) ≤ b),
        |reff (Hgraph k a b (deletedOffsets k r.val))
          ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
          ⟨offsetFn k ⟨r.val, by omega⟩, mem_Icc.mpr ⟨by have := offsetFn_abs_le k ⟨r.val, by omega⟩; omega,
            by have := offsetFn_abs_le k ⟨r.val, by omega⟩; omega⟩⟩ - y0 r| ≤ δ / 2 := by
      intro r
      have hsurv : ∃ u : ℤ, u ≠ 0 ∧ Int.natAbs u ≤ k ∧ u ∉ deletedOffsets k r.val :=
        ⟨offsetFn k ⟨2 * k - 1, by omega⟩, offsetFn_ne_zero k _, offsetFn_abs_le k _, by
          rw [mem_deletedOffsets_iff]
          rintro ⟨j, hj, hEq⟩
          have hval := congrArg Fin.val (offsetFn_inj k hEq); dsimp at hval; omega⟩
      exact lemma_A hk2 hsurv (x := 0) (y := offsetFn k ⟨r.val, by omega⟩)
        (by simp) (offsetFn_abs_le k _) (offsetFn_ne_zero k _).symm
        (δ / 2) (by linarith)
    choose m_of hm_ge hm_bound using hA_all
    let m : ℕ := max k (univ.sup m_of)
    have hmk : k ≤ m := le_max_left _ _
    -- Choose `N` so that `2 * m / n < ε / 2`.
    let N : ℕ := max (2 * m + 1) (Nat.ceil (4 * (m : ℝ) / ε) + 1)
    refine ⟨N, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by dsimp [N] at hn; omega
      positivity
    rw [Real.dist_eq, BZ_seq_eq_avg_leafProb, Fintype.card_fin]
    -- Translation isomorphism `power (pathGraph n) k ≃g Hgraph k (-v.val) (n - 1 - v.val) ∅`.
    have hinterior : ∀ v : Fin n, m ≤ v.val → v.val + m < n →
        |leafProb (power (pathGraph n) k) v - bzLimit k| < ε / 2 := by
      intro v hvl hvr
      let a : ℤ := -(v.val : ℤ)
      let b : ℤ := (n : ℤ) - 1 - (v.val : ℤ)
      let hiso : power (pathGraph n) k ≃g Hgraph k a b ∅ :=
        { toFun := fun t => ⟨(t.val : ℤ) - (v.val : ℤ),
            mem_Icc.mpr ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩
          invFun := fun z => ⟨(z.1 + (v.val : ℤ)).toNat, by
            have hz := mem_Icc.mp z.2; dsimp [a, b] at hz; omega⟩
          left_inv := fun t => Fin.ext (by dsimp; omega)
          right_inv := fun z => Subtype.ext (by dsimp; have hz := mem_Icc.mp z.2; dsimp [a, b] at hz; omega)
          map_rel_iff' := fun {s t} => by
            change (Hgraph k a b ∅).Adj ⟨(s.val : ℤ) - (v.val : ℤ), _⟩ ⟨(t.val : ℤ) - (v.val : ℤ), _⟩ ↔
              (power (pathGraph n) k).Adj s t
            rw [power_pathGraph_adj]
            simp only [Hgraph, notMem_empty, and_false, or_self, not_false_eq_true, and_true,
              ne_eq, Subtype.mk.injEq]
            have h1 : ((s.val : ℤ) - (v.val : ℤ) = (t.val : ℤ) - (v.val : ℤ)) ↔ s = t := by
              rw [Fin.ext_iff]; omega
            have h2 : ((s.val : ℤ) - (v.val : ℤ)) - ((t.val : ℤ) - (v.val : ℤ)) =
                (s.val : ℤ) - (t.val : ℤ) := by ring
            rw [h1, h2] }
      have hprob_eq : leafProb (power (pathGraph n) k) v =
          leafProb (Hgraph k a b ∅) ⟨0, mem_Icc.mpr ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩ := by
        have h := leafProb_congr hiso v
        have hv0 : hiso v = ⟨0, mem_Icc.mpr ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩ :=
          Subtype.ext (by dsimp [hiso]; omega)
        rwa [hv0] at h
      rw [hprob_eq, Hgraph_leafProb_telescoping hk2 (by dsimp [a]; omega) (by dsimp [b]; omega),
        hlim_eq]
      let y : Fin (2 * k - 1) → ℝ := fun r =>
        reff (Hgraph k a b (deletedOffsets k r.val))
          ⟨0, mem_Icc.mpr ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩
          ⟨offsetFn k ⟨r.val, by omega⟩, mem_Icc.mpr ⟨by have := offsetFn_abs_le k ⟨r.val, by omega⟩; dsimp [a]; omega,
            by have := offsetFn_abs_le k ⟨r.val, by omega⟩; dsimp [b]; omega⟩⟩
      change |F y - F y0| < ε / 2
      rw [← Real.dist_eq]
      apply hδ_cont
      rw [dist_pi_lt_iff hδ_pos]
      intro r
      rw [Real.dist_eq]
      have hmr : m_of r ≤ m := le_trans (Finset.le_sup (f := m_of) (mem_univ r)) (le_max_right _ _)
      have hbd := hm_bound r a b (by dsimp [a]; omega) (by dsimp [b]; omega)
      linarith
    -- Average over interior and boundary vertices.
    have havg_eq : (∑ v : Fin n, leafProb (power (pathGraph n) k) v) / (n : ℝ) - bzLimit k =
        (∑ v : Fin n, (leafProb (power (pathGraph n) k) v - bzLimit k)) / (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
    rw [havg_eq, abs_div, abs_of_pos hn_pos]
    let B : Finset (Fin n) := univ.filter fun v => ¬ (m ≤ v.val ∧ v.val + m < n)
    let I : Finset (Fin n) := univ.filter fun v => m ≤ v.val ∧ v.val + m < n
    have hB_card : B.card ≤ 2 * m := by
      let B1 := univ.filter fun v : Fin n => v.val < m
      let B2 := univ.filter fun v : Fin n => n ≤ v.val + m
      have hsub : B ⊆ B1 ∪ B2 := by
        intro v hv
        simp only [B, B1, B2, mem_filter, mem_union, mem_univ, true_and] at hv ⊢
        omega
      have h1 : B1.card ≤ m := by
        have hsub1 : B1.image Fin.val ⊆ Finset.range m := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (mem_filter.mp hv).2
        calc
          B1.card = (B1.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range m).card := card_le_card hsub1
          _ = m := Finset.card_range m
      have h2 : B2.card ≤ m := by
        have hsub2 : B2.image (fun v : Fin n => n - 1 - v.val) ⊆ Finset.range m := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
          have := (mem_filter.mp hv).2
          exact mem_range.mpr (by omega)
        have hinj2 : Set.InjOn (fun v : Fin n => n - 1 - v.val) B2 := by
          intro u _ v _ hEq
          dsimp at hEq
          exact Fin.ext (by omega)
        calc
          B2.card = (B2.image (fun v : Fin n => n - 1 - v.val)).card :=
                (card_image_of_injOn hinj2).symm
          _ ≤ (Finset.range m).card := card_le_card hsub2
          _ = m := Finset.card_range m
      calc
        B.card ≤ (B1 ∪ B2).card := card_le_card hsub
        _ ≤ B1.card + B2.card := card_union_le B1 B2
        _ ≤ 2 * m := by omega
    have hsum_abs : |∑ v : Fin n, (leafProb (power (pathGraph n) k) v - bzLimit k)| ≤
        (I.card : ℝ) * (ε / 2) + (B.card : ℝ) * 1 := by
      calc
        |∑ v : Fin n, (leafProb (power (pathGraph n) k) v - bzLimit k)|
            ≤ ∑ v : Fin n, |leafProb (power (pathGraph n) k) v - bzLimit k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = (∑ v ∈ I, |leafProb (power (pathGraph n) k) v - bzLimit k|) +
            (∑ v ∈ B, |leafProb (power (pathGraph n) k) v - bzLimit k|) := by
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun v : Fin n => m ≤ v.val ∧ v.val + m < n)]
        _ ≤ (∑ _v ∈ I, (ε / 2)) + (∑ _v ∈ B, (1 : ℝ)) := by
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum fun v hv => ?_
                obtain ⟨hvl, hvr⟩ := (mem_filter.mp hv).2
                exact (hinterior v hvl hvr).le
              · refine Finset.sum_le_sum fun v _ => ?_
                have hb := leafProb_bounds (power (pathGraph n) k) v
                rw [abs_le]; constructor <;> linarith
        _ = (I.card : ℝ) * (ε / 2) + (B.card : ℝ) * 1 := by simp
    have hI_le : (I.card : ℝ) ≤ (n : ℝ) := by
      have : I.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    have h2m_lt : (2 * (m : ℝ)) / (n : ℝ) < ε / 2 := by
      have hn_ge : 4 * (m : ℝ) / ε < (n : ℝ) := by
        have h1 : Nat.ceil (4 * (m : ℝ) / ε) < n := by dsimp [N] at hn; omega
        calc
          4 * (m : ℝ) / ε ≤ (Nat.ceil (4 * (m : ℝ) / ε) : ℝ) := Nat.le_ceil _
          _ < (n : ℝ) := by exact_mod_cast h1
      rw [div_lt_iff₀ hn_pos]
      have h2 := (div_lt_iff₀ hε).mp hn_ge
      linarith
    calc
      |∑ v : Fin n, (leafProb (power (pathGraph n) k) v - bzLimit k)| / (n : ℝ)
          ≤ ((I.card : ℝ) * (ε / 2) + (B.card : ℝ) * 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right hsum_abs hn_pos.le
      _ ≤ ((n : ℝ) * (ε / 2) + (2 * (m : ℝ))) / (n : ℝ) := by
            apply div_le_div_of_nonneg_right _ hn_pos.le
            have hB' : (B.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hB_card
            nlinarith
      _ = ε / 2 + (2 * (m : ℝ)) / (n : ℝ) := by
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

/-- **Blanco–Zeilberger Conjecture 10.1**: For every `k ≥ 1`, the B–Z constants of `C_k` and `P_k`
both exist and are equal. -/
theorem blanco_zeilberger_conjecture_10_1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ β : ℝ,
      Tendsto (fun n => BZ_seq (power (cycleGraph n) k)) atTop (𝓝 β) ∧
      Tendsto (fun n => BZ_seq (power (pathGraph n) k)) atTop (𝓝 β) :=
  ⟨bzLimit k, bz_cycle_tendsto k hk, bz_path_tendsto k hk⟩

end BlancoZeilbergerBZ

