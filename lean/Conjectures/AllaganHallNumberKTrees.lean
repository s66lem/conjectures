import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Hall numbers of `k`-trees

J. A. Allagan and K. Pereyra, *Hall numbers of complete multipartite graphs, 2-trees, and
wheels*, Utilitas Mathematica 127 (2026) 129–139, doi:10.61091/um127-09, Section 5 asks:
for `k`-trees, is there a threshold `n₀(k)` such that `h(G) = ch(G) = k + 1` for every `k`-tree
with `|V(G)| ≥ n₀(k)`? Can a chordal graph satisfy `h(G) < ch(G)`?

We compute the Hall number of every `k`-tree, `k ≥ 2`:
* `h = 1` for `K_{k+1} = S_{k,1}`;
* `h = k` for the `k`-stars `S_{k,s} = K_k ∨ sK_1` with `2 ≤ s ≤ k`;
* `h = k + 1 = ch` for `S_{k,s}` with `s ≥ k + 1` and for every `k`-tree that is not a `k`-star.

Hence the optimal threshold is `n₀(k) = 2k + 1`, attained by `S_{k,k}` (a `k`-tree on `2k`
vertices with `h = k < k + 1 = ch`).

Gadget graphs are modelled on `Fin _` with arithmetic adjacency: `starFin k s` (vertices
`< k` form the clique) and `F_k k = P_{k+3}^k` (`i ~ j` iff `0 < |i - j| ≤ k`), which is
`K_{k-1} ∨ P_4` with path `0 - 1 - (k+1) - (k+2)`.
-/

namespace AllaganHallNumberKTrees

/-! ## Definitions -/

section Defs

variable {V : Type*}

/-- `G` has a proper colouring `c` with `c v ∈ L v` for every vertex. -/
def IsListColorable (G : SimpleGraph V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- `I` is an independent set of `G`. -/
def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Independence number of the induced subgraph `G[S]`. -/
noncomputable def alpha (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (@Finset.filter _ (IsIndep G) (Classical.decPred _) S.powerset).sup Finset.card

/-- Hall's condition on every induced subgraph: `|S| ≤ ∑_σ α(G[S_σ])`. -/
def SatisfiesHall (G : SimpleGraph V) (L : V → Finset ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ ∑ σ ∈ S.biUnion L, alpha G (S.filter (fun v => σ ∈ L v))

/-- Every list assignment with lists of size `≥ m` satisfying Hall's condition is colourable. -/
def HallGood (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, m ≤ (L v).card) → SatisfiesHall G L → IsListColorable G L

/-- The Hall number `h(G)`. -/
noncomputable def hallNumber (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ HallGood G m}

/-- The choice number `ch(G)`. -/
noncomputable def choosability (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∀ L : V → Finset ℕ, (∀ v, m ≤ (L v).card) → IsListColorable G L}

end Defs

/-! ## Independence numbers and Hall's condition -/

section Basic

variable {V : Type*} {G : SimpleGraph V}

lemma le_alpha {S I : Finset V} (hIS : I ⊆ S) (hI : IsIndep G I) : I.card ≤ alpha G S := by
  classical
  unfold alpha
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIS, hI⟩)

lemma alpha_le {S : Finset V} {n : ℕ} (h : ∀ I ⊆ S, IsIndep G I → I.card ≤ n) :
    alpha G S ≤ n := by
  classical
  unfold alpha
  refine Finset.sup_le fun I hI => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hI
  exact h I hI.1 hI.2

lemma one_le_alpha {S : Finset V} {v : V} (hv : v ∈ S) : 1 ≤ alpha G S := by
  have h := le_alpha (G := G) (Finset.singleton_subset_iff.2 hv) (fun a ha b hb => by
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact G.irrefl)
  simpa using h

lemma alpha_le_one {S : Finset V} (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : alpha G S ≤ 1 :=
  alpha_le fun I hIS hI => Finset.card_le_one.2 fun a ha b hb => by
    by_contra hab
    exact hI a ha b hb (h a (hIS ha) b (hIS hb) hab)

/-- A proper list colouring of `S` gives Hall's condition at `S`. -/
lemma hall_at_of_coloring {L : V → Finset ℕ} (S : Finset V) (c : V → ℕ)
    (hc : ∀ u ∈ S, c u ∈ L u) (hp : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) :
    S.card ≤ ∑ σ ∈ S.biUnion L, alpha G (S.filter (fun v => σ ∈ L v)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := S.biUnion L)
    (fun u hu => Finset.mem_biUnion.2 ⟨u, hu, hc u hu⟩)]
  refine Finset.sum_le_sum fun σ _ => le_alpha ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    rw [← hu.2]
    exact hc u hu.1
  · intro u hu v hv hadj
    rw [Finset.mem_filter] at hu hv
    exact hp u hu.1 v hv.1 hadj (hu.2.trans hv.2.symm)

/-- Hall's condition at `S` from a colouring of `S - w` and one colour class that can be
enlarged. -/
lemma hall_at_of_coloring_plus [DecidableEq V] {L : V → Finset ℕ} (S : Finset V) (w : V)
    (hw : w ∈ S) (c : V → ℕ) (hc : ∀ u ∈ S.erase w, c u ∈ L u)
    (hp : ∀ u ∈ S.erase w, ∀ v ∈ S.erase w, G.Adj u v → c u ≠ c v)
    (σ₀ : ℕ) (J : Finset V) (hJS : J ⊆ S) (hJL : ∀ u ∈ J, σ₀ ∈ L u) (hJ : IsIndep G J)
    (hlt : ((S.erase w).filter (fun u => c u = σ₀)).card < J.card) :
    S.card ≤ ∑ σ ∈ S.biUnion L, alpha G (S.filter (fun v => σ ∈ L v)) := by
  obtain ⟨u₀, hu₀⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  have hσ₀ : σ₀ ∈ S.biUnion L := Finset.mem_biUnion.2 ⟨u₀, hJS hu₀, hJL u₀ hu₀⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := c) (s := S.erase w) (t := S.biUnion L)
    (fun u hu => Finset.mem_biUnion.2 ⟨u, Finset.mem_of_mem_erase hu, hc u hu⟩)
  have hS := Finset.card_erase_add_one hw
  have hcls : ∀ σ ∈ S.biUnion L, ((S.erase w).filter (fun u => c u = σ)).card ≤
      alpha G (S.filter (fun v => σ ∈ L v)) := by
    intro σ _
    refine le_alpha ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_of_mem_erase hu.1, ?_⟩
      rw [← hu.2]
      exact hc u hu.1
    · intro u hu v hv hadj
      rw [Finset.mem_filter] at hu hv
      exact hp u hu.1 v hv.1 hadj (hu.2.trans hv.2.symm)
  have hJα : J.card ≤ alpha G (S.filter (fun v => σ₀ ∈ L v)) :=
    le_alpha (fun u hu => Finset.mem_filter.2 ⟨hJS hu, hJL u hu⟩) hJ
  have h1 := Finset.add_sum_erase (S.biUnion L)
    (fun σ => ((S.erase w).filter (fun u => c u = σ)).card) hσ₀
  have h2 := Finset.add_sum_erase (S.biUnion L)
    (fun σ => alpha G (S.filter (fun v => σ ∈ L v))) hσ₀
  have h3 : ∑ σ ∈ (S.biUnion L).erase σ₀, ((S.erase w).filter (fun u => c u = σ)).card ≤
      ∑ σ ∈ (S.biUnion L).erase σ₀, alpha G (S.filter (fun v => σ ∈ L v)) :=
    Finset.sum_le_sum fun σ hσ => hcls σ (Finset.mem_of_mem_erase hσ)
  omega

/-- Hall's condition everywhere, from colourings of every `G - v` and Hall at `V`. -/
lemma satisfiesHall_of [Fintype V] [DecidableEq V] {L : V → Finset ℕ}
    (hcol : ∀ v, ∃ c : V → ℕ, (∀ u, u ≠ v → c u ∈ L u) ∧
      ∀ u w, u ≠ v → w ≠ v → G.Adj u w → c u ≠ c w)
    (huniv : (Finset.univ : Finset V).card ≤
      ∑ σ ∈ Finset.univ.biUnion L, alpha G (Finset.univ.filter (fun v => σ ∈ L v))) :
    SatisfiesHall G L := by
  intro S
  by_cases hS : S = Finset.univ
  · rw [hS]
    exact huniv
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra h
      exact hS (Finset.eq_univ_of_forall fun v => not_not.1 fun hv => h ⟨v, hv⟩)
    obtain ⟨c, hc, hp⟩ := hcol v
    exact hall_at_of_coloring S c (fun u hu => hc u (fun h => hv (h ▸ hu)))
      (fun u hu w hw => hp u w (fun h => hv (h ▸ hu)) (fun h => hv (h ▸ hw)))

/-- Hall's condition at `V` from a colouring of `G - w`, a colour `σ₀` used at most once, and
two non-adjacent vertices whose lists contain `σ₀`. -/
lemma hall_univ_plus [Fintype V] [DecidableEq V] {L : V → Finset ℕ} (w : V) (c : V → ℕ)
    (hc : ∀ u, u ≠ w → c u ∈ L u) (hp : ∀ u v, u ≠ w → v ≠ w → G.Adj u v → c u ≠ c v)
    (σ₀ : ℕ) (a b : V) (hab : a ≠ b) (haL : σ₀ ∈ L a) (hbL : σ₀ ∈ L b) (hnadj : ¬ G.Adj a b)
    (hcls : ∀ u v, u ≠ w → v ≠ w → c u = σ₀ → c v = σ₀ → u = v) :
    (Finset.univ : Finset V).card ≤
      ∑ σ ∈ Finset.univ.biUnion L, alpha G (Finset.univ.filter (fun v => σ ∈ L v)) := by
  refine hall_at_of_coloring_plus Finset.univ w (Finset.mem_univ w) c
    (fun u hu => hc u (Finset.ne_of_mem_erase hu))
    (fun u hu v hv => hp u v (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv))
    σ₀ {a, b} (Finset.subset_univ _) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_insert.1 hu with h | h
    · rw [h]; exact haL
    · rw [Finset.mem_singleton.1 h]; exact hbL
  · intro u hu v hv
    rcases Finset.mem_insert.1 hu with h | h <;> rcases Finset.mem_insert.1 hv with h' | h'
    · rw [h, h']; exact G.irrefl
    · rw [h, Finset.mem_singleton.1 h']; exact hnadj
    · rw [Finset.mem_singleton.1 h, h']; exact fun h'' => hnadj h''.symm
    · rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 h']; exact G.irrefl
  · rw [Finset.card_pair_eq_two_iff.2 hab]
    have : ((Finset.univ.erase w).filter (fun u => c u = σ₀)).card ≤ 1 :=
      Finset.card_le_one.2 fun u hu v hv => by
        rw [Finset.mem_filter] at hu hv
        exact hcls u v (Finset.ne_of_mem_erase hu.1) (Finset.ne_of_mem_erase hv.1) hu.2 hv.2
    omega

/-- Hall's condition on a clique gives a system of distinct representatives. -/
lemma clique_sdr [DecidableEq V] {ι : Type*} {L : V → Finset ℕ} (hH : SatisfiesHall G L)
    (g : ι → V) (hg : Function.Injective g) (hcl : ∀ a b, a ≠ b → G.Adj (g a) (g b)) :
    ∃ f : ι → ℕ, Function.Injective f ∧ ∀ a, f a ∈ L (g a) := by
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective (fun a => L (g a))).1 fun s => ?_
  have h1 := hH (s.image g)
  rw [Finset.card_image_of_injective _ hg, Finset.image_biUnion] at h1
  refine h1.trans ((Finset.sum_le_sum fun σ _ => alpha_le_one ?_).trans
    (Finset.card_eq_sum_ones _).symm.le)
  intro u hu v hv huv
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hu).1
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv).1
  exact hcl a b (fun h => huv (congrArg g h))

/-- In a proper colouring, a vertex adjacent to a clique whose colours fill `P` avoids `P`. -/
lemma not_mem_of_clique {ι : Type*} [Fintype ι] (g : ι → V)
    (hcl : ∀ a b, a ≠ b → G.Adj (g a) (g b)) (c : V → ℕ) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (P : Finset ℕ) (hP : ∀ a, c (g a) ∈ P) (hcard : P.card ≤ Fintype.card ι) (u : V)
    (hu : ∀ a, G.Adj u (g a)) : c u ∉ P := by
  intro hcu
  have hinj : Function.Injective (fun a => c (g a)) := fun a b hab => by
    by_contra hne
    exact hc _ _ (hcl a b hne) hab
  have heq : Finset.univ.image (fun a => c (g a)) = P := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hP a)
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; exact hcard)
  rw [← heq] at hcu
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hcu
  exact hc _ _ (hu a) ha.symm

lemma HallGood.mono {m m' : ℕ} (h : HallGood G m) (hm : m ≤ m') : HallGood G m' :=
  fun L hL hH => h L (fun v => hm.trans (hL v)) hH

lemma hallGood_of_colorable {m : ℕ}
    (h : ∀ L : V → Finset ℕ, (∀ v, m ≤ (L v).card) → IsListColorable G L) : HallGood G m :=
  fun L hL _ => h L hL

lemma hallNumber_eq {m : ℕ} (hm : 1 ≤ m) (hg : HallGood G m)
    (hb : m = 1 ∨ ¬ HallGood G (m - 1)) : hallNumber G = m := by
  have h1 : hallNumber G ≤ m := Nat.sInf_le ⟨hm, hg⟩
  refine le_antisymm h1 (le_csInf ⟨m, hm, hg⟩ fun j hj => ?_)
  obtain ⟨hj1, hjg⟩ := hj
  by_contra hlt
  rcases hb with rfl | hb
  · omega
  · exact hb (hjg.mono (by omega))

lemma colorable_of_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) {m : ℕ}
    (h : ∀ L : V → Finset ℕ, (∀ v, m ≤ (L v).card) → IsListColorable G L) :
    ∀ L : W → Finset ℕ, (∀ v, m ≤ (L v).card) → IsListColorable H L := by
  intro L hL
  obtain ⟨c, hc, hp⟩ := h (fun v => L (e v)) (fun v => hL _)
  refine ⟨fun w => c (e.symm w), fun w => ?_, fun a b hab => hp _ _ (e.symm.map_rel_iff.2 hab)⟩
  have := hc (e.symm w)
  simpa using this

end Basic

/-! ## Monotonicity under induced subgraphs -/

/-- **(H2)** A bad list assignment on an induced subgraph lifts to the whole graph, by giving
every other vertex `m + 1` private colours. -/
theorem hallBad_of_induced {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) {m : ℕ}
    (h : ¬ HallGood H m) : ¬ HallGood G m := by
  classical
  intro hG
  apply h
  intro L hL hHall
  obtain ⟨N, hN⟩ : ∃ N, ∀ w, ∀ σ ∈ L w, σ < N :=
    ⟨(Finset.univ.biUnion L).sup id + 1, fun w σ hσ =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, hσ⟩))⟩
  let e : V → ℕ := fun v => (Fintype.equivFin V v).val
  have he : Function.Injective e := fun a b hab => (Fintype.equivFin V).injective (Fin.ext hab)
  let P : V → Finset ℕ := fun v => (Finset.range (m + 1)).image (fun j => N + Nat.pair (e v) j)
  let r : V → ℕ := fun v => N + Nat.pair (e v) 0
  have hPc : ∀ v, m ≤ (P v).card := fun v => by
    have hinj : Function.Injective (fun j => N + Nat.pair (e v) j) := fun i j hij => by
      have h' : Nat.pair (e v) i = Nat.pair (e v) j := by simp only at hij; omega
      exact (Nat.pair_eq_pair.1 h').2
    show m ≤ ((Finset.range (m + 1)).image (fun j => N + Nat.pair (e v) j)).card
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  have hPN : ∀ v, ∀ σ ∈ P v, N ≤ σ := fun v σ hσ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hσ
    omega
  have hrP : ∀ v, r v ∈ P v := fun v => Finset.mem_image.2 ⟨0, by simp, rfl⟩
  have hr : Function.Injective r := fun a b hab => by
    simp only [r] at hab
    have h' : Nat.pair (e a) 0 = Nat.pair (e b) 0 := by omega
    exact he (Nat.pair_eq_pair.1 h').1
  let L' : V → Finset ℕ := fun v => if hv : ∃ w, f w = v then L hv.choose else P v
  have hL'f : ∀ w, L' (f w) = L w := fun w => by
    have hv : ∃ w', f w' = f w := ⟨w, rfl⟩
    have h1 : L' (f w) = L hv.choose := dif_pos hv
    rw [h1, f.injective hv.choose_spec]
  have hL'o : ∀ v, (¬ ∃ w, f w = v) → L' v = P v := fun v hv => dif_neg hv
  have hHall' : SatisfiesHall G L' := by
    intro S
    let T : Finset W := Finset.univ.filter (fun w => f w ∈ S)
    let SO : Finset V := S.filter (fun v => ¬ ∃ w, f w = v)
    have hcard : S.card ≤ T.card + SO.card := by
      have hsub : S ⊆ T.image f ∪ SO := fun v hv => by
        by_cases hvw : ∃ w, f w = v
        · obtain ⟨w, rfl⟩ := hvw
          exact Finset.mem_union_left _
            (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, hvw⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (T.image f) SO
      have h3 : (T.image f).card ≤ T.card := Finset.card_image_le
      omega
    have hdisj : Disjoint (T.biUnion L) (SO.image r) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h2
      have := hPN v (r v) (hrP v)
      have := hN w (r v) hw
      omega
    have hsub : T.biUnion L ∪ SO.image r ⊆ S.biUnion L' := by
      intro σ hσ
      rcases Finset.mem_union.1 hσ with h | h
      · obtain ⟨w, hw, hσw⟩ := Finset.mem_biUnion.1 h
        exact Finset.mem_biUnion.2 ⟨f w, (Finset.mem_filter.1 hw).2, by rw [hL'f]; exact hσw⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
        have hv' := Finset.mem_filter.1 hv
        exact Finset.mem_biUnion.2 ⟨v, hv'.1, by rw [hL'o v hv'.2]; exact hrP v⟩
    have h1 : T.card ≤ ∑ σ ∈ T.biUnion L, alpha G (S.filter (fun v => σ ∈ L' v)) := by
      refine (hHall T).trans (Finset.sum_le_sum fun σ _ => alpha_le fun I hI hind => ?_)
      rw [← Finset.card_image_of_injective I f.injective]
      refine le_alpha (fun v hv => ?_) (fun a ha b hb hab => ?_)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        have h2 := Finset.mem_filter.1 (hI hw)
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h2.1).2, by rw [hL'f]; exact h2.2⟩
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        exact hind a' ha' b' hb' (f.map_rel_iff.1 hab)
    have h2 : SO.card ≤ ∑ σ ∈ SO.image r, alpha G (S.filter (fun v => σ ∈ L' v)) := by
      rw [← Finset.card_image_of_injective SO hr, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun σ hσ => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hσ
      have hv' := Finset.mem_filter.1 hv
      exact one_le_alpha (Finset.mem_filter.2 ⟨hv'.1, by rw [hL'o v hv'.2]; exact hrP v⟩)
    have h3 := Finset.sum_le_sum_of_subset
      (f := fun σ => alpha G (S.filter (fun v => σ ∈ L' v))) hsub
    rw [Finset.sum_union hdisj] at h3
    omega
  have hsz : ∀ v, m ≤ (L' v).card := fun v => by
    by_cases hv : ∃ w, f w = v
    · obtain ⟨w, rfl⟩ := hv
      rw [hL'f]
      exact hL w
    · rw [hL'o v hv]
      exact hPc v
  obtain ⟨c, hc, hp⟩ := hG L' hsz hHall'
  exact ⟨fun w => c (f w), fun w => by rw [← hL'f]; exact hc (f w),
    fun a b hab => hp _ _ (f.map_rel_iff.2 hab)⟩

lemma hallGood_of_embedding {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) {m : ℕ}
    (h : HallGood G m) : HallGood H m := by
  by_contra h'
  exact hallBad_of_induced f h' h

lemma hallGood_iff_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    HallGood G m ↔ HallGood H m :=
  ⟨hallGood_of_embedding e.symm.toRelEmbedding, hallGood_of_embedding e.toRelEmbedding⟩

lemma hallNumber_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : hallNumber G = hallNumber H := by
  unfold hallNumber
  congr 1
  ext m
  exact and_congr_right fun _ => hallGood_iff_of_iso e m


/-! ## The graphs -/

section Graphs

variable {k s : ℕ}

/-- The `k`-star `S_{k,s} = K_k ∨ sK_1`: the `inl` vertices form the clique `K_k`. -/
def kStar (k s : ℕ) : SimpleGraph (Fin k ⊕ Fin s) where
  Adj u v := u ≠ v ∧ (u.isLeft ∨ v.isLeft)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma kStar_adj {u v : Fin k ⊕ Fin s} :
    (kStar k s).Adj u v ↔ u ≠ v ∧ (u.isLeft ∨ v.isLeft) := Iff.rfl

lemma kStar_adj_inl_inl {a b : Fin k} : (kStar k s).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := by
  rw [kStar_adj]; simp

lemma kStar_adj_inl_inr {a : Fin k} {b : Fin s} : (kStar k s).Adj (Sum.inl a) (Sum.inr b) := by
  rw [kStar_adj]; simp

lemma kStar_adj_inr_inl {a : Fin s} {b : Fin k} : (kStar k s).Adj (Sum.inr a) (Sum.inl b) := by
  rw [kStar_adj]; simp

lemma kStar_not_adj_inr_inr {a b : Fin s} : ¬ (kStar k s).Adj (Sum.inr a) (Sum.inr b) := by
  rw [kStar_adj]; simp

/-- `S_{k,s}` on `Fin (k + s)`: vertices `< k` form the clique. -/
def starFin (k s : ℕ) : SimpleGraph (Fin (k + s)) where
  Adj u v := u.val ≠ v.val ∧ (u.val < k ∨ v.val < k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma starFin_adj {u v : Fin (k + s)} :
    (starFin k s).Adj u v ↔ u.val ≠ v.val ∧ (u.val < k ∨ v.val < k) := Iff.rfl

/-- `kStar k s ≃g starFin k s` via `finSumFinEquiv`. -/
def kStarIso (k s : ℕ) : kStar k s ≃g starFin k s where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    rw [starFin_adj]
    rcases u with a | a <;> rcases v with b | b
    · rw [kStar_adj_inl_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
        Fin.val_castAdd, Fin.val_castAdd]
      omega
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd]
      exact iff_of_true (by omega) kStar_adj_inl_inr
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_castAdd,
        Fin.val_natAdd]
      exact iff_of_true (by omega) kStar_adj_inr_inl
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_natAdd]
      exact iff_of_false (by omega) kStar_not_adj_inr_inr

/-- `S_{k,s}` is an induced subgraph of `S_{k,s'}` for `s ≤ s'`. -/
def starFinEmb {s' : ℕ} (h : s ≤ s') : starFin k s ↪g starFin k s' where
  toFun := Fin.castLE (by omega)
  inj' := Fin.castLE_injective _
  map_rel_iff' := Iff.rfl

/-- `F_k = K_{k-1} ∨ P_4 = P_{k+3}^k`: `i ~ j` iff `0 < |i - j| ≤ k`. The universal clique is
`{2, …, k}` and the induced path is `0 - 1 - (k+1) - (k+2)`. -/
def F_k (k : ℕ) : SimpleGraph (Fin (k + 3)) where
  Adj u v := u.val ≠ v.val ∧ u.val ≤ v.val + k ∧ v.val ≤ u.val + k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma fk_adj {u v : Fin (k + 3)} :
    (F_k k).Adj u v ↔ u.val ≠ v.val ∧ u.val ≤ v.val + k ∧ v.val ≤ u.val + k := Iff.rfl

end Graphs

/-! ## `k`-trees -/

section KTrees

variable {k n : ℕ}

/-- `G` on `Fin n` plus the vertex `Fin.last n` joined to `C`. -/
def addVertex (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (∃ a b, u = a.castSucc ∧ v = b.castSucc ∧ G.Adj a b) ∨
    (∃ a ∈ C, u = Fin.last n ∧ v = a.castSucc) ∨ (∃ a ∈ C, u = a.castSucc ∧ v = Fin.last n)
  symm := ⟨fun u v h => by
    rcases h with ⟨a, b, rfl, rfl, h⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩
    · exact Or.inl ⟨b, a, rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inr ⟨a, ha, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨a, b, rfl, h1, h⟩ | ⟨a, -, rfl, h1⟩ | ⟨a, -, rfl, h1⟩
    · rw [Fin.castSucc_inj] at h1
      rw [h1] at h
      exact G.irrefl h
    · exact Fin.castSucc_ne_last a h1.symm
    · exact Fin.castSucc_ne_last a h1⟩

lemma last_ne_castSucc (a : Fin n) : Fin.last n ≠ a.castSucc := (Fin.castSucc_ne_last a).symm

variable {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

@[simp] lemma addVertex_adj_cc {a b : Fin n} :
    (addVertex G C).Adj a.castSucc b.castSucc ↔ G.Adj a b := by
  constructor
  · rintro (⟨a', b', h1, h2, h⟩ | ⟨c, -, h1, -⟩ | ⟨c, -, -, h2⟩)
    · rw [Fin.castSucc_inj] at h1 h2
      rw [h1, h2]
      exact h
    · exact absurd h1 (Fin.castSucc_ne_last a)
    · exact absurd h2 (Fin.castSucc_ne_last b)
  · intro h
    exact Or.inl ⟨a, b, rfl, rfl, h⟩

@[simp] lemma addVertex_adj_lc {a : Fin n} :
    (addVertex G C).Adj (Fin.last n) a.castSucc ↔ a ∈ C := by
  constructor
  · rintro (⟨a', b', h1, -, -⟩ | ⟨c, hc, -, h2⟩ | ⟨c, -, h1, -⟩)
    · exact absurd h1.symm (Fin.castSucc_ne_last a')
    · rw [Fin.castSucc_inj] at h2
      rw [h2]
      exact hc
    · exact absurd h1.symm (Fin.castSucc_ne_last c)
  · intro h
    exact Or.inr (Or.inl ⟨a, h, rfl, rfl⟩)

@[simp] lemma addVertex_adj_cl {a : Fin n} :
    (addVertex G C).Adj a.castSucc (Fin.last n) ↔ a ∈ C := by
  rw [SimpleGraph.adj_comm]
  exact addVertex_adj_lc

@[simp] lemma addVertex_not_adj_ll : ¬ (addVertex G C).Adj (Fin.last n) (Fin.last n) :=
  (addVertex G C).irrefl

/-- The old graph is an induced subgraph of the new one. -/
def castSuccHom (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : G ↪g addVertex G C where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective n
  map_rel_iff' := by
    intro a b
    exact addVertex_adj_cc

/-- `k`-trees: `K_{k+1}`, then repeatedly a new vertex joined to a `k`-clique; closed under
relabelling. -/
inductive IsKTree (k : ℕ) : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  | base : IsKTree k (⊤ : SimpleGraph (Fin (k + 1)))
  | step {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n)) (hG : IsKTree k G)
      (hC : C.card = k) (hCl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) : IsKTree k (addVertex G C)
  | relabel {n : ℕ} {G H : SimpleGraph (Fin n)} (hG : IsKTree k G) (e : G ≃g H) : IsKTree k H

lemma top_eq_addVertex (m : ℕ) :
    (⊤ : SimpleGraph (Fin (m + 1))) = addVertex (⊤ : SimpleGraph (Fin m)) Finset.univ := by
  ext u v
  rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl <;>
  rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl <;>
  simp [Fin.castSucc_ne_last, last_ne_castSucc]

/-- Greedy step: a vertex with fewer than `d` neighbours can always be coloured. -/
lemma colorable_addVertex {d : ℕ} (hC : C.card < d)
    (hG : ∀ L : Fin n → Finset ℕ, (∀ v, d ≤ (L v).card) → IsListColorable G L) :
    ∀ L : Fin (n + 1) → Finset ℕ, (∀ v, d ≤ (L v).card) → IsListColorable (addVertex G C) L := by
  intro L hL
  obtain ⟨c, hc, hp⟩ := hG (fun a => L a.castSucc) (fun a => hL _)
  obtain ⟨σ, hσL, hσC⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := C.image c) (t := L (Fin.last n))
    (lt_of_le_of_lt Finset.card_image_le (lt_of_lt_of_le hC (hL _)))
  refine ⟨Fin.snoc (α := fun _ => ℕ) c σ, fun v => ?_, fun u v huv => ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last v with ⟨a, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact hc a
    · simp only [Fin.snoc_last]
      exact hσL
  · rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact hp a b (addVertex_adj_cc.1 huv)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      intro h
      apply hσC
      rw [← h]
      exact Finset.mem_image_of_mem c (addVertex_adj_cl.1 huv)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      intro h
      apply hσC
      rw [h]
      exact Finset.mem_image_of_mem c (addVertex_adj_lc.1 huv)
    · exact absurd huv addVertex_not_adj_ll

lemma top_colorable : ∀ m d : ℕ, m ≤ d → ∀ L : Fin m → Finset ℕ, (∀ v, d ≤ (L v).card) →
    IsListColorable (⊤ : SimpleGraph (Fin m)) L
  | 0, _, _, _, _ => ⟨fun v => v.elim0, fun v => v.elim0, fun u => u.elim0⟩
  | m + 1, d, h, L, hL => by
    rw [top_eq_addVertex]
    exact colorable_addVertex (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      (top_colorable m d (by omega)) L hL

/-- Every `k`-tree is `(k + 1)`-choosable (degeneracy). -/
theorem IsKTree.colorable {G : SimpleGraph (Fin n)} (hG : IsKTree k G) :
    ∀ L : Fin n → Finset ℕ, (∀ v, k + 1 ≤ (L v).card) → IsListColorable G L := by
  induction hG with
  | base => exact top_colorable (k + 1) (k + 1) le_rfl
  | step _ _ hC _ ih => exact colorable_addVertex (by omega) ih
  | relabel _ e ih => exact colorable_of_iso e ih

/-- Every `k`-tree contains `K_{k+1}`. -/
lemma IsKTree.exists_clique {G : SimpleGraph (Fin n)} (hG : IsKTree k G) :
    ∃ g : Fin (k + 1) → Fin n, ∀ a b, a ≠ b → G.Adj (g a) (g b) := by
  induction hG with
  | base => exact ⟨id, fun a b h => (SimpleGraph.top_adj a b).2 h⟩
  | step _ _ _ _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨fun a => (g a).castSucc, fun a b h => addVertex_adj_cc.2 (hg a b h)⟩
  | relabel _ e ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨fun a => e (g a), fun a b h => e.map_rel_iff.2 (hg a b h)⟩

/-- **`ch(G) = k + 1`** for every `k`-tree. -/
theorem ktree_choosability {G : SimpleGraph (Fin n)} (hG : IsKTree k G) :
    choosability G = k + 1 := by
  obtain ⟨g, hg⟩ := hG.exists_clique
  have h1 : choosability G ≤ k + 1 := Nat.sInf_le hG.colorable
  refine le_antisymm h1 (le_csInf ⟨k + 1, hG.colorable⟩ fun m hm => ?_)
  by_contra hlt
  obtain ⟨c, hc, hp⟩ := hm (fun _ => Finset.range k) (fun _ => by rw [Finset.card_range]; omega)
  have h2 := not_mem_of_clique (fun a : Fin k => g a.castSucc)
    (fun a b hab => hg _ _ (fun h => hab (Fin.castSucc_injective _ h))) c hp (Finset.range k)
    (fun a => hc _) (by simp) (g (Fin.last k)) (fun a => hg _ _ (Fin.castSucc_ne_last a).symm)
  exact h2 (hc _)

end KTrees

/-! ## `k`-stars -/

section Stars

variable {k n : ℕ}

/-- `G` is a `k`-star: some `k`-set `Q` such that `u ~ v` iff `u ≠ v` and one of them is in `Q`. -/
def IsKStar {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ Q : Finset V, Q.card = k ∧ ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u ∈ Q ∨ v ∈ Q)

theorem IsKStar.nonempty_iso {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} (h : IsKStar k G) (hs : Fintype.card V = k + s) : Nonempty (G ≃g kStar k s) := by
  obtain ⟨Q, hQ, hadj⟩ := h
  have e1 : {v // v ∈ Q} ≃ Fin k := Q.equivFinOfCardEq hQ
  have e2 : {v // ¬ v ∈ Q} ≃ Fin s := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hQ, hs]; omega)
  let e : V ≃ Fin k ⊕ Fin s := (Equiv.sumCompl (fun v => v ∈ Q)).symm.trans (Equiv.sumCongr e1 e2)
  have hl : ∀ v, (e v).isLeft = true ↔ v ∈ Q := by
    intro v
    by_cases hv : v ∈ Q
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hv, hv]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hv, hv]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  rw [kStar_adj, hadj u v, hl u, hl v, ne_eq, ne_eq, e.apply_eq_iff_eq]

lemma IsKStar.of_iso {V W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsKStar k G) : IsKStar k H := by
  obtain ⟨Q, hQ, hadj⟩ := h
  have hmem : ∀ w, w ∈ Q.image e ↔ e.symm w ∈ Q := fun w => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hw
      exact ⟨e.symm w, hw, by simp⟩
  refine ⟨Q.image e, by rw [Finset.card_image_of_injective _ e.injective, hQ], fun u v => ?_⟩
  rw [hmem, hmem, ← e.symm.map_rel_iff, hadj, ne_eq, ne_eq, e.symm.injective.eq_iff]

/-- Adjacency in `addVertex G C` when `G` is a star with centre `Q`. -/
lemma addVertex_adj_star {G : SimpleGraph (Fin n)} {Q C : Finset (Fin n)}
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a ∈ Q ∨ b ∈ Q)) (u v : Fin (n + 1)) :
    (addVertex G C).Adj u v ↔ u ≠ v ∧ (((∃ a ∈ Q, u = a.castSucc) ∧ v ≠ Fin.last n) ∨
      ((∃ a ∈ Q, v = a.castSucc) ∧ u ≠ Fin.last n) ∨ (u = Fin.last n ∧ ∃ a ∈ C, v = a.castSucc) ∨
      (v = Fin.last n ∧ ∃ a ∈ C, u = a.castSucc)) := by
  rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl <;>
  rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl <;>
  simp [hG, Fin.castSucc_ne_last, last_ne_castSucc]

/-- Joining a new vertex to the centre of a star gives a larger star. -/
lemma isKStar_addVertex {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)} (hQ : Q.card = k)
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a ∈ Q ∨ b ∈ Q)) : IsKStar k (addVertex G Q) := by
  refine ⟨Q.map Fin.castSuccEmb, by rw [Finset.card_map, hQ], fun u v => ?_⟩
  rw [addVertex_adj_star hG]
  rcases Fin.eq_castSucc_or_eq_last u with ⟨a, rfl⟩ | rfl <;>
  rcases Fin.eq_castSucc_or_eq_last v with ⟨b, rfl⟩ | rfl <;>
  simp [Fin.castSucc_ne_last, last_ne_castSucc]

lemma isKStar_top : IsKStar k (⊤ : SimpleGraph (Fin (k + 1))) := by
  rw [top_eq_addVertex]
  exact isKStar_addVertex (by simp) (fun u v => by simp)

/-- For every `n ≥ k + 1` there is a `k`-tree on `Fin n` that is a `k`-star. -/
theorem exists_star_ktree (k : ℕ) :
    ∀ n, k + 1 ≤ n → ∃ G : SimpleGraph (Fin n), IsKTree k G ∧ IsKStar k G := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨⊤, IsKTree.base, isKStar_top⟩
  | succ n _ ih =>
    obtain ⟨G, hGt, Q, hQ, hG⟩ := ih
    exact ⟨addVertex G Q, IsKTree.step Q hGt hQ (fun a ha b _ hab => (hG a b).2 ⟨hab, Or.inl ha⟩),
      isKStar_addVertex hQ hG⟩

/-- `S_{k,s}` is a `k`-tree (up to relabelling) for `s ≥ 1`. -/
theorem kStar_is_ktree {s : ℕ} (hs : 1 ≤ s) :
    ∃ G : SimpleGraph (Fin (k + s)), IsKTree k G ∧ Nonempty (G ≃g kStar k s) := by
  obtain ⟨G, hGt, hGs⟩ := exists_star_ktree k (k + s) (by omega)
  exact ⟨G, hGt, hGs.nonempty_iso (by rw [Fintype.card_fin])⟩

lemma kStar_colorable {s : ℕ} (hs : 1 ≤ s) :
    ∀ L : Fin k ⊕ Fin s → Finset ℕ, (∀ v, k + 1 ≤ (L v).card) → IsListColorable (kStar k s) L := by
  obtain ⟨G, hGt, ⟨e⟩⟩ := kStar_is_ktree (k := k) hs
  exact colorable_of_iso e hGt.colorable

end Stars


/-! ## Structure: every `k`-tree is a star or contains an induced `F_k` -/

section Structure

variable {k n : ℕ}

/-- The map `F_k → addVertex G C`: `0 ↦ l`, `1 ↦ q`, `2..k ↦ d`, `k+1 ↦ x`, `k+2 ↦` new vertex. -/
def fkMap (k : ℕ) (l q x : Fin n) (d : ℕ → Fin n) (i : Fin (k + 3)) : Fin (n + 1) :=
  if i.val = 0 then l.castSucc else if i.val = 1 then q.castSucc
  else if i.val = k + 1 then x.castSucc else if i.val = k + 2 then Fin.last n
  else (d (i.val - 2)).castSucc

lemma fkMap_spec (_hk : 1 ≤ k) (l q x : Fin n) (d : ℕ → Fin n) (i : Fin (k + 3)) :
    (i.val = 0 ∧ fkMap k l q x d i = l.castSucc) ∨ (i.val = 1 ∧ fkMap k l q x d i = q.castSucc) ∨
    (i.val = k + 1 ∧ fkMap k l q x d i = x.castSucc) ∨
    (i.val = k + 2 ∧ fkMap k l q x d i = Fin.last n) ∨
    (2 ≤ i.val ∧ i.val ≤ k ∧ fkMap k l q x d i = (d (i.val - 2)).castSucc) := by
  unfold fkMap
  split_ifs with h0 h1 h2 h3
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))

lemma fkMap_props (hk : 1 ≤ k) {Q C : Finset (Fin n)} {l q x : Fin n} {d : ℕ → Fin n}
    (hq : q ∈ Q) (hx : x ∉ Q) (hl : l ∉ Q) (hlx : l ≠ x)
    (hC : ∀ y, y ∈ C ↔ y = x ∨ (y ∈ Q ∧ y ≠ q))
    (hd : ∀ a, a < k - 1 → d a ∈ Q ∧ d a ≠ q) (i : Fin (k + 3)) :
    (fkMap k l q x d i = l.castSucc ↔ i.val = 0) ∧
    (fkMap k l q x d i = Fin.last n ↔ i.val = k + 2) ∧
    ((∃ a ∈ Q, fkMap k l q x d i = a.castSucc) ↔ (i.val = 1 ∨ (2 ≤ i.val ∧ i.val ≤ k))) ∧
    ((∃ a ∈ C, fkMap k l q x d i = a.castSucc) ↔
      (i.val = k + 1 ∨ (2 ≤ i.val ∧ i.val ≤ k))) := by
  have hlq : l ≠ q := fun h => hl (h ▸ hq)
  have hlC : l ∉ C := fun h => by
    rcases (hC l).1 h with h' | ⟨h', -⟩
    · exact hlx h'
    · exact hl h'
  have hqC : q ∉ C := fun h => by
    rcases (hC q).1 h with h' | ⟨-, h'⟩
    · exact hx (h' ▸ hq)
    · exact h' rfl
  have hxC : x ∈ C := (hC x).2 (Or.inl rfl)
  rcases fkMap_spec hk l q x d i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ |
    ⟨hi1, hi2, ei⟩ <;> rw [ei]
  · refine ⟨iff_of_true rfl hi, iff_of_false (Fin.castSucc_ne_last _) (by omega),
      iff_of_false ?_ (by omega), iff_of_false ?_ (by omega)⟩
    · rintro ⟨a, ha, h⟩
      rw [Fin.castSucc_inj] at h
      exact hl (h ▸ ha)
    · rintro ⟨a, ha, h⟩
      rw [Fin.castSucc_inj] at h
      exact hlC (h ▸ ha)
  · refine ⟨iff_of_false (fun h => hlq (Fin.castSucc_inj.1 h).symm) (by omega),
      iff_of_false (Fin.castSucc_ne_last _) (by omega), iff_of_true ⟨q, hq, rfl⟩ (by omega),
      iff_of_false ?_ (by omega)⟩
    rintro ⟨a, ha, h⟩
    rw [Fin.castSucc_inj] at h
    exact hqC (h ▸ ha)
  · refine ⟨iff_of_false (fun h => hlx (Fin.castSucc_inj.1 h).symm) (by omega),
      iff_of_false (Fin.castSucc_ne_last _) (by omega), iff_of_false ?_ (by omega),
      iff_of_true ⟨x, hxC, rfl⟩ (by omega)⟩
    rintro ⟨a, ha, h⟩
    rw [Fin.castSucc_inj] at h
    exact hx (h ▸ ha)
  · refine ⟨iff_of_false (fun h => Fin.castSucc_ne_last l h.symm) (by omega), iff_of_true rfl hi,
      iff_of_false ?_ (by omega), iff_of_false ?_ (by omega)⟩
    · rintro ⟨a, -, h⟩
      exact Fin.castSucc_ne_last a h.symm
    · rintro ⟨a, -, h⟩
      exact Fin.castSucc_ne_last a h.symm
  · obtain ⟨hdQ, hdq⟩ := hd (i.val - 2) (by omega)
    refine ⟨iff_of_false (fun h => hl ((Fin.castSucc_inj.1 h) ▸ hdQ)) (by omega),
      iff_of_false (Fin.castSucc_ne_last _) (by omega), iff_of_true ⟨_, hdQ, rfl⟩ (by omega),
      iff_of_true ⟨_, (hC _).2 (Or.inr ⟨hdQ, hdq⟩), rfl⟩ (by omega)⟩

lemma fkMap_injective (hk : 1 ≤ k) {Q C : Finset (Fin n)} {l q x : Fin n} {d : ℕ → Fin n}
    (hq : q ∈ Q) (hx : x ∉ Q) (hl : l ∉ Q) (hlx : l ≠ x)
    (hC : ∀ y, y ∈ C ↔ y = x ∨ (y ∈ Q ∧ y ≠ q))
    (hd : ∀ a, a < k - 1 → d a ∈ Q ∧ d a ≠ q)
    (hdinj : ∀ a b, a < k - 1 → b < k - 1 → d a = d b → a = b) :
    Function.Injective (fkMap k l q x d) := by
  intro i j hij
  have pi := fkMap_props hk hq hx hl hlx hC hd i
  have pj := fkMap_props hk hq hx hl hlx hC hd j
  rw [hij] at pi
  have e1 := pi.1.symm.trans pj.1
  have e2 := pi.2.1.symm.trans pj.2.1
  have e3 := pi.2.2.1.symm.trans pj.2.2.1
  have e4 := pi.2.2.2.symm.trans pj.2.2.2
  by_cases hD : 2 ≤ i.val ∧ i.val ≤ k
  · have ei : fkMap k l q x d i = (d (i.val - 2)).castSucc := by
      rcases fkMap_spec hk l q x d i with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · exact h.2.2
    have ej : fkMap k l q x d j = (d (j.val - 2)).castSucc := by
      rcases fkMap_spec hk l q x d j with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · exact h.2.2
    rw [ei, ej, Fin.castSucc_inj] at hij
    have := hdinj _ _ (by omega) (by omega) hij
    omega
  · omega

/-- `F_k` embeds in `G + v` when `G` is a star with centre `Q` and `v` is joined to
`Q - q + x`, provided a second leaf `l` exists. -/
theorem fk_embedding (hk : 1 ≤ k) {G : SimpleGraph (Fin n)} {Q C : Finset (Fin n)}
    (hQ : Q.card = k) (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a ∈ Q ∨ b ∈ Q)) {q x l : Fin n}
    (hq : q ∈ Q) (hx : x ∉ Q) (hl : l ∉ Q) (hlx : l ≠ x)
    (hC : ∀ y, y ∈ C ↔ y = x ∨ (y ∈ Q ∧ y ≠ q)) : Nonempty (F_k k ↪g addVertex G C) := by
  have hD : (Q.erase q).card = k - 1 := by rw [Finset.card_erase_of_mem hq, hQ]
  let e := (Q.erase q).orderEmbOfFin hD
  let d : ℕ → Fin n := fun a => if h : a < k - 1 then e ⟨a, h⟩ else q
  have hd : ∀ a, a < k - 1 → d a ∈ Q ∧ d a ≠ q := fun a ha => by
    have hmem := (Q.erase q).orderEmbOfFin_mem hD ⟨a, ha⟩
    simp only [d, dif_pos ha]
    exact ⟨Finset.mem_of_mem_erase hmem, Finset.ne_of_mem_erase hmem⟩
  have hdinj : ∀ a b, a < k - 1 → b < k - 1 → d a = d b → a = b := fun a b ha hb h => by
    simp only [d, dif_pos ha, dif_pos hb] at h
    exact congrArg Fin.val (e.injective h)
  have hinj := fkMap_injective hk hq hx hl hlx hC hd hdinj
  refine ⟨⟨⟨fkMap k l q x d, hinj⟩, fun {i j} => ?_⟩⟩
  show (addVertex G C).Adj (fkMap k l q x d i) (fkMap k l q x d j) ↔ (F_k k).Adj i j
  have pi := fkMap_props hk hq hx hl hlx hC hd i
  have pj := fkMap_props hk hq hx hl hlx hC hd j
  rw [addVertex_adj_star hG, fk_adj]
  simp only [ne_eq, hinj.eq_iff, pi.2.1, pj.2.1, pi.2.2.1, pj.2.2.1, pi.2.2.2, pj.2.2.2]
  omega

/-- One construction step preserves "star or contains `F_k`" when the old graph is a star. -/
lemma step_dichotomy (hk : 1 ≤ k) {G : SimpleGraph (Fin n)} (hstar : IsKStar k G)
    (C : Finset (Fin n)) (hC : C.card = k) (hCl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) :
    IsKStar k (addVertex G C) ∨ Nonempty (F_k k ↪g addVertex G C) := by
  obtain ⟨Q, hQ, hG⟩ := hstar
  by_cases hCQ : C ⊆ Q
  · have hCeq : C = Q := Finset.eq_of_subset_of_card_le hCQ (by rw [hC, hQ])
    rw [hCeq]
    exact Or.inl (isKStar_addVertex hQ hG)
  obtain ⟨x, hxC, hxQ⟩ := Finset.not_subset.1 hCQ
  have hCx : ∀ y ∈ C, y ≠ x → y ∈ Q := fun y hy hyx => by
    rcases ((hG y x).1 (hCl y hy x hxC hyx)).2 with h' | h'
    · exact h'
    · exact absurd h' hxQ
  obtain ⟨q, hqQ, hqC'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := C.erase x) (t := Q)
    (by rw [Finset.card_erase_of_mem hxC, hC, hQ]; omega)
  have hqC : q ∉ C := fun h => hqC' (Finset.mem_erase.2 ⟨fun hqx => hxQ (hqx ▸ hqQ), h⟩)
  have hD : C.erase x = Q.erase q := Finset.eq_of_subset_of_card_le
    (fun y hy => Finset.mem_erase.2 ⟨fun hyq => hqC (hyq ▸ Finset.mem_of_mem_erase hy),
      hCx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)⟩)
    (by rw [Finset.card_erase_of_mem hqQ, Finset.card_erase_of_mem hxC, hC, hQ])
  have hC' : ∀ y, y ∈ C ↔ y = x ∨ (y ∈ Q ∧ y ≠ q) := fun y => by
    constructor
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · have h' : y ∈ Q.erase q := by rw [← hD]; exact Finset.mem_erase.2 ⟨hyx, hy⟩
        exact Or.inr ⟨Finset.mem_of_mem_erase h', Finset.ne_of_mem_erase h'⟩
    · rintro (h | ⟨hyQ, hyq⟩)
      · rw [h]; exact hxC
      · have h' : y ∈ C.erase x := by rw [hD]; exact Finset.mem_erase.2 ⟨hyq, hyQ⟩
        exact Finset.mem_of_mem_erase h'
  by_cases hl : ∃ l, l ∉ Q ∧ l ≠ x
  · obtain ⟨l, hlQ, hlx⟩ := hl
    exact Or.inr (fk_embedding hk hQ hG hqQ hxQ hlQ hlx hC')
  · have hl' : ∀ y, y ∉ Q → y = x := fun y hy => by
      by_contra hyx
      exact hl ⟨y, hy, hyx⟩
    have hmemC : ∀ y, y ∈ C ∨ y = q := fun y => by
      by_cases hyQ : y ∈ Q
      · by_cases hyq : y = q
        · exact Or.inr hyq
        · exact Or.inl ((hC' y).2 (Or.inr ⟨hyQ, hyq⟩))
      · exact Or.inl ((hC' y).2 (Or.inl (hl' y hyQ)))
    have hmemQ : ∀ y, y ∈ Q ∨ y = x := fun y => by
      by_cases hyQ : y ∈ Q
      · exact Or.inl hyQ
      · exact Or.inr (hl' y hyQ)
    refine Or.inl (isKStar_addVertex hC fun u v => ?_)
    rw [hG u v]
    constructor
    · rintro ⟨huv, -⟩
      refine ⟨huv, ?_⟩
      rcases hmemC u with h | h
      · exact Or.inl h
      · rcases hmemC v with h' | h'
        · exact Or.inr h'
        · exact absurd (h.trans h'.symm) huv
    · rintro ⟨huv, -⟩
      refine ⟨huv, ?_⟩
      rcases hmemQ u with h | h
      · exact Or.inl h
      · rcases hmemQ v with h' | h'
        · exact Or.inr h'
        · exact absurd (h.trans h'.symm) huv

lemma IsKTree.star_or_fk (hk : 1 ≤ k) {G : SimpleGraph (Fin n)} (hG : IsKTree k G) :
    IsKStar k G ∨ Nonempty (F_k k ↪g G) := by
  induction hG with
  | base => exact Or.inl isKStar_top
  | step C _ hC hCl ih =>
    rcases ih with h | hf
    · exact step_dichotomy hk h C hC hCl
    · obtain ⟨f⟩ := hf
      exact Or.inr ⟨f.trans (castSuccHom _ C)⟩
  | relabel _ e ih =>
    rcases ih with h | hf
    · exact Or.inl (h.of_iso e)
    · obtain ⟨f⟩ := hf
      exact Or.inr ⟨f.trans e.toRelEmbedding⟩

/-- **Structure dichotomy.** Every `k`-tree on `n` vertices is isomorphic to `S_{k,n-k}` or
contains an induced `F_k`. -/
theorem ktree_dichotomy (hk : 1 ≤ k) {G : SimpleGraph (Fin n)} (hG : IsKTree k G) :
    Nonempty (G ≃g kStar k (n - k)) ∨ Nonempty (F_k k ↪g G) := by
  rcases hG.star_or_fk hk with h | h
  · left
    obtain ⟨Q, hQ, -⟩ := id h
    have hle := Finset.card_le_univ Q
    exact h.nonempty_iso (by rw [Fintype.card_fin] at hle ⊢; omega)
  · exact Or.inr h

/-- A `k`-tree on `k + 3` vertices containing `F_k`. -/
lemma exists_ktree_fk (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (k + 2 + 1)), IsKTree k G ∧ Nonempty (F_k k ↪g G) := by
  obtain ⟨G, hGt, Q, hQ, hG⟩ := exists_star_ktree k (k + 2) (by omega)
  have hcompl : Qᶜ.card = 2 := by rw [Finset.card_compl, hQ, Fintype.card_fin]; omega
  obtain ⟨x, l, hxl, hxlQ⟩ := Finset.card_eq_two.1 hcompl
  have hx : x ∉ Q := Finset.mem_compl.1 (by rw [hxlQ]; simp)
  have hl : l ∉ Q := Finset.mem_compl.1 (by rw [hxlQ]; simp)
  obtain ⟨q, hq⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hC : ∀ y, y ∈ insert x (Q.erase q) ↔ y = x ∨ (y ∈ Q ∧ y ≠ q) := fun y => by
    rw [Finset.mem_insert, Finset.mem_erase]
    tauto
  have hCcard : (insert x (Q.erase q)).card = k := by
    rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hq, hQ]
    omega
  have hCcl : ∀ a ∈ insert x (Q.erase q), ∀ b ∈ insert x (Q.erase q), a ≠ b → G.Adj a b :=
    fun a ha b hb hab => by
      rw [hG]
      refine ⟨hab, ?_⟩
      rcases (hC a).1 ha with h | ⟨haQ, -⟩
      · rcases (hC b).1 hb with h' | ⟨hbQ, -⟩
        · exact absurd (h.trans h'.symm) hab
        · exact Or.inr hbQ
      · exact Or.inl haQ
  exact ⟨_, IsKTree.step _ hGt hCcard hCcl, fk_embedding hk hQ hG hq hx hl hxl.symm hC⟩

end Structure


/-! ## The basis lemma for transversal matroids -/

section Basis

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Images of systems of distinct representatives of `A` (bases of its transversal matroid). -/
noncomputable def bases (A : Fin k → Finset α) : Finset (Finset α) :=
  (@Finset.filter _ Function.Injective (Classical.decPred _) (Fintype.piFinset A)).image
    (fun f => Finset.univ.image f)

lemma mem_bases {A : Fin k → Finset α} {C : Finset α} :
    C ∈ bases A ↔ ∃ f : Fin k → α, (Function.Injective f ∧ ∀ i, f i ∈ A i) ∧
      Finset.univ.image f = C := by
  classical
  unfold bases
  simp only [Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, ⟨hfA, hfinj⟩, hf⟩
    exact ⟨f, ⟨hfinj, hfA⟩, hf⟩
  · rintro ⟨f, ⟨hfinj, hfA⟩, hf⟩
    exact ⟨f, ⟨hfA, hfinj⟩, hf⟩

lemma image_update {f : Fin k → α} (hf : Function.Injective f) (j : Fin k) {y : α} :
    Finset.univ.image (Function.update f j y) = insert y ((Finset.univ.image f).erase (f j)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hij : i = j
    · rw [hij, Function.update_self]
      exact Or.inl rfl
    · rw [Function.update_of_ne hij]
      exact Or.inr ⟨fun h => hij (hf h), i, rfl⟩
  · rintro (rfl | ⟨hne, i, rfl⟩)
    · exact ⟨j, Function.update_self _ _ _⟩
    · have hij : i ≠ j := fun h => hne (congrArg f h)
      exact ⟨i, Function.update_of_ne hij _ _⟩

lemma update_injective {f : Fin k → α} (hf : Function.Injective f) (j : Fin k) {y : α}
    (hy : y ∉ Finset.univ.image f) : Function.Injective (Function.update f j y) := by
  intro a b hab
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hab.symm⟩) hy
  · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
    exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ _, hab⟩) hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hf hab

/-- Indices reachable from `e` within `n` steps of an alternating chain w.r.t. the SDR `b`. -/
def reach (A : Fin k → Finset α) (b : Fin k → α) (e : α) : ℕ → Set (Fin k)
  | 0 => {i | e ∈ A i}
  | n + 1 => reach A b e n ∪ {j | ∃ i ∈ reach A b e n, b i ∈ A j}

omit [DecidableEq α] in
lemma reach_zero (A : Fin k → Finset α) (b : Fin k → α) (e : α) :
    reach A b e 0 = {i | e ∈ A i} := rfl

omit [DecidableEq α] in
lemma reach_succ (A : Fin k → Finset α) (b : Fin k → α) (e : α) (n : ℕ) :
    reach A b e (n + 1) = reach A b e n ∪ {j | ∃ i ∈ reach A b e n, b i ∈ A j} := rfl

/-- `j` is reachable from `e`: `e ∈ A i₁`, `b i₁ ∈ A i₂`, …, ending at `j`. -/
def Reach (A : Fin k → Finset α) (b : Fin k → α) (e : α) (j : Fin k) : Prop :=
  ∃ i, e ∈ A i ∧ Relation.ReflTransGen (fun i j => b i ∈ A j) i j

omit [DecidableEq α] in
lemma reach_of_Reach {A : Fin k → Finset α} {b : Fin k → α} {e : α} {j : Fin k}
    (h : Reach A b e j) : ∃ n, j ∈ reach A b e n := by
  obtain ⟨i, hi, hij⟩ := h
  induction hij with
  | refl => exact ⟨0, by rw [reach_zero]; exact hi⟩
  | tail _ hst ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [reach_succ]; exact Set.mem_union_right _ ⟨_, hn, hst⟩⟩

/-- Shifting along an alternating chain: if `j` is reachable from `e ∉ B`, then
`B - b j + e` is a basis; the new SDR agrees with `b` off the reached indices. -/
lemma shift_aux {A : Fin k → Finset α} {b : Fin k → α} (hb : Function.Injective b)
    (hbA : ∀ i, b i ∈ A i) {e : α} (he : e ∉ Finset.univ.image b) :
    ∀ n, ∀ j ∈ reach A b e n, ∃ f : Fin k → α, (Function.Injective f ∧ ∀ i, f i ∈ A i) ∧
      Finset.univ.image f = insert e ((Finset.univ.image b).erase (b j)) ∧
      ∀ t ∉ reach A b e n, f t = b t := by
  have heb : ∀ t, e ≠ b t := fun t h => he (Finset.mem_image.2 ⟨t, Finset.mem_univ _, h.symm⟩)
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [reach_zero] at hj
    refine ⟨Function.update b j e, ⟨update_injective hb j he, fun i => ?_⟩, image_update hb j,
      fun t ht => ?_⟩
    · by_cases hij : i = j
      · rw [hij, Function.update_self]
        exact hj
      · rw [Function.update_of_ne hij]
        exact hbA i
    · have htj : t ≠ j := by
        rintro rfl
        exact ht (by rw [reach_zero]; exact hj)
      exact Function.update_of_ne htj _ _
  | succ n ih =>
    intro j hj
    by_cases hjn : j ∈ reach A b e n
    · obtain ⟨f, hf, himg, hfix⟩ := ih j hjn
      exact ⟨f, hf, himg, fun t ht => hfix t (fun h => ht (by
        rw [reach_succ]; exact Set.mem_union_left _ h))⟩
    · rw [reach_succ] at hj
      have hj' : ∃ i ∈ reach A b e n, b i ∈ A j := by
        rcases hj with h | h
        · exact absurd h hjn
        · exact h
      obtain ⟨i, hi, hbij⟩ := hj'
      obtain ⟨f, ⟨hfinj, hfA⟩, himg, hfix⟩ := ih i hi
      have hfj : f j = b j := hfix j hjn
      have hij : i ≠ j := by
        rintro rfl
        exact hjn hi
      have hbij' : b i ≠ b j := fun h => hij (hb h)
      have hbi : b i ∉ Finset.univ.image f := by
        rw [himg, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun h => heb i h.symm, fun h => h.1 rfl⟩
      refine ⟨Function.update f j (b i), ⟨update_injective hfinj j hbi, fun t => ?_⟩, ?_,
        fun t ht => ?_⟩
      · by_cases htj : t = j
        · rw [htj, Function.update_self]
          exact hbij
        · rw [Function.update_of_ne htj]
          exact hfA t
      · rw [image_update hfinj j, himg, hfj]
        ext a
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨h1, rfl | ⟨-, t, rfl⟩⟩)
          · exact Or.inr ⟨hbij', i, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, t, rfl⟩
        · rintro (rfl | ⟨h1, t, rfl⟩)
          · exact Or.inr ⟨heb j, Or.inl rfl⟩
          · by_cases hti : t = i
            · rw [hti]
              exact Or.inl rfl
            · exact Or.inr ⟨h1, Or.inr ⟨fun h => hti (hb h), t, rfl⟩⟩
      · have htj : t ≠ j := by
          rintro rfl
          exact ht (by rw [reach_succ]; exact Set.mem_union_right _ ⟨i, hi, hbij⟩)
        rw [Function.update_of_ne htj]
        exact hfix t (fun h => ht (by rw [reach_succ]; exact Set.mem_union_left _ h))

/-- **Basis lemma.** If `k` sets of size `≥ k` have SDRs with at least two different images,
they have at least `k + 1` different images. -/
theorem basis_lemma (A : Fin k → Finset α) (hA : ∀ i, k ≤ (A i).card)
    (h2 : 2 ≤ (bases A).card) : k + 1 ≤ (bases A).card := by
  classical
  obtain ⟨B, hB⟩ : (bases A).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, ⟨hbinj, hbA⟩, rfl⟩ := mem_bases.1 hB
  have hall : ∀ i, ∃ e, e ∉ Finset.univ.image b ∧ Reach A b e i := by
    by_contra hcon
    obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ e, e ∉ Finset.univ.image b → ¬ Reach A b e i := by
      by_contra h'
      exact hcon fun i => by
        by_contra h''
        exact h' ⟨i, fun e he hr => h'' ⟨e, he, hr⟩⟩
    let T : Finset (Fin k) :=
      Finset.univ.filter (fun i => ∀ e, e ∉ Finset.univ.image b → ¬ Reach A b e i)
    have hT : ∀ i ∈ T, A i ⊆ T.image b := by
      intro i hi a ha
      rw [Finset.mem_filter] at hi
      by_cases haB : a ∈ Finset.univ.image b
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 haB
        refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e he hj => ?_⟩, rfl⟩
        obtain ⟨i', hi', hrt⟩ := hj
        exact hi.2 e he ⟨i', hi', hrt.tail ha⟩
      · exact absurd ⟨i, ha, Relation.ReflTransGen.refl⟩ (hi.2 a haB)
    have hi₀T : i₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
    have hTcard : k ≤ T.card :=
      (hA i₀).trans ((Finset.card_le_card (hT i₀ hi₀T)).trans Finset.card_image_le)
    have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T
      (le_antisymm (Finset.card_le_univ T) (by rw [Fintype.card_fin]; exact hTcard))
    have hsub : ∀ i, A i ⊆ Finset.univ.image b := fun i => by
      have h' := hT i (by rw [hTuniv]; exact Finset.mem_univ i)
      exact h'.trans (Finset.image_subset_image (Finset.subset_univ _))
    have hone : ∀ C ∈ bases A, C = Finset.univ.image b := by
      intro C hC
      obtain ⟨f, ⟨hfinj, hfA⟩, rfl⟩ := mem_bases.1 hC
      exact Finset.eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hsub i (hfA i))
        (by rw [Finset.card_image_of_injective _ hbinj, Finset.card_image_of_injective _ hfinj])
    have : (bases A).card ≤ 1 :=
      Finset.card_le_one.2 fun C hC D hD => (hone C hC).trans (hone D hD).symm
    omega
  choose e he hReach using hall
  let Cb : Fin k → Finset α := fun i => insert (e i) ((Finset.univ.image b).erase (b i))
  have hCmem : ∀ i, Cb i ∈ bases A := fun i => by
    obtain ⟨n, hn⟩ := reach_of_Reach (hReach i)
    obtain ⟨f, hf, himg, -⟩ := shift_aux hbinj hbA (he i) n i hn
    exact mem_bases.2 ⟨f, hf, himg⟩
  have hCne : ∀ i, Cb i ≠ Finset.univ.image b := fun i h =>
    he i (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hCinj : Function.Injective Cb := by
    intro i j hij
    by_contra hne
    have h1 : b j ∈ Cb i := Finset.mem_insert_of_mem (Finset.mem_erase.2
      ⟨fun h => hne (hbinj h).symm, Finset.mem_image_of_mem b (Finset.mem_univ j)⟩)
    rw [hij] at h1
    rcases Finset.mem_insert.1 h1 with h | h
    · exact he j (by rw [← h]; exact Finset.mem_image_of_mem b (Finset.mem_univ j))
    · exact (Finset.mem_erase.1 h).1 rfl
  have hsubset : insert (Finset.univ.image b) (Finset.univ.image Cb) ⊆ bases A := by
    intro C hC
    rcases Finset.mem_insert.1 hC with h | h
    · rw [h]
      exact hB
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact hCmem i
  have hnot : Finset.univ.image b ∉ Finset.univ.image Cb := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact hCne i hi
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hCinj,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

end Basis


/-! ## Bad list assignments -/

section Gadgets

variable {k : ℕ}

/-! ### `F_k` at `k` -/

/-- Lists on `F_k`: `[0, k]` at positions `1` and `k + 1`, `[0, k)` elsewhere. -/
def fkList (k : ℕ) (v : Fin (k + 3)) : Finset ℕ :=
  if v.val = 1 ∨ v.val = k + 1 then Finset.range (k + 1) else Finset.range k

lemma mem_fkList {v : Fin (k + 3)} {σ : ℕ} :
    σ ∈ fkList k v ↔ σ < k ∨ ((v.val = 1 ∨ v.val = k + 1) ∧ σ = k) := by
  unfold fkList
  split_ifs <;> rw [Finset.mem_range] <;> omega

lemma fkList_card (v : Fin (k + 3)) : k ≤ (fkList k v).card := by
  unfold fkList
  split_ifs
  · rw [Finset.card_range]; omega
  · rw [Finset.card_range]

/-- A colouring of `F_k - v`. -/
def fkCol (k : ℕ) (v u : Fin (k + 3)) : ℕ :=
  if 2 ≤ u.val ∧ u.val ≤ k then
    (if 2 ≤ v.val ∧ v.val ≤ k ∧ u.val < v.val then u.val else u.val - 1)
  else if u.val = 0 then (if 2 ≤ v.val ∧ v.val ≤ k then 1 else 0)
  else if u.val = 1 then (if k + 1 ≤ v.val then k else 0)
  else if u.val = k + 1 then (if k + 1 ≤ v.val then 0 else k)
  else 0

lemma fkCol_mem (hk : 2 ≤ k) (v u : Fin (k + 3)) : fkCol k v u ∈ fkList k u := by
  rw [mem_fkList]
  unfold fkCol
  split_ifs <;> omega

lemma fkCol_proper (hk : 2 ≤ k) (v u w : Fin (k + 3)) (hu : u ≠ v) (hw : w ≠ v)
    (h : (F_k k).Adj u w) : fkCol k v u ≠ fkCol k v w := by
  rw [fk_adj] at h
  unfold fkCol
  split_ifs <;> omega

lemma fk_not_colorable (hk : 2 ≤ k) : ¬ IsListColorable (F_k k) (fkList k) := by
  rintro ⟨c, hc, hp⟩
  have key : ∀ (g : Fin k → Fin (k + 3)) (u : Fin (k + 3)),
      (∀ a b, a ≠ b → (F_k k).Adj (g a) (g b)) → (∀ a, (g a).val ≠ 1 ∧ (g a).val ≠ k + 1) →
      (∀ a, (F_k k).Adj u (g a)) → c u = k := by
    intro g u hcl hg hu
    have hP : ∀ a, c (g a) ∈ Finset.range k := fun a => by
      have h1 := mem_fkList.1 (hc (g a))
      have h2 := hg a
      rw [Finset.mem_range]
      omega
    have h1 := not_mem_of_clique g hcl c hp (Finset.range k) hP (by simp) u hu
    have h2 := mem_fkList.1 (hc u)
    rw [Finset.mem_range] at h1
    omega
  obtain ⟨g1, hg1⟩ : ∃ g : Fin k → Fin (k + 3),
      ∀ t, ((g t).val = 0 ∧ t.val = 0) ∨ ((g t).val = t.val + 1 ∧ t.val ≠ 0) :=
    ⟨fun t => ⟨if t.val = 0 then 0 else t.val + 1, by have := t.isLt; split_ifs <;> omega⟩,
      fun t => by
        by_cases h : t.val = 0
        · exact Or.inl ⟨by simp [h], h⟩
        · exact Or.inr ⟨by simp [h], h⟩⟩
  obtain ⟨g2, hg2⟩ : ∃ g : Fin k → Fin (k + 3),
      ∀ t, ((g t).val = k + 2 ∧ t.val + 1 = k) ∨ ((g t).val = t.val + 2 ∧ t.val + 1 ≠ k) :=
    ⟨fun t => ⟨if t.val + 1 = k then k + 2 else t.val + 2, by
        have := t.isLt; split_ifs <;> omega⟩,
      fun t => by
        by_cases h : t.val + 1 = k
        · exact Or.inl ⟨by simp [h], h⟩
        · exact Or.inr ⟨by simp [h], h⟩⟩
  obtain ⟨u1, hu1⟩ : ∃ u : Fin (k + 3), u.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u : Fin (k + 3), u.val = k + 1 := ⟨⟨k + 1, by omega⟩, rfl⟩
  have e1 := key g1 u1
    (fun a b hab => by rw [fk_adj]; have := hg1 a; have := hg1 b; omega)
    (fun a => by have := hg1 a; omega) (fun a => by rw [fk_adj]; have := hg1 a; omega)
  have e2 := key g2 u2
    (fun a b hab => by rw [fk_adj]; have := hg2 a; have := hg2 b; omega)
    (fun a => by have := hg2 a; omega) (fun a => by rw [fk_adj]; have := hg2 a; omega)
  exact hp u1 u2 (by rw [fk_adj]; omega) (e1.trans e2.symm)

lemma fk_satisfiesHall (hk : 2 ≤ k) : SatisfiesHall (F_k k) (fkList k) := by
  refine satisfiesHall_of (fun v => ⟨fkCol k v, fun u _ => fkCol_mem hk v u,
    fun u w hu hw h => fkCol_proper hk v u w hu hw h⟩) ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin (k + 3), w.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (k + 3), b.val = k + 2 := ⟨⟨k + 2, by omega⟩, rfl⟩
  refine hall_univ_plus w (fkCol k w) (fun u _ => fkCol_mem hk w u)
    (fun u v hu hv h => fkCol_proper hk w u v hu hv h) 1 w b (by omega) ?_ ?_ ?_ ?_
  · rw [mem_fkList]; omega
  · rw [mem_fkList]; omega
  · rw [fk_adj]; omega
  · intro u v hu hv hcu hcv
    unfold fkCol at hcu hcv
    split_ifs at hcu hcv <;> omega

/-- **`F_k` is Hall-bad at `k`.** -/
theorem fk_not_hallGood (hk : 2 ≤ k) : ¬ HallGood (F_k k) k :=
  fun h => fk_not_colorable hk (h _ fkList_card (fk_satisfiesHall hk))

/-! ### `S_{k,k+1}` at `k` -/

/-- Lists on `S_{k,k+1}`: `[0, k]` on the clique, `[0, k] - {j}` on the `j`-th leaf. -/
def bigList (k : ℕ) (v : Fin (k + (k + 1))) : Finset ℕ :=
  if v.val < k then Finset.range (k + 1) else (Finset.range (k + 1)).erase (v.val - k)

lemma mem_bigList {v : Fin (k + (k + 1))} {σ : ℕ} :
    σ ∈ bigList k v ↔ σ < k + 1 ∧ (k ≤ v.val → σ ≠ v.val - k) := by
  unfold bigList
  split_ifs
  · rw [Finset.mem_range]; omega
  · rw [Finset.mem_erase, Finset.mem_range]; omega

lemma bigList_card (v : Fin (k + (k + 1))) : k ≤ (bigList k v).card := by
  unfold bigList
  split_ifs
  · rw [Finset.card_range]; omega
  · rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]; omega

/-- A colouring of `S_{k,k+1} - v`. -/
def bigCol (k : ℕ) (v u : Fin (k + (k + 1))) : ℕ :=
  if v.val < k then (if u.val < k then u.val else if u.val = 2 * k then v.val else k)
  else (if u.val < k then (if u.val < v.val - k then u.val else u.val + 1) else v.val - k)

lemma bigCol_mem (v u : Fin (k + (k + 1))) (hu : u ≠ v) : bigCol k v u ∈ bigList k u := by
  rw [mem_bigList]
  unfold bigCol
  split_ifs <;> omega

lemma bigCol_proper (v u w : Fin (k + (k + 1))) (hu : u ≠ v) (hw : w ≠ v)
    (h : (starFin k (k + 1)).Adj u w) : bigCol k v u ≠ bigCol k v w := by
  rw [starFin_adj] at h
  unfold bigCol
  split_ifs <;> omega

lemma big_not_colorable : ¬ IsListColorable (starFin k (k + 1)) (bigList k) := by
  rintro ⟨c, hc, hp⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin k → Fin (k + (k + 1)), ∀ t, (g t).val = t.val :=
    ⟨fun t => ⟨t.val, by omega⟩, fun _ => rfl⟩
  have hcl : ∀ a b, a ≠ b → (starFin k (k + 1)).Adj (g a) (g b) := fun a b _ => by
    rw [starFin_adj]; have := hg a; have := hg b; omega
  obtain ⟨m, hm, hmc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image (fun t => c (g t))) (t := Finset.range (k + 1))
    (lt_of_le_of_lt Finset.card_image_le (by simp))
  rw [Finset.mem_range] at hm
  obtain ⟨u, hu⟩ : ∃ u : Fin (k + (k + 1)), u.val = k + m := ⟨⟨k + m, by omega⟩, rfl⟩
  have hP : ∀ t, c (g t) ∈ (Finset.range (k + 1)).erase m := fun t => by
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun h => hmc (Finset.mem_image.2 ⟨t, Finset.mem_univ _, h⟩),
      (mem_bigList.1 (hc (g t))).1⟩
  have h1 := not_mem_of_clique g hcl c hp _ hP
    (by rw [Finset.card_erase_of_mem (Finset.mem_range.2 hm), Finset.card_range,
      Fintype.card_fin]; omega)
    u (fun t => by rw [starFin_adj]; have := hg t; omega)
  have h2 := mem_bigList.1 (hc u)
  rw [Finset.mem_erase, Finset.mem_range] at h1
  omega

lemma big_satisfiesHall (hk : 2 ≤ k) : SatisfiesHall (starFin k (k + 1)) (bigList k) := by
  refine satisfiesHall_of (fun v => ⟨bigCol k v, fun u hu => bigCol_mem v u hu,
    fun u w hu hw h => bigCol_proper v u w hu hw h⟩) ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin (k + (k + 1)), w.val = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (k + (k + 1)), b.val = k + 2 := ⟨⟨k + 2, by omega⟩, rfl⟩
  refine hall_univ_plus w (bigCol k w) (fun u hu => bigCol_mem w u hu)
    (fun u v hu hv h => bigCol_proper w u v hu hv h) 1 w b (by omega) ?_ ?_ ?_ ?_
  · rw [mem_bigList]; omega
  · rw [mem_bigList]; omega
  · rw [starFin_adj]; omega
  · intro u v hu hv hcu hcv
    unfold bigCol at hcu hcv
    split_ifs at hcu hcv <;> omega

/-- **`S_{k,k+1}` is Hall-bad at `k`.** -/
theorem big_not_hallGood (hk : 2 ≤ k) : ¬ HallGood (starFin k (k + 1)) k :=
  fun h => big_not_colorable (h _ bigList_card (big_satisfiesHall hk))

/-! ### `S_{k,2} = K_{k+2} - e` at `k - 1` -/

/-- Lists on `S_{k,2}` with `E = [3, k]`: `{0} ∪ E` on the first `k - 1` clique vertices,
`{1, 2} ∪ E` on the last one, `{0, 1} ∪ E` and `{0, 2} ∪ E` on the two leaves. -/
def twoList (k : ℕ) (v : Fin (k + 2)) : Finset ℕ :=
  if v.val + 1 < k then insert 0 (Finset.Icc 3 k)
  else if v.val + 1 = k then insert 1 (insert 2 (Finset.Icc 3 k))
  else if v.val = k then insert 0 (insert 1 (Finset.Icc 3 k))
  else insert 0 (insert 2 (Finset.Icc 3 k))

lemma mem_twoList {v : Fin (k + 2)} {σ : ℕ} : σ ∈ twoList k v ↔ (3 ≤ σ ∧ σ ≤ k) ∨
    (v.val + 1 < k ∧ σ = 0) ∨ (v.val + 1 = k ∧ (σ = 1 ∨ σ = 2)) ∨
    (v.val = k ∧ (σ = 0 ∨ σ = 1)) ∨ (v.val = k + 1 ∧ (σ = 0 ∨ σ = 2)) := by
  unfold twoList
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_Icc] <;> omega

lemma card_insert_Icc {a : ℕ} (ha : a < 3) (hk : 2 ≤ k) :
    (insert a (Finset.Icc 3 k)).card = k - 1 := by
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
  omega

lemma twoList_card (hk : 2 ≤ k) (v : Fin (k + 2)) : k - 1 ≤ (twoList k v).card := by
  unfold twoList
  split_ifs
  · rw [card_insert_Icc (by decide) hk]
  · exact (card_insert_Icc (a := 2) (by decide) hk).symm.le.trans
      (Finset.card_le_card (Finset.subset_insert _ _))
  · exact (card_insert_Icc (a := 1) (by decide) hk).symm.le.trans
      (Finset.card_le_card (Finset.subset_insert _ _))
  · exact (card_insert_Icc (a := 2) (by decide) hk).symm.le.trans
      (Finset.card_le_card (Finset.subset_insert _ _))

/-- A colouring of `S_{k,2} - v`. -/
def twoCol (k : ℕ) (v u : Fin (k + 2)) : ℕ :=
  if v.val + 1 < k then
    (if u.val + 1 < k then (if u.val < v.val then u.val + 3 else u.val + 2)
      else if u.val + 1 = k then 1 else 0)
  else
    (if u.val + 1 < k then (if u.val = 0 then 0 else u.val + 2)
      else if u.val + 1 = k then (if v.val = k + 1 then 2 else 1)
      else if u.val = k then 1 else 2)

lemma twoCol_mem (v u : Fin (k + 2)) (hu : u ≠ v) : twoCol k v u ∈ twoList k u := by
  rw [mem_twoList]
  unfold twoCol
  split_ifs <;> omega

lemma twoCol_proper (v u w : Fin (k + 2)) (hu : u ≠ v) (hw : w ≠ v)
    (h : (starFin k 2).Adj u w) : twoCol k v u ≠ twoCol k v w := by
  rw [starFin_adj] at h
  unfold twoCol
  split_ifs <;> omega

lemma two_not_colorable (hk : 2 ≤ k) : ¬ IsListColorable (starFin k 2) (twoList k) := by
  rintro ⟨c, hc, hp⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin (k - 1) → Fin (k + 2), ∀ t, (g t).val = t.val :=
    ⟨fun t => ⟨t.val, by omega⟩, fun _ => rfl⟩
  have hcl : ∀ a b, a ≠ b → (starFin k 2).Adj (g a) (g b) := fun a b _ => by
    rw [starFin_adj]; have := hg a; have := hg b; omega
  have hP : ∀ t, c (g t) ∈ insert 0 (Finset.Icc 3 k) := fun t => by
    have h1 := mem_twoList.1 (hc (g t))
    have h2 := hg t
    rw [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hcard : (insert 0 (Finset.Icc 3 k)).card ≤ Fintype.card (Fin (k - 1)) := by
    rw [card_insert_Icc (by decide) hk, Fintype.card_fin]
  have key : ∀ u : Fin (k + 2), k - 1 ≤ u.val → ¬ (3 ≤ c u ∧ c u ≤ k) ∧ c u ≠ 0 :=
    fun u hu => by
      have h1 := not_mem_of_clique g hcl c hp _ hP hcard u
        (fun t => by rw [starFin_adj]; have := hg t; omega)
      rw [Finset.mem_insert, Finset.mem_Icc] at h1
      omega
  obtain ⟨x, hx⟩ : ∃ x : Fin (k + 2), x.val = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin (k + 2), y.val = k + 1 := ⟨⟨k + 1, by omega⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (k + 2), q.val + 1 = k :=
    ⟨⟨k - 1, by omega⟩, show k - 1 + 1 = k by omega⟩
  have hxq := hp x q (by rw [starFin_adj]; omega)
  have hyq := hp y q (by rw [starFin_adj]; omega)
  have h1 := key x (by omega)
  have h2 := key y (by omega)
  have h3 := key q (by omega)
  have h4 := mem_twoList.1 (hc x)
  have h5 := mem_twoList.1 (hc y)
  have h6 := mem_twoList.1 (hc q)
  omega

lemma two_satisfiesHall : SatisfiesHall (starFin k 2) (twoList k) := by
  refine satisfiesHall_of (fun v => ⟨twoCol k v, fun u hu => twoCol_mem v u hu,
    fun u w hu hw h => twoCol_proper v u w hu hw h⟩) ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin (k + 2), w.val = k + 1 := ⟨⟨k + 1, by omega⟩, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin (k + 2), a.val = k := ⟨⟨k, by omega⟩, rfl⟩
  refine hall_univ_plus w (twoCol k w) (fun u hu => twoCol_mem w u hu)
    (fun u v hu hv h => twoCol_proper w u v hu hv h) 0 a w (by omega) ?_ ?_ ?_ ?_
  · rw [mem_twoList]; omega
  · rw [mem_twoList]; omega
  · rw [starFin_adj]; omega
  · intro u v hu hv hcu hcv
    unfold twoCol at hcu hcv
    split_ifs at hcu hcv <;> omega

/-- **`S_{k,2}` is Hall-bad at `k - 1`** (Hilton–Johnson: `h(K_n - e) = n - 2`). -/
theorem two_not_hallGood (hk : 2 ≤ k) : ¬ HallGood (starFin k 2) (k - 1) :=
  fun h => two_not_colorable hk (h _ (twoList_card hk) two_satisfiesHall)

end Gadgets


/-! ## Hall numbers of stars and of `F_k` -/

section HallNumbers

variable {k : ℕ}

lemma kStar_opt_injective {s : ℕ} (j : Fin s) :
    Function.Injective (fun o : Option (Fin k) => (o.elim (Sum.inr j) Sum.inl : Fin k ⊕ Fin s)) := by
  rintro (_ | a) (_ | a') h <;> simp_all

lemma kStar_opt_clique {s : ℕ} (j : Fin s) : ∀ a b : Option (Fin k), a ≠ b →
    (kStar k s).Adj (a.elim (Sum.inr j) Sum.inl) (b.elim (Sum.inr j) Sum.inl) := by
  rintro (_ | a) (_ | a') h
  · exact absurd rfl h
  · exact kStar_adj_inr_inl
  · exact kStar_adj_inl_inr
  · exact kStar_adj_inl_inl.2 fun h' => h (congrArg some h')

/-- **Small stars:** `HallGood (S_{k,s}) k` for `s ≤ k`, via the basis lemma. -/
theorem kStar_hallGood_small {s : ℕ} (hs : s ≤ k) : HallGood (kStar k s) k := by
  intro L hL hH
  let A : Fin k → Finset ℕ := fun i => L (Sum.inl i)
  obtain ⟨b, hbinj, hbA⟩ := clique_sdr hH Sum.inl Sum.inl_injective
    (fun _ _ h => kStar_adj_inl_inl.2 h)
  have hB : Finset.univ.image b ∈ bases A := mem_bases.2 ⟨b, ⟨hbinj, hbA⟩, rfl⟩
  obtain ⟨f, hfinj, hfA, hfree⟩ : ∃ f : Fin k → ℕ, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧
      ∀ j : Fin s, ∃ σ ∈ L (Sum.inr j), σ ∉ Finset.univ.image f := by
    by_cases h2 : 2 ≤ (bases A).card
    · have hk1 := basis_lemma A (fun i => hL _) h2
      have hX : (Finset.univ.image (fun j : Fin s => L (Sum.inr j))).card < (bases A).card := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin s)))
          (f := fun j : Fin s => L (Sum.inr j))
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨C, hC, hCX⟩ := Finset.exists_mem_notMem_of_card_lt_card hX
      obtain ⟨f, ⟨hfinj, hfA⟩, rfl⟩ := mem_bases.1 hC
      refine ⟨f, hfinj, hfA, fun j => ?_⟩
      have hns : ¬ L (Sum.inr j) ⊆ Finset.univ.image f := fun hsub =>
        hCX (Finset.mem_image.2 ⟨j, Finset.mem_univ _, Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
              exact hL _)⟩)
      obtain ⟨σ, hσ, hσ'⟩ := Finset.not_subset.1 hns
      exact ⟨σ, hσ, hσ'⟩
    · have hone : ∀ C ∈ bases A, C = Finset.univ.image b :=
        fun C hC => Finset.card_le_one.1 (by omega) C hC _ hB
      refine ⟨b, hbinj, hbA, fun j => ?_⟩
      obtain ⟨g, hginj, hgL⟩ := clique_sdr hH _ (kStar_opt_injective j) (kStar_opt_clique j)
      have himg : Finset.univ.image (fun i => g (some i)) = Finset.univ.image b :=
        hone _ (mem_bases.2 ⟨fun i => g (some i),
          ⟨fun a a' h => Option.some_injective _ (hginj h), fun i => hgL (some i)⟩, rfl⟩)
      refine ⟨g none, hgL none, fun hmem => ?_⟩
      rw [← himg] at hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      exact Option.some_ne_none i (hginj hi)
  choose σ hσL hσf using hfree
  refine ⟨Sum.elim f σ, fun v => ?_, fun u v huv => ?_⟩
  · rcases v with i | j
    · exact hfA i
    · exact hσL j
  · rcases u with i | j <;> rcases v with i' | j'
    · exact fun h => (kStar_adj_inl_inl.1 huv) (hfinj h)
    · intro h
      apply hσf j'
      have h' : f i = σ j' := h
      rw [← h']
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    · intro h
      apply hσf j
      have h' : σ j = f i' := h
      rw [h']
      exact Finset.mem_image_of_mem f (Finset.mem_univ i')
    · exact absurd huv kStar_not_adj_inr_inr

lemma kStar_one_complete : ∀ a b : Fin k ⊕ Fin 1, a ≠ b → (kStar k 1).Adj a b := by
  rintro (a | a) (b | b) h
  · exact kStar_adj_inl_inl.2 fun h' => h (congrArg Sum.inl h')
  · exact kStar_adj_inl_inr
  · exact kStar_adj_inr_inl
  · exact absurd (congrArg Sum.inr (Subsingleton.elim a b)) h

lemma kStar_one_hallGood : HallGood (kStar k 1) 1 := by
  intro L _ hH
  obtain ⟨c, hcinj, hc⟩ := clique_sdr hH id Function.injective_id kStar_one_complete
  exact ⟨c, hc, fun u v huv h => huv.ne (hcinj h)⟩

/-- `h(S_{k,1}) = h(K_{k+1}) = 1`. -/
theorem hallNumber_kStar_one : hallNumber (kStar k 1) = 1 :=
  hallNumber_eq le_rfl kStar_one_hallGood (Or.inl rfl)

/-- `h(S_{k,s}) = k` for `2 ≤ s ≤ k`. -/
theorem hallNumber_kStar_small (hk : 2 ≤ k) {s : ℕ} (hs2 : 2 ≤ s) (hsk : s ≤ k) :
    hallNumber (kStar k s) = k := by
  refine hallNumber_eq (by omega) (kStar_hallGood_small hsk) (Or.inr ?_)
  rw [hallGood_iff_of_iso (kStarIso k s)]
  exact hallBad_of_induced (starFinEmb hs2) (two_not_hallGood hk)

/-- `h(S_{k,s}) = k + 1` for `s ≥ k + 1`. -/
theorem hallNumber_kStar_large (hk : 2 ≤ k) {s : ℕ} (hs : k + 1 ≤ s) :
    hallNumber (kStar k s) = k + 1 := by
  refine hallNumber_eq (by omega) (hallGood_of_colorable (kStar_colorable (by omega)))
    (Or.inr ?_)
  rw [Nat.add_sub_cancel, hallGood_iff_of_iso (kStarIso k s)]
  exact hallBad_of_induced (starFinEmb hs) (big_not_hallGood hk)

/-- `h(F_k) = k + 1`. -/
theorem hallNumber_F_k (hk : 2 ≤ k) : hallNumber (F_k k) = k + 1 := by
  obtain ⟨G, hGt, ⟨f⟩⟩ := exists_ktree_fk (k := k) (by omega)
  refine hallNumber_eq (by omega)
    (hallGood_of_embedding f (hallGood_of_colorable hGt.colorable)) (Or.inr ?_)
  rw [Nat.add_sub_cancel]
  exact fk_not_hallGood hk

lemma hallNumber_of_fk (hk : 2 ≤ k) {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKTree k G)
    (f : F_k k ↪g G) : hallNumber G = k + 1 := by
  refine hallNumber_eq (by omega) (hallGood_of_colorable hG.colorable) (Or.inr ?_)
  rw [Nat.add_sub_cancel]
  exact hallBad_of_induced f (fk_not_hallGood hk)

end HallNumbers

/-! ## Main theorems -/

/-- **Classification.** The Hall number of every `k`-tree, `k ≥ 2`. -/
theorem ktree_hallNumber_classification {k n : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    (hG : IsKTree k G) :
    (Nonempty (G ≃g kStar k 1) → hallNumber G = 1) ∧
    (∀ s, 2 ≤ s → s ≤ k → Nonempty (G ≃g kStar k s) → hallNumber G = k) ∧
    (∀ s, k + 1 ≤ s → Nonempty (G ≃g kStar k s) → hallNumber G = k + 1) ∧
    ((∀ s, ¬ Nonempty (G ≃g kStar k s)) → hallNumber G = k + 1) := by
  refine ⟨fun ⟨e⟩ => (hallNumber_congr e).trans hallNumber_kStar_one,
    fun s hs2 hsk ⟨e⟩ => (hallNumber_congr e).trans (hallNumber_kStar_small hk hs2 hsk),
    fun s hs ⟨e⟩ => (hallNumber_congr e).trans (hallNumber_kStar_large hk hs), fun hns => ?_⟩
  rcases ktree_dichotomy (by omega) hG with h | hf
  · exact absurd h (hns _)
  · obtain ⟨f⟩ := hf
    exact hallNumber_of_fk hk hG f

/-- **Answer to Allagan–Pereyra's question.** For `k ≥ 2`, every `k`-tree on at least `2k + 1`
vertices has `h(G) = ch(G) = k + 1`, and `2k + 1` is optimal: `S_{k,k}` is a `k`-tree on `2k`
vertices with `h = k < k + 1 = ch`. The graphs `S_{k,k}` are 2-connected chordal graphs with
`h < ch`. -/
theorem allagan_pereyra_threshold_2k_plus_1 {k : ℕ} (hk : 2 ≤ k) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsKTree k G → 2 * k + 1 ≤ n →
        hallNumber G = choosability G ∧ choosability G = k + 1) ∧
    ∃ G : SimpleGraph (Fin (2 * k)), IsKTree k G ∧ Nonempty (G ≃g kStar k k) ∧
        hallNumber G = k ∧ choosability G = k + 1 := by
  refine ⟨fun n G hG hn => ?_, ?_⟩
  · rw [ktree_choosability hG]
    refine ⟨?_, rfl⟩
    rcases ktree_dichotomy (by omega) hG with he | hf
    · obtain ⟨e⟩ := he
      exact (hallNumber_congr e).trans (hallNumber_kStar_large hk (by omega))
    · obtain ⟨f⟩ := hf
      exact hallNumber_of_fk hk hG f
  · obtain ⟨G, hGt, hGs⟩ := exists_star_ktree k (2 * k) (by omega)
    obtain ⟨e⟩ := hGs.nonempty_iso (s := k) (by rw [Fintype.card_fin]; omega)
    exact ⟨G, hGt, ⟨e⟩, (hallNumber_congr e).trans (hallNumber_kStar_small hk hk le_rfl),
      ktree_choosability hGt⟩



end AllaganHallNumberKTrees
