import Mathlib

/-!
# Partition dimension of Möbius ladders and burger graphs

Fredlina, Putri and Baskoro (*Electron. J. Graph Theory Appl.* **14**(2) (2026) 455–469) prove
that the dominating partition dimension of the Möbius ladder `M_n` (even `n ≥ 4`) and of the burger
graph `B(n, 1)` (`n ≥ 4`) equals `4`, and ask (Problem 1) to determine the partition dimensions
`p(M_n)` and `p(B(n, 1))` and to decide for which `n` one has `γ_p = p + 1`.

This file settles the Möbius-ladder half of Problem 1 for every even `n = 2m ≥ 4`:

* `fredlina_mobius_partitionDim`: `p(M_{2m}) = 4` for `m ∈ {2, 3, 4}` and `p(M_{2m}) = 3` for every
  `m ≥ 5`. With the paper's theorem `γ_p(M_n) = 4`, this gives `γ_p(M_n) = p(M_n) + 1` exactly when
  `n ≥ 10`.

For burger graphs it proves that `p(B(n, 1))` is not a function of `n` alone:

* `burger_depends_on_permutation`: for `n = 4` and the two admissible permutations
  `σ_min = (1 2)` and `σ_full = (1 2)(3 4)`, `p(B(4, 1)) = 4` and `p(B(4, 1)) = 3` respectively.

The classification of `p(B(n, 1))` over all admissible permutations remains open.

Definitions follow the paper: an ordered `k`-partition is a surjection `π : V → Fin k`, the
distance from `v` to class `j` is the least `G.dist v u` with `π u = j`, a partition is resolving
when the map `v ↦ (d(v, S_j))_j` is injective, and `partitionDim G` is the least such `k`.

Finite searches are discharged by `decide +kernel`; the infinite families are proved by an exact
distance formula on `M_{2m}` and Presburger arithmetic.
-/

namespace FredlinaMobiusPartitionDim

open SimpleGraph

/-! ## Partition dimension -/

section General

variable {V : Type*}

/-- Distance from `v` to the class `S_j = {u | π u = j}`. -/
noncomputable def classDist (G : SimpleGraph V) {k : ℕ} (π : V → Fin k) (v : V) (j : Fin k) : ℕ :=
  sInf {d : ℕ | ∃ u, π u = j ∧ G.dist v u = d}

/-- `π` is resolving when the representation `v ↦ (d(v, S_j))_j` is injective. -/
def IsResolvingPartition (G : SimpleGraph V) {k : ℕ} (π : V → Fin k) : Prop :=
  Function.Injective (fun v => fun j => classDist G π v j)

/-- Partition dimension: least `k` with a surjective resolving `π : V → Fin k`. -/
noncomputable def partitionDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ π : V → Fin k, Function.Surjective π ∧ IsResolvingPartition G π}

variable {G : SimpleGraph V}

theorem classDist_eq_of {k : ℕ} {π : V → Fin k} {v : V} {j : Fin k} {d : ℕ}
    (hex : ∃ u, π u = j ∧ G.dist v u = d) (hle : ∀ u, π u = j → d ≤ G.dist v u) :
    classDist G π v j = d := by
  apply le_antisymm (Nat.sInf_le hex)
  apply le_csInf ⟨d, hex⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hle u hu

theorem classDist_le {k : ℕ} (π : V → Fin k) (v : V) {u : V} {j : Fin k} (hu : π u = j) :
    classDist G π v j ≤ G.dist v u :=
  Nat.sInf_le ⟨u, hu, rfl⟩

theorem classDist_of_mem {k : ℕ} {π : V → Fin k} {v : V} {j : Fin k} (hv : π v = j) :
    classDist G π v j = 0 :=
  Nat.eq_zero_of_le_zero ((classDist_le π v hv).trans (le_of_eq dist_self))

theorem classDist_self {k : ℕ} (π : V → Fin k) (v : V) : classDist G π v (π v) = 0 :=
  classDist_of_mem rfl

theorem classDist_pos (hconn : G.Connected) {k : ℕ} {π : V → Fin k} {v u : V} {j : Fin k}
    (hu : π u = j) (hv : π v ≠ j) : 0 < classDist G π v j := by
  obtain ⟨u', hu', hd⟩ :=
    Nat.sInf_mem (s := {d : ℕ | ∃ u, π u = j ∧ G.dist v u = d}) ⟨_, u, hu, rfl⟩
  rcases Nat.eq_zero_or_pos (classDist G π v j) with h | h
  · exfalso
    have h0 : G.dist v u' = 0 := by rw [hd]; exact h
    rw [(hconn.preconnected v u').dist_eq_zero_iff] at h0
    rw [h0] at hv
    exact hv hu'
  · exact h

theorem classDist_eq_one (hconn : G.Connected) {k : ℕ} {π : V → Fin k} {v u : V}
    (hadj : G.Adj v u) (hv : π v ≠ π u) : classDist G π v (π u) = 1 := by
  have h1 := classDist_le (G := G) π v (rfl : π u = π u)
  rw [dist_eq_one_iff_adj.mpr hadj] at h1
  have h2 := classDist_pos hconn (rfl : π u = π u) hv
  omega

/-- Vertices with equal representations lie in the same class, so it suffices to separate
vertices inside each class. -/
theorem resolving_of (hconn : G.Connected) {k : ℕ} {π : V → Fin k}
    (h : ∀ v w, π v = π w → (∀ j, classDist G π v j = classDist G π w j) → v = w) :
    IsResolvingPartition G π := by
  intro v w hvw
  have hj : ∀ j, classDist G π v j = classDist G π w j := fun j => congrFun hvw j
  apply h v w _ hj
  by_contra hne
  have h1 := classDist_pos hconn (π := π) (v := w) (u := v) rfl (fun e => hne e.symm)
  rw [← hj, classDist_self] at h1
  exact lt_irrefl _ h1

theorem classDist_comp_perm {k : ℕ} (π : V → Fin k) (σ : Equiv.Perm (Fin k)) (v : V)
    (j : Fin k) : classDist G (σ ∘ π) v j = classDist G π v (σ.symm j) := by
  unfold classDist
  congr 1
  ext d
  show (∃ u, σ (π u) = j ∧ G.dist v u = d) ↔ ∃ u, π u = σ.symm j ∧ G.dist v u = d
  constructor
  · rintro ⟨u, hu, hd⟩
    exact ⟨u, by rw [← hu, Equiv.symm_apply_apply], hd⟩
  · rintro ⟨u, hu, hd⟩
    exact ⟨u, by rw [hu, Equiv.apply_symm_apply], hd⟩

/-- Relabelling the classes preserves being a resolving partition. -/
theorem comp_perm {k : ℕ} {π : V → Fin k} (σ : Equiv.Perm (Fin k))
    (h : Function.Surjective π ∧ IsResolvingPartition G π) :
    Function.Surjective (σ ∘ π) ∧ IsResolvingPartition G (σ ∘ π) := by
  refine ⟨σ.surjective.comp h.1, ?_⟩
  intro v w hvw
  apply h.2
  funext j
  have := congrFun hvw (σ j)
  simp only [classDist_comp_perm, Equiv.symm_apply_apply] at this
  exact this

/-- The discrete partition (one vertex per class) is resolving. -/
theorem discrete_resolving [Fintype V] [DecidableEq V] (hconn : G.Connected) :
    IsResolvingPartition G (Fintype.equivFin V) := by
  apply resolving_of hconn
  intro v w _ hj
  have h1 := hj (Fintype.equivFin V v)
  rw [classDist_self] at h1
  have h2 : classDist G (Fintype.equivFin V) w (Fintype.equivFin V v) = G.dist w v :=
    classDist_eq_of ⟨v, rfl, rfl⟩ (fun u hu => by rw [(Fintype.equivFin V).injective hu])
  rw [h2] at h1
  exact ((hconn.preconnected w v).dist_eq_zero_iff.mp h1.symm).symm

theorem partitionDim_le_card [Fintype V] (hconn : G.Connected) :
    partitionDim G ≤ Fintype.card V := by
  classical
  exact Nat.sInf_le ⟨Fintype.equivFin V, (Fintype.equivFin V).surjective, discrete_resolving hconn⟩

theorem partitionDim_eq_of {k : ℕ}
    (hk : ∃ π : V → Fin k, Function.Surjective π ∧ IsResolvingPartition G π)
    (hlow : ∀ k' < k, ¬ ∃ π : V → Fin k', Function.Surjective π ∧ IsResolvingPartition G π) :
    partitionDim G = k := by
  apply le_antisymm (Nat.sInf_le hk)
  apply le_csInf ⟨k, hk⟩
  intro k' hk'
  by_contra hlt
  exact hlow k' (by omega) hk'

theorem fin_two_cases : ∀ i j j' : Fin 2, j ≠ j' → i = j ∨ i = j' := by decide

/-- A connected graph in which every vertex has three distinct neighbours has no resolving
partition into at most two classes. -/
theorem no_small_resolving (hconn : G.Connected)
    (hdeg : ∀ x, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) :
    ∀ k < 3, ¬ ∃ π : V → Fin k, Function.Surjective π ∧ IsResolvingPartition G π := by
  obtain ⟨x0⟩ := hconn.nonempty
  rintro k hk ⟨π, hsurj, hres⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact (π x0).elim0
  · obtain ⟨a, -, -, -, -, -, hxa, -, -⟩ := hdeg x0
    apply G.ne_of_adj hxa
    apply hres
    funext j
    have e3 : π x0 = π a := Subsingleton.elim _ _
    show classDist G π x0 j = classDist G π a j
    rw [Subsingleton.elim j (π x0), classDist_self, e3, classDist_self]
  · obtain ⟨a0, ha0⟩ := hsurj 0
    obtain ⟨b0, hb0⟩ := hsurj 1
    obtain ⟨p⟩ := hconn.preconnected a0 b0
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | π v = 0} ha0 (by simp [hb0])
    obtain ⟨x, y, hxy, hne⟩ : ∃ x y, G.Adj x y ∧ π x ≠ π y := by
      refine ⟨d.fst, d.snd, d.adj, ?_⟩
      have h1 : π d.fst = 0 := hd1
      rw [h1]
      exact fun h => hd2 h.symm
    have repeq : ∀ v w, classDist G π v (π x) = classDist G π w (π x) →
        classDist G π v (π y) = classDist G π w (π y) → v = w := by
      intro v w e1 e2
      apply hres
      funext i
      rcases fin_two_cases i (π x) (π y) hne with rfl | rfl
      · exact e1
      · exact e2
    obtain ⟨a, b, c, hab, hac, hbc, hxa, hxb, hxc⟩ := hdeg x
    obtain ⟨w1, w2, h12, hx1, hx2, hy1, hy2⟩ :
        ∃ w1 w2, w1 ≠ w2 ∧ G.Adj x w1 ∧ G.Adj x w2 ∧ w1 ≠ y ∧ w2 ≠ y := by
      by_cases hay : a = y
      · exact ⟨b, c, hbc, hxb, hxc, fun h => hab (hay.trans h.symm),
          fun h => hac (hay.trans h.symm)⟩
      · by_cases hby : b = y
        · exact ⟨a, c, hac, hxa, hxc, hay, fun h => hbc (hby.trans h.symm)⟩
        · exact ⟨a, b, hab, hxa, hxb, hay, hby⟩
    have same : ∀ w, G.Adj x w → w ≠ y → π w = π x := by
      intro w hxw hwy
      by_contra hw
      have hwy' : π w = π y := (fin_two_cases (π w) (π x) (π y) hne).resolve_left hw
      apply hwy
      apply repeq
      · rw [classDist_eq_one hconn hxw.symm hw, classDist_eq_one hconn hxy.symm (Ne.symm hne)]
      · rw [classDist_of_mem hwy', classDist_self]
    have two : ∀ w, G.Adj x w → w ≠ y → classDist G π w (π y) = 2 := by
      intro w hxw hwy
      have hw := same w hxw hwy
      have h1 := classDist_le (G := G) π w (rfl : π y = π y)
      have h2 := SimpleGraph.dist_le (Walk.cons hxw.symm (Walk.cons hxy Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at h2
      have hpos := classDist_pos hconn (π := π) (v := w) (u := y) rfl (by rw [hw]; exact hne)
      have hne1 : classDist G π w (π y) ≠ 1 := by
        intro h1'
        apply G.ne_of_adj hxw
        apply repeq
        · rw [classDist_self, classDist_of_mem hw]
        · rw [h1', classDist_eq_one hconn hxy hne]
      omega
    exact h12 (repeq w1 w2
      (by rw [classDist_of_mem (same w1 hx1 hy1), classDist_of_mem (same w2 hx2 hy2)])
      (by rw [two w1 hx1 hy1, two w2 hx2 hy2]))

theorem partitionDim_ge_three [Fintype V] (hconn : G.Connected)
    (hdeg : ∀ x, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) :
    3 ≤ partitionDim G := by
  classical
  apply le_csInf
  · exact ⟨_, Fintype.equivFin V, (Fintype.equivFin V).surjective, discrete_resolving hconn⟩
  · intro k hk
    by_contra h
    exact no_small_resolving hconn hdeg k (by omega) hk

/-- Distance certificate: a function that vanishes only at `s`, is 1-Lipschitz along edges and
decreases by one along some edge at every other vertex is the distance from `s`. -/
theorem dist_eq_of_cert {s : V} (f : V → ℕ) (hs : f s = 0) (hz : ∀ u, f u = 0 → u = s)
    (hlip : ∀ a b, G.Adj a b → f b ≤ f a + 1)
    (hdesc : ∀ u, 0 < f u → ∃ w, G.Adj u w ∧ f w + 1 = f u) (u : V) :
    G.Reachable s u ∧ G.dist s u = f u := by
  have walk_lb : ∀ {a b : V} (p : G.Walk a b), f b ≤ f a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hlip _ _ h
      simp only [Walk.length_cons]
      omega
  have walk_ub : ∀ n, ∀ u, f u = n → ∃ p : G.Walk s u, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rw [hz u hu]
      exact ⟨Walk.nil, rfl⟩
    | succ n ih =>
      intro u hu
      obtain ⟨w, hw, hfw⟩ := hdesc u (by omega)
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hw.symm, by rw [Walk.length_concat, hp]⟩
  obtain ⟨p, hp⟩ := walk_ub _ u rfl
  have hr : G.Reachable s u := ⟨p⟩
  refine ⟨hr, le_antisymm ((dist_le p).trans hp.le) ?_⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have := walk_lb q
  omega

end General

/-! ## Finite checks by kernel evaluation -/

section Compute

variable {V : Type*}

/-- Minimum of `D u` over `u ∈ L` with `π u = j`, starting from the cap `B`. -/
def cdL (D : V → ℕ) {k : ℕ} (π : V → Fin k) (j : Fin k) (B : ℕ) : List V → ℕ
  | [] => B
  | u :: us => if π u = j then min (D u) (cdL D π j B us) else cdL D π j B us

theorem cdL_spec (D : V → ℕ) {k : ℕ} (π : V → Fin k) (j : Fin k) (B : ℕ) :
    ∀ L : List V, (∀ u ∈ L, π u = j → cdL D π j B L ≤ D u) ∧
      (cdL D π j B L = B ∨ ∃ u ∈ L, π u = j ∧ cdL D π j B L = D u)
  | [] => ⟨by simp, Or.inl rfl⟩
  | u :: us => by
    obtain ⟨ih1, ih2⟩ := cdL_spec D π j B us
    by_cases hu : π u = j
    · have e : cdL D π j B (u :: us) = min (D u) (cdL D π j B us) := by rw [cdL, if_pos hu]
      rw [e]
      refine ⟨?_, ?_⟩
      · intro u' hu' hj'
        rcases List.mem_cons.1 hu' with rfl | hu'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih1 u' hu' hj')
      · rcases min_choice (D u) (cdL D π j B us) with h | h
        · exact Or.inr ⟨u, by simp, hu, h⟩
        · rw [h]
          rcases ih2 with h2 | ⟨u', hu', hj', h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨u', by simp [hu'], hj', h2⟩
    · have e : cdL D π j B (u :: us) = cdL D π j B us := by rw [cdL, if_neg hu]
      rw [e]
      refine ⟨?_, ?_⟩
      · intro u' hu' hj'
        rcases List.mem_cons.1 hu' with rfl | hu'
        · exact absurd hj' hu
        · exact ih1 u' hu' hj'
      · rcases ih2 with h2 | ⟨u', hu', hj', h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨u', by simp [hu'], hj', h2⟩

theorem classDist_eq_cdL (G : SimpleGraph V) {k : ℕ} (π : V → Fin k) (v : V) (j : Fin k)
    (D : V → ℕ) (hD : ∀ u, G.dist v u = D u) (L : List V) (hL : ∀ u, u ∈ L) (B : ℕ)
    (hB : ∀ u, D u < B) (hj : ∃ u, π u = j) : classDist G π v j = cdL D π j B L := by
  obtain ⟨h1, h2⟩ := cdL_spec D π j B L
  obtain ⟨u0, hu0⟩ := hj
  rcases h2 with h | ⟨u, -, hu, he⟩
  · have := h1 u0 (hL u0) hu0
    have := hB u0
    omega
  · apply classDist_eq_of ⟨u, hu, by rw [hD, he]⟩
    intro u' hu'
    rw [hD]
    exact h1 u' (hL u') hu'

/-- Representation of `v`, computed from a distance table `Dm`. -/
def repL (L : List V) (Dm : V → V → ℕ) (B k : ℕ) (π : V → Fin k) (v : V) : List ℕ :=
  (List.finRange k).map fun j => cdL (Dm v) π j B L

def surjB (L : List V) (k : ℕ) (π : V → Fin k) : Bool :=
  (List.finRange k).all fun j => L.any fun u => decide (π u = j)

/-- `π` is surjective and has pairwise distinct representations. -/
def goodB (L : List V) (Dm : V → V → ℕ) (B k : ℕ) (π : V → Fin k) : Bool :=
  surjB L k π && decide ((L.map (repL L Dm B k π)).Nodup)

/-- `π` is not surjective or two vertices share a representation. -/
def failB (L : List V) (Dm : V → V → ℕ) (B k : ℕ) (π : V → Fin k) : Bool :=
  !surjB L k π || !decide ((L.map (repL L Dm B k π)).Nodup)

theorem surjB_iff (L : List V) (hL : ∀ u, u ∈ L) {k : ℕ} (π : V → Fin k) :
    surjB L k π = true ↔ Function.Surjective π := by
  simp [surjB, List.all_eq_true, List.any_eq_true, hL, Function.Surjective]

theorem rep_eq_iff (G : SimpleGraph V) (L : List V) (hL : ∀ u, u ∈ L) (Dm : V → V → ℕ)
    (hD : ∀ v u, G.dist v u = Dm v u) (B : ℕ) (hB : ∀ v u, Dm v u < B) {k : ℕ}
    (π : V → Fin k) (hs : Function.Surjective π) (v w : V) :
    repL L Dm B k π v = repL L Dm B k π w ↔
      (fun j => classDist G π v j) = (fun j => classDist G π w j) := by
  have e : ∀ x j, classDist G π x j = cdL (Dm x) π j B L := fun x j =>
    classDist_eq_cdL G π x j (Dm x) (hD x) L hL B (hB x) (hs j)
  simp [repL, funext_iff, e]

theorem goodB_sound (G : SimpleGraph V) (L : List V) (hL : ∀ u, u ∈ L) (Dm : V → V → ℕ)
    (hD : ∀ v u, G.dist v u = Dm v u) (B : ℕ) (hB : ∀ v u, Dm v u < B) {k : ℕ}
    (π : V → Fin k) (h : goodB L Dm B k π = true) :
    Function.Surjective π ∧ IsResolvingPartition G π := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := (surjB_iff L hL π).1 h.1
  refine ⟨hs, fun v w hvw => ?_⟩
  exact List.inj_on_of_nodup_map h.2 (hL v) (hL w)
    ((rep_eq_iff G L hL Dm hD B hB π hs v w).2 hvw)

theorem failB_sound (G : SimpleGraph V) (L : List V) (hL : ∀ u, u ∈ L) (Dm : V → V → ℕ)
    (hD : ∀ v u, G.dist v u = Dm v u) (B : ℕ) (hB : ∀ v u, Dm v u < B) (hnd : L.Nodup)
    {k : ℕ} (π : V → Fin k) (h : failB L Dm B k π = true) :
    ¬ (Function.Surjective π ∧ IsResolvingPartition G π) := by
  rintro ⟨hs, hr⟩
  have h1 : surjB L k π = true := (surjB_iff L hL π).2 hs
  have h2 : (L.map (repL L Dm B k π)).Nodup :=
    hnd.map_on (fun x _ y _ e => hr ((rep_eq_iff G L hL Dm hD B hB π hs x y).1 e))
  simp [failB, h1, h2] at h

/-- All maps `Fin N → Fin k`, built by `Fin.cons`. -/
def labelings (k : ℕ) : (N : ℕ) → List (Fin N → Fin k)
  | 0 => [fun i => i.elim0]
  | N + 1 => (labelings k N).flatMap fun f =>
      (List.finRange k).map fun c => (Fin.cons c f : Fin (N + 1) → Fin k)

theorem mem_labelings (k : ℕ) : ∀ (N : ℕ) (f : Fin N → Fin k), f ∈ labelings k N
  | 0, f => by
    have : f = fun i => i.elim0 := funext fun i => i.elim0
    simp [labelings, this]
  | N + 1, f => by
    simp only [labelings, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fin.tail f, mem_labelings k N _, f 0, Fin.cons_self_tail f⟩

/-- Exhaustive check over all labelings with vertex `v0` in class `0`; by relabelling classes
this covers every surjective labeling. -/
theorem no_resolving_of_check (G : SimpleGraph V) (L : List V) (hL : ∀ u, u ∈ L)
    (hnd : L.Nodup) (Dm : V → V → ℕ) (hD : ∀ v u, G.dist v u = Dm v u) (B : ℕ)
    (hB : ∀ v u, Dm v u < B) {N k : ℕ} (e : V ≃ Fin (N + 1)) (v0 : V) (he : e v0 = 0)
    (hcheck : (labelings (k + 1) N).all (fun τ =>
      failB L Dm B (k + 1) ((Fin.cons (0 : Fin (k + 1)) τ : Fin (N + 1) → Fin (k + 1)) ∘ e))
        = true) :
    ¬ ∃ π : V → Fin (k + 1), Function.Surjective π ∧ IsResolvingPartition G π := by
  rintro ⟨π, hπ⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (k + 1)), σ (π v0) = 0 :=
    ⟨Equiv.swap (π v0) 0, Equiv.swap_apply_left _ _⟩
  have h' := comp_perm σ hπ
  have hg : ((σ ∘ π) ∘ e.symm) 0 = 0 := by
    have : e.symm 0 = v0 := by rw [← he, Equiv.symm_apply_apply]
    simp only [Function.comp_apply, this, hσ]
  have key : (Fin.cons (0 : Fin (k + 1)) (Fin.tail ((σ ∘ π) ∘ e.symm)) :
      Fin (N + 1) → Fin (k + 1)) ∘ e = σ ∘ π := by
    rw [← hg, Fin.cons_self_tail]
    funext v
    simp
  have : failB L Dm B (k + 1) ((Fin.cons (0 : Fin (k + 1)) (Fin.tail ((σ ∘ π) ∘ e.symm)) :
      Fin (N + 1) → Fin (k + 1)) ∘ e) = true :=
    List.all_eq_true.1 hcheck _ (mem_labelings (k + 1) N (Fin.tail ((σ ∘ π) ∘ e.symm)))
  rw [key] at this
  exact failB_sound G L hL Dm hD B hB hnd _ this h'

end Compute

/-! ## Möbius ladders -/

/-- The Möbius ladder `M_n` on `Fin n`: the cycle `i ~ i + 1 (mod n)` plus the rungs
`i ~ i + n/2 (mod n)`. It is used for even `n = 2m`, `m ≥ 2`. -/
def mobiusLadder (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n ∨
    j.val = (i.val + n / 2) % n ∨ i.val = (j.val + n / 2) % n)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Cyclic distance on `Z_{2m}`, for `a, b < 2m`. -/
def cyc (m a b : ℕ) : ℕ := min (a - b + (b - a)) (2 * m - (a - b + (b - a)))

/-- Closed-form distance on `M_{2m}`: `min (c, m + 1 - c)` with `c` the cyclic distance. -/
def mdist (m a b : ℕ) : ℕ := min (cyc m a b) (m + 1 - cyc m a b)

theorem mod_cases (x N : ℕ) (h : x < 2 * N) :
    (x < N ∧ x % N = x) ∨ (N ≤ x ∧ x % N = x - N) := by
  rcases Nat.lt_or_ge x N with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem mobius_adj_iff {m : ℕ} (hm : 2 ≤ m) (a b : Fin (2 * m)) :
    (mobiusLadder (2 * m)).Adj a b ↔
      (b.val = a.val + 1 ∨ a.val = b.val + 1 ∨ (a.val + 1 = 2 * m ∧ b.val = 0) ∨
        (b.val + 1 = 2 * m ∧ a.val = 0) ∨ b.val = a.val + m ∨ a.val = b.val + m) := by
  have ha := a.isLt
  have hb := b.isLt
  have hd : 2 * m / 2 = m := by omega
  show a ≠ b ∧ _ ↔ _
  rw [hd, Ne, Fin.ext_iff]
  have h1 := mod_cases (a.val + 1) (2 * m) (by omega)
  have h2 := mod_cases (b.val + 1) (2 * m) (by omega)
  have h3 := mod_cases (a.val + m) (2 * m) (by omega)
  have h4 := mod_cases (b.val + m) (2 * m) (by omega)
  generalize (a.val + 1) % (2 * m) = p1 at h1 ⊢
  generalize (b.val + 1) % (2 * m) = p2 at h2 ⊢
  generalize (a.val + m) % (2 * m) = p3 at h3 ⊢
  generalize (b.val + m) % (2 * m) = p4 at h4 ⊢
  omega

theorem cyc_le {m a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m) : cyc m a b ≤ m := by
  unfold cyc
  omega

theorem exists_anti {m : ℕ} (hm : 2 ≤ m) (u : Fin (2 * m)) :
    ∃ w : Fin (2 * m), (mobiusLadder (2 * m)).Adj u w ∧
      (w.val = u.val + m ∨ u.val = w.val + m) := by
  have hu := u.isLt
  by_cases h : u.val < m
  · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = u.val + m := ⟨⟨u.val + m, by omega⟩, rfl⟩
    exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by omega⟩
  · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = u.val - m := ⟨⟨u.val - m, by omega⟩, rfl⟩
    exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by omega⟩

/-- Every vertex `u ≠ i` has a cycle neighbour one step closer to `i` in cyclic distance. -/
theorem exists_cyc_pred {m : ℕ} (hm : 2 ≤ m) (i u : Fin (2 * m)) (hne : i.val ≠ u.val) :
    ∃ w : Fin (2 * m), (mobiusLadder (2 * m)).Adj u w ∧
      cyc m i.val w.val + 1 = cyc m i.val u.val := by
  have hi := i.isLt
  have hu := u.isLt
  rcases Nat.lt_or_ge i.val u.val with h | h
  · by_cases h2 : u.val - i.val ≤ m
    · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = u.val - 1 := ⟨⟨u.val - 1, by omega⟩, rfl⟩
      exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by unfold cyc; omega⟩
    · by_cases h3 : u.val + 1 = 2 * m
      · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
        exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by unfold cyc; omega⟩
      · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = u.val + 1 := ⟨⟨u.val + 1, by omega⟩, rfl⟩
        exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by unfold cyc; omega⟩
  · by_cases h2 : i.val - u.val ≤ m
    · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = u.val + 1 := ⟨⟨u.val + 1, by omega⟩, rfl⟩
      exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by unfold cyc; omega⟩
    · by_cases h3 : u.val = 0
      · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = 2 * m - 1 :=
          ⟨⟨2 * m - 1, by omega⟩, rfl⟩
        exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by unfold cyc; omega⟩
      · obtain ⟨w, hw⟩ : ∃ w : Fin (2 * m), w.val = u.val - 1 := ⟨⟨u.val - 1, by omega⟩, rfl⟩
        exact ⟨w, (mobius_adj_iff hm u w).2 (by omega), by unfold cyc; omega⟩

theorem mobius_cert {m : ℕ} (hm : 2 ≤ m) (i u : Fin (2 * m)) :
    (mobiusLadder (2 * m)).Reachable i u ∧
      (mobiusLadder (2 * m)).dist i u = mdist m i.val u.val := by
  have hi := i.isLt
  have h0 : mdist m i.val i.val = 0 := by unfold mdist cyc; omega
  have hz : ∀ u : Fin (2 * m), mdist m i.val u.val = 0 → u = i := by
    intro u hu
    have := u.isLt
    apply Fin.ext
    unfold mdist cyc at hu
    omega
  have hlip : ∀ a b : Fin (2 * m), (mobiusLadder (2 * m)).Adj a b →
      mdist m i.val b.val ≤ mdist m i.val a.val + 1 := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    rw [mobius_adj_iff hm] at hab
    have hca := cyc_le (m := m) hi ha
    have hcb := cyc_le (m := m) hi hb
    have key : (cyc m i.val b.val ≤ cyc m i.val a.val + 1 ∧
        cyc m i.val a.val ≤ cyc m i.val b.val + 1) ∨
        cyc m i.val a.val + cyc m i.val b.val = m := by
      rcases hab with h | h | h | h | h | h
      all_goals first
        | (left; unfold cyc; constructor <;> omega)
        | (right; unfold cyc; omega)
    unfold mdist
    omega
  have hdesc : ∀ u : Fin (2 * m), 0 < mdist m i.val u.val →
      ∃ w, (mobiusLadder (2 * m)).Adj u w ∧ mdist m i.val w.val + 1 = mdist m i.val u.val := by
    intro u hu
    have hu' := u.isLt
    have hne : i.val ≠ u.val := by
      intro h
      rw [← h] at hu
      unfold mdist cyc at hu
      omega
    have hcu := cyc_le (m := m) hi hu'
    by_cases hc : 2 * cyc m i.val u.val ≤ m + 1
    · obtain ⟨w, hw, hcw⟩ := exists_cyc_pred hm i u hne
      refine ⟨w, hw, ?_⟩
      unfold mdist
      omega
    · obtain ⟨w, hw, hwv⟩ := exists_anti hm u
      refine ⟨w, hw, ?_⟩
      have hw' := w.isLt
      have hanti : cyc m i.val u.val + cyc m i.val w.val = m := by unfold cyc; omega
      unfold mdist
      omega
  exact dist_eq_of_cert (G := mobiusLadder (2 * m)) (s := i) (fun u => mdist m i.val u.val)
    h0 hz hlip hdesc u

/-- Exact distance formula on `M_{2m}`: `d(i, j) = min (c, m + 1 - c)`, `c` the cyclic distance. -/
theorem mobiusLadder_dist {m : ℕ} (hm : 2 ≤ m) (i j : Fin (2 * m)) :
    (mobiusLadder (2 * m)).dist i j = mdist m i.val j.val :=
  (mobius_cert hm i j).2

theorem mobiusLadder_connected {m : ℕ} (hm : 2 ≤ m) : (mobiusLadder (2 * m)).Connected := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.Connected.mk (fun i u => (mobius_cert hm i u).1)

theorem mobius_three_nbrs {m : ℕ} (hm : 2 ≤ m) (x : Fin (2 * m)) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (mobiusLadder (2 * m)).Adj x a ∧
      (mobiusLadder (2 * m)).Adj x b ∧ (mobiusLadder (2 * m)).Adj x c := by
  have hx := x.isLt
  obtain ⟨a, ha⟩ : ∃ w : Fin (2 * m), w.val = if x.val + 1 = 2 * m then 0 else x.val + 1 :=
    ⟨⟨if x.val + 1 = 2 * m then 0 else x.val + 1, by split <;> omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ w : Fin (2 * m), w.val = if x.val = 0 then 2 * m - 1 else x.val - 1 :=
    ⟨⟨if x.val = 0 then 2 * m - 1 else x.val - 1, by split <;> omega⟩, rfl⟩
  obtain ⟨c, hxc, hc⟩ := exists_anti hm x
  have hc' := c.isLt
  refine ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, hxc⟩
  · rw [Ne, Fin.ext_iff]; split_ifs at ha hb <;> omega
  · rw [Ne, Fin.ext_iff]; split_ifs at ha <;> omega
  · rw [Ne, Fin.ext_iff]; split_ifs at hb <;> omega
  · rw [mobius_adj_iff hm]; split_ifs at ha <;> omega
  · rw [mobius_adj_iff hm]; split_ifs at hb <;> omega

/-- `p(M_{2m}) ≥ 3` for every `m ≥ 2`. -/
theorem mobiusLadder_partitionDim_ge_three (m : ℕ) (hm : 2 ≤ m) :
    3 ≤ partitionDim (mobiusLadder (2 * m)) :=
  partitionDim_ge_three (mobiusLadder_connected hm) (mobius_three_nbrs hm)

theorem mobius_no_small {m : ℕ} (hm : 2 ≤ m) :
    ∀ k < 3, ¬ ∃ π : Fin (2 * m) → Fin k,
      Function.Surjective π ∧ IsResolvingPartition (mobiusLadder (2 * m)) π :=
  no_small_resolving (mobiusLadder_connected hm) (mobius_three_nbrs hm)

theorem mdist_lt {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) : mdist m a b < 2 * m := by
  unfold mdist cyc
  omega

theorem mobius_good {m k : ℕ} (hm : 2 ≤ m) (π : Fin (2 * m) → Fin k)
    (h : goodB (List.finRange (2 * m)) (fun a b => mdist m a.val b.val) (2 * m) k π = true) :
    Function.Surjective π ∧ IsResolvingPartition (mobiusLadder (2 * m)) π :=
  goodB_sound _ _ (fun u => List.mem_finRange u) _ (fun v u => mobiusLadder_dist hm v u) _
    (fun _ _ => mdist_lt (by omega) _ _) π h

theorem mobius_no_three {m N : ℕ} (hm : 2 ≤ m) (e : Fin (2 * m) ≃ Fin (N + 1))
    (v0 : Fin (2 * m)) (he : e v0 = 0)
    (hcheck : (labelings 3 N).all (fun τ =>
      failB (List.finRange (2 * m)) (fun a b => mdist m a.val b.val) (2 * m) 3
        ((Fin.cons (0 : Fin 3) τ : Fin (N + 1) → Fin 3) ∘ e)) = true) :
    ¬ ∃ π : Fin (2 * m) → Fin 3,
      Function.Surjective π ∧ IsResolvingPartition (mobiusLadder (2 * m)) π :=
  no_resolving_of_check (k := 2) _ _ (fun u => List.mem_finRange u) (List.nodup_finRange _) _
    (fun v u => mobiusLadder_dist hm v u) _ (fun _ _ => mdist_lt (by omega) _ _) e v0 he hcheck

theorem mobius_pd_four {m : ℕ} (hm : 2 ≤ m) (π : Fin (2 * m) → Fin 4)
    (hπ : Function.Surjective π ∧ IsResolvingPartition (mobiusLadder (2 * m)) π)
    (h3 : ¬ ∃ π : Fin (2 * m) → Fin 3,
      Function.Surjective π ∧ IsResolvingPartition (mobiusLadder (2 * m)) π) :
    partitionDim (mobiusLadder (2 * m)) = 4 := by
  apply partitionDim_eq_of ⟨π, hπ⟩
  intro k hk
  rcases (show k < 3 ∨ k = 3 by omega) with h | rfl
  · exact mobius_no_small hm k h
  · exact h3

theorem mobius_pd_three {m : ℕ} (hm : 2 ≤ m) (π : Fin (2 * m) → Fin 3)
    (hπ : Function.Surjective π ∧ IsResolvingPartition (mobiusLadder (2 * m)) π) :
    partitionDim (mobiusLadder (2 * m)) = 3 :=
  partitionDim_eq_of ⟨π, hπ⟩ (mobius_no_small hm)

theorem pd_M4 : partitionDim (mobiusLadder (2 * 2)) = 4 :=
  mobius_pd_four (by norm_num) (![0, 1, 2, 3] : Fin (2 * 2) → Fin 4)
    (mobius_good (by norm_num) _ (by decide +kernel))
    (mobius_no_three (N := 3) (by norm_num) (Equiv.refl _) ⟨0, by norm_num⟩ rfl
      (by decide +kernel))

theorem pd_M6 : partitionDim (mobiusLadder (2 * 3)) = 4 :=
  mobius_pd_four (by norm_num) (![0, 0, 1, 1, 2, 3] : Fin (2 * 3) → Fin 4)
    (mobius_good (by norm_num) _ (by decide +kernel))
    (mobius_no_three (N := 5) (by norm_num) (Equiv.refl _) ⟨0, by norm_num⟩ rfl
      (by decide +kernel))

theorem pd_M8 : partitionDim (mobiusLadder (2 * 4)) = 4 :=
  mobius_pd_four (by norm_num) (![0, 0, 0, 1, 0, 0, 2, 3] : Fin (2 * 4) → Fin 4)
    (mobius_good (by norm_num) _ (by decide +kernel))
    (mobius_no_three (N := 7) (by norm_num) (Equiv.refl _) ⟨0, by norm_num⟩ rfl
      (by decide +kernel))

theorem pd_M10 : partitionDim (mobiusLadder (2 * 5)) = 3 :=
  mobius_pd_three (by norm_num) (![0, 0, 0, 1, 2, 2, 0, 1, 1, 2] : Fin (2 * 5) → Fin 3)
    (mobius_good (by norm_num) _ (by decide +kernel))

/-- `p(M_4) = p(M_6) = p(M_8) = 4` (`M_4 = K_4`, `M_6 ≅ K_{3,3}`, `M_8` the Wagner graph). -/
theorem mobiusLadder_partitionDim_small :
    partitionDim (mobiusLadder 4) = 4 ∧ partitionDim (mobiusLadder 6) = 4 ∧
      partitionDim (mobiusLadder 8) = 4 :=
  ⟨pd_M4, pd_M6, pd_M8⟩

/-- `p(M_10) = 3`, witnessed by `S_2 = {3, 7, 8}`, `S_3 = {4, 5, 9}`. -/
theorem mobiusLadder_partitionDim_ten : partitionDim (mobiusLadder 10) = 3 := pd_M10

/-! ### Explicit 3-partitions for `m ≥ 6`

Pattern A (`m` even): `S_2 = {0, m}`, `S_3 = {1, 2}`.
Pattern A' (`m` odd): `S_2 = {0, m - 1, m}`, `S_3 = {1, 2}`.
Class indices: `S_1 ↦ 0`, `S_2 ↦ 1`, `S_3 ↦ 2`. -/

def clsA (m v : ℕ) : ℕ := if v = 0 ∨ v = m then 1 else if v = 1 ∨ v = 2 then 2 else 0

def clsO (m v : ℕ) : ℕ :=
  if v = 0 ∨ v + 1 = m ∨ v = m then 1 else if v = 1 ∨ v = 2 then 2 else 0

def aA (m v : ℕ) : ℕ := min (mdist m v 0) (mdist m v m)

def aO (m v : ℕ) : ℕ := min (mdist m v 0) (min (mdist m v (m - 1)) (mdist m v m))

def bP (m v : ℕ) : ℕ := min (mdist m v 1) (mdist m v 2)

theorem clsA_cases (m v : ℕ) (hm : 3 ≤ m) :
    ((v = 0 ∨ v = m) ∧ clsA m v = 1) ∨ ((v = 1 ∨ v = 2) ∧ clsA m v = 2) ∨
      ((v ≠ 0 ∧ v ≠ m ∧ v ≠ 1 ∧ v ≠ 2) ∧ clsA m v = 0) := by
  unfold clsA
  split_ifs <;> omega

theorem clsO_cases (m v : ℕ) (hm : 4 ≤ m) :
    ((v = 0 ∨ v + 1 = m ∨ v = m) ∧ clsO m v = 1) ∨ ((v = 1 ∨ v = 2) ∧ clsO m v = 2) ∨
      ((v ≠ 0 ∧ v + 1 ≠ m ∧ v ≠ m ∧ v ≠ 1 ∧ v ≠ 2) ∧ clsO m v = 0) := by
  unfold clsO
  split_ifs <;> omega

/-- Representations of the vertices of `S_1` under Pattern A. -/
theorem regionA (m v : ℕ) (hm : 6 ≤ m) (hv : v < 2 * m) (h0 : v ≠ 0) (h1 : v ≠ 1)
    (h2 : v ≠ 2) (hmv : v ≠ m) :
    (3 ≤ v ∧ v < m ∧ aA m v = min v (m - v) ∧ bP m v = min (v - 2) (m + 2 - v)) ∨
      (v = m + 1 ∧ aA m v = 1 ∧ bP m v = 1) ∨
      (m + 2 ≤ v ∧ aA m v = min (v - m) (2 * m - v) ∧
        bP m v = min (v - m - 1) (2 * m + 1 - v)) := by
  rcases (show (3 ≤ v ∧ v < m) ∨ v = m + 1 ∨ m + 2 ≤ v by omega) with h | h | h
  · have e0 : cyc m v 0 = v := by unfold cyc; omega
    have em : cyc m v m = m - v := by unfold cyc; omega
    have e1 : cyc m v 1 = v - 1 := by unfold cyc; omega
    have e2 : cyc m v 2 = v - 2 := by unfold cyc; omega
    left
    refine ⟨h.1, h.2, ?_, ?_⟩
    · simp only [aA, mdist, e0, em]; omega
    · simp only [bP, mdist, e1, e2]; omega
  · subst h
    have e0 : cyc m (m + 1) 0 = m - 1 := by unfold cyc; omega
    have em : cyc m (m + 1) m = 1 := by unfold cyc; omega
    have e1 : cyc m (m + 1) 1 = m := by unfold cyc; omega
    have e2 : cyc m (m + 1) 2 = m - 1 := by unfold cyc; omega
    right; left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [aA, mdist, e0, em]; omega
    · simp only [bP, mdist, e1, e2]; omega
  · have e0 : cyc m v 0 = 2 * m - v := by unfold cyc; omega
    have em : cyc m v m = v - m := by unfold cyc; omega
    have e1 : cyc m v 1 = 2 * m + 1 - v := by unfold cyc; omega
    have e2 : cyc m v 2 = 2 * m + 2 - v := by unfold cyc; omega
    right; right
    refine ⟨h, ?_, ?_⟩
    · simp only [aA, mdist, e0, em]; omega
    · simp only [bP, mdist, e1, e2]; omega

/-- Representations of the vertices of `S_1` under Pattern A'. -/
theorem regionO (m v : ℕ) (hm : 7 ≤ m) (hv : v < 2 * m) (h0 : v ≠ 0) (h1 : v ≠ 1)
    (h2 : v ≠ 2) (hmv : v ≠ m) (hmv' : v + 1 ≠ m) :
    (3 ≤ v ∧ v + 2 ≤ m ∧ aO m v = min v (m - 1 - v) ∧ bP m v = min (v - 2) (m + 2 - v)) ∨
      (v = m + 1 ∧ aO m v = 1 ∧ bP m v = 1) ∨
      (m + 2 ≤ v ∧ aO m v = min (v - m) (2 * m - v) ∧
        bP m v = min (v - m - 1) (2 * m + 1 - v)) := by
  rcases (show (3 ≤ v ∧ v + 2 ≤ m) ∨ v = m + 1 ∨ m + 2 ≤ v by omega) with h | h | h
  · have e0 : cyc m v 0 = v := by unfold cyc; omega
    have em' : cyc m v (m - 1) = m - 1 - v := by unfold cyc; omega
    have em : cyc m v m = m - v := by unfold cyc; omega
    have e1 : cyc m v 1 = v - 1 := by unfold cyc; omega
    have e2 : cyc m v 2 = v - 2 := by unfold cyc; omega
    left
    refine ⟨h.1, h.2, ?_, ?_⟩
    · simp only [aO, mdist, e0, em', em]; omega
    · simp only [bP, mdist, e1, e2]; omega
  · subst h
    have e0 : cyc m (m + 1) 0 = m - 1 := by unfold cyc; omega
    have em' : cyc m (m + 1) (m - 1) = 2 := by unfold cyc; omega
    have em : cyc m (m + 1) m = 1 := by unfold cyc; omega
    have e1 : cyc m (m + 1) 1 = m := by unfold cyc; omega
    have e2 : cyc m (m + 1) 2 = m - 1 := by unfold cyc; omega
    right; left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [aO, mdist, e0, em', em]; omega
    · simp only [bP, mdist, e1, e2]; omega
  · have e0 : cyc m v 0 = 2 * m - v := by unfold cyc; omega
    have em' : cyc m v (m - 1) = v - m + 1 := by unfold cyc; omega
    have em : cyc m v m = v - m := by unfold cyc; omega
    have e1 : cyc m v 1 = 2 * m + 1 - v := by unfold cyc; omega
    have e2 : cyc m v 2 = 2 * m + 2 - v := by unfold cyc; omega
    right; right
    refine ⟨h, ?_, ?_⟩
    · simp only [aO, mdist, e0, em', em]; omega
    · simp only [bP, mdist, e1, e2]; omega

theorem injA (m v w : ℕ) (hm : 6 ≤ m) (he : m % 2 = 0) (hv : v < 2 * m) (hw : w < 2 * m)
    (hc : clsA m v = clsA m w) (ha : aA m v = aA m w) (hb : bP m v = bP m w) : v = w := by
  have b0 : bP m 0 = 1 := by unfold bP mdist cyc; omega
  have bm : bP m m = 2 := by unfold bP mdist cyc; omega
  have a1 : aA m 1 = 1 := by unfold aA mdist cyc; omega
  have a2 : aA m 2 = 2 := by unfold aA mdist cyc; omega
  rcases clsA_cases m v (by omega) with ⟨hv1, hcv⟩ | ⟨hv1, hcv⟩ | ⟨hv1, hcv⟩
  · rcases clsA_cases m w (by omega) with ⟨hw1, hcw⟩ | ⟨_, hcw⟩ | ⟨_, hcw⟩
    · rcases hv1 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> omega
    · omega
    · omega
  · rcases clsA_cases m w (by omega) with ⟨_, hcw⟩ | ⟨hw1, hcw⟩ | ⟨_, hcw⟩
    · omega
    · rcases hv1 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> omega
    · omega
  · rcases clsA_cases m w (by omega) with ⟨_, hcw⟩ | ⟨_, hcw⟩ | ⟨hw1, hcw⟩
    · omega
    · omega
    · obtain ⟨hv0, hvm, hv1', hv2⟩ := hv1
      obtain ⟨hw0, hwm, hw1', hw2⟩ := hw1
      rcases regionA m v hm hv hv0 hv1' hv2 hvm with h | h | h <;>
        rcases regionA m w hm hw hw0 hw1' hw2 hwm with h' | h' | h' <;> omega

theorem injO (m v w : ℕ) (hm : 7 ≤ m) (ho : m % 2 = 1) (hv : v < 2 * m) (hw : w < 2 * m)
    (hc : clsO m v = clsO m w) (ha : aO m v = aO m w) (hb : bP m v = bP m w) : v = w := by
  have b0 : bP m 0 = 1 := by unfold bP mdist cyc; omega
  have bm : bP m m = 2 := by unfold bP mdist cyc; omega
  have bm' : bP m (m - 1) = 3 := by unfold bP mdist cyc; omega
  have a1 : aO m 1 = 1 := by unfold aO mdist cyc; omega
  have a2 : aO m 2 = 2 := by unfold aO mdist cyc; omega
  rcases clsO_cases m v (by omega) with ⟨hv1, hcv⟩ | ⟨hv1, hcv⟩ | ⟨hv1, hcv⟩
  · rcases clsO_cases m w (by omega) with ⟨hw1, hcw⟩ | ⟨_, hcw⟩ | ⟨_, hcw⟩
    · have hv1' : v = 0 ∨ v = m - 1 ∨ v = m := by omega
      have hw1' : w = 0 ∨ w = m - 1 ∨ w = m := by omega
      rcases hv1' with rfl | rfl | rfl <;> rcases hw1' with rfl | rfl | rfl <;> omega
    · omega
    · omega
  · rcases clsO_cases m w (by omega) with ⟨_, hcw⟩ | ⟨hw1, hcw⟩ | ⟨_, hcw⟩
    · omega
    · rcases hv1 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> omega
    · omega
  · rcases clsO_cases m w (by omega) with ⟨_, hcw⟩ | ⟨_, hcw⟩ | ⟨hw1, hcw⟩
    · omega
    · omega
    · obtain ⟨hv0, hvm', hvm, hv1', hv2⟩ := hv1
      obtain ⟨hw0, hwm', hwm, hw1', hw2⟩ := hw1
      rcases regionO m v hm hv hv0 hv1' hv2 hvm hvm' with h | h | h <;>
        rcases regionO m w hm hw hw0 hw1' hw2 hwm hwm' with h' | h' | h' <;> omega

/-- Pattern A as a labeling of `Fin (2m)`. -/
def piA (m : ℕ) (v : Fin (2 * m)) : Fin 3 := ⟨clsA m v.val, by unfold clsA; split_ifs <;> omega⟩

/-- Pattern A' as a labeling of `Fin (2m)`. -/
def piO (m : ℕ) (v : Fin (2 * m)) : Fin 3 := ⟨clsO m v.val, by unfold clsO; split_ifs <;> omega⟩

theorem piA_eq_one {m : ℕ} (hm : 6 ≤ m) (u : Fin (2 * m)) :
    piA m u = 1 ↔ u.val = 0 ∨ u.val = m := by
  rw [Fin.ext_iff]
  show clsA m u.val = 1 ↔ _
  rcases clsA_cases m u.val (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

theorem piA_eq_two {m : ℕ} (hm : 6 ≤ m) (u : Fin (2 * m)) :
    piA m u = 2 ↔ u.val = 1 ∨ u.val = 2 := by
  rw [Fin.ext_iff]
  show clsA m u.val = 2 ↔ _
  rcases clsA_cases m u.val (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

theorem piO_eq_one {m : ℕ} (hm : 7 ≤ m) (u : Fin (2 * m)) :
    piO m u = 1 ↔ u.val = 0 ∨ u.val + 1 = m ∨ u.val = m := by
  rw [Fin.ext_iff]
  show clsO m u.val = 1 ↔ _
  rcases clsO_cases m u.val (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

theorem piO_eq_two {m : ℕ} (hm : 7 ≤ m) (u : Fin (2 * m)) :
    piO m u = 2 ↔ u.val = 1 ∨ u.val = 2 := by
  rw [Fin.ext_iff]
  show clsO m u.val = 2 ↔ _
  rcases clsO_cases m u.val (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

/-- Distance to a class `{p, q}` is the smaller of the two distances. -/
theorem classDist_pair {m : ℕ} (hm : 2 ≤ m) {π : Fin (2 * m) → Fin 3} {j : Fin 3}
    (v : Fin (2 * m)) (p q : ℕ) (hp : p < 2 * m) (hq : q < 2 * m)
    (hcls : ∀ u : Fin (2 * m), π u = j ↔ u.val = p ∨ u.val = q) :
    classDist (mobiusLadder (2 * m)) π v j = min (mdist m v.val p) (mdist m v.val q) := by
  apply classDist_eq_of
  · rcases min_choice (mdist m v.val p) (mdist m v.val q) with h | h
    · exact ⟨⟨p, hp⟩, (hcls _).2 (Or.inl rfl), by rw [mobiusLadder_dist hm]; exact h.symm⟩
    · exact ⟨⟨q, hq⟩, (hcls _).2 (Or.inr rfl), by rw [mobiusLadder_dist hm]; exact h.symm⟩
  · intro u hu
    rw [mobiusLadder_dist hm]
    rcases (hcls u).1 hu with h | h <;> rw [h] <;> omega

/-- Distance to a class `{p, q, r}` is the least of the three distances. -/
theorem classDist_triple {m : ℕ} (hm : 2 ≤ m) {π : Fin (2 * m) → Fin 3} {j : Fin 3}
    (v : Fin (2 * m)) (p q r : ℕ) (hp : p < 2 * m) (hq : q < 2 * m) (hr : r < 2 * m)
    (hcls : ∀ u : Fin (2 * m), π u = j ↔ u.val = p ∨ u.val = q ∨ u.val = r) :
    classDist (mobiusLadder (2 * m)) π v j =
      min (mdist m v.val p) (min (mdist m v.val q) (mdist m v.val r)) := by
  apply classDist_eq_of
  · rcases min_choice (mdist m v.val p) (min (mdist m v.val q) (mdist m v.val r)) with h | h
    · exact ⟨⟨p, hp⟩, (hcls _).2 (Or.inl rfl), by rw [mobiusLadder_dist hm]; exact h.symm⟩
    · rcases min_choice (mdist m v.val q) (mdist m v.val r) with h' | h'
      · exact ⟨⟨q, hq⟩, (hcls _).2 (Or.inr (Or.inl rfl)),
          by rw [mobiusLadder_dist hm]; show mdist m v.val q = _; omega⟩
      · exact ⟨⟨r, hr⟩, (hcls _).2 (Or.inr (Or.inr rfl)),
          by rw [mobiusLadder_dist hm]; show mdist m v.val r = _; omega⟩
  · intro u hu
    rw [mobiusLadder_dist hm]
    rcases (hcls u).1 hu with h | h | h <;> rw [h] <;> omega

theorem piA_resolving {m : ℕ} (hm : 6 ≤ m) (he : m % 2 = 0) :
    Function.Surjective (piA m) ∧ IsResolvingPartition (mobiusLadder (2 * m)) (piA m) := by
  have hm2 : 2 ≤ m := by omega
  have c1 : ∀ v : Fin (2 * m), classDist (mobiusLadder (2 * m)) (piA m) v 1 = aA m v.val :=
    fun v => classDist_pair hm2 v 0 m (by omega) (by omega) (piA_eq_one hm)
  have c2 : ∀ v : Fin (2 * m), classDist (mobiusLadder (2 * m)) (piA m) v 2 = bP m v.val :=
    fun v => classDist_pair hm2 v 1 2 (by omega) (by omega) (piA_eq_two hm)
  refine ⟨?_, resolving_of (mobiusLadder_connected hm2) ?_⟩
  · intro j
    fin_cases j
    · refine ⟨⟨3, by omega⟩, Fin.ext ?_⟩
      show clsA m 3 = 0
      rcases clsA_cases m 3 (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · exact ⟨⟨0, by omega⟩, (piA_eq_one hm _).2 (Or.inl rfl)⟩
    · exact ⟨⟨1, by omega⟩, (piA_eq_two hm _).2 (Or.inl rfl)⟩
  · intro v w hc hj
    apply Fin.ext
    have ha := hj 1
    have hb := hj 2
    rw [c1, c1] at ha
    rw [c2, c2] at hb
    exact injA m v.val w.val hm he v.isLt w.isLt (congrArg Fin.val hc) ha hb

theorem piO_resolving {m : ℕ} (hm : 7 ≤ m) (ho : m % 2 = 1) :
    Function.Surjective (piO m) ∧ IsResolvingPartition (mobiusLadder (2 * m)) (piO m) := by
  have hm2 : 2 ≤ m := by omega
  have c1 : ∀ v : Fin (2 * m), classDist (mobiusLadder (2 * m)) (piO m) v 1 = aO m v.val :=
    fun v => classDist_triple hm2 v 0 (m - 1) m (by omega) (by omega) (by omega)
      (fun u => (piO_eq_one hm u).trans (by omega))
  have c2 : ∀ v : Fin (2 * m), classDist (mobiusLadder (2 * m)) (piO m) v 2 = bP m v.val :=
    fun v => classDist_pair hm2 v 1 2 (by omega) (by omega) (piO_eq_two hm)
  refine ⟨?_, resolving_of (mobiusLadder_connected hm2) ?_⟩
  · intro j
    fin_cases j
    · refine ⟨⟨3, by omega⟩, Fin.ext ?_⟩
      show clsO m 3 = 0
      rcases clsO_cases m 3 (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · exact ⟨⟨0, by omega⟩, (piO_eq_one hm _).2 (Or.inl rfl)⟩
    · exact ⟨⟨1, by omega⟩, (piO_eq_two hm _).2 (Or.inl rfl)⟩
  · intro v w hc hj
    apply Fin.ext
    have ha := hj 1
    have hb := hj 2
    rw [c1, c1] at ha
    rw [c2, c2] at hb
    exact injO m v.val w.val hm ho v.isLt w.isLt (congrArg Fin.val hc) ha hb

/-- `p(M_n) = 3` for every even `n = 2m ≥ 12`. -/
theorem mobiusLadder_partitionDim_ge_twelve (m : ℕ) (hm : 6 ≤ m) :
    partitionDim (mobiusLadder (2 * m)) = 3 := by
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · exact mobius_pd_three (by omega) _ (piA_resolving hm he)
  · exact mobius_pd_three (by omega) _ (piO_resolving (by omega) ho)

/-- **Möbius half of Problem 1.** `p(M_{2m}) = 4` for `m ≤ 4` and `p(M_{2m}) = 3` for `m ≥ 5`. -/
theorem fredlina_mobius_partitionDim :
    ∀ m : ℕ, 2 ≤ m → partitionDim (mobiusLadder (2 * m)) = if m ≤ 4 then 4 else 3 := by
  intro m hm
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | rfl | rfl | h
  · rw [if_pos (show (2 : ℕ) ≤ 4 by norm_num)]; exact pd_M4
  · rw [if_pos (show (3 : ℕ) ≤ 4 by norm_num)]; exact pd_M6
  · rw [if_pos (show (4 : ℕ) ≤ 4 by norm_num)]; exact pd_M8
  · rw [if_neg (show ¬ (5 : ℕ) ≤ 4 by norm_num)]; exact pd_M10
  · rw [if_neg (show ¬ m ≤ 4 by omega)]; exact mobiusLadder_partitionDim_ge_twelve m h

/-! ## Burger graphs -/

/-- Generating relation of the burger graph `B(n, q)` (Definition 1.2 of the paper), 0-indexed:
`Sum.inl i` is `v_{i+1}`, `Sum.inr i` is `u_{i+1}`; edges `v_i v_{i+1}`, `u_i u_{i+1}` (indices
mod `n`) and `v_i u_{σ(i)}`. -/
def burgerRel (n : ℕ) (σ : Equiv.Perm (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl i, .inl j => j.val = (i.val + 1) % n
  | .inr i, .inr j => j.val = (i.val + 1) % n
  | .inl i, .inr j => j = σ i
  | .inr _, .inl _ => False

instance burgerRel.decidable (n : ℕ) (σ : Equiv.Perm (Fin n)) : DecidableRel (burgerRel n σ) :=
  fun a b =>
    match a, b with
    | .inl i, .inl j => inferInstanceAs (Decidable (j.val = (i.val + 1) % n))
    | .inr i, .inr j => inferInstanceAs (Decidable (j.val = (i.val + 1) % n))
    | .inl i, .inr j => inferInstanceAs (Decidable (j = σ i))
    | .inr _, .inl _ => inferInstanceAs (Decidable False)

/-- The burger graph `B(n, q)` determined by the permutation `σ`. -/
def burgerGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj a b := a ≠ b ∧ (burgerRel n σ a b ∨ burgerRel n σ b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance burgerGraph.decidableAdj (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    DecidableRel (burgerGraph n σ).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (burgerRel n σ a b ∨ burgerRel n σ b a)))

/-- Admissibility of `σ` for range `q` (0-indexed form of `|σ(i) - i| ≤ q`, `σ(1) = q + 1`). -/
def IsBurgerPerm (n q : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin n, (σ i).val ≤ i.val + q ∧ i.val ≤ (σ i).val + q) ∧
    ∀ i : Fin n, i.val = 0 → (σ i).val = q

/-- `σ_min = (1 2)`. -/
def sigmaMin : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- `σ_full = (1 2)(3 4)`. -/
def sigmaFull : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Vertex order used by the distance tables: `v_i ↦ i`, `u_i ↦ 4 + i`. -/
def bIdx : Fin 4 ⊕ Fin 4 ≃ Fin (7 + 1) := finSumFinEquiv

/-- Vertex list of `B(4, 1)`. -/
def bVerts : List (Fin 4 ⊕ Fin 4) := (List.finRange 4).map Sum.inl ++ (List.finRange 4).map Sum.inr

theorem bVerts_mem (u : Fin 4 ⊕ Fin 4) : u ∈ bVerts := by
  cases u <;> simp [bVerts]

theorem bVerts_nodup : bVerts.Nodup := by decide +kernel

def tblMin : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 2, 1, 2, 1, 2, 2], ![1, 0, 1, 2, 1, 2, 2, 2], ![2, 1, 0, 1, 2, 2, 1, 2],
    ![1, 2, 1, 0, 2, 2, 2, 1], ![2, 1, 2, 2, 0, 1, 2, 1], ![1, 2, 2, 2, 1, 0, 1, 2],
    ![2, 2, 1, 2, 2, 1, 0, 1], ![2, 2, 2, 1, 1, 2, 1, 0]]

def tblFull : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 2, 1, 2, 1, 2, 3], ![1, 0, 1, 2, 1, 2, 3, 2], ![2, 1, 0, 1, 2, 3, 2, 1],
    ![1, 2, 1, 0, 3, 2, 1, 2], ![2, 1, 2, 3, 0, 1, 2, 1], ![1, 2, 3, 2, 1, 0, 1, 2],
    ![2, 3, 2, 1, 2, 1, 0, 1], ![3, 2, 1, 2, 1, 2, 1, 0]]

def bD (t : Fin 8 → Fin 8 → ℕ) (a b : Fin 4 ⊕ Fin 4) : ℕ := t (bIdx a) (bIdx b)

/-- A distance table checked edge by edge gives the graph distance. -/
theorem table_dist {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (D : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → ℕ)
    (hz : ∀ s u, D s u = 0 ↔ u = s) (hlip : ∀ s a b, G.Adj a b → D s b ≤ D s a + 1)
    (hdesc : ∀ s u, 0 < D s u → ∃ w, G.Adj u w ∧ D s w + 1 = D s u) (s u : Fin 4 ⊕ Fin 4) :
    G.Reachable s u ∧ G.dist s u = D s u :=
  dist_eq_of_cert (D s) ((hz s s).2 rfl) (fun u h => (hz s u).1 h) (hlip s) (hdesc s) u

theorem distMin : ∀ s u, (burgerGraph 4 sigmaMin).Reachable s u ∧
    (burgerGraph 4 sigmaMin).dist s u = bD tblMin s u :=
  table_dist _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem distFull : ∀ s u, (burgerGraph 4 sigmaFull).Reachable s u ∧
    (burgerGraph 4 sigmaFull).dist s u = bD tblFull s u :=
  table_dist _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem burger_connected {σ : Equiv.Perm (Fin 4)}
    (h : ∀ s u, (burgerGraph 4 σ).Reachable s u) : (burgerGraph 4 σ).Connected :=
  SimpleGraph.Connected.mk h

theorem burger_no_small {σ : Equiv.Perm (Fin 4)} (h : ∀ s u, (burgerGraph 4 σ).Reachable s u)
    (hdeg : ∀ x, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (burgerGraph 4 σ).Adj x a ∧
      (burgerGraph 4 σ).Adj x b ∧ (burgerGraph 4 σ).Adj x c) :
    ∀ k < 3, ¬ ∃ π : Fin 4 ⊕ Fin 4 → Fin k,
      Function.Surjective π ∧ IsResolvingPartition (burgerGraph 4 σ) π :=
  no_small_resolving (burger_connected h) hdeg

theorem burger_no_three {σ : Equiv.Perm (Fin 4)} (D : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → ℕ)
    (hD : ∀ v u, (burgerGraph 4 σ).dist v u = D v u) (hB : ∀ v u, D v u < 4)
    (hcheck : (labelings 3 7).all (fun τ =>
      failB bVerts D 4 3 ((Fin.cons (0 : Fin 3) τ : Fin (7 + 1) → Fin 3) ∘ bIdx)) = true) :
    ¬ ∃ π : Fin 4 ⊕ Fin 4 → Fin 3,
      Function.Surjective π ∧ IsResolvingPartition (burgerGraph 4 σ) π :=
  no_resolving_of_check (k := 2) _ bVerts bVerts_mem bVerts_nodup D hD 4 hB bIdx (Sum.inl 0) rfl
    hcheck

theorem burger_full_pd : partitionDim (burgerGraph 4 sigmaFull) = 3 :=
  partitionDim_eq_of
    ⟨(![0, 0, 0, 0, 0, 1, 1, 2] : Fin 8 → Fin 3) ∘ bIdx,
      goodB_sound _ bVerts bVerts_mem (bD tblFull) (fun s u => (distFull s u).2) 4
        (by decide +kernel) _ (by decide +kernel)⟩
    (burger_no_small (fun s u => (distFull s u).1) (by decide +kernel))

/-- No resolving 3-partition of `B(4, 1)` for `σ_min` (exhaustive over `3^7` labelings). -/
theorem burger_min_no_three : ¬ ∃ π : Fin 4 ⊕ Fin 4 → Fin 3,
    Function.Surjective π ∧ IsResolvingPartition (burgerGraph 4 sigmaMin) π :=
  burger_no_three (σ := sigmaMin) (bD tblMin) (fun s u => (distMin s u).2) (by decide +kernel)
    (by decide +kernel)

theorem burger_min_pd : partitionDim (burgerGraph 4 sigmaMin) = 4 := by
  apply partitionDim_eq_of
    ⟨(![0, 0, 0, 0, 0, 1, 2, 3] : Fin 8 → Fin 4) ∘ bIdx,
      goodB_sound _ bVerts bVerts_mem (bD tblMin) (fun s u => (distMin s u).2) 4
        (by decide +kernel) _ (by decide +kernel)⟩
  intro k hk
  rcases (show k < 3 ∨ k = 3 by omega) with h | rfl
  · exact burger_no_small (fun s u => (distMin s u).1) (by decide +kernel) k h
  · exact burger_min_no_three

/-- **Burger half of Problem 1.** `σ_min = (1 2)` and `σ_full = (1 2)(3 4)` are both admissible for
`B(4, 1)`, yet `p(B(4, 1)) = 3` for `σ_full` and `p(B(4, 1)) = 4` for `σ_min`; so `p(B(n, 1))` is not
determined by `n` alone. -/
theorem burger_depends_on_permutation :
    IsBurgerPerm 4 1 sigmaMin ∧ IsBurgerPerm 4 1 sigmaFull ∧
      partitionDim (burgerGraph 4 sigmaFull) = 3 ∧ partitionDim (burgerGraph 4 sigmaMin) = 4 :=
  ⟨by unfold IsBurgerPerm; decide +kernel, by unfold IsBurgerPerm; decide +kernel,
    burger_full_pd, burger_min_pd⟩

end FredlinaMobiusPartitionDim
