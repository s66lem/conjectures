import Mathlib

/-!
# Skewness of odd grids (Ng–Chia–Ong, AJC 96(3) 2026, Conjectures 1.3 and 2.4)

Planarity is defined combinatorially: a connected graph with at least two vertices is planar
when some rotation system has genus zero (`V + F = E + 2`), and a graph is planar when every
connected component is. Mathlib has no topological embedding theory for graphs, so this
definition is stated here.

Main result (`planar_edges_le`): a planar subgraph of a finite subgraph of the lattice `ℤ^d`
with an odd number `p ≥ 5` of vertices has at most `2p - 5` edges. Hence
`kainenMu H + 1 ≤ skewness H` (`kainenMu_add_one_le_skewness`). Specialisations give the lower
bounds `sk ≥ μ + 1` for `P_k^n` (`k` odd) and `P_k □ P_m □ P_n` (`k, m, n` odd). Combined with
the paper's upper bounds (Theorem 1.2 and Theorem 2.3(ii)) these give Conjectures 1.3 and 2.4.

Proof of the main result: a planar spanning subgraph with `2p - 4` edges is connected, and every
face of its rotation system is a non-backtracking closed walk of length 4, hence a unit square of
the lattice. The edge marking `b → b + e_i` marked iff `∑_{l > i} b_l` is odd puts an odd number
of marks on each unit square, while every edge lies on two face sides. So the number of faces
`p - 2` is even, contradicting `p` odd.
-/

namespace NgChiaOngSkewnessOddGrids

open Finset SimpleGraph Function

/-! ## Combinatorial-map planarity -/

section Planarity

variable {V : Type*}

/-- A rotation system: a permutation of darts preserving the tail vertex and acting
transitively on the darts at each vertex. -/
structure RotationSystem (G : SimpleGraph V) where
  σ : Equiv.Perm G.Dart
  fst_σ : ∀ d, (σ d).fst = d.fst
  transitive : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ∃ k : ℕ, (⇑σ)^[k] d₁ = d₂

namespace RotationSystem

variable {G : SimpleGraph V} (R : RotationSystem G)

/-- The face permutation `d ↦ σ (d.symm)`. -/
def face : Equiv.Perm G.Dart where
  toFun d := R.σ d.symm
  invFun d := (R.σ.symm d).symm
  left_inv d := by simp [Dart.symm_symm]
  right_inv d := by simp [Dart.symm_symm]

theorem face_apply (d : G.Dart) : R.face d = R.σ d.symm := rfl

theorem face_fst (d : G.Dart) : (R.face d).fst = d.snd := by
  rw [face_apply, R.fst_σ]; rfl

/-- The number of faces: the number of orbits of the face permutation. -/
noncomputable def numFaces : ℕ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid R.face))

end RotationSystem

/-- A connected graph is planar if it has at most one vertex, or some rotation system has
genus zero. -/
def IsConnectedPlanar {W : Type*} [Finite W] (G : SimpleGraph W) : Prop :=
  G.Connected ∧ (Nat.card W ≤ 1 ∨
    ∃ R : RotationSystem G, Nat.card W + R.numFaces = G.edgeSet.ncard + 2)

/-- A graph is planar if each connected component is planar. -/
def IsPlanar {W : Type*} [Finite W] (G : SimpleGraph W) : Prop :=
  ∀ C : G.ConnectedComponent, IsConnectedPlanar (G.induce C.supp)

/-- Skewness: the least number of edges whose removal leaves a planar graph. -/
noncomputable def skewness {W : Type*} [Finite W] (G : SimpleGraph W) : ℕ :=
  sInf {r | ∃ H ≤ G, IsPlanar H ∧ G.edgeSet.ncard - H.edgeSet.ncard ≤ r}

/-- Kainen's lower bound for girth 4: `μ(G) = q - 2 (p - 2)`. -/
noncomputable def kainenMu {W : Type*} (G : SimpleGraph W) : ℕ :=
  G.edgeSet.ncard - 2 * (Nat.card W - 2)

theorem isPlanar_bot {W : Type*} [Finite W] : IsPlanar (⊥ : SimpleGraph W) := by
  intro C
  refine ⟨C.connected_toSimpleGraph, Or.inl ?_⟩
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have : (⊥ : SimpleGraph W).Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
  exact Subtype.ext (reachable_bot.1 this)

end Planarity

/-! ## Rotation-system lemmas -/

section RS0

variable {W : Type*} {T : SimpleGraph W}

theorem forall_of_closed (hc : T.Connected) (P : W → Prop) {a : W} (ha : P a)
    (hP : ∀ u v, P u → T.Adj u v → P v) (w : W) : P w := by
  suffices ∀ {u v : W} (p : T.Walk u v), P u → P v by
    obtain ⟨p⟩ := hc.preconnected a w
    exact this p ha
  intro u v p
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (hP _ _ hu h)

theorem card_le_of_forall_mem [Fintype W] {s : Finset W} (h : ∀ w, w ∈ s) :
    Fintype.card W ≤ s.card := by
  rw [← Finset.card_univ]; exact Finset.card_le_card fun w _ => h w

namespace RotationSystem

variable (R : RotationSystem T)

theorem face_ne (d : T.Dart) : R.face d ≠ d := fun h => d.fst_ne_snd (by
  have := congrArg (fun e : T.Dart => e.fst) h; simp only [face_fst] at this; exact this.symm)

theorem darts_at {y w : T.Dart} (h1 : R.σ y = w) (h2 : R.σ w = y) (e : T.Dart)
    (he : e.fst = y.fst) : e = y ∨ e = w := by
  have key : ∀ k : ℕ, (⇑R.σ)^[k] y = y ∨ (⇑R.σ)^[k] y = w := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · exact Or.inr h1
      · exact Or.inl h2
  obtain ⟨k, rfl⟩ := R.transitive y e he.symm
  exact key k

theorem adj_of_darts {y w : T.Dart} (h1 : R.σ y = w) (h2 : R.σ w = y) {b : W}
    (hb : T.Adj y.fst b) : b = y.snd ∨ b = w.snd := by
  rcases R.darts_at h1 h2 ⟨(y.fst, b), hb⟩ rfl with h | h
  · exact Or.inl (congrArg (fun e : T.Dart => e.snd) h)
  · exact Or.inr (congrArg (fun e : T.Dart => e.snd) h)

end RotationSystem

end RS0

section RS

variable {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj]

namespace RotationSystem

variable (R : RotationSystem T)

omit [DecidableRel T.Adj] in
/-- A face orbit of length 2 forces at most two vertices. -/
theorem card_le_two_of_face_face (hc : T.Connected) {x : T.Dart}
    (hx : R.face (R.face x) = x) : Fintype.card W ≤ 2 := by
  have hy : R.face x = x.symm := by
    apply Dart.ext; apply Prod.ext
    · exact R.face_fst x
    · have := R.face_fst (R.face x); rw [hx] at this; exact this.symm
  have h1 : R.σ x.symm = x.symm := hy
  have h2 : R.σ x = x := by
    have := hx; rw [hy, face_apply, Dart.symm_symm] at this; exact this
  have hS : ∀ w : W, w ∈ ({x.fst, x.snd} : Finset W) := by
    refine forall_of_closed hc (· ∈ ({x.fst, x.snd} : Finset W)) (a := x.fst) (by simp) ?_
    intro u v hu huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · rcases R.adj_of_darts h2 h2 huv with h | h <;> simp [h]
    · rcases R.adj_of_darts (y := x.symm) h1 h1 huv with h | h <;> simp [h]
  exact (card_le_of_forall_mem hS).trans Finset.card_le_two

omit [DecidableRel T.Adj] in
/-- A backtracking dart in a face orbit of length 4 forces at most three vertices. -/
theorem card_le_three_of_backtrack (hc : T.Connected) {y : T.Dart}
    (h4 : R.face (R.face (R.face (R.face y))) = y) (hb : R.face y = y.symm) :
    Fintype.card W ≤ 3 := by
  have e2 : R.face (R.face y) = R.σ y := by rw [hb, face_apply, Dart.symm_symm]
  have e4 : R.face (R.face (R.σ y)) = y := by rw [← e2]; exact h4
  have ht : R.face (R.σ y) = (R.σ y).symm := by
    apply Dart.ext; apply Prod.ext
    · exact R.face_fst _
    · have := R.face_fst (R.face (R.σ y)); rw [e4] at this
      show _ = (R.σ y).fst
      rw [R.fst_σ]; exact this.symm
  have h1 : R.σ y.symm = y.symm := hb
  have h2 : R.σ (R.σ y).symm = (R.σ y).symm := ht
  have h3 : R.σ (R.σ y) = y := by
    have := e4; rw [ht, face_apply, Dart.symm_symm] at this; exact this
  have hS : ∀ w : W, w ∈ ({y.fst, y.snd, (R.σ y).snd} : Finset W) := by
    refine forall_of_closed hc (· ∈ ({y.fst, y.snd, (R.σ y).snd} : Finset W)) (a := y.fst)
      (by simp) ?_
    intro u v hu huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rcases R.adj_of_darts rfl h3 huv with h | h <;> simp [h]
    · rcases R.adj_of_darts (y := y.symm) h1 h1 huv with h | h <;> simp [h]
    · rcases R.adj_of_darts (y := (R.σ y).symm) h2 h2 huv with h | h <;>
        simp [h, R.fst_σ]
  exact (card_le_of_forall_mem hS).trans Finset.card_le_three

theorem two_le_orbSize (x : T.Dart) : 2 ≤ #(R.face.cycleOf x).support :=
  Equiv.Perm.two_le_card_support_cycleOf_iff.2 (R.face_ne x)

theorem pow_orbSize (x : T.Dart) : (R.face ^ #(R.face.cycleOf x).support) x = x := by
  have := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply R.face
    #(R.face.cycleOf x).support x
  rw [Nat.mod_self, pow_zero, Equiv.Perm.one_apply] at this
  exact this.symm

theorem sum_support_cycleOf {M : Type*} [AddCommMonoid M] (g : T.Dart → M) (x : T.Dart) :
    ∑ y ∈ (R.face.cycleOf x).support, g y =
      ∑ k ∈ range #(R.face.cycleOf x).support, g ((R.face ^ k) x) := by
  symm
  apply Finset.sum_nbij (fun k => (R.face ^ k) x)
  · intro k _
    rw [Equiv.Perm.mem_support_cycleOf_iff' (R.face_ne x)]
    exact ⟨k, by simp⟩
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h := (Equiv.Perm.zpow_eq_zpow_on_iff R.face (m := a) (n := b) (R.face_ne x)).1
      (by simpa using hab)
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
    exact_mod_cast h
  · intro y hy
    rw [mem_coe, Equiv.Perm.mem_support_cycleOf_iff' (R.face_ne x)] at hy
    obtain ⟨i, hi, rfl⟩ :=
      hy.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.2 (R.face_ne x))
    exact ⟨i, by simpa using hi, rfl⟩
  · intros; rfl

theorem sum_eq_sum_faces [Fintype (Quotient (Equiv.Perm.SameCycle.setoid R.face))]
    {M : Type*} [AddCommMonoid M] (g : T.Dart → M) :
    ∑ d, g d = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid R.face),
      ∑ y ∈ (R.face.cycleOf q.out).support, g y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun d => Quotient.mk (Equiv.Perm.SameCycle.setoid R.face) d) g]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  rw [Finset.mem_filter, Equiv.Perm.mem_support_cycleOf_iff' (R.face_ne _)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro rfl; exact Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid R.face) y
  · intro h
    rw [← Quotient.out_eq q]
    exact Quotient.sound (Equiv.Perm.SameCycle.symm h)

end RotationSystem

end RS

/-! ## The lattice `ℤ^d` -/

section Lattice

variable {dim : ℕ}

/-- The lattice graph on `ℤ^d`: `u ~ v` iff `v - u = ± e_i`. -/
def latticeGraph (dim : ℕ) : SimpleGraph (Fin dim → ℤ) where
  Adj u v := ∃ i, v = u + Pi.single i 1 ∨ u = v + Pi.single i 1
  symm := ⟨fun u v h => by
    obtain ⟨i, h⟩ := h
    exact ⟨i, h.symm⟩⟩
  loopless := ⟨fun u h => by
    obtain ⟨i, h | h⟩ := h <;>
    · have := congrFun h i; simp at this⟩

theorem latticeGraph_adj {u v : Fin dim → ℤ} :
    (latticeGraph dim).Adj u v ↔ ∃ i, v = u + Pi.single i 1 ∨ u = v + Pi.single i 1 := Iff.rfl

theorem pm_ne_zero {a : ℤ} (ha : a = 1 ∨ a = -1) : a ≠ 0 := by omega

theorem step {u v : Fin dim → ℤ} (h : (latticeGraph dim).Adj u v) :
    ∃ i a, (a = 1 ∨ a = -1) ∧ v = u + a • Pi.single i 1 := by
  obtain ⟨i, h | h⟩ := latticeGraph_adj.1 h
  · exact ⟨i, 1, Or.inl rfl, by rw [h, one_smul]⟩
  · refine ⟨i, -1, Or.inr rfl, ?_⟩
    rw [h]; ext l; simp

theorem sum_step (u : Fin dim → ℤ) (i : Fin dim) (a : ℤ) :
    ∑ l, (u + a • Pi.single i 1 : Fin dim → ℤ) l = ∑ l, u l + a := by
  simp [Finset.sum_add_distrib, Pi.single_apply]

/-- `∑_{l > i} u_l` modulo 2. -/
def fm (i : Fin dim) (u : Fin dim → ℤ) : ZMod 2 :=
  ∑ l ∈ univ.filter (fun l => i < l), (u l : ZMod 2)

theorem fm_add (i : Fin dim) (u w : Fin dim → ℤ) : fm i (u + w) = fm i u + fm i w := by
  simp only [fm, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib]

theorem fm_single (i j : Fin dim) (a : ℤ) :
    fm i (a • Pi.single j 1) = if i < j then (a : ZMod 2) else 0 := by
  simp [fm, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_filter]

theorem fm_add_single_self (i : Fin dim) (u : Fin dim → ℤ) (a : ℤ) :
    fm i (u + a • Pi.single i 1) = fm i u := by
  rw [fm_add, fm_single, if_neg (lt_irrefl i), add_zero]

/-- The mark of the lattice edge `{u, v}`: for `v = u ± e_i`, this is `∑_{l > i} u_l mod 2`. -/
def markPair (u v : Fin dim → ℤ) : ZMod 2 := ∑ i, if u i = v i then 0 else fm i u

theorem markPair_step (u : Fin dim → ℤ) (i : Fin dim) (a : ℤ) (ha : a ≠ 0) :
    markPair u (u + a • Pi.single i 1) = fm i u := by
  unfold markPair
  rw [Finset.sum_eq_single i]
  · rw [if_neg]; simpa using ha
  · intro j _ hj; rw [if_pos]; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem markPair_step' (u : Fin dim → ℤ) (i : Fin dim) (a : ℤ) (ha : a ≠ 0) :
    markPair (u + a • Pi.single i 1) u = fm i u := by
  unfold markPair
  rw [Finset.sum_eq_single i]
  · rw [if_neg, fm_add_single_self]; simpa using ha
  · intro j _ hj; rw [if_pos]; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem markPair_comm_of_adj {u v : Fin dim → ℤ} (h : (latticeGraph dim).Adj u v) :
    markPair v u = markPair u v := by
  obtain ⟨i, a, ha, rfl⟩ := step h
  rw [markPair_step u i a (pm_ne_zero ha), markPair_step' u i a (pm_ne_zero ha)]

theorem cast_pm {a : ℤ} (ha : a = 1 ∨ a = -1) : (a : ZMod 2) = 1 := by
  rcases ha with rfl | rfl <;> decide

/-- Every unit square carries an odd number of marks. -/
theorem square_marks (P : Fin dim → ℤ) {i j : Fin dim} (hij : i ≠ j) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    fm i P + fm j (P + a • Pi.single i 1) + fm i (P + a • Pi.single i 1 + b • Pi.single j 1)
      + fm j (P + a • Pi.single i 1 + b • Pi.single j 1 + (-a) • Pi.single i 1) = 1 := by
  simp only [fm_add, fm_single, lt_irrefl, if_false, Int.cast_neg, cast_pm ha, cast_pm hb,
    add_zero]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, if_true, not_lt.2 h.le, if_false, add_zero]
    generalize fm i P = X; generalize fm j P = Y; revert X Y; decide
  · simp only [h, if_true, not_lt.2 h.le, if_false, add_zero]
    generalize fm i P = X; generalize fm j P = Y; revert X Y; decide

/-- Four unit steps summing to zero without immediate reversal form a square. -/
theorem pairing {i1 i2 i3 i4 : Fin dim} {a1 a2 a3 a4 : ℤ}
    (h1 : a1 = 1 ∨ a1 = -1) (h2 : a2 = 1 ∨ a2 = -1) (h3 : a3 = 1 ∨ a3 = -1)
    (h4 : a4 = 1 ∨ a4 = -1)
    (hs : ∀ j, (if j = i1 then a1 else 0) + (if j = i2 then a2 else 0) +
      (if j = i3 then a3 else 0) + (if j = i4 then a4 else 0) = 0)
    (n1 : ¬ (i2 = i1 ∧ a2 = -a1)) (n2 : ¬ (i3 = i2 ∧ a3 = -a2)) :
    i3 = i1 ∧ i4 = i2 ∧ i1 ≠ i2 ∧ a3 = -a1 ∧ a4 = -a2 := by
  have e1 := hs i1
  have e2 := hs i2
  rw [if_pos rfl] at e1
  rw [if_pos (rfl : i2 = i2)] at e2
  by_cases c21 : i2 = i1
  · exfalso
    have ha : a2 = a1 := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | rfl | exact absurd ⟨c21, by norm_num⟩ n1
    rw [if_pos c21.symm] at e1
    by_cases c31 : i1 = i3
    · by_cases c41 : i1 = i4
      · rw [if_pos c31, if_pos c41] at e1
        exact n2 ⟨c31.symm.trans c21.symm, by omega⟩
      · rw [if_pos c31, if_neg c41] at e1; omega
    · rw [if_neg c31] at e1
      by_cases c41 : i1 = i4
      · rw [if_pos c41] at e1; omega
      · rw [if_neg c41] at e1; omega
  · rw [if_neg (Ne.symm c21)] at e1
    rw [if_neg c21] at e2
    by_cases c31 : i1 = i3
    · rw [if_pos c31] at e1
      have c41 : ¬ i1 = i4 := by intro c41; rw [if_pos c41] at e1; omega
      rw [if_neg c41] at e1
      rw [if_neg (show ¬ i2 = i3 from fun h => c21 (h.trans c31.symm))] at e2
      by_cases c42 : i2 = i4
      · rw [if_pos c42] at e2
        exact ⟨c31.symm, c42.symm, Ne.symm c21, by omega, by omega⟩
      · rw [if_neg c42] at e2; omega
    · rw [if_neg c31] at e1
      by_cases c41 : i1 = i4
      · rw [if_pos c41] at e1
        rw [if_neg (show ¬ i2 = i4 from fun h => c21 (h.trans c41.symm))] at e2
        by_cases c32 : i2 = i3
        · rw [if_pos c32] at e2
          exact absurd ⟨c32.symm, by omega⟩ n2
        · rw [if_neg c32] at e2; omega
      · rw [if_neg c41] at e1; omega

end Lattice

/-! ## Faces of a lattice-embedded rotation system -/

section Faces

variable {dim : ℕ} {W : Type*} {T : SimpleGraph W} {f : W → Fin dim → ℤ}

/-- No face orbit of length 3 (the lattice is bipartite). -/
theorem face_ne_of_three (hadj : ∀ u v, T.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (R : RotationSystem T) (x : T.Dart) : R.face (R.face (R.face x)) ≠ x := by
  intro h
  obtain ⟨i1, a1, ha1, s1⟩ := step (hadj _ _ x.adj)
  obtain ⟨i2, a2, ha2, s2⟩ := step (hadj _ _ (R.face x).adj)
  obtain ⟨i3, a3, ha3, s3⟩ := step (hadj _ _ (R.face (R.face x)).adj)
  rw [R.face_fst] at s2
  rw [R.face_fst] at s3
  have hc : x.fst = (R.face (R.face x)).snd := by
    have := R.face_fst (R.face (R.face x)); rwa [h] at this
  have t1 := congrArg (fun u => ∑ l, u l) s1
  have t2 := congrArg (fun u => ∑ l, u l) s2
  have t3 := congrArg (fun u => ∑ l, u l) s3
  simp only [sum_step] at t1 t2 t3
  rw [← hc] at t3
  omega

/-- A non-backtracking face orbit of length 4 is a unit square with odd mark sum. -/
theorem face_marks (hf : Injective f)
    (hadj : ∀ u v, T.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (R : RotationSystem T) (x : T.Dart)
    (h4 : R.face (R.face (R.face (R.face x))) = x)
    (hb0 : R.face x ≠ x.symm) (hb1 : R.face (R.face x) ≠ (R.face x).symm) :
    markPair (f x.fst) (f x.snd) + markPair (f (R.face x).fst) (f (R.face x).snd)
      + markPair (f (R.face (R.face x)).fst) (f (R.face (R.face x)).snd)
      + markPair (f (R.face (R.face (R.face x))).fst) (f (R.face (R.face (R.face x))).snd)
      = 1 := by
  obtain ⟨i1, a1, ha1, s1⟩ := step (hadj _ _ x.adj)
  obtain ⟨i2, a2, ha2, s2⟩ := step (hadj _ _ (R.face x).adj)
  obtain ⟨i3, a3, ha3, s3⟩ := step (hadj _ _ (R.face (R.face x)).adj)
  obtain ⟨i4, a4, ha4, s4⟩ := step (hadj _ _ (R.face (R.face (R.face x))).adj)
  have hc : x.fst = (R.face (R.face (R.face x))).snd := by
    have := R.face_fst (R.face (R.face (R.face x))); rwa [h4] at this
  rw [R.face_fst] at s2
  rw [R.face_fst] at s3
  rw [R.face_fst] at s4
  have n1 : ¬ (i2 = i1 ∧ a2 = -a1) := by
    rintro ⟨c, ca⟩
    apply hb0
    apply Dart.ext; apply Prod.ext
    · exact R.face_fst x
    · show (R.face x).snd = x.fst
      apply hf
      rw [s2, s1, c, ca]; ext l; simp
  have n2 : ¬ (i3 = i2 ∧ a3 = -a2) := by
    rintro ⟨c, ca⟩
    apply hb1
    apply Dart.ext; apply Prod.ext
    · exact R.face_fst _
    · show (R.face (R.face x)).snd = (R.face x).fst
      apply hf
      rw [R.face_fst, s3, s2, c, ca]; ext l; simp
  have hcl : f x.fst = f x.fst + a1 • Pi.single i1 1 + a2 • Pi.single i2 1 +
      a3 • Pi.single i3 1 + a4 • Pi.single i4 1 := by
    conv_lhs => rw [hc]
    rw [s4, s3, s2, s1]
  have hs : ∀ j, (if j = i1 then a1 else 0) + (if j = i2 then a2 else 0) +
      (if j = i3 then a3 else 0) + (if j = i4 then a4 else 0) = 0 := by
    intro j
    have := congrFun hcl j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at this
    linarith
  simp only [R.face_fst]
  rw [s4, s3, s2, s1, markPair_step _ _ _ (pm_ne_zero ha1), markPair_step _ _ _ (pm_ne_zero ha2),
    markPair_step _ _ _ (pm_ne_zero ha3), markPair_step _ _ _ (pm_ne_zero ha4)]
  obtain ⟨c31, c42, c12, ca3, ca4⟩ := pairing ha1 ha2 ha3 ha4 hs n1 n2
  subst c31 c42 ca3 ca4
  exact square_marks _ c12 ha1 ha2

theorem four_le_orbSize [Fintype W] [DecidableEq W] [DecidableRel T.Adj] (hadj : ∀ u v, T.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (R : RotationSystem T) (hc : T.Connected) (h3 : 3 ≤ Fintype.card W) (x : T.Dart) :
    4 ≤ #(R.face.cycleOf x).support := by
  have h2 := R.two_le_orbSize x
  have hp := R.pow_orbSize x
  by_contra hlt
  obtain h | h : #(R.face.cycleOf x).support = 2 ∨ #(R.face.cycleOf x).support = 3 := by omega
  · rw [h] at hp
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] at hp
    have := R.card_le_two_of_face_face hc hp; omega
  · rw [h] at hp
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] at hp
    exact face_ne_of_three hadj R x hp

/-- Connected lattice-embedded genus-zero rotation systems: `D ≤ 4V - 8`, and equality forces
an even number of vertices. -/
theorem conn_bound [Fintype W] [DecidableEq W] [DecidableRel T.Adj] (hf : Injective f)
    (hadj : ∀ u v, T.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (R : RotationSystem T) (hc : T.Connected)
    (hE : Fintype.card W + R.numFaces = T.edgeFinset.card + 2) (h3 : 3 ≤ Fintype.card W) :
    Fintype.card T.Dart + 8 ≤ 4 * Fintype.card W ∧
    (5 ≤ Fintype.card W → Fintype.card T.Dart + 8 = 4 * Fintype.card W →
      Even (Fintype.card W)) := by
  classical
  have hD := T.dart_card_eq_twice_card_edges
  have hF : R.numFaces = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid R.face)) :=
    Nat.card_eq_fintype_card
  have h4 : ∀ x, 4 ≤ #(R.face.cycleOf x).support := four_le_orbSize hadj R hc h3
  have hsum : Fintype.card T.Dart = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid R.face),
      #(R.face.cycleOf q.out).support := by
    have := R.sum_eq_sum_faces (fun _ => (1 : ℕ)); simpa using this
  have h4F : 4 * R.numFaces ≤ Fintype.card T.Dart := by
    calc 4 * R.numFaces = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid R.face), 4 := by
          rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => h4 q.out
      _ = _ := hsum.symm
  refine ⟨by omega, fun h5 htight => ?_⟩
  have hFD : 4 * R.numFaces = Fintype.card T.Dart := by omega
  have hall : ∀ x, #(R.face.cycleOf x).support = 4 := by
    intro x
    by_contra hne
    have hs : R.face.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid R.face) x).out x :=
      Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid R.face) x
    have hlt : 4 < #(R.face.cycleOf
        (Quotient.mk (Equiv.Perm.SameCycle.setoid R.face) x).out).support := by
      rw [hs.cycleOf_eq]; exact lt_of_le_of_ne (h4 x) (Ne.symm hne)
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => 4)
      (g := fun q : Quotient (Equiv.Perm.SameCycle.setoid R.face) =>
        #(R.face.cycleOf q.out).support)
      (fun q _ => h4 q.out) ⟨_, Finset.mem_univ _, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hsum, ← hF] at this
    omega
  have h4x : ∀ x, R.face (R.face (R.face (R.face x))) = x := fun x => by
    have := R.pow_orbSize x
    rw [hall x] at this
    simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] using this
  have hnb : ∀ y, R.face y ≠ y.symm := fun y hb => by
    have := R.card_le_three_of_backtrack hc (h4x y) hb; omega
  have hface : ∀ x, ∑ y ∈ (R.face.cycleOf x).support, markPair (f y.fst) (f y.snd) = 1 := by
    intro x
    rw [R.sum_support_cycleOf, hall x]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_succ, pow_zero,
      one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact face_marks hf hadj R x (h4x x) (hnb x) (hnb _)
  have hZ : (∑ d : T.Dart, markPair (f d.fst) (f d.snd)) = (R.numFaces : ZMod 2) := by
    rw [R.sum_eq_sum_faces, hF]
    simp only [hface, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h0 : (∑ d : T.Dart, markPair (f d.fst) (f d.snd)) = 0 := by
    refine Finset.sum_involution (fun d _ => d.symm) (fun d _ => ?_)
      (fun d _ _ => d.symm_ne) (fun d _ => Finset.mem_univ _) (fun d _ => d.symm_symm)
    show markPair (f d.fst) (f d.snd) + markPair (f d.snd) (f d.fst) = 0
    rw [markPair_comm_of_adj (hadj _ _ d.adj)]
    generalize markPair (f d.fst) (f d.snd) = z; revert z; decide
  rw [h0] at hZ
  obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff_even).1 hZ.symm
  exact ⟨r + 1, by omega⟩

end Faces

/-! ## Planar subgraphs of odd lattice graphs -/

section Main

variable {dim : ℕ}

/-- Per-component bound for a connected planar lattice-embedded graph. -/
theorem comp_bound {W : Type*} [Finite W] (T : SimpleGraph W) (f : W → Fin dim → ℤ)
    (hf : Injective f) (hadj : ∀ u v, T.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (hT : IsConnectedPlanar T) :
    Nat.card T.Dart + 4 + (if 2 ≤ Nat.card W then 1 else 0) ≤ 4 * Nat.card W ∧
    (5 ≤ Nat.card W → Odd (Nat.card W) → Nat.card T.Dart + 10 ≤ 4 * Nat.card W) := by
  classical
  cases nonempty_fintype W
  obtain ⟨hc, hR⟩ := hT
  have hV : Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
  have hD : Nat.card T.Dart = Fintype.card T.Dart := Nat.card_eq_fintype_card
  have hE : T.edgeSet.ncard = T.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have hDE := T.dart_card_eq_twice_card_edges
  rw [hV, hD]
  by_cases h3 : 3 ≤ Fintype.card W
  · obtain h1 | ⟨R, hR⟩ := hR
    · omega
    rw [hV, hE] at hR
    obtain ⟨b1, b2⟩ := conn_bound hf hadj R hc hR h3
    refine ⟨by split_ifs <;> omega, fun h5 hodd => ?_⟩
    by_contra hlt
    have : Fintype.card T.Dart + 8 = 4 * Fintype.card W := by omega
    exact (Nat.not_even_iff_odd.2 hodd) (b2 h5 this)
  · have hdeg : Fintype.card T.Dart ≤ Fintype.card W * (Fintype.card W - 1) := by
      rw [T.dart_card_eq_sum_degrees]
      calc ∑ v, T.degree v ≤ ∑ _v : W, (Fintype.card W - 1) :=
            Finset.sum_le_sum fun v _ => by have := T.degree_lt_card_verts v; omega
        _ = Fintype.card W * (Fintype.card W - 1) := by simp
    have hne : 0 < Fintype.card W := Fintype.card_pos_iff.2 hc.nonempty
    refine ⟨?_, fun h5 => by omega⟩
    obtain h | h : Fintype.card W = 1 ∨ Fintype.card W = 2 := by omega
    · rw [h] at hdeg ⊢; split_ifs <;> omega
    · rw [h] at hdeg ⊢; split_ifs <;> omega

/-- Darts of `S` with tail in the component `C` are the darts of the induced component. -/
def compDartEquiv {W : Type*} (S : SimpleGraph W) (C : S.ConnectedComponent) :
    {d : S.Dart // S.connectedComponentMk d.fst = C} ≃ (S.induce C.supp).Dart where
  toFun d := ⟨(⟨d.1.fst, d.2⟩,
    ⟨d.1.snd, (ConnectedComponent.sound d.1.adj.reachable).symm.trans d.2⟩), d.1.adj⟩
  invFun e := ⟨⟨(e.fst.1, e.snd.1), e.adj⟩, e.fst.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A planar subgraph of a lattice-embedded graph on an odd number `p ≥ 5` of vertices has at
most `2p - 5` edges. -/
theorem planar_edges_le {W : Type*} [Fintype W] (S : SimpleGraph W) (f : W → Fin dim → ℤ)
    (hf : Injective f) (hadj : ∀ u v, S.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (hS : IsPlanar S) (hodd : Odd (Fintype.card W)) (h5 : 5 ≤ Fintype.card W) :
    S.edgeSet.ncard ≤ 2 * Fintype.card W - 5 := by
  classical
  have key := fun C : S.ConnectedComponent =>
    comp_bound (S.induce C.supp) (f ∘ Subtype.val) (hf.comp Subtype.val_injective)
      (fun u v h => hadj _ _ h) (hS C)
  have hpV : Fintype.card W = ∑ C : S.ConnectedComponent, Nat.card C.supp := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := S.connectedComponentMk)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Nat.card_eq_card_toFinset]
    congr 1; ext v; simp [ConnectedComponent.mem_supp_iff]
  have hpD : Nat.card S.Dart = ∑ C : S.ConnectedComponent, Nat.card (S.induce C.supp).Dart := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun d : S.Dart => S.connectedComponentMk d.fst)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (compDartEquiv S C)
  have hDE : Nat.card S.Dart = 2 * S.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, dart_card_eq_twice_card_edges, ← coe_edgeFinset,
      Set.ncard_coe_finset]
  by_cases hcon : Fintype.card S.ConnectedComponent ≤ 1
  · obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    have huniq : ∀ C : S.ConnectedComponent, C = S.connectedComponentMk v := fun C =>
      Fintype.card_le_one_iff.1 hcon C _
    have hs : ∀ g : S.ConnectedComponent → ℕ, ∑ C, g C = g (S.connectedComponentMk v) :=
      fun g => Finset.sum_eq_single _ (fun C _ hC => absurd (huniq C) hC)
        (fun h => absurd (Finset.mem_univ _) h)
    rw [hs] at hpV hpD
    have := (key (S.connectedComponentMk v)).2 (by omega) (by rw [← hpV]; exact hodd)
    omega
  · have hsum := Finset.sum_le_sum (fun C (_ : C ∈ (Finset.univ : Finset S.ConnectedComponent))
      => (key C).1)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_boole] at hsum
    rw [← hpD, ← hpV] at hsum
    by_cases ht : (Finset.univ.filter fun C : S.ConnectedComponent =>
        2 ≤ Nat.card C.supp).card = 0
    · have hle : ∀ C : S.ConnectedComponent, Nat.card C.supp ≤ 1 := by
        intro C; by_contra h
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ht
        exact ht (Finset.mem_univ C) (by omega)
      have : Fintype.card W ≤ Fintype.card S.ConnectedComponent := by
        rw [hpV, ← Finset.card_univ, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun C _ => hle C
      simp only [ht, Nat.cast_zero, add_zero] at hsum
      omega
    · simp only [Nat.cast_id] at hsum
      omega

/-- Kainen bound plus one: `μ(H) + 1 ≤ sk(H)` for lattice-embedded `H` on an odd number
`p ≥ 5` of vertices with `q ≥ 2 (p - 2)`. -/
theorem kainenMu_add_one_le_skewness {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W → Fin dim → ℤ) (hf : Injective f)
    (hadj : ∀ u v, H.Adj u v → (latticeGraph dim).Adj (f u) (f v))
    (hodd : Odd (Fintype.card W)) (h5 : 5 ≤ Fintype.card W)
    (hE : 2 * (Fintype.card W - 2) ≤ H.edgeSet.ncard) :
    kainenMu H + 1 ≤ skewness H := by
  unfold skewness
  apply le_csInf
  · exact ⟨H.edgeSet.ncard - (⊥ : SimpleGraph W).edgeSet.ncard,
      Set.mem_ofPred.2 ⟨⊥, bot_le, isPlanar_bot, le_rfl⟩⟩
  rintro r ⟨S, hSH, hS, hr⟩
  have := planar_edges_le S f hf (fun u v h => hadj u v (hSH h)) hS hodd h5
  unfold kainenMu
  rw [Nat.card_eq_fintype_card]
  omega

end Main

/-! ## Boxes: hypercubes of paths and three-dimensional grids -/

noncomputable section Boxes

variable {dim : ℕ}

/-- The vertex set `∏ [0, a_i)` of `P_{a_1} □ ⋯ □ P_{a_d}` inside `ℤ^d`. -/
def box (a : Fin dim → ℕ) : Finset (Fin dim → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico 0 (a i : ℤ)

theorem mem_box {a : Fin dim → ℕ} {v : Fin dim → ℤ} :
    v ∈ box a ↔ ∀ i, 0 ≤ v i ∧ v i < a i := by
  simp [box]

/-- `P_{a_1} □ ⋯ □ P_{a_d}` as the induced lattice graph on a box. -/
def boxGraph (a : Fin dim → ℕ) : SimpleGraph (box a) := (latticeGraph dim).comap Subtype.val

/-- `Q_{k,n} = P_k □ ⋯ □ P_k` (`n` factors). -/
def hypercubeOfPaths (k n : ℕ) : SimpleGraph (box fun _ : Fin n => k) := boxGraph _

/-- `P_k □ P_m □ P_n`. -/
def grid3 (k m n : ℕ) : SimpleGraph (box ![k, m, n]) := boxGraph _

theorem card_box (a : Fin dim → ℕ) : Fintype.card (box a) = ∏ i, a i := by
  rw [Fintype.card_coe, box, Fintype.card_piFinset]
  simp [Int.card_Ico]

/-- Lower endpoints and directions of the edges of a box. -/
def boxEdgeIdx (a : Fin dim → ℕ) : Finset (Σ _ : Fin dim, Fin dim → ℤ) :=
  Finset.univ.sigma fun i =>
    Fintype.piFinset fun j => Finset.Ico 0 ((a j : ℤ) - if j = i then 1 else 0)

theorem mem_boxEdgeIdx {a : Fin dim → ℕ} {i : Fin dim} {v : Fin dim → ℤ} :
    (⟨i, v⟩ : Σ _ : Fin dim, Fin dim → ℤ) ∈ boxEdgeIdx a ↔
      v ∈ box a ∧ v + Pi.single i 1 ∈ box a := by
  simp only [boxEdgeIdx, Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset,
    Finset.mem_Ico, mem_box, Pi.add_apply, Pi.single_apply]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> have hj := h j <;> split_ifs at hj ⊢ <;> omega
  · rintro ⟨h1, h2⟩ j
    have h1j := h1 j
    have h2j := h2 j
    split_ifs at h2j ⊢ <;> omega

theorem card_boxEdgeIdx (a : Fin dim → ℕ) :
    (boxEdgeIdx a).card = ∑ i, ∏ j, (if j = i then a i - 1 else a j) := by
  simp only [boxEdgeIdx, Finset.card_sigma, Fintype.card_piFinset, Int.card_Ico]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; omega
  · omega

theorem boxGraph_edges (a : Fin dim → ℕ) :
    (boxGraph a).edgeSet.ncard = ∑ i, ∏ j, (if j = i then a i - 1 else a j) := by
  rw [← card_boxEdgeIdx,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Set.ncard_coe_finset]
  have himg : Sym2.map Subtype.val '' (boxGraph a).edgeSet =
      (fun p : Σ _ : Fin dim, Fin dim → ℤ => s(p.2, p.2 + Pi.single p.1 1)) ''
        ↑(boxEdgeIdx a) := by
    ext s
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨i, h | h⟩ := latticeGraph_adj.1 he
        · refine ⟨⟨i, x.1⟩, mem_boxEdgeIdx.2 ⟨x.2, by rw [← h]; exact y.2⟩, ?_⟩
          show s(x.1, x.1 + _) = Sym2.map _ s(x, y)
          rw [Sym2.map_mk, h]
        · refine ⟨⟨i, y.1⟩, mem_boxEdgeIdx.2 ⟨y.2, by rw [← h]; exact x.2⟩, ?_⟩
          show s(y.1, y.1 + _) = Sym2.map _ s(x, y)
          rw [Sym2.map_mk, h, Sym2.eq_swap]
    · rintro ⟨⟨i, v⟩, hP, rfl⟩
      obtain ⟨hv, hv'⟩ := mem_boxEdgeIdx.1 hP
      exact ⟨s(⟨v, hv⟩, ⟨v + Pi.single i 1, hv'⟩),
        (latticeGraph_adj.2 ⟨i, Or.inl rfl⟩ : (latticeGraph dim).Adj v (v + Pi.single i 1)), rfl⟩
  rw [himg]
  apply Set.InjOn.ncard_image
  rintro ⟨i, v⟩ - ⟨j, w⟩ - h
  simp only at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    have hij : i = j := by
      by_contra hne
      have := congrFun h2 i
      simp [hne] at this
    subst hij; rfl
  · exfalso
    have := congrFun h2 i
    rw [h1] at this
    simp only [Pi.add_apply, Pi.single_apply] at this
    split_ifs at this <;> omega

theorem prod_ite_eq_mul_pow (n k : ℕ) (i : Fin n) :
    ∏ j, (if j = i then k - 1 else k) = (k - 1) * k ^ (n - 1) := by
  rw [Fintype.prod_eq_mul_prod_compl i, if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => if_neg fun h =>
      (Finset.mem_compl.1 hj) (Finset.mem_singleton.2 h)),
    Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

theorem hypercube_card (k n : ℕ) : Fintype.card (box fun _ : Fin n => k) = k ^ n := by
  rw [card_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem hypercube_edges (k n : ℕ) :
    (hypercubeOfPaths k n).edgeSet.ncard = n * ((k - 1) * k ^ (n - 1)) := by
  rw [hypercubeOfPaths, boxGraph_edges]
  simp only [prod_ite_eq_mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem grid3_card (k m n : ℕ) : Fintype.card (box ![k, m, n]) = k * m * n := by
  rw [card_box, Fin.prod_univ_three]; rfl

theorem grid3_edges (k m n : ℕ) :
    (grid3 k m n).edgeSet.ncard = (k - 1) * m * n + k * (m - 1) * n + k * m * (n - 1) := by
  rw [grid3, boxGraph_edges]
  simp [Fin.sum_univ_three, Fin.prod_univ_three]

theorem cube_arith_K (m j K : ℕ) (hK : 1 ≤ K) :
    2 * ((j + 3) * K - 2) ≤ (m + 3) * ((j + 2) * K) ∧
    (m + 3) * ((j + 2) * K) - 2 * ((j + 3) * K - 2) = K * (m * j + 2 * m + j) + 4 := by
  constructor <;> ring_nf <;> omega

theorem cube_arith (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) :
    2 * (k ^ n - 2) ≤ n * ((k - 1) * k ^ (n - 1)) ∧
    n * ((k - 1) * k ^ (n - 1)) - 2 * (k ^ n - 2) = k ^ (n - 1) * (n * k - n - 2 * k) + 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : j + 3 - 1 = j + 2 := by omega
  have e3 : (m + 3) * (j + 3) - (m + 3) - 2 * (j + 3) = m * j + 2 * m + j := by
    ring_nf; omega
  have hpow : (j + 3) ^ (m + 3) = (j + 3) * (j + 3) ^ (m + 2) := by ring
  rw [e1, e2, e3, hpow]
  exact cube_arith_K m j _ (Nat.one_le_pow _ _ (by omega))

theorem grid_arith (k m n : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    2 * (k * m * n - 2) ≤ (k - 1) * m * n + k * (m - 1) * n + k * m * (n - 1) ∧
    (k - 1) * m * n + k * (m - 1) * n + k * m * (n - 1) - 2 * (k * m * n - 2) =
      k * m * n - k * m - k * n - m * n + 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 3 := ⟨k - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 3 := ⟨m - 3, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 3 := ⟨n - 3, by omega⟩
  rw [show a + 3 - 1 = a + 2 by omega, show b + 3 - 1 = b + 2 by omega,
    show c + 3 - 1 = c + 2 by omega]
  constructor <;> ring_nf <;> omega

/-- Exact `μ(Q_{k,n})` for `k, n ≥ 3`. -/
theorem hypercube_kainenMu (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) :
    kainenMu (hypercubeOfPaths k n) = k ^ (n - 1) * (n * k - n - 2 * k) + 4 := by
  rw [kainenMu, hypercube_edges, Nat.card_eq_fintype_card, hypercube_card]
  exact (cube_arith k n hk hn).2

/-- Exact `μ(P_k □ P_m □ P_n)` for `k, m, n ≥ 3`. -/
theorem grid3_kainenMu (k m n : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    kainenMu (grid3 k m n) = k * m * n - k * m - k * n - m * n + 4 := by
  rw [kainenMu, grid3_edges, Nat.card_eq_fintype_card, grid3_card]
  exact (grid_arith k m n hk hm hn).2

/-- Lower bound behind Conjecture 1.3: `sk(Q_{k,n}) ≥ μ(Q_{k,n}) + 1` for odd `k ≥ 3`,
`n ≥ 3`. -/
theorem hypercube_skewness_ge (k n : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (hn : 3 ≤ n) :
    kainenMu (hypercubeOfPaths k n) + 1 ≤ skewness (hypercubeOfPaths k n) := by
  have h27 : 27 ≤ k ^ n :=
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ k ^ n := Nat.pow_le_pow_left hk n
  refine kainenMu_add_one_le_skewness _ Subtype.val Subtype.val_injective (fun _ _ h => h)
    ?_ ?_ ?_
  · rw [hypercube_card]; exact hodd.pow
  · rw [hypercube_card]; omega
  · rw [hypercube_card, hypercube_edges]; exact (cube_arith k n hk hn).1

theorem hypercube_skewness_ge' (k n : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (hn : 3 ≤ n) :
    k ^ (n - 1) * (n * k - n - 2 * k) + 4 + 1 ≤ skewness (hypercubeOfPaths k n) := by
  rw [← hypercube_kainenMu k n hk hn]; exact hypercube_skewness_ge k n hk hodd hn

/-- Lower bound behind Conjecture 2.4: `sk(P_k □ P_m □ P_n) ≥ μ + 1` for odd `k, m, n ≥ 3`. -/
theorem grid3_skewness_ge (k m n : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hko : Odd k) (hmo : Odd m) (hno : Odd n) :
    kainenMu (grid3 k m n) + 1 ≤ skewness (grid3 k m n) := by
  refine kainenMu_add_one_le_skewness _ Subtype.val Subtype.val_injective (fun _ _ h => h)
    ?_ ?_ ?_
  · rw [grid3_card]; exact (hko.mul hmo).mul hno
  · rw [grid3_card]
    have := Nat.mul_le_mul (Nat.mul_le_mul hk hm) hn
    omega
  · rw [grid3_card, grid3_edges]; exact (grid_arith k m n hk hm hn).1

theorem grid3_skewness_ge' (k m n : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hko : Odd k) (hmo : Odd m) (hno : Odd n) :
    k * m * n - k * m - k * n - m * n + 4 + 1 ≤ skewness (grid3 k m n) := by
  rw [← grid3_kainenMu k m n hk hm hn]; exact grid3_skewness_ge k m n hk hm hn hko hmo hno

/-- Conjecture 1.3, given the paper's Theorem 1.2 upper bound `sk ≤ μ + 1`. -/
theorem conjecture_1_3_of_upper_bound (k n : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (hn : 3 ≤ n)
    (hup : skewness (hypercubeOfPaths k n) ≤ kainenMu (hypercubeOfPaths k n) + 1) :
    skewness (hypercubeOfPaths k n) = kainenMu (hypercubeOfPaths k n) + 1 :=
  le_antisymm hup (hypercube_skewness_ge k n hk hodd hn)

/-- Conjecture 2.4, given the paper's Theorem 2.3(ii) upper bound `sk ≤ μ + 1`. -/
theorem conjecture_2_4_of_upper_bound (k m n : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hko : Odd k) (hmo : Odd m) (hno : Odd n)
    (hup : skewness (grid3 k m n) ≤ kainenMu (grid3 k m n) + 1) :
    skewness (grid3 k m n) = kainenMu (grid3 k m n) + 1 :=
  le_antisymm hup (grid3_skewness_ge k m n hk hm hn hko hmo hno)

end Boxes

end NgChiaOngSkewnessOddGrids
