import Mathlib

/-!
# Strong Choquet games on Wijsman hyperspaces of arbitrary metrizable spaces

Reference: J. Cao, *Three open problems on the Wijsman topology*, arXiv:1609.03119v1,
Questions Answers Gen. Topology 35 (2017), 49–58: Questions 3.9, 3.10, and 4.7
(plus the all-compatible-metrics counterpart to G. Beer's Problem 2 / Problem 3.1).

For a metric space `(X, d)` the hyperspace `NonemptyClosed X` of nonempty closed subsets
carries the Wijsman topology `wijsmanTopology d`, the weakest topology making every map
`A ↦ Metric.infDist x A` continuous.

* `question_3_9`: if `X` is completely metrizable, then for every compatible metric `d`
  the Wijsman hyperspace is strongly `α`-favorable (player `α` has a winning tactic in the
  strong Choquet game).
* `question_3_10`: for every metrizable `X`, the hyperspace is strongly `α`-favorable for
  every compatible metric iff it is strongly Choquet for every compatible metric iff `X` is
  completely metrizable.
* `question_4_7`: if the Wijsman hyperspace is a Baire space for every compatible metric,
  then `X` is a Baire space.
-/

namespace CaoBeerWijsmanTopology

open Set Filter Topology Metric
open TopologicalSpace (IsCompletelyMetrizableSpace MetrizableSpace)

/-! ### Definitions -/

/-- The nonempty closed subsets of a topological space. -/
def NonemptyClosed (X : Type*) [TopologicalSpace X] : Type _ :=
  {A : Set X // IsClosed A ∧ A.Nonempty}

/-- The Wijsman topology of a metric `m`: the topology induced by the maps
`A ↦ infDist x A`, `x : X`, i.e. the weakest topology making all of them continuous. -/
noncomputable abbrev wijsmanTopology {X : Type*} (t : TopologicalSpace X) (m : MetricSpace X) :
    TopologicalSpace (@NonemptyClosed X t) :=
  TopologicalSpace.induced
    (fun A x => @Metric.infDist X m.toPseudoMetricSpace x A.1) Pi.topologicalSpace

/-- The topology induced by a metric. -/
abbrev metricTopology {X : Type*} (m : MetricSpace X) : TopologicalSpace X :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- A metric `m` is compatible with the topology `t` if it induces `t`. -/
def IsCompatibleMetric {X : Type*} (t : TopologicalSpace X) (m : MetricSpace X) : Prop :=
  metricTopology m = t

/-- Strategies of player `α` in the strong Choquet game are encoded as maps `σ n y U`
returning `α`'s `n`-th move, where `y` and `U` list player `β`'s moves `(y i, U i)`.
A strategy may only depend on the moves already played. -/
def IsCausal {Y : Type*} (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) : Prop :=
  ∀ n y U y' U', (∀ i ≤ n, y i = y' i ∧ U i = U' i) → σ n y U = σ n y' U'

/-- A winning strategy for `α` in the strong Choquet game played inside the set `S`:
`β` plays `(y n, U n)` with `U n` open, `U n ⊆ S`, `y n ∈ U n`, and `U (n+1)` inside the
previous move of `α`; `α` answers with an open `V n` with `y n ∈ V n ⊆ U n`, and wins if
`⋂ n, V n` is nonempty. -/
def IsWinningStrategyOn {Y : Type*} [TopologicalSpace Y] (S : Set Y)
    (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) : Prop :=
  IsCausal σ ∧
  (∀ n y U, IsOpen (U n) → U n ⊆ S → y n ∈ U n →
    IsOpen (σ n y U) ∧ y n ∈ σ n y U ∧ σ n y U ⊆ U n) ∧
  ∀ (y : ℕ → Y) (U : ℕ → Set Y), (∀ n, IsOpen (U n) ∧ U n ⊆ S ∧ y n ∈ U n) →
    (∀ n, U (n + 1) ⊆ σ n y U) → (⋂ n, σ n y U).Nonempty

/-- `S` is strongly Choquet (as a subspace, for open `S`). -/
def IsStronglyChoquetOn {Y : Type*} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∃ σ, IsWinningStrategyOn S σ

/-- A space is strongly Choquet if `α` has a winning strategy in the strong Choquet game. -/
def IsStronglyChoquet (Y : Type*) [TopologicalSpace Y] : Prop :=
  IsStronglyChoquetOn (univ : Set Y)

/-- A winning tactic (stationary strategy): `α`'s answer depends only on `β`'s last move. -/
def IsWinningTactic {Y : Type*} [TopologicalSpace Y] (τ : Y → Set Y → Set Y) : Prop :=
  (∀ y U, IsOpen U → y ∈ U → IsOpen (τ y U) ∧ y ∈ τ y U ∧ τ y U ⊆ U) ∧
  ∀ (y : ℕ → Y) (U : ℕ → Set Y), (∀ n, IsOpen (U n) ∧ y n ∈ U n) →
    (∀ n, U (n + 1) ⊆ τ (y n) (U n)) → (⋂ n, τ (y n) (U n)).Nonempty

/-- A space is strongly `α`-favorable if `α` has a winning tactic in the strong Choquet
game. -/
def IsStronglyAlphaFavorable (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ τ : Y → Set Y → Set Y, IsWinningTactic τ

theorem IsStronglyAlphaFavorable.isStronglyChoquet {Y : Type*} [TopologicalSpace Y]
    (h : IsStronglyAlphaFavorable Y) : IsStronglyChoquet Y := by
  obtain ⟨τ, hl, hw⟩ := h
  refine ⟨fun n y U => τ (y n) (U n), ?_, ?_, ?_⟩
  · intro n y U y' U' h
    obtain ⟨h1, h2⟩ := h n le_rfl
    show τ (y n) (U n) = τ (y' n) (U' n)
    rw [h1, h2]
  · intro n y U hU _ hy
    exact hl _ _ hU hy
  · intro y U hU hstep
    exact hw y U (fun n => ⟨(hU n).1, (hU n).2.2⟩) hstep

/-! ### The Wijsman hyperspace of a metric space -/

/-- The Wijsman hyperspace of the metric space `X`. -/
def WijsmanSpace (X : Type*) [m : MetricSpace X] : Type _ := @NonemptyClosed X (metricTopology m)

noncomputable instance (X : Type*) [m : MetricSpace X] : TopologicalSpace (WijsmanSpace X) :=
  wijsmanTopology (metricTopology m) m

section Wijsman

variable {X : Type*} [MetricSpace X]

theorem continuous_infDist_wijsman (x : X) :
    Continuous (fun A : WijsmanSpace X => infDist x A.1) := by
  have h : Continuous (fun A : WijsmanSpace X => fun y : X => infDist y A.1) :=
    continuous_induced_dom
  exact (continuous_apply x).comp h

/-- Basic Wijsman neighbourhoods. -/
theorem exists_basic_nhds {B : Set (WijsmanSpace X)} (hB : IsOpen B) {A : WijsmanSpace X}
    (hA : A ∈ B) : ∃ (I : Finset X) (ε : ℝ), 0 < ε ∧
      ∀ E : WijsmanSpace X, (∀ x ∈ I, |infDist x E.1 - infDist x A.1| < ε) → E ∈ B := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hB
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 ht _ hA
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ I,
      ball (infDist x A.1) ε ⊆ u x := by
    rw [eventually_all_finset]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hu x hx).1 _ (hu x hx).2
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact (ball_subset_ball hδ.2.le).trans hball
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨I, ε, hεpos, fun E hE => hsub ?_⟩
  intro x hx
  apply hε x hx
  rw [mem_ball, Real.dist_eq]
  exact hE x hx

/-- The Wijsman element given by a nonempty finite set. -/
def ofFinset (F : Finset X) (hF : F.Nonempty) : WijsmanSpace X :=
  ⟨(F : Set X), F.isClosed, (Finset.coe_nonempty.2 hF)⟩

theorem lt_infDist_finset {F : Finset X} (hF : F.Nonempty) {x : X} {c : ℝ}
    (h : ∀ z ∈ F, c < dist x z) : c < infDist x (F : Set X) := by
  obtain ⟨z, hz, hd⟩ := (F.finite_toSet.isCompact).exists_infDist_eq_dist (Finset.coe_nonempty.2 hF) x
  rw [hd]
  exact h z hz

/-- `infDist` moves by at most `δ` when every point of `s` is `δ`-close to `t`. -/
theorem infDist_le_infDist_add_of_forall {s t : Set X} (hs : s.Nonempty) {δ : ℝ}
    (h : ∀ a ∈ s, ∃ b ∈ t, dist a b ≤ δ) (x : X) : infDist x t ≤ infDist x s + δ := by
  have : infDist x t - δ ≤ infDist x s := by
    rw [le_infDist hs]
    intro a ha
    obtain ⟨b, hb, hab⟩ := h a ha
    have := infDist_le_dist_of_mem (x := x) hb
    have := dist_triangle x a b
    linarith
  linarith

end Wijsman

/-! ### Theorem 1: a winning tactic on the Wijsman hyperspace of a complete space -/

section Tactic

variable {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
  (e : X ≃ₜ Y)

/-- The auxiliary complete metric transported from `Y`. -/
def ρ (u v : X) : ℝ := dist (e u) (e v)

/-- Sizes of open sets around `p` that every member of `B` meets. -/
def hitSizes (p : X) (B : Set (WijsmanSpace X)) : Set ℝ :=
  {t | 0 < t ∧ (1 ≤ t ∨ ∃ G : Set X, IsOpen G ∧ p ∈ G ∧ (∀ z ∈ G, ρ e p z < t) ∧
    ∀ E ∈ B, ∃ z ∈ E.1, z ∈ G)}

omit [CompleteSpace Y] in
theorem one_mem_hitSizes (p : X) (B : Set (WijsmanSpace X)) : (1 : ℝ) ∈ hitSizes e p B :=
  ⟨one_pos, Or.inl le_rfl⟩

omit [CompleteSpace Y] in
theorem hitSizes_bddBelow (p : X) (B : Set (WijsmanSpace X)) : BddBelow (hitSizes e p B) :=
  ⟨0, fun _ ht => ht.1.le⟩

omit [CompleteSpace Y] in
theorem ρ_pos {u v : X} (h : u ≠ v) : 0 < ρ e u v :=
  dist_pos.2 fun h' => h (e.injective h')

omit [CompleteSpace Y] in
/-- Zero-Delta isolation lemma: at a non-isolated point the hitting sizes are bounded
away from zero. -/
theorem hitSizes_pos_of_not_isolated {B : Set (WijsmanSpace X)} {A : WijsmanSpace X}
    {I : Finset X} {ε : ℝ} (hε : 0 < ε)
    (hW : ∀ E : WijsmanSpace X, (∀ x ∈ I, |infDist x E.1 - infDist x A.1| < ε) → E ∈ B)
    {F : Finset X} (hFne : F.Nonempty)
    (hF : ∀ x ∈ I, |infDist x (F : Set X) - infDist x A.1| < ε / 2)
    {p : X} (hp : p ∈ F) (hnot : ∀ r > 0, ∃ z, z ≠ p ∧ dist p z < r) :
    ∃ t0 > 0, ∀ t ∈ hitSizes e p B, t0 ≤ t := by
  classical
  obtain ⟨z0, hz0, hdz0⟩ := hnot (ε / 2) (by linarith)
  set F' : Finset X := insert z0 (F.erase p) with hF'
  have hF'ne : F'.Nonempty := Finset.insert_nonempty _ _
  have hpF' : ∀ z ∈ F', z ≠ p := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hz0
    · exact Finset.ne_of_mem_erase hz
  have h1 : ∀ x, infDist x (F' : Set X) ≤ infDist x (F : Set X) + dist p z0 := by
    intro x
    refine infDist_le_infDist_add_of_forall (Finset.coe_nonempty.2 hFne) (fun a ha => ?_) x
    by_cases hap : a = p
    · subst hap
      exact ⟨z0, by simp [hF'], le_rfl⟩
    · exact ⟨a, by simp [hF', hap, Finset.mem_coe.1 ha], by
        simp [dist_nonneg]⟩
  have h2 : ∀ x, infDist x (F : Set X) ≤ infDist x (F' : Set X) + dist p z0 := by
    intro x
    refine infDist_le_infDist_add_of_forall (Finset.coe_nonempty.2 hF'ne) (fun b hb => ?_) x
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb'
    · exact ⟨p, hp, by rw [dist_comm]⟩
    · exact ⟨b, Finset.mem_of_mem_erase hb', by simp⟩
  have hB : ofFinset F' hF'ne ∈ B := by
    refine hW _ (fun x hx => ?_)
    have := hF x hx
    have a1 := h1 x
    have a2 := h2 x
    show |infDist x (F' : Set X) - infDist x A.1| < ε
    rw [abs_sub_lt_iff] at this ⊢
    constructor <;> linarith [this.1, this.2]
  refine ⟨min 1 (F'.inf' hF'ne (ρ e p)), lt_min one_pos ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    exact fun z hz => ρ_pos e (hpF' z hz).symm
  · rintro t ⟨-, ht | ⟨G, -, -, hG, hhit⟩⟩
    · exact (min_le_left _ _).trans ht
    · obtain ⟨z, hz, hzG⟩ := hhit _ hB
      exact (min_le_right _ _).trans ((Finset.inf'_le _ hz).trans (hG z hzG).le)

omit [CompleteSpace Y] in
theorem ρ_comm (u v : X) : ρ e u v = ρ e v u := dist_comm _ _

omit [CompleteSpace Y] in
theorem ρ_triangle (u v w : X) : ρ e u w ≤ ρ e u v + ρ e v w := dist_triangle _ _ _

omit [CompleteSpace Y] in
theorem exists_ball_ρ_lt (p : X) {t : ℝ} (ht : 0 < t) :
    ∃ r > 0, ∀ z, dist p z < r → ρ e p z < t := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 e.continuous p t ht
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have := h z (by rwa [dist_comm])
  unfold ρ
  rwa [dist_comm]

omit [CompleteSpace Y] in
theorem exists_ρ_lt_dist (p : X) {s : ℝ} (hs : 0 < s) :
    ∃ η > 0, ∀ z, ρ e p z < η → dist p z < s := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 e.symm.continuous (e p) s hs
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have := h (e z) (by unfold ρ at hz; rwa [dist_comm])
  simp only [Homeomorph.symm_apply_apply] at this
  rwa [dist_comm]

omit [CompleteSpace Y] in
/-- The data chosen by the tactic at a position `(A, B)`. -/
theorem tactic_data (A : WijsmanSpace X) (B : Set (WijsmanSpace X)) :
    ∃ (I : Finset X) (ε : ℝ) (p : X → X) (r τ η : X → ℝ), IsOpen B → A ∈ B →
      (0 < ε ∧ I.Nonempty ∧
      (∀ E : WijsmanSpace X, (∀ x ∈ I, |infDist x E.1 - infDist x A.1| < ε) → E ∈ B) ∧
      (∀ x, p x ∈ A.1 ∧ dist x (p x) < infDist x A.1 + ε / 2) ∧
      (∀ x ∈ I, 0 < r x ∧ r x ≤ ε / 2 ∧ ∀ z, dist (p x) z < r x → ρ e (p x) z ≤ τ x) ∧
      (∀ x, 0 ≤ τ x ∧ τ x ≤ η x / 4 ∧ ∀ t ∈ hitSizes e (p x) B, τ x ≤ t / 3) ∧
      (∀ x, 0 < η x ∧ ∀ z, ρ e (p x) z < η x → dist x z < infDist x A.1 + ε)) := by
  classical
  by_cases hB : IsOpen B ∧ A ∈ B
  swap
  · exact ⟨∅, 0, id, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hB⟩
  obtain ⟨I0, ε, hε, hW0⟩ := exists_basic_nhds hB.1 hB.2
  obtain ⟨a0, -⟩ := A.2.2
  set I := insert a0 I0 with hIdef
  have hW : ∀ E : WijsmanSpace X, (∀ x ∈ I, |infDist x E.1 - infDist x A.1| < ε) → E ∈ B :=
    fun E hE => hW0 E (fun x hx => hE x (Finset.mem_insert_of_mem hx))
  have hp : ∀ x, ∃ q, q ∈ A.1 ∧ dist x q < infDist x A.1 + ε / 2 := by
    intro x
    exact (infDist_lt_iff A.2.2).1 (by linarith)
  choose p hpA hpd using hp
  have hη : ∀ x, ∃ η, 0 < η ∧ ∀ z, ρ e (p x) z < η → dist x z < infDist x A.1 + ε := by
    intro x
    obtain ⟨η, hη, h⟩ := exists_ρ_lt_dist e (p x) (half_pos hε)
    refine ⟨η, hη, fun z hz => ?_⟩
    have := h z hz
    have := dist_triangle x (p x) z
    have := hpd x
    linarith
  choose η hηpos hηd using hη
  set Δ : X → ℝ := fun x => sInf (hitSizes e (p x) B) with hΔ
  set τ : X → ℝ := fun x => min (η x / 4) (Δ x / 3) with hτdef
  have hΔnn : ∀ x, 0 ≤ Δ x := fun x =>
    le_csInf ⟨1, one_mem_hitSizes e _ _⟩ (fun t ht => ht.1.le)
  have hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ η x / 4 ∧ ∀ t ∈ hitSizes e (p x) B, τ x ≤ t / 3 := by
    intro x
    refine ⟨le_min (by linarith [hηpos x]) (by linarith [hΔnn x]), min_le_left _ _,
      fun t ht => ?_⟩
    have h1 : Δ x ≤ t := csInf_le (hitSizes_bddBelow e (p x) B) ht
    have h2 : τ x ≤ Δ x / 3 := min_le_right (η x / 4) (Δ x / 3)
    linarith
  set F : Finset X := I.image p with hFdef
  have hFne : F.Nonempty := (Finset.insert_nonempty _ _).image _
  have hF : ∀ x ∈ I, |infDist x (F : Set X) - infDist x A.1| < ε / 2 := by
    intro x hx
    have hsub : (F : Set X) ⊆ A.1 := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact hpA w
    have h1 := infDist_le_infDist_of_subset (x := x) hsub (Finset.coe_nonempty.2 hFne)
    have h2 : infDist x (F : Set X) ≤ dist x (p x) :=
      infDist_le_dist_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem p hx))
    have h3 := hpd x
    rw [abs_lt]
    constructor <;> linarith
  have hr : ∀ x, ∃ r : ℝ, x ∈ I →
      0 < r ∧ r ≤ ε / 2 ∧ ∀ z, dist (p x) z < r → ρ e (p x) z ≤ τ x := by
    intro x
    by_cases hx : x ∈ I
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    by_cases hτpos : 0 < τ x
    · obtain ⟨r, hr, h⟩ := exists_ball_ρ_lt e (p x) hτpos
      exact ⟨min r (ε / 2), fun _ => ⟨lt_min hr (half_pos hε), min_le_right _ _,
        fun z hz => (h z (lt_of_lt_of_le hz (min_le_left _ _))).le⟩⟩
    · have hτ0 : τ x = 0 := le_antisymm (not_lt.1 hτpos) (hτ x).1
      have hiso : ∃ r > 0, ∀ z, dist (p x) z < r → z = p x := by
        by_contra hcon
        push Not at hcon
        obtain ⟨t0, ht0, hle⟩ := hitSizes_pos_of_not_isolated e hε hW hFne hF
          (Finset.mem_image_of_mem p hx) (fun r hr => by
            obtain ⟨z, hz, hne⟩ := hcon r hr
            exact ⟨z, hne, hz⟩)
        have h1 : t0 ≤ Δ x := le_csInf ⟨1, one_mem_hitSizes e _ _⟩ hle
        have h2 : 0 < τ x := lt_min (by linarith [hηpos x]) (by linarith)
        exact hτpos h2
      obtain ⟨r, hr, h⟩ := hiso
      refine ⟨min r (ε / 2), fun _ => ⟨lt_min hr (half_pos hε), min_le_right _ _,
        fun z hz => ?_⟩⟩
      rw [h z (lt_of_lt_of_le hz (min_le_left _ _)), hτ0]
      exact (dist_self _).le
  choose r hr using hr
  exact ⟨I, ε, p, r, τ, η, fun _ _ => ⟨hε, Finset.insert_nonempty _ _, hW,
    fun x => ⟨hpA x, hpd x⟩, hr, hτ, fun x => ⟨hηpos x, hηd x⟩⟩⟩

end Tactic

/-- Iterating a choice function along rounds `n, n+1, n+2, …`. -/
def iterSeq {X : Type*} (next : ℕ → X → X) (n : ℕ) (x : X) : ℕ → X
  | 0 => x
  | k + 1 => next (n + k) (iterSeq next n x k)

section Tactic2

variable {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y] [CompleteSpace Y]

/-- Theorem 1 (core): the Wijsman hyperspace of a metric space homeomorphic to a complete
metric space carries a winning tactic. -/
theorem stronglyAlphaFavorable_of_homeomorph (e : X ≃ₜ Y) :
    IsStronglyAlphaFavorable (WijsmanSpace X) := by
  classical
  choose I ε p r τ η hdat using tactic_data e
  set V : WijsmanSpace X → Set (WijsmanSpace X) → Set (WijsmanSpace X) := fun A B =>
    ⋂ x ∈ I A B, ({E : WijsmanSpace X | infDist (p A B x) E.1 < r A B x} ∩
      {E | infDist x A.1 - ε A B / 2 < infDist x E.1}) with hVdef
  have hVmem : ∀ A B E, E ∈ V A B ↔ ∀ x ∈ I A B,
      infDist (p A B x) E.1 < r A B x ∧ infDist x A.1 - ε A B / 2 < infDist x E.1 := by
    intro A B E
    rw [hVdef]
    simp only [mem_iInter₂, mem_inter_iff]
    rfl
  have hVsub : ∀ A B, IsOpen B → A ∈ B → V A B ⊆ B := by
    intro A B hB hA E hE
    obtain ⟨hε, -, hW, hp, hr, -, -⟩ := hdat A B hB hA
    refine hW E (fun x hx => ?_)
    obtain ⟨h1, h2⟩ := (hVmem A B E).1 hE x hx
    obtain ⟨z, hz, hdz⟩ := (infDist_lt_iff E.2.2).1 h1
    have h3 := infDist_le_dist_of_mem (x := x) hz
    have h4 := dist_triangle x (p A B x) z
    have h5 := (hp x).2
    have h6 := (hr x hx).2.1
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨V, fun A B hB hA => ⟨?_, ?_, hVsub A B hB hA⟩, ?_⟩
  · exact isOpen_biInter_finset fun x _ =>
      (isOpen_lt (continuous_infDist_wijsman _) continuous_const).inter
        (isOpen_lt continuous_const (continuous_infDist_wijsman _))
  · obtain ⟨hε, -, -, hp, hr, -, -⟩ := hdat A B hB hA
    refine (hVmem A B A).2 fun x hx => ⟨?_, by linarith⟩
    rw [infDist_zero_of_mem (hp x).1]
    exact (hr x hx).1
  intro A B hAB hstep
  have hd := fun n => hdat (A n) (B n) (hAB n).1 (hAB n).2
  have hBV : ∀ n m, n < m → B m ⊆ V (A n) (B n) := by
    intro n m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    clear hm
    induction k with
    | zero => exact hstep n
    | succ k ih =>
      exact (hstep (n + k + 1)).trans ((hVsub _ _ (hAB _).1 (hAB _).2).trans ih)
  have hstep2 : ∀ n, ∀ x ∈ I (A n) (B n), ∃ x' ∈ I (A (n + 1)) (B (n + 1)),
      dist (p (A n) (B n) x) (p (A (n + 1)) (B (n + 1)) x') < r (A n) (B n) x := by
    intro n x hx
    obtain ⟨hε', hIne', hW', hp', -, -, -⟩ := hd (n + 1)
    set F := (I (A (n + 1)) (B (n + 1))).image (p (A (n + 1)) (B (n + 1))) with hFdef
    have hFne : F.Nonempty := hIne'.image _
    have hFB : ofFinset F hFne ∈ B (n + 1) := by
      refine hW' _ (fun y hy => ?_)
      have hsub : (F : Set X) ⊆ (A (n + 1)).1 := by
        intro z hz
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact (hp' w).1
      have h1 := infDist_le_infDist_of_subset (x := y) hsub (Finset.coe_nonempty.2 hFne)
      have h2 : infDist y (F : Set X) ≤ dist y (p (A (n + 1)) (B (n + 1)) y) :=
        infDist_le_dist_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
      have h3 := (hp' y).2
      show |infDist y (F : Set X) - infDist y (A (n + 1)).1| < ε (A (n + 1)) (B (n + 1))
      rw [abs_lt]
      constructor <;> linarith
    have := ((hVmem _ _ _).1 (hstep n hFB) x hx).1
    obtain ⟨z, hz, hdz⟩ := (infDist_lt_iff (Finset.coe_nonempty.2 hFne)).1 this
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨x', hx', hdz⟩
  have hcontr : ∀ n, ∀ x ∈ I (A n) (B n), ∀ x',
      dist (p (A n) (B n) x) (p (A (n + 1)) (B (n + 1)) x') < r (A n) (B n) x →
      τ (A (n + 1)) (B (n + 1)) x' ≤ 2 / 3 * τ (A n) (B n) x := by
    intro n x hx x' hx'
    obtain ⟨-, -, -, -, hr, hτ, -⟩ := hd n
    obtain ⟨-, -, -, -, -, hτ', -⟩ := hd (n + 1)
    have hball := (hr x hx).2.2
    have hmem : ∀ t, 2 * τ (A n) (B n) x < t →
        t ∈ hitSizes e (p (A (n + 1)) (B (n + 1)) x') (B (n + 1)) := by
      intro t ht
      refine ⟨by linarith [(hτ x).1], Or.inr ⟨ball (p (A n) (B n) x) (r (A n) (B n) x),
        isOpen_ball, ?_, ?_, ?_⟩⟩
      · rw [mem_ball, dist_comm]
        exact hx'
      · intro z hz
        have h1 := hball z (by rwa [mem_ball, dist_comm] at hz)
        have h2 := hball _ hx'
        have h3 := ρ_triangle e (p (A (n + 1)) (B (n + 1)) x') (p (A n) (B n) x) z
        rw [ρ_comm e (p (A (n + 1)) (B (n + 1)) x') (p (A n) (B n) x)] at h3
        linarith
      · intro E hE
        have := ((hVmem _ _ _).1 (hstep n hE) x hx).1
        obtain ⟨z, hz, hdz⟩ := (infDist_lt_iff E.2.2).1 this
        exact ⟨z, hz, by rw [mem_ball, dist_comm]; exact hdz⟩
    by_contra hcon
    push Not at hcon
    have := (hτ' x').2.2 ((2 * τ (A n) (B n) x + 3 * τ (A (n + 1)) (B (n + 1)) x') / 2)
      (hmem _ (by linarith))
    linarith
  have hnext : ∀ n x, ∃ x', x ∈ I (A n) (B n) → (x' ∈ I (A (n + 1)) (B (n + 1)) ∧
      dist (p (A n) (B n) x) (p (A (n + 1)) (B (n + 1)) x') < r (A n) (B n) x) := by
    intro n x
    by_cases hx : x ∈ I (A n) (B n)
    · obtain ⟨x', hx', h⟩ := hstep2 n x hx
      exact ⟨x', fun _ => ⟨hx', h⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose next hnext using hnext
  have hthread : ∀ n x, x ∈ I (A n) (B n) → ∀ k,
      iterSeq next n x k ∈ I (A (n + k)) (B (n + k)) ∧
      τ (A (n + k)) (B (n + k)) (iterSeq next n x k) ≤ τ (A n) (B n) x * (2 / 3) ^ k := by
    intro n x hx k
    induction k with
    | zero => exact ⟨hx, by simp [iterSeq]⟩
    | succ k ih =>
      have h1 := hnext (n + k) _ ih.1
      have h2 := hcontr (n + k) _ ih.1 _ h1.2
      refine ⟨h1.1, ?_⟩
      calc τ (A (n + (k + 1))) (B (n + (k + 1))) (iterSeq next n x (k + 1))
          ≤ 2 / 3 * τ (A (n + k)) (B (n + k)) (iterSeq next n x k) := h2
        _ ≤ 2 / 3 * (τ (A n) (B n) x * (2 / 3) ^ k) := by gcongr; exact ih.2
        _ = τ (A n) (B n) x * (2 / 3) ^ (k + 1) := by ring
  have hgeo : ∀ n x, x ∈ I (A n) (B n) → ∀ k,
      dist (e (p (A (n + k)) (B (n + k)) (iterSeq next n x k)))
        (e (p (A (n + (k + 1))) (B (n + (k + 1))) (iterSeq next n x (k + 1))))
        ≤ τ (A n) (B n) x * (2 / 3) ^ k := by
    intro n x hx k
    have ht := hthread n x hx k
    have h1 := hnext (n + k) _ ht.1
    obtain ⟨-, -, -, -, hr, -, -⟩ := hd (n + k)
    exact ((hr _ ht.1).2.2 _ h1.2).trans ht.2
  have hlim : ∀ n x, ∃ q : X, x ∈ I (A n) (B n) →
      (Tendsto (fun k => p (A (n + k)) (B (n + k)) (iterSeq next n x k)) atTop (𝓝 q) ∧
      dist x q < infDist x (A n).1 + ε (A n) (B n)) := by
    intro n x
    by_cases hx : x ∈ I (A n) (B n)
    swap
    · exact ⟨x, fun h => absurd h hx⟩
    have hc := cauchySeq_of_le_geometric (2 / 3) (τ (A n) (B n) x) (by norm_num)
      (hgeo n x hx)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨e.symm y, fun _ => ⟨?_, ?_⟩⟩
    · have := (e.symm.continuous.tendsto y).comp hy
      simpa [Function.comp_def] using this
    · have hb := dist_le_of_le_geometric_of_tendsto₀ (2 / 3) (τ (A n) (B n) x) (by norm_num)
        (hgeo n x hx) hy
      obtain ⟨-, -, -, -, -, hτ, hη⟩ := hd n
      apply (hη x).2
      unfold ρ
      rw [Homeomorph.apply_symm_apply]
      have h1 := (hτ x).2.1
      have h2 := (hη x).1
      have h3 : dist (e (p (A n) (B n) x)) y ≤ τ (A n) (B n) x / (1 - 2 / 3) := hb
      have h4 : τ (A n) (B n) x / (1 - 2 / 3) = 3 * τ (A n) (B n) x := by ring
      linarith
  choose qs hqs using hlim
  set T : Set X := {z | ∃ n, ∃ x ∈ I (A n) (B n), qs n x = z} with hTdef
  obtain ⟨x0, hx0⟩ := (hd 0).2.1
  have hTne : T.Nonempty := ⟨qs 0 x0, 0, x0, hx0, rfl⟩
  set Ainf : WijsmanSpace X := ⟨closure T, isClosed_closure, hTne.closure⟩ with hAinf
  have hmem : ∀ n, Ainf ∈ B n := by
    intro n
    obtain ⟨hε, -, hW, -, -, -, -⟩ := hd n
    refine hW Ainf (fun y hy => ?_)
    have hlow : ∀ z ∈ closure T, infDist y (A n).1 - ε (A n) (B n) / 2 ≤ dist y z := by
      have hclosed : IsClosed {z | infDist y (A n).1 - ε (A n) (B n) / 2 ≤ dist y z} :=
        isClosed_le continuous_const (continuous_const.dist continuous_id)
      refine fun z hz => (closure_minimal ?_ hclosed) hz
      rintro z ⟨l, x, hx, rfl⟩
      refine ge_of_tendsto (tendsto_const_nhds.dist (hqs l x hx).1) ?_
      rw [eventually_atTop]
      refine ⟨n + 1, fun k hk => ?_⟩
      have hAin : A (l + k) ∈ V (A n) (B n) := hBV n (l + k) (by omega) (hAB _).2
      have h1 := ((hVmem _ _ _).1 hAin y hy).2
      have hPA := ((hd (l + k)).2.2.2.1 (iterSeq next l x k)).1
      have h2 := infDist_le_dist_of_mem (x := y) hPA
      linarith
    have hge : infDist y (A n).1 - ε (A n) (B n) / 2 ≤ infDist y Ainf.1 :=
      (le_infDist hTne.closure).2 hlow
    have hle : infDist y Ainf.1 < infDist y (A n).1 + ε (A n) (B n) :=
      lt_of_le_of_lt (infDist_le_dist_of_mem (subset_closure ⟨n, y, hy, rfl⟩)) (hqs n y hy).2
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨Ainf, mem_iInter.2 fun n => hstep n (hmem (n + 1))⟩

end Tactic2

/-! ### Strategy toolkit -/

section Games

variable {Y : Type*} [TopologicalSpace Y]

open Classical in
/-- Replace illegal answers by `β`'s own set. -/
noncomputable def legalize (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) :
    ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y := fun n y U =>
  if IsOpen (σ n y U) ∧ y n ∈ σ n y U ∧ σ n y U ⊆ U n then σ n y U else U n

theorem legalize_causal {σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y} (hσ : IsCausal σ) :
    IsCausal (legalize σ) := by
  intro n y U y' U' h
  have h1 := hσ n y U y' U' h
  obtain ⟨h2, h3⟩ := h n le_rfl
  unfold legalize
  rw [h1, h2, h3]

theorem legalize_legal (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) (n : ℕ) (y : ℕ → Y)
    (U : ℕ → Set Y) (hU : IsOpen (U n)) (hy : y n ∈ U n) :
    IsOpen (legalize σ n y U) ∧ y n ∈ legalize σ n y U ∧ legalize σ n y U ⊆ U n := by
  unfold legalize
  split_ifs with h
  · exact h
  · exact ⟨hU, hy, subset_rfl⟩

theorem legalize_eq {σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y} {n : ℕ} {y : ℕ → Y}
    {U : ℕ → Set Y} (h : IsOpen (σ n y U) ∧ y n ∈ σ n y U ∧ σ n y U ⊆ U n) :
    legalize σ n y U = σ n y U := by
  unfold legalize
  rw [if_pos h]

/-- A causal map whose answers are legal along every play and which wins every play yields a
winning strategy. -/
theorem isStronglyChoquetOn_of {S : Set Y} (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y)
    (hσ : IsCausal σ)
    (hlegal : ∀ y U, (∀ n, IsOpen (U n) ∧ U n ⊆ S ∧ y n ∈ U n) → ∀ N,
      (∀ n < N, U (n + 1) ⊆ σ n y U) →
      IsOpen (σ N y U) ∧ y N ∈ σ N y U ∧ σ N y U ⊆ U N)
    (hwin : ∀ y U, (∀ n, IsOpen (U n) ∧ U n ⊆ S ∧ y n ∈ U n) →
      (∀ n, U (n + 1) ⊆ σ n y U) → (⋂ n, U n).Nonempty) :
    IsStronglyChoquetOn S := by
  refine ⟨legalize σ, legalize_causal hσ, fun n y U hU _ hy => legalize_legal σ n y U hU hy, ?_⟩
  intro y U hU hstep
  have heq : ∀ N, legalize σ N y U = σ N y U := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      exact legalize_eq (hlegal y U hU N (fun n hn => by rw [← ih n hn]; exact hstep n))
  obtain ⟨a, ha⟩ := hwin y U hU (fun n => by rw [← heq n]; exact hstep n)
  exact ⟨a, mem_iInter.2 fun n => hstep n (mem_iInter.1 ha (n + 1))⟩

theorem IsStronglyChoquetOn.mono {S T : Set Y} (h : IsStronglyChoquetOn S) (hTS : T ⊆ S) :
    IsStronglyChoquetOn T := by
  obtain ⟨σ, hc, hl, hw⟩ := h
  exact ⟨σ, hc, fun n y U hU hUT hy => hl n y U hU (hUT.trans hTS) hy,
    fun y U hU hs => hw y U (fun n => ⟨(hU n).1, (hU n).2.1.trans hTS, (hU n).2.2⟩) hs⟩

/-- Every `U n` of a play lies in the earlier sets. -/
theorem play_antitone {σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y} {S : Set Y}
    (hl : ∀ n y U, IsOpen (U n) → U n ⊆ S → y n ∈ U n →
      IsOpen (σ n y U) ∧ y n ∈ σ n y U ∧ σ n y U ⊆ U n)
    {y : ℕ → Y} {U : ℕ → Set Y} (hU : ∀ n, IsOpen (U n) ∧ U n ⊆ S ∧ y n ∈ U n)
    (hs : ∀ n, U (n + 1) ⊆ σ n y U) {m n : ℕ} (h : m ≤ n) : U n ⊆ U m := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih =>
    exact (hs n).trans ((hl n y U (hU n).1 (hU n).2.1 (hU n).2.2).2.2.trans ih)

/-- Locally strongly Choquet sets are strongly Choquet. -/
theorem isStronglyChoquetOn_of_local {S : Set Y}
    (h : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ IsStronglyChoquetOn V) :
    IsStronglyChoquetOn S := by
  classical
  have h' : ∀ x, ∃ V : Set Y, ∃ σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y, IsCausal σ ∧
      (x ∈ S → (IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ IsWinningStrategyOn V σ)) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨V, hV, hxV, hVS, σ, hσ⟩ := h x hx
      exact ⟨V, σ, hσ.1, fun _ => ⟨hV, hxV, hVS, hσ⟩⟩
    · exact ⟨∅, fun _ _ _ => ∅, fun _ _ _ _ _ _ => rfl, fun h => absurd h hx⟩
  choose V σ hσc hVσ using h'
  refine isStronglyChoquetOn_of (fun n y U => σ (y 0) n y (fun i => U i ∩ V (y 0))) ?_ ?_ ?_
  · intro n y U y' U' hyU
    have h0 : y 0 = y' 0 := (hyU 0 (Nat.zero_le _)).1
    simp only
    rw [← h0]
    refine hσc (y 0) n y _ y' _ fun i hi => ⟨(hyU i hi).1, ?_⟩
    show U i ∩ V (y 0) = U' i ∩ V (y 0)
    rw [(hyU i hi).2]
  · intro y U hU
    have hx0 : y 0 ∈ S := (hU 0).2.1 (hU 0).2.2
    obtain ⟨hVo, hxV, -, -, hl, -⟩ := hVσ (y 0) hx0
    have hin : ∀ N, (∀ n < N, U (n + 1) ⊆ σ (y 0) n y (fun i => U i ∩ V (y 0))) →
        y N ∈ V (y 0) := by
      intro N
      induction N with
      | zero => exact fun _ => hxV
      | succ N ih =>
        intro hs
        have hyN := ih (fun n hn => hs n (by omega))
        have hleg := hl N y (fun i => U i ∩ V (y 0)) ((hU N).1.inter hVo) inter_subset_right
          ⟨(hU N).2.2, hyN⟩
        exact (hleg.2.2 (hs N (by omega) (hU (N + 1)).2.2)).2
    intro N hs
    have hyN := hin N hs
    have hleg := hl N y (fun i => U i ∩ V (y 0)) ((hU N).1.inter hVo) inter_subset_right
      ⟨(hU N).2.2, hyN⟩
    exact ⟨hleg.1, hleg.2.1, hleg.2.2.trans inter_subset_left⟩
  · intro y U hU hs
    have hx0 : y 0 ∈ S := (hU 0).2.1 (hU 0).2.2
    obtain ⟨hVo, hxV, -, -, hl, hw⟩ := hVσ (y 0) hx0
    have hin : ∀ N, y N ∈ V (y 0) := by
      intro N
      induction N with
      | zero => exact hxV
      | succ N ih =>
        have hleg := hl N y (fun i => U i ∩ V (y 0)) ((hU N).1.inter hVo) inter_subset_right
          ⟨(hU N).2.2, ih⟩
        exact (hleg.2.2 (hs N (hU (N + 1)).2.2)).2
    obtain ⟨a, ha⟩ := hw y (fun i => U i ∩ V (y 0))
      (fun n => ⟨(hU n).1.inter hVo, inter_subset_right, (hU n).2.2, hin n⟩)
      (fun n => inter_subset_left.trans (hs n))
    refine ⟨a, mem_iInter.2 fun n => ?_⟩
    have hleg := hl n y (fun i => U i ∩ V (y 0)) ((hU n).1.inter hVo) inter_subset_right
      ⟨(hU n).2.2, hin n⟩
    exact (hleg.2.2 (mem_iInter.1 ha n)).1

/-- Points without strongly Choquet open neighbourhoods. -/
def kernel (Y : Type*) [TopologicalSpace Y] : Set Y :=
  {x | ∀ V, IsOpen V → x ∈ V → ¬ IsStronglyChoquetOn V}

theorem kernel_nonempty (h : ¬ IsStronglyChoquet Y) : (kernel Y).Nonempty := by
  by_contra hK
  apply h
  apply isStronglyChoquetOn_of_local
  intro x _
  have hx : ¬ (∀ V, IsOpen V → x ∈ V → ¬ IsStronglyChoquetOn V) := fun hx => hK ⟨x, hx⟩
  push Not at hx
  obtain ⟨V, hV, hxV, hSC⟩ := hx
  exact ⟨V, hV, hxV, subset_univ _, hSC⟩

theorem isStronglyChoquetOn_of_disjoint_kernel {V : Set Y} (hV : IsOpen V)
    (h : Disjoint V (kernel Y)) : IsStronglyChoquetOn V := by
  apply isStronglyChoquetOn_of_local
  intro x hx
  have hx' : ¬ (∀ V, IsOpen V → x ∈ V → ¬ IsStronglyChoquetOn V) := fun hk =>
    h.ne_of_mem hx hk rfl
  push Not at hx'
  obtain ⟨W, hW, hxW, hSC⟩ := hx'
  exact ⟨W ∩ V, hW.inter hV, ⟨hxW, hx⟩, inter_subset_right, hSC.mono inter_subset_left⟩

end Games

section Build

variable {Y : Type*}

/-- Auxiliary prefixes of the play produced by a response rule against a causal map. -/
noncomputable def buildAux (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) (first : Y × Set Y)
    (resp : ℕ → Set Y → Y × Set Y) : ℕ → ℕ → Y × Set Y
  | 0 => fun _ => first
  | n + 1 => Function.update (buildAux σ first resp n) (n + 1)
      (resp n (σ n (fun i => (buildAux σ first resp n i).1)
        (fun i => (buildAux σ first resp n i).2)))

/-- The play of `β` produced by a response rule against a causal map. -/
noncomputable def buildPlay (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) (first : Y × Set Y)
    (resp : ℕ → Set Y → Y × Set Y) : ℕ → Y × Set Y :=
  fun n => buildAux σ first resp n n

theorem buildAux_stable (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) (first : Y × Set Y)
    (resp : ℕ → Set Y → Y × Set Y) {n m i : ℕ} (hi : i ≤ n) (hnm : n ≤ m) :
    buildAux σ first resp m i = buildAux σ first resp n i := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    simp only [buildAux]
    rw [Function.update_of_ne (show i ≠ m + 1 by omega), ih]

theorem buildPlay_zero (σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y) (first : Y × Set Y)
    (resp : ℕ → Set Y → Y × Set Y) : buildPlay σ first resp 0 = first := rfl

theorem buildPlay_succ {σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y} (hσ : IsCausal σ)
    (first : Y × Set Y) (resp : ℕ → Set Y → Y × Set Y) (n : ℕ) :
    buildPlay σ first resp (n + 1) = resp n (σ n (fun i => (buildPlay σ first resp i).1)
      (fun i => (buildPlay σ first resp i).2)) := by
  show buildAux σ first resp (n + 1) (n + 1) = _
  simp only [buildAux, Function.update_self]
  congr 1
  apply hσ
  intro i hi
  have := buildAux_stable σ first resp (le_refl i) hi
  simp only [buildPlay, this, and_self]

theorem buildAux_congr {σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y} {first first' : Y × Set Y}
    {resp resp' : ℕ → Set Y → Y × Set Y} (hf : first = first') (n : ℕ)
    (hr : ∀ k < n, resp k = resp' k) :
    buildAux σ first resp n = buildAux σ first' resp' n := by
  induction n with
  | zero => simp only [buildAux, hf]
  | succ n ih =>
    simp only [buildAux]
    rw [ih (fun k hk => hr k (by omega)), hr n (by omega)]

theorem buildPlay_congr {σ : ℕ → (ℕ → Y) → (ℕ → Set Y) → Set Y} {first first' : Y × Set Y}
    {resp resp' : ℕ → Set Y → Y × Set Y} (hf : first = first') {n : ℕ}
    (hr : ∀ k < n, resp k = resp' k) {i : ℕ} (hi : i ≤ n) :
    buildPlay σ first resp i = buildPlay σ first' resp' i := by
  simp only [buildPlay]
  rw [buildAux_congr hf i (fun k hk => hr k (by omega))]

end Build

/-! ### Choquet's theorem: strongly Choquet metrizable spaces are completely metrizable -/

section Choquet

theorem isCompletelyMetrizableSpace_iInter {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (U : ℕ → Set Z) (hU : ∀ n, IsOpen (U n)) :
    IsCompletelyMetrizableSpace (⋂ n, U n : Set Z) := by
  let O : ℕ → TopologicalSpace.Opens Z := fun n => ⟨U n, hU n⟩
  let f : (⋂ n, U n : Set Z) → ∀ n, (O n).CompleteCopy :=
    fun x n => ⟨x.1, mem_iInter.1 x.2 n⟩
  have hcont : Continuous f :=
    continuous_pi fun n => continuous_subtype_val.subtype_mk _
  let g : (∀ n, (O n).CompleteCopy) → Z := fun p => (p 0).1
  have hg : Continuous g :=
    (continuous_subtype_val (p := fun x => x ∈ O 0)).comp (continuous_apply 0)
  have hemb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hcont hg Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = ⋂ n, {p : ∀ n, (O n).CompleteCopy | (p n).1 = (p 0).1} := by
    ext p
    simp only [mem_range, mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ n
      rfl
    · intro h
      refine ⟨⟨(p 0).1, mem_iInter.2 fun n => ?_⟩, funext fun n => Subtype.ext (h n).symm⟩
      have := (p n).2
      rw [h n] at this
      exact this
  have hclosed : IsClosed (Set.range f) := by
    rw [hrange]
    exact isClosed_iInter fun n => isClosed_eq
      ((continuous_subtype_val (p := fun x => x ∈ O n)).comp (continuous_apply n)) hg
  exact (Topology.IsClosedEmbedding.mk hemb hclosed).IsCompletelyMetrizableSpace

/-- Point-finite open refinements in metric spaces. -/
theorem exists_pointFinite_refinement {Z : Type*} [MetricSpace Z] {ι : Type*}
    (u : ι → Set Z) (hu : ∀ i, IsOpen (u i)) :
    ∃ v : ι → Set Z, (∀ i, IsOpen (v i)) ∧ (∀ i, v i ⊆ u i) ∧ (⋃ i, u i) ⊆ (⋃ i, v i) ∧
      ∀ z, {i | z ∈ v i}.Finite := by
  set G := ⋃ i, u i with hGdef
  have hG : IsOpen G := isOpen_iUnion hu
  obtain ⟨v', hv'o, hv'c, hv'lf, hv'u⟩ := precise_refinement (X := G)
    (fun i => (Subtype.val ⁻¹' u i : Set G))
    (fun i => (hu i).preimage continuous_subtype_val) (by
      ext ⟨z, hz⟩
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.1 hz)
  refine ⟨fun i => Subtype.val '' v' i, fun i => hG.isOpenMap_subtype_val _ (hv'o i),
    fun i => ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hv'u i hw
  · intro z hz
    have : (⟨z, hz⟩ : G) ∈ ⋃ i, v' i := by rw [hv'c]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨i, ⟨_, hi, rfl⟩⟩
  · intro z
    by_cases hz : z ∈ G
    · refine (hv'lf.point_finite ⟨z, hz⟩).subset ?_
      rintro i ⟨w, hw, hwz⟩
      have : w = ⟨z, hz⟩ := Subtype.ext hwz
      rw [← this]
      exact hw
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro i ⟨w, -, hwz⟩
      exact hz (hwz ▸ w.2)

/-- Kőnig's lemma for finite nonempty levels with parent maps. -/
theorem exists_branch {T : Type*} (S : ℕ → Set T) (hfin : ∀ n, (S n).Finite)
    (hne : ∀ n, (S n).Nonempty) (par : ℕ → T → T)
    (hpar : ∀ n, ∀ t ∈ S (n + 1), par n t ∈ S n) :
    ∃ b : ℕ → T, (∀ n, b n ∈ S n) ∧ ∀ n, par n (b (n + 1)) = b n := by
  classical
  let α : ℕ → Type _ := fun k => {c : ℕ → T // (∀ i ≤ k, c i ∈ S i) ∧
    (∀ i < k, par i (c (i + 1)) = c i) ∧ ∀ i, k ≤ i → c i = c k}
  let trunc : ℕ → (ℕ → T) → ℕ → T := fun i c l => if l ≤ i then c l else c i
  have htrunc : ∀ {i j : ℕ}, i ≤ j → ∀ c : α j, (∀ l ≤ i, trunc i c.1 l ∈ S l) ∧
      (∀ l < i, par l (trunc i c.1 (l + 1)) = trunc i c.1 l) ∧
      ∀ l, i ≤ l → trunc i c.1 l = trunc i c.1 i := by
    intro i j hij c
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · show (if l ≤ i then c.1 l else c.1 i) ∈ S l
      rw [if_pos hl]
      exact c.2.1 l (hl.trans hij)
    · show par l (if l + 1 ≤ i then c.1 (l + 1) else c.1 i) = if l ≤ i then c.1 l else c.1 i
      rw [if_pos (show l + 1 ≤ i by omega), if_pos (show l ≤ i by omega)]
      exact c.2.2.1 l (by omega)
    · show (if l ≤ i then c.1 l else c.1 i) = if i ≤ i then c.1 i else c.1 i
      rw [if_pos (le_refl i)]
      split_ifs with h
      · rw [le_antisymm h hl]
      · rfl
  let π : {i j : ℕ} → i ≤ j → α j → α i := fun {i j} hij c => ⟨trunc i c.1, htrunc hij c⟩
  have hdet : ∀ k (c c' : α k), c.1 k = c'.1 k → c = c' := by
    intro k c c' h
    have hlow : ∀ m l, l + m = k → c.1 l = c'.1 l := by
      intro m
      induction m with
      | zero =>
        intro l hl
        rw [add_zero] at hl
        rw [hl]
        exact h
      | succ m ih =>
        intro l hl
        rw [← c.2.2.1 l (by omega), ← c'.2.2.1 l (by omega), ih (l + 1) (by omega)]
    apply Subtype.ext
    funext l
    by_cases hl : l ≤ k
    · exact hlow (k - l) l (by omega)
    · rw [c.2.2.2 l (by omega), c'.2.2.2 l (by omega), h]
  have hfinα : ∀ k, Finite (α k) := by
    intro k
    have := (hfin k).to_subtype
    refine Finite.of_injective (fun c : α k => (⟨c.1 k, c.2.1 k le_rfl⟩ : S k)) ?_
    intro c c' h
    exact hdet k c c' (congrArg Subtype.val h)
  have hneα : ∀ k, Nonempty (α k) := by
    intro k
    obtain ⟨t, ht⟩ := hne k
    let anc : ℕ → T := fun m => Nat.rec (motive := fun _ => T) t (fun m a => par (k - m - 1) a) m
    have hanc0 : anc 0 = t := rfl
    have hancs : ∀ m, anc (m + 1) = par (k - m - 1) (anc m) := fun m => rfl
    have hanc : ∀ m ≤ k, anc m ∈ S (k - m) := by
      intro m
      induction m with
      | zero => intro _; rw [hanc0]; exact ht
      | succ m ih =>
        intro hm
        have h1 : k - m - 1 + 1 = k - m := by omega
        have h3 : anc m ∈ S (k - m - 1 + 1) := by rw [h1]; exact ih (by omega)
        have := hpar (k - m - 1) (anc m) h3
        rw [hancs, show k - (m + 1) = k - m - 1 by omega]
        exact this
    refine ⟨⟨fun l => if l ≤ k then anc (k - l) else t, ?_, ?_, ?_⟩⟩
    · intro i hi
      show (if i ≤ k then anc (k - i) else t) ∈ S i
      rw [if_pos hi]
      have := hanc (k - i) (by omega)
      rwa [show k - (k - i) = i by omega] at this
    · intro i hi
      show par i (if i + 1 ≤ k then anc (k - (i + 1)) else t) = if i ≤ k then anc (k - i) else t
      rw [if_pos (show i + 1 ≤ k by omega), if_pos (show i ≤ k by omega),
        show k - i = (k - (i + 1)) + 1 by omega, hancs, show k - (k - (i + 1)) - 1 = i by omega]
    · intro i hi
      show (if i ≤ k then anc (k - i) else t) = if k ≤ k then anc (k - k) else t
      rw [if_pos (le_refl k)]
      split_ifs with h
      · rw [le_antisymm h hi]
      · rw [Nat.sub_self, hanc0]
  have : Finite (α 0) := hfinα 0
  have : ∀ k, Nonempty (α k) := hneα
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := α) π
    (fun ⦃i⦄ c => by
      apply Subtype.ext
      funext l
      show (if l ≤ i then c.1 l else c.1 i) = c.1 l
      split_ifs with h
      · rfl
      · exact (c.2.2.2 l (by omega)).symm)
    (fun ⦃i j k⦄ hij hjk c => by
      apply Subtype.ext
      funext l
      show (if l ≤ i then (if l ≤ j then c.1 l else c.1 j) else
        (if i ≤ j then c.1 i else c.1 j)) = (if l ≤ i then c.1 l else c.1 i)
      split_ifs <;> first | rfl | omega)
    (fun i _ => by
      have := hfinα (i + 1)
      exact Set.toFinite _)
  refine ⟨fun n => (f n).1 n, fun n => (f n).2.1 n le_rfl, fun n => ?_⟩
  have h1 := (f (n + 1)).2.2.1 n (Nat.lt_succ_self n)
  have h2 : (π (Nat.le_succ n) (f (n + 1))).1 n = (f n).1 n := by rw [hf (Nat.le_succ n)]
  change (if n ≤ n then (f (n + 1)).1 n else (f (n + 1)).1 n) = (f n).1 n at h2
  rw [if_pos le_rfl] at h2
  show par n ((f (n + 1)).1 (n + 1)) = (f n).1 n
  rw [h1, h2]

variable {X : Type*} [MetricSpace X]

local notation "Ĉ" => UniformSpace.Completion X

/-- Invariants of level `n` in the proof of Choquet's theorem. -/
def ChoquetLevel (σ : ℕ → (ℕ → X) → (ℕ → Set X) → Set X) (n : ℕ)
    (F : Set ((ℕ → X) × (ℕ → Set X) × Set (UniformSpace.Completion X))) : Prop :=
  (∀ τ ∈ F, IsOpen τ.2.2) ∧
  (∀ τ ∈ F, ∀ i ≤ n, IsOpen (τ.2.1 i) ∧ τ.1 i ∈ τ.2.1 i) ∧
  (∀ τ ∈ F, ∀ i < n, τ.2.1 (i + 1) ⊆ σ i τ.1 τ.2.1) ∧
  (∀ τ ∈ F, ((↑) : X → UniformSpace.Completion X) ⁻¹' τ.2.2 ⊆ σ n τ.1 τ.2.1) ∧
  (∀ τ ∈ F, ∀ a ∈ τ.2.2, ∀ b ∈ τ.2.2, dist a b ≤ (1 / 2 : ℝ) ^ n) ∧
  (∀ x : X, ∃ τ ∈ F, (x : UniformSpace.Completion X) ∈ τ.2.2) ∧
  (∀ z, {τ | τ ∈ F ∧ z ∈ τ.2.2}.Finite)

/-- Parent relation between consecutive levels. -/
def ChoquetChild (n : ℕ) (τ τ' : (ℕ → X) × (ℕ → Set X) × Set (UniformSpace.Completion X)) :
    Prop :=
  τ'.2.2 ⊆ τ.2.2 ∧ (∀ i ≤ n, τ'.1 i = τ.1 i ∧ τ'.2.1 i = τ.2.1 i) ∧
    τ'.2.1 (n + 1) = ((↑) : X → UniformSpace.Completion X) ⁻¹' τ.2.2

theorem choquet_level_zero (σ : ℕ → (ℕ → X) → (ℕ → Set X) → Set X)
    (hσl : ∀ n y U, IsOpen (U n) → U n ⊆ univ → y n ∈ U n →
      IsOpen (σ n y U) ∧ y n ∈ σ n y U ∧ σ n y U ⊆ U n) :
    ∃ F, ChoquetLevel σ 0 F := by
  have hr : ∀ x : X, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ball x r ⊆ σ 0 (fun _ => x) (fun _ => univ) := by
    intro x
    obtain ⟨ho, hx, -⟩ := hσl 0 (fun _ => x) (fun _ => univ) isOpen_univ (subset_univ _)
      (mem_univ _)
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x hx
    exact ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _,
      (ball_subset_ball (min_le_left _ _)).trans hb⟩
  choose r hr using hr
  obtain ⟨v, hvo, hvu, hcov, hfin⟩ := exists_pointFinite_refinement
    (fun x : X => ball (x : Ĉ) (r x)) (fun _ => isOpen_ball)
  let mk : X → (ℕ → X) × (ℕ → Set X) × Set Ĉ := fun x => (fun _ => x, fun _ => univ, v x)
  refine ⟨range mk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hvo x
  · rintro _ ⟨x, rfl⟩ i -
    exact ⟨isOpen_univ, mem_univ _⟩
  · rintro _ ⟨x, rfl⟩ i hi
    exact absurd hi (Nat.not_lt_zero _)
  · rintro _ ⟨x, rfl⟩ w hw
    have hw' : (w : Ĉ) ∈ v x := hw
    have := hvu x hw'
    rw [mem_ball, UniformSpace.Completion.dist_eq] at this
    exact (hr x).2.2 this
  · rintro _ ⟨x, rfl⟩ a ha b hb
    have h1 := hvu x ha
    have h2 := hvu x hb
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_right a b (x : Ĉ)
    have h4 := (hr x).2.1
    simp only [pow_zero]
    linarith
  · intro x
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hcov (mem_iUnion.2 ⟨x, mem_ball_self (hr x).1⟩))
    exact ⟨_, ⟨y, rfl⟩, hy⟩
  · intro z
    refine ((hfin z).image mk).subset ?_
    rintro _ ⟨⟨x, rfl⟩, hz⟩
    exact ⟨x, hz, rfl⟩

theorem choquet_level_succ (σ : ℕ → (ℕ → X) → (ℕ → Set X) → Set X) (hσc : IsCausal σ)
    (hσl : ∀ n y U, IsOpen (U n) → U n ⊆ univ → y n ∈ U n →
      IsOpen (σ n y U) ∧ y n ∈ σ n y U ∧ σ n y U ⊆ U n)
    (n : ℕ) (F : Set ((ℕ → X) × (ℕ → Set X) × Set Ĉ)) (hF : ChoquetLevel σ n F) :
    ∃ F', ChoquetLevel σ (n + 1) F' ∧ ∀ τ' ∈ F', ∃ τ ∈ F, ChoquetChild n τ τ' := by
  classical
  obtain ⟨hFo, hFl, hFs, hFσ, hFd, hFc, hFf⟩ := hF
  let ι' := {p : ((ℕ → X) × (ℕ → Set X) × Set Ĉ) × X // p.1 ∈ F ∧ (p.2 : Ĉ) ∈ p.1.2.2}
  let y' : ι' → ℕ → X := fun p => Function.update p.1.1.1 (n + 1) p.1.2
  let U' : ι' → ℕ → Set X := fun p =>
    Function.update p.1.1.2.1 (n + 1) (((↑) : X → Ĉ) ⁻¹' p.1.1.2.2)
  have hagree : ∀ p : ι', ∀ i ≤ n, y' p i = p.1.1.1 i ∧ U' p i = p.1.1.2.1 i := by
    intro p i hi
    simp only [y', U', Function.update_of_ne (show i ≠ n + 1 by omega), and_self]
  have hlast : ∀ p : ι', y' p (n + 1) = p.1.2 ∧
      U' p (n + 1) = ((↑) : X → Ĉ) ⁻¹' p.1.1.2.2 := by
    intro p
    simp only [y', U', Function.update_self, and_self]
  have hopen' : ∀ p : ι', IsOpen (((↑) : X → Ĉ) ⁻¹' p.1.1.2.2) := fun p =>
    (hFo _ p.2.1).preimage (UniformSpace.Completion.continuous_coe X)
  have hr : ∀ p : ι', ∃ r : ℝ, 0 < r ∧ r ≤ (1 / 2 : ℝ) ^ (n + 1) / 2 ∧
      ball (p.1.2 : Ĉ) r ⊆ p.1.1.2.2 ∧ ball p.1.2 r ⊆ σ (n + 1) (y' p) (U' p) := by
    intro p
    have hleg := hσl (n + 1) (y' p) (U' p) (by rw [(hlast p).2]; exact hopen' p)
      (subset_univ _) (by rw [(hlast p).1, (hlast p).2]; exact p.2.2)
    have hmem : p.1.2 ∈ σ (n + 1) (y' p) (U' p) := by rw [← (hlast p).1]; exact hleg.2.1
    obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.1 hleg.1 _ hmem
    obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.1 (hFo _ p.2.1) _ p.2.2
    refine ⟨min (min r1 r2) ((1 / 2 : ℝ) ^ (n + 1) / 2),
      lt_min (lt_min hr1 hr2) (by positivity), min_le_right _ _, ?_, ?_⟩
    · exact (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hb2
    · exact (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hb1
  choose r hr using hr
  obtain ⟨v, hvo, hvu, hcov, hfin⟩ := exists_pointFinite_refinement
    (fun p : ι' => ball (p.1.2 : Ĉ) (r p)) (fun _ => isOpen_ball)
  let mk : ι' → (ℕ → X) × (ℕ → Set X) × Set Ĉ := fun p => (y' p, U' p, v p)
  refine ⟨range mk, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hvo p
  · rintro _ ⟨p, rfl⟩ i hi
    show IsOpen (U' p i) ∧ y' p i ∈ U' p i
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [(hagree p i (by omega)).1, (hagree p i (by omega)).2]
      exact hFl _ p.2.1 i (by omega)
    · obtain rfl : i = n + 1 := by omega
      rw [(hlast p).1, (hlast p).2]
      exact ⟨hopen' p, p.2.2⟩
  · rintro _ ⟨p, rfl⟩ i hi
    have hcaus : σ i (y' p) (U' p) = σ i p.1.1.1 p.1.1.2.1 :=
      hσc i _ _ _ _ fun l hl => hagree p l (by omega)
    show U' p (i + 1) ⊆ σ i (y' p) (U' p)
    rw [hcaus]
    rcases Nat.lt_or_ge i n with h | h
    · rw [(hagree p (i + 1) (by omega)).2]
      exact hFs _ p.2.1 i h
    · obtain rfl : i = n := by omega
      rw [(hlast p).2]
      exact hFσ _ p.2.1
  · rintro _ ⟨p, rfl⟩ w hw
    have hw' : (w : Ĉ) ∈ v p := hw
    have := hvu p hw'
    rw [mem_ball, UniformSpace.Completion.dist_eq] at this
    exact (hr p).2.2.2 this
  · rintro _ ⟨p, rfl⟩ a ha b hb
    have h1 := hvu p ha
    have h2 := hvu p hb
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_right a b (p.1.2 : Ĉ)
    have h4 := (hr p).2.1
    linarith
  · intro x
    obtain ⟨τ, hτ, hxτ⟩ := hFc x
    let p : ι' := ⟨(τ, x), hτ, hxτ⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hcov (mem_iUnion.2 ⟨p, mem_ball_self (hr p).1⟩))
    exact ⟨_, ⟨q, rfl⟩, hq⟩
  · intro z
    refine ((hfin z).image mk).subset ?_
    rintro _ ⟨⟨p, rfl⟩, hz⟩
    exact ⟨p, hz, rfl⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨p.1.1, p.2.1, (hvu p).trans (hr p).2.2.1, fun i hi => hagree p i hi, (hlast p).2⟩

/-- Choquet's theorem for arbitrary (not necessarily separable) metric spaces. -/
theorem isCompletelyMetrizableSpace_of_isStronglyChoquet (h : IsStronglyChoquet X) :
    IsCompletelyMetrizableSpace X := by
  classical
  obtain ⟨σ, hσc, hσl, hσw⟩ := h
  have hstep : ∀ n F, ∃ F', ChoquetLevel σ n F →
      (ChoquetLevel σ (n + 1) F' ∧ ∀ τ' ∈ F', ∃ τ ∈ F, ChoquetChild n τ τ') := by
    intro n F
    by_cases hF : ChoquetLevel σ n F
    · obtain ⟨F', h1, h2⟩ := choquet_level_succ σ hσc hσl n F hF
      exact ⟨F', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hF⟩
  choose nextF hnextF using hstep
  obtain ⟨F0, hF0⟩ := choquet_level_zero σ hσl
  let L : ℕ → Set ((ℕ → X) × (ℕ → Set X) × Set Ĉ) :=
    fun n => Nat.rec (motive := fun _ => Set ((ℕ → X) × (ℕ → Set X) × Set Ĉ)) F0
      (fun n F => nextF n F) n
  have hL : ∀ n, ChoquetLevel σ n (L n) := by
    intro n
    induction n with
    | zero => exact hF0
    | succ n ih => exact (hnextF n _ ih).1
  have hpar : ∀ n τ', ∃ τ, τ' ∈ L (n + 1) → τ ∈ L n ∧ ChoquetChild n τ τ' := by
    intro n τ'
    by_cases h : τ' ∈ L (n + 1)
    · obtain ⟨τ, hτ, hc⟩ := (hnextF n _ (hL n)).2 τ' h
      exact ⟨τ, fun _ => ⟨hτ, hc⟩⟩
    · exact ⟨τ', fun h' => absurd h' h⟩
  choose par hpar using hpar
  let G : ℕ → Set Ĉ := fun n => ⋃ τ ∈ L n, τ.2.2
  have hGo : ∀ n, IsOpen (G n) := fun n => isOpen_biUnion fun τ hτ => (hL n).1 τ hτ
  have hrange : Set.range ((↑) : X → Ĉ) = ⋂ n, G n := by
    apply subset_antisymm
    · rintro _ ⟨x, rfl⟩
      refine mem_iInter.2 fun n => ?_
      obtain ⟨τ, hτ, hx⟩ := (hL n).2.2.2.2.2.1 x
      exact mem_biUnion hτ hx
    · intro z hz
      have hzG : ∀ n, z ∈ G n := mem_iInter.1 hz
      let S : ℕ → Set ((ℕ → X) × (ℕ → Set X) × Set Ĉ) := fun n => {τ | τ ∈ L n ∧ z ∈ τ.2.2}
      obtain ⟨b, hbS, hbpar⟩ := exists_branch S (fun n => (hL n).2.2.2.2.2.2 z)
        (fun n => by
          obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 (hzG n)
          exact ⟨τ, hτ, hzτ⟩)
        par (fun n t ht => ⟨((hpar n t ht.1).1), ((hpar n t ht.1).2.1 ht.2)⟩)
      have hchild : ∀ n, ChoquetChild n (b n) (b (n + 1)) := by
        intro n
        have := (hpar n (b (n + 1)) (hbS (n + 1)).1).2
        rwa [hbpar n] at this
      let ys : ℕ → X := fun i => (b i).1 i
      let Us : ℕ → Set X := fun i => (b i).2.1 i
      have hagree : ∀ n, ∀ i ≤ n, (b n).1 i = ys i ∧ (b n).2.1 i = Us i := by
        intro n
        induction n with
        | zero =>
          intro i hi
          obtain rfl : i = 0 := by omega
          exact ⟨rfl, rfl⟩
        | succ n ih =>
          intro i hi
          rcases Nat.lt_or_ge i (n + 1) with h | h
          · rw [((hchild n).2.1 i (by omega)).1, ((hchild n).2.1 i (by omega)).2]
            exact ih i (by omega)
          · obtain rfl : i = n + 1 := by omega
            exact ⟨rfl, rfl⟩
      have hcaus : ∀ n, σ n (b n).1 (b n).2.1 = σ n ys Us :=
        fun n => hσc n _ _ _ _ fun i hi => hagree n i hi
      have hplay : ∀ n, IsOpen (Us n) ∧ Us n ⊆ univ ∧ ys n ∈ Us n := fun n =>
        ⟨((hL n).2.1 _ (hbS n).1 n le_rfl).1, subset_univ _,
          ((hL n).2.1 _ (hbS n).1 n le_rfl).2⟩
      have hUs : ∀ n, Us (n + 1) = ((↑) : X → Ĉ) ⁻¹' (b n).2.2 := fun n => (hchild n).2.2
      obtain ⟨a, ha⟩ := hσw ys Us hplay (fun n => by
        rw [hUs n, ← hcaus n]
        exact (hL n).2.2.2.1 _ (hbS n).1)
      have hin : ∀ n, (a : Ĉ) ∈ (b n).2.2 := by
        intro n
        have h1 := mem_iInter.1 ha (n + 1)
        have h2 := (hσl (n + 1) ys Us (hplay (n + 1)).1 (subset_univ _) (hplay (n + 1)).2.2).2.2 h1
        rw [hUs n] at h2
        exact h2
      have hz' : z = (a : Ĉ) := by
        apply eq_of_forall_dist_le
        intro ε hε
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        exact ((hL n).2.2.2.2.1 _ (hbS n).1 z (hbS n).2 _ (hin n)).trans hn.le
      exact ⟨a, hz'.symm⟩
  have := isCompletelyMetrizableSpace_iInter G hGo
  let e : X ≃ₜ (⋂ n, G n : Set Ĉ) :=
    (UniformSpace.Completion.coe_isometry.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hrange)
  exact e.isClosedEmbedding.IsCompletelyMetrizableSpace

end Choquet

/-! ### Geometry of the kernel -/

section Kernel

variable {X : Type*} [MetricSpace X]

/-- A set every point of whose neighbourhood meets it in at most that point. -/
def IsClosedDiscreteSet (Q : Set X) : Prop :=
  ∀ x, ∃ t > 0, ∀ q ∈ Q, dist x q < t → q = x

theorem mem_of_mapClusterPt_of_eventually {u : ℕ → X} {a : X} (h : MapClusterPt a atTop u)
    {C : Set X} (hC : IsClosed C) (hev : ∀ᶠ n in atTop, u n ∈ C) : a ∈ C := by
  by_contra ha
  have hfr := mapClusterPt_iff_frequently.1 h Cᶜ (hC.isOpen_compl.mem_nhds ha)
  obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually hev).exists
  exact hn1 hn2

/-- If no sequence in `closedBall z r ∩ kernel X` escapes, the ball is strongly Choquet; hence
for `z` in the kernel some such sequence has no cluster point. -/
theorem exists_noCluster_seq_kernel {z : X} (hz : z ∈ kernel X) {r : ℝ} (hr : 0 < r) :
    ∃ u : ℕ → X, (∀ n, u n ∈ closedBall z r ∩ kernel X) ∧ ∀ a, ¬ MapClusterPt a atTop u := by
  classical
  by_contra hcon
  push Not at hcon
  apply hz (ball z r) isOpen_ball (mem_ball_self hr)
  set K := kernel X with hKdef
  have hV : ∀ x, ∃ V : Set X, ∃ σ : ℕ → (ℕ → X) → (ℕ → Set X) → Set X, IsCausal σ ∧
      (x ∉ K → IsOpen V ∧ x ∈ V ∧ IsWinningStrategyOn V σ) := by
    intro x
    by_cases hx : x ∈ K
    · exact ⟨∅, fun _ _ _ => ∅, fun _ _ _ _ _ _ => rfl, fun h => absurd hx h⟩
    · have hx' : ¬ (∀ V, IsOpen V → x ∈ V → ¬ IsStronglyChoquetOn V) := hx
      push Not at hx'
      obtain ⟨V, hVo, hxV, σ, hσ⟩ := hx'
      exact ⟨V, σ, hσ.1, fun _ => ⟨hVo, hxV, hσ⟩⟩
  choose V σV hσVc hσV using hV
  have hs : ∀ (n : ℕ) (x : X) (U : Set X), ∃ s : ℝ, 0 < s ∧
      (IsOpen U → x ∈ U → closedBall x s ⊆ U) := by
    intro n x U
    by_cases h : IsOpen U ∧ x ∈ U
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h.1 x h.2
      exact ⟨ε / 2, half_pos hε, fun _ _ =>
        (closedBall_subset_ball (half_lt_self hε)).trans hb⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose s hs0 hs2 using hs
  set σF : ℕ → (ℕ → X) → (ℕ → Set X) → Set X := fun n y U =>
    if ∃ i, i ≤ n ∧ y i ∉ K then
      σV (y (sInf {i | y i ∉ K})) (n - sInf {i | y i ∉ K}) (fun k => y (sInf {i | y i ∉ K} + k))
        (fun k => U (sInf {i | y i ∉ K} + k) ∩ V (y (sInf {i | y i ∉ K})))
    else ball (y n) (s n (y n) (U n)) with hσF
  have hfirst : ∀ (y : ℕ → X) n, (∃ i, i ≤ n ∧ y i ∉ K) →
      sInf {i | y i ∉ K} ≤ n ∧ y (sInf {i | y i ∉ K}) ∉ K := by
    rintro y n ⟨i, hi, hiK⟩
    exact ⟨(Nat.sInf_le (show i ∈ {i | y i ∉ K} from hiK)).trans hi,
      Nat.sInf_mem (s := {i | y i ∉ K}) ⟨i, hiK⟩⟩
  have hout : ∀ (y : ℕ → X) (U : ℕ → Set X) n, (∃ i, i ≤ n ∧ y i ∉ K) →
      σF n y U = σV (y (sInf {i | y i ∉ K})) (n - sInf {i | y i ∉ K})
        (fun k => y (sInf {i | y i ∉ K} + k))
        (fun k => U (sInf {i | y i ∉ K} + k) ∩ V (y (sInf {i | y i ∉ K}))) := by
    intro y U n h
    simp only [hσF, if_pos h]
  have hin : ∀ (y : ℕ → X) (U : ℕ → Set X) n, ¬ (∃ i, i ≤ n ∧ y i ∉ K) →
      σF n y U = ball (y n) (s n (y n) (U n)) := by
    intro y U n h
    simp only [hσF, if_neg h]
  have hcausal : IsCausal σF := by
    intro n y U y' U' hyU
    have hcond : (∃ i, i ≤ n ∧ y i ∉ K) ↔ (∃ i, i ≤ n ∧ y' i ∉ K) := by
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, (hyU i hi).1 ▸ h⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, (hyU i hi).1.symm ▸ h⟩
    by_cases h : ∃ i, i ≤ n ∧ y i ∉ K
    · have h' := hcond.1 h
      obtain ⟨hN, hNK⟩ := hfirst y n h
      obtain ⟨hN', hNK'⟩ := hfirst y' n h'
      have heq : sInf {i | y i ∉ K} = sInf {i | y' i ∉ K} := by
        apply le_antisymm
        · apply Nat.sInf_le
          show y (sInf {i | y' i ∉ K}) ∉ K
          rw [(hyU _ hN').1]
          exact hNK'
        · apply Nat.sInf_le
          show y' (sInf {i | y i ∉ K}) ∉ K
          rw [← (hyU _ hN).1]
          exact hNK
      rw [hout y U n h, hout y' U' n h', ← heq, (hyU _ hN).1]
      apply hσVc
      intro k hk
      refine ⟨(hyU _ (by omega)).1, ?_⟩
      simp only [(hyU _ (show sInf {i | y i ∉ K} + k ≤ n by omega)).2]
    · rw [hin y U n h, hin y' U' n (fun h' => h (hcond.2 h')), (hyU n le_rfl).1,
        (hyU n le_rfl).2]
  -- legality along plays
  have hlegal : ∀ y U, (∀ n, IsOpen (U n) ∧ U n ⊆ ball z r ∧ y n ∈ U n) → ∀ N,
      (∀ n < N, U (n + 1) ⊆ σF n y U) →
      IsOpen (σF N y U) ∧ y N ∈ σF N y U ∧ σF N y U ⊆ U N := by
    intro y U hU N hstep
    by_cases hc : ∃ i, i ≤ N ∧ y i ∉ K
    · obtain ⟨hM, hMK⟩ := hfirst y N hc
      set M := sInf {i | y i ∉ K} with hMdef
      obtain ⟨hVo, hMV, -, hl, -⟩ := hσV (y M) hMK
      have hinV : ∀ k, M + k ≤ N → y (M + k) ∈ V (y M) := by
        intro k
        induction k with
        | zero => intro _; simpa using hMV
        | succ k ih =>
          intro hk
          have hc' : ∃ i, i ≤ M + k ∧ y i ∉ K := ⟨M, by omega, hMK⟩
          have h1 := hstep (M + k) (by omega) (hU (M + k + 1)).2.2
          rw [hout y U (M + k) hc'] at h1
          have hleg := hl k (fun k => y (M + k)) (fun k => U (M + k) ∩ V (y M))
            ((hU (M + k)).1.inter hVo) inter_subset_right ⟨(hU (M + k)).2.2, ih (by omega)⟩
          rw [← hMdef, show M + k - M = k by omega] at h1
          exact (hleg.2.2 h1).2
      have hNM : M + (N - M) = N := by omega
      have hleg := hl (N - M) (fun k => y (M + k)) (fun k => U (M + k) ∩ V (y M))
        ((hU (M + (N - M))).1.inter hVo) inter_subset_right
        ⟨(hU (M + (N - M))).2.2, hinV (N - M) (by omega)⟩
      rw [hout y U N hc, ← hMdef]
      simp only [hNM] at hleg
      exact ⟨hleg.1, hleg.2.1, hleg.2.2.trans inter_subset_left⟩
    · rw [hin y U N hc]
      exact ⟨isOpen_ball, mem_ball_self (hs0 _ _ _),
        ball_subset_closedBall.trans (hs2 _ _ _ (hU N).1 (hU N).2.2)⟩
  refine isStronglyChoquetOn_of σF hcausal hlegal ?_
  intro y U hU hstep
  have hleg_all : ∀ n, IsOpen (σF n y U) ∧ y n ∈ σF n y U ∧ σF n y U ⊆ U n :=
    fun n => hlegal y U hU n (fun m _ => hstep m)
  have hanti : ∀ m n, m ≤ n → U n ⊆ U m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact subset_rfl
    | succ n _ ih => exact (hstep n).trans ((hleg_all n).2.2.trans ih)
  by_cases hc : ∃ i, y i ∉ K
  · obtain ⟨i0, hi0⟩ := hc
    have hcn : ∀ n, n ≥ sInf {i | y i ∉ K} → ∃ i, i ≤ n ∧ y i ∉ K := fun n hn =>
      ⟨sInf {i | y i ∉ K}, hn, Nat.sInf_mem (s := {i | y i ∉ K}) ⟨i0, hi0⟩⟩
    set M := sInf {i | y i ∉ K} with hMdef
    have hMK : y M ∉ K := Nat.sInf_mem (s := {i | y i ∉ K}) ⟨i0, hi0⟩
    obtain ⟨hVo, hMV, -, hl, hw⟩ := hσV (y M) hMK
    have hσeq : ∀ k, σF (M + k) y U = σV (y M) k (fun k => y (M + k))
        (fun k => U (M + k) ∩ V (y M)) := by
      intro k
      rw [hout y U (M + k) (hcn _ (by omega)), ← hMdef, show M + k - M = k by omega]
    have hinV : ∀ k, y (M + k) ∈ V (y M) := by
      intro k
      induction k with
      | zero => simpa using hMV
      | succ k ih =>
        have hleg := hl k (fun k => y (M + k)) (fun k => U (M + k) ∩ V (y M))
          ((hU (M + k)).1.inter hVo) inter_subset_right ⟨(hU (M + k)).2.2, ih⟩
        have h1 := hstep (M + k) (hU (M + k + 1)).2.2
        rw [hσeq k] at h1
        exact (hleg.2.2 h1).2
    obtain ⟨a, ha⟩ := hw (fun k => y (M + k)) (fun k => U (M + k) ∩ V (y M))
      (fun k => ⟨(hU (M + k)).1.inter hVo, inter_subset_right, (hU (M + k)).2.2, hinV k⟩)
      (fun k => by
        rw [← hσeq k]
        exact inter_subset_left.trans (hstep (M + k)))
    refine ⟨a, mem_iInter.2 fun n => ?_⟩
    rcases le_or_gt M n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hleg := hl k (fun k => y (M + k)) (fun k => U (M + k) ∩ V (y M))
        ((hU (M + k)).1.inter hVo) inter_subset_right ⟨(hU (M + k)).2.2, hinV k⟩
      exact (hleg.2.2 (mem_iInter.1 ha k)).1
    · have hleg := hl 0 (fun k => y (M + k)) (fun k => U (M + k) ∩ V (y M))
        ((hU (M + 0)).1.inter hVo) inter_subset_right ⟨(hU (M + 0)).2.2, hinV 0⟩
      have := (hleg.2.2 (mem_iInter.1 ha 0)).1
      simp only [add_zero] at this
      exact hanti n M h.le this
  · push Not at hc
    have hball' : ∀ n, σF n y U = ball (y n) (s n (y n) (U n)) := fun n =>
      hin y U n (fun ⟨i, _, hi⟩ => hi (hc i))
    obtain ⟨a, ha⟩ := hcon y (fun n => ⟨ball_subset_closedBall ((hU n).2.1 (hU n).2.2), hc n⟩)
    refine ⟨a, mem_iInter.2 fun m => ?_⟩
    have hev : ∀ᶠ n in atTop, y n ∈ closedBall (y m) (s m (y m) (U m)) := by
      rw [eventually_atTop]
      refine ⟨m + 1, fun n hn => ?_⟩
      have h1 := hanti (m + 1) n hn (hU n).2.2
      have h2 := hstep m h1
      rw [hball' m] at h2
      exact ball_subset_closedBall h2
    exact hs2 _ _ _ (hU m).1 (hU m).2.2
      (mem_of_mapClusterPt_of_eventually ha isClosed_closedBall hev)

theorem exists_pos_le_dist_of_finite {F : Set X} (hF : F.Finite) {x : X} (hx : x ∉ F) :
    ∃ t > 0, ∀ q ∈ F, t ≤ dist x q := by
  obtain ⟨t, ht, hb⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl x hx
  exact ⟨t, ht, fun q hq => not_lt.1 fun h => hb (by rw [mem_ball, dist_comm]; exact h) hq⟩

theorem closedDiscrete_range_of_noCluster (u : ℕ → X) (hu : ∀ a, ¬ MapClusterPt a atTop u) :
    IsClosedDiscreteSet (range u) ∧ (range u).Infinite := by
  have hev : ∀ x, ∃ t > 0, ∀ᶠ n in atTop, t ≤ dist x (u n) := by
    intro x
    have h := hu x
    rw [mapClusterPt_iff_frequently] at h
    push Not at h
    obtain ⟨s, hs, hev⟩ := h
    obtain ⟨t, ht, hts⟩ := Metric.mem_nhds_iff.1 hs
    exact ⟨t, ht, hev.mono fun n hn => not_lt.1 fun h' =>
      hn (hts (by rw [mem_ball, dist_comm]; exact h'))⟩
  constructor
  · intro x
    obtain ⟨t, ht, hev⟩ := hev x
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hF : ((u '' Iio N) \ {x}).Finite := ((finite_Iio N).image u).sdiff
    obtain ⟨t', ht', ht'F⟩ := exists_pos_le_dist_of_finite hF (fun h => h.2 rfl)
    refine ⟨min t t', lt_min ht ht', ?_⟩
    rintro _ ⟨n, rfl⟩ hd
    by_contra hne
    rcases lt_or_ge n N with h | h
    · have := ht'F (u n) ⟨⟨n, h, rfl⟩, hne⟩
      linarith [min_le_right t t']
    · have := hN n h
      linarith [min_le_left t t']
  · intro hfin
    have h : ∀ᶠ n in atTop, ∀ q ∈ range u, u n ≠ q := by
      rw [Filter.eventually_all_finite hfin]
      intro q _
      obtain ⟨t, ht, hev⟩ := hev q
      exact hev.mono fun n hn h' => by rw [h', dist_self] at hn; linarith
    obtain ⟨n, hn⟩ := h.exists
    exact hn (u n) ⟨n, rfl⟩ rfl

/-- Discrete families of balls around a closed discrete set. -/
theorem exists_discrete_balls {Q : Set X} (hQ : IsClosedDiscreteSet Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ rad : X → ℝ, (∀ q, 0 < rad q ∧ rad q ≤ δ) ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 4 * rad q ≤ dist q q') ∧
      ∀ x, ∃ t > 0, ∀ q ∈ Q, ∀ q' ∈ Q, (∃ w, dist x w < t ∧ dist w q < rad q) →
        (∃ w, dist x w < t ∧ dist w q' < rad q') → q = q' := by
  choose T hT0 hT using hQ
  have hfar : ∀ x, ∀ q ∈ Q, q ≠ x → T x ≤ dist x q := fun x q hq hne =>
    not_lt.1 fun h => hne (hT x q hq h)
  refine ⟨fun q => min δ (T q / 4), fun q => ⟨lt_min hδ (by linarith [hT0 q]), min_le_left _ _⟩,
    fun q hq q' hq' hne => ?_, fun x => ⟨T x / 4, by linarith [hT0 x], ?_⟩⟩
  · have := hfar q q' hq' (Ne.symm hne)
    have := min_le_right δ (T q / 4)
    linarith
  · rintro q hq q' hq' ⟨w1, hw1x, hw1q⟩ ⟨w2, hw2x, hw2q⟩
    by_contra hne
    have hw1q' : dist w1 q < min δ (T q / 4) := hw1q
    have hw2q' : dist w2 q' < min δ (T q' / 4) := hw2q
    have hrq := min_le_right δ (T q / 4)
    have hrq' := min_le_right δ (T q' / 4)
    have hsep1 : T q ≤ dist q q' := hfar q q' hq' (Ne.symm hne)
    have hsep2 : T q' ≤ dist q q' := by rw [dist_comm]; exact hfar q' q hq hne
    have t1 : dist x q ≤ dist x w1 + dist w1 q := dist_triangle x w1 q
    have t2 : dist x q' ≤ dist x w2 + dist w2 q' := dist_triangle x w2 q'
    have t3 : dist q q' ≤ dist x q + dist x q' := by
      have := dist_triangle q x q'
      rw [dist_comm q x] at this
      exact this
    have n1 := dist_nonneg (x := w1) (y := q)
    have n2 := dist_nonneg (x := w2) (y := q')
    rcases eq_or_ne q x with hqx | hqx
    · have hq'x : q' ≠ x := fun h => hne (hqx.trans h.symm)
      have h2 := hfar x q' hq' hq'x
      have e : dist q q' = dist x q' := by rw [hqx]
      linarith
    · have h1 := hfar x q hq hqx
      rcases eq_or_ne q' x with hq'x | hq'x
      · have e : dist q q' = dist x q := by rw [hq'x, dist_comm]
        linarith
      · have h2 := hfar x q' hq' hq'x
        linarith

/-- Separated sets. -/
def IsSeparated (ε : ℝ) (E : Set X) : Prop := E.Pairwise fun a b => ε ≤ dist a b

theorem exists_maximal_separated (W : Set X) {ε : ℝ} (hε : 0 < ε) :
    ∃ E ⊆ W, IsSeparated ε E ∧ ∀ y ∈ W, ∃ c ∈ E, dist y c < ε := by
  obtain ⟨M, -, hM⟩ := zorn_subset_nonempty {E | E ⊆ W ∧ IsSeparated ε E}
    (fun c hc hchain _ => ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, by
      rintro a ⟨s1, hs1, ha1⟩ b ⟨s2, hs2, hb2⟩ hab
      rcases hchain.total hs1 hs2 with h | h
      · exact (hc hs2).2 (h ha1) hb2 hab
      · exact (hc hs1).2 ha1 (h hb2) hab⟩, fun s hs => subset_sUnion_of_mem hs⟩)
    ∅ ⟨empty_subset _, pairwise_empty _⟩
  refine ⟨M, hM.prop.1, hM.prop.2, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert y M ∈ {E | E ⊆ W ∧ IsSeparated ε E} := by
    refine ⟨insert_subset hy hM.prop.1, ?_⟩
    rw [IsSeparated, Set.pairwise_insert]
    refine ⟨hM.prop.2, fun b hb _ => ⟨hcon b hb, ?_⟩⟩
    rw [dist_comm]
    exact hcon b hb
  have hyM : y ∈ M := hM.2 hins (subset_insert y M) (mem_insert y M)
  have := hcon y hyM
  rw [dist_self] at this
  linarith

theorem exists_isSeparated_finset (t : Finset X) : ∃ ε > 0, IsSeparated ε (t : Set X) := by
  classical
  let D : Finset ℝ := ((t ×ˢ t).filter fun p => p.1 ≠ p.2).image fun p => dist p.1 p.2
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, ?_, ?_⟩
    · obtain ⟨p, hp, hpd⟩ := Finset.mem_image.1 (D.min'_mem hD)
      rw [← hpd]
      exact dist_pos.2 (Finset.mem_filter.1 hp).2
    · intro a ha b hb hab
      exact D.min'_le _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩, rfl⟩)
  · refine ⟨1, one_pos, fun a ha b hb hab => absurd ⟨_, Finset.mem_image.2 ⟨(a, b),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩, rfl⟩⟩ hD⟩

/-- Infinite closed discrete subsets of the kernel near each of its points. -/
theorem kernel_closedDiscrete : ∀ z ∈ kernel X, ∀ r > 0, ∃ D : Set X,
    D ⊆ ball z r ∩ kernel X ∧ D.Infinite ∧ IsClosedDiscreteSet D := by
  intro z hz r hr
  obtain ⟨u, hu, hnc⟩ := exists_noCluster_seq_kernel hz (half_pos hr)
  obtain ⟨hcd, hinf⟩ := closedDiscrete_range_of_noCluster u hnc
  refine ⟨range u, ?_, hinf, hcd⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 (hu n).1) (half_lt_self hr)), (hu n).2⟩

end Kernel

/-! ### The isolation metric -/

section IsolationMetric

variable {X : Type*} [mX : MetricSpace X]

theorem abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max (1 : ℝ) a 1 b
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h
  exact h

/-- A compatible metric whose closed unit balls around the centres `q j` are exactly the
complements of the open sets `O j`. -/
theorem exists_isolation_metric {J : Type*} (q : J → X) (rad : J → ℝ) (O : J → Set X)
    (h1 : ∀ j, 0 < rad j) (h2 : ∀ j k, j ≠ k → rad j ≤ dist (q k) (q j))
    (h3 : ∀ j k, q j ∉ O k) (h4 : ∀ j, ∀ z ∈ O j, rad j ≤ dist z (q j))
    (h5 : ∀ j, IsOpen (O j))
    (h6 : ∀ x, ∃ t > 0, ∀ j k, (∃ w, dist x w < t ∧ dist w (q j) < rad j) →
      (∃ w, dist x w < t ∧ dist w (q k) < rad k) → j = k) :
    ∃ d : MetricSpace X, IsCompatibleMetric (metricTopology mX) d ∧
      ∀ j z, @dist X (@PseudoMetricSpace.toDist X d.toPseudoMetricSpace) (q j) z ≤ 1 ↔
        z ∉ O j := by
  classical
  set ψ : J → X → ℝ := fun j z => min 1 (dist z (q j) / rad j) with hψ
  set hh : J → X → ℝ := fun j z => min 1 (infDist z (O j)ᶜ) / 4 with hhh
  set g : J → X → ℝ := fun j z => ψ j z + hh j z with hg
  have hψb : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ 1 := fun j z =>
    ⟨le_min zero_le_one (div_nonneg dist_nonneg (h1 j).le), min_le_left _ _⟩
  have hhb : ∀ j z, 0 ≤ hh j z ∧ hh j z ≤ 1 / 4 := fun j z =>
    ⟨div_nonneg (le_min zero_le_one infDist_nonneg) (by norm_num),
      by have := min_le_left 1 (infDist z (O j)ᶜ); simp only [hhh]; linarith⟩
  have hgb : ∀ j z, 0 ≤ g j z ∧ g j z ≤ 5 / 4 := fun j z => by
    have := hψb j z
    have := hhb j z
    simp only [hg]
    constructor <;> linarith
  have hgd : ∀ j x y, |g j x - g j y| ≤ 5 / 4 := fun j x y => by
    have := hgb j x
    have := hgb j y
    rw [abs_le]
    constructor <;> linarith
  have hbdd : ∀ x y, BddAbove (range fun j => |g j x - g j y|) := fun x y =>
    ⟨5 / 4, by rintro _ ⟨j, rfl⟩; exact hgd j x y⟩
  set S : X → X → ℝ := fun x y => ⨆ j, |g j x - g j y| with hS
  have hSnn : ∀ x y, 0 ≤ S x y := fun x y => Real.iSup_nonneg fun _ => abs_nonneg _
  have hSle : ∀ j x y, |g j x - g j y| ≤ S x y := fun j x y => le_ciSup (hbdd x y) j
  set D : X → X → ℝ := fun x y => max (min 1 (dist x y)) (S x y) with hD
  have hD_self : ∀ x, D x x = 0 := by
    intro x
    have : S x x = 0 := le_antisymm (Real.iSup_le (fun _ => by simp) le_rfl) (hSnn x x)
    simp only [hD, this, dist_self, min_eq_right zero_le_one, max_self]
  have hD_comm : ∀ x y, D x y = D y x := by
    intro x y
    simp only [hD, hS, dist_comm x y, abs_sub_comm]
  have hmin_tri : ∀ x y z : X, min 1 (dist x z) ≤ min 1 (dist x y) + min 1 (dist y z) := by
    intro x y z
    have h0 : 0 ≤ min 1 (dist x y) := le_min zero_le_one dist_nonneg
    have h0' : 0 ≤ min 1 (dist y z) := le_min zero_le_one dist_nonneg
    rcases le_total 1 (dist x y) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left 1 (dist x z)]
    rcases le_total 1 (dist y z) with h' | h'
    · rw [min_eq_left h']
      linarith [min_le_left 1 (dist x z)]
    rw [min_eq_right h, min_eq_right h']
    exact (min_le_right _ _).trans (dist_triangle x y z)
  have hD_tri : ∀ x y z, D x z ≤ D x y + D y z := by
    intro x y z
    have hS_tri : S x z ≤ S x y + S y z := Real.iSup_le (fun j =>
      (abs_sub_le (g j x) (g j y) (g j z)).trans (add_le_add (hSle j x y) (hSle j y z)))
      (add_nonneg (hSnn x y) (hSnn y z))
    exact max_le ((hmin_tri x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (hS_tri.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  -- local Lipschitz bound
  have hlip : ∀ x, ∃ t > 0, ∃ L ≥ (0 : ℝ), ∀ y, dist x y < t → D x y ≤ (L + 1) * dist x y := by
    intro x
    obtain ⟨t, ht, huniq⟩ := h6 x
    have hψlip : ∀ j y, |ψ j x - ψ j y| ≤ dist x y / rad j := by
      intro j y
      refine (abs_min_one_sub_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos (h1 j)]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le x y (q j)) (h1 j).le
    have hψone : ∀ j y, rad j ≤ dist y (q j) → ψ j y = 1 := by
      intro j y h
      simp only [hψ]
      exact min_eq_left ((one_le_div (h1 j)).2 h)
    have hhlip : ∀ j y, |hh j x - hh j y| ≤ dist x y / 4 := by
      intro j y
      simp only [hhh]
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine div_le_div_of_nonneg_right ((abs_min_one_sub_le _ _).trans ?_) (by norm_num)
      rw [abs_le]
      constructor
      · have := infDist_le_infDist_add_dist (x := y) (y := x) (s := (O j)ᶜ)
        rw [dist_comm] at this
        linarith
      · have := infDist_le_infDist_add_dist (x := x) (y := y) (s := (O j)ᶜ)
        linarith
    by_cases hex : ∃ j0 w, dist x w < t ∧ dist w (q j0) < rad j0
    · obtain ⟨j0, hj0⟩ := hex
      refine ⟨t, ht, 1 / rad j0, by have := h1 j0; positivity, fun y hy => ?_⟩
      have hgj : ∀ j, |g j x - g j y| ≤ (1 / rad j0 + 1) * dist x y := by
        intro j
        have hψj : |ψ j x - ψ j y| ≤ 1 / rad j0 * dist x y := by
          by_cases hin : dist x (q j) < rad j ∨ dist y (q j) < rad j
          · have hjj : j0 = j := by
              refine huniq j0 j hj0 ?_
              rcases hin with h | h
              · exact ⟨x, by rw [dist_self]; exact ht, h⟩
              · exact ⟨y, hy, h⟩
            subst hjj
            rw [one_div_mul_eq_div]
            exact hψlip j0 y
          · push Not at hin
            rw [hψone j x hin.1, hψone j y hin.2, sub_self, abs_zero]
            have := h1 j0
            positivity
        have := hhlip j y
        have hsplit : g j x - g j y = (ψ j x - ψ j y) + (hh j x - hh j y) := by
          simp only [hg]; ring
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        have := dist_nonneg (x := x) (y := y)
        nlinarith
      have hpos : 0 ≤ (1 / rad j0 + 1) * dist x y := by
        have := h1 j0
        positivity
      refine max_le ?_ (Real.iSup_le hgj hpos)
      have := min_le_right 1 (dist x y)
      have : 0 ≤ 1 / rad j0 * dist x y := by have := h1 j0; positivity
      nlinarith
    · push Not at hex
      refine ⟨t, ht, 0, le_rfl, fun y hy => ?_⟩
      have hgj : ∀ j, |g j x - g j y| ≤ (0 + 1) * dist x y := by
        intro j
        have hψj : ψ j x - ψ j y = 0 := by
          rw [hψone j x (hex j x (by rw [dist_self]; exact ht)),
            hψone j y (hex j y hy), sub_self]
        have := hhlip j y
        have hsplit : g j x - g j y = (ψ j x - ψ j y) + (hh j x - hh j y) := by
          simp only [hg]; ring
        rw [hsplit, hψj, zero_add]
        have := dist_nonneg (x := x) (y := y)
        linarith
      refine max_le ?_ (Real.iSup_le hgj (by have := dist_nonneg (x := x) (y := y); linarith))
      have := min_le_right 1 (dist x y)
      linarith
  have H : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
    intro s
    constructor
    · intro hs x hx
      obtain ⟨ε0, hε0, hb⟩ := Metric.isOpen_iff.1 hs x hx
      refine ⟨min ε0 1, lt_min hε0 one_pos, fun y hy => hb ?_⟩
      have h1' : min 1 (dist x y) < min ε0 1 := lt_of_le_of_lt (le_max_left _ _) hy
      have h2' : dist x y < ε0 := by
        by_contra hc
        push Not at hc
        rcases le_total (dist x y) 1 with h | h
        · rw [min_eq_right h] at h1'
          linarith [min_le_left ε0 1]
        · rw [min_eq_left h] at h1'
          linarith [min_le_right ε0 1]
      rw [mem_ball, dist_comm]
      exact h2'
    · intro h
      refine Metric.isOpen_iff.2 fun x hx => ?_
      obtain ⟨ε, hε, hεs⟩ := h x hx
      obtain ⟨t, ht, L, hL, hlipx⟩ := hlip x
      refine ⟨min t (ε / (L + 1)), lt_min ht (by positivity), fun y hy => hεs y ?_⟩
      rw [mem_ball, dist_comm] at hy
      have hyt : dist x y < t := lt_of_lt_of_le hy (min_le_left _ _)
      have hyε : dist x y < ε / (L + 1) := lt_of_lt_of_le hy (min_le_right _ _)
      have hL1 : (0 : ℝ) < L + 1 := by linarith
      calc D x y ≤ (L + 1) * dist x y := hlipx y hyt
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hyε hL1
        _ = ε := by field_simp
  refine ⟨@MetricSpace.ofT0PseudoMetricSpace X
    (PseudoMetricSpace.ofDistTopology D hD_self hD_comm hD_tri H)
    (show @T0Space X (metricTopology mX) from inferInstance), rfl,
    fun j z => ?_⟩
  show D (q j) z ≤ 1 ↔ z ∉ O j
  have hgqq : g j (q j) = 0 := by
    have e1 : ψ j (q j) = 0 := by
      simp only [hψ, dist_self, zero_div, min_eq_right zero_le_one]
    have e2 : hh j (q j) = 0 := by
      simp only [hhh, infDist_zero_of_mem (show q j ∈ (O j)ᶜ from h3 j j),
        min_eq_right zero_le_one, zero_div]
    simp only [hg, e1, e2, add_zero]
  have hgqk : ∀ k, k ≠ j → g k (q j) = 1 := by
    intro k hk
    have e1 : ψ k (q j) = 1 := by
      simp only [hψ]
      exact min_eq_left ((one_le_div (h1 k)).2 (h2 k j hk))
    have e2 : hh k (q j) = 0 := by
      simp only [hhh, infDist_zero_of_mem (show q j ∈ (O k)ᶜ from h3 j k),
        min_eq_right zero_le_one, zero_div]
    simp only [hg, e1, e2, add_zero]
  constructor
  · intro hle hz
    have hψz : ψ j z = 1 := by
      simp only [hψ]
      exact min_eq_left ((one_le_div (h1 j)).2 (h4 j z hz))
    have hpos : 0 < infDist z (O j)ᶜ :=
      ((h5 j).isClosed_compl.notMem_iff_infDist_pos ⟨q j, h3 j j⟩).1 (not_not.2 hz)
    have hhz : 0 < hh j z := by
      simp only [hhh]
      exact div_pos (lt_min one_pos hpos) (by norm_num)
    have h1' : |g j (q j) - g j z| ≤ D (q j) z := (hSle j (q j) z).trans (le_max_right _ _)
    rw [hgqq, zero_sub, abs_neg, abs_of_nonneg (hgb j z).1] at h1'
    simp only [hg, hψz] at h1'
    linarith
  · intro hz
    refine max_le (min_le_left _ _) (Real.iSup_le (fun k => ?_) zero_le_one)
    by_cases hk : k = j
    · subst hk
      have hhz : hh k z = 0 := by
        simp only [hhh, infDist_zero_of_mem (show z ∈ (O k)ᶜ from hz),
          min_eq_right zero_le_one, zero_div]
      rw [hgqq, zero_sub, abs_neg]
      simp only [hg, hhz, add_zero]
      rw [abs_of_nonneg (hψb k z).1]
      exact (hψb k z).2
    · rw [hgqk k hk]
      have := hgb k z
      rw [abs_le]
      constructor <;> linarith

end IsolationMetric

/-! ### Choice of the centres -/

section Centres

universe u

theorem card_finset_lt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {S : Type u}
    (h : Cardinal.mk S < κ) : Cardinal.mk (Finset S) < κ := by
  rcases finite_or_infinite S with hS | hS
  · exact (Cardinal.lt_aleph0_of_finite _).trans_le hκ
  · rw [Cardinal.mk_finset_of_infinite]
    exact h

theorem card_finset_le {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) {S : Type u}
    (h : Cardinal.mk S ≤ κ) : Cardinal.mk (Finset S) ≤ κ := by
  rcases finite_or_infinite S with hS | hS
  · exact (Cardinal.lt_aleph0_of_finite _).le.trans hκ
  · rw [Cardinal.mk_finset_of_infinite]
    exact h

variable {X : Type u} [MetricSpace X]

/-- Centres, radii and open sets for the isolation metric, attached to a region of minimal
separation cardinality. -/
theorem exists_centres (Z : Set X) (hZ : Z.Nonempty)
    (hZ2 : ∀ z ∈ Z, ∀ r > 0, ∃ D : Set X, D ⊆ ball z r ∩ Z ∧ D.Infinite ∧ IsClosedDiscreteSet D)
    (rad0 : X → ℝ) (hrad0 : ∀ x, 0 < rad0 x) :
    ∃ (x1 : X) (δ : ℝ) (J : Type u) (q : J → X) (rad : J → ℝ) (O : J → Set X),
      x1 ∈ Z ∧ 0 < δ ∧ δ ≤ rad0 x1 ∧
      (∀ j, 0 < rad j) ∧ (∀ j k, j ≠ k → rad j ≤ dist (q k) (q j)) ∧ (∀ j k, q j ∉ O k) ∧
      (∀ j, ∀ z ∈ O j, rad j ≤ dist z (q j)) ∧ (∀ j, IsOpen (O j)) ∧
      (∀ x, ∃ t > 0, ∀ j k, (∃ w, dist x w < t ∧ dist w (q j) < rad j) →
        (∃ w, dist x w < t ∧ dist w (q k) < rad k) → j = k) ∧
      (∀ j, O j ⊆ ball x1 δ) ∧
      (∀ F : Finset (X × Set X), F.Nonempty →
        (∀ p ∈ F, IsOpen p.2 ∧ p.1 ∈ p.2 ∧ p.2 ⊆ ball x1 δ) →
        ∃ j, (∀ p ∈ F, p.1 ∈ O j) ∧ O j ⊆ ⋃ p ∈ F, p.2) := by
  classical
  -- separation cardinals
  let sepCard : Set X → Cardinal.{u} := fun R =>
    ⨆ E : {E : Set X // E ⊆ R ∧ ∃ ε > 0, IsSeparated ε E}, Cardinal.mk E.1
  have hbdd : ∀ R : Set X, BddAbove (range fun E : {E : Set X // E ⊆ R ∧ ∃ ε > 0,
      IsSeparated ε E} => Cardinal.mk E.1) := fun R =>
    ⟨Cardinal.mk X, by rintro _ ⟨E, rfl⟩; exact Cardinal.mk_set_le E.1⟩
  have hsepne : ∀ R : Set X, Nonempty {E : Set X // E ⊆ R ∧ ∃ ε > 0, IsSeparated ε E} :=
    fun R => ⟨⟨∅, empty_subset _, 1, one_pos, pairwise_empty _⟩⟩
  let Reg := {R : Set X // IsOpen R ∧ (R ∩ Z).Nonempty}
  have : Nonempty Reg := ⟨⟨univ, isOpen_univ, by simpa using hZ⟩⟩
  let κ : Cardinal.{u} := ⨅ R : Reg, sepCard R.1
  have hκle : ∀ R : Reg, κ ≤ sepCard R.1 := fun R => ciInf_le (OrderBot.bddBelow _) R
  obtain ⟨R0, hR0⟩ : ∃ R0 : Reg, sepCard R0.1 = κ := ciInf_mem (fun R : Reg => sepCard R.1)
  have hinf : ∀ R : Reg, Cardinal.aleph0 ≤ sepCard R.1 := by
    intro R
    obtain ⟨z, hzR, hzZ⟩ := R.2.2
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 R.2.1 z hzR
    obtain ⟨D, hD, hDinf, -⟩ := hZ2 z hzZ ρ hρ
    rw [Cardinal.aleph0_le]
    intro n
    obtain ⟨t, ht, htc⟩ := hDinf.exists_subset_card_eq n
    obtain ⟨ε, hε, hsep⟩ := exists_isSeparated_finset t
    have := le_ciSup (hbdd R.1) ⟨(t : Set X), fun x hx => hball (hD (ht hx)).1, ε, hε, hsep⟩
    simp only at this
    have hct : Cardinal.mk ↥(t : Set X) = t.card := Cardinal.mk_coe_finset
    rwa [hct, htc] at this
  have hκinf : Cardinal.aleph0 ≤ κ := hR0 ▸ hinf R0
  -- the case distinction
  obtain ⟨Rs, x1, hx1R, hx1Z, hRso, Bd, hBdsep, hBdfin, hBdpiece⟩ :
      ∃ (Rs : Set X) (x1 : X), x1 ∈ Rs ∧ x1 ∈ Z ∧ IsOpen Rs ∧
      ∃ Bd : Cardinal.{u} → Prop,
        (∀ E ⊆ Rs, (∃ ε > 0, IsSeparated ε E) → Bd (Cardinal.mk E)) ∧
        (∀ S : Type u, Bd (Cardinal.mk S) → Bd (Cardinal.mk (Finset S))) ∧
        (∀ R : Reg, ∀ S : Type u, Bd (Cardinal.mk S) →
          ∃ E ⊆ R.1, (∃ ε > 0, IsSeparated ε E) ∧ Cardinal.mk S ≤ Cardinal.mk E) := by
    by_cases hI : ∃ R : Reg, ∀ E ⊆ R.1, (∃ ε > 0, IsSeparated ε E) → Cardinal.mk E < κ
    · obtain ⟨R, hR⟩ := hI
      obtain ⟨x1, hx1R, hx1Z⟩ := R.2.2
      refine ⟨R.1, x1, hx1R, hx1Z, R.2.1, fun c => c < κ, hR,
        fun S hS => card_finset_lt hκinf hS, fun R' S hS => ?_⟩
      have : Cardinal.mk S < sepCard R'.1 := lt_of_lt_of_le hS (hκle R')
      have hneR := hsepne R'.1
      obtain ⟨⟨E, hE, hEsep⟩, hlt⟩ := (lt_ciSup_iff (hbdd R'.1)).1 this
      exact ⟨E, hE, hEsep, hlt.le⟩
    · push Not at hI
      obtain ⟨x1, hx1R, hx1Z⟩ := R0.2.2
      refine ⟨R0.1, x1, hx1R, hx1Z, R0.2.1, fun c => c ≤ κ, fun E hE hsep => ?_,
        fun S hS => card_finset_le hκinf hS, fun R' S hS => ?_⟩
      · rw [← hR0]
        exact le_ciSup (hbdd R0.1) ⟨E, hE, hsep⟩
      · obtain ⟨E, hE, hsep, hκE⟩ := hI R'
        exact ⟨E, hE, hsep, le_trans hS hκE⟩
  -- the game region and the region of the centres
  obtain ⟨ρ1, hρ1, hball1⟩ := Metric.isOpen_iff.1 hRso x1 hx1R
  obtain ⟨D1, hD1, hD1inf, -⟩ := hZ2 x1 hx1Z ρ1 hρ1
  obtain ⟨x2, hx2D, hx2ne⟩ := (hD1inf.sdiff (finite_singleton x1)).nonempty
  have hx2Z : x2 ∈ Z := (hD1 hx2D).2
  have hd12 : 0 < dist x1 x2 := dist_pos.2 (fun h => hx2ne h.symm)
  set δ : ℝ := min (rad0 x1) (min ρ1 (dist x1 x2)) / 8 with hδdef
  have hδ : 0 < δ := div_pos (lt_min (hrad0 x1) (lt_min hρ1 hd12)) (by norm_num)
  have hδr : δ ≤ rad0 x1 := by
    have := min_le_left (rad0 x1) (min ρ1 (dist x1 x2))
    linarith
  have hδρ : δ ≤ ρ1 / 8 := by
    have := min_le_right (rad0 x1) (min ρ1 (dist x1 x2))
    have := min_le_left ρ1 (dist x1 x2)
    linarith
  have hδ12 : 8 * δ ≤ dist x1 x2 := by
    have := min_le_right (rad0 x1) (min ρ1 (dist x1 x2))
    have := min_le_right ρ1 (dist x1 x2)
    linarith
  set W := ball x1 δ with hWdef
  have hWR : W ⊆ Rs := (ball_subset_ball (by linarith)).trans hball1
  obtain ⟨D2, hD2, hD2inf, hD2cd⟩ := hZ2 x2 hx2Z (δ / 2) (by linarith)
  obtain ⟨srad, hsrad, hspair, hsloc⟩ := exists_discrete_balls hD2cd (show 0 < δ / 4 by linarith)
  let zc : ℕ → X := fun m => (hD2inf.natEmbedding _ m : X)
  have hzc_inj : Function.Injective zc := fun m m' h =>
    (hD2inf.natEmbedding _).injective (Subtype.ext h)
  have hzcD : ∀ m, zc m ∈ D2 := fun m => (hD2inf.natEmbedding _ m).2
  let Rp : ℕ → Reg := fun m => ⟨ball (zc m) (srad (zc m) / 2), isOpen_ball,
    ⟨zc m, mem_ball_self (by linarith [(hsrad (zc m)).1]), (hD2 (hzcD m)).2⟩⟩
  -- the levels
  have hE : ∀ m : ℕ, ∃ E ⊆ W, IsSeparated ((1 / 2 : ℝ) ^ m) E ∧
      ∀ y ∈ W, ∃ c ∈ E, dist y c < (1 / 2 : ℝ) ^ m := fun m =>
    exists_maximal_separated W (by positivity)
  choose E hEW hEsep hEmax using hE
  have hBdE : ∀ m, Bd (Cardinal.mk (Finset (E m))) := fun m =>
    hBdfin _ (hBdsep (E m) ((hEW m).trans hWR) ⟨_, by positivity, hEsep m⟩)
  have hQ : ∀ m, ∃ Q ⊆ (Rp m).1, (∃ ε > 0, IsSeparated ε Q) ∧ Nonempty (Finset (E m) ↪ Q) := by
    intro m
    obtain ⟨Q, hQ, hQsep, hcard⟩ := hBdpiece (Rp m) (Finset (E m)) (hBdE m)
    exact ⟨Q, hQ, hQsep, (Cardinal.le_def _ _).1 hcard⟩
  choose Q hQR hQsep hemb using hQ
  choose εQ hεQ hQsep' using hQsep
  let emb : ∀ m, Finset (E m) ↪ Q m := fun m => (hemb m).some
  -- the centres
  let J : Type u := Σ m : ℕ, Finset (E m)
  let q : J → X := fun j => (emb j.1 j.2 : X)
  let rad : J → ℝ := fun j => min (εQ j.1 / 4) (srad (zc j.1) / 4)
  set O : J → Set X := fun j => ⋃ c ∈ j.2, ball (c : X) ((1 / 2 : ℝ) ^ j.1) ∩ W with hOdef
  have hqR : ∀ j : J, dist (q j) (zc j.1) < srad (zc j.1) / 2 := fun j =>
    hQR j.1 (emb j.1 j.2).2
  have hzc2 : ∀ m, dist (zc m) x2 < δ / 2 := fun m => (hD2 (hzcD m)).1
  have hfarW : ∀ j : J, ∀ w ∈ W, 6 * δ ≤ dist w (q j) := by
    intro j w hw
    have h1 := hqR j
    have h2 := hzc2 j.1
    have h3 := (hsrad (zc j.1)).2
    have h4 : dist w x1 < δ := hw
    have t1 := dist_triangle x1 w (q j)
    have t2 := dist_triangle x1 (q j) x2
    have t3 := dist_triangle (q j) (zc j.1) x2
    rw [dist_comm x1 w] at t1
    linarith
  have hrad_pos : ∀ j : J, 0 < rad j := fun j =>
    lt_min (by linarith [hεQ j.1]) (by linarith [(hsrad (zc j.1)).1])
  have hrad_le : ∀ j : J, rad j ≤ δ / 16 := fun j => by
    have := min_le_right (εQ j.1 / 4) (srad (zc j.1) / 4)
    have := (hsrad (zc j.1)).2
    linarith
  have hOW : ∀ j : J, O j ⊆ W := by
    intro j w hw
    rw [hOdef] at hw
    obtain ⟨c, -, hw⟩ := mem_iUnion₂.1 hw
    exact hw.2
  have hq_inj : ∀ j k : J, q j = q k → j = k := by
    rintro ⟨m, S⟩ ⟨m', S'⟩ h
    by_cases hm : m = m'
    · subst hm
      have : emb m S = emb m S' := Subtype.ext h
      rw [(emb m).injective this]
    · exfalso
      have hz : zc m ≠ zc m' := fun h' => hm (hzc_inj h')
      have hp1 := hspair _ (hzcD m) _ (hzcD m') hz
      have a1 : dist (q ⟨m, S⟩) (zc m) < srad (zc m) / 2 := hqR ⟨m, S⟩
      have a2 : dist (q ⟨m', S'⟩) (zc m') < srad (zc m') / 2 := hqR ⟨m', S'⟩
      rw [← h] at a2
      have t := dist_triangle (zc m) (q ⟨m, S⟩) (zc m')
      rw [dist_comm (zc m) (q ⟨m, S⟩)] at t
      have hp2 := hspair _ (hzcD m') _ (hzcD m) hz.symm
      rw [dist_comm (zc m') (zc m)] at hp2
      linarith [(hsrad (zc m)).1, (hsrad (zc m')).1]
  refine ⟨x1, δ, J, q, rad, O, hx1Z, hδ, hδr, hrad_pos, ?_, ?_, ?_, ?_, ?_, hOW, ?_⟩
  · -- separation of the centres
    rintro ⟨m, S⟩ ⟨m', S'⟩ hne
    by_cases hm : m = m'
    · subst hm
      have hneq : q ⟨m, S⟩ ≠ q ⟨m, S'⟩ := fun h => hne (hq_inj _ _ h)
      have := hQsep' m (emb m S').2 (emb m S).2 (Ne.symm hneq)
      have := min_le_left (εQ m / 4) (srad (zc m) / 4)
      have := hεQ m
      show min (εQ m / 4) (srad (zc m) / 4) ≤ dist (q ⟨m, S'⟩) (q ⟨m, S⟩)
      linarith
    · have hz : zc m ≠ zc m' := fun h' => hm (hzc_inj h')
      have hp1 := hspair _ (hzcD m) _ (hzcD m') hz
      have hp2 := hspair _ (hzcD m') _ (hzcD m) hz.symm
      rw [dist_comm (zc m') (zc m)] at hp2
      have a1 := hqR ⟨m, S⟩
      have a2 := hqR ⟨m', S'⟩
      simp only at a1 a2
      have t := dist_triangle (zc m) (q ⟨m, S⟩) (zc m')
      have t' := dist_triangle (q ⟨m, S⟩) (q ⟨m', S'⟩) (zc m')
      rw [dist_comm (zc m) (q ⟨m, S⟩)] at t
      have := min_le_right (εQ m / 4) (srad (zc m) / 4)
      have := (hsrad (zc m)).1
      have := (hsrad (zc m')).1
      show min (εQ m / 4) (srad (zc m) / 4) ≤ dist (q ⟨m', S'⟩) (q ⟨m, S⟩)
      rw [dist_comm]
      linarith
  · intro j k hjk
    have := hfarW j (q j) (hOW k hjk)
    rw [dist_self] at this
    linarith
  · intro j z hz
    have := hfarW j z (hOW j hz)
    have := hrad_le j
    linarith
  · intro j
    rw [hOdef]
    exact isOpen_biUnion fun c _ => isOpen_ball.inter isOpen_ball
  · intro x
    obtain ⟨t0, ht0, huniq0⟩ := hsloc x
    have hpiece : ∀ j : J, ∀ w, dist w (q j) < rad j → dist w (zc j.1) < srad (zc j.1) := by
      intro j w hw
      have := hqR j
      have := min_le_right (εQ j.1 / 4) (srad (zc j.1) / 4)
      have := dist_triangle w (q j) (zc j.1)
      have := (hsrad (zc j.1)).1
      show dist w (zc j.1) < srad (zc j.1)
      have hw' : dist w (q j) < min (εQ j.1 / 4) (srad (zc j.1) / 4) := hw
      linarith
    by_cases hex : ∃ m, ∃ w, dist x w < t0 ∧ dist w (zc m) < srad (zc m)
    · obtain ⟨m0, hm0⟩ := hex
      refine ⟨min t0 (εQ m0 / 4), lt_min ht0 (by linarith [hεQ m0]), ?_⟩
      rintro ⟨m, S⟩ ⟨m', S'⟩ ⟨w1, hw1x, hw1q⟩ ⟨w2, hw2x, hw2q⟩
      have hmm0 : m = m0 := hzc_inj (huniq0 _ (hzcD m) _ (hzcD m0)
        ⟨w1, lt_of_lt_of_le hw1x (min_le_left _ _), hpiece ⟨m, S⟩ w1 hw1q⟩ hm0)
      have hm'm0 : m' = m0 := hzc_inj (huniq0 _ (hzcD m') _ (hzcD m0)
        ⟨w2, lt_of_lt_of_le hw2x (min_le_left _ _), hpiece ⟨m', S'⟩ w2 hw2q⟩ hm0)
      by_contra hne
      have hneq : q ⟨m, S⟩ ≠ q ⟨m', S'⟩ := fun h => hne (hq_inj _ _ h)
      have hmem1 : q ⟨m, S⟩ ∈ Q m0 := hmm0 ▸ (emb m S).2
      have hmem2 : q ⟨m', S'⟩ ∈ Q m0 := hm'm0 ▸ (emb m' S').2
      have hsep : εQ m0 ≤ dist (q ⟨m, S⟩) (q ⟨m', S'⟩) := hQsep' m0 hmem1 hmem2 hneq
      have r1 : rad ⟨m, S⟩ ≤ εQ m0 / 4 := hmm0 ▸ min_le_left _ _
      have r1' : rad ⟨m', S'⟩ ≤ εQ m0 / 4 := hm'm0 ▸ min_le_left _ _
      have r2 : dist w1 (q ⟨m, S⟩) < rad ⟨m, S⟩ := hw1q
      have r3 : dist w2 (q ⟨m', S'⟩) < rad ⟨m', S'⟩ := hw2q
      have r4 : dist x w1 < εQ m0 / 4 := lt_of_lt_of_le hw1x (min_le_right _ _)
      have r5 : dist x w2 < εQ m0 / 4 := lt_of_lt_of_le hw2x (min_le_right _ _)
      have t1 := dist_triangle (q ⟨m, S⟩) w1 x
      have t2 := dist_triangle (q ⟨m, S⟩) x (q ⟨m', S'⟩)
      have t3 := dist_triangle x w2 (q ⟨m', S'⟩)
      rw [dist_comm (q ⟨m, S⟩) w1, dist_comm w1 x] at t1
      linarith
    · push Not at hex
      refine ⟨t0, ht0, ?_⟩
      rintro j k ⟨w1, hw1x, hw1q⟩ -
      exact absurd (hpiece j w1 hw1q) (not_lt.2 (hex j.1 w1 hw1x))
  · -- the base property
    intro F hFne hF
    have hm : ∀ p : X × Set X, ∃ m : ℕ, p ∈ F → ball p.1 (4 * (1 / 2 : ℝ) ^ m) ⊆ p.2 := by
      intro p
      by_cases hp : p ∈ F
      · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hF p hp).1 p.1 (hF p hp).2.1
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨m, fun _ => (ball_subset_ball (by linarith)).trans hb⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose mp hmp using hm
    set m := F.sup mp with hmdef
    have hball : ∀ p ∈ F, ball p.1 (4 * (1 / 2 : ℝ) ^ m) ⊆ p.2 := by
      intro p hp
      refine (ball_subset_ball ?_).trans (hmp p hp)
      have : mp p ≤ m := Finset.le_sup hp
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
      linarith
    have hc : ∀ p : X × Set X, ∃ c : X, p ∈ F → c ∈ E m ∧ dist p.1 c < (1 / 2 : ℝ) ^ m := by
      intro p
      by_cases hp : p ∈ F
      · obtain ⟨c, hc, hd⟩ := hEmax m p.1 ((hF p hp).2.2 (hF p hp).2.1)
        exact ⟨c, fun _ => ⟨hc, hd⟩⟩
      · exact ⟨p.1, fun h => absurd h hp⟩
    choose c hc using hc
    let S : Finset (E m) := F.attach.image fun p => ⟨c p.1, (hc p.1 p.2).1⟩
    refine ⟨⟨m, S⟩, fun p hp => ?_, ?_⟩
    · rw [hOdef]
      refine mem_iUnion₂.2 ⟨⟨c p, (hc p hp).1⟩,
        Finset.mem_image.2 ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, ?_, (hF p hp).2.2 (hF p hp).2.1⟩
      rw [mem_ball]
      exact (hc p hp).2
    · intro w hw
      rw [hOdef] at hw
      obtain ⟨c', hc'S, hwc', -⟩ := mem_iUnion₂.1 hw
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 hc'S
      refine mem_iUnion₂.2 ⟨p, hp, hball p hp ?_⟩
      have h1 := (hc p hp).2
      have h2 : dist w (c p) < (1 / 2 : ℝ) ^ m := hwc'
      have := dist_triangle w (c p) p.1
      rw [mem_ball]
      rw [dist_comm (c p) p.1] at this
      have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m
      linarith

end Centres

/-! ### Theorem 2: strongly Choquet hyperspaces force complete metrizability -/

section Simulation

variable {X : Type*} [MetricSpace X]

/-- The singleton map into the Wijsman hyperspace. -/
def sing (y : X) : WijsmanSpace X := ⟨{y}, isClosed_singleton, singleton_nonempty y⟩

theorem continuous_sing : Continuous (sing : X → WijsmanSpace X) := by
  refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
  show Continuous fun y : X => infDist x ({y} : Set X)
  simp only [infDist_singleton]
  exact continuous_const.dist continuous_id

/-- A winning strategy on the hyperspace transfers to a winning strategy on `W` when the
complements of the sets `O j` are closed unit balls and the `O j` form a base of `W`. -/
theorem isStronglyChoquetOn_of_wijsman {J : Type*} (q : J → X) (O : J → Set X)
    (hball : ∀ j z, dist (q j) z ≤ 1 ↔ z ∉ O j) (W : Set X) (hW : IsOpen W)
    (hbase : ∀ y G, IsOpen G → y ∈ G → G ⊆ W → ∃ j, y ∈ O j ∧ O j ⊆ G)
    (hO : ∀ j, IsOpen (O j))
    (h : IsStronglyChoquet (WijsmanSpace X)) : IsStronglyChoquetOn W := by
  classical
  obtain ⟨σ, hσc, hσl, hσw⟩ := h
  by_cases hWne : W.Nonempty
  swap
  · refine isStronglyChoquetOn_of (fun n _ U => U n) (fun n y U y' U' h => (h n le_rfl).2)
      (fun y U hU N _ => ⟨(hU N).1, (hU N).2.2, subset_rfl⟩) (fun y U hU _ => ?_)
    exact absurd ⟨y 0, (hU 0).2.1 (hU 0).2.2⟩ hWne
  obtain ⟨y0, hy0⟩ := hWne
  obtain ⟨j0, -⟩ := hbase y0 W hW hy0 subset_rfl
  have hsel : ∀ (y : X) (G : Set X), ∃ j, IsOpen G → y ∈ G → G ⊆ W → y ∈ O j ∧ O j ⊆ G := by
    intro y G
    by_cases hc : IsOpen G ∧ y ∈ G ∧ G ⊆ W
    · obtain ⟨j, hj⟩ := hbase y G hc.1 hc.2.1 hc.2.2
      exact ⟨j, fun _ _ _ => hj⟩
    · exact ⟨j0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose jsel hjsel using hsel
  let Up : J → Set (WijsmanSpace X) := fun j => {E | 1 < infDist (q j) E.1}
  have hUpo : ∀ j, IsOpen (Up j) := fun j =>
    isOpen_lt continuous_const (continuous_infDist_wijsman _)
  have hsingUp : ∀ j y, sing y ∈ Up j ↔ y ∈ O j := by
    intro j y
    show 1 < infDist (q j) ({y} : Set X) ↔ y ∈ O j
    rw [infDist_singleton, ← not_le, hball, not_not]
  have hUpsub : ∀ j (E : WijsmanSpace X), E ∈ Up j → E.1 ⊆ O j := by
    intro j E hE z hz
    have h1 : 1 < infDist (q j) E.1 := hE
    have h2 := infDist_le_dist_of_mem (x := q j) hz
    by_contra hzO
    have := (hball j z).2 hzO
    linarith
  let first : (ℕ → X) → (ℕ → Set X) → WijsmanSpace X × Set (WijsmanSpace X) :=
    fun y G => (sing (y 0), Up (jsel (y 0) (G 0)))
  let resp : (ℕ → X) → (ℕ → Set X) → ℕ → Set (WijsmanSpace X) →
      WijsmanSpace X × Set (WijsmanSpace X) :=
    fun y G k V => (sing (y (k + 1)), V ∩ Up (jsel (y (k + 1)) (G (k + 1))))
  let P : (ℕ → X) → (ℕ → Set X) → ℕ → WijsmanSpace X × Set (WijsmanSpace X) :=
    fun y G => buildPlay σ (first y G) (resp y G)
  have hP1 : ∀ y G i, (P y G i).1 = sing (y i) := by
    intro y G i
    cases i with
    | zero => rfl
    | succ i => simp only [P, buildPlay_succ hσc, resp]
  have hP0 : ∀ y G, (P y G 0).2 = Up (jsel (y 0) (G 0)) := fun y G => rfl
  have hPs : ∀ y G k, (P y G (k + 1)).2 = σ k (fun i => (P y G i).1) (fun i => (P y G i).2) ∩
      Up (jsel (y (k + 1)) (G (k + 1))) := by
    intro y G k
    simp only [P, buildPlay_succ hσc, resp]
  have hPUp : ∀ y G k, (P y G k).2 ⊆ Up (jsel (y k) (G k)) := by
    intro y G k
    cases k with
    | zero => exact subset_rfl
    | succ k => rw [hPs]; exact inter_subset_right
  let τ : ℕ → (ℕ → X) → (ℕ → Set X) → Set X := fun n y G =>
    O (jsel (y n) (G n)) ∩ sing ⁻¹' σ n (fun i => (P y G i).1) (fun i => (P y G i).2)
  have hτc : IsCausal τ := by
    intro n y G y' G' h
    have hPeq : ∀ i ≤ n, P y G i = P y' G' i := by
      intro i hi
      refine buildPlay_congr (n := n) ?_ (fun k hk => ?_) hi
      · simp only [first, (h 0 (Nat.zero_le _)).1, (h 0 (Nat.zero_le _)).2]
      · funext V
        simp only [resp, (h (k + 1) (by omega)).1, (h (k + 1) (by omega)).2]
    simp only [τ, (h n le_rfl).1, (h n le_rfl).2]
    congr 2
    apply hσc
    intro i hi
    simp only [hPeq i hi, and_self]
  have hB : ∀ y G, (∀ n, IsOpen (G n) ∧ G n ⊆ W ∧ y n ∈ G n) → ∀ N,
      (∀ n < N, G (n + 1) ⊆ τ n y G) →
      ∀ k ≤ N, IsOpen (P y G k).2 ∧ (P y G k).1 ∈ (P y G k).2 := by
    intro y G hG N hstep k
    induction k with
    | zero =>
      intro _
      refine ⟨hUpo _, ?_⟩
      rw [hP1, hP0, hsingUp]
      exact (hjsel _ _ (hG 0).1 (hG 0).2.2 (hG 0).2.1).1
    | succ k ih =>
      intro hk
      obtain ⟨ho, hm⟩ := ih (by omega)
      have hleg := hσl k (fun i => (P y G i).1) (fun i => (P y G i).2) ho (subset_univ _) hm
      refine ⟨by rw [hPs]; exact hleg.1.inter (hUpo _), ?_⟩
      rw [hPs, hP1]
      have hyk := hstep k (by omega) (hG (k + 1)).2.2
      refine ⟨hyk.2, ?_⟩
      rw [hsingUp]
      exact (hjsel _ _ (hG (k + 1)).1 (hG (k + 1)).2.2 (hG (k + 1)).2.1).1
  refine isStronglyChoquetOn_of τ hτc ?_ ?_
  · intro y G hG N hstep
    obtain ⟨ho, hm⟩ := hB y G hG N hstep N le_rfl
    have hleg := hσl N (fun i => (P y G i).1) (fun i => (P y G i).2) ho (subset_univ _) hm
    have hsel := hjsel (y N) (G N) (hG N).1 (hG N).2.2 (hG N).2.1
    refine ⟨(hO _).inter (hleg.1.preimage continuous_sing), ⟨hsel.1, ?_⟩,
      inter_subset_left.trans hsel.2⟩
    rw [Set.mem_preimage, ← hP1 y G N]
    exact hleg.2.1
  · intro y G hG hstep
    have hB' : ∀ k, IsOpen (P y G k).2 ∧ (P y G k).1 ∈ (P y G k).2 := fun k =>
      hB y G hG k (fun n _ => hstep n) k le_rfl
    obtain ⟨A, hA⟩ := hσw (fun i => (P y G i).1) (fun i => (P y G i).2)
      (fun n => ⟨(hB' n).1, subset_univ _, (hB' n).2⟩)
      (fun n => by
        show (P y G (n + 1)).2 ⊆ _
        rw [hPs]
        exact inter_subset_left)
    obtain ⟨a, ha⟩ := A.2.2
    refine ⟨a, mem_iInter.2 fun n => ?_⟩
    have hleg := hσl n (fun i => (P y G i).1) (fun i => (P y G i).2) (hB' n).1 (subset_univ _)
      (hB' n).2
    have hAn : A ∈ (P y G n).2 := hleg.2.2 (mem_iInter.1 hA n)
    have hsel := hjsel (y n) (G n) (hG n).1 (hG n).2.2 (hG n).2.1
    exact hsel.2 (hUpsub _ A (hPUp y G n hAn) ha)

end Simulation

/-! ### Theorem 3: Baire hyperspaces -/

section Baire

/-- An open set covered by countably many closed nowhere dense sets is not strongly
Choquet. -/
theorem not_isStronglyChoquetOn_of_meager {Y : Type*} [TopologicalSpace Y] {G : Set Y}
    (hG : IsOpen G) (hGne : G.Nonempty) (f : ℕ → Set Y) (hfo : ∀ n, IsOpen (f n))
    (hfd : ∀ n, Dense (f n)) (hdisj : ∀ a ∈ G, ∃ n, a ∉ f n) : ¬ IsStronglyChoquetOn G := by
  classical
  rintro ⟨σ, hσc, hσl, hσw⟩
  obtain ⟨y0, hy0⟩ := (hfd 0).inter_open_nonempty G hG hGne
  let pick : Set Y → Y := fun S => if h : S.Nonempty then h.some else y0
  have hpick : ∀ S : Set Y, S.Nonempty → pick S ∈ S := by
    intro S h
    simp only [pick, dif_pos h]
    exact h.some_mem
  let P := buildPlay σ (y0, G ∩ f 0) (fun n V => (pick (V ∩ f (n + 1)), V ∩ f (n + 1)))
  have hPs : ∀ n, P (n + 1) = (pick (σ n (fun i => (P i).1) (fun i => (P i).2) ∩ f (n + 1)),
      σ n (fun i => (P i).1) (fun i => (P i).2) ∩ f (n + 1)) := fun n =>
    buildPlay_succ hσc _ _ n
  have hP : ∀ n, IsOpen (P n).2 ∧ (P n).2 ⊆ G ∧ (P n).1 ∈ (P n).2 ∧ (P n).2 ⊆ f n := by
    intro n
    induction n with
    | zero => exact ⟨hG.inter (hfo 0), inter_subset_left, hy0, inter_subset_right⟩
    | succ n ih =>
      obtain ⟨ho, hsub, hmem, -⟩ := ih
      have hleg := hσl n (fun i => (P i).1) (fun i => (P i).2) ho hsub hmem
      have hne : (σ n (fun i => (P i).1) (fun i => (P i).2) ∩ f (n + 1)).Nonempty :=
        (hfd (n + 1)).inter_open_nonempty _ hleg.1 ⟨_, hleg.2.1⟩
      rw [hPs n]
      exact ⟨hleg.1.inter (hfo _), inter_subset_left.trans (hleg.2.2.trans hsub), hpick _ hne,
        inter_subset_right⟩
  obtain ⟨a, ha⟩ := hσw (fun i => (P i).1) (fun i => (P i).2)
    (fun n => ⟨(hP n).1, (hP n).2.1, (hP n).2.2.1⟩)
    (fun n => by
      show (P (n + 1)).2 ⊆ _
      rw [hPs n]
      exact inter_subset_left)
  have haP : ∀ n, a ∈ (P n).2 := fun n =>
    (hσl n _ _ (hP n).1 (hP n).2.1 (hP n).2.2.1).2.2 (mem_iInter.1 ha n)
  obtain ⟨n, hn⟩ := hdisj a ((hP 0).2.1 (haP 0))
  exact hn ((hP n).2.2.2 (haP n))

variable {X : Type*} [MetricSpace X]

/-- The Wijsman hyperspace is not Baire when the complements of the `O j` are closed unit
balls, finite unions of the `O j` form a base of `W`, and `W` is meager. -/
theorem not_baireSpace_wijsman {J : Type*} (q : J → X) (O : J → Set X)
    (hball : ∀ j z, dist (q j) z ≤ 1 ↔ z ∉ O j) (hO : ∀ j, IsOpen (O j)) (W : Set X)
    (f : ℕ → Set X) (hfo : ∀ n, IsOpen (f n)) (hfd : ∀ n, Dense (f n))
    (hWf : ∀ a ∈ W, ∃ n, a ∉ f n) (j0 : J) (hj0ne : (O j0).Nonempty) (hj0W : O j0 ⊆ W)
    (hbase : ∀ F : Finset (X × Set X), F.Nonempty →
      (∀ p ∈ F, IsOpen p.2 ∧ p.1 ∈ p.2 ∧ p.2 ⊆ W) →
      ∃ j, (∀ p ∈ F, p.1 ∈ O j) ∧ O j ⊆ ⋃ p ∈ F, p.2) :
    ¬ BaireSpace (WijsmanSpace X) := by
  classical
  intro hB
  let Up : J → Set (WijsmanSpace X) := fun j => {E | 1 < infDist (q j) E.1}
  have hUpo : ∀ j, IsOpen (Up j) := fun j =>
    isOpen_lt continuous_const (continuous_infDist_wijsman _)
  have hgt : ∀ j z, z ∈ O j → 1 < dist (q j) z := fun j z hz =>
    not_le.1 fun h => (hball j z).1 h hz
  have hUpsub : ∀ j (E : WijsmanSpace X), E ∈ Up j → E.1 ⊆ O j := by
    intro j E hE z hz
    have h1 : 1 < infDist (q j) E.1 := hE
    have h2 := infDist_le_dist_of_mem (x := q j) hz
    by_contra hzO
    have := (hball j z).2 hzO
    linarith
  let H : ℕ → Set (WijsmanSpace X) := fun k => ⋃ j ∈ {j | O j ⊆ f k}, Up j ∩ Up j0
  have hHo : ∀ k, IsOpen (H k) := fun k => isOpen_biUnion fun j _ => (hUpo j).inter (hUpo j0)
  have hdense : ∀ k, Up j0 ⊆ closure (H k) := by
    intro k A hA
    rw [_root_.mem_closure_iff]
    intro N hN hAN
    obtain ⟨I0, ε, hε, hW'⟩ := exists_basic_nhds (hN.inter (hUpo j0)) ⟨hAN, hA⟩
    obtain ⟨a0, -⟩ := A.2.2
    set I := insert a0 I0 with hIdef
    have hp : ∀ x, ∃ p, p ∈ A.1 ∧ dist x p < infDist x A.1 + ε / 2 := fun x =>
      (infDist_lt_iff A.2.2).1 (by linarith)
    choose p hpA hpd using hp
    have hAO : A.1 ⊆ O j0 := hUpsub j0 A hA
    let G : X → Set X := fun x => ({w | dist x w < infDist x A.1 + ε / 2} ∩
      ⋂ x' ∈ I, {w | infDist x' A.1 - ε < dist x' w}) ∩ O j0
    have hGo : ∀ x, IsOpen (G x) := fun x =>
      ((isOpen_lt (continuous_const.dist continuous_id) continuous_const).inter
        (isOpen_biInter_finset fun x' _ =>
          isOpen_lt continuous_const (continuous_const.dist continuous_id))).inter (hO j0)
    have hpG : ∀ x, p x ∈ G x := by
      intro x
      refine ⟨⟨hpd x, mem_iInter₂.2 fun x' _ => ?_⟩, hAO (hpA x)⟩
      have := infDist_le_dist_of_mem (x := x') (hpA x)
      show infDist x' A.1 - ε < dist x' (p x)
      linarith
    have hb : ∀ x, ∃ b, b ∈ G x ∩ f k := fun x =>
      (hfd k).inter_open_nonempty (G x) (hGo x) ⟨p x, hpG x⟩
    choose b hb using hb
    set F : Finset (X × Set X) := I.image fun x => (b x, G x ∩ f k) with hFdef
    have hFne : F.Nonempty := (Finset.insert_nonempty _ _).image _
    obtain ⟨j, hjb, hjsub⟩ := hbase F hFne (by
      intro pr hpr
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hpr
      exact ⟨(hGo x).inter (hfo k), hb x,
        inter_subset_left.trans (inter_subset_right.trans hj0W)⟩)
    have hjf : O j ⊆ f k := by
      intro w hw
      obtain ⟨pr, hpr, hw'⟩ := mem_iUnion₂.1 (hjsub hw)
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hpr
      exact hw'.2
    set Fb : Finset X := I.image b with hFbdef
    have hFbne : Fb.Nonempty := (Finset.insert_nonempty _ _).image _
    have hbO : ∀ x ∈ I, b x ∈ O j := fun x hx =>
      hjb _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    have hEj : ofFinset Fb hFbne ∈ Up j := by
      show 1 < infDist (q j) (Fb : Set X)
      refine lt_infDist_finset hFbne fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact hgt j _ (hbO x hx)
    have hE0 : ofFinset Fb hFbne ∈ Up j0 := by
      show 1 < infDist (q j0) (Fb : Set X)
      refine lt_infDist_finset hFbne fun z hz => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      exact hgt j0 _ (hb x).1.2
    have hEN : ofFinset Fb hFbne ∈ N ∩ Up j0 := by
      refine hW' _ fun x hx => ?_
      have hxI : x ∈ I := Finset.mem_insert_of_mem hx
      have h1 : infDist x (Fb : Set X) ≤ dist x (b x) :=
        infDist_le_dist_of_mem (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hxI, rfl⟩))
      have h2 : dist x (b x) < infDist x A.1 + ε / 2 := (hb x).1.1.1
      have h3 : infDist x A.1 - ε < infDist x (Fb : Set X) := by
        refine lt_infDist_finset hFbne fun z hz => ?_
        obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hz
        exact mem_iInter₂.1 (hb x').1.1.2 x hxI
      show |infDist x (Fb : Set X) - infDist x A.1| < ε
      rw [abs_lt]
      constructor <;> linarith
    exact ⟨ofFinset Fb hFbne, hEN.1, mem_iUnion₂.2 ⟨j, hjf, hEj, hE0⟩⟩
  let fp : ℕ → Set (WijsmanSpace X) := fun k => H k ∪ (closure (Up j0))ᶜ
  have hfpo : ∀ k, IsOpen (fp k) := fun k => (hHo k).union isClosed_closure.isOpen_compl
  have hfpd : ∀ k, Dense (fp k) := by
    intro k E
    by_cases hE : E ∈ closure (Up j0)
    · exact closure_mono subset_union_left ((closure_minimal (hdense k) isClosed_closure) hE)
    · exact subset_closure (Or.inr hE)
  have hd := hB.baire_property fp hfpo hfpd
  obtain ⟨x0, hx0⟩ := hj0ne
  have hne : (Up j0).Nonempty := ⟨sing x0, by
    show 1 < infDist (q j0) ({x0} : Set X)
    rw [infDist_singleton]
    exact hgt j0 x0 hx0⟩
  obtain ⟨E, hE0, hEint⟩ := hd.inter_open_nonempty (Up j0) (hUpo j0) hne
  obtain ⟨a, ha⟩ := E.2.2
  obtain ⟨k, hk⟩ := hWf a (hj0W (hUpsub j0 E hE0 ha))
  rcases mem_iInter.1 hEint k with hEk | hEk
  · obtain ⟨j, hj, hEj, -⟩ := mem_iUnion₂.1 hEk
    exact hk (hj (hUpsub j E hEj ha))
  · exact hEk (subset_closure hE0)

end Baire

/-! ### Main theorems -/

section Main

universe u

/-- Transfer of `isStronglyChoquetOn_of_wijsman` to a compatible metric. -/
theorem isStronglyChoquetOn_of_wijsman' {X : Type*} (t : TopologicalSpace X) {J : Type*}
    (q : J → X) (O : J → Set X) (W : Set X) (hW : @IsOpen X t W)
    (hbase : ∀ y G, @IsOpen X t G → y ∈ G → G ⊆ W → ∃ j, y ∈ O j ∧ O j ⊆ G)
    (hO : ∀ j, @IsOpen X t (O j)) (m : MetricSpace X) (hm : IsCompatibleMetric t m)
    (hball : ∀ j z, @dist X (@PseudoMetricSpace.toDist X m.toPseudoMetricSpace) (q j) z ≤ 1 ↔
      z ∉ O j)
    (h : @IsStronglyChoquet (@NonemptyClosed X t) (wijsmanTopology t m)) :
    @IsStronglyChoquetOn X t W := by
  unfold IsCompatibleMetric at hm
  subst hm
  let _ : MetricSpace X := m
  exact isStronglyChoquetOn_of_wijsman q O hball W hW hbase hO h

/-- Transfer of `not_baireSpace_wijsman` to a compatible metric. -/
theorem not_baireSpace_wijsman' {X : Type*} (t : TopologicalSpace X) {J : Type*}
    (q : J → X) (O : J → Set X) (hO : ∀ j, @IsOpen X t (O j)) (W : Set X)
    (f : ℕ → Set X) (hfo : ∀ n, @IsOpen X t (f n)) (hfd : ∀ n, @Dense X t (f n))
    (hWf : ∀ a ∈ W, ∃ n, a ∉ f n) (j0 : J) (hj0ne : (O j0).Nonempty) (hj0W : O j0 ⊆ W)
    (hbase : ∀ F : Finset (X × Set X), F.Nonempty →
      (∀ p ∈ F, @IsOpen X t p.2 ∧ p.1 ∈ p.2 ∧ p.2 ⊆ W) →
      ∃ j, (∀ p ∈ F, p.1 ∈ O j) ∧ O j ⊆ ⋃ p ∈ F, p.2)
    (m : MetricSpace X) (hm : IsCompatibleMetric t m)
    (hball : ∀ j z, @dist X (@PseudoMetricSpace.toDist X m.toPseudoMetricSpace) (q j) z ≤ 1 ↔
      z ∉ O j) :
    ¬ @BaireSpace (@NonemptyClosed X t) (wijsmanTopology t m) := by
  unfold IsCompatibleMetric at hm
  subst hm
  let _ : MetricSpace X := m
  exact not_baireSpace_wijsman q O hball hO W f hfo hfd hWf j0 hj0ne hj0W hbase

theorem exists_compatible_metric {X : Type*} [t : TopologicalSpace X] [MetrizableSpace X] :
    ∃ m : MetricSpace X, IsCompatibleMetric t m :=
  ⟨TopologicalSpace.metrizableSpaceMetric X, rfl⟩

/-- Synonym carrying an auxiliary complete metric. -/
def CompleteCopyT (X : Type*) : Type _ := X

/-- **Theorem 1 (Question 3.9).** For a completely metrizable space and any compatible metric,
the Wijsman hyperspace is strongly `α`-favorable. -/
theorem question_3_9 {X : Type*} [t : TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    (m : MetricSpace X) (hm : IsCompatibleMetric t m) :
    @IsStronglyAlphaFavorable (@NonemptyClosed X t) (wijsmanTopology t m) := by
  obtain ⟨m', hm', hc⟩ := IsCompletelyMetrizableSpace.complete (X := X)
  unfold IsCompatibleMetric at hm
  subst hm
  let _ : MetricSpace X := m
  let _ : MetricSpace (CompleteCopyT X) := m'
  have : CompleteSpace (CompleteCopyT X) := hc
  let e : X ≃ₜ CompleteCopyT X :=
    { toEquiv := Equiv.refl X
      continuous_toFun := continuous_id_iff_le.2 hm'.ge
      continuous_invFun := continuous_id_iff_le.2 hm'.le }
  exact stronglyAlphaFavorable_of_homeomorph e

/-- Core of `(2) → (3)` in Theorem 2, for a fixed compatible metric. -/
theorem completelyMetrizable_of_wijsman_core {X : Type u} [mX : MetricSpace X]
    (h : ∀ m : MetricSpace X, IsCompatibleMetric (metricTopology mX) m →
      @IsStronglyChoquet (@NonemptyClosed X (metricTopology mX))
        (wijsmanTopology (metricTopology mX) m)) :
    IsCompletelyMetrizableSpace X := by
  by_contra hcm
  have hnSC : ¬ IsStronglyChoquet X := fun hsc =>
    hcm (isCompletelyMetrizableSpace_of_isStronglyChoquet hsc)
  obtain ⟨x1, δ, J, q, rad, O, hx1, hδ, -, h1, h2, h3, h4, h5, h6, -, hbase⟩ :=
    exists_centres (kernel X) (kernel_nonempty hnSC) kernel_closedDiscrete (fun _ => 1)
      (fun _ => one_pos)
  have hWo : IsOpen (ball x1 δ) := isOpen_ball
  have hx1W : x1 ∈ ball x1 δ := mem_ball_self hδ
  have hb : ∀ y G, IsOpen G → y ∈ G → G ⊆ ball x1 δ → ∃ j, y ∈ O j ∧ O j ⊆ G := by
    intro y G hG hy hGW
    obtain ⟨j, hj1, hj2⟩ := hbase {(y, G)} (Finset.singleton_nonempty _) (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      exact ⟨hG, hy, hGW⟩)
    refine ⟨j, hj1 _ (Finset.mem_singleton_self _), fun w hw => ?_⟩
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 (hj2 hw)
    rw [Finset.mem_singleton] at hp
    subst hp
    exact hwp
  have hK := hx1 _ hWo hx1W
  obtain ⟨d, hd, hball⟩ := exists_isolation_metric q rad O h1 h2 h3 h4 h5 h6
  exact hK (isStronglyChoquetOn_of_wijsman' (metricTopology mX) q O _ hWo hb h5 d hd hball
    (h d hd))

/-- **Theorem 2 (Question 3.10 and Problem 2).** For every metrizable space the following are
equivalent: the Wijsman hyperspace is strongly `α`-favorable for every compatible metric; it is
strongly Choquet for every compatible metric; the space is completely metrizable. -/
theorem question_3_10 {X : Type u} [t : TopologicalSpace X] [MetrizableSpace X] :
    List.TFAE [
      ∀ m : MetricSpace X, IsCompatibleMetric t m →
        @IsStronglyAlphaFavorable (@NonemptyClosed X t) (wijsmanTopology t m),
      ∀ m : MetricSpace X, IsCompatibleMetric t m →
        @IsStronglyChoquet (@NonemptyClosed X t) (wijsmanTopology t m),
      IsCompletelyMetrizableSpace X] := by
  tfae_have 1 → 2 := fun h m hm =>
    @IsStronglyAlphaFavorable.isStronglyChoquet _ (wijsmanTopology t m) (h m hm)
  tfae_have 3 → 1 := fun h m hm => by
    have := h
    exact question_3_9 m hm
  tfae_have 2 → 3 := fun h => by
    obtain ⟨m, hm⟩ := exists_compatible_metric (X := X)
    unfold IsCompatibleMetric at hm
    subst hm
    let _ : MetricSpace X := m
    exact completelyMetrizable_of_wijsman_core h
  tfae_finish

/-- **All-compatible-metrics characterization (Question 3.10 / all-metrics counterpart of
G. Beer's Problem 2 / Problem 3.1).** Complete metrizability of a metrizable space is equivalent
to the strong Choquet property of its Wijsman hyperspaces for all compatible metrics. (Beer's
fixed-metric Problem 3.1 cannot use single-metric strong Choquet by Cao's Example 3.8.) -/
theorem beer_problem_2 {X : Type u} [t : TopologicalSpace X] [MetrizableSpace X] :
    IsCompletelyMetrizableSpace X ↔ ∀ m : MetricSpace X, IsCompatibleMetric t m →
      @IsStronglyChoquet (@NonemptyClosed X t) (wijsmanTopology t m) :=
  (question_3_10 (X := X)).out 2 1

/-- Core of Theorem 3, for a fixed compatible metric. -/
theorem baireSpace_of_wijsman_core {X : Type u} [mX : MetricSpace X]
    (h : ∀ m : MetricSpace X, IsCompatibleMetric (metricTopology mX) m →
      @BaireSpace (@NonemptyClosed X (metricTopology mX))
        (wijsmanTopology (metricTopology mX) m)) : BaireSpace X := by
  by_contra hB
  obtain ⟨f, hfo, hfd, hnd⟩ : ∃ f : ℕ → Set X, (∀ n, IsOpen (f n)) ∧ (∀ n, Dense (f n)) ∧
      ¬ Dense (⋂ n, f n) := by
    by_contra hcon
    apply hB
    exact ⟨fun f hfo hfd => by
      by_contra hnd
      exact hcon ⟨f, hfo, hfd, hnd⟩⟩
  obtain ⟨V, hVo, hVne, hV⟩ : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ¬ (V ∩ ⋂ n, f n).Nonempty := by
    by_contra hc
    apply hnd
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hc'
    exact hc ⟨U, hU, hUne, hc'⟩
  have hVdisj : ∀ a ∈ V, ∃ n, a ∉ f n := by
    intro a ha
    by_contra hcon
    push Not at hcon
    exact hV ⟨a, ha, mem_iInter.2 hcon⟩
  have hVK : V ⊆ kernel X := by
    intro x hx W hWo hxW hSC
    exact not_isStronglyChoquetOn_of_meager (hWo.inter hVo) ⟨x, hxW, hx⟩ f hfo hfd
      (fun a ha => hVdisj a ha.2) (hSC.mono inter_subset_left)
  have hZ2 : ∀ z ∈ V, ∀ r > 0, ∃ D : Set X, D ⊆ ball z r ∩ V ∧ D.Infinite ∧
      IsClosedDiscreteSet D := by
    intro z hz r hr
    obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1 hVo z hz
    obtain ⟨D, hD, hDinf, hDcd⟩ := kernel_closedDiscrete z (hVK hz) (min r ρ') (lt_min hr hρ')
    exact ⟨D, fun w hw => ⟨ball_subset_ball (min_le_left _ _) (hD hw).1,
      hb (ball_subset_ball (min_le_right _ _) (hD hw).1)⟩, hDinf, hDcd⟩
  have hrad : ∀ x, ∃ r : ℝ, 0 < r ∧ (x ∈ V → ball x r ⊆ V) := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hVo x hx
      exact ⟨r, hr, fun _ => hb⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose rad0 hrad0 hrad0V using hrad
  obtain ⟨x1, δ, J, q, rad, O, hx1, hδ, hδr, h1, h2, h3, h4, h5, h6, hOW, hbase⟩ :=
    exists_centres V hVne hZ2 rad0 hrad0
  have hWV : ball x1 δ ⊆ V := (ball_subset_ball hδr).trans (hrad0V x1 hx1)
  have hWf : ∀ a ∈ ball x1 δ, ∃ n, a ∉ f n := fun a ha => hVdisj a (hWV ha)
  obtain ⟨j0, hj0, -⟩ := hbase {(x1, ball x1 δ)} (Finset.singleton_nonempty _) (fun p hp => by
    rw [Finset.mem_singleton] at hp
    subst hp
    show IsOpen (ball x1 δ) ∧ x1 ∈ ball x1 δ ∧ ball x1 δ ⊆ ball x1 δ
    exact ⟨isOpen_ball, mem_ball_self hδ, subset_rfl⟩)
  have hj0ne : (O j0).Nonempty := ⟨x1, hj0 _ (Finset.mem_singleton_self _)⟩
  have hB' := not_baireSpace_wijsman' (metricTopology mX) q O h5 _ f hfo hfd hWf j0 hj0ne
    (hOW j0) hbase
  obtain ⟨d, hd, hball⟩ := exists_isolation_metric q rad O h1 h2 h3 h4 h5 h6
  exact hB' d hd hball (h d hd)

/-- **Theorem 3 (Question 4.7).** If the Wijsman hyperspace of a metrizable space is a Baire
space for every compatible metric, then the space is a Baire space. -/
theorem question_4_7 {X : Type u} [t : TopologicalSpace X] [MetrizableSpace X]
    (h : ∀ m : MetricSpace X, IsCompatibleMetric t m →
      @BaireSpace (@NonemptyClosed X t) (wijsmanTopology t m)) : BaireSpace X := by
  obtain ⟨m, hm⟩ := exists_compatible_metric (X := X)
  unfold IsCompatibleMetric at hm
  subst hm
  let _ : MetricSpace X := m
  exact baireSpace_of_wijsman_core h

end Main

end CaoBeerWijsmanTopology
