import Mathlib

/-!
# Hájek–Russo Problem 5.10 (first question): no extension operator for `C([0, ω₁])`

P. Hájek and T. Russo, *Norming Markushevich bases: recent results and open problems*,
arXiv:2402.18442v3, Problem 5.10: *Let `K` be a scattered Valdivia compactum that contains
`[0, ω₁]`. Is there a linear extension operator from `C([0, ω₁])` to `C(K)`?*

We answer the first question negatively in ZFC. Everything lives in the Cantor cube
`Cube = {0,1}^{ω₁}` (`Ω₁ → Bool`, `Ω₁ = [0, ω₁)`).

* `fodor`: Fodor's pressing-down lemma on `ω₁` (stated with Mathlib's `IsClub`/`IsStationary`).
* `ulam_omega1`, `ulam`: `ω₁` (and countably many) pairwise disjoint stationary subsets of the countable limit ordinals.
* `L`: the downward-closed points `1_{[0,α)}`; `iotaHomeomorph : [0, ω₁] ≃ₜ L`.
* `Kk S k = {1_A ∪ 1_F : 1_A ∈ L, F ⊆ Λ_k, |F| ≤ k}` and `K S = ⋃ k, Kk S k`.
* Theorem A: `Tk_norm` (`‖T_k‖ = 2k + 1`), `norm_ge` (every extension operator
  `C(L) → C(K_k)` has norm `≥ 2k + 1`), `optimal_norm`.
* Theorem B: `no_extension` — no bounded linear extension operator `C(L) → C(K)`.
* Theorem C: `isCompact_K`, `scattered`, `valdivia`, `sigma_part`, `pPoint`, `skeleton_*`.
* Theorem D: `qK`, `sK`, `qK_sK`, `isometry_embJ`, `projP_embJ`: a `1`-complemented isometric
  copy of `C([0, ω₁])` inside `C(K)`.
* `hajek_russo_problem_5_10_part1`: the headline statement for a fixed splitting.
-/

namespace HajekRussoValdiviaExtensionOperator

open Set Filter Topology Order
open scoped Cardinal Ordinal Pointwise

universe u

noncomputable section

/-! ## Countable ordinals -/

/-- The countable ordinals `[0, ω₁)`. -/
abbrev Ω₁ : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

theorem isSuccLimit_omega_one : IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1

instance : Nonempty Ω₁ := ⟨⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩⟩

/-- Successor of a countable ordinal. -/
def sc (γ : Ω₁) : Ω₁ := ⟨succ γ.1, isSuccLimit_omega_one.succ_lt γ.2⟩

@[simp] theorem sc_val (γ : Ω₁) : (sc γ).1 = succ γ.1 := rfl

theorem lt_sc (γ : Ω₁) : γ < sc γ := Subtype.coe_lt_coe.1 (lt_succ γ.1)

theorem lt_sc_iff {ξ γ : Ω₁} : ξ < sc γ ↔ ξ ≤ γ := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_le_coe, sc_val, Order.lt_succ_iff]

theorem sc_le_iff {ξ γ : Ω₁} : sc γ ≤ ξ ↔ γ < ξ := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_le_coe, sc_val, Order.succ_le_iff]

theorem sc_mono : Monotone sc := fun _ _ h =>
  Subtype.coe_le_coe.1 (Order.succ_le_succ (Subtype.coe_le_coe.2 h))

instance : NoMaxOrder Ω₁ := ⟨fun a => ⟨sc a, lt_sc a⟩⟩

/-- Countable limit ordinals `Lim(ω₁)` (nonzero, not successors). -/
def Lim : Set Ω₁ := {β | IsSuccLimit β.1}

theorem sc_not_mem_Lim (γ : Ω₁) : sc γ ∉ Lim := not_isSuccLimit_succ γ.1

theorem sc_lt_of_mem_Lim {β ξ : Ω₁} (hβ : β ∈ Lim) (h : ξ < β) : sc ξ < β :=
  Subtype.coe_lt_coe.1 (IsSuccLimit.succ_lt hβ (Subtype.coe_lt_coe.2 h))

theorem countable_Iio (γ : Ω₁) : (Iio γ).Countable := by
  have h1 : (Iio γ.1 : Set Ordinal.{0}).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_omega_iff_card_lt.1 γ.2)
  exact (h1.preimage Subtype.val_injective).mono fun ξ h => h

/-- Every countable set of countable ordinals is bounded below `ω₁`. -/
theorem exists_gt_of_countable {s : Set Ω₁} (hs : s.Countable) : ∃ γ : Ω₁, ∀ ξ ∈ s, ξ < γ := by
  have := hs.to_subtype
  have hM : (⨆ ξ : s, (ξ.1.1 : Ordinal.{0})) < ω₁ := Ordinal.iSup_lt_omega_one fun ξ => ξ.1.2
  refine ⟨sc ⟨_, hM⟩, fun ξ hξ => lt_sc_iff.2 ?_⟩
  exact Subtype.coe_le_coe.1 (le_ciSup (Ordinal.bddAbove_of_small) (⟨ξ, hξ⟩ : s))

theorem not_countable_univ : ¬ (univ : Set Ω₁).Countable := fun h => by
  obtain ⟨γ, hγ⟩ := exists_gt_of_countable h
  exact lt_irrefl γ (hγ γ (mem_univ _))

/-! ## Clubs, stationary sets, Fodor and Ulam -/

theorem cof_ne : Order.cof Ω₁ ≠ ℵ₀ := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, Cardinal.cof_omega_one, Ne, Cardinal.lift_eq_aleph0]
  exact Cardinal.aleph0_lt_aleph_one.ne'

theorem isClub_Lim : IsClub Lim := by
  refine ⟨dirSupClosed_iff_of_linearOrder.2 fun d hd hne a ha => ?_, fun x => ?_⟩
  · by_cases had : a ∈ d
    · exact hd had
    obtain ⟨b, hb⟩ := hne
    have hlt : ∀ ξ : Ω₁, ξ < a → ∃ c ∈ d, ξ < c := fun ξ hξ => by
      by_contra! h
      exact absurd (ha.2 h) (not_le.2 hξ)
    have hbL : IsSuccLimit b.1 := hd hb
    refine ⟨fun hmin => hbL.not_isMin ?_, isSuccPrelimit_of_succ_lt fun o ho => ?_⟩
    · intro c hc
      exact (Subtype.coe_le_coe.2 (ha.1 hb)).trans (hmin (hc.trans (Subtype.coe_le_coe.2 (ha.1 hb))))
    · obtain ⟨c, hcd, hc⟩ := hlt ⟨o, ho.trans a.2⟩ (Subtype.coe_lt_coe.1 ho)
      have hca : c < a := lt_of_le_of_ne (ha.1 hcd) (fun h => had (h ▸ hcd))
      exact (IsSuccLimit.succ_lt (hd hcd) (Subtype.coe_lt_coe.2 hc)).trans
        (Subtype.coe_lt_coe.2 hca)
  · refine ⟨⟨x.1 + ω, ?_⟩, Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0, ?_⟩
    · rw [Set.mem_Iio, Cardinal.lt_omega_iff_card_lt, Ordinal.card_add, Ordinal.card_omega0,
        Cardinal.lt_aleph_one_iff]
      exact Cardinal.add_le_aleph0.2
        ⟨Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_omega_iff_card_lt.1 x.2), le_rfl⟩
    · exact Subtype.coe_le_coe.1 le_self_add

theorem isClub_Ioi (b : Ω₁) : IsClub (Ioi b) := by
  refine ⟨dirSupClosed_iff_of_linearOrder.2 fun d hd hne a ha => ?_,
    fun x => ⟨sc (max x b), lt_sc_iff.2 (le_max_right _ _), (le_max_left _ _).trans (lt_sc _).le⟩⟩
  obtain ⟨c, hc⟩ := hne
  exact lt_of_lt_of_le (hd hc) (ha.1 hc)

theorem stationary_inter_club {S C : Set Ω₁} (hS : IsStationary S) (hC : IsClub C) :
    IsStationary (S ∩ C) := fun t ht => by
  obtain ⟨x, hxS, hxC, hxt⟩ := hS (hC.inter cof_ne ht)
  exact ⟨x, ⟨hxS, hxC⟩, hxt⟩

theorem stationary_exists_gt {S : Set Ω₁} (hS : IsStationary S) (b : Ω₁) : ∃ s ∈ S, b < s := by
  obtain ⟨s, hs, hb⟩ := hS (isClub_Ioi b)
  exact ⟨s, hs, hb⟩

/-- Supremum of a sequence of countable ordinals. -/
def seqSup (u : ℕ → Ω₁) : Ω₁ := ⟨⨆ n, (u n).1, Ordinal.iSup_lt_omega_one fun n => (u n).2⟩

theorem le_seqSup (u : ℕ → Ω₁) (n : ℕ) : u n ≤ seqSup u :=
  Subtype.coe_le_coe.1 (le_ciSup Ordinal.bddAbove_of_small n)

theorem isLUB_seqSup_tail {u : ℕ → Ω₁} (hu : Monotone u) (n : ℕ) :
    IsLUB (range fun m => u (n + m)) (seqSup u) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact le_seqSup u _
  · show (⨆ m, (u m).1) ≤ z.1
    exact ciSup_le fun m => Subtype.coe_le_coe.2 ((hu (Nat.le_add_left m n)).trans (hz ⟨m, rfl⟩))

/-- Diagonal intersection `Δ_η C_η = {β | ∀ η < β, β ∈ C_η}`. -/
def diag (C : Ω₁ → Set Ω₁) : Set Ω₁ := {β | ∀ η < β, β ∈ C η}

theorem isClub_diag {C : Ω₁ → Set Ω₁} (hC : ∀ η, IsClub (C η)) : IsClub (diag C) := by
  refine ⟨dirSupClosed_iff_of_linearOrder.2 fun d hd hne a ha => ?_, fun x => ?_⟩
  · intro η hη
    obtain ⟨b0, hb0d, hb0⟩ : ∃ b ∈ d, η < b := by
      by_contra! h
      exact absurd (ha.2 h) (not_le.2 hη)
    have hsub : {b | b ∈ d ∧ η < b} ⊆ C η := fun b hb => hd hb.1 η hb.2
    have hlub : IsLUB {b | b ∈ d ∧ η < b} a := by
      refine ⟨fun b hb => ha.1 hb.1, fun z hz => ha.2 fun b hb => ?_⟩
      rcases lt_or_ge η b with h | h
      · exact hz ⟨hb, h⟩
      · exact h.trans (hb0.le.trans (hz ⟨hb0d, hb0⟩))
    exact dirSupClosed_iff_of_linearOrder.1 (hC η).dirSupClosed hsub ⟨b0, hb0d, hb0⟩ hlub
  · have hI : ∀ a : Ω₁, ∃ y : Ω₁, (∀ η ≤ a, y ∈ C η) ∧ a < y := fun a => by
      have : Countable (Iic a) :=
        ((countable_Iio (sc a)).mono fun ξ h => lt_sc_iff.2 h).to_subtype
      have hcl : IsClub (⋂ η : Iic a, C η.1) := IsClub.iInter_of_countable cof_ne fun η => hC η.1
      obtain ⟨y, hy, hay⟩ := hcl.isCofinal (sc a)
      exact ⟨y, fun η hη => mem_iInter.1 hy ⟨η, hη⟩, (lt_sc a).trans_le hay⟩
    choose g hg using hI
    let u : ℕ → Ω₁ := fun n => g^[n] x
    have hus : ∀ n, u (n + 1) = g (u n) := fun n => Function.iterate_succ_apply' g n x
    have hu : Monotone u := monotone_nat_of_le_succ fun n => by
      rw [hus]
      exact (hg _).2.le
    refine ⟨seqSup u, ?_, le_seqSup u 0⟩
    intro η hη
    obtain ⟨n, hn⟩ : ∃ n, η < u n := by
      by_contra! h
      have hub : η ∈ upperBounds (range fun m => u (0 + m)) := by
        rintro _ ⟨m, rfl⟩
        exact h _
      exact absurd ((isLUB_seqSup_tail hu 0).2 hub) (not_le.2 hη)
    have hsub : (range fun m => u (n + 1 + m)) ⊆ C η := by
      rintro _ ⟨m, rfl⟩
      show u (n + 1 + m) ∈ C η
      have h1 : u (n + 1 + m) = g (u (n + m)) := by
        rw [show n + 1 + m = (n + m) + 1 by omega, hus]
      rw [h1]
      exact (hg _).1 η (hn.le.trans (hu (Nat.le_add_right n m)))
    exact dirSupClosed_iff_of_linearOrder.1 (hC η).dirSupClosed hsub (range_nonempty _)
      (isLUB_seqSup_tail hu (n + 1))

/-- **Fodor's pressing-down lemma** on `ω₁`. -/
theorem fodor {S : Set Ω₁} (hS : IsStationary S) (f : Ω₁ → Ω₁) (hf : ∀ β ∈ S, f β < β) :
    ∃ η, IsStationary {β | β ∈ S ∧ f β = η} := by
  by_contra h
  push Not at h
  have h' : ∀ η, ∃ t, IsClub t ∧ Disjoint {β | β ∈ S ∧ f β = η} t := fun η =>
    not_isStationary_iff.1 (h η)
  choose C hC hdisj using h'
  obtain ⟨β, hβS, hβD⟩ := hS (isClub_diag hC)
  exact Set.disjoint_left.1 (hdisj (f β)) ⟨hβS, rfl⟩ (hβD (f β) (hf β hβS))

/-- **Ulam's splitting**: `ω₁` pairwise disjoint stationary sets of limit ordinals. -/
theorem ulam_omega1 : ∃ Λ : Ω₁ → Set Ω₁, (∀ α, IsStationary (Λ α)) ∧ (∀ α, Λ α ⊆ Lim) ∧
    Pairwise fun i j => Disjoint (Λ i) (Λ j) := by
  have hinj : ∀ β : Ω₁, ∃ f : Ω₁ → ℕ, InjOn f (Iio β) := fun β =>
    Set.countable_iff_exists_injOn.1 (countable_Iio β)
  choose f hf using hinj
  let A : Ω₁ → ℕ → Set Ω₁ := fun α n => {β | α < β ∧ f β α = n}
  have hA : ∀ α, ∃ n, IsStationary (A α n ∩ Lim) := by
    intro α
    have hst : IsStationary (Ioi α ∩ Lim) :=
      ((isClub_Ioi α).inter cof_ne isClub_Lim).isStationary cof_ne
    refine (isStationary_iUnion_iff_of_countable cof_ne).1 (hst.mono ?_)
    rintro β ⟨hβ, hL⟩
    exact mem_iUnion.2 ⟨f β α, ⟨hβ, rfl⟩, hL⟩
  choose N hN using hA
  obtain ⟨n0, hn0⟩ : ∃ n, ¬ (N ⁻¹' {n}).Countable := by
    by_contra h
    push Not at h
    apply not_countable_univ
    have : (univ : Set Ω₁) = ⋃ n, N ⁻¹' {n} := by
      ext α
      simp
    rw [this]
    exact countable_iUnion h
  have hunb : ∀ γ : Ω₁, Nonempty {x : Ω₁ // x ∈ N ⁻¹' {n0} ∧ γ < x} := by
    intro γ
    by_contra h
    have hsub : N ⁻¹' {n0} ⊆ Iio (sc γ) := fun x hx => by
      by_contra hlt
      exact h ⟨⟨x, hx, lt_of_not_ge fun hle => hlt (lt_sc_iff.2 hle)⟩⟩
    exact hn0 ((countable_Iio (sc γ)).mono hsub)
  have hgt : ∀ (α : Ω₁) (ih : ∀ β < α, Ω₁), Nonempty {γ : Ω₁ // ∀ β (h : β < α), ih β h < γ} := by
    intro α ih
    have : Countable (Iio α) := (countable_Iio α).to_subtype
    obtain ⟨γ, hγ⟩ := exists_gt_of_countable (Set.countable_range fun β : Iio α => ih β.1 β.2)
    exact ⟨⟨γ, fun β h => hγ _ ⟨⟨β, h⟩, rfl⟩⟩⟩
  let g : Ω₁ → Ω₁ := WellFoundedLT.fix fun α ih => (hunb (hgt α ih).some.1).some.1
  have hg_mem : ∀ α : Ω₁, N (g α) = n0 := fun α => by
    change N (WellFoundedLT.fix (fun α ih => (hunb (hgt α ih).some.1).some.1) α) = n0
    rw [WellFoundedLT.fix_eq]
    exact (hunb _).some.2.1
  have hg_mono : StrictMono g := fun β α hβα => by
    change g β < WellFoundedLT.fix (fun α ih => (hunb (hgt α ih).some.1).some.1) α
    rw [WellFoundedLT.fix_eq]
    exact ((hgt α _).some.2 β hβα).trans (hunb _).some.2.2
  refine ⟨fun α => A (g α) n0 ∩ Lim, fun α => ?_, fun _ => inter_subset_right,
    fun i j hij => ?_⟩
  · have h2 := hN (g α)
    rw [hg_mem α] at h2
    exact h2
  · refine Set.disjoint_left.2 fun β hi hj => hij ?_
    have := hf β hi.1.1 hj.1.1 (hi.1.2.trans hj.1.2.symm)
    exact hg_mono.injective this

/-- Countably many pairwise disjoint stationary sets of limit ordinals (corollary of `ulam_omega1`). -/
theorem ulam : ∃ Λ : ℕ → Set Ω₁, (∀ k, IsStationary (Λ k)) ∧ (∀ k, Λ k ⊆ Lim) ∧
    Pairwise fun i j => Disjoint (Λ i) (Λ j) := by
  obtain ⟨Λ, hst, hlim, hdisj⟩ := ulam_omega1
  let emb : ℕ ↪ Ω₁ :=
    ⟨fun k => ⟨(k : Ordinal.{0}), (Ordinal.natCast_lt_omega0 k).trans Ordinal.omega0_lt_omega_one⟩,
      fun i j h => Nat.cast_injective (congrArg Subtype.val h)⟩
  exact ⟨fun k => Λ (emb k), fun k => hst (emb k), fun k => hlim (emb k),
    fun _ _ h => hdisj (emb.injective.ne h)⟩

/-- A splitting as in `ulam`. -/
structure Splitting where
  /-- The pieces `Λ k`. -/
  Λ : ℕ → Set Ω₁
  stationary : ∀ k, IsStationary (Λ k)
  sub_lim : ∀ k, Λ k ⊆ Lim
  disj : Pairwise fun i j => Disjoint (Λ i) (Λ j)

theorem nonempty_splitting : Nonempty Splitting := by
  obtain ⟨Λ, h1, h2, h3⟩ := ulam
  exact ⟨⟨Λ, h1, h2, h3⟩⟩

/-- A fixed Ulam splitting. -/
def Λs : Splitting := nonempty_splitting.some

theorem Splitting.eq_of_mem (S : Splitting) {ξ : Ω₁} {i j : ℕ} (hi : ξ ∈ S.Λ i)
    (hj : ξ ∈ S.Λ j) : i = j := by
  by_contra h
  exact Set.disjoint_left.1 (S.disj h) hi hj

/-! ## The spaces `L`, `K_k`, `K` -/

/-- The Cantor cube `{0,1}^{ω₁}`. -/
abbrev Cube : Type 1 := Ω₁ → Bool

/-- `seg o = 1_{[0, o)}`. -/
def seg (o : Ordinal.{0}) : Cube := fun γ => decide (γ.1 < o)

@[simp] theorem seg_apply (o : Ordinal.{0}) (γ : Ω₁) : seg o γ = decide (γ.1 < o) := rfl

/-- The copy `L = {1_{[0,α)} : α ≤ ω₁}` of `[0, ω₁]`: downward-closed points of the cube. -/
def L : Set Cube := {x | ∀ ⦃γ δ : Ω₁⦄, γ ≤ δ → x δ = true → x γ = true}

theorem seg_mem (o : Ordinal.{0}) : seg o ∈ L := fun γ δ h hδ => by
  simp only [seg_apply, decide_eq_true_eq] at hδ ⊢
  exact lt_of_le_of_lt (Subtype.coe_le_coe.2 h) hδ

/-- `seg o` as a point of `L`. -/
def segL (o : Ordinal.{0}) : L := ⟨seg o, seg_mem o⟩

/-- `join a F = a ∨ 1_F`. -/
def join (a : Cube) (F : Finset Ω₁) : Cube := fun γ => a γ || decide (γ ∈ F)

/-- `pt o l = 1_{[0,o)} ∨ 1_l`. -/
def pt (o : Ordinal.{0}) (l : List Ω₁) : Cube := join (seg o) l.toFinset

theorem pt_apply (o : Ordinal.{0}) (l : List Ω₁) (ξ : Ω₁) :
    pt o l ξ = true ↔ ξ.1 < o ∨ ξ ∈ l := by
  simp [pt, join]

variable (S : Splitting)

/-- `K_k = {1_{A ∪ F} : 1_A ∈ L, F ⊆ Λ_k, |F| ≤ k}`. -/
def Kk (k : ℕ) : Set Cube :=
  {x | ∃ a ∈ L, ∃ F : Finset Ω₁, (↑F : Set Ω₁) ⊆ S.Λ k ∧ F.card ≤ k ∧ x = join a F}

/-- `K = ⋃_k K_k`. -/
def K : Set Cube := ⋃ k, Kk S k

theorem Kk_subset_K (k : ℕ) : Kk S k ⊆ K S := subset_iUnion (Kk S) k

theorem L_subset_Kk (k : ℕ) : L ⊆ Kk S k := fun x hx =>
  ⟨x, hx, ∅, by simp, by simp, by funext γ; simp [join]⟩

theorem L_subset_K : L ⊆ K S := (L_subset_Kk S 0).trans (Kk_subset_K S 0)

theorem pt_mem {k : ℕ} {l : List Ω₁} (hl : ∀ γ ∈ l, γ ∈ S.Λ k) (hlen : l.length ≤ k)
    (o : Ordinal.{0}) : pt o l ∈ Kk S k :=
  ⟨seg o, seg_mem o, l.toFinset, fun γ hγ => hl γ (List.mem_toFinset.1 hγ),
    (List.toFinset_card_le l).trans hlen, rfl⟩

theorem true_of_le_sc {x : Cube} (hx : x ∈ K S) {γ ξ : Ω₁} (h : x (sc γ) = true)
    (hξ : ξ ≤ sc γ) : x ξ = true := by
  obtain ⟨k, a, ha, F, hF, -, rfl⟩ := mem_iUnion.1 hx
  have hnot : sc γ ∉ F := fun hm => sc_not_mem_Lim γ (S.sub_lim k (hF (Finset.mem_coe.2 hm)))
  have ha' : a (sc γ) = true := by simpa [join, hnot] using h
  simp [join, ha hξ ha']

/-! ### Decoding a point: first zero and finite part -/

/-- The first zero coordinate of `x` (or `ω₁`). -/
def fz (x : Cube) : Ordinal.{0} := sInf (insert ω₁ (Subtype.val '' {γ : Ω₁ | x γ = false}))

theorem fz_le (x : Cube) : fz x ≤ ω₁ := csInf_le' (mem_insert _ _)

theorem fz_le_of_false {x : Cube} {γ : Ω₁} (h : x γ = false) : fz x ≤ γ.1 :=
  csInf_le' (mem_insert_of_mem _ ⟨γ, h, rfl⟩)

theorem true_of_lt_fz {x : Cube} {γ : Ω₁} (h : γ.1 < fz x) : x γ = true := by
  by_contra h'
  exact absurd (fz_le_of_false (Bool.eq_false_iff.2 h')) (not_le.2 h)

theorem false_at_fz {x : Cube} (h : fz x < ω₁) : x ⟨fz x, h⟩ = false := by
  have hm := csInf_mem (s := insert ω₁ (Subtype.val '' {γ : Ω₁ | x γ = false}))
    (insert_nonempty _ _)
  rcases hm with hm | ⟨γ, hγ, hγe⟩
  · exact absurd hm h.ne
  · have : γ = ⟨fz x, h⟩ := Subtype.ext hγe
    rw [← this]
    exact hγ

theorem lt_fz_of_mem_L {x : Cube} (hx : x ∈ L) {γ : Ω₁} (h : x γ = true) : γ.1 < fz x := by
  by_contra h'
  push Not at h'
  have hfz : fz x < ω₁ := lt_of_le_of_lt h' γ.2
  have := hx (show (⟨fz x, hfz⟩ : Ω₁) ≤ γ from Subtype.coe_le_coe.1 h') h
  rw [false_at_fz hfz] at this
  exact absurd this (by decide)

theorem seg_fz_of_mem_L {x : Cube} (hx : x ∈ L) : seg (fz x) = x := by
  funext γ
  apply Bool.eq_iff_iff.2
  rw [seg_apply, decide_eq_true_eq]
  exact ⟨true_of_lt_fz, lt_fz_of_mem_L hx⟩

theorem fz_seg {o : Ordinal.{0}} (ho : o ≤ ω₁) : fz (seg o) = o := by
  apply le_antisymm
  · rcases ho.lt_or_eq with h | h
    · exact fz_le_of_false (γ := ⟨o, h⟩) (by simp)
    · rw [h]
      exact fz_le _
  · by_contra h
    push Not at h
    have hfz : fz (seg o) < ω₁ := h.trans_le ho
    have := false_at_fz hfz
    simp [h] at this

/-- The finite part `F(x) = {γ ≥ α(x) : x γ = 1}`. -/
def fpart (x : Cube) : Set Ω₁ := {γ | x γ = true ∧ fz x ≤ γ.1}

theorem apply_eq_true_iff (x : Cube) (γ : Ω₁) : x γ = true ↔ γ.1 < fz x ∨ γ ∈ fpart x := by
  constructor
  · intro h
    by_cases hγ : γ.1 < fz x
    · exact Or.inl hγ
    · exact Or.inr ⟨h, not_lt.1 hγ⟩
  · rintro (h | h)
    exacts [true_of_lt_fz h, h.1]

theorem eq_of_fz_fpart {x y : Cube} (h1 : fz x = fz y) (h2 : fpart x = fpart y) : x = y := by
  funext γ
  apply Bool.eq_iff_iff.2
  rw [apply_eq_true_iff, apply_eq_true_iff, h1, h2]

theorem fpart_eq_empty_of_mem_L {x : Cube} (hx : x ∈ L) : fpart x = ∅ := by
  ext γ
  simp only [fpart, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  exact lt_fz_of_mem_L hx

theorem fpart_join_subset {a : Cube} (ha : a ∈ L) (F : Finset Ω₁) :
    fpart (join a F) ⊆ ↑F := by
  intro γ hγ
  obtain ⟨hγ, hfz⟩ := hγ
  by_contra hF
  have hF' : γ ∉ F := fun h => hF (Finset.mem_coe.2 h)
  have haγ : a γ = true := by simpa [join, hF'] using hγ
  have hlt : γ.1 < fz (join a F) := by
    by_contra h'
    push Not at h'
    have hfz' : fz (join a F) < ω₁ := lt_of_le_of_lt h' γ.2
    have h1 := false_at_fz hfz'
    have h2 : a ⟨fz (join a F), hfz'⟩ = true := ha (Subtype.coe_le_coe.1 h') haγ
    simp [join, h2] at h1
  exact absurd hfz (not_le.2 hlt)

theorem fpart_spec {x : Cube} {k : ℕ} (hx : x ∈ Kk S k) :
    ∃ F : Finset Ω₁, ↑F ⊆ S.Λ k ∧ F.card ≤ k ∧ fpart x ⊆ ↑F := by
  obtain ⟨a, ha, F, hF, hcard, rfl⟩ := hx
  exact ⟨F, hF, hcard, fpart_join_subset ha F⟩

theorem fpart_finite {x : Cube} {k : ℕ} (hx : x ∈ Kk S k) : (fpart x).Finite := by
  obtain ⟨F, -, -, h⟩ := fpart_spec S hx
  exact F.finite_toSet.subset h

theorem fpart_card_le {x : Cube} {k : ℕ} (hx : x ∈ Kk S k) :
    (fpart_finite S hx).toFinset.card ≤ k := by
  obtain ⟨F, -, hc, h⟩ := fpart_spec S hx
  exact (Finset.card_le_card ((fpart_finite S hx).toFinset_subset.2 h)).trans hc

/-- Canonical form of the points of `K_k` (Lemma 2): `x = 1_{[0,α) ∪ F}` with `F ⊆ Λ_k`,
`|F| ≤ k` and `F ⊆ (α, ω₁)`. -/
theorem mem_Kk_iff_canonical {x : Cube} {k : ℕ} :
    x ∈ Kk S k ↔ ∃ o ≤ ω₁, ∃ F : Finset Ω₁, ↑F ⊆ S.Λ k ∧ F.card ≤ k ∧
      (∀ β ∈ F, o < β.1) ∧ x = join (seg o) F := by
  constructor
  · intro hx
    obtain ⟨F, hF, -, hsub⟩ := fpart_spec S hx
    refine ⟨fz x, fz_le x, (fpart_finite S hx).toFinset,
      fun γ hγ => hF (hsub ((fpart_finite S hx).mem_toFinset.1 hγ)), fpart_card_le S hx,
      fun β hβ => ?_, ?_⟩
    · obtain ⟨hβx, hβle⟩ := (fpart_finite S hx).mem_toFinset.1 hβ
      rcases hβle.lt_or_eq with h | h
      · exact h
      · have hfz : fz x < ω₁ := h ▸ β.2
        have := false_at_fz hfz
        have e1 : (⟨fz x, hfz⟩ : Ω₁) = β := Subtype.ext h
        rw [e1, hβx] at this
        exact absurd this (by decide)
    · funext γ
      apply Bool.eq_iff_iff.2
      rw [apply_eq_true_iff]
      simp [join, Set.Finite.mem_toFinset]
  · rintro ⟨o, -, F, hF, hc, -, rfl⟩
    exact ⟨seg o, seg_mem o, F, hF, hc, rfl⟩

/-! ### Compactness (Theorem C(1)) -/

/-- Indicator of a finite set. -/
def ind (F : Finset Ω₁) : Cube := fun γ => decide (γ ∈ F)

/-- Coordinatewise `or`. -/
def sup2 (p : Cube × Cube) : Cube := fun γ => p.1 γ || p.2 γ

theorem continuous_bool2 {X : Type*} [TopologicalSpace X] (f : Bool → Bool → Bool)
    {g h : X → Bool} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => f (g x) (h x) :=
  (continuous_of_discreteTopology (f := fun q : Bool × Bool => f q.1 q.2)).comp (hg.prodMk hh)

theorem continuous_sup2 : Continuous sup2 :=
  continuous_pi fun γ => continuous_bool2 (· || ·) ((continuous_apply γ).comp continuous_fst)
    ((continuous_apply γ).comp continuous_snd)

/-- `P_k = {1_F : F ⊆ Λ_k, |F| ≤ k}`, written as a closed condition. -/
def Pk (k : ℕ) : Set Cube :=
  {z | (∀ ξ, z ξ = true → ξ ∈ S.Λ k) ∧ ∀ G : Finset Ω₁, G.card = k + 1 → ∃ ξ ∈ G, z ξ = false}

theorem mem_Pk_iff {z : Cube} {k : ℕ} :
    z ∈ Pk S k ↔ ∃ F : Finset Ω₁, ↑F ⊆ S.Λ k ∧ F.card ≤ k ∧ z = ind F := by
  constructor
  · rintro ⟨h1, h2⟩
    have hfin : {ξ | z ξ = true}.Finite := by
      by_contra hinf
      obtain ⟨G, hG, hGc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      obtain ⟨ξ, hξ, hz⟩ := h2 G hGc
      have := hG (Finset.mem_coe.2 hξ)
      simp only [mem_ofPred_eq] at this
      rw [this] at hz
      exact absurd hz (by decide)
    refine ⟨hfin.toFinset, fun ξ hξ => h1 ξ (hfin.mem_toFinset.1 hξ), ?_, ?_⟩
    · by_contra hc
      push Not at hc
      obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ hfin.toFinset.card by omega)
      obtain ⟨ξ, hξ, hz⟩ := h2 G hGc
      have := hfin.mem_toFinset.1 (hG hξ)
      simp only [mem_ofPred_eq] at this
      rw [this] at hz
      exact absurd hz (by decide)
    · funext ξ
      apply Bool.eq_iff_iff.2
      simp [ind, Set.Finite.mem_toFinset]
  · rintro ⟨F, hF, hc, rfl⟩
    refine ⟨fun ξ hξ => hF (by simpa [ind] using hξ), fun G hG => ?_⟩
    obtain ⟨ξ, hξG, hξF⟩ := Finset.exists_mem_notMem_of_card_lt_card (show F.card < G.card by omega)
    exact ⟨ξ, hξG, by simp [ind, hξF]⟩

theorem Kk_eq_image (k : ℕ) : Kk S k = sup2 '' (L ×ˢ Pk S k) := by
  ext x
  constructor
  · rintro ⟨a, ha, F, hF, hc, rfl⟩
    exact ⟨(a, ind F), ⟨ha, (mem_Pk_iff S).2 ⟨F, hF, hc, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
    obtain ⟨F, hF, hc, rfl⟩ := (mem_Pk_iff S).1 hz
    exact ⟨a, ha, F, hF, hc, rfl⟩

theorem isClosed_coord2 (p : Bool → Bool → Prop) (γ δ : Ω₁) :
    IsClosed {x : Cube | p (x γ) (x δ)} := by
  show IsClosed ((fun x : Cube => (x γ, x δ)) ⁻¹' {q : Bool × Bool | p q.1 q.2})
  exact (isClosed_discrete _).preimage ((continuous_apply γ).prodMk (continuous_apply δ))

theorem isClosed_coord (p : Bool → Prop) (γ : Ω₁) : IsClosed {x : Cube | p (x γ)} := by
  show IsClosed ((fun x : Cube => x γ) ⁻¹' {b : Bool | p b})
  exact (isClosed_discrete _).preimage (continuous_apply γ)

theorem isClosed_L : IsClosed L := by
  have : L = ⋂ γ : Ω₁, ⋂ δ : Ω₁, ⋂ (_ : γ ≤ δ), {x : Cube | x δ = true → x γ = true} := by
    ext x
    simp [L]
  rw [this]
  exact isClosed_iInter fun γ => isClosed_iInter fun δ => isClosed_iInter fun _ =>
    isClosed_coord2 (fun b c => c = true → b = true) γ δ

theorem isClosed_exists_false (G : Finset Ω₁) : IsClosed {z : Cube | ∃ ξ ∈ G, z ξ = false} := by
  have : {z : Cube | ∃ ξ ∈ G, z ξ = false} = ⋃ ξ ∈ G, {z : Cube | z ξ = false} := by
    ext
    simp
  rw [this]
  exact isClosed_biUnion_finset fun ξ _ => isClosed_coord (fun b => b = false) ξ

theorem isClosed_Pk (k : ℕ) : IsClosed (Pk S k) := by
  have h1 : IsClosed {z : Cube | ∀ ξ, z ξ = true → ξ ∈ S.Λ k} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_coord (fun b => b = true → ξ ∈ S.Λ k) ξ
  have h2 : IsClosed {z : Cube | ∀ G : Finset Ω₁, G.card = k + 1 → ∃ ξ ∈ G, z ξ = false} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun G => isClosed_iInter fun _ => isClosed_exists_false G
  exact h1.inter h2

theorem isCompact_Kk (k : ℕ) : IsCompact (Kk S k) := by
  rw [Kk_eq_image]
  exact (isClosed_L.isCompact.prod (isClosed_Pk S k).isCompact).image continuous_sup2

/-- `P = ⋃_k P_k`, written as a closed condition. -/
def Pall : Set Cube :=
  {z | (∀ ξ, z ξ = true → ∃ i, ξ ∈ S.Λ i) ∧
    (∀ ξ ξ' : Ω₁, ∀ i j : ℕ, i ≠ j → ξ ∈ S.Λ i → ξ' ∈ S.Λ j → z ξ = true → z ξ' = false) ∧
    ∀ (i : ℕ) (G : Finset Ω₁), ↑G ⊆ S.Λ i → G.card = i + 1 → ∃ ξ ∈ G, z ξ = false}

theorem isClosed_Pall : IsClosed (Pall S) := by
  have h1 : IsClosed {z : Cube | ∀ ξ, z ξ = true → ∃ i, ξ ∈ S.Λ i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_coord (fun b => b = true → ∃ i, ξ ∈ S.Λ i) ξ
  have h2 : IsClosed {z : Cube | ∀ ξ ξ' : Ω₁, ∀ i j : ℕ, i ≠ j → ξ ∈ S.Λ i → ξ' ∈ S.Λ j →
      z ξ = true → z ξ' = false} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_iInter fun ξ' => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_coord2 (fun b c => b = true → c = false) ξ ξ'
  have h3 : IsClosed {z : Cube | ∀ (i : ℕ) (G : Finset Ω₁), ↑G ⊆ S.Λ i → G.card = i + 1 →
      ∃ ξ ∈ G, z ξ = false} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun G => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_exists_false G
  exact h1.inter (h2.inter h3)

theorem Pall_eq : Pall S = ⋃ k, Pk S k := by
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : ∃ ξ, z ξ = true
    · obtain ⟨ξ0, hξ0⟩ := h
      obtain ⟨i, hi⟩ := h1 ξ0 hξ0
      have hall : ∀ ξ, z ξ = true → ξ ∈ S.Λ i := by
        intro ξ hξ
        obtain ⟨j, hj⟩ := h1 ξ hξ
        by_cases hji : j = i
        · exact hji ▸ hj
        · have := h2 ξ ξ0 j i hji hj hi hξ
          rw [hξ0] at this
          exact absurd this (by decide)
      refine mem_iUnion.2 ⟨i, hall, fun G hG => ?_⟩
      by_cases hGs : ↑G ⊆ S.Λ i
      · exact h3 i G hGs hG
      · obtain ⟨ξ, hξG, hξ⟩ := Set.not_subset.1 hGs
        refine ⟨ξ, hξG, Bool.eq_false_iff.2 fun h => hξ (hall ξ h)⟩
    · push Not at h
      refine mem_iUnion.2 ⟨0, fun ξ hξ => absurd hξ (h ξ), fun G hG => ?_⟩
      obtain ⟨ξ, hξ⟩ := Finset.card_pos.1 (by omega : 0 < G.card)
      exact ⟨ξ, hξ, Bool.eq_false_iff.2 (h ξ)⟩
  · intro hz
    obtain ⟨k, hk1, hk2⟩ := mem_iUnion.1 hz
    refine ⟨fun ξ hξ => ⟨k, hk1 ξ hξ⟩, fun ξ ξ' i j hij hi hj hξ => ?_, fun i G hG hGc => ?_⟩
    · apply Bool.eq_false_iff.2
      intro hξ'
      have e1 := S.eq_of_mem hi (hk1 ξ hξ)
      have e2 := S.eq_of_mem hj (hk1 ξ' hξ')
      exact hij (e1.trans e2.symm)
    · by_cases hik : i = k
      · subst hik
        exact hk2 G hGc
      · obtain ⟨ξ, hξ⟩ := Finset.card_pos.1 (by omega : 0 < G.card)
        refine ⟨ξ, hξ, Bool.eq_false_iff.2 fun h => hik ?_⟩
        exact S.eq_of_mem (hG (Finset.mem_coe.2 hξ)) (hk1 ξ h)

theorem K_eq_image : K S = sup2 '' (L ×ˢ Pall S) := by
  unfold K
  rw [Pall_eq, prod_iUnion, image_iUnion]
  exact iUnion_congr fun k => Kk_eq_image S k

/-- Theorem C(1): `K` is compact. -/
theorem isCompact_K : IsCompact (K S) := by
  rw [K_eq_image]
  exact (isClosed_L.isCompact.prod (isClosed_Pall S).isCompact).image continuous_sup2

instance instCompactL : CompactSpace L := isCompact_iff_compactSpace.1 isClosed_L.isCompact

instance instCompactKk (k : ℕ) : CompactSpace (Kk S k) :=
  isCompact_iff_compactSpace.1 (isCompact_Kk S k)

instance instCompactK : CompactSpace (K S) := isCompact_iff_compactSpace.1 (isCompact_K S)

/-! ## `L ≅ [0, ω₁]` (Lemma 2) -/

/-- The compact ordinal interval `[0, ω₁]`. -/
abbrev I1 : Type 1 := Set.Iic (ω₁ : Ordinal.{0})

instance : CompactSpace I1 :=
  isCompact_iff_compactSpace.1 (by rw [← Set.Icc_bot]; exact isCompact_Icc)

/-- `ι(α) = 1_{[0, α)}`. -/
def iota (β : I1) : L := segL β.1

theorem continuous_iota : Continuous iota := by
  refine Continuous.subtype_mk (continuous_pi fun γ => continuous_discrete_rng.2 fun b => ?_) _
  cases b
  · have : (fun β : I1 => seg β.1 γ) ⁻¹' {false} = Subtype.val ⁻¹' Iio (succ γ.1) := by
      ext β
      simp
    rw [this]
    exact isOpen_Iio.preimage continuous_subtype_val
  · have : (fun β : I1 => seg β.1 γ) ⁻¹' {true} = Subtype.val ⁻¹' Ioi γ.1 := by
      ext β
      simp
    rw [this]
    exact isOpen_Ioi.preimage continuous_subtype_val

theorem iota_bijective : Function.Bijective iota := by
  constructor
  · intro β1 β2 h
    have := congrArg (fun y : L => fz y.1) h
    simp only [iota, segL, fz_seg β1.2, fz_seg β2.2] at this
    exact Subtype.ext this
  · intro x
    exact ⟨⟨fz x.1, fz_le _⟩, Subtype.ext (seg_fz_of_mem_L x.2)⟩

/-- Lemma 2(1): `L` is homeomorphic to `[0, ω₁]`. -/
def iotaHomeomorph : I1 ≃ₜ L :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective iota iota_bijective) continuous_iota

theorem iotaHomeomorph_apply (β : I1) : iotaHomeomorph β = iota β := rfl

/-! ## Theorem A: the operator `T_k` -/

/-- `b ↦ 1` or `0`. -/
def bR (b : Bool) : ℝ := if b = true then 1 else 0

theorem bR_nonneg (b : Bool) : 0 ≤ bR b := by cases b <;> simp [bR]

theorem bR_le_one (b : Bool) : bR b ≤ 1 := by cases b <;> simp [bR]

theorem bR_anti {y : Cube} (hy : y ∈ L) {a b : Ω₁} (h : a ≤ b) : bR (y b) ≤ bR (y a) := by
  cases hb : y b
  · simpa [bR] using bR_nonneg (y a)
  · simp [bR, hy h hb]

theorem continuous_bR_coord {X : Type*} [TopologicalSpace X] {f : X → Cube} (hf : Continuous f)
    (γ : Ω₁) : Continuous fun x => bR (f x γ) :=
  (continuous_of_discreteTopology (f := bR)).comp ((continuous_apply γ).comp hf)

/-- The coordinate function `e_γ = 1_{(γ, ω₁]}` on `L`. -/
def e (γ : Ω₁) : C(L, ℝ) := ⟨fun y => bR (y.1 γ), continuous_bR_coord continuous_subtype_val γ⟩

@[simp] theorem e_apply (γ : Ω₁) (y : L) : e γ y = bR (y.1 γ) := rfl

theorem e_segL (γ : Ω₁) (o : Ordinal.{0}) : e γ (segL o) = bR (decide (γ.1 < o)) := rfl

/-- The formula `(T_k f)(1_{[0,α) ∪ F}) = f(α) + Σ_{β ∈ F} (f(β + 1) - f(β))`. -/
def Phi (k : ℕ) (f : C(L, ℝ)) (x : Kk S k) : ℝ :=
  f (segL (fz x.1)) +
    ∑ β ∈ (fpart_finite S x.2).toFinset, (f (segL (succ β.1)) - f (segL β.1))

theorem Phi_add {k : ℕ} (f g : C(L, ℝ)) (x : Kk S k) :
    Phi S k (f + g) x = Phi S k f x + Phi S k g x := by
  have h : ∀ β : Ω₁, (f + g) (segL (succ β.1)) - (f + g) (segL β.1) =
      (f (segL (succ β.1)) - f (segL β.1)) + (g (segL (succ β.1)) - g (segL β.1)) := fun β => by
    simp only [ContinuousMap.add_apply]
    ring
  simp only [Phi, h, Finset.sum_add_distrib]
  simp only [ContinuousMap.add_apply]
  ring

theorem Phi_sub {k : ℕ} (f g : C(L, ℝ)) (x : Kk S k) :
    Phi S k (f - g) x = Phi S k f x - Phi S k g x := by
  have h : ∀ β : Ω₁, (f - g) (segL (succ β.1)) - (f - g) (segL β.1) =
      (f (segL (succ β.1)) - f (segL β.1)) - (g (segL (succ β.1)) - g (segL β.1)) := fun β => by
    simp only [ContinuousMap.sub_apply]
    ring
  simp only [Phi, h, Finset.sum_sub_distrib]
  simp only [ContinuousMap.sub_apply]
  ring

theorem Phi_smul {k : ℕ} (c : ℝ) (f : C(L, ℝ)) (x : Kk S k) :
    Phi S k (c • f) x = c * Phi S k f x := by
  have h : ∀ β : Ω₁, (c • f) (segL (succ β.1)) - (c • f) (segL β.1) =
      c * (f (segL (succ β.1)) - f (segL β.1)) := fun β => by
    simp only [ContinuousMap.smul_apply, _root_.smul_eq_mul]
    ring
  simp only [Phi, h, ← Finset.mul_sum]
  simp only [ContinuousMap.smul_apply, _root_.smul_eq_mul]
  ring

theorem Phi_zero {k : ℕ} (x : Kk S k) : Phi S k 0 x = 0 := by
  simp [Phi]

theorem Phi_one {k : ℕ} (x : Kk S k) : Phi S k 1 x = 1 := by
  simp [Phi]

theorem term_e (γ β : Ω₁) :
    bR (decide (γ.1 < succ β.1)) - bR (decide (γ.1 < β.1)) = if β = γ then 1 else 0 := by
  rcases lt_trichotomy γ β with h | rfl | h
  · have h1 : γ.1 < β.1 := h
    rw [decide_eq_true h1, decide_eq_true (h1.trans (lt_succ _)), if_neg h.ne']
    norm_num [bR]
  · rw [decide_eq_true (lt_succ γ.1), decide_eq_false (lt_irrefl γ.1), if_pos rfl]
    norm_num [bR]
  · have h1 : ¬ γ.1 < β.1 := not_lt.2 (le_of_lt (Subtype.coe_lt_coe.2 h))
    have h2 : ¬ γ.1 < succ β.1 := by
      rw [Order.lt_succ_iff]
      exact not_le.2 (Subtype.coe_lt_coe.2 h)
    rw [decide_eq_false h1, decide_eq_false h2, if_neg h.ne]
    norm_num [bR]

theorem Phi_e {k : ℕ} (γ : Ω₁) (x : Kk S k) : Phi S k (e γ) x = bR (x.1 γ) := by
  simp only [Phi, e_segL, term_e]
  rw [Finset.sum_ite_eq']
  by_cases h2 : γ ∈ fpart x.1
  · rw [if_pos ((fpart_finite S x.2).mem_toFinset.2 h2)]
    have h1 : ¬ γ.1 < fz x.1 := not_lt.2 h2.2
    rw [decide_eq_false h1, h2.1]
    norm_num [bR]
  · rw [if_neg (fun h => h2 ((fpart_finite S x.2).mem_toFinset.1 h))]
    by_cases h1 : γ.1 < fz x.1
    · rw [decide_eq_true h1, true_of_lt_fz h1]
      norm_num
    · have h3 : x.1 γ = false := by
        rw [Bool.eq_false_iff]
        intro h
        rcases (apply_eq_true_iff _ _).1 h with h | h
        · exact h1 h
        · exact h2 h
      rw [decide_eq_false h1, h3]
      norm_num

theorem abs_Phi_le {k : ℕ} (f : C(L, ℝ)) (x : Kk S k) :
    |Phi S k f x| ≤ (2 * k + 1) * ‖f‖ := by
  have h0 : ∀ y : L, |f y| ≤ ‖f‖ := fun y => by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
  have hn : ((fpart_finite S x.2).toFinset.card : ℝ) ≤ k := by exact_mod_cast fpart_card_le S x.2
  have hterm : ∀ β : Ω₁, |f (segL (succ β.1)) - f (segL β.1)| ≤ 2 * ‖f‖ := fun β => by
    have ha := abs_le.1 (h0 (segL (succ β.1)))
    have hb := abs_le.1 (h0 (segL β.1))
    exact abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hsum : |∑ β ∈ (fpart_finite S x.2).toFinset, (f (segL (succ β.1)) - f (segL β.1))| ≤
      (fpart_finite S x.2).toFinset.card * (2 * ‖f‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun β _ => hterm β).trans ?_
    rw [Finset.sum_const, _root_.nsmul_eq_mul]
  have hf := norm_nonneg f
  have hα := h0 (segL (fz x.1))
  unfold Phi
  set s := ∑ β ∈ (fpart_finite S x.2).toFinset, (f (segL (succ β.1)) - f (segL β.1))
  have habs : |f (segL (fz x.1)) + s| ≤ |f (segL (fz x.1))| + |s| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (f (segL (fz x.1))), le_abs_self (f (segL (fz x.1))),
      neg_abs_le s, le_abs_self s]
  nlinarith

/-- The generators `1` and `e_γ` of `C(L)`. -/
def gens : Set C(L, ℝ) := insert 1 (range e)

theorem e_mul_e (γ δ : Ω₁) : e γ * e δ = e (max γ δ) := by
  ext y
  simp only [ContinuousMap.mul_apply, e_apply]
  have hy := y.2
  rcases le_total γ δ with h | h
  · rw [max_eq_right h]
    cases hδ : y.1 δ
    · simp [bR]
    · simp [bR, hy h hδ]
  · rw [max_eq_left h]
    cases hγ : y.1 γ
    · simp [bR]
    · simp [bR, hy h hγ]

theorem gens_mul : gens * gens ⊆ gens := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  rcases hf with rfl | ⟨γ, rfl⟩ <;> rcases hg with rfl | ⟨δ, rfl⟩
  · simp [gens]
  · simp [gens]
  · simp [gens]
  · exact mem_insert_of_mem _ ⟨max γ δ, (e_mul_e γ δ).symm⟩

/-- The subalgebra spanned by `gens`. -/
def algA : Subalgebra ℝ C(L, ℝ) :=
  (Submodule.span ℝ gens).toSubalgebra (Submodule.subset_span (mem_insert _ _))
    fun f g hf hg => by
      have := Submodule.mul_mem_mul hf hg
      rw [Submodule.span_mul_span] at this
      exact Submodule.span_mono gens_mul this

theorem algA_sep : algA.SeparatesPoints := by
  intro x y hxy
  obtain ⟨γ, hγ⟩ : ∃ γ, x.1 γ ≠ y.1 γ := by
    by_contra h
    push Not at h
    exact hxy (Subtype.ext (funext h))
  refine ⟨_, ⟨e γ, Submodule.subset_span (mem_insert_of_mem _ ⟨γ, rfl⟩), rfl⟩, ?_⟩
  show bR (x.1 γ) ≠ bR (y.1 γ)
  intro h
  apply hγ
  cases hx : x.1 γ <;> cases hy : y.1 γ <;> simp_all [bR]

theorem continuous_Phi {k : ℕ} (f : C(L, ℝ)) : Continuous (Phi S k f) := by
  have hspan : (Submodule.span ℝ gens : Set C(L, ℝ)) ⊆ {g | Continuous (Phi S k g)} := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with rfl | ⟨γ, rfl⟩
      · show Continuous (Phi S k 1)
        rw [show Phi S k 1 = fun _ => 1 from funext (Phi_one S)]
        exact continuous_const
      · show Continuous (Phi S k (e γ))
        rw [show Phi S k (e γ) = fun x => bR (x.1 γ) from funext (Phi_e S γ)]
        exact continuous_bR_coord continuous_subtype_val γ
    | zero =>
      show Continuous (Phi S k 0)
      rw [show Phi S k 0 = fun _ => 0 from funext (Phi_zero S)]
      exact continuous_const
    | add g h _ _ hg hh =>
      show Continuous (Phi S k (g + h))
      rw [show Phi S k (g + h) = fun x => Phi S k g x + Phi S k h x from funext (Phi_add S g h)]
      exact hg.add hh
    | smul c g _ hg =>
      show Continuous (Phi S k (c • g))
      rw [show Phi S k (c • g) = fun x => c * Phi S k g x from funext (Phi_smul S c g)]
      exact continuous_const.mul hg
  have hclosed : closure (Submodule.span ℝ gens : Set C(L, ℝ)) ⊆
      {g | Continuous (Phi S k g)} := by
    intro g hg
    have hne : (𝓝[{g | Continuous (Phi S k g)}] g).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (closure_mono hspan hg)
    have hpos : (0 : ℝ) < 2 * k + 1 := by positivity
    refine TendstoUniformly.continuous (F := fun g' => Phi S k g')
      (p := 𝓝[{g | Continuous (Phi S k g)}] g) ?_
      (Filter.Eventually.frequently (f := 𝓝[{g | Continuous (Phi S k g)}] g)
        eventually_mem_nhdsWithin)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds g (div_pos hε hpos))]
      with g' hg'
    intro x
    have h1 := abs_Phi_le S (g - g') x
    rw [Phi_sub] at h1
    have h2 : ‖g - g'‖ < ε / (2 * k + 1) := by
      rw [← dist_eq_norm, dist_comm]
      exact hg'
    rw [Real.dist_eq]
    calc |Phi S k g x - Phi S k g' x| ≤ (2 * k + 1) * ‖g - g'‖ := h1
      _ < (2 * k + 1) * (ε / (2 * k + 1)) := mul_lt_mul_of_pos_left h2 hpos
      _ = ε := by field_simp
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints algA algA_sep
  have hf : f ∈ (algA.topologicalClosure : Set C(L, ℝ)) := by
    rw [htop]
    trivial
  rw [Subalgebra.topologicalClosure_coe] at hf
  exact hclosed hf

/-- The linear map `T_k` before continuity is packaged. -/
def TkLin (k : ℕ) : C(L, ℝ) →ₗ[ℝ] C(Kk S k, ℝ) where
  toFun f := ⟨Phi S k f, continuous_Phi S f⟩
  map_add' f g := by
    ext x
    exact Phi_add S f g x
  map_smul' c f := by
    ext x
    exact Phi_smul S c f x

/-- Theorem A(1): the explicit extension operator `T_k : C(L) → C(K_k)`. -/
def Tk (k : ℕ) : C(L, ℝ) →L[ℝ] C(Kk S k, ℝ) :=
  (TkLin S k).mkContinuous (2 * k + 1) fun f =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      rw [Real.norm_eq_abs]
      exact abs_Phi_le S f x

/-- `T` is a linear extension operator: `(T f)|_L = f`. -/
def IsExtOp (X : Set Cube) (T : C(L, ℝ) →L[ℝ] C(X, ℝ)) : Prop :=
  ∀ (f : C(L, ℝ)) (x : X) (hx : x.1 ∈ L), T f x = f ⟨x.1, hx⟩

theorem Tk_ext (k : ℕ) : IsExtOp (Kk S k) (Tk S k) := by
  intro f x hx
  show Phi S k f x = _
  have h0 : (fpart_finite S x.2).toFinset = ∅ :=
    Set.Finite.toFinset_eq_empty.2 (fpart_eq_empty_of_mem_L hx)
  simp only [Phi, h0, Finset.sum_empty, add_zero]
  congr 1
  exact Subtype.ext (seg_fz_of_mem_L hx)

theorem Tk_norm_le (k : ℕ) : ‖Tk S k‖ ≤ 2 * k + 1 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ## Theorem A: the lower bound via Fodor -/

/-- `Ok a [β₁, …, βₘ]`: `a ≤ β₁`, `β₁ + 1 ≤ β₂`, … -/
def Ok : Ω₁ → List Ω₁ → Prop
  | _, [] => True
  | a, β :: l => a ≤ β ∧ Ok (sc β) l

theorem Ok.mono {a a' : Ω₁} (h : a' ≤ a) : ∀ {l : List Ω₁}, Ok a l → Ok a' l
  | [], _ => trivial
  | _ :: _, hl => ⟨h.trans hl.1, hl.2⟩

theorem Ok.le_of_mem : ∀ {l : List Ω₁} {a : Ω₁}, Ok a l → ∀ ξ ∈ l, a ≤ ξ
  | [], _, _, ξ, hξ => absurd hξ List.not_mem_nil
  | β :: l, a, hl, ξ, hξ => by
    rcases List.mem_cons.1 hξ with rfl | hξ
    · exact hl.1
    · exact hl.1.trans ((lt_sc β).le.trans (Ok.le_of_mem hl.2 ξ hξ))

/-- Sign of a real number. -/
def sgn (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

theorem sgn_mul (v : ℝ) : sgn v * v = |v| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]
    ring

theorem abs_sgn (v : ℝ) : |sgn v| = 1 := by
  unfold sgn
  split_ifs <;> simp

theorem chain_ineq (s1 s2 p q r t : ℝ) (h1 : |s1| = 1) (h2 : |s2| = 1) (hpq : q ≤ p)
    (hqr : r ≤ q) (ht : |t| ≤ r) : |s1 * (p - q) + s2 * (q - r) + t| ≤ p := by
  have a1 : |s1 * (p - q)| = p - q := by rw [abs_mul, h1, one_mul, abs_of_nonneg (by linarith)]
  have a2 : |s2 * (q - r)| = q - r := by rw [abs_mul, h2, one_mul, abs_of_nonneg (by linarith)]
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (s1 * (p - q)), le_abs_self (s1 * (p - q)),
    neg_abs_le (s2 * (q - r)), le_abs_self (s2 * (q - r)), neg_abs_le t, le_abs_self t]

section Lower

variable {k : ℕ} (T : C(L, ℝ) →L[ℝ] C(Kk S k, ℝ))

/-- `E x γ = (T e_γ)(x) = μ_x((γ, ω₁])`. -/
def E (x : Kk S k) (γ : Ω₁) : ℝ := T (e γ) x

theorem E_def (x : Kk S k) (γ : Ω₁) : T (e γ) x = E S T x γ := rfl

/-- The open conditions `μ_x({β + 1}) > 1 - ε` and `|μ_x((β + 1, ω₁])| < ε` for `β ∈ l`. -/
def Good (ε : ℝ) (x : Kk S k) (l : List Ω₁) : Prop :=
  ∀ β ∈ l, 1 - ε < E S T x β - E S T x (sc β) ∧ |E S T x (sc β)| < ε

/-- `Σ |μ_x(A_r)| + |μ_x(B_r)|` over the intervals `(a, β₁], {β₁ + 1}, (β₁ + 1, β₂], …`. -/
def chainSum (x : Kk S k) : Ω₁ → List Ω₁ → ℝ
  | _, [] => 0
  | a, β :: l => |E S T x a - E S T x β| + |E S T x β - E S T x (sc β)| + chainSum x (sc β) l

/-- The signed test function `Σ ± 1_{A_r} ± 1_{B_r}` of sup norm `≤ 1`. -/
def testFn (x : Kk S k) : Ω₁ → List Ω₁ → C(L, ℝ)
  | _, [] => 0
  | a, β :: l => sgn (E S T x a - E S T x β) • (e a - e β) +
      sgn (E S T x β - E S T x (sc β)) • (e β - e (sc β)) + testFn x (sc β) l

theorem T_testFn (x : Kk S k) (l : List Ω₁) : ∀ a, T (testFn S T x a l) x = chainSum S T x a l := by
  induction l with
  | nil => intro a; simp [testFn, chainSum]
  | cons β l ih =>
    intro a
    simp only [testFn, chainSum, map_add, map_smul, map_sub, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, _root_.smul_eq_mul, ih, E_def]
    rw [sgn_mul, sgn_mul]

theorem abs_testFn_le (x : Kk S k) (l : List Ω₁) :
    ∀ a, Ok a l → ∀ y : L, |testFn S T x a l y| ≤ bR (y.1 a) := by
  induction l with
  | nil =>
    intro a _ y
    simp only [testFn, ContinuousMap.zero_apply, abs_zero]
    exact bR_nonneg _
  | cons β l ih =>
    intro a hOk y
    simp only [Ok] at hOk
    obtain ⟨hab, hl⟩ := hOk
    simp only [testFn, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      e_apply, _root_.smul_eq_mul]
    exact chain_ineq _ _ _ _ _ _ (abs_sgn _) (abs_sgn _) (bR_anti y.2 hab)
      (bR_anti y.2 (lt_sc β).le) (ih (sc β) hl y)

theorem chainSum_le (x : Kk S k) (a : Ω₁) (l : List Ω₁) (h : Ok a l) :
    chainSum S T x a l ≤ ‖T‖ := by
  have hn : ‖testFn S T x a l‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun y => by
      rw [Real.norm_eq_abs]
      exact (abs_testFn_le S T x l a h y).trans (bR_le_one _)
  rw [← T_testFn]
  calc T (testFn S T x a l) x ≤ ‖T (testFn S T x a l) x‖ := Real.le_norm_self _
    _ ≤ ‖T (testFn S T x a l)‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖T‖ * ‖testFn S T x a l‖ := T.le_opNorm _
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hn T.opNorm_nonneg
    _ = ‖T‖ := mul_one _

theorem chainSum_ge (ε : ℝ) (x : Kk S k) (l : List Ω₁) :
    ∀ a, Good S T ε x l → |E S T x a| < ε → (l.length : ℝ) * (2 - 4 * ε) ≤ chainSum S T x a l := by
  induction l with
  | nil => intro a _ _; simp [chainSum]
  | cons β l ih =>
    intro a hg ha
    have hβ := hg β List.mem_cons_self
    have hrest : Good S T ε x l := fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
    have hih := ih (sc β) hrest hβ.2
    simp only [chainSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul]
    have h1 := abs_lt.1 ha
    have h2 := abs_lt.1 hβ.2
    have h3 : E S T x β - E S T x a ≤ |E S T x a - E S T x β| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h4 := le_abs_self (E S T x β - E S T x (sc β))
    linarith [hβ.1]

/-- Points `seg(β + 1)` of `L` satisfy `Good` for `[β]`. -/
theorem good_seg (hT : IsExtOp (Kk S k) T) {ε : ℝ} (hε : 0 < ε) {β : Ω₁} (x : Kk S k)
    (hx : x.1 = seg (succ β.1)) : Good S T ε x [β] := by
  intro γ hγ
  rw [List.mem_singleton] at hγ
  subst hγ
  have hxL : x.1 ∈ L := hx ▸ seg_mem _
  have hE : ∀ δ, E S T x δ = bR (decide (δ.1 < succ γ.1)) := fun δ => by
    rw [E, hT _ _ hxL, e_apply]
    simp only [hx, seg_apply]
  rw [hE, hE]
  simp [bR, hε]

theorem good_eventually {ι : Type*} {l : Filter ι} {q : ι → Kk S k} {y : Kk S k}
    (hq : Tendsto q l (𝓝 y)) {ε : ℝ} {lst : List Ω₁} (hy : Good S T ε y lst) :
    ∀ᶠ i in l, Good S T ε (q i) lst := by
  have hc : ∀ γ, Tendsto (fun i => E S T (q i) γ) l (𝓝 (E S T y γ)) := fun γ =>
    ((T (e γ)).continuous.tendsto y).comp hq
  have hall : ∀ β ∈ {β | β ∈ lst}, ∀ᶠ i in l,
      1 - ε < E S T (q i) β - E S T (q i) (sc β) ∧ |E S T (q i) (sc β)| < ε := by
    intro β hβ
    obtain ⟨h1, h2⟩ := hy β hβ
    exact (((hc β).sub (hc (sc β))).eventually (lt_mem_nhds h1)).and
      (((hc (sc β)).abs).eventually (gt_mem_nhds h2))
  exact ((eventually_all_finite lst.finite_toSet).2 hall).mono fun i hi β hβ => hi β hβ

end Lower

/-! ### Convergence lemmas in the cube -/

/-- The filter of `α → β⁻`. -/
def below (β : Ω₁) : Filter Ω₁ := ⨅ h : Iio β, 𝓟 (Ico h.1 β)

theorem mem_below {β : Ω₁} (hβ : β ∈ Lim) {s : Set Ω₁} (hs : s ∈ below β) :
    ∃ h < β, ∀ α, h ≤ α → α < β → α ∈ s := by
  have hβ' : IsSuccLimit β.1 := hβ
  obtain ⟨b, hb⟩ := not_isMin_iff.1 hβ'.not_isMin
  have : Nonempty (Iio β) := ⟨⟨⟨b, hb.trans β.2⟩, show (⟨b, hb.trans β.2⟩ : Ω₁) < β from hb⟩⟩
  have hdir : Directed (· ≥ ·) fun h : Iio β => 𝓟 (Ico h.1 β) := fun h1 h2 =>
    ⟨⟨max h1.1 h2.1, show max h1.1 h2.1 < β from max_lt h1.2 h2.2⟩, principal_mono.2 (Ico_subset_Ico_left (le_max_left _ _)),
      principal_mono.2 (Ico_subset_Ico_left (le_max_right _ _))⟩
  obtain ⟨h, hh⟩ := (mem_iInf_of_directed hdir s).1 hs
  exact ⟨h.1, h.2, fun α h1 h2 => mem_principal.1 hh ⟨h1, h2⟩⟩

theorem Ico_mem_below (β h : Ω₁) (hh : h < β) : Ico h β ∈ below β :=
  mem_iInf_of_mem (⟨h, hh⟩ : Iio β) (mem_principal_self _)

theorem tendsto_pt_below {β : Ω₁} (hβ : β ∈ Lim) (rest : List Ω₁) :
    Tendsto (fun α : Ω₁ => pt α.1 (β :: rest)) (below β) (𝓝 (pt (succ β.1) rest)) := by
  have hβ' : IsSuccLimit β.1 := hβ
  obtain ⟨b, hb⟩ := not_isMin_iff.1 hβ'.not_isMin
  rw [tendsto_pi_nhds]
  intro ξ
  rw [nhds_discrete, tendsto_pure]
  rcases lt_or_ge ξ β with h | h
  · filter_upwards [Ico_mem_below β (sc ξ) (sc_lt_of_mem_Lim hβ h)] with α hα
    have h1 : ξ.1 < α.1 := Subtype.coe_lt_coe.2 (sc_le_iff.1 hα.1)
    have h2 : ξ.1 < succ β.1 := (Subtype.coe_lt_coe.2 h).trans (lt_succ _)
    apply Bool.eq_iff_iff.2
    rw [pt_apply, pt_apply]
    exact ⟨fun _ => Or.inl h2, fun _ => Or.inl h1⟩
  · filter_upwards [Ico_mem_below β ⟨b, hb.trans β.2⟩ (Subtype.coe_lt_coe.1 hb)] with α hα
    have hαξ : ¬ ξ.1 < α.1 := not_lt.2 (Subtype.coe_le_coe.2 (hα.2.le.trans h))
    apply Bool.eq_iff_iff.2
    rw [pt_apply, pt_apply, List.mem_cons, Order.lt_succ_iff]
    constructor
    · rintro (h' | h' | h')
      · exact absurd h' hαξ
      · exact Or.inl (h' ▸ le_rfl)
      · exact Or.inr h'
    · rintro (h' | h')
      · exact Or.inr (Or.inl (le_antisymm (Subtype.coe_le_coe.1 h') h))
      · exact Or.inr (Or.inr h')

theorem tendsto_pt_seq (o : Ordinal.{0}) (ls : ℕ → List Ω₁)
    (hls : ∀ n m, n < m → ∀ ξ ∈ ls n, ∀ ξ' ∈ ls m, ξ < ξ') :
    Tendsto (fun n => pt o (ls n)) atTop (𝓝 (seg o)) := by
  rw [tendsto_pi_nhds]
  intro ξ
  rw [nhds_discrete, tendsto_pure]
  by_cases h : ∃ n, ξ ∈ ls n
  · obtain ⟨n, hn⟩ := h
    filter_upwards [eventually_gt_atTop n] with m hm
    have : ξ ∉ ls m := fun h' => lt_irrefl ξ (hls n m hm ξ hn ξ h')
    simp [pt, join, this]
  · push Not at h
    exact Eventually.of_forall fun m => by simp [pt, join, h m]

theorem exists_seq {St : Set Ω₁} (hSt : IsStationary St) (Fl : Ω₁ → List Ω₁) (b : Ω₁) :
    ∃ γ : ℕ → Ω₁, (∀ n, γ n ∈ St ∧ b < γ n) ∧ ∀ n m, n < m → ∀ ξ ∈ Fl (γ n), ξ < γ m := by
  have hpick : ∀ c : Ω₁, ∃ s ∈ St, c < s := stationary_exists_gt hSt
  choose pick hpickS hpickgt using hpick
  have hbnd : ∀ (l : List Ω₁) (c : Ω₁), ∃ d : Ω₁, c < d ∧ ∀ ξ ∈ l, ξ < d := fun l c => by
    obtain ⟨d, hd⟩ := exists_gt_of_countable (l.finite_toSet.insert c).countable
    exact ⟨d, hd c (mem_insert _ _), fun ξ hξ => hd ξ (mem_insert_of_mem _ hξ)⟩
  choose bnd hbnd1 hbnd2 using hbnd
  let γ : ℕ → Ω₁ := fun n => Nat.rec (motive := fun _ => Ω₁) (pick b)
    (fun _ g => pick (bnd (Fl g) g)) n
  have hγs : ∀ n, γ (n + 1) = pick (bnd (Fl (γ n)) (γ n)) := fun n => rfl
  have hmono : StrictMono γ := strictMono_nat_of_lt_succ fun n => by
    rw [hγs]
    exact (hbnd1 _ _).trans (hpickgt _)
  refine ⟨γ, fun n => ⟨?_, ?_⟩, fun n m hnm ξ hξ => ?_⟩
  · cases n with
    | zero => exact hpickS _
    | succ n => rw [hγs]; exact hpickS _
  · induction n with
    | zero => exact hpickgt b
    | succ n ih => exact ih.trans (hmono (Nat.lt_succ_self n))
  · have h1 : ξ < γ (n + 1) := by
      rw [hγs]
      exact (hbnd2 _ _ ξ hξ).trans (hpickgt _)
    exact h1.trans_le (hmono.monotone (Nat.succ_le_of_lt hnm))

section Lower2

variable {k : ℕ} (T : C(L, ℝ) →L[ℝ] C(Kk S k, ℝ))

/-- Claim `(P_j)` of the `k`-step pressing-down induction. -/
def Claim (ε : ℝ) (j : ℕ) : Prop :=
  ∃ η : Ω₁, ∃ St : Set Ω₁, IsStationary St ∧ ∃ Fl : Ω₁ → List Ω₁, ∀ β ∈ St,
    η < β ∧ β ∈ S.Λ k ∧ (Fl β).length = j ∧ (∀ γ ∈ Fl β, γ ∈ S.Λ k) ∧ Ok β (Fl β) ∧
    ∀ α : Ω₁, η ≤ α → α < β → ∀ h : pt α.1 (Fl β) ∈ Kk S k, Good S T ε ⟨_, h⟩ (Fl β)

theorem claim_one (hT : IsExtOp (Kk S k) T) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Claim S T ε 1 := by
  have hmem1 : ∀ β ∈ S.Λ k, ∀ o, pt o [β] ∈ Kk S k := fun β hβ o =>
    pt_mem S (by simpa using hβ) (by simpa using hk) o
  have hstep : ∀ β : Ω₁, ∃ h : Ω₁, β ∈ S.Λ k → h < β ∧ ∀ α : Ω₁, h ≤ α → α < β →
      ∀ hm : pt α.1 [β] ∈ Kk S k, Good S T ε ⟨_, hm⟩ [β] := by
    intro β
    by_cases hβ : β ∈ S.Λ k
    · have hlim := S.sub_lim k hβ
      have hy : pt (succ β.1) [] ∈ Kk S k := pt_mem S (by simp) (by simp) _
      have hgood : Good S T ε ⟨_, hy⟩ [β] :=
        good_seg S T hT hε ⟨_, hy⟩ (by funext ξ; simp [pt, join])
      have ht : Tendsto (fun α : Ω₁ => (⟨pt α.1 [β], hmem1 β hβ α.1⟩ : Kk S k)) (below β)
          (𝓝 ⟨_, hy⟩) := tendsto_subtype_rng.2 (tendsto_pt_below hlim [])
      obtain ⟨h, hlt, hh⟩ := mem_below hlim (good_eventually S T ht hgood)
      exact ⟨h, fun _ => ⟨hlt, fun α h1 h2 _ => hh α h1 h2⟩⟩
    · exact ⟨β, fun h => absurd h hβ⟩
  choose h hh using hstep
  obtain ⟨η, hη⟩ := fodor (S.stationary k) h fun β hβ => (hh β hβ).1
  refine ⟨η, _, hη, fun β => [β], fun β hβ => ⟨?_, hβ.1, rfl, by simpa using hβ.1,
    by simp [Ok], fun α h1 h2 hm => ?_⟩⟩
  · rw [← hβ.2]
    exact (hh β hβ.1).1
  · exact (hh β hβ.1).2 α (by rw [hβ.2]; exact h1) h2 hm

theorem claim_succ (hT : IsExtOp (Kk S k) T) {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : j + 1 ≤ k)
    (hP : Claim S T ε j) : Claim S T ε (j + 1) := by
  obtain ⟨η, St, hSt, Fl, hFl⟩ := hP
  have hstep : ∀ β : Ω₁, ∃ h : Ω₁, ∃ lst : List Ω₁, β ∈ S.Λ k ∩ Ioi η → h < β ∧
      lst.length = j + 1 ∧ (∀ γ ∈ lst, γ ∈ S.Λ k) ∧ Ok β lst ∧
      ∀ α : Ω₁, h ≤ α → α < β → ∀ hm : pt α.1 lst ∈ Kk S k, Good S T ε ⟨_, hm⟩ lst := by
    intro β
    by_cases hβ : β ∈ S.Λ k ∩ Ioi η
    swap
    · exact ⟨β, [], fun h => absurd h hβ⟩
    have hlim := S.sub_lim k hβ.1
    have hηβ : η < β := hβ.2
    obtain ⟨γ, hγ, hdisj⟩ := exists_seq hSt Fl (sc β)
    have hzmem : ∀ n, pt (succ β.1) (Fl (γ n)) ∈ Kk S k := fun n =>
      pt_mem S (hFl _ (hγ n).1).2.2.2.1 ((hFl _ (hγ n).1).2.2.1.le.trans (by omega)) _
    have hseg : seg (succ β.1) ∈ Kk S k := L_subset_Kk S k (seg_mem _)
    have ht : Tendsto (fun n => (⟨_, hzmem n⟩ : Kk S k)) atTop (𝓝 ⟨_, hseg⟩) :=
      tendsto_subtype_rng.2 (tendsto_pt_seq _ (fun n => Fl (γ n)) fun n m hnm ξ hξ ξ' hξ' =>
        (hdisj n m hnm ξ hξ).trans_le (Ok.le_of_mem (hFl _ (hγ m).1).2.2.2.2.1 ξ' hξ'))
    obtain ⟨n, hn⟩ := (good_eventually S T ht (good_seg S T hT hε ⟨_, hseg⟩ rfl)).exists
    have hFn := hFl _ (hγ n).1
    have hgood_rest : Good S T ε ⟨_, hzmem n⟩ (Fl (γ n)) :=
      hFn.2.2.2.2.2 (sc β) (hηβ.trans (lt_sc β)).le (hγ n).2 (hzmem n)
    have hgood_all : Good S T ε ⟨_, hzmem n⟩ (β :: Fl (γ n)) := fun δ hδ => by
      rcases List.mem_cons.1 hδ with rfl | hδ
      · exact hn _ (List.mem_singleton_self _)
      · exact hgood_rest δ hδ
    have hl : ∀ δ ∈ β :: Fl (γ n), δ ∈ S.Λ k := fun δ hδ => by
      rcases List.mem_cons.1 hδ with rfl | hδ
      · exact hβ.1
      · exact hFn.2.2.2.1 δ hδ
    have hlen : (β :: Fl (γ n)).length = j + 1 := by simp [hFn.2.2.1]
    have hmemA : ∀ o, pt o (β :: Fl (γ n)) ∈ Kk S k := fun o =>
      pt_mem S hl (by rw [hlen]; exact hj) o
    have ht2 : Tendsto (fun α : Ω₁ => (⟨_, hmemA α.1⟩ : Kk S k)) (below β) (𝓝 ⟨_, hzmem n⟩) :=
      tendsto_subtype_rng.2 (tendsto_pt_below hlim (Fl (γ n)))
    obtain ⟨h, hlt, hh⟩ := mem_below hlim (good_eventually S T ht2 hgood_all)
    refine ⟨h, β :: Fl (γ n), fun _ => ⟨hlt, hlen, hl, ?_, fun α h1 h2 _ => hh α h1 h2⟩⟩
    exact ⟨le_rfl, Ok.mono (hγ n).2.le hFn.2.2.2.2.1⟩
  choose h lst hh using hstep
  have hSt' : IsStationary (S.Λ k ∩ Ioi η) :=
    stationary_inter_club (S.stationary k) (isClub_Ioi η)
  obtain ⟨η', hη'⟩ := fodor hSt' h fun β hβ => (hh β hβ).1
  refine ⟨η', _, hη', lst, fun β hβ => ?_⟩
  obtain ⟨hlt, hlen, hl, hok, hgood⟩ := hh β hβ.1
  refine ⟨by rw [← hβ.2]; exact hlt, hβ.1.1, hlen, hl, hok, fun α h1 h2 hm => ?_⟩
  exact hgood α (by rw [hβ.2]; exact h1) h2 hm

theorem claim_k (hT : IsExtOp (Kk S k) T) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Claim S T ε k := by
  have : ∀ j, j + 1 ≤ k → Claim S T ε (j + 1) := by
    intro j
    induction j with
    | zero => intro _; exact claim_one S T hT hk hε
    | succ j ih => intro hj; exact claim_succ S T hT hε hj (ih (by omega))
  have h := this (k - 1) (by omega)
  rwa [Nat.sub_add_cancel hk] at h

theorem main_bound (hT : IsExtOp (Kk S k) T) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) + k * (2 - 4 * ε) ≤ ‖T‖ := by
  obtain ⟨η, St, hSt, Fl, hFl⟩ := claim_k S T hT hk hε
  obtain ⟨γ, hγ, hdisj⟩ := exists_seq hSt Fl (sc η)
  have hzmem : ∀ n, pt (succ η.1) (Fl (γ n)) ∈ Kk S k := fun n =>
    pt_mem S (hFl _ (hγ n).1).2.2.2.1 (hFl _ (hγ n).1).2.2.1.le _
  have hseg : seg (succ η.1) ∈ Kk S k := L_subset_Kk S k (seg_mem _)
  have ht : Tendsto (fun n => (⟨_, hzmem n⟩ : Kk S k)) atTop (𝓝 ⟨_, hseg⟩) :=
    tendsto_subtype_rng.2 (tendsto_pt_seq _ (fun n => Fl (γ n)) fun n m hnm ξ hξ ξ' hξ' =>
      (hdisj n m hnm ξ hξ).trans_le (Ok.le_of_mem (hFl _ (hγ m).1).2.2.2.2.1 ξ' hξ'))
  obtain ⟨n, hn⟩ := (good_eventually S T ht (good_seg S T hT hε ⟨_, hseg⟩ rfl)).exists
  have hFn := hFl _ (hγ n).1
  have hg : Good S T ε ⟨_, hzmem n⟩ (Fl (γ n)) :=
    hFn.2.2.2.2.2 (sc η) (lt_sc η).le (hγ n).2 (hzmem n)
  have hok : Ok η (η :: Fl (γ n)) := ⟨le_rfl, Ok.mono (hγ n).2.le hFn.2.2.2.2.1⟩
  have hup := chainSum_le S T ⟨_, hzmem n⟩ η _ hok
  have hη1 := hn η (List.mem_singleton_self _)
  have hlow := chainSum_ge S T ε ⟨_, hzmem n⟩ (Fl (γ n)) (sc η) hg hη1.2
  rw [hFn.2.2.1] at hlow
  simp only [chainSum] at hup
  have h2 := le_abs_self (E S T ⟨_, hzmem n⟩ η - E S T ⟨_, hzmem n⟩ (sc η))
  linarith [hη1.1, abs_nonneg (E S T ⟨_, hzmem n⟩ η - E S T ⟨_, hzmem n⟩ η)]

/-- Theorem A(2): every bounded linear extension operator `C(L) → C(K_k)` has norm `≥ 2k + 1`. -/
theorem norm_ge (hT : IsExtOp (Kk S k) T) (hk : 1 ≤ k) : (2 * k + 1 : ℝ) ≤ ‖T‖ := by
  by_contra hlt
  push Not at hlt
  have hpos : (0 : ℝ) < 4 * k + 1 := by positivity
  set δ := (2 * k + 1 - ‖T‖) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set ε := δ / (4 * k + 1) with hεdef
  have hε : 0 < ε := div_pos hδpos hpos
  have hb := main_bound S T hT hk hε
  have h3 : (4 * k + 1) * ε = δ := by rw [hεdef]; field_simp
  have h4 : (1 - ε) + k * (2 - 4 * ε) = 2 * k + 1 - δ := by rw [← h3]; ring
  linarith

end Lower2

/-- Theorem A: `‖T_k‖ = 2k + 1`. -/
theorem Tk_norm {k : ℕ} (hk : 1 ≤ k) : ‖Tk S k‖ = 2 * k + 1 :=
  le_antisymm (Tk_norm_le S k) (norm_ge S (Tk S k) (Tk_ext S k) hk)

/-- Theorem A: the optimal norm of a linear extension operator `C(L) → C(K_k)` is `2k + 1`. -/
theorem optimal_norm {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {c : ℝ | ∃ T : C(L, ℝ) →L[ℝ] C(Kk S k, ℝ), IsExtOp (Kk S k) T ∧ ‖T‖ = c}
      (2 * k + 1) :=
  ⟨⟨Tk S k, Tk_ext S k, Tk_norm S hk⟩, fun _ ⟨T, hT, hc⟩ => hc ▸ norm_ge S T hT hk⟩

/-! ## Theorem B -/

/-- Composition with a continuous map, as a norm-`≤ 1` operator. -/
def compL {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (φ : C(X, Y)) : C(Y, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp φ
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp } 1 fun g => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => g.norm_coe_le_norm _

theorem compL_apply {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (φ : C(X, Y)) (g : C(Y, ℝ)) (x : X) : compL φ g x = g (φ x) := rfl

theorem norm_compL_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (φ : C(X, Y)) : ‖compL φ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Theorem B: there is no bounded linear extension operator `C(L) → C(K)`. -/
theorem no_extension : ¬ ∃ T : C(L, ℝ) →L[ℝ] C(K S, ℝ), IsExtOp (K S) T := by
  rintro ⟨T, hT⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖T‖
  let ι : C(Kk S (k + 1), K S) := ⟨Set.inclusion (Kk_subset_K S (k + 1)), continuous_inclusion _⟩
  have hext : IsExtOp (Kk S (k + 1)) ((compL ι).comp T) := fun f x hx =>
    hT f ⟨x.1, Kk_subset_K S _ x.2⟩ hx
  have h1 := norm_ge S _ hext (Nat.le_add_left 1 k)
  have h2 : ‖(compL ι).comp T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_compL_le ι))
  push_cast at h1
  linarith

/-! ## Theorem C: scattered, Valdivia, P-point, retractional skeleton -/

theorem isOpen_coord_sub {X : Set Cube} (γ : Ω₁) (b : Bool) : IsOpen {x : X | x.1 γ = b} := by
  show IsOpen ((fun x : X => x.1 γ) ⁻¹' {b})
  exact (isOpen_discrete _).preimage ((continuous_apply γ).comp continuous_subtype_val)

/-- A space is scattered if every nonempty subset has an isolated point. -/
def IsScattered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, A.Nonempty → ∃ x ∈ A, ∃ U : Set X, IsOpen U ∧ U ∩ A = {x}

/-- Theorem C(5): `K` is scattered. -/
theorem scattered : IsScattered (K S) := by
  intro A hA
  obtain ⟨x0, hx0A, hx0o⟩ : ∃ x ∈ A, fz x.1 = sInf ((fun x : K S => fz x.1) '' A) :=
    csInf_mem (hA.image _)
  set o := sInf ((fun x : K S => fz x.1) '' A) with ho
  have hmin : ∀ x ∈ A, o ≤ fz x.1 := fun x hx => csInf_le' ⟨x, hx, rfl⟩
  rcases (fz_le x0.1).lt_or_eq with hlt | heq
  swap
  · refine ⟨x0, hx0A, univ, isOpen_univ, ?_⟩
    ext x
    simp only [univ_inter, mem_singleton_iff]
    refine ⟨fun hx => Subtype.ext ?_, fun hx => hx ▸ hx0A⟩
    have h1 : fz x.1 = ω₁ := le_antisymm (fz_le _) (by rw [← heq, hx0o]; exact hmin x hx)
    funext γ
    exact (true_of_lt_fz (x := x.1) (by rw [h1]; exact γ.2)).trans
      (true_of_lt_fz (x := x0.1) (by rw [heq]; exact γ.2)).symm
  have hlt' : o < ω₁ := hx0o ▸ hlt
  let ζ : Ω₁ := ⟨o, hlt'⟩
  have hW : ∀ x ∈ A, x.1 ζ = false ↔ fz x.1 = o := fun x hx => by
    constructor
    · intro h
      exact le_antisymm (fz_le_of_false h) (hmin x hx)
    · intro h
      have hfz : fz x.1 < ω₁ := by rw [h]; exact hlt'
      have e1 : (⟨fz x.1, hfz⟩ : Ω₁) = ζ := Subtype.ext h
      rw [← e1]
      exact false_at_fz hfz
  have hx0W : x0.1 ζ = false := (hW x0 hx0A).2 hx0o
  by_cases hF : ∃ x ∈ A, x.1 ζ = false ∧ (fpart x.1).Nonempty
  · obtain ⟨x1, hx1A, hx1ζ, γ0, hγ0⟩ := hF
    obtain ⟨i0, hx1K⟩ := mem_iUnion.1 x1.2
    obtain ⟨F1, hF1, -, hsub1⟩ := fpart_spec S hx1K
    have hγ0Λ : γ0 ∈ S.Λ i0 := hF1 (hsub1 hγ0)
    have hγ0o : o ≤ γ0.1 := (hW x1 hx1A).1 hx1ζ ▸ hγ0.2
    let W0 : Set (K S) := {x | x.1 ζ = false ∧ x.1 γ0 = true}
    have hW0 : ∀ x ∈ A, x ∈ W0 → γ0 ∈ fpart x.1 ∧ (fpart x.1).Finite ∧
        (fpart x.1).ncard ≤ i0 := by
      intro x hx hxW
      have hfz : fz x.1 = o := (hW x hx).1 hxW.1
      have hγ : γ0 ∈ fpart x.1 := ⟨hxW.2, hfz ▸ hγ0o⟩
      obtain ⟨j, hxK⟩ := mem_iUnion.1 x.2
      obtain ⟨F, hFΛ, hFc, hsub⟩ := fpart_spec S hxK
      have hj : j = i0 := S.eq_of_mem (hFΛ (hsub hγ)) hγ0Λ
      subst hj
      refine ⟨hγ, F.finite_toSet.subset hsub, ?_⟩
      exact (Set.ncard_le_ncard hsub F.finite_toSet).trans ((Set.ncard_coe_finset F).le.trans hFc)
    let V : Set ℕ := {n | ∃ x ∈ A, x ∈ W0 ∧ (fpart x.1).ncard = n}
    have hx1W0 : x1 ∈ W0 := ⟨hx1ζ, hγ0.1⟩
    have hVne : V.Nonempty := ⟨_, x1, hx1A, hx1W0, rfl⟩
    have hVbdd : BddAbove V := ⟨i0, by rintro _ ⟨x, hx, hxW, rfl⟩; exact (hW0 x hx hxW).2.2⟩
    obtain ⟨xs, hxsA, hxsW, hxsn⟩ := Nat.sSup_mem hVne hVbdd
    have hmax : ∀ x ∈ A, x ∈ W0 → (fpart x.1).ncard ≤ (fpart xs.1).ncard := fun x hx hxW =>
      hxsn ▸ le_csSup hVbdd ⟨x, hx, hxW, rfl⟩
    have hxs := hW0 xs hxsA hxsW
    refine ⟨xs, hxsA, {x | x.1 ζ = false} ∩ ⋂ γ ∈ fpart xs.1, {x : K S | x.1 γ = true},
      (isOpen_coord_sub ζ false).inter
        (hxs.2.1.isOpen_biInter fun γ _ => isOpen_coord_sub γ true), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hxζ, hxF⟩, hxA⟩
      have hfx : fz x.1 = o := (hW x hxA).1 hxζ
      have hfs : fz xs.1 = o := (hW xs hxsA).1 hxsW.1
      have hxW : x ∈ W0 := ⟨hxζ, hxF γ0 hxs.1⟩
      have hsub : fpart xs.1 ⊆ fpart x.1 := fun γ hγ => ⟨hxF γ hγ, hfx ▸ hfs ▸ hγ.2⟩
      have hx := hW0 x hxA hxW
      have heqF : fpart xs.1 = fpart x.1 :=
        Set.eq_of_subset_of_ncard_le hsub (hmax x hxA hxW) hx.2.1
      exact Subtype.ext (eq_of_fz_fpart (hfx.trans hfs.symm) heqF.symm)
    · rintro rfl
      exact ⟨⟨hxsW.1, fun γ hγ => hγ.1⟩, hxsA⟩
  · refine ⟨x0, hx0A, {x | x.1 ζ = false}, isOpen_coord_sub ζ false, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hxζ, hxA⟩
      have h1 : fpart x.1 = ∅ :=
        not_nonempty_iff_eq_empty.1 fun hne => hF ⟨x, hxA, hxζ, hne⟩
      have h2 : fpart x0.1 = ∅ :=
        not_nonempty_iff_eq_empty.1 fun hne => hF ⟨x0, hx0A, hx0W, hne⟩
      exact Subtype.ext (eq_of_fz_fpart (((hW x hxA).1 hxζ).trans hx0o.symm) (h1.trans h2.symm))
    · rintro rfl
      exact ⟨hx0W, hx0A⟩

/-- `X` embeds in some `[-1,1]^Γ` with dense `Σ(Γ)`-part. -/
def IsValdivia (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Γ : Type u) (h : X → Γ → ℝ), IsEmbedding h ∧ (∀ x γ, h x γ ∈ Icc (-1 : ℝ) 1) ∧
    Dense (h ⁻¹' {y | (Function.support y).Countable})

/-- The all-ones point `1⃗ = 1_{[0, ω₁)}`. -/
def one : Cube := fun _ => true

theorem one_mem_L : one ∈ L := fun _ _ _ _ => rfl

/-- The embedding of `K` into `[-1,1]^{ω₁}`. -/
def hK (x : K S) : Ω₁ → ℝ := fun γ => bR (x.1 γ)

theorem support_hK (x : K S) : Function.support (hK S x) = {γ | x.1 γ = true} := by
  ext γ
  cases h : x.1 γ <;> simp [hK, bR, h]

/-- Theorem C(2): `K ∩ Σ(ω₁) = K \ {1⃗}`. -/
theorem sigma_part : {x : K S | (Function.support (hK S x)).Countable} = {x | x.1 ≠ one} := by
  ext x
  simp only [mem_ofPred_eq, support_hK]
  constructor
  · intro hc hx
    apply not_countable_univ
    have : {γ | x.1 γ = true} = univ := by
      ext γ
      simp [hx, one]
    rwa [this] at hc
  · intro hx
    obtain ⟨γ0, hγ0⟩ : ∃ γ0, x.1 γ0 = false := by
      by_contra h
      push Not at h
      exact hx (funext fun γ => by simpa [one] using h γ)
    obtain ⟨k, a, ha, F, -, -, hxe⟩ := mem_iUnion.1 x.2
    refine ((countable_Iio γ0).union F.countable_toSet).mono fun γ hγ => ?_
    simp only [mem_ofPred_eq, hxe, join, Bool.or_eq_true, decide_eq_true_eq] at hγ hγ0
    rcases hγ with hγ | hγ
    · left
      by_contra hle
      have : a γ0 = true := ha (not_lt.1 hle) hγ
      simp [this] at hγ0
    · exact Or.inr hγ

/-- Theorem C(2): `K` is a Valdivia compactum. -/
theorem valdivia : IsValdivia (K S) := by
  have hcont : Continuous (hK S) := continuous_pi fun γ => continuous_bR_coord continuous_subtype_val γ
  have hinj : Function.Injective (hK S) := by
    intro x y h
    apply Subtype.ext
    funext γ
    have := congrFun h γ
    cases hx : x.1 γ <;> cases hy : y.1 γ <;> simp_all [hK, bR]
  refine ⟨Ω₁, hK S, (hcont.isClosedEmbedding hinj).isEmbedding, fun x γ => ?_, ?_⟩
  · show -1 ≤ bR (x.1 γ) ∧ bR (x.1 γ) ≤ 1
    exact ⟨by linarith [bR_nonneg (x.1 γ)], bR_le_one _⟩
  · show Dense {x : K S | (Function.support (hK S x)).Countable}
    rw [sigma_part]
    intro x
    by_cases hx : x.1 = one
    · have ht : Tendsto (fun γ : Ω₁ => (⟨seg γ.1, L_subset_K S (seg_mem _)⟩ : K S)) atTop (𝓝 x) := by
        refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun ξ => ?_)
        rw [hx, nhds_discrete, tendsto_pure]
        filter_upwards [eventually_gt_atTop ξ] with γ hγ
        simp [one, Subtype.coe_lt_coe.2 hγ]
      refine mem_closure_of_tendsto ht (Eventually.of_forall fun γ hγ => ?_)
      have := congrFun hγ γ
      simp [one] at this
    · exact subset_closure hx

/-- `p` is a P-point: non-isolated, and countable intersections of neighbourhoods are neighbourhoods. -/
def IsPPoint {X : Type*} [TopologicalSpace X] (p : X) : Prop :=
  ¬ IsOpen ({p} : Set X) ∧ ∀ U : ℕ → Set X, (∀ n, U n ∈ 𝓝 p) → (⋂ n, U n) ∈ 𝓝 p

/-- Theorem C(4): `1⃗` is a P-point of `K`. -/
theorem pPoint : IsPPoint (⟨one, L_subset_K S one_mem_L⟩ : K S) := by
  refine ⟨?_, ?_⟩
  · intro hopen
    have ht : Tendsto (fun γ : Ω₁ => (⟨seg γ.1, L_subset_K S (seg_mem _)⟩ : K S)) atTop
        (𝓝 (⟨one, L_subset_K S one_mem_L⟩ : K S)) := by
      refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun ξ => ?_)
      rw [nhds_discrete, tendsto_pure]
      filter_upwards [eventually_gt_atTop ξ] with γ hγ
      simp [one, Subtype.coe_lt_coe.2 hγ]
    obtain ⟨γ, hγ⟩ := (ht.eventually (hopen.mem_nhds rfl)).exists
    have h1 := congrFun (congrArg Subtype.val hγ) γ
    simp [one] at h1
  · intro U hU
    have h1 : ∀ n, ∃ I : Set Ω₁, I.Finite ∧ ∀ x : K S, (∀ ξ ∈ I, x.1 ξ = true) → x ∈ U n := by
      intro n
      obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype _ _ _).1 (hU n)
      rw [nhds_pi, Filter.mem_pi] at hu
      obtain ⟨I, hI, t, ht, hIt⟩ := hu
      refine ⟨I, hI, fun x hx => hsub (hIt fun ξ hξ => ?_)⟩
      rw [hx ξ hξ]
      exact mem_of_mem_nhds (ht ξ)
    choose I hI hIU using h1
    obtain ⟨γ, hγ⟩ := exists_gt_of_countable (countable_iUnion fun n => (hI n).countable)
    refine mem_of_superset ((isOpen_coord_sub (sc γ) true).mem_nhds rfl) fun x hx =>
      mem_iInter.2 fun n => hIU n x fun ξ hξ => ?_
    exact true_of_le_sc S x.2 hx ((hγ ξ (mem_iUnion.2 ⟨n, hξ⟩)).le.trans (lt_sc γ).le)

/-- `r_γ(x) = x · 1_{[0, γ)}`. -/
def rMap (γ : Ω₁) (x : Cube) : Cube := fun ξ => x ξ && decide (ξ < γ)

theorem rMap_mem (γ : Ω₁) {x : Cube} (hx : x ∈ K S) : rMap γ x ∈ K S := by
  obtain ⟨k, a, ha, F, hF, hc, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨k, fun ξ => a ξ && decide (ξ < γ), ?_, F.filter (· < γ), ?_, ?_, ?_⟩
  · intro δ δ' hle h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨ha hle h.1, lt_of_le_of_lt hle h.2⟩
  · intro ξ hξ
    exact hF (Finset.mem_coe.2 (Finset.mem_filter.1 hξ).1)
  · exact (Finset.card_filter_le _ _).trans hc
  · funext ξ
    apply Bool.eq_iff_iff.2
    simp only [rMap, join, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_filter]
    tauto

/-- The retraction `r_γ : K → K`. -/
def rK (γ : Ω₁) : C(K S, K S) :=
  ⟨fun x => ⟨rMap γ x.1, rMap_mem S γ x.2⟩,
    (continuous_pi fun ξ => continuous_bool2 (fun b c => b && c)
      ((continuous_apply ξ).comp continuous_subtype_val) continuous_const).subtype_mk _⟩

theorem rK_val (γ : Ω₁) (x : K S) : (rK S γ x).1 = rMap γ x.1 := rfl

/-- Theorem C(3): `r_γ ∘ r_δ = r_{min γ δ}`. -/
theorem skeleton_comp (γ δ : Ω₁) : (rK S γ).comp (rK S δ) = rK S (min γ δ) := by
  ext x : 1
  apply Subtype.ext
  funext ξ
  show rMap γ (rMap δ x.1) ξ = rMap (min γ δ) x.1 ξ
  apply Bool.eq_iff_iff.2
  simp only [rMap, Bool.and_eq_true, decide_eq_true_eq, lt_min_iff]
  tauto

/-- Theorem C(3): each `r_γ(K)` is metrizable. -/
theorem skeleton_metrizable (γ : Ω₁) :
    TopologicalSpace.MetrizableSpace (range (rK S γ)) := by
  have : Countable (Iio γ) := (countable_Iio γ).to_subtype
  let res : range (rK S γ) → (Iio γ → Bool) := fun y ξ => y.1.1 ξ.1
  have hres : Continuous res :=
    continuous_pi fun ξ => (continuous_apply ξ.1).comp (continuous_subtype_val.comp
      continuous_subtype_val)
  have hinj : Function.Injective res := by
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ h
    apply Subtype.ext
    apply Subtype.ext
    funext ξ
    by_cases hξ : ξ < γ
    · exact congrFun h ⟨ξ, hξ⟩
    · show rMap γ x.1 ξ = rMap γ x'.1 ξ
      simp [rMap, hξ]
  have : CompactSpace (range (rK S γ)) :=
    isCompact_iff_compactSpace.1 (isCompact_range (rK S γ).continuous)
  exact (hres.isClosedEmbedding hinj).isEmbedding.metrizableSpace

/-- Theorem C(3): `r_γ(x) → x` as `γ → ω₁`. -/
theorem skeleton_tendsto (x : K S) : Tendsto (fun γ => rK S γ x) atTop (𝓝 x) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun ξ => ?_)
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [eventually_gt_atTop ξ] with γ hγ
  show rMap γ x.1 ξ = x.1 ξ
  simp [rMap, hγ]

/-- Theorem C(3): `σ`-continuity of the skeleton along increasing sequences. -/
theorem skeleton_sigma (s : ℕ → Ω₁) (hs : Monotone s) (γ : Ω₁) (hγ : IsLUB (range s) γ)
    (x : K S) : Tendsto (fun n => rK S (s n) x) atTop (𝓝 (rK S γ x)) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun ξ => ?_)
  rw [nhds_discrete, tendsto_pure]
  rcases lt_or_ge ξ γ with h | h
  · obtain ⟨n, hn⟩ : ∃ n, ξ < s n := by
      by_contra! h'
      exact absurd (hγ.2 (by rintro _ ⟨m, rfl⟩; exact h' m)) (not_le.2 h)
    filter_upwards [eventually_ge_atTop n] with m hm
    show rMap (s m) x.1 ξ = rMap γ x.1 ξ
    simp [rMap, h, hn.trans_le (hs hm)]
  · refine Eventually.of_forall fun m => ?_
    have h1 : ¬ ξ < s m := not_lt.2 ((hγ.1 ⟨m, rfl⟩).trans h)
    show rMap (s m) x.1 ξ = rMap γ x.1 ξ
    simp [rMap, h1, not_lt.2 h]

/-! ## Theorem D: a `1`-complemented isometric copy of `C([0, ω₁])` -/

/-- `q(x)(γ) = x(γ + 1)`, i.e. `q(1_{[0,α) ∪ F}) = 1_{[0, α')}` with `α'` the predecessor. -/
def qMap (x : Cube) : Cube := fun γ => x (sc γ)

/-- Predecessor (identity on limits and `0`). -/
def pr (γ : Ω₁) : Ω₁ := ⟨Ordinal.pred γ.1, lt_of_le_of_lt (Ordinal.pred_le_self _) γ.2⟩

/-- `s(x)(γ) = x(γ - 1)`. -/
def sMap (x : Cube) : Cube := fun γ => x (pr γ)

theorem pr_mono : Monotone pr := fun _ b h =>
  Subtype.coe_le_coe.1 (Ordinal.pred_le_iff_le_succ.2
    ((Subtype.coe_le_coe.2 h).trans (Ordinal.self_le_succ_pred b.1)))

theorem pr_sc (γ : Ω₁) : pr (sc γ) = γ := Subtype.ext (by
  show Ordinal.pred (succ γ.1) = γ.1
  rw [Order.succ_eq_add_one, Ordinal.pred_add_one])

theorem qMap_mem {x : Cube} (hx : x ∈ K S) : qMap x ∈ L := fun _ _ h hδ =>
  true_of_le_sc S hx hδ (sc_mono h)

theorem sMap_mem {x : Cube} (hx : x ∈ L) : sMap x ∈ L := fun _ _ h hδ => hx (pr_mono h) hδ

theorem qMap_sMap (x : Cube) : qMap (sMap x) = x := funext fun γ => by
  simp only [qMap, sMap, pr_sc]

theorem continuous_qMap : Continuous qMap :=
  continuous_pi fun γ => continuous_apply (sc γ)

theorem continuous_sMap : Continuous sMap :=
  continuous_pi fun γ => continuous_apply (pr γ)

/-- The continuous surjection `q : K → [0, ω₁]`. -/
def qK : C(K S, I1) :=
  ⟨fun x => iotaHomeomorph.symm ⟨qMap x.1, qMap_mem S x.2⟩,
    iotaHomeomorph.symm.continuous.comp
      ((continuous_qMap.comp continuous_subtype_val).subtype_mk _)⟩

/-- The continuous section `s : [0, ω₁] → L ⊆ K`. -/
def sK : C(I1, K S) :=
  ⟨fun β => ⟨sMap (iota β).1, L_subset_K S (sMap_mem (iota β).2)⟩,
    ((continuous_sMap.comp (continuous_subtype_val.comp continuous_iota)).subtype_mk _)⟩

theorem sK_mem_L (β : I1) : (sK S β).1 ∈ L := sMap_mem (iota β).2

/-- Theorem D: `q ∘ s = id`. -/
theorem qK_sK (β : I1) : qK S (sK S β) = β := by
  have h : (⟨qMap (sK S β).1, qMap_mem S (sK S β).2⟩ : L) = iotaHomeomorph β := by
    apply Subtype.ext
    show qMap (sMap (iota β).1) = (iota β).1
    exact qMap_sMap _
  show iotaHomeomorph.symm ⟨qMap (sK S β).1, qMap_mem S (sK S β).2⟩ = β
  rw [h, Homeomorph.symm_apply_apply]

theorem qK_surjective : Function.Surjective (qK S) := fun β => ⟨sK S β, qK_sK S β⟩

/-- `J f = f ∘ q`. -/
def embJ : C(I1, ℝ) →L[ℝ] C(K S, ℝ) := compL (qK S)

/-- `P g = g ∘ s`. -/
def projP : C(K S, ℝ) →L[ℝ] C(I1, ℝ) := compL (sK S)

theorem projP_embJ : (projP S).comp (embJ S) = ContinuousLinearMap.id ℝ _ := by
  ext f β
  show f (qK S (sK S β)) = f β
  rw [qK_sK]

theorem norm_projP_le : ‖projP S‖ ≤ 1 := norm_compL_le _

/-- Theorem D: `J : C([0, ω₁]) → C(K)` is a linear isometry. -/
theorem isometry_embJ : Isometry (embJ S) := by
  refine AddMonoidHomClass.isometry_of_norm (embJ S) fun f => le_antisymm ?_ ?_
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_compL_le _))
  · calc ‖f‖ = ‖projP S (embJ S f)‖ := by
          rw [← ContinuousLinearMap.comp_apply, projP_embJ]
          rfl
      _ ≤ ‖projP S‖ * ‖embJ S f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖embJ S f‖ := mul_le_mul_of_nonneg_right (norm_projP_le S) (norm_nonneg _)
      _ = ‖embJ S f‖ := one_mul _

/-- Theorem D: `J ∘ P` is a norm-`≤ 1` projection of `C(K)` onto `J(C([0, ω₁]))`. -/
theorem projection_JP : ((embJ S).comp (projP S)).comp ((embJ S).comp (projP S)) =
      (embJ S).comp (projP S) ∧ ‖(embJ S).comp (projP S)‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (projP S), projP_embJ,
      ContinuousLinearMap.id_comp]
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (norm_compL_le _) (norm_nonneg _) (norm_projP_le S))

/-! ## Headline statement -/

/-- **Hájek–Russo Problem 5.10, first question, answered negatively.** For a fixed Ulam
splitting, `K` is a compact, scattered, Valdivia subspace of `{0,1}^{ω₁}` containing
`L ≅ [0, ω₁]` (`iotaHomeomorph`), and there is no bounded linear extension operator
`C(L) → C(K)`. -/
theorem hajek_russo_problem_5_10_part1 :
    IsCompact (K Λs) ∧ IsScattered (K Λs) ∧ IsValdivia (K Λs) ∧ L ⊆ K Λs ∧
      ¬ ∃ T : C(L, ℝ) →L[ℝ] C(K Λs, ℝ), IsExtOp (K Λs) T :=
  ⟨isCompact_K Λs, scattered Λs, valdivia Λs, L_subset_K Λs, no_extension Λs⟩

end

end HajekRussoValdiviaExtensionOperator
