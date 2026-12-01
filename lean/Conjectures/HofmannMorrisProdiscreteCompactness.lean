import Mathlib

/-!
# Compactly generated abelian prodiscrete groups (Hofmann–Morris, Questions 7 and 8)

K. H. Hofmann and S. A. Morris, *Pro-Lie groups: a survey with open problems*, Axioms 4 (2015),
Questions 7 and 8, ask whether a compactly generated abelian prodiscrete group without nontrivial
compact subgroups is discrete, and whether it is a finitely generated free abelian group.

## Definitions

* `IsProdiscrete G`: `G` is Hausdorff, the open subgroups form a neighbourhood basis of `0`, and
  `G` is complete for its group uniformity. For abelian groups this is equivalent to being a
  closed subgroup of a product of discrete groups; `isProdiscrete_of_isClosed_pi` proves the
  direction used to recognise examples.
* `IsCompactlyGenerated G`: some compact set generates `G` algebraically.
* `IsCompactFree G`: the only compact subgroup is `⊥`.

## Main results

* `structure_theorem`: a compactly generated abelian prodiscrete group is locally compact, has a
  largest compact subgroup `C`, this subgroup is open, and `G ≃ₜ+ C × (Fin r → ℤ)` for a unique `r`.
* `questions_7_8`: if moreover `G` is compact-free, then `G` is discrete and `G ≃ₜ+ (Fin r → ℤ)`
  for a unique `r`.

## Proof outline

Let `L` be the `ℤ`-module of continuous homomorphisms `G → ℤ`.
1. For an open subgroup `U`, `G ⧸ U` is finitely generated; its torsion-free quotient gives
   finitely many coordinates `χ i ∈ L` (`exists_coords`).
2. Completeness and an ultrafilter argument show that every `ℤ`-linear `ψ : L → ℤ` is evaluation
   at some point of `G` (`exists_realize`).
3. Restriction to a compact generating set `K` embeds `L` into `C(K, ℤ)`, which is free by
   Nöbeling's theorem. If `L` were not finitely generated, functionals supported on pairwise
   disjoint basis coordinates would produce `ψ` that no element of `⟨K⟩ = G` realises
   (`exists_escape`, `finite_contHom`).
4. With a basis of `L`, evaluation `G → ℤ^r` is a continuous split surjection whose kernel is the
   compact open maximal compact subgroup (`exists_split`).
-/

open Filter Topology Set Module

namespace HofmannMorrisProdiscreteCompactness

universe u v

section Defs

variable (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- An abelian topological group is prodiscrete if it is Hausdorff, has a neighbourhood basis of
`0` consisting of open subgroups, and is complete for its (two-sided) group uniformity. -/
structure IsProdiscrete : Prop where
  t2 : T2Space G
  hasBasis_openAddSubgroup :
    (𝓝 (0 : G)).HasBasis (fun U : AddSubgroup G => IsOpen (U : Set G)) (fun U => (U : Set G))
  complete : @CompleteSpace G (IsTopologicalAddGroup.rightUniformSpace G)

/-- Compactly generated in the sense of Hofmann–Morris (Definition 5.6): a compact subset
generates the group algebraically. -/
def IsCompactlyGenerated : Prop :=
  ∃ K : Set G, IsCompact K ∧ AddSubgroup.closure K = ⊤

/-- Compact-free: the trivial subgroup is the only compact subgroup. -/
def IsCompactFree : Prop :=
  ∀ H : AddSubgroup G, IsCompact (H : Set G) → H = ⊥

/-- The `ℤ`-module of continuous homomorphisms to the discrete group `ℤ`. -/
def contHom : Submodule ℤ (G →+ ℤ) where
  carrier := {φ | Continuous φ}
  add_mem' {a b} ha hb := by
    change Continuous fun g => a g + b g
    exact Continuous.add ha hb
  zero_mem' := by
    change Continuous fun _ : G => (0 : ℤ)
    exact continuous_const
  smul_mem' c φ hφ := by
    change Continuous fun g => c • φ g
    exact Continuous.const_smul hφ c

end Defs

section Core

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

omit [IsTopologicalAddGroup G] in
lemma contHom_continuous (φ : contHom G) : Continuous (φ : G →+ ℤ) := φ.2

omit [IsTopologicalAddGroup G] in
lemma mem_contHom {φ : G →+ ℤ} : φ ∈ contHom G ↔ Continuous φ := Iff.rfl

/-- A homomorphism to `ℤ` whose kernel contains an open subgroup is continuous. -/
lemma continuous_of_le_ker (φ : G →+ ℤ) {U : AddSubgroup G} (hU : IsOpen (U : Set G))
    (h : U ≤ φ.ker) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero, nhds_discrete ℤ, tendsto_pure]
  filter_upwards [hU.mem_nhds U.zero_mem] with g hg using (AddMonoidHom.mem_ker).1 (h hg)

omit [IsTopologicalAddGroup G] in
lemma isOpen_ker {φ : G →+ ℤ} (hφ : Continuous φ) : IsOpen (φ.ker : Set G) := by
  rw [AddMonoidHom.coe_ker]
  exact (isOpen_discrete ({0} : Set ℤ)).preimage hφ

/-- A continuous homomorphism to `ℤ` vanishes on every compact subgroup. -/
lemma eq_zero_of_isCompact {H : Type*} [AddCommGroup H] [TopologicalSpace H] (φ : H →+ ℤ)
    (hφ : Continuous φ) {D : AddSubgroup H} (hD : IsCompact (D : Set H)) {d : H} (hd : d ∈ D) :
    φ d = 0 := by
  by_contra hne
  have hfin : (φ '' (D : Set H)).Finite := (hD.image hφ).finite_of_discrete
  refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℤ) * φ d) ?_ ?_) hfin
  · intro a b hab
    exact_mod_cast mul_right_cancel₀ hne hab
  · intro n
    exact ⟨n • d, D.nsmul_mem hd n, by simp⟩

lemma nonarchimedean_of_hasBasis
    (h : (𝓝 (0 : G)).HasBasis (fun U : AddSubgroup G => IsOpen (U : Set G))
      (fun U => (U : Set G))) : NonarchimedeanAddGroup G :=
  { toIsTopologicalAddGroup := inferInstance
    is_nonarchimedean := fun V hV => by
      obtain ⟨U, hU, hUV⟩ := h.mem_iff.1 hV
      exact ⟨⟨U, hU⟩, hUV⟩ }

/-- The quotient by an open subgroup of a compactly generated group is finitely generated. -/
lemma fg_quotient {K : Set G} (hK : IsCompact K) (hgen : AddSubgroup.closure K = ⊤)
    {U : AddSubgroup G} (hU : IsOpen (U : Set G)) : AddGroup.FG (G ⧸ U) := by
  have hnhds : ∀ x ∈ K, {y : G | (y : G ⧸ U) = x} ∈ 𝓝 x := by
    intro x _
    have hopen : IsOpen {y : G | -y + x ∈ U} :=
      hU.preimage (continuous_neg.add continuous_const)
    have heq : {y : G | (y : G ⧸ U) = x} = {y : G | -y + x ∈ U} := by
      ext y
      exact QuotientAddGroup.eq
    rw [heq]
    exact hopen.mem_nhds (by simp)
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover _ hnhds
  have hfin : ((QuotientAddGroup.mk' U) '' K).Finite := by
    refine (t.finite_toSet.image (QuotientAddGroup.mk' U)).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 (hcover hk)
    exact ⟨x, hx, hkx.symm⟩
  refine AddGroup.fg_iff.2 ⟨_, ?_, hfin⟩
  rw [← AddMonoidHom.map_closure, hgen, ← AddMonoidHom.range_eq_map,
    AddMonoidHom.range_eq_top]
  exact QuotientAddGroup.mk'_surjective U

/-- Finite-level coordinates at an open subgroup `U`: homomorphisms `χ i` killing `U` that span
all such homomorphisms, are jointly surjective onto `ℤ^n`, and whose common kernel is covered by
finitely many cosets of `U`. -/
lemma exists_coords {K : Set G} (hK : IsCompact K) (hgen : AddSubgroup.closure K = ⊤)
    {U : AddSubgroup G} (hU : IsOpen (U : Set G)) :
    ∃ (n : ℕ) (χ : Fin n → (G →+ ℤ)), (∀ i, U ≤ (χ i).ker) ∧
      (∀ φ : G →+ ℤ, U ≤ φ.ker → ∃ a : Fin n → ℤ, φ = ∑ i, a i • χ i) ∧
      (∀ w : Fin n → ℤ, ∃ g : G, ∀ i, χ i g = w i) ∧
      (∃ S : Set G, S.Finite ∧ ∀ g : G, (∀ i, χ i g = 0) → ∃ s ∈ S, g - s ∈ U) := by
  have : AddGroup.FG (G ⧸ U) := fg_quotient hK hgen hU
  have : Module.Finite ℤ (G ⧸ U) := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ)
    (M := (G ⧸ U) ⧸ Submodule.torsion ℤ (G ⧸ U))
  let π : G →+ (G ⧸ U) ⧸ Submodule.torsion ℤ (G ⧸ U) :=
    (Submodule.torsion ℤ (G ⧸ U)).mkQ.toAddMonoidHom.comp (QuotientAddGroup.mk' U)
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective _).comp (QuotientAddGroup.mk'_surjective U)
  refine ⟨n, fun i => (b.coord i).toAddMonoidHom.comp π, ?_, ?_, ?_, ?_⟩
  · intro i g hg
    rw [AddMonoidHom.mem_ker]
    have h0 : (g : G ⧸ U) = 0 := (QuotientAddGroup.eq_zero_iff g).2 hg
    show b.coord i (π g) = 0
    simp [π, h0]
  · intro φ hφ
    let φ₁ : G ⧸ U →+ ℤ := QuotientAddGroup.lift U φ hφ
    have hT : Submodule.torsion ℤ (G ⧸ U) ≤ LinearMap.ker φ₁.toIntLinearMap := by
      intro q hq
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff q).1 hq
      have h1 : (a : ℤ) * φ₁ q = 0 := by
        have := congrArg φ₁ ha
        rw [Submonoid.smul_def, map_zsmul, map_zero, smul_eq_mul] at this
        exact this
      have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
      rw [LinearMap.mem_ker]
      exact (mul_eq_zero.1 h1).resolve_left ha0
    let φ₂ := (Submodule.torsion ℤ (G ⧸ U)).liftQ φ₁.toIntLinearMap hT
    refine ⟨fun i => φ₂ (b i), ?_⟩
    ext g
    have hg : φ g = φ₂ (π g) := by
      simp [φ₂, π, φ₁]
    rw [hg, ← b.sum_repr (π g), map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Basis.coord_apply, mul_comm]
  · intro w
    obtain ⟨g, hg⟩ := hπ (b.equivFun.symm w)
    refine ⟨g, fun i => ?_⟩
    show b.coord i (π g) = w i
    rw [hg, Basis.coord_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  · have : Module.Finite ℤ (Submodule.torsion ℤ (G ⧸ U)) := IsNoetherian.finite ℤ _
    have : Finite (Submodule.torsion ℤ (G ⧸ U)) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    let lift : G ⧸ U → G := Function.surjInv (QuotientAddGroup.mk'_surjective U)
    refine ⟨Set.range (fun t : Submodule.torsion ℤ (G ⧸ U) => lift t), Set.finite_range _, ?_⟩
    intro g hg
    have hπg : π g = 0 := b.forall_coord_eq_zero_iff.1 hg
    have hmem : (g : G ⧸ U) ∈ Submodule.torsion ℤ (G ⧸ U) :=
      (Submodule.Quotient.mk_eq_zero _).1 hπg
    refine ⟨lift (g : G ⧸ U), ⟨⟨_, hmem⟩, rfl⟩, ?_⟩
    have hl : ((lift (g : G ⧸ U) : G) : G ⧸ U) = g :=
      Function.surjInv_eq (QuotientAddGroup.mk'_surjective U) _
    have := QuotientAddGroup.eq.1 hl
    rwa [neg_add_eq_sub] at this

/-- Completeness realises every `ℤ`-linear functional on `contHom G` as evaluation at a point. -/
theorem exists_realize (hP : IsProdiscrete G) {K : Set G} (hK : IsCompact K)
    (hgen : AddSubgroup.closure K = ⊤) (ψ : contHom G →ₗ[ℤ] ℤ) :
    ∃ x : G, ∀ φ : contHom G, (φ : G →+ ℤ) x = ψ φ := by
  let _ := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace G := hP.complete
  have hbasis := hP.hasBasis_openAddSubgroup
  let S : {U : AddSubgroup G // IsOpen (U : Set G)} → Set G := fun U =>
    {g | ∀ φ : contHom G, U.1 ≤ (φ : G →+ ℤ).ker → (φ : G →+ ℤ) g = ψ φ}
  have hS_ne : ∀ U, (S U).Nonempty := by
    rintro ⟨U, hU⟩
    obtain ⟨n, χ, hχU, hrep, hsurj, -⟩ := exists_coords hK hgen hU
    have hχc : ∀ i, χ i ∈ contHom G := fun i => continuous_of_le_ker _ hU (hχU i)
    obtain ⟨g, hg⟩ := hsurj fun i => ψ ⟨χ i, hχc i⟩
    refine ⟨g, fun φ hφ => ?_⟩
    obtain ⟨a, ha⟩ := hrep φ hφ
    have h1 : (φ : G →+ ℤ) g = ∑ i, a i * ψ ⟨χ i, hχc i⟩ := by
      rw [ha]
      simp [hg]
    have h2 : ψ φ = ∑ i, a i * ψ ⟨χ i, hχc i⟩ := by
      have hφeq : φ = ∑ i, a i • (⟨χ i, hχc i⟩ : contHom G) := by
        apply Subtype.ext
        rw [ha, Submodule.coe_sum]
        simp
      rw [hφeq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [h1, h2]
  have hdir : Directed (· ≥ ·) fun U => 𝓟 (S U) := by
    rintro ⟨U, hU⟩ ⟨V, hV⟩
    refine ⟨⟨U ⊓ V, by rw [AddSubgroup.coe_inf]; exact hU.inter hV⟩, ?_, ?_⟩
    · exact principal_mono.2 fun g hg φ hφ => hg φ (inf_le_left.trans hφ)
    · exact principal_mono.2 fun g hg φ hφ => hg φ (inf_le_right.trans hφ)
  have : Nonempty {U : AddSubgroup G // IsOpen (U : Set G)} :=
    ⟨⟨⊤, by rw [AddSubgroup.coe_top]; exact isOpen_univ⟩⟩
  have hne : (⨅ U, 𝓟 (S U)).NeBot :=
    iInf_neBot_of_directed' hdir fun U => principal_neBot_iff.2 (hS_ne U)
  let F : Ultrafilter G := Ultrafilter.of (⨅ U, 𝓟 (S U))
  have hSF : ∀ U, S U ∈ (F : Filter G) := fun U =>
    Ultrafilter.of_le _ (mem_iInf_of_mem U (mem_principal_self _))
  have hcauchy : Cauchy (F : Filter G) := by
    refine ⟨F.neBot, ?_⟩
    rw [uniformity_eq_comap_nhds_zero G, (hbasis.comap _).ge_iff]
    intro U hU
    obtain ⟨n, χ, hχU, -, -, T, hTfin, hcov⟩ := exists_coords hK hgen hU
    obtain ⟨g₀, hg₀⟩ := hS_ne ⟨U, hU⟩
    have hsub : S ⟨U, hU⟩ ⊆ ⋃ s ∈ T, {g | g - (g₀ + s) ∈ U} := by
      intro g hg
      have hχ0 : ∀ i, χ i (g - g₀) = 0 := by
        intro i
        have hc : χ i ∈ contHom G := continuous_of_le_ker _ hU (hχU i)
        rw [map_sub]
        have e1 := hg ⟨χ i, hc⟩ (hχU i)
        have e2 := hg₀ ⟨χ i, hc⟩ (hχU i)
        simp only at e1 e2
        rw [e1, e2, sub_self]
      obtain ⟨s, hs, hgs⟩ := hcov _ hχ0
      refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
      show g - (g₀ + s) ∈ U
      rwa [sub_sub] at hgs
    obtain ⟨s, -, hs⟩ := (Ultrafilter.finite_biUnion_mem_iff hTfin).1
      (mem_of_superset (hSF _) hsub)
    refine mem_of_superset (prod_mem_prod hs hs) ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [mem_preimage] at ha hb ⊢
    have := U.sub_mem hb ha
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
  refine ⟨x, fun φ => ?_⟩
  have hker : IsOpen ((φ : G →+ ℤ).ker : Set G) := isOpen_ker (contHom_continuous φ)
  have hnb : (φ : G →+ ℤ) ⁻¹' {(φ : G →+ ℤ) x} ∈ (F : Filter G) :=
    hx (((isOpen_discrete ({(φ : G →+ ℤ) x} : Set ℤ)).preimage (contHom_continuous φ)).mem_nhds (mem_singleton _))
  obtain ⟨g, hg1, hg2⟩ := Ultrafilter.nonempty_of_mem (inter_mem hnb (hSF ⟨_, hker⟩))
  have hg1' : (φ : G →+ ℤ) g = (φ : G →+ ℤ) x := hg1
  exact hg1'.symm.trans (hg2 φ le_rfl)

/-- If `contHom G` is not finitely generated, there is a functional on it that grows faster than
every bounded multiple of the sup-norm on `K`. -/
theorem exists_escape (hP : IsProdiscrete G) {K : Set G} (hK : IsCompact K)
    (hgen : AddSubgroup.closure K = ⊤) (hnot : ¬ Module.Finite ℤ (contHom G)) :
    ∃ ψ : contHom G →ₗ[ℤ] ℤ, ∀ m : ℕ, ∃ φ : contHom G, ∃ B : ℤ,
      (∀ k ∈ K, |(φ : G →+ ℤ) k| ≤ B) ∧ (m : ℤ) * B < |ψ φ| := by
  classical
  have : T2Space G := hP.t2
  have : NonarchimedeanAddGroup G := nonarchimedean_of_hasBasis hP.hasBasis_openAddSubgroup
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Module.Free ℤ (LocallyConstant K ℤ) := LocallyConstant.freeOfProfinite (Profinite.of K)
  let ρ : contHom G →+ LocallyConstant K ℤ :=
    { toFun := fun φ => ⟨fun k => (φ : G →+ ℤ) k,
        (IsLocallyConstant.iff_continuous _).2 ((contHom_continuous φ).comp continuous_subtype_val)⟩
      map_zero' := by ext k; simp
      map_add' := fun φ φ' => by ext k; simp }
  let ρL : contHom G →ₗ[ℤ] LocallyConstant K ℤ := ρ.toIntLinearMap
  have hρ : ∀ φ : contHom G, ∀ k : K, ρ φ k = (φ : G →+ ℤ) k := fun _ _ => rfl
  have hρinj : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero ρ).2 fun φ hφ => ?_
    have hK0 : ∀ k ∈ K, k ∈ (φ : G →+ ℤ).ker := fun k hk => by
      have := congrArg (fun f : LocallyConstant K ℤ => f ⟨k, hk⟩) hφ
      simp only [hρ, LocallyConstant.coe_zero, Pi.zero_apply] at this
      exact (AddMonoidHom.mem_ker).2 this
    have hle : AddSubgroup.closure K ≤ (φ : G →+ ℤ).ker := (AddSubgroup.closure_le _).2 hK0
    rw [hgen] at hle
    exact Subtype.ext (AddMonoidHom.ext fun g => (AddMonoidHom.mem_ker).1 (hle (AddSubgroup.mem_top g)))
  let b := Module.Free.chooseBasis ℤ (LocallyConstant K ℤ)
  have hnew : ∀ F : Finset (Module.Free.ChooseBasisIndex ℤ (LocallyConstant K ℤ)),
      ∃ φ : contHom G, φ ≠ 0 ∧ ∀ β ∈ F, b.repr (ρ φ) β = 0 := by
    intro F
    by_contra hcon
    push Not at hcon
    let f : contHom G →ₗ[ℤ] (F → ℤ) :=
      LinearMap.pi fun β => (Finsupp.lapply β.1) ∘ₗ (b.repr.toLinearMap ∘ₗ ρL)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro φ hφ
      by_contra hne
      obtain ⟨β, hβ, hβne⟩ := hcon φ hne
      apply hβne
      have := congrFun (LinearMap.mem_ker.1 hφ) ⟨β, hβ⟩
      simpa [f, ρL] using this
    exact hnot (Module.Finite.of_injective f hf)
  obtain ⟨f, hf0, hfr⟩ := exists_seq_of_forall_finset_exists (fun φ : contHom G => φ ≠ 0)
    (fun φ φ' => ∀ β ∈ (b.repr (ρ φ)).support, b.repr (ρ φ') β = 0)
    (fun s _ => by
      obtain ⟨φ, hφ, hφF⟩ := hnew (s.biUnion fun φ => (b.repr (ρ φ)).support)
      exact ⟨φ, hφ, fun φ' hφ' β hβ => hφF β (Finset.mem_biUnion.2 ⟨φ', hφ', hβ⟩)⟩)
  have hsupp : ∀ n, (b.repr (ρ (f n))).support.Nonempty := fun n => by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hf0 n (hρinj ((b.repr.map_eq_zero_iff.1 h).trans (map_zero ρ).symm))
  choose β hβ using hsupp
  have hvan : ∀ m n, m ≠ n → b.repr (ρ (f n)) (β m) = 0 := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hfr m n h (β m) (hβ m)
    · by_contra hne
      exact (Finsupp.mem_support_iff.1 (hβ m)) (hfr n m h (β m) (Finsupp.mem_support_iff.2 hne))
  have hβinj : Function.Injective β := by
    intro m n hmn
    by_contra hne
    have := hvan m n hne
    rw [hmn] at this
    exact (Finsupp.mem_support_iff.1 (hβ n)) this
  have hbound : ∀ φ : contHom G, ∃ B : ℤ, 0 ≤ B ∧ ∀ k ∈ K, |(φ : G →+ ℤ) k| ≤ B := by
    intro φ
    have hc : Continuous fun k => |(φ : G →+ ℤ) k| :=
      (continuous_of_discreteTopology (f := fun z : ℤ => |z|)).comp (contHom_continuous φ)
    have hfin : ((fun k => |(φ : G →+ ℤ) k|) '' K).Finite := (hK.image hc).finite_of_discrete
    obtain ⟨B, hB⟩ := hfin.bddAbove
    exact ⟨max B 0, le_max_right _ _, fun k hk => (hB ⟨k, hk, rfl⟩).trans (le_max_left _ _)⟩
  choose Bf hBf0 hBf using hbound
  let N : ℕ → ℤ := fun n => (n : ℤ) * Bf (f n) + 1
  let c := Function.extend β N 0
  let ψ : contHom G →ₗ[ℤ] ℤ := (b.constr ℤ c) ∘ₗ ρL
  refine ⟨ψ, fun m => ⟨f m, Bf (f m), hBf (f m), ?_⟩⟩
  have hψ : ψ (f m) = b.repr (ρ (f m)) (β m) * N m := by
    show b.constr ℤ c (ρ (f m)) = _
    rw [Basis.constr_apply, Finsupp.sum, Finset.sum_eq_single (β m)]
    · simp [c, hβinj.extend_apply]
    · intro γ hγ hne
      by_cases hr : ∃ k, β k = γ
      · obtain ⟨k, rfl⟩ := hr
        have hkm : k ≠ m := fun h => hne (h ▸ rfl)
        exact absurd (hvan k m hkm) (Finsupp.mem_support_iff.1 hγ)
      · simp [c, Function.extend_apply' _ _ _ hr]
    · intro h
      exact absurd (hβ m) h
  rw [hψ, abs_mul]
  have hr : 1 ≤ |b.repr (ρ (f m)) (β m)| :=
    Int.one_le_abs (Finsupp.mem_support_iff.1 (hβ m))
  have hB0 := hBf0 (f m)
  have hNpos : 0 < N m := by
    simp only [N]
    positivity
  rw [abs_of_pos hNpos]
  calc (m : ℤ) * Bf (f m) < N m := by simp only [N]; linarith
    _ = 1 * N m := (one_mul _).symm
    _ ≤ |b.repr (ρ (f m)) (β m)| * N m := mul_le_mul_of_nonneg_right hr hNpos.le

/-- The continuous dual `contHom G` is finitely generated. -/
theorem finite_contHom (hP : IsProdiscrete G) {K : Set G} (hK : IsCompact K)
    (hgen : AddSubgroup.closure K = ⊤) : Module.Finite ℤ (contHom G) := by
  by_contra hnot
  obtain ⟨ψ, hψ⟩ := exists_escape hP hK hgen hnot
  obtain ⟨x, hx⟩ := exists_realize hP hK hgen ψ
  have hbd : ∀ y : G, ∃ m : ℕ, ∀ φ : contHom G, ∀ B : ℤ,
      (∀ k ∈ K, |(φ : G →+ ℤ) k| ≤ B) → |(φ : G →+ ℤ) y| ≤ m * B := by
    intro y
    have hy : y ∈ AddSubgroup.closure K := by
      rw [hgen]
      exact AddSubgroup.mem_top y
    induction hy using AddSubgroup.closure_induction with
    | mem k hk => exact ⟨1, fun φ B hB => by simpa using hB k hk⟩
    | zero => exact ⟨0, fun φ B _ => by simp⟩
    | add a c _ _ ha hc =>
      obtain ⟨m₁, h₁⟩ := ha
      obtain ⟨m₂, h₂⟩ := hc
      refine ⟨m₁ + m₂, fun φ B hB => ?_⟩
      rw [map_add]
      push_cast
      calc |(φ : G →+ ℤ) a + (φ : G →+ ℤ) c|
          ≤ |(φ : G →+ ℤ) a| + |(φ : G →+ ℤ) c| := abs_add_le _ _
        _ ≤ m₁ * B + m₂ * B := add_le_add (h₁ φ B hB) (h₂ φ B hB)
        _ = (m₁ + m₂) * B := by ring
    | neg a _ ha =>
      obtain ⟨m, h⟩ := ha
      exact ⟨m, fun φ B hB => by rw [map_neg, abs_neg]; exact h φ B hB⟩
  obtain ⟨m, hm⟩ := hbd x
  obtain ⟨φ, B, hB, hlt⟩ := hψ m
  have := hm φ B hB
  rw [hx φ] at this
  exact absurd this (not_le.2 hlt)

/-- Torsion-freeness of `contHom G`. -/
instance contHom_isTorsionFree : Module.IsTorsionFree ℤ (contHom G) :=
  Function.Injective.moduleIsTorsionFree (fun φ : contHom G => ((φ : G →+ ℤ) : G → ℤ))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h)) (fun _ _ => rfl)

/-- Evaluation against a basis of `contHom G`: a continuous surjection `G → ℤ^r` whose kernel is
a compact open subgroup containing every compact subgroup. -/
theorem exists_split (hP : IsProdiscrete G) {K : Set G} (hK : IsCompact K)
    (hgen : AddSubgroup.closure K = ⊤) :
    ∃ (r : ℕ) (e : G →+ (Fin r → ℤ)), Continuous e ∧ Function.Surjective e ∧
      IsOpen (e.ker : Set G) ∧ IsCompact (e.ker : Set G) ∧
      ∀ D : AddSubgroup G, IsCompact (D : Set G) → D ≤ e.ker := by
  have : Module.Finite ℤ (contHom G) := finite_contHom hP hK hgen
  obtain ⟨r, bL⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := contHom G)
  let e : G →+ (Fin r → ℤ) := AddMonoidHom.pi fun i => (bL i : G →+ ℤ)
  have he_apply : ∀ g i, e g i = (bL i : G →+ ℤ) g := fun _ _ => rfl
  have he : Continuous e := continuous_pi fun i => contHom_continuous (bL i)
  have hsurj : Function.Surjective e := by
    intro w
    obtain ⟨x, hx⟩ := exists_realize hP hK hgen (bL.constr ℤ w)
    exact ⟨x, funext fun i => by rw [he_apply, hx, Basis.constr_basis]⟩
  have hker : ∀ φ : contHom G, e.ker ≤ (φ : G →+ ℤ).ker := by
    intro φ g hg
    rw [AddMonoidHom.mem_ker] at hg ⊢
    have hgi : ∀ i, (bL i : G →+ ℤ) g = 0 := fun i => by rw [← he_apply, hg]; rfl
    rw [← bL.sum_repr φ, Submodule.coe_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Submodule.coe_smul, AddMonoidHom.smul_apply, hgi, smul_zero]
  have hopen : IsOpen (e.ker : Set G) := by
    rw [AddMonoidHom.coe_ker]
    exact (isOpen_discrete ({0} : Set (Fin r → ℤ))).preimage he
  refine ⟨r, e, he, hsurj, hopen, ?_, ?_⟩
  · let _ := IsTopologicalAddGroup.rightUniformSpace G
    have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
    have : CompleteSpace G := hP.complete
    have hclosed : IsClosed (e.ker : Set G) := AddSubgroup.isClosed_of_isOpen _ hopen
    refine isCompact_iff_totallyBounded_isComplete.2 ⟨?_, hclosed.isComplete⟩
    rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
    intro V hV
    obtain ⟨U, hU, hUV⟩ := hP.hasBasis_openAddSubgroup.mem_iff.1 hV
    obtain ⟨n, χ, hχU, -, -, S, hSfin, hcov⟩ := exists_coords hK hgen hU
    refine ⟨S, hSfin, fun c hc => ?_⟩
    have hχ0 : ∀ i, χ i c = 0 := fun i =>
      (AddMonoidHom.mem_ker).1 (hker ⟨χ i, continuous_of_le_ker _ hU (hχU i)⟩ hc)
    obtain ⟨s, hs, hcs⟩ := hcov c hχ0
    refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    exact hUV hcs
  · intro D hD d hd
    rw [AddMonoidHom.mem_ker]
    funext i
    exact eq_zero_of_isCompact (bL i : G →+ ℤ) (contHom_continuous (bL i)) hD hd

/-- A continuous split of a continuous surjection onto a discrete `ℤ^r`. -/
noncomputable def splitEquiv {r : ℕ} (e : G →+ (Fin r → ℤ)) (he : Continuous e)
    (hsurj : Function.Surjective e) : G ≃ₜ+ e.ker × (Fin r → ℤ) := by
  classical
  let g : Fin r → G := fun i => Function.surjInv hsurj (Pi.single i 1)
  have hg : ∀ i, e (g i) = Pi.single i 1 := fun i => Function.surjInv_eq hsurj _
  let s : (Fin r → ℤ) →+ G :=
    { toFun := fun v => ∑ i, v i • g i
      map_zero' := by simp
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib] }
  have hs : ∀ v, s v = ∑ i, v i • g i := fun _ => rfl
  have hes : ∀ v, e (s v) = v := by
    intro v
    funext j
    rw [hs, map_sum, Finset.sum_apply]
    simp [hg, Pi.single_apply]
  have hmem : ∀ x : G, x - s (e x) ∈ e.ker := fun x => by
    rw [AddMonoidHom.mem_ker, map_sub, hes, sub_self]
  have hsc : Continuous s := continuous_of_discreteTopology
  exact
    { toFun := fun x => (⟨x - s (e x), hmem x⟩, e x)
      invFun := fun p => (p.1 : G) + s p.2
      left_inv := fun x => by simp
      right_inv := by
        rintro ⟨⟨c, hc⟩, v⟩
        have hc' : e c = 0 := (AddMonoidHom.mem_ker).1 hc
        have hev : e (c + s v) = v := by rw [map_add, hc', hes, zero_add]
        refine Prod.ext (Subtype.ext ?_) hev
        show c + s v - s (e (c + s v)) = c
        rw [hev, add_sub_cancel_right]
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (map_add e x y)
        show x + y - s (e (x + y)) = (x - s (e x)) + (y - s (e y))
        rw [map_add e, map_add s]
        abel
      continuous_toFun :=
        ((continuous_id.sub (hsc.comp he)).subtype_mk _).prodMk he
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_fst).add (hsc.comp continuous_snd) }

/-- The free rank in a decomposition `D × ℤ^r` with `D` compact is determined by the group. -/
lemma rank_le_of_equiv {D₁ D₂ : Type*} [AddCommGroup D₁] [TopologicalSpace D₁] [CompactSpace D₁]
    [AddCommGroup D₂] [TopologicalSpace D₂] {r s : ℕ}
    (f : D₁ × (Fin r → ℤ) ≃ₜ+ D₂ × (Fin s → ℤ)) : s ≤ r := by
  have hzero : ∀ c : D₁, (f (c, 0)).2 = 0 := by
    intro c
    funext j
    let χ : D₁ →+ ℤ := (Pi.evalAddMonoidHom (fun _ : Fin s => ℤ) j).comp
      ((AddMonoidHom.snd D₂ (Fin s → ℤ)).comp
        (f.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inl D₁ (Fin r → ℤ))))
    have hχ : Continuous χ := (continuous_apply j).comp
      (continuous_snd.comp (f.continuous_toFun.comp (continuous_id.prodMk continuous_const)))
    exact eq_zero_of_isCompact χ hχ (D := ⊤) (by simpa using isCompact_univ)
      (AddSubgroup.mem_top c)
  let h : (Fin r → ℤ) →+ (Fin s → ℤ) :=
    (AddMonoidHom.snd D₂ (Fin s → ℤ)).comp
      (f.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inr D₁ (Fin r → ℤ)))
  have hsurj : Function.Surjective h := by
    intro w
    obtain ⟨⟨c, v⟩, hcv⟩ := f.surjective (0, w)
    refine ⟨v, ?_⟩
    have hadd : f (c, v) = f (c, 0) + f (0, v) := by
      rw [← map_add]
      simp
    have h2 := congrArg Prod.snd hcv
    rw [hadd, Prod.snd_add, hzero, zero_add] at h2
    exact h2
  have := LinearMap.finrank_range_le h.toIntLinearMap
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at this
  simpa using this

lemma rank_eq_of_addEquiv {r s : ℕ} (f : (Fin s → ℤ) ≃+ (Fin r → ℤ)) : s = r := by
  simpa using f.toIntLinearEquiv.finrank_eq

/-- **Main theorem.** A compactly generated abelian prodiscrete group is locally compact; its
largest compact subgroup `C` is open; and `G ≃ₜ+ C × ℤ^r` for a unique `r`. -/
theorem structure_theorem (hP : IsProdiscrete G) (hcg : IsCompactlyGenerated G) :
    LocallyCompactSpace G ∧
      ∃ (C : AddSubgroup G) (r : ℕ), IsCompact (C : Set G) ∧ IsOpen (C : Set G) ∧
        (∀ D : AddSubgroup G, IsCompact (D : Set G) → D ≤ C) ∧
        Nonempty (G ≃ₜ+ C × (Fin r → ℤ)) ∧
        ∀ (D : Type v) [AddCommGroup D] [TopologicalSpace D] [CompactSpace D] (s : ℕ),
          Nonempty (G ≃ₜ+ D × (Fin s → ℤ)) → s = r := by
  obtain ⟨K, hK, hgen⟩ := hcg
  obtain ⟨r, e, he, hsurj, hopen, hcpt, hmax⟩ := exists_split hP hK hgen
  refine ⟨hcpt.locallyCompactSpace_of_mem_nhds_of_addGroup (hopen.mem_nhds e.ker.zero_mem),
    e.ker, r, hcpt, hopen, hmax, ⟨splitEquiv e he hsurj⟩, ?_⟩
  intro D _ _ _ s ⟨f⟩
  have : CompactSpace e.ker := isCompact_iff_compactSpace.1 hcpt
  let Φ := splitEquiv e he hsurj
  exact le_antisymm (rank_le_of_equiv (Φ.symm.trans f)) (rank_le_of_equiv (Φ.symm.trans f).symm)

/-- **Questions 7 and 8 (Hofmann–Morris).** A compactly generated compact-free abelian
prodiscrete group is discrete and isomorphic, topologically and algebraically, to `ℤ^r` for a
unique `r`. -/
theorem questions_7_8 (hP : IsProdiscrete G) (hcg : IsCompactlyGenerated G)
    (hcf : IsCompactFree G) :
    DiscreteTopology G ∧ (∃! r : ℕ, Nonempty (G ≃ₜ+ (Fin r → ℤ))) ∧
      (∃! r : ℕ, Nonempty (G ≃+ (Fin r → ℤ))) := by
  obtain ⟨K, hK, hgen⟩ := hcg
  obtain ⟨r, e, he, hsurj, hopen, hcpt, -⟩ := exists_split hP hK hgen
  have hbot : e.ker = ⊥ := hcf _ hcpt
  have hdisc : DiscreteTopology G := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    rw [hbot, AddSubgroup.coe_bot] at hopen
    exact hopen
  have hinj : Function.Injective e := (AddMonoidHom.ker_eq_bot_iff e).1 hbot
  let Ψ : G ≃ₜ+ (Fin r → ℤ) :=
    { AddEquiv.ofBijective e ⟨hinj, hsurj⟩ with
      continuous_toFun := he
      continuous_invFun := continuous_of_discreteTopology }
  refine ⟨hdisc, ⟨r, ⟨Ψ⟩, fun s ⟨f⟩ => ?_⟩, ⟨r, ⟨Ψ.toAddEquiv⟩, fun s ⟨f⟩ => ?_⟩⟩
  · exact rank_eq_of_addEquiv (f.symm.trans Ψ).toAddEquiv
  · exact rank_eq_of_addEquiv (f.symm.trans Ψ.toAddEquiv)

end Core

section Bridge

variable {ι : Type v} {A : ι → Type u} [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]
  [∀ i, DiscreteTopology (A i)]

/-- A closed subgroup of a product of discrete abelian groups is prodiscrete. -/
theorem isProdiscrete_of_isClosed_pi (H : AddSubgroup (∀ i, A i))
    (hH : IsClosed (H : Set (∀ i, A i))) : IsProdiscrete H := by
  classical
  let cyl : Set ι → AddSubgroup H := fun I =>
    { carrier := {x : H | ∀ i ∈ I, (x : ∀ i, A i) i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb i hi => by
        have h1 : (a : ∀ i, A i) i = 0 := ha i hi
        have h2 : (b : ∀ i, A i) i = 0 := hb i hi
        simp [h1, h2]
      neg_mem' := fun {a} ha i hi => by
        have h1 : (a : ∀ i, A i) i = 0 := ha i hi
        simp [h1] }
  have hcyl : ∀ I : Set ι, I.Finite → IsOpen (cyl I : Set H) := by
    intro I hI
    have heq : (cyl I : Set H) = ⋂ i ∈ I, {x : H | (x : ∀ i, A i) i = 0} := by
      ext x
      simp [cyl]
    rw [heq]
    exact hI.isOpen_biInter fun i _ =>
      (isOpen_discrete ({0} : Set (A i))).preimage ((continuous_apply i).comp continuous_subtype_val)
  have hnbhd : ∀ (a : ∀ i, A i), ∀ u ∈ 𝓝 a, ∃ I : Set ι, I.Finite ∧
      ∀ x : ∀ i, A i, (∀ i ∈ I, x i = a i) → x ∈ u := by
    intro a u hu
    rw [nhds_pi, Filter.mem_pi] at hu
    obtain ⟨I, hI, t, ht, hIt⟩ := hu
    exact ⟨I, hI, fun x hx => hIt fun i hi => by rw [hx i hi]; exact mem_of_mem_nhds (ht i)⟩
  refine ⟨inferInstance, ⟨fun W => ⟨fun hW => ?_, fun ⟨U, hU, hUW⟩ =>
    mem_of_superset (hU.mem_nhds U.zero_mem) hUW⟩⟩, ?_⟩
  · obtain ⟨u, hu, huW⟩ := (mem_nhds_induced Subtype.val _ W).1 hW
    obtain ⟨I, hI, hIu⟩ := hnbhd _ u hu
    exact ⟨cyl I, hcyl I hI, fun x hx => huW (hIu _ fun i hi => hx i hi)⟩
  · let _ := IsTopologicalAddGroup.rightUniformSpace H
    have : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
    refine ⟨fun {F} hF => ?_⟩
    have hconst : ∀ i, ∃ a : A i, {x : H | (x : ∀ i, A i) i = a} ∈ F := by
      intro i
      have hV : (cyl {i} : Set H) ∈ 𝓝 (0 : H) :=
        (hcyl {i} (finite_singleton i)).mem_nhds (cyl {i}).zero_mem
      have hD : {p : H × H | p.2 - p.1 ∈ cyl {i}} ∈ F ×ˢ F := by
        refine hF.2 ?_
        rw [uniformity_eq_comap_nhds_zero H]
        exact preimage_mem_comap hV
      obtain ⟨t, htF, htD⟩ := mem_prod_self_iff.1 hD
      obtain ⟨x₀, hx₀⟩ := hF.1.nonempty_of_mem htF
      refine ⟨(x₀ : ∀ i, A i) i, mem_of_superset htF fun y hy => ?_⟩
      have h : ((y - x₀ : H) : ∀ i, A i) i = 0 := htD (mk_mem_prod hx₀ hy) i (mem_singleton i)
      rw [AddSubgroup.coe_sub, Pi.sub_apply, sub_eq_zero] at h
      exact h
    choose a ha using hconst
    have hfin : ∀ I : Set ι, I.Finite → {x : H | ∀ i ∈ I, (x : ∀ i, A i) i = a i} ∈ F := by
      intro I hI
      have heq : {x : H | ∀ i ∈ I, (x : ∀ i, A i) i = a i} =
          ⋂ i ∈ I, {x : H | (x : ∀ i, A i) i = a i} := by
        ext x
        simp
      rw [heq]
      exact (biInter_mem hI).2 fun i _ => ha i
    have haH : a ∈ H := by
      have hcl : a ∈ closure (H : Set (∀ i, A i)) := by
        refine mem_closure_iff_nhds.2 fun u hu => ?_
        obtain ⟨I, hI, hIu⟩ := hnbhd a u hu
        obtain ⟨x, hx⟩ := hF.1.nonempty_of_mem (hfin I hI)
        exact ⟨x, hIu x hx, x.2⟩
      exact hH.closure_subset hcl
    refine ⟨⟨a, haH⟩, ?_⟩
    intro W hW
    obtain ⟨u, hu, huW⟩ := (mem_nhds_induced Subtype.val _ W).1 hW
    obtain ⟨I, hI, hIu⟩ := hnbhd a u hu
    exact mem_of_superset (hfin I hI) fun x hx => huW (hIu x hx)

end Bridge

end HofmannMorrisProdiscreteCompactness
