import Mathlib

/-!
# Akhlaghi–Madanha Conjecture 1 is false

Z. Akhlaghi and S. Y. Madanha (arXiv:2609.39290v3) define the common non-zero graph
`Γ_nv(G)` of a finite group `G`: its vertices are the non-linear irreducible complex
characters of `G`, and distinct `χ₁, χ₂` are adjacent iff `χ₁(g) χ₂(g) ≠ 0` for some
vanishing element `g` (an element at which some irreducible character is zero).

Conjecture 1 asserts that if `G` is non-abelian and `Γ_nv(G)` is triangle-free, then
`Γ_nv(G)` has at most one edge. We show that `G = S₃ × S₃` is a counterexample:
`Γ_nv(S₃ × S₃)` is triangle-free with exactly two edges.

Irreducible characters are defined through Mathlib's representation theory: `χ` is an
irreducible character iff `χ = Representation.character ρ` (so `χ g = trace (ρ g)`) for an
irreducible (`Representation.IsIrreducible`) finite-dimensional complex representation `ρ`.
For `S₃ × S₃` we construct nine explicit representations (outer tensor products of the
trivial, sign and standard representations of `S₃`), prove irreducibility from the norm-one
criterion, and prove that every irreducible character is one of them, using Schur
orthogonality (`Representation.char_orthonormal`) and the column relation
`∑ χ(1) χ(g) = |G| [g = 1]`.
-/

open Representation Module

namespace AkhlaghiMadanha

section Defs

variable (G : Type) [Group G]

/-- `χ` is an irreducible complex character of `G`: `χ g = LinearMap.trace ℂ V (ρ g)` for an
irreducible finite-dimensional complex representation `ρ` of `G` on `V`. -/
def IsIrrChar (χ : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ ρ.character = χ

/-- `g` is a vanishing element of `G`: some irreducible character vanishes at `g`. -/
def IsVanishing (g : G) : Prop :=
  ∃ χ : G → ℂ, IsIrrChar G χ ∧ χ g = 0

/-- The non-linear irreducible characters of `G` (those with `χ 1 ≠ 1`). -/
def NonlinearIrr : Type :=
  {χ : G → ℂ // IsIrrChar G χ ∧ χ 1 ≠ 1}

/-- The common non-zero graph `Γ_nv(G)`: distinct non-linear irreducible characters
`χ₁, χ₂` are adjacent iff `χ₁ g ≠ 0` and `χ₂ g ≠ 0` for some vanishing element `g`. -/
def commonNonZeroGraph : SimpleGraph (NonlinearIrr G) where
  Adj a b := a ≠ b ∧ ∃ g : G, IsVanishing G g ∧ a.1 g ≠ 0 ∧ b.1 g ≠ 0
  symm := ⟨fun _ _ ⟨hne, g, hg, ha, hb⟩ => ⟨hne.symm, g, hg, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Defs

/-- Conjecture 1 of Akhlaghi–Madanha: a finite non-abelian group with triangle-free common
non-zero graph has at most one edge in that graph. -/
def Conjecture1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
    (commonNonZeroGraph G).CliqueFree 3 → (commonNonZeroGraph G).edgeSet.encard ≤ 1

/-! ## General facts about irreducible characters -/

section General

variable {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma card_ne_zero_complex : (Nat.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

omit [Fintype G] [FiniteDimensional ℂ V] in
lemma nontrivial_of_isIrreducible (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.ext (Subsingleton.elim _ _))

omit [FiniteDimensional ℂ V] in
/-- A complex representation whose intertwiner space with itself is one-dimensional is
irreducible (uses Maschke's theorem to split off a complement). -/
lemma isIrreducible_of_finrank_eq_one (ρ : Representation ℂ G V)
    (h : finrank ℂ (IntertwiningMap ρ ρ) = 1) : ρ.IsIrreducible := by
  have : NeZero (Nat.card G : ℂ) := ⟨card_ne_zero_complex⟩
  have hV : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    have : Subsingleton (IntertwiningMap ρ ρ) :=
      ⟨fun f g => IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    rw [finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hid : IntertwiningMap.id ρ ≠ 0 := by
    intro h0
    exact hv₀ (by simpa using DFunLike.congr_fun h0 v₀)
  have hscal := (finrank_eq_one_iff_of_nonzero' (IntertwiningMap.id ρ) hid).mp h
  refine { exists_pair_ne := ⟨⊥, ⊤, fun he => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have hmem : v₀ ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← he] at hmem
    exact hv₀ ((Submodule.mem_bot ℂ).mp hmem)
  obtain ⟨W', hc⟩ := exists_isCompl W
  have hd : W.toSubmodule ⊓ W'.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hc.inf_eq_bot
  have hs : W.toSubmodule ⊔ W'.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hc.sup_eq_top
  have hc' : IsCompl W.toSubmodule W'.toSubmodule :=
    ⟨disjoint_iff.mpr hd, codisjoint_iff.mpr hs⟩
  set p₀ : V →ₗ[ℂ] V := W.toSubmodule.projection W'.toSubmodule hc' with hp₀
  have hpW : ∀ w ∈ W.toSubmodule, p₀ w = w := fun w hw =>
    Submodule.projection_apply_of_mem_left hc' hw
  have hpW' : ∀ w ∈ W'.toSubmodule, p₀ w = 0 := fun w hw =>
    Submodule.projection_apply_of_mem_right hc' hw
  have hint : ∀ (g : G) (v : V), p₀ (ρ g v) = ρ g (p₀ v) := by
    intro g v
    have hv : v ∈ W.toSubmodule ⊔ W'.toSubmodule := hs ▸ Submodule.mem_top
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
    simp only [map_add, hpW w hw, hpW' w' hw', hpW _ (W.apply_mem_toSubmodule g hw),
      hpW' _ (W'.apply_mem_toSubmodule g hw'), add_zero]
  obtain ⟨c, hcp⟩ := hscal (p₀.intertwiningMap_of_isIntertwiningMap ρ ρ hint)
  have hcv : ∀ v, c • v = p₀ v := fun v => DFunLike.congr_fun hcp v
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W.toSubmodule, w ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hW (Subrepresentation.ext ((Submodule.eq_bot_iff _).mpr hcon))
  have hc1 : c = 1 := by
    have h1 := hcv w
    rw [hpW w hw] at h1
    have h2 : (c - 1) • w = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hw0)
  have hW' : W' = ⊥ := Subrepresentation.ext ((Submodule.eq_bot_iff _).mpr fun u hu => by
    have h1 := hcv u
    rwa [hpW' u hu, hc1, one_smul] at h1)
  rw [hW'] at hc
  simpa using hc.sup_eq_top

/-- Norm-one criterion: `∑ χ(g) χ(g⁻¹) = |G|` implies irreducibility. -/
lemma isIrreducible_of_norm_one (ρ : Representation ℂ G V)
    (h : ∑ g : G, ρ.character g * ρ.character g⁻¹ = Fintype.card G) : ρ.IsIrreducible := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero card_ne_zero_complex
  apply isIrreducible_of_finrank_eq_one
  have key := card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [h, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ card_ne_zero_complex] at key
  exact_mod_cast key.symm

/-- Completeness: if `ψ i` are irreducible characters satisfying the column relation
`∑ ψ i 1 * ψ i g = |G| [g = 1]`, then every irreducible character is some `ψ i`. -/
lemma exists_eq_of_isIrrChar [DecidableEq G] {ι : Type} [Fintype ι] (ψ : ι → G → ℂ)
    (hψ : ∀ i, IsIrrChar G (ψ i))
    (hcol : ∀ g : G, ∑ i, ψ i 1 * ψ i g = if g = 1 then (Fintype.card G : ℂ) else 0)
    {χ : G → ℂ} (hχ : IsIrrChar G χ) : ∃ i, χ = ψ i := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero card_ne_zero_complex
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hχ
  have horth : ∀ i, ∑ g : G, ρ.character g * ψ i g⁻¹ = 0 := by
    intro i
    obtain ⟨W, _, _, _, σ, hσ, hσχ⟩ := hψ i
    have key := char_orthonormal ρ σ
    have hne' : ¬ Nonempty (Representation.Equiv σ ρ) := fun ⟨e⟩ =>
      hne i (by rw [← hσχ, char_iso e])
    rw [if_neg hne', hσχ] at key
    simpa [card_ne_zero_complex] using key
  have hV : Nontrivial V := nontrivial_of_isIrreducible ρ
  have key : ∑ i, ψ i 1 * ∑ g : G, ρ.character g * ψ i g⁻¹ =
      ρ.character 1 * Fintype.card G := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ g : G, ∑ i, ψ i 1 * (ρ.character g * ψ i g⁻¹) =
        ρ.character g * (if g = 1 then (Fintype.card G : ℂ) else 0) := by
      intro g
      have h := hcol g⁻¹
      simp only [inv_eq_one] at h
      rw [← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this, mul_ite, mul_zero]
    simp
  have h0 : (finrank ℂ V : ℂ) * Fintype.card G = 0 := by
    rw [← char_one ρ, ← key]
    simp [horth]
  rcases mul_eq_zero.mp h0 with h | h
  · exact (Module.finrank_pos (R := ℂ) (M := V)).ne' (by exact_mod_cast h)
  · exact Fintype.card_ne_zero (by exact_mod_cast h)

end General

/-! ## The group `S₃ × S₃` -/

/-- The symmetric group `S₃`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The counterexample group `S₃ × S₃` of order 36. -/
abbrev G36 := S3 × S3

/-- Integer matrices of the standard representation of `S₃` on `ℤ³ / ℤ(1,1,1)`, in the basis
given by the images of `e₀, e₁` (so `e₂ ↦ -e₀ - e₁`). -/
def stdMat (σ : S3) : Matrix (Fin 2) (Fin 2) ℤ := fun i j =>
  (if σ (Fin.castSucc j) = Fin.castSucc i then 1 else 0) -
    (if σ (Fin.castSucc j) = 2 then 1 else 0)

/-- The sign of `σ`, computed as the determinant of `stdMat σ`. -/
def sgnVal (σ : S3) : ℤ :=
  stdMat σ 0 0 * stdMat σ 1 1 - stdMat σ 0 1 * stdMat σ 1 0

/-- The trivial representation of `S₃` as `1 × 1` integer matrices. -/
def trivZ : S3 →* Matrix (Fin 1) (Fin 1) ℤ := 1

/-- The sign representation of `S₃` as `1 × 1` integer matrices. -/
def sgnZ : S3 →* Matrix (Fin 1) (Fin 1) ℤ where
  toFun σ := Matrix.of fun _ _ => sgnVal σ
  map_one' := by decide
  map_mul' := by decide

/-- The two-dimensional standard representation of `S₃` as integer matrices. -/
def stdZ : S3 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := stdMat
  map_one' := by decide
  map_mul' := by decide

/-- The complex representation of `S₃` on `Fin n → ℂ` given by an integer matrix
representation. -/
noncomputable def matRep {n : ℕ} (M : S3 →* Matrix (Fin n) (Fin n) ℤ) :
    Representation ℂ S3 (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom.toRingHom.toMonoidHom.comp
    ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp M)

lemma matRep_character {n : ℕ} (M : S3 →* Matrix (Fin n) (Fin n) ℤ) (σ : S3) :
    (matRep M).character σ = (((M σ).trace : ℤ) : ℂ) := by
  change LinearMap.trace ℂ _ (Matrix.toLin' ((M σ).map (Int.cast : ℤ → ℂ))) = _
  rw [Matrix.trace_toLin'_eq]
  simp [Matrix.trace]

/-- The outer tensor product of two integer matrix representations of `S₃`, as a complex
representation of `S₃ × S₃`. -/
noncomputable def outer {n m : ℕ} (A : S3 →* Matrix (Fin n) (Fin n) ℤ)
    (B : S3 →* Matrix (Fin m) (Fin m) ℤ) :
    Representation ℂ G36 (TensorProduct ℂ (Fin n → ℂ) (Fin m → ℂ)) :=
  Representation.tprod ((matRep A).comp (MonoidHom.fst S3 S3))
    ((matRep B).comp (MonoidHom.snd S3 S3))

lemma outer_character {n m : ℕ} (A : S3 →* Matrix (Fin n) (Fin n) ℤ)
    (B : S3 →* Matrix (Fin m) (Fin m) ℤ) (g : G36) :
    (outer A B).character g = (((A g.1).trace * (B g.2).trace : ℤ) : ℂ) := by
  rw [outer, char_tensor, Pi.mul_apply, Int.cast_mul]
  exact congrArg₂ (· * ·) (matRep_character A g.1) (matRep_character B g.2)

lemma card_G36 : Fintype.card G36 = 36 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rfl

lemma isIrrChar_outer {n m : ℕ} (A : S3 →* Matrix (Fin n) (Fin n) ℤ)
    (B : S3 →* Matrix (Fin m) (Fin m) ℤ)
    (hn : ∑ g : G36, ((A g.1).trace * (B g.2).trace) * ((A g⁻¹.1).trace * (B g⁻¹.2).trace)
      = 36)
    (χ : G36 → ℂ) (hχ : ∀ g, χ g = (((A g.1).trace * (B g.2).trace : ℤ) : ℂ)) :
    IsIrrChar G36 χ := by
  refine ⟨_, _, _, inferInstance, outer A B, isIrreducible_of_norm_one _ ?_, ?_⟩
  · simp_rw [outer_character, card_G36, ← Int.cast_mul, ← Int.cast_sum, hn]
    norm_num
  · funext g
    rw [outer_character, hχ]

/-! ## The character table of `S₃ × S₃` -/

/-- Integer-valued characters of `S₃`: trivial, sign, standard. -/
def tS (i : Fin 3) (σ : S3) : ℤ :=
  ![fun σ => (trivZ σ).trace, fun σ => (sgnZ σ).trace, fun σ => (stdZ σ).trace] i σ

/-- The nine irreducible characters of `S₃ × S₃`, integer valued. -/
def chiZ (p : Fin 3 × Fin 3) (g : G36) : ℤ := tS p.1 g.1 * tS p.2 g.2

/-- The nine irreducible characters of `S₃ × S₃`. -/
def chi (p : Fin 3 × Fin 3) (g : G36) : ℂ := (chiZ p g : ℂ)

lemma isIrrChar_chi : ∀ p, IsIrrChar G36 (chi p) := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact isIrrChar_outer trivZ trivZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer trivZ sgnZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer trivZ stdZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer sgnZ trivZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer sgnZ sgnZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer sgnZ stdZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer stdZ trivZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer stdZ sgnZ (by decide) _ fun _ => rfl
  · exact isIrrChar_outer stdZ stdZ (by decide) _ fun _ => rfl

lemma colZ : ∀ g : G36,
    ∑ p : Fin 3 × Fin 3, chiZ p 1 * chiZ p g = if g = 1 then 36 else 0 := by
  decide +kernel

lemma chiZ_injective : ∀ p q : Fin 3 × Fin 3, (∀ g, chiZ p g = chiZ q g) → p = q := by
  decide +kernel

lemma chi_injective : Function.Injective chi := by
  intro p q h
  exact chiZ_injective p q fun g => by simpa [chi] using congrFun h g

/-- The irreducible characters of `S₃ × S₃` are exactly the nine `chi p`. -/
theorem isIrrChar_iff (χ : G36 → ℂ) : IsIrrChar G36 χ ↔ ∃ p, χ = chi p := by
  refine ⟨fun hχ => exists_eq_of_isIrrChar chi isIrrChar_chi (fun g => ?_) hχ, ?_⟩
  · have h := congrArg (Int.cast : ℤ → ℂ) (colZ g)
    rw [card_G36]
    push_cast [apply_ite (Int.cast : ℤ → ℂ)] at h
    simpa [chi] using h
  · rintro ⟨p, rfl⟩
    exact isIrrChar_chi p

theorem isVanishing_iff (g : G36) : IsVanishing G36 g ↔ ∃ p, chiZ p g = 0 := by
  simp only [IsVanishing, isIrrChar_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h⟩
    exact ⟨p, by simpa [chi] using h⟩
  · rintro ⟨p, h⟩
    exact ⟨chi p, ⟨p, rfl⟩, by simp [chi, h]⟩

/-! ## The common non-zero graph of `S₃ × S₃` -/

/-- Adjacency in `Γ_nv(S₃ × S₃)` on character indices (decidable). -/
def AdjZ (p q : Fin 3 × Fin 3) : Prop :=
  p ≠ q ∧ ∃ g : G36, (∃ r, chiZ r g = 0) ∧ chiZ p g ≠ 0 ∧ chiZ q g ≠ 0

instance : DecidableRel AdjZ := fun _ _ => by unfold AdjZ; infer_instance

/-- The explicit edge relation: `ρ⊗1 ~ ρ⊗sgn` and `1⊗ρ ~ sgn⊗ρ`. -/
def EdgeZ (p q : Fin 3 × Fin 3) : Prop :=
  (p = (2, 0) ∧ q = (2, 1)) ∨ (p = (2, 1) ∧ q = (2, 0)) ∨
    (p = (0, 2) ∧ q = (1, 2)) ∨ (p = (1, 2) ∧ q = (0, 2))

instance : DecidableRel EdgeZ := fun _ _ => by unfold EdgeZ; infer_instance

lemma adjZ_iff_edgeZ :
    ∀ p q, chiZ p 1 ≠ 1 → chiZ q 1 ≠ 1 → (AdjZ p q ↔ EdgeZ p q) := by
  decide +kernel

/-- The index of a vertex of `Γ_nv(S₃ × S₃)` in the character table. -/
noncomputable def idx (a : NonlinearIrr G36) : Fin 3 × Fin 3 :=
  ((isIrrChar_iff a.1).mp a.2.1).choose

lemma idx_spec (a : NonlinearIrr G36) : a.1 = chi (idx a) :=
  ((isIrrChar_iff a.1).mp a.2.1).choose_spec

lemma idx_injective : Function.Injective idx := by
  intro a b h
  exact Subtype.ext ((idx_spec a).trans (h ▸ (idx_spec b).symm))

lemma idx_nonlinear (a : NonlinearIrr G36) : chiZ (idx a) 1 ≠ 1 := by
  intro h1
  apply a.2.2
  rw [idx_spec a]
  simp [chi, h1]

lemma adj_iff_adjZ (a b : NonlinearIrr G36) :
    (commonNonZeroGraph G36).Adj a b ↔ AdjZ (idx a) (idx b) := by
  have ha := idx_spec a
  have hb := idx_spec b
  have hab : a ≠ b ↔ idx a ≠ idx b := idx_injective.ne_iff.symm
  generalize idx a = p at ha hab
  generalize idx b = q at hb hab
  change (a ≠ b ∧ ∃ g, IsVanishing G36 g ∧ a.1 g ≠ 0 ∧ b.1 g ≠ 0) ↔ _
  rw [hab, ha, hb]
  simp only [AdjZ, isVanishing_iff, chi, ne_eq, Int.cast_eq_zero]

lemma adj_iff (a b : NonlinearIrr G36) :
    (commonNonZeroGraph G36).Adj a b ↔ EdgeZ (idx a) (idx b) :=
  (adj_iff_adjZ a b).trans (adjZ_iff_edgeZ _ _ (idx_nonlinear a) (idx_nonlinear b))

/-- The vertex of `Γ_nv(S₃ × S₃)` with index `p`. -/
def vert (p : Fin 3 × Fin 3) (hp : chiZ p 1 ≠ 1) : NonlinearIrr G36 :=
  ⟨chi p, isIrrChar_chi p, by simpa [chi] using hp⟩

lemma idx_vert (p : Fin 3 × Fin 3) (hp : chiZ p 1 ≠ 1) : idx (vert p hp) = p :=
  chi_injective (idx_spec (vert p hp)).symm

theorem cliqueFree_three : (commonNonZeroGraph G36).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  rw [adj_iff] at hab hac hbc
  have key : ∀ p q r : Fin 3 × Fin 3, ¬ (EdgeZ p q ∧ EdgeZ p r ∧ EdgeZ q r) := by decide
  exact key _ _ _ ⟨hab, hac, hbc⟩

theorem edgeSet_eq :
    (commonNonZeroGraph G36).edgeSet =
      {s(vert (2, 0) (by decide), vert (2, 1) (by decide)),
        s(vert (0, 2) (by decide), vert (1, 2) (by decide))} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, Sym2.eq_iff]
    simp only [← idx_injective.eq_iff, idx_vert]
    unfold EdgeZ
    tauto

theorem edgeSet_encard : (commonNonZeroGraph G36).edgeSet.encard = 2 := by
  rw [edgeSet_eq, Set.encard_pair]
  intro h
  have h' := congrArg (Sym2.map idx) h
  rw [Sym2.map_mk, Sym2.map_mk, idx_vert, idx_vert, idx_vert, idx_vert, Sym2.eq_iff] at h'
  exact absurd h' (by decide)

theorem not_comm : ∃ a b : G36, a * b ≠ b * a :=
  ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), by decide⟩

/-- **Conjecture 1 of Akhlaghi–Madanha is false**: `S₃ × S₃` is non-abelian, its common
non-zero graph is triangle-free, and that graph has exactly two edges. -/
theorem akhlaghi_madanha_conjecture_1_false : ¬ Conjecture1 := by
  intro h
  have := h G36 not_comm cliqueFree_three
  rw [edgeSet_encard] at this
  exact absurd this (by decide)

end AkhlaghiMadanha
