import Mathlib

/-!
# Chen–Kauers Problem 12: rational variable splitting and block diagonals

S. Chen and M. Kauers, *Some open problems related to creative telescoping*, arXiv:1609.03768,
Problem 12: a sequence `b : ℕ^s → K` is a binomial sum in the sense of Bostan–Lairez–Salvy iff
there are block sizes `i₁, …, i_s` and a rational power series `∑ aₙ xⁿ` in `r = i₁ + ⋯ + i_s`
variables with `b k = a (k₁,…,k₁, …, k_s,…,k_s)` (block `j` repeats `k_j` exactly `i_j` times).

A power series `F` is *rational* (`IsRat`) when `Q * F = P` for polynomials `P`, `Q` with
`Q(0) ≠ 0`. All results below hold over an arbitrary field `K`.
-/

namespace ChenKauersCreativeTelescoping

open MvPowerSeries

universe u v

variable {K : Type*} [Field K]

/-! ## Polynomials and rational power series -/

section Rational

variable {σ τ : Type*}

/-- `f` is the image of a polynomial in the power series ring. -/
def IsPoly (f : MvPowerSeries σ K) : Prop :=
  ∃ p : MvPolynomial σ K, (p : MvPowerSeries σ K) = f

/-- `F` is a rational power series: `Q * F = P` with `P`, `Q` polynomials and `Q(0) ≠ 0`. -/
def IsRat (F : MvPowerSeries σ K) : Prop :=
  ∃ Q P : MvPowerSeries σ K, IsPoly Q ∧ IsPoly P ∧ constantCoeff Q ≠ 0 ∧ Q * F = P

theorem coe_sub' (p q : MvPolynomial σ K) :
    ((p - q : MvPolynomial σ K) : MvPowerSeries σ K) = p - q := by
  simpa only [MvPolynomial.coeToMvPowerSeries.ringHom_apply] using
    map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := K)) p q

theorem isPoly_add {f g : MvPowerSeries σ K} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (f + g) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p + q, by simp⟩

theorem isPoly_mul {f g : MvPowerSeries σ K} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (f * g) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p * q, by simp⟩

theorem isPoly_sub {f g : MvPowerSeries σ K} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (f - g) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p - q, coe_sub' p q⟩

theorem isPoly_X (i : σ) : IsPoly (X i : MvPowerSeries σ K) :=
  ⟨MvPolynomial.X i, MvPolynomial.coe_X i⟩

theorem isPoly_C (c : K) : IsPoly (C c : MvPowerSeries σ K) :=
  ⟨MvPolynomial.C c, MvPolynomial.coe_C c⟩

theorem isPoly_zero : IsPoly (0 : MvPowerSeries σ K) :=
  ⟨0, MvPolynomial.coe_zero⟩

theorem isPoly_one : IsPoly (1 : MvPowerSeries σ K) :=
  ⟨1, MvPolynomial.coe_one⟩

/-- A power series whose coefficients vanish outside a finite set is a polynomial. -/
theorem isPoly_of_support (V : MvPowerSeries σ K) (S : Finset (σ →₀ ℕ))
    (h : ∀ e ∉ S, coeff e V = 0) : IsPoly V := by
  classical
  refine ⟨∑ e ∈ S, MvPolynomial.monomial e (coeff e V), ?_⟩
  ext e
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg hb]
  · intro he
    rw [MvPolynomial.coeff_monomial, if_pos rfl, h e he]

/-- An algebra map sending every variable to a polynomial sends polynomials to polynomials. -/
theorem isPoly_map (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (hX : ∀ i, IsPoly (φ (X i))) {f : MvPowerSeries σ K} (hf : IsPoly f) : IsPoly (φ f) := by
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.C a, ?_⟩
    rw [MvPolynomial.coe_C, MvPolynomial.coe_C, c_eq_algebraMap, c_eq_algebraMap,
      AlgHom.commutes]
  | add p q hp hq =>
    rw [MvPolynomial.coe_add, map_add]
    exact isPoly_add hp hq
  | mul_X p n hp =>
    rw [MvPolynomial.coe_mul, map_mul, MvPolynomial.coe_X]
    exact isPoly_mul hp (hX n)

/-- Rationality is preserved by algebra maps that send variables to polynomials and preserve
constant coefficients. -/
theorem isRat_map (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (hX : ∀ i, IsPoly (φ (X i))) (hc : ∀ f, constantCoeff (φ f) = constantCoeff f)
    {F : MvPowerSeries σ K} (hF : IsRat F) : IsRat (φ F) := by
  obtain ⟨Q, P, hQ, hP, h0, h⟩ := hF
  exact ⟨φ Q, φ P, isPoly_map φ hX hQ, isPoly_map φ hX hP, by rw [hc]; exact h0,
    by rw [← map_mul, h]⟩

theorem isRat_poly {F : MvPowerSeries σ K} (hF : IsPoly F) : IsRat F :=
  ⟨1, F, isPoly_one, hF, by simp, one_mul F⟩

theorem isRat_add {F G : MvPowerSeries σ K} (hF : IsRat F) (hG : IsRat G) : IsRat (F + G) := by
  obtain ⟨Q, P, hQ, hP, h0, h⟩ := hF
  obtain ⟨Q', P', hQ', hP', h0', h'⟩ := hG
  refine ⟨Q * Q', P * Q' + Q * P', isPoly_mul hQ hQ',
    isPoly_add (isPoly_mul hP hQ') (isPoly_mul hQ hP'),
    by rw [map_mul]; exact mul_ne_zero h0 h0', ?_⟩
  rw [← h, ← h']
  ring

theorem isRat_mul {F G : MvPowerSeries σ K} (hF : IsRat F) (hG : IsRat G) : IsRat (F * G) := by
  obtain ⟨Q, P, hQ, hP, h0, h⟩ := hF
  obtain ⟨Q', P', hQ', hP', h0', h'⟩ := hG
  refine ⟨Q * Q', P * P', isPoly_mul hQ hQ', isPoly_mul hP hP',
    by rw [map_mul]; exact mul_ne_zero h0 h0', ?_⟩
  rw [← h, ← h']
  ring

theorem isRat_smul {F : MvPowerSeries σ K} (c : K) (hF : IsRat F) : IsRat (C c * F) :=
  isRat_mul (isRat_poly (isPoly_C c)) hF

end Rational

/-! ## Renaming and killing variables -/

section Rename

variable {σ τ τ' : Type*}

theorem isPoly_rename (f : σ → τ) [Filter.TendstoCofinite f] {F : MvPowerSeries σ K}
    (hF : IsPoly F) : IsPoly (rename f F) :=
  isPoly_map (rename f) (fun i => ⟨MvPolynomial.X (f i), by simp⟩) hF

theorem isRat_rename (f : σ → τ) [Filter.TendstoCofinite f] {F : MvPowerSeries σ K}
    (hF : IsRat F) : IsRat (rename f F) :=
  isRat_map (rename f) (fun i => ⟨MvPolynomial.X (f i), by simp⟩)
    (fun g => constantCoeff_rename f g) hF

theorem isPoly_killCompl_X (e : σ ↪ τ) (t : τ) :
    IsPoly (killCompl (R := K) e (X t)) := by
  by_cases ht : t ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ht
    rw [killCompl_X]
    exact isPoly_X i
  · rw [killCompl_X_eq_zero ht]
    exact isPoly_zero

theorem constantCoeff_killCompl (e : σ ↪ τ) (F : MvPowerSeries τ K) :
    constantCoeff (killCompl e F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl,
    Finsupp.embDomain_zero]

theorem isPoly_killCompl (e : σ ↪ τ) {F : MvPowerSeries τ K} (hF : IsPoly F) :
    IsPoly (killCompl e F) :=
  isPoly_map (killCompl e) (isPoly_killCompl_X e) hF

theorem isRat_killCompl (e : σ ↪ τ) {F : MvPowerSeries τ K} (hF : IsRat F) :
    IsRat (killCompl e F) :=
  isRat_map (killCompl e) (isPoly_killCompl_X e) (constantCoeff_killCompl e) hF

/-- Coefficients of a power series renamed along an embedding, on exponents supported in the
range of the embedding. -/
theorem coeff_rename_emb (j : τ' ↪ τ) (H : MvPowerSeries τ' K) (e : τ →₀ ℕ)
    (h : ↑e.support ⊆ Set.range j) :
    coeff e (rename j H) = coeff (Finsupp.comapDomain j e j.injective.injOn) H := by
  conv_lhs => rw [← Finsupp.embDomain_comapDomain h]
  exact coeff_embDomain_rename j H _

theorem coeff_rename_emb_eq_zero (j : τ' ↪ τ) (H : MvPowerSeries τ' K) (e : τ →₀ ℕ)
    (h : ¬ ↑e.support ⊆ Set.range j) : coeff e (rename j H) = 0 := by
  apply coeff_rename_eq_zero
  rintro ⟨e', rfl⟩
  exact h fun x hx => Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hx)

/-- The inclusion `{x // x ≠ i} ↪ σ`. -/
abbrev incl (i : σ) : {x // x ≠ i} ↪ σ := Function.Embedding.subtype (· ≠ i)

/-- Substitute `X i = 0` (the variable set is unchanged). -/
noncomputable def kill (i : σ) : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K :=
  (rename (incl i)).comp (killCompl (incl i))

theorem coeff_kill (i : σ) (F : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    coeff e (kill i F) = if e i = 0 then coeff e F else 0 := by
  by_cases h : e i = 0
  · have hs : ↑e.support ⊆ Set.range (incl i) := by
      intro x hx
      have hxi : x ≠ i := by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hx) h
      exact ⟨⟨x, hxi⟩, rfl⟩
    rw [if_pos h, kill, AlgHom.comp_apply, coeff_rename_emb _ _ _ hs, coeff_killCompl,
      Finsupp.embDomain_comapDomain hs]
  · have hs : ¬ ↑e.support ⊆ Set.range (incl i) := by
      intro hs
      obtain ⟨⟨x, hx⟩, hxe⟩ := hs (Finsupp.mem_support_iff.mpr h)
      exact hx hxe
    rw [if_neg h, kill, AlgHom.comp_apply, coeff_rename_emb_eq_zero _ _ _ hs]

theorem constantCoeff_kill (i : σ) (F : MvPowerSeries σ K) :
    constantCoeff (kill i F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_kill]
  simp

theorem isPoly_kill (i : σ) {F : MvPowerSeries σ K} (hF : IsPoly F) : IsPoly (kill i F) :=
  isPoly_rename _ (isPoly_killCompl _ hF)

theorem isRat_kill (i : σ) {F : MvPowerSeries σ K} (hF : IsRat F) : IsRat (kill i F) :=
  isRat_rename _ (isRat_killCompl _ hF)

end Rename

/-! ## Coefficient pullback along a map of variables -/

section Pull

variable {σ τ υ : Type*}

/-- Coefficient pullback along `f : τ → σ`: `coeff e (pull f F) = coeff (mapDomain f e) F`.
Variables in a common fibre of `f` split the corresponding variable of `F`; variables of `F`
outside the range of `f` are set to `0`. -/
noncomputable def pull (f : τ → σ) (F : MvPowerSeries σ K) : MvPowerSeries τ K :=
  fun e => coeff (Finsupp.mapDomain f e) F

theorem coeff_pull (f : τ → σ) (F : MvPowerSeries σ K) (e : τ →₀ ℕ) :
    coeff e (pull f F) = coeff (Finsupp.mapDomain f e) F := rfl

theorem pull_pull (f : τ → σ) (g : υ → τ) (F : MvPowerSeries σ K) :
    pull g (pull f F) = pull (f ∘ g) F := by
  ext e
  rw [coeff_pull, coeff_pull, coeff_pull, Finsupp.mapDomain_comp]

theorem pull_emb (j : τ ↪ σ) (F : MvPowerSeries σ K) : pull j F = killCompl j F := by
  ext e
  rw [coeff_pull, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]

/-- Merge the variable `b` into `a`. -/
def mergeMap [DecidableEq σ] (a b : σ) : σ → σ := fun x => if x = b then a else x

/-- The embedding `{x // x ≠ b} ↪ σ` followed by the transposition of `a` and `b`. -/
def swapEmb [DecidableEq σ] (a b : σ) : {x // x ≠ b} ↪ σ :=
  (incl b).trans (Equiv.swap a b).toEmbedding

/-- `G(X_a, X_b) ↦ G(X_b, 0)`: set `X_b = 0`, then rename `X_a` to `X_b`. -/
noncomputable def splitB [DecidableEq σ] (a b : σ) :
    MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K :=
  (rename (swapEmb a b)).comp (killCompl (incl b))

theorem mapDomain_mergeMap_of_eq_zero [DecidableEq σ] (a b : σ) (e : σ →₀ ℕ) (h : e b = 0) :
    Finsupp.mapDomain (mergeMap a b) e = e := by
  conv_rhs => rw [← Finsupp.mapDomain_id (v := e)]
  apply Finsupp.mapDomain_congr
  intro x hx
  have hx' : x ≠ b := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hx) h
  simp [mergeMap, hx']

theorem mapDomain_mergeMap_sub [DecidableEq σ] (a b : σ) (hab : a ≠ b) (e : σ →₀ ℕ)
    (ha : 1 ≤ e a) (hb : 1 ≤ e b) :
    Finsupp.mapDomain (mergeMap a b) (e - Finsupp.single a 1) =
      Finsupp.mapDomain (mergeMap a b) (e - Finsupp.single b 1) := by
  have hga : mergeMap a b a = a := by simp [mergeMap, hab]
  have hgb : mergeMap a b b = a := by simp [mergeMap]
  have h1 : Finsupp.single a 1 ≤ e := Finsupp.single_le_iff.mpr ha
  have h2 : Finsupp.single b 1 ≤ e := Finsupp.single_le_iff.mpr hb
  apply add_right_cancel (b := Finsupp.single a 1)
  calc Finsupp.mapDomain (mergeMap a b) (e - Finsupp.single a 1) + Finsupp.single a 1
      = Finsupp.mapDomain (mergeMap a b) (e - Finsupp.single a 1 + Finsupp.single a 1) := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hga]
    _ = Finsupp.mapDomain (mergeMap a b) (e - Finsupp.single b 1 + Finsupp.single b 1) := by
        rw [tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
    _ = Finsupp.mapDomain (mergeMap a b) (e - Finsupp.single b 1) + Finsupp.single a 1 := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hgb]

theorem coeff_splitB [DecidableEq σ] (a b : σ) (G : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    coeff e (splitB a b G) =
      if e a = 0 then coeff (Finsupp.mapDomain (mergeMap a b) e) G else 0 := by
  by_cases h : e a = 0
  · have hs : ↑e.support ⊆ Set.range (swapEmb a b) := by
      intro x hx
      have hxa : x ≠ a := by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hx) h
      refine ⟨⟨Equiv.swap a b x, ?_⟩, ?_⟩
      · rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        exact hxa
      · simp [swapEmb]
    rw [if_pos h, splitB, AlgHom.comp_apply, coeff_rename_emb _ _ _ hs, coeff_killCompl,
      Finsupp.embDomain_eq_mapDomain]
    have hcomp : (mergeMap a b ∘ swapEmb a b) = (incl b : {x // x ≠ b} → σ) := by
      funext ⟨x, hx⟩
      by_cases hxa : x = a
      · subst hxa
        simp [swapEmb, mergeMap]
      · simp [swapEmb, mergeMap, Equiv.swap_apply_of_ne_of_ne hxa hx, hx]
    rw [← hcomp, Finsupp.mapDomain_comp,
      Finsupp.mapDomain_comapDomain _ (swapEmb a b).injective e hs]
  · have hs : ¬ ↑e.support ⊆ Set.range (swapEmb a b) := by
      intro hs
      obtain ⟨⟨x, hx⟩, hxe⟩ := hs (Finsupp.mem_support_iff.mpr h)
      apply hx
      simp only [swapEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Function.Embedding.coe_subtype] at hxe
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hxe
      exact hxe
    rw [if_neg h, splitB, AlgHom.comp_apply, coeff_rename_emb_eq_zero _ _ _ hs]

theorem constantCoeff_splitB [DecidableEq σ] (a b : σ) (G : MvPowerSeries σ K) :
    constantCoeff (splitB a b G) = constantCoeff G := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_splitB]
  simp

theorem isPoly_splitB [DecidableEq σ] (a b : σ) {F : MvPowerSeries σ K} (hF : IsPoly F) :
    IsPoly (splitB a b F) :=
  isPoly_rename _ (isPoly_killCompl _ hF)

/-- `X_b - X_a` divides `p - p(X_b := X_a)`. -/
theorem dvd_sub_rename_merge [DecidableEq σ] (a b : σ) (p : MvPolynomial σ K) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣ p - MvPolynomial.rename (mergeMap a b) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, show p + q - (MvPolynomial.rename (mergeMap a b) p +
        MvPolynomial.rename (mergeMap a b) q) = (p - MvPolynomial.rename (mergeMap a b) p) +
        (q - MvPolynomial.rename (mergeMap a b) q) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.rename_X, show p * MvPolynomial.X n -
        MvPolynomial.rename (mergeMap a b) p * MvPolynomial.X (mergeMap a b n) =
        (p - MvPolynomial.rename (mergeMap a b) p) * MvPolynomial.X n +
        MvPolynomial.rename (mergeMap a b) p *
          (MvPolynomial.X n - MvPolynomial.X (mergeMap a b n)) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases h : n = b
    · subst h
      simp [mergeMap]
    · simp [mergeMap, h]

theorem X_sub_X_ne_zero (a b : σ) (hab : a ≠ b) : (X a - X b : MvPowerSeries σ K) ≠ 0 := by
  classical
  intro h
  have := congrArg (coeff (Finsupp.single a 1)) h
  rw [map_sub, coeff_X, coeff_X, if_pos rfl,
    if_neg (fun h' => hab ((Finsupp.single_left_inj one_ne_zero).mp h')), sub_zero,
    map_zero] at this
  exact one_ne_zero this

/-- **Rational variable splitting, two-variable step.** If `G` is rational, so is the series
`W` with `coeff e W = coeff e' G`, where `e'` moves the `X_b`-exponent of `e` onto `X_a`.
The proof is the identity `(X_a - X_b) W = X_a G(X_a, 0) - X_b G(X_b, 0)`, valid in every
characteristic. -/
theorem isRat_merge [Finite σ] [DecidableEq σ] (a b : σ) (hab : a ≠ b)
    {G : MvPowerSeries σ K} (hG : IsRat G) : IsRat (pull (mergeMap a b) G) := by
  obtain ⟨W, hW⟩ : ∃ W, W = pull (mergeMap a b) G := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = kill b G := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = splitB a b G := ⟨_, rfl⟩
  have hA : ∀ e, coeff e A = if e b = 0 then coeff e W else 0 := by
    intro e
    rw [hAdef, coeff_kill]
    split_ifs with h
    · rw [hW, coeff_pull, mapDomain_mergeMap_of_eq_zero a b e h]
    · rfl
  have hB : ∀ e, coeff e B = if e a = 0 then coeff e W else 0 := by
    intro e
    rw [hBdef, coeff_splitB, hW, coeff_pull]
  have key : (X a - X b) * W = X a * A - X b * B := by
    ext e
    have tA : (e - Finsupp.single a 1 : σ →₀ ℕ) b = e b := by
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hab, Nat.sub_zero]
    have tB : (e - Finsupp.single b 1 : σ →₀ ℕ) a = e a := by
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hab), Nat.sub_zero]
    simp only [sub_mul, map_sub, X_def, coeff_monomial_mul, one_mul, hA, hB, tA, tB]
    by_cases ha : 1 ≤ e a <;> by_cases hb : 1 ≤ e b
    · have h1 : Finsupp.single a 1 ≤ e := Finsupp.single_le_iff.mpr ha
      have h2 : Finsupp.single b 1 ≤ e := Finsupp.single_le_iff.mpr hb
      have hWab : coeff (e - Finsupp.single a 1) W = coeff (e - Finsupp.single b 1) W := by
        rw [hW, coeff_pull, coeff_pull, mapDomain_mergeMap_sub a b hab e ha hb]
      simp only [h1, h2, ↓reduceIte, show ¬ e b = 0 by omega, show ¬ e a = 0 by omega, hWab,
        sub_self]
    · have h1 : Finsupp.single a 1 ≤ e := Finsupp.single_le_iff.mpr ha
      have h2 : ¬ Finsupp.single b 1 ≤ e := fun h => hb (Finsupp.single_le_iff.mp h)
      simp only [h1, h2, ↓reduceIte, show e b = 0 by omega]
    · have h1 : ¬ Finsupp.single a 1 ≤ e := fun h => ha (Finsupp.single_le_iff.mp h)
      have h2 : Finsupp.single b 1 ≤ e := Finsupp.single_le_iff.mpr hb
      simp only [h1, h2, ↓reduceIte, show e a = 0 by omega]
    · have h1 : ¬ Finsupp.single a 1 ≤ e := fun h => ha (Finsupp.single_le_iff.mp h)
      have h2 : ¬ Finsupp.single b 1 ≤ e := fun h => hb (Finsupp.single_le_iff.mp h)
      simp only [h1, h2, ↓reduceIte]
  obtain ⟨Q, P, hQ, hP, h0, hQP⟩ := hG
  have hQA : kill b Q * A = kill b P := by rw [hAdef, ← map_mul, hQP]
  have hQB : splitB a b Q * B = splitB a b P := by rw [hBdef, ← map_mul, hQP]
  have hV : (X a - X b) * (kill b Q * splitB a b Q * W) =
      X a * kill b P * splitB a b Q - X b * splitB a b P * kill b Q := by
    calc (X a - X b) * (kill b Q * splitB a b Q * W)
        = kill b Q * splitB a b Q * ((X a - X b) * W) := by ring
      _ = X a * (kill b Q * A) * splitB a b Q - X b * (splitB a b Q * B) * kill b Q := by
        rw [key]; ring
      _ = _ := by rw [hQA, hQB]
  have hN : IsPoly (X a * kill b P * splitB a b Q - X b * splitB a b P * kill b Q) :=
    isPoly_sub (isPoly_mul (isPoly_mul (isPoly_X a) (isPoly_kill b hP)) (isPoly_splitB a b hQ))
      (isPoly_mul (isPoly_mul (isPoly_X b) (isPoly_splitB a b hP)) (isPoly_kill b hQ))
  obtain ⟨n, hn⟩ := hN
  have hren : MvPolynomial.rename (mergeMap a b) n = 0 := by
    apply MvPolynomial.coe_injective
    rw [← MvPowerSeries.rename_coe, hn, ← hV, map_mul, map_sub, MvPowerSeries.rename_X,
      MvPowerSeries.rename_X]
    simp [mergeMap, hab]
  obtain ⟨m, hm⟩ := dvd_sub_rename_merge a b n
  rw [hren, sub_zero] at hm
  have hcancel : (X a - X b) * (kill b Q * splitB a b Q * W) =
      (X a - X b) * (-(m : MvPowerSeries σ K)) := by
    rw [hV, ← hn, hm, MvPolynomial.coe_mul, coe_sub', MvPolynomial.coe_X, MvPolynomial.coe_X]
    ring
  have hVm := mul_left_cancel₀ (X_sub_X_ne_zero a b hab) hcancel
  refine ⟨kill b Q * splitB a b Q, kill b Q * splitB a b Q * W,
    isPoly_mul (isPoly_kill b hQ) (isPoly_splitB a b hQ), ?_, ?_, ?_⟩
  · rw [hVm, ← zero_sub]
    exact isPoly_sub isPoly_zero ⟨m, rfl⟩
  · rw [map_mul, constantCoeff_kill, constantCoeff_splitB]
    exact mul_ne_zero h0 h0
  · rw [hW]

/-- **Rational variable splitting (general form).** For every map `f : τ → σ` from a finite
set of variables, the coefficient pullback of a rational power series is rational. This covers
splitting one variable into several (non-injective `f`), substituting `0` (variables outside
the range of `f`) and reordering (bijective `f`). -/
theorem isRat_pull_card (n : ℕ) {σ : Type v} {F : MvPowerSeries σ K} (hF : IsRat F) :
    ∀ {τ : Type u} [Fintype τ] [DecidableEq τ] (f : τ → σ), Fintype.card τ = n →
      IsRat (pull f F) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ _ _ f hn
  by_cases hinj : Function.Injective f
  · rw [show pull f F = killCompl ⟨f, hinj⟩ F from pull_emb ⟨f, hinj⟩ F]
    exact isRat_killCompl _ hF
  · obtain ⟨a, b, hfab, hab⟩ := Function.not_injective_iff.mp hinj
    have hlt : Fintype.card {x // x ≠ b} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (p := fun x => x ≠ b) (x := b) (by simp)
    have h1 : IsRat (pull (f ∘ Subtype.val) F) := ih _ hlt (f ∘ Subtype.val) rfl
    have h2 := isRat_merge a b hab (isRat_rename (incl b) h1)
    have hfg : f ∘ mergeMap a b = f := by
      funext x
      by_cases hx : x = b
      · simp [mergeMap, hx, hfab]
      · simp [mergeMap, hx]
    have heq : pull f F =
        pull (mergeMap a b) (rename (incl b) (pull (f ∘ Subtype.val) F)) := by
      ext e
      have hsupp : ↑(Finsupp.mapDomain (mergeMap a b) e).support ⊆ Set.range (incl b) := by
        intro x hx
        refine ⟨⟨x, ?_⟩, rfl⟩
        rintro rfl
        apply Finsupp.mem_support_iff.mp hx
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, hy⟩
        simp only [mergeMap] at hy
        split_ifs at hy with h
        · exact hab hy
        · exact h hy
      have h3 : Finsupp.mapDomain Subtype.val
          (Finsupp.comapDomain (incl b) (Finsupp.mapDomain (mergeMap a b) e)
            (incl b).injective.injOn) = Finsupp.mapDomain (mergeMap a b) e :=
        Finsupp.mapDomain_comapDomain _ (incl b).injective _ hsupp
      rw [coeff_pull, coeff_pull, coeff_rename_emb _ _ _ hsupp, coeff_pull,
        Finsupp.mapDomain_comp, h3, ← Finsupp.mapDomain_comp, hfg]
    rw [heq]
    exact h2

theorem isRat_pull {τ : Type u} [Fintype τ] [DecidableEq τ] {σ : Type v} (f : τ → σ)
    {F : MvPowerSeries σ K} (hF : IsRat F) : IsRat (pull f F) :=
  isRat_pull_card _ hF f rfl

end Pull

/-! ## Pole clearing: shifting exponents -/

section Shift

variable {σ : Type*}

/-- `coeff e (shift m R) = coeff (e + m) R`, i.e. `shift m R = (R - (terms not divisible by
X^m)) / X^m`. -/
noncomputable def shift (m : σ →₀ ℕ) (R : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun e => coeff (e + m) R

theorem coeff_shift (m : σ →₀ ℕ) (R : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    coeff e (shift m R) = coeff (e + m) R := rfl

theorem shift_zero (R : MvPowerSeries σ K) : shift 0 R = R := by
  ext e
  rw [coeff_shift, add_zero]

theorem shift_add (m m' : σ →₀ ℕ) (R : MvPowerSeries σ K) :
    shift (m + m') R = shift m (shift m' R) := by
  ext e
  rw [coeff_shift, coeff_shift, coeff_shift, add_assoc]

theorem isRat_shift_single (i : σ) {R : MvPowerSeries σ K} (hR : IsRat R) :
    IsRat (shift (Finsupp.single i 1) R) := by
  classical
  obtain ⟨Q, P, hQ, hP, h0, hQP⟩ := hR
  have hdecomp : R - kill i R = X i * shift (Finsupp.single i 1) R := by
    ext e
    rw [map_sub, coeff_kill, X_def, coeff_monomial_mul, one_mul]
    by_cases h : e i = 0
    · have h1 : ¬ Finsupp.single i 1 ≤ e := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_pos h, if_neg h1, sub_self]
    · have h1 : Finsupp.single i 1 ≤ e := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_neg h, if_pos h1, sub_zero, coeff_shift, tsub_add_cancel_of_le h1]
  have hV : X i * (Q * kill i Q * shift (Finsupp.single i 1) R) =
      kill i Q * P - Q * kill i P := by
    calc X i * (Q * kill i Q * shift (Finsupp.single i 1) R)
        = Q * kill i Q * (X i * shift (Finsupp.single i 1) R) := by ring
      _ = Q * kill i Q * (R - kill i R) := by rw [hdecomp]
      _ = kill i Q * (Q * R) - Q * (kill i Q * kill i R) := by ring
      _ = _ := by rw [hQP, ← map_mul, hQP]
  obtain ⟨n, hn⟩ :=
    isPoly_sub (isPoly_mul (isPoly_kill i hQ) hP) (isPoly_mul hQ (isPoly_kill i hP))
  refine ⟨Q * kill i Q, Q * kill i Q * shift (Finsupp.single i 1) R, isPoly_mul hQ (isPoly_kill i hQ),
    ?_, by rw [map_mul, constantCoeff_kill]; exact mul_ne_zero h0 h0, rfl⟩
  apply isPoly_of_support _ (n.support.image fun e => e - Finsupp.single i 1)
  intro e he
  have hc : coeff e (Q * kill i Q * shift (Finsupp.single i 1) R) =
      MvPolynomial.coeff (e + Finsupp.single i 1) n := by
    rw [← MvPolynomial.coeff_coe, hn, ← hV, X_def, coeff_monomial_mul,
      if_pos le_add_self, one_mul, add_tsub_cancel_right]
  rw [hc]
  by_contra hne
  exact he (Finset.mem_image.mpr ⟨e + Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr hne,
    add_tsub_cancel_right _ _⟩)

/-- **Pole clearing.** Shifting all exponents by a fixed `m` preserves rationality. -/
theorem isRat_shift (m : σ →₀ ℕ) {R : MvPowerSeries σ K} (hR : IsRat R) :
    IsRat (shift m R) := by
  revert R
  induction m using Finsupp.induction_linear with
  | zero =>
    intro R hR
    rw [shift_zero]
    exact hR
  | add f g hf hg =>
    intro R hR
    rw [shift_add]
    exact hf (hg hR)
  | single i k =>
    induction k with
    | zero =>
      intro R hR
      rw [Finsupp.single_zero, shift_zero]
      exact hR
    | succ k ih =>
      intro R hR
      rw [Finsupp.single_add, shift_add]
      exact ih (isRat_shift_single i hR)

end Shift

/-! ## Block diagonals -/

section Block

/-- The finitely supported exponent attached to a function on a finite set of variables. -/
noncomputable def toExp {ι : Type*} [Finite ι] (v : ι → ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

@[simp]
theorem toExp_apply {ι : Type*} [Finite ι] (v : ι → ℕ) (i : ι) : toExp v i = v i := rfl

theorem mapDomain_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (v : α →₀ ℕ) (b : β) :
    Finsupp.mapDomain f v b = ∑ a, if f a = b then v a else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype]
  · simp [Finsupp.single_apply]
  · intro a
    simp

/-- The block exponent `(k₁,…,k₁, k₂,…,k₂, …, k_s,…,k_s)` with block sizes `n`, laid out on
`Fin (n₀ + ⋯ + n_{s-1})` by `finSigmaFinEquiv` (consecutive blocks in order). -/
noncomputable def blockExp {s : ℕ} (n : Fin s → ℕ) (k : Fin s → ℕ) : Fin (∑ j, n j) →₀ ℕ :=
  toExp fun q => k (finSigmaFinEquiv.symm q).1

theorem blockExp_finSigmaFinEquiv {s : ℕ} (n k : Fin s → ℕ) (j : Fin s) (t : Fin (n j)) :
    blockExp n k (finSigmaFinEquiv ⟨j, t⟩) = k j := by
  simp [blockExp]

/-- The literal layout: the coordinate at position `n₀ + ⋯ + n_{j-1} + t` (`t < n_j`) of the
block exponent equals `k_j`. -/
theorem blockExp_offset {s : ℕ} (n k : Fin s → ℕ) (j : Fin s) (t : Fin (n j))
    (h : ∑ i : Fin j, n (Fin.castLE j.2.le i) + (t : ℕ) < ∑ i, n i) :
    blockExp n k ⟨∑ i : Fin j, n (Fin.castLE j.2.le i) + t, h⟩ = k j := by
  have : (⟨∑ i : Fin j, n (Fin.castLE j.2.le i) + t, h⟩ : Fin (∑ i, n i)) =
      finSigmaFinEquiv ⟨j, t⟩ := by
    ext
    rw [finSigmaFinEquiv_apply]
  rw [this, blockExp_finSigmaFinEquiv]

/-- `b : ℕ^s → K` is a block diagonal of a rational power series (the right-hand side of
Chen–Kauers Problem 12): there are block sizes `n` and a rational `S` in `∑ n` variables with
`b k = coeff (k₁,…,k₁, …, k_s,…,k_s) S`. -/
def IsBlockDiagonal {s : ℕ} (b : (Fin s → ℕ) → K) : Prop :=
  ∃ n : Fin s → ℕ, ∃ S : MvPowerSeries (Fin (∑ j, n j)) K, IsRat S ∧
    ∀ k, b k = coeff (blockExp n k) S

/-- Any labelling `β` of a finite variable set by blocks can be laid out as consecutive
blocks. -/
theorem isBlockDiagonal_of_labels {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Fin s) (S : MvPowerSeries V K) (hS : IsRat S) (b : (Fin s → ℕ) → K)
    (hb : ∀ k, b k = coeff (toExp fun v => k (β v)) S) : IsBlockDiagonal b := by
  classical
  let n : Fin s → ℕ := fun j => Fintype.card {v // β v = j}
  let E : V ≃ Fin (∑ j, n j) := (Equiv.sigmaFiberEquiv β).symm.trans
    ((Equiv.sigmaCongrRight fun j => Fintype.equivFin {v // β v = j}).trans finSigmaFinEquiv)
  have hE : ∀ v, (finSigmaFinEquiv.symm (E v)).1 = β v := by
    intro v
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨n, pull E.symm S, isRat_pull _ hS, fun k => ?_⟩
  have hexp : toExp (fun v => k (β v)) = Finsupp.mapDomain E.symm (blockExp n k) := by
    ext v
    rw [toExp_apply, ← E.symm_apply_apply v, Finsupp.mapDomain_apply E.symm.injective,
      E.symm_apply_apply]
    simp only [blockExp, toExp_apply, hE]
  rw [hb, coeff_pull, hexp]

/-- **Completion of the forward direction.** If `b k = [y^{M k + m}] T` for a rational `T`, a
matrix `M` of natural numbers and an offset `m`, then `b` is a block diagonal of a rational
power series. The block of `k_j` has size `∑ᵢ M i j`. -/
theorem isBlockDiagonal_of_linear_exponents {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (T : MvPowerSeries ι K) (hT : IsRat T) (M : ι → Fin s → ℕ) (m : ι → ℕ) :
    IsBlockDiagonal (fun k : Fin s → ℕ => coeff (toExp fun i => ∑ j, M i j * k j + m i) T) := by
  classical
  refine isBlockDiagonal_of_labels (fun v : (Σ p : ι × Fin s, Fin (M p.1 p.2)) => v.1.2)
    (pull (fun v : (Σ p : ι × Fin s, Fin (M p.1 p.2)) => v.1.1) (shift (toExp m) T))
    (isRat_pull _ (isRat_shift (toExp m) hT)) _ fun k => ?_
  have hexp : toExp (fun i => ∑ j, M i j * k j + m i) =
      Finsupp.mapDomain (fun v : (Σ p : ι × Fin s, Fin (M p.1 p.2)) => v.1.1)
        (toExp fun v : (Σ p : ι × Fin s, Fin (M p.1 p.2)) => k v.1.2) + toExp m := by
    ext i
    rw [Finsupp.add_apply, toExp_apply, toExp_apply, mapDomain_apply_fintype,
      Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [hi']
    · simp
  rw [coeff_pull, coeff_shift, hexp]

/-- **Rational variable splitting (Lemma 4).** Splitting the distinguished variable `none` of a
rational `F` into `A` variables gives a rational series whose coefficient at
`(u₁,…,u_A; x)` is the coefficient of `F` at `(u₁ + ⋯ + u_A; x)`. Valid over every field. -/
theorem rational_variable_splitting {σ : Type*} [Fintype σ] [DecidableEq σ] (A : ℕ)
    {F : MvPowerSeries (Option σ) K} (hF : IsRat F) :
    ∃ S : MvPowerSeries (Fin A ⊕ σ) K, IsRat S ∧ ∀ (u : Fin A → ℕ) (x : σ → ℕ),
      coeff (toExp (Sum.elim u x)) S = coeff (toExp (Option.elim' (∑ i, u i) x)) F := by
  classical
  refine ⟨pull (Sum.elim (fun _ => none) some) F, isRat_pull _ hF, fun u x => ?_⟩
  have hexp : Finsupp.mapDomain (Sum.elim (fun _ : Fin A => (none : Option σ)) some)
      (toExp (Sum.elim u x)) = toExp (Option.elim' (∑ i, u i) x) := by
    ext o
    rw [mapDomain_apply_fintype, Fintype.sum_sum_type]
    cases o <;> simp
  rw [coeff_pull, hexp]

end Block

end ChenKauersCreativeTelescoping
