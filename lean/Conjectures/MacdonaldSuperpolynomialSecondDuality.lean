import Mathlib

/-!
# The second duality for Macdonald superpolynomials

Reference: L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu,
*Symmetric functions in superspace: a compendium of results and open problems*,
arXiv:1903.07777v1, Section 4.6.2 (second duality conjecture, `Comp_supersym.tex` L2499–2522).

## Model of the ring of symmetric functions in superspace

`SA F = ⋀(ℕ →₀ F) ⊗[F] F[X₀, X₁, …]` over a field `F` of characteristic zero, where
`ι (single r 1) ⊗ 1` is the odd power sum `p̃_r` (`r ≥ 0`) and `1 ⊗ X k` is the even power sum
`p_{k+1}`. The power-sum basis is the tensor-product basis `bA`, indexed by pairs `(Λᵃ, κ)`
(`Λᵃ` the set of fermionic parts, `κ k` the multiplicity of the bosonic part `k + 1`). The
scalar product `ip q t` is `⟨p_Λ, p_Ω⟩_{q,t} = (-1)^(m choose 2) z_Λ(q,t) δ_{ΛΩ}`.

All automorphisms are `subst κ G c`: `p̃_r ↦ ∑_{a ≤ r} κ^a p̃_a [u^{r-a}] G(u)`, `p_k ↦ c k • p_k`.
`ρ̂_{q,t}` (`rhoHat`) uses `G = β_q(u) = exp ∑_k (-1)^{k-1}(1-q^k) u^k p_k / k`; expanding the
exponential gives the compendium formula `∑_{Λ ⊢ (r|1)} z_Λ⁻¹ ω_Λ ∏(1-q^{Λˢᵢ}) p_Λ`.
Superpartitions (`SPar`) are pairs of Young diagrams `(Λ*, Λ⊛)` with `Λ⊛/Λ*` a horizontal and
vertical strip; conjugation transposes both diagrams; dominance compares sums of the first k rows.

## Results

Proved outright: Lemma 1 (`rhoHat_gT`, `rhoHat_gB`), Lemma 2 (`rhoHat_involutive`,
`rhoHat_eB`), Lemma 3 (`omegaHat_adjoint`, `omegaHat_inv_comp`), conjugation reverses dominance
(`SPar.conj_lt_conj`), and the explicit computation at `Λ = (1,0;)` (`refutation_explicit`).

Relative to `MacdonaldSector q t n m` (the monomial basis of `𝖠[n|m]` with Cauchy duality and
`e_{Λ'} = (-1)^(m choose 2) m_Λ + lower`; Macdonald superpolynomials that are unitriangular,
orthogonal and satisfy parameter inversion, on the orbit of a generic `(q,t)`):
Lemma 4 (`lemma4`, `rhoHat_eq_omegaHat_TqAdj`), Lemma 6 = first duality (`firstDuality`),
Theorem 1 (`secondDuality_P`, `secondDuality_Q`), Corollary 2 (`normInversion`), and the failure
of the signless statement for `m ≡ 2, 3 (mod 4)` (`signlessFails`, `refutationSector`).
-/

open scoped TensorProduct
open PowerSeries

namespace MacdonaldSuperpolynomialSecondDuality

noncomputable section

variable {F : Type*} [Field F]

variable (F) in
/-- The even part: polynomials in the even power sums, `X k = p_{k+1}`. -/
abbrev Bos := MvPolynomial ℕ F

variable (F) in
/-- The odd part: the exterior algebra on the odd power sums `p̃_0, p̃_1, …`. -/
abbrev Ext := ExteriorAlgebra F (ℕ →₀ F)

variable (F) in
/-- The ring `𝖠` of symmetric functions in superspace (power-sum model). -/
abbrev SA := Ext F ⊗[F] Bos F

/-! ## Generic parameters -/

/-- `(q, t)` is generic: nonzero and not roots of unity. Indeterminates of `ℚ(q, t)` qualify. -/
def Generic (q t : F) : Prop := q ≠ 0 ∧ t ≠ 0 ∧ ∀ k : ℕ, 0 < k → q ^ k ≠ 1 ∧ t ^ k ≠ 1

theorem Generic.swap {q t : F} (h : Generic q t) : Generic t q :=
  ⟨h.2.1, h.1, fun k hk => (h.2.2 k hk).symm⟩

theorem Generic.inv {q t : F} (h : Generic q t) : Generic q⁻¹ t⁻¹ := by
  refine ⟨inv_ne_zero h.1, inv_ne_zero h.2.1, fun k hk => ⟨?_, ?_⟩⟩
  · rw [inv_pow]; intro h'; exact (h.2.2 k hk).1 (inv_eq_one.mp h')
  · rw [inv_pow]; intro h'; exact (h.2.2 k hk).2 (inv_eq_one.mp h')

theorem Generic.one_sub_q {q t : F} (h : Generic q t) {k : ℕ} (hk : 0 < k) : 1 - q ^ k ≠ 0 :=
  sub_ne_zero.mpr (h.2.2 k hk).1.symm

theorem Generic.one_sub_t {q t : F} (h : Generic q t) {k : ℕ} (hk : 0 < k) : 1 - t ^ k ≠ 0 :=
  sub_ne_zero.mpr (h.2.2 k hk).2.symm

/-- The fermionic sign `(-1)^(m choose 2)`. -/
def fsign (m : ℕ) : F := (-1) ^ (m.choose 2)

theorem fsign_mul_self (m : ℕ) : (fsign m : F) * fsign m = 1 := by
  rw [fsign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem fsign_ne_zero (m : ℕ) : (fsign m : F) ≠ 0 := by
  rw [fsign]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-! ## Generators -/

/-- `od a b = p̃_a ⊗ b`. -/
def od (a : ℕ) (b : Bos F) : SA F := ExteriorAlgebra.ι F (Finsupp.single a (1 : F)) ⊗ₜ[F] b

/-- The odd power sum `p̃_a`. -/
def pt (a : ℕ) : SA F := od a 1

variable (F) in
/-- Inclusion of the even part. -/
def pB : Bos F →ₐ[F] SA F := Algebra.TensorProduct.includeRight

theorem pB_apply (b : Bos F) : (pB F b : SA F) = (1 : Ext F) ⊗ₜ[F] b := rfl

/-- `od a` as a linear map. -/
def odL (a : ℕ) : Bos F →ₗ[F] SA F :=
  TensorProduct.mk F (Ext F) (Bos F) (ExteriorAlgebra.ι F (Finsupp.single a (1 : F)))

theorem odL_apply (a : ℕ) (b : Bos F) : odL a b = od a b := rfl

theorem od_zero (a : ℕ) : (od a 0 : SA F) = 0 := TensorProduct.tmul_zero _ _

theorem od_mul_pB (a : ℕ) (b c : Bos F) : od a b * pB F c = od a (b * c) := by
  rw [od, od, pB_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem pt_mul_pB (a : ℕ) (b : Bos F) : pt a * pB F b = od a b := by
  rw [pt, od_mul_pB, one_mul]

theorem pB_commute (x : SA F) (b : Bos F) : Commute x (pB F b) := by
  induction x using TensorProduct.induction_on with
  | zero => exact Commute.zero_left _
  | tmul u v =>
    show u ⊗ₜ[F] v * (1 ⊗ₜ[F] b) = 1 ⊗ₜ[F] b * u ⊗ₜ[F] v
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_comm v b]
  | add x y hx hy => exact hx.add_left hy

theorem od_anticomm (a c : ℕ) (b d : Bos F) : od a b * od c d + od c d * od a b = 0 := by
  rw [od, od, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_comm d b, ← TensorProduct.add_tmul, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.zero_tmul]

variable (F) in
/-- The span of the odd generators times even coefficients. -/
def oddSpan : Submodule F (SA F) :=
  Submodule.span F (Set.range fun p : ℕ × Bos F => od p.1 p.2)

theorem anticomm_of_mem {x y : SA F} (hx : x ∈ oddSpan F) (hy : y ∈ oddSpan F) :
    x * y + y * x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨⟨c, d⟩, rfl⟩ := hy'
      exact od_anticomm a c b d
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_add_add_comm, h1, h2, add_zero]
    | smul r y _ h => rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h, smul_zero]
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul, mul_add, add_add_add_comm, h1, h2, add_zero]
  | smul r x _ h => rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]

section CZ

variable [CharZero F]

theorem sq_zero_of_mem {x : SA F} (hx : x ∈ oddSpan F) : x * x = 0 := by
  have h := anticomm_of_mem hx hx
  have h2 : (2 : F) • (x * x) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end CZ

/-! ## Odd generating series -/

/-- `oddT κ G n = [uⁿ] (∑_a κ^a u^a p̃_a) G(u) = ∑_{a ≤ n} κ^a p̃_a [u^{n-a}] G`. -/
def oddT (κ : F) (G : (Bos F)⟦X⟧) (n : ℕ) : SA F :=
  ∑ a ∈ Finset.range (n + 1), κ ^ a • od a (coeff n (X ^ a * G))

theorem oddT_mem (κ : F) (G : (Bos F)⟦X⟧) (n : ℕ) : oddT κ G n ∈ oddSpan F :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, _), rfl⟩)

theorem coeff_X_pow_mul_of_lt {a n : ℕ} (h : n < a) (G : (Bos F)⟦X⟧) :
    coeff n (X ^ a * G) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

theorem oddT_eq_sum_range (κ : F) (G : (Bos F)⟦X⟧) {n N : ℕ} (h : n < N) :
    oddT κ G n = ∑ a ∈ Finset.range N, κ ^ a • od a (coeff n (X ^ a * G)) := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro a _ ha
  rw [Finset.mem_range, not_lt] at ha
  rw [coeff_X_pow_mul_of_lt (by omega), od_zero, smul_zero]

theorem oddT_one_one (n : ℕ) : oddT (1 : F) 1 n = pt n := by
  rw [oddT, Finset.sum_eq_single n]
  · rw [one_pow, one_smul, mul_one, coeff_X_pow_self, pt]
  · intro a _ ha
    rw [mul_one, coeff_X_pow, if_neg (Ne.symm ha), od_zero, smul_zero]
  · intro h; exact absurd (Finset.self_mem_range_succ n) h

theorem oddT_one (κ : F) (n : ℕ) : oddT κ 1 n = κ ^ n • pt n := by
  rw [oddT, Finset.sum_eq_single n]
  · rw [mul_one, coeff_X_pow_self, pt]
  · intro a _ ha
    rw [mul_one, coeff_X_pow, if_neg (Ne.symm ha), od_zero, smul_zero]
  · intro h; exact absurd (Finset.self_mem_range_succ n) h

theorem oddT_mul_pB (κ : F) (G : (Bos F)⟦X⟧) (a : ℕ) (y : Bos F) :
    oddT κ G a * pB F y = ∑ b ∈ Finset.range (a + 1), κ ^ b • od b (coeff a (X ^ b * G) * y) := by
  rw [oddT, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, od_mul_pB]

theorem oddT_smul_pow (c κ : F) (G : (Bos F)⟦X⟧) (n : ℕ) :
    c ^ n • oddT κ G n = oddT (c * κ) (rescale (MvPolynomial.C c) G) n := by
  rw [oddT, oddT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [coeff_X_pow_mul', coeff_X_pow_mul', if_pos han, if_pos han, coeff_rescale, ← map_pow,
    ← MvPolynomial.smul_eq_C_mul, ← odL_apply, ← odL_apply, map_smul, smul_smul, smul_smul,
    mul_pow, mul_comm (c ^ a), mul_assoc, ← pow_add, Nat.add_sub_cancel' han, mul_comm]

/-! ## Substitution endomorphisms -/

/-- The algebra endomorphism of the even part scaling `p_k` by `c k`. -/
def sig (c : ℕ → F) : Bos F →ₐ[F] Bos F :=
  MvPolynomial.aeval fun k => c (k + 1) • (MvPolynomial.X k : Bos F)

theorem sig_X (c : ℕ → F) (k : ℕ) : sig c (MvPolynomial.X k) = c (k + 1) • MvPolynomial.X k :=
  MvPolynomial.aeval_X _ _

/-- The linear map on odd generators `single r 1 ↦ oddT κ G r`. -/
def fodd (κ : F) (G : (Bos F)⟦X⟧) : (ℕ →₀ F) →ₗ[F] SA F :=
  Finsupp.linearCombination F (oddT κ G)

theorem fodd_mem (κ : F) (G : (Bos F)⟦X⟧) (w : ℕ →₀ F) : fodd κ G w ∈ oddSpan F := by
  have : fodd κ G w ∈ Submodule.span F (Set.range (oddT κ G)) := by
    rw [← Finsupp.range_linearCombination]; exact LinearMap.mem_range_self _ _
  exact Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact oddT_mem _ _ _) this


section CZ

variable [CharZero F]

/-- `subst κ G c`: `p̃_r ↦ oddT κ G r`, `p_{k} ↦ c k • p_k`. -/
def subst (κ : F) (G : (Bos F)⟦X⟧) (c : ℕ → F) : SA F →ₐ[F] SA F :=
  Algebra.TensorProduct.lift
    (ExteriorAlgebra.lift F ⟨fodd κ G, fun w => sq_zero_of_mem (fodd_mem κ G w)⟩)
    ((pB F).comp (sig c)) (fun _ _ => pB_commute _ _)

theorem subst_tmul (κ : F) (G : (Bos F)⟦X⟧) (c : ℕ → F) (x : Ext F) (b : Bos F) :
    subst κ G c (x ⊗ₜ[F] b) =
      ExteriorAlgebra.lift F ⟨fodd κ G, fun w => sq_zero_of_mem (fodd_mem κ G w)⟩ x *
        pB F (sig c b) :=
  Algebra.TensorProduct.lift_tmul _ _ _ x b

theorem subst_includeLeft (κ : F) (G : (Bos F)⟦X⟧) (c : ℕ → F) (x : Ext F) :
    subst κ G c (x ⊗ₜ[F] 1) =
      ExteriorAlgebra.lift F ⟨fodd κ G, fun w => sq_zero_of_mem (fodd_mem κ G w)⟩ x := by
  rw [subst_tmul, map_one, map_one, mul_one]

theorem subst_pt (κ : F) (G : (Bos F)⟦X⟧) (c : ℕ → F) (r : ℕ) :
    subst κ G c (pt r) = oddT κ G r := by
  rw [pt, od, subst_includeLeft, ExteriorAlgebra.lift_ι_apply, fodd,
    Finsupp.linearCombination_single, one_smul]

theorem subst_pB (κ : F) (G : (Bos F)⟦X⟧) (c : ℕ → F) (b : Bos F) :
    subst κ G c (pB F b) = pB F (sig c b) := by
  rw [pB_apply, subst_tmul, map_one, one_mul]

theorem subst_od (κ : F) (G : (Bos F)⟦X⟧) (c : ℕ → F) (a : ℕ) (b : Bos F) :
    subst κ G c (od a b) = oddT κ G a * pB F (sig c b) := by
  rw [← pt_mul_pB, map_mul, subst_pt, subst_pB]

omit [CharZero F] in
theorem sig_coeff (c : ℕ → F) (n : ℕ) (G : (Bos F)⟦X⟧) :
    sig c (coeff n G) = coeff n (map (sig c).toRingHom G) := (coeff_map _ _ _).symm

/-- Composition law for odd generating series. -/
theorem subst_oddT (κ lam : F) (G H : (Bos F)⟦X⟧) (c : ℕ → F) (n : ℕ) :
    subst κ H c (oddT lam G n) =
      oddT (κ * lam) (rescale (MvPolynomial.C lam) H * map (sig c).toRingHom G) n := by
  rw [oddT, map_sum]
  simp_rw [map_smul, subst_od, oddT_mul_pB, sig_coeff, map_mul, map_pow, map_X]
  have step1 : ∀ a ∈ Finset.range (n + 1),
      lam ^ a • ∑ b ∈ Finset.range (a + 1), κ ^ b • od b (coeff a (X ^ b * H) * coeff n (X ^ a * (map (sig c).toRingHom G)))
        = ∑ b ∈ Finset.range (n + 1),
            lam ^ a • κ ^ b • od b (coeff a (X ^ b * H) * coeff n (X ^ a * (map (sig c).toRingHom G))) := by
    intro a ha
    rw [Finset.smul_sum]
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by
      have := Finset.mem_range.mp ha; omega))
    intro b _ hb
    rw [Finset.mem_range, not_lt] at hb
    rw [coeff_X_pow_mul_of_lt (by omega), zero_mul, od_zero, smul_zero, smul_zero]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm, oddT]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have key : ∀ a ∈ Finset.range (n + 1),
      (lam ^ a * κ ^ b) • (coeff a (X ^ b * H) * coeff n (X ^ a * map (sig c).toRingHom G)) =
        κ ^ b • (coeff a (rescale (MvPolynomial.C lam) (X ^ b * H)) *
          coeff (n - a) (map (sig c).toRingHom G)) := by
    intro a ha
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_X_pow_mul' _ a n, if_pos han, coeff_rescale]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    ring
  have hx : rescale (MvPolynomial.C lam) (X ^ b * H) * map (sig c).toRingHom G =
      C ((MvPolynomial.C lam) ^ b) *
        (X ^ b * (rescale (MvPolynomial.C lam) H * map (sig c).toRingHom G)) := by
    rw [map_mul, map_pow, rescale_X, mul_pow, map_pow]
    ring
  calc ∑ a ∈ Finset.range (n + 1), lam ^ a • κ ^ b •
        od b (coeff a (X ^ b * H) * coeff n (X ^ a * map (sig c).toRingHom G))
      = od b (∑ a ∈ Finset.range (n + 1), (lam ^ a * κ ^ b) •
          (coeff a (X ^ b * H) * coeff n (X ^ a * map (sig c).toRingHom G))) := by
        rw [← odL_apply, map_sum]
        simp only [map_smul, smul_smul, odL_apply]
    _ = od b ((κ * lam) ^ b • coeff n
          (X ^ b * (rescale (MvPolynomial.C lam) H * map (sig c).toRingHom G))) := by
        congr 1
        rw [Finset.sum_congr rfl key, ← Finset.smul_sum,
          ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (rescale (MvPolynomial.C lam) (X ^ b * H)) *
              coeff j (map (sig c).toRingHom G)) n,
          ← coeff_mul, hx, coeff_C_mul]
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
        ring
    _ = (κ * lam) ^ b • od b (coeff n
          (X ^ b * (rescale (MvPolynomial.C lam) H * map (sig c).toRingHom G))) := by
        rw [← odL_apply, map_smul, odL_apply]

theorem subst_pB_coeff (κ : F) (G H : (Bos F)⟦X⟧) (c : ℕ → F) (n : ℕ) :
    subst κ H c (pB F (coeff n G)) = pB F (coeff n (map (sig c).toRingHom G)) := by
  rw [subst_pB, sig_coeff]

end CZ

/-! ## Exponentials of power series via the logarithmic-derivative recursion -/

/-- Coefficients of `exp S`: `E₀ = 1`, `(n+1) E_{n+1} = ∑_{j ≤ n} (j+1) S_{j+1} E_{n-j}`. -/
def expSeq (S : (Bos F)⟦X⟧) : ℕ → Bos F
  | 0 => 1
  | n + 1 => ((n + 1 : F)⁻¹) •
      ∑ j : Fin (n + 1), (coeff (j + 1) S * ((j : Bos F) + 1)) * expSeq S (n - j)
decreasing_by omega

/-- `exp S` for a power series `S` (its constant term is ignored). -/
def expS (S : (Bos F)⟦X⟧) : (Bos F)⟦X⟧ := mk (expSeq S)

theorem coeff_zero_expS (S : (Bos F)⟦X⟧) : coeff 0 (expS S) = 1 := by
  rw [expS, coeff_mk, expSeq]

theorem natCast_bos (n : ℕ) : ((n : Bos F)) = (n : F) • (1 : Bos F) := by
  rw [← MvPolynomial.C_eq_smul_one, map_natCast]
theorem derivative_map (f : Bos F →+* Bos F) (E : (Bos F)⟦X⟧) :
    d⁄dX (Bos F) (map f E) = map f (d⁄dX (Bos F) E) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_derivative, coeff_map, coeff_map, coeff_derivative, map_mul, map_add, map_natCast,
    map_one]
theorem derivative_rescale (a : Bos F) (E : (Bos F)⟦X⟧) :
    d⁄dX (Bos F) (rescale a E) = C a * rescale a (d⁄dX (Bos F) E) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
  ring

section CZ

variable [CharZero F]

theorem derivative_expS (S : (Bos F)⟦X⟧) :
    d⁄dX (Bos F) (expS S) = d⁄dX (Bos F) S * expS S := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_derivative, expS, coeff_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (d⁄dX (Bos F) S) * coeff j (mk (expSeq S))) n,
    expSeq, ← Fin.sum_univ_eq_sum_range]
  simp_rw [coeff_derivative, coeff_mk]
  have hn : ((n : Bos F) + 1) = ((n + 1 : F)) • (1 : Bos F) := by
    rw [← Nat.cast_succ, natCast_bos, Nat.cast_succ]
  rw [hn, mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n), one_smul]

theorem expS_unique {S E : (Bos F)⟦X⟧} (h0 : coeff 0 E = 1)
    (hd : d⁄dX (Bos F) E = d⁄dX (Bos F) S * E) : E = expS S := by
  have key : ∀ n, ∀ k ≤ n, coeff k E = coeff k (expS S) := by
    intro n
    induction n with
    | zero => intro k hk; rw [Nat.le_zero.mp hk, h0, coeff_zero_expS]
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact ih k (by omega)
      · have hkn : k = n + 1 := by omega
        subst hkn
        have e1 := congrArg (coeff n) hd
        have e2 := congrArg (coeff n) (derivative_expS S)
        rw [coeff_derivative, coeff_mul] at e1 e2
        rw [Finset.sum_congr rfl (fun p hp => by
          rw [ih p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]), ← e2] at e1
        have hne : ((n : Bos F) + 1) ≠ 0 := by
          rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        exact mul_right_cancel₀ hne e1
  exact PowerSeries.ext fun n => key n n le_rfl

theorem expS_add (S T : (Bos F)⟦X⟧) : expS (S + T) = expS S * expS T := by
  symm
  apply expS_unique
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_zero_expS, coeff_zero_expS, one_mul]
  · rw [Derivation.leibniz, derivative_expS, derivative_expS, map_add, smul_eq_mul, smul_eq_mul]
    ring

theorem expS_zero : expS (0 : (Bos F)⟦X⟧) = 1 := by
  symm
  apply expS_unique
  · rw [coeff_one, if_pos rfl]
  · rw [derivative_one, map_zero, zero_mul]
theorem expS_map (f : Bos F →+* Bos F) (S : (Bos F)⟦X⟧) :
    map f (expS S) = expS (map f S) := by
  apply expS_unique
  · rw [coeff_map, coeff_zero_expS, map_one]
  · rw [derivative_map, derivative_expS, map_mul, derivative_map]
theorem expS_rescale (a : Bos F) (S : (Bos F)⟦X⟧) :
    rescale a (expS S) = expS (rescale a S) := by
  apply expS_unique
  · rw [coeff_rescale, coeff_zero_expS, pow_zero, one_mul]
  · rw [derivative_rescale, derivative_expS, map_mul, derivative_rescale, mul_assoc]

end CZ

/-! ## The exponents `∑_k c_k u^k p_k / k` -/

/-- `Lc c = ∑_{k ≥ 1} (c k / k) u^k p_k`. -/
def Lc (c : ℕ → F) : (Bos F)⟦X⟧ :=
  mk fun k => if k = 0 then 0 else (c k / k) • (MvPolynomial.X (k - 1) : Bos F)

theorem coeff_Lc (c : ℕ → F) (k : ℕ) :
    coeff k (Lc c) = if k = 0 then 0 else (c k / k) • (MvPolynomial.X (k - 1) : Bos F) :=
  coeff_mk _ _

theorem Lc_add (c d : ℕ → F) : Lc c + Lc d = Lc (fun k => c k + d k) := by
  refine PowerSeries.ext fun k => ?_
  rw [map_add, coeff_Lc, coeff_Lc, coeff_Lc]
  split_ifs
  · rw [add_zero]
  · rw [← add_smul, add_div]

theorem Lc_eq_zero {c : ℕ → F} (h : ∀ k, 0 < k → c k = 0) : Lc c = 0 := by
  refine PowerSeries.ext fun k => ?_
  rw [coeff_Lc, map_zero]
  split_ifs with hk
  · rfl
  · rw [h k (Nat.pos_of_ne_zero hk), zero_div, zero_smul]

theorem Lc_congr {c d : ℕ → F} (h : ∀ k, 0 < k → c k = d k) : Lc c = Lc d := by
  refine PowerSeries.ext fun k => ?_
  rw [coeff_Lc, coeff_Lc]
  split_ifs with hk
  · rfl
  · rw [h k (Nat.pos_of_ne_zero hk)]

theorem map_sig_Lc (d c : ℕ → F) :
    map (sig d).toRingHom (Lc c) = Lc (fun k => d k * c k) := by
  refine PowerSeries.ext fun k => ?_
  rw [coeff_map, coeff_Lc, coeff_Lc]
  split_ifs with hk
  · exact map_zero _
  · show sig d ((c k / k) • MvPolynomial.X (k - 1)) = _
    rw [map_smul, sig_X, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), smul_smul]
    congr 1
    ring

theorem rescale_Lc (a : F) (c : ℕ → F) :
    rescale (MvPolynomial.C a) (Lc c) = Lc (fun k => a ^ k * c k) := by
  refine PowerSeries.ext fun k => ?_
  rw [coeff_rescale, coeff_Lc, coeff_Lc]
  split_ifs
  · rw [mul_zero]
  · rw [← map_pow, ← MvPolynomial.smul_eq_C_mul, smul_smul, mul_div_assoc]

/-! ## The series `E(y)`, `G(y; q, t)`, and the kernel `β_q(u)` of `ρ̂_{q,t}` -/

variable (F) in
/-- Even elementary series `E(y, 0) = exp ∑ (-1)^{k-1} y^k p_k / k`. -/
def E0 : (Bos F)⟦X⟧ := expS (Lc fun k => (-1) ^ (k + 1))

/-- Even `(q,t)`-homogeneous series `G(y, 0; q, t) = exp ∑ (1-t^k)/(1-q^k) y^k p_k / k`. -/
def G0 (q t : F) : (Bos F)⟦X⟧ := expS (Lc fun k => (1 - t ^ k) / (1 - q ^ k))

/-- `β_q(u) = exp ∑ (-1)^{k-1} (1-q^k) u^k p_k / k`; `ρ̂_{q,t}(p̃_r) = ∑_a (-1)^a p̃_a [u^{r-a}] β_q`. -/
def beta (q : F) : (Bos F)⟦X⟧ := expS (Lc fun k => (-1) ^ (k + 1) * (1 - q ^ k))

/-- Eigenvalue of `ω̂_{q,t}` and `ρ̂_{q,t}` on `p_k`: `(-1)^{k-1} (1-q^k)/(1-t^k)`. -/
def cOm (q t : F) (k : ℕ) : F := (-1) ^ (k + 1) * (1 - q ^ k) / (1 - t ^ k)
/-- Odd `(q,t)`-homogeneous generator `g̃_n(q,t)`. -/
def gT (q t : F) (n : ℕ) : SA F := oddT q⁻¹ (G0 q t) n
/-- Even `(q,t)`-homogeneous generator `g_n(q,t)`. -/
def gE (q t : F) (n : ℕ) : SA F := pB F (coeff n (G0 q t))
/-- Odd elementary generator `ẽ_n`. -/
def eT (n : ℕ) : SA F := oddT (-1) (E0 F) n
/-- Even elementary generator `e_n`. -/
def eE (n : ℕ) : SA F := pB F (coeff n (E0 F))

section CZ

variable [CharZero F]

/-- The automorphism `ω̂_{q,t}`: `p_k ↦ (-1)^{k-1} (1-q^k)/(1-t^k) p_k`, `p̃_r ↦ (-1)^r q^r p̃_r`. -/
def omegaHat (q t : F) : SA F →ₐ[F] SA F := subst (-q) 1 (cOm q t)

/-- The automorphism `ρ̂_{q,t}` of Section 4.6.2:
`p_k ↦ (-1)^{k-1} (1-q^k)/(1-t^k) p_k`, `p̃_r ↦ ∑_{a ≤ r} (-1)^a p̃_a [u^{r-a}] β_q(u)`. -/
def rhoHat (q t : F) : SA F →ₐ[F] SA F := subst (-1) (beta q) (cOm q t)

theorem rhoHat_pt (q t : F) (r : ℕ) : rhoHat q t (pt r) = oddT (-1) (beta q) r :=
  subst_pt _ _ _ _

theorem rhoHat_pB_X (q t : F) (k : ℕ) :
    rhoHat q t (pB F (MvPolynomial.X k)) = cOm q t (k + 1) • pB F (MvPolynomial.X k) := by
  rw [rhoHat, subst_pB, sig_X, map_smul]

theorem omegaHat_pt (q t : F) (r : ℕ) : omegaHat q t (pt r) = (-q) ^ r • pt r := by
  rw [omegaHat, subst_pt, oddT_one]
theorem map_sig_G0 {q t : F} (h : Generic q t) : map (sig (cOm q t)).toRingHom (G0 q t) = E0 F := by
  rw [G0, E0, expS_map, map_sig_Lc]
  congr 1
  refine Lc_congr fun k hk => ?_
  rw [cOm]; field_simp [h.one_sub_q hk, h.one_sub_t hk]

theorem rescale_beta_mul_E0 {q : F} (hq : q ≠ 0) :
    rescale (MvPolynomial.C q⁻¹) (beta q) * E0 F = rescale (MvPolynomial.C q⁻¹) (E0 F) := by
  rw [beta, E0, expS_rescale, expS_rescale, ← expS_add, rescale_Lc, rescale_Lc, Lc_add]
  congr 1
  refine Lc_congr fun k _ => ?_
  rw [inv_pow]; field_simp [pow_ne_zero k hq]; ring

theorem rescale_beta_mul_map_beta {q t : F} (h : Generic q t) :
    rescale (MvPolynomial.C (-1)) (beta t) * map (sig (cOm t q)).toRingHom (beta q) = 1 := by
  rw [beta, beta, expS_rescale, expS_map, ← expS_add, rescale_Lc, map_sig_Lc, Lc_add,
    Lc_eq_zero, expS_zero]
  intro k hk
  rw [cOm]; field_simp [h.one_sub_q hk, h.one_sub_t hk]; ring

/-! ## Lemma 1: `ρ̂_{q,t}(g_Λ(q,t)) = q^{-|Λᵃ|} e_Λ` on generators -/

theorem rhoHat_gE {q t : F} (h : Generic q t) (n : ℕ) : rhoHat q t (gE q t n) = eE n := by
  rw [gE, rhoHat, subst_pB_coeff, map_sig_G0 h, eE]

theorem rhoHat_gT {q t : F} (h : Generic q t) (n : ℕ) :
    rhoHat q t (gT q t n) = (q⁻¹) ^ n • eT n := by
  rw [gT, rhoHat, subst_oddT, map_sig_G0 h, rescale_beta_mul_E0 h.1, eT, oddT_smul_pow]
  congr 1
  ring

theorem omegaHat_gE {q t : F} (h : Generic q t) (n : ℕ) : omegaHat q t (gE q t n) = eE n := by
  rw [gE, omegaHat, subst_pB_coeff, map_sig_G0 h, eE]

theorem omegaHat_gT {q t : F} (h : Generic q t) (n : ℕ) : omegaHat q t (gT q t n) = eT n := by
  rw [gT, omegaHat, subst_oddT, map_sig_G0 h, map_one, one_mul, neg_mul, mul_inv_cancel₀ h.1, eT]

/-! ## Lemma 2: `ρ̂_{t,q} ∘ ρ̂_{q,t} = id` -/

omit [CharZero F] in
theorem cOm_mul_cOm {q t : F} (h : Generic q t) {k : ℕ} (hk : 0 < k) :
    cOm t q k * cOm q t k = 1 := by
  have hsq : ((-1 : F) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [cOm, cOm, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (h.one_sub_q hk) (h.one_sub_t hk))]
  linear_combination ((1 - t ^ k) * (1 - q ^ k)) * hsq

/-- The involution `ρ̂_{t,q} ∘ ρ̂_{q,t} = id_𝖠`. -/
theorem rhoHat_involutive {q t : F} (h : Generic q t) :
    (rhoHat t q).comp (rhoHat q t) = AlgHom.id F (SA F) := by
  apply Algebra.TensorProduct.ext
  · apply ExteriorAlgebra.hom_ext
    apply Finsupp.lhom_ext
    intro r b
    have hpt : rhoHat t q (rhoHat q t (pt r)) = pt r := by
      rw [rhoHat_pt, rhoHat, subst_oddT, rescale_beta_mul_map_beta h, mul_neg_one, neg_neg,
        oddT_one_one]
    show rhoHat t q (rhoHat q t (ExteriorAlgebra.ι F (Finsupp.single r b) ⊗ₜ[F] (1 : Bos F))) =
      ExteriorAlgebra.ι F (Finsupp.single r b) ⊗ₜ[F] (1 : Bos F)
    rw [show (Finsupp.single r b : ℕ →₀ F) = b • Finsupp.single r 1 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, ← TensorProduct.smul_tmul',
      map_smul, map_smul]
    exact congrArg (b • ·) hpt
  · apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
    show rhoHat t q (rhoHat q t (pB F (MvPolynomial.X k))) = pB F (MvPolynomial.X k)
    rw [rhoHat_pB_X, map_smul, rhoHat_pB_X, smul_smul, mul_comm, cOm_mul_cOm h (by omega : 0 < k + 1),
      one_smul]

theorem rhoHat_rhoHat {q t : F} (h : Generic q t) (x : SA F) :
    rhoHat t q (rhoHat q t x) = x :=
  AlgHom.congr_fun (rhoHat_involutive h) x

/-- Lemma 2: `ρ̂_{q,t}(ẽ_n) = t^n g̃_n(t,q)`. -/
theorem rhoHat_eT {q t : F} (h : Generic q t) (n : ℕ) : rhoHat q t (eT n) = t ^ n • gT t q n := by
  have e := rhoHat_gT h.swap n
  have e2 := congrArg (rhoHat q t) e
  rw [rhoHat_rhoHat h.swap, map_smul] at e2
  rw [e2, smul_smul, ← mul_pow, mul_inv_cancel₀ h.2.1, one_pow, one_smul]

theorem rhoHat_eE {q t : F} (h : Generic q t) (n : ℕ) : rhoHat q t (eE n) = gE t q n := by
  have e2 := congrArg (rhoHat q t) (rhoHat_gE h.swap n)
  rw [rhoHat_rhoHat h.swap] at e2
  exact e2.symm


end CZ


/-! ## The power-sum basis and the `(q,t)`-scalar product -/

/-- Index of the power-sum basis: the fermionic parts `Λᵃ` (a finite set) and the bosonic
multiplicities (`κ k` is the number of parts equal to `k + 1`). -/
abbrev Idx := Finset ℕ × (ℕ →₀ ℕ)

variable (F) in
/-- The power-sum basis `p_Λ` of `𝖠` (odd factors in increasing order). -/
def bA : Module.Basis Idx F (SA F) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F)).ExteriorAlgebra.tensorProduct
    (MvPolynomial.basisMonomials ℕ F)

/-- The exterior basis element `p̃_{S}` (increasing order). -/
abbrev extB (S : Finset ℕ) : Ext F :=
  (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F)).ExteriorAlgebra S

theorem bA_apply (S : Finset ℕ) (s : ℕ →₀ ℕ) :
    bA F (S, s) = extB S ⊗ₜ[F] MvPolynomial.monomial s (1 : F) := by
  rw [bA, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]

theorem extB_eq (S : Finset ℕ) :
    (extB S : Ext F) =
      ExteriorAlgebra.ιMulti F S.card (fun i => Finsupp.single (S.orderEmbOfFin rfl i) (1 : F)) := by
  rw [extB, ExteriorAlgebra.basis_apply]
  rfl

theorem sum_orderEmbOfFin (S : Finset ℕ) :
    ∑ i : Fin S.card, S.orderEmbOfFin rfl i = S.sum id := by
  rw [← Finset.sum_coe_sort S id]
  exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ (fun i => by simp)

/-- `z_Λ(q,t) = q^{|Λᵃ|} z_{Λˢ} ∏ᵢ (1-q^{Λˢᵢ})/(1-t^{Λˢᵢ})`, times the sign `(-1)^(m choose 2)`. -/
def zW (q t : F) (i : Idx) : F :=
  fsign i.1.card * q ^ (i.1.sum id) *
    i.2.prod fun k e => ((k + 1 : F) ^ e * (e.factorial : F) *
      ((1 - q ^ (k + 1)) / (1 - t ^ (k + 1))) ^ e)

/-- The diagonal bilinear form with weights `w` on coordinate vectors. -/
def ipF (w : Idx → F) : (Idx →₀ F) →ₗ[F] (Idx →₀ F) →ₗ[F] F :=
  Finsupp.lsum F fun i => LinearMap.smulRight LinearMap.id (w i • Finsupp.lapply i)

/-- The diagonal bilinear form on `𝖠` with weights `w` in the power-sum basis. -/
def ipW (w : Idx → F) : SA F →ₗ[F] SA F →ₗ[F] F :=
  (ipF w).compl₁₂ (bA F).repr.toLinearMap (bA F).repr.toLinearMap

/-- The scalar product `⟨p_Λ, p_Ω⟩_{q,t} = (-1)^(m choose 2) z_Λ(q,t) δ_{ΛΩ}`. -/
def ip (q t : F) : SA F →ₗ[F] SA F →ₗ[F] F := ipW (zW q t)

theorem ipW_basis_left (w : Idx → F) (i : Idx) (y : SA F) :
    ipW w (bA F i) y = w i * (bA F).repr y i := by
  simp [ipW, ipF]

theorem ipW_basis (w : Idx → F) (i j : Idx) :
    ipW w (bA F i) (bA F j) = if i = j then w i else 0 := by
  rw [ipW_basis_left, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

theorem ipW_flip (w : Idx → F) : (ipW w).flip = ipW w := by
  refine LinearMap.ext_basis (bA F) (bA F) fun i j => ?_
  rw [LinearMap.flip_apply, ipW_basis, ipW_basis]
  split_ifs with h1 h2 h2
  · rw [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem ipW_symm (w : Idx → F) (x y : SA F) : ipW w x y = ipW w y x := by
  have h := LinearMap.congr_fun₂ (ipW_flip w) x y
  rw [LinearMap.flip_apply] at h
  exact h.symm

theorem ip_symm (q t : F) (x y : SA F) : ip q t x y = ip q t y x := ipW_symm _ x y

theorem ipW_basis_right (w : Idx → F) (x : SA F) (j : Idx) :
    ipW w x (bA F j) = w j * (bA F).repr x j := by
  rw [ipW_symm, ipW_basis_left]

/-- Adjointness for operators diagonal in the power-sum basis. -/
theorem ipW_adjoint {f g : SA F →ₗ[F] SA F} {lf lg w w' : Idx → F}
    (hf : ∀ i, f (bA F i) = lf i • bA F i) (hg : ∀ i, g (bA F i) = lg i • bA F i)
    (h : ∀ i, w' i * lf i = w i * lg i) (x y : SA F) : ipW w' (f x) y = ipW w x (g y) := by
  have key : (ipW w').comp f = (ipW w).compl₂ g := by
    refine LinearMap.ext_basis (bA F) (bA F) fun i j => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, hf, hg, map_smul, LinearMap.smul_apply,
      map_smul, ipW_basis, ipW_basis]
    split_ifs with hij
    · subst hij; simp only [smul_eq_mul]; linear_combination h i
    · simp
  exact LinearMap.congr_fun₂ key x y

/-! ## Diagonal action of `subst κ 1 c` on the power-sum basis -/

/-- Eigenvalue of `subst κ 1 c` on `p_{(S, s)}`. -/
def eigD (κ : F) (c : ℕ → F) (i : Idx) : F := κ ^ (i.1.sum id) * i.2.prod fun k e => c (k + 1) ^ e

/-- Diagonal scaling `single r 1 ↦ κ^r single r 1` of the odd generators. -/
def Dk (κ : F) : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F) :=
  Finsupp.linearCombination F fun r => κ ^ r • Finsupp.single r (1 : F)

theorem sig_monomial (c : ℕ → F) (s : ℕ →₀ ℕ) :
    sig c (MvPolynomial.monomial s (1 : F)) =
      (s.prod fun k e => c (k + 1) ^ e) • MvPolynomial.monomial s (1 : F) := by
  rw [sig, MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun k _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, mul_pow, map_pow]

theorem tmul_eq_mul_pB (x : Ext F) (b : Bos F) :
    (x ⊗ₜ[F] b : SA F) = (x ⊗ₜ[F] (1 : Bos F)) * pB F b := by
  rw [pB_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem zW_eig_symm {q t : F} (h : Generic q t) (i : Idx) :
    zW t q i * eigD (-q) (cOm q t) i = zW q t i * eigD (-t) (cOm t q) i := by
  obtain ⟨S, s⟩ := i
  simp only [zW, eigD]
  set A := s.prod fun k e => ((k + 1 : F) ^ e * (e.factorial : F) *
      ((1 - t ^ (k + 1)) / (1 - q ^ (k + 1))) ^ e)
  set A' := s.prod fun k e => ((k + 1 : F) ^ e * (e.factorial : F) *
      ((1 - q ^ (k + 1)) / (1 - t ^ (k + 1))) ^ e)
  set B := s.prod fun k e => cOm q t (k + 1) ^ e
  set B' := s.prod fun k e => cOm t q (k + 1) ^ e
  have hprod : A * B = A' * B' := by
    simp only [A, A', B, B', ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun k _ => ?_
    have hr : (1 - t ^ (k + 1)) / (1 - q ^ (k + 1)) * cOm q t (k + 1) =
        (1 - q ^ (k + 1)) / (1 - t ^ (k + 1)) * cOm t q (k + 1) := by
      rw [cOm, cOm]
      field_simp [h.one_sub_q (Nat.succ_pos k), h.one_sub_t (Nat.succ_pos k)]
    calc _ = (k + 1 : F) ^ s k * ((s k).factorial : F) *
            ((1 - t ^ (k + 1)) / (1 - q ^ (k + 1)) * cOm q t (k + 1)) ^ s k := by
          rw [mul_pow, ← mul_assoc]
      _ = (k + 1 : F) ^ s k * ((s k).factorial : F) *
            ((1 - q ^ (k + 1)) / (1 - t ^ (k + 1)) * cOm t q (k + 1)) ^ s k := by rw [hr]
      _ = _ := by rw [mul_pow, ← mul_assoc]
  have hc : t ^ (S.sum id) * (-q) ^ (S.sum id) = q ^ (S.sum id) * (-t) ^ (S.sum id) := by
    rw [← mul_pow, ← mul_pow]; ring
  linear_combination (fsign S.card * t ^ (S.sum id) * (-q) ^ (S.sum id)) * hprod +
    (fsign S.card * A' * B') * hc


section CZ

variable [CharZero F]

theorem zW_ne_zero {q t : F} (h : Generic q t) (i : Idx) : zW q t i ≠ 0 := by
  unfold zW
  refine mul_ne_zero (mul_ne_zero (fsign_ne_zero _) (pow_ne_zero _ h.1)) ?_
  rw [Finsupp.prod]
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_add_one_ne_zero k))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (pow_ne_zero _ (div_ne_zero ?_ ?_))
  · exact h.one_sub_q (Nat.succ_pos k)
  · exact h.one_sub_t (Nat.succ_pos k)

theorem lift_fodd_one (κ : F) :
    ExteriorAlgebra.lift F ⟨fodd κ 1, fun w => sq_zero_of_mem (fodd_mem κ 1 w)⟩ =
      (Algebra.TensorProduct.includeLeft : Ext F →ₐ[F] SA F).comp (ExteriorAlgebra.map (Dk κ)) := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.lhom_ext
  intro r b
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ExteriorAlgebra.lift_ι_apply,
    AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι, Algebra.TensorProduct.includeLeft_apply]
  rw [fodd, Dk, Finsupp.linearCombination_single, Finsupp.linearCombination_single, oddT_one, pt,
    od, map_smul, map_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul]

theorem subst_bA (κ : F) (c : ℕ → F) (i : Idx) : subst κ 1 c (bA F i) = eigD κ c i • bA F i := by
  obtain ⟨S, s⟩ := i
  rw [bA_apply, tmul_eq_mul_pB, map_mul, subst_includeLeft, lift_fodd_one, subst_pB,
    AlgHom.comp_apply, extB_eq, ExteriorAlgebra.map_apply_ιMulti]
  have hv : (⇑(Dk κ) ∘ fun i : Fin S.card => Finsupp.single (S.orderEmbOfFin rfl i) (1 : F)) =
      fun i => κ ^ (S.orderEmbOfFin rfl i) • Finsupp.single (S.orderEmbOfFin rfl i) (1 : F) := by
    funext i
    simp [Dk, Finsupp.linearCombination_single]
  rw [hv, AlternatingMap.map_smul_univ, Finset.prod_pow_eq_pow_sum, sum_orderEmbOfFin,
    sig_monomial, map_smul, map_smul, Algebra.TensorProduct.includeLeft_apply, smul_mul_smul_comm,
    ← tmul_eq_mul_pB, eigD]

theorem omegaHat_bA (q t : F) (i : Idx) :
    omegaHat q t (bA F i) = eigD (-q) (cOm q t) i • bA F i := subst_bA _ _ _

/-- Lemma 3(1): `⟨ω̂_{q,t} f, g⟩_{t,q} = ⟨f, ω̂_{t,q} g⟩_{q,t}`. -/
theorem omegaHat_adjoint {q t : F} (h : Generic q t) (x y : SA F) :
    ip t q (omegaHat q t x) y = ip q t x (omegaHat t q y) :=
  ipW_adjoint (f := (omegaHat q t).toLinearMap) (g := (omegaHat t q).toLinearMap)
    (fun i => omegaHat_bA q t i) (fun i => omegaHat_bA t q i) (zW_eig_symm h) x y

end CZ

/-! ## Superpartitions as diagram pairs `(Λ*, Λ⊛)` -/

/-- A superpartition `Λ`, encoded by its two Young diagrams `Λ* ⊆ Λ⊛` (finite sets of cells
`(row, column)`, closed downwards) such that `Λ⊛ / Λ*` is both a horizontal and a vertical strip.
The fermionic rows are the rows containing a cell of `Λ⊛ \ Λ*`. -/
structure SPar where
  S : Finset (ℕ × ℕ)
  C : Finset (ℕ × ℕ)
  S_down : ∀ p ∈ S, ∀ r : ℕ × ℕ, r ≤ p → r ∈ S
  C_down : ∀ p ∈ C, ∀ r : ℕ × ℕ, r ≤ p → r ∈ C
  S_sub : S ⊆ C
  row_strip : ∀ p ∈ C \ S, ∀ r ∈ C \ S, p.1 = r.1 → p = r
  col_strip : ∀ p ∈ C \ S, ∀ r ∈ C \ S, p.2 = r.2 → p = r

namespace SPar

theorem ext' {Λ Ω : SPar} (h1 : Λ.S = Ω.S) (h2 : Λ.C = Ω.C) : Λ = Ω := by
  cases Λ; cases Ω; cases h1; cases h2; rfl

instance : DecidableEq SPar := fun Λ Ω =>
  decidable_of_iff (Λ.S = Ω.S ∧ Λ.C = Ω.C) ⟨fun h => ext' h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Bosonic degree `|Λ|`. -/
def bdeg (Λ : SPar) : ℕ := Λ.S.card

/-- Fermionic degree `m`. -/
def fdeg (Λ : SPar) : ℕ := (Λ.C \ Λ.S).card

/-- The transpose of cells. -/
def swapEmb : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨Prod.swap, Prod.swap_injective⟩

theorem mem_map_swap {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ D.map swapEmb ↔ p.swap ∈ D := by
  constructor
  · rintro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    simpa [swapEmb] using ha
  · intro h
    exact Finset.mem_map.mpr ⟨p.swap, h, Prod.swap_swap p⟩

theorem map_swap_sdiff (C S : Finset (ℕ × ℕ)) : C.map swapEmb \ S.map swapEmb = (C \ S).map swapEmb :=
  (Finset.map_sdiff C S).symm

/-- The conjugate superpartition `Λ'` (transpose both diagrams). -/
def conj (Λ : SPar) : SPar where
  S := Λ.S.map swapEmb
  C := Λ.C.map swapEmb
  S_down p hp r hr := mem_map_swap.mpr (Λ.S_down _ (mem_map_swap.mp hp) _ (Prod.swap_le_swap.mpr hr))
  C_down p hp r hr := mem_map_swap.mpr (Λ.C_down _ (mem_map_swap.mp hp) _ (Prod.swap_le_swap.mpr hr))
  S_sub p hp := mem_map_swap.mpr (Λ.S_sub (mem_map_swap.mp hp))
  row_strip p hp r hr h := by
    rw [map_swap_sdiff, mem_map_swap] at hp hr
    have := Λ.col_strip _ hp _ hr h
    simpa using congrArg Prod.swap this
  col_strip p hp r hr h := by
    rw [map_swap_sdiff, mem_map_swap] at hp hr
    have := Λ.row_strip _ hp _ hr h
    simpa using congrArg Prod.swap this

theorem map_swap_swap (D : Finset (ℕ × ℕ)) : (D.map swapEmb).map swapEmb = D := by
  ext p; rw [mem_map_swap, mem_map_swap, Prod.swap_swap]

@[simp] theorem conj_conj (Λ : SPar) : Λ.conj.conj = Λ :=
  ext' (map_swap_swap Λ.S) (map_swap_swap Λ.C)

theorem conj_injective : Function.Injective conj := fun Λ Ω h => by
  rw [← conj_conj Λ, h, conj_conj]

theorem bdeg_conj (Λ : SPar) : Λ.conj.bdeg = Λ.bdeg := Finset.card_map _

theorem fdeg_conj (Λ : SPar) : Λ.conj.fdeg = Λ.fdeg := by
  rw [fdeg, fdeg]; show (Λ.C.map swapEmb \ Λ.S.map swapEmb).card = _
  rw [map_swap_sdiff, Finset.card_map]

/-! ### Dominance order -/

/-- `rowCount D k` = number of cells of `D` in the first `k` rows (`λ₁ + ⋯ + λ_k`). -/
def rowCount (D : Finset (ℕ × ℕ)) (k : ℕ) : ℕ := (D.filter fun p => p.1 < k).card

/-- Length of row `i`. -/
def rowLen (D : Finset (ℕ × ℕ)) (i : ℕ) : ℕ := (D.filter fun p => p.1 = i).card

theorem rowCount_succ (D : Finset (ℕ × ℕ)) (k : ℕ) :
    rowCount D (k + 1) = rowCount D k + rowLen D k := by
  rw [rowCount, rowCount, rowLen, ← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  · rw [Finset.disjoint_filter]; intro p _ h1 h2; omega

theorem rowCount_zero (D : Finset (ℕ × ℕ)) : rowCount D 0 = 0 := by
  simp [rowCount]

/-- In a down-closed diagram, `(i, j)` is a cell iff `j < λ_i`. -/
theorem mem_iff_lt_rowLen {D : Finset (ℕ × ℕ)} (hD : ∀ p ∈ D, ∀ r : ℕ × ℕ, r ≤ p → r ∈ D)
    (i j : ℕ) : (i, j) ∈ D ↔ j < rowLen D i := by
  constructor
  · intro h
    have hsub : (Finset.range (j + 1)).map ⟨fun j' => (i, j'), fun a b hab => by simpa using hab⟩ ⊆
        D.filter fun p => p.1 = i := by
      intro p hp
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hp
      rw [Finset.mem_range] at hj'
      exact Finset.mem_filter.mpr ⟨hD _ h _ (Prod.mk_le_mk.mpr ⟨le_rfl, by omega⟩), rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at this
    exact this
  · intro h
    by_contra hn
    have hsub : D.filter (fun p => p.1 = i) ⊆
        (Finset.range j).map ⟨fun j' => (i, j'), fun a b hab => by simpa using hab⟩ := by
      intro p hp
      obtain ⟨hpD, hpi⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_map.mpr ⟨p.2, Finset.mem_range.mpr ?_, ?_⟩
      swap
      · show (i, p.2) = p
        exact Prod.ext hpi.symm rfl
      by_contra hj
      exact hn (hD _ hpD _ (Prod.le_def.mpr ⟨hpi.ge, by simp only; omega⟩))
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at this
    exact absurd h (not_lt.mpr this)

theorem eq_of_rowLen {D D' : Finset (ℕ × ℕ)} (hD : ∀ p ∈ D, ∀ r : ℕ × ℕ, r ≤ p → r ∈ D)
    (hD' : ∀ p ∈ D', ∀ r : ℕ × ℕ, r ≤ p → r ∈ D') (h : ∀ i, rowLen D i = rowLen D' i) :
    D = D' := by
  ext ⟨i, j⟩
  rw [mem_iff_lt_rowLen hD, mem_iff_lt_rowLen hD', h]

theorem rowLen_eq_of_rowCount {D D' : Finset (ℕ × ℕ)} (h : ∀ k, rowCount D k = rowCount D' k)
    (i : ℕ) : rowLen D i = rowLen D' i := by
  have h1 := rowCount_succ D i
  have h2 := rowCount_succ D' i
  rw [h (i + 1), h i] at h1
  omega

/-- Dominance: `Λ ≤ Ω` iff `Λ* ≤ Ω*` and `Λ⊛ ≤ Ω⊛` in the dominance order of partitions
(same sizes, every sum of the first k rows of `Λ` at most those of `Ω`). -/
instance : PartialOrder SPar where
  le Λ Ω := Λ.S.card = Ω.S.card ∧ Λ.C.card = Ω.C.card ∧
    ∀ k, rowCount Λ.S k ≤ rowCount Ω.S k ∧ rowCount Λ.C k ≤ rowCount Ω.C k
  le_refl Λ := ⟨rfl, rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  le_trans Λ Ω Γ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
    fun k => ⟨(h1.2.2 k).1.trans (h2.2.2 k).1, (h1.2.2 k).2.trans (h2.2.2 k).2⟩⟩
  le_antisymm Λ Ω h1 h2 := by
    refine ext' (eq_of_rowLen Λ.S_down Ω.S_down (rowLen_eq_of_rowCount (fun k => ?_)))
      (eq_of_rowLen Λ.C_down Ω.C_down (rowLen_eq_of_rowCount (fun k => ?_)))
    · exact le_antisymm (h1.2.2 k).1 (h2.2.2 k).1
    · exact le_antisymm (h1.2.2 k).2 (h2.2.2 k).2

/-! ### Fermionic and bosonic parts -/

/-- The fermionic rows. -/
def fermRows (Λ : SPar) : Finset ℕ := (Λ.C \ Λ.S).image Prod.fst

/-- The antisymmetric parts `Λᵃ` (row lengths of `Λ*` in fermionic rows). -/
def aPart (Λ : SPar) : Finset ℕ := (fermRows Λ).image (rowLen Λ.S)

/-- The symmetric parts `Λˢ` (nonzero row lengths of `Λ*` in bosonic rows). -/
def sPart (Λ : SPar) : Multiset ℕ := ((Λ.S.image Prod.fst) \ fermRows Λ).val.map (rowLen Λ.S)

/-- `|Λᵃ|`. -/
def aSum (Λ : SPar) : ℕ := (aPart Λ).sum id

/-- The fermionic parts in decreasing order `Λ₁ > ⋯ > Λ_m`. -/
def aList (Λ : SPar) : List ℕ := (aPart Λ).sort (· ≥ ·)

theorem rowLen_of_mem_sdiff (Λ : SPar) {p : ℕ × ℕ} (hp : p ∈ Λ.C \ Λ.S) :
    rowLen Λ.S p.1 = p.2 := by
  have hpC := (Finset.mem_sdiff.mp hp).1
  have hpS := (Finset.mem_sdiff.mp hp).2
  have h1 : ∀ j, (p.1, j) ∈ Λ.S ↔ j < p.2 := by
    intro j
    constructor
    · intro hS
      by_contra hj
      exact hpS (Λ.S_down _ hS _ (Prod.le_def.mpr ⟨le_rfl, not_lt.mp hj⟩))
    · intro hj
      by_contra hn
      have hC : (p.1, j) ∈ Λ.C := Λ.C_down _ hpC _ (Prod.le_def.mpr ⟨le_rfl, hj.le⟩)
      have := congrArg Prod.snd (Λ.row_strip _ (Finset.mem_sdiff.mpr ⟨hC, hn⟩) _ hp rfl)
      simp only at this
      omega
  have h2 := mem_iff_lt_rowLen Λ.S_down p.1
  apply le_antisymm
  · by_contra hc
    have := (h1 p.2).mp ((h2 p.2).mpr (not_le.mp hc))
    omega
  · by_contra hc
    have := (h2 _).mp ((h1 _).mpr (not_le.mp hc))
    omega

theorem rowLen_injOn (Λ : SPar) : Set.InjOn (rowLen Λ.S) (fermRows Λ) := by
  intro i hi i' hi' h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hi'
  rw [rowLen_of_mem_sdiff Λ hp, rowLen_of_mem_sdiff Λ hp'] at h
  rw [Λ.col_strip _ hp _ hp' h]

theorem card_fermRows (Λ : SPar) : (fermRows Λ).card = Λ.fdeg := by
  rw [fermRows, Finset.card_image_of_injOn]
  · rfl
  · intro p hp p' hp' h
    exact Λ.row_strip _ hp _ hp' h

theorem card_aPart (Λ : SPar) : (aPart Λ).card = Λ.fdeg := by
  rw [aPart, Finset.card_image_of_injOn (rowLen_injOn Λ), card_fermRows]

theorem rowLen_eq_zero (Λ : SPar) {i : ℕ} (hi : i ∉ Λ.S.image Prod.fst) : rowLen Λ.S i = 0 := by
  rw [rowLen, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpi
  exact hi (Finset.mem_image.mpr ⟨p, hp, hpi⟩)

theorem aSum_add_sPart_sum (Λ : SPar) : Λ.aSum + (sPart Λ).sum = Λ.bdeg := by
  have h1 : Λ.bdeg = ∑ i ∈ Λ.S.image Prod.fst, rowLen Λ.S i := by
    rw [bdeg, Finset.card_eq_sum_card_image Prod.fst Λ.S]
    rfl
  have h2 : ∑ i ∈ Λ.S.image Prod.fst, rowLen Λ.S i =
      ∑ i ∈ fermRows Λ ∪ Λ.S.image Prod.fst, rowLen Λ.S i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    exact rowLen_eq_zero Λ hi
  have h3 : fermRows Λ ∪ Λ.S.image Prod.fst = fermRows Λ ∪ (Λ.S.image Prod.fst \ fermRows Λ) := by
    rw [Finset.union_sdiff_self_eq_union]
  rw [h1, h2, h3, Finset.sum_union Finset.disjoint_sdiff, aSum, aPart,
    Finset.sum_image (rowLen_injOn Λ), sPart, Finset.sum_map_val]
  rfl

theorem aList_sum (Λ : SPar) : (aList Λ).sum = Λ.aSum := by
  have h := List.sum_toFinset id (Finset.sort_nodup (aPart Λ) (· ≥ ·))
  rw [Finset.sort_toFinset, List.map_id] at h
  exact h.symm

theorem aList_length (Λ : SPar) : (aList Λ).length = Λ.fdeg := by
  rw [aList, Finset.length_sort, card_aPart]

theorem coord_lt_card {D : Finset (ℕ × ℕ)} (hD : ∀ p ∈ D, ∀ r : ℕ × ℕ, r ≤ p → r ∈ D)
    {p : ℕ × ℕ} (hp : p ∈ D) : p.1 < D.card ∧ p.2 < D.card := by
  constructor
  · have hsub : (Finset.range (p.1 + 1)).map ⟨fun i => (i, 0), fun a b h => by simpa using h⟩ ⊆ D := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
      exact hD _ hp _ (Prod.le_def.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), Nat.zero_le _⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at this
    omega
  · have hsub : (Finset.range (p.2 + 1)).map ⟨fun j => (0, j), fun a b h => by simpa using h⟩ ⊆ D := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hr
      exact hD _ hp _ (Prod.le_def.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at this
    omega

theorem finite_setOf (n m : ℕ) : {Λ : SPar | Λ.bdeg = n ∧ Λ.fdeg = m}.Finite := by
  let box : Finset (ℕ × ℕ) := Finset.range (n + m) ×ˢ Finset.range (n + m)
  apply Set.Finite.of_finite_image (f := fun Λ : SPar => (Λ.S, Λ.C))
  · apply (box.powerset ×ˢ box.powerset).finite_toSet.subset
    rintro _ ⟨Λ, ⟨h1, h2⟩, rfl⟩
    have hC : Λ.C.card = n + m := by
      have := Finset.card_sdiff_add_card_eq_card Λ.S_sub
      unfold bdeg at h1; unfold fdeg at h2; omega
    have hCbox : Λ.C ⊆ box := by
      intro p hp
      have := coord_lt_card Λ.C_down hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨Λ.S_sub.trans hCbox, hCbox⟩
  · intro Λ _ Ω _ h
    exact ext' (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The finite set `SPar(n|m)` of superpartitions of bosonic degree `n` and fermionic degree `m`. -/
def spars (n m : ℕ) : Finset SPar := (finite_setOf n m).toFinset

theorem mem_spars {n m : ℕ} {Λ : SPar} : Λ ∈ spars n m ↔ Λ.bdeg = n ∧ Λ.fdeg = m := by
  rw [spars, Set.Finite.mem_toFinset]; rfl

theorem conj_mem_spars {n m : ℕ} {Λ : SPar} (h : Λ ∈ spars n m) : Λ.conj ∈ spars n m := by
  rw [mem_spars] at h ⊢
  rw [bdeg_conj, fdeg_conj]
  exact h

end SPar

/-! ## The bigraded sectors `𝖠[n|m]` -/

/-- Weighted degree of `X k = p_{k+1}`. -/
def wt (k : ℕ) : ℕ := k + 1

/-- Power-sum indices of degree `(n|m)`. -/
def IdxDeg (n m : ℕ) : Set Idx := {i | i.1.card = m ∧ i.1.sum id + Finsupp.weight wt i.2 = n}

variable (F) in
/-- The homogeneous component `𝖠[n|m]`, spanned by the `p_Λ` with `Λ ⊢ (n|m)`. -/
def Asec (n m : ℕ) : Submodule F (SA F) := Submodule.span F (bA F '' IdxDeg n m)

theorem bA_mem_Asec {n m : ℕ} {i : Idx} (hi : i ∈ IdxDeg n m) : bA F i ∈ Asec F n m :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem extB_empty : (extB ∅ : Ext F) = 1 := by
  rw [extB, ExteriorAlgebra.basis_apply_ofCard
    (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F)) Finset.card_empty]
  exact ExteriorAlgebra.ιMulti_zero_apply _

theorem extB_singleton (a : ℕ) : (extB {a} : Ext F) = ExteriorAlgebra.ι F (Finsupp.single a 1) := by
  rw [extB, ExteriorAlgebra.basis_apply_ofCard
    (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F)) (Finset.card_singleton a),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, Finset.orderEmbOfFin_singleton]

theorem bA_mul_mem {n m n' m' : ℕ} {i j : Idx} (hi : i ∈ IdxDeg n m) (hj : j ∈ IdxDeg n' m') :
    bA F i * bA F j ∈ Asec F (n + n') (m + m') := by
  obtain ⟨S, s⟩ := i
  obtain ⟨T, s'⟩ := j
  obtain ⟨hS1, hS2⟩ := hi
  obtain ⟨hT1, hT2⟩ := hj
  simp only at hS1 hS2 hT1 hT2
  rw [bA_apply, bA_apply, Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul, one_mul]
  by_cases hd : Disjoint S T
  · have h := ExteriorAlgebra.basis_mul_of_disjoint
      (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F))
      (Set.powersetCard.ofCard (rfl : S.card = S.card))
      (Set.powersetCard.ofCard (rfl : T.card = T.card)) hd
    change (extB S : Ext F) * extB T = _ at h
    rw [h, Units.smul_def, ← Int.cast_smul_eq_zsmul F, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ ?_
    have hmem : (S.disjUnion T hd, s + s') ∈ IdxDeg (n + n') (m + m') := by
      refine ⟨?_, ?_⟩
      · show (S.disjUnion T hd).card = m + m'
        rw [Finset.card_disjUnion]; omega
      · show (S.disjUnion T hd).sum id + Finsupp.weight wt (s + s') = n + n'
        rw [show (S.disjUnion T hd).sum id = S.sum id + T.sum id from Finset.sum_disjUnion hd,
          map_add]
        omega
    have := bA_mem_Asec (F := F) hmem
    rw [bA_apply] at this
    exact this
  · have h := ExteriorAlgebra.basis_mul_of_not_disjoint
      (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F))
      (Set.powersetCard.ofCard (rfl : S.card = S.card))
      (Set.powersetCard.ofCard (rfl : T.card = T.card)) hd
    change (extB S : Ext F) * extB T = 0 at h
    rw [h, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _

theorem mul_mem_Asec {n m n' m' : ℕ} {x y : SA F} (hx : x ∈ Asec F n m) (hy : y ∈ Asec F n' m') :
    x * y ∈ Asec F (n + n') (m + m') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Asec, Asec, Submodule.span_mul_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩
  exact bA_mul_mem hi hj

theorem one_mem_Asec : (1 : SA F) ∈ Asec F 0 0 := by
  have h : bA F (∅, 0) = 1 := by
    rw [bA_apply, extB_empty, ← MvPolynomial.C_apply, map_one]; rfl
  rw [← h]
  exact bA_mem_Asec ⟨rfl, by simp⟩

theorem pt_mem_Asec (a : ℕ) : (pt a : SA F) ∈ Asec F a 1 := by
  have h : bA F ({a}, 0) = pt a := by
    rw [bA_apply, extB_singleton, ← MvPolynomial.C_apply, map_one]; rfl
  rw [← h]
  exact bA_mem_Asec ⟨rfl, by simp⟩

theorem pB_mem_Asec {b : Bos F} {d : ℕ} (hb : b.IsWeightedHomogeneous wt d) :
    pB F b ∈ Asec F d 0 := by
  rw [MvPolynomial.as_sum b, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have h : pB F (MvPolynomial.monomial s (MvPolynomial.coeff s b)) =
      MvPolynomial.coeff s b • bA F (∅, s) := by
    rw [bA_apply, extB_empty, pB_apply, ← TensorProduct.tmul_smul, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [h]
  refine Submodule.smul_mem _ _ (bA_mem_Asec ⟨rfl, ?_⟩)
  show (∅ : Finset ℕ).sum id + Finsupp.weight wt s = d
  rw [Finset.sum_empty, zero_add]
  exact hb (MvPolynomial.mem_support_iff.mp hs)

/-- Series whose `n`-th coefficient is weighted-homogeneous of degree `n`. -/
def HomSeries (G : (Bos F)⟦X⟧) : Prop := ∀ n, (coeff n G).IsWeightedHomogeneous wt n

theorem isWH_smul {φ : Bos F} {n : ℕ} (c : F) (h : φ.IsWeightedHomogeneous wt n) :
    (c • φ).IsWeightedHomogeneous wt n := by
  have := (MvPolynomial.weightedHomogeneousSubmodule F wt n).smul_mem c
    ((MvPolynomial.mem_weightedHomogeneousSubmodule F wt n φ).mpr h)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule F wt n _).mp this

theorem isWH_sum {ι : Type*} (s : Finset ι) (f : ι → Bos F) {n : ℕ}
    (h : ∀ i ∈ s, (f i).IsWeightedHomogeneous wt n) :
    (∑ i ∈ s, f i).IsWeightedHomogeneous wt n := by
  have := (MvPolynomial.weightedHomogeneousSubmodule F wt n).sum_mem
    (fun i hi => (MvPolynomial.mem_weightedHomogeneousSubmodule F wt n (f i)).mpr (h i hi))
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule F wt n _).mp this

theorem homSeries_Lc (c : ℕ → F) : HomSeries (Lc c) := by
  intro k
  rw [coeff_Lc]
  split_ifs with hk
  · exact MvPolynomial.isWeightedHomogeneous_zero F wt k
  · refine isWH_smul _ ?_
    have := MvPolynomial.isWeightedHomogeneous_X F wt (k - 1)
    rwa [wt, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at this

theorem homSeries_expS {S : (Bos F)⟦X⟧} (hS : HomSeries S) : HomSeries (expS S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [expS, coeff_mk]
    cases n with
    | zero => rw [expSeq]; exact MvPolynomial.isWeightedHomogeneous_one F wt
    | succ n =>
      rw [expSeq]
      refine isWH_smul _ (isWH_sum _ _ fun j _ => ?_)
      have h1 := hS (j + 1)
      have h2 : ((j : Bos F) + 1).IsWeightedHomogeneous wt 0 := by
        have := MvPolynomial.isWeightedHomogeneous_C (σ := ℕ) wt ((j : F) + 1)
        simpa using this
      have h3 : (expSeq S (n - j)).IsWeightedHomogeneous wt (n - j) := by
        have := ih (n - j) (by omega)
        rwa [expS, coeff_mk] at this
      have := (h1.mul h2).mul h3
      convert this using 1
      have := j.2
      omega

theorem homSeries_G0 (q t : F) : HomSeries (G0 q t) := homSeries_expS (homSeries_Lc _)

theorem homSeries_E0 : HomSeries (E0 F) := homSeries_expS (homSeries_Lc _)

theorem oddT_mem_Asec (κ : F) {G : (Bos F)⟦X⟧} (hG : HomSeries G) (n : ℕ) :
    oddT κ G n ∈ Asec F n 1 := by
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [coeff_X_pow_mul', if_pos han, ← pt_mul_pB]
  have := mul_mem_Asec (pt_mem_Asec (F := F) a) (pB_mem_Asec (hG (n - a)))
  rwa [Nat.add_sub_cancel' han, add_zero] at this

theorem list_prod_mem (l : List ℕ) (f : ℕ → SA F) (hf : ∀ a, f a ∈ Asec F a 1) :
    (l.map f).prod ∈ Asec F l.sum l.length := by
  induction l with
  | nil => exact one_mem_Asec
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.add_comm l.length 1]
    exact mul_mem_Asec (hf a) ih

theorem multiset_prod_hom (s : Multiset ℕ) {G : (Bos F)⟦X⟧} (hG : HomSeries G) :
    ((s.map fun k => coeff k G).prod).IsWeightedHomogeneous wt s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_one F wt
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (hG a).mul ih

/-! ## The bases `g_Λ(q,t)` and `e_Λ` -/

/-- `g_Λ(q,t) = g̃_{Λ₁} ⋯ g̃_{Λ_m} g_{Λ_{m+1}} ⋯ g_{Λ_ℓ}` (`Λ₁ > ⋯ > Λ_m`). -/
def gB (q t : F) (Λ : SPar) : SA F :=
  (Λ.aList.map (gT q t)).prod * pB F ((Λ.sPart.map fun k => coeff k (G0 q t)).prod)

/-- `e_Λ = ẽ_{Λ₁} ⋯ ẽ_{Λ_m} e_{Λ_{m+1}} ⋯ e_{Λ_ℓ}`. -/
def eB (Λ : SPar) : SA F :=
  (Λ.aList.map eT).prod * pB F ((Λ.sPart.map fun k => coeff k (E0 F)).prod)

theorem gB_mem (x y : F) (Λ : SPar) : gB x y Λ ∈ Asec F Λ.bdeg Λ.fdeg := by
  have h1 := list_prod_mem Λ.aList (gT x y) (fun a => oddT_mem_Asec _ (homSeries_G0 x y) a)
  have h2 := pB_mem_Asec (F := F) (multiset_prod_hom Λ.sPart (homSeries_G0 x y))
  have := mul_mem_Asec h1 h2
  rwa [SPar.aList_sum, SPar.aList_length, add_zero, SPar.aSum_add_sPart_sum] at this

theorem eB_mem (Λ : SPar) : (eB Λ : SA F) ∈ Asec F Λ.bdeg Λ.fdeg := by
  have h1 := list_prod_mem Λ.aList (eT (F := F))
    (fun a => oddT_mem_Asec _ (homSeries_E0 (F := F)) a)
  have h2 := pB_mem_Asec (F := F) (multiset_prod_hom Λ.sPart (homSeries_E0 (F := F)))
  have := mul_mem_Asec h1 h2
  rwa [SPar.aList_sum, SPar.aList_length, add_zero, SPar.aSum_add_sPart_sum] at this

theorem gB_mem_spars (x y : F) {n m : ℕ} {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    gB x y Λ ∈ Asec F n m := by
  obtain ⟨h1, h2⟩ := SPar.mem_spars.mp hΛ
  have := gB_mem x y Λ
  rwa [h1, h2] at this

theorem eB_mem_spars {n m : ℕ} {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    (eB Λ : SA F) ∈ Asec F n m := by
  obtain ⟨h1, h2⟩ := SPar.mem_spars.mp hΛ
  have := eB_mem (F := F) Λ
  rwa [h1, h2] at this

theorem list_prod_map_smul_pow (c : F) (f : ℕ → SA F) (l : List ℕ) :
    (l.map fun a => c ^ a • f a).prod = c ^ l.sum • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.sum_cons,
      smul_mul_smul_comm, pow_add]

section CZ

variable [CharZero F]

/-- Lemma 1: `ρ̂_{q,t}(g_Λ(q,t)) = q^{-|Λᵃ|} e_Λ`. -/
theorem rhoHat_gB {x y : F} (h : Generic x y) (Λ : SPar) :
    rhoHat x y (gB x y Λ) = (x⁻¹) ^ Λ.aSum • eB Λ := by
  rw [gB, eB, map_mul, map_list_prod, List.map_map]
  have h1 : (⇑(rhoHat x y) ∘ gT x y) = fun a => (x⁻¹) ^ a • eT a := funext (rhoHat_gT h)
  rw [h1, list_prod_map_smul_pow, SPar.aList_sum, rhoHat, subst_pB, map_multiset_prod,
    Multiset.map_map]
  have h2 : (⇑(sig (cOm x y)) ∘ fun k => coeff k (G0 x y)) = fun k => coeff k (E0 F) := by
    funext k
    simp only [Function.comp_apply, sig_coeff, map_sig_G0 h]
  rw [h2, smul_mul_assoc]

/-- `ω̂_{q,t}(g_Λ(q,t)) = e_Λ`. -/
theorem omegaHat_gB {x y : F} (h : Generic x y) (Λ : SPar) : omegaHat x y (gB x y Λ) = eB Λ := by
  rw [gB, eB, map_mul, map_list_prod, List.map_map]
  have h1 : (⇑(omegaHat x y) ∘ gT x y) = eT := funext (omegaHat_gT h)
  rw [h1, omegaHat, subst_pB, map_multiset_prod, Multiset.map_map]
  have h2 : (⇑(sig (cOm x y)) ∘ fun k => coeff k (G0 x y)) = fun k => coeff k (E0 F) := by
    funext k
    simp only [Function.comp_apply, sig_coeff, map_sig_G0 h]
  rw [h2]

/-- Lemma 2: `ρ̂_{q,t}(e_Λ) = t^{|Λᵃ|} g_Λ(t,q)`. -/
theorem rhoHat_eB {x y : F} (h : Generic x y) (Λ : SPar) :
    rhoHat x y (eB Λ) = y ^ Λ.aSum • gB y x Λ := by
  have e2 := congrArg (rhoHat x y) (rhoHat_gB h.swap Λ)
  rw [rhoHat_rhoHat h.swap, map_smul] at e2
  rw [e2, smul_smul, ← mul_pow, mul_inv_cancel₀ h.2.1, one_pow, one_smul]

theorem subst_one_mem_Asec (κ : F) (c : ℕ → F) {n m : ℕ} {f : SA F} (hf : f ∈ Asec F n m) :
    subst κ 1 c f ∈ Asec F n m := by
  have hle : Submodule.map (subst κ 1 c).toLinearMap (Asec F n m) ≤ Asec F n m := by
    rw [Asec, Submodule.map_span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [AlgHom.toLinearMap_apply, subst_bA]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  exact hle (Submodule.mem_map_of_mem hf)

end CZ

/-! ## The fermionic sign `(-1)^(m choose 2)` -/

theorem choose_two_add_four (m : ℕ) : (m + 4).choose 2 = m.choose 2 + (4 * m + 6) := by
  have h1 : (m + 4).choose 2 = (m + 3).choose 1 + (m + 3).choose 2 :=
    Nat.choose_succ_succ' (m + 3) 1
  have h2 : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 :=
    Nat.choose_succ_succ' (m + 2) 1
  have h3 : (m + 2).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 :=
    Nat.choose_succ_succ' (m + 1) 1
  have h4 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ' m 1
  rw [h1, h2, h3, h4, Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right,
    Nat.choose_one_right]
  omega

theorem fsign_add_four (m : ℕ) : (fsign (m + 4) : F) = fsign m := by
  rw [fsign, fsign, choose_two_add_four, pow_add, show 4 * m + 6 = 2 * (2 * m + 3) by ring,
    pow_mul, neg_one_sq, one_pow, mul_one]

theorem fsign_mod_four (m : ℕ) : (fsign m : F) = fsign (m % 4) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 4 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      rw [fsign_add_four, ih k (by omega), Nat.add_mod_right]

/-- `(-1)^(m choose 2) = -1` exactly when `m ≡ 2, 3 (mod 4)`. -/
theorem fsign_eq_neg_one {m : ℕ} (hm : m % 4 = 2 ∨ m % 4 = 3) : (fsign m : F) = -1 := by
  rw [fsign_mod_four]
  rcases hm with h | h <;> rw [h]
  · rw [fsign, show Nat.choose 2 2 = 1 from rfl, pow_one]
  · rw [fsign, show Nat.choose 3 2 = 3 from rfl]
    norm_num

theorem fsign_eq_one {m : ℕ} (hm : m % 4 = 0 ∨ m % 4 = 1) : (fsign m : F) = 1 := by
  rw [fsign_mod_four]
  rcases hm with h | h <;> rw [h]
  · rw [fsign, show Nat.choose 0 2 = 0 from rfl, pow_zero]
  · rw [fsign, show Nat.choose 1 2 = 0 from rfl, pow_zero]

/-- Dominance comparisons are decided classically (only used to form finite lower sets). -/
noncomputable instance : DecidableRel ((· < ·) : SPar → SPar → Prop) :=
  fun _ _ => Classical.propDecidable _

/-! ## Linear-algebra helpers -/

theorem exists_coeffs {v : SPar → SA F} {I : Finset SPar} {f : SA F}
    (hf : f ∈ Submodule.span F (v '' ↑I)) : ∃ c : SPar → F, f = ∑ Λ ∈ I, c Λ • v Λ := by
  rw [Finsupp.mem_span_image_iff_linearCombination] at hf
  obtain ⟨l, hl, rfl⟩ := hf
  refine ⟨l, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_subset
  · intro x hx
    exact Finset.mem_coe.mp ((Finsupp.mem_supported F l).mp hl (Finset.mem_coe.mpr hx))
  · intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_smul]

/-- Strong induction along `<` on a finite set of superpartitions. -/
theorem lt_induction (I : Finset SPar) (p : SPar → Prop)
    (h : ∀ Λ ∈ I, (∀ Ω ∈ I, Ω < Λ → p Ω) → p Λ) : ∀ Λ ∈ I, p Λ := by
  suffices H : ∀ k, ∀ Λ ∈ I, (I.filter (· < Λ)).card = k → p Λ from
    fun Λ hΛ => H _ Λ hΛ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Λ hΛ hk
    apply h Λ hΛ
    intro Ω hΩ hlt
    refine ih _ ?_ Ω hΩ rfl
    rw [← hk]
    apply Finset.card_lt_card
    refine ⟨fun Γ hΓ => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hΓ ⊢
      exact ⟨hΓ.1, hΓ.2.trans hlt⟩
    · exact lt_irrefl Ω (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hΩ, hlt⟩))).2

theorem linInd_of_pairing {I : Finset SPar} {u v : SPar → SA F}
    (B : SA F →ₗ[F] SA F →ₗ[F] F) (hdiag : ∀ Γ ∈ I, B (u Γ) (v Γ) ≠ 0)
    (hoff : ∀ Γ ∈ I, ∀ Λ ∈ I, Γ ≠ Λ → B (u Γ) (v Λ) = 0) :
    LinearIndependent F (fun Λ : I => v Λ) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h := congrArg (B (u i)) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (hdiag i i.2)
  · intro j _ hj
    rw [map_smul, hoff i i.2 j j.2 (fun e => hj (Subtype.ext e).symm), smul_zero]
  · intro h'
    exact absurd hi h'

theorem range_eq_image (f : SPar → SA F) (I : Finset SPar) :
    Set.range (fun Λ : I => f Λ) = f '' ↑I := by
  ext y
  simp

/-! ## The monomial basis, the operator `T_c`, and the Macdonald data in a sector -/

/-- `(x, y)` lies in the orbit of `(q, t)` under `(q,t) ↦ (t,q)` and `(q,t) ↦ (q⁻¹,t⁻¹)`. -/
def Orbit (q t x y : F) : Prop :=
  (x = q ∧ y = t) ∨ (x = t ∧ y = q) ∨ (x = q⁻¹ ∧ y = t⁻¹) ∨ (x = t⁻¹ ∧ y = q⁻¹)

theorem Orbit.self (q t : F) : Orbit q t q t := Or.inl ⟨rfl, rfl⟩

theorem Orbit.swap {q t x y : F} (h : Orbit q t x y) : Orbit q t y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem Orbit.inv {q t x y : F} (h : Orbit q t x y) : Orbit q t x⁻¹ y⁻¹ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inl ⟨inv_inv _, inv_inv _⟩
  · exact Or.inr (Or.inl ⟨inv_inv _, inv_inv _⟩)

theorem Orbit.generic {q t x y : F} (hg : Generic q t) (h : Orbit q t x y) : Generic x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hg
  · exact hg.swap
  · exact hg.inv
  · exact hg.swap.inv

/-- Monomial coordinate `[m_Γ] f = (-1)^(m choose 2) ⟨g_Γ(q,t), f⟩_{q,t}`. -/
def mcoord (q t : F) (m : ℕ) (Γ : SPar) (f : SA F) : F := fsign m * ip q t (gB q t Γ) f

/-- The operator `T_c` on `𝖠[n|m]`, diagonal in the monomial basis:
`T_c f = ∑_Ω c^{|Ωᵃ|} [m_Ω] f · m_Ω` (compendium Eq. (4.69): `T_q m_Λ = q^{|Λᵃ|} m_Λ`). -/
def Tq (mB : SPar → SA F) (q t : F) (n m : ℕ) (c : F) (f : SA F) : SA F :=
  ∑ Ω ∈ SPar.spars n m, (c ^ Ω.aSum * mcoord q t m Ω f) • mB Ω

/-- `{Ω ∈ SPar(n|m) : Ω < Λ}` in dominance order. -/
def lowerSet (n m : ℕ) (Λ : SPar) : Finset SPar := (SPar.spars n m).filter (· < Λ)

theorem lowerSet_span_mono (v : SPar → SA F) {n m : ℕ} {Ω Λ : SPar} (h : Ω < Λ) :
    Submodule.span F (v '' ↑(lowerSet n m Ω)) ≤ Submodule.span F (v '' ↑(lowerSet n m Λ)) :=
  Submodule.span_mono (Set.image_mono fun Γ hΓ => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hΓ
    exact Finset.mem_filter.mpr ⟨h1, h2.trans h⟩)

/-- Hypotheses for the sector `𝖠[n|m]` at the generic pair `(q,t)` (and its orbit):
* `mB` is the monomial basis `m_Λ` of `𝖠[n|m]`, characterised by the Cauchy duality
  `⟨g_Γ(x,y), m_Ω⟩_{x,y} = (-1)^(m choose 2) δ_{ΓΩ}` (compendium Eq. (4.78));
* `elem_tri`: `e_{Λ'} = (-1)^(m choose 2) m_Λ + ∑_{Ω < Λ} a_{ΛΩ} m_Ω`;
* `P x y` are the Macdonald superpolynomials `P_Λ(x,y)`: unitriangular in the monomial basis
  (`P_tri`) and orthogonal (`P_orth`), with parameter inversion `T_x P_Λ(x,y) = x^{|Λᵃ|} P_Λ(x⁻¹,y⁻¹)`
  (`P_inv`, compendium Eq. (4.70)). -/
structure MacdonaldSector (q t : F) (n m : ℕ) where
  mB : SPar → SA F
  P : F → F → SPar → SA F
  mB_span : Submodule.span F (mB '' ↑(SPar.spars n m)) = Asec F n m
  mB_dual : ∀ x y, Orbit q t x y → ∀ Γ ∈ SPar.spars n m, ∀ Ω ∈ SPar.spars n m,
    ip x y (gB x y Γ) (mB Ω) = if Γ = Ω then fsign m else 0
  elem_tri : ∀ Λ ∈ SPar.spars n m,
    (eB Λ.conj : SA F) - (fsign m : F) • mB Λ ∈ Submodule.span F (mB '' ↑(lowerSet n m Λ))
  P_tri : ∀ x y, Orbit q t x y → ∀ Λ ∈ SPar.spars n m,
    P x y Λ - mB Λ ∈ Submodule.span F (mB '' ↑(lowerSet n m Λ))
  P_orth : ∀ x y, Orbit q t x y → ∀ Λ ∈ SPar.spars n m, ∀ Ω ∈ SPar.spars n m, Λ ≠ Ω →
    ip x y (P x y Λ) (P x y Ω) = 0
  P_inv : ∀ x y, Orbit q t x y → ∀ Λ ∈ SPar.spars n m,
    Tq mB q t n m x (P x y Λ) = x ^ Λ.aSum • P x⁻¹ y⁻¹ Λ

namespace MacdonaldSector

variable {q t : F} {n m : ℕ} (D : MacdonaldSector q t n m)

/-- `b_Λ(x,y) = (-1)^(m choose 2) ⟨P_Λ(x,y), P_Λ(x,y)⟩_{x,y}⁻¹` (compendium Eq. (4.92)). -/
def bnorm (x y : F) (Λ : SPar) : F := fsign m / ip x y (D.P x y Λ) (D.P x y Λ)

/-- `Q_Λ(x,y) = b_Λ(x,y) P_Λ(x,y)`, so `⟨P_Λ, Q_Ω⟩ = (-1)^(m choose 2) δ_{ΛΩ}`. -/
def Q (x y : F) (Λ : SPar) : SA F := D.bnorm x y Λ • D.P x y Λ

/-- `T^⊥_c`, the adjoint of `T_c` for `⟨·,·⟩_{q,t}`, written in the basis `g_Λ(q,t)`. -/
def TqAdj (c : F) (f : SA F) : SA F :=
  ∑ Λ ∈ SPar.spars n m, (c ^ Λ.aSum * (fsign m * ip q t f (D.mB Λ))) • gB q t Λ

theorem TqAdj_adjoint (c : F) (f z : SA F) :
    ip q t (D.TqAdj c f) z = ip q t f (Tq D.mB q t n m c z) := by
  simp only [TqAdj, Tq, mcoord, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun Λ _ => ?_
  rw [ip_symm q t f (D.mB Λ)]
  ring

theorem mB_mem {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) : D.mB Λ ∈ Asec F n m := by
  rw [← D.mB_span]
  exact Submodule.subset_span ⟨Λ, hΛ, rfl⟩

theorem lower_le (Λ : SPar) : Submodule.span F (D.mB '' ↑(lowerSet n m Λ)) ≤ Asec F n m := by
  rw [← D.mB_span]
  exact Submodule.span_mono (Set.image_mono fun Ω hΩ => (Finset.mem_filter.mp hΩ).1)

theorem P_mem {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    D.P x y Λ ∈ Asec F n m := by
  have := Submodule.add_mem _ (D.lower_le Λ (D.P_tri x y hxy Λ hΛ)) (D.mB_mem hΛ)
  rwa [sub_add_cancel] at this

theorem dual_sum {x y : F} (hxy : Orbit q t x y) {Γ : SPar} (hΓ : Γ ∈ SPar.spars n m)
    (c : SPar → F) :
    ip x y (gB x y Γ) (∑ Λ ∈ SPar.spars n m, c Λ • D.mB Λ) = c Γ * fsign m := by
  rw [map_sum, Finset.sum_eq_single Γ]
  · rw [map_smul, D.mB_dual x y hxy Γ hΓ Γ hΓ, if_pos rfl, smul_eq_mul]
  · intro Λ hΛ hne
    rw [map_smul, D.mB_dual x y hxy Γ hΓ Λ hΛ, if_neg (Ne.symm hne), smul_zero]
  · intro h
    exact absurd hΓ h

/-- Expansion of `f ∈ 𝖠[n|m]` in the monomial basis, with coordinates read off by Cauchy duality. -/
theorem mexpand {x y : F} (hxy : Orbit q t x y) {f : SA F} (hf : f ∈ Asec F n m) :
    f = ∑ Λ ∈ SPar.spars n m, (fsign m * ip x y (gB x y Λ) f) • D.mB Λ := by
  rw [← D.mB_span] at hf
  obtain ⟨c, rfl⟩ := exists_coeffs hf
  refine Finset.sum_congr rfl fun Λ hΛ => ?_
  rw [D.dual_sum hxy hΛ]
  congr 1
  linear_combination (-c Λ) * fsign_mul_self (F := F) m

include D in
theorem mcoord_eq {x y : F} (hxy : Orbit q t x y) {f : SA F} (hf : f ∈ Asec F n m) {Γ : SPar}
    (hΓ : Γ ∈ SPar.spars n m) : mcoord q t m Γ f = fsign m * ip x y (gB x y Γ) f := by
  rw [mcoord]
  conv_lhs => rw [D.mexpand hxy hf]
  rw [D.dual_sum (Orbit.self q t) hΓ]
  linear_combination (fsign m * ip x y (gB x y Γ) f) * fsign_mul_self (F := F) m

/-- `T_c m_Λ = c^{|Λᵃ|} m_Λ`. -/
theorem Tq_mB (c : F) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    Tq D.mB q t n m c (D.mB Λ) = c ^ Λ.aSum • D.mB Λ := by
  rw [Tq, Finset.sum_eq_single Λ]
  · rw [mcoord, D.mB_dual q t (Orbit.self q t) Λ hΛ Λ hΛ, if_pos rfl, fsign_mul_self, mul_one]
  · intro Ω hΩ hne
    rw [mcoord, D.mB_dual q t (Orbit.self q t) Ω hΩ Λ hΛ, if_neg hne, mul_zero, mul_zero,
      zero_smul]
  · intro h
    exact absurd hΛ h

theorem Tq_smul (mB : SPar → SA F) (c a : F) (f : SA F) :
    Tq mB q t n m c (a • f) = a • Tq mB q t n m c f := by
  simp only [Tq, mcoord, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  congr 1
  ring

theorem mB_linInd {x y : F} (hxy : Orbit q t x y) :
    LinearIndependent F (fun Λ : SPar.spars n m => D.mB Λ) :=
  linInd_of_pairing (u := gB x y) (ip x y)
    (fun Γ hΓ => by rw [D.mB_dual x y hxy Γ hΓ Γ hΓ, if_pos rfl]; exact fsign_ne_zero m)
    (fun Γ hΓ Λ hΛ hne => by rw [D.mB_dual x y hxy Γ hΓ Λ hΛ, if_neg hne])

include D in
theorem gB_linInd {x y : F} (hxy : Orbit q t x y) :
    LinearIndependent F (fun Λ : SPar.spars n m => gB x y Λ) :=
  linInd_of_pairing (u := D.mB) (ip x y).flip
    (fun Γ hΓ => by
      rw [LinearMap.flip_apply, D.mB_dual x y hxy Γ hΓ Γ hΓ, if_pos rfl]; exact fsign_ne_zero m)
    (fun Γ hΓ Λ hΛ hne => by
      rw [LinearMap.flip_apply, D.mB_dual x y hxy Λ hΛ Γ hΓ, if_neg (Ne.symm hne)])

include D in
/-- The `g_Λ(x,y)`, `Λ ⊢ (n|m)`, span `𝖠[n|m]`. -/
theorem span_gB {x y : F} (hxy : Orbit q t x y) :
    Submodule.span F (gB x y '' ↑(SPar.spars n m)) = Asec F n m := by
  have hmB : Submodule.span F (Set.range fun Λ : SPar.spars n m => D.mB Λ) = Asec F n m := by
    rw [range_eq_image]
    exact D.mB_span
  rw [← range_eq_image, ← hmB]
  have : FiniteDimensional F (Submodule.span F (Set.range fun Λ : SPar.spars n m => D.mB Λ)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le, hmB]
    rintro _ ⟨Λ, rfl⟩
    exact gB_mem_spars x y Λ.2
  · rw [finrank_span_eq_card (D.gB_linInd hxy), finrank_span_eq_card (D.mB_linInd hxy)]

theorem mB_sub_P_mem {x y : F} (hxy : Orbit q t x y) : ∀ Λ ∈ SPar.spars n m,
    D.mB Λ - D.P x y Λ ∈ Submodule.span F (D.P x y '' ↑(lowerSet n m Λ)) := by
  refine lt_induction (SPar.spars n m) _ fun Λ hΛ ih => ?_
  have hle : Submodule.span F (D.mB '' ↑(lowerSet n m Λ)) ≤
      Submodule.span F (D.P x y '' ↑(lowerSet n m Λ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨Ω, hΩ, rfl⟩
    obtain ⟨hΩI, hΩΛ⟩ := Finset.mem_filter.mp hΩ
    have h1 := lowerSet_span_mono (D.P x y) hΩΛ (ih Ω hΩI hΩΛ)
    have h2 : D.P x y Ω ∈ Submodule.span F (D.P x y '' ↑(lowerSet n m Λ)) :=
      Submodule.subset_span ⟨Ω, hΩ, rfl⟩
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this
  rw [← neg_sub]
  exact Submodule.neg_mem _ (hle (D.P_tri x y hxy Λ hΛ))

theorem Asec_le_spanP {x y : F} (hxy : Orbit q t x y) :
    Asec F n m ≤ Submodule.span F (D.P x y '' ↑(SPar.spars n m)) := by
  rw [← D.mB_span, Submodule.span_le]
  rintro _ ⟨Λ, hΛ, rfl⟩
  have h1 : D.mB Λ - D.P x y Λ ∈ Submodule.span F (D.P x y '' ↑(SPar.spars n m)) :=
    Submodule.span_mono (Set.image_mono fun Ω hΩ => (Finset.mem_filter.mp hΩ).1)
      (D.mB_sub_P_mem hxy Λ hΛ)
  have h2 : D.P x y Λ ∈ Submodule.span F (D.P x y '' ↑(SPar.spars n m)) :=
    Submodule.subset_span ⟨Λ, hΛ, rfl⟩
  have := Submodule.add_mem _ h1 h2
  rw [sub_add_cancel] at this
  exact this

theorem ip_gB_lower {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m)
    {f : SA F} (hf : f ∈ Submodule.span F (D.mB '' ↑(lowerSet n m Λ))) :
    ip x y (gB x y Λ) f = 0 := by
  obtain ⟨c, rfl⟩ := exists_coeffs hf
  rw [map_sum]
  refine Finset.sum_eq_zero fun Ω hΩ => ?_
  obtain ⟨hΩI, hΩΛ⟩ := Finset.mem_filter.mp hΩ
  rw [map_smul, D.mB_dual x y hxy Λ hΛ Ω hΩI, if_neg (ne_of_lt hΩΛ).symm, smul_zero]

theorem ip_gB_P {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    ip x y (gB x y Λ) (D.P x y Λ) = fsign m := by
  have h := D.ip_gB_lower hxy hΛ (D.P_tri x y hxy Λ hΛ)
  rwa [map_sub, D.mB_dual x y hxy Λ hΛ Λ hΛ, if_pos rfl, sub_eq_zero] at h

theorem P_ne_zero {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    D.P x y Λ ≠ 0 := fun h => fsign_ne_zero (F := F) m (by
  rw [← D.ip_gB_P hxy hΛ, h, map_zero])

theorem normP_ne_zero {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    ip x y (D.P x y Λ) (D.P x y Λ) ≠ 0 := by
  intro hN
  obtain ⟨c, hc⟩ := exists_coeffs (D.Asec_le_spanP hxy (gB_mem_spars x y hΛ))
  have h := D.ip_gB_P hxy hΛ
  rw [hc, map_sum, LinearMap.sum_apply, Finset.sum_eq_single Λ] at h
  · rw [map_smul, LinearMap.smul_apply, hN, smul_zero] at h
    exact fsign_ne_zero m h.symm
  · intro Ω hΩ hne
    rw [map_smul, LinearMap.smul_apply, D.P_orth x y hxy Ω hΩ Λ hΛ hne, smul_zero]
  · intro h'
    exact absurd hΛ h'

theorem bnorm_ne_zero {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    D.bnorm x y Λ ≠ 0 :=
  div_ne_zero (fsign_ne_zero m) (D.normP_ne_zero hxy hΛ)

theorem Q_ne_zero {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    D.Q x y Λ ≠ 0 :=
  smul_ne_zero (D.bnorm_ne_zero hxy hΛ) (D.P_ne_zero hxy hΛ)

/-- Orthogonal expansion in the basis `P_Γ(x,y)` of `𝖠[n|m]`. -/
theorem orth_expand {x y : F} (hxy : Orbit q t x y) {z : SA F} (hz : z ∈ Asec F n m) :
    z = ∑ Γ ∈ SPar.spars n m,
      (ip x y z (D.P x y Γ) / ip x y (D.P x y Γ) (D.P x y Γ)) • D.P x y Γ := by
  obtain ⟨c, hc⟩ := exists_coeffs (D.Asec_le_spanP hxy hz)
  subst hc
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  congr 1
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single Γ, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_div_assoc, div_self (D.normP_ne_zero hxy hΓ), mul_one]
  · intro Ω hΩ hne
    rw [map_smul, LinearMap.smul_apply, D.P_orth x y hxy Ω hΩ Γ hΓ hne, smul_zero]
  · intro h'
    exact absurd hΓ h'

theorem ip_P_mB {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    ip x y (D.P x y Λ) (D.mB Λ) = ip x y (D.P x y Λ) (D.P x y Λ) := by
  obtain ⟨c, hc⟩ := exists_coeffs (D.mB_sub_P_mem hxy Λ hΛ)
  have h0 : ip x y (D.P x y Λ) (D.mB Λ - D.P x y Λ) = 0 := by
    rw [hc, map_sum]
    refine Finset.sum_eq_zero fun Ω hΩ => ?_
    obtain ⟨hΩI, hΩΛ⟩ := Finset.mem_filter.mp hΩ
    rw [map_smul, D.P_orth x y hxy Λ hΛ Ω hΩI (ne_of_lt hΩΛ).symm, smul_zero]
  rwa [map_sub, sub_eq_zero] at h0

theorem mB_sub_e_mem : ∀ Λ ∈ SPar.spars n m,
    D.mB Λ - (fsign m : F) • (eB Λ.conj : SA F) ∈
      Submodule.span F ((fun Γ : SPar => (eB Γ.conj : SA F)) '' ↑(lowerSet n m Λ)) := by
  refine lt_induction (SPar.spars n m) _ fun Λ hΛ ih => ?_
  have hle : Submodule.span F (D.mB '' ↑(lowerSet n m Λ)) ≤
      Submodule.span F ((fun Γ : SPar => (eB Γ.conj : SA F)) '' ↑(lowerSet n m Λ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨Ω, hΩ, rfl⟩
    obtain ⟨hΩI, hΩΛ⟩ := Finset.mem_filter.mp hΩ
    have h1 := lowerSet_span_mono (fun Γ : SPar => (eB Γ.conj : SA F)) hΩΛ (ih Ω hΩI hΩΛ)
    have h2 : fsign m • (eB Ω.conj : SA F) ∈
        Submodule.span F ((fun Γ : SPar => (eB Γ.conj : SA F)) '' ↑(lowerSet n m Λ)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Ω, hΩ, rfl⟩)
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this
  have h := hle (D.elem_tri Λ hΛ)
  have hrw : D.mB Λ - (fsign m : F) • (eB Λ.conj : SA F) =
      (-fsign m : F) • ((eB Λ.conj : SA F) - (fsign m : F) • D.mB Λ) := by
    rw [smul_sub, smul_smul, neg_mul, fsign_mul_self, neg_one_smul, sub_neg_eq_add, neg_smul]
    abel
  rw [hrw]
  exact Submodule.smul_mem _ _ h

theorem spanmB_le_spanE (Λ : SPar) :
    Submodule.span F (D.mB '' ↑(lowerSet n m Λ)) ≤
      Submodule.span F ((fun Γ : SPar => (eB Γ.conj : SA F)) '' ↑(lowerSet n m Λ)) := by
  rw [Submodule.span_le]
  rintro _ ⟨Ω, hΩ, rfl⟩
  obtain ⟨hΩI, hΩΛ⟩ := Finset.mem_filter.mp hΩ
  have h1 := lowerSet_span_mono (fun Γ : SPar => (eB Γ.conj : SA F)) hΩΛ (D.mB_sub_e_mem Ω hΩI)
  have h2 : fsign m • (eB Ω.conj : SA F) ∈
      Submodule.span F ((fun Γ : SPar => (eB Γ.conj : SA F)) '' ↑(lowerSet n m Λ)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Ω, hΩ, rfl⟩)
  have := Submodule.add_mem _ h1 h2
  rwa [sub_add_cancel] at this

/-- `P_Λ(x,y) = (-1)^(m choose 2) e_{Λ'} + ∑_{Γ < Λ} d_Γ e_{Γ'}`. -/
theorem P_sub_e_mem {x y : F} (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    D.P x y Λ - (fsign m : F) • (eB Λ.conj : SA F) ∈
      Submodule.span F ((fun Γ : SPar => (eB Γ.conj : SA F)) '' ↑(lowerSet n m Λ)) := by
  have := Submodule.add_mem _ (D.spanmB_le_spanE Λ (D.P_tri x y hxy Λ hΛ)) (D.mB_sub_e_mem Λ hΛ)
  rwa [sub_add_sub_cancel] at this

section CZ

variable [CharZero F]

/-- The first duality `ω̂_{x,y}(P_Λ(x,y)) = (-1)^(m choose 2) (x/y)^n Q_{Λ'}(y⁻¹, x⁻¹)`
([BF2, Theorem 18]; compendium Eq. (4.93)), on the orbit of `(q,t)`. -/
def FirstDuality : Prop := ∀ x y, Orbit q t x y → ∀ Λ ∈ SPar.spars n m,
  omegaHat x y (D.P x y Λ) = (fsign m : F) • (x / y) ^ n • D.Q y⁻¹ x⁻¹ Λ.conj

/-- Lemma 4 (operator form): `ρ̂_{q,t} = ω̂_{q,t} ∘ T^⊥_{q⁻¹}` on `𝖠[n|m]`. -/
theorem rhoHat_eq_omegaHat_TqAdj (hgen : Generic q t) {f : SA F} (hf : f ∈ Asec F n m) :
    rhoHat q t f = omegaHat q t (D.TqAdj q⁻¹ f) := by
  rw [← D.span_gB (Orbit.self q t)] at hf
  obtain ⟨c, rfl⟩ := exists_coeffs hf
  have hcoef : ∀ Λ ∈ SPar.spars n m,
      fsign m * ip q t (∑ Γ ∈ SPar.spars n m, c Γ • gB q t Γ) (D.mB Λ) = c Λ := by
    intro Λ hΛ
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single Λ, map_smul, LinearMap.smul_apply,
      D.mB_dual q t (Orbit.self q t) Λ hΛ Λ hΛ, if_pos rfl, smul_eq_mul]
    · linear_combination (c Λ) * fsign_mul_self (F := F) m
    · intro Ω hΩ hne
      rw [map_smul, LinearMap.smul_apply, D.mB_dual q t (Orbit.self q t) Ω hΩ Λ hΛ, if_neg hne,
        smul_zero]
    · intro h
      exact absurd hΛ h
  have hT : D.TqAdj q⁻¹ (∑ Γ ∈ SPar.spars n m, c Γ • gB q t Γ) =
      ∑ Λ ∈ SPar.spars n m, (q⁻¹ ^ Λ.aSum * c Λ) • gB q t Λ := by
    rw [TqAdj]
    exact Finset.sum_congr rfl fun Λ hΛ => by rw [hcoef Λ hΛ]
  rw [hT, map_sum, map_sum]
  refine Finset.sum_congr rfl fun Λ hΛ => ?_
  rw [map_smul, map_smul, rhoHat_gB hgen, omegaHat_gB hgen, smul_smul, mul_comm]

/-- Lemma 4 (adjoint form): `⟨ρ̂_{x,y} f, z⟩_{y,x} = ⟨f, T_{x⁻¹} ω̂_{y,x} z⟩_{x,y}`. -/
theorem lemma4 (hgen : Generic q t) {x y : F} (hxy : Orbit q t x y) {f z : SA F}
    (hf : f ∈ Asec F n m) (hz : z ∈ Asec F n m) :
    ip y x (rhoHat x y f) z = ip x y f (Tq D.mB q t n m x⁻¹ (omegaHat y x z)) := by
  have hg : Generic x y := hxy.generic hgen
  have hw : omegaHat y x z ∈ Asec F n m := subst_one_mem_Asec _ _ hz
  rw [← D.span_gB hxy] at hf
  obtain ⟨c, rfl⟩ := exists_coeffs hf
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun Λ hΛ => ?_
  simp only [map_smul, LinearMap.smul_apply]
  congr 1
  rw [rhoHat_gB hg, map_smul, LinearMap.smul_apply, ← omegaHat_gB hg, omegaHat_adjoint hg, Tq,
    map_sum, Finset.sum_eq_single Λ]
  · rw [map_smul, D.mB_dual x y hxy Λ hΛ Λ hΛ, if_pos rfl, D.mcoord_eq hxy hw hΛ, smul_eq_mul,
      smul_eq_mul]
    linear_combination (-(x⁻¹ ^ Λ.aSum * ip x y (gB x y Λ) (omegaHat y x z))) *
      fsign_mul_self (F := F) m
  · intro Ω hΩ hne
    rw [map_smul, D.mB_dual x y hxy Λ hΛ Ω hΩ, if_neg (Ne.symm hne), smul_zero]
  · intro h'
    exact absurd hΛ h'

include D in
theorem rho_mem (hgen : Generic q t) {x y : F} (hxy : Orbit q t x y) {f : SA F}
    (hf : f ∈ Asec F n m) : rhoHat x y f ∈ Asec F n m := by
  have hg := hxy.generic hgen
  rw [← D.span_gB hxy] at hf
  obtain ⟨c, rfl⟩ := exists_coeffs hf
  rw [map_sum]
  refine Submodule.sum_mem _ fun Λ hΛ => ?_
  rw [map_smul, rhoHat_gB hg]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eB_mem_spars hΛ))

/-- Pairing formula (5): `⟨ρ̂_{x,y} P_Λ(x,y), P_Γ(y,x)⟩_{y,x}`. -/
theorem pair_value (hgen : Generic q t) (hFD : D.FirstDuality) {x y : F} (hxy : Orbit q t x y)
    {Λ Γ : SPar} (hΛ : Λ ∈ SPar.spars n m) (hΓ : Γ ∈ SPar.spars n m) :
    ip y x (rhoHat x y (D.P x y Λ)) (D.P y x Γ) =
      (fsign m * (y / x) ^ n * D.bnorm x⁻¹ y⁻¹ Γ.conj * x⁻¹ ^ Γ.conj.aSum) *
        ip x y (D.P x y Λ) (D.P x y Γ.conj) := by
  have hyx := hxy.swap
  rw [D.lemma4 hgen hxy (D.P_mem hxy hΛ) (D.P_mem hyx hΓ), hFD y x hyx Γ hΓ, Q, Tq_smul, Tq_smul,
    Tq_smul, D.P_inv x⁻¹ y⁻¹ hxy.inv Γ.conj (SPar.conj_mem_spars hΓ), inv_inv, inv_inv]
  simp only [map_smul, smul_eq_mul]
  ring

theorem ip_rho_mB (hgen : Generic q t) {x y : F} (hxy : Orbit q t x y) {Λ : SPar}
    (hΛ : Λ ∈ SPar.spars n m) :
    ip y x (rhoHat x y (D.P x y Λ)) (D.mB Λ.conj) = y ^ Λ.conj.aSum := by
  have hg := hxy.generic hgen
  have hyx := hxy.swap
  have hΛ' := SPar.conj_mem_spars hΛ
  obtain ⟨c, hc⟩ := exists_coeffs (D.P_sub_e_mem hxy hΛ)
  have hP : D.P x y Λ = (fsign m : F) • (eB Λ.conj : SA F) +
      ∑ Γ ∈ lowerSet n m Λ, c Γ • (eB Γ.conj : SA F) := by
    rw [← hc, add_sub_cancel]
  have h1 : ip y x (rhoHat x y (eB Λ.conj)) (D.mB Λ.conj) = y ^ Λ.conj.aSum * fsign m := by
    rw [rhoHat_eB hg, map_smul, LinearMap.smul_apply, D.mB_dual y x hyx _ hΛ' _ hΛ', if_pos rfl,
      smul_eq_mul]
  have h2 : ∀ Γ ∈ lowerSet n m Λ, ip y x (rhoHat x y (eB Γ.conj)) (D.mB Λ.conj) = 0 := by
    intro Γ hΓ
    obtain ⟨hΓI, hΓΛ⟩ := Finset.mem_filter.mp hΓ
    rw [rhoHat_eB hg, map_smul, LinearMap.smul_apply,
      D.mB_dual y x hyx _ (SPar.conj_mem_spars hΓI) _ hΛ', if_neg, smul_zero]
    intro h
    exact (ne_of_lt hΓΛ) (SPar.conj_injective h)
  rw [hP, map_add, map_smul, map_sum, map_add, map_smul, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, h1, smul_eq_mul,
    Finset.sum_eq_zero (fun Γ hΓ => by rw [map_smul, map_smul, LinearMap.smul_apply, h2 Γ hΓ,
      smul_zero]), add_zero]
  linear_combination (y ^ Λ.conj.aSum) * fsign_mul_self (F := F) m

/-- **Theorem 1** (second duality, sign-corrected), at every point of the orbit:
`ρ̂_{x,y}(P_Λ(x,y)) = (-1)^(m choose 2) y^{|Λ'ᵃ|} Q_{Λ'}(y,x)`. -/
theorem second_duality_P_orbit_ofFD (hgen : Generic q t) (hFD : D.FirstDuality) {x y : F}
    (hxy : Orbit q t x y) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    rhoHat x y (D.P x y Λ) = (fsign m : F) • y ^ Λ.conj.aSum • D.Q y x Λ.conj := by
  have hyx := hxy.swap
  have hΛ' := SPar.conj_mem_spars hΛ
  have hXmem : rhoHat x y (D.P x y Λ) ∈ Asec F n m := D.rho_mem hgen hxy (D.P_mem hxy hΛ)
  have hvan : ∀ Γ ∈ SPar.spars n m, Γ ≠ Λ.conj →
      ip y x (rhoHat x y (D.P x y Λ)) (D.P y x Γ) = 0 := by
    intro Γ hΓ hne
    rw [D.pair_value hgen hFD hxy hΛ hΓ,
      D.P_orth x y hxy Λ hΛ Γ.conj (SPar.conj_mem_spars hΓ) ?_, mul_zero]
    intro h
    apply hne
    rw [h, SPar.conj_conj]
  have hexp := D.orth_expand hyx hXmem
  rw [Finset.sum_eq_single Λ.conj (fun Γ hΓ hne => by rw [hvan Γ hΓ hne, zero_div, zero_smul])
    (fun h => absurd hΛ' h)] at hexp
  have hpair := D.ip_rho_mB hgen hxy hΛ
  rw [hexp, map_smul, LinearMap.smul_apply, D.ip_P_mB hyx hΛ', smul_eq_mul,
    div_mul_cancel₀ _ (D.normP_ne_zero hyx hΛ')] at hpair
  rw [hexp, hpair, Q, bnorm, smul_smul, smul_smul]
  congr 1
  linear_combination (-(y ^ Λ.conj.aSum / ip y x (D.P y x Λ.conj) (D.P y x Λ.conj))) *
    fsign_mul_self (F := F) m

/-- **Theorem 1**: `ρ̂_{q,t}(P_Λ(q,t)) = (-1)^(m choose 2) t^{|Λ'ᵃ|} Q_{Λ'}(t,q)`. -/
theorem second_duality_P_ofFD (hgen : Generic q t) (hFD : D.FirstDuality) {Λ : SPar}
    (hΛ : Λ ∈ SPar.spars n m) :
    rhoHat q t (D.P q t Λ) = (fsign m : F) • t ^ Λ.conj.aSum • D.Q t q Λ.conj :=
  D.second_duality_P_orbit_ofFD hgen hFD (Orbit.self q t) hΛ

/-- **Theorem 1**, dual form: `ρ̂_{q,t}(Q_Λ(q,t)) = (-1)^(m choose 2) q^{-|Λᵃ|} P_{Λ'}(t,q)`. -/
theorem second_duality_Q_ofFD (hgen : Generic q t) (hFD : D.FirstDuality) {Λ : SPar}
    (hΛ : Λ ∈ SPar.spars n m) :
    rhoHat q t (D.Q q t Λ) = (fsign m : F) • (q⁻¹) ^ Λ.aSum • D.P t q Λ.conj := by
  have h := D.second_duality_P_orbit_ofFD hgen hFD (Orbit.self q t).swap (SPar.conj_mem_spars hΛ)
  rw [SPar.conj_conj] at h
  have h2 := congrArg (rhoHat q t) h
  rw [rhoHat_rhoHat hgen.swap, map_smul, map_smul] at h2
  have hs := fsign_mul_self (F := F) m
  have hq : q⁻¹ ^ Λ.aSum * q ^ Λ.aSum = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hgen.1, one_pow]
  rw [h2, smul_smul, smul_smul, smul_smul]
  conv_lhs => rw [← one_smul F (rhoHat q t (D.Q q t Λ))]
  congr 1
  linear_combination (-(q⁻¹ ^ Λ.aSum * q ^ Λ.aSum)) * hs - hq

/-- **Corollary 2** (norm inversion):
`b_Λ(q⁻¹,t⁻¹) / b_Λ(q,t) = q^{|Λ| + |Λᵃ|} t^{|Λ'ᵃ|} / t^{|Λ|}`. -/
theorem norm_inversion_ofFD (hgen : Generic q t) (hFD : D.FirstDuality) {Λ : SPar}
    (hΛ : Λ ∈ SPar.spars n m) :
    D.bnorm q⁻¹ t⁻¹ Λ / D.bnorm q t Λ = q ^ (n + Λ.aSum) * t ^ Λ.conj.aSum / t ^ n := by
  have hself := Orbit.self q t
  have hΛ' := SPar.conj_mem_spars hΛ
  have hs := fsign_mul_self (F := F) m
  have hv := D.pair_value hgen hFD hself hΛ hΛ'
  rw [SPar.conj_conj, D.second_duality_P_ofFD hgen hFD hΛ, Q] at hv
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hv
  rw [show D.bnorm t q Λ.conj = fsign m / ip t q (D.P t q Λ.conj) (D.P t q Λ.conj) from rfl,
    div_mul_cancel₀ _ (D.normP_ne_zero hself.swap hΛ')] at hv
  have hv' : t ^ Λ.conj.aSum = fsign m * (t / q) ^ n * D.bnorm q⁻¹ t⁻¹ Λ * q⁻¹ ^ Λ.aSum *
      ip q t (D.P q t Λ) (D.P q t Λ) := by
    linear_combination hv - (t ^ Λ.conj.aSum) * hs
  have hqq : q ^ (n + Λ.aSum) * (t / q) ^ n * q⁻¹ ^ Λ.aSum = t ^ n := by
    rw [div_eq_mul_inv, mul_pow, pow_add, inv_pow, inv_pow]
    field_simp
    exact mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hgen.1) (pow_ne_zero _ hgen.1))
  rw [show D.bnorm q t Λ = fsign m / ip q t (D.P q t Λ) (D.P q t Λ) from rfl,
    div_div_eq_mul_div, div_eq_div_iff (fsign_ne_zero m) (pow_ne_zero _ hgen.2.1), hv']
  linear_combination (-(D.bnorm q⁻¹ t⁻¹ Λ * ip q t (D.P q t Λ) (D.P q t Λ) * t ^ n)) * hs +
    (-(D.bnorm q⁻¹ t⁻¹ Λ * ip q t (D.P q t Λ) (D.P q t Λ) * (fsign m * fsign m))) * hqq

/-- The signless printed statement fails whenever `m ≡ 2, 3 (mod 4)`. -/
theorem signless_fails_ofFD (hgen : Generic q t) (hFD : D.FirstDuality) {Λ : SPar}
    (hΛ : Λ ∈ SPar.spars n m) (hm : m % 4 = 2 ∨ m % 4 = 3) :
    rhoHat q t (D.P q t Λ) ≠ t ^ Λ.conj.aSum • D.Q t q Λ.conj := by
  rw [D.second_duality_P_ofFD hgen hFD hΛ, fsign_eq_neg_one hm,
    show ((-1 : F) • (t ^ Λ.conj.aSum • D.Q t q Λ.conj)) = -(t ^ Λ.conj.aSum • D.Q t q Λ.conj)
      from neg_one_smul F (t ^ Λ.conj.aSum • D.Q t q Λ.conj)]
  intro h
  have hQ : D.Q t q Λ.conj ≠ 0 := D.Q_ne_zero (Orbit.self q t).swap (SPar.conj_mem_spars hΛ)
  have h2 : (2 : F) • (t ^ Λ.conj.aSum • D.Q t q Λ.conj) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · rcases smul_eq_zero.mp h3 with h4 | h4
    · exact pow_ne_zero _ hgen.2.1 h4
    · exact hQ h4

end CZ

end MacdonaldSector

/-! ## The superpartition `(1, 0; )` and the explicit refutation -/

/-- The superpartition `Λ = (1, 0; )` of degree `(1|2)`: `Λ* = (1)`, `Λ⊛ = (2, 1)`. -/
def L10 : SPar where
  S := {(0, 0)}
  C := {(0, 0), (0, 1), (1, 0)}
  S_down p hp r hr := by
    rw [Finset.mem_singleton] at hp ⊢
    subst hp
    exact Prod.ext (Nat.le_zero.mp (Prod.le_def.mp hr).1) (Nat.le_zero.mp (Prod.le_def.mp hr).2)
  C_down p hp r hr := by
    obtain ⟨a, b⟩ := r
    obtain ⟨c, d⟩ := p
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
    rw [Prod.mk_le_mk] at hr
    omega
  S_sub := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    rw [hp]
    simp
  row_strip p hp r hr h := by
    have hCS : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) \ {(0, 0)} = {(0, 1), (1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hCS] at hp hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr
    rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all
  col_strip p hp r hr h := by
    have hCS : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) \ {(0, 0)} = {(0, 1), (1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hCS] at hp hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr
    rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all

theorem L10_sdiff : L10.C \ L10.S = {(0, 1), (1, 0)} := by
  ext ⟨a, b⟩
  simp only [L10, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem L10_mem : L10 ∈ SPar.spars 1 2 := by
  refine SPar.mem_spars.mpr ⟨Finset.card_singleton _, ?_⟩
  rw [SPar.fdeg, L10_sdiff]
  simp

theorem L10_conj : L10.conj = L10 := by
  refine SPar.ext' ?_ ?_
  · ext ⟨a, b⟩
    simp only [SPar.conj, SPar.mem_map_swap, Prod.swap_prod_mk, L10, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  · ext ⟨a, b⟩
    simp only [SPar.conj, SPar.mem_map_swap, Prod.swap_prod_mk, L10, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega

theorem L10_aSum : L10.aSum = 1 := by
  have h0 : SPar.rowLen L10.S 0 = 1 :=
    SPar.rowLen_of_mem_sdiff L10 (p := (0, 1)) (by rw [L10_sdiff]; simp)
  have h1 : SPar.rowLen L10.S 1 = 0 :=
    SPar.rowLen_of_mem_sdiff L10 (p := (1, 0)) (by rw [L10_sdiff]; simp)
  rw [SPar.aSum, SPar.aPart, SPar.fermRows, L10_sdiff]
  simp [Finset.image_insert, h0, h1]

theorem fsign_two : (fsign 2 : F) = -1 := fsign_eq_neg_one (Or.inl rfl)

section CZ

variable [CharZero F]

theorem rhoHat_pt_zero (q t : F) : rhoHat q t (pt 0) = pt 0 := by
  rw [rhoHat_pt, oddT, Finset.sum_range_one, pow_zero, one_smul, pow_zero, one_mul, beta,
    coeff_zero_expS, pt]

theorem rhoHat_pt_one (q t : F) : rhoHat q t (pt 1) = od 0 (coeff 1 (beta q)) - pt 1 := by
  rw [rhoHat_pt, oddT, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_zero,
    one_mul, pow_one, pow_one, coeff_succ_X_mul, beta, coeff_zero_expS, pt,
    sub_eq_add_neg, show ((-1 : F) • od 1 (1 : Bos F)) = -od 1 1 from neg_one_smul F (od 1 (1 : Bos F))]

omit [CharZero F] in
theorem od_mul_pt_zero (b : Bos F) : od 0 b * pt 0 = 0 := by
  rw [pt, od, od, Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.zero_tmul]

/-- `ρ̂_{q,t}(p̃₁p̃₀) = -p̃₁p̃₀`. -/
theorem rhoHat_P10 (q t : F) : rhoHat q t (pt 1 * pt 0) = -(pt 1 * pt 0) := by
  rw [map_mul, rhoHat_pt_one, rhoHat_pt_zero, sub_mul, od_mul_pt_zero, zero_sub]

omit [CharZero F] in
theorem extB_pair : (extB {0, 1} : Ext F) =
    ExteriorAlgebra.ι F (Finsupp.single 0 1) * ExteriorAlgebra.ι F (Finsupp.single 1 1) := by
  have hc : ({0, 1} : Finset ℕ).card = 2 := by simp
  have h0 : ({0, 1} : Finset ℕ).orderEmbOfFin hc 0 = 0 ∧
      ({0, 1} : Finset ℕ).orderEmbOfFin hc 1 = 1 := by
    have m0 := Finset.orderEmbOfFin_mem ({0, 1} : Finset ℕ) hc 0
    have m1 := Finset.orderEmbOfFin_mem ({0, 1} : Finset ℕ) hc 1
    have hlt := (({0, 1} : Finset ℕ).orderEmbOfFin hc).strictMono (show (0 : Fin 2) < 1 by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1
    omega
  rw [extB, ExteriorAlgebra.basis_apply_ofCard
    (Finsupp.basisSingleOne : Module.Basis ℕ F (ℕ →₀ F)) hc]
  show ExteriorAlgebra.ιMulti F 2
    (fun i => Finsupp.single (({0, 1} : Finset ℕ).orderEmbOfFin hc i) (1 : F)) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ, h0.1, h0.2]

omit [CharZero F] in
/-- `p̃₁p̃₀ = -p_{({0,1}, ∅)}` in the power-sum basis (whose odd factors increase). -/
theorem pt10_eq : (pt 1 * pt 0 : SA F) = -bA F ({0, 1}, 0) := by
  rw [bA_apply, extB_pair, ← MvPolynomial.C_apply, map_one, pt, pt, od, od,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.neg_tmul]
  congr 1
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

omit [CharZero F] in
/-- `⟨p̃₁p̃₀, p̃₁p̃₀⟩_{x,y} = (-1)^(2 choose 2) z_{(1,0;)}(x,y) = -x`. -/
theorem ip_P10 (x y : F) : ip x y (pt 1 * pt 0) (pt 1 * pt 0) = -x := by
  rw [pt10_eq]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [ip, ipW_basis, if_pos rfl, zW]
  have hc : ({0, 1} : Finset ℕ).card = 2 := by simp
  have hs : ({0, 1} : Finset ℕ).sum id = 1 := by simp
  simp only
  rw [hc, hs, Finsupp.prod_zero_index, fsign_two, pow_one, mul_one, neg_one_mul]

/-- **Explicit refutation of the printed (signless) statement at `Λ = (1,0;)`.**
`SPar(1|2) = {(1,0;)}`, so `P_{(1,0;)} = m_{(1,0;)} = p̃₁p̃₀`; with
`Q_{(1,0;)}(t,q) = (-1)^(2 choose 2) ⟨P, P⟩_{t,q}⁻¹ P` one gets
`ρ̂_{q,t}(P) = -t^{|Λ'ᵃ|} Q_{Λ'}(t,q) ≠ +t^{|Λ'ᵃ|} Q_{Λ'}(t,q)`. -/
theorem refutation_explicit {q t : F} (h : Generic q t) :
    rhoHat q t (pt 1 * pt 0) =
        -(t ^ L10.conj.aSum • ((fsign 2 / ip t q (pt 1 * pt 0) (pt 1 * pt 0)) • (pt 1 * pt 0))) ∧
      rhoHat q t (pt 1 * pt 0) ≠
        t ^ L10.conj.aSum • ((fsign 2 / ip t q (pt 1 * pt 0) (pt 1 * pt 0)) • (pt 1 * pt 0)) := by
  have hQ : t ^ L10.conj.aSum • ((fsign 2 / ip t q (pt 1 * pt 0) (pt 1 * pt 0)) • (pt 1 * pt 0)) =
      (pt 1 * pt 0 : SA F) := by
    rw [L10_conj, L10_aSum, ip_P10, fsign_two, smul_smul, pow_one, neg_div_neg_eq, one_div,
      mul_inv_cancel₀ h.2.1, one_smul]
  rw [hQ, rhoHat_P10]
  refine ⟨rfl, fun h' => ?_⟩
  have hne : (pt 1 * pt 0 : SA F) ≠ 0 := by
    rw [pt10_eq, neg_ne_zero]
    exact (bA F).ne_zero _
  have h2 : (2 : F) • (pt 1 * pt 0 : SA F) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h']
    exact neg_add_cancel _
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · exact hne h3

/-- The refutation inside any sector datum for `(1|2)`: `ρ̂_{q,t}(P_{(1,0;)}) = -t Q_{(1,0;)}(t,q)`. -/
theorem refutation_sector_ofFD {q t : F} (D : MacdonaldSector q t 1 2) (hgen : Generic q t)
    (hFD : D.FirstDuality) :
    rhoHat q t (D.P q t L10) = -(t ^ L10.conj.aSum • D.Q t q L10.conj) ∧
      rhoHat q t (D.P q t L10) ≠ t ^ L10.conj.aSum • D.Q t q L10.conj :=
  ⟨by rw [D.second_duality_P_ofFD hgen hFD L10_mem, fsign_two]
      exact neg_one_smul F (t ^ L10.conj.aSum • D.Q t q L10.conj),
    D.signless_fails_ofFD hgen hFD L10_mem (Or.inl rfl)⟩

end CZ

/-! ### Conjugation reverses dominance -/

namespace SPar

theorem rowCount_map_swap (D : Finset (ℕ × ℕ)) (l : ℕ) :
    rowCount (D.map swapEmb) l = (D.filter fun p => p.2 < l).card := by
  rw [rowCount, Finset.filter_map, Finset.card_map]
  rfl

theorem rowLen_map_swap (D : Finset (ℕ × ℕ)) (l : ℕ) :
    rowLen (D.map swapEmb) l = (D.filter fun p => p.2 = l).card := by
  rw [rowLen, Finset.filter_map, Finset.card_map]
  rfl

/-- For any finite set of cells: `#{col < l} + #{row < k} ≤ k l + |D|`. -/
theorem colCount_add_rowCount_le (D : Finset (ℕ × ℕ)) (k l : ℕ) :
    (D.filter fun p => p.2 < l).card + rowCount D k ≤ k * l + D.card := by
  have h1 : (D.filter fun p => p.1 < k).card =
      (D.filter fun p => p.1 < k ∧ p.2 < l).card + (D.filter fun p => p.1 < k ∧ ¬ p.2 < l).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h2.2 h1.2
  have h2 : (D.filter fun p => p.1 < k ∧ p.2 < l).card ≤ k * l := by
    calc (D.filter fun p => p.1 < k ∧ p.2 < l).card ≤ (Finset.range k ×ˢ Finset.range l).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact hp.2
      _ = k * l := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have h3 : (D.filter fun p => p.2 < l).card + (D.filter fun p => p.1 < k ∧ ¬ p.2 < l).card ≤
      D.card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h2.2 h1
  rw [rowCount, h1]
  omega

/-- For a down-closed diagram, equality is attained at `k = λ'_l` (the length of column `l`). -/
theorem colCount_add_rowCount_eq {D : Finset (ℕ × ℕ)} (hD : ∀ p ∈ D, ∀ r : ℕ × ℕ, r ≤ p → r ∈ D)
    (l : ℕ) : ∃ r, (D.filter fun p => p.2 < l).card + rowCount D r = r * l + D.card := by
  have hDs : ∀ p ∈ D.map swapEmb, ∀ r : ℕ × ℕ, r ≤ p → r ∈ D.map swapEmb := by
    intro p hp r hr
    exact mem_map_swap.mpr (hD _ (mem_map_swap.mp hp) _ (Prod.swap_le_swap.mpr hr))
  have hcol : ∀ i, (i, l) ∈ D ↔ i < rowLen (D.map swapEmb) l := by
    intro i
    rw [← mem_iff_lt_rowLen hDs l i, mem_map_swap]
    rfl
  generalize rowLen (D.map swapEmb) l = r at hcol
  refine ⟨r, ?_⟩
  have hA : (D.filter fun p => p.1 < r ∧ p.2 < l) = Finset.range r ×ˢ Finset.range l := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hD _ ((hcol i).mpr h1) _ (Prod.mk_le_mk.mpr ⟨le_rfl, h2.le⟩), h1, h2⟩
  have hB : (D.filter fun p => p.1 < r ∧ ¬ p.2 < l) = D.filter fun p => ¬ p.2 < l := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h0, _, h2⟩
      exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩
      refine ⟨h0, (hcol i).mp (hD _ h0 _ (Prod.mk_le_mk.mpr ⟨le_rfl, not_lt.mp h2⟩)), h2⟩
  have h1 : (D.filter fun p => p.1 < r).card =
      (D.filter fun p => p.1 < r ∧ p.2 < l).card + (D.filter fun p => p.1 < r ∧ ¬ p.2 < l).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h2.2 h1.2
  have h3 := Finset.card_filter_add_card_filter_not (s := D) (fun p => p.2 < l)
  rw [rowCount, h1, hA, hB, Finset.card_product, Finset.card_range, Finset.card_range]
  omega

theorem colCount_le_of_le {D E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, ∀ r : ℕ × ℕ, r ≤ p → r ∈ E)
    (hcard : D.card = E.card) (hrow : ∀ k, rowCount E k ≤ rowCount D k) (l : ℕ) :
    (D.filter fun p => p.2 < l).card ≤ (E.filter fun p => p.2 < l).card := by
  obtain ⟨r, hr⟩ := colCount_add_rowCount_eq hE l
  have h := colCount_add_rowCount_le D r l
  have := hrow r
  omega

/-- Conjugation reverses the dominance order. -/
theorem conj_le_conj {Ω Λ : SPar} (h : Ω ≤ Λ) : Λ.conj ≤ Ω.conj := by
  obtain ⟨hS, hC, hk⟩ := h
  refine ⟨?_, ?_, fun l => ⟨?_, ?_⟩⟩
  · show (Λ.S.map swapEmb).card = (Ω.S.map swapEmb).card
    rw [Finset.card_map, Finset.card_map, hS]
  · show (Λ.C.map swapEmb).card = (Ω.C.map swapEmb).card
    rw [Finset.card_map, Finset.card_map, hC]
  · show rowCount (Λ.S.map swapEmb) l ≤ rowCount (Ω.S.map swapEmb) l
    rw [rowCount_map_swap, rowCount_map_swap]
    exact colCount_le_of_le Ω.S_down hS.symm (fun k => (hk k).1) l
  · show rowCount (Λ.C.map swapEmb) l ≤ rowCount (Ω.C.map swapEmb) l
    rw [rowCount_map_swap, rowCount_map_swap]
    exact colCount_le_of_le Ω.C_down hC.symm (fun k => (hk k).2) l

theorem conj_lt_conj {Ω Λ : SPar} (h : Ω < Λ) : Λ.conj < Ω.conj :=
  lt_of_le_of_ne (conj_le_conj h.le) (fun e => (ne_of_lt h) (conj_injective e).symm)

end SPar

/-! ## Derivation of the first duality from the sector hypotheses -/

/-- Total degree of a power-sum index. -/
def ideg (i : Idx) : ℕ := i.1.sum id + Finsupp.weight wt i.2

theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : F) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]; norm_num

theorem ratio_inv_mul {x y : F} (h : Generic x y) {k : ℕ} (hk : 0 < k) :
    (1 - y⁻¹ ^ k) / (1 - x⁻¹ ^ k) * ((1 - x ^ k) / (1 - y ^ k)) = (x / y) ^ k := by
  have hx := pow_ne_zero k h.1
  have hy := pow_ne_zero k h.2.1
  have h1 := h.one_sub_q hk
  have h2 := h.one_sub_t hk
  have h1' : x ^ k - 1 ≠ 0 := fun e => h1 (by linear_combination -e)
  have h2' : y ^ k - 1 ≠ 0 := fun e => h2 (by linear_combination -e)
  rw [inv_pow, inv_pow, div_pow]
  field_simp
  ring

theorem cOm_inv_mul {x y : F} (h : Generic x y) {k : ℕ} (hk : 0 < k) :
    cOm y⁻¹ x⁻¹ k * cOm x y k = (x / y) ^ k := by
  calc cOm y⁻¹ x⁻¹ k * cOm x y k = ((-1 : F) ^ (k + 1) * (-1) ^ (k + 1)) *
        ((1 - y⁻¹ ^ k) / (1 - x⁻¹ ^ k) * ((1 - x ^ k) / (1 - y ^ k))) := by
        rw [cOm, cOm]; ring
    _ = (x / y) ^ k := by rw [neg_one_pow_mul_self, ratio_inv_mul h hk, one_mul]

theorem eig_omega_omega {x y : F} (h : Generic x y) (i : Idx) :
    eigD (-y⁻¹) (cOm y⁻¹ x⁻¹) i * eigD (-x) (cOm x y) i = (x / y) ^ ideg i := by
  obtain ⟨S, s⟩ := i
  simp only [eigD, ideg]
  have hodd : (-y⁻¹) ^ (S.sum id) * (-x) ^ (S.sum id) = (x / y) ^ (S.sum id) := by
    rw [← mul_pow]; congr 1; field_simp
  have hev : (s.prod fun k e => cOm y⁻¹ x⁻¹ (k + 1) ^ e) * (s.prod fun k e => cOm x y (k + 1) ^ e) =
      (x / y) ^ Finsupp.weight wt s := by
    rw [← Finsupp.prod_mul, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_pow, cOm_inv_mul h (Nat.succ_pos k), ← pow_mul, smul_eq_mul, wt, mul_comm]
  rw [pow_add, ← hodd, ← hev]
  ring

theorem zW_eig_inv {x y : F} (i : Idx) :
    zW y⁻¹ x⁻¹ i * eigD (-x) (cOm x y) i = zW x y i * eigD (-y⁻¹) (cOm y⁻¹ x⁻¹) i := by
  obtain ⟨S, s⟩ := i
  simp only [zW, eigD]
  set A := s.prod fun k e => ((k + 1 : F) ^ e * (e.factorial : F) *
      ((1 - y⁻¹ ^ (k + 1)) / (1 - x⁻¹ ^ (k + 1))) ^ e)
  set A' := s.prod fun k e => ((k + 1 : F) ^ e * (e.factorial : F) *
      ((1 - x ^ (k + 1)) / (1 - y ^ (k + 1))) ^ e)
  set B := s.prod fun k e => cOm x y (k + 1) ^ e
  set B' := s.prod fun k e => cOm y⁻¹ x⁻¹ (k + 1) ^ e
  have hprod : A * B = A' * B' := by
    simp only [A, A', B, B', ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun k _ => ?_
    have hr : (1 - y⁻¹ ^ (k + 1)) / (1 - x⁻¹ ^ (k + 1)) * cOm x y (k + 1) =
        (1 - x ^ (k + 1)) / (1 - y ^ (k + 1)) * cOm y⁻¹ x⁻¹ (k + 1) := by
      rw [cOm, cOm]; ring
    calc _ = (k + 1 : F) ^ s k * ((s k).factorial : F) *
            ((1 - y⁻¹ ^ (k + 1)) / (1 - x⁻¹ ^ (k + 1)) * cOm x y (k + 1)) ^ s k := by
          rw [mul_pow, ← mul_assoc]
      _ = (k + 1 : F) ^ s k * ((s k).factorial : F) *
            ((1 - x ^ (k + 1)) / (1 - y ^ (k + 1)) * cOm y⁻¹ x⁻¹ (k + 1)) ^ s k := by rw [hr]
      _ = _ := by rw [mul_pow, ← mul_assoc]
  have hc : y⁻¹ ^ (S.sum id) * (-x) ^ (S.sum id) = x ^ (S.sum id) * (-y⁻¹) ^ (S.sum id) := by
    rw [← mul_pow, ← mul_pow]; ring
  linear_combination (fsign S.card * y⁻¹ ^ (S.sum id) * (-x) ^ (S.sum id)) * hprod +
    (fsign S.card * A' * B') * hc

section CZ

variable [CharZero F]

/-- `⟨ω̂_{x,y} f, z⟩_{y⁻¹,x⁻¹} = ⟨f, ω̂_{y⁻¹,x⁻¹} z⟩_{x,y}`. -/
theorem omegaHat_adjoint_inv (x y : F) (f z : SA F) :
    ip y⁻¹ x⁻¹ (omegaHat x y f) z = ip x y f (omegaHat y⁻¹ x⁻¹ z) :=
  ipW_adjoint (f := (omegaHat x y).toLinearMap) (g := (omegaHat y⁻¹ x⁻¹).toLinearMap)
    (fun i => omegaHat_bA x y i) (fun i => omegaHat_bA y⁻¹ x⁻¹ i) (zW_eig_inv) f z

/-- On `𝖠[n|m]`: `ω̂_{y⁻¹,x⁻¹} ∘ ω̂_{x,y} = (x/y)^n`. -/
theorem omegaHat_inv_comp {x y : F} (h : Generic x y) {n m : ℕ} {f : SA F}
    (hf : f ∈ Asec F n m) : omegaHat y⁻¹ x⁻¹ (omegaHat x y f) = (x / y) ^ n • f := by
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    rw [omegaHat_bA, map_smul, omegaHat_bA, smul_smul, mul_comm, eig_omega_omega h i]
    rw [show ideg i = n from hi.2]
  | zero => rw [map_zero, map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_comm]

/-- On `𝖠[n|m]`: `ω̂_{x,y} ∘ ω̂_{y⁻¹,x⁻¹} = (x/y)^n`. -/
theorem omegaHat_comp_inv {x y : F} (h : Generic x y) {n m : ℕ} {f : SA F}
    (hf : f ∈ Asec F n m) : omegaHat x y (omegaHat y⁻¹ x⁻¹ f) = (x / y) ^ n • f := by
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    rw [omegaHat_bA, map_smul, omegaHat_bA, smul_smul, eig_omega_omega h i]
    rw [show ideg i = n from hi.2]
  | zero => rw [map_zero, map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_comm]

namespace MacdonaldSector

variable {q t : F} {n m : ℕ} (D : MacdonaldSector q t n m)

/-- Lemma 6 (first duality, [BF2, Theorem 18]), derived from the sector hypotheses. -/
theorem firstDuality (hgen : Generic q t) : D.FirstDuality := by
  intro x y hxy Λ0 hΛ0
  have hg : Generic x y := hxy.generic hgen
  have hab : Orbit q t y⁻¹ x⁻¹ := hxy.swap.inv
  have hgab : Generic y⁻¹ x⁻¹ := hab.generic hgen
  have hc0 : (x / y) ^ n ≠ 0 := pow_ne_zero _ (div_ne_zero hg.1 hg.2.1)
  -- `u Λ = ω̂_{x,y} P_Λ(x,y)` and `A Λ Δ = ⟨u Λ, P_Δ(y⁻¹,x⁻¹)⟩_{y⁻¹,x⁻¹}`
  let u : SPar → SA F := fun Λ => omegaHat x y (D.P x y Λ)
  let A : SPar → SPar → F := fun Λ Δ => ip y⁻¹ x⁻¹ (u Λ) (D.P y⁻¹ x⁻¹ Δ)
  have hu_mem : ∀ Λ ∈ SPar.spars n m, u Λ ∈ Asec F n m := fun Λ hΛ =>
    subst_one_mem_Asec _ _ (D.P_mem hxy hΛ)
  -- `ω̂_{x,y}(e_Σ) = (x/y)^n g_Σ(y⁻¹,x⁻¹)`
  have hwe : ∀ Sg ∈ SPar.spars n m, omegaHat x y (eB Sg) = (x / y) ^ n • gB y⁻¹ x⁻¹ Sg := by
    intro Sg hSg
    rw [← omegaHat_gB hgab, omegaHat_comp_inv hg (gB_mem_spars _ _ hSg)]
  -- pairing of `u Λ` with the monomial basis
  have hum : ∀ Λ ∈ SPar.spars n m, ∀ Γ ∈ SPar.spars n m,
      ip y⁻¹ x⁻¹ (u Λ) (D.mB Γ) = if Γ = Λ.conj then (x / y) ^ n else
        if Λ.conj < Γ then ip y⁻¹ x⁻¹ (u Λ) (D.mB Γ) else 0 := by
    intro Λ hΛ Γ hΓ
    obtain ⟨c, hc⟩ := exists_coeffs (D.P_sub_e_mem hxy hΛ)
    have hP : D.P x y Λ = (fsign m : F) • (eB Λ.conj : SA F) +
        ∑ Sg ∈ lowerSet n m Λ, c Sg • (eB Sg.conj : SA F) := by
      rw [← hc, add_sub_cancel]
    have hval : ip y⁻¹ x⁻¹ (u Λ) (D.mB Γ) = (x / y) ^ n * (fsign m *
        ip y⁻¹ x⁻¹ (gB y⁻¹ x⁻¹ Λ.conj) (D.mB Γ) + ∑ Sg ∈ lowerSet n m Λ,
          c Sg * ip y⁻¹ x⁻¹ (gB y⁻¹ x⁻¹ Sg.conj) (D.mB Γ)) := by
      show ip y⁻¹ x⁻¹ (omegaHat x y (D.P x y Λ)) (D.mB Γ) = _
      rw [hP, map_add, map_smul, map_sum, hwe _ (SPar.conj_mem_spars hΛ)]
      simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun Sg hSg => by
        rw [hwe _ (SPar.conj_mem_spars (Finset.mem_filter.mp hSg).1), map_smul,
          LinearMap.smul_apply, smul_eq_mul]), mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    split_ifs with h1 h2
    · subst h1
      rw [hval, D.mB_dual _ _ hab _ (SPar.conj_mem_spars hΛ) _ (SPar.conj_mem_spars hΛ), if_pos rfl,
        Finset.sum_eq_zero, add_zero, fsign_mul_self, mul_one]
      intro Sg hSg
      obtain ⟨hSgI, hSgΛ⟩ := Finset.mem_filter.mp hSg
      rw [D.mB_dual _ _ hab _ (SPar.conj_mem_spars hSgI) _ (SPar.conj_mem_spars hΛ), if_neg, mul_zero]
      intro e
      exact (ne_of_lt hSgΛ) (SPar.conj_injective e)
    · rfl
    · rw [hval, D.mB_dual _ _ hab _ (SPar.conj_mem_spars hΛ) _ hΓ, if_neg (Ne.symm h1),
        Finset.sum_eq_zero, mul_zero, add_zero, mul_zero]
      intro Sg hSg
      obtain ⟨hSgI, hSgΛ⟩ := Finset.mem_filter.mp hSg
      rw [D.mB_dual _ _ hab _ (SPar.conj_mem_spars hSgI) _ hΓ, if_neg, mul_zero]
      intro e
      apply h2
      rw [← e]
      exact SPar.conj_lt_conj hSgΛ
  have hum0 : ∀ Λ ∈ SPar.spars n m, ∀ Γ ∈ SPar.spars n m, ¬ Λ.conj ≤ Γ →
      ip y⁻¹ x⁻¹ (u Λ) (D.mB Γ) = 0 := by
    intro Λ hΛ Γ hΓ hle
    rw [hum Λ hΛ Γ hΓ, if_neg (fun e => hle (le_of_eq e.symm)), if_neg (fun e => hle e.le)]
  have humd : ∀ Λ ∈ SPar.spars n m, ip y⁻¹ x⁻¹ (u Λ) (D.mB Λ.conj) = (x / y) ^ n := by
    intro Λ hΛ
    rw [hum Λ hΛ _ (SPar.conj_mem_spars hΛ), if_pos rfl]
  -- triangularity of `A`
  have hA0 : ∀ Λ ∈ SPar.spars n m, ∀ Δ ∈ SPar.spars n m, ¬ Λ.conj ≤ Δ → A Λ Δ = 0 := by
    intro Λ hΛ Δ hΔ hle
    obtain ⟨c, hc⟩ := exists_coeffs (D.P_tri y⁻¹ x⁻¹ hab Δ hΔ)
    have hPΔ : D.P y⁻¹ x⁻¹ Δ = D.mB Δ + ∑ Γ ∈ lowerSet n m Δ, c Γ • D.mB Γ := by
      rw [← hc, add_sub_cancel]
    show ip y⁻¹ x⁻¹ (u Λ) (D.P y⁻¹ x⁻¹ Δ) = 0
    rw [hPΔ, map_add, map_sum, hum0 Λ hΛ Δ hΔ hle, zero_add]
    refine Finset.sum_eq_zero fun Γ hΓ => ?_
    obtain ⟨hΓI, hΓΔ⟩ := Finset.mem_filter.mp hΓ
    rw [map_smul, hum0 Λ hΛ Γ hΓI (fun h' => hle (h'.trans hΓΔ.le)), smul_zero]
  have hAd : ∀ Λ ∈ SPar.spars n m, A Λ Λ.conj = (x / y) ^ n := by
    intro Λ hΛ
    have hΛ' := SPar.conj_mem_spars hΛ
    obtain ⟨c, hc⟩ := exists_coeffs (D.P_tri y⁻¹ x⁻¹ hab Λ.conj hΛ')
    have hPΔ : D.P y⁻¹ x⁻¹ Λ.conj = D.mB Λ.conj + ∑ Γ ∈ lowerSet n m Λ.conj, c Γ • D.mB Γ := by
      rw [← hc, add_sub_cancel]
    show ip y⁻¹ x⁻¹ (u Λ) (D.P y⁻¹ x⁻¹ Λ.conj) = _
    rw [hPΔ, map_add, map_sum, humd Λ hΛ, Finset.sum_eq_zero, add_zero]
    intro Γ hΓ
    obtain ⟨hΓI, hΓΔ⟩ := Finset.mem_filter.mp hΓ
    rw [map_smul, hum0 Λ hΛ Γ hΓI (fun h' => lt_irrefl _ (lt_of_le_of_lt h' hΓΔ)), smul_zero]
  -- orthogonality of the `u Λ`
  have horth : ∀ Λ ∈ SPar.spars n m, ∀ Ω ∈ SPar.spars n m, Λ ≠ Ω →
      ip y⁻¹ x⁻¹ (u Λ) (u Ω) = 0 := by
    intro Λ hΛ Ω hΩ hne
    show ip y⁻¹ x⁻¹ (omegaHat x y (D.P x y Λ)) (omegaHat x y (D.P x y Ω)) = 0
    rw [omegaHat_adjoint_inv, omegaHat_inv_comp hg (D.P_mem hxy hΩ), map_smul,
      D.P_orth x y hxy Λ hΛ Ω hΩ hne, smul_zero]
  -- downward induction: `A Λ Ω' = 0` for `Λ ≠ Ω`
  have hkey : ∀ Ω ∈ SPar.spars n m, ∀ Λ ∈ SPar.spars n m, Λ ≠ Ω → A Λ Ω.conj = 0 := by
    refine lt_induction (SPar.spars n m) _ fun Ω hΩ ih => ?_
    intro Λ hΛ hne
    have hΩ' := SPar.conj_mem_spars hΩ
    have hexp := D.orth_expand hab (hu_mem Ω hΩ)
    rw [Finset.sum_eq_single Ω.conj (fun Δ hΔ hΔne => ?_) (fun h' => absurd hΩ' h')] at hexp
    · have h0 := horth Λ hΛ Ω hΩ hne
      rw [hexp, map_smul, smul_eq_mul] at h0
      have hN := D.normP_ne_zero hab hΩ'
      have hAΩ : A Ω Ω.conj ≠ 0 := by rw [hAd Ω hΩ]; exact hc0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (div_ne_zero hAΩ hN)
      · exact h1
    · by_cases hle : Ω.conj ≤ Δ
      · have hlt : Ω.conj < Δ := lt_of_le_of_ne hle (Ne.symm hΔne)
        have hlt' : Δ.conj < Ω := by
          have := SPar.conj_lt_conj hlt
          rwa [SPar.conj_conj] at this
        have hz := ih Δ.conj (SPar.conj_mem_spars hΔ) hlt' Ω hΩ (ne_of_gt hlt')
        rw [SPar.conj_conj] at hz
        show (A Ω Δ / _) • _ = 0
        rw [hz, zero_div, zero_smul]
      · show (A Ω Δ / _) • _ = 0
        rw [hA0 Ω hΩ Δ hΔ hle, zero_div, zero_smul]
  -- conclusion
  have hexp := D.orth_expand hab (hu_mem Λ0 hΛ0)
  have hΛ0' := SPar.conj_mem_spars hΛ0
  rw [Finset.sum_eq_single Λ0.conj (fun Δ hΔ hΔne => ?_) (fun h' => absurd hΛ0' h')] at hexp
  · show u Λ0 = _
    rw [hexp, Q, bnorm, smul_smul, smul_smul]
    show (A Λ0 Λ0.conj / _) • _ = _
    rw [hAd Λ0 hΛ0]
    congr 1
    linear_combination (-((x / y) ^ n / ip y⁻¹ x⁻¹ (D.P y⁻¹ x⁻¹ Λ0.conj)
      (D.P y⁻¹ x⁻¹ Λ0.conj))) * fsign_mul_self (F := F) m
  · have hz := hkey Δ.conj (SPar.conj_mem_spars hΔ) Λ0 hΛ0 (fun e => hΔne (by rw [e,
      SPar.conj_conj]))
    rw [SPar.conj_conj] at hz
    show (A Λ0 Δ / _) • _ = 0
    rw [hz, zero_div, zero_smul]

/-! ## Main theorems (unconditional relative to the sector hypotheses) -/

/-- **Theorem 1**: `ρ̂_{q,t}(P_Λ(q,t)) = (-1)^(m choose 2) t^{|Λ'ᵃ|} Q_{Λ'}(t,q)`. -/
theorem secondDuality_P (hgen : Generic q t) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    rhoHat q t (D.P q t Λ) = (fsign m : F) • t ^ Λ.conj.aSum • D.Q t q Λ.conj :=
  D.second_duality_P_ofFD hgen (D.firstDuality hgen) hΛ

/-- **Theorem 1**, dual form: `ρ̂_{q,t}(Q_Λ(q,t)) = (-1)^(m choose 2) q^{-|Λᵃ|} P_{Λ'}(t,q)`. -/
theorem secondDuality_Q (hgen : Generic q t) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    rhoHat q t (D.Q q t Λ) = (fsign m : F) • (q⁻¹) ^ Λ.aSum • D.P t q Λ.conj :=
  D.second_duality_Q_ofFD hgen (D.firstDuality hgen) hΛ

/-- **Corollary 2**: `b_Λ(q⁻¹,t⁻¹)/b_Λ(q,t) = q^{|Λ|+|Λᵃ|} t^{|Λ'ᵃ|} / t^{|Λ|}`. -/
theorem normInversion (hgen : Generic q t) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m) :
    D.bnorm q⁻¹ t⁻¹ Λ / D.bnorm q t Λ = q ^ (n + Λ.aSum) * t ^ Λ.conj.aSum / t ^ n :=
  D.norm_inversion_ofFD hgen (D.firstDuality hgen) hΛ

/-- The signless printed statement fails for every `Λ` with `m ≡ 2, 3 (mod 4)`. -/
theorem signlessFails (hgen : Generic q t) {Λ : SPar} (hΛ : Λ ∈ SPar.spars n m)
    (hm : m % 4 = 2 ∨ m % 4 = 3) :
    rhoHat q t (D.P q t Λ) ≠ t ^ Λ.conj.aSum • D.Q t q Λ.conj :=
  D.signless_fails_ofFD hgen (D.firstDuality hgen) hΛ hm

end MacdonaldSector

/-- The refutation at `Λ = (1,0;)` for any sector datum of degree `(1|2)`. -/
theorem refutationSector {q t : F} (D : MacdonaldSector q t 1 2) (hgen : Generic q t) :
    rhoHat q t (D.P q t L10) = -(t ^ L10.conj.aSum • D.Q t q L10.conj) ∧
      rhoHat q t (D.P q t L10) ≠ t ^ L10.conj.aSum • D.Q t q L10.conj :=
  refutation_sector_ofFD D hgen (D.firstDuality hgen)

end CZ

end

end MacdonaldSuperpolynomialSecondDuality
