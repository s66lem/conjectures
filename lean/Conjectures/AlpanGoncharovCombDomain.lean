import Mathlib

/-!
# Alpan–Goncharov Problem 9: finite-dimensional core of the comb-domain answer

Formal counterparts of the algebraic, combinatorial and elementary analytic steps in the
negative answer to Problem 9 of Alpan and Goncharov (arXiv:1612.00862).

* Riemann–Hurwitz count for polynomial preimages of finite sets, and the resulting forcing
  of one value with local degree at least `3` (Theorem 1, counting step).
* Angle separation: among `e ≥ 3` equally spaced rotations of a nonzero complex number,
  one has imaginary part bounded below proportionally to its modulus (Theorem 1, escape step).
* Real fibres of polynomials with alternating values of modulus at least `1` (property `(⋆)`).
* A polynomial with a single fibre over a point and the critical-point count of an admissible
  polynomial is quadratic and reflection symmetric (Theorem 2, real-preimage case).
* The slit abscissae `q_k`, and the asymmetry of the comb-shaped real sets (Theorem 3).

The local normal form of a branched cover, the component counting for polynomial preimages,
the conformal comb map and the Green's function identities are proved in the paper only.
-/

open Polynomial Filter Topology

namespace AlpanGoncharovCombDomain

/-! ## Riemann–Hurwitz count for polynomial preimages of finite sets -/

/-- Local degree of `p` at `z`: the multiplicity of `z` as a root of `p - p(z)`. -/
noncomputable def localDegree (p : ℂ[X]) (z : ℂ) : ℕ :=
  rootMultiplicity z (p - C (p.eval z))

/-- The preimage `p⁻¹(S)` of a finite set `S`, as a finite set. -/
noncomputable def preimageFinset (p : ℂ[X]) (S : Finset ℂ) : Finset ℂ :=
  S.biUnion fun w => (p - C w).roots.toFinset

theorem sum_count_le_card_multiset {α : Type*} [DecidableEq α] (A : Finset α)
    (s : Multiset α) : ∑ z ∈ A, s.count z ≤ Multiset.card s := by
  calc ∑ z ∈ A, s.count z ≤ ∑ z ∈ A ∪ s.toFinset, s.count z :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ z ∈ s.toFinset, s.count z := by
        refine (Finset.sum_subset Finset.subset_union_right ?_).symm
        intro z _ hz
        exact Multiset.count_eq_zero.mpr fun h => hz (Multiset.mem_toFinset.mpr h)
    _ = Multiset.card s := Multiset.toFinset_sum_count_eq s

theorem mem_preimageFinset (p : ℂ[X]) (hp : 0 < p.natDegree) (S : Finset ℂ) (z : ℂ) :
    z ∈ preimageFinset p S ↔ p.eval z ∈ S := by
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp
  simp only [preimageFinset, Finset.mem_biUnion, Multiset.mem_toFinset, mem_roots_sub_C hdeg]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨_, h, rfl⟩

/-- The local degrees over one value add up to the degree. -/
theorem sum_localDegree_fiber (p : ℂ[X]) (hp : 0 < p.natDegree) (w : ℂ) :
    ∑ z ∈ (p - C w).roots.toFinset, localDegree p z = p.natDegree := by
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp
  calc ∑ z ∈ (p - C w).roots.toFinset, localDegree p z
      = ∑ z ∈ (p - C w).roots.toFinset, (p - C w).roots.count z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hz' : p.eval z = w := (mem_roots_sub_C hdeg).mp (Multiset.mem_toFinset.mp hz)
        rw [localDegree, hz', count_roots]
    _ = Multiset.card (p - C w).roots := Multiset.toFinset_sum_count_eq _
    _ = p.natDegree := by rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_sub_C]

/-- The local degrees over a finite set `S` add up to `deg p · #S`. -/
theorem sum_localDegree_preimage (p : ℂ[X]) (hp : 0 < p.natDegree) (S : Finset ℂ) :
    ∑ z ∈ preimageFinset p S, localDegree p z = p.natDegree * S.card := by
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp
  have hdisj : Set.PairwiseDisjoint (↑S) fun w => (p - C w).roots.toFinset := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun z h₁ h₂ => hne ?_
    rw [Multiset.mem_toFinset, mem_roots_sub_C hdeg] at h₁ h₂
    rw [← h₁, ← h₂]
  rw [preimageFinset, Finset.sum_biUnion hdisj,
    Finset.sum_congr rfl fun w _ => sum_localDegree_fiber p hp w, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- Total ramification: `∑ (e(z) - 1) ≤ deg p - 1` over any finite set. -/
theorem sum_localDegree_sub_one_le (p : ℂ[X]) (A : Finset ℂ) :
    ∑ z ∈ A, (localDegree p z - 1) ≤ p.natDegree - 1 := by
  calc ∑ z ∈ A, (localDegree p z - 1)
      = ∑ z ∈ A, (derivative p).roots.count z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hroot : (p - C (p.eval z)).IsRoot z := by
          rw [IsRoot.def, eval_sub, eval_C, sub_self]
        rw [count_roots, localDegree, ← derivative_rootMultiplicity_of_root hroot,
          derivative_sub, derivative_C, sub_zero]
    _ ≤ Multiset.card (derivative p).roots := sum_count_le_card_multiset A _
    _ ≤ (derivative p).natDegree := card_roots' _
    _ ≤ p.natDegree - 1 := natDegree_derivative_le p

/-- Riemann–Hurwitz count: `deg p · #S ≤ #p⁻¹(S) + deg p - 1`. -/
theorem riemann_hurwitz_preimage_card (p : ℂ[X]) (hp : 0 < p.natDegree) (S : Finset ℂ) :
    p.natDegree * S.card ≤ (preimageFinset p S).card + (p.natDegree - 1) := by
  have h3 : ∑ z ∈ preimageFinset p S, localDegree p z ≤
      ∑ z ∈ preimageFinset p S, (localDegree p z - 1) + (preimageFinset p S).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => by omega
  calc p.natDegree * S.card = ∑ z ∈ preimageFinset p S, localDegree p z :=
        (sum_localDegree_preimage p hp S).symm
    _ ≤ ∑ z ∈ preimageFinset p S, (localDegree p z - 1) + (preimageFinset p S).card := h3
    _ ≤ (p.natDegree - 1) + (preimageFinset p S).card :=
        Nat.add_le_add_right (sum_localDegree_sub_one_le p _) _
    _ = (preimageFinset p S).card + (p.natDegree - 1) := Nat.add_comm _ _

/-- If `2 · #p⁻¹(S) < deg p` and `S ≠ ∅`, then `S` is a single point and `p` has local
degree at least `3` at some point of `p⁻¹(S)`. -/
theorem single_value_high_ramification (p : ℂ[X]) (S : Finset ℂ) (hS : S.Nonempty)
    (hsmall : 2 * (preimageFinset p S).card < p.natDegree) :
    S.card = 1 ∧ ∃ z ∈ preimageFinset p S, 3 ≤ localDegree p z := by
  have hp : 0 < p.natDegree := by omega
  have hrh := riemann_hurwitz_preimage_card p hp S
  have hcard : S.card = 1 := by
    have hpos : 0 < S.card := hS.card_pos
    by_contra hne
    have h2 : 2 ≤ S.card := by omega
    have : p.natDegree * 2 ≤ p.natDegree * S.card := Nat.mul_le_mul_left _ h2
    omega
  refine ⟨hcard, ?_⟩
  by_contra hcon
  push Not at hcon
  have hsum := sum_localDegree_preimage p hp S
  rw [hcard, mul_one] at hsum
  have hle : ∑ z ∈ preimageFinset p S, localDegree p z ≤ ∑ _z ∈ preimageFinset p S, 2 :=
    Finset.sum_le_sum fun z hz => by have := hcon z hz; omega
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega

/-! ## Angle separation -/

theorem sin_le_abs_sin_add_abs_sin (θ φ : ℝ) :
    Real.sin φ ≤ |Real.sin θ| + |Real.sin (θ + φ)| := by
  have h := Real.sin_sub (θ + φ) θ
  rw [add_sub_cancel_left] at h
  have h1 : Real.sin (θ + φ) * Real.cos θ ≤ |Real.sin (θ + φ)| := by
    calc Real.sin (θ + φ) * Real.cos θ ≤ |Real.sin (θ + φ) * Real.cos θ| := le_abs_self _
      _ = |Real.sin (θ + φ)| * |Real.cos θ| := abs_mul _ _
      _ ≤ |Real.sin (θ + φ)| * 1 := by gcongr; exact Real.abs_cos_le_one θ
      _ = |Real.sin (θ + φ)| := mul_one _
  have h2 : -(Real.cos (θ + φ) * Real.sin θ) ≤ |Real.sin θ| := by
    calc -(Real.cos (θ + φ) * Real.sin θ) ≤ |Real.cos (θ + φ) * Real.sin θ| := neg_le_abs _
      _ = |Real.cos (θ + φ)| * |Real.sin θ| := abs_mul _ _
      _ ≤ 1 * |Real.sin θ| := by gcongr; exact Real.abs_cos_le_one _
      _ = |Real.sin θ| := one_mul _
  linarith

/-- Among the angles `θ + 2πl/e`, `l < e`, with `e ≥ 3`, one has `|sin| ≥ sin(2π/e)/2 > 0`. -/
theorem exists_angle_escape (e : ℕ) (he : 3 ≤ e) (θ : ℝ) :
    0 < Real.sin (2 * Real.pi / e) ∧
      ∃ l < e, Real.sin (2 * Real.pi / e) / 2 ≤ |Real.sin (θ + 2 * Real.pi * l / e)| := by
  have he' : (3 : ℝ) ≤ e := by exact_mod_cast he
  have hpos : 0 < Real.sin (2 * Real.pi / e) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (by positivity) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left he' Real.pi_pos.le
      linarith [Real.pi_pos]
  refine ⟨hpos, ?_⟩
  have key := sin_le_abs_sin_add_abs_sin θ (2 * Real.pi / e)
  by_cases h0 : Real.sin (2 * Real.pi / e) / 2 ≤ |Real.sin θ|
  · exact ⟨0, by omega, by simpa using h0⟩
  · refine ⟨1, by omega, ?_⟩
    have h1 : θ + 2 * Real.pi * ((1 : ℕ) : ℝ) / e = θ + 2 * Real.pi / e := by
      push_cast
      ring
    rw [h1]
    linarith

/-- Leading-order escape from `ℝ`: for `c ≠ 0`, `r ≥ 0`, `e ≥ 3`, one of the `e` points
`c · r · exp(i(θ + 2πl/e))` has `|Im| ≥ |c| r sin(2π/e) / 2`. -/
theorem exists_root_escape (c : ℂ) (r θ : ℝ) (hr : 0 ≤ r) (e : ℕ) (he : 3 ≤ e) :
    ∃ l < e, ‖c‖ * r * (Real.sin (2 * Real.pi / e) / 2) ≤
      |(c * (r * Complex.exp (((θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I))).im| := by
  obtain ⟨_, l, hl, hb⟩ := exists_angle_escape e he (Complex.arg c + θ)
  refine ⟨l, hl, ?_⟩
  have hexp : Complex.exp (((Complex.arg c + θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg c : ℂ) * Complex.I) *
        Complex.exp (((θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrep : c * (r * Complex.exp (((θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I)) =
      ((‖c‖ * r : ℝ) : ℂ) *
        Complex.exp (((Complex.arg c + θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I) := by
    rw [hexp]
    calc c * (r * Complex.exp (((θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I))
        = ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) *
            (r * Complex.exp (((θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖c‖ * r : ℝ) : ℂ) * (Complex.exp ((Complex.arg c : ℂ) * Complex.I) *
            Complex.exp (((θ + 2 * Real.pi * l / e : ℝ) : ℂ) * Complex.I)) := by
          push_cast
          ring
  have hnn : 0 ≤ ‖c‖ * r := by positivity
  rw [hrep, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hb hnn

/-! ## Real fibres of alternating polynomials (property `(⋆)`) -/

theorem eval_map_ofReal (p : ℝ[X]) (y : ℝ) :
    (p.map Complex.ofRealHom).eval (y : ℂ) = ((p.eval y : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_hom Complex.ofRealHom y

/-- Strict case of `(⋆)`: if `p` has degree `d ≥ 1` and takes values of modulus `≥ 1` with
alternating signs at `s 0 < ⋯ < s d`, then every complex solution of `p(z) = t`, `|t| < 1`,
is real. -/
theorem fiber_real_of_alternating_strict (p : ℝ[X]) (hd : 0 < p.natDegree) (s : ℕ → ℝ)
    (hs : StrictMono s) (habs : ∀ i ≤ p.natDegree, 1 ≤ |p.eval (s i)|)
    (halt : ∀ i < p.natDegree, p.eval (s i) * p.eval (s (i + 1)) < 0)
    (t : ℝ) (ht : |t| < 1) (z : ℂ) (hz : (p.map Complex.ofRealHom).eval z = t) :
    z.im = 0 := by
  obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
  have hroot : ∀ i, ∃ x : ℝ, i < p.natDegree →
      (x ∈ Set.Ioo (s i) (s (i + 1)) ∧ p.eval x = t) := by
    intro i
    by_cases hi : i < p.natDegree
    · have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (s i) (s (i + 1))) :=
        p.continuous.continuousOn
      have hle : s i ≤ s (i + 1) := (hs (Nat.lt_succ_self i)).le
      have h1 := habs i hi.le
      have h2 := habs (i + 1) hi
      have h3 := halt i hi
      rcases le_or_gt 0 (p.eval (s i)) with hpos | hneg
      · have ha : 1 ≤ p.eval (s i) := by rwa [abs_of_nonneg hpos] at h1
        have hb : p.eval (s (i + 1)) < 0 := by
          by_contra hb
          push Not at hb
          exact absurd h3 (not_lt.mpr (mul_nonneg hpos hb))
        have hb' : p.eval (s (i + 1)) ≤ -1 := by
          rw [abs_of_neg hb] at h2
          linarith
        have htmem : t ∈ Set.Ioo (p.eval (s (i + 1))) (p.eval (s i)) :=
          ⟨by linarith, by linarith⟩
        obtain ⟨x, hx, hxt⟩ := intermediate_value_Ioo' hle hcont htmem
        exact ⟨x, fun _ => ⟨hx, hxt⟩⟩
      · have ha : p.eval (s i) ≤ -1 := by
          rw [abs_of_neg hneg] at h1
          linarith
        have hb : 0 < p.eval (s (i + 1)) := by
          by_contra hb
          push Not at hb
          exact absurd h3 (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hneg.le hb))
        have hb' : 1 ≤ p.eval (s (i + 1)) := by rwa [abs_of_pos hb] at h2
        have htmem : t ∈ Set.Ioo (p.eval (s i)) (p.eval (s (i + 1))) :=
          ⟨by linarith, by linarith⟩
        obtain ⟨x, hx, hxt⟩ := intermediate_value_Ioo hle hcont htmem
        exact ⟨x, fun _ => ⟨hx, hxt⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hroot
  have hxlt : ∀ i j, i < j → j < p.natDegree → x i < x j := by
    intro i j hij hj
    calc x i < s (i + 1) := (hx i (lt_trans hij hj)).1.2
      _ ≤ s j := hs.monotone hij
      _ < x j := (hx j hj).1.1
  set q : ℂ[X] := p.map Complex.ofRealHom - C (t : ℂ) with hq
  have hqdeg : q.natDegree = p.natDegree := by rw [hq, natDegree_sub_C, natDegree_map]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hqdeg
    omega
  have hqroot : ∀ w : ℂ, q.IsRoot w ↔ (p.map Complex.ofRealHom).eval w = t := by
    intro w
    rw [IsRoot.def, hq, eval_sub, eval_C, sub_eq_zero]
  have hxq : ∀ i < p.natDegree, (x i : ℂ) ∈ q.roots := by
    intro i hi
    rw [mem_roots hq0, hqroot, eval_map_ofReal, (hx i hi).2]
  by_contra hzim
  have hznot : ∀ i ∈ Finset.range p.natDegree, (x i : ℂ) ≠ z := by
    intro i _ h
    apply hzim
    rw [← h, Complex.ofReal_im]
  have hinj : Set.InjOn (fun i => (x i : ℂ)) (Finset.range p.natDegree : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hij' : x i = x j := Complex.ofReal_injective hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij' (hxlt i j h hj).ne
    · exact h
    · exact absurd hij'.symm (hxlt j i h hi).ne
  have hTcard : (insert z ((Finset.range p.natDegree).image fun i => (x i : ℂ))).card =
      p.natDegree + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    simp only [Finset.mem_image, not_exists, not_and]
    exact hznot
  have hTsub : insert z ((Finset.range p.natDegree).image fun i => (x i : ℂ)) ⊆
      q.roots.toFinset := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_image] at hw
    rw [Multiset.mem_toFinset]
    rcases hw with rfl | ⟨i, hi, rfl⟩
    · rw [mem_roots hq0, hqroot]
      exact hz
    · exact hxq i (Finset.mem_range.mp hi)
  have h1 := Finset.card_le_card hTsub
  have h2 := Multiset.toFinset_card_le (m := q.roots)
  have h3 := card_roots' q
  omega

/-- Property `(⋆)`: under the hypotheses of `fiber_real_of_alternating_strict`, every complex
solution of `p(z) = t` with `t ∈ [-1, 1]` is real. -/
theorem fiber_real_of_alternating (p : ℝ[X]) (hd : 0 < p.natDegree) (s : ℕ → ℝ)
    (hs : StrictMono s) (habs : ∀ i ≤ p.natDegree, 1 ≤ |p.eval (s i)|)
    (halt : ∀ i < p.natDegree, p.eval (s i) * p.eval (s (i + 1)) < 0)
    (t : ℝ) (ht : |t| ≤ 1) (z : ℂ) (hz : (p.map Complex.ofRealHom).eval z = t) :
    z.im = 0 := by
  set P : ℂ[X] := p.map Complex.ofRealHom with hP
  have hPdeg : P.natDegree = p.natDegree := natDegree_map _
  have hopen : IsOpenMap fun w => P.eval w := by
    rcases (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).is_constant_or_isOpenMap with
      ⟨c, hc⟩ | h
    · exfalso
      have hPc : P = C c := Polynomial.funext fun w => by simpa using hc w
      rw [hPc, natDegree_C] at hPdeg
      omega
    · exact h
  have hsmall : ∀ ε > 0, |z.im| < ε := by
    intro ε hε
    have hU : IsOpen ((fun w => P.eval w) '' Metric.ball z ε) :=
      hopen _ Metric.isOpen_ball
    have htU : (t : ℂ) ∈ (fun w => P.eval w) '' Metric.ball z ε :=
      ⟨z, Metric.mem_ball_self hε, hz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ htU
    have hη0 : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
    have hηr : min (1 / 2 : ℝ) (r / 2) < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hη1 : min (1 / 2 : ℝ) (r / 2) < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set η := min (1 / 2 : ℝ) (r / 2) with hη
    have ht' : |t * (1 - η)| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - η)]
      have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ 1 - η)
      linarith
    have hmem : ((t * (1 - η) : ℝ) : ℂ) ∈ Metric.ball (t : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      calc |t * (1 - η) - t| = |t| * η := by
            rw [show t * (1 - η) - t = -(t * η) by ring, abs_neg, abs_mul, abs_of_pos hη0]
        _ ≤ 1 * η := by gcongr
        _ < r := by linarith
    obtain ⟨w, hw, hwt⟩ := hball hmem
    have hwim : w.im = 0 :=
      fiber_real_of_alternating_strict p hd s hs habs halt _ ht' w hwt
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc |z.im| = |(z - w).im| := by rw [Complex.sub_im, hwim, sub_zero]
      _ ≤ ‖z - w‖ := Complex.abs_im_le_norm _
      _ = ‖w - z‖ := norm_sub_rev _ _
      _ < ε := hw
  by_contra hne
  exact lt_irrefl _ (hsmall |z.im| (abs_pos.mpr hne))

/-! ## Single fibre forces a quadratic (Theorem 2, real-preimage case) -/

/-- If `p(z) = y` only at `z = x`, `deg p ≥ 2`, and `p'` has at least `deg p - 1` distinct
roots (as for an admissible polynomial), then `deg p = 2` and `p(2x - z) = p(z)`. -/
theorem single_fiber_quadratic (p : ℂ[X]) (x y : ℂ) (hd : 2 ≤ p.natDegree)
    (hfib : ∀ z, p.eval z = y → z = x)
    (hcrit : p.natDegree - 1 ≤ (derivative p).roots.toFinset.card) :
    p.natDegree = 2 ∧ ∀ z, p.eval (2 * x - z) = p.eval z := by
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hQdeg : (p - C y).natDegree = p.natDegree := natDegree_sub_C
  have hroots : (p - C y).roots = Multiset.replicate p.natDegree x := by
    rw [Multiset.eq_replicate]
    exact ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, hQdeg],
      fun b hb => hfib b ((mem_roots_sub_C hdeg).mp hb)⟩
  have hQ' : p - C y = C (p - C y).leadingCoeff * (X - C x) ^ p.natDegree := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p - C y)
      (by rw [IsAlgClosed.card_roots_eq_natDegree])
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at h
    exact h.symm
  have ha0 : (p - C y).leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    intro h
    rw [h, natDegree_zero] at hQdeg
    omega
  have hp : p = C (p - C y).leadingCoeff * (X - C x) ^ p.natDegree + C y := by
    rw [← hQ', sub_add_cancel]
  have hderiv : ∀ w, (derivative p).eval w =
      (p - C y).leadingCoeff * ((p.natDegree : ℂ) * (w - x) ^ (p.natDegree - 1)) := by
    intro w
    conv_lhs => rw [hp]
    rw [derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_sub_C_pow]
    simp
  have hsub : (derivative p).roots.toFinset ⊆ {x} := by
    intro w hw
    rw [Multiset.mem_toFinset, mem_roots', IsRoot.def, hderiv] at hw
    have hd0 : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast (show p.natDegree ≠ 0 by omega)
    rcases mul_eq_zero.mp hw.2 with h | h
    · exact absurd h ha0
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hd0
    rw [Finset.mem_singleton]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp h)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  have hd2 : p.natDegree = 2 := by omega
  refine ⟨hd2, fun z => ?_⟩
  rw [hp, hd2]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  ring

/-! ## Comb data (Theorem 3) -/

/-- Slit abscissae of the comb domain divided by `π`: `q_k = (2^k - 1) / 2^(k+1)`. -/
def combQ (k : ℕ) : ℚ := (2 ^ k - 1) / 2 ^ (k + 1)

theorem combQ_eq (k : ℕ) : combQ k = 1 / 2 - (1 / 2) ^ (k + 1) := by
  rw [combQ, one_div_pow, pow_succ]
  field_simp

theorem combQ_pos (k : ℕ) (hk : 1 ≤ k) : 0 < combQ k := by
  rw [combQ_eq, pow_succ]
  have h : ((1 : ℚ) / 2) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem combQ_lt_half (k : ℕ) : combQ k < 1 / 2 := by
  rw [combQ_eq]
  have : (0 : ℚ) < (1 / 2) ^ (k + 1) := by positivity
  linarith

theorem combQ_strictMono : StrictMono combQ := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [combQ_eq, combQ_eq, pow_succ ((1 : ℚ) / 2) (k + 1)]
  have : (0 : ℚ) < (1 / 2) ^ (k + 1) := by positivity
  linarith

theorem combQ_tendsto : Tendsto (fun k => (combQ k : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun k : ℕ => (1 / 2 : ℝ) - (1 / 2) * (1 / 2) ^ k) atTop
      (𝓝 (1 / 2 - 1 / 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun k => ?_
  rw [combQ_eq]
  push_cast
  ring

/-- In the degree-`2^(N+1)` comb approximant, the gap after the `j`-th critical point,
`j = 2^(N-k) (2^k - 1)`, carries equilibrium mass `j / 2^(N+1) = q_k`. -/
theorem combQ_index (N k : ℕ) (hk : k ≤ N) :
    (2 ^ (N - k) * (2 ^ k - 1) : ℚ) / 2 ^ (N + 1) = combQ k := by
  have h : (2 : ℚ) ^ (N + 1) = 2 ^ (N - k) * 2 ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [combQ, h, mul_div_mul_left _ _ (by positivity : (2 : ℚ) ^ (N - k) ≠ 0)]

/-- The real comb set `[x_*, β] ∪ ⋃_k [a_k, b_k]`. -/
def combSet (a b : ℕ → ℝ) (xs β : ℝ) : Set ℝ := Set.Icc xs β ∪ ⋃ k, Set.Icc (a k) (b k)

/-- The comb set is not symmetric about its accumulation point `x_*`. -/
theorem combSet_not_reflection_symmetric (a b : ℕ → ℝ) (xs β : ℝ)
    (hab : ∀ k, a k < b k) (hba : ∀ k, b k < a (k + 1)) (hbx : ∀ k, b k < xs)
    (hlim : Tendsto b atTop (𝓝 xs)) (hβ : xs < β) :
    ∃ c, c ∉ combSet a b xs β ∧ 2 * xs - c ∈ combSet a b xs β := by
  have hbmono : StrictMono b := strictMono_nat_of_lt_succ fun k => (hba k).trans (hab (k + 1))
  have hamono : StrictMono a := strictMono_nat_of_lt_succ fun k => (hab k).trans (hba k)
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (show 2 * xs - β < xs by linarith))).exists
  have hk1 := hbx (k + 1)
  have hk2 := hab (k + 1)
  have hk3 := hba k
  refine ⟨(b k + a (k + 1)) / 2, ?_, ?_⟩
  · intro hc
    rw [combSet, Set.mem_union] at hc
    rcases hc with hc | hc
    · have := hc.1
      linarith
    · rw [Set.mem_iUnion] at hc
      obtain ⟨j, hj⟩ := hc
      have hj1 := hj.1
      have hj2 := hj.2
      rcases le_or_gt j k with hjk | hjk
      · have := hbmono.monotone hjk
        linarith
      · have := hamono.monotone (Nat.succ_le_of_lt hjk)
        linarith
  · rw [combSet, Set.mem_union]
    left
    exact ⟨by linarith, by linarith⟩

/-- The comb set is not the preimage of any set under a function symmetric about `x_*`. -/
theorem combSet_ne_symmetric_preimage (a b : ℕ → ℝ) (xs β : ℝ)
    (hab : ∀ k, a k < b k) (hba : ∀ k, b k < a (k + 1)) (hbx : ∀ k, b k < xs)
    (hlim : Tendsto b atTop (𝓝 xs)) (hβ : xs < β) (f : ℝ → ℝ) (L : Set ℝ)
    (hf : ∀ x, f (2 * xs - x) = f x) : combSet a b xs β ≠ f ⁻¹' L := by
  intro h
  obtain ⟨c, hc, hc'⟩ := combSet_not_reflection_symmetric a b xs β hab hba hbx hlim hβ
  rw [h] at hc hc'
  exact hc (by simpa [Set.mem_preimage, hf] using hc')

end AlpanGoncharovCombDomain
