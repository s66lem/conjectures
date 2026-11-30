import Mathlib

/-!
# Matrix Waring problem with coefficients in `GL(2, F_p)`

S. Datta, S. Ghosh, A. Maji, A. Manik, *Matrix Waring Problem in finite fields with coefficients
from GL(2, F_p)*, arXiv:2611.16651v1, Question 1, in its uniform form: for an odd prime `p` and
`k ≥ 1`, every `C ∈ M₂(F_p)` is `A X^k + B Y^k` with `X, Y ∈ GL₂(F_p)` for all `A, B ∈ GL₂(F_p)`
if and only if `Nat.Coprime k (p - 1)` (`waring_gl2_iff`).

Proof outline.
* `InT M`: `M` is invertible and either scalar or has two distinct eigenvalues in `F_p`.
  Each such `M` is a `k`-th power in `GL₂(F_p)` when `gcd(k, p - 1) = 1` (`root_of_InT`).
* `Good S B`: every `C` is `N₁ + B N₂` with `S N₁` and `S N₂`. This is invariant under
  conjugation and nonzero scalars, so `B = 1` and companion matrices suffice (`good_all`).
* `p ≥ 11`: an explicit `D` with `B D = [[0, e], [1, 0]]`, then `N₂ = μ D` where `μ` avoids the
  roots of at most five quadratics (`good_of_D`, `exists_t`).
* `p = 5, 7`: finite certificates for `S = InT`; `p = 3`: certificates for `S = {Z | Z ^ 16 = 1}`.
  All are checked by `decide +kernel`.
* Necessity: `A = 1`, `B = diag(g, 1)` with `g` not a `k`-th power, `C = 0`, determinants.
-/

namespace DattaMatrixWaringGL2

open Matrix

variable {p : ℕ}

/-- `2 × 2` matrices over `ZMod p`. -/
abbrev M2 (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

/-! ## Elementary facts -/

theorem pow_root {G : Type*} [Monoid G] (x : G) {m k u : ℕ} (hm : x ^ m = 1)
    (hu : k * u % m = 1) : (x ^ u) ^ k = x := by
  rw [← pow_mul, mul_comm u k, ← Nat.mod_add_div (k * u) m, hu, pow_add, pow_mul, hm, one_pow,
    mul_one, pow_one]

theorem natCast_ne_zero' [Fact p.Prime] {n : ℕ} (h : n % p ≠ 0) : (n : ZMod p) ≠ 0 :=
  fun h0 => h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n p).1 h0))

theorem small_ne_zero [Fact p.Prime] {n : ℕ} (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 :=
  natCast_ne_zero' (by rw [Nat.mod_eq_of_lt hn]; omega)

theorem zmod_two_ne_zero [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := small_ne_zero (p := p) (n := 2) (by norm_num)
    (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp))
  simpa using h

theorem cast_pred (p : ℕ) [Fact p.Prime] : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem mat_eq {a b c d a' b' c' d' : ZMod p} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : (!![a, b; c, d] : M2 p) = !![a', b'; c', d'] := by
  subst h1 h2 h3 h4; rfl

theorem smul_mat (r a b c d : ZMod p) :
    r • (!![a, b; c, d] : M2 p) = !![r * a, r * b; r * c, r * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem add_mat (a b c d a' b' c' d' : ZMod p) :
    (!![a, b; c, d] : M2 p) + !![a', b'; c', d'] = !![a + a', b + b'; c + c', d + d'] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem smul_one_eq (c : ZMod p) : c • (1 : M2 p) = !![c, 0; 0, c] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diag_eq (x y : ZMod p) : (!![x, 0; 0, y] : M2 p) = Matrix.diagonal ![x, y] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diag_pow (x y : ZMod p) (n : ℕ) :
    (!![x, 0; 0, y] : M2 p) ^ n = !![x ^ n, 0; 0, y ^ n] := by
  rw [diag_eq, diag_eq, Matrix.diagonal_pow]
  congr 1
  ext i; fin_cases i <;> simp

theorem conj_pow {g g' Z : M2 p} (h1 : g * g' = 1) (h2 : g' * g = 1) (n : ℕ) :
    (g * Z * g') ^ n = g * Z ^ n * g' := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h1]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc g * Z ^ n * g' * (g * Z * g') = g * Z ^ n * (g' * g) * Z * g' := by
          simp only [Matrix.mul_assoc]
      _ = g * (Z ^ n * Z) * g' := by
          rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem exists_gl_pow [Fact p.Prime] (Z : M2 p) (hZ : Z.det ≠ 0) :
    ∃ X : GL (Fin 2) (ZMod p), ∀ n : ℕ, (↑(X ^ n) : M2 p) = Z ^ n :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Z hZ, fun n => by
    rw [Units.val_pow_eq_pow_val]; rfl⟩

/-- The companion matrix `[[0, -d], [1, t]]` (trace `t`, determinant `d`). -/
def comp (t d : ZMod p) : M2 p := !![0, -d; 1, t]

/-- `A * h = h * D` with `det h ≠ 0` writes `A` as a conjugate of `D`. -/
theorem conj_of_intertwine {A h D : M2 p} (hh : IsUnit h.det) (hAD : A * h = h * D) :
    A = h * D * h⁻¹ := by
  rw [← hAD, Matrix.mul_assoc, Matrix.mul_nonsing_inv h hh, Matrix.mul_one]

/-! ## Companion form -/

theorem companion_exists' [Fact p.Prime] (a b c d : ZMod p) (hM : ¬ (b = 0 ∧ c = 0 ∧ a = d)) :
    ∃ h : M2 p, h.det ≠ 0 ∧ !![a, b; c, d] * h = h * comp (a + d) (a * d - b * c) := by
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      have had : a ≠ d := fun h => hM ⟨rfl, rfl, h⟩
      refine ⟨!![1, a; 1, d], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]; intro h; apply had; linear_combination -h
      · simp only [comp, Matrix.mul_fin_two]; refine mat_eq ?_ ?_ ?_ ?_ <;> ring
    · refine ⟨!![0, b; 1, d], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]; intro h; apply hb; linear_combination -h
      · simp only [comp, Matrix.mul_fin_two]; refine mat_eq ?_ ?_ ?_ ?_ <;> ring
  · refine ⟨!![1, a; 0, c], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; intro h; apply hc; linear_combination h
    · simp only [comp, Matrix.mul_fin_two]; refine mat_eq ?_ ?_ ?_ ?_ <;> ring

/-- Every non-scalar `2 × 2` matrix is conjugate to the companion matrix of its
characteristic polynomial. -/
theorem companion_exists [Fact p.Prime] (M : M2 p) (hM : ¬ ∃ c : ZMod p, M = c • 1) :
    ∃ h : M2 p, h.det ≠ 0 ∧ M * h = h * comp M.trace M.det := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  apply companion_exists'
  rintro ⟨hb, hc, had⟩
  subst hb hc
  exact hM ⟨a, by rw [smul_one_eq, had]⟩

/-! ## The set `T` and its `k`-th roots -/

/-- `M` is invertible and either scalar or has two distinct eigenvalues in `ZMod p`. -/
def InT (M : M2 p) : Prop :=
  M.det ≠ 0 ∧ ((∃ s : ZMod p, s ≠ 0 ∧ M.trace ^ 2 - 4 * M.det = s ^ 2) ∨ ∃ c : ZMod p, M = c • 1)

theorem InT.smul [Fact p.Prime] {N : M2 p} (hN : InT N) {c : ZMod p} (hc : c ≠ 0) : InT (c • N) := by
  have hdet : ∀ A : M2 p, (c • A).det = c ^ 2 * A.det := fun A => by
    rw [Matrix.det_smul, Fintype.card_fin]
  obtain ⟨hd, ⟨s, hs0, hs⟩ | ⟨c', rfl⟩⟩ := hN
  · refine ⟨by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hc) hd, Or.inl ⟨c * s, mul_ne_zero hc hs0, ?_⟩⟩
    rw [hdet, Matrix.trace_smul, smul_eq_mul]
    linear_combination c ^ 2 * hs
  · exact ⟨by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hc) hd, Or.inr ⟨c * c', by rw [smul_smul]⟩⟩

theorem InT.conj {N g g' : M2 p} (hN : InT N) (h1 : g * g' = 1) (h2 : g' * g = 1) :
    InT (g * N * g') := by
  have hdet : (g * N * g').det = N.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm g.det, mul_assoc, ← Matrix.det_mul, h1,
      Matrix.det_one, mul_one]
  have htr : (g * N * g').trace = N.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  obtain ⟨hd, hs | ⟨c, rfl⟩⟩ := hN
  · exact ⟨by rwa [hdet], Or.inl (by rwa [hdet, htr])⟩
  · refine ⟨by rwa [hdet], Or.inr ⟨c, ?_⟩⟩
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]

theorem root_of_eigen [Fact p.Prime] {k u : ℕ} (hroot : ∀ x : ZMod p, x ≠ 0 → (x ^ u) ^ k = x)
    (M : M2 p) (l1 l2 : ZMod p) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hne : l1 ≠ l2)
    (hMh : ∃ h : M2 p, h.det ≠ 0 ∧ M * h = h * comp (l1 + l2) (l1 * l2)) :
    ∃ Z : M2 p, Z ^ k = M := by
  obtain ⟨h, hhd, hMh⟩ := hMh
  have hVd : (!![l2, l1; -1, -1] : M2 p).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; intro h0; apply hne; linear_combination h0
  have hcV : comp (l1 + l2) (l1 * l2) * !![l2, l1; -1, -1] =
      (!![l2, l1; -1, -1] : M2 p) * !![l1, 0; 0, l2] := by
    simp only [comp, Matrix.mul_fin_two]; refine mat_eq ?_ ?_ ?_ ?_ <;> ring
  have hHd : (h * !![l2, l1; -1, -1]).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hhd hVd
  have hu := Ne.isUnit hHd
  have hMH : M * (h * !![l2, l1; -1, -1]) = h * !![l2, l1; -1, -1] * !![l1, 0; 0, l2] := by
    rw [← Matrix.mul_assoc, hMh, Matrix.mul_assoc, hcV, Matrix.mul_assoc]
  refine ⟨h * !![l2, l1; -1, -1] * !![l1 ^ u, 0; 0, l2 ^ u] * (h * !![l2, l1; -1, -1])⁻¹, ?_⟩
  rw [conj_pow (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), diag_pow,
    hroot _ hl1, hroot _ hl2]
  exact (conj_of_intertwine hu hMH).symm

/-- Every element of `T` is a `k`-th power in `GL₂(F_p)` when `gcd(k, p - 1) = 1`. -/
theorem root_of_InT [Fact p.Prime] (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hc : Nat.Coprime k (p - 1))
    {M : M2 p} (hM : InT M) : ∃ X : GL (Fin 2) (ZMod p), (↑(X ^ k) : M2 p) = M := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega : 1 < p - 1)
  have hroot : ∀ x : ZMod p, x ≠ 0 → (x ^ u) ^ k = x := fun x hx =>
    pow_root x (ZMod.pow_card_sub_one_eq_one hx) hu
  suffices ∃ Z : M2 p, Z ^ k = M by
    obtain ⟨Z, hZ⟩ := this
    have hZd : Z.det ≠ 0 := by
      intro h0; apply hM.1; rw [← hZ, Matrix.det_pow, h0, zero_pow hk.ne']
    obtain ⟨X, hX⟩ := exists_gl_pow Z hZd
    exact ⟨X, by rw [hX, hZ]⟩
  obtain ⟨hd, ⟨s, hs0, hs⟩ | ⟨c, rfl⟩⟩ := hM
  · have hi2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (zmod_two_ne_zero hp)
    have hns : ¬ ∃ c : ZMod p, M = c • 1 := by
      rintro ⟨c, rfl⟩
      apply hs0
      have h0 : s ^ 2 = 0 := by
        rw [← hs, smul_one_eq, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]; ring
      exact (pow_eq_zero_iff two_ne_zero).1 h0
    have hsum : (M.trace + s) * 2⁻¹ + (M.trace - s) * 2⁻¹ = M.trace := by
      linear_combination M.trace * hi2
    have hprod : (M.trace + s) * 2⁻¹ * ((M.trace - s) * 2⁻¹) = M.det := by
      linear_combination (2⁻¹ : ZMod p) ^ 2 * hs + M.det * (2 * 2⁻¹ + 1) * hi2
    refine root_of_eigen hroot M ((M.trace + s) * 2⁻¹) ((M.trace - s) * 2⁻¹) ?_ ?_ ?_ ?_
    · intro h; apply hd; rw [← hprod, h, zero_mul]
    · intro h; apply hd; rw [← hprod, h, mul_zero]
    · intro h; apply hs0; linear_combination h - s * hi2
    · obtain ⟨h, hhd, hMh⟩ := companion_exists M hns
      exact ⟨h, hhd, by rw [hsum, hprod]; exact hMh⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl; rw [smul_one_eq, Matrix.det_fin_two_of] at hd; simp at hd
    exact ⟨(c ^ u) • 1, by rw [smul_pow, one_pow, hroot c hc0]⟩

/-! ## Reduction to `B = 1` and companion matrices -/

/-- Every `C` is `N₁ + B N₂` with `S N₁` and `S N₂`. -/
def Good (S : M2 p → Prop) (B : M2 p) : Prop :=
  ∀ C : M2 p, ∃ N₁ N₂ : M2 p, S N₁ ∧ S N₂ ∧ N₁ + B * N₂ = C

theorem good_smul {S : M2 p → Prop} (hsmul : ∀ c : ZMod p, c ≠ 0 → ∀ N, S N → S (c • N))
    [Fact p.Prime] {B : M2 p} (h : Good S B) {c : ZMod p} (hc : c ≠ 0) : Good S (c • B) := by
  intro C
  obtain ⟨N₁, N₂, h₁, h₂, hC⟩ := h C
  refine ⟨N₁, c⁻¹ • N₂, h₁, hsmul _ (inv_ne_zero hc) _ h₂, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hC]

theorem good_conj {S : M2 p → Prop}
    (hconj : ∀ g g' N : M2 p, g * g' = 1 → g' * g = 1 → S N → S (g * N * g'))
    {B : M2 p} (h : Good S B) {g g' : M2 p} (h1 : g * g' = 1) (h2 : g' * g = 1) :
    Good S (g * B * g') := by
  intro C
  obtain ⟨N₁, N₂, hN₁, hN₂, hC⟩ := h (g' * C * g)
  refine ⟨g * N₁ * g', g * N₂ * g', hconj _ _ _ h1 h2 hN₁, hconj _ _ _ h1 h2 hN₂, ?_⟩
  have k1 : ∀ X : M2 p, g' * (g * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have k2 : ∀ X : M2 p, g * (g' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  calc g * N₁ * g' + g * B * g' * (g * N₂ * g') = g * (N₁ + B * N₂) * g' := by
        simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, k1]
    _ = C := by rw [hC]; simp only [Matrix.mul_assoc, k2, h1, Matrix.mul_one]

theorem good_comp_scale [Fact p.Prime] {S : M2 p → Prop}
    (hsmul : ∀ c : ZMod p, c ≠ 0 → ∀ N, S N → S (c • N))
    (hconj : ∀ g g' N : M2 p, g * g' = 1 → g' * g = 1 → S N → S (g * N * g'))
    {t d l : ZMod p} (hl : l ≠ 0) (h : Good S (comp (l * t) (l * l * d))) :
    Good S (comp t d) := by
  have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl
  have hgg : (!![l⁻¹, 0; 0, 1] : M2 p) * !![l, 0; 0, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    refine mat_eq ?_ ?_ ?_ ?_
    · linear_combination hll
    all_goals ring
  have hg'g : (!![l, 0; 0, 1] : M2 p) * !![l⁻¹, 0; 0, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    refine mat_eq ?_ ?_ ?_ ?_
    · linear_combination hll
    all_goals ring
  have e : comp t d =
      l⁻¹ • ((!![l⁻¹, 0; 0, 1] : M2 p) * comp (l * t) (l * l * d) * !![l, 0; 0, 1]) := by
    simp only [comp, Matrix.mul_fin_two, smul_mat]
    refine mat_eq ?_ ?_ ?_ ?_
    · ring
    · linear_combination d * (l⁻¹ * l + 1) * hll
    · linear_combination -hll
    · linear_combination -t * hll
  rw [e]
  exact good_smul hsmul (good_conj hconj h hgg hg'g) (inv_ne_zero hl)

/-- `Good S` for every invertible `B` follows from `B = 1` and companion matrices. -/
theorem good_all [Fact p.Prime] {S : M2 p → Prop}
    (hsmul : ∀ c : ZMod p, c ≠ 0 → ∀ N, S N → S (c • N))
    (hconj : ∀ g g' N : M2 p, g * g' = 1 → g' * g = 1 → S N → S (g * N * g'))
    (h1 : Good S 1) (hcomp : ∀ t d : ZMod p, d ≠ 0 → Good S (comp t d))
    (B : M2 p) (hB : B.det ≠ 0) : Good S B := by
  by_cases hs : ∃ c : ZMod p, B = c • 1
  · obtain ⟨c, rfl⟩ := hs
    have hc : c ≠ 0 := by
      rintro rfl; rw [smul_one_eq, Matrix.det_fin_two_of] at hB; simp at hB
    exact good_smul hsmul h1 hc
  · obtain ⟨h, hhd, hBh⟩ := companion_exists B hs
    have hu := Ne.isUnit hhd
    rw [conj_of_intertwine hu hBh]
    exact good_conj hconj (hcomp _ _ hB) (Matrix.mul_nonsing_inv h hu)
      (Matrix.nonsing_inv_mul h hu)

/-- Assembly: `k`-th roots for `S` plus `Good S` for all invertible `B` give the Waring property. -/
theorem waring_of_good [Fact p.Prime] {S : M2 p → Prop} {k : ℕ}
    (hroot : ∀ M, S M → ∃ X : GL (Fin 2) (ZMod p), (↑(X ^ k) : M2 p) = M)
    (hgood : ∀ B : M2 p, B.det ≠ 0 → Good S B) :
    ∀ A B : GL (Fin 2) (ZMod p), ∀ C : M2 p, ∃ X Y : GL (Fin 2) (ZMod p),
      (A : M2 p) * (↑(X ^ k) : M2 p) + (B : M2 p) * (↑(Y ^ k) : M2 p) = C := by
  intro A B C
  obtain ⟨N₁, N₂, h₁, h₂, hC⟩ :=
    hgood _ (Matrix.GeneralLinearGroup.det_ne_zero (A⁻¹ * B))
      (((A⁻¹ : GL (Fin 2) (ZMod p)) : M2 p) * C)
  obtain ⟨X, hX⟩ := hroot _ h₁
  obtain ⟨Y, hY⟩ := hroot _ h₂
  refine ⟨X, Y, ?_⟩
  rw [hX, hY]
  have hAA : (A : M2 p) * ((A⁻¹ : GL (Fin 2) (ZMod p)) : M2 p) = 1 := Units.mul_inv A
  calc (A : M2 p) * N₁ + (B : M2 p) * N₂
        = (A : M2 p) * (N₁ + ((A⁻¹ * B : GL (Fin 2) (ZMod p)) : M2 p) * N₂) := by
        rw [Units.val_mul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA,
          Matrix.one_mul]
    _ = C := by rw [hC, ← Matrix.mul_assoc, hAA, Matrix.one_mul]

/-! ## Generic primes `p ≥ 11` -/

theorem card_quad [Fact p.Prime] (a b c : ZMod p) (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + c = 0).card ≤ 2 := by
  set f : Polynomial (ZMod p) :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hf : f ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; exact absurd hdeg (by norm_num)
  calc _ ≤ f.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
        simpa [f] using (Finset.mem_filter.1 hx).2
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ = 2 := hdeg

theorem exists_t [Fact p.Prime] (hp11 : 11 ≤ p) (δ : ZMod p) (W : Finset (ZMod p))
    (hW : W.card ≤ 3) :
    ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 ≠ δ ∧ ∀ w ∈ W, t ^ 2 - 2 * w * t + δ ≠ 0 := by
  let A := Finset.univ.filter fun t : ZMod p => 1 * t ^ 2 + 0 * t + -δ = 0
  let R := fun w : ZMod p => Finset.univ.filter fun t : ZMod p => 1 * t ^ 2 + -2 * w * t + δ = 0
  have hA : A.card ≤ 2 := card_quad _ _ _ one_ne_zero
  have hR : ∀ w, (R w).card ≤ 2 := fun w => card_quad _ _ _ one_ne_zero
  have hB : (W.biUnion R).card ≤ 6 := by
    calc (W.biUnion R).card ≤ ∑ w ∈ W, (R w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W, 2 := Finset.sum_le_sum fun w _ => hR w
      _ = W.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 6 := by omega
  have h1 : (insert 0 (A ∪ W.biUnion R)).card ≤ (A ∪ W.biUnion R).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : (A ∪ W.biUnion R).card ≤ A.card + (W.biUnion R).card := Finset.card_union_le _ _
  have hlt : (insert 0 (A ∪ W.biUnion R)).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]; omega
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, fun h => ht (by rw [h]; exact Finset.mem_insert_self _ _), fun h => ht ?_,
    fun w hw h => ht ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, show 1 * t ^ 2 + 0 * t + -δ = 0 by linear_combination h⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨w, hw, Finset.mem_filter.2
        ⟨Finset.mem_univ _, show 1 * t ^ 2 + -2 * w * t + δ = 0 by linear_combination h⟩⟩))

/-- If `B D = [[0, e], [1, 0]]` with `D ∈ T` and `e` a nonzero square, then `Good InT B`
for `p ≥ 11`: take `N₂ = μ D` and `N₁ = C - μ [[0, e], [1, 0]]` for a suitable `μ`. -/
theorem good_of_D [Fact p.Prime] (hp11 : 11 ≤ p) {B D : M2 p} {e s0 : ZMod p} (hs0 : s0 ≠ 0)
    (he : e = s0 ^ 2) (hD : InT D) (hBD : B * D = !![0, e; 1, 0]) : Good InT B := by
  intro C
  obtain ⟨c11, c12, c21, c22, rfl⟩ : ∃ a b c d, C = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two C⟩
  have he0 : e ≠ 0 := by rw [he]; exact pow_ne_zero _ hs0
  have htwo : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  obtain ⟨β, hβ⟩ : ∃ β, s0 * β = c12 + e * c21 :=
    ⟨s0⁻¹ * (c12 + e * c21), by rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod p, δ = β ^ 2 - (c11 - c22) ^ 2 - 4 * c12 * c21 := ⟨_, rfl⟩
  let Sμ := Finset.univ.filter fun μ : ZMod p =>
    -e * μ ^ 2 + (c12 + e * c21) * μ + (c11 * c22 - c12 * c21) = 0
  have hSμ : Sμ.card ≤ 2 := card_quad _ _ _ (neg_ne_zero.2 he0)
  let W := insert (-β) (Sμ.image fun μ => 2 * s0 * μ - β)
  have hW : W.card ≤ 3 := by
    have h1 : W.card ≤ (Sμ.image fun μ => 2 * s0 * μ - β).card + 1 := Finset.card_insert_le _ _
    have h2 : (Sμ.image fun μ => 2 * s0 * μ - β).card ≤ Sμ.card := Finset.card_image_le
    omega
  obtain ⟨t, ht0, htδ, htW⟩ := exists_t hp11 δ W hW
  obtain ⟨i, hi⟩ : ∃ i, 2 * t * i = 1 := ⟨(2 * t)⁻¹, mul_inv_cancel₀ (mul_ne_zero htwo ht0)⟩
  obtain ⟨j, hj⟩ : ∃ j, 2 * s0 * j = 1 := ⟨(2 * s0)⁻¹, mul_inv_cancel₀ (mul_ne_zero htwo hs0)⟩
  obtain ⟨w, hw⟩ : ∃ w, 2 * w * t = t ^ 2 + δ := ⟨(t ^ 2 + δ) * i, by linear_combination (t ^ 2 + δ) * hi⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 * s * t = t ^ 2 - δ := ⟨(t ^ 2 - δ) * i, by linear_combination (t ^ 2 - δ) * hi⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, 2 * s0 * μ = w + β := ⟨(w + β) * j, by linear_combination (w + β) * hj⟩
  have hd0 : w ^ 2 - δ - s ^ 2 = 0 := by
    have h4 : (2 * t) ^ 2 * (w ^ 2 - δ - s ^ 2) = 0 := by
      linear_combination (2 * w * t + t ^ 2 + δ) * hw - (2 * s * t + t ^ 2 - δ) * hs
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) (mul_ne_zero htwo ht0)
    · exact h
  have hs_ne : s ≠ 0 := fun h0 => htδ (by linear_combination -hs + 2 * t * h0)
  have hwW : w ∉ W := fun hmem => htW w hmem (by linear_combination -hw)
  have hμ0 : μ ≠ 0 := fun h0 => hwW (by
    have hwb : w = -β := by linear_combination -hμ + 2 * s0 * h0
    rw [hwb]; exact Finset.mem_insert_self _ _)
  refine ⟨!![c11, c12 - μ * e; c21 - μ, c22], μ • D, ⟨?_, Or.inl ⟨s, hs_ne, ?_⟩⟩,
    hD.smul hμ0, ?_⟩
  · rw [Matrix.det_fin_two_of]
    intro h0
    apply hwW
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.2 ⟨μ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      show -e * μ ^ 2 + (c12 + e * c21) * μ + (c11 * c22 - c12 * c21) = 0 by
        linear_combination h0⟩,
      show 2 * s0 * μ - β = w by linear_combination hμ⟩
  · rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    linear_combination hδ + 4 * μ * hβ + 4 * μ ^ 2 * he + (2 * s0 * μ - β + w) * hμ + hd0
  · rw [Matrix.mul_smul, hBD, smul_mat, add_mat]
    refine mat_eq ?_ ?_ ?_ ?_ <;> ring

theorem good_one_generic [Fact p.Prime] (hp11 : 11 ≤ p) : Good InT (1 : M2 p) := by
  refine good_of_D hp11 (one_ne_zero : (1 : ZMod p) ≠ 0) (by norm_num) (D := !![0, 1; 1, 0])
    ⟨?_, Or.inl ⟨2, zmod_two_ne_zero (by omega), ?_⟩⟩ (Matrix.one_mul _)
  · rw [Matrix.det_fin_two_of]; intro h
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination -h)
  · rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]; ring

theorem good_comp_generic [Fact p.Prime] (hp11 : 11 ≤ p) (t d : ZMod p) (hd : d ≠ 0) :
    Good InT (comp t d) := by
  obtain ⟨di, hdi⟩ : ∃ di, d * di = 1 := ⟨d⁻¹, mul_inv_cancel₀ hd⟩
  have key : ∀ e s0 : ZMod p, s0 ≠ 0 → e = s0 ^ 2 → d + e ≠ 0 → Good InT (comp t d) := by
    intro e s0 hs0 he hde
    have he0 : e ≠ 0 := by rw [he]; exact pow_ne_zero _ hs0
    refine good_of_D hp11 hs0 he (D := !![1, t * e * di; 0, -e * di])
      ⟨?_, Or.inl ⟨1 + e * di, ?_, ?_⟩⟩ ?_
    · rw [Matrix.det_fin_two_of]; intro h; apply he0; linear_combination -d * h - e * hdi
    · intro h; apply hde; linear_combination d * h - e * hdi
    · rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]; ring
    · simp only [comp, Matrix.mul_fin_two]
      refine mat_eq ?_ ?_ ?_ ?_
      · ring
      · linear_combination e * hdi
      · ring
      · ring
  by_cases hd1 : d + 1 = 0
  · have h3 : (3 : ZMod p) ≠ 0 := by
      simpa using small_ne_zero (p := p) (n := 3) (by norm_num) (by omega)
    exact key 4 2 (zmod_two_ne_zero (by omega)) (by norm_num)
      (fun h => h3 (by linear_combination h - hd1))
  · exact key 1 1 one_ne_zero (by norm_num) hd1

/-! ## Certificates for `p = 3, 5, 7` -/

/-- A `2 × 2` matrix `[[a, b], [c, d]]` over `ℕ`, read modulo `p`. -/
abbrev Q := ℕ × ℕ × ℕ × ℕ

def toM (p : ℕ) (q : Q) : M2 p := !![(q.1 : ZMod p), q.2.1; q.2.2.1, q.2.2.2]

def qmul (p : ℕ) (x y : Q) : Q :=
  ((x.1 * y.1 + x.2.1 * y.2.2.1) % p, (x.1 * y.2.1 + x.2.1 * y.2.2.2) % p,
    (x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1) % p, (x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2) % p)

/-- `x - y` modulo `p`, written with `(p - 1) * y` to stay in `ℕ`. -/
def qsub (p : ℕ) (x y : Q) : Q :=
  ((x.1 + (p - 1) * y.1) % p, (x.2.1 + (p - 1) * y.2.1) % p,
    (x.2.2.1 + (p - 1) * y.2.2.1) % p, (x.2.2.2 + (p - 1) * y.2.2.2) % p)

/-- Boolean test for `InT`: nonzero determinant and either a nonzero square discriminant
(Euler's criterion) or a scalar matrix. Entries are assumed reduced modulo `p`. -/
def inTq (p : ℕ) (q : Q) : Bool :=
  let dt := (q.1 * q.2.2.2 + (p - 1) * (q.2.1 * q.2.2.1)) % p
  let ds := ((q.1 + q.2.2.2) * (q.1 + q.2.2.2) + (p - 1) * (4 * dt)) % p
  dt != 0 && ((ds != 0 && ds ^ (p / 2) % p == 1) || (q.2.1 == 0 && q.2.2.1 == 0 && q.1 == q.2.2.2))

def qsq (p : ℕ) (q : Q) : Q := qmul p q q

/-- `Z ^ 16 = 1`; for `p = 3` these are exactly the cubes in `GL₂(F₃)`. -/
def S16 (Z : M2 p) : Prop := Z ^ 16 = 1

def in16 (p : ℕ) (q : Q) : Bool := decide (qsq p (qsq p (qsq p (qsq p q))) = (1, 0, 0, 1))

def allQ (p : ℕ) (f : Q → Bool) : Bool :=
  (List.range p).all fun a => (List.range p).all fun b =>
    (List.range p).all fun c => (List.range p).all fun d => f (a, b, c, d)

/-- Each pair `(N, E)` in `L` has `s N` and `E = B N`, and every `C` has some `(N, E)` with
`s (C - E)`. -/
def certOK (p : ℕ) (s : Q → Bool) (B : Q) (L : List (Q × Q)) : Bool :=
  L.all (fun x => s x.1 && decide (qmul p B x.1 = x.2)) &&
    allQ p (fun C => L.any fun x => s (qsub p C x.2))

/-- Certificates for `B = 1` and for the companion matrices `comp t d`, `(t, d, L) ∈ certs`. -/
def fullCheck (p : ℕ) (s : Q → Bool) (certI : List (Q × Q))
    (certs : List (ℕ × ℕ × List (Q × Q))) : Bool :=
  certOK p s (1, 0, 0, 1) certI &&
    certs.all fun r => Nat.ble r.2.1 p && certOK p s (0, p - r.2.1, 1, r.1) r.2.2

theorem toM_qmul (x y : Q) : toM p (qmul p x y) = toM p x * toM p y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨e, f, g, h⟩ := y
  simp [toM, qmul, ZMod.natCast_mod]

theorem toM_qsub [Fact p.Prime] (x y : Q) : toM p (qsub p x y) = toM p x - toM p y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨e, f, g, h⟩ := y
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toM, qsub, ZMod.natCast_mod, cast_pred] <;> ring

theorem toM_val [NeZero p] (C : M2 p) :
    toM p ((C 0 0).val, (C 0 1).val, (C 1 0).val, (C 1 1).val) = C := by
  conv_rhs => rw [Matrix.eta_fin_two C]
  simp only [toM, ZMod.natCast_zmod_val]

theorem toM_one : toM p ((1, 0, 0, 1) : Q) = 1 := by
  rw [Matrix.one_fin_two]; simp [toM]

theorem toM_comp [Fact p.Prime] (t d : ℕ) (hd : d ≤ p) :
    toM p (0, p - d, 1, t) = comp (t : ZMod p) (d : ZMod p) := by
  simp [toM, comp, Nat.cast_sub hd]

theorem inTq_sound [Fact p.Prime] (q : Q) (h : inTq p q = true) : InT (toM p q) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [inTq, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨hdt, hds⟩ := h
  have hdet : (toM p (a, b, c, d)).det = ((a * d + (p - 1) * (b * c) : ℕ) : ZMod p) := by
    simp [toM, Matrix.det_fin_two_of, cast_pred]; ring
  have htr : (toM p (a, b, c, d)).trace = ((a + d : ℕ) : ZMod p) := by
    simp [toM, Matrix.trace_fin_two_of]
  refine ⟨by rw [hdet]; exact natCast_ne_zero' hdt, ?_⟩
  rcases hds with ⟨hds0, hsq⟩ | ⟨⟨hb, hc⟩, had⟩
  · left
    have hD : ((((a + d) * (a + d) + (p - 1) * (4 * ((a * d + (p - 1) * (b * c)) % p))) % p : ℕ)
        : ZMod p) = ((a + d : ℕ) : ZMod p) ^ 2 - 4 * ((a * d + (p - 1) * (b * c) : ℕ) : ZMod p) := by
      simp [cast_pred, ZMod.natCast_mod]; ring
    have hne : ((((a + d) * (a + d) + (p - 1) * (4 * ((a * d + (p - 1) * (b * c)) % p))) % p : ℕ)
        : ZMod p) ≠ 0 := by
      rw [ZMod.natCast_mod]; exact natCast_ne_zero' hds0
    have hpow := congrArg (Nat.cast : ℕ → ZMod p) hsq
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] at hpow
    obtain ⟨r, hr⟩ := (ZMod.euler_criterion p hne).2 hpow
    refine ⟨r, fun h0 => hne (by rw [hr, h0, mul_zero]), ?_⟩
    rw [hdet, htr, ← hD, hr]; ring
  · right
    subst hb hc had
    exact ⟨(a : ZMod p), by rw [smul_one_eq]; simp [toM]⟩

theorem in16_sound [Fact p.Prime] (q : Q) (h : in16 p q = true) : S16 (toM p q) := by
  have h' : qsq p (qsq p (qsq p (qsq p q))) = (1, 0, 0, 1) := of_decide_eq_true h
  have e : ∀ x : Q, toM p (qsq p x) = toM p x ^ 2 := fun x => by rw [qsq, toM_qmul, sq]
  show toM p q ^ 16 = 1
  rw [show (16 : ℕ) = 2 * 2 * 2 * 2 by norm_num, pow_mul, pow_mul, pow_mul, ← e, ← e, ← e, ← e,
    h', toM_one]

theorem good_of_cert [Fact p.Prime] {S : M2 p → Prop} {s : Q → Bool}
    (hs : ∀ q, s q = true → S (toM p q)) (B : Q) (L : List (Q × Q))
    (h : certOK p s B L = true) : Good S (toM p B) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [certOK, allQ, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hL, hC⟩ := h
  intro C
  obtain ⟨x, hx, hsx⟩ := hC _ (C 0 0).val_lt _ (C 0 1).val_lt _ (C 1 0).val_lt _ (C 1 1).val_lt
  obtain ⟨hN, hE⟩ := hL x hx
  refine ⟨_, _, hs _ hsx, hs _ hN, ?_⟩
  rw [toM_qsub, toM_val, ← toM_qmul, hE, sub_add_cancel]

theorem good_small [Fact p.Prime] {S : M2 p → Prop} {s : Q → Bool}
    (hs : ∀ q, s q = true → S (toM p q))
    (hsmul : ∀ c : ZMod p, c ≠ 0 → ∀ N, S N → S (c • N))
    (hconj : ∀ g g' N : M2 p, g * g' = 1 → g' * g = 1 → S N → S (g * N * g'))
    {certI : List (Q × Q)} {certs : List (ℕ × ℕ × List (Q × Q))}
    (hcheck : fullCheck p s certI certs = true)
    (hnorm : ∀ t d : ZMod p, d ≠ 0 → ∃ l : ZMod p, l ≠ 0 ∧
      ∃ r ∈ certs, l * t = (r.1 : ZMod p) ∧ l * l * d = (r.2.1 : ZMod p)) :
    ∀ B : M2 p, B.det ≠ 0 → Good S B := by
  simp only [fullCheck, Bool.and_eq_true, List.all_eq_true] at hcheck
  obtain ⟨hI, hR⟩ := hcheck
  refine good_all hsmul hconj ?_ ?_
  · have h1 := good_of_cert hs _ _ hI
    rwa [toM_one] at h1
  · intro t d hd
    obtain ⟨l, hl, r, hr, h1, h2⟩ := hnorm t d hd
    obtain ⟨hle, hc⟩ := hR r hr
    have hg := good_of_cert hs _ _ hc
    have e : comp (r.1 : ZMod p) (r.2.1 : ZMod p) = comp (l * t) (l * l * d) := by rw [h1, h2]
    rw [toM_comp _ _ (Nat.le_of_ble_eq_true hle), e] at hg
    exact good_comp_scale hsmul hconj hl hg

theorem S16_conj (g g' N : M2 p) (h1 : g * g' = 1) (h2 : g' * g = 1) (hN : S16 N) :
    S16 (g * N * g') := by
  unfold S16 at *
  rw [conj_pow h1 h2, hN, Matrix.mul_one, h1]

theorem S16_smul (c : ZMod 3) (hc : c ≠ 0) (N : M2 3) (hN : S16 N) : S16 (c • N) := by
  have h2 : c ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one hc
  unfold S16 at *
  rw [smul_pow, hN, show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, h2, one_pow, one_smul]

theorem root16 {k : ℕ} (hc : Nat.Coprime k (3 - 1)) (M : M2 3) (hM : S16 M) :
    ∃ X : GL (Fin 2) (ZMod 3), (↑(X ^ k) : M2 3) = M := by
  unfold S16 at hM
  have hc16 : Nat.Coprime k 16 := Nat.Coprime.pow_right 4 hc
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc16 (by norm_num)
  have hd : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hM
    rw [Matrix.det_pow, h0, Matrix.det_one, zero_pow (by norm_num)] at h1
    exact zero_ne_one h1
  obtain ⟨X, hX⟩ := exists_gl_pow M hd
  exact ⟨X ^ u, by rw [← pow_mul, hX, pow_mul, pow_root M hM hu]⟩

/-- Candidates `(N, B * N)` for `B = 1`, `p = 3`. -/
def certI3 : List (Q × Q) :=
  [((0, 1, 1, 0), (0, 1, 1, 0)), ((1, 1, 2, 1), (1, 1, 2, 1)), ((0, 2, 2, 0), (0, 2, 2, 0)), ((1, 2, 1, 1), (1, 2, 1, 1)), ((0, 1, 1, 1), (0, 1, 1, 1)), ((1, 0, 0, 2), (1, 0, 0, 2))]

/-- Companion classes `(t, d)` with candidates `(N, comp t d * N)`, `p = 3`. -/
def certs3 : List (ℕ × ℕ × List (Q × Q)) := [
  (0, 1,
    [((0, 1, 1, 0), (2, 0, 0, 1)), ((1, 1, 2, 1), (1, 2, 1, 1)), ((0, 2, 2, 0), (1, 0, 0, 2)), ((1, 2, 1, 1), (2, 2, 1, 2)), ((0, 1, 1, 1), (2, 2, 0, 1)), ((1, 0, 0, 2), (0, 1, 1, 0))]),
  (0, 2,
    [((0, 1, 1, 0), (1, 0, 0, 1)), ((0, 2, 2, 1), (2, 1, 0, 2)), ((0, 1, 1, 2), (1, 2, 0, 1)), ((1, 0, 0, 1), (0, 1, 1, 0)), ((1, 0, 0, 2), (0, 2, 1, 0)), ((0, 1, 1, 1), (1, 1, 0, 1))]),
  (1, 1,
    [((0, 1, 1, 0), (2, 0, 1, 1)), ((1, 0, 0, 2), (0, 1, 1, 2)), ((2, 2, 2, 1), (1, 2, 1, 0)), ((0, 2, 2, 0), (1, 0, 2, 2)), ((0, 1, 1, 2), (2, 1, 1, 0))]),
  (1, 2,
    [((0, 1, 1, 0), (1, 0, 1, 1)), ((0, 2, 2, 0), (2, 0, 2, 2)), ((0, 1, 1, 1), (1, 1, 1, 2)), ((1, 0, 1, 2), (1, 2, 2, 2)), ((1, 0, 0, 2), (0, 2, 1, 2)), ((0, 2, 1, 0), (1, 0, 1, 2))])]

/-- Candidates `(N, B * N)` for `B = 1`, `p = 5`. -/
def certI5 : List (Q × Q) :=
  [((0, 1, 1, 0), (0, 1, 1, 0)), ((1, 0, 0, 3), (1, 0, 0, 3)), ((3, 2, 3, 3), (3, 2, 3, 3)), ((0, 3, 4, 4), (0, 3, 4, 4)), ((2, 0, 0, 1), (2, 0, 0, 1)), ((1, 3, 3, 1), (1, 3, 3, 1)), ((4, 1, 4, 4), (4, 1, 4, 4)), ((4, 2, 0, 1), (4, 2, 0, 1)), ((4, 4, 3, 0), (4, 4, 3, 0)), ((3, 2, 4, 0), (3, 2, 4, 0)), ((0, 2, 1, 1), (0, 2, 1, 1))]

/-- Companion classes `(t, d)` with candidates `(N, comp t d * N)`, `p = 5`. -/
def certs5 : List (ℕ × ℕ × List (Q × Q)) := [
  (0, 1,
    [((0, 1, 1, 0), (4, 0, 0, 1)), ((1, 0, 1, 2), (4, 3, 1, 0)), ((2, 0, 0, 4), (0, 1, 2, 0)), ((4, 0, 3, 3), (2, 2, 4, 0)), ((3, 0, 4, 1), (1, 4, 3, 0)), ((0, 2, 4, 2), (1, 3, 0, 2)), ((1, 4, 2, 4), (3, 1, 1, 4)), ((2, 0, 2, 3), (3, 2, 2, 0)), ((3, 4, 0, 2), (0, 3, 3, 4)), ((0, 3, 4, 4), (1, 1, 0, 3))]),
  (0, 2,
    [((0, 1, 1, 0), (3, 0, 0, 1)), ((1, 0, 0, 2), (0, 1, 1, 0)), ((2, 0, 1, 4), (3, 2, 2, 0)), ((3, 0, 2, 1), (1, 3, 3, 0)), ((4, 0, 3, 3), (4, 4, 4, 0)), ((0, 2, 3, 0), (4, 0, 0, 2)), ((0, 3, 4, 4), (2, 2, 0, 3)), ((0, 4, 2, 3), (1, 4, 0, 4)), ((1, 1, 3, 4), (4, 2, 1, 1))]),
  (1, 1,
    [((0, 1, 1, 0), (4, 0, 1, 1)), ((0, 2, 4, 3), (1, 2, 4, 0)), ((0, 4, 2, 2), (3, 3, 2, 1)), ((0, 3, 3, 0), (2, 0, 3, 3)), ((2, 0, 3, 1), (2, 4, 0, 1)), ((3, 0, 2, 4), (3, 1, 0, 4)), ((4, 3, 0, 1), (0, 4, 4, 4)), ((1, 2, 0, 2), (0, 3, 1, 4)), ((3, 0, 1, 4), (4, 1, 4, 4)), ((3, 1, 0, 2), (0, 3, 3, 3))]),
  (1, 2,
    [((0, 1, 1, 0), (3, 0, 1, 1)), ((0, 2, 4, 2), (2, 1, 4, 4)), ((1, 0, 1, 4), (3, 2, 2, 4)), ((3, 0, 2, 1), (1, 3, 0, 1)), ((0, 4, 2, 3), (1, 4, 2, 2)), ((1, 3, 0, 2), (0, 1, 1, 0)), ((1, 4, 2, 4), (1, 2, 3, 3)), ((1, 0, 4, 3), (2, 4, 0, 3)), ((2, 3, 1, 0), (3, 0, 3, 3)), ((0, 2, 1, 1), (3, 3, 1, 3)), ((0, 1, 2, 4), (1, 2, 2, 0))]),
  (1, 3,
    [((0, 1, 1, 0), (2, 0, 1, 1)), ((0, 2, 4, 2), (3, 4, 4, 4)), ((2, 0, 1, 3), (2, 1, 3, 3)), ((2, 1, 0, 1), (0, 2, 2, 2)), ((3, 0, 0, 4), (0, 3, 3, 4)), ((4, 3, 0, 3), (0, 1, 4, 1)), ((3, 4, 2, 0), (4, 0, 0, 4)), ((4, 0, 3, 3), (1, 1, 2, 3)), ((4, 0, 1, 1), (2, 2, 0, 1)), ((0, 3, 2, 0), (4, 0, 2, 3))]),
  (1, 4,
    [((0, 1, 1, 0), (1, 0, 1, 1)), ((0, 2, 4, 3), (4, 3, 4, 0)), ((0, 4, 3, 4), (3, 4, 3, 3)), ((3, 0, 4, 2), (4, 2, 2, 2)), ((3, 3, 2, 3), (2, 3, 0, 1)), ((3, 2, 0, 2), (0, 2, 3, 4)), ((1, 0, 4, 4), (4, 4, 0, 4)), ((4, 0, 3, 3), (3, 3, 2, 3)), ((0, 3, 3, 0), (3, 0, 3, 3)), ((0, 1, 2, 4), (2, 4, 2, 0))])]

/-- Candidates `(N, B * N)` for `B = 1`, `p = 7`. -/
def certI7 : List (Q × Q) :=
  [((0, 1, 1, 0), (0, 1, 1, 0)), ((0, 2, 2, 3), (0, 2, 2, 3)), ((0, 3, 3, 6), (0, 3, 3, 6)), ((2, 0, 0, 3), (2, 0, 0, 3)), ((4, 6, 6, 6), (4, 6, 6, 6)), ((4, 2, 2, 4), (4, 2, 2, 4)), ((3, 6, 6, 1), (3, 6, 6, 1)), ((0, 5, 5, 4), (0, 5, 5, 4)), ((1, 4, 4, 1), (1, 4, 4, 1)), ((4, 3, 3, 5), (4, 3, 3, 5))]

/-- Companion classes `(t, d)` with candidates `(N, comp t d * N)`, `p = 7`. -/
def certs7 : List (ℕ × ℕ × List (Q × Q)) := [
  (0, 1,
    [((0, 1, 1, 0), (6, 0, 0, 1)), ((1, 0, 1, 3), (6, 4, 1, 0)), ((6, 3, 0, 4), (0, 3, 6, 3)), ((4, 0, 5, 5), (2, 2, 4, 0)), ((5, 0, 4, 1), (3, 6, 5, 0)), ((3, 3, 3, 2), (4, 5, 3, 3)), ((1, 4, 0, 3), (0, 4, 1, 4)), ((4, 4, 4, 5), (3, 2, 4, 4)), ((3, 0, 0, 2), (0, 5, 3, 0))]),
  (0, 3,
    [((0, 1, 1, 0), (4, 0, 0, 1)), ((1, 0, 0, 2), (0, 1, 1, 0)), ((2, 3, 0, 4), (0, 2, 2, 3)), ((5, 5, 0, 3), (0, 5, 5, 5)), ((3, 4, 3, 6), (5, 3, 3, 4)), ((6, 0, 5, 5), (6, 6, 6, 0)), ((4, 0, 3, 1), (5, 4, 4, 0)), ((1, 5, 1, 4), (4, 2, 1, 5)), ((5, 5, 3, 0), (5, 0, 5, 5)), ((0, 1, 2, 0), (1, 0, 0, 1))]),
  (1, 1,
    [((0, 1, 1, 0), (6, 0, 1, 1)), ((0, 2, 2, 3), (5, 4, 2, 5)), ((0, 3, 3, 6), (4, 1, 3, 2)), ((2, 0, 3, 5), (4, 2, 5, 5)), ((3, 0, 1, 2), (6, 5, 4, 2)), ((2, 2, 5, 4), (2, 3, 0, 6)), ((5, 4, 1, 1), (6, 6, 6, 5)), ((1, 0, 0, 3), (0, 4, 1, 3)), ((2, 2, 2, 6), (5, 1, 4, 1)), ((1, 0, 3, 4), (4, 3, 4, 4))]),
  (1, 2,
    [((0, 1, 1, 0), (5, 0, 1, 1)), ((0, 2, 2, 3), (3, 1, 2, 5)), ((0, 3, 3, 6), (1, 2, 3, 2)), ((1, 0, 4, 5), (6, 4, 5, 5)), ((6, 4, 0, 1), (0, 5, 6, 5)), ((1, 2, 6, 4), (2, 6, 0, 6)), ((4, 5, 0, 2), (0, 3, 4, 0)), ((1, 1, 0, 3), (0, 1, 1, 4)), ((2, 5, 2, 0), (3, 0, 4, 5)), ((0, 1, 6, 1), (2, 5, 6, 2))]),
  (1, 3,
    [((0, 1, 1, 0), (4, 0, 1, 1)), ((0, 2, 2, 3), (1, 5, 2, 5)), ((2, 4, 3, 5), (5, 6, 5, 2)), ((3, 5, 0, 6), (0, 3, 3, 4)), ((2, 5, 4, 1), (2, 4, 6, 6)), ((1, 0, 3, 2), (5, 1, 4, 2)), ((1, 6, 0, 3), (0, 5, 1, 2)), ((3, 0, 6, 4), (3, 2, 2, 4)), ((1, 5, 6, 0), (3, 0, 0, 5)), ((0, 5, 3, 0), (5, 0, 3, 5))]),
  (1, 4,
    [((0, 1, 1, 0), (3, 0, 1, 1)), ((0, 2, 2, 4), (6, 5, 2, 6)), ((0, 3, 3, 1), (2, 3, 3, 4)), ((1, 3, 5, 6), (1, 4, 6, 2)), ((4, 0, 1, 2), (3, 6, 5, 2)), ((4, 2, 3, 3), (2, 2, 0, 5)), ((2, 2, 2, 6), (6, 4, 4, 1)), ((3, 3, 3, 4), (2, 5, 6, 0)), ((2, 5, 0, 1), (0, 3, 2, 6)), ((0, 3, 4, 3), (5, 2, 4, 6))]),
  (1, 5,
    [((0, 1, 1, 0), (2, 0, 1, 1)), ((0, 2, 3, 1), (6, 2, 3, 3)), ((0, 6, 4, 5), (1, 3, 4, 4)), ((0, 3, 5, 2), (3, 4, 5, 5)), ((2, 0, 5, 3), (3, 6, 0, 3)), ((2, 1, 0, 4), (0, 1, 2, 5)), ((3, 2, 0, 5), (0, 3, 3, 0)), ((0, 4, 4, 6), (1, 5, 4, 3)), ((1, 0, 1, 2), (2, 4, 2, 2)), ((0, 2, 6, 3), (5, 6, 6, 5))]),
  (1, 6,
    [((0, 1, 1, 0), (1, 0, 1, 1)), ((0, 2, 3, 6), (3, 6, 3, 1)), ((0, 6, 4, 2), (4, 2, 4, 1)), ((0, 3, 5, 5), (5, 5, 5, 1)), ((1, 6, 5, 1), (5, 1, 6, 0)), ((5, 0, 4, 3), (4, 3, 2, 3)), ((2, 0, 0, 1), (0, 1, 2, 1)), ((6, 2, 0, 4), (0, 4, 6, 6)), ((2, 0, 1, 6), (1, 6, 3, 6)), ((0, 5, 3, 5), (3, 5, 3, 3))])]

theorem check3 : fullCheck 3 (in16 3) certI3 certs3 = true := by decide +kernel
theorem check5 : fullCheck 5 (inTq 5) certI5 certs5 = true := by decide +kernel
theorem check7 : fullCheck 7 (inTq 7) certI7 certs7 = true := by decide +kernel

theorem norm3 : ∀ t d : ZMod 3, d ≠ 0 → ∃ l : ZMod 3, l ≠ 0 ∧
    ∃ r ∈ certs3, l * t = (r.1 : ZMod 3) ∧ l * l * d = (r.2.1 : ZMod 3) := by decide +kernel
theorem norm5 : ∀ t d : ZMod 5, d ≠ 0 → ∃ l : ZMod 5, l ≠ 0 ∧
    ∃ r ∈ certs5, l * t = (r.1 : ZMod 5) ∧ l * l * d = (r.2.1 : ZMod 5) := by decide +kernel
theorem norm7 : ∀ t d : ZMod 7, d ≠ 0 → ∃ l : ZMod 7, l ≠ 0 ∧
    ∃ r ∈ certs7, l * t = (r.1 : ZMod 7) ∧ l * l * d = (r.2.1 : ZMod 7) := by decide +kernel

/-! ## Main theorems -/

/-- Necessity: if `gcd(k, p - 1) > 1`, then `A = 1`, `B = diag(g, 1)` with `g` not a `k`-th
power, and `C = 0` have no solution. -/
theorem waring_gl2_necessity (p : ℕ) [Fact p.Prime] (k : ℕ)
    (h : ∀ A B : GL (Fin 2) (ZMod p), ∀ C : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ X Y : GL (Fin 2) (ZMod p),
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(X ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (B : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(Y ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) = C) :
    Nat.Coprime k (p - 1) := by
  by_contra hcop
  have hq := Nat.minFac_prime hcop
  have : Fact (Nat.gcd k (p - 1)).minFac.Prime := ⟨hq⟩
  have hqk : (Nat.gcd k (p - 1)).minFac ∣ k := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hqp : (Nat.gcd k (p - 1)).minFac ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; exact (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card _ hqp
  have hyk : y ^ k = 1 := orderOf_dvd_iff_pow_eq_one.1 (hy ▸ hqk)
  have hy1 : y ≠ 1 := fun h1 => by
    rw [h1, orderOf_one] at hy; exact hq.one_lt.ne hy
  have hninj : ¬ Function.Injective (fun x : (ZMod p)ˣ => x ^ k) := fun hinj =>
    hy1 (hinj (show (fun x : (ZMod p)ˣ => x ^ k) y = (fun x : (ZMod p)ˣ => x ^ k) 1 by
      simp [hyk]))
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ^ k ≠ g := by
    by_contra hall
    exact hninj (Finite.injective_iff_surjective.2 fun g => by
      by_contra hg'
      exact hall ⟨g, fun x hx => hg' ⟨x, hx⟩⟩)
  have hgd : (!![(g : ZMod p), 0; 0, 1] : M2 p).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simp
  obtain ⟨X, Y, hXY⟩ := h 1 (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hgd) 0
  rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul, add_eq_zero_iff_eq_neg] at hXY
  have hXk : (↑(X ^ k) : M2 p).det = (↑X : M2 p).det ^ k := by
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow]
  have hYk : (↑(Y ^ k) : M2 p).det = (↑Y : M2 p).det ^ k := by
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow]
  have hB : ((Matrix.GeneralLinearGroup.mkOfDetNeZero _ hgd : GL (Fin 2) (ZMod p)) : M2 p).det
      = g := by
    show (!![(g : ZMod p), 0; 0, 1] : M2 p).det = g
    rw [Matrix.det_fin_two_of]; ring
  have key : (↑X : M2 p).det ^ k = g * (↑Y : M2 p).det ^ k := by
    have h1 := congrArg Matrix.det hXY
    rw [Matrix.det_neg, Matrix.det_mul, hXk, hYk, hB, Fintype.card_fin] at h1
    linear_combination h1
  have hdY := Matrix.GeneralLinearGroup.det_ne_zero Y
  have hdX := Matrix.GeneralLinearGroup.det_ne_zero X
  apply hg (Units.mk0 _ (div_ne_zero hdX hdY))
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, key, mul_div_assoc,
    div_self (pow_ne_zero _ hdY), mul_one]

/-- Sufficiency for `p ≥ 11`. -/
theorem waring_gl2_sufficient_ge_eleven (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (k : ℕ)
    (hk : 0 < k) (hc : Nat.Coprime k (p - 1)) :
    ∀ A B : GL (Fin 2) (ZMod p), ∀ C : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ X Y : GL (Fin 2) (ZMod p),
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(X ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (B : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(Y ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) = C :=
  waring_of_good (fun _ hM => root_of_InT (by omega) hk hc hM)
    (good_all (fun _ hc _ hN => hN.smul hc) (fun _ _ _ h1 h2 hN => hN.conj h1 h2)
      (good_one_generic hp) (good_comp_generic hp))

/-- Sufficiency for `p = 3, 5, 7`, from the kernel-checked certificates. -/
theorem waring_gl2_sufficient_small (p : ℕ) [Fact p.Prime] (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (k : ℕ) (hk : 0 < k) (hc : Nat.Coprime k (p - 1)) :
    ∀ A B : GL (Fin 2) (ZMod p), ∀ C : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ X Y : GL (Fin 2) (ZMod p),
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(X ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (B : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(Y ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) = C := by
  rcases hp with rfl | rfl | rfl
  · exact waring_of_good (root16 hc)
      (good_small in16_sound S16_smul S16_conj check3 norm3)
  · exact waring_of_good (fun _ hM => root_of_InT (by norm_num) hk hc hM)
      (good_small inTq_sound (fun _ hc _ hN => hN.smul hc)
        (fun _ _ _ h1 h2 hN => hN.conj h1 h2) check5 norm5)
  · exact waring_of_good (fun _ hM => root_of_InT (by norm_num) hk hc hM)
      (good_small inTq_sound (fun _ hc _ hN => hN.smul hc)
        (fun _ _ _ h1 h2 hN => hN.conj h1 h2) check7 norm7)

/-- Datta–Ghosh–Maji–Manik, Question 1 (uniform form), for every odd prime `p`. -/
theorem waring_gl2_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (hk : 0 < k) :
    (∀ A B : GL (Fin 2) (ZMod p), ∀ C : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ X Y : GL (Fin 2) (ZMod p),
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(X ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (B : Matrix (Fin 2) (Fin 2) (ZMod p)) * (↑(Y ^ k) : Matrix (Fin 2) (Fin 2) (ZMod p)) = C)
    ↔ Nat.Coprime k (p - 1) := by
  refine ⟨waring_gl2_necessity p k, fun hc => ?_⟩
  have hpr : p.Prime := Fact.out
  have hp2 := hpr.two_le
  by_cases h11 : 11 ≤ p
  · exact waring_gl2_sufficient_ge_eleven p h11 k hk hc
  · have hsmall : p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | omega | (exfalso; norm_num at hpr)
    exact waring_gl2_sufficient_small p hsmall k hk hc

end DattaMatrixWaringGL2
