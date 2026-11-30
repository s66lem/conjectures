import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic

/-!
# Contact Order of Graph-Based Stable Polynomials (Bickel–Hong Conjecture 1.4, ELA 42, 2026)

Formalizes the algebraic proof of the open `t ∈ (0, 1)` half of Conjecture 1.4 (and recovers
the `t = 0` half of Adlin–Thai–Tiscareno–Tully-Doyle) from K. Bickel and Y. Hong,
*Stable polynomials via undirected colored graphs*, *Electron. J. Linear Algebra* 42 (2026),
213–238 (`arXiv:2506.12624`):

- Proves the symmetric block-inverse formula `(M⁻¹)_{11} = (P⁻¹)_{11} + (e₁ᵀ P⁻¹ c)² / S`.
- Proves the exact polynomial Wronskian identities:
  - for `t ∈ (0, 1)`: `a₁ b₂ - a₂ b₁ = (1 - t) X⁴ δ² P_{1c}²`, with `a₁(0) = b₁(0) = 0`, `a₂(0) = t ≠ 0`;
  - for `t = 0`: `a₁ b₂ - a₂ b₁ = X² δ² P_{1c}²`, with `a₂(0) = 1 ≠ 0`.
- Proves by finite walk-counting and the adjugate recurrence that when `v₁` and `vₙ` are
  connected at graph distance `ℓ ≥ 1`, `P_{1c}` is nonzero with trailing degree `ℓ - 1`.
- Concludes `natTrailingDegree W_pos = 2ℓ + 2` for every `t ∈ (0, 1)` and
  `natTrailingDegree W_zero = 2ℓ` for `t = 0` (which equals contact order via Remark 3.1 of
  Bickel–Hong).
-/

namespace BickelHongContactOrder

open Finset Matrix Polynomial

/-! ## Block-Inverse Formula (Lemma 2) -/

theorem block_inverse_topLeft {F : Type*} [Field F] {m : ℕ}
    (P Pinv : Matrix (Fin m) (Fin m) F)
    (hPP : P * Pinv = 1) (hPinvsym : Pinv.IsSymm)
    (c : Fin m → F) (μ : F)
    (hS : μ - dotProduct c (Pinv *ᵥ c) ≠ 0) :
    let S := μ - dotProduct c (Pinv *ᵥ c)
    let u := Pinv *ᵥ c
    let colC : Matrix (Fin m) (Fin 1) F := Matrix.of fun i _ => c i
    let rowC : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ j => c j
    let colU : Matrix (Fin m) (Fin 1) F := Matrix.of fun i _ => u i
    let rowU : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ j => u j
    let muMat : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => μ
    let sinvMat : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => S⁻¹
    let M := Matrix.fromBlocks P colC rowC muMat
    let N := Matrix.fromBlocks
      (Pinv + S⁻¹ • Matrix.vecMulVec u u)
      (-S⁻¹ • colU)
      (-S⁻¹ • rowU)
      sinvMat
    M * N = 1 ∧
      ∀ i : Fin m, N (Sum.inl i) (Sum.inl i) = Pinv i i + (u i) ^ 2 / S := by
  intro S u colC rowC colU rowU muMat sinvMat M N
  have hPu : P *ᵥ u = c := by
    simp [u, Matrix.mulVec_mulVec, hPP]
  have h_topLeft :
      P * (Pinv + S⁻¹ • Matrix.vecMulVec u u) + colC * (-S⁻¹ • rowU) = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hPP]
    have h1 : (P * Matrix.vecMulVec u u) i j = c i * u j := by
      rw [Matrix.mul_apply]
      calc
        ∑ k, P i k * (u k * u j) = (∑ k, P i k * u k) * u j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => by ring)
        _ = (P *ᵥ u) i * u j := rfl
        _ = c i * u j := by rw [hPu]
    have h2 : (colC * rowU) i j = c i * u j := by
      simp [Matrix.mul_apply, colC, rowU]
    rw [h1, h2]
    ring
  have h_topRight :
      P * (-S⁻¹ • colU) + colC * sinvMat = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have h1 : (P * colU) i j = c i := by
      rw [Matrix.mul_apply]
      calc
        ∑ k, P i k * colU k j = ∑ k, P i k * u k := by simp [colU]
        _ = (P *ᵥ u) i := rfl
        _ = c i := by rw [hPu]
    have h2 : (colC * sinvMat) i j = c i * S⁻¹ := by
      simp [Matrix.mul_apply, colC, sinvMat]
    rw [h1, h2]
    ring
  have h_botLeft :
      rowC * (Pinv + S⁻¹ • Matrix.vecMulVec u u) + muMat * (-S⁻¹ • rowU) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]
    have h1 : (rowC * Pinv) i j = u j := by
      rw [Matrix.mul_apply]
      calc
        ∑ k, rowC i k * Pinv k j = ∑ k, c k * Pinv j k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [rowC, Matrix.of_apply]
          rw [hPinvsym.apply j k]
        _ = ∑ k, Pinv j k * c k := by
          refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
        _ = u j := rfl
    have h2 : (rowC * Matrix.vecMulVec u u) i j = dotProduct c u * u j := by
      rw [Matrix.mul_apply]
      calc
        ∑ k, rowC i k * (u k * u j) = (∑ k, c k * u k) * u j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => by simp [rowC]; ring)
        _ = dotProduct c u * u j := rfl
    have h3 : (muMat * rowU) i j = μ * u j := by
      simp [Matrix.mul_apply, muMat, rowU]
    rw [h1, h2, h3]
    have hSdef : μ - dotProduct c u = S := rfl
    have hcancel : u j + S⁻¹ * (dotProduct c u * u j) + -S⁻¹ * (μ * u j) =
        u j * (1 - S⁻¹ * (μ - dotProduct c u)) := by ring
    rw [hcancel, hSdef, inv_mul_cancel₀ hS]
    ring
  have h_botRight :
      rowC * (-S⁻¹ • colU) + muMat * sinvMat = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq]
    have h1 : (rowC * colU) i i = dotProduct c u := by
      simp [Matrix.mul_apply, rowC, colU, dotProduct]
    have h2 : (muMat * sinvMat) i i = μ * S⁻¹ := by
      simp [Matrix.mul_apply, muMat, sinvMat]
    rw [h1, h2]
    have hSdef : μ - dotProduct c u = S := rfl
    calc
      -S⁻¹ * dotProduct c u + μ * S⁻¹ = S⁻¹ * (μ - dotProduct c u) := by ring
      _ = S⁻¹ * S := by rw [hSdef]
      _ = 1 := inv_mul_cancel₀ hS
  refine ⟨?_, ?_⟩
  · dsimp only [M, N]
    rw [Matrix.fromBlocks_multiply, h_topLeft, h_topRight, h_botLeft, h_botRight,
      Matrix.fromBlocks_one]
  · intro i
    simp [N, Matrix.vecMulVec_apply, div_eq_mul_inv, sq, mul_comm]

/-! ## Graph Setup and Polynomial Definitions -/

section GraphSetup

variable {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]

/-- Adjacency matrix of `G - vₙ` on `Fin m` (vertices `0, …, m - 1`). -/
def A0 : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if G.Adj i.castSucc j.castSucc then 1 else 0

/-- Neighbor indicator vector of `vₙ = Fin.last m` inside `Fin m`. -/
def cVec : Fin m → ℝ :=
  fun i => if G.Adj i.castSucc (Fin.last m) then 1 else 0

/-- Matrix polynomial `X(w) = I + w A₀`. -/
noncomputable def Xmat : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) +
    (Polynomial.X : Polynomial ℝ) • (A0 G).map Polynomial.C

/-- Characteristic-type determinant `δ(w) = det(I + w A₀)`. -/
noncomputable def delta : Polynomial ℝ :=
  (Xmat G).det

/-- Adjugate polynomial matrix `adj(I + w A₀)`. -/
noncomputable def adjX : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  (Xmat G).adjugate

/-- Polynomial numerator `δ · ρ_{11} = (adj X)_{0,0}`. -/
noncomputable def P11 (hm : 1 ≤ m) : Polynomial ℝ :=
  adjX G ⟨0, by omega⟩ ⟨0, by omega⟩

/-- Polynomial numerator `δ · ρ_{1c} = (adj X · c)₀`. -/
noncomputable def P1c (hm : 1 ≤ m) : Polynomial ℝ :=
  ∑ j : Fin m, adjX G ⟨0, by omega⟩ j * Polynomial.C (cVec G j)

/-- Polynomial numerator `δ · ρ_{cc} = cᵀ adj X c`. -/
noncomputable def Pcc : Polynomial ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, Polynomial.C (cVec G i) * adjX G i j * Polynomial.C (cVec G j)

/-- Remark 3.1 polynomial components for `t ∈ (0, 1)` at `(-1, -1)`. -/
noncomputable def a1Pos (t : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 - t) * Polynomial.X * (delta G) ^ 2

noncomputable def a2Pos (t : ℝ) : Polynomial ℝ :=
  Polynomial.C t * (delta G) ^ 2 - Polynomial.X ^ 2 * delta G * Pcc G

noncomputable def b1Pos (hm : 1 ≤ m) (t : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 - t) * Polynomial.X ^ 2 * delta G * P11 G hm

noncomputable def b2Pos (hm : 1 ≤ m) (t : ℝ) : Polynomial ℝ :=
  Polynomial.X * P11 G hm * (Polynomial.C t * delta G - Polynomial.X ^ 2 * Pcc G) +
    Polynomial.X ^ 3 * (P1c G hm) ^ 2

/-- Algebraic Wronskian `W = a₁ b₂ - a₂ b₁` for `t ∈ (0, 1)` at `(-1, -1)`. -/
noncomputable def wronskianPos (hm : 1 ≤ m) (t : ℝ) : Polynomial ℝ :=
  a1Pos G t * b2Pos G hm t - a2Pos G t * b1Pos G hm t

/-- Remark 3.1 polynomial components for `t = 0` at `(-1, 1)`. -/
noncomputable def a1Zero : Polynomial ℝ :=
  Polynomial.X * delta G * Pcc G

noncomputable def a2Zero : Polynomial ℝ :=
  (delta G) ^ 2

noncomputable def b1Zero (hm : 1 ≤ m) : Polynomial ℝ :=
  Polynomial.X ^ 2 * (P11 G hm * Pcc G - (P1c G hm) ^ 2)

noncomputable def b2Zero (hm : 1 ≤ m) : Polynomial ℝ :=
  Polynomial.X * delta G * P11 G hm

/-- Algebraic Wronskian `W₀ = a₁ b₂ - a₂ b₁` for `t = 0` at `(-1, 1)`. -/
noncomputable def wronskianZero (hm : 1 ≤ m) : Polynomial ℝ :=
  a1Zero G * b2Zero G hm - a2Zero G * b1Zero G hm

/-! ## Constant Terms and Wronskian Identities -/

private lemma eval_zero_eq_coeff_zero (p : Polynomial ℝ) : Polynomial.eval 0 p = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n => simp

theorem delta_coeff_zero : (delta G).coeff 0 = 1 := by
  rw [← eval_zero_eq_coeff_zero]
  change Polynomial.evalRingHom (0 : ℝ) (Xmat G).det = 1
  rw [RingHom.map_det]
  have hmap : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix (Xmat G) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Xmat, Matrix.one_apply, hij]
  rw [hmap, Matrix.det_one]

theorem delta_ne_zero : delta G ≠ 0 := by
  intro h
  have := delta_coeff_zero G
  rw [h, Polynomial.coeff_zero] at this
  norm_num at this

theorem wronskianPos_eq (hm : 1 ≤ m) (t : ℝ) :
    wronskianPos G hm t =
      Polynomial.C (1 - t) * Polynomial.X ^ 4 * (delta G) ^ 2 * (P1c G hm) ^ 2 := by
  unfold wronskianPos a1Pos a2Pos b1Pos b2Pos
  ring

theorem wronskianZero_eq (hm : 1 ≤ m) :
    wronskianZero G hm = Polynomial.X ^ 2 * (delta G) ^ 2 * (P1c G hm) ^ 2 := by
  unfold wronskianZero a1Zero a2Zero b1Zero b2Zero
  ring

theorem remark_hypotheses_pos (hm : 1 ≤ m) (t : ℝ) :
    (a1Pos G t).coeff 0 = 0 ∧ (b1Pos G hm t).coeff 0 = 0 ∧ (a2Pos G t).coeff 0 = t := by
  have hd : Polynomial.eval 0 (delta G) = 1 := by
    rw [eval_zero_eq_coeff_zero, delta_coeff_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← eval_zero_eq_coeff_zero]; simp [a1Pos]
  · rw [← eval_zero_eq_coeff_zero]; simp [b1Pos]
  · rw [← eval_zero_eq_coeff_zero]; simp [a2Pos, hd]

theorem remark_hypotheses_zero : (a2Zero G).coeff 0 = 1 := by
  rw [← eval_zero_eq_coeff_zero]
  simp [a2Zero, eval_zero_eq_coeff_zero, delta_coeff_zero]

/-! ## Walk-Counting Lemma and Adjugate Recurrence -/

private lemma A0_nonneg (i j : Fin m) : 0 ≤ A0 G i j := by
  unfold A0; split_ifs <;> norm_num

private lemma cVec_nonneg (i : Fin m) : 0 ≤ cVec G i := by
  unfold cVec; split_ifs <;> norm_num

private lemma A0_pow_nonneg (k : ℕ) (i j : Fin m) : 0 ≤ (A0 G ^ k) i j := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg (fun r _ => mul_nonneg (A0_nonneg G i r) (ih r))

private lemma A0_pow_cVec_nonneg (k : ℕ) (i : Fin m) : 0 ≤ ((A0 G ^ k) *ᵥ cVec G) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (A0_pow_nonneg G k i j) (cVec_nonneg G j))

private lemma exists_walk_of_A0_pow_cVec_ne_zero :
    ∀ (k : ℕ) (i : Fin m), ((A0 G ^ k) *ᵥ cVec G) i ≠ 0 →
      ∃ p : G.Walk i.castSucc (Fin.last m), p.length = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro i hne
    simp only [pow_zero, Matrix.one_mulVec, cVec] at hne
    have hadj : G.Adj i.castSucc (Fin.last m) := by
      by_contra h
      simp [h] at hne
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro i hne
    rw [pow_succ', ← Matrix.mulVec_mulVec] at hne
    simp only [Matrix.mulVec, dotProduct] at hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hadj : G.Adj i.castSucc j.castSucc := by
      by_contra h
      simp [A0, h] at hj
    have hrec : ((A0 G ^ k) *ᵥ cVec G) j ≠ 0 := right_ne_zero_of_mul hj
    obtain ⟨q, hq⟩ := ih j hrec
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

private lemma A0_pow_cVec_eq_zero_of_lt_dist (i : Fin m) (k : ℕ)
    (hlt : k + 1 < G.dist i.castSucc (Fin.last m)) :
    ((A0 G ^ k) *ᵥ cVec G) i = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := exists_walk_of_A0_pow_cVec_ne_zero G k i hne
  have hle : G.dist i.castSucc (Fin.last m) ≤ p.length := SimpleGraph.dist_le p
  omega

private lemma one_le_A0_pow_cVec_of_avoiding_walk :
    ∀ {u v : Fin (m + 1)} (p : G.Walk u v) (i : Fin m),
      u = i.castSucc → v = Fin.last m → ∀ k : ℕ, p.length = k + 1 →
      (∀ w ∈ p.support.dropLast, w ≠ Fin.last m) →
      1 ≤ ((A0 G ^ k) *ᵥ cVec G) i := by
  intro u v p
  induction p with
  | nil =>
    intro _ _ _ _ hlen _
    simp at hlen
  | @cons u v' w hadj q ih =>
    intro i hu hw k hlen havoid
    subst hu hw
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
      have hk : k = 0 := by omega
      subst hk
      simp [cVec, hadj]
    | @cons v1 v2 w' hadj' q' =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      cases k with
      | zero => omega
      | succ k' =>
        have hv_ne : v' ≠ Fin.last m := by
          apply havoid v'
          have hsup : (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj' q')).support =
              i.castSucc :: v' :: q'.support := rfl
          rw [hsup, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
          simp
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hv_ne
        have havoid' : ∀ x ∈ (SimpleGraph.Walk.cons hadj' q').support.dropLast, x ≠ Fin.last m := by
          intro x hx
          apply havoid x
          have hsup : (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj' q')).support =
              i.castSucc :: (SimpleGraph.Walk.cons hadj' q').support := rfl
          rw [hsup, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem _ hx
        have hih := ih j hj.symm rfl k' (by simp at hlen ⊢; omega) havoid'
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        have hterm : 1 ≤ A0 G i j * ((A0 G ^ k') *ᵥ cVec G) j := by
          have hadj_ij : G.Adj i.castSucc j.castSucc := by simpa [hj] using hadj
          simp only [A0, if_pos hadj_ij, one_mul]
          exact hih
        calc
          1 ≤ A0 G i j * ((A0 G ^ k') *ᵥ cVec G) j := hterm
          _ ≤ ∑ r : Fin m, A0 G i r * ((A0 G ^ k') *ᵥ cVec G) r :=
            Finset.single_le_sum
              (fun r _ => mul_nonneg (A0_nonneg G i r) (A0_pow_cVec_nonneg G k' r))
              (Finset.mem_univ j)

omit [DecidableRel G.Adj] in
private lemma shorter_walk_of_target_in_dropLast :
    ∀ {u v : Fin (m + 1)} (p : G.Walk u v), v ∈ p.support.dropLast →
      ∃ q : G.Walk u v, q.length < p.length := by
  intro u v p
  induction p with
  | nil => simp
  | @cons u w v hadj r ih =>
    intro hmem
    have hsup : (SimpleGraph.Walk.cons hadj r).support.dropLast = u :: r.support.dropLast := by
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil r)]
    rw [hsup, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · obtain ⟨q, hq⟩ := ih hmem'
      exact ⟨SimpleGraph.Walk.cons hadj q, by simp; omega⟩

omit [DecidableRel G.Adj] in
private lemma exists_avoiding_shortest_walk (hm : 1 ≤ m)
    (hreach : G.Reachable ⟨0, by omega⟩ (Fin.last m)) :
    ∃ p : G.Walk ⟨0, by omega⟩ (Fin.last m),
      p.length = G.dist ⟨0, by omega⟩ (Fin.last m) ∧
      ∀ w ∈ p.support.dropLast, w ≠ Fin.last m := by
  obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
  refine ⟨p, hp_len, fun w hw hEq => ?_⟩
  subst hEq
  obtain ⟨q, hq⟩ := shorter_walk_of_target_in_dropLast G p hw
  have hle : G.dist ⟨0, by omega⟩ (Fin.last m) ≤ q.length := SimpleGraph.dist_le q
  omega

/-- Adjugate vector recurrence: `(adj X · c).coeff k = ∑_{j=0}^k (-1)^j δ_{k-j} (A₀^j c)`. -/
private lemma adjX_mulVec_coeff (k : ℕ) (i : Fin m) :
    (∑ j : Fin m, adjX G i j * Polynomial.C (cVec G j)).coeff k =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (delta G).coeff (k - r) * ((A0 G ^ r) *ᵥ cVec G) i := by
  let v : Fin m → Polynomial ℝ := fun a => ∑ j : Fin m, adjX G a j * Polynomial.C (cVec G j)
  have hXv : ∀ a : Fin m,
      v a + Polynomial.X * ∑ b : Fin m, Polynomial.C (A0 G a b) * v b =
        delta G * Polynomial.C (cVec G a) := by
    intro a
    have hmul : (Xmat G * adjX G) *ᵥ (fun j => Polynomial.C (cVec G j)) =
        (delta G • (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ))) *ᵥ (fun j => Polynomial.C (cVec G j)) := by
      rw [adjX, delta, Matrix.mul_adjugate]
    have ha := congrFun hmul a
    rw [← Matrix.mulVec_mulVec] at ha
    have hlhs : (Xmat G *ᵥ (adjX G *ᵥ fun j => Polynomial.C (cVec G j))) a =
        v a + Polynomial.X * ∑ b : Fin m, Polynomial.C (A0 G a b) * v b := by
      have hv_eq : (adjX G *ᵥ fun j => Polynomial.C (cVec G j)) = v := rfl
      rw [hv_eq, Xmat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [Matrix.mulVec, dotProduct]
    have hrhs : ((delta G • (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ))) *ᵥ
        fun j => Polynomial.C (cVec G j)) a = delta G * Polynomial.C (cVec G a) := by
      simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hlhs, hrhs] at ha
    exact ha
  induction k generalizing i with
  | zero =>
    have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) (hXv i)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero,
      Polynomial.coeff_mul_C, delta_coeff_zero] at h0
    simpa [v, delta_coeff_zero] using h0
  | succ k ih =>
    have hrec := congrArg (fun p : Polynomial ℝ => p.coeff (k + 1)) (hXv i)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_C] at hrec
    have hv_succ : (v i).coeff (k + 1) =
        (delta G).coeff (k + 1) * cVec G i - ∑ b : Fin m, A0 G i b * (v b).coeff k := by
      linarith
    rw [hv_succ]
    have hsum_b : ∑ b : Fin m, A0 G i b * (v b).coeff k =
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ r * (delta G).coeff (k - r) * ((A0 G ^ (r + 1)) *ᵥ cVec G) i := by
      calc
        ∑ b : Fin m, A0 G i b * (v b).coeff k
            = ∑ b : Fin m, A0 G i b *
                ∑ r ∈ Finset.range (k + 1),
                  (-1 : ℝ) ^ r * (delta G).coeff (k - r) * ((A0 G ^ r) *ᵥ cVec G) b := by
              refine Finset.sum_congr rfl (fun b _ => by rw [ih b])
        _ = ∑ b : Fin m, ∑ r ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ r * (delta G).coeff (k - r) * (A0 G i b * ((A0 G ^ r) *ᵥ cVec G) b) := by
              refine Finset.sum_congr rfl (fun b _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun r _ => by ring)
        _ = ∑ r ∈ Finset.range (k + 1), ∑ b : Fin m,
              (-1 : ℝ) ^ r * (delta G).coeff (k - r) * (A0 G i b * ((A0 G ^ r) *ᵥ cVec G) b) :=
              Finset.sum_comm
        _ = ∑ r ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ r * (delta G).coeff (k - r) * ((A0 G ^ (r + 1)) *ᵥ cVec G) i := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [← Finset.mul_sum, pow_succ', ← Matrix.mulVec_mulVec]
              rfl
    rw [hsum_b]
    symm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Matrix.one_mulVec]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hsub : k + 1 - (r + 1) = k - r := Nat.succ_sub_succ k r
    rw [hsub, pow_succ]
    ring

theorem P1c_natTrailingDegree (hm : 1 ≤ m)
    (hreach : G.Reachable ⟨0, by omega⟩ (Fin.last m)) :
    P1c G hm ≠ 0 ∧ (P1c G hm).natTrailingDegree = G.dist ⟨0, by omega⟩ (Fin.last m) - 1 := by
  set ℓ := G.dist ⟨0, by omega⟩ (Fin.last m)
  have hne_vert : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.last] at this
    omega
  have hℓ_pos : 1 ≤ ℓ := by
    have hpos : 0 < G.dist ⟨0, by omega⟩ (Fin.last m) :=
      (SimpleGraph.Reachable.pos_dist_of_ne hreach hne_vert)
    omega
  have hzero_lt : ∀ k < ℓ - 1, (P1c G hm).coeff k = 0 := by
    intro k hk
    rw [P1c, adjX_mulVec_coeff]
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hr_lt : r + 1 < ℓ := by
      have := Finset.mem_range.mp hr
      omega
    have h0 := A0_pow_cVec_eq_zero_of_lt_dist G ⟨0, by omega⟩ r hr_lt
    simp [h0]
  have hcoeff_top : (P1c G hm).coeff (ℓ - 1) ≠ 0 := by
    rw [P1c, adjX_mulVec_coeff, Finset.sum_range_succ]
    have hprev : ∑ r ∈ Finset.range (ℓ - 1),
        (-1 : ℝ) ^ r * (delta G).coeff (ℓ - 1 - r) * ((A0 G ^ r) *ᵥ cVec G) ⟨0, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hr_lt : r + 1 < ℓ := by
        have := Finset.mem_range.mp hr
        omega
      have h0 := A0_pow_cVec_eq_zero_of_lt_dist G ⟨0, by omega⟩ r hr_lt
      simp [h0]
    rw [hprev, zero_add, Nat.sub_self, delta_coeff_zero, mul_one]
    obtain ⟨p, hp_len, hp_avoid⟩ := exists_avoiding_shortest_walk G hm hreach
    have hge1 : 1 ≤ ((A0 G ^ (ℓ - 1)) *ᵥ cVec G) ⟨0, by omega⟩ :=
      one_le_A0_pow_cVec_of_avoiding_walk G p ⟨0, by omega⟩ rfl rfl (ℓ - 1) (by omega) hp_avoid
    have hpos : ((A0 G ^ (ℓ - 1)) *ᵥ cVec G) ⟨0, by omega⟩ ≠ 0 := by linarith
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hpos
  have hP1c_ne : P1c G hm ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff_top
    exact hcoeff_top rfl
  refine ⟨hP1c_ne, ?_⟩
  apply le_antisymm
  · exact Polynomial.natTrailingDegree_le_of_ne_zero hcoeff_top
  · exact Polynomial.le_natTrailingDegree hP1c_ne hzero_lt

/-! ## Main Theorems: Bickel–Hong Conjecture 1.4 (`t ∈ (0, 1)` and `t = 0`) -/

theorem contact_order_pos (hm : 1 ≤ m)
    (hreach : G.Reachable ⟨0, by omega⟩ (Fin.last m))
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    wronskianPos G hm t ≠ 0 ∧
      (wronskianPos G hm t).natTrailingDegree = 2 * G.dist ⟨0, by omega⟩ (Fin.last m) + 2 ∧
      (a1Pos G t).coeff 0 = 0 ∧ (b1Pos G hm t).coeff 0 = 0 ∧ (a2Pos G t).coeff 0 ≠ 0 := by
  obtain ⟨hP_ne, hP_deg⟩ := P1c_natTrailingDegree G hm hreach
  have hd_ne : delta G ≠ 0 := delta_ne_zero G
  have hd_deg : (delta G).natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero (by rw [delta_coeff_zero]; norm_num))
  have hC_ne : Polynomial.C (1 - t) ≠ (0 : Polynomial ℝ) :=
    Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr ht1.symm)
  have hX4_ne : (Polynomial.X : Polynomial ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 Polynomial.X_ne_zero
  have hd2_ne : (delta G) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
  have hP2_ne : (P1c G hm) ^ 2 ≠ 0 := pow_ne_zero 2 hP_ne
  have hW_ne : wronskianPos G hm t ≠ 0 := by
    rw [wronskianPos_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC_ne hX4_ne) hd2_ne) hP2_ne
  have hne_vert : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
  have hℓ_pos : 1 ≤ G.dist ⟨0, by omega⟩ (Fin.last m) :=
    SimpleGraph.Reachable.pos_dist_of_ne hreach hne_vert
  have hdeg : (wronskianPos G hm t).natTrailingDegree = 2 * G.dist ⟨0, by omega⟩ (Fin.last m) + 2 := by
    rw [wronskianPos_eq,
      Polynomial.natTrailingDegree_mul (mul_ne_zero (mul_ne_zero hC_ne hX4_ne) hd2_ne) hP2_ne,
      Polynomial.natTrailingDegree_mul (mul_ne_zero hC_ne hX4_ne) hd2_ne,
      Polynomial.natTrailingDegree_mul hC_ne hX4_ne,
      Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X_pow,
      sq (delta G), Polynomial.natTrailingDegree_mul hd_ne hd_ne,
      sq (P1c G hm), Polynomial.natTrailingDegree_mul hP_ne hP_ne,
      hd_deg, hP_deg]
    omega
  obtain ⟨ha1, hb1, ha2⟩ := remark_hypotheses_pos G hm t
  exact ⟨hW_ne, hdeg, ha1, hb1, by rw [ha2]; exact ht0⟩

theorem contact_order_zero (hm : 1 ≤ m)
    (hreach : G.Reachable ⟨0, by omega⟩ (Fin.last m)) :
    wronskianZero G hm ≠ 0 ∧
      (wronskianZero G hm).natTrailingDegree = 2 * G.dist ⟨0, by omega⟩ (Fin.last m) ∧
      (a2Zero G).coeff 0 ≠ 0 := by
  obtain ⟨hP_ne, hP_deg⟩ := P1c_natTrailingDegree G hm hreach
  have hd_ne : delta G ≠ 0 := delta_ne_zero G
  have hd_deg : (delta G).natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero (by rw [delta_coeff_zero]; norm_num))
  have hX2_ne : (Polynomial.X : Polynomial ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hd2_ne : (delta G) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
  have hP2_ne : (P1c G hm) ^ 2 ≠ 0 := pow_ne_zero 2 hP_ne
  have hW_ne : wronskianZero G hm ≠ 0 := by
    rw [wronskianZero_eq]
    exact mul_ne_zero (mul_ne_zero hX2_ne hd2_ne) hP2_ne
  have hne_vert : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
  have hℓ_pos : 1 ≤ G.dist ⟨0, by omega⟩ (Fin.last m) :=
    SimpleGraph.Reachable.pos_dist_of_ne hreach hne_vert
  have hdeg : (wronskianZero G hm).natTrailingDegree = 2 * G.dist ⟨0, by omega⟩ (Fin.last m) := by
    rw [wronskianZero_eq,
      Polynomial.natTrailingDegree_mul (mul_ne_zero hX2_ne hd2_ne) hP2_ne,
      Polynomial.natTrailingDegree_mul hX2_ne hd2_ne,
      Polynomial.natTrailingDegree_X_pow,
      sq (delta G), Polynomial.natTrailingDegree_mul hd_ne hd_ne,
      sq (P1c G hm), Polynomial.natTrailingDegree_mul hP_ne hP_ne,
      hd_deg, hP_deg]
    omega
  exact ⟨hW_ne, hdeg, by rw [remark_hypotheses_zero]; norm_num⟩

end GraphSetup

end BickelHongContactOrder
