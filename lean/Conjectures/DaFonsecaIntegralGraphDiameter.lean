import Mathlib

/-!
# An integral graph of diameter `D` with fewer than `D(D+3)/4` vertices

C. M. da Fonseca and P. Saraiva, *On a lower bound for the number of vertices of an integral graph
with a given diameter*, Discrete Math. Lett. 16 (2025) 116–120, ask (Problem 2.1) whether there is
an integral graph of diameter `D` with fewer than `D(D+3)/4` vertices.

We answer yes with the block chain
`G₄ = P₉[K₂, S₂, K₂, S₃, K₂, S₃, K₂, S₂, K₂]` (20 vertices, diameter 8, `4·20 < 8·11`).
The general family and the second example `G₆` (42 vertices, diameter 12) are treated in
`results/da-fonseca-integral-graph-diameter/PROOF.md`.
A vertex `v` lies in block `blk v`; even blocks are copies of `K₂`, odd blocks are independent
sets, and consecutive blocks are completely joined.

* `diam` is the maximum of `SimpleGraph.dist` over all pairs.
* `IsIntegralGraph G` says the characteristic polynomial of the integer adjacency matrix splits into
  integer linear factors; `eigenvalue_int_of_isIntegralGraph` and `eigenvector_int_of_isIntegralGraph`
  show that every complex root of the characteristic polynomial, and every complex eigenvalue, of
  the adjacency matrix is an integer.
* Integrality is certified by an integer matrix `P` whose columns are eigenvectors
  (`A * P = P * diagonal lam`) and which satisfies `Pᵀ * P = diagonal d` with all `d i ≠ 0`.
  Both identities are checked entrywise by `decide +kernel`, using the structurally recursive
  `sumFin` because `Finset.univ` on `Fin n` does not reduce well in the kernel.
-/

namespace DaFonsecaIntegralGraphDiameter

open Matrix Polynomial SimpleGraph Finset

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diameter of a finite graph: the largest distance between two vertices. -/
noncomputable def diam (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun p : V × V => G.dist p.1 p.2)

/-- Integer adjacency matrix; the decidability instance is irrelevant (see `adjZ_eq`). -/
noncomputable def adjZ (G : SimpleGraph V) : Matrix V V ℤ := by
  classical exact G.adjMatrix ℤ

omit [Fintype V] [DecidableEq V] in
theorem adjZ_eq (G : SimpleGraph V) [DecidableRel G.Adj] : adjZ G = G.adjMatrix ℤ := by
  unfold adjZ
  congr!

/-- `G` is integral: the characteristic polynomial of its adjacency matrix is a product of
integer linear factors. -/
def IsIntegralGraph (G : SimpleGraph V) : Prop :=
  ∃ lam : V → ℤ, (adjZ G).charpoly = ∏ i : V, (X - C (lam i))

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_complex_eq_map (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℂ = (adjZ G).map (Int.castRingHom ℂ) := by
  ext i j
  rw [adjZ_eq, map_apply, adjMatrix_apply, adjMatrix_apply]
  split_ifs <;> simp

/-- Every complex root of the characteristic polynomial of an integral graph is an integer. -/
theorem eigenvalue_int_of_isIntegralGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsIntegralGraph G) {μ : ℂ} (hμ : (G.adjMatrix ℂ).charpoly.IsRoot μ) :
    ∃ z : ℤ, μ = z := by
  obtain ⟨lam, hl⟩ := hG
  rw [adjMatrix_complex_eq_map, charpoly_map, hl, Polynomial.map_prod] at hμ
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, IsRoot.def, eval_prod,
    eval_sub, eval_X, eval_C, prod_eq_zero_iff, mem_univ, true_and, sub_eq_zero] at hμ
  obtain ⟨i, hi⟩ := hμ
  exact ⟨lam i, by simpa using hi⟩

/-- Every complex eigenvalue of the adjacency matrix of an integral graph is an integer. -/
theorem eigenvector_int_of_isIntegralGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsIntegralGraph G) {μ : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (h : G.adjMatrix ℂ *ᵥ v = μ • v) : ∃ z : ℤ, μ = z := by
  refine eigenvalue_int_of_isIntegralGraph G hG ?_
  have hz : (scalar V μ - G.adjMatrix ℂ) *ᵥ v = 0 := by
    rw [sub_mulVec, h]
    ext i
    simp [scalar_apply]
  rw [IsRoot.def, eval_charpoly]
  exact exists_mulVec_eq_zero_iff.mp ⟨v, hv, hz⟩

/-- Similarity certificate: if `A * P = P * diagonal lam` and `Q * P = diagonal d` with every
`d i ≠ 0`, then `charpoly A = ∏ (X - lam i)`. The argument runs over `ℚ`. -/
theorem charpoly_eq_of_cert (A P Q : Matrix V V ℤ) (lam d : V → ℤ) (hd : ∀ i, d i ≠ 0)
    (hQP : Q * P = diagonal d) (hAP : A * P = P * diagonal lam) :
    A.charpoly = ∏ i, (X - C (lam i)) := by
  have hd' : ∀ i, (d i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hd i)
  obtain ⟨Q', hQ'⟩ : ∃ M : Matrix V V ℚ,
      M = diagonal (fun i => ((d i : ℚ))⁻¹) * Q.map (Int.castRingHom ℚ) := ⟨_, rfl⟩
  have h1 : Q' * P.map (Int.castRingHom ℚ) = 1 := by
    rw [hQ', Matrix.mul_assoc, ← Matrix.map_mul, hQP, diagonal_map (map_zero _),
      diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [one_apply, h, hd']
  have h2 : P.map (Int.castRingHom ℚ) * Q' = 1 := mul_eq_one_comm.mp h1
  have hΛ : Q' * A.map (Int.castRingHom ℚ) * P.map (Int.castRingHom ℚ) =
      diagonal (fun i => Int.castRingHom ℚ (lam i)) := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, hAP, Matrix.map_mul, ← Matrix.mul_assoc, h1,
      Matrix.one_mul, diagonal_map (map_zero _)]
  have hc : (A.map (Int.castRingHom ℚ)).charpoly =
      (diagonal fun i => Int.castRingHom ℚ (lam i)).charpoly := by
    rw [← hΛ, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [charpoly_diagonal, charpoly_map] at hc
  apply map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [hc, Polynomial.map_prod]
  simp

/-- Sum over `Fin n` by structural recursion (reduces in the kernel). -/
def sumFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

theorem sumFin_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFin n f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq n, Fin.sum_univ_succ]

theorem mul_eq_of_sumFin {n : ℕ} (M N R : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, sumFin n (fun k => M i k * N k j) = R i j) : M * N = R :=
  Matrix.ext fun i j => by rw [mul_apply, ← sumFin_eq]; exact h i j

/-- The list `[0, 1, …, n-1]`, by structural recursion. -/
def allFin : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (allFin n).map Fin.succ

/-- Vertices of `all` within `k` steps of `u`, computed by breadth-first expansion. -/
def ballL (G : SimpleGraph V) [DecidableRel G.Adj] (all : List V) : ℕ → V → List V
  | 0, u => [u]
  | k + 1, u => all.filter fun v => (ballL G all k u).any fun w => decide (w = v ∨ G.Adj w v)

omit [Fintype V] in
theorem exists_walk_of_mem_ballL (G : SimpleGraph V) [DecidableRel G.Adj] (all : List V)
    {k : ℕ} {u v : V} (h : v ∈ ballL G all k u) : ∃ p : G.Walk u v, p.length ≤ k := by
  induction k generalizing v with
  | zero =>
    simp only [ballL, List.mem_singleton] at h
    subst h
    exact ⟨Walk.nil, le_rfl⟩
  | succ k ih =>
    simp only [ballL, List.mem_filter, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, w, hw, hvw⟩ := h
    obtain ⟨p, hp⟩ := ih hw
    rcases hvw with rfl | hadj
    · exact ⟨p, by omega⟩
    · exact ⟨p.concat hadj, by rw [Walk.length_concat]; omega⟩

end General

section BlockChain

variable {n : ℕ} (blk : Fin n → ℕ)

/-- Adjacency in the block chain: distinct vertices in the same even block (a `K₂`), or in
consecutive blocks. -/
abbrev blockAdj (u v : Fin n) : Prop :=
  u ≠ v ∧ (blk u = blk v ∧ blk u % 2 = 0 ∨ blk u + 1 = blk v ∨ blk v + 1 = blk u)

/-- The generalized composition of the path on the blocks. -/
def blockGraph : SimpleGraph (Fin n) where
  Adj := blockAdj blk
  symm := ⟨fun u v (h : blockAdj blk u v) => by
    obtain ⟨h1, h2⟩ := h
    exact ⟨Ne.symm h1, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (blockGraph blk).Adj := fun u v =>
  inferInstanceAs (Decidable (blockAdj blk u v))

/-- The block index is 1-Lipschitz along walks. -/
theorem blk_le_of_walk {u v : Fin n} (p : (blockGraph blk).Walk u v) :
    blk v ≤ blk u + p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have : blk y ≤ blk x + 1 := by
      rcases h.2 with h' | h' | h' <;> omega
    rw [Walk.length_cons]
    omega

/-- A block chain with a centre `c` reaching every vertex in `k` steps and two vertices in
blocks `0` and `2k` is connected with diameter `2k`. -/
theorem connected_and_diam (c a b : Fin n) (k : ℕ) (hball : ∀ v, v ∈ ballL (blockGraph blk) (allFin n) k c)
    (ha : blk a = 0) (hb : blk b = 2 * k) :
    (blockGraph blk).Connected ∧ diam (blockGraph blk) = 2 * k := by
  have hw : ∀ v, ∃ p : (blockGraph blk).Walk c v, p.length ≤ k := fun v =>
    exists_walk_of_mem_ballL _ _ (hball v)
  have hconn : (blockGraph blk).Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨c, fun v => (hw v).elim fun p _ => p.reachable⟩
  have hd : ∀ v, (blockGraph blk).dist c v ≤ k := fun v =>
    (hw v).elim fun p hp => (dist_le p).trans hp
  refine ⟨hconn, le_antisymm ?_ ?_⟩
  · refine Finset.sup_le fun p _ => ?_
    show (blockGraph blk).dist p.1 p.2 ≤ 2 * k
    have h1 := hconn.dist_triangle (u := p.1) (v := c) (w := p.2)
    rw [SimpleGraph.dist_comm (u := p.1) (v := c)] at h1
    have := hd p.1
    have := hd p.2
    omega
  · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist a b
    have := blk_le_of_walk blk q
    have : (blockGraph blk).dist a b ≤ diam (blockGraph blk) :=
      Finset.le_sup (f := fun p : Fin n × Fin n => (blockGraph blk).dist p.1 p.2) (mem_univ (a, b))
    omega

end BlockChain


section G4

/-- Block index of `G4`. -/
def blk4 : Fin 20 → ℕ := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 7, 8, 8]

/-- `G4`: 20 vertices, diameter 8. -/
def G4 : SimpleGraph (Fin 20) := blockGraph blk4

instance : DecidableRel G4.Adj := inferInstanceAs (DecidableRel (blockGraph blk4).Adj)

theorem G4_ball : ∀ v, v ∈ ballL G4 (allFin 20) 4 9 := by decide +kernel

theorem G4_connected_diam : G4.Connected ∧ diam G4 = 8 :=
  connected_and_diam blk4 9 0 19 4 G4_ball rfl rfl

theorem G4_connected : G4.Connected := G4_connected_diam.1

theorem G4_diam : diam G4 = 8 := G4_connected_diam.2

/-- Eigenvalues of `G4`, one per column of `P4`. -/
def lam4 : Fin 20 → ℤ := ![5, 4, 3, 2, 1, -1, -2, -3, -4, -1, 0, -1, 0, 0, -1, 0, 0, -1, 0, -1]

/-- Squared norms of the columns of `P4`. -/
def d4 : Fin 20 → ℤ := ![252, 140, 420, 30, 10, 60, 70, 420, 1260, 2, 2, 2, 2, 6, 2, 2, 6, 2, 2, 2]

/-- Pairwise orthogonal integer eigenvectors of `G4` (as columns). -/
def P4 : Matrix (Fin 20) (Fin 20) ℤ :=
  !![1, -2, 6, -2, 1, -2, 2, -3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -2, 6, -2, 1, -2, 2, -3, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, -3, 6, -1, 0, 2, -3, 6, -5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, -3, 6, -1, 0, 2, -3, 6, -5, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4, -4, 3, 1, -1, 1, 1, -6, 8, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    4, -4, 3, 1, -1, 1, 1, -6, 8, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    4, -2, -2, 1, 0, -2, 1, 4, -10, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
    4, -2, -2, 1, 0, -2, 1, 4, -10, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    4, -2, -2, 1, 0, -2, 1, 4, -10, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0;
    6, 0, -6, 0, 1, 0, -2, 0, 12, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    6, 0, -6, 0, 1, 0, -2, 0, 12, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    4, 2, -2, -1, 0, 2, 1, -4, -10, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0;
    4, 2, -2, -1, 0, 2, 1, -4, -10, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0;
    4, 2, -2, -1, 0, 2, 1, -4, -10, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0;
    4, 4, 3, -1, -1, -1, 1, 6, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    4, 4, 3, -1, -1, -1, 1, 6, 8, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    2, 3, 6, 1, 0, -2, -3, -6, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    2, 3, 6, 1, 0, -2, -3, -6, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    1, 2, 6, 2, 1, 2, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 2, 6, 2, 1, 2, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

theorem G4_eigen :
    ∀ i j, sumFin 20 (fun k => G4.adjMatrix ℤ i k * P4 k j) = P4 i j * lam4 j := by
  decide +kernel

theorem G4_orthogonal :
    ∀ i j, sumFin 20 (fun k => P4 k i * P4 k j) = if i = j then d4 i else 0 := by
  decide +kernel

theorem G4_d_ne_zero : ∀ i, d4 i ≠ 0 := by decide

theorem G4_charpoly : (G4.adjMatrix ℤ).charpoly = ∏ i, (X - C (lam4 i)) :=
  charpoly_eq_of_cert _ P4 P4ᵀ lam4 d4 G4_d_ne_zero
    (mul_eq_of_sumFin _ _ _ fun i j => by rw [diagonal_apply]; exact G4_orthogonal i j)
    (mul_eq_of_sumFin _ _ _ fun i j => by rw [mul_diagonal]; exact G4_eigen i j)

theorem G4_isIntegral : IsIntegralGraph G4 := ⟨lam4, by rw [adjZ_eq]; exact G4_charpoly⟩

theorem G4_below_bound : 4 * 20 < 8 * (8 + 3) := by norm_num

end G4

/-- **Problem 2.1 of da Fonseca–Saraiva (DML 16 (2025) 116–120), answered affirmatively**: there is a
connected integral graph of diameter `D` with fewer than `D(D+3)/4` vertices (`G₄`: `n = 20`,
`D = 8`). -/
theorem da_fonseca_saraiva_problem_2_1 :
    ∃ (n D : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ diam G = D ∧ IsIntegralGraph G ∧ 4 * n < D * (D + 3) :=
  ⟨20, 8, G4, G4_connected, G4_diam, G4_isIntegral, G4_below_bound⟩

end DaFonsecaIntegralGraphDiameter
