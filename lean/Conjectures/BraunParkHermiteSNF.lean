import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Braun–Park Conjecture 4.11 (Unit Elementary Divisors of Graphical Hermite Simplices)

We prove Conjecture 4.11 of B. Braun and A. Park (*Smith normal forms of graphical Hermite
simplices*, *Electronic Journal of Linear Algebra* **42** (2026), 654–667,
doi:10.13001/ela.2026.10075; arXiv:2511.03822v2).

For an increasing DAG `G` on `Fin n` (every edge `(i, j)` satisfies `i < j`), an integer
`m ≥ 1`, and a prime `p`, let `A_{m, G} = m I_n + ∑_{(i,j) ∈ G} E_{i,j} ∈ ℤ^{n × n}` and
let `B_p(G) = ∑_{(i,j) ∈ G} E_{i,j} ∈ (ZMod p)^{n × n}` have rank `r` over `ZMod p`.

## Main results
- `coprime_divisor_count_eq_rank`: for any `m` with `p ∣ m`, any DAG `G`, and any Smith
  normal form `S * A_{m, G} * T = diagonal α`, the number of elementary divisors `α i`
  not divisible by `p` equals `r = (adjModP G p).rank`.
- `braun_park_prime_power`: for any prime power `p ^ e` (`e ≥ 1`) and any increasing DAG `G`,
  `r < n` (when `1 ≤ n`), `α i = 1` for all `i < r`, and `p ∣ α i` (hence `1 < α i`) for all
  `r ≤ i`.
- `braun_park_conjecture_4_11`: specialization to `m = p` prime, proving Conjecture 4.11
  (including `α ⟨r - 1, _⟩ = 1` whenever `1 ≤ r` and `1 < α ⟨r, _⟩` for all `1 ≤ n`).
-/

namespace BraunParkHermiteSNF

open Matrix Finset

/-- A simple directed graph on `Fin n` given by its edge relation `E`. -/
def IsIncreasingDAG {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, E i j → i < j

/-- The constant-diagonal directed graphical simplex matrix `A_{m, G} ∈ ℤ^{n × n}`. -/
def simplexMatrix {n : ℕ} (m : ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then (m : ℤ) else if E i j then 1 else 0

/-- The directed adjacency matrix `B_p(G) ∈ (ZMod p)^{n × n}` modulo `p`. -/
def adjModP {n : ℕ} (p : ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => if E i j then 1 else 0

/-- A Smith normal form witness for an integer matrix `A : Matrix (Fin n) (Fin n) ℤ`:
    unimodular `S, T` (`IsUnit S.det`, `IsUnit T.det`) and positive integers
    `α 0 ∣ α 1 ∣ ⋯ ∣ α (n - 1)` with `S * A * T = diagonal (fun i => (α i : ℤ))`. -/
structure IsSNF {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (α : Fin n → ℕ) : Prop where
  pos : ∀ i : Fin n, 0 < α i
  dvd_chain : ∀ i j : Fin n, i ≤ j → α i ∣ α j
  exists_unimodular :
    ∃ S T : Matrix (Fin n) (Fin n) ℤ,
      IsUnit S.det ∧ IsUnit T.det ∧
      S * A * T = Matrix.diagonal (fun i => (α i : ℤ))

private lemma map_simplexMatrix_eq_adjModP {n m p : ℕ} (hp : p ∣ m)
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hloopless : ∀ i, ¬ E i i) :
    (Int.castRingHom (ZMod p)).mapMatrix (simplexMatrix m E) = adjModP p E := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, simplexMatrix, adjModP, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hp
    simp [hloopless i, hm0]
  · simp only [if_neg hij]
    split_ifs <;> simp

private lemma rank_diagonal_zmod {n p : ℕ} [Fact p.Prime] (α : Fin n → ℕ) :
    (Matrix.diagonal (fun i : Fin n => ((α i : ℤ) : ZMod p))).rank =
      (univ.filter fun i : Fin n => ¬ p ∣ α i).card := by
  rw [Matrix.rank_diagonal]
  rw [Fintype.card_subtype]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

/-- **General modular rank theorem:** for any `m` divisible by a prime `p` and any loopless
    directed graph `G`, the number of elementary divisors of `A_{m, G}` not divisible by `p`
    equals the `(ZMod p)`-rank of `B_p(G)`. -/
theorem coprime_divisor_count_eq_rank {n m p : ℕ} [Fact p.Prime] (hp : p ∣ m)
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hloopless : ∀ i, ¬ E i i)
    {α : Fin n → ℕ} (hsnf : IsSNF (simplexMatrix m E) α) :
    (univ.filter fun i : Fin n => ¬ p ∣ α i).card = (adjModP p E).rank := by
  obtain ⟨S, T, hS, hT, hSAT⟩ := hsnf.exists_unimodular
  let π := Int.castRingHom (ZMod p)
  have hSATp : π.mapMatrix S * adjModP p E * π.mapMatrix T =
      Matrix.diagonal (fun i : Fin n => ((α i : ℤ) : ZMod p)) := by
    have h1 := congrArg π.mapMatrix hSAT
    rw [map_mul, map_mul, map_simplexMatrix_eq_adjModP hp hloopless] at h1
    refine h1.trans ?_
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.diagonal_apply]
  have hS_unit : IsUnit (π.mapMatrix S).det := by
    rw [← RingHom.map_det]
    exact hS.map π
  have hT_unit : IsUnit (π.mapMatrix T).det := by
    rw [← RingHom.map_det]
    exact hT.map π
  have hrank : (Matrix.diagonal (fun i : Fin n => ((α i : ℤ) : ZMod p))).rank =
      (adjModP p E).rank := by
    rw [← hSATp]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hT_unit]
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hS_unit]
  rw [← rank_diagonal_zmod (p := p) α, hrank]

/-- Prefix characterization of `p`-indivisible elementary divisors for any `m` divisible by `p`. -/
theorem coprime_prefix_characterization {n m p : ℕ} [Fact p.Prime] (hp : p ∣ m)
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hloopless : ∀ i, ¬ E i i)
    {α : Fin n → ℕ} (hsnf : IsSNF (simplexMatrix m E) α) :
    (∀ i : Fin n, i.val < (adjModP p E).rank → ¬ p ∣ α i) ∧
    (∀ i : Fin n, (adjModP p E).rank ≤ i.val → p ∣ α i) := by
  set r := (adjModP p E).rank
  have hcard : (univ.filter fun i : Fin n => ¬ p ∣ α i).card = r :=
    coprime_divisor_count_eq_rank hp hloopless hsnf
  -- Show the filter equals `{i : Fin n | i.val < r}`.
  have hdown : ∀ i j : Fin n, i ≤ j → ¬ p ∣ α j → ¬ p ∣ α i :=
    fun i j hij hj hi => hj (dvd_trans hi (hsnf.dvd_chain i j hij))
  have hlt_eq : (univ.filter fun i : Fin n => ¬ p ∣ α i) =
      (univ.filter fun i : Fin n => i.val < r) := by
    have hsub_or_sup : ∀ k : Fin n,
        (∀ i : Fin n, i.val < k.val → ¬ p ∣ α i) → p ∣ α k →
        (univ.filter fun i : Fin n => ¬ p ∣ α i) =
          (univ.filter fun i : Fin n => i.val < k.val) := by
      intro k hlt hk
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        by_contra hge
        have hki : k ≤ i := Fin.le_def.mpr (by omega)
        exact hi (dvd_trans hk (hsnf.dvd_chain k i hki))
      · exact hlt i
    by_cases hall : ∀ i : Fin n, ¬ p ∣ α i
    · have hfilt : (univ.filter fun i : Fin n => ¬ p ∣ α i) = univ := by
        ext i; simp [hall i]
      have hr : r = n := by
        rw [← hcard, hfilt, card_univ, Fintype.card_fin]
      ext i; simp [hall i, hr]
    · push Not at hall
      let S := univ.filter fun i : Fin n => p ∣ α i
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      let k := S.min' hSne
      have hk_mem : k ∈ S := min'_mem S hSne
      have hk_dvd : p ∣ α k := (mem_filter.mp hk_mem).2
      have hlt_ndvd : ∀ i : Fin n, i.val < k.val → ¬ p ∣ α i := by
        intro i hilt hi
        have hle := min'_le S i (mem_filter.mpr ⟨mem_univ i, hi⟩)
        have : k.val ≤ i.val := hle
        omega
      have heq_k := hsub_or_sup k hlt_ndvd hk_dvd
      have hcard_k : (univ.filter fun i : Fin n => i.val < k.val).card = k.val := by
        have hbij : (univ.filter fun i : Fin n => i.val < k.val).image Fin.val =
            Finset.range k.val := by
          ext x
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx; exact ⟨⟨x, lt_trans hx k.isLt⟩, hx, rfl⟩
        rw [← card_image_of_injective _ Fin.val_injective, hbij, card_range]
      have hkr : k.val = r := by rw [← hcard, heq_k, hcard_k]
      rwa [← hkr]
  constructor
  · intro i hi
    have hmem : i ∈ univ.filter (fun j : Fin n => j.val < r) := by simp [hi]
    rw [← hlt_eq] at hmem
    exact (mem_filter.mp hmem).2
  · intro i hi
    by_contra hndvd
    have hmem : i ∈ univ.filter (fun j : Fin n => ¬ p ∣ α j) := by simp [hndvd]
    rw [hlt_eq] at hmem
    have : i.val < r := (mem_filter.mp hmem).2
    omega

private lemma det_simplexMatrix_of_increasing {n m : ℕ}
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hinc : IsIncreasingDAG E) :
    (simplexMatrix m E).det = (m : ℤ) ^ n := by
  have htri : (simplexMatrix m E).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ E i j := fun h => not_lt_of_gt hij (hinc i j h)
    simp [simplexMatrix, hne, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin n, simplexMatrix m E i i = (m : ℤ) := fun i => by simp [simplexMatrix]
  simp [hdiag]

private lemma rank_adjModP_lt_n {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hinc : IsIncreasingDAG E) :
    (adjModP p E).rank < n := by
  -- The last row `Fin.last (n - 1)` of `adjModP p E` is identically zero.
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast_zero : ∀ j : Fin n, adjModP p E lastIdx j = 0 := by
    intro j
    have hnot : ¬ E lastIdx j := by
      intro h
      have hlt : lastIdx.val < j.val := hinc lastIdx j h
      dsimp [lastIdx] at hlt
      omega
    simp only [adjModP, Matrix.of_apply, if_neg hnot]
  -- Every column of `adjModP p E` is supported on `univ.erase lastIdx` of size `n - 1`.
  have hle : (adjModP p E).rank ≤ (univ.erase lastIdx).card := by
    have h := Matrix.rank_le_card_of_support_subset (adjModP p E) (s := univ.erase lastIdx)
      (by
        intro i hi
        simp only [Finset.mem_coe, mem_erase, mem_univ, and_true]
        intro heq
        subst heq
        exact hi (funext hlast_zero))
    exact h
  rw [card_erase_of_mem (mem_univ lastIdx), card_univ, Fintype.card_fin] at hle
  omega

/-- **Prime-power theorem:** for every increasing DAG `G` on `Fin n` (`n ≥ 1`), prime `p`,
    and `e ≥ 1`, the elementary divisors of `A_{p^e, G}` satisfy `α i = 1` for `i < r`
    and `p ∣ α i` (hence `1 < α i`) for `r ≤ i`, where `r = (adjModP p E).rank < n`. -/
theorem braun_park_prime_power {n p e : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (he : 1 ≤ e)
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hinc : IsIncreasingDAG E)
    {α : Fin n → ℕ} (hsnf : IsSNF (simplexMatrix (p ^ e) E) α) :
    (adjModP p E).rank < n ∧
    (∀ i : Fin n, i.val < (adjModP p E).rank → α i = 1) ∧
    (∀ i : Fin n, (adjModP p E).rank ≤ i.val → p ∣ α i ∧ 1 < α i) := by
  have hp_prime : p.Prime := Fact.out
  have hp_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hloopless : ∀ i : Fin n, ¬ E i i := fun i h => lt_irrefl i (hinc i i h)
  have hpref := coprime_prefix_characterization (p := p) hp_dvd hloopless hsnf
  -- Every `α i` divides `p ^ (e * n)`, so `¬ p ∣ α i → α i = 1`.
  have hdvd_pow : ∀ i : Fin n, α i ∣ p ^ (e * n) := by
    obtain ⟨S, T, hS, hT, hSAT⟩ := hsnf.exists_unimodular
    have hdet := congrArg Matrix.det hSAT
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      det_simplexMatrix_of_increasing hinc] at hdet
    have habs : (∏ j : Fin n, α j : ℕ) = (p ^ e) ^ n := by
      have hS1 : S.det = 1 ∨ S.det = -1 := Int.isUnit_iff.mp hS
      have hT1 : T.det = 1 ∨ T.det = -1 := Int.isUnit_iff.mp hT
      have hprod_nn : (0 : ℤ) ≤ ∏ j : Fin n, (α j : ℤ) :=
        Finset.prod_nonneg fun j _ => Nat.cast_nonneg (α j)
      have hpe_nn : (0 : ℤ) ≤ ((p ^ e : ℕ) : ℤ) ^ n := by positivity
      have hcast : ((∏ j : Fin n, α j : ℕ) : ℤ) = ((p ^ e) ^ n : ℕ) := by
        push_cast at hdet ⊢
        rcases hS1 with hS1 | hS1 <;> rcases hT1 with hT1 | hT1
        · rw [hS1, hT1] at hdet; linarith
        · rw [hS1, hT1] at hdet
          have hpos : (0 : ℤ) < ((p : ℤ) ^ e) ^ n :=
            pow_pos (pow_pos (Nat.cast_pos.mpr hp_prime.pos) e) n
          linarith
        · rw [hS1, hT1] at hdet
          have hpos : (0 : ℤ) < ((p : ℤ) ^ e) ^ n :=
            pow_pos (pow_pos (Nat.cast_pos.mpr hp_prime.pos) e) n
          linarith
        · rw [hS1, hT1] at hdet; linarith
      exact_mod_cast hcast
    intro i
    have hi_dvd : α i ∣ ∏ j : Fin n, α j := Finset.dvd_prod_of_mem _ (mem_univ i)
    rw [habs, ← pow_mul] at hi_dvd
    exact hi_dvd
  refine ⟨rank_adjModP_lt_n hn hinc, ?_, ?_⟩
  · intro i hi
    have hndvd : ¬ p ∣ α i := hpref.1 i hi
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp_prime).mp (hdvd_pow i)
    cases k with
    | zero => simpa using hk
    | succ k' =>
      exfalso
      apply hndvd
      rw [hk]
      exact dvd_pow_self p (Nat.succ_ne_zero k')
  · intro i hi
    have hdvd : p ∣ α i := hpref.2 i hi
    have hle : p ≤ α i := Nat.le_of_dvd (hsnf.pos i) hdvd
    exact ⟨hdvd, lt_of_lt_of_le hp_prime.one_lt hle⟩

/-- **Braun–Park Conjecture 4.11**: for every increasing DAG `G` on `Fin n` (`n ≥ 1`) and every
    prime `p`, letting `r = (adjModP p E).rank`, we have `r < n`, every elementary divisor
    at index `< r` equals `1` (in particular `α ⟨r - 1, _⟩ = 1` whenever `1 ≤ r`), and every
    elementary divisor at index `≥ r` is divisible by `p` and strictly greater than `1`
    (in particular `1 < α ⟨r, _⟩`). -/
theorem braun_park_conjecture_4_11 {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {E : Fin n → Fin n → Prop} [DecidableRel E] (hinc : IsIncreasingDAG E)
    {α : Fin n → ℕ} (hsnf : IsSNF (simplexMatrix p E) α) :
    let r := (adjModP p E).rank
    ∃ hr : r < n,
      (∀ hr_pos : 1 ≤ r, α ⟨r - 1, by omega⟩ = 1) ∧
      1 < α ⟨r, hr⟩ ∧
      (∀ i : Fin n, i.val < r → α i = 1) ∧
      (∀ i : Fin n, r ≤ i.val → p ∣ α i ∧ 1 < α i) := by
  dsimp only
  set r := (adjModP p E).rank
  have hsnf1 : IsSNF (simplexMatrix (p ^ 1) E) α := by simpa only [pow_one] using hsnf
  obtain ⟨hr, hunit, hgt⟩ := braun_park_prime_power hn (e := 1) le_rfl hinc hsnf1
  refine ⟨hr, fun hr_pos => hunit ⟨r - 1, by omega⟩ (by dsimp; omega),
    (hgt ⟨r, hr⟩ le_rfl).2, hunit, hgt⟩

end BraunParkHermiteSNF
