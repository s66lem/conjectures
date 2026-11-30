import Mathlib

/-!
# Sum-equals-product blocks over `ZMod n`: the square-free case `c = -1`

A. Bialostocki and V. Oles, *On generalizing the van der Waerden theorem to some symmetric
functions*, INTEGERS 26 (2026) #A25 (arXiv:2502.07921v2), study the family
`F_c = {(b_1, …, b_l) ↦ Σ b_i + c · Π b_i : l = 2, 3, …}` over `ℤ/nℤ`. `F_c` is *m-vanishing* if
every infinite sequence over `ℤ/nℤ` contains `m` consecutive blocks of a common length `l > 1` on
each of which the length-`l` member of `F_c` vanishes. The paper classifies `F_{-1}` for every `n`
except square-free `n`.

For `c = -1` a block vanishes iff its sum equals its product. This file settles the square-free case
with at least two prime factors:

* `semiprime_one_vanishing`: for distinct primes `p, q`, `F_{-1}` is 1-vanishing over `ℤ/pqℤ`;
* `semiprime_not_two_vanishing`: it is not 2-vanishing (witness `1, b, 1, b, …` with
  `b ≡ -1 (mod p)`, `b ≡ 0 (mod q)`, see `semiprime_witness`);
* `three_primes_not_one_vanishing`: if `n` has at least three distinct prime factors, `F_{-1}` is
  not 1-vanishing (witness: the period-3 word with residues `(1, 0, -1)`, `(1, -1, 0)`,
  `(1, 1, -2)` modulo three of the primes, see `periodThree_word_no_bad_block`);
* `squarefree_c_neg_one_classification`: the combined statement for square-free `n` with
  `ω(n) ≥ 2`.

Sequences are indexed from `0`; the paper indexes from `1`, which is immaterial.
-/

namespace BialostockiOlesZeroSumProduct

open Finset

section Blocks

variable {R : Type*} [CommRing R]

/-- Sum of the length-`L` block `a i, a (i + 1), …, a (i + L - 1)`. -/
def blockSum (a : ℕ → R) (i L : ℕ) : R := ∑ j ∈ range L, a (i + j)

/-- Product of the length-`L` block `a i, a (i + 1), …, a (i + L - 1)`. -/
def blockProd (a : ℕ → R) (i L : ℕ) : R := ∏ j ∈ range L, a (i + j)

/-- The length-`L` member of `F_c`, `(b_1, …, b_L) ↦ Σ b_j + c · Π b_j`, on the block at `i`. -/
def fC (c : R) (a : ℕ → R) (i L : ℕ) : R := blockSum a i L + c * blockProd a i L

/-- A bad block for `c = -1`: length at least `2` and sum equal to product. -/
def IsBadBlock (a : ℕ → R) (i L : ℕ) : Prop := 2 ≤ L ∧ blockSum a i L = blockProd a i L

end Blocks

/-- The paper's definition (Section 2): `F_c` is `m`-vanishing over `ℤ/nℤ` if every sequence has
`m` consecutive blocks, each of the same length `L > 1`, on which the length-`L` member of `F_c`
vanishes. Block `r` (for `r < m`) starts at `i + r * L`, right after block `r - 1`. -/
def IsMVanishingC (n : ℕ) (c : ZMod n) (m : ℕ) : Prop :=
  ∀ a : ℕ → ZMod n, ∃ i L : ℕ, 2 ≤ L ∧ ∀ r < m, fC c a (i + r * L) L = 0

/-- `F_c` is vanishing if it is `m`-vanishing for every positive integer `m`. -/
def IsVanishingC (n : ℕ) (c : ZMod n) : Prop := ∀ m : ℕ, 1 ≤ m → IsMVanishingC n c m

/-- `m`-vanishing for `c = -1`, phrased with bad blocks. -/
def IsMVanishing (n m : ℕ) : Prop :=
  ∀ a : ℕ → ZMod n, ∃ i L : ℕ, 2 ≤ L ∧ ∀ r < m, IsBadBlock a (i + r * L) L

theorem fC_neg_one_eq_zero_iff {R : Type*} [CommRing R] (a : ℕ → R) (i L : ℕ) :
    fC (-1) a i L = 0 ↔ blockSum a i L = blockProd a i L := by
  rw [fC, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]

theorem isMVanishingC_neg_one_iff (n m : ℕ) : IsMVanishingC n (-1) m ↔ IsMVanishing n m := by
  constructor
  · intro h a
    obtain ⟨i, L, hL, h⟩ := h a
    exact ⟨i, L, hL, fun r hr => ⟨hL, (fC_neg_one_eq_zero_iff a _ L).1 (h r hr)⟩⟩
  · intro h a
    obtain ⟨i, L, hL, h⟩ := h a
    exact ⟨i, L, hL, fun r hr => (fC_neg_one_eq_zero_iff a _ L).2 (h r hr).2⟩

theorem IsMVanishing.mono {n m m' : ℕ} (h : IsMVanishing n m) (hm : m' ≤ m) :
    IsMVanishing n m' := by
  intro a
  obtain ⟨i, L, hL, h⟩ := h a
  exact ⟨i, L, hL, fun r hr => h r (lt_of_lt_of_le hr hm)⟩

section BlockLemmas

variable {R : Type*} [CommRing R]

theorem IsBadBlock.map {S : Type*} [CommRing S] (f : R →+* S) {a : ℕ → R} {i L : ℕ}
    (h : IsBadBlock a i L) : IsBadBlock (fun k => f (a k)) i L :=
  ⟨h.1, by simpa only [blockSum, blockProd, map_sum, map_prod] using congrArg f h.2⟩

theorem blockSum_eq_sub (a : ℕ → R) (i L : ℕ) :
    blockSum a i L = ∑ t ∈ range (i + L), a t - ∑ t ∈ range i, a t := by
  rw [Finset.sum_range_add, blockSum, add_sub_cancel_left]

theorem blockSum_succ (a : ℕ → R) (i L : ℕ) :
    blockSum a i (L + 1) = blockSum a i L + a (i + L) :=
  Finset.sum_range_succ _ _

theorem blockProd_succ (a : ℕ → R) (i L : ℕ) :
    blockProd a i (L + 1) = blockProd a i L * a (i + L) :=
  Finset.prod_range_succ _ _

theorem blockProd_add (a : ℕ → R) (i L M : ℕ) :
    blockProd a i (L + M) = blockProd a i L * blockProd a (i + L) M := by
  unfold blockProd
  rw [Finset.prod_range_add]
  simp only [add_assoc]

theorem blockProd_three (a : ℕ → R) (k : ℕ) :
    blockProd a k 3 = a k * a (k + 1) * a (k + 2) := by
  simp [blockProd, Finset.prod_range_succ]

end BlockLemmas

/-! ### Chinese remainder theorem and divisor reduction -/

section CRT

variable {m n : ℕ}

theorem crt_fst (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) x :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom) _) x

theorem crt_snd (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) x :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom) _) x

theorem castHom_castHom {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) x) =
      ZMod.castHom (hab.trans hbc) (ZMod a) x :=
  RingHom.congr_fun (RingHom.ext_zmod
    ((ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b))) _) x

theorem eq_iff_cast_eq (h : m.Coprime n) {x y : ZMod (m * n)} :
    x = y ↔
      ZMod.castHom (dvd_mul_right m n) (ZMod m) x = ZMod.castHom (dvd_mul_right m n) (ZMod m) y ∧
      ZMod.castHom (dvd_mul_left n m) (ZMod n) x = ZMod.castHom (dvd_mul_left n m) (ZMod n) y := by
  rw [← crt_fst h, ← crt_fst h, ← crt_snd h, ← crt_snd h, ← Prod.ext_iff,
    (ZMod.chineseRemainder h).injective.eq_iff]

theorem exists_cast_eq (h : m.Coprime n) (u : ZMod m) (v : ZMod n) :
    ∃ x : ZMod (m * n), ZMod.castHom (dvd_mul_right m n) (ZMod m) x = u ∧
      ZMod.castHom (dvd_mul_left n m) (ZMod n) x = v := by
  refine ⟨(ZMod.chineseRemainder h).symm (u, v), ?_⟩
  rw [← crt_fst h, ← crt_snd h, RingEquiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

/-- Over `ℤ/mnℤ` with `m, n` coprime, a block is bad iff it is bad modulo `m` and modulo `n`. -/
theorem isBadBlock_iff_cast (h : m.Coprime n) (a : ℕ → ZMod (m * n)) (i L : ℕ) :
    IsBadBlock a i L ↔
      IsBadBlock (fun k => ZMod.castHom (dvd_mul_right m n) (ZMod m) (a k)) i L ∧
      IsBadBlock (fun k => ZMod.castHom (dvd_mul_left n m) (ZMod n) (a k)) i L := by
  simp only [IsBadBlock, blockSum, blockProd]
  rw [eq_iff_cast_eq h, map_sum, map_sum, map_prod, map_prod]
  tauto

end CRT

/-- Divisor reduction: if `d ∣ n` and `F_{-1}` is not `m`-vanishing over `ℤ/dℤ`, then it is not
`m`-vanishing over `ℤ/nℤ`. -/
theorem not_isMVanishing_of_dvd {d n m : ℕ} [NeZero d] (hdn : d ∣ n)
    (h : ¬ IsMVanishing d m) : ¬ IsMVanishing n m := by
  intro hn
  apply h
  intro b
  obtain ⟨i, L, hL, hb⟩ := hn (fun k => ((b k).val : ZMod n))
  refine ⟨i, L, hL, fun r hr => ?_⟩
  have := (hb r hr).map (ZMod.castHom hdn (ZMod d))
  simpa only [map_natCast, ZMod.natCast_zmod_val] using this

/-! ### At least three prime factors: a period-3 word with no bad block -/

section PeriodThree

variable (R : Type*) [CommRing R]

/-- Residues `1, 0, -1` repeated. -/
def wordA (k : ℕ) : R := if k % 3 = 0 then 1 else if k % 3 = 1 then 0 else -1

/-- Residues `1, -1, 0` repeated. -/
def wordB (k : ℕ) : R := if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0

/-- Residues `1, 1, -2` repeated. -/
def wordC (k : ℕ) : R := if k % 3 = 0 then 1 else if k % 3 = 1 then 1 else -2

theorem mod_three (k : ℕ) : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega

theorem sum_wordA (k : ℕ) : ∑ t ∈ range k, wordA R t = if k % 3 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases mod_three k with h | h | h
    · have h' : (k + 1) % 3 = 1 := by omega
      simp [wordA, h, h']
    · have h' : (k + 1) % 3 = 2 := by omega
      simp [wordA, h, h']
    · have h' : (k + 1) % 3 = 0 := by omega
      simp [wordA, h, h']

theorem sum_wordB (k : ℕ) : ∑ t ∈ range k, wordB R t = if k % 3 = 1 then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases mod_three k with h | h | h
    · have h' : (k + 1) % 3 = 1 := by omega
      simp [wordB, h, h']
    · have h' : (k + 1) % 3 = 2 := by omega
      simp [wordB, h, h']
    · have h' : (k + 1) % 3 = 0 := by omega
      simp [wordB, h, h']

theorem sum_wordC (k : ℕ) :
    ∑ t ∈ range k, wordC R t = if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases mod_three k with h | h | h
    · have h' : (k + 1) % 3 = 1 := by omega
      simp [wordC, h, h']
    · have h' : (k + 1) % 3 = 2 := by omega
      simp [wordC, h, h', one_add_one_eq_two]
    · have h' : (k + 1) % 3 = 0 := by omega
      simp [wordC, h, h']

theorem wordC_three (k : ℕ) : wordC R k * wordC R (k + 1) * wordC R (k + 2) = -2 := by
  rcases mod_three k with h | h | h
  · have h1 : (k + 1) % 3 = 1 := by omega
    have h2 : (k + 2) % 3 = 2 := by omega
    simp [wordC, h, h1, h2]
  · have h1 : (k + 1) % 3 = 2 := by omega
    have h2 : (k + 2) % 3 = 0 := by omega
    simp [wordC, h, h1, h2]
  · have h1 : (k + 1) % 3 = 0 := by omega
    have h2 : (k + 2) % 3 = 1 := by omega
    simp [wordC, h, h1, h2]

theorem prod_wordC (i t : ℕ) : blockProd (wordC R) i (3 * t) = (-2) ^ t := by
  induction t with
  | zero => simp [blockProd]
  | succ t ih =>
    rw [show 3 * (t + 1) = 3 * t + 3 by ring, blockProd_add, ih, blockProd_three, wordC_three,
      pow_succ]

end PeriodThree

/-- The three residue words have no common bad block, provided `1 ≠ 0` in each ring and `2` is a
unit in the third. -/
theorem periodThree_not_bad {RA RB RC : Type*} [CommRing RA] [CommRing RB] [CommRing RC]
    [Nontrivial RA] [Nontrivial RB] [Nontrivial RC] (h2 : IsUnit (2 : RC)) (i L : ℕ)
    (hA : IsBadBlock (wordA RA) i L) (hB : IsBadBlock (wordB RB) i L)
    (hC : IsBadBlock (wordC RC) i L) : False := by
  obtain ⟨hL, hA⟩ := hA
  obtain ⟨-, hB⟩ := hB
  obtain ⟨-, hC⟩ := hC
  rcases (show L = 2 ∨ 3 ≤ L by omega) with rfl | hL3
  · simp only [blockSum, blockProd, Finset.sum_range_succ, Finset.prod_range_succ,
      Finset.sum_range_zero, Finset.prod_range_zero, zero_add, one_mul, add_zero] at hA
    rcases mod_three i with h | h | h
    · have h' : (i + 1) % 3 = 1 := by omega
      simp [wordA, h, h'] at hA
    · have h' : (i + 1) % 3 = 2 := by omega
      simp [wordA, h, h'] at hA
    · have h' : (i + 1) % 3 = 0 := by omega
      simp [wordA, h, h'] at hA
  · have pA : blockProd (wordA RA) i L = 0 := by
      apply Finset.prod_eq_zero (i := (4 - i % 3) % 3) (Finset.mem_range.2 (by omega))
      have : (i + (4 - i % 3) % 3) % 3 = 1 := by omega
      simp [wordA, this]
    have pB : blockProd (wordB RB) i L = 0 := by
      apply Finset.prod_eq_zero (i := (5 - i % 3) % 3) (Finset.mem_range.2 (by omega))
      have : (i + (5 - i % 3) % 3) % 3 = 2 := by omega
      simp [wordB, this]
    rw [pA, blockSum_eq_sub, sum_wordA, sum_wordA, sub_eq_zero] at hA
    rw [pB, blockSum_eq_sub, sum_wordB, sum_wordB, sub_eq_zero] at hB
    have hres : (i + L) % 3 = i % 3 := by
      rcases mod_three (i + L) with h1 | h1 | h1 <;> rcases mod_three i with h2 | h2 | h2 <;>
        first | omega | simp [h1, h2] at hA hB
    obtain ⟨t, rfl⟩ : ∃ t, L = 3 * t := ⟨L / 3, by omega⟩
    rw [blockSum_eq_sub, sum_wordC, sum_wordC, hres, sub_self, prod_wordC] at hC
    exact (h2.neg.pow t).ne_zero hC.symm

/-- Any sequence over `ℤ/nℤ` that is congruent to `1, 0, -1, …` modulo `A`, to `1, -1, 0, …`
modulo `B` and to `1, 1, -2, …` modulo `C` has no bad block, for any divisors `A, B, C > 1` of
`n` with `C` odd. -/
theorem periodThree_word_no_bad_block {n A B C : ℕ} (hA : A ∣ n) (hB : B ∣ n) (hC : C ∣ n)
    (hA1 : 1 < A) (hB1 : 1 < B) (hC1 : 1 < C) (hCodd : Odd C) (a : ℕ → ZMod n)
    (haA : ∀ k, ZMod.castHom hA (ZMod A) (a k) = wordA (ZMod A) k)
    (haB : ∀ k, ZMod.castHom hB (ZMod B) (a k) = wordB (ZMod B) k)
    (haC : ∀ k, ZMod.castHom hC (ZMod C) (a k) = wordC (ZMod C) k) (i L : ℕ) :
    ¬ IsBadBlock a i L := by
  have : Fact (1 < A) := ⟨hA1⟩
  have : Fact (1 < B) := ⟨hB1⟩
  have : Fact (1 < C) := ⟨hC1⟩
  intro h
  have h2 : IsUnit (2 : ZMod C) := by
    have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 hCodd)).isUnit
    simpa [ZMod.coe_unitOfCoprime] using this
  have eA := h.map (ZMod.castHom hA (ZMod A))
  have eB := h.map (ZMod.castHom hB (ZMod B))
  have eC := h.map (ZMod.castHom hC (ZMod C))
  simp only [haA, haB, haC] at eA eB eC
  exact periodThree_not_bad h2 i L eA eB eC

/-- For pairwise coprime `A, B, C > 1` with `C` odd, `F_{-1}` is not 1-vanishing over
`ℤ/ABCℤ`. -/
theorem not_one_vanishing_of_coprime_triple {A B C : ℕ} (hA1 : 1 < A) (hB1 : 1 < B)
    (hC1 : 1 < C) (hAB : A.Coprime B) (hABC : (A * B).Coprime C) (hCodd : Odd C) :
    ¬ IsMVanishing (A * B * C) 1 := by
  have dA : A ∣ A * B * C := Dvd.intro (B * C) (by ring)
  have dB : B ∣ A * B * C := Dvd.intro (A * C) (by ring)
  have dC : C ∣ A * B * C := dvd_mul_left C (A * B)
  have hex : ∀ k, ∃ x : ZMod (A * B * C), ZMod.castHom dA (ZMod A) x = wordA (ZMod A) k ∧
      ZMod.castHom dB (ZMod B) x = wordB (ZMod B) k ∧
      ZMod.castHom dC (ZMod C) x = wordC (ZMod C) k := by
    intro k
    obtain ⟨y, hyA, hyB⟩ := exists_cast_eq hAB (wordA (ZMod A) k) (wordB (ZMod B) k)
    obtain ⟨x, hxAB, hxC⟩ := exists_cast_eq hABC y (wordC (ZMod C) k)
    refine ⟨x, ?_, ?_, hxC⟩
    · rw [← hyA, ← hxAB, castHom_castHom]
    · rw [← hyB, ← hxAB, castHom_castHom]
  choose a ha using hex
  intro h
  obtain ⟨i, L, -, hbad⟩ := h a
  exact periodThree_word_no_bad_block dA dB dC hA1 hB1 hC1 hCodd a (fun k => (ha k).1)
    (fun k => (ha k).2.1) (fun k => (ha k).2.2) i L (by simpa using hbad 0 one_pos)

theorem not_one_vanishing_of_primes {n A B C : ℕ} (hA : A.Prime) (hB : B.Prime) (hC : C.Prime)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hCodd : Odd C) (hAn : A ∣ n) (hBn : B ∣ n)
    (hCn : C ∣ n) : ¬ IsMVanishing n 1 := by
  have cAB := (Nat.coprime_primes hA hB).2 hAB
  have cAC := (Nat.coprime_primes hA hC).2 hAC
  have cBC := (Nat.coprime_primes hB hC).2 hBC
  have cABC : (A * B).Coprime C := Nat.Coprime.mul_left cAC cBC
  have : NeZero (A * B * C) := ⟨(Nat.mul_pos (Nat.mul_pos hA.pos hB.pos) hC.pos).ne'⟩
  exact not_isMVanishing_of_dvd
    (cABC.mul_dvd_of_dvd_of_dvd (cAB.mul_dvd_of_dvd_of_dvd hAn hBn) hCn)
    (not_one_vanishing_of_coprime_triple hA.one_lt hB.one_lt hC.one_lt cAB cABC hCodd)

/-- **`ω(n) ≥ 3`.** If `n` has at least three distinct prime factors (in particular for
square-free `n` with `ω(n) ≥ 3`), `F_{-1}` is not 1-vanishing over `ℤ/nℤ`. -/
theorem three_primes_not_one_vanishing {n : ℕ} (h3 : 3 ≤ n.primeFactors.card) :
    ¬ IsMVanishing n 1 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h3
  rw [Nat.mem_primeFactors] at ha hb hc
  rcases hc.1.eq_two_or_odd' with hc2 | hcodd
  · have hao : Odd a := ha.1.eq_two_or_odd'.resolve_left (fun h => hac (h.trans hc2.symm))
    exact not_one_vanishing_of_primes hb.1 hc.1 ha.1 hbc hab.symm hac.symm hao hb.2.1 hc.2.1
      ha.2.1
  · exact not_one_vanishing_of_primes ha.1 hb.1 hc.1 hab hac hbc hcodd ha.2.1 hb.2.1 hc.2.1

theorem three_primes_not_m_vanishing {n m : ℕ} (h3 : 3 ≤ n.primeFactors.card) (hm : 1 ≤ m) :
    ¬ IsMVanishing n m :=
  fun h => three_primes_not_one_vanishing h3 (h.mono hm)

/-! ### Two prime factors: not 2-vanishing -/

section PeriodTwo

variable (R : Type*) [CommRing R]

/-- Residues `1, -1` repeated. -/
def wordP (k : ℕ) : R := if k % 2 = 0 then 1 else -1

/-- Residues `1, 0` repeated. -/
def wordQ (k : ℕ) : R := if k % 2 = 0 then 1 else 0

theorem sum_wordP (k : ℕ) : ∑ t ∈ range k, wordP R t = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp [wordP, h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [wordP, h, h']

theorem sum_wordQ (k : ℕ) : ∑ t ∈ range k, wordQ R t = (((k + 1) / 2 : ℕ) : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show (k + 1 + 1) / 2 = (k + 1) / 2 + 1 by omega]
      simp [wordQ, h]
    · rw [show (k + 1 + 1) / 2 = (k + 1) / 2 by omega]
      simp [wordQ, h]

end PeriodTwo

/-- No two consecutive equal-length blocks are bad for both `wordP` (over a field `K₁`) and
`wordQ` (over a field `K₂`). -/
theorem periodTwo_not_two_bad {K₁ K₂ : Type*} [Field K₁] [Field K₂] (i L : ℕ)
    (hP : IsBadBlock (wordP K₁) i L) (hQ1 : IsBadBlock (wordQ K₂) i L)
    (hQ2 : IsBadBlock (wordQ K₂) (i + L) L) : False := by
  obtain ⟨hL, hP⟩ := hP
  obtain ⟨-, hQ1⟩ := hQ1
  obtain ⟨-, hQ2⟩ := hQ2
  rcases Nat.mod_two_eq_zero_or_one L with hev | hodd
  · -- even length: the sum vanishes in `K₁`, the product is a product of `±1`
    have hres : (i + L) % 2 = i % 2 := by omega
    rw [blockSum_eq_sub, sum_wordP, sum_wordP, hres, sub_self] at hP
    refine (Finset.prod_ne_zero_iff.2 fun j _ => ?_) hP.symm
    unfold wordP
    split_ifs <;> simp
  · -- odd length: both products vanish in `K₂`, and the two sums differ by `±1`
    have z1 : blockProd (wordQ K₂) i L = 0 := by
      apply Finset.prod_eq_zero (i := (i + 1) % 2) (Finset.mem_range.2 (by omega))
      have : (i + (i + 1) % 2) % 2 = 1 := by omega
      simp [wordQ, this]
    have z2 : blockProd (wordQ K₂) (i + L) L = 0 := by
      apply Finset.prod_eq_zero (i := (i + L + 1) % 2) (Finset.mem_range.2 (by omega))
      have : (i + L + (i + L + 1) % 2) % 2 = 1 := by omega
      simp [wordQ, this]
    rw [z1, blockSum_eq_sub, sum_wordQ, sum_wordQ] at hQ1
    rw [z2, blockSum_eq_sub, sum_wordQ, sum_wordQ] at hQ2
    have key : (i + L + 1) / 2 + (i + L + 1) / 2 = (i + 1) / 2 + (i + L + L + 1) / 2 + 1 ∨
        (i + 1) / 2 + (i + L + L + 1) / 2 = (i + L + 1) / 2 + (i + L + 1) / 2 + 1 := by
      omega
    rcases key with k | k
    · have := congrArg (Nat.cast : ℕ → K₂) k
      push_cast at this
      exact one_ne_zero (by linear_combination -this + hQ1 - hQ2 : (1 : K₂) = 0)
    · have := congrArg (Nat.cast : ℕ → K₂) k
      push_cast at this
      exact one_ne_zero (by linear_combination -this - hQ1 + hQ2 : (1 : K₂) = 0)

/-- The paper's form of the witness: for `b ≡ -1 (mod p)` and `b ≡ 0 (mod q)`, the sequence
`1, b, 1, b, …` over `ℤ/pqℤ` has no two consecutive equal-length bad blocks. -/
theorem semiprime_witness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (b : ZMod (p * q))
    (hbp : ZMod.castHom (dvd_mul_right p q) (ZMod p) b = -1)
    (hbq : ZMod.castHom (dvd_mul_left q p) (ZMod q) b = 0) (i L : ℕ) :
    ¬ (IsBadBlock (fun k => if k % 2 = 0 then 1 else b) i L ∧
      IsBadBlock (fun k => if k % 2 = 0 then 1 else b) (i + L) L) := by
  have := Fact.mk hp
  have := Fact.mk hq
  rintro ⟨h0, h1⟩
  have hP : ∀ k, ZMod.castHom (dvd_mul_right p q) (ZMod p) (if k % 2 = 0 then 1 else b) =
      wordP (ZMod p) k := by
    intro k
    unfold wordP
    split_ifs <;> simp [hbp]
  have hQ : ∀ k, ZMod.castHom (dvd_mul_left q p) (ZMod q) (if k % 2 = 0 then 1 else b) =
      wordQ (ZMod q) k := by
    intro k
    unfold wordQ
    split_ifs <;> simp [hbq]
  have e0P := h0.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))
  have e0Q := h0.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))
  have e1Q := h1.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))
  simp only [hP] at e0P
  simp only [hQ] at e0Q e1Q
  exact periodTwo_not_two_bad i L e0P e0Q e1Q

/-- **`ω(n) = 2`, upper half.** For distinct primes `p, q`, `F_{-1}` is not 2-vanishing over
`ℤ/pqℤ`. -/
theorem semiprime_not_two_vanishing {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ IsMVanishing (p * q) 2 := by
  obtain ⟨b, hbp, hbq⟩ := exists_cast_eq ((Nat.coprime_primes hp hq).2 hpq) (-1) 0
  intro h
  obtain ⟨i, L, -, hbad⟩ := h (fun k => if k % 2 = 0 then 1 else b)
  have h0 := hbad 0 (by norm_num)
  have h1 := hbad 1 (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  exact semiprime_witness hp hq b hbp hbq i L ⟨h0, h1⟩

theorem semiprime_not_m_vanishing {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : 2 ≤ m) : ¬ IsMVanishing (p * q) m :=
  fun h => semiprime_not_two_vanishing hp hq hpq (h.mono hm)

/-! ### Two prime factors: 1-vanishing -/

section Pigeonhole

/-- Infinite pigeonhole with a prescribed gap. -/
theorem exists_pair_gap {β : Type*} [Finite β] {s : Set ℕ} (hs : s.Infinite) (f : ℕ → β)
    (d : ℕ) : ∃ k ∈ s, ∃ k' ∈ s, k + d < k' ∧ f k = f k' := by
  have : Infinite s := hs.to_subtype
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber (fun x : s => f x)
  have hT : (Subtype.val '' ((fun x : s => f x) ⁻¹' {v})).Infinite :=
    (Set.infinite_image_iff Subtype.val_injective.injOn).2 (Set.infinite_coe_iff.1 hv)
  obtain ⟨_, ⟨x', hx', rfl⟩⟩ := hT.nonempty
  obtain ⟨_, ⟨y', hy', rfl⟩, hxy⟩ := hT.exists_gt (x'.1 + d)
  exact ⟨x', x'.2, y', y'.2, hxy, (hx' : f x' = v).trans (hy' : f y' = v).symm⟩

variable {K : Type*} [Field K] [DecidableEq K]

/-- `x` if `x ≠ 0`, else `1`. -/
def unitPart (x : K) : K := if x = 0 then 1 else x

theorem unitPart_ne_zero (x : K) : unitPart x ≠ 0 := by
  unfold unitPart
  split_ifs with h
  · exact one_ne_zero
  · exact h

/-- If the prefix sums and the prefix products of nonzero terms agree at `k` and `k + L`, then the
block `[k, k + L)` has sum `0`, and either contains a zero or has product `1`. -/
theorem component (x : ℕ → K) (k L : ℕ)
    (hS : ∑ t ∈ range (k + L), x t = ∑ t ∈ range k, x t)
    (hU : ∏ t ∈ range (k + L), unitPart (x t) = ∏ t ∈ range k, unitPart (x t)) :
    blockSum x k L = 0 ∧ ((∃ j < L, x (k + j) = 0) ∨ blockProd x k L = 1) := by
  refine ⟨by rw [blockSum_eq_sub, hS, sub_self], ?_⟩
  by_cases hz : ∃ j < L, x (k + j) = 0
  · exact Or.inl hz
  · right
    have hU0 : ∏ t ∈ range k, unitPart (x t) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun t _ => unitPart_ne_zero _
    have hprod : ∏ j ∈ range L, unitPart (x (k + j)) = blockProd x k L :=
      Finset.prod_congr rfl fun j hj => by
        rw [unitPart, if_neg fun h0 => hz ⟨j, Finset.mem_range.1 hj, h0⟩]
    rw [Finset.prod_range_add, hprod] at hU
    exact mul_left_cancel₀ hU0 (hU.trans (mul_one _).symm)

end Pigeonhole

section Core

variable {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Finite K₁] [Finite K₂] [DecidableEq K₁]
  [DecidableEq K₂]

omit [DecidableEq K₁] in
/-- Step 1 of the proof: if `x` has infinitely many zeros, some block is bad in both
components. -/
theorem exists_bad_pair_of_zeros (x : ℕ → K₁) (y : ℕ → K₂) (hX : {k | x k = 0}.Infinite) :
    ∃ i L, 2 ≤ L ∧ blockSum x i L = blockProd x i L ∧ blockSum y i L = blockProd y i L := by
  obtain ⟨k, hk, k', hk', hlt, hκ⟩ := exists_pair_gap hX
    (fun k => (∑ t ∈ range k, x t, ∑ t ∈ range k, y t, ∏ t ∈ range k, unitPart (y t))) 1
  have hk0 : x k = 0 := hk
  obtain ⟨L, rfl⟩ : ∃ L, k' = k + L := ⟨k' - k, by omega⟩
  have hkL : x (k + L) = 0 := hk'
  simp only [Prod.mk.injEq] at hκ
  obtain ⟨hSx, hSy, hUy⟩ := hκ
  have hL : 2 ≤ L := by omega
  have sx : blockSum x k L = 0 := by rw [blockSum_eq_sub, ← hSx, sub_self]
  have px : blockProd x k L = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 0 < L)) (by simpa using hk0)
  obtain ⟨sy, hy⟩ := component y k L hSy.symm hUy.symm
  rcases hy with ⟨j, hj, hyj⟩ | py
  · have py : blockProd y k L = 0 := Finset.prod_eq_zero (Finset.mem_range.2 hj) hyj
    exact ⟨k, L, hL, sx.trans px.symm, sy.trans py.symm⟩
  · refine ⟨k, L + 1, by omega, ?_, ?_⟩
    · rw [blockSum_succ, blockProd_succ, sx, px, hkL, zero_add, mul_zero]
    · rw [blockSum_succ, blockProd_succ, sy, py, zero_add, one_mul]

/-- Every pair of sequences over two finite fields has a common block of length at least `2` on
which both sums equal both products. -/
theorem exists_bad_pair (x : ℕ → K₁) (y : ℕ → K₂) :
    ∃ i L, 2 ≤ L ∧ blockSum x i L = blockProd x i L ∧ blockSum y i L = blockProd y i L := by
  by_cases hX : {k | x k = 0}.Infinite
  · exact exists_bad_pair_of_zeros x y hX
  by_cases hY : {k | y k = 0}.Infinite
  · obtain ⟨i, L, hL, h1, h2⟩ := exists_bad_pair_of_zeros y x hY
    exact ⟨i, L, hL, h2, h1⟩
  rw [Set.not_infinite] at hX hY
  obtain ⟨N, hN⟩ := (hX.union hY).bddAbove
  have hnz : ∀ k, N < k → x k ≠ 0 ∧ y k ≠ 0 := fun k hk =>
    ⟨fun h => absurd (hN (Set.mem_union_left _ h)) (by omega),
      fun h => absurd (hN (Set.mem_union_right _ h)) (by omega)⟩
  obtain ⟨k, hk, k', -, hlt, hκ⟩ := exists_pair_gap (Set.Ioi_infinite N)
    (fun k => (∑ t ∈ range k, x t, ∑ t ∈ range k, y t, ∏ t ∈ range k, unitPart (x t),
      ∏ t ∈ range k, unitPart (y t))) 0
  have hk : N < k := hk
  obtain ⟨L, rfl⟩ : ∃ L, k' = k + L := ⟨k' - k, by omega⟩
  simp only [Prod.mk.injEq] at hκ
  obtain ⟨hSx, hSy, hUx, hUy⟩ := hκ
  obtain ⟨sx, hx⟩ := component x k L hSx.symm hUx.symm
  obtain ⟨sy, hy⟩ := component y k L hSy.symm hUy.symm
  have px : blockProd x k L = 1 :=
    hx.resolve_left fun ⟨j, _, hj⟩ => (hnz (k + j) (by omega)).1 hj
  have py : blockProd y k L = 1 :=
    hy.resolve_left fun ⟨j, _, hj⟩ => (hnz (k + j) (by omega)).2 hj
  refine ⟨k, L + 1, by omega, ?_, ?_⟩
  · rw [blockSum_succ, blockProd_succ, sx, px, zero_add, one_mul]
  · rw [blockSum_succ, blockProd_succ, sy, py, zero_add, one_mul]

end Core

/-- **`ω(n) = 2`, lower half.** For distinct primes `p, q`, every sequence over `ℤ/pqℤ` has a
block of length at least `2` whose sum equals its product: `F_{-1}` is 1-vanishing. -/
theorem semiprime_one_vanishing {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsMVanishing (p * q) 1 := by
  have := Fact.mk hp
  have := Fact.mk hq
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop := (Nat.coprime_primes hp hq).2 hpq
  intro a
  obtain ⟨i, L, hL, h1, h2⟩ :=
    exists_bad_pair (fun k => ZMod.castHom (dvd_mul_right p q) (ZMod p) (a k))
      (fun k => ZMod.castHom (dvd_mul_left q p) (ZMod q) (a k))
  refine ⟨i, L, hL, fun r hr => ?_⟩
  obtain rfl : r = 0 := by omega
  rw [zero_mul, add_zero, isBadBlock_iff_cast hcop]
  exact ⟨⟨hL, h1⟩, ⟨hL, h2⟩⟩

theorem exists_primes_of_card_two {n : ℕ} (hn : Squarefree n) (hc : n.primeFactors.card = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q := by
  obtain ⟨p, q, hpq, hPQ⟩ := Finset.card_eq_two.1 hc
  have hp : p ∈ n.primeFactors := by rw [hPQ]; simp
  have hq : q ∈ n.primeFactors := by rw [hPQ]; simp
  refine ⟨p, q, Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq, hpq, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hn, hPQ, Finset.prod_pair hpq]

/-- **Classification for square-free `n` with `ω(n) ≥ 2`, `c = -1`.** For `m ≥ 1`, `F_{-1}` is
`m`-vanishing over `ℤ/nℤ` iff `n` is a product of exactly two distinct primes and `m = 1`. -/
theorem squarefree_c_neg_one_classification {n m : ℕ} (hn : Squarefree n)
    (h2 : 2 ≤ n.primeFactors.card) (hm : 1 ≤ m) :
    IsMVanishingC n (-1) m ↔ n.primeFactors.card = 2 ∧ m = 1 := by
  rw [isMVanishingC_neg_one_iff]
  constructor
  · intro h
    have hc : n.primeFactors.card = 2 := by
      by_contra hne
      exact three_primes_not_m_vanishing (by omega) hm h
    refine ⟨hc, ?_⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := exists_primes_of_card_two hn hc
    by_contra hm1
    exact semiprime_not_m_vanishing hp hq hpq (by omega) h
  · rintro ⟨hc, rfl⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := exists_primes_of_card_two hn hc
    exact semiprime_one_vanishing hp hq hpq

/-- For square-free `n` with `ω(n) ≥ 2`, `F_{-1}` is never vanishing over `ℤ/nℤ`. -/
theorem squarefree_c_neg_one_not_vanishing {n : ℕ} (hn : Squarefree n)
    (h2 : 2 ≤ n.primeFactors.card) : ¬ IsVanishingC n (-1) := fun h =>
  absurd ((squarefree_c_neg_one_classification hn h2 (by norm_num : 1 ≤ 2)).1 (h 2 (by norm_num))).2
    (by norm_num)

end BialostockiOlesZeroSumProduct
