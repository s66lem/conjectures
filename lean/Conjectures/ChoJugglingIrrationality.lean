import Mathlib

/-!
# Multiplex juggling card sequences: irrationality of the three-variable generating functions

Y. Cho, J. Kim, J. S. Kim, N. Lee, *Enumeration of multiplex juggling card sequences using
generalized q-derivatives*, Enumer. Combin. Appl. 6:2 (2026) #S2R12, arXiv:2402.09903, Section 6.

* Problem 6.1 asks whether `∑ J(b,k,ℓ) x^b y^k z^ℓ` is a rational function of `x, y, z`.
* Problem 6.2 asks for `∑_b J₀(b,k,ℓ) x^b` for fixed `k, ℓ`.
* Problem 6.3 asks whether `∑ J₀(b,k,ℓ) x^b y^k z^ℓ` is a rational function of `x, y, z`.

We prove:
* `J0_ell1_gf`: `(1 - x - ⋯ - x^k) · ∏_{i=1}^k (1 - x^i) · ∑_b J₀(b,k,1) x^b = 1`
  (Problem 6.2 for `ℓ = 1`);
* `J_bivar_not_rational`, `J_trivar_not_rational` (Problem 6.1: no);
* `J0_bivar_not_rational`, `J0_trivar_not_rational` (Problem 6.3: no).

Rationality is over `ℝ` (`Q * G = P` with polynomials `P, Q`, `Q ≠ 0`), which also covers
rationality over `ℚ`.

Proof outline. A card with departure composition `β` and arrival composition `α` corresponds to
an order-preserving matching counted by `M α (b :: β)`, where `M` is the list recursion below.
From this, `∑_b J₀(b,k,1) x^b · D_k · ∏ (1 - x^i) = 1` and `∑_b J(b,k,1) x^b · D_k^(k+1) = N_k`
with `N_k(ρ_k) = 1`, where `D_k = 1 - x - ⋯ - x^k` and `ρ_k` is its positive root. If the
three-variable series were rational, coefficient extraction (using `MvPowerSeries.finSuccEquiv`)
gives one nonzero `h ∈ ℝ[x]` with `h^e · ∑_b J(b,k,1) x^b ∈ ℝ[x]` for all `k`; evaluating at
`ρ_k` gives `h(ρ_k) = 0` for every `k ≥ 1`, and the `ρ_k` are pairwise distinct.
-/

open Finset

namespace ChoJuggling

/-! ## Definitions (Definitions 2.1, 2.2, 2.5 of the paper) -/

/-- `l` is a composition of `b` (a list of positive integers with sum `b`) with all parts at
most `k`. -/
def IsCompK (b k : ℕ) (l : List ℕ) : Prop := l.sum = b ∧ ∀ x ∈ l, 0 < x ∧ x ≤ k

/-- A multiplex juggling card with `b` balls and capacity `k` (Definition 2.2). The arrival
composition is `arr = (α₁, …, α_r)`, the departure composition is `dep = (β₁, …, β_s)`, and
`f : [r] → {0} ∪ [s]` is strictly increasing with `α_i ≤ β_{f(i)}` whenever `f(i) ≠ 0`.
On the `Fin` side the domain is `0`-based, and the value `j ≥ 1` of `f` stands for `β_j`. -/
structure Card (b k : ℕ) where
  arr : List ℕ
  dep : List ℕ
  arr_comp : IsCompK b k arr
  dep_comp : IsCompK b k dep
  f : Fin arr.length → Fin (dep.length + 1)
  f_strictMono : StrictMono f
  f_le : ∀ (i : Fin arr.length) (_ : (f i : ℕ) ≠ 0),
    arr[i] ≤ dep[(f i : ℕ) - 1]'(by have := (f i).isLt; omega)

/-- `ℓ`-card sequences with `b` balls and capacity `k` (Definition 2.5): the departure
composition of `C_i` equals the arrival composition of `C_{i+1}`. -/
abbrev CardSeq (b k ℓ : ℕ) : Type :=
  {C : Fin ℓ → Card b k // ∀ i j : Fin ℓ, (j : ℕ) = i + 1 → (C i).dep = (C j).arr}

/-- `J(b, k, ℓ)`, the number of `ℓ`-card sequences with `b` balls and capacity `k`. -/
noncomputable def J (b k ℓ : ℕ) : ℕ := Nat.card (CardSeq b k ℓ)

/-- `J₀(b, k, ℓ)`: card sequences that close up cyclically (the departure composition of `C_ℓ`
equals the arrival composition of `C_1`). For `ℓ = 1` this is a card with `α = β`. -/
noncomputable def J0 (b k ℓ : ℕ) : ℕ :=
  Nat.card {C : CardSeq b k ℓ // ∀ i j : Fin ℓ, (i : ℕ) + 1 = ℓ → (j : ℕ) = 0 →
    (C.1 i).dep = (C.1 j).arr}

/-- A multivariate power series is rational if `Q * G = P` for polynomials `P, Q` with
`Q ≠ 0`. -/
def IsRationalMv {σ : Type*} (G : MvPowerSeries σ ℝ) : Prop :=
  ∃ P Q : MvPolynomial σ ℝ, Q ≠ 0 ∧ (Q : MvPowerSeries σ ℝ) * G = P

/-- `∑ c(b,k,ℓ) x^b y^k z^ℓ`, with variables `x = X 2`, `y = X 1`, `z = X 0`. -/
noncomputable def ser3 (c : ℕ → ℕ → ℕ → ℕ) : MvPowerSeries (Fin 3) ℝ :=
  fun e => (c (e 2) (e 1) (e 0) : ℝ)

/-- `∑ c(b,k) x^b y^k`, with variables `x = X 1`, `y = X 0`. -/
noncomputable def ser2 (c : ℕ → ℕ → ℕ) : MvPowerSeries (Fin 2) ℝ := fun e => (c (e 1) (e 0) : ℝ)

/-- `∑ J(b,k,ℓ) x^b y^k z^ℓ`. -/
noncomputable def Jtri : MvPowerSeries (Fin 3) ℝ := ser3 J

/-- `∑ J₀(b,k,ℓ) x^b y^k z^ℓ`. -/
noncomputable def J0tri : MvPowerSeries (Fin 3) ℝ := ser3 J0

/-- `∑ J(b,k,1) x^b y^k`. -/
noncomputable def Jbi : MvPowerSeries (Fin 2) ℝ := ser2 fun b k => J b k 1

/-- `∑ J₀(b,k,1) x^b y^k`. -/
noncomputable def J0bi : MvPowerSeries (Fin 2) ℝ := ser2 fun b k => J0 b k 1

lemma coeff_ser3 (c : ℕ → ℕ → ℕ → ℕ) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (ser3 c) = (c (e 2) (e 1) (e 0) : ℝ) := rfl

lemma coeff_ser2 (c : ℕ → ℕ → ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (ser2 c) = (c (e 1) (e 0) : ℝ) := rfl

/-! ## Compositions with bounded parts -/

/-- The compositions of `n` with parts in `[1, k]`. -/
def comps (k : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (range (min k (n + 1))).biUnion fun a => (comps k (n - a)).image (List.cons (a + 1))
termination_by n => n
decreasing_by omega

lemma comps_zero (k : ℕ) : comps k 0 = {[]} := by rw [comps]

lemma comps_succ (k n : ℕ) : comps k (n + 1) =
    (range (min k (n + 1))).biUnion fun a => (comps k (n - a)).image (List.cons (a + 1)) := by
  rw [comps]

lemma mem_comps {k : ℕ} : ∀ {l : List ℕ} {n : ℕ}, l ∈ comps k n ↔ IsCompK n k l
  | [], n => by
    cases n with
    | zero => simp [comps_zero, IsCompK]
    | succ n => simp [comps_succ, IsCompK]
  | x :: l, n => by
    cases n with
    | zero =>
      simp only [comps_zero, mem_singleton, reduceCtorEq, false_iff, IsCompK, List.sum_cons,
        List.mem_cons]
      rintro ⟨h1, h2⟩
      have := (h2 x (Or.inl rfl)).1
      omega
    | succ n =>
      simp only [comps_succ, mem_biUnion, mem_range, mem_image]
      constructor
      · rintro ⟨a, ha, β, hβ, hcons⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        obtain ⟨hs, hp⟩ := (mem_comps.1 hβ)
        refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · exact hp y hy
      · rintro ⟨hs, hp⟩
        have hx := hp x List.mem_cons_self
        simp only [List.sum_cons] at hs
        refine ⟨x - 1, by omega, l, mem_comps.2 ⟨by omega, fun y hy => hp y
          (List.mem_cons_of_mem _ hy)⟩, by
          rw [show x - 1 + 1 = x by omega]⟩

lemma sum_comps_succ {A : Type*} [AddCommMonoid A] (k n : ℕ) (φ : List ℕ → A) :
    ∑ β ∈ comps k (n + 1), φ β =
      ∑ a ∈ range (min k (n + 1)), ∑ β ∈ comps k (n - a), φ ((a + 1) :: β) := by
  rw [comps_succ, sum_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_image]
    intro x _ y _ h
    exact List.cons_injective h
  · intro a _ a' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (by have := (List.cons.inj h).1; omega)

lemma le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

/-! ## Counting order-preserving dominated matchings -/

/-- `M α β` counts strictly increasing `f` from positions of `α` to positions of `β` with
`α_i ≤ β_{f(i)}` (see `card_emb`). -/
def M : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: α, c :: β => M (a :: α) β + if a ≤ c then M α β else 0

/-- The second summand of `M α (c :: β)`. -/
def Mtl (c : ℕ) (β : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: α => if a ≤ c then M α β else 0

lemma M_cons_right (α β : List ℕ) (c : ℕ) : M α (c :: β) = M α β + Mtl c β α := by
  cases α <;> simp [M, Mtl]

lemma M_eq_zero_of_length_lt : ∀ {α β : List ℕ}, β.length < α.length → M α β = 0
  | [], _, h => by simp at h
  | _ :: _, [], _ => by simp [M]
  | a :: α, c :: β, h => by
    simp only [List.length_cons] at h
    simp only [M]
    rw [M_eq_zero_of_length_lt (by simp only [List.length_cons]; omega),
      M_eq_zero_of_length_lt (α := α) (β := β) (by omega)]
    simp

lemma M_eq_zero_of_sum_lt : ∀ {α β : List ℕ}, β.sum < α.sum → M α β = 0
  | [], _, h => by simp at h
  | _ :: _, [], _ => by simp [M]
  | a :: α, c :: β, h => by
    simp only [List.sum_cons] at h
    simp only [M]
    rw [M_eq_zero_of_sum_lt (α := a :: α) (β := β) (by simp only [List.sum_cons]; omega)]
    split_ifs with hac
    · rw [M_eq_zero_of_sum_lt (α := α) (β := β) (by omega)]
    · rfl

lemma M_self : ∀ β : List ℕ, M β β = 1
  | [] => by simp [M]
  | c :: β => by
    simp only [M, le_refl, if_true]
    rw [M_eq_zero_of_length_lt (by simp), M_self β]

lemma M_head (α β : List ℕ) (b c : ℕ) (h : ∀ x ∈ α, x ≤ b ∧ x ≤ c) :
    M α (b :: β) = M α (c :: β) := by
  cases α with
  | nil => simp [M]
  | cons a α =>
    have := h a List.mem_cons_self
    simp [M, this.1, this.2]

/-- Strictly increasing maps `Fin (r+1) → Fin (s+1)` under a pointwise constraint, split by
whether `0 ↦ 0`. -/
lemma card_split (r s : ℕ) (p : Fin (r + 1) → Fin (s + 1) → Prop) [Decidable (p 0 0)] :
    Nat.card {f : Fin (r + 1) → Fin (s + 1) // StrictMono f ∧ ∀ i, p i (f i)} =
      Nat.card {g : Fin (r + 1) → Fin s // StrictMono g ∧ ∀ i, p i (g i).succ} +
      if p 0 0 then Nat.card {g : Fin r → Fin s // StrictMono g ∧ ∀ i, p i.succ (g i).succ}
      else 0 := by
  classical
  set X := {f : Fin (r + 1) → Fin (s + 1) // StrictMono f ∧ ∀ i, p i (f i)}
  have hsplit : Nat.card X =
      Nat.card {x : X // x.1 0 = 0} + Nat.card {x : X // ¬ x.1 0 = 0} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  have hne : ∀ x : X, ¬ x.1 0 = 0 → ∀ i, x.1 i ≠ 0 := by
    intro x hx i h
    apply hx
    have := x.2.1.monotone (Fin.zero_le i)
    rw [h] at this
    exact Fin.le_zero_iff.1 this
  have eA : {x : X // ¬ x.1 0 = 0} ≃
      {g : Fin (r + 1) → Fin s // StrictMono g ∧ ∀ i, p i (g i).succ} :=
    { toFun := fun x => ⟨fun i => (x.1.1 i).pred (hne x.1 x.2 i),
        fun i j hij => (Fin.pred_lt_pred_iff).2 (x.1.2.1 hij),
        fun i => by rw [Fin.succ_pred]; exact x.1.2.2 i⟩
      invFun := fun g => ⟨⟨fun i => (g.1 i).succ, fun i j hij => Fin.succ_lt_succ_iff.2 (g.2.1 hij),
        g.2.2⟩, Fin.succ_ne_zero _⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun i => by simp))
      right_inv := fun g => Subtype.ext (funext fun i => by simp) }
  rw [hsplit, Nat.card_congr eA, Nat.add_comm (Nat.card {x : X // x.1 0 = 0})]
  congr 1
  split_ifs with hp
  · have hne' : ∀ x : X, x.1 0 = 0 → ∀ i : Fin r, x.1 i.succ ≠ 0 := by
      intro x hx i h
      have := x.2.1 (Fin.succ_pos i)
      rw [h, hx] at this
      exact lt_irrefl _ this
    have hcons : ∀ g : Fin r → Fin s, StrictMono g →
        StrictMono (Fin.cons 0 (fun i => (g i).succ) : Fin (r + 1) → Fin (s + 1)) := by
      intro g hg i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simp only [Fin.cons_zero, Fin.cons_succ]; exact Fin.succ_pos _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          simp only [Fin.cons_succ]
          exact Fin.succ_lt_succ_iff.2 (hg (Fin.succ_lt_succ_iff.1 hij))
    have eB : {x : X // x.1 0 = 0} ≃
        {g : Fin r → Fin s // StrictMono g ∧ ∀ i, p i.succ (g i).succ} :=
      { toFun := fun x => ⟨fun i => (x.1.1 i.succ).pred (hne' x.1 x.2 i),
          fun i j hij => (Fin.pred_lt_pred_iff).2 (x.1.2.1 (Fin.succ_lt_succ_iff.2 hij)),
          fun i => by rw [Fin.succ_pred]; exact x.1.2.2 i.succ⟩
        invFun := fun g => ⟨⟨Fin.cons 0 (fun i => (g.1 i).succ), hcons g.1 g.2.1, fun i => by
            cases i using Fin.cases with
            | zero => simpa using hp
            | succ i => simpa using g.2.2 i⟩, by simp⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (funext fun i => by
          cases i using Fin.cases with
          | zero => simp [x.2]
          | succ i => simp))
        right_inv := fun g => Subtype.ext (funext fun i => by simp) }
    exact Nat.card_congr eB
  · have : IsEmpty {x : X // x.1 0 = 0} :=
      ⟨fun x => hp (by have := x.1.2.2 0; rwa [x.2] at this)⟩
    exact Nat.card_of_isEmpty

lemma card_emb (α β : List ℕ) :
    Nat.card {f : Fin α.length → Fin β.length // StrictMono f ∧ ∀ i, α[i] ≤ β[f i]} =
      M α β := by
  induction β generalizing α with
  | nil =>
    cases α with
    | nil =>
      show Nat.card _ = 1
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 i)⟩,
        ⟨⟨fun i => Fin.elim0 i, by intro a; exact Fin.elim0 a, fun i => Fin.elim0 i⟩⟩⟩
    | cons a α =>
      have : IsEmpty {f : Fin (a :: α).length → Fin ([] : List ℕ).length //
          StrictMono f ∧ ∀ i, (a :: α)[i] ≤ ([] : List ℕ)[f i]} :=
        ⟨fun x => (x.1 ⟨0, by simp⟩).elim0⟩
      rw [Nat.card_of_isEmpty]
      rfl
  | cons c β ih =>
    cases α with
    | nil =>
      show Nat.card _ = 1
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 i)⟩,
        ⟨⟨fun i => Fin.elim0 i, by intro a; exact Fin.elim0 a, fun i => Fin.elim0 i⟩⟩⟩
    | cons a α =>
      have h := card_split α.length β.length (fun i j => (a :: α)[i] ≤ (c :: β)[j])
      refine h.trans ?_
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      rw [M.eq_3]
      congr 1
      · exact ih (a :: α)
      · have ih' := ih α
        simp only [Fin.getElem_fin] at ih'
        split_ifs with h1 h2 h2
        · exact ih'
        · exact absurd h1 h2
        · exact absurd h2 h1
        · rfl

/-! ## Cards and the ℓ = 1 counts -/

/-- Admissible maps `f` for given arrival and departure compositions (Definition 2.2). -/
abbrev Fits (α β : List ℕ) : Type :=
  {f : Fin α.length → Fin (β.length + 1) // StrictMono f ∧
    ∀ (i : Fin α.length) (_ : (f i : ℕ) ≠ 0),
      α[i] ≤ β[(f i : ℕ) - 1]'(by have := (f i).isLt; omega)}

lemma card_fits (α β : List ℕ) : Nat.card (Fits α β) = M α (α.sum :: β) := by
  rw [← card_emb]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  simp only [Fin.getElem_fin]
  rw [List.getElem_cons]
  split_ifs with h0
  · exact ⟨fun _ => le_sum_of_mem' (List.getElem_mem _), fun _ h => absurd h0 h⟩
  · exact ⟨fun H => H h0, fun H _ => H⟩

/-- Cards as a sigma type over the pair of compositions. -/
def cardEquiv (b k : ℕ) : Card b k ≃ Σ (α : comps k b) (β : comps k b), Fits α.1 β.1 where
  toFun c := ⟨⟨c.arr, mem_comps.2 c.arr_comp⟩, ⟨c.dep, mem_comps.2 c.dep_comp⟩,
    ⟨c.f, c.f_strictMono, c.f_le⟩⟩
  invFun x := ⟨x.1.1, x.2.1.1, mem_comps.1 x.1.2, mem_comps.1 x.2.1.2, x.2.2.1, x.2.2.2.1,
    x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- One-card sequences are cards. -/
def seqOneEquiv (b k : ℕ) : CardSeq b k 1 ≃ Card b k :=
  (Equiv.subtypeUnivEquiv (fun _ i j h => absurd h (by have := j.2; omega))).trans
    (Equiv.funUnique (Fin 1) (Card b k))

lemma J_one (b k : ℕ) :
    J b k 1 = ∑ α ∈ comps k b, ∑ β ∈ comps k b, M α (b :: β) := by
  rw [J, Nat.card_congr ((seqOneEquiv b k).trans (cardEquiv b k)), Nat.card_sigma]
  simp_rw [Nat.card_sigma, card_fits]
  rw [← Finset.sum_coe_sort (comps k b)]
  refine Fintype.sum_congr _ _ fun α => ?_
  rw [← Finset.sum_coe_sort (comps k b), (mem_comps.1 α.2).1]

lemma card_sigma_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ι → Type*)
    [∀ a b, Fintype (F a b)] :
    Nat.card {x : Σ a b, F a b // x.2.1 = x.1} = ∑ a, Nat.card (F a a) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [Fintype.sum_sigma, Nat.card_eq_fintype_card,
    Fintype.sum_eq_single a (fun b hb => by simp [hb])]
  simp

lemma J0_one (b k : ℕ) : J0 b k 1 = ∑ β ∈ comps k b, M β (b :: β) := by
  classical
  have e : {C : CardSeq b k 1 // ∀ i j : Fin 1, (i : ℕ) + 1 = 1 → (j : ℕ) = 0 →
      (C.1 i).dep = (C.1 j).arr} ≃
      {x : Σ (α : comps k b) (β : comps k b), Fits α.1 β.1 // x.2.1 = x.1} :=
    Equiv.subtypeEquiv ((seqOneEquiv b k).trans (cardEquiv b k)) (fun C => by
      constructor
      · intro h
        exact Subtype.ext (h 0 0 rfl rfl)
      · intro h i j _ _
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact congrArg Subtype.val h)
  rw [J0, Nat.card_congr e, card_sigma_diag (fun α β : comps k b => Fits α.1 β.1)]
  simp_rw [card_fits]
  rw [← Finset.sum_coe_sort (comps k b)]
  refine Fintype.sum_congr _ _ fun α => ?_
  rw [(mem_comps.1 α.2).1]

lemma head_ok {k b : ℕ} {α : List ℕ} (h : α ∈ comps k b) : ∀ x ∈ α, x ≤ b ∧ x ≤ k := by
  obtain ⟨hs, hp⟩ := mem_comps.1 h
  intro x hx
  exact ⟨hs ▸ le_sum_of_mem' hx, (hp x hx).2⟩

/-! ## Generating functions over compositions -/

variable (R : Type*) [CommRing R]

/-- `∑_n (∑_{β ∈ comps k n} φ β) x^n`. -/
noncomputable def gf (k : ℕ) (φ : List ℕ → ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => ((∑ β ∈ comps k n, φ β : ℕ) : R)

/-- `x + ⋯ + x^k` as a power series. -/
noncomputable def Eser (k : ℕ) : PowerSeries R := ∑ a ∈ range k, PowerSeries.X ^ (a + 1)

variable {R}

lemma sum_range_min {A : Type*} [AddCommMonoid A] (k n : ℕ) (g : ℕ → A) :
    ∑ a ∈ range (min k (n + 1)), g a = ∑ a ∈ range k, if a + 1 ≤ n + 1 then g a else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext a
  simp only [mem_range, mem_filter]
  omega

lemma gf_decomp (k : ℕ) (φ : List ℕ → ℕ) :
    gf R k φ = PowerSeries.C (φ [] : R) +
      ∑ a ∈ range k, PowerSeries.X ^ (a + 1) * gf R k (fun β => φ ((a + 1) :: β)) := by
  ext n
  rw [gf, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C, map_sum]
  simp_rw [PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [comps_zero]
  | succ n =>
    rw [sum_comps_succ, Nat.cast_sum, sum_range_min, if_neg (Nat.succ_ne_zero n), zero_add]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [gf, PowerSeries.coeff_mk, Nat.add_sub_add_right]
    · rfl

lemma gf_add (k : ℕ) (φ ψ : List ℕ → ℕ) :
    gf R k (fun β => φ β + ψ β) = gf R k φ + gf R k ψ := by
  ext n
  simp [gf, Finset.sum_add_distrib]

lemma gf_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → List ℕ → ℕ) :
    gf R k (fun β => ∑ i ∈ s, f i β) = ∑ i ∈ s, gf R k (f i) := by
  ext n
  simp only [gf, PowerSeries.coeff_mk, map_sum]
  rw [Finset.sum_comm]
  push_cast
  rfl

lemma gf_ite (k : ℕ) (p : Prop) [Decidable p] (f : List ℕ → ℕ) :
    gf R k (fun β => if p then f β else 0) = if p then gf R k f else 0 := by
  split_ifs <;> ext n <;> simp [gf]

lemma gf_one (k : ℕ) : gf R k (fun _ => 1) = 1 + Eser R k * gf R k (fun _ => 1) := by
  conv_lhs => rw [gf_decomp]
  rw [Eser, Finset.sum_mul]
  simp

lemma gf_one_mul (k : ℕ) : gf R k (fun _ => 1) * (1 - Eser R k) = 1 := by
  have := gf_one (R := R) k
  linear_combination this

/-! ## Theorem 2: the generating function of `J₀(b, k, 1)` -/

/-- `∑_β M β (c :: β) x^{|β|}`. -/
noncomputable def Rc (k c : ℕ) : PowerSeries R := gf R k (fun β => M β (c :: β))

lemma Rc_decomp (k c : ℕ) :
    Rc (R := R) k c = 1 + ∑ a ∈ range k, PowerSeries.X ^ (a + 1) *
      (gf R k (fun _ => 1) + if a + 1 ≤ c then Rc k (a + 1) else 0) := by
  rw [Rc, gf_decomp]
  congr 1
  · simp [M]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    have : (fun β => M ((a + 1) :: β) (c :: (a + 1) :: β)) =
        fun β => 1 + if a + 1 ≤ c then M β ((a + 1) :: β) else 0 := by
      funext β
      rw [M.eq_3, M_self]
    rw [this, gf_add, gf_ite]
    rfl

lemma Rc_closed (k c : ℕ) (hc : c ≤ k) :
    Rc (R := R) k c = gf R k (fun _ => 1) + ∑ a ∈ range c, PowerSeries.X ^ (a + 1) * Rc k (a + 1) := by
  rw [Rc_decomp]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [← add_assoc, ← Finset.sum_mul, ← Eser, ← gf_one, Finset.sum_ite, Finset.sum_const_zero,
    add_zero]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter, mem_range]
  omega

lemma Rc_prod (k : ℕ) : ∀ c, c ≤ k →
    Rc (R := R) k c * ∏ i ∈ range c, (1 - PowerSeries.X ^ (i + 1)) = gf R k (fun _ => 1)
  | 0, _ => by rw [Rc_closed k 0 (Nat.zero_le _)]; simp
  | c + 1, hc => by
    have h1 := Rc_closed (R := R) k (c + 1) hc
    have h0 := Rc_closed (R := R) k c (by omega)
    rw [Finset.sum_range_succ, ← add_assoc, ← h0] at h1
    rw [Finset.prod_range_succ, ← Rc_prod k c (by omega)]
    linear_combination (∏ i ∈ range c, (1 - PowerSeries.X ^ (i + 1) : PowerSeries R)) * h1

lemma gf_J0 (k : ℕ) : PowerSeries.mk (fun b => (J0 b k 1 : R)) = Rc k k := by
  ext b
  rw [PowerSeries.coeff_mk, Rc, gf, PowerSeries.coeff_mk, J0_one]
  congr 1
  refine sum_congr rfl fun β hβ => ?_
  exact M_head β β b k (head_ok hβ)

lemma J0_gf_general (k : ℕ) :
    (1 - Eser R k) * (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1))) *
      PowerSeries.mk (fun b => (J0 b k 1 : R)) = 1 := by
  rw [gf_J0, mul_assoc, mul_comm _ (Rc k k), Rc_prod k k le_rfl, mul_comm]
  exact gf_one_mul k

/-- **Theorem 2** (Problem 6.2 for `ℓ = 1`):
`∑_b J₀(b,k,1) x^b = 1 / ((1 - x - ⋯ - x^k) ∏_{i=1}^k (1 - x^i))`. -/
theorem J0_ell1_gf (k : ℕ) :
    (1 - ∑ i ∈ range k, PowerSeries.X ^ (i + 1)) * (∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1))) *
      PowerSeries.mk (fun b => (J0 b k 1 : ℤ)) = 1 :=
  J0_gf_general k

/-! ## The generating function of `J(b, k, 1)` modulo `D_k` -/

/-- `∑_{α ∈ comps k n} M α β`. -/
def Sm (k : ℕ) (β : List ℕ) (n : ℕ) : ℕ := ∑ α ∈ comps k n, M α β

/-- Matchings into `β` with total deficit `d`. -/
def Y (k : ℕ) (β : List ℕ) (d : ℕ) : ℕ := if d ≤ β.sum then Sm k β (β.sum - d) else 0

lemma Sm_eq_zero {k : ℕ} {β : List ℕ} {n : ℕ} (h : β.sum < n) : Sm k β n = 0 :=
  sum_eq_zero fun α hα => M_eq_zero_of_sum_lt (by rw [(mem_comps.1 hα).1]; exact h)

lemma Y_eq_zero {k : ℕ} {β : List ℕ} {d : ℕ} (h : β.sum < d) : Y k β d = 0 := by
  rw [Y, if_neg (by omega)]

lemma Y_nil (k d : ℕ) : Y k [] d = if d = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Y, Sm, comps_zero, M]
  · rw [Y_eq_zero (by simpa using hd), if_neg (by omega)]

lemma Mtl_sum (k c : ℕ) (β : List ℕ) (m : ℕ) :
    ∑ α ∈ comps k (m + 1), Mtl c β α =
      ∑ a ∈ range (min k (m + 1)), if a + 1 ≤ c then Sm k β (m - a) else 0 := by
  rw [sum_comps_succ]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · simp [Mtl, h, Sm]
  · simp [Mtl, h]

lemma Y_cons {k c : ℕ} (hc : c < k) (β : List ℕ) (d : ℕ) :
    Y k ((c + 1) :: β) d = ∑ u ∈ range (c + 2), if u ≤ d then Y k β (d - u) else 0 := by
  set s := β.sum with hs
  rw [Finset.sum_range_succ]
  by_cases hd : d ≤ c + 1 + s
  · rw [Y, if_pos (by simp only [List.sum_cons]; omega)]
    simp only [List.sum_cons, Sm]
    simp_rw [M_cons_right]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · -- the matchings that use the head part, indexed by deficit `u ≤ c`
      rw [← Finset.sum_range_reflect]
      rcases Nat.eq_zero_or_pos (c + 1 + s - d) with h0 | hpos
      · rw [h0, comps_zero, sum_singleton]
        symm
        refine sum_eq_zero fun a ha => ?_
        simp only [mem_range] at ha
        rw [if_pos (by omega), Y_eq_zero (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, c + 1 + s - d = m + 1 := ⟨c + 1 + s - d - 1, by omega⟩
      rw [hm, Mtl_sum]
      have hL : ∑ a ∈ range (min k (m + 1)), (if a + 1 ≤ c + 1 then Sm k β (m - a) else 0) =
          ∑ a ∈ range (c + 1), if a ≤ m then Sm k β (m - a) else 0 := by
        rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
          add_zero, add_zero]
        apply sum_congr _ (fun _ _ => rfl)
        ext a
        simp only [mem_filter, mem_range]
        omega
      rw [hL]
      refine sum_congr rfl fun a ha => ?_
      simp only [mem_range] at ha
      by_cases h1 : a ≤ m
      · rw [if_pos h1]
        by_cases h2 : c + 1 - 1 - a ≤ d
        · rw [if_pos h2, Y, if_pos (by omega)]
          congr 1
          omega
        · rw [if_neg h2, Sm_eq_zero (by omega)]
      · rw [if_neg h1]
        split_ifs with h2
        · rw [Y_eq_zero (by omega)]
        · rfl
    · -- the matchings that skip the head part (deficit `c + 1`)
      by_cases h1 : c + 1 ≤ d
      · rw [if_pos h1, Y, if_pos (by omega)]
        rw [show s - (d - (c + 1)) = c + 1 + s - d by omega]
        rfl
      · rw [if_neg h1]
        exact Sm_eq_zero (by omega)
  · rw [Y_eq_zero (by simp only [List.sum_cons]; omega)]
    symm
    rw [Finset.sum_eq_zero, zero_add]
    · split_ifs
      · exact Y_eq_zero (by omega)
      · rfl
    · intro u hu
      simp only [mem_range] at hu
      split_ifs
      · exact Y_eq_zero (by omega)
      · rfl

lemma J_one' {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    J b k 1 = ∑ β ∈ comps k b, ∑ d ∈ range (k + 1), Y k β d := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  rw [J_one, Finset.sum_comm]
  refine sum_congr rfl fun β hβ => ?_
  have hsum := (mem_comps.1 hβ).1
  have key : ∑ α ∈ comps (c + 1) b, M α (b :: β) = Y (c + 1) ((c + 1) :: β) (c + 1) := by
    rw [Y, if_pos (by simp), List.sum_cons, hsum, show c + 1 + b - (c + 1) = b by omega, Sm]
    exact sum_congr rfl fun α hα => M_head α β b (c + 1) (head_ok hα)
  rw [key, Y_cons (Nat.lt_succ_self c), ← Finset.sum_range_reflect]
  refine sum_congr rfl fun u hu => ?_
  simp only [mem_range] at hu
  rw [if_pos (by omega)]
  congr 1
  omega

/-- Deficit-`d` generating function. -/
noncomputable def Gd (k d : ℕ) : PowerSeries R := gf R k (fun β => Y k β d)

lemma Gd_decomp (k d : ℕ) :
    Gd (R := R) k d = PowerSeries.C ((if d = 0 then 1 else 0 : ℕ) : R) +
      ∑ a ∈ range k, PowerSeries.X ^ (a + 1) *
        ∑ u ∈ range (a + 2), if u ≤ d then Gd k (d - u) else 0 := by
  rw [Gd, gf_decomp, Y_nil]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_range] at ha
  congr 1
  have : (fun β => Y k ((a + 1) :: β) d) =
      fun β => ∑ u ∈ range (a + 2), if u ≤ d then Y k β (d - u) else 0 := by
    funext β
    exact Y_cons ha β d
  rw [this, gf_sum]
  exact sum_congr rfl fun u _ => gf_ite _ _ _

lemma Gd_zero_mul (k : ℕ) : Gd (R := R) k 0 * (1 - Eser R k) = 1 := by
  have h := Gd_decomp (R := R) k 0
  have hin : ∀ a : ℕ, (∑ u ∈ range (a + 2), if u ≤ 0 then Gd (R := R) k (0 - u) else 0) =
      Gd k 0 := by
    intro a
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun u _ => if_neg (by omega))]
    simp
  simp_rw [hin] at h
  rw [← Finset.sum_mul, ← Eser] at h
  simp only [↓reduceIte, Nat.cast_one, map_one] at h
  linear_combination h

lemma Gd_succ_mul (k d : ℕ) :
    Gd (R := R) k (d + 1) * (1 - Eser R k) = ∑ a ∈ range k, PowerSeries.X ^ (a + 1) *
      ∑ u ∈ range (a + 1), if u ≤ d then Gd k (d - u) else 0 := by
  have h := Gd_decomp (R := R) k (d + 1)
  have hin : ∀ a : ℕ, (∑ u ∈ range (a + 2), if u ≤ d + 1 then Gd (R := R) k (d + 1 - u) else 0) =
      (∑ u ∈ range (a + 1), if u ≤ d then Gd k (d - u) else 0) + Gd k (d + 1) := by
    intro a
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, add_le_add_iff_right, zero_le, ↓reduceIte, Nat.sub_zero]
  simp_rw [hin, mul_add, Finset.sum_add_distrib] at h
  rw [← Finset.sum_mul, ← Eser] at h
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_zero, map_zero, zero_add] at h
  linear_combination h

/-! ### Polynomials `D_k`, `N_d` -/

/-- The coercion `R[X] → R⟦X⟧` as a ring homomorphism. -/
noncomputable abbrev toPS : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom

variable (R) in
/-- `D_k = 1 - x - ⋯ - x^k`. -/
noncomputable def Dp (k : ℕ) : Polynomial R := 1 - ∑ a ∈ range k, Polynomial.X ^ (a + 1)

variable (R) in
/-- `∏_{i=1}^k (1 - x^i)`. -/
noncomputable def Pp (k : ℕ) : Polynomial R := ∏ i ∈ range k, (1 - Polynomial.X ^ (i + 1))

lemma toPS_X : toPS (Polynomial.X : Polynomial R) = PowerSeries.X := Polynomial.coe_X

lemma toPS_Dp (k : ℕ) : toPS (Dp R k) = 1 - Eser R k := by
  simp [Dp, Eser, map_sub, map_sum, map_pow]

lemma toPS_Pp (k : ℕ) : toPS (Pp R k) = ∏ i ∈ range k, (1 - PowerSeries.X ^ (i + 1)) := by
  simp [Pp, map_prod, map_sub, map_pow]

variable (R) in
/-- `N_d` with `G_d · D_k^{d+1} = N_d`. -/
noncomputable def Np (k : ℕ) : ℕ → Polynomial R
  | 0 => 1
  | d + 1 => ∑ a ∈ range k, Polynomial.X ^ (a + 1) *
      ∑ u ∈ range (a + 1), if u ≤ d then Dp R k ^ u * Np k (d - u) else 0
termination_by d => d
decreasing_by omega

lemma Np_zero (k : ℕ) : Np R k 0 = 1 := by rw [Np]

lemma Np_succ (k d : ℕ) : Np R k (d + 1) = ∑ a ∈ range k, Polynomial.X ^ (a + 1) *
    ∑ u ∈ range (a + 1), if u ≤ d then Dp R k ^ u * Np R k (d - u) else 0 := by
  rw [Np]

lemma Gd_mul_pow (k : ℕ) : ∀ d, Gd (R := R) k d * toPS (Dp R k) ^ (d + 1) = toPS (Np R k d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    cases d with
    | zero => rw [zero_add, pow_one, toPS_Dp, Gd_zero_mul, Np_zero, map_one]
    | succ d =>
      calc Gd (R := R) k (d + 1) * toPS (Dp R k) ^ (d + 1 + 1)
          = (Gd k (d + 1) * (1 - Eser R k)) * toPS (Dp R k) ^ (d + 1) := by
            rw [toPS_Dp]; ring
        _ = ∑ a ∈ range k, toPS (Polynomial.X ^ (a + 1) *
              ∑ u ∈ range (a + 1), if u ≤ d then Dp R k ^ u * Np R k (d - u) else 0) := by
            rw [Gd_succ_mul, Finset.sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [map_mul, map_pow, toPS_X, mul_assoc, map_sum, Finset.sum_mul]
            congr 1
            refine sum_congr rfl fun u _ => ?_
            split_ifs with h
            · rw [map_mul, map_pow, ← ih (d - u) (by omega),
                show toPS (Dp R k) ^ (d + 1) = toPS (Dp R k) ^ u * toPS (Dp R k) ^ (d - u + 1) by
                  rw [← pow_add]; congr 1; omega]
              ring
            · simp
        _ = toPS (Np R k (d + 1)) := by rw [Np_succ, map_sum]

lemma Np_eval (k : ℕ) (ρ : R) (hρ : (Dp R k).eval ρ = 0) : ∀ d, (Np R k d).eval ρ = 1 := by
  have hE : ∑ a ∈ range k, ρ ^ (a + 1) = 1 := by
    have := hρ
    simp only [Dp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_X] at this
    linear_combination -this
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    cases d with
    | zero => rw [Np_zero, Polynomial.eval_one]
    | succ d =>
      rw [Np_succ, Polynomial.eval_finsetSum, ← hE]
      refine sum_congr rfl fun a _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Finset.sum_range_succ']
      rw [Finset.sum_eq_zero, zero_add, if_pos (Nat.zero_le _), pow_zero, one_mul,
        Nat.sub_zero, ih d (by omega), mul_one]
      intro u _
      split_ifs
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, hρ, zero_pow (Nat.succ_ne_zero _), zero_mul]
      · exact Polynomial.eval_zero

variable (R) in
/-- `N_k` with `(∑_b J(b,k,1) x^b) · D_k^{k+1} = N_k`. -/
noncomputable def NJ (k : ℕ) : Polynomial R :=
  ∑ d ∈ range (k + 1), Np R k d * Dp R k ^ (k - d)

lemma gf_J (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.mk (fun b => (J b k 1 : R)) = ∑ d ∈ range (k + 1), Gd k d := by
  have : PowerSeries.mk (fun b => (J b k 1 : R)) =
      gf R k (fun β => ∑ d ∈ range (k + 1), Y k β d) := by
    ext b
    rw [PowerSeries.coeff_mk, gf, PowerSeries.coeff_mk, J_one' hk]
  rw [this, gf_sum]
  rfl

lemma J_mul_pow (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.mk (fun b => (J b k 1 : R)) * toPS (Dp R k ^ (k + 1)) = toPS (NJ R k) := by
  rw [gf_J k hk, Finset.sum_mul, NJ, map_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [mem_range] at hd
  rw [map_pow, map_mul, map_pow, ← Gd_mul_pow,
    show toPS (Dp R k) ^ (k + 1) = toPS (Dp R k) ^ (d + 1) * toPS (Dp R k) ^ (k - d) by
      rw [← pow_add]; congr 1; omega]
  ring

lemma NJ_eval (k : ℕ) (ρ : R) (hρ : (Dp R k).eval ρ = 0) : (NJ R k).eval ρ = 1 := by
  rw [NJ, Polynomial.eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [Polynomial.eval_mul, Np_eval k ρ hρ, Nat.sub_self, pow_zero, Polynomial.eval_one,
      mul_one]
  · intro d hd
    simp only [mem_range] at hd
    rw [Polynomial.eval_mul, Polynomial.eval_pow, hρ, zero_pow (by omega), mul_zero]

/-! ## The positive roots `ρ_k` of `D_k` -/

lemma Dp_eval (k : ℕ) (x : ℝ) : (Dp ℝ k).eval x = 1 - ∑ a ∈ range k, x ^ (a + 1) := by
  simp [Dp, Polynomial.eval_finsetSum]

lemma exists_root (k : ℕ) (hk : 1 ≤ k) : ∃ x : ℝ, 0 < x ∧ (Dp ℝ k).eval x = 0 := by
  have hc : ContinuousOn (fun x => (Dp ℝ k).eval x) (Set.Icc 0 1) :=
    (Polynomial.continuous _).continuousOn
  have h0 : (Dp ℝ k).eval 0 = 1 := by simp [Dp_eval]
  have h1 : (Dp ℝ k).eval 1 = 1 - k := by simp [Dp_eval]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ Set.Icc ((Dp ℝ k).eval 1) ((Dp ℝ k).eval 0) by
      rw [h0, h1]; constructor <;> linarith)
  refine ⟨x, lt_of_le_of_ne hx.1 fun h => ?_, hx0⟩
  rw [← h] at hx0
  simp only [h0] at hx0
  norm_num at hx0

lemma root_lt {j k : ℕ} (hjk : j < k) {x : ℝ} (hx : 0 < x) (hj : (Dp ℝ j).eval x = 0) :
    (Dp ℝ k).eval x ≠ 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + (t + 1) := ⟨k - j - 1, by omega⟩
  rw [Dp_eval, Finset.sum_range_add]
  rw [Dp_eval] at hj
  have : 0 < ∑ i ∈ range (t + 1), x ^ (j + i + 1) :=
    Finset.sum_pos (fun i _ => pow_pos hx _) ⟨0, by simp⟩
  intro h
  linarith

lemma root_unique {j k : ℕ} {x : ℝ} (hx : 0 < x) (hj : (Dp ℝ j).eval x = 0)
    (hk : (Dp ℝ k).eval x = 0) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact absurd hk (root_lt h hx hj)
  · exact h
  · exact absurd hj (root_lt h hx hk)

/-! ## Coefficient extraction (Lemma A) -/

/-- If `Q * G = P` in `R⟦X⟧` with `Q ≠ 0` and the coefficients of `P, Q` in a subring `S`,
then `H^{j+1} · [X^j] G ∈ S` for the lowest nonzero coefficient `H` of `Q`. -/
lemma elim {S : Subring R} {Q G P : PowerSeries R} (hQ : Q ≠ 0)
    (hQS : ∀ n, PowerSeries.coeff n Q ∈ S) (hPS : ∀ n, PowerSeries.coeff n P ∈ S)
    (h : Q * G = P) :
    ∃ m, PowerSeries.coeff m Q ≠ 0 ∧
      ∀ j, PowerSeries.coeff m Q ^ (j + 1) * PowerSeries.coeff j G ∈ S := by
  classical
  have hex : ∃ m, PowerSeries.coeff m Q ≠ 0 := by
    by_contra hc
    exact hQ (PowerSeries.ext fun n => by
      rw [map_zero]
      exact not_not.1 fun h => hc ⟨n, h⟩)
  set m := Nat.find hex with hm_def
  have hm : PowerSeries.coeff m Q ≠ 0 := Nat.find_spec hex
  have hlt : ∀ i < m, PowerSeries.coeff i Q = 0 := fun i hi => by
    by_contra hc
    exact Nat.find_min hex hi hc
  refine ⟨m, hm, ?_⟩
  set H := PowerSeries.coeff m Q
  have hH : H ∈ S := hQS m
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have key : PowerSeries.coeff (m + j) P = H * PowerSeries.coeff j G +
        ∑ t ∈ range j, PowerSeries.coeff (m + (t + 1)) Q * PowerSeries.coeff (j - (t + 1)) G := by
      rw [← h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a Q * PowerSeries.coeff b G)]
      rw [Nat.succ_eq_add_one, show m + j + 1 = m + (j + 1) by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun i hi => by rw [hlt i (by simpa using hi), zero_mul]), zero_add,
        Finset.sum_range_succ', add_comm]
      congr 1
      · simp [H]
      · refine sum_congr rfl fun t ht => ?_
        rw [show m + j - (m + (t + 1)) = j - (t + 1) by omega]
    have e : H ^ (j + 1) * PowerSeries.coeff j G = H ^ j * PowerSeries.coeff (m + j) P -
        ∑ t ∈ range j, PowerSeries.coeff (m + (t + 1)) Q * H ^ t *
          (H ^ (j - (t + 1) + 1) * PowerSeries.coeff (j - (t + 1)) G) := by
      rw [key, mul_add, Finset.mul_sum]
      have : ∀ t ∈ range j, H ^ j * (PowerSeries.coeff (m + (t + 1)) Q *
          PowerSeries.coeff (j - (t + 1)) G) = PowerSeries.coeff (m + (t + 1)) Q * H ^ t *
          (H ^ (j - (t + 1) + 1) * PowerSeries.coeff (j - (t + 1)) G) := by
        intro t ht
        simp only [mem_range] at ht
        rw [show H ^ j = H ^ t * H ^ (j - (t + 1) + 1) by rw [← pow_add]; congr 1; omega]
        ring
      rw [sum_congr rfl this]
      ring
    rw [e]
    refine S.sub_mem (S.mul_mem (S.pow_mem hH j) (hPS _)) (S.sum_mem fun t ht => ?_)
    simp only [mem_range] at ht
    exact S.mul_mem (S.mul_mem (hQS _) (S.pow_mem hH t)) (ih _ (by omega))

lemma coeff_finSuccEquiv_coe (n : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℝ) (m : ℕ) :
    PowerSeries.coeff m (MvPowerSeries.finSuccEquiv ℝ n (Q : MvPowerSeries (Fin (n + 1)) ℝ)) =
      ((Polynomial.coeff (MvPolynomial.finSuccEquiv ℝ n Q) m : MvPolynomial (Fin n) ℝ) :
        MvPowerSeries (Fin n) ℝ) := by
  ext x
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    MvPolynomial.finSuccEquiv_coeff_coeff]

/-- One elimination step: from `Q * G = P` in `n + 1` variables to the slices in `n`
variables. -/
lemma stage (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) ℝ) (hQ : Q ≠ 0)
    (G : MvPowerSeries (Fin (n + 1)) ℝ) (h : (Q : MvPowerSeries (Fin (n + 1)) ℝ) * G = P) :
    ∃ Hq : MvPolynomial (Fin n) ℝ, Hq ≠ 0 ∧ ∀ j, ∃ A : MvPolynomial (Fin n) ℝ,
      (Hq : MvPowerSeries (Fin n) ℝ) ^ (j + 1) *
        PowerSeries.coeff j (MvPowerSeries.finSuccEquiv ℝ n G) = A := by
  have h' : MvPowerSeries.finSuccEquiv ℝ n (Q : MvPowerSeries (Fin (n + 1)) ℝ) *
      MvPowerSeries.finSuccEquiv ℝ n G = MvPowerSeries.finSuccEquiv ℝ n P := by
    rw [← map_mul, h]
  have hQ' : MvPowerSeries.finSuccEquiv ℝ n (Q : MvPowerSeries (Fin (n + 1)) ℝ) ≠ 0 := by
    intro h0
    apply hQ
    rw [← MvPolynomial.coe_eq_zero_iff]
    exact (MvPowerSeries.finSuccEquiv ℝ n).injective
      (h0.trans (map_zero (MvPowerSeries.finSuccEquiv ℝ n)).symm)
  have mem : ∀ (T : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ),
      PowerSeries.coeff i (MvPowerSeries.finSuccEquiv ℝ n (T : MvPowerSeries (Fin (n + 1)) ℝ)) ∈
        (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := ℝ)).range := by
    intro T i
    exact ⟨_, (coeff_finSuccEquiv_coe n T i).symm⟩
  obtain ⟨m, hm, hj⟩ := elim hQ' (mem Q) (mem P) h'
  refine ⟨(MvPolynomial.finSuccEquiv ℝ n Q).coeff m, fun h0 => hm ?_, fun j => ?_⟩
  · rw [coeff_finSuccEquiv_coe, h0, MvPolynomial.coe_zero]
  · obtain ⟨A, hA⟩ := hj j
    exact ⟨A, by rw [← coeff_finSuccEquiv_coe]; exact hA.symm⟩

lemma tri_to_bi (c : ℕ → ℕ → ℕ → ℕ) (hr : IsRationalMv (ser3 c)) :
    IsRationalMv (ser2 fun b k => c b k 1) := by
  obtain ⟨P, Q, hQ, h⟩ := hr
  obtain ⟨Hq, hH, hA⟩ := stage 2 P Q hQ _ h
  obtain ⟨A, hA1⟩ := hA 1
  refine ⟨A, Hq ^ (1 + 1), pow_ne_zero _ hH, ?_⟩
  rw [MvPolynomial.coe_pow, ← hA1]
  congr 1
  ext x
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, coeff_ser2, coeff_ser3]
  show (c (x 1) (x 0) 1 : ℝ) = c ((Finsupp.cons 1 x) (Fin.succ 1))
    ((Finsupp.cons 1 x) (Fin.succ 0)) ((Finsupp.cons 1 x) 0)
  rw [Finsupp.cons_succ, Finsupp.cons_succ, Finsupp.cons_zero]

/-- `MvPowerSeries (Fin 1) ℝ → ℝ⟦X⟧`. -/
noncomputable def psi : MvPowerSeries (Fin 1) ℝ →+* PowerSeries ℝ :=
  (PowerSeries.map (MvPowerSeries.constantCoeff (σ := Fin 0) (R := ℝ))).comp
    (MvPowerSeries.finSuccEquiv ℝ 0).toRingHom

/-- `MvPolynomial (Fin 1) ℝ → ℝ[X]`. -/
noncomputable def toPoly : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
  (Polynomial.mapRingHom (MvPolynomial.constantCoeff (σ := Fin 0) (R := ℝ))).comp
    (MvPolynomial.finSuccEquiv ℝ 0).toRingHom

lemma coeff_psi (φ : MvPowerSeries (Fin 1) ℝ) (b : ℕ) :
    PowerSeries.coeff b (psi φ) = MvPowerSeries.coeff (Finsupp.cons b 0) φ := by
  rw [psi, RingHom.comp_apply, PowerSeries.coeff_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact MvPowerSeries.coeff_coeff_finSuccEquiv _

lemma psi_coe (p : MvPolynomial (Fin 1) ℝ) :
    psi (p : MvPowerSeries (Fin 1) ℝ) = (toPoly p : PowerSeries ℝ) := by
  ext b
  rw [coeff_psi, MvPolynomial.coeff_coe, Polynomial.coeff_coe, toPoly, RingHom.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact (MvPolynomial.finSuccEquiv_coeff_coeff _ _ _).symm

lemma toPoly_injective : Function.Injective toPoly := by
  have hcc : Function.Injective (MvPolynomial.constantCoeff (σ := Fin 0) (R := ℝ)) := by
    intro p q h
    ext m
    rw [Subsingleton.elim m 0]
    exact h
  exact (Polynomial.map_injective _ hcc).comp (MvPolynomial.finSuccEquiv ℝ 0).injective

lemma bi_slices (c : ℕ → ℕ → ℕ) (hr : IsRationalMv (ser2 c)) :
    ∃ h : Polynomial ℝ, h ≠ 0 ∧ ∀ k, ∃ e : ℕ, ∃ A : Polynomial ℝ,
      toPS h ^ e * PowerSeries.mk (fun b => (c b k : ℝ)) = toPS A := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hr
  obtain ⟨Hq, hH, hA⟩ := stage 1 P Q hQ _ hPQ
  refine ⟨toPoly Hq, fun h0 => hH (toPoly_injective (h0.trans (map_zero toPoly).symm)),
    fun k => ?_⟩
  obtain ⟨A, hA⟩ := hA k
  refine ⟨k + 1, toPoly A, ?_⟩
  have := congrArg psi hA
  rw [map_mul, map_pow, psi_coe, psi_coe] at this
  refine Eq.trans ?_ this
  congr 1
  ext b
  rw [coeff_psi, MvPowerSeries.coeff_coeff_finSuccEquiv, PowerSeries.coeff_mk, coeff_ser2]
  show (c b k : ℝ) = c ((Finsupp.cons k (Finsupp.cons b 0)) (Fin.succ 0))
    ((Finsupp.cons k (Finsupp.cons b 0)) 0)
  rw [Finsupp.cons_succ, Finsupp.cons_zero, Finsupp.cons_zero]

/-- A common denominator `h` vanishes at every `ρ_k`, hence `h = 0`. -/
lemma final (F : ℕ → PowerSeries ℝ) (W N : ℕ → Polynomial ℝ) (ρ : ℕ → ℝ)
    (hρ : Function.Injective ρ) (hFW : ∀ k, F k * toPS (W k) = toPS (N k))
    (hW : ∀ k, (W k).eval (ρ k) = 0) (hN : ∀ k, (N k).eval (ρ k) ≠ 0) (h : Polynomial ℝ)
    (hA : ∀ k, ∃ e : ℕ, ∃ A : Polynomial ℝ, toPS h ^ e * F k = toPS A) : h = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hρ)
  rintro _ ⟨k, rfl⟩
  obtain ⟨e, A, hA⟩ := hA k
  have hpoly : h ^ e * N k = A * W k := by
    apply Polynomial.coe_injective
    change toPS (h ^ e * N k) = toPS (A * W k)
    rw [map_mul, map_mul, map_pow, ← hFW, ← hA]
    ring
  have hev := congrArg (Polynomial.eval (ρ k)) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, hW, mul_zero] at hev
  show Polynomial.IsRoot h (ρ k)
  rw [Polynomial.IsRoot.def]
  by_contra hne
  exact mul_ne_zero (pow_ne_zero _ hne) (hN k) hev

/-! ## Main theorems -/

/-- The bivariate series `∑ J₀(b,k,1) x^b y^k` is not rational. -/
theorem J0_bivar_not_rational : ¬ IsRationalMv J0bi := by
  intro hr
  obtain ⟨h, hh, hA⟩ := bi_slices (fun b k => J0 b k 1) hr
  choose ρ hρpos hρ using fun k : ℕ => exists_root (k + 1) (by omega)
  apply hh
  refine final (fun k => PowerSeries.mk fun b => (J0 b (k + 1) 1 : ℝ))
    (fun k => Dp ℝ (k + 1) * Pp ℝ (k + 1)) (fun _ => 1) ρ ?_ ?_ ?_ ?_ h (fun k => hA (k + 1))
  · intro i j hij
    have := root_unique (hρpos i) (hρ i) (hij ▸ hρ j)
    omega
  · intro k
    rw [map_one, map_mul, toPS_Dp, toPS_Pp, mul_comm]
    exact J0_gf_general (k + 1)
  · intro k
    rw [Polynomial.eval_mul, hρ k, zero_mul]
  · intro k
    rw [Polynomial.eval_one]
    exact one_ne_zero

/-- **Problem 6.3: no.** `∑ J₀(b,k,ℓ) x^b y^k z^ℓ` is not a rational function. -/
theorem J0_trivar_not_rational : ¬ IsRationalMv J0tri :=
  fun hr => J0_bivar_not_rational (tri_to_bi J0 hr)

/-- The bivariate series `∑ J(b,k,1) x^b y^k` is not rational. -/
theorem J_bivar_not_rational : ¬ IsRationalMv Jbi := by
  intro hr
  obtain ⟨h, hh, hA⟩ := bi_slices (fun b k => J b k 1) hr
  choose ρ hρpos hρ using fun k : ℕ => exists_root (k + 1) (by omega)
  apply hh
  refine final (fun k => PowerSeries.mk fun b => (J b (k + 1) 1 : ℝ))
    (fun k => Dp ℝ (k + 1) ^ (k + 1 + 1)) (fun k => NJ ℝ (k + 1)) ρ ?_ ?_ ?_ ?_ h
    (fun k => hA (k + 1))
  · intro i j hij
    have := root_unique (hρpos i) (hρ i) (hij ▸ hρ j)
    omega
  · intro k
    exact J_mul_pow (k + 1) (by omega)
  · intro k
    rw [Polynomial.eval_pow, hρ k, zero_pow (by omega)]
  · intro k
    rw [NJ_eval (k + 1) (ρ k) (hρ k)]
    exact one_ne_zero

/-- **Problem 6.1: no.** `∑ J(b,k,ℓ) x^b y^k z^ℓ` is not a rational function. -/
theorem J_trivar_not_rational : ¬ IsRationalMv Jtri :=
  fun hr => J_bivar_not_rational (tri_to_bi J hr)

end ChoJuggling
