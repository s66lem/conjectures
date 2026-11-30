import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Jani–Kaneria: absolute mean graceful shadow graphs of odd cycles

J. H. Jani and V. J. Kaneria, *Absolute mean graceful labeling of various m-shadow and
m-splitting related graphs*, Utilitas Math. 127 (2026) 93–104, doi:10.61091/um127-06.
Section 3 asks whether `Spl_m(C_{2k+1})` and `D_m(C_{2k+1})` have absolute mean graceful (AMG)
labelings. We show that `D_4(C_3)` has none, so the answer for the shadow graphs is negative,
while `D_2(C_3)`, `D_3(C_3)` and `D_2(C_5)` are AMG.

Since `D_m(C_3) = K_{m,m,m}`, the negative result is about `K_{4,4,4}`, with `q = 48` edges.
Shifting labels by `48` gives values in `[0, 96]`. The search `search` assigns the edge labels
`48, 47, …, 1` in turn. The edge with the largest unused label `L` has either one placed end
(the new end is in the bitmask `allowed s p &&& forb (dl L) (rl L) (s.cross p)`) or two new
ends `v < v + d` with `d ∈ {2L - 1, 2L}`. Used labels are stored as a bitmask `D` over
differences (bit `d` set iff label `⌈d/2⌉` is used, bit `0` blocks equal values) and its
mirror image `R` (bit `96 - d`), so the set of values forbidden next to a placed `w` is
`spread D R w`. `search_complete` shows that every AMG labeling, normalised by part renaming
and negation, makes `search` succeed from one of two initial states. The kernel evaluates
`search` to `false` on both, split into the lemmas `n*` over literal states.
-/

namespace JaniKaneriaAMGShadow

open SimpleGraph

/-! ## Definitions (Jani–Kaneria, §1) -/

/-- The cycle `C_n` on `Fin n`: distinct `i, j` are adjacent iff they are consecutive mod `n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (cycleGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)))

/-- Definition 1.5: the `m`-shadow graph `D_m(G)`. It has `m` copies of `G`, and `(i, u)` is
adjacent to `(j, v)` iff `u ~ v` in `G`, for all copies `i, j`. So `D_m(C_3) = K_{m,m,m}`. -/
def shadowGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m × V) where
  Adj x y := G.Adj x.2 y.2
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.irrefl h⟩

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    DecidableRel (shadowGraph G m).Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.2 y.2))

/-- The induced edge label `f*(uv) = ⌈|f(u) - f(v)| / 2⌉ = (|f(u) - f(v)| + 1) / 2`. -/
def edgeLabel {V : Type*} (f : V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v => (|f u - f v| + 1) / 2, fun u v => by dsimp only; rw [abs_sub_comm]⟩

/-- Definition 1.1: `f` is an absolute mean graceful labeling of `G` with `q = |E(G)|` edges:
`f : V → {0, ±1, …, ±q}` is injective and the edge labels are exactly `1, …, q`. -/
def IsAMG {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℤ) : Prop :=
  Function.Injective f ∧ (∀ v, |f v| ≤ (G.edgeFinset.card : ℤ)) ∧
    Set.BijOn (edgeLabel f) (G.edgeFinset : Set (Sym2 V))
      (Finset.Icc (1 : ℤ) (G.edgeFinset.card : ℤ) : Set ℤ)

/-- `G` has an absolute mean graceful labeling. -/
def HasAMG {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ f, IsAMG G f

/-- A finite check for `IsAMG`, used for the explicit witnesses. -/
theorem isAMG_of_check {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℤ) (h1 : Function.Injective f)
    (h2 : ∀ v, |f v| ≤ (G.edgeFinset.card : ℤ))
    (h3 : G.edgeFinset.image (edgeLabel f) = Finset.Icc (1 : ℤ) (G.edgeFinset.card : ℤ)) :
    IsAMG G f := by
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro e he
    have : edgeLabel f e ∈ G.edgeFinset.image (edgeLabel f) := Finset.mem_image_of_mem _ he
    rw [h3] at this
    exact this
  · have hc : (G.edgeFinset.image (edgeLabel f)).card = G.edgeFinset.card := by
      rw [h3, Int.card_Icc]; simp
    exact Finset.card_image_iff.mp hc
  · intro y hy
    have : y ∈ G.edgeFinset.image (edgeLabel f) := by rw [h3]; exact hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp this
    exact ⟨e, he, rfl⟩

/-! ## Positive cases -/

/-- `D_2(C_3) = K_{2,2,2}` is AMG. -/
theorem D2_C3_hasAMG : HasAMG (shadowGraph (cycleGraph 3) 2) :=
  ⟨fun x => ![![-12, 5, 9], ![-4, 7, 12]] x.1 x.2,
    isAMG_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `D_3(C_3) = K_{3,3,3}` is AMG. -/
theorem D3_C3_hasAMG : HasAMG (shadowGraph (cycleGraph 3) 3) :=
  ⟨fun x => ![![-27, -25, -2], ![7, -23, 19], ![13, -20, 27]] x.1 x.2,
    isAMG_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `D_2(C_5)` is AMG. -/
theorem D2_C5_hasAMG : HasAMG (shadowGraph (cycleGraph 5) 2) :=
  ⟨fun x => ![![-20, -19, 4, 13, -15], ![20, 17, -12, 19, 1]] x.1 x.2,
    isAMG_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ## The search on `K_{4,4,4}` with values shifted to `[0, 96]`

The kernel evaluates the search. It runs fastest on direct `Nat.*` calls (GMP-backed, with no
instance unfolding) and on `cond`, so the hot functions use them. Each has a `rfl` lemma
restating it in the usual notation for the proofs.
-/

/-- Edge label of two shifted values. -/
def lab (a b : ℕ) : ℕ := Nat.div (Nat.add (Nat.add (Nat.sub a b) (Nat.sub b a)) 1) 2

theorem lab_eq (a b : ℕ) : lab a b = (a - b + (b - a) + 1) / 2 := rfl

/-- Difference bits `2l - 1, 2l` of label `l`. -/
def dl (l : ℕ) : ℕ := Nat.shiftLeft 3 (Nat.sub (Nat.mul 2 l) 1)

theorem dl_eq (l : ℕ) : dl l = 3 <<< (2 * l - 1) := rfl

/-- Mirror image of `dl l`: bits `96 - 2l, 97 - 2l`. -/
def rl (l : ℕ) : ℕ := Nat.shiftLeft 3 (Nat.sub 96 (Nat.mul 2 l))

theorem rl_eq (l : ℕ) : rl l = 3 <<< (96 - 2 * l) := rfl

/-- Values `v` with `|v - w|` a set bit of `D`, given the mirror `R` of `D`. -/
def spread (D R w : ℕ) : ℕ := Nat.lor (Nat.shiftLeft D w) (Nat.shiftRight R (Nat.sub 96 w))

theorem spread_eq (D R w : ℕ) : spread D R w = (D <<< w) ||| (R >>> (96 - w)) := rfl

/-- `Nat.testBit` through direct `Nat.*` calls. -/
def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  show Nat.beq (m >>> n % 2) 1 = _
  rcases Nat.mod_two_eq_zero_or_one (m >>> n) with h | h <;> rw [h] <;> rfl

/-- Search state: placed values of the three parts, used differences `D`, mirror `R`. -/
structure St where
  p0 : List ℕ
  p1 : List ℕ
  p2 : List ℕ
  D : ℕ
  R : ℕ
  deriving DecidableEq

def St.part (s : St) : Fin 3 → List ℕ
  | 0 => s.p0
  | 1 => s.p1
  | 2 => s.p2

def St.cross (s : St) : Fin 3 → List ℕ
  | 0 => s.p1 ++ s.p2
  | 1 => s.p0 ++ s.p2
  | 2 => s.p0 ++ s.p1

def St.push (s : St) (v D R : ℕ) : Fin 3 → St
  | 0 => ⟨v :: s.p0, s.p1, s.p2, D, R⟩
  | 1 => ⟨s.p0, v :: s.p1, s.p2, D, R⟩
  | 2 => ⟨s.p0, s.p1, v :: s.p2, D, R⟩

/-- `force n k = k n`; matching on `n` makes the kernel evaluate `n` once (kernel reduction is
lazy, so an unevaluated argument would otherwise be recomputed at each use). -/
def force {α : Sort _} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Sort _} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- Record the labels `lab v w`, `w ∈ ws`; fails if one is used or two coincide. -/
def addLabs (v : ℕ) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], D, R => some (D, R)
  | w :: ws, D, R => force (lab v w) fun l =>
    cond (tb D (Nat.mul 2 l)) none (addLabs v ws (Nat.lor D (dl l)) (Nat.lor R (rl l)))

/-- Place value `v` in part `0`, `1` or `2` (each part has `4` vertices). -/
def add0 (s : St) (v : ℕ) : Option St :=
  cond (Nat.blt s.p0.length 4)
    (match addLabs v (s.p1 ++ s.p2) s.D s.R with
      | some (D, R) => force D fun D => force R fun R => some ⟨v :: s.p0, s.p1, s.p2, D, R⟩
      | none => none) none

def add1 (s : St) (v : ℕ) : Option St :=
  cond (Nat.blt s.p1.length 4)
    (match addLabs v (s.p0 ++ s.p2) s.D s.R with
      | some (D, R) => force D fun D => force R fun R => some ⟨s.p0, v :: s.p1, s.p2, D, R⟩
      | none => none) none

def add2 (s : St) (v : ℕ) : Option St :=
  cond (Nat.blt s.p2.length 4)
    (match addLabs v (s.p0 ++ s.p1) s.D s.R with
      | some (D, R) => force D fun D => force R fun R => some ⟨s.p0, s.p1, v :: s.p2, D, R⟩
      | none => none) none

def addV (s : St) : Fin 3 → ℕ → Option St
  | 0 => add0 s
  | 1 => add1 s
  | 2 => add2 s

theorem addV_eq (s : St) (p : Fin 3) (v : ℕ) : addV s p v =
    cond (Nat.blt (s.part p).length 4)
      (match addLabs v (s.cross p) s.D s.R with
        | some (D, R) => force D fun D => force R fun R => some (s.push v D R p)
        | none => none) none := by
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

def forb (D R : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.lor (spread D R w) (forb D R ws)

theorem forb_cons (D R w : ℕ) (ws : List ℕ) : forb D R (w :: ws) = spread D R w ||| forb D R ws :=
  rfl

theorem forb_append (D R : ℕ) (l₁ l₂ : List ℕ) :
    forb D R (l₁ ++ l₂) = Nat.lor (forb D R l₁) (forb D R l₂) := by
  induction l₁ with
  | nil => exact (Nat.zero_or _).symm
  | cons w ws ih =>
    rw [List.cons_append, forb_cons, forb_cons, ih]
    exact (Nat.or_assoc _ _ _).symm

/-- The complement of `F` within `[0, 96]`. -/
def allowedOf (F : ℕ) : ℕ := Nat.xor (2 ^ 97 - 1) (Nat.land F (2 ^ 97 - 1))

/-- Values in `[0, 96]` whose labels to the placed vertices of the other parts are unused. -/
def allowed (s : St) (p : Fin 3) : ℕ := allowedOf (forb s.D s.R (s.cross p))

theorem allowed_0 (s : St) :
    allowed s 0 = allowedOf (Nat.lor (forb s.D s.R s.p1) (forb s.D s.R s.p2)) :=
  congrArg allowedOf (forb_append _ _ _ _)

theorem allowed_1 (s : St) :
    allowed s 1 = allowedOf (Nat.lor (forb s.D s.R s.p0) (forb s.D s.R s.p2)) :=
  congrArg allowedOf (forb_append _ _ _ _)

theorem allowed_2 (s : St) :
    allowed s 2 = allowedOf (Nat.lor (forb s.D s.R s.p0) (forb s.D s.R s.p1)) :=
  congrArg allowedOf (forb_append _ _ _ _)

/-- The set bits of `M` in `[off, off + 2^k)`, in increasing order. -/
def bitsOf (M : ℕ) : ℕ → ℕ → List ℕ
  | 0, off => cond (tb M off) [off] []
  | k + 1, off =>
    cond (Nat.beq (Nat.mod (Nat.shiftRight M off) (Nat.pow 2 (Nat.pow 2 (k + 1)))) 0) []
      (bitsOf M k off ++ bitsOf M k (Nat.add off (Nat.pow 2 k)))

/-- The set bits of `M` below `128`. -/
def bits (M : ℕ) : List ℕ := force M fun M => bitsOf M 7 0

/-- New vertices `v ∈ M`, added by `f`. -/
def one (M : ℕ) (f : ℕ → Option St) : List St := (bits M).filterMap fun v => force v f

/-- New pairs `v ∈ A`, `v + d ∈ B`, added by `f` and then `g`. -/
def two (A B d : ℕ) (f : ℕ → Option St) (g : St → ℕ → Option St) : List St :=
  (bits (Nat.land A (Nat.shiftRight B d))).filterMap fun v =>
    force v fun v => (f v).bind fun s1 => g s1 (Nat.add v d)

/-- All candidate children, from the masks `a_p = allowed s p`, the masks `n_p` of values at
label distance from a placed vertex outside `p`, and the differences `d₁ = 2L - 1`, `d₂ = 2L`. -/
def body (s : St) (a0 a1 a2 n0 n1 n2 d1 d2 : ℕ) : List St :=
  one (Nat.land a0 n0) (add0 s) ++ (one (Nat.land a1 n1) (add1 s) ++
  (one (Nat.land a2 n2) (add2 s) ++
  (two a0 a1 d1 (add0 s) add1 ++ (two a0 a1 d2 (add0 s) add1 ++
  (two a0 a2 d1 (add0 s) add2 ++ (two a0 a2 d2 (add0 s) add2 ++
  (two a1 a0 d1 (add1 s) add0 ++ (two a1 a0 d2 (add1 s) add0 ++
  (two a1 a2 d1 (add1 s) add2 ++ (two a1 a2 d2 (add1 s) add2 ++
  (two a2 a0 d1 (add2 s) add0 ++ (two a2 a0 d2 (add2 s) add0 ++
  (two a2 a1 d1 (add2 s) add1 ++ two a2 a1 d2 (add2 s) add1)))))))))))))

/-- States realising label `L`: one new vertex next to a placed one, or two new vertices. -/
def children (L : ℕ) (s : St) : List St :=
  force (forb s.D s.R s.p0) fun x0 => force (forb s.D s.R s.p1) fun x1 =>
  force (forb s.D s.R s.p2) fun x2 =>
  force (forb (dl L) (rl L) s.p0) fun y0 => force (forb (dl L) (rl L) s.p1) fun y1 =>
  force (forb (dl L) (rl L) s.p2) fun y2 =>
  body s (allowedOf (Nat.lor x1 x2)) (allowedOf (Nat.lor x0 x2)) (allowedOf (Nat.lor x0 x1))
    (Nat.lor y1 y2) (Nat.lor y0 y2) (Nat.lor y0 y1) (Nat.sub (Nat.mul 2 L) 1) (Nat.mul 2 L)

theorem children_eq (L : ℕ) (s : St) : children L s =
    body s (allowedOf (Nat.lor (forb s.D s.R s.p1) (forb s.D s.R s.p2)))
      (allowedOf (Nat.lor (forb s.D s.R s.p0) (forb s.D s.R s.p2)))
      (allowedOf (Nat.lor (forb s.D s.R s.p0) (forb s.D s.R s.p1)))
      (Nat.lor (forb (dl L) (rl L) s.p1) (forb (dl L) (rl L) s.p2))
      (Nat.lor (forb (dl L) (rl L) s.p0) (forb (dl L) (rl L) s.p2))
      (Nat.lor (forb (dl L) (rl L) s.p0) (forb (dl L) (rl L) s.p1))
      (Nat.sub (Nat.mul 2 L) 1) (Nat.mul 2 L) := by
  simp only [children, force_eq]

/-- Realise the labels `L, L - 1, …, 1` in turn. -/
def search : ℕ → St → Bool
  | 0, _ => true
  | L + 1, s =>
    cond (tb s.D (2 * (L + 1))) (search L s) ((children (L + 1) s).any fun c => search L c)

theorem search_succ (L : ℕ) (s : St) : search (L + 1) s =
    if s.D.testBit (2 * (L + 1)) then search L s
    else (children (L + 1) s).any fun c => search L c := by
  show cond _ _ _ = _
  rw [tb_eq, cond_eq_ite]

theorem search_down (L : ℕ) (s : St) :
    ∀ a, (∀ j < a, s.D.testBit (2 * (L + 2 + j)) = true) → search (L + 1 + a) s = search (L + 1) s
  | 0, _ => rfl
  | a + 1, h => by
    have hb : s.D.testBit (2 * (L + 1 + a + 1)) = true := by
      rw [show L + 1 + a + 1 = L + 2 + a by omega]; exact h a (by omega)
    rw [show L + 1 + (a + 1) = (L + 1 + a) + 1 by omega, search_succ, if_pos hb]
    exact search_down L s a fun j hj => h j (by omega)

/-- Tree step used by the lemmas `n*`. -/
theorem node (a L : ℕ) (s : St) (cs : List St)
    (h1 : ∀ j < a - (L + 1), s.D.testBit (2 * (L + 2 + j)) = true) (hab : L + 1 ≤ a)
    (h2 : s.D.testBit (2 * (L + 1)) = false) (h3 : children (L + 1) s = cs) :
    search a s = cs.any fun c => search L c := by
  have := search_down L s (a - (L + 1)) h1
  rw [show L + 1 + (a - (L + 1)) = a by omega] at this
  have hn : ¬ s.D.testBit (2 * (L + 1)) = true := by simp [h2]
  rw [this, search_succ, if_neg hn, h3]

/-! ## Bit lemmas -/

theorem testBit_three (i : ℕ) : (3 : ℕ).testBit i = true ↔ i = 0 ∨ i = 1 := by
  rcases i with _ | _ | i
  · decide
  · decide
  · have : (3 : ℕ) < 2 ^ (i + 1 + 1) :=
      lt_of_lt_of_le (by norm_num : (3 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this, Bool.false_eq_true, false_iff]; omega

theorem testBit_three_shiftLeft (a j : ℕ) : (3 <<< a).testBit j = true ↔ j = a ∨ j = a + 1 := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_three]; omega

/-- `D` records the label set `S` over differences in `[0, 96]`; `R` is its mirror image. -/
def DInv (D R : ℕ) (S : ℕ → Prop) : Prop :=
  (∀ d, D.testBit d = true ↔ d ≤ 96 ∧ S ((d + 1) / 2)) ∧
    ∀ j, R.testBit j = true ↔ j ≤ 96 ∧ D.testBit (96 - j) = true

theorem DInv.congr {D R : ℕ} {S S' : ℕ → Prop} (h : DInv D R S) (e : ∀ l, S l ↔ S' l) :
    DInv D R S' :=
  ⟨fun d => by rw [h.1, e], h.2⟩

theorem testBit_spread {D R w : ℕ} (hR : ∀ j, R.testBit j = true ↔ j ≤ 96 ∧ D.testBit (96 - j) = true)
    (hw : w ≤ 96) (v : ℕ) : (spread D R w).testBit v = true ↔ D.testBit (v - w + (w - v)) = true := by
  rw [spread_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq, hR]
  rcases le_or_gt w v with h | h
  · rw [show v - w + (w - v) = v - w by omega]
    constructor
    · rintro (⟨-, h'⟩ | ⟨h1, h'⟩)
      · exact h'
      · rwa [show 96 - (96 - w + v) = v - w by omega] at h'
    · exact fun h' => Or.inl ⟨h, h'⟩
  · rw [show v - w + (w - v) = w - v by omega, show 96 - (96 - w + v) = w - v by omega]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h'⟩)
      · omega
      · exact h'
    · exact fun h' => Or.inr ⟨by omega, h'⟩

theorem testBit_forb {D R v : ℕ} :
    ∀ ws : List ℕ, (forb D R ws).testBit v = true ↔ ∃ w ∈ ws, (spread D R w).testBit v = true
  | [] => by show (0 : ℕ).testBit v = true ↔ _; simp
  | w :: ws => by
    rw [forb_cons, Nat.testBit_or, Bool.or_eq_true, testBit_forb ws]
    simp

theorem testBit_allowed {s : St} {p : Fin 3} {v : ℕ} (hv : v ≤ 96)
    (h : (forb s.D s.R (s.cross p)).testBit v = false) : (allowed s p).testBit v = true := by
  show ((2 ^ 97 - 1) ^^^ (forb s.D s.R (s.cross p) &&& (2 ^ 97 - 1))).testBit v = true
  rw [Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_sub_one]
  simp; omega

theorem mem_bitsOf (M : ℕ) : ∀ (k off v : ℕ), M.testBit v = true → off ≤ v → v < off + 2 ^ k →
    v ∈ bitsOf M k off
  | 0, off, v, hb, h1, h2 => by
    have : v = off := by simp at h2; omega
    subst this; rw [bitsOf, tb_eq, hb, cond_true]; exact List.mem_singleton_self _
  | k + 1, off, v, hb, h1, h2 => by
    rw [bitsOf]
    have hk : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    cases h : Nat.beq (Nat.mod (Nat.shiftRight M off) (Nat.pow 2 (Nat.pow 2 (k + 1)))) 0
    · rw [cond_false, List.mem_append]
      rcases lt_or_ge v (off + 2 ^ k) with h' | h'
      · exact Or.inl (mem_bitsOf M k off v hb h1 h')
      · exact Or.inr (mem_bitsOf M k (Nat.add off (Nat.pow 2 k)) v hb
          (by show off + 2 ^ k ≤ v; exact h') (by show v < off + 2 ^ k + 2 ^ k; omega))
    · exfalso
      have h0 : (M >>> off) % 2 ^ 2 ^ (k + 1) = 0 := Nat.eq_of_beq_eq_true h
      have hlt : v - off < 2 ^ (k + 1) := by omega
      have e : ((M >>> off) % 2 ^ 2 ^ (k + 1)).testBit (v - off) = true := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show off + (v - off) = v by omega, hb]
        simp [hlt]
      rw [h0, Nat.zero_testBit] at e
      exact Bool.false_ne_true e

theorem mem_bits {M v : ℕ} (h : M.testBit v = true) (hv : v ≤ 96) : v ∈ bits M := by
  rw [bits, force_eq]; exact mem_bitsOf M 7 0 v h (Nat.zero_le _) (by simp; omega)

theorem mem_one {M : ℕ} {f : ℕ → Option St} {v : ℕ} {c : St} (h : M.testBit v = true)
    (hv : v ≤ 96) (hc : f v = some c) : c ∈ one M f :=
  List.mem_filterMap.2 ⟨v, mem_bits h hv, by simp only [force_eq]; exact hc⟩

theorem mem_two {A B d : ℕ} {f : ℕ → Option St} {g : St → ℕ → Option St} {v : ℕ} {c : St}
    (h : (Nat.land A (Nat.shiftRight B d)).testBit v = true) (hv : v ≤ 96)
    (hc : (f v).bind (fun s1 => g s1 (Nat.add v d)) = some c) : c ∈ two A B d f g :=
  List.mem_filterMap.2 ⟨v, mem_bits h hv, by simp only [force_eq]; exact hc⟩

theorem mem_children_one {L : ℕ} {s c : St} (p : Fin 3) {v : ℕ}
    (h : (allowed s p &&& forb (dl L) (rl L) (s.cross p)).testBit v = true) (hv : v ≤ 96)
    (hc : addV s p v = some c) : c ∈ children L s := by
  rw [children_eq, body]
  match p with
  | 0 =>
    rw [allowed_0, show forb (dl L) (rl L) (s.cross 0) = _ from forb_append _ _ _ _] at h
    exact List.mem_append_left _ (mem_one h hv hc)
  | 1 =>
    rw [allowed_1, show forb (dl L) (rl L) (s.cross 1) = _ from forb_append _ _ _ _] at h
    exact List.mem_append_right _ (List.mem_append_left _ (mem_one h hv hc))
  | 2 =>
    rw [allowed_2, show forb (dl L) (rl L) (s.cross 2) = _ from forb_append _ _ _ _] at h
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (mem_one h hv hc)))

theorem mem_children_two {L : ℕ} {s c : St} (p q : Fin 3) (hpq : p ≠ q) {d v : ℕ}
    (hd : d = Nat.sub (Nat.mul 2 L) 1 ∨ d = Nat.mul 2 L)
    (h : (allowed s p &&& (allowed s q >>> d)).testBit v = true) (hv : v ≤ 96)
    (hc : (addV s p v).bind (fun s1 => addV s1 q (Nat.add v d)) = some c) :
    c ∈ children L s := by
  rw [children_eq]
  simp only [body, List.mem_append]
  match p, q with
  | 0, 0 => exact absurd rfl hpq
  | 0, 1 =>
    rw [allowed_0, allowed_1] at h
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc)))))
  | 0, 2 =>
    rw [allowed_0, allowed_2] at h
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc)))))))
  | 1, 0 =>
    rw [allowed_1, allowed_0] at h
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc)))))))))
  | 1, 1 => exact absurd rfl hpq
  | 1, 2 =>
    rw [allowed_1, allowed_2] at h
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc)))))))))))
  | 2, 0 =>
    rw [allowed_2, allowed_0] at h
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc)))))))))))))
  | 2, 1 =>
    rw [allowed_2, allowed_1] at h
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_two h hv hc))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mem_two h hv hc)))))))))))))))
  | 2, 2 => exact absurd rfl hpq

theorem dl_rl {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 48) :
    ∀ j, (rl l).testBit j = true ↔ j ≤ 96 ∧ (dl l).testBit (96 - j) = true := by
  intro j; rw [rl_eq, dl_eq, testBit_three_shiftLeft, testBit_three_shiftLeft]; omega

theorem DInv.add {D R : ℕ} {S : ℕ → Prop} (h : DInv D R S) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 48) :
    DInv (D ||| dl l) (R ||| rl l) (fun x => S x ∨ x = l) := by
  refine ⟨fun d => ?_, fun j => ?_⟩
  · rw [Nat.testBit_or, Bool.or_eq_true, h.1, dl_eq, testBit_three_shiftLeft]
    constructor
    · rintro (⟨hd, hs⟩ | hd)
      · exact ⟨hd, Or.inl hs⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    · rintro ⟨hd, hs | hs⟩
      · exact Or.inl ⟨hd, hs⟩
      · right; omega
  · rw [Nat.testBit_or, Bool.or_eq_true, h.2, dl_rl h1 h2, Nat.testBit_or, Bool.or_eq_true]
    tauto

/-! ## Valid labelings in shifted form -/

abbrev Vx := Fin 4 × Fin 3

/-- A shifted AMG labeling of `K_{4,4,4}` (parts are the second coordinate). -/
structure Valid (g : Vx → ℕ) : Prop where
  le : ∀ x, g x ≤ 96
  inj : Function.Injective g
  lab_inj : ∀ x y x' y' : Vx, x.2 ≠ y.2 → x'.2 ≠ y'.2 → lab (g x) (g y) = lab (g x') (g y') →
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x')
  surj : ∀ l, 1 ≤ l → l ≤ 48 → ∃ x y : Vx, x.2 ≠ y.2 ∧ lab (g x) (g y) = l

theorem lab_comm (a b : ℕ) : lab a b = lab b a := by simp only [lab_eq]; omega

def Placed (Q : Fin 3 → List Vx) (x : Vx) : Prop := x ∈ Q x.2

def Used (g : Vx → ℕ) (Q : Fin 3 → List Vx) (l : ℕ) : Prop :=
  l = 0 ∨ ∃ x y, Placed Q x ∧ Placed Q y ∧ x.2 ≠ y.2 ∧ lab (g x) (g y) = l

/-- `s` stores the values of the placed vertices `Q` of `g`. -/
structure Corr (g : Vx → ℕ) (Q : Fin 3 → List Vx) (s : St) : Prop where
  part : ∀ c, s.part c = (Q c).map g
  mem : ∀ c, ∀ x ∈ Q c, x.2 = c
  nodup : ∀ c, (Q c).Nodup
  dinv : DInv s.D s.R (Used g Q)

theorem Corr.mem_iff {g Q s} (h : Corr g Q s) (c : Fin 3) (z : Vx) :
    z ∈ Q c ↔ Placed Q z ∧ z.2 = c := by
  constructor
  · intro hz; have := h.mem c z hz; subst this; exact ⟨hz, rfl⟩
  · rintro ⟨hz, rfl⟩; exact hz

theorem Corr.cross {g Q s} (h : Corr g Q s) (p : Fin 3) : ∃ zs : List Vx,
    s.cross p = zs.map g ∧ zs.Nodup ∧ ∀ z, z ∈ zs ↔ Placed Q z ∧ z.2 ≠ p := by
  have key : ∀ a b : Fin 3, a ≠ b → (∀ c, c ≠ p ↔ c = a ∨ c = b) →
      s.part a ++ s.part b = s.cross p → ∃ zs : List Vx,
      s.cross p = zs.map g ∧ zs.Nodup ∧ ∀ z, z ∈ zs ↔ Placed Q z ∧ z.2 ≠ p := by
    intro a b hab hc he
    refine ⟨Q a ++ Q b, by rw [← he, h.part, h.part, List.map_append], ?_, fun z => ?_⟩
    · rw [List.nodup_append]
      refine ⟨h.nodup a, h.nodup b, fun x hx y hy hxy => hab ?_⟩
      rw [← h.mem a x hx, ← h.mem b y hy, hxy]
    · rw [List.mem_append, h.mem_iff, h.mem_iff, hc]; tauto
  fin_cases p
  · exact key 1 2 (by decide) (by decide) rfl
  · exact key 0 2 (by decide) (by decide) rfl
  · exact key 0 1 (by decide) (by decide) rfl

theorem push_part (s : St) (v D R : ℕ) (p c : Fin 3) :
    (s.push v D R p).part c = if c = p then v :: s.part c else s.part c := by
  fin_cases p <;> fin_cases c <;> rfl

theorem push_D (s : St) (v D R : ℕ) (p : Fin 3) : (s.push v D R p).D = D := by
  fin_cases p <;> rfl

theorem push_R (s : St) (v D R : ℕ) (p : Fin 3) : (s.push v D R p).R = R := by
  fin_cases p <;> rfl

theorem length_part_le {c : Fin 3} {l : List Vx} (hl : l.Nodup) (hc : ∀ x ∈ l, x.2 = c) :
    l.length ≤ 4 := by
  have hn : (l.map Prod.fst).Nodup := hl.map_on fun x hx y hy hxy =>
    Prod.ext hxy ((hc x hx).trans (hc y hy).symm)
  have := Finset.card_le_univ (l.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hn, List.length_map] at this
  simpa using this

theorem addLabs_spec (v : ℕ) : ∀ (ws : List ℕ) (D R : ℕ) (S : ℕ → Prop), DInv D R S →
    (∀ w ∈ ws, ¬ S (lab v w) ∧ 1 ≤ lab v w ∧ lab v w ≤ 48) → (ws.map (lab v)).Nodup →
    ∃ D' R', addLabs v ws D R = some (D', R') ∧ DInv D' R' (fun l => S l ∨ ∃ w ∈ ws, lab v w = l)
  | [], D, R, S, h, _, _ => ⟨D, R, rfl, h.congr fun l => by simp⟩
  | w :: ws, D, R, S, h, hw, hn => by
    obtain ⟨hS, h1, h2⟩ := hw w List.mem_cons_self
    have hb : D.testBit (2 * lab v w) = false := by
      rw [Bool.eq_false_iff, ne_eq, h.1, show (2 * lab v w + 1) / 2 = lab v w by omega]
      exact fun h' => hS h'.2
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨D', R', he, hd⟩ := addLabs_spec v ws _ _ _ (h.add h1 h2)
      (fun w' hw' => ⟨fun h' => h'.elim (hw w' (List.mem_cons_of_mem _ hw')).1
        (fun e => hn.1 (e ▸ List.mem_map_of_mem hw')),
        (hw w' (List.mem_cons_of_mem _ hw')).2⟩) hn.2
    refine ⟨D', R', by simp only [addLabs, force_eq, tb_eq, Nat.mul_eq, hb, cond_false]; exact he,
      hd.congr fun l => ?_⟩
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h' | h') | h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inr (Or.inr h')
    · rintro (h' | h' | h')
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr h'.symm)
      · exact Or.inr h'

theorem placed_update {Q : Fin 3 → List Vx} (z x : Vx) :
    Placed (Function.update Q z.2 (z :: Q z.2)) x ↔ Placed Q x ∨ x = z := by
  unfold Placed
  by_cases h : x.2 = z.2
  · rw [h, Function.update_self, List.mem_cons]; tauto
  · rw [Function.update_of_ne h]
    exact ⟨Or.inl, fun h' => h'.elim id fun e => absurd (congrArg Prod.snd e) h⟩

section Search

variable {g : Vx → ℕ} (hg : Valid g)
include hg

theorem lab_pos {x y : Vx} (h : x.2 ≠ y.2) : 1 ≤ lab (g x) (g y) ∧ lab (g x) (g y) ≤ 48 := by
  have hne : g x ≠ g y := fun e => h (congrArg Prod.snd (hg.inj e))
  have := hg.le x; have := hg.le y
  simp only [lab_eq]; omega

theorem not_used {Q : Fin 3 → List Vx} {y a : Vx} (hy : ¬ Placed Q y)
    (h : a.2 ≠ y.2) : ¬ Used g Q (lab (g y) (g a)) := by
  rintro (h0 | ⟨x', y', hx', hy', hxy, he⟩)
  · have := (lab_pos hg h.symm).1; omega
  · rcases hg.lab_inj _ _ _ _ hxy h.symm he with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hy hx'
    · exact hy hy'

theorem addV_correct {Q : Fin 3 → List Vx} {s : St} (hc : Corr g Q s) (z : Vx)
    (hz : ¬ Placed Q z) : ∃ s', addV s z.2 (g z) = some s' ∧
      Corr g (Function.update Q z.2 (z :: Q z.2)) s' := by
  obtain ⟨zs, hcr, hnd, hmem⟩ := hc.cross z.2
  have hlen : (s.part z.2).length < 4 := by
    rw [hc.part, List.length_map]
    have := length_part_le (List.nodup_cons.2 ⟨hz, hc.nodup z.2⟩)
      (c := z.2) (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; rfl; exact hc.mem _ x hx)
    simp at this; omega
  obtain ⟨D', R', ha, hd⟩ := addLabs_spec (g z) (zs.map g) s.D s.R (Used g Q) hc.dinv
    (by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
      obtain ⟨hpa, hpa2⟩ := (hmem a).1 ha
      exact ⟨not_used hg hz hpa2, lab_pos hg (Ne.symm hpa2)⟩)
    (by
      rw [List.map_map]
      refine hnd.map_on fun a ha b hb he => ?_
      obtain ⟨hpa, hpa2⟩ := (hmem a).1 ha
      obtain ⟨hpb, hpb2⟩ := (hmem b).1 hb
      rcases hg.lab_inj z a z b (Ne.symm hpa2) (Ne.symm hpb2) he with ⟨-, h⟩ | ⟨rfl, -⟩
      · exact h
      · exact absurd hpb hz)
  have hlen' : Nat.blt (s.part z.2).length 4 = true := by rw [Nat.blt_eq]; exact hlen
  refine ⟨s.push (g z) D' R' z.2, by rw [addV_eq, hlen', cond_true, hcr, ha]; simp only [force_eq],
    ?_, ?_, ?_, ?_⟩
  · intro c
    rw [push_part]
    by_cases h : c = z.2
    · subst h; rw [if_pos rfl, Function.update_self, hc.part, List.map_cons]
    · rw [if_neg h, Function.update_of_ne h, hc.part]
  · intro c x hx
    by_cases h : c = z.2
    · subst h; rw [Function.update_self] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact hc.mem _ x hx
    · rw [Function.update_of_ne h] at hx; exact hc.mem c x hx
  · intro c
    by_cases h : c = z.2
    · subst h; rw [Function.update_self]; exact List.nodup_cons.2 ⟨hz, hc.nodup _⟩
    · rw [Function.update_of_ne h]; exact hc.nodup c
  · rw [push_D, push_R]
    refine hd.congr fun l => ?_
    unfold Used
    simp only [placed_update]
    constructor
    · rintro ((h0 | ⟨x, y, hx, hy, hxy, he⟩) | ⟨w, hw, he⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨x, y, Or.inl hx, Or.inl hy, hxy, he⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
        obtain ⟨hpa, hpa2⟩ := (hmem a).1 ha
        exact Or.inr ⟨z, a, Or.inr rfl, Or.inl hpa, Ne.symm hpa2, he⟩
    · rintro (h0 | ⟨x, y, hx | rfl, hy | rfl, hxy, he⟩)
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨x, y, hx, hy, hxy, he⟩)
      · exact Or.inr ⟨g x, List.mem_map_of_mem ((hmem x).2 ⟨hx, hxy⟩), by rw [lab_comm]; exact he⟩
      · exact Or.inr ⟨g y, List.mem_map_of_mem ((hmem y).2 ⟨hy, Ne.symm hxy⟩), he⟩
      · exact absurd rfl hxy

theorem allowed_new {Q : Fin 3 → List Vx} {s : St} (hc : Corr g Q s) {y : Vx}
    (hy : ¬ Placed Q y) : (allowed s y.2).testBit (g y) = true := by
  obtain ⟨zs, hcr, -, hmem⟩ := hc.cross y.2
  refine testBit_allowed (hg.le y) (Bool.eq_false_iff.2 fun h => ?_)
  obtain ⟨w, hw, hb⟩ := (testBit_forb _).1 h
  rw [hcr] at hw
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
  obtain ⟨hpa, hpa2⟩ := (hmem a).1 ha
  rw [testBit_spread hc.dinv.2 (hg.le a), hc.dinv.1] at hb
  exact not_used hg hy hpa2 hb.2

/-- Invariant at level `L`: every edge with label above `L` has both ends placed. -/
def Inv (g : Vx → ℕ) (L : ℕ) (s : St) : Prop :=
  ∃ Q, Corr g Q s ∧ ∀ x y : Vx, x.2 ≠ y.2 → L < lab (g x) (g y) → Placed Q x ∧ Placed Q y

theorem inv_step {Q Q' : Fin 3 → List Vx} {L : ℕ} {x y : Vx} (hxy : x.2 ≠ y.2)
    (hl : lab (g x) (g y) = L + 1)
    (hI : ∀ a b : Vx, a.2 ≠ b.2 → L + 1 < lab (g a) (g b) → Placed Q a ∧ Placed Q b)
    (hmono : ∀ a, Placed Q a → Placed Q' a) (hx : Placed Q' x) (hy : Placed Q' y) :
    ∀ a b : Vx, a.2 ≠ b.2 → L < lab (g a) (g b) → Placed Q' a ∧ Placed Q' b := by
  intro a b hab h
  rcases Nat.lt_or_ge (L + 1) (lab (g a) (g b)) with h' | h'
  · exact ⟨hmono a (hI a b hab h').1, hmono b (hI a b hab h').2⟩
  · rcases hg.lab_inj a b x y hab hxy (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩

theorem search_complete_aux : ∀ L, L ≤ 48 → ∀ s, Inv g L s → search L s = true
  | 0, _, s, _ => by rw [search]
  | L + 1, hL, s, ⟨Q, hc, hI⟩ => by
    rw [search_succ]
    by_cases hb : s.D.testBit (2 * (L + 1)) = true
    · rw [if_pos hb]
      refine search_complete_aux L (by omega) s ⟨Q, hc, fun x y hxy h => ?_⟩
      rcases Nat.lt_or_ge (L + 1) (lab (g x) (g y)) with h' | h'
      · exact hI x y hxy h'
      · rw [hc.dinv.1, show (2 * (L + 1) + 1) / 2 = L + 1 by omega] at hb
        rcases hb.2 with h0 | ⟨a, b, ha, hb', hab, he⟩
        · omega
        · rcases hg.lab_inj a b x y hab hxy (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ha, hb'⟩
          · exact ⟨hb', ha⟩
    · rw [if_neg hb, List.any_eq_true]
      obtain ⟨x, y, hxy, hl⟩ := hg.surj (L + 1) (by omega) hL
      have hnot : ¬ (Placed Q x ∧ Placed Q y) := fun h =>
        hb ((hc.dinv.1 _).2 ⟨by omega, by
          rw [show (2 * (L + 1) + 1) / 2 = L + 1 by omega]; exact Or.inr ⟨x, y, h.1, h.2, hxy, hl⟩⟩)
      -- one end placed
      have one : ∀ x y : Vx, x.2 ≠ y.2 → lab (g x) (g y) = L + 1 → Placed Q x → ¬ Placed Q y →
          ∃ c ∈ children (L + 1) s, search L c = true := by
        intro x y hxy hl hx hy
        obtain ⟨s', hs', hc'⟩ := addV_correct hg hc y hy
        refine ⟨s', ?_, search_complete_aux L (by omega) s' ⟨_, hc', inv_step hg hxy hl hI
          (fun a h => (placed_update y a).2 (Or.inl h)) ((placed_update y x).2 (Or.inl hx))
          ((placed_update y y).2 (Or.inr rfl))⟩⟩
        refine mem_children_one y.2 ?_ (hg.le y) hs'
        rw [Nat.testBit_and, allowed_new hg hc hy, Bool.true_and, testBit_forb]
        obtain ⟨zs, hcr, -, hmem⟩ := hc.cross y.2
        refine ⟨g x, by rw [hcr]; exact List.mem_map_of_mem ((hmem x).2 ⟨hx, hxy⟩), ?_⟩
        rw [testBit_spread (dl_rl (by omega) hL) (hg.le x), dl_eq, testBit_three_shiftLeft]
        rw [lab_eq] at hl; omega
      by_cases hx : Placed Q x
      · exact one x y hxy hl hx (fun hy => hnot ⟨hx, hy⟩)
      by_cases hy : Placed Q y
      · exact one y x (Ne.symm hxy) (by rw [lab_comm]; exact hl) hy hx
      -- both ends new; order them
      have two : ∀ x y : Vx, x.2 ≠ y.2 → lab (g x) (g y) = L + 1 → ¬ Placed Q x → ¬ Placed Q y →
          g x < g y → ∃ c ∈ children (L + 1) s, search L c = true := by
        intro x y hxy hl hx hy hlt
        obtain ⟨s1, hs1, hc1⟩ := addV_correct hg hc x hx
        have hy1 : ¬ Placed (Function.update Q x.2 (x :: Q x.2)) y := by
          rw [placed_update]; rintro (h | rfl); exact hy h; exact hxy rfl
        obtain ⟨s2, hs2, hc2⟩ := addV_correct hg hc1 y hy1
        refine ⟨s2, ?_, search_complete_aux L (by omega) s2 ⟨_, hc2, inv_step hg hxy hl hI
          (fun a h => (placed_update y a).2 (Or.inl ((placed_update x a).2 (Or.inl h))))
          ((placed_update y x).2 (Or.inl ((placed_update x x).2 (Or.inr rfl))))
          ((placed_update y y).2 (Or.inr rfl))⟩⟩
        refine mem_children_two x.2 y.2 hxy (d := g y - g x) ?_ ?_ (hg.le x) ?_
        · rw [Nat.sub_eq, Nat.mul_eq]; rw [lab_eq] at hl; omega
        · rw [Nat.testBit_and, allowed_new hg hc hx, Bool.true_and, Nat.testBit_shiftRight,
            show g y - g x + g x = g y by omega]
          exact allowed_new hg hc hy
        · rw [hs1, Option.bind_some, show Nat.add (g x) (g y - g x) = g y by rw [Nat.add_eq]; omega, hs2]
      rcases lt_or_gt_of_ne (fun e : g x = g y => hxy (congrArg Prod.snd (hg.inj e))) with h | h
      · exact two x y hxy hl hx hy h
      · exact two y x (Ne.symm hxy) (by rw [lab_comm]; exact hl) hy hx h

end Search

/-! ## Normalisation and the initial states -/

theorem testBit_one (d : ℕ) : (1 : ℕ).testBit d = true ↔ d = 0 := by
  have := @Nat.testBit_two_pow 0 d
  rw [pow_zero] at this
  rw [this, decide_eq_true_eq, eq_comm]

def sEmpty : St := ⟨[], [], [], 1, 2 ^ 96⟩

def initSt (b : ℕ) : St := ⟨[0], [b], [], 1 ||| dl 48, 2 ^ 96 ||| rl 48⟩

theorem init_eq (b : ℕ) (hb : b = 96 ∨ b = 95) :
    (addV sEmpty 0 0).bind (fun s => addV s 1 b) = some (initSt b) := by
  rcases hb with rfl | rfl <;> decide +kernel

theorem corr_empty (g : Vx → ℕ) : Corr g (fun _ => []) sEmpty := by
  refine ⟨fun c => by fin_cases c <;> rfl, fun _ _ h => absurd h List.not_mem_nil,
    fun _ => List.nodup_nil, fun d => ?_, fun j => ?_⟩
  · show (1 : ℕ).testBit d = true ↔ _
    rw [testBit_one]
    simp only [Used, Placed, List.not_mem_nil, false_and, exists_false, or_false]
    omega
  · show (2 ^ 96 : ℕ).testBit j = true ↔ j ≤ 96 ∧ (1 : ℕ).testBit (96 - j) = true
    rw [Nat.testBit_two_pow, testBit_one]
    simp only [decide_eq_true_eq]; omega

theorem search_complete {g : Vx → ℕ} (hg : Valid g) {x0 y0 : Vx} (hx0 : x0.2 = 0)
    (hy0 : y0.2 = 1) (h0 : g x0 = 0) (hb : g y0 = 96 ∨ g y0 = 95) :
    search 47 (initSt (g y0)) = true := by
  have hn0 : ¬ Placed (fun _ => []) x0 := fun h => List.not_mem_nil h
  obtain ⟨s1, hs1, hc1⟩ := addV_correct hg (corr_empty g) x0 hn0
  have hn1 : ¬ Placed (Function.update (fun _ => []) x0.2 (x0 :: [])) y0 := by
    rw [placed_update]; rintro (h | rfl)
    · exact List.not_mem_nil h
    · rw [hx0] at hy0; exact absurd hy0 (by decide)
  obtain ⟨s2, hs2, hc2⟩ := addV_correct hg hc1 y0 hn1
  have he := init_eq (g y0) hb
  rw [← hx0, ← h0, hs1, Option.bind_some, ← hy0, hs2, Option.some_inj] at he
  subst he
  have hl : lab (g x0) (g y0) = 48 := by rw [h0]; rcases hb with h | h <;> rw [h] <;> rfl
  refine search_complete_aux hg 47 (by omega) _ ⟨_, hc2, fun a b hab h => ?_⟩
  have := (lab_pos hg hab).2
  rcases hg.lab_inj a b x0 y0 hab (by rw [hx0, hy0]; decide) (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(placed_update _ _).2 (Or.inl ((placed_update _ _).2 (Or.inr rfl))),
      (placed_update _ _).2 (Or.inr rfl)⟩
  · exact ⟨(placed_update _ _).2 (Or.inr rfl),
      (placed_update _ _).2 (Or.inl ((placed_update _ _).2 (Or.inr rfl)))⟩

theorem valid_neg {g : Vx → ℕ} (hg : Valid g) : Valid (fun x => 96 - g x) := by
  have hl : ∀ x y, lab (96 - g x) (96 - g y) = lab (g x) (g y) := fun x y => by
    have := hg.le x; have := hg.le y; simp only [lab_eq]; omega
  refine ⟨fun x => Nat.sub_le _ _, fun x y h => hg.inj (by have := hg.le x; have := hg.le y; omega),
    fun x y x' y' h1 h2 he => hg.lab_inj x y x' y' h1 h2 (by simpa only [hl] using he),
    fun l h1 h2 => ?_⟩
  obtain ⟨x, y, hxy, he⟩ := hg.surj l h1 h2
  exact ⟨x, y, hxy, by simp only [hl]; exact he⟩

theorem valid_perm {g : Vx → ℕ} (hg : Valid g) (τ : Equiv.Perm (Fin 3)) :
    Valid (fun x => g (x.1, τ x.2)) := by
  have hne : ∀ x y : Vx, x.2 ≠ y.2 → τ x.2 ≠ τ y.2 := fun _ _ h e => h (τ.injective e)
  refine ⟨fun x => hg.le _, fun x y h => ?_, fun x y x' y' h1 h2 he => ?_, fun l h1 h2 => ?_⟩
  · have := hg.inj h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (τ.injective this.2)
  · have inj : ∀ a b : Vx, ((a.1, τ a.2) : Vx) = (b.1, τ b.2) → a = b := fun a b e => by
      simp only [Prod.mk.injEq] at e; exact Prod.ext e.1 (τ.injective e.2)
    rcases hg.lab_inj (x.1, τ x.2) (y.1, τ y.2) (x'.1, τ x'.2) (y'.1, τ y'.2) (hne x y h1)
      (hne x' y' h2) he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨inj _ _ e1, inj _ _ e2⟩
    · exact Or.inr ⟨inj _ _ e1, inj _ _ e2⟩
  · obtain ⟨x, y, hxy, he⟩ := hg.surj l h1 h2
    refine ⟨(x.1, τ.symm x.2), (y.1, τ.symm y.2), fun e => hxy (τ.symm.injective e), ?_⟩
    simpa using he

theorem exists_perm (a b : Fin 3) (h : a ≠ b) : ∃ τ : Equiv.Perm (Fin 3), τ a = 0 ∧ τ b = 1 := by
  refine ⟨(Equiv.swap a 0).trans (Equiv.swap ((Equiv.swap a 0) b) 1), ?_⟩
  revert a b; decide

/-- Every shifted AMG labeling can be normalised so that label `48` joins `0` in part `0` to
`96` or `95` in part `1`. -/
theorem normalise {g : Vx → ℕ} (hg : Valid g) : ∃ g' : Vx → ℕ, Valid g' ∧ ∃ x0 y0 : Vx,
    x0.2 = 0 ∧ y0.2 = 1 ∧ g' x0 = 0 ∧ (g' y0 = 96 ∨ g' y0 = 95) := by
  -- first: label 48 joins 0 to 96 or 95 (after possibly negating)
  have step1 : ∃ g1 : Vx → ℕ, Valid g1 ∧ ∃ a b : Vx, a.2 ≠ b.2 ∧ g1 a = 0 ∧
      (g1 b = 96 ∨ g1 b = 95) := by
    obtain ⟨x, y, hxy, hl⟩ := hg.surj 48 (by norm_num) le_rfl
    have := hg.le x; have := hg.le y
    rw [lab_eq] at hl
    have hn := valid_neg hg
    by_cases h1 : g x = 0
    · exact ⟨g, hg, x, y, hxy, h1, by omega⟩
    by_cases h2 : g y = 0
    · exact ⟨g, hg, y, x, Ne.symm hxy, h2, by omega⟩
    by_cases h3 : g x = 96
    · exact ⟨_, hn, x, y, hxy, by show 96 - g x = 0; omega, by show 96 - g y = 96 ∨ 96 - g y = 95; omega⟩
    · exact ⟨_, hn, y, x, Ne.symm hxy, by show 96 - g y = 0; omega,
        by show 96 - g x = 96 ∨ 96 - g x = 95; omega⟩
  obtain ⟨g1, hg1, a, b, hab, ha, hb⟩ := step1
  obtain ⟨τ, h1, h2⟩ := exists_perm a.2 b.2 hab
  refine ⟨_, valid_perm hg1 τ.symm, (a.1, 0), (b.1, 1), rfl, rfl, ?_, ?_⟩
  · simp only; rw [← h1, Equiv.symm_apply_apply]; exact ha
  · simp only; rw [← h2, Equiv.symm_apply_apply]; exact hb

/-- The transposition of parts `0` and `1`. -/
def τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- After label `48` joins `0` and `96`, the state with a third value `v` in part `p`. -/
def init3 (p : Fin 3) (v : ℕ) : St := ((addV (initSt 96) p v).getD sEmpty)

/-- Completeness from the four states `init3 p v`, `p ∈ {0, 2}`, `v ∈ {2, 3}`, when label `47`
joins the vertex valued `96` to a third vertex `z`. -/
theorem search_complete96 {g : Vx → ℕ} (hg : Valid g) {x0 y0 z : Vx} (hx0 : x0.2 = 0)
    (hy0 : y0.2 = 1) (h0 : g x0 = 0) (h96 : g y0 = 96) (hz : z.2 ≠ 1)
    (hz47 : lab (g y0) (g z) = 47) : search 46 (init3 z.2 (g z)) = true := by
  have hn0 : ¬ Placed (fun _ => []) x0 := fun h => List.not_mem_nil h
  obtain ⟨s1, hs1, hc1⟩ := addV_correct hg (corr_empty g) x0 hn0
  have hn1 : ¬ Placed (Function.update (fun _ => []) x0.2 (x0 :: [])) y0 := by
    rw [placed_update]; rintro (h | rfl)
    · exact List.not_mem_nil h
    · rw [hx0] at hy0; exact absurd hy0 (by decide)
  obtain ⟨s2, hs2, hc2⟩ := addV_correct hg hc1 y0 hn1
  have he := init_eq (g y0) (Or.inl h96)
  rw [← hx0, ← h0, hs1, Option.bind_some, ← hy0, hs2, Option.some_inj] at he
  subst he
  have hzx : z ≠ x0 := fun e => by
    rw [e, h0, h96] at hz47; exact absurd hz47 (by decide)
  have hzy : z ≠ y0 := fun e => hz (e ▸ hy0)
  have hn2 : ¬ Placed (Function.update (Function.update (fun _ => []) x0.2 (x0 :: [])) y0.2
      (y0 :: Function.update (fun _ => []) x0.2 (x0 :: []) y0.2)) z := by
    rw [placed_update, placed_update]
    rintro ((h | rfl) | rfl)
    · exact List.not_mem_nil h
    · exact hzx rfl
    · exact hzy rfl
  obtain ⟨s3, hs3, hc3⟩ := addV_correct hg hc2 z hn2
  have hs3' : init3 z.2 (g z) = s3 := by rw [init3, ← h96, hs3, Option.getD_some]
  rw [hs3']
  have hl48 : lab (g x0) (g y0) = 48 := by rw [h0, h96]; rfl
  refine search_complete_aux hg 46 (by omega) _ ⟨_, hc3, fun a b hab h => ?_⟩
  have hP : ∀ w, w = x0 ∨ w = y0 ∨ w = z → Placed (Function.update (Function.update
      (Function.update (fun _ => []) x0.2 (x0 :: [])) y0.2
      (y0 :: Function.update (fun _ => []) x0.2 (x0 :: []) y0.2)) z.2
      (z :: Function.update (Function.update (fun _ => []) x0.2 (x0 :: [])) y0.2
        (y0 :: Function.update (fun _ => []) x0.2 (x0 :: []) y0.2) z.2)) w := by
    rintro w (rfl | rfl | rfl)
    · exact (placed_update _ _).2 (Or.inl ((placed_update _ _).2 (Or.inl
        ((placed_update _ _).2 (Or.inr rfl)))))
    · exact (placed_update _ _).2 (Or.inl ((placed_update _ _).2 (Or.inr rfl)))
    · exact (placed_update _ _).2 (Or.inr rfl)
  have := (lab_pos hg hab).2
  rcases Nat.lt_or_ge 47 (lab (g a) (g b)) with h' | h'
  · rcases hg.lab_inj a b x0 y0 hab (by rw [hx0, hy0]; decide) (by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hP _ (Or.inl rfl), hP _ (Or.inr (Or.inl rfl))⟩
    · exact ⟨hP _ (Or.inr (Or.inl rfl)), hP _ (Or.inl rfl)⟩
  · rcases hg.lab_inj a b y0 z hab (by rw [hy0]; exact fun e => hz e.symm) (by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hP _ (Or.inr (Or.inl rfl)), hP _ (Or.inr (Or.inr rfl))⟩
    · exact ⟨hP _ (Or.inr (Or.inr rfl)), hP _ (Or.inr (Or.inl rfl))⟩

/-- Label `47` uses the vertex valued `0` or the vertex valued `96`. -/
theorem edge47 {g : Vx → ℕ} (hg : Valid g) {x0 y0 : Vx} (hx0 : x0.2 = 0) (hy0 : y0.2 = 1)
    (h0 : g x0 = 0) (h96 : g y0 = 96) :
    (∃ z : Vx, z.2 ≠ 1 ∧ lab 96 (g z) = 47) ∨ (∃ z : Vx, z.2 ≠ 0 ∧ lab 0 (g z) = 47) := by
  have hxy0 : x0.2 ≠ y0.2 := by rw [hx0, hy0]; decide
  have key : ∀ u v : Vx, u.2 ≠ v.2 → lab (g u) (g v) = 47 → g u < g v → g u ≠ 0 →
      g v ≠ 96 → False := by
    intro u v huv hl hlt hu0 hv96
    have hle := hg.le v
    rw [lab_eq] at hl
    have hu : g u = 1 ∨ g u = 2 := by omega
    have hv : g v = 94 ∨ g v = 95 := by omega
    by_cases h1 : u.2 = 0
    · have hne : u.2 ≠ y0.2 := by rw [h1, hy0]; decide
      rcases hu with e | e
      · rcases hg.lab_inj u y0 x0 y0 hne hxy0 (by rw [e, h96, h0]; rfl) with ⟨h, -⟩ | ⟨h, -⟩
        · have := congrArg g h; omega
        · have := congrArg g h; omega
      · rcases hg.lab_inj u y0 u v hne huv (by rw [lab_eq, lab_eq, e, h96]; omega) with
          ⟨-, h⟩ | ⟨h, -⟩
        · have := congrArg g h; omega
        · have := congrArg g h; omega
    by_cases h2 : v.2 = 1
    · have hne : x0.2 ≠ v.2 := by rw [h2, hx0]; decide
      rcases hv with e | e
      · rcases hg.lab_inj x0 v u v hne huv (by rw [lab_eq, lab_eq, e, h0]; omega) with
          ⟨h, -⟩ | ⟨h, -⟩
        · have := congrArg g h; omega
        · have := congrArg g h; omega
      · rcases hg.lab_inj x0 v x0 y0 hne hxy0 (by rw [e, h96, h0]; rfl) with ⟨-, h⟩ | ⟨-, h⟩
        · have := congrArg g h; omega
        · have := congrArg g h; omega
    · rcases hg.lab_inj x0 u v y0 (by rw [hx0]; exact Ne.symm h1) (by rw [hy0]; exact h2)
        (by rw [lab_eq, lab_eq, h0, h96]; omega) with ⟨h, -⟩ | ⟨h, -⟩
      · have := congrArg g h; omega
      · have := congrArg g h; omega
  obtain ⟨x, y, hxy, hl⟩ := hg.surj 47 (by norm_num) (by norm_num)
  have hyx : y.2 ≠ x.2 := Ne.symm hxy
  have hl' : lab (g y) (g x) = 47 := by rw [lab_comm]; exact hl
  by_cases ex : g x = 96
  · have := hg.inj (ex.trans h96.symm); subst this
    exact Or.inl ⟨y, by rw [← hy0]; exact hyx, by rw [← h96]; exact hl⟩
  by_cases ey : g y = 96
  · have := hg.inj (ey.trans h96.symm); subst this
    exact Or.inl ⟨x, by rw [← hy0]; exact hxy, by rw [← h96]; exact hl'⟩
  by_cases fx : g x = 0
  · have := hg.inj (fx.trans h0.symm); subst this
    exact Or.inr ⟨y, by rw [← hx0]; exact hyx, by rw [← h0]; exact hl⟩
  by_cases fy : g y = 0
  · have := hg.inj (fy.trans h0.symm); subst this
    exact Or.inr ⟨x, by rw [← hx0]; exact hxy, by rw [← h0]; exact hl'⟩
  exfalso
  rcases lt_or_gt_of_ne (fun e : g x = g y => hxy (congrArg Prod.snd (hg.inj e))) with h | h
  · exact key x y hxy hl h fx ey
  · exact key y x hyx hl' h fy ex

/-- For `b = 96` we may also assume that label `47` uses the vertex valued `96`. -/
theorem sym96 {g : Vx → ℕ} (hg : Valid g) {x0 y0 : Vx} (hx0 : x0.2 = 0) (hy0 : y0.2 = 1)
    (h0 : g x0 = 0) (h96 : g y0 = 96) : ∃ g' : Vx → ℕ, Valid g' ∧ ∃ x0' y0' z : Vx,
      x0'.2 = 0 ∧ y0'.2 = 1 ∧ g' x0' = 0 ∧ g' y0' = 96 ∧ z.2 ≠ 1 ∧ lab (g' y0') (g' z) = 47 := by
  rcases edge47 hg hx0 hy0 h0 h96 with ⟨z, hz, hl⟩ | ⟨z, hz, hl⟩
  · exact ⟨g, hg, x0, y0, z, hx0, hy0, h0, h96, hz, by rw [h96]; exact hl⟩
  · have e0 : ((y0.1, τ 0) : Vx) = y0 := Prod.ext rfl (by rw [hy0]; exact (by decide : τ 0 = 1))
    have e1 : ((x0.1, τ 1) : Vx) = x0 := Prod.ext rfl (by rw [hx0]; exact (by decide : τ 1 = 0))
    have e2 : ((z.1, τ (τ z.2)) : Vx) = z := Prod.ext rfl (Equiv.swap_apply_self _ _ _)
    have hz' : τ z.2 ≠ 1 := by
      have : ∀ p : Fin 3, p ≠ 0 → τ p ≠ 1 := by decide
      exact this _ hz
    have hle := hg.le z
    refine ⟨fun w => 96 - g (w.1, τ w.2), valid_neg (valid_perm hg τ), (y0.1, 0), (x0.1, 1),
      (z.1, τ z.2), rfl, rfl, ?_, ?_, hz', ?_⟩
    · show 96 - g (y0.1, τ 0) = 0; rw [e0, h96]
    · show 96 - g (x0.1, τ 1) = 96; rw [e1, h0]
    · show lab (96 - g (x0.1, τ 1)) (96 - g (z.1, τ (τ z.2))) = 47
      rw [e1, e2, h0]; rw [lab_eq] at hl ⊢; omega

/-! ## From the paper's definition to `Valid` -/

theorem cyc3_adj (a b : Fin 3) : (cycleGraph 3).Adj a b ↔ a ≠ b := by
  revert a b; decide

theorem card_edges : (shadowGraph (cycleGraph 3) 4).edgeFinset.card = 48 := by decide +kernel

theorem valid_of_isAMG {f : Vx → ℤ} (hf : IsAMG (shadowGraph (cycleGraph 3) 4) f) :
    Valid (fun x => (f x + 48).toNat) := by
  obtain ⟨hinj, hle, hmaps, hinjon, hsurj⟩ := hf
  rw [card_edges] at hle hsurj
  have hb : ∀ x, -48 ≤ f x ∧ f x ≤ 48 := fun x => abs_le.1 (hle x)
  have hc : ∀ x, (((f x + 48).toNat : ℕ) : ℤ) = f x + 48 := fun x =>
    Int.toNat_of_nonneg (by have := (hb x).1; omega)
  have hlab : ∀ x y, ((lab (f x + 48).toNat (f y + 48).toNat : ℕ) : ℤ) = edgeLabel f s(x, y) := by
    intro x y
    have h1 := hc x; have h2 := hc y
    show _ = (|f x - f y| + 1) / 2
    rw [lab_eq]
    rcases abs_cases (f x - f y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hedge : ∀ x y : Vx, x.2 ≠ y.2 → s(x, y) ∈ ((shadowGraph (cycleGraph 3) 4).edgeFinset :
      Set (Sym2 Vx)) := fun x y h => by
    simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
    exact (cyc3_adj _ _).2 h
  refine ⟨fun x => by show (f x + 48).toNat ≤ 96; have := hc x; have := hb x; omega,
    fun x y h => hinj ?_,
    fun x y x' y' h1 h2 he => ?_, fun l h1 h2 => ?_⟩
  · have := hc x; have := hc y; omega
  · have := hinjon (hedge x y h1) (hedge x' y' h2)
      (by rw [← hlab, ← hlab]; exact congrArg (fun n : ℕ => (n : ℤ)) he)
    exact Sym2.eq_iff.1 this
  · obtain ⟨e, he, hl⟩ := hsurj (show (l : ℤ) ∈ (Finset.Icc (1 : ℤ) ((48 : ℕ) : ℤ) : Set ℤ) by
      simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
    induction e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet] at he
      refine ⟨x, y, (cyc3_adj x.2 y.2).1 he, ?_⟩
      have := hlab x y; rw [hl] at this; exact_mod_cast this


/-! ## Kernel-checked search tree (generated) -/

theorem n0 : search 44 ⟨[6, 4, 2, 0], [96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n1 : search 44 ⟨[7, 4, 2, 0], [96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n2 : search 44 ⟨[4, 2, 0], [89, 96], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n3 : search 44 ⟨[4, 2, 0], [90, 96], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n4 : search 44 ⟨[4, 2, 0], [96], [6], 157837355008885985049638338687, 157218384989243294912188776703⟩ = false := by decide +kernel

theorem n5 : search 44 ⟨[4, 2, 0], [96], [7], 157837355008885985049638339065, 98725718133009076923205157119⟩ = false := by decide +kernel

theorem n6 : search 44 ⟨[4, 2, 0], [96], [89], 158417639402301007053497303425, 80156617543728372799718297599⟩ = false := by decide +kernel

theorem n7 : search 44 ⟨[4, 2, 0], [96], [90], 158417639402301007053497303137, 82941982632120478418241327103⟩ = false := by decide +kernel

theorem n8 : search 45 ⟨[4, 2, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by
  rw [node 45 44 _ [⟨[6, 4, 2, 0], [96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[7, 4, 2, 0], [96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[4, 2, 0], [89, 96], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[4, 2, 0], [90, 96], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[4, 2, 0], [96], [6], 157837355008885985049638338687, 157218384989243294912188776703⟩, ⟨[4, 2, 0], [96], [7], 157837355008885985049638339065, 98725718133009076923205157119⟩, ⟨[4, 2, 0], [96], [89], 158417639402301007053497303425, 80156617543728372799718297599⟩, ⟨[4, 2, 0], [96], [90], 158417639402301007053497303137, 82941982632120478418241327103⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n0, n1, n2, n3, n4, n5, n6, n7]
  rfl

theorem n9 : search 45 ⟨[5, 2, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by decide +kernel

theorem n10 : search 45 ⟨[2, 0], [91, 96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n11 : search 45 ⟨[2, 0], [92, 96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n12 : search 45 ⟨[2, 0], [96], [4], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n13 : search 45 ⟨[2, 0], [96], [5], 155980444949957914637289652345, 97797263103545041717030813759⟩ = false := by decide +kernel

theorem n14 : search 45 ⟨[2, 0], [96], [91], 157837355008885985049638338657, 82941982632120478418241323263⟩ = false := by decide +kernel

theorem n15 : search 45 ⟨[2, 0], [96], [92], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n16 : search 46 ⟨[2, 0], [96], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ = false := by
  rw [node 46 45 _ [⟨[4, 2, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[5, 2, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[2, 0], [91, 96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[2, 0], [92, 96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[2, 0], [96], [4], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[2, 0], [96], [5], 155980444949957914637289652345, 97797263103545041717030813759⟩, ⟨[2, 0], [96], [91], 157837355008885985049638338657, 82941982632120478418241323263⟩, ⟨[2, 0], [96], [92], 157837355008885985049638338585, 94083442985688900892333441279⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n8, n9, n10, n11, n12, n13, n14, n15]
  rfl

theorem n17 : search 45 ⟨[4, 3, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by decide +kernel

theorem n18 : search 45 ⟨[5, 3, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by decide +kernel

theorem n19 : search 45 ⟨[3, 0], [91, 96], [], 156444672464689932240376823809, 79228162514264337593543951167⟩ = false := by decide +kernel

theorem n20 : search 43 ⟨[8, 3, 0], [92, 96], [], 158330596743288753752918458369, 79228162514264337593543963647⟩ = false := by decide +kernel

theorem n21 : search 43 ⟨[9, 3, 0], [92, 96], [], 158330596743288753752918458369, 79228162514264337593543963647⟩ = false := by decide +kernel

theorem n22 : search 43 ⟨[3, 0], [87, 92, 96], [], 158330596743288753752918458369, 79228162514264337593543963647⟩ = false := by decide +kernel

theorem n23 : search 43 ⟨[3, 0], [88, 92, 96], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n24 : search 43 ⟨[3, 0], [92, 96], [8], 158330596743288753752918458849, 83870437661584513624415679487⟩ = false := by decide +kernel

theorem n25 : search 43 ⟨[3, 0], [92, 96], [9], 158330596743288753752918460001, 83174096389486487219784922111⟩ = false := by decide +kernel

theorem n26 : search 43 ⟨[3, 0], [92, 96], [87], 158330596743288753752918460001, 83174096389486487219784922111⟩ = false := by decide +kernel

theorem n27 : search 43 ⟨[3, 0], [92, 96], [88], 158417639402301007053497303449, 95011898015152936098507788287⟩ = false := by decide +kernel

theorem n28 : search 43 ⟨[95, 3, 0], [8, 92, 96], [], 158301582523618002652725510655, 158146840018707330118363120639⟩ = false := by decide +kernel

theorem n29 : search 45 ⟨[3, 0], [92, 96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by
  rw [node 45 43 _ [⟨[8, 3, 0], [92, 96], [], 158330596743288753752918458369, 79228162514264337593543963647⟩, ⟨[9, 3, 0], [92, 96], [], 158330596743288753752918458369, 79228162514264337593543963647⟩, ⟨[3, 0], [87, 92, 96], [], 158330596743288753752918458369, 79228162514264337593543963647⟩, ⟨[3, 0], [88, 92, 96], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[3, 0], [92, 96], [8], 158330596743288753752918458849, 83870437661584513624415679487⟩, ⟨[3, 0], [92, 96], [9], 158330596743288753752918460001, 83174096389486487219784922111⟩, ⟨[3, 0], [92, 96], [87], 158330596743288753752918460001, 83174096389486487219784922111⟩, ⟨[3, 0], [92, 96], [88], 158417639402301007053497303449, 95011898015152936098507788287⟩, ⟨[95, 3, 0], [8, 92, 96], [], 158301582523618002652725510655, 158146840018707330118363120639⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n20, n21, n22, n23, n24, n25, n26, n27, n28]
  rfl

theorem n30 : search 45 ⟨[3, 0], [96], [4], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n31 : search 45 ⟨[3, 0], [96], [5], 155980444949957914637289652327, 142363104517818731613399285823⟩ = false := by decide +kernel

theorem n32 : search 45 ⟨[3, 0], [96], [91], 156444672464689932240376823905, 82941982632120478418241323839⟩ = false := by decide +kernel

theorem n33 : search 45 ⟨[3, 0], [96], [92], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n34 : search 46 ⟨[3, 0], [96], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ = false := by
  rw [node 46 45 _ [⟨[4, 3, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[5, 3, 0], [96], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[3, 0], [91, 96], [], 156444672464689932240376823809, 79228162514264337593543951167⟩, ⟨[3, 0], [92, 96], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[3, 0], [96], [4], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[3, 0], [96], [5], 155980444949957914637289652327, 142363104517818731613399285823⟩, ⟨[3, 0], [96], [91], 156444672464689932240376823905, 82941982632120478418241323839⟩, ⟨[3, 0], [96], [92], 157837355008885985049638338585, 94083442985688900892333441279⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n17, n18, n19, n29, n30, n31, n32, n33]
  rfl

theorem n35 : search 45 ⟨[5, 0], [96], [2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n36 : search 45 ⟨[93, 0], [96], [2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n37 : search 45 ⟨[0], [91, 96], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩ = false := by decide +kernel

theorem n38 : search 45 ⟨[0], [92, 96], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩ = false := by decide +kernel

theorem n39 : search 45 ⟨[0], [96], [4, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n40 : search 45 ⟨[0], [96], [5, 2], 155980444949957914637289652327, 142363104517818731613399285823⟩ = false := by decide +kernel

theorem n41 : search 45 ⟨[0], [96], [91, 2], 155980444949957914637289652327, 142363104517818731613399285823⟩ = false := by decide +kernel

theorem n42 : search 45 ⟨[0], [96], [92, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n43 : search 46 ⟨[0], [96], [2], 148552804714245632987894906887, 138649284399962590788701913103⟩ = false := by
  rw [node 46 45 _ [⟨[5, 0], [96], [2], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[93, 0], [96], [2], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [91, 96], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩, ⟨[0], [92, 96], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩, ⟨[0], [96], [4, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [96], [5, 2], 155980444949957914637289652327, 142363104517818731613399285823⟩, ⟨[0], [96], [91, 2], 155980444949957914637289652327, 142363104517818731613399285823⟩, ⟨[0], [96], [92, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n35, n36, n37, n38, n39, n40, n41, n42]
  rfl

theorem n44 : search 45 ⟨[4, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n45 : search 45 ⟨[5, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n46 : search 45 ⟨[94, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n47 : search 45 ⟨[95, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n48 : search 45 ⟨[0], [91, 96], [3], 156444672464689932240376823833, 94083442985688900892333441855⟩ = false := by decide +kernel

theorem n49 : search 45 ⟨[0], [92, 96], [3], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n50 : search 45 ⟨[0], [96], [5, 3], 155980444949957914637289652345, 97797263103545041717030813759⟩ = false := by decide +kernel

theorem n51 : search 45 ⟨[0], [96], [91, 3], 155980444949957914637289652345, 97797263103545041717030813759⟩ = false := by decide +kernel

theorem n52 : search 46 ⟨[0], [96], [3], 148552804714245632987894906905, 94083442985688900892333441039⟩ = false := by
  rw [node 46 45 _ [⟨[4, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[5, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[94, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[95, 0], [96], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [91, 96], [3], 156444672464689932240376823833, 94083442985688900892333441855⟩, ⟨[0], [92, 96], [3], 157837355008885985049638338585, 94083442985688900892333441279⟩, ⟨[0], [96], [5, 3], 155980444949957914637289652345, 97797263103545041717030813759⟩, ⟨[0], [96], [91, 3], 155980444949957914637289652345, 97797263103545041717030813759⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n44, n45, n46, n47, n48, n49, n50, n51]
  rfl

theorem n53 : search 46 ⟨[1, 0], [95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ = false := by decide +kernel

theorem n54 : search 45 ⟨[3, 2, 0], [95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by decide +kernel

theorem n55 : search 44 ⟨[5, 4, 2, 0], [95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n56 : search 44 ⟨[6, 4, 2, 0], [95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n57 : search 44 ⟨[4, 2, 0], [89, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n58 : search 44 ⟨[4, 2, 0], [90, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n59 : search 44 ⟨[4, 2, 0], [95], [5], 157837355008885985049638338687, 157218384989243294912188776703⟩ = false := by decide +kernel

theorem n60 : search 44 ⟨[4, 2, 0], [95], [6], 157837355008885985049638338687, 157218384989243294912188776703⟩ = false := by decide +kernel

theorem n61 : search 44 ⟨[4, 2, 0], [95], [89], 158417639402301007053497303137, 82941982632120478418241327103⟩ = false := by decide +kernel

theorem n62 : search 44 ⟨[4, 2, 0], [95], [90], 158417639402301007053497303137, 82941982632120478418241327103⟩ = false := by decide +kernel

theorem n63 : search 44 ⟨[96, 4, 2, 0], [7, 95], [], 157837355008885985049638339071, 158146840018707330118363119871⟩ = false := by decide +kernel

theorem n64 : search 44 ⟨[96, 4, 2, 0], [95], [7], 158301582523618002652725510655, 158146840018707330118363120639⟩ = false := by decide +kernel

theorem n65 : search 45 ⟨[4, 2, 0], [95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by
  rw [node 45 44 _ [⟨[5, 4, 2, 0], [95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[6, 4, 2, 0], [95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[4, 2, 0], [89, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[4, 2, 0], [90, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[4, 2, 0], [95], [5], 157837355008885985049638338687, 157218384989243294912188776703⟩, ⟨[4, 2, 0], [95], [6], 157837355008885985049638338687, 157218384989243294912188776703⟩, ⟨[4, 2, 0], [95], [89], 158417639402301007053497303137, 82941982632120478418241327103⟩, ⟨[4, 2, 0], [95], [90], 158417639402301007053497303137, 82941982632120478418241327103⟩, ⟨[96, 4, 2, 0], [7, 95], [], 157837355008885985049638339071, 158146840018707330118363119871⟩, ⟨[96, 4, 2, 0], [95], [7], 158301582523618002652725510655, 158146840018707330118363120639⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n55, n56, n57, n58, n59, n60, n61, n62, n63, n64]
  rfl

theorem n66 : search 45 ⟨[2, 0], [91, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n67 : search 43 ⟨[7, 2, 0], [92, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n68 : search 43 ⟨[8, 2, 0], [92, 95], [], 158330596743288753752918458369, 79228162514264337593543963647⟩ = false := by decide +kernel

theorem n69 : search 43 ⟨[2, 0], [87, 92, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n70 : search 43 ⟨[2, 0], [88, 92, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n71 : search 43 ⟨[2, 0], [92, 95], [7], 158417639402301007053497303521, 83870437661584513624415670271⟩ = false := by decide +kernel

theorem n72 : search 43 ⟨[2, 0], [92, 95], [8], 158330596743288753752918458849, 83870437661584513624415679487⟩ = false := by decide +kernel

theorem n73 : search 43 ⟨[2, 0], [92, 95], [87], 158417639402301007053497303521, 83870437661584513624415670271⟩ = false := by decide +kernel

theorem n74 : search 43 ⟨[2, 0], [92, 95], [88], 158417639402301007053497303449, 95011898015152936098507788287⟩ = false := by decide +kernel

theorem n75 : search 43 ⟨[96, 2, 0], [9, 92, 95], [], 158301582523618002652725512095, 154665133658217198095209333759⟩ = false := by decide +kernel

theorem n76 : search 43 ⟨[96, 2, 0], [8, 92, 95], [], 158301582523618002652725510655, 158146840018707330118363120639⟩ = false := by decide +kernel

theorem n77 : search 43 ⟨[96, 2, 0], [92, 95], [9], 158446653621971758153690253215, 154665133658217198095209349119⟩ = false := by decide +kernel

theorem n78 : search 45 ⟨[2, 0], [92, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by
  rw [node 45 43 _ [⟨[7, 2, 0], [92, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[8, 2, 0], [92, 95], [], 158330596743288753752918458369, 79228162514264337593543963647⟩, ⟨[2, 0], [87, 92, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[2, 0], [88, 92, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[2, 0], [92, 95], [7], 158417639402301007053497303521, 83870437661584513624415670271⟩, ⟨[2, 0], [92, 95], [8], 158330596743288753752918458849, 83870437661584513624415679487⟩, ⟨[2, 0], [92, 95], [87], 158417639402301007053497303521, 83870437661584513624415670271⟩, ⟨[2, 0], [92, 95], [88], 158417639402301007053497303449, 95011898015152936098507788287⟩, ⟨[96, 2, 0], [9, 92, 95], [], 158301582523618002652725512095, 154665133658217198095209333759⟩, ⟨[96, 2, 0], [8, 92, 95], [], 158301582523618002652725510655, 158146840018707330118363120639⟩, ⟨[96, 2, 0], [92, 95], [9], 158446653621971758153690253215, 154665133658217198095209349119⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n67, n68, n69, n70, n71, n72, n73, n74, n75, n76, n77]
  rfl

theorem n79 : search 45 ⟨[2, 0], [95], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n80 : search 45 ⟨[2, 0], [95], [4], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n81 : search 45 ⟨[2, 0], [95], [91], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n82 : search 45 ⟨[2, 0], [95], [92], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n83 : search 45 ⟨[96, 2, 0], [5, 95], [], 155980444949957914637289652351, 157218384989243294912188776511⟩ = false := by decide +kernel

theorem n84 : search 45 ⟨[96, 2, 0], [95], [5], 157837355008885985049638338687, 157218384989243294912188776703⟩ = false := by decide +kernel

theorem n85 : search 46 ⟨[2, 0], [95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ = false := by
  rw [node 46 45 _ [⟨[3, 2, 0], [95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[4, 2, 0], [95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[2, 0], [91, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[2, 0], [92, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[2, 0], [95], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[2, 0], [95], [4], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[2, 0], [95], [91], 157837355008885985049638338585, 94083442985688900892333441279⟩, ⟨[2, 0], [95], [92], 157837355008885985049638338585, 94083442985688900892333441279⟩, ⟨[96, 2, 0], [5, 95], [], 155980444949957914637289652351, 157218384989243294912188776511⟩, ⟨[96, 2, 0], [95], [5], 157837355008885985049638338687, 157218384989243294912188776703⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n54, n65, n66, n78, n79, n80, n81, n82, n83, n84]
  rfl

theorem n86 : search 43 ⟨[7, 3, 0], [93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n87 : search 43 ⟨[8, 3, 0], [93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n88 : search 43 ⟨[3, 0], [87, 93, 95], [], 158330596743288753752918458369, 79228162514264337593543963647⟩ = false := by decide +kernel

theorem n89 : search 43 ⟨[3, 0], [88, 93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n90 : search 43 ⟨[3, 0], [93, 95], [7], 158417639402301007053497303449, 95011898015152936098507788287⟩ = false := by decide +kernel

theorem n91 : search 43 ⟨[3, 0], [93, 95], [8], 158417639402301007053497303521, 83870437661584513624415670271⟩ = false := by decide +kernel

theorem n92 : search 43 ⟨[3, 0], [93, 95], [87], 158330596743288753752918458849, 83870437661584513624415679487⟩ = false := by decide +kernel

theorem n93 : search 43 ⟨[3, 0], [93, 95], [88], 158417639402301007053497303521, 83870437661584513624415670271⟩ = false := by decide +kernel

theorem n94 : search 43 ⟨[96, 3, 0], [9, 93, 95], [], 158301582523618002652725511807, 157450498746609303713732363263⟩ = false := by decide +kernel

theorem n95 : search 43 ⟨[96, 3, 0], [8, 93, 95], [], 158301582523618002652725510655, 158146840018707330118363120639⟩ = false := by decide +kernel

theorem n96 : search 43 ⟨[96, 3, 0], [93, 95], [9], 158446653621971758153690252927, 157450498746609303713732378623⟩ = false := by decide +kernel

theorem n97 : search 45 ⟨[3, 0], [93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by
  rw [node 45 43 _ [⟨[7, 3, 0], [93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[8, 3, 0], [93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[3, 0], [87, 93, 95], [], 158330596743288753752918458369, 79228162514264337593543963647⟩, ⟨[3, 0], [88, 93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[3, 0], [93, 95], [7], 158417639402301007053497303449, 95011898015152936098507788287⟩, ⟨[3, 0], [93, 95], [8], 158417639402301007053497303521, 83870437661584513624415670271⟩, ⟨[3, 0], [93, 95], [87], 158330596743288753752918458849, 83870437661584513624415679487⟩, ⟨[3, 0], [93, 95], [88], 158417639402301007053497303521, 83870437661584513624415670271⟩, ⟨[96, 3, 0], [9, 93, 95], [], 158301582523618002652725511807, 157450498746609303713732363263⟩, ⟨[96, 3, 0], [8, 93, 95], [], 158301582523618002652725510655, 158146840018707330118363120639⟩, ⟨[96, 3, 0], [93, 95], [9], 158446653621971758153690252927, 157450498746609303713732378623⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n86, n87, n88, n89, n90, n91, n92, n93, n94, n95, n96]
  rfl

theorem n98 : search 45 ⟨[4, 0], [93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n99 : search 44 ⟨[5, 0], [91, 93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n100 : search 44 ⟨[6, 0], [91, 93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩ = false := by decide +kernel

theorem n101 : search 44 ⟨[0], [89, 91, 93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n102 : search 44 ⟨[0], [90, 91, 93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩ = false := by decide +kernel

theorem n103 : search 44 ⟨[0], [91, 93, 95], [5], 158417639402301007053497303137, 82941982632120478418241327103⟩ = false := by decide +kernel

theorem n104 : search 44 ⟨[0], [91, 93, 95], [6], 158417639402301007053497303137, 82941982632120478418241327103⟩ = false := by decide +kernel

theorem n105 : search 44 ⟨[0], [91, 93, 95], [89], 157837355008885985049638338687, 157218384989243294912188776703⟩ = false := by decide +kernel

theorem n106 : search 44 ⟨[0], [91, 93, 95], [90], 157837355008885985049638338687, 157218384989243294912188776703⟩ = false := by decide +kernel

theorem n107 : search 44 ⟨[96, 0], [7, 91, 93, 95], [], 157837355008885985049638339071, 158146840018707330118363119871⟩ = false := by decide +kernel

theorem n108 : search 44 ⟨[96, 0], [91, 93, 95], [7], 158446653621971758153690251775, 158146840018707330118363135999⟩ = false := by decide +kernel

theorem n109 : search 45 ⟨[0], [91, 93, 95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by
  rw [node 45 44 _ [⟨[5, 0], [91, 93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[6, 0], [91, 93, 95], [], 158417639402301007053497303041, 79228162514264337593543954431⟩, ⟨[0], [89, 91, 93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[0], [90, 91, 93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[0], [91, 93, 95], [5], 158417639402301007053497303137, 82941982632120478418241327103⟩, ⟨[0], [91, 93, 95], [6], 158417639402301007053497303137, 82941982632120478418241327103⟩, ⟨[0], [91, 93, 95], [89], 157837355008885985049638338687, 157218384989243294912188776703⟩, ⟨[0], [91, 93, 95], [90], 157837355008885985049638338687, 157218384989243294912188776703⟩, ⟨[96, 0], [7, 91, 93, 95], [], 157837355008885985049638339071, 158146840018707330118363119871⟩, ⟨[96, 0], [91, 93, 95], [7], 158446653621971758153690251775, 158146840018707330118363135999⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n99, n100, n101, n102, n103, n104, n105, n106, n107, n108]
  rfl

theorem n110 : search 45 ⟨[0], [92, 93, 95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩ = false := by decide +kernel

theorem n111 : search 45 ⟨[0], [93, 95], [3], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n112 : search 45 ⟨[0], [93, 95], [4], 157837355008885985049638338585, 94083442985688900892333441279⟩ = false := by decide +kernel

theorem n113 : search 45 ⟨[0], [93, 95], [91], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n114 : search 45 ⟨[0], [93, 95], [92], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n115 : search 45 ⟨[96, 0], [5, 93, 95], [], 155980444949957914637289652351, 157218384989243294912188776511⟩ = false := by decide +kernel

theorem n116 : search 45 ⟨[96, 0], [93, 95], [5], 158301582523618002652725510271, 157218384989243294912188777471⟩ = false := by decide +kernel

theorem n117 : search 46 ⟨[0], [93, 95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ = false := by
  rw [node 46 45 _ [⟨[3, 0], [93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[4, 0], [93, 95], [], 157837355008885985049638338561, 79228162514264337593543950591⟩, ⟨[0], [91, 93, 95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[0], [92, 93, 95], [], 155980444949957914637289652225, 79228162514264337593543950399⟩, ⟨[0], [93, 95], [3], 157837355008885985049638338585, 94083442985688900892333441279⟩, ⟨[0], [93, 95], [4], 157837355008885985049638338585, 94083442985688900892333441279⟩, ⟨[0], [93, 95], [91], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [93, 95], [92], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[96, 0], [5, 93, 95], [], 155980444949957914637289652351, 157218384989243294912188776511⟩, ⟨[96, 0], [93, 95], [5], 158301582523618002652725510271, 157218384989243294912188777471⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n97, n98, n109, n110, n111, n112, n113, n114, n115, n116]
  rfl

theorem n118 : search 46 ⟨[0], [94, 95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ = false := by decide +kernel

theorem n119 : search 46 ⟨[0], [95], [1], 148552804714245632987894906887, 138649284399962590788701913103⟩ = false := by decide +kernel

theorem n120 : search 45 ⟨[0], [91, 95], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩ = false := by decide +kernel

theorem n121 : search 45 ⟨[0], [92, 95], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩ = false := by decide +kernel

theorem n122 : search 45 ⟨[0], [95], [3, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n123 : search 45 ⟨[0], [95], [4, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n124 : search 45 ⟨[0], [95], [91, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n125 : search 45 ⟨[0], [95], [92, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n126 : search 46 ⟨[0], [95], [2], 148552804714245632987894906887, 138649284399962590788701913103⟩ = false := by
  rw [node 46 45 _ [⟨[0], [91, 95], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩, ⟨[0], [92, 95], [2], 157837355008885985049638338567, 138649284399962590788701913343⟩, ⟨[0], [95], [3, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [95], [4, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [95], [91, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [95], [92, 2], 155980444949957914637289652255, 153504564871387154087491403839⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n120, n121, n122, n123, n124, n125]
  rfl

theorem n127 : search 45 ⟨[3, 0], [95], [93], 157837355008885985049638338567, 138649284399962590788701913343⟩ = false := by decide +kernel

theorem n128 : search 45 ⟨[4, 0], [95], [93], 157837355008885985049638338567, 138649284399962590788701913343⟩ = false := by decide +kernel

theorem n129 : search 45 ⟨[0], [95], [3, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n130 : search 45 ⟨[0], [95], [4, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n131 : search 45 ⟨[0], [95], [91, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n132 : search 45 ⟨[0], [95], [92, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n133 : search 46 ⟨[0], [95], [93], 148552804714245632987894906887, 138649284399962590788701913103⟩ = false := by
  rw [node 46 45 _ [⟨[3, 0], [95], [93], 157837355008885985049638338567, 138649284399962590788701913343⟩, ⟨[4, 0], [95], [93], 157837355008885985049638338567, 138649284399962590788701913343⟩, ⟨[0], [95], [3, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [95], [4, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [95], [91, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩, ⟨[0], [95], [92, 93], 155980444949957914637289652255, 153504564871387154087491403839⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n127, n128, n129, n130, n131, n132]
  rfl

theorem n134 : search 46 ⟨[0], [95], [94], 148552804714245632987894906887, 138649284399962590788701913103⟩ = false := by decide +kernel

theorem n135 : search 46 ⟨[96, 0], [3, 95], [], 148552804714245632987894906911, 153504564871387154087491403791⟩ = false := by decide +kernel

theorem n136 : search 46 ⟨[96, 0], [95], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩ = false := by decide +kernel

theorem n137 : search 47 ⟨[0], [95], [], 118842243771396506390315925505, 79228162514264337593543950339⟩ = false := by
  rw [node 47 46 _ [⟨[1, 0], [95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩, ⟨[2, 0], [95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩, ⟨[0], [93, 95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩, ⟨[0], [94, 95], [], 148552804714245632987894906881, 79228162514264337593543950351⟩, ⟨[0], [95], [1], 148552804714245632987894906887, 138649284399962590788701913103⟩, ⟨[0], [95], [2], 148552804714245632987894906887, 138649284399962590788701913103⟩, ⟨[0], [95], [93], 148552804714245632987894906887, 138649284399962590788701913103⟩, ⟨[0], [95], [94], 148552804714245632987894906887, 138649284399962590788701913103⟩, ⟨[96, 0], [3, 95], [], 148552804714245632987894906911, 153504564871387154087491403791⟩, ⟨[96, 0], [95], [3], 155980444949957914637289652255, 153504564871387154087491403839⟩]
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)]
  simp only [List.any_cons, List.any_nil]
  rw [n53, n85, n117, n118, n119, n126, n133, n134, n135, n136]
  rfl

theorem root96_0_2 : search 46 (init3 0 2) = false := by
  rw [show init3 0 2 = ⟨[2, 0], [96], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ by decide +kernel]; exact n16

theorem root96_0_3 : search 46 (init3 0 3) = false := by
  rw [show init3 0 3 = ⟨[3, 0], [96], [], 148552804714245632987894906881, 79228162514264337593543950351⟩ by decide +kernel]; exact n34

theorem root96_2_2 : search 46 (init3 2 2) = false := by
  rw [show init3 2 2 = ⟨[0], [96], [2], 148552804714245632987894906887, 138649284399962590788701913103⟩ by decide +kernel]; exact n43

theorem root96_2_3 : search 46 (init3 2 3) = false := by
  rw [show init3 2 3 = ⟨[0], [96], [3], 148552804714245632987894906905, 94083442985688900892333441039⟩ by decide +kernel]; exact n52

theorem root95 : search 47 (initSt 95) = false := by
  rw [show initSt 95 = ⟨[0], [95], [], 118842243771396506390315925505, 79228162514264337593543950339⟩ by decide +kernel]; exact n137

/-! ## Main results -/

/-- `D_4(C_3) = K_{4,4,4}` has no absolute mean graceful labeling. -/
theorem D4_C3_not_AMG : ¬ HasAMG (shadowGraph (cycleGraph 3) 4) := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg, x0, y0, hx0, hy0, h0, hb⟩ := normalise (valid_of_isAMG hf)
  rcases hb with h96 | h95
  · obtain ⟨g', hg', x0', y0', z, hx0', hy0', h0', h96', hz, hz47⟩ := sym96 hg hx0 hy0 h0 h96
    have hs := search_complete96 hg' hx0' hy0' h0' h96' hz hz47
    have hv : g' z = 2 ∨ g' z = 3 := by
      have := hg'.le z; rw [h96', lab_eq] at hz47; omega
    have hp : z.2 = 0 ∨ z.2 = 2 := by
      have : ∀ p : Fin 3, p ≠ 1 → p = 0 ∨ p = 2 := by decide
      exact this _ hz
    rcases hp with hp | hp <;> rcases hv with hv | hv <;> rw [hp, hv] at hs
    · rw [root96_0_2] at hs; exact Bool.false_ne_true hs
    · rw [root96_0_3] at hs; exact Bool.false_ne_true hs
    · rw [root96_2_2] at hs; exact Bool.false_ne_true hs
    · rw [root96_2_3] at hs; exact Bool.false_ne_true hs
  · have hs := search_complete hg hx0 hy0 h0 (Or.inr h95)
    rw [h95, root95] at hs
    exact Bool.false_ne_true hs

/-- Negative answer to the Jani–Kaneria Open Problem for shadow graphs: `D_m(C_{2k+1})` is not
AMG for all `m, k ≥ 1` (`m = 4`, `k = 1` fails). -/
theorem jani_kaneria_open_problem_negative :
    ¬ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → HasAMG (shadowGraph (cycleGraph (2 * k + 1)) m) :=
  fun h => D4_C3_not_AMG (h 4 1 (by norm_num) le_rfl)

end JaniKaneriaAMGShadow
