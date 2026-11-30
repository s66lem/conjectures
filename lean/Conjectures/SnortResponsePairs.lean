import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! A fixed reply to the last move in normal-play Snort. -/

namespace SnortResponsePairs

open SimpleGraph Function Finset

variable {V : Type*}

/-- Membership of the second vertex in the closed neighborhood of the first. -/
def Closed (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

variable [DecidableEq V]

/-- A player may use a new vertex outside every opposing closed neighborhood. -/
def Legal (G : SimpleGraph V) (own opp : Finset V) (x : V) : Prop :=
  x ∉ own ∧ ∀ y ∈ opp, ¬ Closed G y x

/-- Blue is to move. Every legal choice must receive the prescribed legal
reply and lead to another winning position. With no legal blue move this
constructor has no further premises to discharge. -/
inductive WinsFrom (G : SimpleGraph V) (r : V → V) : Finset V → Finset V → Prop
  | turn {B R} :
      (∀ x, Legal G B R x → Legal G R (insert x B) (r x)) →
      (∀ x, Legal G B R x → WinsFrom G r (insert x B) (insert (r x) R)) →
      WinsFrom G r B R

def IsLastMoveStrategy (G : SimpleGraph V) (r : V → V) : Prop :=
  WinsFrom G r ∅ ∅

def IsOpposable (G : SimpleGraph V) : Prop :=
  ∃ f : G ≃g G, (fun x => f (f x)) = id ∧ ∀ x, f x ≠ x ∧ ¬ G.Adj x (f x)

private lemma wins_step {G : SimpleGraph V} {r : V → V} {B R : Finset V}
    (h : WinsFrom G r B R) {x} (hx : Legal G B R x) :
    Legal G R (insert x B) (r x) ∧ WinsFrom G r (insert x B) (insert (r x) R) := by
  cases h with | turn reply next => exact ⟨reply x hx, next x hx⟩

omit [DecidableEq V] in
private lemma closed_comm {G : SimpleGraph V} {x y : V} : Closed G x y ↔ Closed G y x :=
  or_congr eq_comm (G.adj_comm x y)

private lemma wins_of_conditions [Fintype V] (G : SimpleGraph V) (r : V → V)
    (ha : ∀ x, ¬ Closed G x (r x)) (hb : Injective r)
    (hc : ∀ u w, u ≠ w → (Closed G w (r u) ↔ Closed G u (r w)))
    (B : Finset V) : WinsFrom G r B (B.image r) := by
  apply WinsFrom.turn
  · intro x hx
    constructor
    · intro h
      obtain ⟨w, hw, he⟩ := mem_image.mp h
      exact hx.1 (hb he ▸ hw)
    · intro w hw
      rcases mem_insert.mp hw with he | hw
      · simpa only [he] using ha x
      · have hne : x ≠ w := fun he => hx.1 (he.symm ▸ hw)
        intro h
        exact hx.2 (r w) (mem_image_of_mem r hw) (closed_comm.mp ((hc x w hne).mp h))
  · intro x hx
    simpa only [image_insert] using wins_of_conditions G r ha hb hc (insert x B)
termination_by Fintype.card V - B.card
decreasing_by
  have hlt := Finset.card_lt_card (Finset.ssubset_insert hx.1)
  have hle := Finset.card_le_univ (insert x B)
  omega

theorem isLastMoveStrategy_iff [Fintype V] (G : SimpleGraph V) (r : V → V) :
    IsLastMoveStrategy G r ↔ (∀ x, ¬ Closed G x (r x)) ∧ Injective r ∧
      (∀ u w, u ≠ w → (Closed G w (r u) ↔ Closed G u (r w))) := by
  constructor
  · intro h
    change WinsFrom G r ∅ ∅ at h
    have first (x : V) := wins_step h (x := x) (by simp [Legal])
    have ha (x : V) : ¬ Closed G x (r x) := (first x).1.2 x (by simp)
    have second (u w : V) (hne : u ≠ w) (hw : ¬ Closed G u (r w)) :
        r u ≠ r w ∧ ¬ Closed G w (r u) := by
      have hl : Legal G (insert w ∅) (insert (r w) ∅) u := by
        simpa [Legal, hne] using (mt closed_comm.mp hw : ¬ Closed G (r w) u)
      have step := (wins_step (first w).2 hl).1
      exact ⟨by simpa using step.1, step.2 w (by simp)⟩
    refine ⟨ha, ?_, ?_⟩
    · intro u w he
      by_contra hn
      exact (second u w hn (he ▸ ha u)).1 he
    · intro u w hn
      exact ⟨fun hu => by by_contra hw; exact (second u w hn hw).2 hu,
        fun hw => by by_contra hu; exact (second w u hn.symm hu).2 hw⟩
  · rintro ⟨ha, hb, hc⟩
    simpa [IsLastMoveStrategy] using wins_of_conditions G r ha hb hc ∅

/-- The automorphism has the very same underlying reply map. -/
theorem involutive_strategy_iff [Fintype V] (G : SimpleGraph V) (r : V → V) :
    IsLastMoveStrategy G r ∧ Involutive r ↔
      ∃ f : G ≃g G, (fun x => f x) = r ∧ (fun x => f (f x)) = id ∧
        ∀ x, f x ≠ x ∧ ¬ G.Adj x (f x) := by
  constructor
  · rintro ⟨hs, hi⟩
    obtain ⟨ha, hb, hc⟩ := (isLastMoveStrategy_iff G r).mp hs
    have swap (u w : V) : Closed G w (r u) ↔ Closed G u (r w) := by
      by_cases e : u = w
      · subst w; rfl
      · exact hc u w e
    let f : G ≃g G := {
      toEquiv := ⟨r, r, hi, hi⟩
      map_rel_iff' := by
        intro x y
        change G.Adj (r x) (r y) ↔ G.Adj x y
        by_cases e : x = y
        · subst y; simp
        · have h := (swap y (r x)).trans closed_comm
          simpa [Closed, hi x, e, show r x ≠ r y from fun h => e (hb h)] using h }
    exact ⟨f, rfl, funext hi, fun x =>
      ⟨fun e => ha x (Or.inl e.symm), fun h => ha x (Or.inr h)⟩⟩
  · rintro ⟨f, rfl, hff, hf⟩
    have hi (x : V) : f (f x) = x := congrFun hff x
    refine ⟨(isLastMoveStrategy_iff G _).mpr ⟨?_, f.injective, ?_⟩, hi⟩
    · rintro x (he | he)
      · exact (hf x).1 he.symm
      · exact (hf x).2 he
    · intro u w _
      have h : Closed G (f w) (f (f u)) ↔ Closed G w (f u) :=
        or_congr f.injective.eq_iff f.map_rel_iff
      rw [hi] at h
      exact h.symm.trans closed_comm

theorem isOpposable_iff [Fintype V] (G : SimpleGraph V) :
    IsOpposable G ↔ ∃ r : V → V, IsLastMoveStrategy G r ∧ Involutive r := by
  constructor
  · rintro ⟨f, hi, hf⟩
    exact ⟨f, (involutive_strategy_iff G f).mpr ⟨f, rfl, hi, hf⟩⟩
  · rintro ⟨r, hr⟩
    obtain ⟨f, _, hi, hf⟩ := (involutive_strategy_iff G r).mp hr
    exact ⟨f, hi, hf⟩

/-- Parameter zero gives eight vertices; parameter m gives 8(m+1). -/
abbrev Vertex (m : ℕ) := Fin (8 * (m + 1))

private def Next {m : ℕ} (x y : Vertex m) : Prop :=
  x.val + 1 = y.val ∨ (x.val + 1 = 8 * (m + 1) ∧ y.val = 0)

private def Rim {m : ℕ} (x y : Vertex m) : Prop := Next x y ∨ Next y x

private def Rung {m : ℕ} (x y : Vertex m) : Prop :=
  x.val + 4 * (m + 1) = y.val ∨ y.val + 4 * (m + 1) = x.val

/-- The Möbius ladder on the cyclically ordered vertices of a regular 8(m+1)-gon. -/
def mobiusLadder (m : ℕ) : SimpleGraph (Vertex m) where
  Adj x y := Rim x y ∨ Rung x y
  symm := ⟨by intro x y; unfold Rim Rung; tauto⟩
  loopless := ⟨by intro x; unfold Rim Next Rung; omega⟩

/-- Rotate by d, reducing the sum by one circumference when needed. -/
private def rotate {m : ℕ} (d x : Vertex m) : Vertex m :=
  if h : d.val + x.val < 8 * (m + 1) then ⟨d.val + x.val, h⟩
  else ⟨d.val + x.val - 8 * (m + 1), by have := d.isLt; have := x.isLt; omega⟩

private lemma rotate_val {m : ℕ} (d x : Vertex m) :
    (rotate d x).val = d.val + x.val ∨
    (rotate d x).val + 8 * (m + 1) = d.val + x.val := by
  unfold rotate
  split
  · exact Or.inl rfl
  · right
    exact Nat.sub_add_cancel (by omega)

/-- Move forward a quarter turn on even vertices and backward on odd ones. -/
def ladderResponse (m : ℕ) (x : Vertex m) : Vertex m :=
  rotate (if x.val % 2 = 0 then ⟨2 * (m + 1), by omega⟩
    else ⟨6 * (m + 1), by omega⟩) x

private lemma response_val {m : ℕ} (x : Vertex m) :
    (if x.val % 2 = 0 then
      (ladderResponse m x).val = x.val + 2 * (m + 1) ∨
      x.val = (ladderResponse m x).val + 6 * (m + 1)
    else
      (ladderResponse m x).val = x.val + 6 * (m + 1) ∨
      x.val = (ladderResponse m x).val + 2 * (m + 1)) := by
  unfold ladderResponse
  split
  · have h := rotate_val (⟨2 * (m + 1), by omega⟩ : Vertex m) x
    simp only at h
    omega
  · have h := rotate_val (⟨6 * (m + 1), by omega⟩ : Vertex m) x
    simp only at h
    omega

private lemma response_parity {m : ℕ} (x : Vertex m) :
    (ladderResponse m x).val % 2 = x.val % 2 := by
  have h := response_val x
  split at h <;> omega

private lemma ladder_avoids {m : ℕ} (x : Vertex m) :
    ¬ Closed (mobiusLadder m) x (ladderResponse m x) := by
  have h := response_val x
  change ¬ (x = _ ∨ Rim x _ ∨ Rung x _)
  simp only [Fin.ext_iff, Rim, Next, Rung]
  split at h <;> omega

private lemma ladder_injective (m : ℕ) : Injective (ladderResponse m) := by
  intro x y he
  have hv := congrArg Fin.val he
  have px := response_parity x
  have py := response_parity y
  have hx := response_val x
  have hy := response_val y
  apply Fin.ext
  split at hx <;> split at hy <;> omega

private lemma closed_parts {m : ℕ} {x y : Vertex m} :
    Closed (mobiusLadder m) x y ↔
      if x.val % 2 = y.val % 2 then x.val = y.val ∨ Rung x y else Rim x y := by
  change (x = y ∨ Rim x y ∨ Rung x y) ↔ _
  simp only [Fin.ext_iff, Rim, Next, Rung]
  split <;> omega

private lemma ladder_exchange {m : ℕ} (x y : Vertex m) :
    Closed (mobiusLadder m) y (ladderResponse m x) →
      Closed (mobiusLadder m) x (ladderResponse m y) := by
  rw [closed_parts, closed_parts, response_parity, response_parity]
  have hx := response_val x
  have hy := response_val y
  simp only [Rung, Rim, Next]
  split at hx <;> split at hy <;> split <;> split <;> omega

theorem ladder_response_is_strategy (m : ℕ) :
    IsLastMoveStrategy (mobiusLadder m) (ladderResponse m) := by
  exact (isLastMoveStrategy_iff _ _).mpr ⟨ladder_avoids, ladder_injective m,
    fun x y _ => ⟨ladder_exchange x y, ladder_exchange y x⟩⟩

abbrev V8 : SimpleGraph (Fin 8) := mobiusLadder 0

theorem v8_response_is_strategy : IsLastMoveStrategy V8 (ladderResponse 0) :=
  ladder_response_is_strategy 0

private def antipode {m : ℕ} (x : Vertex m) : Vertex m :=
  rotate ⟨4 * (m + 1), by omega⟩ x

private lemma rung_antipode {m : ℕ} (x : Vertex m) : Rung x (antipode x) := by
  have h := rotate_val (⟨4 * (m + 1), by omega⟩ : Vertex m) x
  change _ = _ ∨ _ at h
  unfold Rung antipode
  simp only at h
  omega

private lemma rung_unique {m : ℕ} {x y z : Vertex m} (hy : Rung x y) (hz : Rung x z) :
    y = z := by unfold Rung at *; apply Fin.ext; omega

private lemma rung_rim {m : ℕ} {x y z t : Vertex m}
    (hxy : Rung x y) (hzt : Rung z t) (hxz : Rim x z) : Rim y t := by
  unfold Rung at *
  simp only [Rim, Next] at *
  omega

private lemma rim_alternative {m : ℕ} (x y : Vertex m) :
    ∃ z, Rim x z ∧ z ≠ y := by
  let a : Vertex m := ⟨1, by omega⟩
  let b : Vertex m := ⟨8 * (m + 1) - 1, by omega⟩
  have ha := rotate_val a x
  have hb := rotate_val b x
  change _ = 1 + _ ∨ _ = 1 + _ at ha
  change _ = 8 * (m + 1) - 1 + _ ∨ _ = 8 * (m + 1) - 1 + _ at hb
  simp only [Rim, Next]
  by_cases hy : y = rotate a x
  · refine ⟨rotate b x, by omega, ?_⟩
    intro he
    have := congrArg Fin.val (he.trans hy)
    omega
  · exact ⟨rotate a x, by omega, Ne.symm hy⟩

private lemma rim_unique_common {m : ℕ} {x y z t : Vertex m}
    (hy : Rim x y) (hz : Rim x z) (hne : y ≠ z)
    (hyt : (mobiusLadder m).Adj y t) (hzt : (mobiusLadder m).Adj z t) : t = x := by
  change Rim y t ∨ Rung y t at hyt
  change Rim z t ∨ Rung z t at hzt
  have hval : y.val ≠ z.val := fun he => hne (Fin.ext he)
  apply Fin.ext
  simp only [Rim, Next, Rung] at *
  omega

/-- An intrinsic test distinguishes the rim edges from the rungs. -/
private def SingleCommon {A : Type*} (G : SimpleGraph A) (x y : A) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ z ≠ y ∧ ∀ t, G.Adj y t → G.Adj z t → t = x

private lemma rim_iff {m : ℕ} (x y : Vertex m) :
    Rim x y ↔ SingleCommon (mobiusLadder m) x y := by
  constructor
  · intro h
    obtain ⟨z, hz, hne⟩ := rim_alternative x y
    exact ⟨Or.inl h, z, Or.inl hz, hne, fun _ => rim_unique_common h hz hne.symm⟩
  · rintro ⟨hxy, z, hxz, hne, hcommon⟩
    rcases hxy with h | h
    · exact h
    rcases hxz with hz | hz
    · have ht := rung_antipode z
      have he := hcommon _ (Or.inl (rung_rim h ht hz)) (Or.inr ht)
      rw [he] at ht
      simp only [Rim, Next] at hz
      unfold Rung at ht
      omega
    · exact (hne (rung_unique hz h)).elim

private lemma map_rim {m : ℕ} (f : mobiusLadder m ≃g mobiusLadder m)
    {x y : Vertex m} (h : Rim x y) : Rim (f x) (f y) := by
  obtain ⟨hxy, z, hxz, hne, ht⟩ := (rim_iff x y).mp h
  refine (rim_iff _ _).mpr ⟨f.map_rel_iff.mpr hxy, f z, f.map_rel_iff.mpr hxz,
    fun e => hne (f.injective e), ?_⟩
  intro u hyu hzu
  obtain ⟨t, rfl⟩ := f.surjective u
  exact congrArg f (ht t (f.map_rel_iff.mp hyu) (f.map_rel_iff.mp hzu))

private def reflect {m : ℕ} (a x : Vertex m) : Vertex m :=
  if h : x.val ≤ a.val then ⟨a.val - x.val, by have := a.isLt; omega⟩
  else ⟨8 * (m + 1) + a.val - x.val, by omega⟩

private lemma reflect_val {m : ℕ} (a x : Vertex m) :
    (reflect a x).val + x.val = a.val ∨
    (reflect a x).val + x.val = a.val + 8 * (m + 1) := by
  unfold reflect
  split <;> simp only <;> omega

private lemma rotate_rim {m : ℕ} (a : Vertex m) {x y : Vertex m} (h : Rim x y) :
    Rim (rotate a x) (rotate a y) := by
  have hx := rotate_val a x
  have hy := rotate_val a y
  simp only [Rim, Next] at *
  omega

private lemma reflect_rim {m : ℕ} (a : Vertex m) {x y : Vertex m} (h : Rim x y) :
    Rim (reflect a x) (reflect a y) := by
  have hx := reflect_val a x
  have hy := reflect_val a y
  simp only [Rim, Next] at *
  omega

private lemma rotate_inj {m : ℕ} (a : Vertex m) : Injective (rotate a) := by
  intro x y h
  have hx := rotate_val a x
  have hy := rotate_val a y
  rw [h] at hx
  apply Fin.ext
  omega

private lemma reflect_inj {m : ℕ} (a : Vertex m) : Injective (reflect a) := by
  intro x y h
  have hx := reflect_val a x
  have hy := reflect_val a y
  rw [h] at hx
  apply Fin.ext
  omega

private def zeroV (m : ℕ) : Vertex m := ⟨0, by omega⟩
private def oneV (m : ℕ) : Vertex m := ⟨1, by omega⟩

private lemma rim_two {m : ℕ} {v p q t : Vertex m}
    (hp : Rim v p) (hq : Rim v q) (ht : Rim v t) (hqp : q ≠ p) (htp : t ≠ p) : q = t := by
  simp only [Rim, Next, ne_eq, Fin.ext_iff] at *
  omega

/-- Two consecutive images determine an injective map preserving rim edges. -/
private lemma rim_determined {m : ℕ} {f g : Vertex m → Vertex m}
    (hf : Injective f) (hg : Injective g)
    (rf : ∀ {x y}, Rim x y → Rim (f x) (f y))
    (rg : ∀ {x y}, Rim x y → Rim (g x) (g y))
    (h0 : f (zeroV m) = g (zeroV m)) (h1 : f (oneV m) = g (oneV m)) : f = g := by
  suffices h : ∀ (i : ℕ) (hi : i < 8 * (m + 1)), f ⟨i, hi⟩ = g ⟨i, hi⟩ by
    funext x
    exact h x.val x.isLt
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro _; exact h0
  | one => intro _; exact h1
  | more i hprev hcurr =>
    intro hi
    let p : Vertex m := ⟨i, by omega⟩
    let v : Vertex m := ⟨i+1, by omega⟩
    let t : Vertex m := ⟨i+2, hi⟩
    have ep : f p = g p := hprev p.isLt
    have ev : f v = g v := hcurr v.isLt
    have hp : Rim v p := Or.inr (Or.inl rfl)
    have ht : Rim v t := Or.inl (Or.inl rfl)
    have ne : t ≠ p := by simp [t, p, Fin.ext_iff]
    exact rim_two (rf hp) (rf ht) (ev ▸ rg ht) (fun e => ne (hf e))
      (fun e => ne (hg (e.trans ep)))

private lemma rim_dihedral {m : ℕ} (f : mobiusLadder m ≃g mobiusLadder m) :
    (fun x => f x) = rotate (f (zeroV m)) ∨ (fun x => f x) = reflect (f (zeroV m)) := by
  let a := f (zeroV m)
  have rot0 : rotate a (zeroV m) = a := by
    have h := rotate_val a (zeroV m)
    change _ = a.val + 0 ∨ _ = a.val + 0 at h
    apply Fin.ext; omega
  have ref0 : reflect a (zeroV m) = a := by
    have h := reflect_val a (zeroV m)
    change _ + 0 = _ ∨ _ + 0 = _ at h
    apply Fin.ext; omega
  have one : Rim (zeroV m) (oneV m) := Or.inl (Or.inl rfl)
  have h := map_rim f one
  change Rim a (f (oneV m)) at h
  by_cases e : f (oneV m) = rotate a (oneV m)
  · exact Or.inl (rim_determined f.injective (rotate_inj a) (map_rim f) (rotate_rim a) rot0.symm e)
  · apply Or.inr
    apply rim_determined f.injective (reflect_inj a) (map_rim f) (reflect_rim a) ref0.symm
    have hr := rotate_val a (oneV m)
    have hs := reflect_val a (oneV m)
    change _ = a.val + 1 ∨ _ = a.val + 1 at hr
    change _ + 1 = _ ∨ _ + 1 = _ at hs
    simp only [Rim, Next, Fin.ext_iff] at h e ⊢
    omega

theorem ladder_not_opposable (m : ℕ) : ¬ IsOpposable (mobiusLadder m) := by
  rintro ⟨f, hi, hf⟩
  let a := f (zeroV m)
  rcases rim_dihedral f with hr | hs
  · have h := rotate_val a a
    have e : rotate a a = zeroV m :=
      (congrFun hr a).symm.trans (congrFun hi (zeroV m))
    rw [e] at h
    change 0 = _ ∨ 0 + _ = _ at h
    obtain ⟨hne, hfar⟩ := hf (zeroV m)
    change a ≠ zeroV m at hne
    have ha : a.val ≠ 0 := fun he => hne (Fin.ext he)
    apply hfar
    right
    change 0 + 4 * (m + 1) = a.val ∨ _
    left; omega
  · let x : Vertex m := ⟨a.val / 2, by have := a.isLt; omega⟩
    have h := reflect_val a x
    have e : f x = reflect a x := congrFun hs x
    rw [← e] at h
    have hx : x.val = a.val / 2 := rfl
    obtain ⟨hne, hfar⟩ := hf x
    have hd : (f x).val ≠ x.val := fun he => hne (Fin.ext he)
    apply hfar
    exact Or.inl (Or.inl (Or.inl (by omega)))

theorem v8_not_opposable : ¬ IsOpposable V8 := ladder_not_opposable 0

end SnortResponsePairs
