import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! # Dominating zero forcing irredundant sets

Curtis, Hogben and Roux, *Zero forcing irredundant sets*, Question 7.9.
-/

namespace CurtisHogbenRouxZIR

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- Every outside vertex with a neighbour in a fort has a second neighbour in it. -/
def IsFort (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ z ∉ F, ∀ a ∈ F, G.Adj z a → ∃ b ∈ F, G.Adj z b ∧ b ≠ a

/-- The fort meets the distinguished set in exactly the specified vertex. -/
def IsPrivateFort (S F : Finset V) (v : V) : Prop :=
  IsFort G F ∧ v ∈ S ∧ v ∈ F ∧ ∀ w ∈ S, w ∈ F → w = v

def IsZIr (S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ F, IsPrivateFort G S F v

def IsMaximalZIr (S : Finset V) : Prop :=
  IsZIr G S ∧ ∀ T, S ⊆ T → IsZIr G T → T = S

def IsDominating (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

private def LeafAt (l w : V) : Prop :=
  G.Adj w l ∧ ∀ u, G.Adj l u → u = w

private def TwoOutside (S : Finset V) (w : V) : Prop :=
  ∃ a ∉ S, ∃ b ∉ S, G.Adj w a ∧ G.Adj w b ∧ a ≠ b

private def Suitable (S : Finset V) : Prop :=
  ∀ w ∈ S, (∀ u, ¬G.Adj w u) ∨ TwoOutside G S w ∨ ∃ l ∉ S, LeafAt G l w

private theorem maximize [Fintype V] (P : Finset V → Prop) (h : ∃ A, P A) :
    ∃ S, P S ∧ ∀ T, P T → T.card ≤ S.card := by
  classical
  let C := (univ : Finset (Finset V)).filter P
  have mem (A : Finset V) : A ∈ C ↔ P A := by simp [C]
  obtain ⟨A, hA⟩ := h
  obtain ⟨S, hS, bound⟩ := C.exists_max_image card ⟨A, (mem A).2 hA⟩
  exact ⟨S, (mem S).1 hS, fun T hT => bound T ((mem T).2 hT)⟩

private theorem suitable_isZIr [Fintype V] {S : Finset V} (h : Suitable G S) :
    IsZIr G S := by
  classical
  intro v hv
  let drop (l : V) := ∃ w ∈ S, w ≠ v ∧ ¬G.Adj w v ∧ LeafAt G l w ∧ ¬TwoOutside G S w
  let F := (univ : Finset V).filter (fun x => x = v ∨ x ∉ S ∧ ¬drop x)
  have mem (x : V) : x ∈ F ↔ x = v ∨ x ∉ S ∧ ¬drop x := by simp [F]
  have hvF := (mem v).2 (Or.inl rfl)
  have retained {w l : V} (hl : l ∉ S) (he : G.Adj w l)
      (hok : TwoOutside G S w ∨ G.Adj w v) : l ∈ F := by
    apply (mem l).2
    refine Or.inr ⟨hl, ?_⟩
    rintro ⟨u, _, _, huv, hleaf, htwo⟩
    obtain rfl := hleaf.2 w he.symm
    exact hok.elim htwo huv
  have second {z : V} (htwo : TwoOutside G S z) (a : V) :
      ∃ b ∈ F, G.Adj z b ∧ b ≠ a := by
    obtain ⟨b, hb, c, hc, hzb, hzc, hbc⟩ := htwo
    have both : TwoOutside G S z := ⟨b, hb, c, hc, hzb, hzc, hbc⟩
    by_cases e : b = a
    · exact ⟨c, retained hc hzc (Or.inl both), hzc, e ▸ hbc.symm⟩
    · exact ⟨b, retained hb hzb (Or.inl both), hzb, e⟩
  refine ⟨F, ⟨⟨v, hvF⟩, ?_⟩, hv, hvF, ?_⟩
  · intro z hz a ha hza
    have hzv : z ≠ v := fun e => hz (e ▸ hvF)
    by_cases hzS : z ∈ S
    · rcases h z hzS with hiso | htwo | ⟨l, hl, hleaf⟩
      · exact (hiso a hza).elim
      · exact second htwo a
      · by_cases hzvAdj : G.Adj z v
        · by_cases hav : a = v
          · exact ⟨l, retained hl hleaf.1 (Or.inr hzvAdj), hleaf.1, fun e => hl ((e.trans hav) ▸ hv)⟩
          · exact ⟨v, hvF, hzvAdj, Ne.symm hav⟩
        · rcases (mem a).1 ha with rfl | ⟨haS, hkeep⟩
          · exact (hzvAdj hza).elim
          · by_cases hal : a = l
            · subst a
              have htwo : TwoOutside G S z := by
                by_contra hn
                exact hkeep ⟨z, hzS, hzv, hzvAdj, hleaf, hn⟩
              exact second htwo l
            · have htwo : TwoOutside G S z := ⟨a, haS, l, hl, hza, hleaf.1, hal⟩
              exact ⟨l, retained hl hleaf.1 (Or.inl htwo), hleaf.1, Ne.symm hal⟩
    · have hd : drop z := by
        by_contra hn
        exact hz ((mem z).2 (Or.inr ⟨hzS, hn⟩))
      obtain ⟨w, hw, hwv, _, hleaf, _⟩ := hd
      obtain rfl := hleaf.2 a hza
      exact ((mem a).1 ha).elim (fun e => (hwv e).elim) (fun q => (q.1 hw).elim)
  · intro w hw hwF
    exact ((mem w).1 hwF).elim id (fun q => (q.1 hw).elim)

/-- Each leaf either belongs to the initial set or has its centre in that set.
Maximizing the centres handles a component consisting of a single edge as well. -/
private theorem leaf_centres [Fintype V] :
    ∃ A : Finset V, (∀ w ∈ A, ∃ l ∉ A, LeafAt G l w) ∧
      ∀ l w, LeafAt G l w → l ∈ A ∨ w ∈ A := by
  classical
  let P (A : Finset V) := ∀ w ∈ A, ∃ l ∉ A, LeafAt G l w
  obtain ⟨A, hA, bound⟩ := maximize P ⟨∅, by simp [P]⟩
  refine ⟨A, hA, ?_⟩
  intro l w hl
  by_contra! hn
  have hins : P (insert w A) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzA
    · exact ⟨l, mem_insert.not.mpr (not_or.mpr ⟨hl.1.ne.symm, hn.1⟩), hl⟩
    · obtain ⟨k, hk, hleaf⟩ := hA z hzA
      have hkw : k ≠ w := by
        rintro rfl
        apply hn.1
        rw [hleaf.2 l hl.1]
        exact hzA
      exact ⟨k, mem_insert.not.mpr (not_or.mpr ⟨hkw, hk⟩), hleaf⟩
  have hle := bound _ hins
  rw [card_insert_of_notMem hn.2] at hle
  omega

/-- Every finite simple graph has a dominating zero forcing irredundant set. -/
theorem exists_dominating_isZIr [Fintype V] :
    ∃ S, IsDominating G S ∧ IsZIr G S := by
  classical
  obtain ⟨A, hA, covers⟩ := leaf_centres G
  have hbase : Suitable G A := fun w hw => Or.inr (Or.inr (hA w hw))
  obtain ⟨S, ⟨hAS, hs⟩, bound⟩ := maximize (fun S => A ⊆ S ∧ Suitable G S)
    ⟨A, Subset.rfl, hbase⟩
  refine ⟨S, ?_, suitable_isZIr G hs⟩
  intro v
  by_contra! hn
  have outside {u} (hu : G.Adj v u) : u ∉ insert v S := by
    simp only [mem_insert, not_or]
    exact ⟨hu.ne.symm, fun h => hn.2 u h hu⟩
  have atV : (∀ u, ¬G.Adj v u) ∨ TwoOutside G (insert v S) v := by
    by_cases he : ∃ u, G.Adj v u
    · obtain ⟨u, hu⟩ := he
      by_cases he' : ∃ z, G.Adj v z ∧ z ≠ u
      · obtain ⟨z, hz, hzu⟩ := he'
        exact Or.inr ⟨z, outside hz, u, outside hu, hz, hu, hzu⟩
      · have hleaf : LeafAt G v u := ⟨hu.symm, fun z hz => by
          by_contra hzu
          exact he' ⟨z, hz, hzu⟩⟩
        exact ((covers v u hleaf).elim (fun h => hn.1 (hAS h))
          (fun h => hn.2 u (hAS h) hu)).elim
    · exact Or.inl (fun u hu => he ⟨u, hu⟩)
  have hins : Suitable G (insert v S) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact atV.imp_right Or.inl
    · have keep {z} (hz : z ∉ S) (he : G.Adj w z) : z ∉ insert v S := by
        simp only [mem_insert, not_or]
        exact ⟨fun e => hn.2 w hw (e ▸ he.symm), hz⟩
      rcases hs w hw with hi | ⟨a, ha, b, hb, hwa, hwb, hab⟩ | ⟨l, hl, he⟩
      · exact Or.inl hi
      · exact Or.inr (Or.inl ⟨a, keep ha hwa, b, keep hb hwb, hwa, hwb, hab⟩)
      · exact Or.inr (Or.inr ⟨l, keep hl he.1, he⟩)
  have hle := bound (insert v S) ⟨hAS.trans (subset_insert _ _), hins⟩
  rw [card_insert_of_notMem hn.1] at hle
  omega

open scoped Classical in
/-- Minimum size of a dominating set. -/
noncomputable def dominationNumber [Fintype V] : ℕ :=
  Nat.find (p := fun n => ∃ S : Finset V, IsDominating G S ∧ S.card = n)
    ⟨_, univ, fun v => Or.inl (mem_univ v), rfl⟩

open scoped Classical in
/-- Maximum size of an inclusion-maximal ZIr-set. -/
noncomputable def upperZIrNumber [Fintype V] : ℕ :=
  ((univ : Finset (Finset V)).filter (IsMaximalZIr G)).sup card

private theorem le_upper [Fintype V] {A : Finset V} (ha : IsZIr G A) :
    A.card ≤ upperZIrNumber G := by
  classical
  obtain ⟨S, hs, bound⟩ := maximize (IsZIr G) ⟨A, ha⟩
  have hmax : IsMaximalZIr G S := ⟨hs, fun T hST hT =>
    (eq_of_subset_of_card_le hST (bound T hT)).symm⟩
  exact (bound A ha).trans (le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, hmax⟩))

/-- Curtis–Hogben–Roux, Question 7.9. -/
theorem gamma_le_ZIR [Fintype V] : dominationNumber G ≤ upperZIrNumber G := by
  classical
  obtain ⟨S, hd, hz⟩ := exists_dominating_isZIr G
  exact (Nat.find_min' _ ⟨S, hd, rfl⟩).trans (le_upper G hz)

/-- Both numbers are one for the complete graph on two vertices. -/
theorem sharp_K2 :
    dominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
    upperZIrNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  let K : SimpleGraph (Fin 2) := ⊤
  have hD : ∀ S : Finset (Fin 2), IsDominating K S → 1 ≤ S.card := by
    unfold IsDominating
    decide
  have hF : ∀ F : Finset (Fin 2), IsFort K F → F = univ := by
    simp only [IsFort, Finset.nonempty_iff_ne_empty]
    decide
  have hsmall : ∀ S : Finset (Fin 2), (∀ v ∈ S, ∀ w ∈ S, w = v) → S.card ≤ 1 := by
    decide
  have hZ {S : Finset (Fin 2)} (hz : IsZIr K S) : S.card ≤ 1 := by
    apply hsmall
    intro v hv w hw
    obtain ⟨F, hf, _, _, hp⟩ := hz v hv
    apply hp w hw
    rw [hF F hf]
    exact mem_univ w
  classical
  have hlo : 1 ≤ dominationNumber K := by
    obtain ⟨S, hd, he⟩ := Nat.find_spec (show ∃ n, ∃ S : Finset (Fin 2),
      IsDominating K S ∧ S.card = n from ⟨_, univ, fun v => Or.inl (mem_univ v), rfl⟩)
    change S.card = dominationNumber K at he
    rw [← he]
    exact hD S hd
  have hhi : upperZIrNumber K ≤ 1 := by
    apply Finset.sup_le
    intro S hS
    exact hZ ((mem_filter.mp hS).2.1)
  have h := gamma_le_ZIR K
  change dominationNumber K = 1 ∧ upperZIrNumber K = 1
  omega

end CurtisHogbenRouxZIR
