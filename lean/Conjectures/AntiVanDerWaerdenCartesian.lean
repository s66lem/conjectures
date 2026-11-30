import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic

/-! # Counterexamples to Conjecture 5.1 of Berikkyzy et al. -/

namespace AntiVanDerWaerdenCartesian

abbrev Vertex (k : ℕ) := Fin (k + 1) × Fin 2
def star (k : ℕ) : SimpleGraph (Fin (k + 1)) := SimpleGraph.starGraph 0
def kTwo : SimpleGraph (Fin 2) := ⊤
abbrev boxGraph (k : ℕ) := (star k).boxProd kTwo

variable {V : Type*} {H : SimpleGraph V} {k : ℕ}

def IsKPeripheral (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : Fin n ↪ V, ∀ i j, i ≠ j → G.dist (f i) (f j) = G.diam

def ExactColoring {r : ℕ} (c : V → Fin r) : Prop := Function.Surjective c

def IsConsecutiveAP (G : SimpleGraph V) (q : Fin k → V) : Prop :=
  Function.Injective q ∧ ∃ d : ℕ, 0 < d ∧
    ∀ i j : Fin k, j.val = i.val + 1 → G.dist (q i) (q j) = d

def IsGenuineAP (G : SimpleGraph V) (q : Fin k → V) : Prop :=
  Function.Injective q ∧ ∃ d : ℕ, 0 < d ∧
    ∀ i j : Fin k, G.dist (q i) (q j) = (Int.natAbs (i.val - j.val : ℤ)) * d

def Rainbow {r : ℕ} (c : V → Fin r) (q : Fin k → V) := Function.Injective (c ∘ q)

theorem genuine_implies_consecutive {q : Fin k → V} (h : IsGenuineAP H q) :
    IsConsecutiveAP H q := by
  obtain ⟨hi, d, hd, hp⟩ := h
  refine ⟨hi, d, hd, fun i j hij => ?_⟩
  simpa [hij] using hp i j

theorem star_is_tree (k : ℕ) : (star k).IsTree := SimpleGraph.isTree_starGraph 0

theorem kTwo_nontrivial_connected : Nontrivial (Fin 2) ∧ kTwo.Connected :=
  ⟨inferInstance, SimpleGraph.connected_top⟩

def starSteps (x y : ℕ) : ℕ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then 1 else 2

private theorem star_edist (x y : Fin (k+1)) :
    (star k).edist x y = (starSteps x.val y.val : ℕ) := by
  by_cases he : x = y
  · subst y
    simp [starSteps]
  have hv : x.val ≠ y.val := fun h => he (Fin.ext h)
  by_cases hc : x = 0 ∨ y = 0
  · have ha : (star k).Adj x y := SimpleGraph.starGraph_adj.mpr ⟨he, hc⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha]
    rcases hc with rfl | rfl <;> simp_all [starSteps]
  · have hx : x ≠ 0 := fun h => hc (Or.inl h)
    have hy : y ≠ 0 := fun h => hc (Or.inr h)
    have hd : (star k).edist x y = 2 := SimpleGraph.edist_eq_two_iff.mpr
      ⟨he, fun ha => hc (SimpleGraph.starGraph_adj.mp ha).2, 0,
        SimpleGraph.starGraph_center_adj' (Ne.symm hx), SimpleGraph.starGraph_center_adj' (Ne.symm hy)⟩
    have hx' : x.val ≠ 0 := fun h => hx (Fin.ext h)
    have hy' : y.val ≠ 0 := fun h => hy (Fin.ext h)
    simp [hd, starSteps, hv, hx', hy']

theorem star_dist_formula (x y : Fin (k+1)) :
    (star k).dist x y = starSteps x.val y.val := by
  simp [SimpleGraph.dist, star_edist]

theorem star_k_peripheral (hk : 2 ≤ k) : IsKPeripheral (star k) k := by
  have hleaf (i j : Fin k) (h : i ≠ j) : (star k).dist i.succ j.succ = 2 := by
    rw [star_dist_formula]
    have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [starSteps, hn]
  suffices hd : (star k).diam = 2 by
    exact ⟨⟨Fin.succ, Fin.succ_injective _⟩, fun i j h => (hleaf i j h).trans hd.symm⟩
  obtain ⟨x, y, hxy⟩ := (star k).exists_dist_eq_diam
  have hu : (star k).diam ≤ 2 := by
    rw [← hxy, star_dist_formula]
    unfold starSteps
    split_ifs <;> decide
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hl := (star k).dist_le_diam (u := i.succ) (v := j.succ)
    ((star k).connected_iff_ediam_ne_top.mp (star_is_tree k).connected)
  have hn : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  rw [hleaf i j hn] at hl
  omega

theorem box_distance_formula (u v : Vertex k) :
    (boxGraph k).dist u v = starSteps u.1.val v.1.val + (if u.2.val = v.2.val then 0 else 1) := by
  change ((star k □ kTwo).edist u v).toNat = _
  rw [SimpleGraph.edist_boxProd, star_edist]
  by_cases h : u.2 = v.2
  · simp [kTwo, h]
  · have hn : u.2.val ≠ v.2.val := fun he => h (Fin.ext he)
    simp [kTwo, SimpleGraph.edist_top, h, hn]

/-- The vertices in the second color class, in natural coordinates. -/
private def inB (x a : ℕ) : Prop := (x = 0 ↔ a = 0)
private instance (x a : ℕ) : Decidable (inB x a) := inferInstanceAs (Decidable (_ ↔ _))

def counterColor (hk : 4 ≤ k) (v : Vertex k) : Fin k :=
  if inB v.1.val v.2.val then ⟨1, by omega⟩
  else if v.1.val ≤ 2 then ⟨0, by omega⟩ else ⟨v.1.val - 1, by omega⟩

theorem counterColor_surjective (hk : 4 ≤ k) : ExactColoring (counterColor hk) := by
  intro c
  by_cases hz : c.val = 0
  · refine ⟨(0, 1), Fin.ext ?_⟩
    simp [counterColor, inB, hz]
  by_cases ho : c.val = 1
  · refine ⟨(0, 0), Fin.ext ?_⟩
    simp [counterColor, inB, ho]
  · refine ⟨(⟨c.val + 1, by omega⟩, 0), Fin.ext ?_⟩
    have h : ¬ c.val + 1 ≤ 2 := by omega
    simp [counterColor, inB, h]

private theorem color_one (hk : 4 ≤ k) (v : Vertex k) :
    (counterColor hk v).val = 1 ↔ inB v.1.val v.2.val := by
  unfold counterColor
  split_ifs <;> simp_all
  omega

/-- For distinct vertices, distance two means membership in the same bipartition class. -/
private theorem distance_two {u v : Vertex k} (h : u ≠ v) :
    (boxGraph k).dist u v = 2 ↔ (inB u.1.val u.2.val ↔ inB v.1.val v.2.val) := by
  rw [box_distance_formula]
  have hn : ¬(u.1.val = v.1.val ∧ u.2.val = v.2.val) :=
    fun he => h (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
  have ha := u.2.isLt
  have hb := v.2.isLt
  unfold starSteps inB
  split_ifs <;> omega

theorem counterexample_all_k (hk : 4 ≤ k) :
    ExactColoring (counterColor hk) ∧
      ∀ q : Fin k → Vertex k, IsConsecutiveAP (boxGraph k) q → ¬ Rainbow (counterColor hk) q := by
  refine ⟨counterColor_surjective hk, ?_⟩
  intro q hap hr
  obtain ⟨hq, d, _, hs⟩ := hap
  let b : Fin k := ⟨1, by omega⟩
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hr b
  have mem (i : Fin k) : inB (q i).1.val (q i).2.val ↔ i = t := by
    rw [← color_one hk]
    constructor
    · intro he
      exact hr ((Fin.ext he : counterColor hk (q i) = b).trans ht.symm)
    · rintro rfl
      exact congrArg Fin.val ht
  have step (i j : Fin k) (hij : j.val = i.val + 1) :
      d = 2 ↔ (i = t ↔ j = t) := by
    have hn : i ≠ j := fun he => by subst j; omega
    rw [← hs i j hij, distance_two (hq.ne hn), mem, mem]
  -- At least one of the disjoint edges (0,1) and (2,3) avoids t.
  have hd : d = 2 := by
    by_cases h : t.val ≤ 1
    · apply (step ⟨2, by omega⟩ ⟨3, by omega⟩ rfl).mpr
      simp only [Fin.ext_iff]
      omega
    · apply (step ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mpr
      simp only [Fin.ext_iff]
      omega
  -- An edge incident to t has exactly one endpoint in its color class.
  by_cases hz : t.val = 0
  · have he := (step t ⟨1, by omega⟩ (by change 1 = t.val + 1; omega)).mp hd
    have heq := congrArg Fin.val (he.mp rfl)
    change 1 = t.val at heq
    omega
  · let s : Fin k := ⟨t.val - 1, by omega⟩
    have he := (step s t (by change t.val = t.val - 1 + 1; omega)).mp hd
    have heq := congrArg Fin.val (he.mpr rfl)
    change t.val - 1 = t.val at heq
    omega

theorem counterexample_no_genuine_ap (hk : 4 ≤ k) (q : Fin k → Vertex k)
    (h : IsGenuineAP (boxGraph k) q) : ¬ Rainbow (counterColor hk) q :=
  (counterexample_all_k hk).2 q (genuine_implies_consecutive h)

/-- Every exact coloring of the given size forces a rainbow progression. -/
def Forces (G : SimpleGraph V) (k r : ℕ) : Prop :=
  ∀ c : V → Fin r, ExactColoring c → ∃ q : Fin k → V, IsConsecutiveAP G q ∧ Rainbow c q

private theorem exists_forcing (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    ∃ r, 0 < r ∧ Forces G k r := by
  refine ⟨Fintype.card V + 1, by omega, ?_⟩
  intro c hc
  have h := Fintype.card_le_of_surjective c hc
  simp at h

/-- The least positive number of colors forcing a rainbow progression. -/
noncomputable def aw (G : SimpleGraph V) [Fintype V] (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_forcing G k)

theorem anti_van_der_waerden_above_all_k (hk : 4 ≤ k) :
    k < aw (boxGraph k) k := by
  classical
  let r := aw (boxGraph k) k
  have spec : 0 < r ∧ Forces (boxGraph k) k r := Nat.find_spec (exists_forcing (boxGraph k) k)
  by_contra! h
  change r ≤ k at h
  let merge (a : Fin k) : Fin r := ⟨min a.val (r-1), by have := spec.1; omega⟩
  have onto : Function.Surjective merge := by
    intro a
    refine ⟨⟨a.val, by omega⟩, Fin.ext ?_⟩
    change min a.val (r-1) = a.val
    omega
  obtain ⟨q, hp, hr⟩ := spec.2 _ (onto.comp (counterColor_surjective hk))
  apply (counterexample_all_k hk).2 q hp
  intro i j hij
  exact hr (congrArg merge hij)

end AntiVanDerWaerdenCartesian
