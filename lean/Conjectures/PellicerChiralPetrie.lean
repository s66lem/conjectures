import Mathlib

/-!
# Chiral polytopes of rank `4k` with unequal left and right Petrie paths

Group-theoretic core of the construction answering Problem 10 of D. Pellicer,
*Developments and open problems on chiral polytopes*, Ars Math. Contemp. 5 (2012), 333–354.

Conventions.
* The rank is `d = n + 4`; `Fin (n + 4)` is `{0, …, d-1}`.
* Permutations compose as functions: `(f * g) x = f (g x)`.
* `rho n k` is the transposition `(k, k+1)`, `t = rho n (n+1) = (d-3, d-2)`.
* `Q` is an arbitrary group and `ψ : Fin (n + 4) → Q` satisfies `ψ (t j) * ψ j = 1`
  (`Admissible`).
* Equation numbers (2.4)–(2.6) refer to Pellicer (2012).
* The group `Γ = Gamma ψ Set.univ` acts on `A_d × Q`; `σ_i = sigma ψ i`,
  `τ_{i,j} = tau ψ i j = σ_i ⋯ σ_j`, and `Γ_K = Gamma ψ K`.

Every element of `Γ` has the form `mk w χ : (x, q) ↦ (w x t^{ε(w)}, χ x * q)` with `ε(w)` the
parity of `w`; this normal form drives all proofs.
-/

namespace PellicerChiralPetrie

open Equiv Equiv.Perm

/-! ## Adjacent transpositions -/

section Rho

variable (n : ℕ)

/-- The adjacent transposition `(k, k+1)` of `{0, …, n+3}`; the identity if `k + 1 > n + 3`. -/
def rho (k : ℕ) : Perm (Fin (n + 4)) :=
  if h : k + 1 < n + 4 then swap ⟨k, by omega⟩ ⟨k + 1, h⟩ else 1

/-- The top point `d - 1 = n + 3`. -/
def top : Fin (n + 4) := ⟨n + 3, by omega⟩

variable {n}

theorem fin_ne {a b : Fin (n + 4)} (h : (a : ℕ) ≠ b) : a ≠ b := fun e => h (congrArg Fin.val e)

theorem rho_val (k : ℕ) (v : Fin (n + 4)) :
    ((rho n k v : Fin (n + 4)) : ℕ) =
      if k + 1 < n + 4 ∧ (v : ℕ) = k then k + 1
      else if k + 1 < n + 4 ∧ (v : ℕ) = k + 1 then k else v := by
  unfold rho
  by_cases h : k + 1 < n + 4
  · rw [dif_pos h, swap_apply_def]
    by_cases h1 : v = ⟨k, by omega⟩
    · subst h1; simp [h]
    · by_cases h2 : v = ⟨k + 1, h⟩
      · subst h2; simp [h]
      · rw [if_neg h1, if_neg h2]
        have h1' : (v : ℕ) ≠ k := fun e => h1 (Fin.ext e)
        have h2' : (v : ℕ) ≠ k + 1 := fun e => h2 (Fin.ext e)
        simp [h1', h2']
  · rw [dif_neg h]; simp [h]

theorem perm_ext_val {f g : Perm (Fin (n + 4))}
    (h : ∀ v : Fin (n + 4), ((f v : Fin (n + 4)) : ℕ) = g v) : f = g :=
  Equiv.ext fun v => Fin.ext (h v)

theorem rho_apply_eq_self (k : ℕ) (v : Fin (n + 4)) (h1 : (v : ℕ) ≠ k) (h2 : (v : ℕ) ≠ k + 1) :
    rho n k v = v :=
  Fin.ext (by rw [rho_val]; simp [h1, h2])

theorem rho_mul_self (k : ℕ) : rho n k * rho n k = 1 := by
  unfold rho; split_ifs <;> simp

theorem rho_inv (k : ℕ) : (rho n k)⁻¹ = rho n k :=
  inv_eq_of_mul_eq_one_right (rho_mul_self k)

theorem rho_mul_cancel_left (k : ℕ) (w : Perm (Fin (n + 4))) : rho n k * (rho n k * w) = w := by
  rw [← mul_assoc, rho_mul_self, one_mul]

theorem rhoC (a b : ℕ) (h : a + 2 ≤ b ∨ b + 2 ≤ a) : Commute (rho n a) (rho n b) :=
  perm_ext_val fun v => by
    simp only [Perm.mul_apply, rho_val]
    split_ifs <;> omega

theorem sign_rho (k : ℕ) (hk : k + 1 < n + 4) : sign (rho n k) = -1 := by
  unfold rho; rw [dif_pos hk]; exact sign_swap (fin_ne (by simp))

theorem sign_rho_mul_rho (a b : ℕ) (ha : a ≤ n + 2) (hb : b ≤ n + 2) :
    sign (rho n a * rho n b) = 1 := by
  rw [Perm.sign_mul, sign_rho a (by omega), sign_rho b (by omega)]; decide

theorem rho_apply_top (k : ℕ) (hk : k ≤ n + 1) : rho n k (top n) = top n :=
  rho_apply_eq_self k _ (show n + 3 ≠ k by omega) (show n + 3 ≠ k + 1 by omega)

theorem rho_apply_zero (k : ℕ) (hk : 1 ≤ k) : rho n k ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  rho_apply_eq_self k _ (show 0 ≠ k by omega) (show 0 ≠ k + 1 by omega)

end Rho

/-! ## The twisted action of `S_d` on `A_d` -/

section Act

variable {n : ℕ}

/-- `tw w = t^{ε(w)}` with `ε(w)` the parity of `w`. -/
def tw (w : Perm (Fin (n + 4))) : Perm (Fin (n + 4)) := if sign w = 1 then 1 else rho n (n + 1)

theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

theorem tw_of_sign_one {w : Perm (Fin (n + 4))} (h : sign w = 1) : tw w = 1 := if_pos h

theorem tw_of_sign_neg {w : Perm (Fin (n + 4))} (h : sign w = -1) : tw w = rho n (n + 1) :=
  if_neg (by rw [h]; exact neg_one_ne_one_units)

theorem tw_mul (w u : Perm (Fin (n + 4))) : tw (w * u) = tw u * tw w := by
  rcases Int.units_eq_one_or (sign w) with hw | hw <;>
    rcases Int.units_eq_one_or (sign u) with hu | hu
  · rw [tw_of_sign_one (by rw [Perm.sign_mul, hw, hu]; rfl), tw_of_sign_one hu, tw_of_sign_one hw,
      mul_one]
  · rw [tw_of_sign_neg (by rw [Perm.sign_mul, hw, hu]; rfl), tw_of_sign_neg hu, tw_of_sign_one hw,
      mul_one]
  · rw [tw_of_sign_neg (by rw [Perm.sign_mul, hw, hu]; rfl), tw_of_sign_one hu, tw_of_sign_neg hw,
      one_mul]
  · rw [tw_of_sign_one (by rw [Perm.sign_mul, hw, hu]; rfl), tw_of_sign_neg hu, tw_of_sign_neg hw,
      rho_mul_self]

theorem tw_inv (w : Perm (Fin (n + 4))) : (tw w)⁻¹ = tw w := by
  unfold tw; split_ifs
  · exact inv_one
  · exact rho_inv _

theorem tw_apply_top (w : Perm (Fin (n + 4))) : tw w (top n) = top n := by
  unfold tw; split_ifs
  · rfl
  · exact rho_apply_top _ (by omega)

theorem tw_apply_zero (w : Perm (Fin (n + 4))) : tw w ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  unfold tw; split_ifs
  · rfl
  · exact rho_apply_zero _ (by omega)

theorem sign_tw (w : Perm (Fin (n + 4))) : sign (w * tw w) = 1 := by
  rcases Int.units_eq_one_or (sign w) with h | h
  · rw [tw_of_sign_one h, mul_one, h]
  · rw [tw_of_sign_neg h, Perm.sign_mul, h, sign_rho _ (by omega)]; decide

/-- The action `x ↦ w x t^{ε(w)}` of `S_d` on `A_d`. -/
def act (w : Perm (Fin (n + 4))) (x : alternatingGroup (Fin (n + 4))) :
    alternatingGroup (Fin (n + 4)) :=
  ⟨w * x * tw w, by
    rw [mem_alternatingGroup, mul_assoc, Perm.sign_mul, Perm.sign_mul, mem_alternatingGroup.1 x.2, one_mul,
      ← Perm.sign_mul, sign_tw]⟩

theorem act_coe (w : Perm (Fin (n + 4))) (x : alternatingGroup (Fin (n + 4))) :
    ((act w x : alternatingGroup (Fin (n + 4))) : Perm (Fin (n + 4))) = w * x * tw w := rfl

theorem act_mul (w u : Perm (Fin (n + 4))) (x : alternatingGroup (Fin (n + 4))) :
    act (w * u) x = act w (act u x) :=
  Subtype.ext (by simp only [act_coe, tw_mul, mul_assoc])

theorem act_one (x : alternatingGroup (Fin (n + 4))) : act 1 x = x :=
  Subtype.ext (by simp only [act_coe, tw_of_sign_one (Perm.sign_one), one_mul, mul_one])

theorem act_of_sign_one {w : Perm (Fin (n + 4))} (h : sign w = 1)
    (x : alternatingGroup (Fin (n + 4))) :
    ((act w x : alternatingGroup (Fin (n + 4))) : Perm (Fin (n + 4))) = w * x := by
  rw [act_coe, tw_of_sign_one h, mul_one]

end Act

/-! ## The normal form `mk w χ` -/

section Mk

variable {n : ℕ} {Q : Type*} [Group Q]

/-- Points of the construction: `A_d × Q`. -/
abbrev Pt (n : ℕ) (Q : Type*) := alternatingGroup (Fin (n + 4)) × Q

/-- `mk w χ : (x, q) ↦ (w x t^{ε(w)}, χ x * q)`. -/
def mk (w : Perm (Fin (n + 4))) (χ : alternatingGroup (Fin (n + 4)) → Q) : Perm (Pt n Q) where
  toFun p := (act w p.1, χ p.1 * p.2)
  invFun p := (act w⁻¹ p.1, (χ (act w⁻¹ p.1))⁻¹ * p.2)
  left_inv p := by
    rcases p with ⟨x, q⟩
    simp only [← act_mul, inv_mul_cancel, act_one, inv_mul_cancel_left]
  right_inv p := by
    rcases p with ⟨x, q⟩
    simp only [← act_mul, mul_inv_cancel, act_one, mul_inv_cancel_left]

theorem mk_apply (w : Perm (Fin (n + 4))) (χ : alternatingGroup (Fin (n + 4)) → Q) (p : Pt n Q) :
    mk w χ p = (act w p.1, χ p.1 * p.2) := rfl

theorem mk_congr {w w' : Perm (Fin (n + 4))} {χ χ' : alternatingGroup (Fin (n + 4)) → Q}
    (h1 : w = w') (h2 : ∀ x, χ x = χ' x) : mk w χ = mk w' χ' := by
  subst h1; rw [funext h2]

theorem mk_mul (w u : Perm (Fin (n + 4))) (χ χ' : alternatingGroup (Fin (n + 4)) → Q) :
    mk w χ * mk u χ' = mk (w * u) (fun x => χ (act u x) * χ' x) :=
  Equiv.ext fun p => by simp only [Perm.mul_apply, mk_apply, act_mul, mul_assoc]

theorem mk_one : mk (1 : Perm (Fin (n + 4))) (1 : alternatingGroup (Fin (n + 4)) → Q) = 1 :=
  Equiv.ext fun p => by simp [mk_apply, act_one]

theorem mk_inv (w : Perm (Fin (n + 4))) (χ : alternatingGroup (Fin (n + 4)) → Q) :
    (mk w χ)⁻¹ = mk w⁻¹ (fun x => (χ (act w⁻¹ x))⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mk_mul]
  simp only [mul_inv_cancel]
  exact mk_one

theorem mk_one_pow (β : alternatingGroup (Fin (n + 4)) → Q) (k : ℕ) :
    mk 1 β ^ k = mk 1 (fun x => β x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact mk_one.symm
  | succ k ih =>
    rw [pow_succ, ih, mk_mul]
    exact mk_congr (mul_one 1) (fun x => by rw [act_one, pow_succ])

/-- `χ` along the orbit: `cocPow w χ s x = χ(w^{s-1}·x) ⋯ χ(w·x) χ(x)`. -/
def cocPow (w : Perm (Fin (n + 4))) (χ : alternatingGroup (Fin (n + 4)) → Q) :
    ℕ → alternatingGroup (Fin (n + 4)) → Q
  | 0 => fun _ => 1
  | s + 1 => fun x => χ (act (w ^ s) x) * cocPow w χ s x

theorem mk_pow (w : Perm (Fin (n + 4))) (χ : alternatingGroup (Fin (n + 4)) → Q) (s : ℕ) :
    mk w χ ^ s = mk (w ^ s) (cocPow w χ s) := by
  induction s with
  | zero => simp only [pow_zero]; exact mk_one.symm
  | succ s ih =>
    rw [pow_succ', ih, mk_mul]
    exact mk_congr (pow_succ' w s).symm (fun x => rfl)

theorem exists_alt_top (v : Fin (n + 4)) :
    ∃ x : alternatingGroup (Fin (n + 4)), (x : Perm (Fin (n + 4))) (top n) = v := by
  by_cases hv : v = top n
  · exact ⟨1, by simp [hv]⟩
  · refine ⟨⟨swap v (top n) * swap (⟨0, by omega⟩ : Fin (n + 4)) ⟨1, by omega⟩, ?_⟩, ?_⟩
    · rw [mem_alternatingGroup, Perm.sign_mul, sign_swap hv, sign_swap (fin_ne (by simp))]; decide
    · show (swap v (top n) * swap (⟨0, by omega⟩ : Fin (n + 4)) ⟨1, by omega⟩) (top n) = v
      have h0 : swap (⟨0, by omega⟩ : Fin (n + 4)) ⟨1, by omega⟩ (top n) = top n :=
        swap_apply_of_ne_of_ne (fin_ne (show n + 3 ≠ 0 by omega)) (fin_ne (show n + 3 ≠ 1 by omega))
      rw [Perm.mul_apply, h0, swap_apply_right]

/-- The normal form is unique. -/
theorem mk_inj {w w' : Perm (Fin (n + 4))} {χ χ' : alternatingGroup (Fin (n + 4)) → Q}
    (h : mk w χ = mk w' χ') : w = w' ∧ χ = χ' := by
  have key : ∀ x q, mk w χ (x, q) = mk w' χ' (x, q) := fun x q => by rw [h]
  constructor
  · refine Equiv.ext fun v => ?_
    obtain ⟨x, hx⟩ := exists_alt_top v
    have := congrArg (fun p : Pt n Q => ((p.1 : Perm (Fin (n + 4))) (top n))) (key x 1)
    simp only [mk_apply, act_coe, Perm.mul_apply, tw_apply_top, hx] at this
    exact this
  · funext x
    have := congrArg Prod.snd (key x 1)
    simpa [mk_apply] using this

theorem mk_eq_one_iff {w : Perm (Fin (n + 4))} {χ : alternatingGroup (Fin (n + 4)) → Q} :
    mk w χ = 1 ↔ w = 1 ∧ χ = 1 := by
  constructor
  · intro h; rw [← mk_one] at h; exact mk_inj h
  · rintro ⟨rfl, rfl⟩; exact mk_one

end Mk

/-! ## Generators, parabolic subgroups -/

section Gens

variable {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q)

/-- Admissibility: `ψ (t j) * ψ j = 1`, i.e. `ψ_j² = 1` for `j ∉ {d-3, d-2}` and
`ψ_{d-2} = ψ_{d-3}⁻¹`. -/
def Admissible : Prop := ∀ j, ψ (rho n (n + 1) j) * ψ j = 1

/-- The cocycle `x ↦ ψ (x⁻¹ (d-1))` of `σ_{d-1}`. -/
def chiTop (x : alternatingGroup (Fin (n + 4))) : Q := ψ ((x : Perm (Fin (n + 4)))⁻¹ (top n))

/-- `σ_i (a, q) = (α_i a, q)` for `1 ≤ i ≤ d-2`, with `α_i = ρ_{i-1} ρ_i`, and
`σ_{d-1} (a, q) = (ρ_{d-2} a t, ψ (a⁻¹ (d-1)) q)`; see `sigma_apply` and `sigma_top_apply`. -/
def sigma (i : ℕ) : Perm (Pt n Q) :=
  if i = n + 3 then mk (rho n (n + 2)) (chiTop ψ) else mk (rho n (i - 1) * rho n i) 1

/-- `τ_{i,j} = σ_i σ_{i+1} ⋯ σ_j`. -/
def tau (i j : ℕ) : Perm (Pt n Q) := ((List.range (j + 1 - i)).map fun k => sigma ψ (i + k)).prod

/-- The parabolic subgroup `Γ_K = ⟨τ_{i,j} : 1 ≤ i ≤ j ≤ d-1, i-1 ∈ K, j ∈ K⟩`. -/
def Gamma (K : Set ℕ) : Subgroup (Perm (Pt n Q)) :=
  Subgroup.closure {g | ∃ i j, 1 ≤ i ∧ i ≤ j ∧ j ≤ n + 3 ∧ i - 1 ∈ K ∧ j ∈ K ∧ g = tau ψ i j}

/-- `mk (ρ_a ρ_b) 1`. -/
def lam (n : ℕ) (Q : Type*) [Group Q] (a b : ℕ) : Perm (Pt n Q) := mk (rho n a * rho n b) 1

omit [Group Q] in
theorem chiTop_act (u : Perm (Fin (n + 4))) (x : alternatingGroup (Fin (n + 4))) :
    chiTop ψ (act u x) = ψ (tw u ((x : Perm (Fin (n + 4)))⁻¹ (u⁻¹ (top n)))) := by
  simp only [chiTop, act_coe, mul_inv_rev, Perm.mul_apply, tw_inv]

theorem sigma_apply (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 2) (x : alternatingGroup (Fin (n + 4)))
    (q : Q) :
    ((sigma ψ i (x, q)).1 : Perm (Fin (n + 4))) = rho n (i - 1) * rho n i * x ∧
      (sigma ψ i (x, q)).2 = q := by
  rw [sigma, if_neg (by omega), mk_apply]
  exact ⟨act_of_sign_one (sign_rho_mul_rho _ _ (by omega) (by omega)) x, one_mul q⟩

theorem sigma_top_apply (x : alternatingGroup (Fin (n + 4))) (q : Q) :
    ((sigma ψ (n + 3) (x, q)).1 : Perm (Fin (n + 4))) = rho n (n + 2) * x * rho n (n + 1) ∧
      (sigma ψ (n + 3) (x, q)).2 = ψ ((x : Perm (Fin (n + 4)))⁻¹ (top n)) * q := by
  rw [sigma, if_pos rfl, mk_apply, act_coe, tw_of_sign_neg (sign_rho _ (by omega))]
  exact ⟨rfl, rfl⟩

theorem tau_self (i : ℕ) : tau ψ i i = sigma ψ i := by simp [tau]

theorem tau_succ (i j : ℕ) (h : i ≤ j + 1) : tau ψ i (j + 1) = tau ψ i j * sigma ψ (j + 1) := by
  simp only [tau]
  rw [show j + 1 + 1 - i = (j + 1 - i) + 1 by omega, List.range_succ, List.map_append,
    List.prod_append]
  simp [show i + (j + 1 - i) = j + 1 by omega]

theorem tau_eq_lam (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n + 2) :
    tau ψ i j = lam n Q (i - 1) j := by
  induction j, hij using Nat.le_induction with
  | base => rw [tau_self, sigma, if_neg (by omega)]; rfl
  | succ j hij ih =>
    rw [tau_succ ψ i j (by omega), ih (by omega), sigma, if_neg (by omega), lam, mk_mul]
    apply mk_congr
    · rw [show j + 1 - 1 = j by omega, mul_assoc, rho_mul_cancel_left]
    · intro x; simp

theorem tau_top (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 3) :
    tau ψ i (n + 3) = mk (rho n (i - 1)) (chiTop ψ) := by
  rcases Nat.lt_or_ge i (n + 3) with h | h
  · rw [show n + 3 = (n + 2) + 1 from rfl, tau_succ ψ i (n + 2) (by omega),
      tau_eq_lam ψ i (n + 2) (by omega) le_rfl, sigma, if_pos rfl, lam, mk_mul]
    apply mk_congr
    · rw [mul_assoc, rho_mul_self, mul_one]
    · intro x; simp
  · obtain rfl : i = n + 3 := by omega
    rw [tau_self, sigma, if_pos rfl, show n + 3 - 1 = n + 2 by omega]

theorem lam_mul_self (a : ℕ) : lam n Q a a = 1 := by
  rw [lam, rho_mul_self]; exact mk_one

theorem lam_inv (a b : ℕ) : (lam n Q a b)⁻¹ = lam n Q b a := by
  rw [lam, lam, mk_inv]
  apply mk_congr
  · rw [mul_inv_rev, rho_inv, rho_inv]
  · intro x; simp

theorem lam_mul_lam (a b c e : ℕ) :
    lam n Q a b * lam n Q c e = mk (rho n a * rho n b * (rho n c * rho n e)) 1 := by
  rw [lam, lam, mk_mul]; exact mk_congr rfl (fun x => by simp)

theorem lam_mem (K : Set ℕ) (a b : ℕ) (ha : a ∈ K) (hb : b ∈ K) (ha2 : a ≤ n + 2)
    (hb2 : b ≤ n + 2) : lam n Q a b ∈ Gamma ψ K := by
  rcases lt_trichotomy a b with h | rfl | h
  · have e : lam n Q a b = tau ψ (a + 1) b := by
      rw [tau_eq_lam ψ (a + 1) b (by omega) hb2, Nat.add_sub_cancel]
    rw [e]
    exact Subgroup.subset_closure
      ⟨a + 1, b, by omega, by omega, by omega, by simpa using ha, hb, rfl⟩
  · rw [lam_mul_self]; exact one_mem _
  · have e : lam n Q a b = (tau ψ (b + 1) a)⁻¹ := by
      rw [tau_eq_lam ψ (b + 1) a (by omega) ha2, Nat.add_sub_cancel, lam_inv]
    rw [e]
    exact inv_mem (Subgroup.subset_closure
      ⟨b + 1, a, by omega, by omega, by omega, by simpa using hb, ha, rfl⟩)

theorem mu_mem (K : Set ℕ) (a : ℕ) (ha : a ∈ K) (ha2 : a ≤ n + 2) (htop : n + 3 ∈ K) :
    mk (rho n a) (chiTop ψ) ∈ Gamma ψ K := by
  have e : mk (rho n a) (chiTop ψ) = tau ψ (a + 1) (n + 3) := by
    rw [tau_top ψ (a + 1) (by omega) (by omega), Nat.add_sub_cancel]
  rw [e]
  exact Subgroup.subset_closure
    ⟨a + 1, n + 3, by omega, by omega, le_rfl, by simpa using ha, htop, rfl⟩

theorem Gamma_mono {K K' : Set ℕ} (h : ∀ v, v ≤ n + 3 → v ∈ K → v ∈ K') :
    Gamma ψ K ≤ Gamma ψ K' :=
  Subgroup.closure_mono fun _ ⟨i, j, hi, hij, hj, hiK, hjK, hg⟩ =>
    ⟨i, j, hi, hij, hj, h _ (by omega) hiK, h _ hj hjK, hg⟩

/-- Induction over `Γ_K` through the generators `mk (ρ_a ρ_b) 1` and `mk ρ_a χ_top`. -/
theorem Gamma_induction (K : Set ℕ) {P : Perm (Pt n Q) → Prop} (one : P 1)
    (mul : ∀ g h, P g → P h → P (g * h)) (inv : ∀ g, P g → P g⁻¹)
    (hlam : ∀ a b, a ∈ K → b ∈ K → a < b → b ≤ n + 2 → P (lam n Q a b))
    (hmu : ∀ a, a ∈ K → a ≤ n + 2 → n + 3 ∈ K → P (mk (rho n a) (chiTop ψ))) :
    ∀ g ∈ Gamma ψ K, P g := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hi, hij, hj, hiK, hjK, rfl⟩ := hx
    rcases Nat.lt_or_ge j (n + 3) with h | h
    · rw [tau_eq_lam ψ i j hij (by omega)]
      exact hlam _ _ hiK hjK (by omega) (by omega)
    · obtain rfl : j = n + 3 := by omega
      rw [tau_top ψ i hi hij]
      exact hmu _ hiK (by omega) hjK
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy
  | inv x _ hx => exact inv x hx

/-- Invariants of `Γ_K` stated on the normal form. -/
theorem Gamma_shape (K : Set ℕ)
    (R : Perm (Fin (n + 4)) → (alternatingGroup (Fin (n + 4)) → Q) → Prop)
    (one : R 1 1)
    (mul : ∀ w χ u χ', R w χ → R u χ' → R (w * u) (fun x => χ (act u x) * χ' x))
    (inv : ∀ w χ, R w χ → R w⁻¹ (fun x => (χ (act w⁻¹ x))⁻¹))
    (hlam : ∀ a b, a ∈ K → b ∈ K → a < b → b ≤ n + 2 → R (rho n a * rho n b) 1)
    (hmu : ∀ a, a ∈ K → a ≤ n + 2 → n + 3 ∈ K → R (rho n a) (chiTop ψ)) :
    ∀ g ∈ Gamma ψ K, ∃ w χ, g = mk w χ ∧ R w χ :=
  Gamma_induction ψ K ⟨1, 1, mk_one.symm, one⟩
    (fun _ _ ⟨w, χ, hg, hR⟩ ⟨u, χ', hh, hR'⟩ =>
      ⟨_, _, by rw [hg, hh, mk_mul], mul w χ u χ' hR hR'⟩)
    (fun _ ⟨w, χ, hg, hR⟩ => ⟨_, _, by rw [hg, mk_inv], inv w χ hR⟩)
    (fun a b ha hb hab hb2 => ⟨_, _, rfl, hlam a b ha hb hab hb2⟩)
    (fun a ha ha2 htop => ⟨_, _, rfl, hmu a ha ha2 htop⟩)

end Gens


/-! ## Standard parabolic subgroups of `S_d` -/

section Young

variable {n : ℕ}

/-- Every `k` between `a` and `b` (including the smaller, excluding the larger) lies in `K`. -/
def Conn (K : Set ℕ) (a b : ℕ) : Prop := ∀ k, (a ≤ k ∧ k < b) ∨ (b ≤ k ∧ k < a) → k ∈ K

/-- `w` preserves every block of `{0, …, d-1}` cut out by the indices outside `K`. -/
def Young (K : Set ℕ) (w : Perm (Fin (n + 4))) : Prop := ∀ v : Fin (n + 4), Conn K v (w v)

/-- The standard parabolic subgroup `W_K = ⟨ρ_k : k ∈ K, k ≤ d-2⟩` of `S_d`. -/
def W (n : ℕ) (K : Set ℕ) : Subgroup (Perm (Fin (n + 4))) :=
  Subgroup.closure {r | ∃ k ∈ K, k ≤ n + 2 ∧ r = rho n k}

theorem conn_symm {K : Set ℕ} {a b : ℕ} (h : Conn K a b) : Conn K b a :=
  fun k hk => h k hk.symm

theorem conn_trans {K : Set ℕ} {a b c : ℕ} (h1 : Conn K a b) (h2 : Conn K b c) :
    Conn K a c := by
  intro k hk
  by_cases h : (a ≤ k ∧ k < b) ∨ (b ≤ k ∧ k < a)
  · exact h1 k h
  · exact h2 k (by omega)

theorem young_one (K : Set ℕ) : Young K (1 : Perm (Fin (n + 4))) := by
  intro v k hk
  simp only [Perm.one_apply] at hk
  omega

theorem young_mul {K : Set ℕ} {w u : Perm (Fin (n + 4))} (hw : Young K w) (hu : Young K u) :
    Young K (w * u) := fun v => conn_trans (hu v) (hw (u v))

theorem young_inv {K : Set ℕ} {w : Perm (Fin (n + 4))} (hw : Young K w) : Young K w⁻¹ :=
  fun v => conn_symm (by simpa using hw (w⁻¹ v))

theorem young_rho {K : Set ℕ} {k : ℕ} (hk : k ∈ K) : Young K (rho n k) := by
  intro v j hj
  rw [rho_val] at hj
  have : j = k := by split_ifs at hj <;> omega
  rw [this]; exact hk

theorem young_of_mem_W {K : Set ℕ} {w : Perm (Fin (n + 4))} (h : w ∈ W n K) : Young K w := by
  induction h using Subgroup.closure_induction with
  | mem x hx => obtain ⟨k, hk, -, rfl⟩ := hx; exact young_rho hk
  | one => exact young_one K
  | mul x y _ _ hx hy => exact young_mul hx hy
  | inv x _ hx => exact young_inv hx

/-- `chain n u N = ρ_u ρ_{u+1} ⋯ ρ_{N-1}`. -/
def chain (n u N : ℕ) : Perm (Fin (n + 4)) :=
  ((List.range (N - u)).map fun k => rho n (u + k)).prod

theorem chain_succ (u N : ℕ) (h : u ≤ N) : chain n u (N + 1) = chain n u N * rho n N := by
  simp only [chain]
  rw [show N + 1 - u = (N - u) + 1 by omega, List.range_succ, List.map_append, List.prod_append]
  simp [show u + (N - u) = N by omega]

theorem chain_spec (u N : ℕ) (h : u ≤ N) (hN : N < n + 4) :
    (∀ v : Fin (n + 4), (v : ℕ) = N → ((chain n u N v : Fin (n + 4)) : ℕ) = u) ∧
      ∀ v : Fin (n + 4), N < v → chain n u N v = v := by
  induction N, h using Nat.le_induction with
  | base => simp [chain]
  | succ N h ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [chain_succ u N h]
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [Perm.mul_apply]
      apply ih1
      rw [rho_val]
      split_ifs <;> omega
    · rw [Perm.mul_apply, rho_apply_eq_self N v (by omega) (by omega)]
      exact ih2 v (by omega)

theorem chain_mem (K : Set ℕ) (u N : ℕ) (hN : N ≤ n + 3) (hK : ∀ k, u ≤ k → k < N → k ∈ K) :
    chain n u N ∈ W n K := by
  apply Subgroup.list_prod_mem
  intro r hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  exact Subgroup.subset_closure ⟨u + k, hK _ (by omega) (by omega), by omega, rfl⟩

theorem young_mem_W_aux (K : Set ℕ) (N : ℕ) : ∀ w : Perm (Fin (n + 4)), Young K w →
    (∀ v : Fin (n + 4), N ≤ (v : ℕ) → w v = v) → w ∈ W n K := by
  induction N with
  | zero =>
    intro w _ hfix
    rw [show w = 1 from Equiv.ext fun v => hfix v (Nat.zero_le _)]
    exact one_mem _
  | succ N ih =>
    intro w hw hfix
    by_cases hN : N < n + 4
    · let p : Fin (n + 4) := ⟨N, hN⟩
      let u : Fin (n + 4) := w⁻¹ p
      have hwu : w u = p := Equiv.apply_symm_apply w p
      have hu_le : (u : ℕ) ≤ N := by
        by_contra hlt
        have h1 := hfix u (by omega)
        rw [hwu] at h1
        have h2 : N = (u : ℕ) := congrArg Fin.val h1
        omega
      have hconn : Conn K u N := by
        have h1 := hw u
        rw [hwu] at h1
        exact h1
      have hmem := chain_mem (n := n) K u N (by omega) (fun k h1 h2 => hconn k (Or.inl ⟨h1, h2⟩))
      obtain ⟨hc1, hc2⟩ := chain_spec (n := n) u N hu_le hN
      have hw' : w * chain n u N ∈ W n K := by
        apply ih
        · exact young_mul hw (young_of_mem_W hmem)
        · intro v hv
          rw [Perm.mul_apply]
          rcases Nat.lt_or_ge N v with h | h
          · rw [hc2 v h]; exact hfix v (by omega)
          · have hvN : (v : ℕ) = N := by omega
            have h3 : chain n u N v = u := Fin.ext (hc1 v hvN)
            rw [h3, hwu]
            exact Fin.ext (show N = (v : ℕ) from hvN.symm)
      simpa using mul_mem hw' (inv_mem hmem)
    · exact ih w hw (fun v hv => absurd v.2 (by omega))

/-- Every block-preserving permutation lies in the parabolic subgroup. -/
theorem young_mem_W {K : Set ℕ} {w : Perm (Fin (n + 4))} (hw : Young K w) : w ∈ W n K :=
  young_mem_W_aux K (n + 4) w hw (fun v hv => absurd v.2 (by omega))

/-- `W_K` is exactly the group of block-preserving permutations. -/
theorem mem_W_iff (K : Set ℕ) (w : Perm (Fin (n + 4))) : w ∈ W n K ↔ Young K w :=
  ⟨young_of_mem_W, young_mem_W⟩

/-- Coxeter parabolic intersection property of `S_d`: `W_I ∩ W_J = W_{I ∩ J}`. -/
theorem W_inf (I J : Set ℕ) : W n I ⊓ W n J = W n (I ∩ J) := by
  ext w
  simp only [Subgroup.mem_inf, mem_W_iff]
  exact ⟨fun ⟨h1, h2⟩ v k hk => ⟨h1 v k hk, h2 v k hk⟩,
    fun h => ⟨fun v k hk => (h v k hk).1, fun v k hk => (h v k hk).2⟩⟩

theorem young_fix_above {m : ℕ} {w : Perm (Fin (n + 4))} (hw : Young {v | v < m} w)
    (v : Fin (n + 4)) (hv : m < v) : w v = v := by
  by_contra h
  have h' : (w v : ℕ) ≠ v := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h' with hlt | hgt
  · have h1 : (v : ℕ) - 1 < m := hw v (v - 1) (Or.inr ⟨by omega, by omega⟩)
    omega
  · have h1 : (v : ℕ) < m := hw v v (Or.inl ⟨le_rfl, hgt⟩)
    omega

theorem young_fix_below {m : ℕ} {u : Perm (Fin (n + 4))} (hu : Young {v | m < v} u)
    (v : Fin (n + 4)) (hv : (v : ℕ) ≤ m) : u v = v := by
  by_contra h
  have h' : (u v : ℕ) ≠ v := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h' with hlt | hgt
  · have h1 : m < (u v : ℕ) := hu v (u v) (Or.inr ⟨le_rfl, hlt⟩)
    omega
  · have h1 : m < (v : ℕ) := hu v v (Or.inl ⟨le_rfl, hgt⟩)
    omega

theorem split_one (m : ℕ) (X Y : Perm (Fin (n + 4))) (hX : ∀ v : Fin (n + 4), m < v → X v = v)
    (hY : ∀ v : Fin (n + 4), (v : ℕ) ≤ m → Y v = v) (h : X * Y = 1) : X = 1 := by
  refine Equiv.ext fun v => ?_
  by_cases hv : (v : ℕ) ≤ m
  · have h1 := congrArg (fun f : Perm (Fin (n + 4)) => f v) h
    simp only [Perm.mul_apply, hY v hv, Perm.one_apply] at h1
    exact h1
  · exact hX v (by omega)

end Young

/-! ## The intersection condition -/

section IC

variable {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q)

theorem lam_mul_mk (a b : ℕ) (y : Perm (Fin (n + 4))) :
    lam n Q a b * mk y 1 = mk (rho n a * rho n b * y) 1 := by
  rw [lam, mk_mul]; exact mk_congr rfl (fun x => by simp)

/-- Every element of the parabolic subgroup `W_K` (even if `d-1 ∉ K`) is `L(g)` for some
`g ∈ Γ_K`. -/
theorem exists_lift (K : Set ℕ) (w : Perm (Fin (n + 4))) (hw : Young K w)
    (hs : n + 3 ∉ K → sign w = 1) : ∃ χ, mk w χ ∈ Gamma ψ K := by
  have hW := young_mem_W hw
  by_cases htop : n + 3 ∈ K
  · clear hs hw
    induction hW using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, hk2, rfl⟩ := hx
      exact ⟨_, mu_mem ψ K k hk hk2 htop⟩
    | one => exact ⟨1, by rw [mk_one]; exact one_mem _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨χ, h1⟩ := hx
      obtain ⟨χ', h2⟩ := hy
      exact ⟨_, by rw [← mk_mul]; exact mul_mem h1 h2⟩
    | inv x _ hx =>
      obtain ⟨χ, h1⟩ := hx
      exact ⟨_, by rw [← mk_inv]; exact inv_mem h1⟩
  · have hsw := hs htop
    by_cases hK : ∃ k0 ∈ K, k0 ≤ n + 2
    · obtain ⟨k0, hk0, hk02⟩ := hK
      have step : ∀ k ∈ K, k ≤ n + 2 → ∀ y : Perm (Fin (n + 4)),
          ((sign y = 1 → mk y 1 ∈ Gamma ψ K) ∧
            (sign y = -1 → mk (rho n k0 * y) 1 ∈ Gamma ψ K)) →
          ((sign (rho n k * y) = 1 → mk (rho n k * y) 1 ∈ Gamma ψ K) ∧
            (sign (rho n k * y) = -1 → mk (rho n k0 * (rho n k * y)) 1 ∈ Gamma ψ K)) := by
        intro k hk hk2 y ⟨ih1, ih2⟩
        have hsk : sign (rho n k * y) = -sign y := by
          rw [Perm.sign_mul, sign_rho k (by omega), neg_one_mul]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hy : sign y = -1 := by rw [hsk] at h; rw [← neg_neg (sign y), h]
          have e : mk (rho n k * y) 1 = lam n Q k k0 * mk (rho n k0 * y) 1 := by
            rw [lam_mul_mk, mul_assoc, rho_mul_cancel_left]
          rw [e]
          exact mul_mem (lam_mem ψ K k k0 hk hk0 hk2 hk02) (ih2 hy)
        · have hy : sign y = 1 := by rw [hsk] at h; rw [← neg_neg (sign y), h]; rfl
          have e : mk (rho n k0 * (rho n k * y)) 1 = lam n Q k0 k * mk y 1 := by
            rw [lam_mul_mk, mul_assoc]
          rw [e]
          exact mul_mem (lam_mem ψ K k0 k hk0 hk hk02 hk2) (ih1 hy)
      have key : (sign w = 1 → mk w 1 ∈ Gamma ψ K) ∧
          (sign w = -1 → mk (rho n k0 * w) 1 ∈ Gamma ψ K) := by
        clear hs hw hsw
        induction hW using Subgroup.closure_induction_left with
        | one =>
          refine ⟨fun _ => by rw [mk_one]; exact one_mem _, fun h => absurd h ?_⟩
          rw [Perm.sign_one]; exact neg_one_ne_one_units.symm
        | mul_left x hx y _ ih =>
          obtain ⟨k, hk, hk2, rfl⟩ := hx
          exact step k hk hk2 y ih
        | inv_mul_cancel x hx y _ ih =>
          obtain ⟨k, hk, hk2, rfl⟩ := hx
          rw [rho_inv]
          exact step k hk hk2 y ih
      exact ⟨1, key.1 hsw⟩
    · have hw1 : w = 1 := by
        refine Equiv.ext fun v => ?_
        by_contra h
        have h' : (w v : ℕ) ≠ v := fun e => h (Fin.ext e)
        rcases Nat.lt_or_gt_of_ne h' with hlt | hgt
        · exact hK ⟨w v, hw v (w v) (Or.inr ⟨le_rfl, hlt⟩), by omega⟩
        · exact hK ⟨v, hw v v (Or.inl ⟨le_rfl, hgt⟩), by omega⟩
      exact ⟨1, by rw [hw1, mk_one]; exact one_mem _⟩

/-- Invariant: `L(Γ_K) ⊆ W_K`, and if `d-1 ∉ K` then `Γ_K` acts trivially on `Q` through even
permutations. -/
theorem Gamma_young (K : Set ℕ) :
    ∀ g ∈ Gamma ψ K, ∃ w χ, g = mk w χ ∧ Young K w ∧ (n + 3 ∉ K → sign w = 1 ∧ χ = 1) :=
  Gamma_shape ψ K (fun w χ => Young K w ∧ (n + 3 ∉ K → sign w = 1 ∧ χ = 1))
    ⟨young_one K, fun _ => ⟨Perm.sign_one, rfl⟩⟩
    (fun w χ u χ' ⟨hw, hw'⟩ ⟨hu, hu'⟩ => ⟨young_mul hw hu, fun h => by
      obtain ⟨h1, rfl⟩ := hw' h
      obtain ⟨h2, rfl⟩ := hu' h
      exact ⟨by rw [Perm.sign_mul, h1, h2, mul_one], by funext x; simp⟩⟩)
    (fun w χ ⟨hw, hw'⟩ => ⟨young_inv hw, fun h => by
      obtain ⟨h1, rfl⟩ := hw' h
      exact ⟨by rw [Perm.sign_inv, h1], by funext x; simp⟩⟩)
    (fun a b ha hb _ hb2 => ⟨young_mul (young_rho ha) (young_rho hb),
      fun _ => ⟨sign_rho_mul_rho a b (by omega) hb2, rfl⟩⟩)
    (fun _ ha _ htop => ⟨young_rho ha, fun h => absurd htop h⟩)

/-- Invariant for `d-2 ∉ K`: `L(g)` fixes `d-1` and the cocycle is `1` or `χ_top`. -/
theorem Gamma_top_fixed (hψ : Admissible ψ) (K : Set ℕ) (hK : n + 2 ∉ K) :
    ∀ g ∈ Gamma ψ K, ∃ w χ, g = mk w χ ∧ w (top n) = top n ∧
      χ = if sign w = 1 then 1 else chiTop ψ := by
  refine Gamma_shape ψ K
    (fun w χ => w (top n) = top n ∧ χ = if sign w = 1 then 1 else chiTop ψ)
    ⟨rfl, by rw [if_pos Perm.sign_one]⟩ ?_ ?_ ?_ ?_
  · rintro w χ u χ' ⟨hw0, rfl⟩ ⟨hu0, rfl⟩
    have hu0' : u⁻¹ (top n) = top n := by rw [Perm.inv_eq_iff_eq, hu0]
    refine ⟨by rw [Perm.mul_apply, hu0, hw0], ?_⟩
    funext x
    rcases Int.units_eq_one_or (sign w) with sw | sw <;>
      rcases Int.units_eq_one_or (sign u) with su | su
    · simp [Perm.sign_mul, sw, su]
    · simp [Perm.sign_mul, sw, su]
    · simp only [Perm.sign_mul, sw, su, mul_one, if_neg neg_one_ne_one_units, if_pos,
        Pi.one_apply]
      rw [chiTop_act, hu0', tw_of_sign_one su]; rfl
    · have h1 : (-1 : ℤˣ) * -1 = 1 := by decide
      simp only [Perm.sign_mul, sw, su, h1, if_neg neg_one_ne_one_units, if_pos, Pi.one_apply]
      rw [chiTop_act, hu0', tw_of_sign_neg su]
      exact hψ _
  · rintro w χ ⟨hw0, rfl⟩
    have hw0' : w⁻¹ (top n) = top n := by rw [Perm.inv_eq_iff_eq, hw0]
    refine ⟨hw0', ?_⟩
    funext x
    rcases Int.units_eq_one_or (sign w) with sw | sw
    · simp [Perm.sign_inv, sw]
    · simp only [Perm.sign_inv, sw, if_neg neg_one_ne_one_units]
      rw [chiTop_act, inv_inv, hw0, tw_of_sign_neg (by rw [Perm.sign_inv, sw])]
      exact inv_eq_of_mul_eq_one_right (hψ _)
  · intro a b ha hb hab hb2
    have hb' : b ≠ n + 2 := fun e => hK (e ▸ hb)
    refine ⟨by rw [Perm.mul_apply, rho_apply_top b (by omega), rho_apply_top a (by omega)], ?_⟩
    rw [if_pos (sign_rho_mul_rho a b (by omega) hb2)]
  · intro a ha ha2 _
    have ha' : a ≠ n + 2 := fun e => hK (e ▸ ha)
    exact ⟨rho_apply_top a (by omega),
      by rw [if_neg (by rw [sign_rho a (by omega)]; exact neg_one_ne_one_units)]⟩

/-! ### Decomposition of `Γ_{\hat m}` as `Γ_- Γ_+ ∪ Γ_- η Γ_+` -/

/-- `g = a b` or `g = a e b` with `a ∈ A`, `b ∈ B`. -/
def Decomp {G : Type*} [Group G] (A B : Subgroup G) (e g : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, g = a * b ∨ g = a * e * b

theorem decomp_mul {G : Type*} [Group G] {A B : Subgroup G} {e : G}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (he : e⁻¹ = e)
    (heA : ∀ a ∈ A, e * a * e ∈ A) (heB : ∀ b ∈ B, e * b * e ∈ B) {g h : G}
    (hg : Decomp A B e g) (hh : Decomp A B e h) : Decomp A B e (g * h) := by
  obtain ⟨a1, ha1, b1, hb1, h1⟩ := hg
  obtain ⟨a2, ha2, b2, hb2, h2⟩ := hh
  have c := (hAB a2 ha2 b1 hb1).eq
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · refine ⟨a1 * a2, mul_mem ha1 ha2, b1 * b2, mul_mem hb1 hb2, Or.inl ?_⟩
    calc a1 * b1 * (a2 * b2) = a1 * (b1 * a2) * b2 := by group
      _ = a1 * a2 * (b1 * b2) := by rw [← c]; group
  · refine ⟨a1 * a2, mul_mem ha1 ha2, e * b1 * e * b2, mul_mem (heB b1 hb1) hb2, Or.inr ?_⟩
    calc a1 * b1 * (a2 * e * b2) = a1 * (b1 * a2) * e * b2 := by group
      _ = a1 * a2 * e * (e⁻¹ * b1 * e * b2) := by rw [← c]; group
      _ = a1 * a2 * e * (e * b1 * e * b2) := by rw [he]
  · refine ⟨a1 * (e * a2 * e), mul_mem ha1 (heA a2 ha2), b1 * b2, mul_mem hb1 hb2, Or.inr ?_⟩
    calc a1 * e * b1 * (a2 * b2) = a1 * e * (b1 * a2) * b2 := by group
      _ = a1 * (e * a2 * e⁻¹) * e * (b1 * b2) := by rw [← c]; group
      _ = a1 * (e * a2 * e) * e * (b1 * b2) := by rw [he]
  · refine ⟨a1 * (e * a2 * e), mul_mem ha1 (heA a2 ha2), e * b1 * e * b2,
      mul_mem (heB b1 hb1) hb2, Or.inl ?_⟩
    calc a1 * e * b1 * (a2 * e * b2) = a1 * e * (b1 * a2) * e * b2 := by group
      _ = a1 * (e * a2 * e⁻¹) * (e * b1 * e * b2) := by rw [← c]; group
      _ = a1 * (e * a2 * e) * (e * b1 * e * b2) := by rw [he]

theorem decomp_inv {G : Type*} [Group G] {A B : Subgroup G} {e : G}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (he : e⁻¹ = e)
    (heA : ∀ a ∈ A, e * a * e ∈ A) (heB : ∀ b ∈ B, e * b * e ∈ B) {g : G}
    (hg : Decomp A B e g) : Decomp A B e g⁻¹ := by
  obtain ⟨a, ha, b, hb, h⟩ := hg
  rcases h with rfl | rfl
  · refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, Or.inl ?_⟩
    rw [mul_inv_rev]; exact ((hAB a⁻¹ (inv_mem ha) b⁻¹ (inv_mem hb)).eq).symm
  · have hc := (hAB a⁻¹ (inv_mem ha) (e * b⁻¹ * e) (heB _ (inv_mem hb))).eq
    refine ⟨e * a⁻¹ * e, heA _ (inv_mem ha), e * b⁻¹ * e, heB _ (inv_mem hb), Or.inr ?_⟩
    calc (a * e * b)⁻¹ = e⁻¹ * (e * b⁻¹ * e⁻¹) * a⁻¹ := by group
      _ = e * (e * b⁻¹ * e) * a⁻¹ := by rw [he]
      _ = e * (a⁻¹ * (e * b⁻¹ * e)) := by rw [hc]; group
      _ = e * a⁻¹ * e⁻¹ * e * (e * b⁻¹ * e) := by group
      _ = e * a⁻¹ * e * e * (e * b⁻¹ * e) := by rw [he]

theorem conj_helper (P Z A : Perm (Fin (n + 4))) (hZ : Z * Z = 1) (hZA : Commute Z A)
    (hZP : Commute Z P) : P * Z * A * (P * Z) = P * A * P := by
  calc P * Z * A * (P * Z) = P * (Z * A) * (P * Z) := by simp only [mul_assoc]
    _ = P * (A * Z) * (P * Z) := by rw [hZA.eq]
    _ = P * A * (Z * P) * Z := by simp only [mul_assoc]
    _ = P * A * (P * Z) * Z := by rw [hZP.eq]
    _ = P * A * P * (Z * Z) := by simp only [mul_assoc]
    _ = P * A * P := by rw [hZ, mul_one]

theorem conj_helper' (P Z A : Perm (Fin (n + 4))) (hP : P * P = 1) (hPZ : Commute P Z)
    (hPA : Commute P A) : P * Z * A * (P * Z) = Z * A * Z := by
  calc P * Z * A * (P * Z) = P * (Z * A) * P * Z := by simp only [mul_assoc]
    _ = Z * A * P * P * Z := by rw [(hPZ.mul_right hPA).eq]
    _ = Z * A * (P * P) * Z := by simp only [mul_assoc]
    _ = Z * A * Z := by rw [hP, mul_one]

/-- Kernel step for `K = {v | v ≠ m}`, `1 ≤ m ≤ d-3`. -/
theorem kernel_hat (hψ : Admissible ψ) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ n + 1)
    (χ : alternatingGroup (Fin (n + 4)) → Q) (hg : mk 1 χ ∈ Gamma ψ {v | v ≠ m}) :
    mk 1 χ ∈ Gamma ψ {v | m < v} := by
  let A := Gamma ψ {v | v < m}
  let B := Gamma ψ {v | m < v}
  let e := lam n Q (m - 1) (n + 2)
  have cPZ : Commute (rho n (m - 1)) (rho n (n + 2)) := rhoC _ _ (Or.inl (by omega))
  have hee : e * e = 1 := by
    show lam n Q (m - 1) (n + 2) * lam n Q (m - 1) (n + 2) = 1
    rw [lam_mul_lam, ← mk_one]
    apply mk_congr _ (fun _ => rfl)
    rw [mul_assoc, ← mul_assoc (rho n (n + 2)), ← cPZ.eq, mul_assoc, rho_mul_self, mul_one,
      rho_mul_self]
  have he : e⁻¹ = e := inv_eq_of_mul_eq_one_right hee
  have hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
    intro a ha
    refine Gamma_induction ψ {v | v < m} (P := fun a => ∀ b ∈ B, Commute a b)
      (fun b _ => Commute.one_left b) (fun g h hg hh b hb => (hg b hb).mul_left (hh b hb))
      (fun g hg b hb => (hg b hb).inv_left) ?_ ?_ a ha
    · intro a1 a2 ha1 ha2 _ _ b hb
      have ha1' : a1 < m := ha1
      have ha2' : a2 < m := ha2
      refine Gamma_induction ψ {v | m < v} (P := fun b => Commute (lam n Q a1 a2) b)
        (Commute.one_right _) (fun g h hg hh => hg.mul_right hh) (fun g hg => hg.inv_right)
        ?_ ?_ b hb
      · intro c1 c2 hc1 hc2 _ _
        have hc1' : m < c1 := hc1
        have hc2' : m < c2 := hc2
        show lam n Q a1 a2 * lam n Q c1 c2 = lam n Q c1 c2 * lam n Q a1 a2
        rw [lam_mul_lam, lam_mul_lam]
        apply mk_congr _ (fun _ => rfl)
        exact (((rhoC a1 c1 (Or.inl (by omega))).mul_right
          (rhoC a1 c2 (Or.inl (by omega)))).mul_left
          ((rhoC a2 c1 (Or.inl (by omega))).mul_right (rhoC a2 c2 (Or.inl (by omega))))).eq
      · intro c hc _ _
        have hc' : m < c := hc
        show lam n Q a1 a2 * mk (rho n c) (chiTop ψ) = mk (rho n c) (chiTop ψ) * lam n Q a1 a2
        rw [lam, mk_mul, mk_mul]
        apply mk_congr
        · exact ((rhoC a1 c (Or.inl (by omega))).mul_left (rhoC a2 c (Or.inl (by omega)))).eq
        · intro x
          rw [chiTop_act, tw_of_sign_one (sign_rho_mul_rho a1 a2 (by omega) (by omega)),
            mul_inv_rev, rho_inv, rho_inv, Perm.mul_apply, rho_apply_top a1 (by omega),
            rho_apply_top a2 (by omega)]
          simp [chiTop]
    · intro a _ _ htop
      exact absurd htop (show ¬ (n + 3 < m) by omega)
  have conj_closed : ∀ (H : Subgroup (Perm (Pt n Q))) (K : Set ℕ),
      (∀ a b, a ∈ K → b ∈ K → a < b → b ≤ n + 2 → e * lam n Q a b * e ∈ H) →
      (∀ a, a ∈ K → a ≤ n + 2 → n + 3 ∈ K → e * mk (rho n a) (chiTop ψ) * e ∈ H) →
      ∀ g ∈ Gamma ψ K, e * g * e ∈ H := by
    intro H K h1 h2
    refine Gamma_induction ψ K (P := fun g => e * g * e ∈ H)
      (by rw [mul_one, hee]; exact one_mem _) ?_ ?_ h1 h2
    · intro g h hg hh
      have : e * (g * h) * e = (e * g * e) * (e * h * e) := by
        calc e * (g * h) * e = e * g * (e * e) * h * e := by rw [hee]; group
          _ = (e * g * e) * (e * h * e) := by group
      rw [this]; exact mul_mem hg hh
    · intro g hg
      have : e * g⁻¹ * e = (e * g * e)⁻¹ := by
        calc e * g⁻¹ * e = e * g⁻¹ * e⁻¹ := by rw [he]
          _ = (e * g * e⁻¹)⁻¹ := by group
          _ = (e * g * e)⁻¹ := by rw [he]
      rw [this]; exact inv_mem hg
  have heA : ∀ a ∈ A, e * a * e ∈ A := by
    refine conj_closed A {v | v < m} ?_ ?_
    · intro a1 a2 ha1 ha2 _ _
      have ha1' : a1 < m := ha1
      have ha2' : a2 < m := ha2
      have : e * lam n Q a1 a2 * e = lam n Q (m - 1) a1 * lam n Q a2 (m - 1) := by
        show lam n Q (m - 1) (n + 2) * lam n Q a1 a2 * lam n Q (m - 1) (n + 2) = _
        rw [lam_mul_lam, lam, mk_mul, lam_mul_lam]
        apply mk_congr _ (fun _ => by simp)
        rw [conj_helper _ _ _ (rho_mul_self _)
          ((rhoC _ _ (Or.inr (by omega))).mul_right (rhoC _ _ (Or.inr (by omega))))
          (rhoC _ _ (Or.inr (by omega)))]
        simp only [mul_assoc]
      rw [this]
      exact mul_mem (lam_mem ψ _ _ _ (show m - 1 < m by omega) ha1 (by omega) (by omega))
        (lam_mem ψ _ _ _ ha2 (show m - 1 < m by omega) (by omega) (by omega))
    · intro a _ _ htop
      exact absurd htop (show ¬ (n + 3 < m) by omega)
  have hB_top : mk (rho n (n + 2)) (chiTop ψ) ∈ B :=
    mu_mem ψ _ _ (show m < n + 2 by omega) le_rfl (show m < n + 3 by omega)
  have heB : ∀ b ∈ B, e * b * e ∈ B := by
    refine conj_closed B {v | m < v} ?_ ?_
    · intro c1 c2 hc1 hc2 _ hc22
      have hc1' : m < c1 := hc1
      have hc2' : m < c2 := hc2
      have : e * lam n Q c1 c2 * e = lam n Q (n + 2) c1 * lam n Q c2 (n + 2) := by
        show lam n Q (m - 1) (n + 2) * lam n Q c1 c2 * lam n Q (m - 1) (n + 2) = _
        rw [lam_mul_lam, lam, mk_mul, lam_mul_lam]
        apply mk_congr _ (fun _ => by simp)
        rw [conj_helper' _ _ _ (rho_mul_self _) cPZ
          ((rhoC _ _ (Or.inl (by omega))).mul_right (rhoC _ _ (Or.inl (by omega))))]
        simp only [mul_assoc]
      rw [this]
      exact mul_mem (lam_mem ψ _ _ _ (show m < n + 2 by omega) hc1 le_rfl (by omega))
        (lam_mem ψ _ _ _ hc2 (show m < n + 2 by omega) (by omega) le_rfl)
    · intro c hc hc2 _
      have hc' : m < c := hc
      have key : e * mk (rho n c) (chiTop ψ) * e * mk (rho n (n + 2)) (chiTop ψ) =
          lam n Q (n + 2) c := by
        show lam n Q (m - 1) (n + 2) * mk (rho n c) (chiTop ψ) * lam n Q (m - 1) (n + 2) *
          mk (rho n (n + 2)) (chiTop ψ) = lam n Q (n + 2) c
        simp only [lam, mk_mul]
        apply mk_congr
        · rw [conj_helper' _ _ _ (rho_mul_self _) cPZ (rhoC _ _ (Or.inl (by omega))), mul_assoc,
            rho_mul_self, mul_one]
        · intro x
          simp only [Pi.one_apply, one_mul, mul_one]
          rw [← act_mul, chiTop_act,
            show rho n (m - 1) * rho n (n + 2) * rho n (n + 2) = rho n (m - 1) by
              rw [mul_assoc, rho_mul_self, mul_one],
            tw_of_sign_neg (sign_rho _ (by omega)), rho_inv, rho_apply_top _ (by omega)]
          exact hψ _
      have : e * mk (rho n c) (chiTop ψ) * e =
          lam n Q (n + 2) c * (mk (rho n (n + 2)) (chiTop ψ))⁻¹ := by
        rw [← key]; group
      rw [this]
      exact mul_mem (lam_mem ψ _ _ _ (show m < n + 2 by omega) hc' le_rfl hc2) (inv_mem hB_top)
  have hD : ∀ g ∈ Gamma ψ {v | v ≠ m}, Decomp A B e g := by
    refine Gamma_induction ψ _ ⟨1, one_mem _, 1, one_mem _, Or.inl (by rw [mul_one])⟩
      (fun g h hg hh => decomp_mul hAB he heA heB hg hh)
      (fun g hg => decomp_inv hAB he heA heB hg) ?_ ?_
    · intro a b ha hb hab hb2
      have ha' : a ≠ m := ha
      have hb' : b ≠ m := hb
      by_cases hbm : b < m
      · exact ⟨_, lam_mem ψ _ a b (show a < m by omega) hbm (by omega) hb2, 1, one_mem _,
          Or.inl (by rw [mul_one])⟩
      by_cases ham : m < a
      · exact ⟨1, one_mem _, _, lam_mem ψ _ a b ham (show m < b by omega) (by omega) hb2,
          Or.inl (by rw [one_mul])⟩
      refine ⟨lam n Q a (m - 1), lam_mem ψ _ _ _ (show a < m by omega)
        (show m - 1 < m by omega) (by omega) (by omega), lam n Q (n + 2) b,
        lam_mem ψ _ _ _ (show m < n + 2 by omega) (show m < b by omega) le_rfl hb2, Or.inr ?_⟩
      show lam n Q a b = lam n Q a (m - 1) * lam n Q (m - 1) (n + 2) * lam n Q (n + 2) b
      simp only [lam, mk_mul]
      apply mk_congr _ (fun _ => by simp)
      simp only [mul_assoc, rho_mul_cancel_left]
    · intro a ha ha2 _
      have ha' : a ≠ m := ha
      by_cases ham : m < a
      · exact ⟨1, one_mem _, _, mu_mem ψ _ a ham ha2 (show m < n + 3 by omega),
          Or.inl (by rw [one_mul])⟩
      refine ⟨lam n Q a (m - 1), lam_mem ψ _ _ _ (show a < m by omega)
        (show m - 1 < m by omega) (by omega) (by omega), _, hB_top, Or.inr ?_⟩
      show mk (rho n a) (chiTop ψ) =
        lam n Q a (m - 1) * lam n Q (m - 1) (n + 2) * mk (rho n (n + 2)) (chiTop ψ)
      rw [lam_mul_lam, mk_mul]
      apply mk_congr _ (fun _ => by simp)
      simp only [mul_assoc, rho_mul_cancel_left, rho_mul_self, mul_one]
  obtain ⟨a, ha, b, hb, hab⟩ := hD _ hg
  obtain ⟨w, χa, rfl, hwY, hpar⟩ := Gamma_young ψ _ a ha
  obtain ⟨u, χb, rfl, huY, -⟩ := Gamma_young ψ _ b hb
  obtain ⟨hsw, rfl⟩ := hpar (show ¬ (n + 3 < m) by omega)
  rcases hab with h | h
  · have h1 := (mk_inj (h.trans (mk_mul _ _ _ _))).1
    have hw : w = 1 := split_one m w u (young_fix_above hwY) (young_fix_below huY) h1.symm
    subst hw
    rw [h, mk_one, one_mul]
    exact hb
  · rw [show e = mk (rho n (m - 1) * rho n (n + 2)) 1 from rfl, mk_mul, mk_mul] at h
    have h1 := (mk_inj h).1
    have hX : w * rho n (m - 1) = 1 := by
      refine split_one m (w * rho n (m - 1)) (rho n (n + 2) * u) ?_ ?_ ?_
      · intro v hv
        rw [Perm.mul_apply, rho_apply_eq_self _ v (by omega) (by omega)]
        exact young_fix_above hwY v hv
      · intro v hv
        rw [Perm.mul_apply, young_fix_below huY v hv]
        exact rho_apply_eq_self _ v (by omega) (by omega)
      · rw [h1]; group
    have : w = rho n (m - 1) := by
      rw [← mul_one w, ← rho_mul_self (n := n) (m - 1), ← mul_assoc, hX, one_mul]
    rw [this, sign_rho _ (by omega)] at hsw
    exact absurd hsw neg_one_ne_one_units

theorem exists_max_missing (K : Set ℕ) (N : ℕ) (h : ¬ ∀ v ≤ N, v ∈ K) :
    ∃ m ≤ N, m ∉ K ∧ ∀ v, m < v → v ≤ N → v ∈ K := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, fun h0 => h fun v hv => ?_, fun v hv hv' => absurd hv (by omega)⟩
    obtain rfl : v = 0 := by omega
    exact h0
  | succ N ih =>
    by_cases hN : N + 1 ∈ K
    · have h' : ¬ ∀ v ≤ N, v ∈ K := fun h' => h fun v hv => by
        rcases Nat.lt_or_ge v (N + 1) with h1 | h1
        · exact h' v (by omega)
        · obtain rfl : v = N + 1 := by omega
          exact hN
      obtain ⟨m, hm, hmK, hm'⟩ := ih h'
      refine ⟨m, by omega, hmK, fun v hv hv' => ?_⟩
      rcases Nat.lt_or_ge v (N + 1) with h1 | h1
      · exact hm' v hv (by omega)
      · obtain rfl : v = N + 1 := by omega
        exact hN
    · exact ⟨N + 1, le_rfl, hN, fun v hv hv' => absurd hv' (by omega)⟩

/-- Elements of `Γ_K` acting trivially on the `S_d`-coordinate lie in `Γ_{(m, d-1]}` for the
largest `m ∉ K`. -/
theorem kernel_mem (hψ : Admissible ψ) (K : Set ℕ) (m : ℕ) (hm : m ≤ n + 3) (hmK : m ∉ K)
    (hK : ∀ v, m < v → v ≤ n + 3 → v ∈ K) (χ : alternatingGroup (Fin (n + 4)) → Q)
    (hg : mk 1 χ ∈ Gamma ψ K) : mk 1 χ ∈ Gamma ψ {v | m < v} := by
  rcases Nat.lt_or_ge m (n + 2) with h | h
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      refine Gamma_mono ψ (K := K) (K' := {v | 0 < v}) (fun v _ hv => ?_) hg
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · exact absurd (h0 ▸ hv) hmK
      · exact h0
    · exact kernel_hat ψ hψ m h0 (by omega) χ
        (Gamma_mono ψ (K := K) (K' := {v | v ≠ m})
          (fun v _ hv => show v ≠ m from fun e => hmK (e ▸ hv)) hg)
  · rcases Nat.lt_or_ge m (n + 3) with h' | h'
    · obtain rfl : m = n + 2 := by omega
      obtain ⟨w, χ', heq, _, hχ⟩ := Gamma_top_fixed ψ hψ K hmK _ hg
      obtain ⟨rfl, rfl⟩ := mk_inj heq
      rw [hχ, if_pos Perm.sign_one, mk_one]
      exact one_mem _
    · obtain rfl : m = n + 3 := by omega
      obtain ⟨w, χ', heq, -, hpar⟩ := Gamma_young ψ K _ hg
      obtain ⟨-, rfl⟩ := hpar hmK
      obtain ⟨rfl, rfl⟩ := mk_inj heq
      rw [mk_one]
      exact one_mem _

/-- **Intersection condition (2.5)**: `Γ_I ∩ Γ_J = Γ_{I ∩ J}` for all `I, J`. -/
theorem intersection_condition (hψ : Admissible ψ) (I J : Set ℕ) :
    Gamma ψ I ⊓ Gamma ψ J = Gamma ψ (I ∩ J) := by
  refine le_antisymm ?_ (le_inf (Gamma_mono ψ fun v _ hv => hv.1)
    (Gamma_mono ψ fun v _ hv => hv.2))
  rintro g ⟨hgI, hgJ⟩
  obtain ⟨w, χ, rfl, hwI, hparI⟩ := Gamma_young ψ I _ hgI
  obtain ⟨w', χ', heq, hwJ, hparJ⟩ := Gamma_young ψ J _ hgJ
  obtain ⟨rfl, rfl⟩ := mk_inj heq
  have hwIJ : Young (I ∩ J) w := fun v k hk => ⟨hwI v k hk, hwJ v k hk⟩
  have hs : n + 3 ∉ I ∩ J → sign w = 1 := by
    intro h
    by_cases hI : n + 3 ∈ I
    · exact (hparJ fun hJ => h ⟨hI, hJ⟩).1
    · exact (hparI hI).1
  obtain ⟨χh, hmem⟩ := exists_lift ψ (I ∩ J) w hwIJ hs
  have hdec : mk w χ = mk w χh * mk 1 (fun x => (χh x)⁻¹ * χ x) := by
    rw [mk_mul]
    exact mk_congr (mul_one w).symm (fun x => by rw [act_one, mul_inv_cancel_left])
  have hk : (mk w χh)⁻¹ * mk w χ = mk 1 (fun x => (χh x)⁻¹ * χ x) := by
    rw [hdec, ← mul_assoc, inv_mul_cancel, one_mul]
  have hkI : mk 1 (fun x => (χh x)⁻¹ * χ x) ∈ Gamma ψ I := by
    rw [← hk]; exact mul_mem (inv_mem (Gamma_mono ψ (fun v _ hv => hv.1) hmem)) hgI
  have hkJ : mk 1 (fun x => (χh x)⁻¹ * χ x) ∈ Gamma ψ J := by
    rw [← hk]; exact mul_mem (inv_mem (Gamma_mono ψ (fun v _ hv => hv.2) hmem)) hgJ
  rw [hdec]
  refine mul_mem hmem ?_
  by_cases hI : ∀ v ≤ n + 3, v ∈ I
  · exact Gamma_mono ψ (K := J) (K' := I ∩ J) (fun v hv hvJ => ⟨hI v hv, hvJ⟩) hkJ
  by_cases hJ : ∀ v ≤ n + 3, v ∈ J
  · exact Gamma_mono ψ (K := I) (K' := I ∩ J) (fun v hv hvI => ⟨hvI, hJ v hv⟩) hkI
  obtain ⟨mI, hmI, hmIK, hI'⟩ := exists_max_missing I (n + 3) hI
  obtain ⟨mJ, hmJ, hmJK, hJ'⟩ := exists_max_missing J (n + 3) hJ
  rcases le_total mI mJ with hle | hle
  · exact Gamma_mono ψ (K := {v | mJ < v}) (K' := I ∩ J)
      (fun v hv hv' => ⟨hI' v (by have : mJ < v := hv'; omega) hv,
      hJ' v hv' hv⟩) (kernel_mem ψ hψ J mJ hmJ hmJK hJ' _ hkJ)
  · exact Gamma_mono ψ (K := {v | mI < v}) (K' := I ∩ J) (fun v hv hv' => ⟨hI' v hv' hv,
      hJ' v (by have : mI < v := hv'; omega) hv⟩) (kernel_mem ψ hψ I mI hmI hmIK hI' _ hkI)

/-- **String rotation relations (2.4)**: `τ_{i,j}² = 1` for `1 ≤ i < j ≤ d-1`. -/
theorem string_relations (hψ : Admissible ψ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n + 3) : tau ψ i j ^ 2 = 1 := by
  rw [pow_two]
  rcases Nat.lt_or_ge j (n + 3) with h | h
  · rw [tau_eq_lam ψ i j hij.le (by omega), lam_mul_lam, ← mk_one]
    apply mk_congr _ (fun _ => rfl)
    rw [mul_assoc, ← mul_assoc (rho n j), ← (rhoC (i - 1) j (Or.inl (by omega))).eq, mul_assoc,
      rho_mul_self, mul_one, rho_mul_self]
  · obtain rfl : j = n + 3 := by omega
    rw [tau_top ψ i hi (by omega), mk_mul, ← mk_one]
    apply mk_congr (rho_mul_self _)
    intro x
    rw [chiTop_act, rho_inv, rho_apply_top _ (by omega), tw_of_sign_neg (sign_rho _ (by omega))]
    exact hψ _

end IC


/-! ## Schläfli type -/

section Schlafli

variable {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q)

theorem rho_apply_self (k : ℕ) (hk : k + 1 < n + 4) :
    rho n k ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  unfold rho; rw [dif_pos hk]; exact swap_apply_left _ _

theorem rho_apply_succ (k : ℕ) (hk : k + 1 < n + 4) :
    rho n k ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
  unfold rho; rw [dif_pos hk]; exact swap_apply_right _ _

theorem alpha_val (a : ℕ) (ha : a + 2 < n + 4) (v : Fin (n + 4)) :
    (((rho n a * rho n (a + 1)) v : Fin (n + 4)) : ℕ) =
      if (v : ℕ) = a then a + 1 else if (v : ℕ) = a + 1 then a + 2
      else if (v : ℕ) = a + 2 then a else (v : ℕ) := by
  rw [Perm.mul_apply, rho_val, rho_val]
  split_ifs <;> omega

theorem alpha_cube (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 2) :
    (rho n (i - 1) * rho n i) ^ 3 = 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine perm_ext_val fun v => ?_
  have e : ∀ c : Perm (Fin (n + 4)), (c * (c * c)) v = c (c (c v)) := fun _ => rfl
  rw [pow_three, e, alpha_val a (by omega), alpha_val a (by omega), alpha_val a (by omega),
    Perm.one_apply]
  split_ifs <;> omega

omit [Group Q] in
theorem cocPow_one' {Q : Type*} [Group Q] (w : Perm (Fin (n + 4))) (s : ℕ) :
    cocPow w (1 : alternatingGroup (Fin (n + 4)) → Q) s = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => funext x; simp [cocPow, ih]

/-- `σ_i` has order `3` for `1 ≤ i ≤ d-2`. -/
theorem sigma_orderOf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 2) : orderOf (sigma ψ i) = 3 := by
  have hs : sigma ψ i = mk (rho n (i - 1) * rho n i) 1 := by rw [sigma, if_neg (by omega)]
  apply orderOf_eq_prime
  · rw [hs, mk_pow, alpha_cube i hi hi', cocPow_one', mk_one]
  · rw [hs]
    intro h
    have h1 := (mk_eq_one_iff.1 h).1
    have h2 := congrArg (fun f : Perm (Fin (n + 4)) => ((f ⟨i - 1, by omega⟩ : Fin (n + 4)) : ℕ)) h1
    simp only [Perm.mul_apply, rho_val, Perm.one_apply, Fin.val_mk] at h2
    split_ifs at h2 <;> omega

/-- The cocycle of `σ_{d-1}²`. -/
def betaTop (x : alternatingGroup (Fin (n + 4))) : Q :=
  ψ (rho n (n + 1) ((x : Perm (Fin (n + 4)))⁻¹ ⟨n + 2, by omega⟩)) *
    ψ ((x : Perm (Fin (n + 4)))⁻¹ (top n))

theorem rho_top_apply_top : rho n (n + 2) (top n) = ⟨n + 2, by omega⟩ :=
  rho_apply_succ (n + 2) (by omega)

theorem sigma_top_sq : sigma ψ (n + 3) ^ 2 = mk 1 (betaTop ψ) := by
  rw [sigma, if_pos rfl, pow_two, mk_mul]
  apply mk_congr (rho_mul_self _)
  intro x
  rw [chiTop_act, rho_inv, rho_top_apply_top, tw_of_sign_neg (sign_rho _ (by omega))]
  rfl

theorem exists_alt_two (u v : Fin (n + 4)) (huv : u ≠ v) :
    ∃ x : alternatingGroup (Fin (n + 4)),
      (x : Perm (Fin (n + 4)))⁻¹ ⟨n + 2, by omega⟩ = u ∧ (x : Perm (Fin (n + 4)))⁻¹ (top n) = v := by
  let s := swap v (top n)
  let y0 := swap (s ⟨n + 2, by omega⟩) u * s
  have h2 : y0 ⟨n + 2, by omega⟩ = u := swap_apply_left _ _
  have ht : y0 (top n) = v := by
    show swap (s ⟨n + 2, by omega⟩) u (s (top n)) = v
    have hs : s (top n) = v := swap_apply_right v (top n)
    rw [hs]
    apply swap_apply_of_ne_of_ne
    · intro h
      have h' := congrArg s h
      rw [show s v = top n from swap_apply_left v (top n),
        show s (s ⟨n + 2, by omega⟩) = ⟨n + 2, by omega⟩ from swap_apply_self _ _ _] at h'
      exact absurd (congrArg Fin.val h') (show n + 3 ≠ n + 2 by omega)
    · exact huv.symm
  let z := swap (⟨0, by omega⟩ : Fin (n + 4)) ⟨1, by omega⟩
  have hz2 : z ⟨n + 2, by omega⟩ = ⟨n + 2, by omega⟩ :=
    swap_apply_of_ne_of_ne (fin_ne (show n + 2 ≠ 0 by omega)) (fin_ne (show n + 2 ≠ 1 by omega))
  have hzt : z (top n) = top n :=
    swap_apply_of_ne_of_ne (fin_ne (show n + 3 ≠ 0 by omega)) (fin_ne (show n + 3 ≠ 1 by omega))
  rcases Int.units_eq_one_or (sign y0) with hs | hs
  · refine ⟨⟨y0⁻¹, by rw [mem_alternatingGroup, Perm.sign_inv, hs]⟩, ?_, ?_⟩
    · show y0⁻¹⁻¹ _ = u; rw [inv_inv]; exact h2
    · show y0⁻¹⁻¹ _ = v; rw [inv_inv]; exact ht
  · refine ⟨⟨(y0 * z)⁻¹, by
      rw [mem_alternatingGroup, Perm.sign_inv, Perm.sign_mul, hs,
        sign_swap (fin_ne (show (0 : ℕ) ≠ 1 by omega))]; decide⟩, ?_, ?_⟩
    · show (y0 * z)⁻¹⁻¹ _ = u; rw [inv_inv, Perm.mul_apply, hz2]; exact h2
    · show (y0 * z)⁻¹⁻¹ _ = v; rw [inv_inv, Perm.mul_apply, hzt]; exact ht

/-- **Schläfli number `p_{d-1}`**: `σ_{d-1}^N = 1` iff `N` is even and
`(ψ_{t(u)} ψ_v)^{N/2} = 1` for all `u ≠ v`; i.e. `p_{d-1} = 2 · lcm_{u ≠ v} ord(ψ_{t(u)} ψ_v)`. -/
theorem sigma_top_pow_eq_one_iff (N : ℕ) :
    sigma ψ (n + 3) ^ N = 1 ↔
      2 ∣ N ∧ ∀ u v : Fin (n + 4), u ≠ v → (ψ (rho n (n + 1) u) * ψ v) ^ (N / 2) = 1 := by
  have hsq := sigma_top_sq ψ
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · rw [pow_mul, hsq, mk_one_pow, mk_eq_one_iff, Nat.mul_div_cancel_left k (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨dvd_mul_right 2 k, fun u v huv => ?_⟩
      obtain ⟨x, hxu, hxv⟩ := exists_alt_two u v huv
      have := congrFun h x
      simp only [betaTop, hxu, hxv, Pi.one_apply] at this
      exact this
    · rintro ⟨-, h⟩
      refine ⟨rfl, funext fun x => ?_⟩
      have hne : (x : Perm (Fin (n + 4)))⁻¹ ⟨n + 2, by omega⟩ ≠ (x : Perm (Fin (n + 4)))⁻¹ (top n) :=
        fun e => absurd (congrArg Fin.val ((x : Perm (Fin (n + 4)))⁻¹.injective e))
          (show n + 2 ≠ n + 3 by omega)
      exact h _ _ hne
  · constructor
    · intro h
      exfalso
      rw [pow_succ, pow_mul, hsq, mk_one_pow, sigma, if_pos rfl, mk_mul] at h
      have h1 := (mk_eq_one_iff.1 h).1
      rw [one_mul] at h1
      have h2 := congrArg (fun f : Perm (Fin (n + 4)) => ((f (top n) : Fin (n + 4)) : ℕ)) h1
      simp only [rho_top_apply_top, Perm.one_apply] at h2
      exact absurd h2 (show n + 2 ≠ n + 3 by omega)
    · rintro ⟨h, -⟩
      exact absurd h (by omega)

/-- If `ψ_{d-3} ψ_{d-1} ≠ 1` then `σ_{d-1}² ≠ 1`, so `p_{d-1} ≥ 4` (or `∞`). -/
theorem sigma_top_sq_ne_one (h : ψ ⟨n + 1, by omega⟩ * ψ (top n) ≠ 1) :
    sigma ψ (n + 3) ^ 2 ≠ 1 := by
  intro h0
  rw [sigma_top_sq, mk_eq_one_iff] at h0
  obtain ⟨-, hb⟩ := h0
  have := congrFun hb 1
  apply h
  have ht : rho n (n + 1) ⟨n + 2, by omega⟩ = ⟨n + 1, by omega⟩ :=
    rho_apply_succ (n + 1) (by omega)
  simpa [betaTop, ht] using this

end Schlafli

/-! ## Nested periods -/

section Periods

variable {G : Type*} [Group G]

/-- The least `k > 0` with `g^k ∈ H`, or `0` if there is none. -/
noncomputable def period (H : Subgroup G) (g : G) : ℕ := sInf {k | 0 < k ∧ g ^ k ∈ H}

theorem pow_mem_iff_period_dvd (H : Subgroup G) (g : G) (k : ℕ) :
    g ^ k ∈ H ↔ period H g ∣ k := by
  by_cases hne : {k | 0 < k ∧ g ^ k ∈ H}.Nonempty
  · have hp' : 0 < period H g ∧ g ^ period H g ∈ H := Nat.sInf_mem hne
    constructor
    · intro hk
      have hmod : g ^ (k % period H g) ∈ H := by
        have e : g ^ (k % period H g) =
            ((g ^ period H g) ^ (k / period H g))⁻¹ * g ^ k := by
          rw [← pow_mul, eq_inv_mul_iff_mul_eq, ← pow_add, Nat.div_add_mod]
        rw [e]; exact mul_mem (inv_mem (pow_mem hp'.2 _)) hk
      by_contra hnd
      have hpos : 0 < k % period H g :=
        Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
      have h1 : period H g ≤ k % period H g := Nat.sInf_le ⟨hpos, hmod⟩
      have h2 := Nat.mod_lt k hp'.1
      omega
    · rintro ⟨c, rfl⟩; rw [pow_mul]; exact pow_mem hp'.2 c
  · have hp : period H g = 0 := by
      rw [period, Set.not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty]
    rw [hp, zero_dvd_iff]
    constructor
    · intro hk; by_contra h0; exact hne ⟨k, Nat.pos_of_ne_zero h0, hk⟩
    · rintro rfl; rw [pow_zero]; exact one_mem _

theorem period_dvd_of_le {H K : Subgroup G} (hHK : H ≤ K) (g : G) :
    period K g ∣ period H g :=
  (pow_mem_iff_period_dvd K g _).1 (hHK ((pow_mem_iff_period_dvd H g _).2 dvd_rfl))

theorem period_bot (g : G) : period ⊥ g = orderOf g :=
  Nat.dvd_antisymm
    ((pow_mem_iff_period_dvd ⊥ g _).1 (by rw [Subgroup.mem_bot]; exact pow_orderOf_eq_one g))
    (orderOf_dvd_of_pow_eq_one
      (Subgroup.mem_bot.1 ((pow_mem_iff_period_dvd ⊥ g _).2 dvd_rfl)))

/-- If `f^p` fixes `a` for a prime `p` and `f` moves `a`, then `f^k a = a` forces `p ∣ k`. -/
theorem dvd_of_pow_apply_eq_prime {α : Type*} (f : Perm α) (a : α) (p : ℕ) (hp : p.Prime)
    (h1 : (f ^ p) a = a) (h2 : f a ≠ a) (k : ℕ) (hk : (f ^ k) a = a) : p ∣ k := by
  let S := MulAction.stabilizer (Perm α) a
  have hmem : ∀ j, f ^ j ∈ S ↔ (f ^ j) a = a := fun _ => MulAction.mem_stabilizer_iff
  have hp' : period S f ∣ p := (pow_mem_iff_period_dvd S f p).1 ((hmem p).2 h1)
  rcases hp.eq_one_or_self_of_dvd _ hp' with h | h
  · have h3 := (hmem 1).1 ((pow_mem_iff_period_dvd S f 1).2 (h ▸ dvd_rfl))
    rw [pow_one] at h3
    exact absurd h3 h2
  · rw [← h]
    exact (pow_mem_iff_period_dvd S f k).1 ((hmem k).2 hk)

theorem closure_fix {α : Type*} (S : Set (Perm α)) (a : α) (h : ∀ g ∈ S, g a = a) :
    ∀ g ∈ Subgroup.closure S, g a = a := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => rfl
  | mul x y _ _ hx hy => rw [Perm.mul_apply, hy, hx]
  | inv x _ hx => rw [Perm.inv_eq_iff_eq, hx]

end Periods

/-! ## Petrie automorphisms in even rank `d = 2r + 4` -/

section Chain

variable {n : ℕ}

theorem chain_val (u N : ℕ) (h : u ≤ N) (hN : N < n + 4) : ∀ v : Fin (n + 4),
    ((chain n u N v : Fin (n + 4)) : ℕ) =
      if u ≤ (v : ℕ) ∧ (v : ℕ) < N then (v : ℕ) + 1 else if (v : ℕ) = N then u else (v : ℕ) := by
  induction N, h using Nat.le_induction with
  | base =>
    intro v
    simp only [chain, Nat.sub_self, List.range_zero, List.map_nil, List.prod_nil, Perm.one_apply]
    split_ifs <;> omega
  | succ N h ih =>
    intro v
    rw [chain_succ u N h, Perm.mul_apply, ih (by omega) (rho n N v), rho_val]
    split_ifs <;> omega

theorem chain_sign (u N : ℕ) (h : u ≤ N) (hN : N ≤ n + 3) :
    sign (chain n u N) = (-1) ^ (N - u) := by
  induction N, h using Nat.le_induction with
  | base => simp [chain]
  | succ N h ih =>
    rw [chain_succ u N h, Perm.sign_mul, ih (by omega), sign_rho N (by omega),
      show N + 1 - u = (N - u) + 1 by omega, pow_succ]

end Chain

section Petrie

variable {r : ℕ} {Q : Type*} [Group Q] (ψ : Fin (2 * r + 4) → Q)

/-- `σ_3 σ_5 ⋯ σ_{d-1}`. -/
def oddTail : Perm (Pt (2 * r) Q) :=
  ((List.range (r + 1)).map fun j => sigma ψ (2 * j + 3)).prod

/-- Left Petrie automorphism `π_L = σ_1 σ_3 ⋯ σ_{d-1}`. -/
def piL : Perm (Pt (2 * r) Q) := sigma ψ 1 * oddTail ψ

/-- Right Petrie automorphism `π_R = σ_1⁻¹ σ_3 ⋯ σ_{d-1}`. -/
def piR : Perm (Pt (2 * r) Q) := (sigma ψ 1)⁻¹ * oddTail ψ

/-- `L(π_L) = ρ_0 ρ_1 ⋯ ρ_{d-2}`, the `d`-cycle `x ↦ x + 1`. -/
def cL (r : ℕ) : Perm (Fin (2 * r + 4)) :=
  rho (2 * r) 0 * rho (2 * r) 1 * chain (2 * r) 2 (2 * r + 2) * rho (2 * r) (2 * r + 2)

/-- `ψ_{j_{d-1}} ⋯ ψ_{j_1} ψ_{j_0}` with `j_s = t^s (a⁻¹ (d-1-s))`. -/
def jIdx {n : ℕ} (a : Perm (Fin (n + 4))) (s : ℕ) : Fin (n + 4) :=
  (rho n (n + 1) ^ s) (a⁻¹ ⟨n + 3 - s, by omega⟩)

def PsiPart {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q) (a : Perm (Fin (n + 4))) :
    ℕ → Q
  | 0 => 1
  | s + 1 => ψ (jIdx a s) * PsiPart ψ a s

/-- `Ψ_L(a) = ψ_{j_{d-1}} ⋯ ψ_{j_0}`. -/
def PsiL {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q) (a : Perm (Fin (n + 4))) : Q :=
  PsiPart ψ a (n + 4)

theorem rho_val' {n : ℕ} (k : ℕ) (hk : k + 1 < n + 4) (v : Fin (n + 4)) :
    ((rho n k v : Fin (n + 4)) : ℕ) =
      if (v : ℕ) = k then k + 1 else if (v : ℕ) = k + 1 then k else (v : ℕ) := by
  rw [rho_val]
  split_ifs <;> omega

theorem cL_val (v : Fin (2 * r + 4)) :
    ((cL r v : Fin (2 * r + 4)) : ℕ) = if (v : ℕ) = 2 * r + 3 then 0 else (v : ℕ) + 1 := by
  have hv := v.isLt
  simp only [cL, Perm.mul_apply]
  generalize hy : rho (2 * r) (2 * r + 2) v = y
  generalize hz : chain (2 * r) 2 (2 * r + 2) y = z
  generalize hw : rho (2 * r) 1 z = w
  have e1 := rho_val' (n := 2 * r) (2 * r + 2) (by omega) v
  rw [hy] at e1
  have e2 := chain_val (n := 2 * r) 2 (2 * r + 2) (by omega) (by omega) y
  rw [hz] at e2
  have e3 := rho_val' (n := 2 * r) 1 (by omega) z
  rw [hw] at e3
  rw [rho_val' (n := 2 * r) 0 (by omega)]
  have := y.isLt
  have := z.isLt
  have := w.isLt
  split_ifs at e1 e2 e3 ⊢ <;> omega

theorem cL_pow_val (k : ℕ) (hk : k ≤ 2 * r + 4) (v : Fin (2 * r + 4)) :
    ((((cL r) ^ k) v : Fin (2 * r + 4)) : ℕ) =
      if (v : ℕ) + k < 2 * r + 4 then (v : ℕ) + k else (v : ℕ) + k - (2 * r + 4) := by
  have hv := v.isLt
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, cL_val, ih (by omega)]
    split_ifs <;> omega

theorem cL_pow_d : (cL r) ^ (2 * r + 4) = 1 :=
  perm_ext_val fun v => by rw [cL_pow_val _ le_rfl]; simp only [Perm.one_apply]; split_ifs <;> omega

theorem dvd_of_cL_pow_apply (N : ℕ) (v : Fin (2 * r + 4)) (h : ((cL r) ^ N) v = v) :
    (2 * r + 4) ∣ N := by
  rw [← Nat.div_add_mod N (2 * r + 4), pow_add, pow_mul, cL_pow_d, one_pow, one_mul] at h
  have h1 := congrArg Fin.val h
  rw [cL_pow_val _ (Nat.mod_lt _ (by omega)).le] at h1
  have h2 := Nat.mod_lt N (show 0 < 2 * r + 4 by omega)
  apply Nat.dvd_of_mod_eq_zero
  split_ifs at h1 <;> omega

theorem cL_pow_inv_top (s : ℕ) (hs : s ≤ 2 * r + 3) :
    ((cL r) ^ s)⁻¹ (top (2 * r)) = ⟨2 * r + 3 - s, by omega⟩ := by
  rw [Perm.inv_eq_iff_eq]
  exact Fin.ext (by rw [cL_pow_val _ (by omega)]; simp only [top, Fin.val_mk]; split_ifs <;> omega)

theorem sign_cL : sign (cL r) = -1 := by
  rw [cL, Perm.sign_mul, Perm.sign_mul, Perm.sign_mul, sign_rho 0 (by omega), sign_rho 1 (by omega),
    chain_sign 2 (2 * r + 2) (by omega) (by omega), sign_rho _ (by omega),
    show 2 * r + 2 - 2 = 2 * r by omega, Even.neg_one_pow (even_two_mul r)]
  decide

theorem tw_pow_of_sign_neg {n : ℕ} (w : Perm (Fin (n + 4))) (hw : sign w = -1) (s : ℕ) :
    tw (w ^ s) = rho n (n + 1) ^ s := by
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · rw [tw_of_sign_one (by rw [map_pow, hw, Even.neg_one_pow (even_two_mul k)]), pow_mul,
      pow_two, rho_mul_self, one_pow]
  · rw [tw_of_sign_neg (by rw [map_pow, hw, Odd.neg_one_pow (odd_two_mul_add_one k)]), pow_succ,
      pow_mul, pow_two, rho_mul_self, one_pow, one_mul]

theorem oddPart (k : ℕ) (hk : k ≤ r) :
    ((List.range k).map fun j => sigma ψ (2 * j + 3)).prod = mk (chain (2 * r) 2 (2 * k + 2)) 1 := by
  induction k with
  | zero => simp only [List.range_zero, List.map_nil, List.prod_nil]; rw [← mk_one]; rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega), List.map_singleton,
      List.prod_singleton, sigma, if_neg (by omega), mk_mul]
    apply mk_congr
    · rw [show 2 * (k + 1) + 2 = (2 * k + 2 + 1) + 1 by ring,
        chain_succ _ (2 * k + 2 + 1) (by omega), chain_succ _ (2 * k + 2) (by omega),
        show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 3 = 2 * k + 2 + 1 by omega,
        mul_assoc]
    · intro x; simp

theorem oddTail_eq :
    oddTail ψ = mk (chain (2 * r) 2 (2 * r + 2) * rho (2 * r) (2 * r + 2)) (chiTop ψ) := by
  rw [oddTail, List.range_succ, List.map_append, List.prod_append, oddPart ψ r le_rfl,
    List.map_singleton, List.prod_singleton, sigma, if_pos rfl, mk_mul]
  exact mk_congr rfl (fun x => by simp)

theorem piL_eq : piL ψ = mk (cL r) (chiTop ψ) := by
  rw [piL, oddTail_eq, sigma, if_neg (by omega), mk_mul]
  exact mk_congr (by rw [show (1 : ℕ) - 1 = 0 from rfl]; simp only [cL, mul_assoc])
    (fun x => by simp)

theorem commute_rho0_tail :
    Commute (rho (2 * r) 0) (chain (2 * r) 2 (2 * r + 2) * rho (2 * r) (2 * r + 2)) := by
  refine Commute.mul_right (Commute.list_prod_right _ _ fun y hy => ?_)
    (rhoC _ _ (Or.inl (by omega)))
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨k, _, rfl⟩ := hy
  exact rhoC _ _ (Or.inl (by omega))

theorem piR_eq : piR ψ = mk (rho (2 * r) 0 * cL r * rho (2 * r) 0) (chiTop ψ) := by
  rw [piR, oddTail_eq, sigma, if_neg (by omega), mk_inv, mk_mul]
  apply mk_congr
  · rw [show 1 - 1 = 0 from rfl, mul_inv_rev, rho_inv, rho_inv, cL]
    have hc := commute_rho0_tail (r := r)
    calc rho (2 * r) 1 * rho (2 * r) 0 *
          (chain (2 * r) 2 (2 * r + 2) * rho (2 * r) (2 * r + 2))
        = rho (2 * r) 1 * (rho (2 * r) 0 *
          (chain (2 * r) 2 (2 * r + 2) * rho (2 * r) (2 * r + 2))) := by rw [mul_assoc]
      _ = rho (2 * r) 1 * ((chain (2 * r) 2 (2 * r + 2) * rho (2 * r) (2 * r + 2)) *
          rho (2 * r) 0) := by rw [hc.eq]
      _ = rho (2 * r) 0 * (rho (2 * r) 0 * rho (2 * r) 1 * chain (2 * r) 2 (2 * r + 2) *
          rho (2 * r) (2 * r + 2)) * rho (2 * r) 0 := by
        simp only [mul_assoc, rho_mul_cancel_left]
  · intro x; simp

theorem cocPow_cL (x : alternatingGroup (Fin (2 * r + 4))) (s : ℕ) (hs : s ≤ 2 * r + 4) :
    cocPow (cL r) (chiTop ψ) s x = PsiPart ψ (x : Perm (Fin (2 * r + 4))) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show chiTop ψ (act (cL r ^ s) x) * cocPow (cL r) (chiTop ψ) s x =
      ψ (jIdx (x : Perm (Fin (2 * r + 4))) s) * PsiPart ψ (x : Perm (Fin (2 * r + 4))) s
    rw [ih (by omega), chiTop_act, tw_pow_of_sign_neg _ sign_cL,
      cL_pow_inv_top (r := r) s (by omega)]
    rfl

theorem tw_congr {n : ℕ} {w u : Perm (Fin (n + 4))} (h : sign w = sign u) : tw w = tw u := by
  unfold tw; rw [h]

theorem sign_conj {n : ℕ} (a b : Perm (Fin (n + 4))) : sign (a * b * a⁻¹) = sign b := by
  rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul]

theorem cR_pow (N : ℕ) :
    (rho (2 * r) 0 * cL r * rho (2 * r) 0) ^ N = rho (2 * r) 0 * cL r ^ N * rho (2 * r) 0 := by
  have h : (rho (2 * r) 0 * cL r * (rho (2 * r) 0)⁻¹) ^ N =
      rho (2 * r) 0 * cL r ^ N * (rho (2 * r) 0)⁻¹ := conj_pow
  rwa [rho_inv] at h

theorem cocPow_cR (x : alternatingGroup (Fin (2 * r + 4))) (s : ℕ) (hs : s ≤ 2 * r + 4) :
    cocPow (rho (2 * r) 0 * cL r * rho (2 * r) 0) (chiTop ψ) s x =
      PsiPart ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hconj : (rho (2 * r) 0 * cL r * rho (2 * r) 0) ^ s =
        rho (2 * r) 0 * cL r ^ s * (rho (2 * r) 0)⁻¹ := by
      rw [cR_pow, rho_inv]
    have hc : chiTop ψ (act ((rho (2 * r) 0 * cL r * rho (2 * r) 0) ^ s) x) =
        ψ (jIdx (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) s) := by
      rw [hconj, chiTop_act, tw_congr (sign_conj _ _), tw_pow_of_sign_neg _ sign_cL]
      simp only [jIdx, mul_inv_rev, Perm.mul_apply, rho_inv,
        rho_apply_top (n := 2 * r) 0 (by omega), cL_pow_inv_top (r := r) s (by omega)]
    show chiTop ψ (act ((rho (2 * r) 0 * cL r * rho (2 * r) 0) ^ s) x) *
        cocPow (rho (2 * r) 0 * cL r * rho (2 * r) 0) (chiTop ψ) s x =
      ψ (jIdx (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) s) *
        PsiPart ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) s
    rw [ih (by omega), hc]

/-- **Petrie scheme formula, left**: `π_L^d (a, q) = (a, Ψ_L(a) q)`. -/
theorem piL_pow_d : piL ψ ^ (2 * r + 4) = mk 1 (fun x => PsiL ψ (x : Perm (Fin (2 * r + 4)))) := by
  rw [piL_eq, mk_pow, cL_pow_d]
  exact mk_congr rfl (fun x => cocPow_cL ψ x _ le_rfl)

/-- **Petrie scheme formula, right**: `π_R^d (a, q) = (a, Ψ_L(ρ_0 a) q)`. -/
theorem piR_pow_d :
    piR ψ ^ (2 * r + 4) = mk 1 (fun x => PsiL ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4))))) := by
  rw [piR_eq, mk_pow]
  refine mk_congr ?_ (fun x => cocPow_cR ψ x _ le_rfl)
  rw [cR_pow, cL_pow_d, mul_one, rho_mul_self]

theorem piL_pow_d_apply (x : alternatingGroup (Fin (2 * r + 4))) (q : Q) :
    (piL ψ ^ (2 * r + 4)) (x, q) = (x, PsiL ψ (x : Perm (Fin (2 * r + 4))) * q) := by
  rw [piL_pow_d, mk_apply, act_one]

theorem piR_pow_d_apply (x : alternatingGroup (Fin (2 * r + 4))) (q : Q) :
    (piR ψ ^ (2 * r + 4)) (x, q) =
      (x, PsiL ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) * q) := by
  rw [piR_pow_d, mk_apply, act_one]

theorem piL_pow (N : ℕ) : ∃ χ, piL ψ ^ N = mk (cL r ^ N) χ :=
  ⟨_, by rw [piL_eq, mk_pow]⟩

theorem piR_pow (N : ℕ) : ∃ χ, piR ψ ^ N = mk (rho (2 * r) 0 * cL r ^ N * rho (2 * r) 0) χ :=
  ⟨_, by rw [piR_eq, mk_pow, cR_pow]⟩

theorem rho_rho_apply {n : ℕ} (k : ℕ) (v : Fin (n + 4)) : rho n k (rho n k v) = v := by
  rw [← Perm.mul_apply, rho_mul_self, Perm.one_apply]

theorem dvd_of_piR_pow (N : ℕ) (v : Fin (2 * r + 4))
    (h : (rho (2 * r) 0 * cL r ^ N * rho (2 * r) 0) v = v) : (2 * r + 4) ∣ N := by
  apply dvd_of_cL_pow_apply N (rho (2 * r) 0 v)
  simp only [Perm.mul_apply] at h
  have h' := congrArg (rho (2 * r) 0) h
  rwa [rho_rho_apply] at h'

/-- **Order formula, left**: `π_L^N = 1` iff `d ∣ N` and `Ψ_L(a)^{N/d} = 1` for all
`a ∈ A_d`; i.e. `ord(π_L) = d · lcm_{a ∈ A_d} ord Ψ_L(a)`. -/
theorem piL_pow_eq_one_iff (N : ℕ) :
    piL ψ ^ N = 1 ↔ (2 * r + 4) ∣ N ∧
      ∀ x : alternatingGroup (Fin (2 * r + 4)), PsiL ψ (x : Perm (Fin (2 * r + 4))) ^ (N / (2 * r + 4)) = 1 := by
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := piL_pow ψ N
    have hd : (2 * r + 4) ∣ N := by
      rw [hχ, mk_eq_one_iff] at h
      exact dvd_of_cL_pow_apply N ⟨0, by omega⟩ (by rw [h.1]; rfl)
    obtain ⟨k, rfl⟩ := hd
    rw [pow_mul, piL_pow_d, mk_one_pow, mk_eq_one_iff] at h
    refine ⟨dvd_mul_right _ _, fun x => ?_⟩
    rw [Nat.mul_div_cancel_left k (by omega)]
    exact congrFun h.2 x
  · rintro ⟨⟨k, rfl⟩, h⟩
    rw [pow_mul, piL_pow_d, mk_one_pow, mk_eq_one_iff]
    refine ⟨rfl, funext fun x => ?_⟩
    have := h x
    rwa [Nat.mul_div_cancel_left k (by omega)] at this

/-- **Order formula, right**: `ord(π_R) = d · lcm_{a ∈ A_d} ord Ψ_L(ρ_0 a)`, i.e. the lcm
over odd permutations. -/
theorem piR_pow_eq_one_iff (N : ℕ) :
    piR ψ ^ N = 1 ↔ (2 * r + 4) ∣ N ∧
      ∀ x : alternatingGroup (Fin (2 * r + 4)),
        PsiL ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) ^ (N / (2 * r + 4)) = 1 := by
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := piR_pow ψ N
    have hd : (2 * r + 4) ∣ N := by
      rw [hχ, mk_eq_one_iff] at h
      exact dvd_of_piR_pow N ⟨0, by omega⟩ (by rw [h.1]; rfl)
    obtain ⟨k, rfl⟩ := hd
    rw [pow_mul, piR_pow_d, mk_one_pow, mk_eq_one_iff] at h
    refine ⟨dvd_mul_right _ _, fun x => ?_⟩
    rw [Nat.mul_div_cancel_left k (by omega)]
    exact congrFun h.2 x
  · rintro ⟨⟨k, rfl⟩, h⟩
    rw [pow_mul, piR_pow_d, mk_one_pow, mk_eq_one_iff]
    refine ⟨rfl, funext fun x => ?_⟩
    have := h x
    rwa [Nat.mul_div_cancel_left k (by omega)] at this

end Petrie

/-! ## The `H_0`-obstruction to vertex returns -/

section Obstruction

variable {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q)

/-- `H_0 = ⟨ψ_1, …, ψ_{d-1}⟩`. -/
def H0 : Subgroup Q := Subgroup.closure {q | ∃ j : Fin (n + 4), j ≠ ⟨0, by omega⟩ ∧ q = ψ j}

/-- In the vertex stabilizer `Γ_{1, …, d-1}`, `L(g)` fixes `0` and the cocycle takes values in
`H_0` at points `a` with `a(0) = 0`. -/
theorem Gamma_zero_fixed (K : Set ℕ) (hK : 0 ∉ K) :
    ∀ g ∈ Gamma ψ K, ∃ w χ, g = mk w χ ∧ w ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ x : alternatingGroup (Fin (n + 4)),
        (x : Perm (Fin (n + 4))) ⟨0, by omega⟩ = ⟨0, by omega⟩ → χ x ∈ H0 ψ := by
  have hact : ∀ (u : Perm (Fin (n + 4))) (x : alternatingGroup (Fin (n + 4))),
      u ⟨0, by omega⟩ = ⟨0, by omega⟩ → (x : Perm (Fin (n + 4))) ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      ((act u x : alternatingGroup (Fin (n + 4))) : Perm (Fin (n + 4))) ⟨0, by omega⟩ =
        ⟨0, by omega⟩ := by
    intro u x hu hx
    rw [act_coe, Perm.mul_apply, Perm.mul_apply, tw_apply_zero, hx, hu]
  refine Gamma_shape ψ K (fun w χ => w ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ x : alternatingGroup (Fin (n + 4)),
        (x : Perm (Fin (n + 4))) ⟨0, by omega⟩ = ⟨0, by omega⟩ → χ x ∈ H0 ψ)
    ⟨rfl, fun _ _ => one_mem _⟩ ?_ ?_ ?_ ?_
  · rintro w χ u χ' ⟨hw0, hw⟩ ⟨hu0, hu⟩
    exact ⟨by rw [Perm.mul_apply, hu0, hw0],
      fun x hx => mul_mem (hw _ (hact u x hu0 hx)) (hu x hx)⟩
  · rintro w χ ⟨hw0, hw⟩
    have hw0' : w⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by rw [Perm.inv_eq_iff_eq, hw0]
    exact ⟨hw0', fun x hx => inv_mem (hw _ (hact w⁻¹ x hw0' hx))⟩
  · intro a b ha hb _ _
    have ha' : a ≠ 0 := fun e => hK (e ▸ ha)
    have hb' : b ≠ 0 := fun e => hK (e ▸ hb)
    exact ⟨by rw [Perm.mul_apply, rho_apply_zero b (by omega), rho_apply_zero a (by omega)],
      fun _ _ => one_mem _⟩
  · intro a ha _ _
    have ha' : a ≠ 0 := fun e => hK (e ▸ ha)
    refine ⟨rho_apply_zero a (by omega), fun x hx => Subgroup.subset_closure ⟨_, ?_, rfl⟩⟩
    intro h0
    have h1 : top n = (x : Perm (Fin (n + 4))) ⟨0, by omega⟩ := Perm.inv_eq_iff_eq.1 h0
    rw [hx] at h1
    exact absurd (congrArg Fin.val h1) (show n + 3 ≠ 0 by omega)

end Obstruction

section ObstructionPetrie

variable {r : ℕ} {Q : Type*} [Group Q] (ψ : Fin (2 * r + 4) → Q)

/-- **`H_0`-obstruction, left**: if `π_L^s` lies in the vertex stabilizer `Γ_{1,…,d-1}` then
`d ∣ s` and `Ψ_L(a)^{s/d} ∈ H_0` for every `a ∈ A_d` with `a(0) = 0`. -/
theorem vertex_obstruction_L (s : ℕ) (h : piL ψ ^ s ∈ Gamma ψ {v | v ≠ 0}) :
    (2 * r + 4) ∣ s ∧ ∀ x : alternatingGroup (Fin (2 * r + 4)),
      (x : Perm (Fin (2 * r + 4))) ⟨0, by omega⟩ = ⟨0, by omega⟩ →
        PsiL ψ (x : Perm (Fin (2 * r + 4))) ^ (s / (2 * r + 4)) ∈ H0 ψ := by
  obtain ⟨w, χ, hg, hw0, hχ⟩ := Gamma_zero_fixed ψ {v | v ≠ 0} (fun h0 => h0 rfl) _ h
  obtain ⟨χ', hχ'⟩ := piL_pow ψ s
  have hd : (2 * r + 4) ∣ s := by
    rw [hχ'] at hg
    exact dvd_of_cL_pow_apply s ⟨0, by omega⟩ (by rw [(mk_inj hg).1]; exact hw0)
  refine ⟨hd, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul, piL_pow_d, mk_one_pow] at hg
  have := (mk_inj hg).2
  rw [Nat.mul_div_cancel_left k (by omega), show PsiL ψ (x : Perm (Fin (2 * r + 4))) ^ k = χ x
    from congrFun this x]
  exact hχ x hx

/-- **`H_0`-obstruction, right**: if `π_R^s ∈ Γ_{1,…,d-1}` then `d ∣ s` and
`Ψ_L(ρ_0 a)^{s/d} ∈ H_0` for every `a ∈ A_d` with `a(0) = 0`. -/
theorem vertex_obstruction_R (s : ℕ) (h : piR ψ ^ s ∈ Gamma ψ {v | v ≠ 0}) :
    (2 * r + 4) ∣ s ∧ ∀ x : alternatingGroup (Fin (2 * r + 4)),
      (x : Perm (Fin (2 * r + 4))) ⟨0, by omega⟩ = ⟨0, by omega⟩ →
        PsiL ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) ^ (s / (2 * r + 4)) ∈ H0 ψ := by
  obtain ⟨w, χ, hg, hw0, hχ⟩ := Gamma_zero_fixed ψ {v | v ≠ 0} (fun h0 => h0 rfl) _ h
  obtain ⟨χ', hχ'⟩ := piR_pow ψ s
  have hd : (2 * r + 4) ∣ s := by
    rw [hχ'] at hg
    exact dvd_of_piR_pow s ⟨0, by omega⟩ (by rw [(mk_inj hg).1]; exact hw0)
  refine ⟨hd, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul, piR_pow_d, mk_one_pow] at hg
  have := (mk_inj hg).2
  rw [Nat.mul_div_cancel_left k (by omega),
    show PsiL ψ (rho (2 * r) 0 * (x : Perm (Fin (2 * r + 4)))) ^ k = χ x from congrFun this x]
  exact hχ x hx

end ObstructionPetrie

/-! ## Petrie path lengths and chirality -/

section Chirality

variable {n : ℕ} {Q : Type*} [Group Q] (ψ : Fin (n + 4) → Q)

/-- The vertex stabilizer `Γ_{1,…,d-1}` and the edge stabilizer `Γ_{0,2,…,d-1}` intersect in
`Γ_{2,…,d-1}`, so the Petrie edge-walk length is `period (Gamma ψ {v | 2 ≤ v})`. -/
theorem vertex_edge_stabilizer (hψ : Admissible ψ) :
    Gamma ψ {v | v ≠ 0} ⊓ Gamma ψ {v | v ≠ 1} = Gamma ψ {v | 2 ≤ v} := by
  rw [intersection_condition ψ hψ]
  congr 1
  ext v
  show v ≠ 0 ∧ v ≠ 1 ↔ 2 ≤ v
  omega

/-- **Nested periods** `v ∣ ℓ ∣ ord` for any `g ∈ Γ`. -/
theorem nested_periods (g : Perm (Pt n Q)) :
    period (Gamma ψ {v | v ≠ 0}) g ∣ period (Gamma ψ {v | 2 ≤ v}) g ∧
      period (Gamma ψ {v | 2 ≤ v}) g ∣ orderOf g :=
  ⟨period_dvd_of_le (Gamma_mono ψ (K := {v | 2 ≤ v}) (K' := {v | v ≠ 0})
      fun v _ hv => show v ≠ 0 by have : 2 ≤ v := hv; omega) g,
    by rw [← period_bot]; exact period_dvd_of_le bot_le g⟩

theorem sigma_mem_univ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 3) : sigma ψ i ∈ Gamma ψ Set.univ := by
  rw [← tau_self]
  exact Subgroup.subset_closure ⟨i, i, h1, le_rfl, h2, trivial, trivial, rfl⟩

/-- `Γ = ⟨σ_1, …, σ_{d-1}⟩`. -/
theorem Gamma_univ_eq :
    Gamma ψ Set.univ = Subgroup.closure {g | ∃ i, 1 ≤ i ∧ i ≤ n + 3 ∧ g = sigma ψ i} := by
  apply le_antisymm
  · rw [Gamma, Subgroup.closure_le]
    rintro _ ⟨i, j, hi, hij, hj, -, -, rfl⟩
    apply Subgroup.list_prod_mem
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    exact Subgroup.subset_closure ⟨i + k, by omega, by omega, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, hi', rfl⟩
    exact sigma_mem_univ ψ i hi hi'

/-- An automorphism `η` of `Γ` as in (2.6); `Γ` is the rotation group of a chiral polytope
exactly when no such `η` exists. -/
def IsReflection (φ : Gamma ψ Set.univ ≃* Gamma ψ Set.univ) : Prop :=
  (φ ⟨sigma ψ 1, sigma_mem_univ ψ 1 le_rfl (by omega)⟩ : Perm (Pt n Q)) = (sigma ψ 1)⁻¹ ∧
  (φ ⟨sigma ψ 2, sigma_mem_univ ψ 2 (by omega) (by omega)⟩ : Perm (Pt n Q)) =
    sigma ψ 1 ^ 2 * sigma ψ 2 ∧
  ∀ i (h3 : 3 ≤ i) (h : i ≤ n + 3),
    (φ ⟨sigma ψ i, sigma_mem_univ ψ i (by omega) h⟩ : Perm (Pt n Q)) = sigma ψ i

theorem isReflection_fixes {φ : Gamma ψ Set.univ ≃* Gamma ψ Set.univ} (hφ : IsReflection ψ φ)
    (l : List ℕ) (hl : ∀ i ∈ l, 3 ≤ i ∧ i ≤ n + 3) :
    ∃ y : Gamma ψ Set.univ, φ y = y ∧ (y : Perm (Pt n Q)) = (l.map (sigma ψ)).prod := by
  induction l with
  | nil => exact ⟨1, map_one φ, rfl⟩
  | cons i l ih =>
    obtain ⟨y, hy, hy'⟩ := ih fun j hj => hl j (by simp [hj])
    have hi := hl i (by simp)
    refine ⟨⟨sigma ψ i, sigma_mem_univ ψ i (by omega) hi.2⟩ * y, ?_, ?_⟩
    · rw [map_mul, hy]
      congr 1
      exact Subtype.ext (hφ.2.2 i hi.1 hi.2)
    · rw [Subgroup.coe_mul, hy']; rfl

theorem isReflection_fix_Gamma2 {φ : Gamma ψ Set.univ ≃* Gamma ψ Set.univ}
    (hφ : IsReflection ψ φ) (g : Perm (Pt n Q)) (hg : g ∈ Gamma ψ {v | 2 ≤ v}) :
    ∃ y : Gamma ψ Set.univ, φ y = y ∧ (y : Perm (Pt n Q)) = g := by
  let E : Subgroup (Gamma ψ Set.univ) := MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id _)
  suffices hle : Gamma ψ {v | 2 ≤ v} ≤ E.map (Gamma ψ Set.univ).subtype by
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 (hle hg)
    exact ⟨y, hy, rfl⟩
  rw [Gamma, Subgroup.closure_le]
  rintro _ ⟨i, j, hi, hij, hj, hi2, -, rfl⟩
  have hi3 : 3 ≤ i := by have : 2 ≤ i - 1 := hi2; omega
  obtain ⟨y, hy, hy'⟩ := isReflection_fixes ψ hφ ((List.range (j + 1 - i)).map fun k => i + k)
    (by
      intro k hk
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      omega)
  show tau ψ i j ∈ E.map (Gamma ψ Set.univ).subtype
  rw [Subgroup.mem_map]
  refine ⟨y, hy, ?_⟩
  rw [Subgroup.coe_subtype, hy', List.map_map]
  rfl

end Chirality

section ChiralityPetrie

variable {r : ℕ} {Q : Type*} [Group Q] (ψ : Fin (2 * r + 4) → Q)

theorem piL_mem : piL ψ ∈ Gamma ψ Set.univ :=
  mul_mem (sigma_mem_univ ψ 1 le_rfl (by omega))
    (list_prod_mem (fun y hy => by
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact sigma_mem_univ ψ _ (by omega) (by omega)))

theorem isReflection_swaps {φ : Gamma ψ Set.univ ≃* Gamma ψ Set.univ} (hφ : IsReflection ψ φ) :
    (φ ⟨piL ψ, piL_mem ψ⟩ : Perm (Pt (2 * r) Q)) = piR ψ := by
  obtain ⟨y, hy, hy'⟩ := isReflection_fixes ψ hφ ((List.range (r + 1)).map fun j => 2 * j + 3)
    (by
      intro k hk
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      omega)
  have e : (⟨piL ψ, piL_mem ψ⟩ : Gamma ψ Set.univ) =
      ⟨sigma ψ 1, sigma_mem_univ ψ 1 le_rfl (by omega)⟩ * y := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hy', List.map_map]
    rfl
  rw [e, map_mul, hy, Subgroup.coe_mul, hφ.1, hy', List.map_map]
  rfl

theorem coe_piL_pow (k : ℕ) :
    ((⟨piL ψ, piL_mem ψ⟩ ^ k : Gamma ψ Set.univ) : Perm (Pt (2 * r) Q)) = piL ψ ^ k :=
  Subgroup.coe_pow _ _ _

/-- An automorphism as in (2.6) swaps `π_L` and `π_R` and fixes `Γ_{2,…,d-1}` pointwise, hence
preserves edge-walk returns: `π_L^k ∈ Γ_{2,…,d-1} ↔ π_R^k ∈ Γ_{2,…,d-1}`. -/
theorem isReflection_ell {φ : Gamma ψ Set.univ ≃* Gamma ψ Set.univ} (hφ : IsReflection ψ φ)
    (k : ℕ) : piL ψ ^ k ∈ Gamma ψ {v | 2 ≤ v} ↔ piR ψ ^ k ∈ Gamma ψ {v | 2 ≤ v} := by
  have hpow : ((φ (⟨piL ψ, piL_mem ψ⟩ ^ k)) : Perm (Pt (2 * r) Q)) = piR ψ ^ k := by
    rw [map_pow, Subgroup.coe_pow, isReflection_swaps ψ hφ]
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := isReflection_fix_Gamma2 ψ hφ _ h
    have e : y = ⟨piL ψ, piL_mem ψ⟩ ^ k := Subtype.ext (hy'.trans (coe_piL_pow ψ k).symm)
    rw [← hpow, ← e, hy, hy']
    exact h
  · intro h
    obtain ⟨y, hy, hy'⟩ := isReflection_fix_Gamma2 ψ hφ _ h
    have e : (⟨piL ψ, piL_mem ψ⟩ ^ k : Gamma ψ Set.univ) = y :=
      φ.injective (Subtype.ext (by rw [hpow, hy, hy']))
    have e2 : piL ψ ^ k = piR ψ ^ k := by rw [← coe_piL_pow ψ k, e, hy']
    rw [e2]
    exact h

theorem isReflection_orderOf {φ : Gamma ψ Set.univ ≃* Gamma ψ Set.univ} (hφ : IsReflection ψ φ) :
    orderOf (piL ψ) = orderOf (piR ψ) := by
  have key : ∀ k, piL ψ ^ k = 1 ↔ piR ψ ^ k = 1 := by
    intro k
    have hpow : ((φ (⟨piL ψ, piL_mem ψ⟩ ^ k)) : Perm (Pt (2 * r) Q)) = piR ψ ^ k := by
      rw [map_pow, Subgroup.coe_pow, isReflection_swaps ψ hφ]
    constructor
    · intro h
      have e : (⟨piL ψ, piL_mem ψ⟩ ^ k : Gamma ψ Set.univ) = 1 :=
        Subtype.ext ((coe_piL_pow ψ k).trans h)
      rw [← hpow, e, map_one]
      rfl
    · intro h
      have e : φ (⟨piL ψ, piL_mem ψ⟩ ^ k) = φ 1 := Subtype.ext (by rw [hpow, h, map_one]; rfl)
      have e2 := congrArg Subtype.val (φ.injective e)
      rw [coe_piL_pow] at e2
      exact e2
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key _).2 (pow_orderOf_eq_one _)))
    (orderOf_dvd_of_pow_eq_one ((key _).1 (pow_orderOf_eq_one _)))

/-- **Chirality criterion**: unequal left and right Petrie edge-walk lengths rule out an
automorphism (2.6). -/
theorem not_isReflection_of_ell_ne
    (hne : period (Gamma ψ {v | 2 ≤ v}) (piL ψ) ≠ period (Gamma ψ {v | 2 ≤ v}) (piR ψ)) :
    ¬ ∃ φ, IsReflection ψ φ := by
  rintro ⟨φ, hφ⟩
  apply hne
  apply Nat.dvd_antisymm
  · exact (pow_mem_iff_period_dvd _ _ _).1
      ((isReflection_ell ψ hφ _).2 ((pow_mem_iff_period_dvd _ _ _).2 dvd_rfl))
  · exact (pow_mem_iff_period_dvd _ _ _).1
      ((isReflection_ell ψ hφ _).1 ((pow_mem_iff_period_dvd _ _ _).2 dvd_rfl))

end ChiralityPetrie

/-! ## Rank 4: the finite witness `A_4 × A_5` -/

section WitnessD4

/-- `ψ_0 = (1 4)(2 3)`, `ψ_1 = (0 3 1)`, `ψ_2 = ψ_1⁻¹`, `ψ_3 = (0 2)(1 3)` in `S_5`; the group
they generate is `A_5`. -/
def psi4 : Fin (2 * 0 + 4) → Perm (Fin 5) :=
  ![swap 1 4 * swap 2 3, swap 0 1 * swap 0 3, swap 0 3 * swap 0 1, swap 0 2 * swap 1 3]

theorem psi4_admissible : Admissible psi4 := by
  unfold Admissible; decide +kernel

/-- The twelve elements of `A_4`. -/
def A4list : Finset (Perm (Fin (2 * 0 + 4))) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2,
    swap 0 1 * swap 0 2, swap 0 2 * swap 0 1, swap 0 1 * swap 0 3, swap 0 3 * swap 0 1,
    swap 0 2 * swap 0 3, swap 0 3 * swap 0 2, swap 1 2 * swap 1 3, swap 1 3 * swap 1 2}

theorem mem_A4list (x : alternatingGroup (Fin (2 * 0 + 4))) :
    (x : Perm (Fin (2 * 0 + 4))) ∈ A4list := by
  have hsub : A4list ⊆ (Finset.univ : Finset (alternatingGroup (Fin (2 * 0 + 4)))).map
      (Function.Embedding.subtype _) := by
    intro y hy
    rw [Finset.mem_map]
    refine ⟨⟨y, ?_⟩, Finset.mem_univ _, rfl⟩
    rw [mem_alternatingGroup]
    simp only [A4list, Finset.mem_insert, Finset.mem_singleton] at hy
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hy
    all_goals first
      | exact Perm.sign_one
      | (rw [Perm.sign_mul, sign_swap (by decide +kernel), sign_swap (by decide +kernel)]; decide +kernel)
  have hcard : ((Finset.univ : Finset (alternatingGroup (Fin (2 * 0 + 4)))).map
      (Function.Embedding.subtype _)).card ≤ A4list.card := by
    rw [Finset.card_map, Finset.card_univ, card_alternatingGroup, Fintype.card_fin]
    decide +kernel
  rw [Finset.eq_of_subset_of_card_le hsub hcard, Finset.mem_map]
  exact ⟨x, Finset.mem_univ _, rfl⟩

theorem psi4_left_pow : ∀ y ∈ A4list, PsiL psi4 y ^ 5 = 1 := by decide +kernel

theorem psi4_right_pow : ∀ y ∈ A4list, PsiL psi4 (rho (2 * 0) 0 * y) ^ 6 = 1 := by decide +kernel

theorem d4_piL_pow20 : piL psi4 ^ 20 = 1 := by
  rw [piL_pow_eq_one_iff]
  refine ⟨by norm_num, fun x => ?_⟩
  rw [show 20 / (2 * 0 + 4) = 5 by norm_num]
  exact psi4_left_pow _ (mem_A4list x)

theorem d4_piR_pow24 : piR psi4 ^ 24 = 1 := by
  rw [piR_pow_eq_one_iff]
  refine ⟨by norm_num, fun x => ?_⟩
  rw [show 24 / (2 * 0 + 4) = 6 by norm_num]
  exact psi4_right_pow _ (mem_A4list x)

/-- An even permutation fixing `0`: the 3-cycle `(1 2 3)`. -/
def a4 : alternatingGroup (Fin (2 * 0 + 4)) :=
  ⟨swap 1 3 * swap 1 2, by
    rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide +kernel), sign_swap (by decide +kernel)]; decide +kernel⟩

theorem d4_orderOf_piL : orderOf (piL psi4) = 20 := by
  refine (orderOf_eq_iff (by norm_num)).2 ⟨d4_piL_pow20, fun m hm hm0 h => ?_⟩
  rw [piL_pow_eq_one_iff] at h
  obtain ⟨⟨k, rfl⟩, h⟩ := h
  have h1 := h 1
  rw [Nat.mul_div_cancel_left k (by norm_num)] at h1
  have hk : k < 5 := by omega
  have hk0 : 0 < k := by omega
  revert h1
  interval_cases k <;> decide +kernel

theorem d4_orderOf_piR : orderOf (piR psi4) = 24 := by
  refine (orderOf_eq_iff (by norm_num)).2 ⟨d4_piR_pow24, fun m hm hm0 h => ?_⟩
  rw [piR_pow_eq_one_iff] at h
  obtain ⟨⟨k, rfl⟩, h⟩ := h
  have h1 := h 1
  have h2 := h a4
  rw [Nat.mul_div_cancel_left k (by norm_num)] at h1 h2
  have hk : k < 6 := by omega
  have hk0 : 0 < k := by omega
  revert h1 h2
  interval_cases k <;> decide +kernel

theorem psi4_H0_fix (h : Perm (Fin 5)) (hh : h ∈ H0 psi4) : h 4 = 4 := by
  refine closure_fix _ 4 ?_ h hh
  rintro g ⟨j, hj, rfl⟩
  revert j
  decide +kernel

theorem dvd_period_of {G : Type*} [Group G] (H : Subgroup G) (g : G) (m : ℕ)
    (h : ∀ s, g ^ s ∈ H → m ∣ s) : m ∣ period H g :=
  h _ ((pow_mem_iff_period_dvd H g _).2 dvd_rfl)

theorem d4_vL : period (Gamma psi4 {v | v ≠ 0}) (piL psi4) = 20 := by
  have hdiv : 20 ∣ period (Gamma psi4 {v | v ≠ 0}) (piL psi4) := by
    refine dvd_period_of _ _ 20 fun s hs => ?_
    obtain ⟨⟨k, rfl⟩, hH⟩ := vertex_obstruction_L psi4 s hs
    have hfix := psi4_H0_fix _ (hH 1 rfl)
    rw [Nat.mul_div_cancel_left k (by norm_num)] at hfix
    have h5 := dvd_of_pow_apply_eq_prime (PsiL psi4 1) 4 5 (by norm_num) (by decide +kernel)
      (by decide +kernel) k hfix
    obtain ⟨m, rfl⟩ := h5
    exact ⟨m, by ring⟩
  have hle : period (Gamma psi4 {v | v ≠ 0}) (piL psi4) ∣ 20 :=
    ((nested_periods psi4 (piL psi4)).1.trans (nested_periods psi4 (piL psi4)).2).trans
      d4_orderOf_piL.dvd
  exact Nat.dvd_antisymm hle hdiv

theorem d4_vR : period (Gamma psi4 {v | v ≠ 0}) (piR psi4) = 24 := by
  have hdiv : 24 ∣ period (Gamma psi4 {v | v ≠ 0}) (piR psi4) := by
    refine dvd_period_of _ _ 24 fun s hs => ?_
    obtain ⟨⟨k, rfl⟩, hH⟩ := vertex_obstruction_R psi4 s hs
    have hfix1 := psi4_H0_fix _ (hH 1 rfl)
    have hfix2 := psi4_H0_fix _ (hH a4 (by decide +kernel))
    rw [Nat.mul_div_cancel_left k (by norm_num)] at hfix1 hfix2
    have h3 := dvd_of_pow_apply_eq_prime (PsiL psi4 (rho (2 * 0) 0 * 1)) 4 3 (by norm_num)
      (by decide +kernel) (by decide +kernel) k hfix1
    have h2 := dvd_of_pow_apply_eq_prime
      (PsiL psi4 (rho (2 * 0) 0 * (a4 : Perm (Fin (2 * 0 + 4))))) 4 2 (by norm_num)
      (by decide +kernel) (by decide +kernel) k hfix2
    have h6 : 6 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h2
    obtain ⟨m, rfl⟩ := h6
    exact ⟨m, by ring⟩
  have hle : period (Gamma psi4 {v | v ≠ 0}) (piR psi4) ∣ 24 :=
    ((nested_periods psi4 (piR psi4)).1.trans (nested_periods psi4 (piR psi4)).2).trans
      d4_orderOf_piR.dvd
  exact Nat.dvd_antisymm hle hdiv

/-- Left Petrie edge-walk length `ℓ_L = 20`. -/
theorem d4_ellL : period (Gamma psi4 {v | 2 ≤ v}) (piL psi4) = 20 := by
  have h := nested_periods psi4 (piL psi4)
  rw [d4_vL] at h
  exact Nat.dvd_antisymm (d4_orderOf_piL ▸ h.2) h.1

/-- Right Petrie edge-walk length `ℓ_R = 24`. -/
theorem d4_ellR : period (Gamma psi4 {v | 2 ≤ v}) (piR psi4) = 24 := by
  have h := nested_periods psi4 (piR psi4)
  rw [d4_vR] at h
  exact Nat.dvd_antisymm (d4_orderOf_piR ▸ h.2) h.1

theorem d4_schlafli_three (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) : orderOf (sigma psi4 i) = 3 :=
  sigma_orderOf psi4 i hi hi'

/-- The last Schläfli entry is `30`. -/
theorem d4_schlafli_last : orderOf (sigma psi4 (2 * 0 + 3)) = 30 := by
  have h30 : sigma psi4 (2 * 0 + 3) ^ 30 = 1 := by
    rw [sigma_top_pow_eq_one_iff]
    refine ⟨by norm_num, ?_⟩
    rw [show 30 / 2 = 15 by norm_num]
    decide +kernel
  refine (orderOf_eq_iff (by norm_num)).2 ⟨h30, fun m hm hm0 h => ?_⟩
  rw [sigma_top_pow_eq_one_iff] at h
  obtain ⟨⟨k, rfl⟩, h⟩ := h
  rw [Nat.mul_div_cancel_left k (by norm_num)] at h
  have hk : k < 15 := by omega
  have hk0 : 0 < k := by omega
  revert h
  interval_cases k <;> decide +kernel

/-- The rank-4 witness is chiral with `ℓ_L = 20 ≠ 24 = ℓ_R`. -/
theorem d4_chiral : ¬ ∃ φ, IsReflection psi4 φ :=
  not_isReflection_of_ell_ne psi4 (by rw [d4_ellL, d4_ellR]; norm_num)

end WitnessD4

/-! ## Rank 8: an explicit witness `A_8 × Q`, `Q ≤ S_56` -/

section WitnessD8
/-- Table of `ψ_0`. -/
def tab0 : Fin 56 → Fin 56 :=
  ![7, 16, 21, 27, 32, 38, 44, 0, 8, 9, 10, 11, 12, 13, 14, 15,
    1, 17, 18, 19, 20, 2, 22, 23, 24, 25, 26, 3, 28, 29, 30, 31,
    4, 33, 34, 35, 36, 37, 5, 39, 40, 41, 42, 43, 6, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55]
/-- Table of `ψ_0⁻¹`. -/
def itab0 : Fin 56 → Fin 56 :=
  ![7, 16, 21, 27, 32, 38, 44, 0, 8, 9, 10, 11, 12, 13, 14, 15,
    1, 17, 18, 19, 20, 2, 22, 23, 24, 25, 26, 3, 28, 29, 30, 31,
    4, 33, 34, 35, 36, 37, 5, 39, 40, 41, 42, 43, 6, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55]
theorem tab0_left : ∀ x, itab0 (tab0 x) = x := by decide +kernel
theorem tab0_right : ∀ x, tab0 (itab0 x) = x := by decide +kernel
/-- `ψ_0` as a permutation of `Fin 56`. -/
def perm8_0 : Perm (Fin 56) := ⟨tab0, itab0, tab0_left, tab0_right⟩
/-- Table of `ψ_1`. -/
def tab1 : Fin 56 → Fin 56 :=
  ![10, 17, 22, 28, 33, 39, 7, 6, 8, 9, 0, 11, 12, 13, 14, 15,
    16, 1, 18, 19, 20, 21, 2, 23, 24, 25, 26, 27, 3, 29, 30, 31,
    32, 4, 34, 35, 36, 37, 38, 5, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55]
/-- Table of `ψ_1⁻¹`. -/
def itab1 : Fin 56 → Fin 56 :=
  ![10, 17, 22, 28, 33, 39, 7, 6, 8, 9, 0, 11, 12, 13, 14, 15,
    16, 1, 18, 19, 20, 21, 2, 23, 24, 25, 26, 27, 3, 29, 30, 31,
    32, 4, 34, 35, 36, 37, 38, 5, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55]
theorem tab1_left : ∀ x, itab1 (tab1 x) = x := by decide +kernel
theorem tab1_right : ∀ x, tab1 (itab1 x) = x := by decide +kernel
/-- `ψ_1` as a permutation of `Fin 56`. -/
def perm8_1 : Perm (Fin 56) := ⟨tab1, itab1, tab1_left, tab1_right⟩
/-- Table of `ψ_2`. -/
def tab2 : Fin 56 → Fin 56 :=
  ![11, 18, 23, 29, 34, 6, 5, 50, 8, 9, 10, 0, 12, 13, 14, 15,
    16, 17, 1, 19, 20, 21, 22, 2, 24, 25, 26, 27, 28, 3, 30, 31,
    32, 33, 4, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 7, 51, 52, 53, 54, 55]
/-- Table of `ψ_2⁻¹`. -/
def itab2 : Fin 56 → Fin 56 :=
  ![11, 18, 23, 29, 34, 6, 5, 50, 8, 9, 10, 0, 12, 13, 14, 15,
    16, 17, 1, 19, 20, 21, 22, 2, 24, 25, 26, 27, 28, 3, 30, 31,
    32, 33, 4, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 7, 51, 52, 53, 54, 55]
theorem tab2_left : ∀ x, itab2 (tab2 x) = x := by decide +kernel
theorem tab2_right : ∀ x, tab2 (itab2 x) = x := by decide +kernel
/-- `ψ_2` as a permutation of `Fin 56`. -/
def perm8_2 : Perm (Fin 56) := ⟨tab2, itab2, tab2_left, tab2_right⟩
/-- Table of `ψ_3`. -/
def tab3 : Fin 56 → Fin 56 :=
  ![12, 19, 24, 30, 5, 4, 45, 51, 8, 9, 10, 11, 0, 13, 14, 15,
    16, 17, 18, 1, 20, 21, 22, 23, 2, 25, 26, 27, 28, 29, 3, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 6, 46, 47,
    48, 49, 50, 7, 52, 53, 54, 55]
/-- Table of `ψ_3⁻¹`. -/
def itab3 : Fin 56 → Fin 56 :=
  ![12, 19, 24, 30, 5, 4, 45, 51, 8, 9, 10, 11, 0, 13, 14, 15,
    16, 17, 18, 1, 20, 21, 22, 23, 2, 25, 26, 27, 28, 29, 3, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 6, 46, 47,
    48, 49, 50, 7, 52, 53, 54, 55]
theorem tab3_left : ∀ x, itab3 (tab3 x) = x := by decide +kernel
theorem tab3_right : ∀ x, tab3 (itab3 x) = x := by decide +kernel
/-- `ψ_3` as a permutation of `Fin 56`. -/
def perm8_3 : Perm (Fin 56) := ⟨tab3, itab3, tab3_left, tab3_right⟩
/-- Table of `ψ_4`. -/
def tab4 : Fin 56 → Fin 56 :=
  ![13, 20, 25, 4, 3, 40, 46, 52, 8, 9, 10, 11, 12, 0, 14, 15,
    16, 17, 18, 19, 1, 21, 22, 23, 24, 2, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 5, 41, 42, 43, 44, 45, 6, 47,
    48, 49, 50, 51, 7, 53, 54, 55]
/-- Table of `ψ_4⁻¹`. -/
def itab4 : Fin 56 → Fin 56 :=
  ![13, 20, 25, 4, 3, 40, 46, 52, 8, 9, 10, 11, 12, 0, 14, 15,
    16, 17, 18, 19, 1, 21, 22, 23, 24, 2, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 5, 41, 42, 43, 44, 45, 6, 47,
    48, 49, 50, 51, 7, 53, 54, 55]
theorem tab4_left : ∀ x, itab4 (tab4 x) = x := by decide +kernel
theorem tab4_right : ∀ x, tab4 (itab4 x) = x := by decide +kernel
/-- `ψ_4` as a permutation of `Fin 56`. -/
def perm8_4 : Perm (Fin 56) := ⟨tab4, itab4, tab4_left, tab4_right⟩
/-- Table of `ψ_5`. -/
def tab5 : Fin 56 → Fin 56 :=
  ![14, 2, 3, 8, 36, 42, 48, 54, 9, 1, 10, 11, 12, 13, 15, 0,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 37, 4, 38, 39, 40, 41, 43, 5, 44, 45, 46, 47,
    49, 6, 50, 51, 52, 53, 55, 7]
/-- Table of `ψ_5⁻¹`. -/
def itab5 : Fin 56 → Fin 56 :=
  ![15, 9, 1, 2, 37, 43, 49, 55, 3, 8, 10, 11, 12, 13, 0, 14,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 4, 36, 38, 39, 40, 41, 5, 42, 44, 45, 46, 47,
    6, 48, 50, 51, 52, 53, 7, 54]
theorem tab5_left : ∀ x, itab5 (tab5 x) = x := by decide +kernel
theorem tab5_right : ∀ x, tab5 (itab5 x) = x := by decide +kernel
/-- `ψ_5` as a permutation of `Fin 56`. -/
def perm8_5 : Perm (Fin 56) := ⟨tab5, itab5, tab5_left, tab5_right⟩
/-- Table of `ψ_6`. -/
def tab6 : Fin 56 → Fin 56 :=
  ![15, 9, 1, 2, 37, 43, 49, 55, 3, 8, 10, 11, 12, 13, 0, 14,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 4, 36, 38, 39, 40, 41, 5, 42, 44, 45, 46, 47,
    6, 48, 50, 51, 52, 53, 7, 54]
/-- Table of `ψ_6⁻¹`. -/
def itab6 : Fin 56 → Fin 56 :=
  ![14, 2, 3, 8, 36, 42, 48, 54, 9, 1, 10, 11, 12, 13, 15, 0,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 37, 4, 38, 39, 40, 41, 43, 5, 44, 45, 46, 47,
    49, 6, 50, 51, 52, 53, 55, 7]
theorem tab6_left : ∀ x, itab6 (tab6 x) = x := by decide +kernel
theorem tab6_right : ∀ x, tab6 (itab6 x) = x := by decide +kernel
/-- `ψ_6` as a permutation of `Fin 56`. -/
def perm8_6 : Perm (Fin 56) := ⟨tab6, itab6, tab6_left, tab6_right⟩
/-- Table of `ψ_7`. -/
def tab7 : Fin 56 → Fin 56 :=
  ![1, 0, 26, 31, 35, 41, 47, 53, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 2, 27, 28, 29, 30, 3,
    32, 33, 34, 4, 36, 37, 38, 39, 40, 5, 42, 43, 44, 45, 46, 6,
    48, 49, 50, 51, 52, 7, 54, 55]
/-- Table of `ψ_7⁻¹`. -/
def itab7 : Fin 56 → Fin 56 :=
  ![1, 0, 26, 31, 35, 41, 47, 53, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 2, 27, 28, 29, 30, 3,
    32, 33, 34, 4, 36, 37, 38, 39, 40, 5, 42, 43, 44, 45, 46, 6,
    48, 49, 50, 51, 52, 7, 54, 55]
theorem tab7_left : ∀ x, itab7 (tab7 x) = x := by decide +kernel
theorem tab7_right : ∀ x, tab7 (itab7 x) = x := by decide +kernel
/-- `ψ_7` as a permutation of `Fin 56`. -/
def perm8_7 : Perm (Fin 56) := ⟨tab7, itab7, tab7_left, tab7_right⟩
/-- The rank-8 tuple `(ψ_0, …, ψ_7)` with `ψ_6 = ψ_5⁻¹`. -/
def psi8 : Fin (2 * 2 + 4) → Perm (Fin 56) :=
  ![perm8_0, perm8_1, perm8_2, perm8_3, perm8_4, perm8_5, perm8_6, perm8_7]

theorem psi8_admissible : Admissible psi8 := by
  unfold Admissible; decide +kernel

theorem psi8_nondegenerate : psi8 ⟨2 * 2 + 1, by omega⟩ * psi8 (top (2 * 2)) ≠ 1 := by decide +kernel

/-- `σ_7² ≠ 1`, so the last Schläfli entry is at least `4`. -/
theorem d8_sigma_top_sq_ne_one : sigma psi8 (2 * 2 + 3) ^ 2 ≠ 1 :=
  sigma_top_sq_ne_one psi8 psi8_nondegenerate

theorem psi8_H0_fix (x : Fin 56) (hx : ∀ j : Fin (2 * 2 + 4), j ≠ ⟨0, by omega⟩ → psi8 j x = x)
    (h : Perm (Fin 56)) (hh : h ∈ H0 psi8) : h x = x := by
  refine closure_fix _ x ?_ h hh
  rintro g ⟨j, hj, rfl⟩
  exact hx j hj

/-- `a_L = (3 4 5)`: even, fixes `0`. -/
def aL8 : alternatingGroup (Fin (2 * 2 + 4)) :=
  ⟨swap 3 5 * swap 3 4, by
    rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide +kernel), sign_swap (by decide +kernel)]; decide +kernel⟩

/-- `a_R = (2 7)(3 5)`: even, fixes `0`. -/
def aR8 : alternatingGroup (Fin (2 * 2 + 4)) :=
  ⟨swap 2 7 * swap 3 5, by
    rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide +kernel), sign_swap (by decide +kernel)]; decide +kernel⟩

theorem d8_fix21 : ∀ j : Fin (2 * 2 + 4), j ≠ ⟨0, by omega⟩ → psi8 j 21 = 21 := by decide +kernel

theorem d8_fix16 : ∀ j : Fin (2 * 2 + 4), j ≠ ⟨0, by omega⟩ → psi8 j 16 = 16 := by decide +kernel

theorem d8_left_orbit : (PsiL psi8 (aL8 : Perm (Fin (2 * 2 + 4))) ^ 17) 21 = 21 := by decide +kernel

theorem d8_right_orbit :
    (PsiL psi8 (rho (2 * 2) 0 * (aR8 : Perm (Fin (2 * 2 + 4)))) ^ 53) 16 = 16 := by decide +kernel

theorem d8_left_moves : PsiL psi8 (aL8 : Perm (Fin (2 * 2 + 4))) 21 ≠ 21 := by decide +kernel

theorem d8_right_moves :
    PsiL psi8 (rho (2 * 2) 0 * (aR8 : Perm (Fin (2 * 2 + 4)))) 16 ≠ 16 := by decide +kernel

/-- `8 · 17 ∣ v_L ∣ ℓ_L ∣ ord(π_L)` for the rank-8 witness. -/
theorem d8_vL_dvd : 8 * 17 ∣ period (Gamma psi8 {v | v ≠ 0}) (piL psi8) := by
  refine dvd_period_of _ _ _ fun s hs => ?_
  obtain ⟨⟨k, rfl⟩, hH⟩ := vertex_obstruction_L psi8 s hs
  have hfix := psi8_H0_fix 21 d8_fix21 _ (hH aL8 (by decide +kernel))
  rw [Nat.mul_div_cancel_left k (by norm_num)] at hfix
  obtain ⟨m, rfl⟩ := dvd_of_pow_apply_eq_prime _ 21 17 (by norm_num) d8_left_orbit d8_left_moves k hfix
  exact ⟨m, by ring⟩

/-- `8 · 53 ∣ v_R ∣ ℓ_R ∣ ord(π_R)` for the rank-8 witness. -/
theorem d8_vR_dvd : 8 * 53 ∣ period (Gamma psi8 {v | v ≠ 0}) (piR psi8) := by
  refine dvd_period_of _ _ _ fun s hs => ?_
  obtain ⟨⟨k, rfl⟩, hH⟩ := vertex_obstruction_R psi8 s hs
  have hfix := psi8_H0_fix 16 d8_fix16 _ (hH aR8 (by decide +kernel))
  rw [Nat.mul_div_cancel_left k (by norm_num)] at hfix
  obtain ⟨m, rfl⟩ := dvd_of_pow_apply_eq_prime _ 16 53 (by norm_num) d8_right_orbit d8_right_moves k hfix
  exact ⟨m, by ring⟩

theorem d8_ellL_dvd : 8 * 17 ∣ period (Gamma psi8 {v | 2 ≤ v}) (piL psi8) :=
  d8_vL_dvd.trans (nested_periods psi8 (piL psi8)).1

theorem d8_ellR_dvd : 8 * 53 ∣ period (Gamma psi8 {v | 2 ≤ v}) (piR psi8) :=
  d8_vR_dvd.trans (nested_periods psi8 (piR psi8)).1

/-- **Rank 8, conditional on the order computation**: if `17 ∤ ord(π_R)` (verified by exhaustive
computation over the odd permutations in `verify.py`), then `ℓ_L ≠ ℓ_R` and the polytope is
chiral. -/
theorem d8_chiral_of_not_dvd (h17 : ¬ 17 ∣ orderOf (piR psi8)) : ¬ ∃ φ, IsReflection psi8 φ := by
  refine not_isReflection_of_ell_ne psi8 fun he => h17 ?_
  have h1 : 17 ∣ period (Gamma psi8 {v | 2 ≤ v}) (piL psi8) := (Dvd.intro_left 8 rfl).trans d8_ellL_dvd
  rw [he] at h1
  exact h1.trans (nested_periods psi8 (piR psi8)).2

end WitnessD8

end PellicerChiralPetrie
