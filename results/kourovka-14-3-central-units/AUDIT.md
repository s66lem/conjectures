# Independent 5-Gate Gold-Standard Audit: Kourovka Notebook Problem 14.3 (`Conjectures.Kourovka143CentralUnits`)

- **Problem:** Kourovka Notebook Problem 14.3 (R. Zh. Aleev, 1999; `FORM-21554`)
- **Lean module:** [`lean/Conjectures/Kourovka143CentralUnits.lean`](../../lean/Conjectures/Kourovka143CentralUnits.lean)
- **Lean SHA-256:** `91DBABD7BD1CE3C72A42815FC9D3C98C5804B409F757525240020582D0D04981` (1,540 lines, 68,596 bytes)
- **Result directory:** `results/kourovka-14-3-central-units/` (`README.md`, `verify.py`, `paper.tex`, `paper.pdf`)
- **Overall Verdict:** **PASS (5 / 5 Gates Passed)**

---

## Summary Table

| Gate | Requirement | Verdict | Key Evidence |
|---|---|---|---|
| **Gate 1** | Faithfulness, `Star` audit, Scope & Doc hygiene | **PASS** | Faithful counterexample in Mathlib `Group`/`Fintype` `Gc` ($\lvert G_c \rvert = 4\,210\,688$, $Z(G_c)=\{1,z\}$); `instStarMonoidAlgebra` & `star_coeff` verified; 293/293 Scope match (0 missing, 0 extra, 0 duplicates); 0 lint issues |
| **Gate 2** | Independent Tincan `johnnys` Build & Axiom Audit | **PASS** | Build job `4c2d5746b9f8a8ec7a7d8816` (`rc=0`, 0 diagnostics); full fresh elaboration + `#print axioms` job `fce874d84f7c1cc669b866c9` (`rc=0`, `205.69s`, 208/208 theorems strictly $\subseteq\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$) |
| **Gate 3** | Zero Forbidden Tokens & Naming | **PASS** | `verify_result.py --skip-lean` printed `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`; 0 forbidden tokens even in comments; all 208 public theorem names ASCII non-dotted |
| **Gate 4** | Exact Python Verifier | **PASS** | `python -O -W error verify.py` printed `ALL CHECKS PASSED`; stdlib-only (`ast`, `collections`, `itertools`, `pathlib`, `sys`); 0 `assert` statements |
| **Gate 5** | Manuscript & PDF Audit | **PASS** | `\author{Salem Levinstein}`, 0 `\thanks`, every explicit formula/table cross-checked against `verify.py` and Lean, `paper.pdf` valid 5-page PDF (95,979 bytes, 0 TeX warnings) |

---

## Gate 1: Faithfulness & Scope — **PASS**

### 1.1 Mathematical Faithfulness to Problem 14.3 and Original Source
Compared against `scratch/pr29_sources/212_kourovka143/SOLUTION.md` and `verify.py`:
- **Group $G_1 = C_{257} \rtimes Q_{257}$:** Constructed as a Mathlib `Group` (`instGroupG1`) and `Fintype` (`instFintypeG1`) on coordinates `(r, s, t) : ZMod 257 × ZMod 256 × ZMod 2` with multiplication matching $(a^{r_1} x^{s_1} p_0^{t_1})(a^{r_2} x^{s_2} p_0^{t_2}) = a^{r_1 + 9^{s_1} r_2} x^{s_1 + s_2 + 128(t_1 s_2 + t_1 t_2)} p_0^{t_1 + t_2}$, order `card_G1 : Fintype.card G1 = 131584`, and centre `G1_center_iff : g ∈ Subgroup.center G1 ↔ g = 1 ∨ g = z1`.
- **Group $H = (C_4 \times C_2 \times C_2) \rtimes (C_2 \times C_2)$:** Constructed as a Mathlib `Group` (`instGroupH`) and `Fintype` (`instFintypeH`) on `ZMod 4 × (ZMod 2)^4` matching $g^y = gu$, $v^y = v z_H$, $g^w = gv$, $u^w = u z_H$, $[y, w] = 1$, order `card_H : Fintype.card H = 64`, centre `H_center_iff : h ∈ Subgroup.center H ↔ h = 1 ∨ h = zH`, conjugacy class `Tl` verified by `Tl_eq_class`, and class sum `Cg` satisfying `H_class_sum_identities` (`Cg` central, `star Cg = single zH 1 * Cg`, `(1 - single zH 1) * (Cg * Cg) = (-4 : ℤ) • (1 - single zH 1)`).
- **Central product $G_c = (G_1 \times H) / \langle (z, z_H) \rangle$:** Constructed as a real Mathlib quotient group `(G1 × H) ⧸ Nsub` (`instFiniteGc`, `instFintypeGc`), with proved order `card_Gc : Nat.card Gc = 4210688` ($257 \cdot 2^{14}$), injective commuting embeddings `phi`, `psi` identifying `phi z1 = psi zH`, and centre `Gc_center_iff : x ∈ Subgroup.center Gc ↔ x = 1 ∨ x = zG` with `zG_ne_one` and `zG_mul_zG`.
- **Explicit central unit $u$ and inverse $v$:** `uu = Phi U0 + Phi U1 * Psi Cg` and `vv = Phi V0 + Phi V1 * Psi Cg` in `MonoidAlgebra ℤ Gc`, proved central (`uu_mem_center`, `vv_mem_center`), two-sided inverses (`uu_mul_vv`, `vv_mul_uu`, bundled as `uUnit : (MonoidAlgebra ℤ Gc)ˣ`), satisfying `uu_star : star uu = single zG 1 * uu`, `uu_not_symmetric`, `uu_not_factor`, and the final existential theorem `kourovka_14_3_counterexample`:
  ```lean
  theorem kourovka_14_3_counterexample :
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (u : (MonoidAlgebra ℤ G)ˣ),
        u.1 ∈ Subring.center (MonoidAlgebra ℤ G) ∧
        ∀ g : G, g ∈ Subgroup.center G → ∀ w : (MonoidAlgebra ℤ G)ˣ,
          w.1 ∈ Subring.center (MonoidAlgebra ℤ G) → star w.1 = w.1 → u.1 ≠ single g 1 * w.1
  ```
- **Arithmetic witnesses:** `U0_coeff_witness` confirms `U0.coeff (x1 ^ 64) = 3059502038974549870337` and `U0.coeff (x1 ^ 64)⁻¹ = 0`; `pell_pow`, `pell_identities`, `sqrt257_unit`, `eps_mul_epsInv`, `eps_congruences`, and `table_closed_forms` verify all arithmetic ingredients inside Lean.

### 1.2 Critical Audit of `instStarMonoidAlgebra` and `star_coeff`
- `instStarMonoidAlgebra` (lines 47–48) defines:
  ```lean
  noncomputable instance instStarMonoidAlgebra : Star (MonoidAlgebra ℤ M) :=
    ⟨fun f => MonoidAlgebra.mapDomain (fun g : M => g⁻¹) f⟩
  ```
  for arbitrary `{M : Type*} [Group M]`.
- Because `g ↦ g⁻¹` is bijective (`inv_injective`), `MonoidAlgebra.mapDomain (·⁻¹)` maps `single g r` to `single g⁻¹ r` (`cstar_single`) and extends $\mathbb{Z}$-linearly (`cstar_zero`, `cstar_add`).
- `star_coeff` (lines 53–56) proves `(star f).coeff g = f.coeff g⁻¹` directly from `Finsupp.mapDomain_apply (inv_injective (G := M)) f.coeff g⁻¹`.
- `cstar_mul` (lines 74–84) proves `star (f * f') = star f' * star f` (using `mul_inv_rev` and commutativity of `ℤ`), `cstar_one` proves `star 1 = 1`, and `cstar_map` proves equivariance under group homomorphisms.
- Inside `kourovka_14_3_counterexample`, `star w.1` resolves unambiguously to `instStarMonoidAlgebra`, faithfully formalizing the canonical group-ring antiinvolution $\sum a_g g \mapsto \sum a_g g^{-1}$ on $\mathbb{Z}[G]$.

### 1.3 Scope Separation, Attribution, and Documentation Hygiene
- **Honest scope separation:** Both `README.md` (line 60) and `paper.tex` (lines 267–278) explicitly state that the structural results (`paper.tex` Proposition 2.1, Theorem 2.2, Theorem 2.3 — corresponding to Proposition 3.1, Theorem 3.2, and Theorem 3.3 in `scratch/pr29_sources/212_kourovka143/SOLUTION.md`) and the character-theoretic derivation of $u$ are proved in `paper.tex` only and are not formalized in Lean (the formal counterexample proof does not require them).
- **Attribution:** `README.md` and `paper.tex` properly credit R. Zh. Aleev (1999, Kourovka Notebook Problem 14.3, 14th issue / No. 18, 2014), Bakshi–Maheshwary–Passi (`arXiv:1805.08965`, Theorem 13(ii)), and `JUrban/kour1` (`research/14.3-reduction.md`, `research/14.3-central-product.md`, September 2026).
- **100% Scope table match:**
  - Public declarations in `Kourovka143CentralUnits.lean`: **293** (`208` theorems, `66` defs, `15` instances, `2` structures, `2` abbrevs; 0 `private` declarations, 0 duplicates).
  - Entries in `README.md` Scope table: **293** (0 missing, 0 extra, 0 duplicates).
- **Doc lint:** Zero hardcoded row numbers in `README.md`, zero operatorname LaTeX macros, zero `file:///` links.

---

## Gate 2: Independent Tincan `johnnys` Build & Axiom Audit — **PASS**

All Lean builds and axiom checks were run remotely on Tincan node `johnnys` (`johnny5`, Lean toolchain `leanprover/lean4:v4.33.1`, 18 threads); no local Windows `lean`/`lake` was invoked.

1. **Module Build:**
   - **Command:** `python tools/tincan_run.py --node johnnys --timeout 1800 --wait 600 lean Conjectures.Kourovka143CentralUnits`
   - **Tincan Job ID:** `4c2d5746b9f8a8ec7a7d8816`
   - **Result:** `ok=True`, `rc=0`, `elapsed_s=7.42`, `cache_hit=True`, `Build completed successfully (8706 jobs).`
   - **Diagnostics:** 0 errors, 0 warnings, 0 info messages.

2. **Full Fresh Elaboration & `#print axioms` Audit (All 208 Public Theorems):**
   - **Command:** `python tools/tincan_run.py --node johnnys --timeout 1800 --wait 600 axioms Conjectures.Kourovka143CentralUnits <all 208 public theorems>`
   - **Tincan Job ID:** `fce874d84f7c1cc669b866c9`
   - **Execution:** Re-elaborated the entire source file from scratch via `lake env lean -j 18 Conjectures/_AxiomCheck.lean` (`elapsed_s=205.69`, `ok=True`, `rc=0`, 0 errors / 0 warnings / 0 info outside `#print axioms`).
   - **Axiom Summary across all 208 public theorems (0 missing, 0 extra):**
     - `[propext, Classical.choice, Quot.sound]`: **197** theorems (including `kourovka_14_3_counterexample`, `uu_not_factor`, `uu_mul_vv`, `vv_mul_uu`, `uu_star`, `Gc_center_iff`, `card_Gc`, `star_coeff`)
     - `[propext, Quot.sound]`: **5** theorems
     - `[propext]`: **6** theorems
   - **Union of all axioms used:** `{propext, Classical.choice, Quot.sound}` — strictly within Lean's three standard foundational axioms (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).

---

## Gate 3: Zero Forbidden Tokens & Naming — **PASS**

- **Local verifier:** `python tools/verify_result.py --lean Conjectures.Kourovka143CentralUnits --dir results/kourovka-14-3-central-units --skip-lean` exited `0` with:
  - `[PASS] Forbidden tokens: 0 hits in Kourovka143CentralUnits.lean`
  - `[PASS] Markdown & LaTeX style lint clean in kourovka-14-3-central-units`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (95,979 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **Independent full-file scan (including comments):** Confirmed **0 hits** for all forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`). Kernel evaluations use pure `decide` and `decide +kernel`.
- **Naming:** All 208 public theorem names are pure ASCII and non-dotted.

---

## Gate 4: Exact Python Verifier — **PASS**

- **Command:** `python -O -W error results/kourovka-14-3-central-units/verify.py`
- **Result:** Exit code `0`, printed all 6 stages (`[1/6]` through `[6/6]`) and `ALL CHECKS PASSED`.
- **Static AST audit:**
  - Imports are strictly Python stdlib: `ast`, `collections`, `itertools`, `pathlib`, `sys`.
  - **0** `assert` statements (all checks use explicit `check(cond, msg)` raising `RuntimeError`, safe under `-O`).
  - Directly parses and compares Lean literals `N`, `tU0`, `tU1`, `tV0`, `tV1` from `lean/Conjectures/Kourovka143CentralUnits.lean` against its own independently constructed slices and verifies exact group-ring multiplication $uv = vu = 1$ in $\mathbb{Z}[G]$.

---

## Gate 5: Manuscript & PDF Audit — **PASS**

- Inspected `results/kourovka-14-3-central-units/paper.tex` (297 lines, 15,251 bytes) via Python:
  - **Author line:** `\author{Salem Levinstein}` (line 27).
  - **`\thanks` count:** 0.
  - **Accuracy & faithfulness:** Independently checked every explicit constant and table formula in `paper.tex` ($60^2 \equiv 2$, $61^{64} \equiv -1 \pmod{257}$, $X$, $Y$, $(1+X)/514 = 3059502038974549870337$, $\epsilon$ and $\epsilon^{-1}$ coordinates and congruences, all rows of the $U_0$ coefficient table, all $U_1$ formulas, and the equivalence $x^{-1} p_0 x = x^{128} p_0 \iff p_0 x p_0^{-1} = x^{129}$) against `verify.py` and `Kourovka143CentralUnits.lean` — 100% exact match with no overclaims.
  - **PDF verification:** `results/kourovka-14-3-central-units/paper.pdf` exists (95,979 bytes, valid `%PDF-1.5` header and `%%EOF` trailer, **5 pages**), compiled cleanly with **0 TeX warnings** under `verify_result.py`.
