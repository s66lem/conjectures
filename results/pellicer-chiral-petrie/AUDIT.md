# Cross-Provider Audit: `FORM-20142` (`PellicerChiralPetrie`)

- **Target:** D. Pellicer, *Developments and open problems on chiral polytopes*, Ars Math. Contemp. **5** (2012), no. 2, 333–354, Problem 10 (p. 342).
- **Files audited:**
  - `lean/Conjectures/PellicerChiralPetrie.lean` (2,227 lines)
  - `results/pellicer-chiral-petrie/README.md`
  - `results/pellicer-chiral-petrie/verify.py`
  - `results/pellicer-chiral-petrie/paper.tex` (566 lines) and `paper.pdf`
- **Overall verdict:** **PASS** (all 5 gates passed; 0 blocking issues).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem & characterization faithfulness:** `paper.tex`, `README.md`, and `PellicerChiralPetrie.lean` accurately match Pellicer (2012), Problem 10 (p. 342) and the Schulte–Weiss (1991) rotation-group characterization (conditions (2.4)–(2.6), Pellicer pp. 335–336), including $\Gamma_K = \langle \tau_{i,j} : 1 \le i \le j \le d-1,\, i-1 \in K,\, j \in K \rangle$, string rotation relations $\tau_{i,j}^2 = 1$, intersection condition $\Gamma_I \cap \Gamma_J = \Gamma_{I \cap J}$, and chirality reflection automorphism `IsReflection` ($\sigma_1 \mapsto \sigma_1^{-1}$, $\sigma_2 \mapsto \sigma_1^2 \sigma_2$, $\sigma_i \mapsto \sigma_i$ for $i \ge 3$).
- **Lean theorem faithfulness (non-vacuous, no hidden shortcuts):**
  - Normal form `mk w χ` and uniqueness `mk_inj` (via transitivity `exists_alt_top`).
  - Parabolic subgroups `W n K` characterized as block-preserving permutations `Young K w` (`mem_W_iff`, `W_inf`).
  - Theorem 1(1) for all $d = n + 4 \ge 4$, arbitrary group $Q$, arbitrary admissible $\psi$, and all $I, J \subseteq \mathbb{N}$: `string_relations` (2.4) and full `intersection_condition` (2.5) via `exists_lift`, `Gamma_young`, `Gamma_top_fixed`, `Decomp`/`decomp_mul`/`decomp_inv`, `kernel_hat`, and `kernel_mem`.
  - Theorem 1(2): `sigma_orderOf` ($\mathrm{ord}(\sigma_i)=3$ for $1 \le i \le d-2$), `sigma_top_pow_eq_one_iff` (via 2-transitivity `exists_alt_two`), `sigma_top_sq_ne_one`.
  - Theorem 1(3): even-rank ($d = 2r + 4$) Petrie scheme formulas `piL_eq`, `piR_eq`, `piL_pow_d`, `piR_pow_d`, `piL_pow_d_apply`, `piR_pow_d_apply`, `piL_pow_eq_one_iff`, `piR_pow_eq_one_iff`.
  - Theorem 1(4): $H_0$-obstruction `H0`, `Gamma_zero_fixed`, `vertex_obstruction_L`, `vertex_obstruction_R`.
  - Periods & chirality: `period`, `pow_mem_iff_period_dvd`, `period_bot`, `vertex_edge_stabilizer`, `nested_periods` ($v \mid \ell \mid \mathrm{ord}$), `IsReflection`, `isReflection_swaps`, `isReflection_ell`, `isReflection_orderOf`, `not_isReflection_of_ell_ne`.
  - Complete rank-4 $A_4 \times A_5$ witness: `psi4_admissible`, `mem_A4list`, `d4_orderOf_piL` ($20$), `d4_orderOf_piR` ($24$), `d4_vL` ($20$), `d4_vR` ($24$), `d4_ellL` ($20$), `d4_ellR` ($24$), `d4_schlafli_three` ($3$), `d4_schlafli_last` ($30$), `d4_chiral`.
  - Rank-8 $A_8 \times Q$ ($Q \le S_{56}$) witness: `psi8_admissible`, `d8_sigma_top_sq_ne_one`, `d8_vL_dvd` ($8 \cdot 17 \mid v_L$), `d8_vR_dvd` ($8 \cdot 53 \mid v_R$), `d8_ellL_dvd`, `d8_ellR_dvd`, `d8_chiral_of_not_dvd` (honestly conditional on $17 \nmid \mathrm{ord}(\pi_R)$).
- **Verbatim Scope table check:** All 74 declaration names listed in `README.md`'s Scope table exist verbatim in `PellicerChiralPetrie.lean` (0 missing).
- **Scope honesty:** `README.md` and `paper.tex` Section 8 accurately partition what is formalized in Lean, what is verified exhaustively in `verify.py` (rank-8 $8!$ order computation, $p_7 = 240$, $17 \nmid \mathrm{ord}(\pi_R)$, trap-orbit bound giving $v = \ell = \mathrm{ord}$), and what is proved in `paper.tex` only (Schulte–Weiss correspondence, parity separation Lemma 4.1, $C'(1/8)$ small cancellation Theorem 2, and hyperbolicity/cubulation/separability Theorem 3).

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Toolchain & options:** `lean/lakefile.toml` sets `autoImplicit = false` and `relaxedAutoImplicit = false`; toolchain `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`.
- **Independent build on Tincan:**
  - Command: `python tools/tincan_run.py --slot cpu --node tars --timeout 1200 --wait 300 lake build Conjectures.PellicerChiralPetrie`
  - Node: `tars` (`cpu` slot)
  - Tincan Job ID: `6ff2830a27c2a2c542c49c28`
  - Result: `ok=True`, `rc=0`, `Build completed successfully (8706 jobs)`, 0 errors, 0 warnings, 0 info messages.
- **Independent `#print axioms` audit on ALL public theorems:**
  - Node: `tars` (`cpu` slot)
  - Tincan Job ID: `41969a98a1c43190ee374d70`
  - Public theorems checked: **188 / 188** (0 missing, 0 private theorems).
  - Union of axioms used across all 188 public theorems: **`[Classical.choice, Quot.sound, propext]`** (2 theorems depend on 0 axioms).
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- `python tools/verify_result.py --lean Conjectures.PellicerChiralPetrie --dir results/pellicer-chiral-petrie --skip-lean`: **ALL GOLD-STANDARD LOCAL GATES PASSED**.
- **Forbidden tokens:** 0 hits in `PellicerChiralPetrie.lean` (including comments).
- **Identifiers:** All 188 public theorem names and all 247 public declarations are strictly ASCII.
- **`verify.py`:** stdlib-only (`itertools`, `math`); passes `python -O -W error results/pellicer-chiral-petrie/verify.py` printing `ALL CHECKS PASSED`.
- **LaTeX & Markdown hygiene:**
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 undefined refs/citations, 0 uncited bibitems, 0 internal/AI/scratch/PR-number/catalog-ID clutter.
  - `paper.pdf`: compiled cleanly with 0 TeX warnings, up to date with `paper.tex`.
  - `README.md`: 0 disallowed operator macros, 0 hardcoded row/line numbers.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Section 3 (Construction & Intersection Condition):** Normal form, block-preserving parabolics (Lemma 3.2), lifting (Lemma 3.4), and $\Gamma_{\hat m} = AB \cup A\eta B$ kernel reduction (Lemma 3.5, including $\eta\mu_c\eta = \lambda_{d-2,c}\sigma_{d-1}^{-1}$) verified line by line.
- **Section 4 (Parity Separation, Lemma 4.1):** Checked cyclic reduction in $Q_0 = C_2^{*(d-2)} * \mathbb{Z}$, uniqueness of $\psi_0 b_a$ in $A * B$, and parity formulas $a^{-1} = t^m c_L^{-m}$ and $a^{-1} = t^m\,\mathrm{rev}\,c_L^{-m}$ giving sign $(-1)^{d/2} = 1$ for $4 \mid d$.
- **Section 5 (Infinite Examples, Lemmas 5.1–5.2, Theorem 2):** Verified all shapes of $r = c u^M c^{-1} \in \mathcal{R}$ satisfy $r = s_1(s_2 s_3)^M s_1^{-1}$, yielding piece length $\le 3 < 40/8$ ($C'(1/8)$ even under semi-reduced consolidation). Verified all cases of $W = (\psi_0 b_0)^s h^{-1}$ (including $s=1,2$ with $h=b_0$ and $b_0^2 \ne 1$) and Greendlinger overlap ($\ge 11 \ge 6$ matching alternating-core syllables).
- **Section 6 (Finite Examples, Lemma 6.1, Theorem 3):** Verified citation chain (Pankrat'ev 1999, Hruska 2010 Corollary 8.3, Bridson–Haefliger 1999 Chapter III.$\Gamma$, Martin–Steenbock 2017 Theorems 1.1 and 1.4, Agol 2013, Haglund–Wise 2008) and the separability/residual-finiteness argument for $\bar Q = Q/(N_1 \cap N_2)$.
- **Section 7 & `verify.py` (Explicit Witnesses, Propositions 7.1–7.2):**
  - Cross-checked `psi4`, `a4`, `aL8`, `aR8`, and all eight rank-8 tables `tab0`–`tab7` (and inverses `itab0`–`itab7`) between `PellicerChiralPetrie.lean`, `verify.py`, and `paper.tex`: exact bit-for-bit match.
  - Verified exact prime factorizations of $\mathrm{ord}(\pi_L) = 2{,}377{,}277{,}622{,}720$ and $\mathrm{ord}(\pi_R) = 7{,}411{,}512{,}588{,}480$, and verified the rank-8 trap-orbit bound in `verify.py` establishing $v_L = \ell_L = \mathrm{ord}(\pi_L)$ and $v_R = \ell_R = \mathrm{ord}(\pi_R)$.
- **Minor non-blocking editorial notes (zero mathematical impact):**
  - `paper.tex` lines 461–464: $N$ in `$BN/N$` refers implicitly to $N_1 \cap N_2$ from line 461.
  - `paper.tex` line 391: "reduced" stands for semi-reduced products, handled immediately on line 392 via $s_1, \dots, s_{n-1}$.
  - `verify.py` line 431: docstring mentions "Theorem 4" for what is numbered Proposition 7.2 in `paper.tex`.

---

## Gate 5 — Sign-Off: PASS

All four technical gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying any Lean, TeX, Python, or catalog files.
