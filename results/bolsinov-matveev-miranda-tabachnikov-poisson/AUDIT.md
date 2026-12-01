# Independent Cross-Model Audit — ARXM-30141 (`BolsinovMatveevMirandaTabachnikovPoisson`)

- **Auditor:** Gemini 4 Neon (independent final re-audit following remediation of prior audit `61aa8413`)
- **Date:** 2026-12-01
- **Result directory:** `results/bolsinov-matveev-miranda-tabachnikov-poisson/`
- **Lean module:** `lean/Conjectures/BolsinovMatveevMirandaTabachnikovPoisson.lean` (namespace `BolsinovMatveevMirandaTabachnikovPoisson`)
- **Verdict:** **PASS (all 5 gates, zero blocking issues)**

## Remediation Verification (Prior Audit `61aa8413`)

All three blocking defects and minor cleanups from the prior audit are confirmed resolved:

1. **Citation article ID:** Updated from `20170424` to `20170430` in `lean/Conjectures/BolsinovMatveevMirandaTabachnikovPoisson.lean:7`, `results/bolsinov-matveev-miranda-tabachnikov-poisson/README.md:5`, and `results/bolsinov-matveev-miranda-tabachnikov-poisson/paper.tex:341` (`0` occurrences of `20170424` remain).
2. **`J_0` and determinant identity in `paper.tex:291-302`:** The incorrect "standard symplectic matrix" wording was replaced with the explicit block-diagonal skew matrix
   $J_0 = \mathrm{diag}\!\left(\begin{pmatrix}0&-1\\1&0\end{pmatrix},\begin{pmatrix}0&1\\-1&0\end{pmatrix}\right)$
   of determinant $1$, verifying $C = V_4 J_0 V_4^\top$ and $\det C = (\det V_4)^2 = \mathrm{disc}\,P_4 = 1957$, together with $V_4(x_1 I + x_2 T + x_3 T^2 + x_4 T^3) = \mathrm{diag}(y_1,\dots,y_4)V_4 \implies \prod_i y_i = N(x)$ and $\det A^{(4)} = N(x)^2$.
3. **Companion matrix convention in Theorem 3(b):** `paper.tex:101-118` and `README.md:19` now specify and display the column companion matrix $T$ of $P_4(t) = t^4 - 4t^2 - t + 1$ (last column $(-1, 1, 4, 0)^\top$, subdiagonal ones), matching $V_4 T = D V_4$.
4. **Cross-reference cleanup:** `README.md` uses `Theorem 1`/`2`/`3` matching `paper.tex`, `verify.py:771` references `Lemma 3.1`, and `paper.pdf` compiles with `0` TeX warnings.

## Gate-by-Gate Summary

1. **Gate 1 (Citation accuracy & problem fidelity): PASS**
   - Accurately cites Bolsinov, Matveev, Miranda, and Tabachnikov, *Open problems, questions and challenges in finite-dimensional integrable systems*, Phil. Trans. R. Soc. A 376 (2018), 20170430 (`arXiv:1804.03737`), Question 5.9, including the generic-corank integral count $r = \tfrac12(n + \mathrm{corank}\,A)$ and its consequence $2r \ge n$.

2. **Gate 2 (Post-fix Tincan Lean build, axioms, forbidden tokens): PASS**
   - **Tincan build:** `python tools/tincan_run.py --slot cpu --node mickeyd --timeout 1200 --wait 300 lake build Conjectures.BolsinovMatveevMirandaTabachnikovPoisson`
     - **Job ID:** `a9d39feca35973f20969fc6c` on `mickeyd` (host `mickey17`, `--slot cpu`, 18 threads, toolchain `leanprover/lean4:v4.33.1`).
     - **Result:** `ok=True`, `rc=0`, `8706/8706` jobs (`375s` module build, `917.97s` total), `0` errors, `0` warnings.
   - **Independent `#print axioms` check (all 32 public theorems):** `python tools/tincan_run.py --slot cpu --node mickeyd --timeout 1200 --wait 300 axioms Conjectures.BolsinovMatveevMirandaTabachnikovPoisson ...`
     - **Job ID:** `12a60080703cf7f8084a531a` on `mickeyd` (host `mickey17`, `--slot cpu`, 18 threads, toolchain `leanprover/lean4:v4.33.1`).
     - **Result:** `ok=True`, `rc=0`, `52.34s`. All 32 public theorems depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
   - **Forbidden tokens:** `0` hits across `BolsinovMatveevMirandaTabachnikovPoisson.lean`.

   **Verified public theorems (32/32):**
   - `[propext, Classical.choice, Quot.sound]` (31 theorems): `logBracket_eq_euler`, `logBracket_X_X`, `logBracket_zero_right`, `logBracket_one_right`, `logBracket_add_left`, `logBracket_add_right`, `logBracket_smul_right`, `logBracket_mul_right`, `logBracket_pow_right`, `logBracket_swap`, `logBracket_self`, `logBracket_monomial`, `bil_add_right`, `bil_swap`, `jacobi_monomial`, `logBracket_jacobi`, `coeff_X_mul_pderiv`, `degree_X_mul_pderiv_le`, `coeff_degree_add_logBracket`, `sum_subtype_lt`, `sum_sum_eq_sum_lt`, `minors_eq_zero`, `degree_minors_of_logBracket_eq_zero`, `le_of_minors`, `ray_coord_le`, `not_algebraicIndependent_of_logBracket_eq_zero`, `card_le_one_of_commuting_family`, `no_polynomial_integrable_system`, `isQIndep_skewOfUpper`, `exists_isSkew_isQIndep_real`, `question_5_9_negative`.
   - `[propext, Quot.sound]` (1 theorem): `skewOfUpper_isSkew`.

3. **Gate 3 (Mathematical fidelity & anti-tautology): PASS**
   - Standard definitions (`IsSkew`, `IsQIndep`, `logBracket`, `bil`, `IsCommutingFamily`, `skewOfUpper`) accurately formalize log-canonical quadratic Poisson brackets over `MvPolynomial σ k`.
   - Non-vacuity and full bracket axioms (`logBracket_X_X`, `logBracket_swap`, `logBracket_mul_right`, `logBracket_jacobi`) are proved, together with the existence of generic real skew matrices (`exists_isSkew_isQIndep_real`) and the negative answer for every $n \ge 3$ (`question_5_9_negative`).
   - All algebraic and Galois-descent proofs in `paper.tex` (Theorems 1–3) were checked and found mathematically sound following the `J_0` and companion-matrix corrections.

4. **Gate 4 (Artifacts & reproducible local checks): PASS**
   - `python tools/verify_result.py --lean Conjectures.BolsinovMatveevMirandaTabachnikovPoisson --dir results/bolsinov-matveev-miranda-tabachnikov-poisson --skip-lean` exited `0` (`ALL GOLD-STANDARD LOCAL GATES PASSED`):
     - Forbidden tokens: `0` hits.
     - Markdown & LaTeX style lint: clean.
     - `verify.py` (`python -O -W error`): `ALL CHECKS PASSED`.
     - `paper.pdf`: compiled with `0` TeX warnings (`90,735` bytes).

5. **Gate 5 (Prose alignment & honest scope): PASS**
   - `README.md`, `paper.tex`, `verify.py`, and the Lean module agree in statements, numbering, and scope.
   - **Formalized in Lean 4:** Lemma 2.1(i),(ii) (log-canonical bracket axioms), Theorem 1 over any characteristic-zero field and finite linearly ordered index set (algebraic independence and the $n \le 2r$ consequence of integrability), existence of generic real skew matrices for all $n$, and `question_5_9_negative` for all $n \ge 3$.
   - **Not formalized in Lean 4 (proved in `paper.tex`, checked in `verify.py`):** Theorem 2 (algebraic functions in dimension $3$), Theorem 3 (integer-coefficient brackets on $\mathbb{R}^3$ and $\mathbb{R}^4$ via Galois descent), Lemma 2.1(iii) (generic corank formula), and the Jacobian equivalence between functional and algebraic independence over characteristic-zero fields.
