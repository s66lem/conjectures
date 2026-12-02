# Independent Cross-Provider 5-Gate Audit — `VolumeSamplingRayleigh` (`FORM-21771`)

- **Auditor:** Gemini (independent cross-provider review sub-agent)
- **Date:** 2026-12-02
- **Result directory:** `results/volume-sampling-rayleigh/`
- **Lean module:** `lean/Conjectures/VolumeSamplingRayleigh.lean` (namespace `VolumeSamplingRayleigh`)
- **Lean file SHA-256:** `5eda081c1ad707812395fae206b205691111a90fd02f6708908059823d0e7d96` (`67,072` bytes, `1,200` lines)
- **Public declarations:** `64` total (`50` theorems, `14` defs, `0` private)
- **Overall Verdict:** **PASS (all 5 gates passed; 0 blocking issues)**

---

## Gate-by-Gate Summary

| Gate | Description | Verdict | Key Evidence |
|---|---|---|---|
| **Gate 1** | Faithfulness & Scope | **PASS** | `64/64` exact Scope match (`50` theorems, `14` defs; `0` missing/extra/duplicates); faithful definitions & theorems; honest paper-only separation; proper prior-work credit |
| **Gate 2** | Independent Tincan Build & Axiom Audit | **PASS** | `lake build` job `24918fe11f13c56e56c4d8de` (`mickeyd`, rc `0`, `0` errors/warnings/info); `axioms` job `302ad8ac97d5c4df1cb14915` (`ash`, rc `0`, `50/50` theorems strictly `[propext, Classical.choice, Quot.sound]`) |
| **Gate 3** | Forbidden Tokens & Naming | **PASS** | `0` hits across all 14 forbidden tokens (full 1,200-line scan incl. comments); `64/64` ASCII non-dotted public names; `verify_result.py --skip-lean` PASS |
| **Gate 4** | Standalone Verifier | **PASS** | `python -O -W error results/volume-sampling-rayleigh/verify.py` exited `0` (`ALL CHECKS PASSED`); stdlib-only imports (`fractions`, `itertools`, `math`, `random`, `sys`); `0` `assert` statements |
| **Gate 5** | Manuscript (`paper.tex` / `paper.pdf`) | **PASS** | `\author{Salem Levinstein}`, `0` `\thanks`, no overclaims; `paper.pdf` valid `%PDF-1.5` (`5` pages, `112,760` bytes), `0` TeX warnings |

---

## Detailed Audit Findings

### Gate 1 — Faithfulness & Scope: **PASS**

- **Definitions (`14/14` faithful to Problem 4.7, `SOLUTION.md`, `README.md`, `paper.tex`):**
  - `elemSym`, `harmonicTop`, `nystromError`, `dppExpect`, `yk`, `minError`, `xk`, `pairWeight`, `stiefel`, `invFrobSq`, `minInvFrob`, `stiefelConst`, `octQ`, `frame`.
  - `nystromError` matches $E_K(I) = \mathrm{Tr}(K - K_{:,I} K_{I,I}^{-1} K_{I,:})$; `yk` is the $k$-DPP expectation at $K = \mathrm{diag}(\lambda)$; `xk` is the supremum over $O(n)$ of `minError`; `stiefel` defines $V_{n,k} = \{U \in \mathbb{R}^{n\times k} : U^\top U = I_k\}$; `minInvFrob` excludes singular submatrices via `det ≠ 0` over strictly increasing `f : Fin k → Fin n` (matching $+\infty$ on singular submatrices).
- **Theorems (`50/50` verified against `SOLUTION.md`, `README.md`, and `paper.tex`):**
  - **Volume-sampling identity (`yk_eq`):** proves $y_k(\lambda) = (k+1)e_{k+1}(\lambda)/e_k(\lambda)$ for nonzero $\lambda$ via `sum_erase_eq_sum_sdiff`, `sum_prod_mul_sum_sdiff`, `nystromError_diagonal`, `det_submatrix_diagonal`.
  - **Lemma 2 (`lemma2`, `lemma2_mul_of_antitone`, `lemma2_step`):** proves $\frac{n}{n-k}\frac{e_{k+1}(\lambda)}{e_k(\lambda)} \le H_{k+1}(\lambda_0, \dots, \lambda_k) + \sum_{j=k+1}^{n-1}\lambda_j$ unconditionally for all $n > k \ge 1$ and positive antitone $\lambda$ (0-indexed, matching 1-indexed $H_{k+1}(\lambda_1,\dots,\lambda_{k+1}) + \sum_{j=k+2}^n \lambda_j$).
  - **Lemma 1(2) core (`inv_apply_self_ge`, `sum_inv_diag_le_trace_inv`):** proves $(A^{-1})_{aa} \ge A_{aa}^{-1}$ and $\sum_a A_{aa}^{-1} \le \mathrm{Tr}(A^{-1})$ for positive definite $A$.
  - **$k = 1$ case (`elemSym_one`, `two_mul_elemSym_two`, `yk_one_eq`, `nystromError_singleton`, `sum_diag_mul_nystromError_singleton`, `minError_conj_one_le`, `xk_one_le_yk_one`, `xk_one_eq_yk_one_of_witness`):** proves $x_1(\lambda) \le y_1(\lambda)$ unconditionally for $n > 0$ and $\lambda > 0$, and $x_1(\lambda) = y_1(\lambda)$ conditionally given an explicit Schur–Horn witness $V \in O(n)$ with zero diagonal on $V^\top \mathrm{diag}(\mu) V$.
  - **Theorem 3(a) core (`johnson_two_rayleigh`, `rayleigh_two_real`, `bessel_two`, `sum_pairWeight`, `sum_sum_pairWeight_sq`):** proves the ordered-pair Johnson-graph quadratic-form bound $\sum_i (\sum_j w_{ij})^2 - \sum_{i,j} w_{ij}^2 \le (\frac{4}{3} m - 2)\bigl(\frac{1}{2}\sum_{i,j} w_{ij}^2\bigr)$ under the $GL_2$-normalized hypotheses $\sum x_i y_i = 0$ and quartic isotropy $\sum \|u_i\|^2 u_i u_i^\top = c I_2$.
  - **Theorem 4(2) arithmetic (`spiked_ratio_bound`):** proves the 3-step ratio chain $\le \frac{2}{3} + \frac{1}{3(k+1)} + \frac{\min(k,n-k)}{3(k+1)(n-k)} \le \frac{2}{3} + \frac{2}{3(k+1)} \le \frac{8}{9}$ for $2 \le k \le n - 2$ given the Theorem 3(b) bound on $G$.
  - **Theorem 4(4) unconditional (`stiefelConst_four_two`, `spiked_ratio_four_two`):** proves $F(4,2) = 3 + \sqrt{5}$ unconditionally (upper bound via `octahedron_core`, `octahedron_upper`, `minInvFrob_le_of_mem_stiefel_four_two`; lower bound via `frame`, `frame_mem`, `le_invFrobSq_frame`) and deduces the spiked ratio $(3 + \sqrt{5})/6$.
- **Paper-only separation & prior-work attribution:**
  - The Lean header, `README.md`, and `paper.tex` Section 6 consistently and transparently mark as paper-only: the Schur–Horn theorem, Lemma 1(1) and the Cauchy–Binet step for general $k$, the block construction of Theorem 1, the $GL_2$ normalization, ordered-pair-to-$A_{J(m,2)}$ identification, $J(n-k+2,2)$ subgraph averaging, Jacobi duality, compactness/attainment, and the spiked-limit and balanced-simplex analyses of Theorem 4(1),(3).
  - Prior work is properly credited in both `README.md` and `paper.tex`: Amsel et al. (`arXiv:2602.05394`) for $k = n - 1$, F. Zampaglione (`doi:10.5281/zenodo.24409674`, Note 3) for $k = 1$, Guruswami–Sinop (SODA 2012) for $y_k = (k+1)e_{k+1}/e_k$, and Deshpande–Rademacher (FOCS 2010) / Avron–Boutsidis (SIMAX 2013) for $k(n-k+1)$.
- **Scope table & Markdown hygiene (`README.md`):**
  - Exact `64/64` bijection between `README.md` Scope table and all public declarations in `VolumeSamplingRayleigh.lean` (`50` theorems, `14` defs; `0` missing, `0` extra, `0` duplicates; exact declaration order match).
  - `0` hardcoded row numbers, `0` `operatorname` LaTeX macros, `0` `file:///` links.

---

### Gate 2 — Independent Tincan Build & Axiom Audit: **PASS**

All Lean verification was executed remotely on Tincan CPU nodes (zero local `lean`/`lake` invocations):

1. **Build (`lake build Conjectures.VolumeSamplingRayleigh`):**
   - Command: `python tools/tincan_run.py --wait 1800 lake build Conjectures.VolumeSamplingRayleigh`
   - Tincan job ID: `24918fe11f13c56e56c4d8de`
   - Node: `mickeyd` (hostname `mickey17`, CPU slot, `18` threads, `cache_hit=true`, `elapsed_s=1186.39`)
   - Toolchain: `leanprover/lean4:v4.33.1`
   - Result: exit code `0`, `Built Conjectures.VolumeSamplingRayleigh (575s)`, `Build completed successfully (8706 jobs)`, `0` errors / `0` warnings / `0` info.
2. **Axiom audit (all `50/50` public theorems):**
   - Command: `python tools/tincan_run.py --wait 1800 axioms Conjectures.VolumeSamplingRayleigh <all 50 qualified theorems>`
   - Tincan job ID: `302ad8ac97d5c4df1cb14915`
   - Node: `ash` (CPU slot, `18` threads, `cache_hit=true`, `elapsed_s=678.88`)
   - Toolchain: `leanprover/lean4:v4.33.1`
   - Result: exit code `0`. Every one of the `50` public theorems reports strictly `[propext, Classical.choice, Quot.sound]`; `0` occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.

---

### Gate 3 — Forbidden Tokens & Naming: **PASS**

- Independent scan of all `1,200` lines of `lean/Conjectures/VolumeSamplingRayleigh.lean` (including comments and docstrings) for all 14 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`, `macro`, `syntax`, `elab`): **`0` hits**.
- Naming check on all `64` public declarations: **`64/64` ASCII and non-dotted** (`0` violations).
- Local gate script `python tools/verify_result.py --lean Conjectures.VolumeSamplingRayleigh --dir results/volume-sampling-rayleigh --skip-lean`: **PASS** (`ALL GOLD-STANDARD LOCAL GATES PASSED`), re-verified after writing this report.

---

### Gate 4 — Standalone Verifier (`verify.py`): **PASS**

- Command: `python -O -W error results/volume-sampling-rayleigh/verify.py`
- Result: exit code `0`, output `ALL CHECKS PASSED`.
- AST inspection of `results/volume-sampling-rayleigh/verify.py` (`655` lines):
  - Imports: `fractions`, `itertools`, `math`, `random`, `sys` (100% Python standard library).
  - `assert` statements: `0` (all checks use `check(cond, msg)` raising `RuntimeError`).

---

### Gate 5 — Manuscript (`paper.tex` & `paper.pdf`): **PASS**

- Inspected `results/volume-sampling-rayleigh/paper.tex` (`321` lines, `17,888` bytes) via Python:
  - Author metadata: `\author{Salem Levinstein}` present; `0` `\thanks` commands; `0` `operatorname` macros.
  - Mathematical claims and formalization scope in the abstract and Section 6 accurately match `VolumeSamplingRayleigh.lean`, `README.md`, and `SOLUTION.md` with no overclaims.
- `results/volume-sampling-rayleigh/paper.pdf`: valid `%PDF-1.5`, `5` pages, `112,760` bytes; compiled via `tectonic` (through `verify_result.py`) with `0` TeX warnings.

---

## Non-Blocking Notes

- None. All 5 gates pass cleanly with no blocking or minor defects.
