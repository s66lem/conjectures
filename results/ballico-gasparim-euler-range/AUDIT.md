# Independent 5-Gate Gold-Standard Audit: `Conjectures.BallicoGasparimEulerRange`

- **Catalog / Problem:** `FORM-21832` — E. Ballico, E. Gasparim, and F. Rubilar, *25 open questions about vector bundles and their moduli*, Proyecciones **41** (2022), 405–437 (`arXiv:2106.06434`, §5, Question 19).
- **Lean Module:** `lean/Conjectures/BallicoGasparimEulerRange.lean`
- **SHA-256 (`.lean`):** `4AF52C847B7D624D8C789A39491536F96885F544D8622B459767BDE75759603B` *(re-verified unchanged)*
- **Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib
- **Result Directory:** `results/ballico-gasparim-euler-range/`
- **Audited Reference Source:** `scratch/pr30_sources/213_bgr_q19/SOLUTION.md`

---

## Overall Verdict (Final Sign-Off): **5/5 PASS**

| Gate | Description | Initial Audit | Final Verdict |
|---|---|---|---|
| **Gate 1** | Faithfulness & Scope | FAIL | **PASS** (Čech block-matrix theorem, proof, $E(j,p)$ definition, and all 23 explicit witnesses are present in `paper.tex` §7, matching `README.md`, `.lean`, `SOLUTION.md`, and `verify.py`) |
| **Gate 2** | Independent Tincan `tars` Build & Axiom Audit | PASS | **PASS** (`.lean` SHA-256 unchanged; `tars` build `aa8cdbbadccbe6b478df9645` and full 86/86 `#print axioms` `725968cb1e94e9fa79748465` remain valid) |
| **Gate 3** | Zero Forbidden Tokens & Naming | PASS | **PASS** (`0` hits; 98/98 ASCII identifiers; `verify_result.py` local gates pass) |
| **Gate 4** | Standalone Python Verifier | PASS | **PASS** (`verify.py` `-O -W error` exits `0`, `ALL CHECKS PASSED`) |
| **Gate 5** | Manuscript Gate (`paper.tex` / `paper.pdf`) | FAIL | **PASS** (`paper.tex` line 367 corrected to `$\dim H_-=7$`; `paper.pdf` compiled with 0 TeX warnings) |

---

## Gate 1: Faithfulness & Scope — **PASS**

### 1.1 Mathematical Faithfulness of Lean Formalization (`PASS`)
Checked line-by-line against `scratch/pr30_sources/213_bgr_q19/SOLUTION.md`:
- **Line-bundle invariants & Lemma 4.2:** `fw`, `hl`, `g`, `Hs`, `wMin`, and their identities (`fw_closed`, `fw_add_k`, `fw_convex`, `hl_rec`, `hl_eq_fw`, `hl_neg`, `hl_closed`, `g_step`, `g_bridge`, `Hs_closed`) match Lemma 4.2 and BGK (2009) exactly.
- **Balancing-sequence model (Def. 5.1 & Thm. 1 formulas):** `IsAdmissible`, `seqWidth`, `seqHeight`, `Bal`, `bal_iff_seq`, `R`, `Rall`, `mem_R_iff_bal` faithfully capture Definition 5.1 and Theorem 1's combinatorial formulas.
- **Positive tails (Lemma 6.1):** `tailLow`, `tail_nec`, `tail_suff` match Lemma 6.1 verbatim.
- **Exact $\mathcal{R}(k, j)$ (Theorem 2):** proved in both existential (`mem_R_iff_core`, `mem_R_iff`) and envelope (`mem_R_iff_envelope`) forms, plus BGK sharp bounds (`bgk_bounds`), slice convexity (`mem_R_between`), and `R_zero`.
- **Negative resolution of Question 19 for all $k \ge 1, j \ge k+2$ (Theorem 3(1)):** `rectangle_subset_iff` proves full BGK rectangle containment holds iff $j \le k+1$; `question19_negative`, `corner_top_not_mem`, and `corner_left_not_mem` prove both opposite corners $(f_k(j), j-1)$ and $(w_{\min}(k), h_k(\mathcal{O}(-j)))$ are missing for all $j \ge k+2$.
- **Unfixed splitting type $j$ and exact $\mathcal{R}_{\mathrm{all}}(k)$ (Theorem 3(3)):** `mem_Rall_zero`, `mem_Rall_pos`, `unfixed_corner_not_mem`, and `unfixed_corner_admissible` prove $(f_k(k+2), k+1)$ is BGK-admissible at $j = k+2$ yet lies outside $\mathcal{R}_{\mathrm{all}}(k)$ for all $k \ge 1$.
- **Refutation of Ballico–Gasparim (2003) & explicit sets (Theorem 3(2)):**
  - `bg2003_thm02_false` refutes Thm. 0.2 on $Z_1$ for all $j \ge 3$.
  - `bg2003_prop04_false` and `bg2003_prop04_witness` (plus general `max_height_widths` and `exists_nonsplit_max_height`) refute Prop. 0.4 (iii) $\Rightarrow$ (i) on $Z_1$ for all $j \ge 2$.
  - `R_one_three` (8 pairs), `R_two_four` (6 pairs), and `R_three_six` (9 pairs) match `SOLUTION.md` and `verify.py` exactly.
- **Zero $\chi$-gaps & exact instanton charge spectrum (Theorem 4):** `common_width`, `chi_complete` (settling Ballico 2025 `arXiv:2503.16657`), `chi_max_mul`, `instanton_spectrum` ($\{0, k-1, k\} \cup [2k-1, \infty)$ for $k \ge 2$), and `instanton_gaps` ($[1, k-2] \cup [k+1, 2k-2]$) all match `SOLUTION.md` exactly.

### 1.2 Scope Table Completeness (`PASS`)
- Public declarations in `lean/Conjectures/BallicoGasparimEulerRange.lean`: **98** total (**86** public `theorem`s, **11** `def`s: `fw`, `hl`, `g`, `Hs`, `wMin`, `IsAdmissible`, `seqWidth`, `seqHeight`, `R`, `Rall`, `tailLow`; **1** `inductive`: `Bal`).
- Private helper theorems in `.lean`: **5** (`fw_diff_mono`, `fw_convex_aux`, `hl_sum_eq`, `bal_congr`, `tailLow_overlap`).
- `results/ballico-gasparim-euler-range/README.md` Scope table entries: **98** unique (**0 missing**, **0 extra**, **0 duplicates**).

### 1.3 Documentation Hygiene (`PASS`)
In `results/ballico-gasparim-euler-range/README.md`:
- Hardcoded row numbers: **0 hits**.
- Forbidden LaTeX operator-name macro: **0 hits**.
- Local file URI links: **0 hits**.

### 1.4 Honest Scope Separation (`PASS` — Remediated)
- `paper.tex` now includes `\section{\v{C}ech block-matrix formula and explicit witnesses}` (lines 317–388), defining $E(j,p)$ and $M_p$, stating and proving Theorem `\ref{thm:cech}`, computing $(w_1, h_1) = (2, 3)$ for $E(3, zu^2)$, and listing all 23 explicit polynomial witnesses covering $\mathcal{R}(1,3)$ (8 pairs), $\mathcal{R}(2,4)$ (6 pairs), and $\mathcal{R}(3,6)$ (9 pairs), independently cross-checked against `verify.py` (`cech_wh`) and `SOLUTION.md` §8 with 0 mismatches.
- The "Proved in `paper.tex` only" claims in `README.md` (line 51), `BallicoGasparimEulerRange.lean` (lines 23–25), and `paper.tex` (lines 397–398) are now accurate.

---

## Gate 2: Independent Tincan `tars` Build & Axiom Audit — **PASS**

### 2.1 File Integrity Re-Check
- Re-verified `Get-FileHash -Algorithm SHA256 lean\Conjectures\BallicoGasparimEulerRange.lean`:
  `4AF52C847B7D624D8C789A39491536F96885F544D8622B459767BDE75759603B` (identical to the audited build; no re-run required).

### 2.2 Remote Build on `tars`
- **Command:** `python tools/tincan_run.py --node tars -- lake build Conjectures.BallicoGasparimEulerRange`
- **Job ID:** `aa8cdbbadccbe6b478df9645`
- **Node / Slot / Threads:** `tars` / `cpu` / `18`
- **Toolchain:** `leanprover/lean4:v4.33.1`
- **Exit Code:** `0` (`ok=True`, `rc=0`, `elapsed_s=182.27`, `cache_hit=True`)
- **Diagnostics:** **0 errors, 0 warnings, 0 info** (`Build completed successfully (8706 jobs).`)

### 2.3 Full `#print axioms` Audit on `tars`
- **Command:** `python tools/tincan_run.py --node tars --wait 300 axioms Conjectures.BallicoGasparimEulerRange <all 86 public theorems>`
- **Job ID:** `725968cb1e94e9fa79748465`
- **Node / Slot / Threads:** `tars` / `cpu` / `18`
- **Exit Code:** `0` (`ok=True`, `rc=0`, `elapsed_s=36.16`)
- **Coverage:** **86 / 86** unique public theorems checked.
- **Axiom Union:** `[propext, Classical.choice, Quot.sound]` — strictly a subset of the allowed standard axioms, **0 non-standard axioms**, **0 warnings/errors**.

---

## Gate 3: Zero Forbidden Tokens & Naming — **PASS**

- **Re-checked automated local gate:** `python tools/verify_result.py --lean Conjectures.BallicoGasparimEulerRange --dir results/ballico-gasparim-euler-range --skip-lean` exited `0`:
  ```text
  [PASS] Forbidden tokens: 0 hits in BallicoGasparimEulerRange.lean
  [PASS] Markdown & LaTeX style lint clean in ballico-gasparim-euler-range
  [PASS] verify.py (-O -W error): ALL CHECKS PASSED
  [PASS] paper.pdf compiled with 0 TeX warnings (113,835 bytes)
  === ALL GOLD-STANDARD LOCAL GATES PASSED ===
  ```
- **Independent full-file scan (including comments):** **0 hits** across all 11 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`).
- **Naming:** All **98** public declarations (including all **86** public theorems) match ASCII non-dotted `[A-Za-z0-9_]+`.

---

## Gate 4: Verifier Gate — **PASS**

- **Command:** `python -O -W error results/ballico-gasparim-euler-range/verify.py` (re-executed via `verify_result.py`)
- **Exit Code:** `0`
- **Imports (AST-verified):** `fractions`, `functools`, `random` (Python standard library only).
- **`assert` statements (AST-verified):** **0** (all checks use `check()` raising `RuntimeError`).
- **Output:** All 7 suites passed and printed `ALL CHECKS PASSED`.

---

## Gate 5: Manuscript Gate (`paper.tex` / `paper.pdf`) — **PASS**

### 5.1 Metadata, Cross-References & Compilation (`PASS`)
- `\author{Salem Levinstein}`: present (`paper.tex`, line 25).
- `\thanks`: **0 hits**.
- Cross-references: all `\ref{...}` labels resolve (`0` missing refs), including `\ref{thm:cech}`.
- `paper.pdf`: exists (`113,834` bytes, **7 valid pages**), compiled with **0 TeX warnings** (`verify_result.py --skip-lean` exits `0` with `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`).
- **Prior blocking defects resolved:**
  - The Čech block-matrix spaces ($V_-, V_+^{<n_1}, H_+, H_-$), maps ($A_p, B_p, C_p, M_p$), Theorem `\ref{thm:cech}`, and its proof (lines 320–364) are mathematically sound and match `SOLUTION.md` §8 and `verify.py`.
  - All 23 explicit polynomial witnesses for $\mathcal{R}(1,3)$ (8), $\mathcal{R}(2,4)$ (6), and $\mathcal{R}(3,6)$ (9) on lines 376–388 were independently verified via `verify.cech_wh` with 100% exact agreement (and realizable/forbidden counts 8/4, 6/4, 9/9 are exact).
  - The $E(3, zu^2)$ rank calculation ($C_p = 0 \implies h_1 = 3$; image of $V_-$ under $z^{-2} u^2$ in $H_- \oplus H_+$ is $\mathrm{span}\{z^{-2}u^{-1}, z^{-2}, z^{-1}, z^{-1}u\}$ of dimension $4 \implies \mathrm{rank}(M_p) = 4 \implies w_1 = 6 + 0 - 4 = 2$) is exact, and $(3,-3)\to(3,-2)\to(1,1)$ was verified to be the unique $1$-admissible balancing sequence from $(3,-3)$ with $(w_1, h_1) = (2, 3)$.
  - **Line 367 arithmetic fix verified (`PASS`):** `results/ballico-gasparim-euler-range/paper.tex` line 367 now reads `$\dim H_-=7$` at $k=1, j=3$ (matching $\dim H_- = 4 + 3 = 7$).

### 5.2 Non-Blocking Editorial Remarks
- **Forward reference for $E(3, zu^2)$:** Theorem `\ref{thm:bg}` (line 108) mentions $E(3, zu^2)$ before $E(j, p)$ is defined in Section 7 (line 320); adding a short pointer `(defined in Section~7)` or mentioning Theorem `\ref{thm:cech}` in the proof of Theorem `\ref{thm:bg}` (lines 288–297) would improve readability.
- **Counter collision in optional theorem titles:** `\ref{thm:bal}` prints as `Theorem 7 (Theorem 1)` and `\ref{lem:tail}` as `Lemma 9 (Lemma 6.1)` due to the shared counter with the introductory theorems.

---

## Final Sign-Off

All 5 gold-standard gates **PASS** (`5/5 PASS`). No further remediation is required before merge.
