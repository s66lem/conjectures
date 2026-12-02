# Independent 5-Gate Gold-Standard Audit: Making Graphs Distance-Balanced (`Conjectures.CabelloDistanceBalanced`)

- **Problem:** Sergio Cabello, *Making Graphs Distance-Balanced*, Dagstuhl Seminar Proceedings 09511 (2010), p. 6 (`FORM-20504`); S. Cabello and P. Lukšič, *The complexity of obtaining a distance-balanced graph*, *Electron. J. Combin.* 18(1) (2011), #P49
- **Lean module:** [`lean/Conjectures/CabelloDistanceBalanced.lean`](../../lean/Conjectures/CabelloDistanceBalanced.lean)
- **Lean SHA-256:** `EC321DC68F75A5C9A20766CF9F056D173542F19FBF4185CDB698F9DFA3B8E185` (1,877 lines, 85,034 bytes)
- **Result directory:** `results/cabello-distance-balanced/` (`README.md`, `verify.py`, `paper.tex`, `paper.pdf`)
- **Overall Verdict:** **PASS (5 / 5 Gates Passed; 2 minor non-blocking `README.md` polish items noted)**

---

## Summary Table

| Gate | Requirement | Verdict | Key Evidence |
|---|---|---|---|
| **Gate 1** | Faithfulness, Scope & Doc hygiene | **PASS** | Faithful formalization of definitions, Lemma 2.1, Theorem 2 FPT candidate family ($\le(2k^2+1)^k$), and Theorem 1 (`AddFrame`) & Theorem 3 (`DelFrame`) reduction equivalences; honest scope separation; 124/124 Scope match (0 missing, 0 extra, 0 duplicates); 0 row numbers, 0 forbidden Markdown macros checked by linter, 0 `file:///` links *(2 minor non-blocking `README.md` notes below)* |
| **Gate 2** | Independent Tincan `samantha` Build & Axiom Audit | **PASS** | `samantha` build job `6a2f8187fc2cf638c30bfefa` (`rc=0`, `10.99s`, 8,706 jobs, 0 diagnostics); `samantha` full elaboration + `#print axioms` job `03a532f753384b6fffb6a283` (`rc=0`, `43.83s`, 89/89 public theorems strictly $\subseteq\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$); corroborated on `tars` job `70788c7b07f6a892458403a6` (`rc=0`, `31.95s`) |
| **Gate 3** | Zero Forbidden Tokens & Naming | **PASS** | `verify_result.py --skip-lean` printed `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`; 0 forbidden tokens even in comments; all 124 public declarations (89 public theorems) ASCII non-dotted |
| **Gate 4** | Exact Python Verifier | **PASS** | `python -O -W error verify.py` exited `0`, printed `ALL CHECKS PASSED`; stdlib-only (`collections`, `itertools`, `random`); 0 `assert` statements |
| **Gate 5** | Manuscript & PDF Audit | **PASS** | `\author{Salem Levinstein}`, 0 `\thanks`, no overclaims, arithmetic bounds in Lemmas 10, 11, 13 independently checked; `paper.pdf` valid 7-page PDF (108,793 bytes, 0 TeX warnings) |

---

## Gate 1: Faithfulness & Scope — **PASS**

### 1.1 Mathematical Faithfulness to Cabello (`FORM-20504`) and Original Source
Compared against `scratch/pr30_sources/215_cabello_db/SOLUTION.md`, `paper.tex`, and `verify.py`:
- **Core definitions:** `transmission`, `IsDistanceBalanced` (requiring `G.Connected` and constant `transmission`), `layer`, `IsStronglyDistanceBalanced` (requiring `G.Connected` and vertex-independent `layer`), and the five decision problems `DBEA`, `StrongDBEA`, `DBED`, `StrongDBED`, and `HasDominatingSetOfSize` (`IsDominatingSet`) match Cabello (Dagstuhl 09511, p. 6) and Cabello–Lukšič (2011) faithfully.
- **Structural characterizations:**
  - `transmission_add_degree`: $\sigma_G(v) + \deg_G(v) = 2(N - 1) + \mathrm{excess}_G(v)$ for connected graphs.
  - `isDistanceBalanced_of_strong`, `regular_of_strong`, `strongDBEA_imp_DBEA`, `strongDBED_imp_DBED`.
  - Cabello–Lukšič Lemma 2.1: `diam_two_isDistanceBalanced_iff`, `diam_two_isStronglyDistanceBalanced_iff`, `diam_two_isDistanceBalanced_iff_strong` (on connected diameter-$\le 2$ graphs, distance-balanced $\iff$ strongly distance-balanced $\iff$ regular).
  - Common-neighbour survival under edge deletion: `exists_common_avoiding`.
- **Theorem 2 (FPT bounded search space for Strong-DBEA & Strong-DBED):**
  - Degree locking for $|V| > 2k$: `add_degree_lock`, `del_degree_lock`, `add_sum_deficit`, `del_sum_surplus`, `not_strongDBEA_of_regular`.
  - Exact reduction to explicit finite candidate families (`addCandidates`, `delCandidates`): `strongDBEA_iff_candidates`, `strongDBED_iff_candidates` (handling both $|V| \le 2k$ and $|V| > 2k$, including edge case $k = 0$).
  - Search-space cardinality bound $\le (2k^2 + 1)^k$: `card_addCandidates_le`, `card_delCandidates_le`.
- **Theorem 1 (DBEA W[2]-hardness / ETH reduction correctness on regular diameter-3 graphs):**
  - `AddFrame` captures all 15 structural hypotheses of $H(G_0, k)$ (`regular`, `connected`, `dist_le_three`, exact distance-3 pairs `FarRel`, hub adjacency to auxiliary vertices, co-matching `sel_shd`, domination incidences `sel_elt`, `sel_act`, `shd_act`, `slots : m + 4 * k < n`, `aux_large : 4 * k < Fintype.card X`).
  - `addFrame_complete`, `addFrame_sound`, and `dbea_reduction_correct : HasDominatingSetOfSize G0 k ↔ DBEA H (2 * k)` formalize the exact reduction equivalence.
  - `addFrame_not_strong` and `addFrame_not_strongDBEA` confirm the same $D$-regular graph is a NO-instance of Strong-DBEA$(H, 2k)$ for $k > 0$.
- **Theorem 3 (DBED & Strong-DBED NP-completeness reduction correctness on diameter-2 graphs):**
  - `DelFrame` captures all 13 structural hypotheses of $H_{\rm del}(G, k)$ (`adj_iv`, `z_adj`, `w_adj`, `not_zw`, exact degrees, `mid`, $\ge n+1$ common neighbours `common` and `common_w`, `k_le`, `aux_large`).
  - `delFrame_complete`, `delFrame_sound`, and `dbed_reduction_correct` formalize `HasDominatingSetOfSize G k ↔ StrongDBED H n ↔ DBED H n`.
  - Non-vacuity of both `AddFrame` and `DelFrame` is verified computationally on concrete instances in `verify.py` (all 15 `AddFrame` fields on 4 instances; all 13 `DelFrame` fields on 5 instances) and proved in general in `paper.tex` Lemmas 10, 11, and 13.

### 1.2 Honest Scope Separation, Scope Table Match, and Doc Hygiene
- **Honest scope separation:** Both `README.md` (line 61) and `paper.tex` (Section 6, lines 386–389) explicitly state that the padding/construction existence proofs (Lemmas 7, 8, 10, 11, and 13 in `paper.pdf`), the running-time bounds, and the complexity-class transfers (W[2]-hardness, ETH lower bound, NP-hardness) are proved in `paper.tex` and checked on instances in `verify.py`, and are not Lean theorems.
- **100% Scope table match:**
  - Public declarations in `CabelloDistanceBalanced.lean`: **124** (`89` `theorem`, `31` `def`, `2` `abbrev`, `2` `structure`; `0` `private` declarations).
  - Entries in `README.md` Scope table: **124** (`0` missing, `0` extra, `0` duplicates).
- **Doc lint:** Zero hardcoded row numbers (`Row 215` / `215` / `FORM-20504` absent from `README.md`), zero operatorname LaTeX macros in `.md`, zero `file:///` links inside repo docs.
- **Two minor non-blocking `README.md` polish items (reported for follow-up cleanup):**
  1. `results/cabello-distance-balanced/README.md` line 30 uses the custom `paper.tex` macro `\exc(v)` in `$\deg_H(v)=D+\exc(v)+\deg_F(v)$`, which is undefined in GitHub Markdown / MathJax (replace with `\mathrm{excess}(v)` or `\mathrm{ex}(v)`, matching line 43).
  2. `results/cabello-distance-balanced/README.md` lines 51, 54, 57, 59, and 61 (and comments in `CabelloDistanceBalanced.lean` lines 28, 836, 988, 1531) cite the lemma numbers from `SOLUTION.md` (`Lemmas 1–2`, `Lemmas 3, 4, 6`, `Lemma 4`, `Lemma 5`, `Lemma 6`, `Lemma 7`), whereas `paper.tex`/`paper.pdf` uses a shared theorem/lemma counter (`\newtheorem{lemma}[theorem]{Lemma}`) plus three preliminary lemmas, making those **Lemmas 7–8**, **Lemmas 10, 11, 13**, **Lemma 11**, **Lemma 12**, **Lemma 13**, and **Lemma 14** in `paper.pdf`.

---

## Gate 2: Independent Tincan `samantha` Build & Axiom Audit — **PASS**

All Lean builds and axiom checks were run remotely via `tools/tincan_run.py` (Lean toolchain `leanprover/lean4:v4.33.1`); no local Windows `lean`/`lake` was invoked.

1. **Module Build on `samantha`:**
   - **Command:** `python tools/tincan_run.py --node samantha --wait 60 lean Conjectures.CabelloDistanceBalanced`
   - **Tincan Job ID:** `6a2f8187fc2cf638c30bfefa`
   - **Result:** `ok=True`, `rc=0`, `elapsed_s=10.99`, `cache_hit=True`, `threads=16`, `Build completed successfully (8706 jobs).`
   - **Diagnostics:** 0 errors, 0 warnings, 0 info messages.
   - **Verified `.lean` SHA-256:** `EC321DC68F75A5C9A20766CF9F056D173542F19FBF4185CDB698F9DFA3B8E185`.

2. **Full Fresh Elaboration & `#print axioms` Audit on `samantha` (All 89 Public Theorems):**
   - **Command:** `python tools/tincan_run.py --node samantha --wait 60 axioms Conjectures.CabelloDistanceBalanced <all 89 CabelloDistanceBalanced.* public theorems>`
   - **Tincan Job ID:** `03a532f753384b6fffb6a283`
   - **Execution:** Re-elaborated the entire source file from scratch via `lake env lean -j 16 Conjectures/_AxiomCheck.lean` (`ok=True`, `rc=0`, `elapsed_s=43.83`, `cache_hit=True`, 0 errors / 0 warnings / 0 info outside `#print axioms`).
   - **Independent corroboration on `tars`:** Job `70788c7b07f6a892458403a6` (`ok=True`, `rc=0`, `elapsed_s=31.95`, `threads=18`) produced identical clean `#print axioms` output across all 89 public theorems.
   - **Axiom Breakdown across all 89 public theorems (0 missing, 0 extra):**
     - `[propext, Classical.choice, Quot.sound]`: **66** theorems (including `transmission_add_degree`, `diam_two_isDistanceBalanced_iff`, `diam_two_isStronglyDistanceBalanced_iff`, `diam_two_isDistanceBalanced_iff_strong`, `add_degree_lock`, `del_degree_lock`, `strongDBEA_iff_candidates`, `strongDBED_iff_candidates`, `card_addCandidates_le`, `card_delCandidates_le`, `addFrame_sound`, `addFrame_complete`, `dbea_reduction_correct`, `addFrame_not_strongDBEA`, `delFrame_sound`, `delFrame_complete`, `dbed_reduction_correct`)
     - `[propext]`: **12** theorems
     - `[propext, Quot.sound]`: **7** theorems
     - `[]` (no axioms): **4** theorems (`connected_of_close`, `vertex_cases`, `farSol_symm`, `dvertex_cases`)
   - **Union of all axioms used:** `{propext, Classical.choice, Quot.sound}` — strictly within Lean's three standard foundational axioms (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).

---

## Gate 3: Zero Forbidden Tokens & Naming — **PASS**

- **Local verifier:** `python tools/verify_result.py --lean Conjectures.CabelloDistanceBalanced --dir results/cabello-distance-balanced --skip-lean` exited `0` with:
  - `[PASS] Forbidden tokens: 0 hits in CabelloDistanceBalanced.lean`
  - `[PASS] Markdown & LaTeX style lint clean in cabello-distance-balanced`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (108,793 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **Independent full-file scan (including comments):** Confirmed **0 hits** across all 11 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`).
- **Naming:** All 124 public declarations (and all 89 public theorem names) are pure ASCII and non-dotted.

---

## Gate 4: Exact Python Verifier — **PASS**

- **Command:** `python -O -W error results/cabello-distance-balanced/verify.py`
- **Result:** Exit code `0`, printed `ALL CHECKS PASSED`:
  - `[Lemma 2.1]`: 400 random connected graphs (302 of diameter $\le 2$) plus $K_5, C_4, C_5$.
  - `[Theorem 1]`: 4 Dominating Set instances (`K2_u_K1`, `P4`, `C5`, `P4_alt`), verifying all 15 `AddFrame` fields, exact $D$-regularity, exact diameter 3, exact distance-3 pairs, solution balance, rejection of mismatched and non-dominating sets, and `Strong-DBEA = NO`.
  - `[Theorem 2]`: 240 `(graph, k)` pairs cross-checked against brute force (`YES_add=87`, `YES_del=77`) and 480 Lean candidate families (`addCandidates` / `delCandidates`) verified against brute force and the $(2k^2+1)^k$ bound.
  - `[Theorem 3]`: 5 cubic Dominating Set instances (`K3,3`, `Prism`, `Cube Q3 k=2`, `Cube Q3 k=3`, `Petersen`), verifying all 13 `DelFrame` fields, exact diameter 2, common-neighbour redundancy $\ge n+1$, exact $D$-regular DDR output after deleting $n$ edges, and rejection of non-dominating sets.
- **Static AST audit:**
  - Imports are strictly Python stdlib: `collections`, `itertools`, `random`.
  - **0** `assert` statements (all checks use `check(cond, msg)` raising `RuntimeError`, safe under `-O`).

---

## Gate 5: Manuscript & PDF Audit — **PASS**

- Inspected `results/cabello-distance-balanced/paper.tex` (414 lines, 23,225 bytes) via PowerShell/Python:
  - **Author line:** `\author{Salem Levinstein}` (line 17).
  - **`\thanks` count:** 0.
  - **Faithfulness & accuracy:** Statements, proofs, and Section 6 match `CabelloDistanceBalanced.lean` and `verify.py` accurately with no overclaims; every internal `\ref{lem:...}` cross-reference is consistent.
  - **Independent numerical check of paper-only construction bounds:** Checked all inequalities in Lemmas 10 and 11 across $1 \le m < 20, 2 \le k < 12$ and all inequalities in Lemma 13 across even $6 \le n \le 100, 2 \le k \le \lfloor 3n/8 \rfloor$ (including exact $n \in \{6, 8\}$ cases checked by `verify.py`) — 0 failures.
- **PDF verification:** `results/cabello-distance-balanced/paper.pdf` exists (108,793 bytes, valid `%PDF-1.5`, **7 pages**), compiled cleanly with **0 TeX warnings** under `tectonic` via `verify_result.py`, with clean rendering of UTF-8 diacritics (`Lukšič`) and zero broken references.
