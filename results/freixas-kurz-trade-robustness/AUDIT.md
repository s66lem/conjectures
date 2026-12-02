# Independent Cross-Provider 5-Gate Audit: Freixas–Kurz Section 8 Trade-Robustness

- **Catalog Entry:** `ARXC-30163` (Freixas, Freixas and Kurz, *Theory and Decision* 83 (2017) 469–498 / `arXiv:1603.00329`, Section 8)
- **Lean Module:** `Conjectures.FreixasKurzTradeRobustness` ([`lean/Conjectures/FreixasKurzTradeRobustness.lean`](../../lean/Conjectures/FreixasKurzTradeRobustness.lean))
- **Lean File SHA-256:** `9a07d94cd53aca874a7bdd810738b266df3d073ef0dffa3727b79af32f3da4b2` (73,505 bytes, 1,517 lines)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib
- **Result Directory:** `results/freixas-kurz-trade-robustness/` (`README.md`, `verify.py`, `paper.tex`, `paper.pdf`)
- **Audit Date:** 2026-12-02

## Overall Verdict: **PASS (5/5 Gates Passed)**

All five Gold-Standard audit gates passed with zero blocking defects. One minor non-blocking prose erratum in `paper.tex` lines 244–245 (which partial-sum coordinate witnesses failure for two Lemma 8.3 summands; the vectors and theorem are fully correct and verified in Lean and `verify.py`) is recorded under Gate 5.

| Gate | Description | Verdict | Key Evidence |
|---|---|---|---|
| **Gate 1** | Faithfulness & Scope | **PASS** | Faithful Section 8 formalization; 171/171 Scope match (0 missing, 0 extra, 0 duplicates); honest scope & zero lint hits |
| **Gate 2** | Independent Tincan `tars` Build & Axiom Audit | **PASS** | Build job `a53e125a23886c2834f21fc2` (`rc=0`, 0 diagnostics); Axiom job `b172a696811d220b13555494` (`rc=0`, 125/125 theorems $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$) |
| **Gate 3** | Zero Forbidden Tokens & Naming | **PASS** | `verify_result.py --skip-lean` passed; 0 forbidden tokens (incl. comments); 171/171 ASCII non-dotted public names |
| **Gate 4** | Verifier Gate | **PASS** | `python -O -W error verify.py` exited 0 (`ALL CHECKS PASSED`); stdlib-only (`itertools`, `math`, `random`); 0 `assert` statements |
| **Gate 5** | Manuscript Gate | **PASS** | `\author{Salem Levinstein}`, 0 `\thanks`, no overclaims, `paper.pdf` 5 pages / 86,481 bytes / 0 TeX warnings (1 minor non-blocking prose note at `paper.tex:244-245`) |

---

## Gate 1: Faithfulness & Scope — **PASS**

### Mathematical Faithfulness (vs. `scratch/pr32_sources/222_freixas_kurz/SOLUTION.md` & `arXiv:1603.00329`)
- **Core Definitions:** `psum`, `Dominates`, `InBox`, `SimpleGame`, `IsComplete`, `TypesDistinct`, `HasTrade`, `TradeRobust`, `IsWeighted`, `ExactGap`, and `ofRows` faithfully match Freixas–Freixas–Kurz Sections 2–4 (positive cardinalities, nonempty winning and losing sets in $\Lambda(\bar n)$, shift-dominance upper set, strict consecutive type separation $x \in \mathcal W \implies x - e_c + e_{c+1} \in \mathcal L$, multiset trades, real-weighted games).
- **Weighted $\implies$ $k$-trade robust:** Proved unconditionally for all $k$ (`tradeRobust_of_weighted`, `not_weighted_of_not_tradeRobust`, `not_weighted_of_exactGap`).
- **Theorem A (`gameA m`, `exists_exactGap_of_le`, `question_8_5_answer`):**
  - `gameA m` ($m \ge 2$, $M = 2m+3$, $\bar n = (m, m+1, m+1, m+1, 1)$) matches the 5-type empty-bipyramid family verbatim, proves the exact 5-point hyperplane classification (`sliceA`), completeness (`gameA_isComplete`), 5 distinct types (`gameA_typesDistinct`), $(m+1)$-trade robustness (`gameA_tradeRobust`), and $(m+2)$-trade (`gameA_hasTrade`), yielding `gameA_exactGap`.
  - Lifting (`vetoLift`, `passLift`, `exists_exactGap_succ`, `exists_exactGap_of_le`) cleanly replaces the multi-bit binary-prefix lift with iterated one-bit veto/passer lifts, explicitly noted in `README.md` and `paper.tex`.
  - `question_8_5_answer` proves unconditionally for all $t \ge 5, k \ge 2$ that $\exists G : \text{SimpleGame } t,\; \text{ExactGap } G\; k \land \neg \text{IsWeighted } G$.
  - Extra corollaries formalized: `exactGap_two_of_three_le` ($k = 2$ for all $t \ge 3$) and `exactGap_three_four_of_four_le` ($k \in \{3, 4\}$ for all $t \ge 4$).
- **Theorem B (`gameB34`, `gameB44`):**
  - `gameB34` on $\bar n = (3,4,3,4)$ ($n=14$, $w=(12,9,8,7)$, $S=88$, $p^*=(2,3,2,3)$) proves `gameB34_shiftMinimal` ($r = 3$, pairwise incomparable rows generating $\mathcal W$) and `gameB34_exactGap` (3-TR, not 4-TR). Notably, the type-3/4 shift witness uses the corrected valid vector `(2,3,2,3) -> (2,3,1,4)` (fixing a `SOLUTION.md` typo `(1,3,3,4)` which has $x_4 = 4 = n_4$).
  - `gameB44` on $\bar n = (4,5,4,5)$ ($n=18$, $w=(20,16,15,13)$, $S=205$, $p^*=(3,3,3,4)$) proves `gameB44_shiftMinimal` ($r = 4$) and `gameB44_exactGap` (4-TR, not 5-TR).
- **Lemma 8.3 (`gameM1`, `gameM2`, `lemma_8_3_first`, `lemma_8_3_second`):**
  - Proved for all natural parameters $k_1, k_2, k_3, l \in \mathbb N$ with completeness, 3 distinct types, row incomparability ($r = 2$), 2-trade robustness, and explicit 3-trades. All `Nat` subtractions in `rowsM1` are strictly nonnegative for all parameters.

### Honest Scope Separation & Documentation Hygiene
- **Lean vs. Paper-only vs. Excluded:**
  - `README.md` and `paper.tex` explicitly state that Lean formalizes Theorems A and B, Lemma 8.3, and weighted $\implies k$-trade robustness; Theorems C and D (and the $r=2$ cap-vector description) are proved in `paper.tex` and numerically checked in `verify.py` only.
  - Propositions E.1 and E.2 from `SOLUTION.md` are not claimed in Lean, `README.md`, or `paper.tex`.
  - Conjecture 6.3 (PR `#2162`) is cleanly excluded from all deliverables.
  - Table 3 is described accurately without overclaim: Theorem B rules out $m=3$ at $(3,4)$ and $m=4$ at $(4,4)$, while the "some $m$" Table 3 entries, Question 8.5 for $t \le 4$, Questions 8.1, 8.2, 8.6, and the necessity half of Conjecture 8.4 are explicitly stated to remain open.
- **Scope Table Completeness:** Independent parser check confirmed **171/171** public declarations (`125` theorems, `45` defs, `1` structure, `0` private declarations) match the `README.md` Scope table with **0 missing, 0 extra, 0 duplicates**.
- **Doc Lint in `README.md`:** 0 hardcoded row numbers, 0 forbidden operator-name TeX macros, 0 local file-URI links.

---

## Gate 2: Independent Tincan `tars` Build & Axiom Audit — **PASS**

All Lean verification was executed remotely on Tincan node `tars` (zero local `lean`/`lake` invocations).

1. **Module Build (`lake build Conjectures.FreixasKurzTradeRobustness`):**
   - **Tincan Job ID:** `a53e125a23886c2834f21fc2` (node `tars`, slot `cpu`, 18 threads)
   - **Exit Code:** `0` (`ok: true`, `elapsed_s: 4.5`)
   - **Output:** `Build completed successfully (8706 jobs).`
   - **Diagnostics:** `0` errors, `0` warnings, `0` info messages.
   - **SHA-256 of `lean/Conjectures/FreixasKurzTradeRobustness.lean`:** `9a07d94cd53aca874a7bdd810738b266df3d073ef0dffa3727b79af32f3da4b2`

2. **Full `#print axioms` Audit on All Public Theorems (`125/125`):**
   - **Tincan Job ID:** `b172a696811d220b13555494` (node `tars`, slot `cpu`, 18 threads, via `tools/tincan_run.py --node tars axioms`)
   - **Command:** `lake env lean -j 18 Conjectures/_AxiomCheck.lean` (freshly elaborates the entire module plus `#print axioms` for every public theorem)
   - **Exit Code:** `0` (`ok: true`, `elapsed_s: 28.0`)
   - **Diagnostics:** `0` errors, `0` warnings, `0` non-axiom info messages.
   - **Coverage:** `125 / 125` unique public theorems audited.
   - **Axiom Distribution:**
     - `[propext, Classical.choice, Quot.sound]`: 121 theorems
     - `[propext]`: 4 theorems
     - **Disallowed axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms):** `0`

---

## Gate 3: Zero Forbidden Tokens & Naming — **PASS**

- **`tools/verify_result.py` Local Gate:**
  - Command: `python tools/verify_result.py --lean Conjectures.FreixasKurzTradeRobustness --dir results/freixas-kurz-trade-robustness --skip-lean`
  - Result: Exit code `0`, output: `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`.
- **Independent Raw Token Scan (all 1,517 lines including comments):**
  - Checked `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`: **0 hits**.
- **Naming Hygiene:**
  - All `125` public theorems (and all `171` public declarations) use ASCII, non-dotted identifiers (`0` violations).

---

## Gate 4: Verifier Gate — **PASS**

- **Command:** `python -O -W error results/freixas-kurz-trade-robustness/verify.py`
- **Exit Code:** `0`
- **Final Output:** `ALL CHECKS PASSED` (all 6 stages passed: Theorem A $2 \le m \le 6$ + binary-prefix lifts; Theorem B $(3,4)$ and $(4,4)$ full box + brute-force 2-trade check; Theorem C 200 constructive liftings + 60 brute-force comparisons; Theorem D 427 primitive-edge triangles for odd $3 \le q \le 51$; Lemma 8.3 320 parameter sets; Lean explicit witnesses and lift chains).
- **AST Audit:**
  - Imports: `itertools`, `math`, `random` (100% Python standard library).
  - `assert` statements: `0` (uses `require()`, safe under `-O`).

---

## Gate 5: Manuscript Gate — **PASS**

- **Metadata & Style (`paper.tex`, inspected via PowerShell/Python):**
  - `\author{Salem Levinstein}` present (line 26).
  - `\thanks` count: `0`.
  - Scope and open-problem boundaries match `README.md`, Lean, and `verify.py` faithfully with zero overclaims.
- **Compiled PDF (`paper.pdf`):**
  - Exists, valid `%PDF-1.5`, `86,481` bytes, `5` pages with clean text extraction across all 5 pages.
  - Confirmed `0` TeX warnings via `tools/verify_result.py`.
- **Minor Non-Blocking Editorial Note (`paper.tex`, lines 244–245):**
  - In the proof of Lemma 8.3, `paper.tex` states that each summand of the explicit 3-trade fails dominance over both rows: *"the first in $S_1$, the other two in $S_3$. For $\mathcal M_2$, $3(l+1,1,l+2)=(0,0,2l+5)+(2l+3,0,0)+(l,3,l+1)$ with the same property."*
  - All six summands are indeed losing (proved unconditionally in Lean `gameM1_hasTrade` / `gameM2_hasTrade` and checked in `verify.py`), but the exact failing partial-sum indices are:
    - For $\mathcal M_1$: summand 1 fails both rows in $S_1$; summand 2 $(n_1-l, n_2-3, n_3-l-1)$ fails $m^{(1)}$ in $S_2$ and $m^{(2)}$ in $S_3$ (equality holds with $m^{(1)}$ in $S_3$); summand 3 fails both rows in $S_3$.
    - For $\mathcal M_2$: summand 1 $(0,0,2l+5)$ fails both rows in $S_2$ (and $m^{(1)}$ in $S_1$, while $S_1(m^{(2)})=0$); summand 2 fails both rows in $S_3$; summand 3 $(l,3,l+1)$ fails $m^{(1)}$ in $S_1$ and $m^{(2)}$ in $S_3$ (equality holds with $m^{(1)}$ in $S_3$).
  - Non-blocking (mathematical statements, explicit trade vectors, Lean proofs, and verifier are unaffected); recommended as a 1-sentence polish if `paper.tex` is next edited.
