# Independent 5-Gate Gold-Standard Audit — `Conjectures.OkamotoBicriteriaMst` (`FORM-20398`)

- **Problem:** Yoshio Okamoto's Bicriteria Minimum-Cost Spanning Tree Open Problem (Dagstuhl Seminar Proceedings 08431, 2008, p. 7; catalog `FORM-20398`).
- **Lean module:** [`lean/Conjectures/OkamotoBicriteriaMst.lean`](../../lean/Conjectures/OkamotoBicriteriaMst.lean) (731 lines)
- **Lean SHA-256:** `32ca0f77e6b4053fca48ec1fd96fc31e6828e7683a13a239b58322e0b28c1910`
- **Lean toolchain:** `leanprover/lean4:v4.33.1` + Mathlib
- **Public declarations:** 63 total (35 public `theorem`s, 28 public `def`/`structure` declarations)
- **Audit date:** 2026-12-01
- **Overall verdict:** **PASS (5/5 Gates)**

## Gate Summary

| Gate | Verdict | Key Evidence |
|---|---|---|
| **Gate 1 — Faithfulness & Scope** | **PASS** | Faithful formalization of `FORM-20398` (multigraphs with parallel edges/loops, spanning trees, componentwise `ℝ × ℝ` bicriteria feasibility, Pareto-front preservation, 2D dominance sweep, meet-in-the-middle split bound, measure-and-conquer induction, exact rational weight tables `omega1`/`psi2`, Lemma 4 drop/contraction truncation inequalities, all 2,884 sorted / 57,573 ordered branching configurations for `2 ≤ d ≤ 6`, edge-count bounds `1.7437^|E|` and `1.7765^|E|`, and `1.7765 < √(27/8)` plus McKay 5-regular bound). Proper attribution to F. Majchrzak (Zenodo `10.5281/zenodo.24504455` / `24523144`, Nov 2026) and honest scope separation in [`README.md`](README.md) and [`paper.tex`](paper.tex). Scope table matches Lean 63/63 (0 missing, 0 extra, 0 duplicates). Zero hardcoded row numbers, zero prohibited LaTeX operator macros, zero local file-URI links. |
| **Gate 2 — Independent Tincan `ash` Build & Axiom Audit** | **PASS** | Build job `1dbbeedbe759dbef0d0e2df3` (`ash`, `cpu`, 18 threads): `lake build Conjectures.OkamotoBicriteriaMst` exited `rc=0` (`8706` jobs, `elapsed_s=586.33`) with **0 errors, 0 warnings, 0 info diagnostics**. Axiom job `8248ca5ae59a98446e85e07d` (`ash`, `cpu`, 18 threads): `#print axioms` on all **35/35** public theorems exited `rc=0` (`elapsed_s=279.77`); every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`. |
| **Gate 3 — Zero Forbidden Tokens & Naming** | **PASS** | `python tools/verify_result.py --lean Conjectures.OkamotoBicriteriaMst --dir results/okamoto-bicriteria-mst --skip-lean` printed `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`. Independent full-text scan (including comments) found **0** hits for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, and `Classical.choose`. All 35 public theorem names are ASCII and non-dotted; all 63 public declaration names are ASCII. |
| **Gate 4 — Independent Python Verifier** | **PASS** | `python -O -W error results/okamoto-bicriteria-mst/verify.py` exited `0` and printed `ALL CHECKS PASSED`. AST audit confirms stdlib-only imports (`decimal`, `fractions`, `itertools`, `math`, `random`, `sys`) and **0** `assert` statements. |
| **Gate 5 — Manuscript & PDF** | **PASS** | [`paper.tex`](paper.tex) verified via PowerShell/Python: `\author{Salem Levinstein}`, `0` occurrences of `\thanks`, explicit prior-art attribution (`[Maj]`, Zenodo `24504455`/`24523144`), honest formalization scope (Section 6), exact consistency with Lean and [`verify.py`](verify.py). [`paper.pdf`](paper.pdf) exists (98,529 bytes, 5 pages, `%PDF-1.5`), compiled with **0 TeX warnings**, and extracted text across all 5 pages contains 0 unresolved references (`??` / `[?]`). |

---

## Detailed Gate Findings

### Gate 1: Faithfulness & Scope — PASS
- **Comparison against [`SOLUTION.md`](../../scratch/pr30_sources/214_okamoto_bmst/SOLUTION.md):**
  - The problem model (`Multigraph`, `Multigraph.Joined` via symmetric equivalence closure `Relation.EqvGen`, `Multigraph.IsSpanningTree`, `BicriteriaMST`) faithfully captures undirected multigraphs with parallel edges/loops and real bicriteria edge costs `c : ι → ℝ × ℝ` with componentwise budget `b : ℝ × ℝ`.
  - Exactness of the leaf dominance sweep and Pareto-front pruning (`paretoFront_subset`, `exists_paretoFront_le`, `feasible_add_iff`, `feasible_pareto_iff`, `paretoFront_add_subset`, `feasible_add_iff_sweep`, `bicriteria_iff_leaves`) and the meet-in-the-middle balancing step (`balanced_split_sq_lt`) match Lemma 3.
  - Measure-and-conquer induction (`measure_and_conquer`), rationalized weight tables `omega1` and `psi2` (over `scale = 100000`, matching `2^{W_1}` and `2^{2 W_2}` to `10^{-5}`), monotonicity, linear tails, Kirchhoff–Hadamard leaf dominance (`leaf_dominance`), single-neighbour branching (`single_neighbour_branch`), and the Lemma 4 drop/contraction truncation inequalities (`drop_le`, `contract_trunc`) are all formally proved.
  - The branching formulas (`dropW`, `extendIn`, `extendOut`, `subsetData`, `branchTerms`, `branchDenom`, `phi1`, `phi2`, `ValidConfig`) match the paper's $\Phi_1, \Phi_2$ with exact `scale` cancellation across all subset sizes, permutation invariance (`subsetData_perm`, `phi_perm`), enumeration completeness (`mem_gen`), and kernel-checked certificates (`certOK_two` through `certOK_six` via `decide +kernel`, combined in `branching_certified`).
  - Edge-count conversion (`omega1_sq_le_nat`, `psi2_le_nat`, `omega1_le_gamma1`, `psi2_le_gamma2`, `sum_deg`, `potential1_le`, `potential2_le`) establishes $\prod_v \omega_1(\deg v) \le 1.7437^{|E|}$ and $(\prod_v \psi_2(\deg v))^{1/2} \le 1.7765^{|E|}$, with strict barrier inequalities `gamma2_lt_sqrt_27_8` ($1.7437 < 1.7765 < \sqrt{27/8}$) and `gamma2_pow5_lt_mckay5` ($1.7765^5 < 65536/3375$).
- **Attribution & honest scope separation:** Both [`README.md`](README.md) and [`paper.tex`](paper.tex) properly credit F. Majchrzak (Zenodo `10.5281/zenodo.24504455` / `24523144`, Nov 2026) for $\tau(G) < (27/8)^{|E|/2}$ and transparently distinguish formalized results from paper-only results (Lemma 1 Kirchhoff–Hadamard determinant bound, Lemma 2 spanning-tree partition bijections, Lemma 3 runtime/node accounting, full actual-degree-to-class reduction beyond `drop_le`/`contract_trunc`, graph recursion wiring to `measure_and_conquer`, and Proposition 6.1).
- **Scope table & doc lint:** 63/63 public declarations listed in [`README.md`](README.md) Scope table (0 missing, 0 extra, 0 duplicates). Zero hardcoded row numbers, zero prohibited LaTeX operator macros, zero local file-URI links in repo docs.

### Gate 2: Independent Tincan `ash` Build & Axiom Audit — PASS
- **Lean file SHA-256:** `32ca0f77e6b4053fca48ec1fd96fc31e6828e7683a13a239b58322e0b28c1910`
- **Build run (`lake build Conjectures.OkamotoBicriteriaMst`):**
  - Tincan job ID: `1dbbeedbe759dbef0d0e2df3` (node `ash`, `cpu` slot, 18 threads, toolchain `leanprover/lean4:v4.33.1`)
  - Exit code: `0` (`ok=true`, `elapsed_s=586.33`, `Build completed successfully (8706 jobs).`)
  - Diagnostics: **0 errors, 0 warnings, 0 info**
- **Full `#print axioms` audit (all 35 public theorems):**
  - Tincan job ID: `8248ca5ae59a98446e85e07d` (node `ash`, `cpu` slot, 18 threads, toolchain `leanprover/lean4:v4.33.1`)
  - Exit code: `0` (`ok=true`, `elapsed_s=279.77`)
  - Breakdown across all 35 public theorems:
    - `[propext]` (8): `omega1_tail`, `psi2_tail`, `single_neighbour_branch`, `certOK_two`, `certOK_three`, `certOK_four`, `certOK_five`, `certOK_six`
    - `[propext, Quot.sound]` (3): `balanced_split_sq_lt`, `subsetData_perm`, `mem_gen`
    - `[propext, Classical.choice, Quot.sound]` (24): `paretoFront_subset`, `exists_paretoFront_le`, `feasible_add_iff`, `feasible_pareto_iff`, `paretoFront_add_subset`, `feasible_add_iff_sweep`, `bicriteria_iff_leaves`, `measure_and_conquer`, `omega1_mono`, `psi2_mono`, `leaf_dominance`, `drop_le`, `contract_trunc`, `omega1_sq_le_nat`, `psi2_le_nat`, `omega1_le_gamma1`, `psi2_le_gamma2`, `sum_deg`, `potential1_le`, `potential2_le`, `gamma2_lt_sqrt_27_8`, `gamma2_pow5_lt_mckay5`, `phi_perm`, `branching_certified`
  - Every single public theorem is strictly within `[propext, Classical.choice, Quot.sound]`; zero non-standard axioms, zero `sorryAx`, zero `Lean.ofReduceBool`.

### Gate 3: Zero Forbidden Tokens & Naming — PASS
- `python tools/verify_result.py --lean Conjectures.OkamotoBicriteriaMst --dir results/okamoto-bicriteria-mst --skip-lean`:
  - `[PASS] Forbidden tokens: 0 hits in OkamotoBicriteriaMst.lean`
  - `[PASS] Markdown & LaTeX style lint clean in okamoto-bicriteria-mst`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (98,529 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- Direct whole-file scan (code + comments) confirmed 0 hits for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, and `Classical.choose`.
- All 35 public theorem names are ASCII and non-dotted.

### Gate 4: Verifier Gate — PASS
- Command: `python -O -W error results/okamoto-bicriteria-mst/verify.py` (exit code `0`, prints `ALL CHECKS PASSED`).
- AST inspection: stdlib-only imports (`decimal`, `fractions`, `itertools`, `math`, `random`, `sys`), 0 `assert` statements.
- Checks executed:
  - `[1/5]` Exact integer certificate mirror of Lean: 2,884 sorted and 57,573 ordered configurations pass (`max Phi1 = 0.99795433`, `max Phi2 = 0.99881339`); truncation verified on 9,046 actual-degree configurations (`d ≤ 4`, degrees `≤ 16`).
  - `[2/5]` 50-digit `Decimal` verification of log-potentials `W1`, `W2`: 2,889 analytic configurations each (`max ratio = 0.99795404`, `gamma1 = 1.74369777 < 1.7437`; `max ratio = 0.99881308`, `gamma2 = 1.77645359 < 1.7765`).
  - `[3/5]` 50-digit `Decimal` verification of Proposition 6.1 (`W_tree`): 2,563 exact configurations (`max ratio = 0.99878817`, `gamma_tree = 1.91773051 < 1.9178`) and McKay regular-graph constants (`d=4: 1.837117`, `d=5: 1.809844`).
  - `[4/5]` & `[5/5]` End-to-end deterministic solver vs. brute force and exact Bareiss Kirchhoff determinants on 113 Bicriteria MST instances (100% agreement, exact partition identity, empirical potential bounds, non-supported Pareto-optimal test) plus circulant and complete graphs.

### Gate 5: Manuscript Gate — PASS
- [`paper.tex`](paper.tex) inspected via PowerShell/Python:
  - `\author{Salem Levinstein}`, `\date{December 2026}`, `0` `\thanks` commands.
  - Statements, weights (Table 1), configuration counts (2,884 sorted / 57,573 ordered), maxima (`0.997954...`, `0.998813...`), McKay comparisons, and formalization scope (Section 6) match Lean and [`verify.py`](verify.py) without overclaim.
- [`paper.pdf`](paper.pdf): 98,529 bytes, 5 pages (`%PDF-1.5`), 0 TeX warnings confirmed by `verify_result.py`, 0 `??` or `[?]` tokens in extracted text across all 5 pages.
