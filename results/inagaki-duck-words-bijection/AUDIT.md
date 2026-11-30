# Independent Adversarial Audit — Row 121

- **Target:** Inagaki–Pramatarova, *ECA* **6:2** (2026) #S2R14 (`arXiv:2510.14956`), Open Problem 6.1 — Explicit involution bijection between $(n, i)$-Duck words and 3D balanced ballot paths with $i+1$ peaks (generalized to all dimensions $d \ge 2$)
- **Lean module:** `lean/Conjectures/InagakiDuckWordsBijection.lean` (namespace `InagakiDuckWords`)
- **Result directory:** `results/inagaki-duck-words-bijection/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `mickey17` build `rc=0` (492.7 s, 0 errors, 0 warnings, 0 info). Tincan `ultron` axiom check `rc=0` confirms standard axioms only on all 15 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `IsBallotWord`, `count11`, `count12`, `peaks`, `upDownPeaks` (paper Def. 6.1), `duckParam`, and the $\ell = i + 1$ indexing (plus `literal_open_problem_6_1_off_by_one` at $n = 1$) match the paper and Axelrod-Freed definitions faithfully. |
| 3. Mathematical rigor & consistency | **PASS** | `decomp` (`BallotWord d n ≃ ValidTriple d n`), `phi_involutive`, `phi_swaps_11_12`, `phi_peaks`, `ballotPeakEquiv`, `inagaki_open_problem_6_1_bijection`, and `narayana_symmetry_d2` audited sound and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `ultron`)

- `InagakiDuckWords.peaks_eq_upDownPeaks`: `[propext]`
- All 14 other checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
  `peaks_eq_n_sub_count11`, `duckParam_eq`, `decomp`, `phi_involutive`, `phi_preserves_v_Q`, `phi_swaps_11_12`, `phi_peaks`, `inagaki_open_problem_6_1_bijection`, `inagaki_open_problem_6_1_bijection_apply`, `inagaki_open_problem_6_1_card`, `ballotPeakEquiv`, `ballot_card_symm`, `literal_open_problem_6_1_off_by_one`, `narayana_symmetry_d2`.

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
