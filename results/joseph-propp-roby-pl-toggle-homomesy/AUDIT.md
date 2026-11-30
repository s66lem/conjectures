# Independent Adversarial Audit — Row 122

- **Target:** M. Joseph, J. Propp, and T. Roby, *DMTCS* **27:3** (2025), `arXiv:1711.02411v6`, §2.7, Conjecture 2.28 — Asymptotic and exact homomesy of piecewise-linear toggling on the hypersimplex $P_r(n)$ via uniform bounded deviation
- **Lean module:** `lean/Conjectures/JosephProppRobyPLToggleHomomesy.lean` (namespace `JosephProppRobyPLToggle`)
- **Result directory:** `results/joseph-propp-roby-pl-toggle-homomesy/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ariia` build `ok=True rc=0` (1129 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `bishop` axiom check `ok=True rc=0` confirms standard axioms only across all 10 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `P n r`, `toggle` ($L + R - v_i$), arbitrary-order `toggleOrder π`, `coordSum`, asymptotic `Filter.Tendsto`, and exact periodic orbit average match §2.7 across all edge cases (`n = 1`, `r = 0`, `2r = n`, irrational `r` and `v`). |
| 3. Mathematical rigor & consistency | **PASS** | `unfold_valid`, `hall_inequality` (`FH_nonneg` joint strong induction), `complement_valid`, `window_dev_bound`, sharp `(n - r)/2` `uniform_deviation_bound` & `uniform_deviation_bound_range`, and both Conjecture 2.28 theorems audited sound and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `bishop`)

All 10 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `JosephProppRobyPLToggle.toggle_mem`
- `JosephProppRobyPLToggle.toggle_involutive`
- `JosephProppRobyPLToggle.unfold_valid`
- `JosephProppRobyPLToggle.hall_inequality`
- `JosephProppRobyPLToggle.complement_valid`
- `JosephProppRobyPLToggle.window_dev_bound`
- `JosephProppRobyPLToggle.uniform_deviation_bound`
- `JosephProppRobyPLToggle.uniform_deviation_bound_range`
- `JosephProppRobyPLToggle.joseph_propp_roby_conjecture_2_28_asymptotic`
- `JosephProppRobyPLToggle.joseph_propp_roby_conjecture_2_28_periodic`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
