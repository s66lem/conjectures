# Independent Adversarial Audit — Row 116

- **Target:** M. Joseph, J. Propp, and T. Roby, *DMTCS* **27:3** (2025), Conjecture 2.11 — Whirling $m$-surjections homomesy
- **Lean module:** `lean/Conjectures/JosephProppRobyWhirlingSurjections.lean` (namespace `JosephProppRoby`, 784 lines)
- **Result directory:** `results/joseph-propp-roby-whirling-surjections/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-28
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ash` build `rc=0` (0 errors, 0 warnings, 0 info). Tincan `johnny5` axiom check confirms standard axioms only; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `Sur`, `eta`, `whirlAtPaper` (literal Definition 2.3), `whirlAtPaper_eq`, `whirl π`, `whirlStd`, `minimalPeriod`, and rational orbit average `n / k` match the paper faithfully across all edge cases (`m = 0`, `k = 1`, `n = mk`, `n = 0`). |
| 3. Mathematical rigor & proof consistency | **PASS** | Lean proof, `PROOF.md`, and `paper.tex` agree throughout (Lemma 1, bijectivity, reading sequence, rule (R), Step A, 5-case `psi_one_step`, telescoping, and `k / gcd` divisibility). |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `python -O -W error verify.py` passed all 837 `(m, n, k, order)` cases using stdlib only and `require()` (0 `assert`). |
| 5. Packaging & presentation | **PASS** | `README.md` and `PROOF.md` clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `johnny5`)

- `JosephProppRoby.psi_one_step`: `[propext, Quot.sound]`
- `JosephProppRoby.whirlAtPaper_eq`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.whirl_bijective`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.stoplight_balance`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.occurrence_balance`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.joseph_propp_roby_conjecture_2_11_general`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.joseph_propp_roby_conjecture_2_11_orbit`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.joseph_propp_roby_conjecture_2_11`: `[propext, Classical.choice, Quot.sound]`
- `JosephProppRoby.orbit_length_dvd`: `[propext, Classical.choice, Quot.sound]`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.

## Non-Blocking Notes

1. `whirlStd` and the headline theorems are stated using the closed-form `whirlAt`, tied to the literal Definition 2.3 version by `whirlAtPaper_eq` and `whirlPaper_eq`.
2. `whirlAtPaper` bounds the increment loop by `k` steps, which is exact on `Sur`.
3. `orbit_length_dvd` assumes `0 < k` (harmless since `Fin 0` is empty).
