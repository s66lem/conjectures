# Independent Adversarial Audit — Row 119

- **Target:** M. Joseph, J. Propp, and T. Roby, *DMTCS* **27:3** (2025), `arXiv:1711.02411v6`, §3.3, Conjecture 3.19 — Order-independent whirling homomesy on noncrossing restricted-growth words $\mathrm{RG}_{\mathrm{nc}}(n)$ and $\mathrm{RG}_{\mathrm{nc}}(n, k)$
- **Lean module:** `lean/Conjectures/JosephProppRobyWhirlingRGnc.lean` (namespace `JosephProppRobyRGnc`, 1,266 lines)
- **Result directory:** `results/joseph-propp-roby-whirling-rgnc/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ultron` build `ok=True rc=0` (381 s, 0 errors, 0 warnings, 0 info). Tincan `kimik3` axiom check `rc=0` confirms standard axioms only across all 11 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | 0-indexed `IsRG` (Prop. 3.3), `IsNoncrossing` (Prop. 3.15), `RGnc n`, `RGncK n k`, literal Definition 2.3 `whirlAt`, arbitrary-order `whirl σ`, and bond correspondences `bond_zero_iff` / `bond_last_iff` match §3.3 faithfully across all edge cases (`n = 2`, `k = 1`, `k = n`). |
| 3. Mathematical rigor & consistency | **PASS** | `whirlAt_bijective_*`, `key_lemma_iff`, `blocks_whirlAt`, `Phi_step`, `Phi_round`, `Phi_boundary`, `orbit_balance`, and both trajectory and `_orbit` theorems audited and consistent across `.lean`, `README.md`, `PROOF.md`, and `paper.tex`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `kimik3`)

All 11 declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `JosephProppRobyRGnc.whirlAt_bijective_rgnc`
- `JosephProppRobyRGnc.whirlAt_bijective_rgnck`
- `JosephProppRobyRGnc.whirl_bijective_rgnc`
- `JosephProppRobyRGnc.whirl_bijective_rgnck`
- `JosephProppRobyRGnc.key_lemma_iff`
- `JosephProppRobyRGnc.key_lemma_rgnc`
- `JosephProppRobyRGnc.key_lemma_rgnck`
- `JosephProppRobyRGnc.joseph_propp_roby_conjecture_3_19_rgnc`
- `JosephProppRobyRGnc.joseph_propp_roby_conjecture_3_19_rgnck`
- `JosephProppRobyRGnc.joseph_propp_roby_conjecture_3_19_rgnc_orbit`
- `JosephProppRobyRGnc.joseph_propp_roby_conjecture_3_19_rgnck_orbit`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
