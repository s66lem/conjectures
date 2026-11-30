# Independent Adversarial Audit — Row 114

- **Target:** M. O'Brien and R. Quinlan, *Electronic Journal of Linear Algebra* **41** (2025), Conjecture 8.2 — Minimum size of an alternating sign matrix group containing $S_n$ ($\min\{k : S_n \le \mathcal{SA}_k\} = n + 4$ for all $n \ge 3$)
- **Lean module:** `lean/Conjectures/OBrienQuinlanASMGroup.lean` (namespace `OBrienQuinlanASMGroup`, 2,245 lines)
- **Result directory:** `results/obrien-quinlan-asm-group/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `kimik3` build `ok=True rc=0` (0 errors, 0 warnings, 0 info). Tincan `ash` axiom check `ok=True rc=0` confirms standard axioms only on all 9 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `IsASMVec`, `IsASM`, `HasASMGroup k G` (injective multiplicative map into singular $k \times k$ ASMs with non-identity idempotent `f 1`), and `sInf` non-emptiness via `exists_sn_in_SA_n_add_four` match *ELA* 41 faithfully. |
| 3. Mathematical rigor & proof consistency | **PASS** | Lower-bound chain audited end-to-end (`L3`, `L_main` with reflection bound and sign twist, `idem_nullity_two`, `nullity_two_idempotent_asm`, `no_sn_in_SA_n_add_three` with transpose reduction `fT`, `sn_lower`, `exists_sn_in_SA_n_add_four`). Consistent across `.lean`, `PROOF.md`, and `paper.tex`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` uses stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `ash`)

All 9 declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `OBrienQuinlanASMGroup.obrien_quinlan_conjecture_8_2`
- `OBrienQuinlanASMGroup.sn_min_faithful_dim`
- `OBrienQuinlanASMGroup.sn_faithful_irreducible`
- `OBrienQuinlanASMGroup.asm_group_lower_bound`
- `OBrienQuinlanASMGroup.nullity_two_idempotent_asm`
- `OBrienQuinlanASMGroup.idem_nullity_two`
- `OBrienQuinlanASMGroup.no_sn_in_SA_n_add_three`
- `OBrienQuinlanASMGroup.sn_lower`
- `OBrienQuinlanASMGroup.exists_sn_in_SA_n_add_four`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.

## Non-Blocking Notes

1. The `HasASMGroup` docstring writes "isomorphic", while the formal definition requires an injective multiplicative map (equivalent because the image is a group with identity `f 1`).
2. `asm_group_lower_bound` takes `[Fintype G]`, matching the finite-group statement in `PROOF.md`.
