# Independent Adversarial Audit — Row 120

- **Target:** Baolahy–Randrianirina, *ECA* **6:3** (2026) #S2R19 (`arXiv:2604.10336`) & *ECA* **7:1** (2027) #S2R5 — Disproof of $K$-species Hadamard closure (Prop. 5.7 & Cor. 5.5), negative resolution of Open Problem 4.1 with block-rotation closure theorem, and resolution of Open Problem 4.2
- **Lean module:** `lean/Conjectures/BaolahyHadamardSpecies.lean` (namespace `BaolahyHadamardSpecies`, 1,706 lines)
- **Result directory:** `results/baolahy-hadamard-species/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `kimik3` build `ok=True rc=0` (0 errors, 0 warnings, 0 info). Tincan `bishop` axiom check `rc=0` confirms standard axioms only across all 19 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `Gcom` (#S2R19 common rotation per part size), `Gind` (#S2R5 independent rotation per cycle), `Gcom_eq_closure` / `Gind_eq_closure`, `cycleIndex`, `kron` (`zee = ∏ i^m m!`), and `IsBlockRotation` match both papers faithfully with zero loopholes. |
| 3. Mathematical rigor & honest scope | **PASS** | Theorem 4 (block-rotation closure under intersection & conjugation for all $n$), Theorem 1 ($n = 8$ invariant non-conjugacy), Theorem 2 ($n = 9$ forced $j_{333} = 32/3$), and Theorem 3 ($n = 4$ species & symmetric-function disproof with unique $j_{112} = -2$) audited sound; Lean vs. paper/`verify.py` scope honestly separated across all docs. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `bishop`)

All 19 declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `BaolahyHadamardSpecies.blockRotation_inf`
- `BaolahyHadamardSpecies.blockRotation_conj`
- `BaolahyHadamardSpecies.blockRotation_inf_conj`
- `BaolahyHadamardSpecies.Gcom_isBlockRotation`
- `BaolahyHadamardSpecies.Gind_isBlockRotation`
- `BaolahyHadamardSpecies.Kcom_inter_isBlockRotation`
- `BaolahyHadamardSpecies.Kind_inter_isBlockRotation`
- `BaolahyHadamardSpecies.Gcom_eq_closure`
- `BaolahyHadamardSpecies.Gind_eq_closure`
- `BaolahyHadamardSpecies.H62_card`
- `BaolahyHadamardSpecies.H62_not_conj_Gcom`
- `BaolahyHadamardSpecies.prop57_false`
- `BaolahyHadamardSpecies.thm2_coeff`
- `BaolahyHadamardSpecies.thm2_not_int`
- `BaolahyHadamardSpecies.H3_eq`
- `BaolahyHadamardSpecies.H3_not_conj_Gind`
- `BaolahyHadamardSpecies.thm3_identity`
- `BaolahyHadamardSpecies.thm3_unique`
- `BaolahyHadamardSpecies.thm3_not_nat`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
