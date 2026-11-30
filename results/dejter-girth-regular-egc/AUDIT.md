# Independent Adversarial Audit — Row 115

- **Target:** I. J. Dejter, *Open Journal of Discrete Applied Mathematics* **8(3)** (2025), 59–92, Conjecture 1 — Signature-3221 edge-girth-regular coloring disproof (433 half open)
- **Lean module:** `lean/Conjectures/DejterGirthRegularEGC.lean` (namespace `DejterGirthRegularEGC`, 706 lines)
- **Result directory:** `results/dejter-girth-regular-egc/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings (2 minor wording nits fixed post-audit).

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `johnny5` build `ok=True rc=0` (57.6 s, 0 errors, 0 warnings, 0 info). Tincan `mickey17` axiom check `rc=0` confirms standard axioms only on all 9 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `IsQuad`, `fourCycles` (unordered 4-cycles as 4-edge sets), `fourCyclesThrough`, `signature`, `HasSignature3221`, `FourRegular`, `GirthFour`, `IsEGC`, and `DejterConjecture3221` match Dejter's paper with zero loopholes or degeneracies. |
| 3. Mathematical rigor & scope | **PASS** | `fourCyclesThrough_eq`, `rainbow_of_quads`, `gamma32_*`, `prism_counterexample`, and `doubledCycle_counterexample` verified sound. Honest scope framing across all docs (3221 disproved, 433 open, `arXiv:2604.02991` credited, Lean vs. `PROOF.md` scope clearly separated). |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` uses stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `\author{Salem Levinstein}` with no `\thanks`; `paper.pdf` compiles with 0 TeX warnings. |

## Verified Axioms (Tincan `mickey17`)

All 9 declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `DejterGirthRegularEGC.gamma32_connected`
- `DejterGirthRegularEGC.gamma32_four_regular`
- `DejterGirthRegularEGC.gamma32_triangleFree`
- `DejterGirthRegularEGC.gamma32_girthFour`
- `DejterGirthRegularEGC.gamma32_signature_3221`
- `DejterGirthRegularEGC.gamma32_isEGC`
- `DejterGirthRegularEGC.dejter_conjecture_1_3221_false`
- `DejterGirthRegularEGC.prism_counterexample`
- `DejterGirthRegularEGC.doubledCycle_counterexample`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.

## Post-Audit Polish

1. Reworded `PROOF.md` §Lean scope so it no longer implies `verify.py` explicitly checks a graph isomorphism between $\Gamma_{32}$ and the $m=2$ doubled-cycle prism.
2. Updated `paper.tex` §4 to describe the cube-lemma verification as exhaustive backtracking over the space of $4^{12}$ colourings, and recompiled `paper.pdf` with 0 TeX warnings.
