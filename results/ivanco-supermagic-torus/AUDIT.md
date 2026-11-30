# Independent Adversarial Audit — Row 118

- **Target:** J. Ivančo (2000), restated open in D. Froncek, *Bull. ICA* **104** (2025), 80–94, Conjecture 3.3 — Supermagic labeling of the torus graph $C_n \square C_m$ (resolved for all $\min(n, m) \le 5$ and for $C_7 \square C_{4k}$, $k \ge 1$; general case $\min(n, m) \ge 6$ open)
- **Lean module:** `lean/Conjectures/IvancoSupermagicTorus.lean` (namespace `IvancoSupermagicTorus`)
- **Result directory:** `results/ivanco-supermagic-torus/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `mickey17` build `ok=True rc=0` (745.86 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `bishop` axiom check `rc=0` confirms standard axioms only across all 8 main theorems; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `torusGraph n m = cycleZ n □ cycleZ m` on `ZMod n × ZMod m` (loopless, simple, exact edge count $2nm$ for $n, m \ge 3$); `HasSupermagicLabeling` uses a literal bijection `G.edgeSet ≃ Fin |E|` with labels `1 .. |E|` and constant vertex weight; `[NeZero]` hypotheses follow directly from `3 ≤ n, 3 ≤ m` and `1 ≤ k`. |
| 3. Mathematical rigor & honest scope | **PASS** | `twoType_supermagic`, general `insertion_lemma` ($n \ge 3$), `insertion_family`, `default_type_obstruction`, all 14 `decide +kernel` base checks via `checkGood_sound`, `ivanco_min_le_five`, and `ivanco_seven_four_mul` verified. Honest scope framing across `.lean`, `README.md`, `PROOF.md`, and `paper.tex`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `bishop`)

- `IvancoSupermagicTorus.torusGraph_symm`: `[propext, Quot.sound]`
- `IvancoSupermagicTorus.twoType_supermagic`: `[propext, Classical.choice, Quot.sound]`
- `IvancoSupermagicTorus.insertion_lemma`: `[propext, Classical.choice, Quot.sound]`
- `IvancoSupermagicTorus.insertion_family`: `[propext, Classical.choice, Quot.sound]`
- `IvancoSupermagicTorus.default_type_obstruction`: `[propext, Classical.choice, Quot.sound]`
- `IvancoSupermagicTorus.hasSupermagicLabeling_torus_comm`: `[propext, Classical.choice, Quot.sound]`
- `IvancoSupermagicTorus.ivanco_min_le_five`: `[propext, Classical.choice, Quot.sound]`
- `IvancoSupermagicTorus.ivanco_seven_four_mul`: `[propext, Classical.choice, Quot.sound]`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
