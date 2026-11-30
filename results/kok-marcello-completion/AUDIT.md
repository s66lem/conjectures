# Independent Adversarial Audit — Row 117

- **Target:** J. Kok, *Open Journal of Discrete Applied Mathematics* **8(3)** (2025), Conjecture 1 — Marcello completion number (Conjecture 1a disproved via $G_7$ and an infinite pendant-free family for $n \ge 10$; Conjecture 1b proved in stronger form $\mu \in \{1, 2\}$ for all non-complete $G$ with $S \ge \binom{n}{2}$)
- **Lean module:** `lean/Conjectures/KokMarcelloCompletion.lean` (namespace `KokMarcelloCompletion`, 1,440 lines)
- **Result directory:** `results/kok-marcello-completion/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings.

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `bishop` build `rc=0` (852.9 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `bishop` axiom check `rc=0` confirms standard axioms only across all 9 main declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `LiteralRound` faithfully models Definition 1 step-by-step and is proved equivalent to `OneRound` (`literalRound_iff_oneRound`). `marcelloNum` uses `sInf` over `CompletesIn` (so $\mu = 1$ or $\mu = 2$ asserts genuine completability), `kokS` matches Kok's sum, and `KokConjecture1a`/`KokConjecture1b` match the exact paper hypotheses. |
| 3. Mathematical rigor & consistency | **PASS** | Hall-based `exists_feasible` / `marcello_one_iff_hakimi`, `G7`, `famGraph` ($n \ge 10$, violating set `Iio 6` giving $15 > 12$), `kok_conjecture_1b_strong`, and sharpness ($C_7$, $G_9$) audited and consistent across `.lean`, `README.md`, and `PROOF.md`. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` uses stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; fresh Tectonic compile of `paper.pdf` produced 0 TeX warnings. |

## Verified Axioms (Tincan `bishop`)

All 9 declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `KokMarcelloCompletion.literalRound_iff_oneRound`
- `KokMarcelloCompletion.marcello_one_iff_hakimi`
- `KokMarcelloCompletion.exists_feasible`
- `KokMarcelloCompletion.kok_conjecture_1a_false`
- `KokMarcelloCompletion.kok_conjecture_1a_infinite_pendant_free`
- `KokMarcelloCompletion.kok_conjecture_1b_strong`
- `KokMarcelloCompletion.kok_mu_le_two`
- `KokMarcelloCompletion.kok_conjecture_1b`
- `KokMarcelloCompletion.kok_sharpness`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
