# Independent Adversarial Audit — Row 130

- **Target:** J. Marotti and J. Needleman, *Consecutive Cycle Sums* (`arXiv:2610.08889`, §5) — Minimum edge completion $\mathrm{mEC}(n) \le 1$ unconditionally for all $n \ge 8$ and $\mathrm{mEC}(n) = 1 \iff \neg \mathrm{IsSumComplete}(C_n)$ (giving $\mathrm{mEC}(n) = 1$ with the authors' Theorem 1)
- **Lean module:** `lean/Conjectures/MarottiNeedlemanCycleCompletion.lean` (namespace `MarottiNeedlemanCycleCompletion`)
- **Result directory:** `results/marotti-needleman-cycle-completion/`
- **Auditor:** Independent read-only cross-model audit (`claude-sonnet-5-5`, medium effort)
- **Date:** 2026-11-29
- **Overall Verdict:** **PASS (all 5 Gold-Standard gates)** — 0 blocking findings (3 minor wording nits polished post-audit).

## Gate Summary

| Gate | Verdict | Notes |
|---|---|---|
| 1. Lean build, axioms, forbidden tokens | **PASS** | Tincan `ariia` build `ok=True rc=0` (106.67 s, Lean v4.33.1, 0 errors, 0 warnings, 0 info). Tincan `kimik3` axiom check `ok=True rc=0` confirms standard axioms only across all 9 checked declarations; 0 forbidden tokens including comments/docstrings. |
| 2. Definition faithfulness & non-vacuity | **PASS** | `cycleGraph`, `IsSumComplete`, `mEC`, `chord_new_edge`, `one_mem_completionCounts`, and `zero_mem_of_complete`/`complete_of_zero_mem` match `arXiv:2610.08889` §5 faithfully with zero loopholes. |
| 3. Mathematical rigor & honest scope | **PASS** | `row_lemma`, `good_large` (`n ≥ 1040` via `chainO`/`chainE`), `good_base` (`8 ≤ n ≤ 1039` via kernel certificates), `mEC_le_one`, and `mEC_eq_one_iff` audited sound. Theorem 1 is explicitly cited as a hypothesis, and Marotti–Needleman & `trureturing` are credited honestly. |
| 4. Verify script & local gates | **PASS** | `tools/verify_result.py --skip-lean` printed `ALL GOLD-STANDARD LOCAL GATES PASSED`; `verify.py` passes under `-O -W error` using stdlib only, `require()`, and 0 `assert`. |
| 5. Packaging & presentation | **PASS** | Markdown & LaTeX lint clean; `paper.tex` has `\author{Salem Levinstein}` with no `\thanks`; `paper.pdf` compiles with 0 TeX warnings. |

## Verified Axioms (Tincan `kimik3`)

All 9 checked declarations depend solely on `[propext, Classical.choice, Quot.sound]`:
- `MarottiNeedlemanCycleCompletion.single_chord_completes`
- `MarottiNeedlemanCycleCompletion.chord_new_edge`
- `MarottiNeedlemanCycleCompletion.mEC_le_one`
- `MarottiNeedlemanCycleCompletion.mEC_eq_one_iff`
- `MarottiNeedlemanCycleCompletion.mEC_eq_one_of_incomplete`
- `MarottiNeedlemanCycleCompletion.marotti_needleman_mEC_eq_one`
- `MarottiNeedlemanCycleCompletion.good_large`
- `MarottiNeedlemanCycleCompletion.good_base`
- `MarottiNeedlemanCycleCompletion.row_lemma`

Zero `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.

## Post-Audit Polish

1. Clarified `PROOF.md` reference to the small-chord assignments (`block_*` and `base_*` lemmas rather than a literal table).
2. Clarified in `PROOF.md` and `paper.tex` that the $2^j / 2^j - 1$ candidate witnesses ($6 \le j \le 22$) and the failure of fixed chords $3 \le c \le 11$ below $n = 150$ are `verify.py` checks rather than Lean proofs, and recompiled `paper.pdf` with 0 TeX warnings.
