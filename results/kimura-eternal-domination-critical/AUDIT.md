# Independent Adversarial Audit — Row 111 (Kimura–Matsumoto–Sato Conjecture 2.1)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`) + independent cross-model line-by-line review (`gemini-4-neon`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/KimuraEternalDominationCritical.lean`, `results/kimura-eternal-domination-critical/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan plain build (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) returned `ok=True rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `tincan_run.py axioms` run (`ok=True rc=0`) confirmed all nine main theorems (`G15_triangleFree`, `G15_edgeCount`, `G15_theta_eq_eight`, `G15_del_theta_eq_seven`, `G15_vertexCritical`, `G15_gammaInf_le_seven`, `G15_del_gammaInf_ge_seven`, `G15_del_gammaInf_eq_seven`, `kimura_conjecture_2_1_false`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** Independent grep over all 782 lines of `KimuraEternalDominationCritical.lean` (comments and docstrings included) and `tools/verify_result.py --skip-lean` returned 0 hits for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`. All certificates use kernel `decide +kernel`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `IsDominating`, `EternalDominates` (one-guard-moves closed-family model, at most one guard per vertex), `eternalDominationNumber`, `IsCliqueCover`, `cliqueCoverNumber`, `deleteVertex` (`G.induce {w | w ≠ v}`), `IsThetaVertexCritical`, and `Conjecture21` faithfully match K. Kimura, N. Matsumoto, and T. Sato (*Discrete Math. Lett.* **17** (2026), 45–50, `doi:10.47443/dml.2025.208`) with no loopholes.
4. **Mathematical rigor (`PASS`):** Verified `natCard_le_two_mul`, `eternalDominates_of_cover`, `run_sound`, `no_closed`, `not_eternalDominates_del` (sound idle-guard reduction from $k \le 6$ to $6$), `famOK_true`, and `cert_0`–`cert_14`, plus `PROOF.md` and `paper.tex` (transparent separation of Lean-proved vs. computational-only claims). `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (58,208 bytes) compiled with 0 TeX warnings.
