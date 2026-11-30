# Independent Adversarial Audit — Row 109 (Zhang CDM 21 Conjecture 3.1)

- **Auditor:** Independent read-only Sonnet audit (`claude-sonnet-5-5`)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/ZhangEulerianLogEGF.lean`, `results/zhang-eulerian-log-egf/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks (0 defects).

## Summary of Checks

1. **Build and axioms (`PASS`):** Independent remote Tincan build on `ash` (`--slot cpu`, `leanprover/lean4:v4.33.1`, Mathlib) of `Conjectures/ZhangEulerianLogEGF.lean` returned `rc=0` with 0 errors, 0 warnings, and 0 info messages. Independent `#print axioms` verification confirmed all ten main theorems (`EA1_eq_bell`, `u1_succ_eq_bell`, `zhang_conjecture_3_1`, `card_des_zero`, `card_des_one`, `ode_unique`, `egf_EA1`, `egf_u1`, `W_eq`, `u1Count_eq_u1_small`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Forbidden tokens (`PASS`):** `tools/verify_result.py --skip-lean` and independent grep confirmed 0 hits in the 596-line `.lean` file (comments and docstrings included) for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, and `partial`.
3. **Spec faithfulness and anti-vacuity (`PASS`):** `des`, `words n` (permutations of `List.range n`, giving $A_0 = 1$), `logSeries`, `EAseries = (exp ℚ[X]).subst logSeries`, `Nat.bell`, and `u1` (Claesson–Mansour Theorem 4 recurrence, checked against `occ123` / `u1Count` for `n ≤ 5` in Lean and `n ≤ 9` in Python) faithfully match Zhang (*Contributions to Discrete Mathematics* **21**(1) (2026), 49–59, Conjecture 3.1).
4. **Mathematical rigor (`PASS`):** Line-by-line review of all Lean proof steps (`card_des_zero`, `card_des_one` via `split_unique` / `exists_split_of_des_eq_one`, `EA_succ`, `ode_unique`, `egf_EA1`, `egf_u1`, `W_eq`, `EA1_eq_bell`, `u1_succ_eq_bell`, `zhang_conjecture_3_1`), `PROOF.md`, and `paper.tex` found zero gaps, with transparent documentation of the Claesson–Mansour citation scope. `python -O -W error verify.py` passed (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `tools/verify_result.py --skip-lean` returned `ALL GOLD-STANDARD LOCAL GATES PASSED`: clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` (66,262 bytes) compiled with 0 TeX warnings.
