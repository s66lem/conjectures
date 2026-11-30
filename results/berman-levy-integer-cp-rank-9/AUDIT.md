# Independent Cross-Model Audit — Berman–Levy (*ELA* 41, Conjectures 5.1–5.3) & Laffey–Šmigoc (2019)

- **Auditor:** Independent read-only review (`claude-sonnet-5-5`, effort `medium`)
- **Date:** 2026-11-29
- **Lean module:** `Conjectures.BermanLevyIntegerCPRank9` (`lean/Conjectures/BermanLevyIntegerCPRank9.lean`)
- **Result package:** `results/berman-levy-integer-cp-rank-9/`
- **Verdict:** **PASS** (all 5 gates passed; no blocking findings)

## Gate Summary

| Gate | Verdict | Verification Evidence |
|---|---|---|
| 1. Build, Axioms & Tokens | **PASS** | Tincan `file` build: `rc=0`, `0` errors, `0` warnings, `0` info messages. Tincan `axioms`: all 8 main declarations (`hasIntCPFactor2_iff`, `conj53_implies_conj52`, `conj52_implies_conj51`, `sharpness_eight_one_eight`, `berman_levy_conjecture_5_3`, `berman_levy_conjecture_5_2`, `berman_levy_conjecture_5_1`, `berman_levy_icpr_le_nine`) depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero forbidden tokens across code, comments, and docstrings (`decide +kernel` only). |
| 2. Fidelity & Boundary Coverage | **PASS** | `LegendreThreeSquares` is stated faithfully as Legendre's "if" direction (`∀ n, (∀ e k, n ≠ 4^e * (8*k+7)) → ∃ x y z, x^2 + y^2 + z^2 = n`) and passed explicitly as hypothesis `hLeg` (NOT an axiom), disclosed across all files. `IsDNN2`, `HasIntCPFactor2`, `hasIntCPFactor2_iff`, `Conj53`, `Conj52`, and `sharpness_eight_one_eight` (`¬HasIntCPFactor2 8 1 8 8 ∧ HasIntCPFactor2 8 1 8 9`) faithfully match Berman–Levy (*ELA* 41, Conjs. 5.1–5.3) and Laffey–Šmigoc (2019). Boundary coverage between `generic` (`n ≥ 40`, `q = n - 5 ≥ 35`) and `small_ok` (14 chunks covering `1..1639`, plus `b = 0`, `k = 0`, and `2b > a` complementation) has zero gaps. |
| 3. Independent Computation | **PASS** | Standalone `verify.py` (`python -O -W error`) prints `ALL CHECKS PASSED`, verifying good residues mod 32, `cover_triple`, generic zones (`q = 35..1200`), all 1,639 parsed Lean table entries, brute force for `a ≤ 400`, `icpr([[8,1],[1,8]]) = 9`, and explicit `2×9` factorizations for 30,317 matrices. |
| 4. Package & LaTeX Quality | **PASS** | `verify_result.py --skip-lean` reports `ALL GOLD-STANDARD LOCAL GATES PASSED`. Zero lint issues, `\author{Salem Levinstein}` with no `\thanks`, independent Tectonic recompile produces `0` TeX warnings, and `hLeg` / Legendre three-squares disclosure is consistent across `README.md`, `PROOF.md`, `paper.tex`, `verify.py`, and Lean. |
| 5. Prior Art & Attribution | **PASS** | Accurate attribution to Berman–Levy (*ELA* 41 (2025) 588–594, `arXiv:2506.19868`) and Laffey–Šmigoc (*Spec. Matrices* 7 (2019) 272–275, `arXiv:1909.12645`), with no overclaims. |

## Non-Blocking Notes

- Lean docstring phrasing "Mathlib (v4.33.1 toolchain)" slightly conflates Lean toolchain version with Mathlib release (harmless).
