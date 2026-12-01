# Independent Audit Report — Row 176 (`ARXM-30032`, Moscariello–Sammartano)

- **Auditor** `gpt-6.2-sol` for Gates 1–3 and the final Gate 4 re-check
- **Date** 2026-11-30
- **Lean file** [MoscarielloSammartanoMinimalPresentation.lean](../../lean/Conjectures/MoscarielloSammartanoMinimalPresentation.lean)
- **Verdict** **PASS (all 5 gates)**

## Gate Summary

| Gate | Status | Notes |
|---|---|---|
| 1. Mathematical faithfulness of definitions | **PASS** | The prior audit confirmed that the numerical semigroup, type, and Macaulay-bound definitions faithfully represent `ARXM-30032`. |
| 2. Statement strength and non-vacuity | **PASS** | The prior audit confirmed the nonemptiness witness for `1 ≤ e < m`, the asymptotic gap and explicit threshold for `e ≥ 2`, and the conjecture corollary for `e ≥ 3`. |
| 3. Lean integrity and axioms | **PASS** | Independent Tincan CPU job `10ddae2eb878e631b8d1eed2` on `tars` exited `0` with zero diagnostics and zero forbidden tokens. All six main declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The current Lean file matches the audited SHA-256 prefix `4d01aff5e94dc80c`. |
| 4. Companion artifacts and prose alignment | **PASS** | The two earlier corrections passed re-check (the weak inequality at `e = 2` and `2 ≤ e < m` in the README). Table 1 contains the three asymptotic constants and the uniform threshold for `e = 2` through `6`. Recalculation at 70-digit precision matched all displayed decimals and integer thresholds. `verify_result.py --skip-lean` passed style lint, the Python verifier, and PDF compilation with zero TeX warnings. |
| 5. Overall verdict | **PASS** | All four preceding gates passed. |
