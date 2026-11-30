# Independent Adversarial Audit — Row 94 (Malik–Qureshi Conjecture 5.1)

- **Auditor:** Independent cross-model line-by-line review (`gemini-4-neon`, reviewing `claude-opus-5-5` formalization)
- **Date:** 2026-11-28
- **Target:** `lean/Conjectures/MalikQureshiToeplitzHamiltonian.lean`, `results/malik-qureshi-toeplitz-hamiltonian/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on all 5 checks.

## Summary of Checks

1. **Build and axioms (`PASS`):** Post-edit remote Tincan build on `mickeyd` (`leanprover/lean4:v4.33.1`, Mathlib; `scratch/tincan_row94/build/lean.log`) succeeded with `rc=0`, 0 errors, and 0 warnings (`925/925`, 173 s). Post-edit `#print axioms` check (`scratch/tincan_row94/axioms/lean.log`, `rc=0`) confirmed ALL 71/71 public theorems in `MalikQureshiToeplitzHamiltonian.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]` or subsets.
2. **Forbidden tokens (`PASS`):** Full line-by-line inspection of all 1,205 lines and `tools/verify_result.py --skip-lean` confirmed 0 hits for all forbidden tokens (all 210 base cycles and 4 windows checked via kernel `decide +kernel`, zero `native_decide`).
3. **Spec faithfulness and anti-vacuity (`PASS`):** `ToeplitzArc` and `IsHamiltonian` faithfully encode directed Toeplitz graphs $T_n\langle 1, 3, 7; t\rangle$ and Hamiltonicity for Conjecture 5.1 of S. Malik and A. M. Qureshi (*Discrete Math. Lett.* **16** (2025), 35–42, `doi:10.47443/dml.2025.109`), including transparent handling of the single Theorem 5.1 exception $t \equiv 0 \pmod 4, n = t + 2$ in `conjecture_5_1_part_i` and full coverage in `conjecture_5_1_part_ii` and `toeplitz_hamiltonian_of_even`.
4. **Mathematical rigor (`PASS`):** Verified all 1,205 lines of Lean (`hcCheck_sound`, `subdiv_hcf`, `lift_hcf`, `Cert.cone`, `lemmaA`, `coverage`, `certs4_ok`, `certs5_ok`, `certs6_ok`, `certsG_ok`), `PROOF.md`, and `paper.tex` line by line. `python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`).
5. **Doc consistency (`PASS`):** `README.md`, `PROOF.md`, `paper.tex`, `verify.py`, and Lean agree on all theorem names, exceptions, and citations, with clean Markdown/LaTeX lint, `\author{Salem Levinstein}` (no `\thanks`), and `paper.pdf` compiled with 0 TeX warnings (`verify_result.py --skip-lean`: `ALL GOLD-STANDARD LOCAL GATES PASSED`).
