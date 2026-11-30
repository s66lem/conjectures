# Independent Audit Report — Row 173 (Linusson-Potka-Sulzgruber ALCO 3(6) Conj. 6.8 — SYT Adjacency Variance)

- **Auditor:** Independent read-only audit (`gpt-6.2-astra`, reasoningEffort `high`)
- **Date:** 2026-11-30
- **Lean file:** `lean/Conjectures/LinussonSYTAdjacencyVariance.lean` (namespace `LinussonSYTAdjacencyVariance`)
- **Result package:** `results/linusson-syt-adjacency-variance/`
- **Verdict:** **PASS (all 5 gold-standard gates)**

## Gate Summary

| Gate | Status | Notes |
|---|---|---|
| 1. Build, axioms, tokens | **PASS** | Tincan Lean v4.33.1 exited 0 (`41.31 s`) with 0 errors, 0 warnings, and 0 info lines. All 82 public theorems/lemmas stay within the allowed standard axioms; `square_variance`, `shifted_staircase_variance`, and `moments_of` depend only on `[propext, Classical.choice, Quot.sound]`. Whole-file token scan found 0 forbidden tokens (including comments/docstrings). |
| 2. Mathematical fidelity & anti-tautology | **PASS** | Listing cells by decreasing label encodes each SYT uniquely; consecutive list positions encode consecutive entries, and horizontal/vertical adjacency predicates select the exact neighbor pairs. Lean proves positivity of the tableau count and establishes both variances unconditionally: `n - 1` on the `n x n` square (`n >= 1`) and `n - 3` on the shifted staircase `Delta_n` (`n >= 3`), matching Linusson-Potka-Sulzgruber *ALCO* 3(6) (2020), Conjecture 6.8 (p. 1254). |
| 3. Prose & LaTeX alignment | **PASS** | `README.md`, `PROOF.md`, and `paper.tex` match Lean on both ranges, shifted diagonal correction, and horizontal/vertical symmetry. `\author{Salem Levinstein}` present; 0 `\thanks` in TeX and 0 disallowed LaTeX operator macros in Markdown. |
| 4. Artifact verification | **PASS** | `python -O -W error verify.py` printed `ALL CHECKS PASSED`. Tectonic compiled `paper.tex` with 0 TeX errors and 0 TeX warnings, matching the packaged 4-page `paper.pdf` pixel-for-pixel. |
| 5. Scope & duplication | **PASS** | Single Lean module and result package with no duplicates in tracked files or untracked result directories. General rectangle variance check is clearly confined to the finite Python verifier. |
