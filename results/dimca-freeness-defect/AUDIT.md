# Independent audit of Row 183 (`ARXM-30031`)

**Lean module** `Conjectures.DimcaFreenessDefect`  
**Verdict** PASS on all five gates.

1. **Gate 1 (Lean build, axioms, and forbidden tokens) — PASS.** The prior `ash` job `9f5ffad15c1c2139bdd1b3f0` exited `0` with zero errors, warnings, or info messages. All 19 audited declarations use only `[propext, Classical.choice, Quot.sound]`. The Lean source is unchanged since that run. The local scan found zero forbidden tokens.
2. **Gate 2 (Mathematical fidelity and non-vacuity) — PASS.** The earlier review confirmed the Lean definitions and both branches of Dimca’s Theorem 2.3. The concrete degree-seven curves have three $D_8$ points each and distinct freeness defects, 4 and 3.
3. **Gate 3 (Prose alignment and scope) — PASS.** The README states the two `DimcaThm23` hypotheses at a shared Tjurina number for the Lean counterexample and restricted negation. The paper distinguishes the formalized contact identities from the analytic equivalence obtained using the inverse function theorem.
4. **Gate 4 (Artifacts and reproducibility) — PASS.** Both the TeX source and PDF give the corrected cutoff condition and the pencil-family bound $m \ge 2$. The Python docstring specifies singular-point membership, a fixed sample determinant of −49, and exact full-column ranks over $\mathbb{Q}$ for the weight-graded blocks. The README contains zero occurrences of `\operatorname`. The command below exited `0`, the exact Python checks passed, and Tectonic reported zero TeX warnings.

   ```sh
   python tools/verify_result.py --lean Conjectures.DimcaFreenessDefect --dir results/dimca-freeness-defect --skip-lean
   ```

5. **Gate 5 (Prior art and scope) — PASS.** The documented prior-art search found no earlier refutation of Conjecture 3.8 and distinguishes Pokora’s examples with matching weak combinatorics from the pair here with identical analytic singularity types. [Dimca, arXiv:2312.07591v2](https://arxiv.org/abs/2312.07591v2) · [Pokora, arXiv:2608.05662](https://arxiv.org/abs/2608.05662)
