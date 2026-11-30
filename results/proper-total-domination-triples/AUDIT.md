# Independent Adversarial Audit — Row 68 (Chartrand–Salehi–Zhang Problem 3.1)

- **Auditor:** Independent read-only cross-model review (`claude-sonnet-5-5`, effort `high`)
- **Date:** 2026-11-27
- **Target:** `lean/Conjectures/ProperTotalDominationTriples.lean`, `results/proper-total-domination-triples/{README.md, PROOF.md, verify.py, paper.tex}`
- **Verdict:** **PASS** on spec faithfulness, mathematical soundness, and (after fixes) documentation consistency.

## Summary of Checks

1. **Build and axioms (`PASS`):** Remote Tincan build (`leanprover/lean4:v4.33.1`, Mathlib) `rc=0`; `#print axioms ProperTotalDominationTriples.problem_3_1_resolved` gives exactly `[propext, Classical.choice, Quot.sound]`; 0 forbidden tokens.
2. **Spec faithfulness (`PASS`):** `sigma`, `IsTotalDominating`, `IsProperTotalDominating`, `RealizesTriple`, `IsRealizable` match the paper's definitions. `G.Connected` forces a nonempty vertex type, and pt-dominating witnesses of sizes $b$ and $c$ are asserted explicitly, so there is no vacuity loophole. `problem_3_1_resolved` covers the four exceptional triples and all $5 \le a \le b \le c$, a superset of the region in Problem 3.1.
3. **Constructions (`PASS`):** The σ formulas and forcing arguments for $O(k)$, $H(k,p,q)$, $\mathrm{Ev}(k,p,q)$, $J(3,k)$ were re-derived by hand. Exceptional edge lists agree across `PROOF.md`, `verify.py`, and the source notes. The dispatcher covers every $a \ge 5$. The full characterization uses Theorem 1.3 and §3 of the paper for $a \le 4$.
4. **Doc consistency (`PASS` after fixes):** Stale Lean status in `README.md` and a stale theorem name in `PROOF.md` were corrected.

`python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`).
