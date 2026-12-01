# Independent Audit Report — Row 174 (`ARXM-30107` — Kadets–Kadets / Rodríguez Problem 3.3, Non-Convex Riemann-Sum Limit Set in $c_0$)

- **Auditor:** Independent cross-model read-only audit (`Anthropic/claude-code/claude-opus-5-5`)
- **Date:** 2026-11-30
- **Lean file:** `lean/Conjectures/KadetsRiemannSumNonConvex.lean` (2,974 lines, namespace `KadetsRiemannSumNonConvex`)
- **Result package:** `results/kadets-riemann-sum-nonconvex/`
- **Verdict:** **PASS (all 5 gold-standard gates)**

## Gate Summary

| Gate | Status | Notes |
|---|---|---|
| 1. Mathematical faithfulness of definitions | **PASS** | Checked against the source text of `arXiv:1607.07787v1`, Section 3.1 ("all limits of sequences of Riemann sums of f based on partitions with diameter tending to 0"; Problem 3.3: "Is the set I(f) convex for any bounded function f : [0, 1] → c0?"). `TaggedPartition` encodes $0 = t_0 \le \dots \le t_M = 1$ with tags $\xi_j \in [t_{j-1}, t_j]$; zero-length cells contribute nothing to `riemannSum`, so allowing them adds no loophole. `TaggedPartition.mesh` is the maximum cell length, `riemannSum` is $\sum_j (t_j - t_{j-1}) f(\xi_j)$, and `LimitSet` is exactly the set of limits of $S(f, P_q)$ with $\delta(P_q) \to 0$. `ZeroAtInftyContinuousMap ℕ ℝ` on discrete `ℕ` is $c_0$ with the sup norm. `fSeq` is an explicit construction transported by the isometry `c0CoordEquiv`, and `e1Seq`/`e2Seq` are the genuine unit vectors (`e1Seq_apply`, `e2Seq_apply`). Nothing in the definitions builds in the conclusion. |
| 2. Statement strength & non-vacuity | **PASS** | All 9 main declarations were checked. `fSeq` is bounded by 1, takes values in $c_{00}$, and is measurable for every σ-algebra on $c_0$ (so Borel in particular). It is Bochner integrable on $[0, 1]$ with integral 0 because it vanishes off a countable set. `limitSet_fSeq_eq` gives the exact set $[0, e_1] \cup [0, e_2]$. `not_convex_limitSet_fSeq` is unconditional. `riemannSum_fSeq_dist_midpoint_gt` is a quantitative $> 1/17$ gap with satisfiable hypotheses. The Corollary's hypotheses (`CompleteSpace X`, `T` bounded below by `c > 0`) are satisfied by the identity on $c_0$. |
| 3. Lean integrity & axioms | **PASS** | Zero forbidden tokens anywhere in the file, comments included. An independent Tincan run (`tools/tincan_run.py axioms`, node `mickey17`, `--cpu` slot, `leanprover/lean4:v4.33.1`, 159 s) elaborated the full current source inline. Result: `rc=0`, 0 errors, 0 warnings, 0 info messages beyond the `#print axioms` output. Each of the 9 declarations depends only on `[propext, Classical.choice, Quot.sound]`. |
| 4. Companion artifacts & prose alignment | **PASS** | `verify_result.py --skip-lean` passed every local gate: 0 forbidden tokens, style lint clean, `verify.py -O -W error` printed `ALL CHECKS PASSED`, and `paper.pdf` compiled with 0 TeX warnings. The paper has `\author{Salem Levinstein}`, 0 `\thanks`, and the `.md` files contain 0 disallowed operator macros. The README theorem table and statements match the Lean signatures, including the README's note on 0-indexed exponents (`nExp`/`mExp` $= (2r+6)^2, (2r+7)^2$). |
| 5. Overall verdict | **PASS** | No blocking findings. Non-blocking: add `import Conjectures.KadetsRiemannSumNonConvex` to `lean/Conjectures.lean` at merge time, following repository convention. |
