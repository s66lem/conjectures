# Independent audit of Row 179 (`ARXM-30050`)

The audit passed all five gates for `Conjectures.AbateNonRecurrentAttractionRate` on 2026-11-30. Gates 1–3 carry forward the prior independent `gpt-6.2-sol` audit. The final check used `--skip-lean` because the Lean file was unchanged after the Tincan run.

| Gate | Verdict | Evidence |
|---|---|---|
| 1. Build, axioms, and forbidden tokens | **PASS** | The independent Tincan run on `ash` returned `rc=0` with zero diagnostics. All 10 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`. The local checker found zero forbidden-token hits. |
| 2. Mathematical fidelity and anti-tautology | **PASS** | The prior review passed the explicit monomial and finite-germ counterexamples to Abate’s OP6 and the projective-degree counterexample to the remark after Favre–Wulcan’s Theorem D. |
| 3. Independent computation | **PASS** | `python -O -W error verify.py` printed `ALL CHECKS PASSED`. The verifier checks the spectral identities, recurrences, explicit iterates, Jacobian determinants, zero-set residuals, Hankel ranks, and Fourier coefficient estimate. |
| 4. Package and LaTeX quality | **PASS** | [README.md](README.md#L51) agrees with [verify.py](verify.py#L152). The verifier checks the two remaining residuals at each of the 66 roots of $z_2^{66}=-1$ with $z_1^2=-z_2^5$ and $z_3=z_2^{14}$. Each root gives two choices of $z_1$, yielding 132 boundary zeros. The README contains zero `\operatorname` occurrences. `verify_result.py --skip-lean` passed all local gates on a temporary copy, with clean style lint and zero TeX warnings. |
| 5. Prior art and attribution | **PASS** | The package identifies Abate’s OP6, credits Gignac–Ruggiero for the dimension-two case, and identifies the remark after Favre–Wulcan’s Theorem D. The paper distinguishes that remark from the Bedford–Kim criterion and cites Hasselblatt–Propp’s earlier non-recurrence examples. |
