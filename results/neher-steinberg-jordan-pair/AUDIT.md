# Independent audit of Row 175 (`ARXM-30122`)

All five gates passed for `Conjectures.NeherSteinbergJordanPair` on 2026-11-30.

| Gate | Verdict | Evidence |
|---|---|---|
| 1. Mathematical faithfulness | **PASS** | The prior audit checked the strict Jordan pair identities over every commutative scalar extension, the coordinate identification with the base pair and its preservation of `Q` and `T`, and the Steinberg presentation against Neher §2.7. |
| 2. Strength and non-vacuity | **PASS** | The rank-two fully idempotent division grading has a two-dimensional short root space over its exact centroid $\mathbb{F}_2$. The presented Steinberg group is perfect and has an explicit nonsplit central extension. |
| 3. Independent Lean verification | **PASS** | Tincan jobs `2b37ab7ef227d986167d110b` (`ash`) and `83883fbea5a93958df3826ea` (`mickeyd`) returned `rc=0` with zero diagnostics. All 18 audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The three subsequent Lean edits are citation corrections in doc comments. |
| 4. Companion artifacts | **PASS** | Direct multiplication confirms both signed matrix equalities in the $\omega$ case at [paper.tex:290](paper.tex#L290), in agreement with Lean's `bMat1`. The paper gives Theorem 2.8's irreducible-component rank condition and the strict scalar-extension requirement. Its formal verification section identifies the Lean checks for existence and surjectivity of $\pi$ and credits the prose and Python checks for the order-16 image and Proof B. The README, Python verifier, and Lean doc comments use the corrected source references. The local verifier with `--skip-lean` reported zero forbidden-token hits, clean Markdown and LaTeX style lint, a passing Python verifier, and zero TeX warnings. |
| 5. Audit record | **PASS** | This record documents the evidence and incorporates all four companion-artifact corrections. |
