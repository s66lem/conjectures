# Counterexamples to Bera–Paul–Subramanian’s stepwise irregular degree-sequence conjecture

## Status

- **Conjecture.** Conjecture 1 of S. Bera, P. Paul and K. G. Subramanian, “Some properties of stepwise irregular graphs,” *Electronic Journal of Graph Theory and Applications* **14**(1) (2026), 215–230, p. 223, proposes sufficient conditions on degree multiplicities for a stepwise irregular realization. [Article 1077](https://doi.org/10.5614/ejgta.2026.14.1.14)
- **Outcome.** **Disproved.** Two sequences of order 13 satisfy every hypothesis and have no realization, even allowing disconnected graphs. Both belong to infinite families. A third counterexample has minimum degree 2. Under the paper’s connected convention, a six-vertex sequence already fails.
- **Preprint.** [PDF](paper.pdf) · [LaTeX source](paper.tex). Zenodo DOI pending.
- **Audit.** [AUDIT.md](AUDIT.md) — **PASS** (cross-model line-by-line review; post-repair `ash` build `rc=0`, all 6 public theorems verified on standard axioms only).

## Counterexamples

| Sequence | Obstruction |
|---|---|
| $A_k=\{4^{4k},3^{5k},2^k,1^{3k}\}$ | The $3k$ leaves require more than the $2k$ available incidences at degree 2. |
| $B_k=\{5^{4k},4^{5k},3,2^2,1\}$ | Degree 5 uses every incidence at degree 4. The degree-3 vertex then has only two possible neighbors. |
| $C=\{5^5,4^6,3,2^2\}$ | Degree 5 requires 25 incidences at degree 4, where there are only 24. |
| $D=\{2^2,1^4\}$ | Six vertices and four edges preclude connectedness. The disjoint union of two three-vertex paths realizes the sequence. |

Both families work for every $k\ge1$. Family $B_k$ also satisfies $n_1\le n_2$ and the consecutive-level balance equations with nonnegative edge counts $(1,3,0,20k)$. [Complete proof](PROOF.md)

## Verification

Lean 4 v4.33.1 and Mathlib verify the following theorems in the namespace <code>StepwiseIrregularDegreeSeq</code>. Each theorem includes the conjecture’s hypotheses and the failure of the stated realization. [Lean source](../../lean/Conjectures/StepwiseIrregularDegreeSeq.lean)

| Theorem | Statement |
|---|---|
| <code>family_A</code>, <code>counterexample_A</code> | Family $A_k$ for every $k\ge1$ and the order-13 instance $A_1$. |
| <code>family_B</code>, <code>counterexample_B</code> | Family $B_k$ for every $k\ge1$ and the order-13 instance $B_1$. The family theorem also verifies the leaf inequality and the layer equations. |
| <code>counterexample_C</code> | Nonexistence for $C$ with minimum degree 2. |
| <code>connected_counterexample</code> | Nonexistence of a connected stepwise irregular realization of $D$. |

The standard-library Python verifier exhausts positive-degree sequences satisfying the hypotheses. All 29 sequences of order $n\le12$ have a possibly disconnected realization. At $n=13$, exactly $A_1$ and $B_1$ fail among 12 candidates. Python also verifies the connected minimum of 6 and cross-checks the decision procedure against all labelled graphs through order 6. Run <code>python -O -W error verify.py</code> from this directory. [Verifier](verify.py)
