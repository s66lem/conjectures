# Nilpotent direct summands of apportionable matrices

Zenodo DOI pending

Question 3.3 of Baker, Curtis, Miller and Pungello asks whether an apportionable complex matrix $A$ remains apportionable after adjoining a nilpotent Jordan block $J_m(0)$. The construction in [PROOF.md](PROOF.md) gives an affirmative answer for every positive order of $A$ and every $m\ge1$.

| Lean theorem in `BakerCurtisApportionment` | Hypotheses | Conclusion |
| --- | --- | --- |
| `apportionmentConst_directSum_jordanNilp` | $A\ne0$, $\kappa\in\mathcal K(A)$, $m\ge1$ | $\kappa\in\mathcal K(A\oplus J_m(0))$ |
| `question_3_3` | $A$ apportionable, $m\ge1$ | $A\oplus J_m(0)$ is apportionable |
| `apportionable_directSum_jordanBlocks` | $A$ apportionable, each $m_t\ge1$ | $A\oplus\bigoplus_t J_{m_t}(0)$ is apportionable |
| `apportionmentConst_directSum_jordanBlocks` | $A\ne0$, $\kappa\in\mathcal K(A)$, each $m_t\ge1$ | $\kappa\in\mathcal K(A\oplus\bigoplus_t J_{m_t}(0))$ |

The proof replaces one index of a uniform representative by a larger unimodular matrix. A Jordan-chain basis gives the similarity explicitly. The extension to arbitrary complex nilpotent summands uses Jordan normal form.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean source](../../lean/Conjectures/BakerCurtisApportionment.lean)

## Verification

Run `python -O -W error verify.py` in this directory. The verifier uses exact Eisenstein-integer arithmetic to check gadgets through $m=24$, the cyclic inverse and its uniform conjugate for $2\le m\le24$, explicit change-of-basis matrices for sample blow-ups, and an iterated example.

**Source.** D. R. Baker, B. A. Curtis, J. Miller and H. Pungello, “Matrix apportionment: General cases and apportionment constants,” *Electronic Journal of Linear Algebra* **42** (2026), 708–729, Question 3.3, p. 714. [arXiv:2508.21297](https://arxiv.org/abs/2508.21297)
