# Isaev’s associated forms

Row 191 (`ARXM-30084`) concerns Open Problems 5.1 and 5.5 of A. V. Isaev’s *Associated forms: current progress and open problems*. [arXiv:1803.04005v1](https://arxiv.org/abs/1803.04005v1)

For all $n\ge2$ and $d\ge3$, the least exponent $p$ for which $\Delta^p\Phi$ extends polynomially is $1$. The associated form of a tuple of $n$ degree-$(d-1)$ forms likewise has a simple pole along the resultant. At a smooth discriminant point, the extension of $\Delta\Phi$ is a nonzero multiple of the $n(d-2)$-th power of evaluation at the unique node. The paper gives the scalar in terms of the discriminant derivative and the affine Hessian. The affine zero locus of the extension is the singular discriminant, the union of the cuspidal and two-node closures. The two-node closure is empty for binary cubics. [Paper](paper.pdf) · [TeX](paper.tex)

## Scope

- Lean uses Mathlib’s homogeneous polynomial submodules, Jacobian ideals, and linear duals. It checks the normalized-dual uniqueness argument, the Euler Jacobian identity, Euler–Jacobi vanishing for split univariate polynomials and products of simple root sets, the lacunary noncancellation bound, and the norm adjugate identities. For binary cubics it computes the Sylvester resultant and normalized dual, verifies an explicit simple-pole pencil and the Veronese boundary coefficient, and proves equality of the two zero loci. [Lean source](../../lean/Conjectures/IsaevAssociatedForms.lean)
- The general projective resultant, global residue, and discriminant incidence arguments are in the paper. [Paper](paper.pdf)
- The stdlib verifier checks selected binary and ternary cases over the rationals and sample leading terms using truncated Laurent arithmetic over $\mathbb F_{1000003}$, including $(n,d)=(5,4),(6,3)$ and nongradient tuples. Run `python -O -W error verify.py`. [Verifier](verify.py)
