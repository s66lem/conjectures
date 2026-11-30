# Maximum strong diameter of products of cycles exceeds $mn$

## Status

- **Problem.** Zhou and Li conjecture $\mathrm{SDIAM}(C_n\,\square\,C_m)=mn$ for $m\ge n\ge3$ with $m$ even (Conjecture 4.1) and $\mathrm{SDIAM}(C_n\boxtimes C_m)=mn$ for $m,n\ge3$ (Conjecture 4.3). [J. Combin. Math. Combin. Comput. 125 (2025) 165–184, §4](https://doi.org/10.61091/jcmcc125-12)
- **Outcome.**
  - **Conjecture 4.1 is false in every case.** $\mathrm{SDIAM}(C_n\,\square\,C_m)\ge mn+1$ for all $n,m\ge3$.
  - **Conjecture 4.3 is false** for every $n\ne m$ and every even $n=m$. In those cases $\mathrm{SDIAM}(C_n\boxtimes C_m)\ge mn+1$.
  - The smallest counterexamples are $C_3\,\square\,C_4$ and $C_3\boxtimes C_4$, each with $\mathrm{SDIAM}=13>12$.
- **Open.** The case $C_n\boxtimes C_n$ with $n$ odd is not covered. Conjecture 4.2 ($m$ odd, value $mn+1$) is not refuted.
- **Preprint.** [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Summary of proof

Take a Hamiltonian path $p_0,\dots,p_{N-1}$ with non-adjacent ends. Orient path edges forwards and every other edge towards its lower-index end. Two edges joining $p_0$ and $p_{N-1}$ back to the path make this orientation strong. A strongly connected subdigraph containing $p_0$ and $p_{N-1}$ must contain every path arc, since each prefix of the path is left only through its last path arc. It also needs one arc out of $p_{N-1}$ and a different arc into $p_0$. This gives $\mathrm{sd}(p_0,p_{N-1})\ge N+1$.

For $C_n\,\square\,C_m$, a shifted boustrophedon snake works for all $n,m\ge3$. For $C_n\boxtimes C_m$, use the same snake when one side is even and the other is at least $4$. Otherwise use a row-by-row spiral when the sides differ by at least $2$, and one explicit path for $3\times4$. [Complete proof](PROOF.md)

## Lean formalization

The module uses Lean 4.33.1 and Mathlib. It defines orientations, strongly connected subdigraphs, $\mathrm{sd}$, $\mathrm{sdiam}$ and $\mathrm{SDIAM}$. The products are built from Mathlib's `cycleGraph`. All theorems are in the namespace `ZhouLiStrongDiameterTorus`. [Lean source](../../lean/Conjectures/ZhouLiStrongDiameterTorus.lean)

- `cut_lemma` and `HamPath.SDIAM_ge` prove the general $N+1$ lemma.
- `cartTorus_SDIAM_ge`, `zhouLi_conj41_false` and `zhouLi_conj41_not` cover Theorem A and Conjecture 4.1.
- `strongTorus_SDIAM_ge`, `zhouLi_conj43_false` and `zhouLi_conj43_not` cover Theorem B and Conjecture 4.3.
- `cartTorus_three_four` and `strongTorus_three_four` prove $\mathrm{SDIAM}\ge13$ for the $3\times4$ cases.

## Computational verification

From the repository root, run `python -O -W error results/zhou-li-strong-diameter-torus/verify.py`. The standard-library script rebuilds the Lean numberings for $3\le n,m\le10$. For each one it checks the lemma's hypotheses and that the orientation is strong. It also checks that returning from $p_{N-1}$ to $p_0$ needs two non-path arcs. For both $3\times4$ products it computes $\mathrm{sd}=13$ by brute force. [Verifier](verify.py)
