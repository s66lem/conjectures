# Shortest missionaries-and-cannibals solutions: Spahn–Zeilberger Conjectures 3.1 and 4.1

## Status

- **Problem.** Spahn and Zeilberger count the shortest solutions $a(r,B,d;i)$ of the missionaries-and-cannibals puzzle. The puzzle has $r+i$ missionaries, $i$ cannibals, a boat of capacity $B$ and safety margin $d$ on both banks and in the boat. [Discrete Math. Lett. 11 (2023) 84–90](https://doi.org/10.47443/dml.2022.186), [arXiv:2210.12269](https://arxiv.org/abs/2210.12269)
  - Conjecture 3.1: $a(5,3,1;i)=F_{i+4}$ for $i\ge3$.
  - Conjecture 4.1: $\sum_n a(9,2,0;n)x^n$ equals a printed rational function.
- **Outcome.**
  - **Conjecture 3.1 is proved** for all $i\ge3$. It fails at $i=1,2$, where $a=4$.
  - **Conjecture 4.1 as printed is false.** Its constant term is $-1$, while $a(0)=1$. Restoring the overall sign still gives the wrong sign at $x^7$.
  - **The corrected formula is proved** for all $n$. It is the authors' Maple output, $-(1774224x^7-63279616x^6-54735368x^5+31754164x^4-2667061x^3-736742x^2-6726x-1)/(4x^4-384x^3+337x^2-39x+1)$.
- **Preprint.** [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Summary of proof

When $T=M+C$ satisfies $T=K(B-1)+B$, a rigidity bound makes every shortest solution *tight*. Every forward crossing then carries $B$ people and every return carries one. A bank-swapping symmetry cuts a shortest walk into a short start piece and the rest. A dead-end lemma and interior legality confine the middle states to the band $d\le m-c\le r-d$. There one round trip acts by an $i$-independent operator $T$. Locality replaces both ends by a fixed window model, which gives
$$a(i)=\sum_u V(u)\,(T^{K'-j_0}E)(u).$$

For Conjecture 3.1, $T$ is the Fibonacci operator on $u\in\{1,3\}$. For Conjecture 4.1, $p(T^2)E=0$, where $p$ is the reversed denominator. Finitely many initial terms are checked by memoized exact counts. [Complete proof](PROOF.md)

The same argument, extended with deficiency tracking, proves 103 of the 139 conjectured families in Ekhad's companion output. That result is computational and is not formalized.

## Lean formalization

The module uses Lean 4.33.1 and Mathlib, with all theorems in the namespace `SpahnZeilbergerRiverCrossing`. [Lean source](../../lean/Conjectures/SpahnZeilbergerRiverCrossing.lean)

- **Definitions.** `stateGraph M C B d` is the `SimpleGraph` of legal states joined by one legal crossing. `solutionCount` counts walks from `start` to `goal` of a given length. `minSteps` is `SimpleGraph.dist`, and `shortestCount` is `solutionCount` at `minSteps`.
- **General lemmas.**
  - `rigidity`, `W_succ_tight`: rigidity and tight reduction.
  - `agree`, `agree_loc`: locality.
  - `deadEnd`, `legal_interior`: confinement.
  - `bandStep`, `Frec`, `F_Titer`: band step and middle iteration.
  - `cut`: cut formula, from `pow_flip` and `pow_symm`.
  - `transfer`: the transfer theorem.
  - `shortest_eq`: identifies `shortestCount` with the tight count when that count is positive.
  - `tab_spec`: memoized evaluation of walk counts.
- **Main results.**
  - `conjecture_3_1`: $a(i)=F_{i+4}$ for $i\ge3$. `conjecture_3_1_boundary` gives the values at $i=1,2$.
  - `conjecture_4_1_corrected`: $A(x)\,D(x)=N(x)$ in $\mathbb Z[[x]]$.
  - `conjecture_4_1_printed_false`, `conjecture_4_1_printed_ne`: the printed formula is false.
  - `conjecture_4_1_sign_restored_ne`: restoring the sign fails at $x^7$.

## Computational verification

From the repository root, run `python -O -W error results/spahn-zeilberger-river-crossing/verify.py`. The standard-library script runs in under a second. It checks:
- the transfer formula against breadth-first search;
- the positivity certificate;
- Conjecture 3.1 on $3\le i<33$, and the corrected Conjecture 4.1 on $0\le n<43$;
- the printed formula's mismatches at $n=0$ and $n=7$;
- confinement on the BFS geodesic DAG;
- the window vectors and initial values used in the Lean file.

[Verifier](verify.py)
