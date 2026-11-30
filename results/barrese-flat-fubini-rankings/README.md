# Flattened Fubini rankings: Conjectures 4.3 and 4.4 of Barrese–Elder–Harris–Simpson

**Status:** Both printed conjectures are false because of index shifts. The corrected statements are proved, together with an exact bivariate generating function for $s(n,m)$. Everything is formalized in Lean 4 ([`lean/Conjectures/BarreseFlatFubiniRankings.lean`](../../lean/Conjectures/BarreseFlatFubiniRankings.lean)).

## Source

K. Barrese, J. Elder, P. E. Harris, A. Simpson, *Enumerating flat Fubini rankings*, Art Discrete Appl. Math., accepted manuscript 1883 (May 2026); [arXiv:2504.06466](https://arxiv.org/abs/2504.06466).

$s(n,m)$ is the number of Fubini rankings of length $n$ whose runs (maximal strictly increasing factors) have strictly increasing leading terms and which have $m$ runs; $s_n = \sum_m s(n,m)$.

> **Conjecture 4.3.** $\sum_{n\ge0} s_n x^n = \sum_{N\ge0} 2^{-(N+1)} \prod_{i=1}^{N}(1+x(1+x)^i)$.
>
> **Conjecture 4.4.** $s(2j+1, j-1) = \sum_{i=0}^{j-1} E_2(2j+1, i)\,2^i$, with $E_2$ the second-order Eulerian numbers (A340556).

The paper also asks for formulas for $s(n,k)$ in general.

## Results

1. **Both printed statements fail.** $s_2 = 1$, but the $x^2$ coefficient of the right side of Conjecture 4.3 is $\sum_N N^2/2^{N+1} = 3$. At $j=2$, $s(5,1) = 1$ but the right side of Conjecture 4.4 is $2$.
2. **Theorem A (bivariate generating function).**
   $$\sum_{n,m} s(n,m)x^ny^m = \sum_{j\ge0}\frac{(xy)^j(1+x)^{\binom j2}}{\prod_{q=1}^{j}\bigl(2-(1+x)^q+xy(1+x)^{q-1}\bigr)} .$$
3. **Corrected Conjecture 4.3.** $\sum_n s_n x^n = 1 + x\,A(x)$ with $A(x) = \sum_j x^j(1+x)^{\binom{j+1}2}/\prod_{i=1}^j(2-(1+x)^i)$, the A338793 series. Equivalently, the printed formula holds with the index of $s$ shifted by one:
   $$s_{n+1} = \sum_{N\ge0} 2^{-(N+1)}\,[x^n]\prod_{i=1}^{N}(1+x(1+x)^i) = \mathrm{A338793}(n).$$
4. **Theorem B (corrected Conjecture 4.4).** For $m\ge1$ the minimum length of a flattened ranking with $m$ runs is $2m-1$, and $s(2m-1,m) = \sum_{i=0}^{m-1}E_2(m-1,i)\,2^i = \mathrm{A112487}(m-1)$. The proof includes a proof of Graham–Knuth–Patashnik (6.44).

Proofs: [`PROOF.md`](PROOF.md). Paper: [`paper.pdf`](paper.pdf).

## Lean theorems

| Statement | Lean name |
|---|---|
| Conjecture 4.3 as printed is false | `conj_4_3_literal_false` |
| Conjecture 4.4 as printed is false | `conj_4_4_literal_false` |
| Theorem A, coefficientwise | `theoremA`, `flatGF_eq`, `coeff_term_eq_zero` |
| Corrected Conjecture 4.3 | `conj_4_3_corrected`, `conj_4_3_corrected_tsum` |
| Theorem B | `theoremB` |
| GKP (6.44) | `gkp_6_44` |
| Run decomposition is the maximal-factor decomposition | `runs_spec` |

The Lean file uses only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Verification

`python -O -W error verify.py` (stdlib only) checks, in exact arithmetic: brute force for $n\le8$ against Table 2 of the paper, Theorem A against the brute force, $s_{n+1} = \mathrm{A338793}(n)$ for $n\le18$, both counterexamples, Theorem B for $m\le10$, and GKP (6.44) for small cases.
