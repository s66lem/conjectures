# Enumeration of Baxter king permutations

Zenodo DOI pending

Li and Kitaev ask in Problem 2 for the number $K_n$ of Baxter permutations with no adjacent entries differing by one. Let $B_m$ count all length-$m$ permutations avoiding $2\text{-}41\text{-}3$ and $3\text{-}14\text{-}2$. Then $K_0=1$, and for every $n\ge1$,

$$
K_n=B_n+\sum_{m=1}^{n-1}(-1)^{n-m}B_m
\sum_{j=1}^{\min(m,n-m)}2^j\binom{m}{j}\binom{n-m-1}{j-1}.
$$

Here $m$ counts the blocks obtained by cutting at unmarked edges, and $j$ counts blocks of length at least two. Equivalently, if $B(x)=\sum_{m\ge0}B_mx^m$ with $B_0=1$, the ordinary generating function is $B(x(1-x)/(1+x))$. [Original problem, *INTEGERS* **26** (2026), A59, pp. 16–17](https://math.colgate.edu/~integers/aa59/aa59.pdf)

## Lean declarations

Every entry is in the namespace `BaxterKingPermutations`. [Lean source](../../lean/Conjectures/BaxterKingPermutations.lean)

| Declaration | Statement |
| --- | --- |
| `king_iff_bonds_empty` | A permutation is king exactly when its set of bonds is empty. |
| `kingBaxterCount_zero` | $K_0=1$. |
| `marked_inclusion_exclusion` | $K_n$ is the sum of the signs of all marked Baxter permutations of length $n$. |
| `block_lemma` | A monotone consecutive-value inflation is Baxter if and only if its quotient is Baxter. |
| `inflate_isInflation` | The permutation constructed from a quotient, a composition and orientations satisfies the hypotheses of the block lemma. |
| `markedBlockEquiv` | For a fixed composition, cutting a marked Baxter permutation gives its Baxter quotient and orientations, with a two-sided inverse. |
| `markedEquiv` | For $m\le n$, Baxter permutations with $n-m$ marked bonds correspond bijectively to positive $m$-part compositions of $n$, Baxter quotients of length $m$, and orientations of the nonsingleton parts. |
| `kingBaxterCount_formula` | The displayed finite formula for every $n\ge1$, with $B_m$ defined as the cardinality of the Baxter subtype. |

The written proof derives the generating function and cites the classical evaluation of $B_m$. The standalone verifier uses that evaluation to compute the finite formula, checks Li and Kitaev’s printed counts through $n=10$, and independently counts permutations through $n=11$, obtaining $K_{11}=7582$. Run `python -O -W error verify.py` in this directory. [Proof](PROOF.md) · [Paper](paper.pdf) · [Verifier](verify.py)
