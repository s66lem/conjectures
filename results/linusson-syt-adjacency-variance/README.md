# Linusson–Potka–Sulzgruber, Conjecture 6.8

Let $H$ count pairs of horizontally adjacent cells with entries $k,k+1$ from left to right, and let $V$ count the corresponding pairs from top to bottom. Under the uniform distribution on standard Young tableaux of the ordinary square $(n)^n$, for $n\ge1$,

$$
\mathrm{Var}(H)=\mathrm{Var}(V)=n-1.
$$

Under the uniform distribution on shifted standard Young tableaux of $\Delta_n=(n-1,n-2,\dots,1)$, for $n\ge3$,

$$
\mathrm{Var}(H)=\mathrm{Var}(V)=n-3.
$$

The size restriction in the shifted formula starts at the first nonnegative value of $n-3$. The single-cell shape $\Delta_2$ has variance zero.

Svante Linusson, Samu Potka and Robin Sulzgruber, *On random shifted standard Young tableaux and 132-avoiding sorting networks*, Algebraic Combinatorics **3**(6) (2020), 1231–1258, Conjecture 6.8, p. 1254. [DOI](https://doi.org/10.5802/alco.133) · [arXiv:1804.01795](https://arxiv.org/abs/1804.01795)

Removing the largest entries gives recurrences for the first, second factorial and mixed moments of the per-column adjacency counts. The second factorial moment includes a correction for consecutive triples along the shifted diagonal. Reflection pairs the correction terms across columns. Transposition equates the two second-corner counts of the ordinary square, and anti-transposition with label complement exchanges horizontal and vertical adjacencies in both families.

## Lean declarations

In namespace `LinussonSYTAdjacencyVariance`, [the Lean file](../../lean/Conjectures/LinussonSYTAdjacencyVariance.lean) gives the following declarations.

| Declaration | Statement |
| --- | --- |
| `square_variance` | Both variances equal $n-1$ on `board false (n - 1)`, for $n\ge1$. |
| `shifted_staircase_variance` | Both variances equal $n-3$ on `board true (n - 2)`, for $n\ge3$. |
| `thmA`, `thmA2` | The ordinary factorial moment and shifted second factorial moment identities. |
| `thmA1`, `lemB`, `moments_of` | The first moment, mixed moment, and expansion of the total moments. |

The variance is an exact rational given by the finite uniform average of the squared statistic minus the square of its finite uniform average. The board arguments are the largest zero-based column indices.

## Files

- [Mathematical proof](PROOF.md)
- [Standalone verifier](verify.py), run with `python -O -W error verify.py`. Enumerates tableaux of small ordinary and shifted diagrams to compare moment sums and uses an independent exact dynamic program for the variances.
- [Paper source](paper.tex) and [compiled paper](paper.pdf)
