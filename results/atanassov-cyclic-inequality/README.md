# Three strict relaxations of Atanassov’s cyclic inequality

**Zenodo DOI pending**

In *Three versions of an inequality*, Krassimir Atanassov asks on p. 644, “Is it possible to improve or relax the conditions in the three theorems?” The answer is yes in all three cases. [NNTDM **31**(3) (2025), 639–645](https://doi.org/10.7546/nntdm.2025.31.3.639-645)

For positive real entries put $a_{n+1}=a_1$, $P=\prod_{i=1}^n a_i$ and $S=\sum_{i=1}^n 1/[a_i(1+a_{i+1})]$. The source’s inequality (1) is equivalent to $(1+P)S\ge n$.

| Source | Sufficient or exact domain | Lean theorem |
|---|---|---|
| Theorem 1, p. 640 | $n\ge3$ and every $a_i\ge1$, in arbitrary order | `case1_ge_one` |
| Theorem 2, p. 642 | $n\ge3$, every $a_i\le1$ and $\sum_i1/a_i\ge2n$ | `case2_small_ge_three` |
| Theorem 2 in dimension two | For arbitrary positive $a,b$, the inequality holds if and only if $ab\le1$ | `case2_dim_two_iff` |
| Theorem 3, p. 643 | $5\le k<n\le2k-2$, $a_i\le1/i$ for $i\le k$, and $a_i\ge1$ for $i>k$ | `case3_mixed` |

The tuple $(1,3,2,4)$ violates the ordering in Theorem 1. The constant four-tuple $(1/2,1/2,1/2,1/2)$ violates the last two caps in Theorem 2. For Theorem 3, $(1,1/2,1/3,1/4,1/5,1,1,1)$ at $k=5$ has excluded-factor product $1/24$. Each tuple satisfies the corresponding relaxed hypotheses.

| Inclusion or witness | Lean theorem |
|---|---|
| For $n\ge3$, positivity and the original caps imply $\sum_i1/a_i\ge2n$ | `case2_reciprocal_of_caps` |
| Every original mixed input meets the relaxed dimension, positivity, prefix and tail bounds | `case3_original_implies` |
| $(1,3,2,4)$ satisfies the first relaxation and violates the source ordering | `case1_witness` |
| The constant four-tuple with entry $1/2$ satisfies the second relaxation and violates the caps | `case2_witness` |
| The displayed eight-tuple satisfies the third relaxation and has excluded-factor product $1/24<1$ | `case3_witness` |

All theorem names use the namespace `AtanassovCyclicInequality`. [Lean source](../../lean/Conjectures/AtanassovCyclicInequality.lean)

[Proof](PROOF.md) · [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact rational checks](verify.py)
