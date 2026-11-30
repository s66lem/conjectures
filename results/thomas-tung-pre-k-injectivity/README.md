# Thomas–Tung Conjecture 6.1 (non-injectivity of $\mathrm{pre}_k$)

**Outcome: Proved for all $k \ge 4$ ($k = 3$ open).** The proof is formalized in Lean 4 with Mathlib.

## Statement

For a partition $\lambda$ with parts $\lambda_1, \dots, \lambda_\ell$, $\mathrm{pre}_k(\lambda)$ is the multiset
$\{\prod_{i\in A}\lambda_i : |A| = k\}$ over $k$-element index sets, and $P_{>k}(n)$ is the set of partitions of $n$ with
more than $k$ parts. Conjecture 6.1 of Thomas and Tung asserts that for each $k \ge 3$ there is $M_k$ such that
$\mathrm{pre}_k$ is not injective on $P_{>k}(n)$ for all $n \ge M_k$.

## Result

For every $k \ge 4$ and every $n \ge M_k$ there are distinct $\lambda, \mu \in P_{>k}(n)$, both of length $2k$, with
$\mathrm{pre}_k(\lambda) = \mathrm{pre}_k(\mu)$. Explicitly $M_4 = 22373$ and $M_{j+5} = S_jT_j + 1$ with
$w_j = 1260j^2 + 150127j + 20994$, $S_j = 119 + j + w_j$, $T_j = 188w_j + 1260w_jj + 1260$ (so $M_5 = 83356910917$).

The base multisets $\alpha = \{18,28,28,45\}$ and $\gamma = \{20,21,36,42\}$ have equal sum, product and reciprocal sum.
With $\kappa = 1260$ the partitions $\alpha u \cup (\kappa/\gamma)v$ and $\gamma u \cup (\kappa/\alpha)v$ are exchanged by
$x \mapsto \kappa uv/x$, which preserves $\mathrm{pre}_k$ because $k$-subsets of a $2k$-set are permuted by complement.
Both have size $119u + 188v$, and they differ because $5/2$ is not a rational square. The two-coin Frobenius bound
covers every $n > 119 \cdot 188$. For $k \ge 5$ both bases are padded with $k - 5$ ones and one part $w_{k-5}$, chosen so
that the two size coefficients stay coprime.

The case $k = 3$ is not resolved: three-element multisets with equal sum, product and reciprocal sum coincide, so the
construction has no $k = 3$ analogue. A search finds length-6 collisions for every $n \in [1696, 5000]$.

## Artifacts

- [PROOF.md](PROOF.md): complete proof.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): preprint.
- [verify.py](verify.py): standalone check (`python -O -W error verify.py`), including brute-force $\mathrm{pre}_k$
  comparisons for $k \le 7$ and every $n \in [22373, 24372]$ for $k = 4$.
- [ThomasTungPreKInjectivity.lean](../../lean/Conjectures/ThomasTungPreKInjectivity.lean): Lean 4 proof using only the
  standard axioms `propext`, `Classical.choice`, `Quot.sound`.

| Statement | Lean declaration |
| --- | --- |
| $\mathrm{pre}_k$ equals the index-set definition; invariant under reordering | `pre_eq_indexed`, `pre_reindex` |
| Flip lemma | `pre_flip` |
| Complement duality $\mathrm{pre}_k(\alpha u \cup (\kappa/\gamma)v) = \mathrm{pre}_k(\gamma u \cup (\kappa/\alpha)v)$ | `pre_complement_eq` |
| Base partitions are distinct | `base_distinct` |
| $k = 4$, $n \ge 22373$, length 8 | `not_injective_pre4_of_ge` |
| All $k \ge 4$, explicit threshold `M k` | `not_injective_pre_of_ge`, `M_four` |
| Conjecture 6.1 for $k \ge 4$ | `thomas_tung_conjecture_6_1_ge_four`, `pre_not_injOn` |

Partitions are Mathlib's `Nat.Partition n`, and `pre k` acts on the multiset of parts through `Multiset.powersetCard`.

## Source

- R. Thomas and K. Tung, *Injectivity of Symmetric Polynomial Maps on Partitions*, Enumerative Combinatorics and
  Applications **7**:1 (2027), #S2R4, Conjecture 6.1. [doi:10.54550/ECA2027V7S1R4](https://doi.org/10.54550/ECA2027V7S1R4) ·
  [arXiv:2606.19796](https://arxiv.org/abs/2606.19796)
