# Sum-equals-product blocks over $\mathbb{Z}_n$: the square-free case $c = -1$ (Bialostocki–Oles)

## Status

- **Problem:** A. Bialostocki and V. Oles, *On generalizing the van der Waerden theorem to some symmetric functions*, *INTEGERS* **26** (2026) #A25 ([PDF](https://math.colgate.edu/~integers/aa25/aa25.pdf), [arXiv:2502.07921v2](https://arxiv.org/abs/2502.07921v2)). For $F_c = \{(b_1,\dots,b_l) \mapsto \sum b_i + c\prod b_i : l \ge 2\}$ over $\mathbb{Z}_n$, $F_c$ is *$m$-vanishing* if every infinite sequence over $\mathbb{Z}_n$ contains $m$ consecutive blocks $B_1, \dots, B_m$ of a common length $l > 1$ with $f^{(l)}(B_1) = \dots = f^{(l)}(B_m) = 0$. The paper classifies $F_{-1}$ for all $n$ "excluding only the case where $n$ is square-free" (abstract and Section 4). It does not decide whether $F_{-1}$ is 1-vanishing even for $n = 6$.
- **Outcome:** **Resolved.** For $c = -1$ a block vanishes iff its sum equals its product (a *bad block*). Let $n > 1$ be square-free with $\omega(n)$ prime factors.
  - $\omega(n) = 1$: $F_{-1}$ is vanishing (paper, Theorem 4).
  - $\omega(n) = 2$: $F_{-1}$ is 1-vanishing but not $m$-vanishing for any $m \ge 2$.
  - $\omega(n) \ge 3$: $F_{-1}$ is not $m$-vanishing for any $m \ge 1$. This holds for every $n$ with at least three distinct prime factors, square-free or not.
- **Full classification of $F_{-1}$** (with the paper's Theorem 4, prime powers, and Theorem 5, $pq^2 \mid n$): for $n > 1$, $F_{-1}$ is vanishing iff $n$ is a prime power; it is 1-vanishing but not 2-vanishing iff $n = pq$ with $p \ne q$ primes; otherwise it is not 1-vanishing.
- **Lean 4 formalization:** [`lean/Conjectures/BialostockiOlesZeroSumProduct.lean`](../../lean/Conjectures/BialostockiOlesZeroSumProduct.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`). It covers the $\omega(n) = 2$ and $\omega(n) \ge 3$ cases; the prime-power case is the paper's Theorem 4 and is not formalized here.
- **Python verification:** [`verify.py`](verify.py), standard library only.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Lean theorems

| Theorem | Statement |
|---|---|
| `semiprime_one_vanishing` | $p \ne q$ primes: every sequence over $\mathbb{Z}_{pq}$ has a bad block. |
| `semiprime_not_two_vanishing` | $p \ne q$ primes: $F_{-1}$ is not 2-vanishing over $\mathbb{Z}_{pq}$. |
| `semiprime_not_m_vanishing` | The same for every $m \ge 2$. |
| `semiprime_witness` | If $b \equiv -1 \pmod p$ and $b \equiv 0 \pmod q$, the sequence $1, b, 1, b, \dots$ has no two consecutive equal-length bad blocks. |
| `three_primes_not_one_vanishing` | $\lvert \mathrm{primeFactors}(n) \rvert \ge 3$: $F_{-1}$ is not 1-vanishing over $\mathbb{Z}_n$. |
| `three_primes_not_m_vanishing` | The same for every $m \ge 1$. |
| `not_one_vanishing_of_coprime_triple` | $A, B, C > 1$ pairwise coprime, $C$ odd: not 1-vanishing over $\mathbb{Z}_{ABC}$. |
| `periodThree_word_no_bad_block` | For divisors $A, B, C > 1$ of $n$ with $C$ odd, a sequence with residues $(1,0,-1)$ mod $A$, $(1,-1,0)$ mod $B$, $(1,1,-2)$ mod $C$ (period 3) has no bad block. |
| `squarefree_c_neg_one_classification` | $n$ square-free, $\omega(n) \ge 2$, $m \ge 1$: $F_{-1}$ is $m$-vanishing iff $\omega(n) = 2$ and $m = 1$. |
| `squarefree_c_neg_one_not_vanishing` | $n$ square-free, $\omega(n) \ge 2$: $F_{-1}$ is not vanishing. |
| `not_isMVanishing_of_dvd` | Divisor reduction: if $d \mid n$ and $F_{-1}$ is not $m$-vanishing mod $d$, it is not $m$-vanishing mod $n$. |

### Definitions

- `blockSum a i L` and `blockProd a i L` are the sum and product of `a i, …, a (i + L - 1)`; `fC c a i L` is $\sum + c\prod$ on that block.
- `IsMVanishingC n c m` is the paper's definition: every `a : ℕ → ZMod n` has `i` and `L ≥ 2` with `fC c a (i + r * L) L = 0` for all `r < m`. `IsVanishingC n c` means `IsMVanishingC n c m` for all `m ≥ 1`.
- `IsBadBlock a i L` is `2 ≤ L ∧ blockSum a i L = blockProd a i L`. `IsMVanishing n m` is the same definition phrased with bad blocks; `isMVanishingC_neg_one_iff` proves the two agree for `c = -1`.
- Sequences start at index `0` instead of `1`, which does not change the definition.

## Computational checks

`python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 15 s. It checks:

- the period-3 word avoids bad blocks for all 452 ordered triples of distinct primes $\le 23$ ($C$ odd), 4 moduli with 4–6 prime factors and 5 pairwise-coprime composite triples (exact finite-state cycle check);
- the word $1, b, 1, b, \dots$ has no two consecutive bad blocks for all 56 ordered pairs of distinct primes $\le 19$ (lengths up to $4n^2$, covering the period of sums and products);
- a finite-bound version of the 1-vanishing proof returns a valid bad block for 138 random, unit-only and sparse-zero words with $n \in \{6, 10, 15, 14, 21, 35\}$;
- for $n = 6$, an exhaustive suffix-state search shows the longest word without a bad block has length 19.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): standalone verifier.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
