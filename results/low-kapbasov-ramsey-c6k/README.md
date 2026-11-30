# Disproof of Low–Kapbasov Conjectures 4.1 and 4.2: $R(C_6^k)=2k+5$ for all $k\ge 6$

R. M. Low and A. Kapbasov, *Diagonal graph Ramsey numbers of even cycles with pendant edges*, *Australasian Journal of Combinatorics* **94**(1) (2026), 221–234 ([PDF](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf)), p. 232, state the following. Here $C_n^k$ is the cycle $C_n$ with $k$ pendant edges at one cycle vertex.

> **Conjecture 4.1.** Let $k\ge 2$ be even. Then $R(C_6^k)=2k+6$.
>
> **Conjecture 4.2.** Let $n\ge 6$ be even and $k\in\mathbb{N}$. Then $R(C_n^k)=R(K_{1,k+n/2})$ if $k\ge n/2$, and $R(C_n^k)=R(C_n)+k$ if $1\le k\le n/2-1$.

We prove
$$
R(C_6^k)=2k+5\qquad\text{for every }k\ge 6 .
$$
For even $k$, $R(K_{1,k+3})=2k+6$. So both conjectures fail for every even $k\ge 6$; Conjecture 4.2 fails at $n=6$. The paper proves $R(C_6^k)\ge 2k+5$ (Theorem 3.6), $R(C_6^k)=2k+5$ for odd $k\ge 3$ (Theorem 3.8) and $R(C_6^2)=10$ (Theorem 3.2).

## Verification and proof scope

| Statement | Lean theorem | Method |
|---|---|---|
| Red $2K_{k+2}$, blue $K_{k+2,k+2}$ has no monochromatic $C_6^k$ ($R(C_6^k)>2k+4$), all $k$ | `not_ramsey_2k_add_4` | Lean |
| Lemma P (red path closes a red $C_6^k$) | `lemma_P` | Lean |
| $R(P_5,P_5)\le 6$ | `ramsey_P5_P5`, `ramsey_P5_P5_finset` | Lean, by hand (no `native_decide`) |
| $K_5$ minus a matching has a Hamiltonian path from every vertex | `ham_path_K5_minus_matching` | Lean |
| Every 2-colouring of $K_{2k+5}$ has a monochromatic $C_6^k$, $k\ge 6$ | `ramsey_2k_add_5` | Lean |
| $R(C_6^k)=2k+5$, $k\ge 6$ | `ramseyC6k_eq_2k_add_5` | Lean |
| $R(K_{1,k+3})=2k+6$, $k$ even | `ramseyStar_eq` | Lean |
| Conjecture 4.1 is false | `conjecture_4_1_false` | Lean |
| Conjecture 4.2 at $n=6$ is false | `conjecture_4_2_false` | Lean |
| $R(C_6^4)=13$ | — | Hand proof for $e\le 2$; SAT for the sub-case $e\ge 3$ |

- **Lean 4.** The [formal proof](../../lean/Conjectures/LowKapbasovRamseyC6k.lean) is self-contained. It proves every step for all $k\ge 6$ by hand and uses no `native_decide`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. A colouring of $K_N$ is a `SimpleGraph (Fin N)` (red) together with its complement (blue). `ramseyC6k k` and `ramseyStar m` are defined as `sInf` of the set of $N$ for which every colouring of $K_N$ contains the monochromatic graph.
- **Computation, not formalized.** For $k=4$, the sub-case with a vertex of monochromatic degree at least 9 was settled by a SAT solver. The encoding has 1,956,300 clauses, and CaDiCaL 1.5.3 returns UNSAT in about 4.6 minutes. The same encoding reproduces $R(C_6^2)=10$ and $R(C_6^3)=11$. With the hand proof for the other cases this gives $R(C_6^4)=13$, but this value is computational. $k=5$ is covered by the paper's Theorem 3.8. The disproofs use only $k\ge 6$.
- **Python.** The [standalone verifier](verify.py) runs in a few seconds. It checks the lower-bound colouring for $k\le 10$ and $R(P_5,P_5)\le 6$ on all $2^{15}$ colourings of $K_6$. It checks Hamiltonian paths in $K_5$ minus a matching, the $K_9$ colouring that makes $k=2$ an exception, and the circulant star colourings. It also stress-tests the theorem on random regular colourings and on 162 structured colourings of $K_{17}$.
- **Paper.** The [proof](PROOF.md) and [preprint](paper.pdf) give the complete argument.

Zenodo DOI pending.
