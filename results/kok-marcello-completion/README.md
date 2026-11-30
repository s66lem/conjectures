# Resolution of Kok's Conjecture 1 on Marcello's completion

J. Kok, *Marcello's completion of graphs*, Open J. Discrete Appl. Math. **8**(3) (2025) 48–58,
doi:[10.30538/psrp-odam2025.0122](https://doi.org/10.30538/psrp-odam2025.0122), Conjecture 1
(Conjecture 5.1 of [arXiv:2507.02015](https://arxiv.org/abs/2507.02015)), states:

> (a) A non-complete, connected graph $G$ with at most one pendent vertex and which has
> $\sum_{0<\deg_G(v_i)<n-1}\deg_G(v_i)+|E(G)|>\frac{n(n-1)}{2}$ has $\varpi(G)=1$.
> (b) A non-complete, connected graph $G$ with at most one pendent vertex and which has
> $\sum_{0<\deg_G(v_i)<n-1}\deg_G(v_i)+|E(G)|=\frac{n(n-1)}{2}$ has $\varpi(G)=1$ or $2$.

Here $\varpi(G)=\mu(G)$ is the least number of global iterations of Marcello's completion
(Definition 1 of the paper) needed to reach $K_n$. In one iteration each vertex $v$ with
$0<\deg v<n-1$ adds, in turn, at most $\deg v$ edges to its current non-neighbours. Write
$S(G)$ for the sum in the conjecture and $N=\binom n2$.

**Part (a) is false and part (b) is true.**

- **Exact criterion.** $\mu(G)=1$ if and only if
  $e_{\overline G}(A)\le\sum_{v\in A}\deg_G v$ for every vertex set $A$. This is Hakimi's
  bounded-indegree orientation theorem applied to the complement.
- **Counterexample to (a).** $G_7$ with edges $04,06,15,16,25,26,36,46$ is connected, has one
  pendant vertex and $S=24>21$, but $U=\{0,\dots,5\}$ spans $12$ missing edges against
  capacity $11$, so $\mu(G_7)=2$.
- **Pendant-free family.** For every $n\ge10$, take a clique on $\{6,\dots,n-1\}$, an independent
  set $\{0,\dots,5\}$, and join $0,1,2$ to $6,7$ and $3,4,5$ to $8,9$. This graph is connected,
  has minimum degree $2$, satisfies $S-N=a^2-7a+21>0$ with $a=n-6$, and has $\mu=2$.
- **(b) in a stronger form.** Every non-complete graph with $S(G)\ge N$ has $\mu(G)\le2$, with no
  connectivity or pendant hypothesis.
- **Sharpness.** At $S=N$, the cycle $C_7$ has $\mu=1$ and the 9-vertex graph with edges
  $06,08$ and $i7,i8$ ($1\le i\le5$), which has one pendant vertex, has $\mu=2$.

The proofs are in [`PROOF.md`](PROOF.md) and the [preprint](paper.pdf).

## Lean theorems

All results are in
[`KokMarcelloCompletion.lean`](../../lean/Conjectures/KokMarcelloCompletion.lean) and depend only
on `propext`, `Classical.choice` and `Quot.sound`. Graphs live on `Fin n`. A global iteration is
formalized twice: `LiteralRound` runs Definition 1 vertex by vertex, and `OneRound` is the
bounded-ownership model. `marcelloNumber G` is `sInf` of the numbers of literal iterations that
reach $K_n$, so the values $1$ and $2$ below also assert that $G$ can be completed.

| Theorem | Statement |
|---|---|
| `literalRound_iff_oneRound` | The literal rule and the ownership model give the same one-iteration outcomes |
| `exists_feasible` | Deficiency form of Hakimi's theorem, from Mathlib's Hall theorem |
| `marcello_one_iff_hakimi` | For $G\ne K_n$: $\mu(G)=1\iff e_{\overline G}(A)\le\sum_{v\in A}\deg v$ for all $A$ |
| `kok_conjecture_1a_false` | `¬ KokConjecture1a`, witnessed by $G_7$ |
| `kok_conjecture_1a_infinite_pendant_free` | For $n\ge10$: `famGraph n` is non-complete, connected, pendant-free, $S>N$, $\mu=2$ |
| `kok_conjecture_1b_strong` | $G\ne K_n$ and $S(G)\ge N$ imply $\mu(G)\in\{1,2\}$ |
| `kok_conjecture_1b` | `KokConjecture1b` |
| `kok_sharpness` | $C_7$: connected, no pendant, $S=21$, $\mu=1$; $G_9$: connected, one pendant, $S=36$, $\mu=2$ |

`two_rounds` is the two-iteration completion behind `kok_conjecture_1b_strong`. Its numeric core
is `split_cases`, proved by `nlinarith` from the product certificates in [`PROOF.md`](PROOF.md).

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages; explicit graphs are
  checked with `decide +kernel`.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in about 25 s.
  It simulates Definition 1 literally for all graphs with $n\le5$, checks the Hakimi criterion
  against brute force for all $32768$ labelled graphs on $6$ vertices, checks $G_7$, the family
  for $10\le n\le80$, $C_7$ and $G_9$, runs the two-round completion on $32602$ graphs with
  $S\ge N$, and checks the numeric lemma.

Zenodo DOI pending.
