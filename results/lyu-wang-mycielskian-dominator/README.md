# Negative solution of Lyu–Wang–Wang Problem 6.2

Y. Lyu, C. Wang and C. Wang, *On dominator coloring in Mycielskian graphs*, *Australasian Journal of Combinatorics* **95**(1) (2026), 172–189, [p. 188](https://ajc.maths.uq.edu.au/download/95/ajc_v95_p172.pdf), Problem 6.2, asks whether the iterated Mycielskian satisfies

$$
\chi_d(G)+2k-1\le\chi_d(\mu^k(G))\le\chi(G)+2k .
$$

Both inequalities fail. For every $m\ge3$ and $k\ge0$,

$$
\chi_d(\mu^k(K_m))=m+k,
$$

so the lower inequality fails for every $k\ge2$. The smallest case is $\chi_d(\mu^2(K_3))=5<6$. The upper inequality fails for every $k\ge1$. For the connected bipartite path,

$$
\chi_d(\mu^k(P_{6k+9}))\ge2k+3>\chi(P_{6k+9})+2k .
$$

The edgeless graph $\overline{K_{2k+1}}$ gives $\chi_d\ge2k+2>1+2k$. For $k=1$, $\chi_d(\mu(P_5))=5>4$.

The lower bound uses a colouring property that survives the Mycielskian step and adds one colour per step, together with Mycielski's bound $\chi(\mu(H))\ge\chi(H)+1$. The upper bound uses a projection of $\mu^k(G)$ onto $G$. It maps closed neighbourhoods of original vertices into closed neighbourhoods in $G$, so a 2-packing of size $r$ forces $\chi_d(\mu^k(G))\ge r$.

## Lean theorems

All results are in [`LyuWangMycielskianDominator.lean`](../../lean/Conjectures/LyuWangMycielskianDominator.lean). Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement |
|---|---|
| `p2_step` | A $P2(a)$ $c$-colouring of $H$ lifts to a $P2(a)$ $(c+1)$-colouring of $\mu(H)$ |
| `dominatorChromaticNumber_iterMyc_complete_le` | $\chi_d(\mu^k(K_m))\le m+k$ for $m\ge3$ |
| `chromaticNumber_mycielskian_ge` | $\chi(\mu(H))\ge\chi(H)+1$ |
| `dominatorChromaticNumber_iterMyc_complete_eq` | $\chi_d(\mu^k(K_m))=m+k$ for $m\ge3$, $k\ge0$ |
| `lower_bound_false` | $\chi_d(\mu^k(K_m))<\chi_d(K_m)+2k-1$ for $m\ge3$, $k\ge2$ |
| `mu2_K3` | $\chi_d(\mu^2(K_3))=5$ and $\chi_d(K_3)=3$ |
| `closedNbhd_proj` | $y\in N_{\mu^k(G)}[x]$ implies $\pi(y)\in N_G[x]$ |
| `twoPacking_le_dominator` | A 2-packing of size $r$ in $G$ gives $\chi_d(\mu^k(G))\ge r$ |
| `upper_bound_false_connected` | $P_{6k+9}$ is connected, $\chi=2$, $\{3j\}$ is a 2-packing, and $\chi_d(\mu^k(P_{6k+9}))\ge2k+3>2+2k$ |
| `upper_bound_false_empty` | For $k\ge1$, $\chi(\overline{K_{2k+1}})=1$ and $\chi_d(\mu^k(\overline{K_{2k+1}}))\ge2k+2$ |
| `problem_6_2_false` | The two-sided inequality fails for some graph on $\mathrm{Fin}\,n$ with $k\ge1$ |

Lean does not cover the $P_5$, $k=1$ example. [`PROOF.md`](PROOF.md) proves it by hand, and [`verify.py`](verify.py) checks it exhaustively.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors or warnings.
- **Python.** `python -O -W error verify.py` runs in about one second with no dependencies. It checks:
  - the $\mu^2(K_3)$ certificate and $\chi(\mu^2(K_3))=5$;
  - the lifting lemma on $K_3$ through $K_6$ for $k\le4$ and on every labelled graph with at most four vertices;
  - $\chi_d(\mu(P_5))=5$ and $\chi_d(\mu(\overline{K_3}))=5$, both exhaustively;
  - the projection lemma and the disjoint neighbourhoods in $\mu^k(P_{6k+9})$ for $k\le3$.
- **Paper.** [`PROOF.md`](PROOF.md) and the [preprint](paper.pdf).

Zenodo DOI pending.
