# Disproof of Kimura–Matsumoto–Sato Conjecture 2.1

K. Kimura, N. Matsumoto and T. Sato, *Note on the eternal domination number of planar graphs and vertex-critical graphs*, *Discrete Math. Lett.* **17** (2026) 45–50, doi:[10.47443/dml.2025.208](https://doi.org/10.47443/dml.2025.208), Conjecture 2.1, states:

> Let $G$ be a vertex-critical triangle-free graph of order $n$. If $|E(G)|\le 2n-3$, then $\gamma_\infty(G)=\theta(G)\iff\gamma_\infty(G-v)=\theta(G-v)$ for any vertex $v\in V(G)$.

Here $\gamma_\infty$ is the eternal domination number in the one-guard-moves model with at most one guard per vertex, $\theta$ is the clique covering number, and vertex-critical means $\theta(G-v)<\theta(G)$ for every $v$. The forward implication is the paper's Proposition 2.1.

The reverse implication is false. Let $K_{13}$ be the triangle-free graph on $\{0,\dots,12\}$ with graph6 ``L?`@?boNAsOwYO``, and let $G_{15}$ be $K_{13}$ plus the path $0-13-14-1$. Then $G_{15}$ is connected, triangle-free and vertex-critical, with $n=15$ and $|E|=27=2n-3$. For every vertex $v$,

$$
\gamma_\infty(G_{15}-v)=\theta(G_{15}-v)=7,
$$

but

$$
\gamma_\infty(G_{15})=7<8=\theta(G_{15}).
$$

Each $G_{15}-v$ has a perfect matching, and a clique cover of a triangle-free graph has at least half as many cliques as vertices. This gives the values of $\theta$. An explicit closed family of 2196 dominating 7-sets shows that 7 guards defend $G_{15}$. For each $v$, an attacker rank certificate on the 6-subsets of $V(G_{15}-v)$ shows that 6 guards do not defend $G_{15}-v$.

## Lean theorems

All results are in [`KimuraEternalDominationCritical.lean`](../../lean/Conjectures/KimuraEternalDominationCritical.lean). Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The certificates are checked with `decide +kernel`.

| Theorem | Statement |
|---|---|
| `G15_triangleFree` | $G_{15}$ has no triangle (`CliqueFree 3`) |
| `G15_edgeCount` | $\lvert E(G_{15})\rvert=27$ |
| `natCard_le_two_mul` | A clique cover $\mathcal C$ of a triangle-free graph has $\lvert V\rvert\le 2\lvert\mathcal C\rvert$ |
| `eternalDominates_of_cover` | A clique cover with $k$ cliques gives an eternal dominating family of $k$-sets, so $\gamma_\infty\le\theta$ |
| `G15_theta_eq_eight` | $\theta(G_{15})=8$ |
| `G15_del_theta_eq_seven` | $\theta(G_{15}-v)=7$ for every $v$ |
| `G15_vertexCritical` | $G_{15}$ is vertex-critical |
| `G15_gammaInf_le_seven` | $\gamma_\infty(G_{15})\le7$ |
| `G15_del_gammaInf_ge_seven` | $\gamma_\infty(G_{15}-v)\ge7$ for every $v$ |
| `G15_del_gammaInf_eq_seven` | $\gamma_\infty(G_{15}-v)=7$ for every $v$ |
| `kimura_conjecture_2_1_false` | `¬ Conjecture21` |

`EternalDominates G k` asks for a nonempty family of dominating $k$-sets in which every attack on an unoccupied vertex has a one-guard response inside the family. Such a family is a positional winning strategy, and the configurations reachable under any winning strategy form one. `G - v` is the induced subgraph `G.induce {w | w ≠ v}`.

## Not formalized

These are computer results, described in [`PROOF.md`](PROOF.md):

- $G_{15}$ has minimum order. Every counterexample is connected, factor-critical, of odd order and has $\delta\ge2$. An exhaustive search of the 10,237,567 connected triangle-free graphs with $n=13$ and $\delta\ge2$ finds 13 graphs with $\gamma_\infty<\theta$ satisfying the hypothesis, all with more than $2n-3$ edges.
- Ear families: all tested graphs with $n=15$ (2028), $n=17$ (11089) and $n=19$ (61) obtained by adding ears to the $n=13$ graphs are counterexamples.
- $\gamma_\infty(K_{13})=6$ is checked by `verify.py` but not used in Lean.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in a few seconds. It recomputes the edge count, triangle-freeness, connectivity, $\theta(G_{15})=8$, the perfect matchings of every $G_{15}-v$, the greatest closed 7-family of $G_{15}$ (2196 sets), the absence of any closed $k$-family with $k\le6$ in each $G_{15}-v$, and $\gamma_\infty(K_{13})=6$.
- **Paper.** [`PROOF.md`](PROOF.md) and the [preprint](paper.pdf).

Zenodo DOI pending.
