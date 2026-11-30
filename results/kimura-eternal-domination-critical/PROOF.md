# Proof that Conjecture 2.1 of Kimura–Matsumoto–Sato is false

## Statement

K. Kimura, N. Matsumoto and T. Sato, *Note on the eternal domination number of planar graphs and vertex-critical graphs*, Discrete Math. Lett. **17** (2026) 45–50, doi:[10.47443/dml.2025.208](https://doi.org/10.47443/dml.2025.208).

The paper uses the following definitions (Section 1).

- **Eternal domination.** Guards occupy a dominating set, with at most one guard per vertex. The attacker selects a vertex $v$, and the defender moves one guard from a neighbour of $v$ to $v$. The defender wins if the guards dominate $G$ after every attack. $\gamma_\infty(G)$ is the least number of guards for which the defender wins. This is the one-guard-moves model.
- **Clique covering number.** $\theta(G)$ is the least number of pairwise disjoint cliques whose union is $V(G)$.
- **Vertex-critical.** $G$ is vertex-critical if $\theta(G-v)<\theta(G)$ for every vertex $v$.

**Proposition 2.1 (paper).** If $G$ is vertex-critical, then $\gamma_\infty(G)=\theta(G)$ implies $\gamma_\infty(G-v)=\theta(G-v)$ for every $v$.

**Conjecture 2.1 (verbatim).** Let $G$ be a vertex-critical triangle-free graph of order $n$. If $|E(G)|\le 2n-3$, then $\gamma_\infty(G)=\theta(G)\iff\gamma_\infty(G-v)=\theta(G-v)$ for any vertex $v\in V(G)$.

The forward direction is Proposition 2.1. We disprove the reverse direction.

## The graph

Let $K_{13}$ be the graph on $\{0,\dots,12\}$ (graph6 ``L?`@?boNAsOwYO``) with the 24 edges

```
0-4 0-8 0-11 1-5 1-8 1-10 1-12 2-6 2-8 2-9 2-12 3-7 3-8 3-9 3-10
4-9 4-10 4-12 5-9 5-11 6-10 6-11 7-11 7-12
```

$K_{13}$ is triangle-free and 3-connected, with girth 4, diameter 2, degree sequence $3^4 4^9$, $|\mathrm{Aut}|=48$, $\alpha=5$, $\gamma_\infty=6$ and $\theta=7$.

Let $G_{15}$ be $K_{13}$ together with the path $0-13-14-1$ on two new vertices. Then $n=15$ and $|E(G_{15})|=27=2n-3$.

**Theorem.** $G_{15}$ is connected, triangle-free and vertex-critical. For every vertex $v$, $\gamma_\infty(G_{15}-v)=\theta(G_{15}-v)=7$, but $\gamma_\infty(G_{15})=7<8=\theta(G_{15})$. Hence Conjecture 2.1 is false.

## Proof

**Step 1 (clique covers of triangle-free graphs).** In a triangle-free graph every clique has at most two vertices, so a clique cover of a graph with $N$ vertices has at least $\lceil N/2\rceil$ cliques. Hence $\theta(G_{15})\ge 8$ and $\theta(G_{15}-v)\ge 7$.

$G_{15}$ is triangle-free: $K_{13}$ is, the ear vertices 13 and 14 have no common neighbour, and $0,1$ are not adjacent.

**Step 2 (explicit covers).** For each $v$, the graph $G_{15}-v$ has a perfect matching, listed below. Its 7 edges form a clique cover, so $\theta(G_{15}-v)=7$. Adding the singleton $\{14\}$ to the matching of $G_{15}-14$ gives a cover of $G_{15}$ with 8 cliques, so $\theta(G_{15})=8$. Therefore $\theta(G_{15}-v)=7<8=\theta(G_{15})$ for every $v$, and $G_{15}$ is vertex-critical.

| $v$ | perfect matching of $G_{15}-v$ |
|---|---|
| 0 | 1-5 2-8 3-9 4-10 6-11 7-12 13-14 |
| 1 | 0-4 2-8 3-9 5-11 6-10 7-12 13-14 |
| 2 | 0-4 1-8 3-9 5-11 6-10 7-12 13-14 |
| 3 | 0-4 1-8 2-9 5-11 6-10 7-12 13-14 |
| 4 | 0-8 1-5 2-9 3-10 6-11 7-12 13-14 |
| 5 | 0-4 1-8 2-9 3-10 6-11 7-12 13-14 |
| 6 | 0-4 1-8 2-9 3-10 5-11 7-12 13-14 |
| 7 | 0-4 1-8 2-12 3-9 5-11 6-10 13-14 |
| 8 | 0-4 1-5 2-9 3-10 6-11 7-12 13-14 |
| 9 | 0-4 1-5 2-8 3-10 6-11 7-12 13-14 |
| 10 | 0-4 1-5 2-8 3-9 6-11 7-12 13-14 |
| 11 | 0-4 1-5 2-8 3-9 6-10 7-12 13-14 |
| 12 | 0-4 1-5 2-8 3-9 6-10 7-11 13-14 |
| 13 | 0-4 1-14 2-8 3-9 5-11 6-10 7-12 |
| 14 | 0-13 1-5 2-8 3-9 4-10 6-11 7-12 |

**Step 3 (families).** A *closed $k$-family* of a graph $H$ is a nonempty family $\mathcal F$ of $k$-subsets of $V(H)$ such that

1. every $D\in\mathcal F$ dominates $H$, and
2. for every $D\in\mathcal F$ and every $a\notin D$ there is $u\in D$ adjacent to $a$ with $D-u+a\in\mathcal F$.

$k$ guards defend $H$ if and only if a closed $k$-family exists. If the defender wins, the configurations that can occur under a winning strategy form a closed family. Conversely, a closed family is a positional winning strategy: start in any member and answer an attack on $a$ by the move given in (2). An attack on an occupied vertex needs no move. The Lean formalization takes closed families as the definition of $\gamma_\infty$.

**Step 4 ($\gamma_\infty\le\theta$).** Given a clique cover $\mathcal C$ of $H$, the sets meeting every clique of $\mathcal C$ in exactly one vertex form a closed $|\mathcal C|$-family. A guard in a clique dominates that clique, and an attack on $a$ is answered by the guard in the clique of $a$. In particular $\gamma_\infty(G_{15}-v)\le 7$.

**Step 5 ($\gamma_\infty(G_{15})\le 7$).** Start with all dominating 7-subsets of $V(G_{15})$ and repeatedly delete every set that violates condition (2). The process stops at a closed 7-family with 2196 sets, so $\gamma_\infty(G_{15})\le 7<8=\theta(G_{15})$.

There is also a direct argument. Keep one extra guard on the ear $\{13,14\}$. It dominates both ear vertices and answers attacks on 13 or 14 along the edge $13-14$. The other six guards follow a 6-guard strategy for $K_{13}$ and never leave $K_{13}$. The deletion process on $K_{13}$ stops at a closed 6-family with 1098 sets, so $\gamma_\infty(K_{13})\le 6$. The Lean proof uses the 2196-set family.

**Step 6 ($\gamma_\infty(G_{15}-v)\ge 7$).** Fix $v$ and let $M=V(G_{15})\setminus\{v\}$, with $|M|=14$.

*Reduction to 6 guards.* If $\mathcal F$ is a closed $k$-family of $G_{15}-v$ with $k\le 6$, then the 6-subsets of $M$ containing a member of $\mathcal F$ form a closed 6-family. Supersets of dominating sets dominate. If $T\supseteq S\in\mathcal F$ and $a\notin T$, the response $u$ for $S$ gives $T-u+a\supseteq S-u+a$.

*Attacker ranks.* A 6-subset $T$ of $M$ has rank 0 if it does not dominate $G_{15}-v$. It has rank $r>0$ if it has no smaller rank and some attack $a\in M\setminus T$ makes every response $T-u+a$ ($u\in T$ adjacent to $a$) a set of rank less than $r$. By induction on the rank, no ranked set lies in a closed 6-family. For each of the 15 vertices $v$, every 6-subset of $M$ is ranked. There are 14159 dominating 6-sets in total over the 15 vertices, and each comes with its attack. So no closed 6-family exists, and by the reduction no closed $k$-family exists for any $k\le 6$. Hence $\gamma_\infty(G_{15}-v)\ge 7$.

Steps 4 and 6 give $\gamma_\infty(G_{15}-v)=\theta(G_{15}-v)=7$ for every $v$. Together with Steps 1, 2 and 5, $G_{15}$ satisfies every hypothesis of Conjecture 2.1 and the right-hand side of the equivalence, but $\gamma_\infty(G_{15})\ne\theta(G_{15})$. $\blacksquare$

The bound $\gamma_\infty\ge\alpha$ cannot replace Step 6, since $\alpha(G_{15}-v)=6$ for every $v$.

## Further results

These results come from computer searches and are not formalized.

**Every counterexample is connected.** Suppose $G=G_1\sqcup G_2$ is vertex-critical and $\gamma_\infty(G)<\theta(G)$. Both $\gamma_\infty$ and $\theta$ are additive over components, so some component $G_i$ has $\gamma_\infty<\theta$. For $v$ in another component, $\gamma_\infty(G-v)<\theta(G-v)$, so the hypothesis fails. A connected triangle-free vertex-critical graph has $\theta=n-\nu$, and by Gallai's lemma it is factor-critical. So a counterexample has odd order, and by Observation 2.3 of the paper it has $\delta\ge 2$.

**Minimum order (computer).** An exhaustive search over the 10,237,567 connected triangle-free graphs with $n=13$ and $\delta\ge 2$ (`geng -tc -d2 13`) finds exactly 13 factor-critical graphs with $\gamma_\infty<\theta$. All 13 satisfy the hypothesis $\gamma_\infty(G-v)=\theta(G-v)$ for every $v$, but each has 24–28 edges, above $2n-3=23$. Together with the authors' check for $n\le 11$, the smallest counterexample within the edge bound has 15 vertices.

**Ear families (computer).** Adding an ear $a-x-y-b$ keeps a triangle-free factor-critical graph with $\gamma_\infty<\theta$ in that class, by the shuttle argument of Step 5. The hypothesis held in every tested case:

| graphs | count | counterexamples |
|---|---|---|
| $n=15$: one ear on each $n=13$ graph, every ordered pair $(a,b)$ | 2028 | 2028 |
| $n=17$: a second ear, every pair, isomorphism classes | 11089 | 11089 |
| $n=19$: a third ear on one 30-edge $n=17$ graph, every pair | 61 | 61 |

Graphs in these ear families have $m=(3n+9)/2$ edges, so a bound $|E|\le cn$ with $c>3/2$ would not rescue the conjecture if the pattern persists.
