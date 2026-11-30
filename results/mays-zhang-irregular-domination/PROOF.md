# Proof: connected graphs of diameter at least 4 are irregular domination graphs

## Definitions

These definitions are from Mays and Zhang [DML 11 (2023) 31–37, §1](https://doi.org/10.47443/dml.2022.119) and [Contrib. Math. 6 (2022) 5–14](https://doi.org/10.47443/cm.2022.033). Let $G$ be a connected graph and $S\subseteq V(G)$. Suppose $S$ carries a labeling $\ell:S\to\mathbb{Z}_{>0}$ with distinct labels. A vertex $u\in S$ *dominates* $v\in V(G)$ when $d_G(u,v)=\ell(u)$.

- $S$ is an *irregular dominating set* if every vertex of $G$ is dominated.
- $S$ is *minimal* if every $u\in S$ dominates some vertex that no other vertex of $S$ dominates. That vertex is a *private* vertex of $u$.
- $H$ is an *irregular domination graph* if some connected graph $G$ has a minimal irregular dominating set $S$ with $G[S]\cong H$.

**Theorem.** Let $H$ be a connected graph. Suppose there are vertices $h,v_2,v_0$ with the following properties.

- **(T1)** The vertices $h$ and $v_2$ are adjacent.
- **(T2)** The vertex $v_0$ lies outside $N_H[h]$.
- **(T3)** Every $x\in N_H[v_0]\setminus N_H(h)$ satisfies $d_H(v_2,x)\ge 3$.

Then $H$ is an irregular domination graph.

**Corollary (Conjecture 4.1 of DML 11; Problem 5.2 of Contrib. Math. 6).** Every connected graph of diameter at least 4 is an irregular domination graph.

*Proof of the corollary.* Choose $v_2,v_0$ with $d_H(v_2,v_0)\ge4$ and a neighbour $h$ of $v_2$. Then $d_H(h,v_0)\ge3$, which gives (T2). For $x\in N_H[v_0]$, the triangle inequality gives $d_H(v_2,x)\ge d_H(v_2,v_0)-1\ge3$. This gives (T3). $\square$

## Construction

Let $n=|V(H)|$, let $W=V(H)\setminus N_H[h]$ and let $a=\deg_H h-1$. By (T1) and (T2), the vertices $h,v_2,v_0$ are distinct, $v_2\in N_H(h)$ and $v_0\in W$. Build $G$ from $H$ by adding two pieces.

- A hub $z$ adjacent to $h$ and to every vertex of $W$.
- A pendant path $h-y_1-y_2-\cdots-y_{n-1}$.

No edge is added between vertices of $V(H)$, so $G[V(H)]=H$. Since $H$ is connected, $G$ is connected. Let $S=V(H)$. Define the index $i:S\to\{0,\dots,n-1\}$ as follows.

| vertices | index $i$ | $d_G(\cdot,h)$ | label $\ell=i+d_G(\cdot,h)$ |
|---|---|---|---|
| $v_0$ | $0$ | $2$ | $2$ |
| $h$ | $1$ | $0$ | $1$ |
| $v_2$ | $2$ | $1$ | $3$ |
| $N_H(h)\setminus\{v_2\}$ | $3,\dots,a+2$ | $1$ | $4,\dots,a+3$ |
| $W\setminus\{v_0\}$ | $a+3,\dots,n-1$ | $2$ | $a+5,\dots,n+1$ |

Within each block, the index order is arbitrary. The index $i$ is a bijection onto $\{0,\dots,n-1\}$. The labels are distinct and positive.

## Distances

1. **Distances to $h$.** We have $d_G(h,h)=0$ and $d_G(v,h)=1$ for $v\in N_H(h)\cup\{z\}$. For $w\in W$ we have $d_G(w,h)=2$, using the path $w-z-h$ and the fact that $w$ is not adjacent to $h$.
2. **Tail.** Every path from $V(H)\cup\{z\}$ to $y_j$ passes through $h$. Hence $d_G(v,y_j)=d_G(v,h)+j$.
3. **From $v_2$ into $W$.** Let $w\in W$ with $d_H(v_2,w)\ge3$. The path $v_2-h-z-w$ gives $d_G(v_2,w)\le3$. For the lower bound, consider $F(c)=\min(d_H(v_2,c),3)$ on $V(H)$, $F(z)=2$ and $F(y_j)=1$. It increases by at most $1$ along every edge of $G$. The edge $c-z$ needs $c\ne v_2$, which holds because $v_2\notin W\cup\{h\}$. Therefore $d_G(v_2,w)\ge F(w)-F(v_2)=3$.
4. **From $v_0$ into $W$.** Let $w\in W\setminus N_H[v_0]$. The path $v_0-z-w$ gives $d_G(v_0,w)\le2$. Since $w\ne v_0$ and $w$ is not adjacent to $v_0$ in $G$, we get $d_G(v_0,w)=2$.

## Domination and privacy

By item 2, $u\in S$ dominates $y_j$ exactly when $\ell(u)=d_G(u,h)+j$, that is, when $i(u)=j$. Likewise $u$ dominates $h$ exactly when $i(u)=0$.

- **$y_j$ for $1\le j\le n-1$.** The only vertex dominating $y_j$ is $i^{-1}(j)$. This is the private vertex of every $u\ne v_0$.
- **$h$.** The only vertex dominating $h$ is $v_0$. This is the private vertex of $v_0$.
- **$N_H(h)\cup\{z\}$.** These vertices are adjacent to $h$, which has label $1$.
- **$w\in W$.** If $d_H(v_2,w)\ge3$, then $v_2$ dominates $w$ by item 3. Otherwise (T3) gives $w\notin N_H[v_0]$, because $w\notin N_H(h)$. Then $v_0$ dominates $w$ by item 4.

Every vertex of $G$ is dominated, and every $u\in S$ has a private vertex. $\square$

## Remarks

- **Diameter 3 (Contrib. Math. Problem 5.1).** The triple condition applies to some graphs of diameter 3. It fails for $Q_3=C_4\square K_2$, which Mays and Zhang show is not an irregular domination graph [Contrib. Math. 6, Prop. 4.1]. It holds for the prism $C_5\square K_2$ with $h=u_1$, $v_2=u_2$ and $v_0=v_5$, in the paper's notation. The only vertices in $N[v_5]\setminus N(u_1)$ are $v_4$ and $v_5$, and both are at distance $3$ from $u_2$. So $C_5\square K_2$ is an irregular domination graph. This contradicts Proposition 4.1 and Corollary 4.1 of Contrib. Math. 6 (2022). In Case 1 of that proof, the outside common neighbour $x$ of $u_1$ and $v_4$ may also be adjacent to the vertex labelled $1$, and then $x$ is dominated. The construction above does exactly this, with $x=z$.
- **Lean.** The prism case is checked separately as `prismC5K2_isIrrDomGraph` (decidable adjacency on `Fin 10`).

## Lean theorem map

All declarations are in namespace `MaysZhangIrregularDomination` in [`lean/Conjectures/MaysZhangIrregularDomination.lean`](../../lean/Conjectures/MaysZhangIrregularDomination.lean).

| statement | declaration |
|---|---|
| definitions | `MinIrrDom`, `IsIrrDomGraph` (`G.comap ι = H` is the induced subgraph), `diam` |
| construction $G$ | `extGraph` (vertex type `Option β ⊕ Fin (|β| - 1)`; `none` is $z$) |
| $G$ connected, $G[S]=H$ | `extGraph_connected`, `extGraph_comap` |
| item 1 | `extGraph_dist_h` |
| item 2 | `extGraph_dist_tail` |
| items 3, 4 | `extGraph_dist_v2_W`, `extGraph_dist_v0_W` |
| index bijection | `rank`, `rank_injective`, `rank_lt_card`, `rank_surjective` |
| theorem | `irrDomGraph_of_triple` |
| corollary (distance form) | `mays_zhang_problem_5_2` |
| corollary (diameter form) | `mays_zhang_conjecture_4_1` |
| prism $C_5\square K_2$ | `prismC5K2_isIrrDomGraph` |
