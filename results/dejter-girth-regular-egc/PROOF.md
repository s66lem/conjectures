# Proof: signature-3221 graphs can be edge-girth colourable

## The conjecture

I. J. Dejter, *Tight factorizations of girth-g-regular graphs*, Open J. Discrete Appl. Math. **8**(3) (2025) 59–92, doi:10.30538/psrp-odam2025.0123, Section 4. The same statement is Conjecture 12 of arXiv:2102.06956.

Let $\Gamma$ be a finite connected $\kappa$-regular simple graph of girth $g$. An *edge-girth colouring* (egc) is a proper $\kappa$-edge-colouring in which every girth cycle receives all $\kappa$ colours. For a vertex $v$ with edges $e_1,\dots,e_\kappa$, let $\gamma(e_i)$ be the number of girth cycles through $e_i$. The *signature* of $v$ is the multiset $\{\gamma(e_1),\dots,\gamma(e_\kappa)\}$, and $\Gamma$ is *girth-regular* if all vertices have the same signature. In the paper, $3221$ abbreviates $(3,2,2,1)$ and $433$ abbreviates $(4,4,4,3)$.

**Conjecture 1.** *Graphs $\Gamma$ with signatures 3221 and 433 are not egc.*

We show that the 3221 part is false. The 433 part is not addressed here.

## Construction

Let $H$ be a connected loopless 4-regular multigraph with a *rotation*: at each vertex $u$ the four edge-ends are labelled by positions $\mathrm{pos}_u(e)\in\mathbb Z_4$. Write $e_i(u)$ for the edge at position $i$ of $u$. Assume

> **(P)** no two parallel edges sit at cyclically adjacent positions of a vertex.

Opposite positions $i,i+2$ may carry parallel edges.

The *square truncation* $T(H)$ has vertex set $\{(u,i):u\in V(H),\ i\in\mathbb Z_4\}$ and two kinds of edges:

- *square edges* $(u,i)(u,i+1)$, forming a 4-cycle $Q_u$ for each $u$;
- *outer edges* $(u,i)(w,j)$, one for each edge $e$ of $H$ with $e=e_i(u)=e_j(w)$.

$T(H)$ is a simple cubic graph: each vertex has two square edges and one outer edge, and outer edges join different squares because $H$ is loopless. Let $\Gamma=K_2\,\square\,T(H)$, with vertices $(x,l)$, $x\in V(T(H))$, $l\in\mathbb Z_2$. Its edges are the layer copies of the edges of $T(H)$ and the *spokes* $(x,0)(x,1)$. $\Gamma$ is 4-regular, and it is connected because $H$ is.

**$\Gamma_{32}$.** Take $H$ to be the $2\times2$ torus multigraph on $\mathbb Z_2^2$, where the edge at position $k$ of $(i,j)$ goes to $(i+1,j)$ for even $k$ and to $(i,j+1)$ for odd $k$. Parallel edges sit at positions $\{0,2\}$ and $\{1,3\}$, so (P) holds. $T(H)=\Lambda_{16}$ is the toroidal truncated-square graph on 16 vertices, and $\Gamma_{32}=K_2\,\square\,\Lambda_{16}$ has 32 vertices and 64 edges.

## Lemma 1 (4-cycles and signature)

Under (P), $\Gamma$ is triangle-free. Its 4-cycles are exactly

- the *layer squares* $Q_u\times\{l\}$, and
- the *prism squares* $(x,0)(y,0)(y,1)(x,1)$ over the edges $xy$ of $T(H)$.

Consequently a spoke lies in exactly 3 four-cycles, a square edge in 2 and an outer edge in 1. Every vertex has one edge of each kind except for two square edges, so every vertex has signature $(3,2,2,1)$.

*Proof.* First consider $T(H)$. Each vertex has exactly one outer edge, so a cycle never uses two consecutive outer edges.

- A triangle would need either three square edges (impossible: $Q_u$ is a 4-cycle) or one outer edge closing a square path of length 2. That outer edge would join $(u,i)$ and $(u,i+2)$, so it would be a loop of $H$.
- A 4-cycle with no outer edge lies in a single square, so it is $Q_u$.
- A 4-cycle with one outer edge has three square edges. They form a path $(u,i),\dots,(u,i\pm3)$ in one square, and the outer edge would join two vertices of $Q_u$, a loop of $H$.
- A 4-cycle with two outer edges alternates outer, square, outer, square. It has the form $(u,i)(w,j)(w,j\pm1)(u,i\pm1)$, so the edges at positions $i$ and $i\pm1$ of $u$ both go to $w$. This contradicts (P).

Now consider $\Gamma$. Spokes change the layer, so a closed walk uses an even number of spokes, and two spokes are never consecutive because each vertex has one spoke.

- A triangle uses no spoke and lies in one layer, which is impossible because $T(H)$ is triangle-free.
- A 4-cycle with no spoke lies in one layer, so it is some $Q_u\times\{l\}$.
- A 4-cycle with two spokes has the form $(x,0)(y,0)(y,1)(x,1)$ with $xy$ an edge of $T(H)$.

A spoke at $x$ lies in the prism squares over the three edges of $T(H)$ at $x$. A square edge lies in one layer square and one prism square. An outer edge lies in one prism square. $\square$

## Theorem 2 (bipartite $H$ gives an egc)

Suppose $H$ is bipartite with sides $A,B$ and the positions come from a proper 4-edge-colouring ($\mathrm{pos}_u(e)$ is the colour of $e$, the same at both ends). Then the following colouring of $\Gamma$ (all values in $\mathbb Z_4$) is an edge-girth colouring.

| edge | $u\in A$ | $u\in B$ |
|---|---|---|
| outer $((u,k),l)((w,k),l)$ | $k+2l$ | $k+2l$ |
| spoke $((u,k),0)((u,k),1)$ | $k+1$ | $k+3$ |
| square $((u,k),0)((u,k+1),0)$ | $k+3$ | $k+2$ |
| square $((u,k),1)((u,k+1),1)$ | $k$ | $k+1$ |

*Proof.* The colour of an edge depends only on the side of its $H$-vertex, its positions and its layer, so it suffices to check the 16 vertex types and the 4-cycles listed in Lemma 1.

*Properness.* At $((u,k),l)$ the four edges are the outer edge, the spoke and the square edges to $k+1$ and $k-1$:

- $u\in A$, $l=0$: $k,\ k+1,\ k+3,\ k+2$;
- $u\in A$, $l=1$: $k+2,\ k+1,\ k,\ k+3$;
- $u\in B$, $l=0$: $k,\ k+3,\ k+2,\ k+1$;
- $u\in B$, $l=1$: $k+2,\ k+3,\ k+1,\ k$.

*Rainbow 4-cycles.*

- Layer squares: the square edges $(k,k+1)$ for $k=0,1,2,3$ receive $k+c$ for a constant $c$, so all four colours.
- Prism square over the outer edge $(u,k)(w,k)$ with $u\in A$, $w\in B$: outer edges $k$ and $k+2$, spokes $k+1$ and $k+3$.
- Prism square over the square edge $(u,k)(u,k+1)$: for $u\in A$ the colours are $k+3$, $k$ and spokes $k+1$, $k+2$; for $u\in B$ they are $k+2$, $k+1$ and spokes $k+3$, $k$. $\square$

The table is the pull-back of an edge-girth colouring of $Q_4=K_2\,\square\,T(D)$, where $D$ is the 2-vertex dipole with four parallel edges; the Lean proof uses this form (see "Lean scope" below).

**Corollary 3.** $\Gamma_{32}$ is a connected 4-regular girth-4 graph with signature 3221 at every vertex, and it is egc. Hence the 3221 half of Conjecture 1 is false.

*Proof.* The $2\times2$ torus multigraph is bipartite with sides $i+j$ even/odd, and position $k$ is a proper 4-edge-colouring. Apply Lemma 1 and Theorem 2. $\square$

**Corollary 4 (infinite family).** Every connected bipartite 4-regular multigraph $H$ with a proper 4-edge-colouring satisfying (P) gives a counterexample on $8|V(H)|$ vertices. Examples:

- every connected simple bipartite 4-regular graph, coloured by Kőnig's theorem (e.g. $K_{4,4}$, 64 vertices; $C_4\square C_4$, 128 vertices);
- the doubled cycles $2C_{2m}$, $m\ge2$, on $\mathbb Z_m\times\{A,B\}$, where $(i,A)$ is joined to $(i,B)$ by the edges of colours $0,2$ and to $(i+1,B)$ by the edges of colours $1,3$. They give counterexamples on $16m$ vertices; $2C_4$ is the $2\times2$ torus multigraph, so $m=2$ gives $\Gamma_{32}$.

## Theorem 5 (characterization)

Let $H$ be connected, loopless and 4-regular with a rotation satisfying (P), and $\Gamma=K_2\,\square\,T(H)$. Then $\Gamma$ is egc if and only if $H$ is bipartite and there is a proper edge labelling $\lambda:E(H)\to\mathbb Z_4$ with
$$\lambda(e_{i+2}(u))=\lambda(e_i(u))+2\qquad\text{for every vertex }u\text{ and position }i.$$

*Sufficiency.* Relabel the positions at each vertex by $\lambda$. By the remark at the end of the proof, $i\mapsto\lambda(e_i(u))$ is a symmetry of the 4-cycle $\mathbb Z_4$, so the relabelled rotation yields the same squares $Q_u$ and hence the same graph $\Gamma$. Now positions are a proper 4-edge-colouring and Theorem 2 applies.

*Necessity.* Fix an egc $c$ of $\Gamma$.

**Records.** For a vertex $x$ of $T(H)$ let $m_0(x),m_1(x)$ be the colours of the outer edges at $(x,0)$ and $(x,1)$, let $s(x)$ be the spoke colour, and let $d(x)$ be the remaining colour if $m_0,m_1,s$ are distinct. They are distinct: $s\ne m_l$ by properness, and $m_0\ne m_1$ because the prism square over the outer edge at $x$ contains both outer edges. So the record $r(x)=(m_0,m_1,s,d)$ is a bijection from the four slots to $\mathbb Z_4$. By properness, $m_l(x)$ is also the colour missing from the three edges of the cube $Q_u\,\square\,K_2$ at $(x,l)$.

**Cube lemma (finite check).** Let $Q=x_0x_1x_2x_3$ be a 4-cycle and consider the cube $Q\,\square\,K_2$ (12 edges, 6 faces). The colourings of its edges by $\mathbb Z_4$ that are proper at every vertex and rainbow on all six faces number exactly 48. For each of them there is $\varepsilon\in\{\pm1\}$ with $r(x_{i+1})=r(x_i)\circ\sigma^{\varepsilon}$ for all $i$, where $r$ is computed as above with $m_l$ the colour missing at $(x_i,l)$ and $\sigma$ is the 4-cycle $m_0\mapsto s\mapsto m_1\mapsto d\mapsto m_0$ on slots. Conversely each pair $(r(x_0),\varepsilon)\in S_4\times\{\pm1\}$ arises from exactly one such colouring. (`verify.py` finds all of them by exhaustive backtracking search.)

All six faces of $Q_u\,\square\,K_2$ are 4-cycles of $\Gamma$ (two layer squares and four prism squares over square edges), so the cube lemma applies to every $u$ and gives a sign $\varepsilon_u$.

**Outer edges.** Let $xy$ be an outer edge of $T(H)$. Its two layer copies are edges of $\Gamma$, so $m_0(x)=m_0(y)$ and $m_1(x)=m_1(y)$. The prism square over $xy$ is rainbow exactly when $\{s(x),s(y)\}=\mathbb Z_4\setminus\{m_0,m_1\}$ with $s(x)\ne s(y)$, that is, $r(y)=r(x)\circ\tau$ where $\tau$ swaps the slots $s$ and $d$. One checks $\tau\sigma\tau=\sigma^{-1}$, so $\langle\sigma,\tau\rangle$ is dihedral of order 8.

**Equivalent problem.** Conversely, given signs $\varepsilon_u$ and records $r:V(T(H))\to S_4$ with $r(x_{i+1})=r(x_i)\circ\sigma^{\varepsilon_u}$ along each $Q_u$ and $r(y)=r(x)\circ\tau$ along outer edges, the cube lemma colours each cube consistently with outer colours $m_l$, and all 4-cycles of Lemma 1 are rainbow. So $\Gamma$ is egc if and only if such $(\varepsilon,r)$ exist. For fixed $\varepsilon$ this is a voltage problem on the connected graph $T(H)$ with arc labels $\sigma^{\pm\varepsilon_u}$ on square edges and $\tau$ on outer edges. A solution exists if and only if every closed walk of $T(H)$ has trivial product of labels (its *holonomy*).

**Bipartiteness.** A closed walk of $T(H)$ that uses $k$ outer edges has holonomy in $\tau^k\langle\sigma\rangle$. Projecting a closed walk of $T(H)$ to $H$ gives a closed walk of length $k$, and every closed walk of $H$ lifts (move around $Q_u$ from the arriving position to the leaving position). So trivial holonomy forces every closed walk of $H$ to have even length: $H$ is bipartite. Let $\beta(u)=+1$ on one side and $-1$ on the other.

**The label condition.** Write a closed walk of $T(H)$ as segments in $Q_{u_1},Q_{u_2},\dots,Q_{u_k}$ separated by outer edges, with net position change $a_i=\mathrm{pos}_{u_i}(\text{leaving edge})-\mathrm{pos}_{u_i}(\text{arriving edge})$ in $Q_{u_i}$. Using $\tau\sigma^a=\sigma^{-a}\tau$, $k$ even and the alternation of sides, the holonomy is
$$\sigma^{\beta(u_1)\sum_i\eta(u_i)a_i},\qquad \eta(u)=\beta(u)\,\varepsilon_u .$$
Put $h(u,e)=\eta(u)\,\mathrm{pos}_u(e)$ for an edge $e$ at $u$. Then $\sum_i\eta(u_i)a_i$ is the sum of $h(u,e)-h(w,e)$ over the edges $e$ of the projected closed walk traversed from $u$ to $w$. This vanishes for all closed walks if and only if there is $g:V(H)\to\mathbb Z_4$ with
$$\lambda(e):=h(u,e)+g(u)=h(w,e)+g(w)\quad\text{for every edge }e=uw.$$
At each $u$ the map $i\mapsto\lambda(e_i(u))=\eta(u)\,i+g(u)$ is a symmetry of the 4-cycle $\mathbb Z_4$: it is a bijection, so $\lambda$ is proper, and it adds $2$ to opposite positions.

**Remark.** The bijections $f$ of $\mathbb Z_4$ with $f(i+2)=f(i)+2$ are exactly the eight maps $i\mapsto\pm i+g$: $f(0)$ has four choices, $f(2)=f(0)+2$, $f(1)\in\{f(0)\pm1\}$ and $f(3)=f(1)+2$. So a proper $\lambda$ with the opposite-position property determines $\eta(u)$ and $g(u)$ at every vertex, hence $\varepsilon_u=\beta(u)\eta(u)$, and the argument above runs backwards. $\square$

**Corollaries.**

- *Tori.* For $C_m\square C_n$ ($m,n\ge2$, the case $2$ being a multigraph) with the natural rotation, $\Gamma$ is egc if and only if $m$ and $n$ are both even. If both are even, label horizontal edges alternately $0,2$ and vertical edges alternately $1,3$. Otherwise $H$ is not bipartite.
- *Truncated octahedron.* $H$ is the octahedron, which is not bipartite, so its prism is not egc. This recovers the example in Dejter's paper.
- *Planar case.* A simple planar bipartite graph has at most $2|V|-4$ edges, while a 4-regular graph has $2|V|$. So no prism of a planar square truncation of a simple 4-regular graph is egc, consistent with the planar evidence in the paper.

## Lean scope

[`DejterGirthRegularEGC.lean`](../../lean/Conjectures/DejterGirthRegularEGC.lean) proves Corollary 3 for an explicit $\Gamma_{32}$ on `Fin 32`, and the sufficiency direction (Lemma 1 counts and Theorem 2) for every structure `ColouredBipartite W`: a 4-regular multigraph given by the colour-$k$ neighbour map, bipartite, with (P). The doubled cycles of Corollary 4 are instantiated for all $m\ge2$. The Lean family proof computes the 4-cycle counts through each edge directly from the step structure of $\Gamma$, and pulls the colouring back from $Q_4$ along the side projection, which is injective on neighbourhoods. Theorem 5 (necessity), the cube lemma, the $K_{4,4}$ and $C_4\square C_4$ instances, and the torus and planar corollaries are proved here (with the cube lemma and finite graph instances checked in `verify.py`), not in Lean; the identification of $\Gamma_{32}$ with the $m=2$ doubled-cycle prism is established in Corollary 4 above.
