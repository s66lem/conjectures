# Two positive path eigenvalues on seven vertices

## The conjectures

For distinct vertices $x,y$ of a finite simple graph $G$, let $p_{xy}$ be the maximum number of distinct simple $x$–$y$ paths whose internal vertex sets are pairwise disjoint. The edge $xy$, when present, counts as one path. Set $p_{xx}=0$. Reversing paths shows that $P(G)=(p_{xy})$ is real symmetric. Positive eigenvalues are counted with multiplicity.

Conjecture 1 of Narke, Malavadkar and Shikare predicts exactly one positive eigenvalue of $P(G)$ when $G$ is 2-connected. Conjecture 2 predicts exactly $k$ when $G$ has $k$ 2-connected components. A 2-connected graph has one such block, so a counterexample to the first conjecture also refutes the second at $k=1$. Here 2-connectivity requires at least three vertices, connectivity, and connectivity after any one vertex deletion. [Source, Definition 1.1 and Conjectures 1–2](https://arxiv.org/abs/2205.05100v4)

## The split family

Write $G_m=K_2\vee\overline{K_m}$ for $m\ge1$. The hubs $u,v$ are adjacent to each other and to every vertex in the independent set $L$ of $m$ leaves. The graph is connected and deleting any vertex leaves a universal hub, so $G_m$ is 2-connected.

Paths in an internally disjoint family must leave $x$ through distinct neighbors. Two paths using the same first internal vertex intersect there, and the only path leaving $x$ directly for $y$ is the edge. Applying this at both endpoints gives $p_{xy}\le\min(\deg x,\deg y)$. For $u,v$, the edge and all paths $u\ell v$ attain $m+1$. For a hub and a leaf, the edge and the path through the other hub attain two. For distinct leaves, the two paths through the hubs attain two. Each family reaches the endpoint degree bound. Thus $P(G_m)$ has entry $m+1$ between the hubs and entry $2$ at every other off-diagonal position.

On the $(m-1)$-dimensional subspace of vectors supported on $L$ with sum zero, $P(G_m)$ acts by $-2$. The hub difference $e_u-e_v$ has eigenvalue $-(m+1)$. The remaining two dimensions consist of vectors with a constant value $a$ on the hubs and $b$ on the leaves. In these coordinates the matrix is

$$
B_m=\begin{pmatrix}m+1&2m\\4&2m-2\end{pmatrix}.
$$

These three subspaces form a direct sum of dimension $m+2$. The characteristic polynomial is therefore

$$
(x+2)^{m-1}(x+m+1)\bigl(x^2-(3m-1)x+2(m^2-4m-1)\bigr).
$$

The quadratic roots are real since the restriction is self-adjoint for the inherited inner product. Their sum is positive, so both are positive exactly when $m^2-4m-1>0$, equivalently $m\ge5$. At $m=5$ the full spectrum is $7+\sqrt{41},\,7-\sqrt{41},\,-6,\,-2,\,-2,\,-2,\,-2$. For either root $r$, take hub value $10$ and leaf value $r-6$. The equations $6\cdot10+10(r-6)=10r$ and $4\cdot10+8(r-6)=r(r-6)$ follow from $r^2-14r+8=0$. Both vectors are nonzero and $0<\sqrt{41}<7$.

In the unnormalized basis of hub and leaf indicators, the restricted quadratic form has Gram matrix

$$
\begin{pmatrix}2(m+1)&4m\\4m&2m(m-1)\end{pmatrix}.
$$

Its first diagonal entry is positive and its determinant is $4m(m^2-4m-1)$. This gives a second certificate for $m\ge5$. At $m=5$ the determinant is $80$.

## An unbounded number of positive eigenvalues

Let $H=K_2\vee tK_q$ for $t\ge2$, $q\ge3$, and put $n=tq+2$. Deleting a vertex leaves a universal hub. The hub pair has path number $n-1$, witnessed by the edge and every common neighbor. For a hub and a clique vertex, the direct edge, the other hub, and each of the $q-1$ clique-mates give $q+1$ paths. For distinct vertices of one clique, the edge, both hubs, and the $q-2$ other clique vertices also give $q+1$. Each count reaches the smaller endpoint degree. Between different cliques, every path must use one of the hubs internally. The two single-hub paths attain this upper bound of two.

Give every vertex in clique $i$ value $c_i$ and both hubs value zero, with $\sum_i c_i=0$. At a vertex in clique $i$, multiplication by $P(H)$ gives

$$
(q-1)(q+1)c_i+2q\sum_{j\ne i}c_j=(q^2-2q-1)c_i.
$$

At a hub the result is $q(q+1)\sum_i c_i=0$. This supplies $t-1$ independent eigenvectors with positive eigenvalue $q^2-2q-1$. The subspace constant on both hubs and constant across all clique vertices is two-dimensional, invariant, and orthogonal to those vectors. Its matrix is

$$
\begin{pmatrix}n-1&tq(q+1)\\2(q+1)&q^2-1+2q(t-1)\end{pmatrix}.
$$

It has real eigenvalues and positive trace, hence at least one positive eigenvalue. This gives at least $t$ in total. Fixing $q=3$ and allowing $t$ to grow proves unboundedness. For the full characteristic polynomial, the other subspaces are the hub difference with eigenvalue $-(n-1)$ and the zero-sum vectors inside individual cliques with eigenvalue $-(q+1)$ and total dimension $t(q-1)$.

## Exact minimality

The standalone verifier generates all isomorphism classes through order seven from the empty graph. To pass from order $n-1$ to order $n$, it adjoins a vertex to every possible subset of each representative. Deleting the last vertex of any labeled graph proves inductively that this covers every class. All graphs, including disconnected ones, are retained for extension through order six. At seven, only the 2-connected extensions need testing.

Canonicalization groups vertices by degree and the sorted degrees of their neighbors, then minimizes the sorted edge list over all permutations within each ordered group. Isomorphisms preserve those groups. Equal canonical edge lists on the same vertex set exhibit a relabeling, so exactly one representative of each class survives. Connectivity is checked by traversal, before and after each single vertex deletion.

For each pair of endpoints the verifier splits every internal vertex into an input and an output joined by a unit-capacity arc. It replaces graph edges by directed arcs in both directions of capacity one. When the direct edge exists, it removes it and adds one to the result. The source is the output of the first endpoint and the sink is the input of the second. Augmenting paths compute a maximum integral flow. A path family gives a flow of its size. Conversely, after removing cycles, a unit-path decomposition of the flow gives internally disjoint simple paths because no internal input-output arc carries more than one unit.

The verifier computes $\det(xI-P)$ by the integer Faddeev–LeVerrier recurrence, checking exact divisibility at every step. After zero roots are removed, Descartes' rule bounds the number of positive roots by the sign variations of the nonzero coefficients. Applying it to $f(-x)$ bounds the negative roots as well. Across two successive nonzero coefficients whose powers differ by $d$, the two variation counts contribute at most $d$ in total. Summing gives a bound of the degree. Every root is real because the matrix is symmetric, so both bounds must be attained.

At orders $3,4,5,6,7$ the verifier finds $1,3,10,56,468$ two-connected classes, respectively. Every class through order six has one positive path eigenvalue. At seven, exactly two classes have two. One is $K_2\vee\overline{K_5}$ and the other has graph6 encoding `FQjVo`. Orders below three are excluded by the definition of 2-connectivity. Thus seven is the first counterexample order.

## Verification scope

Lean proves the attained disjoint-path maximum for finite graphs and verifies the seven-vertex graph, all its path-matrix entries, the two explicit positive eigenpairs, the Gram certificate, and at least two positive eigenvalues in Mathlib's Hermitian spectrum. The exact spectrum and both infinite-family statements follow from the invariant-subspace proofs above. Python independently regenerates the small graphs, establishes the finite minimality result, and checks both family factorizations on finite parameter ranges.
