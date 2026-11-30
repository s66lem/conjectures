# Proof of the counterexamples

## Conjecture 1

For a finite simple graph, write $d(v)$ for the degree of vertex $v$. The graph is *stepwise irregular* (SI) if $|d(u)-d(v)|=1$ on every edge $uv$. The notation $i^{n_i}$ specifies $n_i$ vertices of degree $i$. In Conjecture 1, the degrees run consecutively from $m$ to $M$, each $n_i\ge1$, and $n_{M-1}\ge\max\{M,n_M\}$. The last hypothesis is

$$
\sum_{\substack{m\le i\le M\\M-i\text{ even}}} i n_i
=
\sum_{\substack{m\le i\le M\\M-i\text{ odd}}} i n_i .
$$

These are exactly the paper’s two alternating lists, with $m n_m$ on the side determined by the parity of $M-m$. The conjectured conclusion is the existence of an SI graph with this sequence. The authors take simple connected graphs as their default. [Bera, Paul and Subramanian, p. 223](https://doi.org/10.5614/ejgta.2026.14.1.14)

## Incidences between degree classes

Write $V_i$ for the vertices of degree $i$ and $e_i$ for the number of edges between $V_i$ and $V_{i+1}$. Every edge of an SI graph joins consecutive classes, so $e_{m-1}=e_M=0$ and $e_{i-1}+e_i=i n_i$. In particular, each leaf meets a degree-2 vertex and every vertex of maximum degree $M$ has all its neighbors in $V_{M-1}$. The total number of available incidences in $V_i$ is $i n_i$.

**A.** For $k\ge1$, take $A_k=\{4^{4k},3^{5k},2^k,1^{3k}\}$. All four degrees occur, and $5k\ge\max\{4,4k\}$. The alternating sums are $4(4k)+2k=18k=3(5k)+3k$. The $3k$ leaves need $3k$ distinct incidences at degree 2, but $V_2$ has only $2k$. Hence $A_k$ has no SI realization.

**B.** For $k\ge1$, take $B_k=\{5^{4k},4^{5k},3,2^2,1\}$. All five degrees occur, $5k\ge\max\{5,4k\}$, and $5(4k)+3+1=20k+4=4(5k)+2\cdot2$. Every incidence at degree 4 is needed by degree 5, since $5(4k)=4(5k)$. The degree-3 vertex must therefore find all three neighbors in $V_2$, which contains only two vertices. Simplicity requires distinct neighbors.

In $B_k$ the leaf inequality is $1\le2$. The four values $(e_1,e_2,e_3,e_4)=(1,3,0,20k)$ solve the balance equations in nonnegative integers. The failure occurs within the layer between degrees 2 and 3, where three edges would have to join two pairs of vertices.

**C.** Take $C=\{5^5,4^6,3,2^2\}$. All degrees from 2 through 5 occur, $6\ge\max\{5,5\}$, and $5\cdot5+3=28=4\cdot6+2\cdot2$. Yet the 25 incidences needed by $V_5$ exceed the 24 at $V_4$. This example has no leaves.

**D (connected convention).** Take $D=\{2^2,1^4\}$. Both degrees occur, $4\ge\max\{2,2\}$, and $2\cdot2=1\cdot4$. Its degree sum is 8, giving four edges. A connected graph on six vertices has a spanning tree with five edges. If disconnected graphs are allowed, each of the two degree-2 vertices must meet two distinct leaves, exhausting all four leaves. Thus the unique SI realization up to isomorphism is the disjoint union of two three-vertex paths.

## Exhaustive minimality check

For order $n$, enumerate each $1\le m<M<n$ and each composition of $n$ into $M-m+1$ positive parts, assigning the parts to $n_m,\ldots,n_M$. The bound $M<n$ follows independently from $n_{M-1}\ge M$ and $n_M\ge1$. A single positive degree cannot satisfy the alternating-sum identity. Retain precisely the compositions meeting the top-class bound and that identity.

To decide realization, give each degree-$i$ vertex a downward degree $a$ and an upward degree $i-a$. Necessarily $0\le a\le n_{i-1}$ and $0\le i-a\le n_{i+1}$, with missing classes of size zero. Enumerate all multisets of these splits in each class. Given the splits, test the upward degrees $L$ of one class against the downward degrees $R$ of the next. The Gale–Ryser criterion requires equal totals and, with $L$ sorted in decreasing order,

$$
\sum_{j=1}^t L_j\le\sum_{r\in R}\min(t,r)
\qquad (1\le t\le |L|).
$$

An SI graph supplies a passing set of splits by counting its neighbors on either side. Conversely, fix an ordering of each class and assign its split multiset to those vertices. Each passing layer gives a simple bipartite realization on the prescribed vertices. The union of these layers is simple because different layers use disjoint pairs, and each vertex has its prescribed total degree. This proves the decision test in both directions.

The verifier finds 29 eligible sequences through order 12, all realizable. There are 12 eligible sequences of order 13, and only $A_1$ and $B_1$ fail. A separate enumeration of every labelled simple graph through order 6 cross-checks the layer decision and establishes that 6 is the minimum under the connected convention. These finite minimality and uniqueness results are Python-verified. The four nonexistence proofs and both infinite families are Lean-verified. [Python](verify.py) · [Lean](../../lean/Conjectures/StepwiseIrregularDegreeSeq.lean)
