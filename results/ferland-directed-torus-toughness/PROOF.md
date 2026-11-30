# Toughness of directed tori, and a counterexample to Ferland's Conjecture 4.2

Source: K. K. Ferland, *Toughness of directed graphs*, J. Combin. Math. Combin. Comput. **125** (2025) 271–275,
doi:[10.61091/jcmcc125-19](https://doi.org/10.61091/jcmcc125-19).

## Definitions (paper, Section 1)

Digraphs are simple: no loops and no parallel arcs, but 2-cycles are allowed. "Component" means strong component.
For $U \subseteq V$, $\omega(U)$ is the number of strong components of the subdigraph induced by $U$, and
$\omega(G - S) = \omega(V \setminus S)$. A set $S$ is *separating* if $\omega(G - S) > 1$, and

$$\tau(G) = \min\{|S| / \omega(G - S) : S \text{ separating}\},$$

with $\tau(G) = \infty$ if no separating set exists. For an ordinary graph, components are connected components.
$C_n$ is the directed cycle on $\mathbb{Z}_n$, and $C_n \square C_m$ has vertex set $\mathbb{Z}_n \times \mathbb{Z}_m$ and arcs
$(i,j) \to (i+1,j)$ and $(i,j) \to (i,j+1)$.

> **Theorem 3.5.** For each integer $n \ge m \ge 2$, $\tau(C_n \square C_m) \le m/(n + m^2 - 2m)$. […] we have equality in
> Theorem 3.5 when $m = 2$. In fact, we conjecture equality there for all $m$.

> **Conjecture 4.2.** For any $n \ge 4$ and $0 \le m \le n(n-1)/2$, the maximum toughness among digraphs with $n$ vertices
> and $2m$ arcs equals the maximum toughness among ordinary graphs with $n$ vertices and $m$ arcs.

## Theorem A

**Theorem A.** For all $n \ge m \ge 2$, $\tau(C_n \square C_m) = m/(n + m^2 - 2m)$.

Write $T = C_n \square C_m$ and $K = n + m^2 - 2m$. Fix $S$ with $s = |S|$. Let $I$ be the set of rows meeting $S$ and $J$
the set of columns meeting $S$, so $|I|, |J| \le s$, $|J| \le m$ and $S \subseteq I \times J$.

**Row and column lemma.** If row $r$ avoids $S$, the $m$ vertices of row $r$ form a directed $m$-cycle in $T - S$, so they
lie in one strong component. The same holds for a column that avoids $S$, with an $n$-cycle.

**Lemma 1 (winding).** A strong component of $T - S$ with at least two vertices meets every row or every column.

*Proof.* Suppose a component $C$ misses row $r_0$ and column $c_0$. For $z = (i, j)$ put
$\Phi(z) = \mathrm{val}(i - r_0 - 1) + \mathrm{val}(j - c_0 - 1)$, where $\mathrm{val}$ is the representative in
$\{0, \dots, n-1\}$ or $\{0, \dots, m-1\}$. Let $b \to c$ be an arc of $T - S$ with $b, c \in C$. For a row step,
$i \ne r_0$ gives $i - r_0 \ne 0$, so $\mathrm{val}(i + 1 - r_0 - 1) = \mathrm{val}(i - r_0 - 1) + 1$ and $\Phi(c) = \Phi(b) + 1$.
Column steps are the same. Every vertex on a closed walk through a vertex of $C$ lies in $C$, so $\Phi$ increases strictly
along any nontrivial closed walk inside $C$, which is impossible. Hence $C$ is a single vertex. ∎

So a component with at least two vertices has at least $\min(n, m) = m$ vertices.

**Lemma 2 (singletons).** If $\{v\}$ is a strong component of $T - S$, then $v \in (I \times J) \setminus S$.

*Proof.* If the row of $v$ avoids $S$, the row lemma puts $v$ and its row neighbour (distinct, since $m \ge 2$) in one
component. The column case is the same, using $n \ge 2$. ∎

**Lower bound.** For every separating $S$, $m \cdot \omega(T - S) \le |S| \cdot K$.

*Case $s < m$.* Then $|I| \le s < n$ and $|J| \le s < m$, so some row $r_0$ and some column $c_0$ avoid $S$. Every vertex in an
$S$-free row or column is strongly connected to $(r_0, c_0)$: walk along its free row to column $c_0$ and then along column
$c_0$, or along its free column to row $r_0$ and then along row $r_0$. Every other vertex lies in $(I \times J) \setminus S$. So
$\omega \le 1 + |I||J| - s \le 1 + s^2 - s$. Since $\omega \ge 2$, $s \ge 1$. Then

$$s K - m(s^2 - s + 1) = s(n - m) + m\bigl(s(m - s) - 1\bigr) \ge 0,$$

because $s(m - s) \ge 1$. (The case $s = 0$ gives $\omega \le 1$, so $\emptyset$ is not separating.)

*Case $s \ge m$.* Let $\sigma$ be the number of singleton components and $\beta$ the number of the others. By Lemma 2,
$\sigma \le |I||J| - s \le sm - s$. By Lemma 1, the other components have at least $m$ vertices each, and the components
partition the $nm - s$ vertices of $T - S$, so $\sigma + m\beta \le nm - s$. Then

$$m\omega = m\sigma + m\beta \le (m - 1)\sigma + nm - s \le (m - 1)(sm - s) + nm - s = s(m^2 - 2m) + nm \le sK,$$

using $nm \le sn$. ∎

**Upper bound (Ferland's set).** Let $S^* = \{(i, j) : i < m,\ i + j = m - 1\}$ (0-indexed), so $|S^*| = m$. Define

$$\pi(i, j) = \begin{cases} m + i & i \ge m, \\ i + j & i < m,\ i + j \ge m, \\ n + m + i + j & i < m,\ i + j \le m - 2. \end{cases}$$

The three regions are the lower-right triangle of the $m \times m$ block, the rows $m, \dots, n-1$, and the upper-left triangle.
A case check over the two arc types, with and without wrap-around, shows that every arc of $T - S^*$ increases $\pi$ strictly,
except column steps inside a row $i \ge m$, which keep $\pi$ and the row fixed. So strongly connected vertices have equal $\pi$
and lie in the same row. In a block row ($i < m$), $\pi$ determines $j$. Hence the $m^2 - m$ block vertices off $S^*$ and the
vertices $(i, 0)$ for $m \le i < n$ lie in pairwise different components, and $\omega(T - S^*) \ge m^2 - m + n - m = K$. The
lower bound with $|S^*| = m$ gives $\omega(T - S^*) \le K$, so $\omega(T - S^*) = K$.

Combining the bounds, $\tau(T) = \min_S |S|/\omega(T - S) = m/K$. ∎

## Theorem B (Conjecture 4.2 is false)

**Theorem B.** Let $n \ge 4$ and $\lceil n/2 \rceil \le m \le n - 2$. Every graph with $n$ vertices and $m$ edges has toughness $0$.
The digraph $D_{n,m}$ formed by the directed cycle $u \to u + 1$ on $\mathbb{Z}_n$ and the $2m - n$ chords $u \to u + 2$
($0 \le u < 2m - n$) is simple, has exactly $2m$ arcs, is strongly connected, and has $\tau(D_{n,m}) \ge 1/(n-1) > 0$.

*Proof.* A connected graph on $n$ vertices has at least $n - 1$ edges, so a graph with $m \le n - 2$ edges is disconnected.
Then $S = \emptyset$ is separating, and its toughness is $0/\omega = 0$. Since the underlying simple graph of a multigraph with
$m$ edges has at most $m$ edges, the same holds for multigraphs.

The chords have $u + 2 < n$ because $2m - n \le n - 4$, so they are distinct from each other and from the cycle arcs, and there are
no loops for $n \ge 3$. Each vertex has out-degree $1$ or $2$, and the total is $n + (2m - n) = 2m$. The cycle arcs make
$D_{n,m}$ strongly connected, so a separating set $S$ is nonempty. Also $\omega(D - S) \le n - |S|$. Hence

$$\frac{|S|}{\omega(D - S)} \ge \frac{|S|}{n - |S|} \ge \frac{1}{n - 1}$$

for $1 \le |S| \le n - 1$. ∎

So for these $(n, m)$ the digraph maximum is positive and the graph maximum is $0$. The smallest case is $n = 4$, $m = 2$: the
directed 4-cycle has $\tau = 1/3$, and every graph with 4 vertices and 2 edges is disconnected.

The conjecture holds for $m < n/2$ (fewer than $n$ arcs, so neither family has a strongly connected member), for $m = n - 1$
(some vertex has in-degree at most $1$, so $\tau \le 1/2$, attained by the path $P_n$), and for $m = n$ ($\tau \le 1$ by Ferland's
Theorem 4.1, attained by the undirected $C_n$). The case $m \ge n + 1$ is open; exhaustive search for $n \le 5$ finds no
failure there.

## Lean formalization

[`FerlandDirectedTorusToughness.lean`](../../lean/Conjectures/FerlandDirectedTorusToughness.lean) defines strong components,
$\omega$, toughness (in `WithTop ℚ`, with `⊤` for no separating set), graph toughness and `dirTorus n m` from first principles.
It proves `torus_lower_bound`, `numComp_antiDiag`, `torus_toughness` (bundled as `ferland_torus_toughness` and
`ferland_torus_conjecture_true`), `ferland_conj42_counterexample` and `ferland_conjecture_4_2_false`.
