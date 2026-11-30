# Proof

Source: B. Brešar, J. Hedžet, M. A. Henning, *On polluted bootstrap percolation in Cartesian grids*,
Australas. J. Combin. 96(1) (2026) 27–37, [arXiv:2506.18345](https://arxiv.org/abs/2506.18345).

## Setting

For a graph $H$ and $S \subseteq V(H)$, 2-neighbour bootstrap percolation repeatedly adds a vertex with at
least two infected neighbours. $S$ *percolates* if every vertex is eventually infected, and $m(H,2)$ is
the least size of a percolating set. For $G = P_m \square P_n$ and polluted vertices $A$, polluted
vertices are never infected, so the relevant number is $m(G-A,2)$, and

$$m_k^{\max}(G,2) = \max\{m(G-A,2) : A \subseteq V(G),\ |A| = k\}.$$

Theorem 3.7 of the paper: if $k \le \lceil (m-2)(n-2)/2 \rceil$ then
$m_k^{\max}(P_m\square P_n,2) \ge m(P_m\square P_n,2) + k$. Section 4 asks whether this lower bound is the
exact value.

**Answer.** No. The equality fails already for the $7\times 7$ grid with $k = 8$, for the
$8 \times 6$ grid with $k = 7$, and the gap $m_k^{\max} - (m + k)$ is unbounded.

Coordinates below are $0$-indexed: $V(G) = \{0,\dots,m-1\} \times \{0,\dots,n-1\}$.

## 1. Perimeter

For a graph $H$ whose vertices have degree at most 4 and a vertex set $X$, let $d_X(v)$ be the number of
neighbours of $v$ in $X$ and

$$\mathrm{per}(X) = \sum_{v \in X} (4 - d_X(v)) = 4|X| - 2e(X).$$

For a subgraph of the grid this is the perimeter of the polyomino $X$. Write $\mathrm{per}(H)$ for
$\mathrm{per}(V(H))$.

**Lemma 1 (step).** If $v \notin X$ then $\mathrm{per}(X \cup \{v\}) = \mathrm{per}(X) + 4 - 2 d_X(v)$.

*Proof.* $v$ contributes $4 - d_X(v)$, and each of the $d_X(v)$ neighbours of $v$ in $X$ loses $1$.

**Lemma 2 (sequential order).** If $S$ percolates $H$, the vertices of $V(H) \setminus S$ can be listed
as $v_1, \dots, v_r$ so that each $v_t$ has $d_t \ge 2$ neighbours in $S \cup \{v_1,\dots,v_{t-1}\}$.

*Proof.* Take a maximal set $X \supseteq S$ that can be reached in this way. If some vertex were
infected by the bootstrap rule but not in $X$, the first such vertex in the bootstrap derivation has two
neighbours in $X$ and extends $X$.

Lemmas 1 and 2 give the identity

$$4|S| = \mathrm{per}(H) + 2e(S) + 2\sum_t (d_t - 2), \qquad (\ast)$$

and, since every term on the right is nonnegative, the perimeter bound $|S| \ge \mathrm{per}(H)/4$.

**Lemma 3 (leaf).** A vertex with at most one neighbour in $H$ lies in every percolating set.

**Lemma 4 (gadget bound).** Let $0 \le \ell \le 4$ and let $W \subseteq V(H)$ be a set of vertices,
each adjacent to at least $\ell$ vertices whose only neighbour is that vertex of $W$. Then every
percolating set satisfies

$$4|S| \ge \mathrm{per}(H) + (2\ell - 4)|W|.$$

*Proof.* By Lemma 3 the leaves lie in $S$. Let $\psi(X) = \mathrm{per}(X) + (2\ell-4)|W \cap X|$. Adding
$v \notin W$ changes $\psi$ by $4 - 2d \le 0$. Adding $v \in W$ happens with $d \ge \ell$ (its leaves are
already infected) and changes $\psi$ by $4 - 2d + 2\ell - 4 \le 0$. So
$\mathrm{per}(H) + (2\ell-4)|W| = \psi(V(H)) \le \psi(S)$. Each $w \in W \cap S$ has at least $\ell$
neighbours in $S$, so $\mathrm{per}(S) \le 4|S| - \ell|W \cap S|$, and
$\psi(S) \le 4|S| - (4-\ell)|W\cap S| \le 4|S|$.

## 2. The unpolluted grid

**Proposition 5.** $m(P_m \square P_n, 2) = \lceil (m+n)/2 \rceil$ for $m, n \ge 1$.

*Proof.* Lower bound: $\mathrm{per}(G) = 2(m+n)$, since a vertex $(i,j)$ misses one neighbour for each of
$i = 0$, $i = m-1$, $j = 0$, $j = n-1$. Upper bound for $m \le n$: take the diagonal $(t,t)$,
$t < m$, and the cells $(0, \min(2t - m + 1, n-1))$ for $m \le t < \lceil (m+n)/2 \rceil$. The diagonal
fills the left $m \times m$ square ($(i,j)$ with $j > i$ has neighbours $(i,j-1)$ and $(i+1,j)$, closer to
the diagonal). Each further cell $(0, m+2r+1)$ fills columns $m+2r$ and $m+2r+1$, and the last cell is
moved to column $n-1$ when $n - m$ is odd. The case $m > n$ follows by transposition.

## 3. Removing an independent set of interior vertices

**Lemma 6.** If $A$ is an independent set of interior (degree 4) vertices of $G$, then
$\mathrm{per}(G - A) = 2(m+n) + 4|A|$.

*Proof.* $\mathrm{per}(G-A) = \sum_{v \notin A} (4 - \deg_G v) + \sum_{v \notin A} |N(v) \cap A|$. The first
sum is $\mathrm{per}(G) - \sum_{a \in A}(4 - 4) = 2(m+n)$. By double counting and independence, the second
is $\sum_{a \in A} \deg_G a = 4|A|$.

## 4. Counterexamples

**$7 \times 7$, $k = 8$.** Let $w = (3,3)$ and
$A = \{w \pm (2,0),\ w \pm (0,2),\ w + (\pm 1, \pm 1)\}$. Then $|A| = 8 \le \lceil 25/2 \rceil = 13$,
$A$ is interior and independent, and the four neighbours of $w$ are leaves of $G - A$ attached to $w$
(the plus pentomino $N[w]$ is a component). Lemma 4 with $\ell = 4$, $|W| = 1$ and Lemma 6 give
$4|S| \ge 28 + 32 + 4 = 64$, so $m(G-A,2) \ge 16$. The 16-set

$$\{(0,0),(0,4),(0,6),(1,2),(2,0),(2,3),(2,5),(3,2),(3,4),(4,1),(4,3),(4,5),(5,2),(5,6),(6,0),(6,4)\}$$

percolates $G - A$ (5 synchronous rounds). Hence $m(G-A,2) = 16 > 15 = m(G,2) + k$.

**$8 \times 6$, $k = 7$.** Let $w = (3,2)$ and $A = \{(5,2),(4,3),(4,1),(1,2),(2,3),(2,1),(3,4)\}$, so
$7 \le \lceil 24/2 \rceil = 12$. The cells $(4,2),(2,2),(3,3)$ are leaves attached to $w$. Lemma 4 with
$\ell = 3$ gives $4|S| \ge 28 + 28 + 2 = 58$, so $|S| \ge 15$. The 15-set

$$\{(0,0),(0,4),(1,1),(1,3),(2,2),(2,4),(3,0),(3,3),(3,5),(4,2),(5,0),(5,3),(5,5),(6,2),(7,1)\}$$

percolates $G - A$ (4 rounds). Hence $m(G-A,2) = 15 > 14 = m(G,2) + k$.

## 5. Unbounded gap

Let $p \ge 1$, $m = 7$, $n = 6p+1$, and take centres $w_s = (3, 6s+3)$ for $0 \le s < p$. Let $A$ be the
union of their rings; in residue form, $(i,j) \in A$ iff, with $r = j \bmod 6$,
$r = 3 \wedge i \in \{1,5\}$, or $r \in \{1,5\} \wedge i = 3$, or $r \in \{2,4\} \wedge i \in \{2,4\}$.
Then $|A| = 8p \le \lceil 5(6p-1)/2 \rceil = 15p - 2$, all cells of $A$ have $i + j$ even, so $A$ is
independent, and $A$ is interior. Every arm of every $w_s$ is a leaf. Lemmas 4 and 6 give

$$4|S| \ge 2(6p + 8) + 32p + 4p = 48p + 16, \qquad m(G-A,2) \ge 12p + 4 = m(G,2) + k + p,$$

since $m(G,2) = \lceil (6p+8)/2 \rceil = 3p + 4$. Therefore
$m_k^{\max}(P_m\square P_n,2) - (m(P_m\square P_n,2) + k) \ge p$ with $k = 8p$, which is unbounded.

## 6. What remains open

- $k = \lceil (m-2)(n-2)/2 \rceil$ exactly: the plus gadget needs the gadget centre to stay outside $A$,
  so the construction uses $k \le K - 1$ from one colour class; the extreme value was not settled.
- $k \le 6$ on large grids: no gadget with this few removed cells was found. Exhaustive search found no
  counterexample on grids up to $6 \times 5$ for every $k$, nor for interior $A$ on $6\times 6$ ($k\le 8$),
  $7 \times 5$ ($k \le 8$) and $7 \times 6$ ($k \le 10$).
- The analogous question on tori was not considered.
- The value of $m_k^{\max}$ itself is not determined; only lower bounds above $m + k$ are given.
