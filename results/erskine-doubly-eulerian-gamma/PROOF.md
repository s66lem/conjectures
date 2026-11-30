# Proof: doubly Eulerian graphs $\Gamma(a, b, c)$

Source: G. Erskine, T. S. Griggs, R. Lewis, J. Tuite, *Mutually avoiding Eulerian circuits*, *Ars Math. Contemp.* **26** (2026) #P3.09, arXiv:2304.11021, Problem 6.8.

## Definitions

Let $G$ be an Eulerian graph with $m$ edges. Two Eulerian circuits $C_1 = u, v_1, \dots, v_{m-1}, u$ and $C_2 = u, w_1, \dots, w_{m-1}, u$ are *avoiding* if $v_i \ne w_i$ and $v_i$ is not adjacent to $w_i$ for $1 \le i \le m - 1$. $G$ is *doubly Eulerian* if it has a pair of avoiding Eulerian circuits starting from every vertex.

For $a, b, c \ge 1$, $\Gamma(a, b, c)$ is the cycle $u\,A\,v\,B\,w\,C\,u$, where the paths $A$ ($u$ to $v$), $B$ ($v$ to $w$), $C$ ($w$ to $u$) have $a$, $b$, $c$ internal vertices, together with the chords $\alpha = uv$, $\beta = vw$, $\gamma = wu$. It has $n = a + b + c + 3$ vertices and $m = a + b + c + 6$ edges. Write $H = \{u, v, w\}$ and $|X|$ for the number of internal vertices of a path $X$; $A_i$ is the vertex of $A$ at distance $i$ from $u$. Walker $W_j$ is at $P_j(t)$ after $t$ steps.

Every Hamiltonian Eulerian graph with edge excess $3$ is some $\Gamma(a, b, c)$: the three non-cycle edges form an even subgraph, hence a triangle. Graphs with edge excess at most $2$ are not Hamiltonian (paper, Section 6).

## Theorem

For $a, b, c \ge 1$, $\Gamma(a, b, c)$ is doubly Eulerian if and only if $a$, $b$, $c$ are even, $\min(a, b, c) \ge 4$ and $\max(a, b, c) - \min(a, b, c) \le 2$.

**Corollary.** No $\Gamma$ of even order and no $\Gamma$ of order at most $13$ is doubly Eulerian. For each odd $n \ge 15$ there is exactly one doubly Eulerian $\Gamma$ of order $n$ up to isomorphism: $\Gamma(2k, 2k, 2k)$ for $n = 6k + 3$, $\Gamma(2k, 2k, 2k + 2)$ for $n = 6k + 5$ and $\Gamma(2k, 2k + 2, 2k + 2)$ for $n = 6k + 7$, with $k \ge 2$.

*Proof of the corollary.* With $4 \le a \le b \le c \le a + 2$ all even, $(a, b, c)$ is $(a, a, a)$, $(a, a, a + 2)$ or $(a, a + 2, a + 2)$, of orders $3a + 3$, $3a + 5$, $3a + 7$, which are odd, at least $15$, and pairwise distinct modulo $6$. $\square$

**Symmetries.** The rotation $u \to v \to w$, $A \to B \to C$ gives $\Gamma(a, b, c) \cong \Gamma(b, c, a)$; the reflection fixing $A$ setwise and swapping $u, v$ gives $\Gamma(a, b, c) \cong \Gamma(a, c, b)$. Isomorphisms carry avoiding pairs to avoiding pairs, and the condition of the theorem is symmetric.

## Forced moves

An internal path vertex has degree $2$. A circuit that enters it along one edge must leave along the other, since an edge is never used twice. Hence once a walker enters a path at one end, it traverses the path to the other end at unit speed. The same holds backwards in time. If two circuits start at an internal vertex $s$, they leave by different edges, since otherwise $P_1(1) = P_2(1)$. The last step of a circuit uses the edge at $s$ that its first step did not use.

## Necessity

**N0 (parity; paper).** Suppose $|X| = 2h + 1$ is odd, with endpoints $x, y$. Start both circuits at the middle vertex of $X$. They leave in opposite directions and reach $x$ and $y$ at time $h + 1 < m$. Since $x$ and $y$ are joined by a chord, the circuits are not avoiding. Hence $a$, $b$, $c$ are even.

**N1 (balance).** Let $a = 2h \ge 2$ and $b \equiv c \pmod 2$. We show $b \le c + 2$. Suppose $b \ge c + 4$ and write $b = c + 2d$ with $d \ge 2$. Start at $s = A_{h+1}$, at distance $h$ from $v$ and $h + 1$ from $u$. One walker, say $W_1$, steps towards $v$; then $P_1(h) = v$, $P_1(h - 1) = A_a$, and $P_2(h + 1) = u$.

* At time $h + 1$: $P_1(h + 1)$ is a neighbour of $v$. It is not $A_a$ (that edge was just used), not $u$ ($= P_2(h + 1)$) and not $w$ (adjacent to $u$). So $W_1$ enters $B$ and $P_1(h + j) = B_j$ for $0 \le j \le b + 1$, where $B_0 = v$ and $B_{b+1} = w$.
* $W_1$ left $s$ towards $v$, so it returns to $s$ from the $u$ side: $P_1(m - h - 1) = u$. $W_2$ returns from the $v$ side: $P_2(m - h) = v$ and $P_2(m - h + 1) = A_a$.
* At time $m - h - 1$: $P_2(m - h - 1)$ is a neighbour of $v$ other than $A_a$, $u$ ($= P_1(m - h - 1)$) and $w$ (adjacent to $u$), so it is $B_1$. Backwards from $v$, $P_2(m - h - j) = B_j$ for $0 \le j \le b + 1$.
* With $k = c + d + 3 \le b + 1$ and $m - h - k = h + k$ we get $P_1(h + k) = B_k = P_2(h + k)$ at time $0 < h + k < m$.

So $b \le c + 2$. Applied to the six graphs $\Gamma(\sigma(a, b, c))$, which are all doubly Eulerian by the symmetries, together with N0, this gives all six inequalities $|x - y| \le 2$ between the parameters.

**N2.** If moreover $\min(a, b, c) = 2$, the parameters lie in $\{2, 4\}$ and, up to symmetry, the graph is $\Gamma(2, 2, 2)$, $\Gamma(2, 2, 4)$ or $\Gamma(2, 4, 4)$. Exhaustive search over pairs of trails from one start vertex (label $1$, $8$, $5$ respectively in the labelling $u = 0$, $A = 1, \dots, a$, $v = a + 1, \dots$) finds no avoiding pair. The search tree has $49$, $67$ and $185$ nodes. In the Lean file this search is a kernel computation with a proved soundness lemma.

## Sufficiency

Let $a, b, c$ be even, at least $4$, with pairwise differences at most $2$. By the symmetries it suffices to treat the start $u$ and the starts $A_i$ with $1 \le i \le a/2$. Starts $A_i$ with $i > a/2$ follow by the reflection, starts in $B$ and $C$ and at $v$, $w$ by rotation. Below, branch-vertex visit times are listed as vertex:time.

**Start $u$.** $W_1 = u\,A\,v\,B\,w\,C\,u\,\alpha\,v\,\beta\,w\,\gamma\,u$ and $W_2 = u\,\alpha\,v\,\beta\,w\,\gamma\,u\,A\,v\,B\,w\,C\,u$.
$W_1$: $v{:}a{+}1$, $w{:}a{+}b{+}2$, $u{:}a{+}b{+}c{+}3$, $v{:}a{+}b{+}c{+}4$, $w{:}a{+}b{+}c{+}5$. $W_2$: $v{:}1$, $w{:}2$, $u{:}3$, $v{:}a{+}4$, $w{:}a{+}b{+}5$.
All visit times are distinct (using $c \ge 4$), and visits of a common vertex are at least $2$ apart. Both walkers traverse $A$, $B$, $C$ in the same direction with entry offset $3$, so on the paths they stay $3$ apart.

**Start $A_i$, $1 \le i \le a/2 - 1$.** Let $p = i$, $q = a + 1 - i$, $d = q - p$ (odd, $3 \le d \le a - 1$).
$W_1$: $s \to v$ along $A$, then $B$, $\gamma$, $C$ (from $u$ to $w$), $\beta$, $\alpha$, then $A$ from $u$ to $s$.
$W_2$: $s \to u$ along $A$, then $\alpha$, $B$, $\gamma$, $C$, $\beta$, then $A$ from $v$ to $s$.
Relative to time $p$: $W_1$ visits $v{:}d$, $w{:}d{+}b{+}1$, $u{:}d{+}b{+}2$, $w{:}d{+}b{+}c{+}3$, $v{:}d{+}b{+}c{+}4$, $u{:}d{+}b{+}c{+}5$; $W_2$ visits $u{:}0$, $v{:}1$, $w{:}b{+}2$, $u{:}b{+}3$, $w{:}b{+}c{+}4$, $v{:}b{+}c{+}5$.
The visit times are disjoint because $d \notin \{1, 2\}$, $d < b + 2$ and $d \notin \{c + 2, c + 3\}$. Same-vertex gaps are $d - 1 \ge 2$, $c + 3 - d \ge 2$ and larger. $B$ and $C$ are traversed in the same direction with offset $d - 1 \ge 2$. On $A$ the opposite traversals have time windows $[0, q]$ against $[m - q, m]$ and $[0, p]$ against $[m - p, m]$, which are separated by at least $2$ since $m > 2a + 4$.

**Start $A_{a/2}$.** Let $p = a/2$.
$W_1$: $s \to u$ along $A$, then $C$ (from $u$ to $w$), $B$ (from $w$ to $v$), $\alpha$, $\gamma$, $\beta$, then $A$ from $v$ to $s$.
$W_2$: $s \to v$ along $A$, then $\alpha$, $\gamma$, $B$ (from $w$ to $v$), $\beta$, $C$ (from $w$ to $u$), then $A$ from $u$ to $s$.
Relative to $p$: $W_1$ visits $w{:}c{+}1$, $v{:}b{+}c{+}2$, $u{:}b{+}c{+}3$, $w{:}b{+}c{+}4$, $v{:}b{+}c{+}5$; $W_2$ visits $v{:}1$, $u{:}2$, $w{:}3$, $v{:}b{+}4$, $w{:}b{+}5$, $u{:}b{+}c{+}6$.
The visit times are disjoint because $c \ge 4$ and $c - b \notin \{3, 4\}$. Same-vertex gaps are at least $2$ (they include $c - 2$ and $b + 4 - c$). $C$ is traversed in opposite directions, $u \to w$ during $[p, p + c + 1]$ and $w \to u$ during $[p + b + 5, p + b + c + 6]$, with gap $b + 4 - c \ge 2$. $B$ is traversed in the same direction with offset $c - 2 \ge 2$. $A$ is handled as before.

**Why these checks suffice.** Two walkers at time $0 < t < m$ are equal or adjacent only if (i) both are in $H$; or (ii) one is at $x \in H$ and the other at a path neighbour of $x$, in which case the second walker visits $x$ at time $t \pm 1$; or (iii) both are internal to the same path at distance at most $1$. Distinct visit times exclude (i), gaps of at least $2$ exclude (ii), and the traversal comparisons exclude (iii): for same-direction traversals the distance equals the entry offset; for opposite traversals the distance changes by $2$ per step, so separated windows never meet. $\square$

## Formalization

[`lean/Conjectures/ErskineDoublyEulerianGamma.lean`](../../lean/Conjectures/ErskineDoublyEulerianGamma.lean) follows this proof. The three explicit circuit pairs are closed-form label sequences (`wU1`, `wU2`, `wA1`, `wA2`, `wH1`, `wH2`). Their circuit and avoidance properties reduce to linear arithmetic per time segment (`omega`). Surjectivity onto the edge set comes from counting: the edge set has $a + b + c + 6$ elements. Necessity uses the forced-move lemmas `pass`, `run_up`, `run_dn`, `run_bwd_up` and `run_bwd_dn`. N2 uses `decide +kernel` on the search `level`, justified by `sound_nat`.
