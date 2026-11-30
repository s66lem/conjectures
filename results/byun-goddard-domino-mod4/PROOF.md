# Proof: one-hole domino tilings modulo 4

## Setting

Let $r = 2p-1$ and $c = 2q-1$ with $p, q \ge 1$. The board $R$ is $\{1,\dots,r\} \times \{1,\dots,c\}$ with orthogonal adjacency. A cell $(x, y)$ is **white** if $x + y$ is even and **black** otherwise. White cells split into

- **odd white** cells $W_o$: both coordinates odd;
- **even white** cells $W_e$: both coordinates even.

Let $B$ be the set of black cells. For a cell $h$, $a(r, c; h)$ is the number of domino tilings of $R \setminus \{h\}$. Equivalently, it is the number of perfect matchings of the grid graph on $R \setminus \{h\}$.

The source is S. H. Byun and W. Goddard, *A note on one-hole domino tilings of squares and rectangles*, Bull. ICA 107 (2026), 32–43 (`arXiv:2502.05918`).

> **Conjecture 2 (Byun–Goddard).** Except sometimes when $r$ and $c$ are both congruent to $3$ modulo $4$, $a(r, c; h)$ is a multiple of $4$ for every even white hole $h$.

**Theorem A.** Let $h = (2i, 2j)$ be an even white hole. Then
$$a(r, c; h) \equiv 2\,a(p-1, q-1; (i, j)) \pmod 4.$$

**Theorem B.** Let $h = (2i, 2j)$ be an even white hole. Then $a(r, c; h) \equiv 2 \pmod 4$ if and only if all of the following hold:

- $r \equiv c \equiv 3 \pmod 4$;
- $i$ and $j$ are odd;
- $\gcd(r+1, c+1) = 4$.

Otherwise $4 \mid a(r, c; h)$. In particular Conjecture 2 holds.

**Theorem C.** The number $\tau(P_p \square P_q)$ of spanning trees of the $p \times q$ grid is odd if and only if $\gcd(p, q) = 1$.

## 1. Notation for counts

For finite sets $X$ (cells) and $D$ (black cells), let $N(X, D)$ be the number of bijections $g : X \to D$ with $g(x)$ adjacent to $x$ for every $x$.

Every perfect matching of $R \setminus \{h\}$ pairs each white cell with an adjacent black cell. So when $h$ is white,
$$a(r, c; h) = N\bigl((W_o \cup W_e) \setminus \{h\},\ B\bigr).$$

**Black cells as edges.** A black cell $b = (x, y)$ has two white neighbours on one axis and up to two on the other.

- If $x$ is odd, its neighbours $(x, y \pm 1)$ are odd white and always on the board. Its neighbours $(x \pm 1, y)$ are even white, or off the board.
- If $x$ is even, the roles of the two axes swap.

Call the two odd-white neighbours $e_1(b)$ and $e_2(b)$. Then $b$ is the primal edge $e_1(b)e_2(b)$ of the grid $H$ on $W_o$. This grid is $P_p \square P_q$, with $(a, b) \leftrightarrow (2a+1, 2b+1)$.

Call the two cells on the other axis $d_1(b)$ and $d_2(b)$. They are even white or off the board.

**Parity of permanents.** Assume $|X| = |D|$ and consider the $0/1$ incidence matrix $M_{x,b} = [x \sim b]$. Its permanent is $N(X, D)$, and modulo $2$ the permanent equals the determinant. Over $\mathbb F_2$, a square matrix is invertible iff its left kernel is trivial iff its right kernel is trivial. Hence:

- **(V)** $N(X, D)$ is odd iff every $z : X \to \mathbb F_2$ with $\sum_{x \in X,\, x \sim d} z(x) = 0$ for all $d \in D$ is zero.
- **(E)** $N(X, D)$ is odd iff every $w : D \to \mathbb F_2$ with $\sum_{d \in D,\, d \sim x} w(d) = 0$ for all $x \in X$ is zero.

**Face parity.**

- (F1) For an even white cell $x$, the four black neighbours of $x$ are primal edges forming the $4$-cycle through $x \pm (1, \pm 1)$. So $\sum_{b \sim x} \bigl(z(e_1 b) + z(e_2 b)\bigr) = 0$ for every $z$.
- (F2) For an odd white cell $x$ and any $g$ vanishing off $W_e$, $\sum_{b \sim x} \bigl(g(d_1 b) + g(d_2 b)\bigr) = 0$. Each diagonal neighbour $x \pm (1, \pm 1)$ is counted twice. Black cells off the board contribute $0$, because their $d$-ends lie off the board.

**Connectivity.**

- (C1) If $z(e_1 b) = z(e_2 b)$ for every $b \in B$, then $z$ is constant on $W_o$. Walk along the first row, then down each column.
- (C2) If $g(d_1 b) + g(d_2 b) = 0$ for every $b \in B$, where $g$ is $z$ on $W_e$ and $0$ elsewhere, then $z = 0$ on $W_e$. The black cells $(1, 2y), (3, 2y), \dots$ propagate $z = 0$ down each even column.

**Counting.** $|W_o| = pq$, $|W_e| = (p-1)(q-1)$ and $|B| = p(q-1) + (p-1)q$. Hence $|W_o| + |W_e| = |B| + 1$.

## 2. The Temperley split

Split each matching by the set $D$ of black cells matched to even white cells. If $X_1 \cap X_2 = \varnothing$, then
$$N(X_1 \cup X_2, B) = \sum_{D \subseteq B} N(X_1, D)\, N(X_2, B \setminus D).$$

## 3. Theorem A

Let $h \in W_e$ and $U = W_e \setminus \{h\}$. By §2,
$$a = \sum_{D \subseteq B} N(U, D)\, N(W_o, B \setminus D).$$

**Lemma 3.1.** $N(W_o, F)$ is even for every $F \subseteq B$.

*Proof.* If $|F| \ne |W_o|$ the count is $0$. Otherwise apply (V) with $z \equiv 1$. Each $b \in F$ has exactly two neighbours in $W_o$, so $z$ lies in the kernel, and $z \neq 0$. $\square$

**Lemma 3.2.** If $N(U, D)$ is odd, then $F = B \setminus D$ is primal-connected. That is, $z(e_1 b) = z(e_2 b)$ for all $b \in F$ forces $z$ to be constant on $W_o$.

*Proof.* Put $w(b) = z(e_1 b) + z(e_2 b)$. Then $w = 0$ on $F$. For $x \in U$, (F1) gives $\sum_{d \in D,\, d \sim x} w(d) = \sum_{b \sim x} w(b) = 0$. By (E), $w = 0$ on $D$ too, so $w = 0$ on $B$. Now (C1) applies. $\square$

**Lemma 3.3.** If $F \subseteq B$ is primal-connected and $|F| = |W_o|$, then $N(W_o, F) = 2$.

*Proof.* The count is even by Lemma 3.1. It remains to show that it is at least $1$ and at most $2$.

*At least $1$.* Since the count is even, (E) yields $w \ne 0$ on $F$ with $\sum_{d \sim x} w(d) = 0$ for every $x \in W_o$. Pick $b_0 \in F$ with $w(b_0) = 1$, and let $u = e_1(b_0)$. We claim that $N(W_o \setminus \{u\}, F \setminus \{b_0\})$ is odd. Then a bijection of these sets, extended by $u \mapsto b_0$, is a bijection $W_o \to F$.

To prove the claim, use (V). Let $z$ satisfy the kernel equations on $F \setminus \{b_0\}$, and let $\tilde z$ equal $z$ except that $\tilde z(u) = 0$. The equations say $\tilde z(e_1 d) = \tilde z(e_2 d)$ for $d \neq b_0$. Double counting gives
$$\sum_{d \in F} w(d)\bigl(\tilde z(e_1 d) + \tilde z(e_2 d)\bigr) = \sum_{x \in W_o} \tilde z(x) \sum_{d \in F,\, d \sim x} w(d) = 0.$$
Every term with $d \ne b_0$ vanishes and $w(b_0) = 1$, so the equation also holds at $b_0$. By connectivity $\tilde z$ is constant, and $\tilde z(u) = 0$, so $z = 0$ on $W_o \setminus \{u\}$.

*At most $2$.* Fix one bijection $g_0$ and let $s(x)$ be the other end of the edge $g_0(x)$. For any bijection $g$, let $T(g) = \{x : g(x) \neq g_0(x)\}$. We check three facts.

- $T = T(g)$ is mapped onto itself by $s$.
  - *Closed:* suppose $x \in T$ but $g(s x) = g_0(s x)$. The edge $g_0(x)$ is $g(w)$ for some $w \in \{x, s x\}$. If $w = x$ then $g(x) = g_0(x)$, contradicting $x \in T$. If $w = s x$ then $g_0(s x) = g(s x) = g_0(x)$, so $s x = x$, which is impossible.
  - *Onto:* for $x \in T$, the edge $g(x)$ is $g_0(u)$ for a $u \ne x$ with $s u = x$, and this $u$ lies in $T$.
- $T(g)$ determines $g$. Finiteness makes $s$ injective on $T$, so for $x \in T$ the value $g(x) = g_0(s^{-1}x)$ is forced.
- Any two nonempty sets $T_1 = T(g_1)$ and $T_2 = T(g_2)$ coincide. The basin $\{x : \exists k,\ s^k x \in T_2\}$ is closed under $F$-adjacency and nonempty, so by connectivity it is all of $W_o$. Iterating the surjectivity of $s$ on $T_1$ a large number of times $K$ then gives $T_1 \subseteq T_2$, since $T_2$ is closed under $s$. By symmetry $T_1 = T_2$.

So $T$ is injective with image in $\{\varnothing, T_0\}$, and the count is at most $2$. $\square$

**Proof of Theorem A.** Fix $D$.

- If $N(U, D)$ is odd, then $|D| = |U|$. So $|B \setminus D| = |B| - |W_e| + 1 = |W_o|$. By Lemmas 3.2 and 3.3 the $D$-term is $2 N(U, D)$.
- If $N(U, D)$ is even, then $N(W_o, B \setminus D)$ is even by Lemma 3.1. So the term is $\equiv 0 \equiv 2N(U, D) \pmod 4$.

Hence $a \equiv 2 \sum_D N(U, D) \pmod 4$, and only $\sum_D N(U,D) \bmod 2$ matters.

*Cauchy–Binet modulo 2.* $\sum_D N(U, D)$ counts the injections $g : U \to B$ along adjacency. Consider pairs $(\sigma, g)$ where $\sigma$ is a permutation of $U$, $g : U \to B$, and $g(u)$ is adjacent to both $u$ and $\sigma(u)$. Their number is
$$Q = \sum_\sigma \prod_u c(u, \sigma u),$$
where $c(u, v)$ is the number of common black neighbours of $u$ and $v$.

The following involution has fixed points exactly $(\mathrm{id}, g)$ with $g$ injective:

- if $g$ is not injective, compose $\sigma$ with the transposition of a chosen colliding pair of $g$;
- if $g$ is injective, map $(\sigma, g) \mapsto (\sigma^{-1}, g \circ \sigma^{-1})$.

So $\sum_D N(U, D) \equiv Q \pmod 2$.

For even white cells, the values of $c$ are:

- $c(u, u) = 4$;
- $c(u, v) = 1$ when $u$ and $v$ are at distance $2$ along a row or column;
- $c(u, v) = 0$ otherwise.

Hence $Q$ is congruent modulo $2$ to the number of fixed-point-free permutations of $U$ along distance-$2$ adjacency. Pairing $\sigma$ with $\sigma^{-1}$ leaves the involutions, which are the perfect matchings of $U$. Halving coordinates turns $U$ into the $(p-1) \times (q-1)$ board minus $(i, j)$. $\square$

## 4. Odd white holes

Let $h \in W_o$. By §2,
$$a = \sum_D N(W_e, D)\, N(W_o \setminus \{h\}, B \setminus D).$$

**Lemma 4.1.** If $N(W_o \setminus \{h\}, F)$ is odd, then $N(W_e, B \setminus F)$ is odd.

*Proof.* The sizes match by the counting identity. We apply (V) to $(W_e, B \setminus F)$. Let $z$ lie in the kernel, let $g$ be $z$ on $W_e$ and $0$ elsewhere, and put $w(b) = g(d_1 b) + g(d_2 b)$. Then $w = 0$ on $B \setminus F$. By (F2), $\sum_{d \in F,\, d \sim x} w(d) = 0$ for every $x \in W_o \setminus \{h\}$. By (E), $w = 0$ on $F$. Now (C2) gives $z = 0$. $\square$

Consequently, with sums over $F \subseteq B$,
$$a \equiv \sum_F N(W_o \setminus \{h\}, F) \equiv Q_h \pmod 2.$$
The second congruence is Cauchy–Binet modulo 2, where $Q_h = \sum_\sigma \prod_u c(u, \sigma u)$ is taken on $W_o \setminus \{h\}$.

Modulo $2$, $Q_h$ is the determinant of the reduced Laplacian of $H = P_p \square P_q$. So $Q_h$ is odd iff the only $z : W_o \to \mathbb F_2$ with $z(h) = 0$ and
$$\sum_{b \sim u} \bigl(z(u) + z(s_b u)\bigr) = 0 \quad (u \neq h)$$
is $z = 0$. Here $s_b u$ is the other end of $b$. Summing over all $u$ counts each edge twice, so the equation at $h$ follows from the others. Hence:

> $Q_h$ is odd iff every **even cut** of $P_p \square P_q$ is constant.

An even cut is a function $z$ such that every vertex has an even number of neighbours with a different value.

## 5. Even cuts of $P_p \square P_q$

Let $\psi_p : \mathbb Z \to \{0, \dots, p-1\}$ be the reflection of period $2p$:
$$\dots,\ 1,\ 0,\ 0,\ 1,\ \dots,\ p-1,\ p-1,\ \dots$$
A neighbour that is missing from the grid corresponds to $\psi_p(i \pm 1) = i$. Such a term contributes $z(v) + z(v) = 0$, so the even-cut condition at $(i, j)$ reads
$$y(\psi_p(i+1), j) + y(\psi_p(i-1), j) + y(i, \psi_q(j+1)) + y(i, \psi_q(j-1)) = 0.$$

**$\gcd(p, q) = 1$ implies that every even cut is constant.**

1. Let $X(i, j) = y(\psi_p i, \psi_q j)$ on $\mathbb Z^2$. Since $\{\psi(k \pm 1)\} = \{\psi(\psi k \pm 1)\}$ as multisets, $X(i\pm1, j) + X(i, j \pm 1)$ sums to $0$ at every point.
2. Put $F(i, j) = X(i+1, j) + X(i, j+1)$. Step 1 gives $F(i, j) = F(i-1, j-1)$, so $F(i, j) = \varphi(i - j)$. The function $\varphi$ has periods $2p$ and $2q$. By Bézout it has period $2$.
3. The reflection $X(-1-i, j) = X(i, j)$ gives $X(i+1, j+1) = X(i, j) + \varphi(-2-i-j)$.
4. Evaluating at $(-1, -1)$ gives $\varphi(0) = 0$.
5. Along the diagonal $j = i + 1$ we get $X(k, k+1) = X(0, 1) + k\,\varphi(1)$. Choose integers $a$ and $b$ with $pa + qb = 1$. The symmetry $(i, j) \mapsto (-2pa - 1 - i,\ 2qb - 1 - j)$ maps $(0, 1)$ to $(k', k'+1)$ with $k' = -2pa - 1$ odd. Hence $\varphi(1) = 0$.
6. Now $X$ is invariant along diagonals, and $X(i, 0)$ has periods $2p$ and $2q$, hence period $2$. So on the grid $y$ is a checkerboard $\alpha + \beta[(i+j) \text{ odd}]$.
7. Since $\gcd(p, q) = 1$, the grid is a single vertex or has a vertex of odd degree. A vertex of degree $1$ or $3$ in the even-cut equation forces $\beta = 0$.

**$\gcd(p, q) = d > 1$ gives a nonconstant even cut.** Take $y(i, j) = [\psi_d(i) = \psi_d(j)]$. Since $d \mid p$, we have $\psi_d \circ \psi_p = \psi_d$, so the condition at $(i, j)$ depends only on $u = \psi_d i$ and $v = \psi_d j$:
$$[\psi_d(u+1) = v] + [\psi_d(u-1) = v] + [u = \psi_d(v+1)] + [u = \psi_d(v-1)].$$
This sum is even for all $0 \le u, v < d$:

- $u = v$: the sum is twice a single indicator;
- $|u - v| = 1$: exactly two terms are $1$;
- otherwise: all terms are $0$.

Finally $y(0,0) = 1 \ne 0 = y(0,1)$.

## 6. Theorems C and B

**Theorem C.** For $T \subseteq E(P_p \square P_q)$, $T$ is a spanning tree iff $|T| = pq - 1$ and $T$ is connected. By (V), with the root $v_0$ removed, this holds iff the number of bijections $V \setminus \{v_0\} \to T$ along incidence is odd. Cauchy–Binet modulo 2 then gives $\tau \equiv Q_{v_0} \pmod 2$. Identify vertex $(a, b)$ with the cell $(2a+1, 2b+1)$ and edges with their midpoints, which are black cells. This turns $Q_{v_0}$ into $Q_h$ of §4 with $h = (1, 1)$. Apply §5.

**Theorem B.** By Theorem A, $a \equiv 2 \pmod 4$ iff $N := a(p-1, q-1; (i, j))$ is odd. Write $m = p - 1$ and $n = q - 1$.

- If $mn$ is even, the board minus a cell has an odd number of cells, so $N = 0$.
- Otherwise $m = 2p'-1$ and $n = 2q'-1$. Split on the colour of $(i, j)$:
  - $i + j$ odd: the hole is black, so there are $|W_o| + |W_e| = |B| + 1$ white cells against $|B| - 1$ black cells, and $N = 0$.
  - $i, j$ both even: $N$ is even by Theorem A applied to the smaller board.
  - $i, j$ both odd: by §4 and §5, $N$ is odd iff $\gcd(p', q') = 1$.

Finally:

- $m$ odd $\iff r \equiv 3 \pmod 4$;
- $r + 1 = 4p'$ and $c + 1 = 4q'$, so $\gcd(p', q') = 1 \iff \gcd(r+1, c+1) = 4$. $\blacksquare$
