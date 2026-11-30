# Proof: Conjecture 4.1 of Budden–Moun–Jakhar–Prange is false

## Setting

A $t$-coloring of $K_p$ is *connected* if every color class is a connected spanning subgraph. For $p \ge 2t$ it is *strongly connected* if it is connected and there are distinct vertices $x_1, \dots, x_{p-2t}$ such that every color class stays connected after deleting $x_1, \dots, x_\ell$, for each $\ell \le p - 2t$. Then $rc(G_1, \dots, G_t)$ is the least $p \ge 2t$ such that every strongly connected $t$-coloring of $K_p$ contains $G_c$ in color $c$ for some $c$. The tuple is *Ramsey-connected* when $rc = r$.

**Conjecture 4.1** (Budden, Moun, Jakhar, Prange, *Australas. J. Combin.* **95**(2) (2026), 364–380): for $t \ge 2$ and all $n_i \ge 3$, the tuple $(K_{1,n_1}, \dots, K_{1,n_t})$ is Ramsey-connected.

Write $a_c = n_c - 1$. A coloring avoids every $K_{1,n_c}$ in color $c$ iff every vertex has color-$c$ degree $\deg_c(v) \le a_c$. Every vertex satisfies $\sum_c \deg_c(v) = p - 1$.

## 1. Burr–Roberts theorem

Let $N = \sum n_i$ and let $k$ be the number of even $n_i$. Then $r = N - t + 1$ if $k \ge 2$ is even, and $r = N - t + 2$ otherwise (all $n_i \ge 1$, $t \ge 1$).

Parity: $N \equiv t - k \pmod 2$, so $\sum a_c = N - t \equiv k \pmod 2$.

**Upper bound.** Let $p = r$ and suppose a coloring of $K_p$ avoids the stars.
- If $k = 0$ or $k$ is odd, then $p - 1 = \sum a_c + 1 > \sum_c \deg_c(v)$, which is impossible.
- If $k \ge 2$ is even, then $p - 1 = \sum a_c$. Equality forces $\deg_c(v) = a_c$ for every $v$ and $c$. Pick $c$ with $n_c$ even, so $a_c$ is odd. Since $\sum a_c$ is even, $p$ is odd. Then $\sum_v \deg_c(v) = p\,a_c$ is odd, which contradicts the handshake lemma.

**Lower bound.** Let $p = r - 1$. It suffices to color $K_p$ with $\deg_c \le a_c$, because restricting to fewer vertices only lowers degrees.
- *Even $p = 2m$* (when $k$ is odd, or when $k \ge 2$ is even). Use the round-robin 1-factorization of $K_{2m}$ on $\mathbb{Z}_{2m-1} \cup \{\infty\}$. Edge $\{u, v\}$ of finite vertices goes in matching $j$ with $2j \equiv u + v \pmod{2m-1}$, and $\{\infty, v\}$ goes in matching $v$. Each vertex meets each matching at most once. We have $2m - 1 \le \sum a_c$, so we can give at most $a_c$ matchings to color $c$.
- *Odd $p = 2m + 1$* (when $k = 0$, so every $a_c$ is even and $m = \sum a_c / 2$). Use the length classes $\{u, v\}$ with $\min(u - v, v - u) \bmod p = j + 1$, for $j < m$. Each class is 2-regular. Give $a_c/2$ classes to color $c$.

## 2. Obstruction theorem

**Theorem.** Let $p \ge 2t + 2$, let $\delta = \sum_c a_c - (p - 1)$, and let $s = \#\{c : n_c = 3\}$. If $s \ge \delta + 2$, then no strongly connected $t$-coloring of $K_p$ avoids the stars.

**Proof.** Since $p - 2t \ge 2$, the removal sequence has distinct first vertices $x_1, x_2$. Fix $c$ with $a_c = 2$, let $G = G_c$, and let $e_c = 1$ if $x_1x_2$ has color $c$ and $e_c = 0$ otherwise. By strong connectivity with $\ell = 2$, $H = G[V \setminus \{x_1, x_2\}]$ is connected on $p - 2$ vertices. Hence $|E(H)| \ge p - 3$.

The edges of $H$, the edges at $x_1$ and the edges at $x_2$ are all edges of $G$. The edges at $x_1$ and at $x_2$ share at most the edge $x_1x_2$, and only when $e_c = 1$. So
$$|E(G)| \ge |E(H)| + \deg(x_1) + \deg(x_2) - e_c.$$
By the handshake lemma and $\deg \le 2$,
$$2|E(G)| = \sum_v \deg(v) \le 2(p - 2) + \deg(x_1) + \deg(x_2).$$
Combining the three inequalities gives
$$\deg_c(x_1) + \deg_c(x_2) \le 2 + 2e_c.$$

Sum this over the $s$ colors with $n_c = 3$. Since $\sum_c e_c \le 1$, the left side is at most $2s + 2$. For each $x \in \{x_1, x_2\}$, using $\deg_c(x) \le a_c$ on the other colors,
$$\sum_{n_c = 3} \deg_c(x) \ge (p - 1) - \Bigl(\sum_c a_c - 2s\Bigr).$$
Adding the bounds for $x_1$ and $x_2$ gives $2(p - 1) - 2\sum_c a_c + 4s \le 2s + 2$, that is, $s \le \delta + 1$. This contradicts $s \ge \delta + 2$. $\blacksquare$

**Corollary.** Let $t \ge 1$, all $n_i \ge 1$, $p = r - 1 \ge 2t + 2$ and $s \ge \delta + 2$. Then $rc \le r - 1 < r$, so the tuple is not Ramsey-connected. For $p = r - 1$ we have $\delta = 1$ in the first case of the Burr–Roberts formula ($k \ge 2$ even) and $\delta = 0$ in the second.

## 3. Counterexamples

- **Case A, $(3, \dots, 3, m)$** with $t \ge 3$ and $m \ge 4$: $r = 2t + m - 1$, $p = 2t + m - 2 \ge 2t + 2$, $\delta = 0$ and $s = t - 1 \ge 2$.
- **Case B, $(3, \dots, 3, 4, 4)$** with $t \ge 5$: $r = 2t + 3$, $p = 2t + 2$, $\delta = 1$ and $s = t - 2 \ge 3$.

So Conjecture 4.1 fails for every $t \ge 3$. The smallest example is $(3, 3, 4)$.

## 4. Exact value $rc(K_{1,3}, K_{1,3}, K_{1,4}) = 8$

By Burr–Roberts, $r = 9$. The obstruction applies at $p = 8$ ($\delta = 0$, $s = 2$), so $rc \le 8$.

For the lower bound we need strongly connected avoiding colorings of $K_6$ and $K_7$:
- On $K_6$, three Walecki Hamiltonian paths.
- On $K_7$ (table `tbl7` in the Lean file), colors 1 and 2 are Hamiltonian cycles, color 3 has maximum degree 3, and the removal sequence is $(0)$.

Connectivity is certified by explicit spanning trees, given as parent and rank tables. Vertex 0 is a leaf of every tree.

## 5. Computational evidence (not formalized)

An exact SAT model (pysat/CaDiCaL) gives $rc(3,3,5) = 9$, $rc(3,3,6) = 10$, $rc(3,3,3,4) = 10$, $rc(3,3,4,5) = 12$ and $rc(3,3,3,5) = 10 = r - 2$.

The same model supports the following refined conjecture: for $t \ge 3$, the tuple is Ramsey-connected iff $s \le \delta + 1$ or all $n_i = 3$. It agrees for all $t = 3$ tuples with $n_i \le 7$ and all $t = 4$ tuples with $n_i \le 6$.
