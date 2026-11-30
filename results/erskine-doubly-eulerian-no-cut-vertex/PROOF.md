# Proof: 4-regular graphs without a cut vertex that are not doubly Eulerian, $n \ge 15$

**Theorem.** For every $n \ge 15$ there is a simple 4-regular graph of order $n$ that has no cut vertex and is not doubly Eulerian. This answers Problem 6.9 of Erskine–Griggs–Lewis–Tuite affirmatively for all $n \ge 15$. The order $n = 14$ is not covered and remains open.

## Definitions

Let $G$ have $m$ edges. Eulerian circuits $C_1 = u, v_1, \dots, v_{m-1}, u$ and $C_2 = u, w_1, \dots, w_{m-1}, u$ are *avoiding* if $v_i \ne w_i$ and $v_i w_i \notin E(G)$ for $1 \le i \le m-1$. $G$ is *doubly Eulerian* if it has an avoiding pair from every vertex. We read a circuit as a *walker* that is at position $P(t)$ at time $t \in \{0, \dots, m\}$; times $0 < t < m$ are *inner*. Two walkers *collide* at an inner time if they are equal or adjacent there.

## Construction

- $K = K_5 - \alpha\omega$: attachments $\alpha, \omega$ of degree 3 and three *full* vertices of degree 4, each adjacent to all other vertices of $K$.
- $F_r = C_r(1,2) - \{0,1\}$ for $5 \le r \le 9$: simple, attachments $0, 1$ of degree 3, all other degrees 4.
- $G(b,d,r) = \mathrm{ring}(B_0, K^b, C, F_r, K^d)$, where $B_0 = C = K$: the blocks in this cyclic order, joined by single edges $\omega_i\alpha_{i+1}$.

$G(b,d,r)$ is simple and 4-regular, of order $n = 10 + 5(b+d) + r$, with $m = 2n$ edges. For $d \ge 0$, $b \in \{d, d+1\}$, $5 \le r \le 9$ the orders are exactly the integers $n \ge 15$: $b = d$ gives $n \equiv 5, \dots, 9$ and $b = d + 1$ gives $n \equiv 0, \dots, 4 \pmod{10}$.

**No cut vertex.** Each block has a Hamiltonian $\alpha$–$\omega$ path: $\alpha$, the three full vertices, $\omega$ in $K$, and $0, 2, 3, \dots, r-1, 1$ in $F_r$. Together with the ring edges these paths form a Hamiltonian cycle of $G$. Deleting one vertex leaves a Hamiltonian path of the rest, so $G - v$ is connected for every $v$.

## Obstruction

Let $s = \alpha(B_0)$ and let $P$ be its ring neighbour, $\omega$ of the block before $B_0$. The neighbours of $s$ are the three full vertices of $B_0$ and $P$.

**Lemma 1 (two-edge cut).** Let $G$ be 4-regular and $S \subseteq V(G)$ with exactly two edges between $S$ and its complement. An Eulerian circuit from $x \notin S$ is in $S$ exactly at the times $a < t \le c$ for some $a < c$, with $c - a = 2|S|$. It enters $S$ through one boundary edge at step $a$ and leaves through the other at step $c$.

*Proof.* A step changes membership in $S$ only along a boundary edge, and each edge is used once, so membership changes at most twice. The circuit starts and ends outside $S$ and visits $S$ (every vertex has positive degree), so it changes exactly twice, at an entry step $a$ and an exit step $c$, through different boundary edges. Every vertex $v$ is left exactly $\deg(v)/2 = 2$ times: the steps at $v$ are in bijection with the edges at $v$, and departures equal arrivals on a closed walk. The departure times in $S$ are exactly $a+1, \dots, c$, hence $c - a = 2|S|$. ∎

**Lemma 2 (rigidity of $K$).** If two walkers are inside a copy of $K$ at inner times $t$ and $t+1$, they collide at $t$ or $t+1$.

*Proof.* The only distinct non-adjacent pair in $K$ is $\{\alpha, \omega\}$. From $\alpha$ or $\omega$ a step inside $K$ goes to a full vertex, and two full vertices are equal or adjacent. ∎

Suppose $C_1, C_2$ are avoiding circuits from $s$. At time 1 each is at a full vertex of $B_0$ or at $P$. Two full vertices collide and two copies of $P$ are equal, so exactly one circuit, say $Z$, starts with the edge $sP$; call the other $W$.

1. **$Z$ in $B_0$.** Apply Lemma 1 to $T = V \setminus B_0$, $|T| = n - 5$. $Z$ enters $T$ at step 0, so it is in $T$ exactly at times $1, \dots, m - 10$, and in $B_0$ at time $m - 1$. Its position at $m - 1$ is a neighbour of $s$ inside $B_0$, a full vertex.
2. **$W$ ends at $P$.** By Lemma 1 for $W$ and $T$, if the exit step of $W$ from $T$ is before $m - 1$, then $W$ is also at a full vertex of $B_0$ at time $m - 1$, a collision. So $W$ leaves $T$ at step $m - 1$ through the edge $Ps$, and $W(m-1) = P$.
3. **Entry of $W$ into $C$.** Let $T'$ consist of $C$, $F_r$ and $K^d$, $|T'| = 5d + 5 + r$; its boundary edges are $Ps$ and $\omega_{\mathrm{prev}}\alpha(C)$, where $\omega_{\mathrm{prev}}$ is $\omega$ of the block before $C$. $W$ leaves $T'$ at step $m - 1$ through $Ps$, so it entered through the other edge at step $a' = m - 1 - 2(5d + 5 + r) = 10b + 9$. Thus $W(x) = \alpha(C)$ at $x = 10b + 10$ and $W(x - 1) \notin C$.
4. **Entry of $Z$ into $C$.** Let $S_R$ consist of $F_r$ and $K^d$, $|S_R| = 5d + r$; its boundary edges are $Ps$ and $\omega(C)\alpha(F_r)$. $Z$ enters $S_R$ at step 0 through $sP$, so it leaves through the other edge at step $2(5d + r)$: $Z(y) = \omega(C)$ at $y = 10d + 2r + 1$ and $Z(y - 1) = \alpha(F_r) \notin C$.
5. **Visits to $C$.** By Lemma 1 for $C$ ($|C| = 5$, boundary edges $\omega_{\mathrm{prev}}\alpha(C)$ and $\omega(C)\alpha(F_r)$), $W$ is in $C$ exactly at times $x, \dots, x + 9$ and leaves from $W(x+9) = \omega(C)$; $Z$ is in $C$ exactly at times $y, \dots, y + 9$ and leaves from $Z(y+9) = \alpha(C)$.
6. **Collision.** $x - y = 9 + 10(b - d) - 2r$, which is $9 - 2r \in [-9, -1]$ for $b = d$ and $19 - 2r \in [1, 9]$ for $b = d + 1$. If $|x - y| \le 8$, both walkers are in $C$ at the consecutive times $t = \max(x, y)$ and $t + 1$, and Lemma 2 gives a collision. If $y = x + 9$, both are at $\omega(C)$ at time $y$. If $x = y + 9$, both are at $\alpha(C)$ at time $x$. All these times lie in $[1, 10b + 19] \subset (0, m)$.

So no avoiding pair starts at $s$, and $G(b,d,r)$ is not doubly Eulerian. ∎

## Scope

- The theorem covers every order $n \ge 15$. For $n = 14$ the construction does not apply: a filler block needs at least 5 vertices (degree sequence $4^{r-2}3^2$), so a ring with two copies of $K$ and one filler has order at least 15. Exhaustive computation over all 4-regular graphs of order 14 was not completed.
- For $n = 12$ and $n = 13$ every 2-connected 4-regular graph is doubly Eulerian (paper, §5; rechecked by exhaustive search).

## Formalization map

| Step | Lean declaration |
|---|---|
| Lemma 1 | `two_edge_cut_contiguous` (with `visits_eq_two`, `card_times`) |
| Lemma 2 | `k5_minus_e_no_consec_avoid`, `block_C_rigid` |
| Steps 1–6 | `zw_contra`, `not_hasAvoidingPairAt` |
| 4-regular, no cut vertex | `ringGraphK_degree`, `hasNoCutVertex_of_cycle` |
| Theorem | `erskine_problem_6_9_ge_fifteen` |
