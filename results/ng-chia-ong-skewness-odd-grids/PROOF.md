# Proof of Conjectures 1.3 and 2.4 of Ng–Chia–Ong

Source: C. L. Ng, G. L. Chia, P.-H. Ong, *On the skewness of hypercubes of paths*, *Australas. J. Combin.* 96(3) (2026), 412–422.

## Definitions

- $\mathrm{sk}(G)$ is the least number of edges whose removal leaves a planar graph.
- For a graph with $p$ vertices, $q$ edges and girth 4, Kainen's bound is $\mathrm{sk}(G) \ge \mu(G) = q - 2(p-2)$.
- $G$ is *nearly $\mu$-skew* if $\mathrm{sk}(G) = \mu(G) + 1$.
- $Q_{k,n} = P_k \square \cdots \square P_k$ ($n$ factors).

## Statements

- **Conjecture 1.3.** For $n \ge 3$ and odd $k$, $Q_{k,n}$ is nearly $\mu$-skew.
- **Conjecture 2.4.** For odd $k, m, n$, $P_k \square P_m \square P_n$ is nearly $\mu$-skew.

Paths have at least two vertices, so odd $k, m, n$ means $k, m, n \ge 3$. The paper proves $\mathrm{sk} \le \mu + 1$ in both cases (Theorem 1.2 and Theorem 2.3(ii)) and computes

$$\mu(Q_{k,n}) = k^{n-1}(nk - n - 2k) + 4, \qquad \mu(P_k \square P_m \square P_n) = kmn - km - kn - mn + 4.$$

It remains to prove $\mathrm{sk} \ge \mu + 1$. Both graphs are subgraphs of the lattice $\mathbb{Z}^d$ with an odd number $p \ge 27$ of vertices, so both conjectures follow from the theorem below.

## Theorem

Let $H$ be a finite subgraph of the lattice graph $\mathbb{Z}^d$ with an odd number $p \ge 5$ of vertices. Every planar subgraph $S \le H$ has at most $2p - 5$ edges. Hence, if $q(H) \ge 2(p-2)$, then $\mathrm{sk}(H) \ge \mu(H) + 1$.

## Proof

Planarity is used through rotation systems: a connected graph with $V \ge 2$ vertices is planar iff some rotation system $\sigma$ has $V + F = E + 2$. Here $F$ is the number of orbits of the face permutation $\varphi(d) = \sigma(\bar d)$ on darts, and $\bar d$ is the reversed dart. The lattice is bipartite via the parity of the coordinate sum.

**Step 1 (connected components).** Let $T$ be a connected planar subgraph of the lattice with $V$ vertices and $D = 2E$ darts.

- If $V \le 2$, then $D \le V(V-1)$.
- If $V \ge 3$, no $\varphi$-orbit has length 1, 2 or 3:
  - Length 1 is impossible because $\varphi(d)$ starts at the head of $d$.
  - Length 2 forces $\varphi(d) = \bar d$ and $\sigma(d) = d$, so both endpoints of $d$ have degree 1, and connectivity gives $V = 2$.
  - Length 3 would give a closed walk of odd length in a bipartite graph.

  Since the darts are partitioned by the orbits, $4F \le D$. With $V + F = E + 2$ this gives $D \le 4V - 8$.

So for every component, $D_C + 4 + [V_C \ge 2] \le 4V_C$.

**Step 2 (many components).** Let $S$ be planar with $c$ components, and let $t$ be the number of components with at least two vertices. Summing Step 1 gives $D + 4c + t \le 4p$.

- If $c \ge 2$ and $t \ge 1$, then $D \le 4p - 9$.
- If $t = 0$, then $p \le c$, so $D \le 0$.

In both cases $E \le 2p - 5$.

**Step 3 (connected, $D = 4p - 8$).** Suppose $S$ is connected with $D = 4p - 8$, where $p$ is odd and $p \ge 5$.

- Then $4F = D$, so every $\varphi$-orbit has length exactly 4.
- No dart backtracks. If $\varphi(y) = \bar y$ inside an orbit of length 4, write $a, b$ for the tail and head of $y$, $w = \sigma(y)$, and $c$ for the head of $w$. The orbit forces $\sigma(\bar w) = \bar w$ and $\sigma(w) = y$. So $b$ and $c$ have degree 1, and the darts at $a$ are only $y$ and $w$. Connectivity then gives $p \le 3$.
- So the vertices $v_0, v_1, v_2, v_3$ of an orbit satisfy $v_0 \ne v_2$ and $v_1 \ne v_3$. Write the steps as $v_t = v_{t-1} + a_t e_{i_t}$ with $a_t = \pm 1$ and $\sum_t a_t e_{i_t} = 0$. Evaluating at the coordinates $i_1$ and $i_2$ shows that $i_3 = i_1$, $i_4 = i_2$, $i_1 \ne i_2$, $a_3 = -a_1$ and $a_4 = -a_2$. Thus every face is a unit square.

**Step 4 (marking).** Give the lattice edge $\{u, u \pm e_i\}$ the mark $g(u, i) = \sum_{l > i} u_l \bmod 2$. This value is the same at both endpoints.

On a unit square with corner $u$, axes $i \ne j$, and signs $a, b$, the four marks sum to

$$2g(u,i) + 2g(u,j) + [j < i](a + a - a) + [i < j]\,b \equiv [j < i] + [i < j] = 1 \pmod 2.$$

Count $\sum_d g(d) \bmod 2$ over all darts in two ways:

- by face orbits, each square contributes 1, so the sum is $F \bmod 2$;
- by the dart reversal involution, each edge contributes $2g$, so the sum is $0$.

Hence $F = p - 2$ is even, which contradicts $p$ being odd. Therefore $E \le 2p - 5$.

**Skewness.** If $S \le H$ is planar, then $q(H) - q(S) \ge q(H) - 2p + 5 = \mu(H) + 1$. The empty graph is planar, so the minimum defining $\mathrm{sk}(H)$ exists.

## Application

- $Q_{k,n}$ with $k$ odd: $p = k^n$ is odd and at least 27, and $q = n(k-1)k^{n-1}$.
- $P_k \square P_m \square P_n$ with $k, m, n$ odd: $p = kmn$ is odd and at least 27, and $q = (k-1)mn + k(m-1)n + km(n-1)$.

In both cases $q \ge 2(p-2)$, and the $\mu$ formulas above follow by arithmetic. With the paper's upper bounds this gives $\mathrm{sk} = \mu + 1$.

## Formalization

[`lean/Conjectures/NgChiaOngSkewnessOddGrids.lean`](../../lean/Conjectures/NgChiaOngSkewnessOddGrids.lean) formalizes every step above. Planarity is defined there by rotation systems as described, because Mathlib has no planar-embedding theory. The paper's upper bound $\mathrm{sk} \le \mu + 1$ is taken as a hypothesis in `conjecture_1_3_of_upper_bound` and `conjecture_2_4_of_upper_bound`.
