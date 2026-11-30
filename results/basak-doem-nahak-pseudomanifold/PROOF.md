# Unbounded Chromatic Number of Discrete $d$-Pseudomanifolds ($d \ge 2$)

## Problem Statement

Following B. Basak, V. Doem, and C. Nahak (*Coloring discrete pseudomanifolds*, *Electron. J. Graph Theory Appl.* **14**(1) (2026), 127–137; `arXiv:2601.03592v1`, Definition 3.1), a *discrete $d$-pseudomanifold* is defined inductively:
- A discrete $1$-pseudomanifold is a finite cycle $C_n$ with $n \ge 4$ (a connected $2$-regular finite simple graph on at least $4$ vertices).
- For $d \ge 2$, a finite simple graph $K$ is a discrete $d$-pseudomanifold if for every vertex $x \in V(K)$, the unit link $L_K(x) = K[N_K(x)]$ is a discrete $(d - 1)$-pseudomanifold.

Section 5 of Basak–Doem–Nahak conjectures:
- **Conjecture 1:** $\chi(K) \le 2d + 1$ for every discrete $d$-pseudomanifold $K$.
- **Conjecture 2:** $\chi(K) \le \lceil 3(d + 1)/2 \rceil$ for every discrete $d$-pseudomanifold $K$.

The paper also claims Theorem 3.1 ($\chi(K) \le 2d + 2$ for every discrete $d$-pseudomanifold) and join bounds Theorems 5.1 and 5.2. We prove that for every $d \ge 2$, finite discrete $d$-pseudomanifolds have **unbounded chromatic number**, refuting Conjectures 1 and 2 as well as Theorems 3.1, 5.1, and 5.2.

## Thickening Construction ($d = 2$)

Let $G$ be a finite triangle-free simple graph with minimum degree $\delta(G) \ge 2$. At each vertex $v \in V(G)$, fix a cyclic permutation $\pi_v$ of its neighbor set $N_G(v)$ (a *rotation system*). On the set of oriented darts $\{(u, v) : uv \in E(G)\}$, define the face permutation
$$\phi(u, v) = (v, \pi_v(u)).$$
Every cycle (face walk) $F = (v_0, v_1, \dots, v_{r-1})$ of $\phi$ satisfies:
1. $v_{i-1} \ne v_{i+1}$ (indices modulo $r$), because $\pi_{v_i}$ has no fixed points when $\deg_G(v_i) \ge 2$;
2. $r \ge 4$, because $r = 1$ would give a loop, $r = 2$ would give $v_0 = v_2$ (degree $1$), and $r = 3$ would give a triangle in $G$.

Define the thickening $T(G)$ by taking $V(G)$ together with, for each face walk $F = (v_0, \dots, v_{r-1})$, new ring vertices $w_0^F, \dots, w_{r-1}^F$ and a face center $c_F$, with new edges
$$w_i^F v_{i-1}, \quad w_i^F v_i, \quad w_i^F w_{i+1}^F, \quad w_i^F c_F \qquad (i \in \mathbb{Z}/r\mathbb{Z}).$$

**Lemma 1.** *If $G$ is a finite triangle-free simple graph with $\delta(G) \ge 2$, then $T(G)$ is a discrete $2$-pseudomanifold containing $G$ as an induced subgraph, hence $\chi(T(G)) \ge \chi(G)$.*

*Proof.* Every vertex of $T(G)$ has an induced cycle of length at least $4$ as its unit link:
- **Center $c_F$:** $N(c_F) = \{w_0^F, \dots, w_{r-1}^F\}$, which induces the $r$-cycle $C_r$ with $r \ge 4$.
- **Ring vertex $w_i^F$:** $N(w_i^F) = \{v_{i-1}, v_i, w_{i+1}^F, c_F, w_{i-1}^F\}$, which forms the $5$-cycle
$$v_{i-1} - v_i - w_{i+1}^F - c_F - w_{i-1}^F - v_{i-1}.$$
There are no chords: $v_{i-1} w_{i+1}^F$ would require $v_{i-1} \in \{v_i, v_{i+1}\}$, contradicting looplessness and $v_{i-1} \ne v_{i+1}$; symmetrically $v_i w_{i-1}^F$ is absent; $w_{i-1}^F w_{i+1}^F$ would require $r \le 3$; and $c_F$ has no neighbors in $V(G)$.
- **Original vertex $v \in V(G)$:** Let the cyclic order of $N_G(v)$ under $\pi_v$ be $(u_1, \dots, u_m)$ with $m = \deg_G(v) \ge 2$. Each corner $(u_j, v, u_{j+1})$ belongs to a unique face walk $F$ at some position $i$ with $(v_{i-1}, v_i, v_{i+1}) = (u_j, v, u_{j+1})$, contributing the two adjacent ring vertices $w_i^F$ (adjacent to $u_j$ and $v$) and $w_{i+1}^F$ (adjacent to $v$ and $u_{j+1}$). Thus $N(v)$ forms a cycle of length $3m \ge 6$:
$$u_1 - w^{(1)} - {w'}^{(1)} - u_2 - \cdots - u_m - w^{(m)} - {w'}^{(m)} - u_1.$$
It is induced: no edge connects two $u_j$'s since $G$ is triangle-free; each ring vertex meets only its own corner's pair $\{u_j, v\}$ or $\{v, u_{j+1}\}$ since $v_{i-1} \ne v_{i+1}$; ring vertices from distinct faces are non-adjacent; and two ring vertices from the same face at distinct occurrences of $v$ (positions $i \ne j$) cannot be adjacent unless $j \equiv i \pm 2 \pmod r$, which would force $v_{i+1}$ to have degree $1$.

No edges are added between vertices of $V(G)$, so $G$ is an induced subgraph of $T(G)$ and $\chi(T(G)) \ge \chi(G)$. $\square$

## Mycielski Graphs and Unbounded Chromatic Number

For a graph $G$, its Mycielskian $\mu(G)$ has vertex set $V(G) \sqcup V'(G) \sqcup \{a\}$, keeping edges of $G$, connecting each shadow $v' \in V'(G)$ to $N_G(v)$, and connecting the apex $a$ to every $v' \in V'(G)$. Starting from $M_2 = K_2$ and setting $M_{m+1} = \mu(M_m)$:
- Every $M_m$ ($m \ge 3$) is triangle-free with $\delta(M_m) \ge 2$.
- Given a proper $(k+1)$-coloring of $\mu(G)$, recoloring each $v \in V(G)$ that shares the apex's color with the color of its shadow $v'$ produces a proper $k$-coloring of $G$. Hence $\chi(M_m) \ge m$ (in fact $\chi(M_m) = m$).

## Suspension / Join Lemma (All $d \ge 2$)

**Lemma 2.** *If $L$ is a discrete $j$-pseudomanifold ($j \ge 1$), then the Zykov join $L + S^0$ (adding two non-adjacent poles adjacent to all of $L$) is a discrete $(j+1)$-pseudomanifold with $\chi(L + S^0) = \chi(L) + 1$. Likewise $L + C_n$ ($n \ge 4$) is a discrete $(j+2)$-pseudomanifold with $\chi(L + C_n) = \chi(L) + \chi(C_n)$.*

*Proof.* By induction on $j$: in $L + S^0$, each pole has link $L$, and each $x \in V(L)$ has link $L_L(x) + S^0$ (for $j = 1$, $S^0 + S^0 = C_4$). In any proper coloring of $L + S^0$, the poles cannot share a color with any vertex of $L$ and may share one common color, so $\chi(L + S^0) = \chi(L) + 1$. The $L + C_n$ case follows identically since each $y \in C_n$ has link $L + S^0$. $\square$

## Consequences and Explicit Witnesses

Setting $T_m = T(M_m)$ and suspending $d - 2$ times yields a finite discrete $d$-pseudomanifold $T_m + (d - 2) S^0$ with chromatic number at least $m + d - 2$. Letting $m \to \infty$:
1. **Conjectures 1 and 2 and Theorem 3.1 fail for every $d \ge 2$:** the claimed upper bounds $2d + 1$, $\lceil 3(d + 1)/2 \rceil$, and $2d + 2$ are all violated arbitrarily badly. (The gap in Basak–Doem–Nahak's proof of Theorem 3.1 occurs in Step 2, where coloring facets of a dual-forest class independently with $d + 1$ colors does not agree on vertices shared by multiple facets.)
2. **Dimension $d = 2$ and Knill's open question:** Every $T_m$ is a closed orientable discrete $2$-manifold in Knill's sense. Explicitly:
   - $M_6$ has $47$ vertices, $236$ edges, and $\chi(M_6) = 6$; its thickening $T_6 = T(M_6)$ has $V = 522$, $E = 2124$, $F = 1416$ triangles, Euler characteristic $-186$, and $\chi(T_6) \ge 6 > 5 = 2d + 1 = \lceil 3(d+1)/2 \rceil$, refuting Conjectures 1 and 2 and Knill's open question on whether every discrete $2$-manifold satisfies $\chi \le 5$.
   - $T_7 = T(M_7)$ has $V = 1609$ and $\chi(T_7) \ge 7 > 6 = 2d + 2$, refuting Theorem 3.1 and Knill's Theorem 1 (`arXiv:2106.14374`) at $d = 2$.
   - $T_6 + S^0$ ($V = 524$, $d = 3$, $\chi \ge 7 > 6$) and $T_6 + C_5$ ($V = 527$, $d = 4$, $\chi \ge 9 > 8$) witness Conjecture 2 failures directly from $T_6$.
3. **Theorems 5.1 and 5.2 fail:** For $d = 4$, $K = C_4 + T_m$ satisfies the even-cyclic join hypothesis of Theorems 5.1 and 5.2 with $k = 1 = d/2 - 1$, yet $\chi(K) = 2 + \chi(T_m) \ge m + 2$, exceeding $\lceil 15/2 \rceil = 8$ at $m = 7$ and $2d + 1 = 9$ at $m = 8$.
4. **Prior-art note:** A. Newman (`arXiv:2311.08499`, 2023) constructed flag $3$-spheres with unbounded chromatic number, which via suspension implicitly refutes the $d \ge 3$ cases. The $d = 2$ thickening construction is new.
