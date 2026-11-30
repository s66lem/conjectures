# Proof: the equality clause of Conjecture 6.1 fails

**Source.** N. Jafari Rad, A. Khodkar, H. Kamarulhaili, *Bounds on the outer-independent Roman
domination number of unicyclic and bicyclic graphs*, Australas. J. Combin. **88**(3) (2024),
385–397, Section 6.

> **Conjecture 6.1.** If $G \ne K_3$ is a cactus graph of order $n$, then
> $\gamma_{oiR}(G) \le 11n/12$, with equality if and only if $G = H_4$, where $H_4$ is the graph
> depicted in Figure 2.

A *cactus* is a graph in which no two distinct cycles share an edge. A function
$f : V \to \{0,1,2\}$ is an *outer-independent Roman dominating function* (OIRDF) if every vertex
with $f(v) = 0$ has a neighbour $u$ with $f(u) = 2$ and $V_0 = f^{-1}(0)$ is independent;
$\gamma_{oiR}(G)$ is the minimum weight $\sum_v f(v)$.

## The graphs

$H_4$ has a central triangle $a_1a_2a_3$, bridges $a_ib_i$ and pendant triangles
$b_ic_ic_i'$ ($i = 1,2,3$): 12 vertices and 4 triangles. The paper states $\gamma_{oiR}(H_4) = 11$.
(The figure is not in the text layer. An exhaustive enumeration of connected cacti with
$\gamma_{oiR} = n - 1$ finds a unique such graph on 12 vertices, namely this one. The refutation
below does not depend on this identification: it only uses that $H_4$ has 12 vertices.)

For $k \ge 1$, $G_k$ consists of $k$ copies $C_1, \dots, C_k$ of $H_4$ with a bridge from $a_3$ of
$C_j$ to $a_1$ of $C_{j+1}$ ($1 \le j < k$). It has $n = 12k$ vertices.

## Theorem

For every $k \ge 1$, $G_k$ is a connected cactus with $\gamma_{oiR}(G_k) = 11k = 11n/12$. For
$k \ge 2$, $G_k \not\cong H_4$ and $G_k \not\cong K_3$, so the "only if" direction of the equality
characterization is false. The smallest counterexample is $G_2$: $n = 24$, $\gamma_{oiR} = 22$.

### Cactus

Every vertex lies in exactly one of the $4k$ triangles. Every other edge is a bridge: for a local
bridge $a_ib_i$ of $C_j$, the set $B_i = \{b_i, c_i, c_i'\}$ of $C_j$ is left only by $a_ib_i$; for
the bridge between $C_j$ and $C_{j+1}$, the set $C_{j+1} \cup \dots \cup C_k$ is left only by that
edge. A bridge lies on no cycle, so every cycle uses only triangle edges, and since the triangles
are vertex-disjoint all its vertices lie in one triangle $T$. A cycle has at least 3 distinct edges,
all inside $T$, which has 3 edges; so its edge set is $E(T)$. Two cycles sharing an edge therefore
have the same edge set.

### Upper bound

In every copy set $f(b_2) = 2$, $f(a_2) = f(c_2) = 0$ and $f = 1$ elsewhere. The 0-vertices $a_2$,
$c_2$ of each copy are adjacent to $b_2$, not to each other, and $a_2$ carries no bridge between
copies, so $V_0$ is independent. Weight: $11$ per copy, $11k$ in total.

### Lower bound (port lemma)

Let $f$ be an OIRDF of $G_k$ and fix a copy $C$. Bridges between copies end at central vertices, so
every non-central vertex of $C$ with value 0 has a neighbour of value 2 inside $C$, and $V_0 \cap C$
is independent in $C$.

Write $C = Q_1 \cup Q_2 \cup Q_3$ with $Q_i = \{a_i, b_i, c_i, c_i'\}$. Within $Q_i$: $a_ib_i$ is an
edge, $b_ic_ic_i'$ is a triangle, a 0 at $b_i$ needs a 2 among $a_i, c_i, c_i'$, and a 0 at $c_i$ or
$c_i'$ needs a 2 among the other two triangle vertices. Checking the $3^4$ labellings gives

$$f(Q_i) \ge 4, \quad\text{or}\quad f(a_i) = 0 \text{ and } f(Q_i) \ge 3.$$

(If no vertex of $B_i$ is 0, then $f(B_i) \ge 3$ and $f(a_i) \ge 0$. If $c_i$ is 0, then $b_i$ and
$c_i'$ are nonzero and one of them is 2. If $b_i$ is 0, then $a_i$, $c_i$ and $c_i'$ are nonzero and
one of them is 2.) Since $a_1a_2a_3$ is a triangle, at most one $a_i$ is 0, so
$f(C) \ge 3 + 4 + 4 = 11$. Summing over the copies, $w(f) \ge 11k$.

Equivalently, $\gamma_{oiR}(G) = n - \max(|I| - |S|)$ over pairs with $I$ independent, $I \cap S =
\emptyset$ and $I \subseteq N(S)$; the port lemma says $|I \cap C| - |S \cap C| \le 1$ even when
central vertices of $C$ may be in $I$ without an $S$-neighbour.

### Conclusion

$\gamma_{oiR}(G_k) = 11k = 11|V(G_k)|/12$. For $k \ge 2$, $|V(G_k)| = 12k \ne 12$, so
$G_k \not\cong H_4$, and $G_k$ is a connected cactus different from $K_3$ attaining equality. ∎

## Scope

- Refuted: the equality characterization ("equality only if $G = H_4$"), also for connected cacti.
- Not addressed: the inequality $\gamma_{oiR}(G) \le 11n/12$ for cacti $G \ne K_3$. Connected cacti
  with $\gamma_{oiR} = n - 1$ have at most 12 vertices (exhaustive enumeration), so a counterexample
  to the inequality would need $\gamma_{oiR} \le n - 2$ and $n \ge 25$.
- The literal statement also fails for $K_1$ and $K_2$ ($\gamma_{oiR} = n$); this is not used.
