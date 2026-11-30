# Snort response pairs and opposability

## The question

In normal-play Snort on a finite simple graph $G$, Blue and Red alternately color previously uncolored vertices. A vertex adjacent to an opposing color is forbidden. Blue moves first, and the player with no legal move loses. Write $N[x]$ for $x$ together with its neighbors. An opposition is an involutive automorphism $f$ satisfying $f(x)\notin N[x]$ for every $x$.

Ashmore, Austin, Davies, Dyer and Kellough ask whether opposability is equivalent to the existence of response pairs covering every opening. Their Definition 3 calls $(u,v)$ a response pair when Blue can open at $u$, Red can reply at $v$, and Red can force a win from there. The surrounding discussion asks for a strategy using only the most recent move. We take this to mean a single function $r$ that Red uses after every blue move, including the opening.

## A criterion for a fixed reply

**Theorem 1.** A map $r:V(G)\to V(G)$ wins against every sequence of legal blue moves if and only if all three conditions hold.

1. For every $x$, we have $r(x)\notin N[x]$.
2. The map $r$ is injective.
3. For distinct $u,w$, we have $r(u)\in N[w]\iff r(w)\in N[u]$.

**Proof.** Blue can open anywhere, which gives condition 1. Suppose $u\ne w$ and $r(u)=r(w)=v$. After the moves $u,v$, Blue may play $w$ by condition 1, but the prescribed red reply $v$ is already occupied. This proves injectivity. If $r(w)\notin N[u]$, Blue may open at $w$ and play $u$ after the reply $r(w)$. Red must now play $r(u)$, so $r(u)\notin N[w]$. Taking the contrapositive and exchanging $u,w$ gives condition 3.

Conversely, after any sequence of completed rounds, let $B$ be the blue set. The red set is $r(B)$. If Blue now plays $u$ legally, then $u\notin B$ and $r(w)\notin N[u]$ for every $w\in B$. Condition 3 gives $r(u)\notin N[w]$ for all $w\in B$, and condition 1 gives this also for $w=u$. Thus the reply avoids the closed neighborhood of every blue vertex. By injectivity it avoids the red set, so it is legal. Each round consumes two new vertices. Finiteness forces Blue to be the first player without a move.

**Corollary.** Oppositions are exactly the involutive winning reply maps. Indeed, condition 3 also holds for $u=w$, when it is tautological. If $r^2$ is the identity, take $u=y$ and $w=r(x)$ in condition 3. By symmetry of closed neighborhoods this gives $r(y)\in N[r(x)]\iff y\in N[x]$. An involution preserves equality in both directions, so it preserves adjacency in both directions. Condition 1 gives the required displacement. Conversely an opposition preserves closed neighborhoods, and applying it to $r(u)\in N[w]$ gives $u\in N[r(w)]$. It therefore satisfies all three conditions.

## The Möbius ladders

**Theorem 2.** For each even $s\ge 2$, let $M_{4s}$ have vertex set $\mathbb Z/(4s)$, rim edges $i(i+1)$, and rungs $i(i+2s)$. The graph has a winning last-move strategy and has no opposition.

**The reply.** Put $r(i)=i+(-1)^i s$. Parity is well defined modulo $4s$, and $s$ is even, so $r$ translates each parity class onto itself. The displacement $\pm s$ is different from each of $0,\pm1,2s$, which proves conditions 1 and 2. To check condition 3, fix $u,w$ and write $d=(-1)^u s$. For equal parities, $r(u)=u+d$ and $r(w)=w+d$. Membership $r(u)\in N[w]$ is equivalent to $w-u\in\{d,d+2s\}$. The corresponding test for $r(w)\in N[u]$ uses the negative of this set. They agree because $2d\equiv 2s\pmod{4s}$. For opposite parities, $r(w)=w-d$, and both membership tests reduce to $w-u\in\{d-1,d+1\}$. Theorem 1 gives the win.

**The automorphisms.** Put $k=2s$, so the rim has length $2k\ge8$. Every simple four-cycle consists of two opposite rungs joined by two rim edges. Indeed, consecutive rungs would retrace the same edge, so a four-cycle contains at most two rungs. The rim itself contains no four-cycle. With one rung, three unit rim steps would have to span cyclic distance $k\ge4$. With two rungs the edges alternate, and a rim edge from $i$ to $i+1$ forces the other rim edge to run from $i+k$ to $i+1+k$. Thus each rim edge lies in one four-cycle, and each rung lies in two, one for each rim neighbor at one endpoint.

An automorphism consequently preserves the rim cycle. Its value $c$ at $0$ and its choice of $c+1$ or $c-1$ at $1$ determine the images of all successive vertices, since a cycle has just two neighbors at each vertex. Hence every automorphism has the form $i\mapsto c+i$ or $i\mapsto c-i$. For an involutive rotation, $2c=0$ modulo $2k$, so the map fixes every vertex or takes each vertex to its rung neighbor. A reflection with even representative $c$ fixes $c/2$. For odd $c$ it exchanges the rim neighbors $(c-1)/2$ and $(c+1)/2$. All possibilities violate the displacement required for an opposition.

The smallest member is the Wagner graph $V_8=M_8$. Its reply permutation is $(0\,2\,4\,6)(1\,7\,5\,3)$. An opposition always supplies a fixed reply map, but this graph disproves the converse even when a single reply is prescribed throughout play.

## Opening response pairs

Under Definition 3, an opening response pair for every vertex is equivalent to an unrestricted second-player win: a winning strategy supplies such a reply at every opening, and conversely Red can select a winning continuation after the chosen reply. Covering the openings does not require that those continuations share a fixed reply map.

For example, consider the disjoint union of the three-vertex path $P_3$ and the triangle $K_3$. If Blue opens on the path, Red starts in the triangle and can use all three triangle vertices. Blue is confined to the path and has at most three moves in total. If Blue opens in the triangle, Red plays the center of the path and can take both leaves. Blue is confined to the triangle. Thus Red wins in either case.

A winning fixed reply on any finite graph preserves degrees. Indeed, condition 3, also valid on the diagonal, gives $r^{-1}(N[w])=N[r(w)]$, and $r$ is a permutation by condition 2. In the example, each triangle vertex has degree two and must be sent outside its closed neighborhood. Its only degree-two target is the center of the path. The three triangle vertices cannot all map there injectively.

## Minimality by finite enumeration

**Proposition (computer-assisted).** Through seven vertices there is no graph with a winning fixed reply and no opposition. At eight vertices the only such graph up to isomorphism is $V_8$.

To reproduce the enumeration, use one permutation $r$ of each cycle type at each order from zero through eight. Relabeling conjugates $r$ and transports the graph, so this suffices. Condition 1 excludes fixed points. An involution satisfying the criterion already gives an opposition, so cycle types consisting entirely of transpositions may also be omitted.

For each remaining $r$, attach a Boolean variable $C_{xy}=C_{yx}$ to every unordered pair, including repetitions. It stands for $y\in N[x]$. Identify $C_{r(u),w}$ with $C_{u,r(w)}$ for all $u,w$ and take the equivalence classes of these identifications. Force every diagonal class to one and every class containing $C_{x,r(x)}$ to zero. Discard inconsistent assignments and enumerate both values on each remaining class. Every completed assignment defines exactly one simple graph by its off-diagonal entries. The construction imposes precisely the three conditions in Theorem 1.

For each graph, enumerate disjoint transpositions pairing each vertex with a nonneighbor. Reject a partial pairing as soon as its matched vertices fail to preserve adjacency. A complete surviving pairing is exactly an opposition. Among the chosen cycle representatives, zero counterexamples occur at each order through seven. At order eight there are four surviving graph assignments with no opposition, and explicit permutation tests identify each with the Wagner graph. These counts concern assignments for chosen representatives, not counts of labelled graphs. The accompanying Python verifier implements the enumeration and independently checks the reply on $M_8,M_{16},M_{24}$ by legal play.

## Source and verification

R. Ashmore, B. A. Austin, A. M. Davies, D. Dyer and W. Kellough, *On Graph Automorphisms Related to SNORT*, INTEGERS **26** (2026), #G2, §3, Definition 3 and Open Problem 1 (Open Problem 3.2 in the preprint). [Published article](https://doi.org/10.5281/zenodo.20931487) · [arXiv v1](https://arxiv.org/abs/2506.20669v1)

Run `python -O -W error results/snort-response-pairs/verify.py` from the repository root. [Verifier](verify.py) · [Lean module](../../lean/Conjectures/SnortResponsePairs.lean)

