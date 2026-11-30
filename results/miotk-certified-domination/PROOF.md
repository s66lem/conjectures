# A counterexample to Miotk’s Conjecture 4.1

A set $D$ dominates a finite simple graph if every vertex outside $D$ has a neighbour in $D$. It is certified if every vertex in $D$ has either zero or at least two neighbours outside $D$. Write $\gamma$ and $\gamma_{\rm cer}$ for their respective minimum sizes.

A corona $\mathrm{cor}(H)$ attaches at least one leaf to each vertex of $H$. The number may vary by vertex. The subdivision $S(Q)$ inserts one vertex on each edge of $Q$. A DD2 decomposition of a tree is a spanning forest obtained by deleting edges, with each component either a star $K_{1,r}$ for $r\ge2$ or $S(\mathrm{cor}(H))$ for a tree $H$. A component is *allowed* if it is such a star or its corona core is $K_1$ or $K_2$. Miotk conjectured that these allowed components characterize equality of the two domination numbers. [Conjecture 4.1](https://doi.org/10.47443/dml.2025.085)

## Scope of the proofs and computation

The Lean 4 proof establishes the labelled $T_{12}$ counterexample, including the exact minima and the isomorphism types of the two components after the cut. The arguments below prove the infinite-family formulas, uniqueness of the cut for $T_{12}$, and the necessary direction for nontrivial trees. The Python verifier independently checks uniqueness, establishes minimality by enumerating all trees of orders 3 through 12 up to isomorphism, and checks both formulas and the decomposition for $2\le m,a\le5$, $1\le b\le4$.

## The family

For $m\ge2$, $a\ge2$, $b\ge1$, start with a star with centre $c$ and leaves $p_1,\ldots,p_m$. Take a separate path $u,s,v$, attach paths $u,x_i,\ell_i$ for $1\le i\le a$ and $v,y_j,k_j$ for $1\le j\le b$, and add the single edge $c\ell_1$. Joining the two trees this way gives a tree $T(m,a,b)$ of order $m+2a+2b+4$. Deleting the joining edge gives exactly $K_{1,m}$ and the subdivision of the corona of $uv$ with $a$ and $b$ leaves at its respective ends.

**Domination.** The closed neighbourhoods of $p_1$, all $\ell_i$ with $i\ge2$, all $k_j$, and $s$ are disjoint. They are $\{p_1,c\}$, $\{\ell_i,x_i\}$, $\{k_j,y_j\}$, and $\{u,s,v\}$, respectively. Every dominating set meets all $a+b+1$ blocks. The set $\{c,u\}\cup\{x_i:i\ge2\}\cup\{y_j:1\le j\le b\}$ attains the bound. In particular, $c$ covers $\ell_1$, $u$ covers $x_1$ and $s$, and $y_1$ covers $v$.

**Certified domination.** Equality in the block bound forces exactly one vertex in each block and none elsewhere. Since $p_2$ is unselected, domination forces $c$. Selecting $\ell_2$ would leave its sole neighbour $x_2$ outside the set and violate certification. Thus $x_2$ is selected and $\ell_2$ is outside. Both $x_1$ and $\ell_1$ lie outside the blocks. Dominating $x_1$ therefore forces $u$. Now $x_2$ has precisely one outside neighbour, $\ell_2$, a contradiction.

The set consisting of $c,s$, all $x_i$ and all $y_j$ dominates. The centre has $m+1$ outside neighbours and every other selected vertex has two. Consequently
$$
\gamma(T(m,a,b))=a+b+1,\qquad
\gamma_{\rm cer}(T(m,a,b))=a+b+2.
$$
Fixing $a=2,b=1$ and varying $m$ gives infinitely many different orders.

## The smallest example and its unique decomposition

Label $T(2,2,1)$ by $(c,p_1,p_2)=(1,0,2)$, $(u,s,v)=(3,4,5)$, $(x_1,\ell_1)=(8,9)$, $(x_2,\ell_2)=(6,7)$ and $(y_1,k_1)=(10,11)$. Its eleven edges are

~~~text
0-1   1-2   1-9   3-4   4-5   3-6   6-7   3-8   8-9   5-10   10-11
~~~

The sets $\{1,3,6,10\}$ and $\{1,4,6,8,10\}$ attain the two minima, 4 and 5. Cutting $1$–$9$ leaves the star on $\{0,1,2\}$ and the subdivided corona on the remaining nine vertices.

To prove uniqueness even among decompositions with arbitrary corona cores, first note that every component has at least three vertices. A nonstar subdivided tree has odd order and cannot have two leaves sharing a neighbour. Indeed, a subdivision of a tree with $q$ vertices has $2q-1$ vertices. If two leaves share a subdivision vertex, its edge in the original tree joined two leaves, so the entire tree was $K_2$.

The four leaf edges must survive. Cutting $3$–$6$ or $5$–$10$ separates a side of order two. Cutting $3$–$4$ separates the four-vertex path $4,5,10,11$. Cutting $3$–$8$ separates the five-vertex tree on $\{0,1,2,8,9\}$, which has two leaves sharing a neighbour and is not a star. Neither of these last two sides is a component type, and neither has room for two components. Only $1$–$9$, $8$–$9$, and $4$–$5$ remain as possible cuts.

The component containing leaves $0,2$ must be a star centred at $1$. Hence exactly one of $1$–$9$ and $8$–$9$ is cut. If $8$–$9$ is cut, the remaining eight vertices form a nonstar tree. Cutting $4$–$5$ as well would leave a five-vertex component on $\{3,4,6,7,8\}$ with two leaves sharing a neighbour and a branch of length two. Both possibilities fail. If $1$–$9$ is cut, also cutting $4$–$5$ leaves a six-vertex nonstar component. This proves uniqueness. The example therefore refutes the sufficient direction under either an existential or a universal reading of the decomposition.

## Minimality up to isomorphism

We establish minimality for the failed implication by finite exhaustion. Orders one and two have no permitted decomposition. For orders 3 through 12 the following are the numbers of free trees and of isomorphism classes having an allowed decomposition and a strict domination gap.

| Order | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Trees | 1 | 2 | 3 | 6 | 11 | 23 | 47 | 106 | 235 | 551 |
| Counterexamples | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

The enumeration starts with the singleton. At each step attach a new leaf to each vertex of every representative. Removing a leaf proves by induction that this reaches every tree. To remove duplicates, peel leaf layers until one centre or two adjacent centres remain. The code of a rooted tree encloses the sorted sequence of its child codes in parentheses. Induction on size shows that equal codes are equivalent to rooted isomorphism. For a bicentred tree, sort and join the two half-tree codes across the central edge, with a separator. Every isomorphism preserves the centre set, so the resulting keys classify free trees.

For each tree enumerate vertex subsets in order of size and check domination and outside-neighbour counts directly. Enumerate edge deletions, retaining all leaf edges since a singleton would invalidate a forest. For each component, first test the star condition. Otherwise try both bipartite classes as the subdivision vertices. Every vertex on that side must have degree two. Suppress them and check that every nonleaf of the resulting tree has a leaf neighbour. This is precisely the corona condition: deleting all leaves gives the connected core, except for $K_2$, whose subdivision was already counted as a star. The core size then determines whether the component is allowed. Record a hit when the numbers differ and at least one forest passes the allowed test. The unique hit has the canonical code of the labelled tree above. The [standalone verifier](verify.py) implements the full enumeration.

## Necessity for nontrivial trees

Let $T$ have at least two vertices and $\gamma(T)=\gamma_{\rm cer}(T)$. Take a minimum certified dominating set $D$. It also has minimum ordinary size. If $d\in D$ has no outside neighbour, it has a neighbour in $D$ since $T$ has no isolated vertex. Removing $d$ preserves domination, contradicting minimality. Hence every $d$ has at least two neighbours in $O=V(T)\setminus D$.

Delete edges to obtain an edge-minimal spanning subgraph $F$ in which every $d\in D$ still has two or more neighbours in $O$ and every $o\in O$ has a neighbour in $D$. Such a subgraph exists by finiteness. It is a forest and has only $D$–$O$ edges. For each retained edge $do$, either $d$ has degree two or $o$ has degree one, since otherwise deleting it preserves both constraints.

In a component containing a $D$-vertex of degree at least three, all its neighbours are leaves, so the component is a star. In every other component all $D$-vertices have degree two. Suppressing them gives a tree $Q$ on its $O$-vertices. There are no parallel edges since $F$ is acyclic. If $Q=K_2$ the component is $K_{1,2}$.

For larger $Q$, suppose an internal vertex $h$ has no leaf neighbour. Remove from $D$ the subdivision vertices of all edges of $Q$ incident with $h$, and add $h$. Each removed vertex is now dominated by $h$. Every neighbour of $h$ in $Q$ is internal and retains the subdivision vertex on another incident edge. Every other vertex remains dominated in $F$, hence in $T$. The size drops by $\deg_Q(h)-1>0$, a contradiction. Every internal vertex therefore has a leaf neighbour. The internal vertices induce a nonempty tree $H$, and $Q$ is its corona.

If $h$ has at least two neighbours in $H$, make the same replacement using only its incident edges in $H$. Each affected core neighbour retains a subdivision vertex on a pendant edge. All removed vertices are dominated by $h$ and all remaining vertices are still dominated. The size drops by $\deg_H(h)-1>0$. Thus $H$ has maximum degree at most one, giving $K_1$ or $K_2$. This constructs an allowed decomposition and proves the existential necessary direction. For the singleton, both numbers equal one and no such decomposition exists.
