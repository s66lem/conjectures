# Complete proof

Z. Berikkyzy, J. Miller, E. Sprangel, S. Walker, and N. Warnberg, *Anti-van der Waerden numbers of graph products with trees*, Electron. J. Graph Theory Appl. **14**(2) (2026), 273–290, Conjecture 5.1, asserts $\mathrm{aw}(T\square G,k)=k$ for every $k$-peripheral tree $T$ and every nontrivial connected graph $G$. [DOI](https://doi.org/10.5614/ejgta.2026.14.2.2) · [arXiv:2310.20462](https://arxiv.org/abs/2310.20462)

Under the paper's definition, a rainbow $k$-term progression is an ordering of $k$ vertices of distinct colors with a common distance between consecutive terms. The number $\mathrm{aw}(H,k)$ is the least positive integer $r$ for which every surjective $r$-coloring of $H$ contains such an ordering.

Fix $k\ge4$. Let $T=K_{1,k}$, with center $0$ and leaves $1,\ldots,k$, and let $G=K_2$ with second coordinate in $\{0,1\}$. The leaves are pairwise at distance $2$, which is the diameter of $T$, so $T$ is $k$-peripheral. The graph $K_2$ is nontrivial and connected.

For vertices $(x,a)$ and $(y,b)$, the Cartesian-product distance is

$$d((x,a),(y,b))=d_T(x,y)+[a\ne b],$$

Each edge changes one coordinate. A shortest path must take at least the indicated number of steps in each factor, and concatenating shortest paths in the two factors attains the sum. Here $d_T(0,i)=1$ for a leaf $i$, and distinct leaves have distance $2$.

Define an exact $k$-coloring as follows. Put

$$A=\{(0,1),(1,0),(2,0)\},\qquad B=\{(0,0)\}\cup\{(j,1):1\le j\le k\},$$

give all vertices in $A$ color $1$, all vertices in $B$ color $2$, and give $(i,0)$ the singleton color $i$ for $3\le i\le k$. This is surjective.

Suppose a rainbow $k$-term progression exists. Its $k$ vertices use every color, so it contains every singleton $(i,0)$ for $3\le i\le k$, one vertex $\alpha\in A$, and one vertex $\beta\in B$. Every two vertices in

$$S\cup\{\alpha\},\qquad S=\{(i,0):3\le i\le k\},$$

are at distance $2$. Indeed they are distinct lower-layer leaves or a lower-layer leaf and the upper-layer center. The vertex $\beta$ is either the lower-layer center (distance $1$ to each) or an upper-layer leaf. An upper-layer leaf is at distance $1$ from the upper-layer center and at distance $1$ or $3$ from a lower-layer leaf according as their star coordinates agree or differ.

Let $\delta\ge1$ be the common consecutive distance. The diameter of the product is $3$, so $\delta\in\{1,2,3\}$.

If $\delta=2$, the occurrence of $\beta$ in the ordering has a neighboring occurrence because $k\ge4$. That neighbor lies in $S\cup\{\alpha\}$ and would have distance $2$ from $\beta$, contradicting the preceding distance calculation.

If $\delta\in\{1,3\}$, no two vertices of $S\cup\{\alpha\}$ can be consecutive. There are $k-1$ such vertices in a path of length $k$, while a path on $k$ vertices has independence number $\lceil k/2\rceil$. Since $\lceil k/2\rceil<k-1$ for $k\ge4$, this is impossible.

Thus the exact $k$-coloring avoids every rainbow consecutive-distance $k$-term progression. Merging color classes yields a rainbow-free exact $r$-coloring for each $1\le r<k$, so $\mathrm{aw}(K_{1,k}\square K_2,k)>k$ for every $k\ge4$. A genuine progression satisfies

$$d(v_i,v_j)=|i-j|\delta,$$

so in particular consecutive terms have distance $\delta$. Therefore every genuine progression is a consecutive-distance progression, and the same coloring excludes both interpretations.

For $k=4$, the verifier fixes the vertex order and numbers colors by their first occurrence. At each vertex it tries every existing color and, if fewer than five have appeared, the next unused color. This enumerates each partition into five nonempty classes once. For each of the $S(10,5)=42{,}525$ partitions, a depth-first search finds four vertices with distinct colors at a fixed consecutive distance. The displayed 4-coloring gives the lower bound $\mathrm{aw}>4$, hence under the paper's definition

$$\mathrm{aw}(K_{1,4}\square K_2,4)=5.$$
