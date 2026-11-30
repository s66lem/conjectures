# A dominating zero forcing irredundant set

Let $G=(V,E)$ be a finite simple graph and let $N(w)$ denote the neighbours of $w$. A **fort** is a nonempty vertex set $F$ such that no vertex outside $F$ has exactly one neighbour in $F$. A fort is **private** to $v$ relative to $S$ if $F\cap S=\{v\}$. A **ZIr-set** is a set in which every vertex has a private fort. The upper zero forcing irredundance number $\mathrm{ZIR}(G)$ is the maximum cardinality of an inclusion-maximal ZIr-set. A **dominating set** contains or neighbours every vertex, and $\gamma(G)$ is the minimum size of such a set.

**Theorem.** Every finite simple graph has a dominating ZIr-set. In particular, $\gamma(G)\leq\mathrm{ZIR}(G)$, answering Curtis–Hogben–Roux Question 7.9 affirmatively.

## Constructing private forts

Call $S$ suitable if every $w\in S$ is isolated, has at least two neighbours outside $S$, or has a leaf outside $S$ whose only neighbour is $w$. Write $T=V\setminus S$. Call $w\in S$ exceptional if it has exactly one neighbour in $T$ and this neighbour is a leaf. Denote that leaf by $l_w$. The leaves $l_w$ are distinct because each has a unique neighbour.

Fix $v\in S$. Start with $T\cup\{v\}$ and remove $l_w$ for each exceptional $w\ne v$ that is nonadjacent to $v$. The resulting $F_v$ meets $S$ in exactly $v$. To see it is a fort, consider $z\notin F_v$.

- If $z$ is a removed leaf, its sole neighbour is an exceptional vertex of $S\setminus\{v\}$, so it has no neighbour in $F_v$.
- If $z\in S\setminus\{v\}$ is isolated, its count is zero. If it has at least two neighbours in $T$, it retains them all, since every removed leaf belongs to an exceptional vertex different from $z$.
- Every remaining $z$ is exceptional. Its only possible neighbours in $F_v$ are $v$ and $l_z$. Both are present as neighbours when $z$ is adjacent to $v$, and neither is a neighbour in $F_v$ otherwise.

Thus $F_v$ is private to $v$, and every suitable set is ZIr.

## Constructing a suitable dominating set

Choose a largest set $A$ such that each $w\in A$ has a leaf outside $A$ whose only neighbour is $w$. The empty set is eligible. If $l$ is a leaf with neighbour $w$, at least one of $l,w$ belongs to $A$. Indeed, if both were outside $A$, we could add $w$ with witness $l$. This preserves all earlier witnesses. If $w$ itself had been a witness for some $z\in A$, its unique neighbour would be $z$, yet it is adjacent to $l\notin A$. The contradiction proves the claim, including for a component consisting of a single edge.

The set $A$ is suitable, so choose a largest suitable superset $S$ of $A$. Suppose that $v$ is undominated. Then $v$ and every neighbour of $v$ are outside $S$. The preceding claim excludes degree one. If $v$ is isolated, it satisfies the suitability condition after it is added. If it has at least two neighbours, they both remain outside $S\cup\{v\}$, since the graph has no loops. Every old member retains all its outside neighbours because none is adjacent to $v$. Thus $S\cup\{v\}$ is suitable, contradicting the choice of $S$.

Consequently $S$ dominates and has private forts. A largest ZIr-set is inclusion-maximal, so $\gamma(G)\leq |S|\leq\mathrm{ZIR}(G)$. The construction also applies to the empty graph.

## Sharpness

On $K_2$ either endpoint dominates, and the whole vertex set is the only fort. Each singleton is therefore a maximal ZIr-set, and $\gamma(K_2)=\mathrm{ZIR}(K_2)=1$.

## Source

B. A. Curtis, L. Hogben and A. Roux, “Zero forcing irredundant sets,” *Australasian Journal of Combinatorics* **95**(1) (2026), 1–32, Question 7.9. [Journal paper](https://ajc.maths.uq.edu.au/download/95/ajc_v95_p001.pdf) · [arXiv:2403.03921v3](https://arxiv.org/abs/2403.03921v3)
