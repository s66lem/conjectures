# A bounded-degree non-prunable tree with locating chromatic number at most 5

Source: Y. Hafidh, D. I. D. Primaskun, E. T. Baskoro, *On the locating chromatic number of infinite trees*, Electron. J. Graph Theory Appl. 14(2) (2026) 291–302, [doi:10.5614/ejgta.2026.14.2.3](https://doi.org/10.5614/ejgta.2026.14.2.3); [arXiv:2104.04914](https://arxiv.org/abs/2104.04914) (Conjecture 2.1 there).

## Definitions

A $k$-colouring $c$ of a connected graph $G$ is proper, with colour classes $X_1,\dots,X_k$. It is *locating* if the codes $(d(v,X_1),\dots,d(v,X_k))$ are pairwise distinct. $\chi_L(G)$ is the least such $k$, or $\infty$ if none exists.

In a tree, an *end-path* is a path from a leaf to its nearest branch (a vertex of degree at least 3). For infinite trees it also includes a ray with exactly one branch, its starting vertex. A *pruning* removes vertices of degree one or two so that a tree remains. A *maximal pruning* removes all end-paths except their branch vertices. A tree is *prunable* if a finite number of prunings reduces it to a single vertex. The paper notes that it suffices to iterate maximal prunings. The arXiv version phrases this as some iterate being a path.

> **Conjecture 1.** An infinite tree $T$ has a finite locating chromatic number if and only if $T$ has bounded degree and is prunable.

The paper proves the "if" direction (Theorem 3.1) and proves that bounded degree is necessary (Theorem 2.7). We show that prunability is not necessary. So the "only if" direction fails, and with it the conjecture.

## The tree

Let $L_j=2^{j+3}$ and $D_j=L_0+\dots+L_{j-1}=8\cdot2^j-8$. Take the infinite binary tree and subdivide every edge between levels $j$ and $j+1$ into a path of length $L_j$:

- branch vertices $\beta(j,n)$ for $j\ge0$, $0\le n<2^j$, at depth $D_j$;
- for $b\in\{0,1\}$, a path $P(j,n,b)$ from $\beta(j,n)$ to $\beta(j+1,2n+b)$, whose interior vertex at distance $t$ from $\beta(j,n)$ is $x(j,n,b,t)$, $1\le t\le L_j-1$, at depth $D_j+t$.

Every vertex other than the root $\beta(0,0)$ has a unique parent one level closer to the root, so $T$ is a countable tree.

**Lemma 1.** The root and every $x(j,n,b,t)$ have degree 2. Every $\beta(j,n)$ with $j\ge1$ has degree 3. Hence $T$ has maximum degree 3 and no leaves.

## No pruning changes $T$

**Lemma 2.** $T$ has no end-paths, and its maximal pruning is $T$.

*Proof.* There are no leaves, so there are no finite end-paths. The degree-2 vertices fall into finite segments: the root together with the interiors of $P(0,0,0)$ and $P(0,0,1)$, and the interior of each $P(j,n,b)$ with $j\ge1$. Adjacent degree-2 vertices lie in the same segment. A ray whose vertices after the first all have degree 2 stays in one segment. It is injective, so it cannot fit in a finite segment. ∎

**Lemma 3.** Let $S\subseteq V(T)$ with $T[S]$ nonempty and connected, and suppose every vertex outside $S$ has degree at most 2. Then $S=V(T)$.

*Proof.* Every branch vertex lies in $S$. Suppose $v\notin S$, so $v$ has degree 2. For a vertex $w$ let $T_w$ be the set of descendants of $w$. If a walk starts in $T_w$ and avoids the parent of $w$, it stays in $T_w$.

- If $v=x(j,n,b,t)$, let $w$ be the child of $v$. Then $\beta(j+1,2n+b)\in T_w\cap S$.
  - If $j\ge1$, then $\beta(j,n)\in S$ has smaller depth than $w$, so $\beta(j,n)\notin T_w$. A walk in $T[S]$ between these two branch vertices avoids $v$, which is a contradiction.
  - If $j=0$, use $\beta(1,1-b)\in S$ instead. It is a descendant of the child $w'$ of $x(0,0,1-b,t)$, and $w'$ has the same depth as $w$. A vertex cannot descend from two distinct vertices of the same depth, so $\beta(1,1-b)\notin T_w$.
- If $v$ is the root, the same argument applies to the children $x(0,0,0,1)$ and $x(0,0,1,1)$ with $\beta(1,0)$ and $\beta(1,1)$. ∎

So every pruning step leaves $T$ unchanged. No finite sequence of prunings, and no iterate of the maximal pruning, reaches a single vertex or a graph of maximum degree 2. $T$ is not prunable under any of these formulations.

## The colouring

- $c(\beta(0,0))=3$.
- The markers get $c(x(j,n,b,n+1))=4+b$. The offset $n+1\le 2^j<L_j$ is valid.
- Every other vertex gets 1 if its depth is even and 2 if it is odd.

Adjacent vertices have depths differing by 1, and no two special vertices are adjacent, so $c$ is proper. All five colours occur.

## Distances from a local certificate

**Lemma 4.** Let $G$ be connected, let $X\subseteq V(G)$, and let $F:V(G)\to\mathbb N$ satisfy three conditions:

1. $F(u)=0$ if and only if $u\in X$;
2. $|F(u)-F(w)|\le1$ on every edge;
3. every $u$ with $F(u)>0$ has a neighbour $w$ with $F(w)=F(u)-1$.

Then $F(u)=d(u,X)$.

*Proof.* Along a walk, $F$ drops by at most 1 per step, so $F(u)\le d(u,X)$. Following the descending neighbours gives a walk of length $F(u)$ into $X$. ∎

For the class $X_3=\{\beta(0,0)\}$, take $F=$ depth. For $X_{4+c}$ ($c\in\{0,1\}$), put $p=n+1$, $q=2n+b+1$ and define, for $0\le t\le L_j$ on the path $P(j,n,b)$:
$$F_c(j,n,b,t)=\begin{cases}\min(|t-p|,\ L_j-t+q) & b=c,\\ \min(t+p,\ L_j-t+q) & b\ne c.\end{cases}$$
At $t=0$ this equals $n+1$, and at $t=L_j$ it equals $q$, independently of $b$ and $c$. Define $F_c(\beta(j,n))=n+1$. Every edge joins consecutive positions on one path $P(j,n,b)$, so conditions 2 and 3 are linear inequalities in $t,n,b$ and $2^j$, using $n<2^j$. Condition 1 holds because $L_j-t+q\ge2$ and $t+p\ge2$. So:

**Lemma 5.** $d(v,X_3)$ is the depth of $v$. $d(\beta(j,n),X_4)=d(\beta(j,n),X_5)=n+1$. For $v=x(j,n,b,t)$, $d(v,X_{4+c})=F_c(j,n,b,t)$.

## The colouring is locating

**Theorem.** $c$ is a locating 5-colouring of $T$. Hence $\chi_L(T)\le5$, $T$ has maximum degree 3, and $T$ is not prunable.

*Proof.* The depths of branch vertices of level $j$ and of interior vertices of $P(j,\cdot,\cdot)$ fill disjoint intervals $[D_j,D_{j+1})$, so $d(v,X_3)$ determines the level $j$ and the offset $t$. At $t=0$ the code $(n+1,n+1)$ determines $n$.

For $1\le t<L_j$, write $A=|t-p|$, $B=t+p$ and $C=L_j-t+q$, and call the coordinate for colour $4+b$ "own" and the other "other". Then $A<B$. If $C\le A$ the code is $(C,C)$, and $C$ determines $2n+b$. Otherwise own $<$ other, so $b$ is determined by which coordinate is smaller, and own $=A$. Suppose two indices have the same $b$, the same $A$ and the same other coordinate, but $p\ne p'$. Then $p+p'=2t$, so $t\le2^j$. Then $C\ge7\cdot2^j>2^{j+1}\ge B$ for both, so other $=B$, which forces $p=p'$. ∎

## Why the paper's evidence misses this tree

The ball of radius $R$ contains $O(R^2)$ vertices, so the counting obstruction of Theorems 3.2–3.3, which compares $(2n)^t$ codes against exponentially many vertices, does not apply. Non-prunability does not force exponential growth.
