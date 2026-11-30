# Proof

All graphs are finite and simple. A *tree cover* of $G=(V,E)$ is a partition of $V$ into sets $U_1,\dots,U_p$ such that each induced subgraph $G[U_i]$ is a tree. The tree cover number $T(G)$ is the least $p$ for which a tree cover exists. $G$ has *girth at least* $g$ if every cycle of $G$ has length at least $g$. Forests have girth at least $g$ for every $g$. For $g=4$ this condition says that $G$ is triangle-free.

**Theorem.** Let $g\ge 3$ and let $G$ be a connected graph on $n\ge 1$ vertices with girth at least $g$. Then
$$T(G)\le \left\lceil \frac{n}{g-1}\right\rceil .$$
For every $g\ge 3$ and $n\ge 1$ some connected graph on $n$ vertices with girth at least $g$ attains equality.

Taking $g=4$ gives Bozeman's Conjecture 3.3: $T(G)\le\lceil n/3\rceil$ for every connected triangle-free graph.

## 1. Normal spanning trees

Fix a root $r$. A *rooted spanning tree* is a parent map $\pi:V\to V$ together with a depth map $d:V\to\mathbb N$ such that $\pi(r)=r$, $d(r)=0$, and for every $v\ne r$ we have $v\pi(v)\in E$ and $d(\pi(v))=d(v)-1$. Write $x\preceq y$ ($x$ is an *ancestor* of $y$) if $\pi^k(y)=x$ for some $k\ge 0$. Then $d(\pi^k(v))=\max(d(v)-k,0)$, and $\pi^{d(v)}(v)=r$, because $r$ is the only vertex of depth $0$. The tree is *normal* if every edge of $G$ joins two comparable vertices.

**Lemma 1.** Every connected graph has a normal spanning tree rooted at any vertex $r$.

*Proof.* Breadth-first distances give a rooted spanning tree. Take $d(v)=\mathrm{dist}(v,r)$, and for $v\ne r$ let $\pi(v)$ be the second vertex of a shortest walk from $v$ to $r$. The vertices $\pi^k(v)$ for $0\le k\le d(v)$ have distinct depths, so $d(v)<n$. Hence $\sum_v d(v)<n^2$, and we may choose a rooted spanning tree that maximises $\sum_v d(v)$.

Suppose an edge $xy$ joins incomparable vertices, with $d(x)\le d(y)$. Then $x\ne r$, because $r$ is an ancestor of every vertex. Set $\pi'(x)=y$ and keep $\pi'=\pi$ elsewhere. Put $\delta=d(y)+1-d(x)\ge 1$. Let $d'(v)=d(v)+\delta$ if $x\preceq v$ and $d'(v)=d(v)$ otherwise.
- The vertex $y$ is not a descendant of $x$, so $d'(y)=d(y)$ and $d'(x)=d(y)+1=d'(\pi'(x))+1$.
- For $v\ne x$, $x\preceq v$ holds exactly when $x\preceq\pi(v)$, so $d'(\pi(v))=d'(v)-1$.
- The root is not a descendant of $x$, so $d'(r)=0$.

Thus $(\pi',d')$ is a rooted spanning tree, and its depth sum is strictly larger, because $d'(x)>d(x)$. This contradicts maximality, so the chosen tree is normal. $\square$

## 2. Short branches induce trees

**Lemma 2.** Let $(\pi,d)$ be a normal spanning tree of a graph of girth at least $g$. Let $u\in U\subseteq V$ satisfy the following:
- every $v\in U$ is a descendant of $u$;
- $\pi(v)\in U$ for every $v\in U\setminus\{u\}$;
- $d(v)\le d(u)+g-2$ for every $v\in U$.

Then every edge of $G[U]$ is a tree edge $v\pi(v)$, and $G[U]$ is a tree.

*Proof.* Let $xy$ be an edge with $x,y\in U$. By normality we may assume $x\preceq y$, say $x=\pi^k(y)$ with $k=d(y)-d(x)$. Because $x\ne y$, we have $k\ge 1$. Because $x$ is a descendant of $u$, $d(x)\ge d(u)$, and therefore $k\le g-2$.

Suppose $k\ge 2$. The walk $y,\pi(y),\dots,\pi^k(y)=x$ has strictly decreasing depths, so it is a path. Its edges are $\pi^j(y)\pi^{j+1}(y)$ for $j<k$, and none of them equals $xy$, since that would force $k=1$. Adding the edge $xy$ gives a cycle of length $k+1\le g-1$, which is impossible. Hence $k=1$ and $x=\pi(y)$.

*Connected.* Each $v\in U\setminus\{u\}$ is adjacent to $\pi(v)\in U$, which has smaller depth. Repeating this step reaches $u$ inside $U$.

*Acyclic.* Suppose $C$ is a cycle in $G[U]$, and let $x$ be a vertex of $C$ of maximal depth. Its two neighbours on $C$ are distinct. By the first part, each neighbour is either $\pi(x)$ or a child of $x$. A child has depth $d(x)+1$, which contradicts maximality, so both neighbours equal $\pi(x)$. This is a contradiction. $\square$

## 3. Cutting

Call $A\subseteq V$ *closed* if $r\in A$ and $\pi(A\setminus\{r\})\subseteq A$.

**Lemma 3.** Every closed set $A$ has a tree cover by $p$ sets with $p(g-1)\le |A|+g-2$.

*Proof.* We use induction on $|A|$.

If $d(v)\le g-2$ for all $v\in A$, then Lemma 2 with $u=r$ shows that $A$ itself induces a tree. Since $|A|\ge 1$, we have $g-1\le |A|+g-2$.

Otherwise, let $\ell\in A$ have maximal depth $D>g-2$, and let $u=\pi^{g-2}(\ell)$. Then $d(u)=D-(g-2)\ge 1$, so $u\ne r$. Let $U$ be the set of descendants of $u$ in $A$, and let $A'=A\setminus U$.
- $A'$ is closed. It contains $r$, and if $\pi(v)$ were a descendant of $u$, so would be $v$.
- $U$ satisfies Lemma 2, since every $v\in U$ has $d(v)\le D=d(u)+g-2$.
- $U$ contains the $g-1$ distinct vertices $\pi^j(\ell)$ for $0\le j\le g-2$, so $|U|\ge g-1$.

By induction, $A'$ has a tree cover with $p'$ sets and $p'(g-1)\le |A'|+g-2$. Adding $U$ gives $p=p'+1$ sets. Then
$$p(g-1)=p'(g-1)+(g-1)\le |A'|+|U|+g-2=|A|+g-2.\qquad\square$$

*Proof of the bound.* Apply Lemma 1 and then Lemma 3 with $A=V$. This gives $p(g-1)\le n+g-2$, so $p\le\lfloor (n+g-2)/(g-1)\rfloor=\lceil n/(g-1)\rceil$. $\square$

## 4. Sharpness

Let $m=g-1\ge 2$, and write $n-1=km+s$ with $0\le s<m$. The *bouquet* $B$ has the following vertices:
- a hub $w$;
- petal vertices $(i,t)$ for $i<k$ and $t<m$;
- path vertices $j<s$.

Its edges are:
- $(i,t)(i,t+1)$ along each petal, and $w(i,0)$ and $w(i,m-1)$ closing it;
- $j(j+1)$ along the pendant path, and $w0$ joining it to the hub.

Each petal with $w$ forms a cycle of length $m+1=g$, and the path hangs from $w$. Then $|V(B)|=km+s+1=n$ and $\lceil n/(g-1)\rceil=k+1$. Every vertex is joined to $w$ by moving along its petal or path, so $B$ is connected.

For a non-hub vertex $v$, call its petal index (or "path") the *block* of $v$, and call $t$ or $j$ its *position*. An edge between two non-hub vertices keeps the block and changes the position by exactly one.

*Girth.* Let $C$ be a cycle.
- Suppose $C$ avoids $w$. Let $x$ be a vertex of $C$ of maximal position. Both neighbours of $x$ on $C$ lie in its block one position lower, so they are equal. This is impossible.
- Suppose $C$ passes through $w$. Removing $w$ leaves a path $Q$ from $b$ to $a$, where $a\ne b$ are hub neighbours. If $a=b$, the cycle would have length $2$. Along $Q$ the block is constant, and the position changes by at most $|Q|$. The only hub neighbour on the path is $0$, so $a$ and $b$ are $(i,0)$ and $(i,m-1)$ for one petal $i$. Hence $|Q|\ge m-1$, and $|C|=|Q|+2\ge g$.

*Lower bound.* Let $\mathcal P$ be a tree cover, and let $R\in\mathcal P$ contain $w$.
- $R$ cannot contain a whole petal $i$. Otherwise $S=\{w\}\cup\{(i,t):t<m\}$ would induce a connected subgraph of the acyclic $G[R]$, hence a tree. A tree with at least two vertices has a vertex of degree one, but every vertex of $G[S]$ has two neighbours in $S$.
- So for each petal $i$ there is $(i,t_i)\notin R$, lying in some part $Q_i\ne R$. The part $Q_i$ does not contain $w$, and it induces a connected subgraph. Every walk in $G[Q_i]$ keeps the block constant, so $Q_i=Q_j$ forces $i=j$.

The parts $Q_0,\dots,Q_{k-1}$ are therefore distinct and differ from $R$, so $|\mathcal P|\ge k+1$. Together with the upper bound, $T(B)=k+1=\lceil n/(g-1)\rceil$. $\square$
