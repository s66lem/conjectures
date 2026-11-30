# Hall numbers of $k$-trees: proof

## Setting

For a graph $G$ and lists $L$, write $G_\sigma=G[\{v:\sigma\in L(v)\}]$. The pair $(G,L)$ satisfies Hall's condition when $\sum_\sigma\alpha(H_\sigma)\ge|V(H)|$ for every induced subgraph $H$. The Hall number $h(G)$ is the least $m\ge1$ such that every $L$ with $|L(v)|\ge m$ satisfying Hall's condition is colourable. The choice number $ch(G)$ is the least $m$ such that every $L$ with $|L(v)|\ge m$ is colourable. Both definitions are as in Allagan–Pereyra, following Hilton and Johnson. Hall's condition is necessary for colourability, so $h\le ch$.

Notation. $S_{k,s}=K_k\vee sK_1$ is the $k$-star with centre $Q$ and leaves $x_1,\dots,x_s$. $F_k=K_{k-1}\vee P_4=P_{k+3}^k$; on $\{0,\dots,k+2\}$ two vertices are adjacent iff their distance is at most $k$. The universal clique is $D=\{2,\dots,k\}$ and the induced path is $0-1-(k+1)-(k+2)$.

**Theorem.** Let $k\ge2$ and let $G$ be a $k$-tree on $n$ vertices. Then $ch(G)=k+1$, and

- $h(G)=1$ if $G=S_{k,1}=K_{k+1}$;
- $h(G)=k$ if $G=S_{k,s}$ with $2\le s\le k$;
- $h(G)=k+1$ if $G=S_{k,s}$ with $s\ge k+1$, or if $G$ is not a $k$-star.

**Corollary.** Every $k$-tree with $n\ge 2k+1$ has $h=ch=k+1$. The bound is sharp: $S_{k,k}$ has $2k$ vertices and $h=k<k+1=ch$. Each $S_{k,s}$ with $2\le s\le k$ is a 2-connected chordal graph with $h<ch$. For $k=2$ the threshold is $5$, which is Theorem 3.4 of the paper.

## Tools

**(T1) Colourings give Hall.** If $c$ properly colours $S$ from $L$, the colour classes are independent, so $\sum_\sigma\alpha(G[S_\sigma])\ge\sum_\sigma|c^{-1}(\sigma)|=|S|$. Hence Hall holds at every proper subset of $V$ once each $G-v$ is colourable.

**(T2) Hall at $V$.** Let $c$ colour $G-w$, let $\sigma_0$ be used at most once by $c$, and let $a\ne b$ be non-adjacent with $\sigma_0\in L(a)\cap L(b)$. Replacing the class of $\sigma_0$ by $\{a,b\}$ in the count of (T1) gives $\sum_\sigma\alpha(G_\sigma)\ge(|V|-1)+1$.

**(T3) Cliques.** On a clique, $\alpha\le1$, so Hall's condition is Hall's marriage condition and gives a system of distinct representatives. If a clique $K$ is coloured from lists inside a set $P$ with $|P|\le|K|$, its colours are exactly $P$, so a vertex adjacent to all of $K$ gets a colour outside $P$.

**(T4) Induced subgraphs (H2).** If $H$ is an induced subgraph of $G$ and $L_H$ is a bad assignment for $H$ with lists of size $\ge m$, give every vertex outside $H$ its own $m+1$ new colours. The result is not colourable on $G$. For $S\subseteq V(G)$, the old colours contribute at least $|S\cap V(H)|$ by Hall for $H$, and one private colour per outside vertex contributes at least $|S\setminus V(H)|$. So $h(H)\le h(G)$.

**(T5) $ch=k+1$.** A $k$-tree contains $K_{k+1}$, which is not $k$-colourable from $\{0,\dots,k-1\}$. It is $k$-degenerate, so greedy colouring in construction order succeeds with lists of size $k+1$. In particular $h\le k+1$.

## Structure

**Lemma 1.** Every $k$-tree is a $k$-star or contains an induced $F_k$.

*Proof.* Induct on the construction. $K_{k+1}$ is a star. Induced subgraphs and isomorphisms preserve the property, so let $G'=G+v$ with $v$ joined to a $k$-clique $C$ and $G$ a star with centre $Q$ ($|Q|=k$). If $C=Q$, then $G'$ is a star with centre $Q$. Otherwise pick $x\in C\setminus Q$. Every other vertex of $C$ is adjacent to the leaf $x$, so lies in $Q$, and $C=Q-q+x$ for some $q\in Q$. If $G$ has a second leaf $l\ne x$, the map
$$0\mapsto l,\quad 1\mapsto q,\quad \{2,\dots,k\}\to Q-q,\quad k+1\mapsto x,\quad k+2\mapsto v$$
is an induced embedding of $F_k$: $Q-q\subseteq C$ is universal, $l-q-x-v$ is a path, and $lx$, $lv$, $qv$ are non-edges. If $x$ is the only leaf, $G=K_{k+1}$ and $G'$ is a star with centre $C$. $\square$

## Lower bounds

**Lemma 2 ($F_k$ at $k$).** Let $L(1)=L(k+1)=\{0,\dots,k\}$ and $L(u)=\{0,\dots,k-1\}$ otherwise. Then $(F_k,L)$ satisfies Hall's condition and is not colourable.

*Proof.* The cliques $\{0\}\cup D$ and $D\cup\{k+2\}$ have $k$ vertices and lists $\{0,\dots,k-1\}$. By (T3) vertex $1$, adjacent to the first, and vertex $k+1$, adjacent to the second, both get colour $k$. They are adjacent. For Hall, colour $F_k-v$ as follows. If $v\in D$: $u\in D-v$ gets $u$ if $u<v$ and $u-1$ otherwise, and the path $0,1,k+1,k+2$ gets $1,0,k,0$. If $v\in\{0,1\}$: $u\in D$ gets $u-1$ and the path gets $0,0,k,0$. If $v\in\{k+1,k+2\}$: $u\in D$ gets $u-1$ and the path gets $0,k,0,0$. Apply (T1), and (T2) with $w=0$, $\sigma_0=1$ (used only at vertex $2$), $a=0$, $b=k+2$. $\square$

**Lemma 3 ($S_{k,k+1}$ at $k$).** Let the centre have lists $\{0,\dots,k\}$ and leaf $x_j$ ($0\le j\le k$) have $\{0,\dots,k\}\setminus\{j\}$. Then Hall holds and the assignment is not colourable.

*Proof.* The centre misses some colour $m$, and by (T3) $x_m$ has no colour. Colour $G-q_i$ by $q_t\mapsto t$, $x_k\mapsto i$, $x_j\mapsto k$ ($j<k$). Colour $G-x_j$ by $q_t\mapsto t$ for $t<j$, $q_t\mapsto t+1$ for $t\ge j$, and all other leaves $\mapsto j$. Apply (T1), and (T2) with $w=x_0$, $\sigma_0=1$ (used only at $q_0$), $a=x_0$, $b=x_2$. $\square$

**Lemma 4 ($S_{k,2}$ at $k-1$).** With $E=\{3,\dots,k\}$, let $q_0,\dots,q_{k-2}$ have $\{0\}\cup E$, $q_{k-1}$ have $\{1,2\}\cup E$, and the leaves $x,y$ have $\{0,1\}\cup E$ and $\{0,2\}\cup E$. All lists have size $\ge k-1$, Hall holds, and the assignment is not colourable.

*Proof.* By (T3) applied to $q_0,\dots,q_{k-2}$, the vertices $x$, $q_{k-1}$, $y$ avoid $\{0\}\cup E$. So $x=1$, then $q_{k-1}=2$, and $y$ has no colour. For $G-q_i$ with $i\le k-2$: $q_t\mapsto t+3$ ($t<i$), $t+2$ ($i<t\le k-2$), $q_{k-1}\mapsto1$, $x,y\mapsto0$. For $G-v$ with $v\in\{q_{k-1},x,y\}$: $q_0\mapsto0$, $q_t\mapsto t+2$ ($1\le t\le k-2$), $x\mapsto1$, $y\mapsto2$, and $q_{k-1}\mapsto2$ if $v=y$, else $1$. Apply (T1), and (T2) with $w=y$, $\sigma_0=0$ (used only at $q_0$), $a=x$, $b=y$. This is also Hilton–Johnson's $h(K_n-e)=n-2$. $\square$

## Upper bound for small stars

**Lemma 5 (basis lemma).** Let $A_1,\dots,A_k$ be sets with $|A_i|\ge k$, and let $\mathcal B$ be the set of images of their systems of distinct representatives. If $|\mathcal B|\ge2$, then $|\mathcal B|\ge k+1$.

*Proof.* Fix an SDR $b$ with image $B$. For $e\notin B$, call $j$ reachable from $e$ if there are indices $i_1,\dots,i_r=j$ with $e\in A_{i_1}$ and $b_{i_t}\in A_{i_{t+1}}$. By induction on the length of a shortest chain, $B-b_j+e\in\mathcal B$: the new SDR shifts $e,b_{i_1},\dots,b_{i_{r-1}}$ into $i_1,\dots,i_r$ and agrees with $b$ off the chain. Let $T$ be the set of indices reachable from no $e\notin B$. For $i\in T$, $A_i$ contains no element outside $B$, and no $b_j$ with $j\notin T$, so $A_i\subseteq b(T)$ and $k\le|T|$. Thus $T\ne\emptyset$ forces $T=[k]$, every $A_i\subseteq B$, and $\mathcal B=\{B\}$. So if $|\mathcal B|\ge2$, every $i$ is reachable from some $e_i\notin B$. The sets $B-b_i+e_i$ are distinct, differ from $B$, and lie in $\mathcal B$. $\square$

**Lemma 6.** For $s\le k$, every $L$ on $S_{k,s}$ with $|L(v)|\ge k$ satisfying Hall's condition is colourable.

*Proof.* By (T3) the centre has an SDR. A centre colouring with image $B$ blocks the leaf $x_j$ iff $L(x_j)\subseteq B$, i.e. $L(x_j)=B$, because $|L(x_j)|\ge k=|B|$. If $|\mathcal B|\ge2$, then $|\mathcal B|\ge k+1>s$ by Lemma 5, so some image is none of the $L(x_j)$. If $\mathcal B=\{B\}$, then (T3) on the clique $Q+x_j$ gives an SDR whose restriction to $Q$ has image $B$, so $x_j$ has a colour outside $B$. In both cases every leaf gets a colour outside the centre's image. $\square$

**Lemma 7.** $h(K_{k+1})=1$: on a complete graph, Hall's condition is the marriage condition (T3).

## Proof of the Theorem

$ch=k+1$ is (T5). For a non-star, Lemma 1 gives an induced $F_k$, so $h\ge k+1$ by Lemma 2 and (T4), and $h\le k+1$ by (T5). For $s\ge k+1$, $S_{k,k+1}$ is induced in $S_{k,s}$, so Lemma 3 and (T4) give $h\ge k+1$. For $2\le s\le k$, Lemma 6 gives $h\le k$, and Lemma 4 with (T4) gives $h\ge k$. Lemma 7 covers $s=1$. The Corollary follows because a $k$-star on $n\ge2k+1$ vertices has $s=n-k\ge k+1$ leaves. $\square$

## Lean theorem map

Module `Conjectures.AllaganHallNumberKTrees` ([source](../../lean/Conjectures/AllaganHallNumberKTrees.lean)).

| Statement | Lean |
|---|---|
| (T4) | `hallBad_of_induced`, `hallGood_iff_of_iso`, `hallNumber_congr` |
| (T5) | `IsKTree.colorable`, `ktree_choosability` |
| Lemma 1 | `IsKTree.star_or_fk`, `ktree_dichotomy`, `fk_embedding` |
| Lemma 2 | `fk_not_hallGood`, `hallNumber_F_k` |
| Lemma 3 | `big_not_hallGood`, `hallNumber_kStar_large` |
| Lemma 4 | `two_not_hallGood`, `hallNumber_kStar_small` |
| Lemma 5 | `basis_lemma` |
| Lemma 6 | `kStar_hallGood_small` |
| Lemma 7 | `hallNumber_kStar_one` |
| Theorem | `ktree_hallNumber_classification` |
| Corollary | `allagan_pereyra_threshold_2k_plus_1` |
