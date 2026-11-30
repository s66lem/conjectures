# Bickle's Conjecture 3.5 is false

## Statement

A *proper $t$-tone $k$-coloring* of a graph $G$ (Fonger et al.) is a map $f\colon V(G)\to\binom{[k]}{t}$ with $|f(u)\cap f(v)|<d(u,v)$ for all distinct $u,v$. The least such $k$ is $\tau_t(G)$. For $t=2$ the condition says:
- adjacent vertices get disjoint pairs, and
- vertices at distance $2$ get distinct pairs.

Pairs at distance at least $3$ are unconstrained.

A. Bickle, *2-tone coloring of planar graphs*, Bull. Inst. Combin. Appl. **103** (2025), 114–129:

> **Theorem 3.4.** If $G$ is a maximal planar graph with $\tau_2(G)=7$ and all vertices have degree 5 or 6, then the 2-tone 7-coloring is unique.
>
> **Conjecture 3.5.** If $G$ is a maximal planar graph with $\tau_2(G)=7$, then the 2-tone 7-coloring is unique.

"Unique" can be read in two ways:
- **(S)** up to a permutation $\pi\in S_7$ of the colours, so that $g=\pi\circ f$;
- **(A)** up to a colour permutation and a graph automorphism, so that $g=\pi\circ f\circ\varphi$ with $\varphi\in\mathrm{Aut}(G)$. Bickle uses this convention in the 2-tone cactus paper.

Reading (A) is the weaker uniqueness claim, so a counterexample under (A) is also a counterexample under (S).

**Theorem.** Conjecture 3.5 is false under both readings:
- the 30-vertex triangulation $G_{30}$ refutes (S);
- the 45-vertex triangulation $G_{45}$ refutes (A), and hence also (S).

Moreover, for every $m\ge1$ there is a maximal planar graph on $27m+3$ vertices with $\tau_2=7$ and exactly $2^m$ colourings up to $S_7$.

## 1. The lower bound $\tau_2\ge 7$

**Lemma 1.** Suppose $G$ has a vertex $v$ adjacent to $w_0,w_1,w_2$, where $w_0w_1$ and $w_1w_2$ are edges and $w_0\ne w_2$. Then $G$ has no 2-tone $k$-coloring with $k\le 6$.

*Proof.*
1. Adjacent vertices have disjoint pairs, so $f(v)\cap f(w_1)=\emptyset$.
2. Hence $T=[k]\setminus(f(v)\cup f(w_1))$ has $k-4\le 2$ elements.
3. Both $w_0$ and $w_2$ are adjacent to $v$ and to $w_1$. So $f(w_0),f(w_2)\subseteq T$, and since they have two elements, $f(w_0)=f(w_2)=T$.
4. But $d(w_0,w_2)\le 2$ (through $v$), while $|f(w_0)\cap f(w_2)|=2$. This contradicts properness. $\square$

Every triangulation on $n\ge 4$ vertices satisfies the hypothesis: the link of any vertex is a cycle of length at least $3$. Therefore $\tau_2=7$ for every 2-tone 7-colourable triangulation.

A sharper form is useful below. The neighbours of $v$ get distinct pairs from $U=[7]\setminus f(v)$, and adjacent neighbours get disjoint pairs. So the link cycle of $v$ maps onto a cycle of the same length in the Petersen graph $P(U)$, whose vertices are the pairs in $U$ and whose edges join disjoint pairs. The cycle lengths of the Petersen graph are $5,6,8,9$, so every vertex has degree $5,6,8$ or $9$.

## 2. $G_{30}$: a counterexample under (S)

$G_{30}$ is the truncated cube with each of its six octagonal faces coned to a new vertex.
- It has $30$ vertices: $24$ of degree $5$ and $6$ of degree $8$.
- It has $84$ edges and $56$ triangular faces, so $30-84+56=2$.
- The rotation system, in plantri order, is in `verify.py` and in the Lean file as `G30rot`.

Two 2-tone 7-colorings, listing the pairs of vertices $0,\dots,29$ with colours $1$–$7$:

```
A: 12 34 56 37 45 67 15 26 57 16 27 14 26 13 27 16 23 47 13 24 35 67 23 57 46 35 12 56 37 15
B: 12 34 56 37 45 67 15 27 16 25 17 24 16 27 36 17 23 46 35 47 36 15 67 35 14 25 37 12 56 23
```

**Claim.** $B\ne\pi\circ A$ for every $\pi\in S_7$.

*Proof.* Vertices $0$ and $26$ both receive $12$ in $A$, but receive $12$ and $37$ in $B$. Applying an injective map to the colours preserves equality of pairs. $\square$

Exhaustive search finds that $A$ and $B$ are the only two colorings of $G_{30}$ up to $S_7$. An automorphism of $G_{30}$ exchanges them, and $|\mathrm{Aut}(G_{30})|=48$. So $G_{30}$ is *not* a counterexample under (A). Among all triangulations with at most $30$ vertices and all degrees in $\{5,6,8,9\}$, it is the only one with more than one coloring up to $S_7$.

## 3. $G_{45}$: a counterexample under (A)

$G_{45}$ is a 3-sum of $G_{30}$ with an 18-vertex triangulation from Bickle's paper.
- It has $45$ vertices, $129$ edges and $86$ triangular faces, so $45-129+86=2$.
- Its degrees are $5^{32}6^4 8^7 9^2$.
- Its rotation system is `G45rot`.

Two 2-tone 7-colorings of vertices $0,\dots,44$:

```
c1: 12 34 56 37 45 67 15 26 57 16 27 14 26 13 27 16 23 47 13 24 35 67 23 57 46 35 12 56 37 15 46 57 36 47 23 17 24 15 27 13 24 15 67 45 36
c2: 12 34 56 37 45 67 15 27 16 25 17 24 16 27 36 17 23 46 35 47 36 15 67 35 14 25 37 12 56 23 46 57 36 47 13 27 14 25 17 23 14 25 67 45 36
```

**Invariant.** For a coloring $f$, let $N_4(f)$ be the number of unordered vertex pairs $\{u,w\}$ with $d(u,w)=4$ and $f(u)=f(w)$.

Let $\varphi$ be an automorphism and $\pi\in S_7$.
- $\varphi$ preserves distances, since it maps walks to walks of the same length.
- $\pi$ preserves equality of pairs.
- Hence $\{u,w\}\mapsto\{\varphi(u),\varphi(w)\}$ is a bijection between the pairs counted by $N_4(\pi\circ f\circ\varphi)$ and those counted by $N_4(f)$.

A direct count gives $N_4(c_1)=29$ and $N_4(c_2)=31$. Therefore $c_2\ne\pi\circ c_1\circ\varphi$ for all $\varphi$ and $\pi$. Since $\tau_2(G_{45})=7$ by Lemma 1, $G_{45}$ refutes (A). $\square$

The invariant argument does not use $\mathrm{Aut}(G_{45})$. As a separate check, the flag-map computation gives $|\mathrm{Aut}(G_{45})|=1$, and exhaustive search gives exactly two colorings up to $S_7$.

## 4. Unboundedly many colorings

**Lemma 2 (free action).** $S_7$ acts freely on the 2-tone 7-colorings of a triangulation with $n\ge4$.

*Proof.*
1. Take a face $xyz$ coloured $12,34,56$, and suppose $\sigma$ fixes the coloring. Then $\sigma$ preserves $\{1,2\}$, $\{3,4\}$ and $\{5,6\}$, and fixes $7$.
2. Let $w$ be the other apex on the edge $xy$. Then $f(w)\subseteq\{5,6,7\}$ and $f(w)\ne f(z)$, because $d(w,z)\le2$. So $f(w)\in\{57,67\}$, and $\sigma$ fixes $5$ and $6$.
3. The same argument applied to the edges $yz$ and $xz$ shows that $\sigma$ fixes $1,2,3,4$. $\square$

**Lemma 3 (Petersen merge).** Let $bc$ be an edge of $P(U)$, where $|U|=5$.
- Exactly four 5-cycles $b\,c\,x\,y\,z$ pass through $bc$.
- If $(x,y,z)$ and $(x',y',z')$ are two of them with $x\ne x'$ and $z\ne z'$, then $c\,x\,y\,z\,b\,z'\,y'\,x'$ is an 8-cycle.

This is a finite check (`verify.py`; the Lean theorem `petersen_merge` covers $b=\{0,1\}$, $c=\{2,3\}$, and by symmetry this is the general case).

**Theorem (product rule).** Let $G,H$ be 2-tone 7-colourable triangulations. Let $K=G\oplus H$ be obtained by identifying a face $T=abc$ of $G$ with a face $T'$ of $H$, where all six vertices have degree $5$. Then
$$\#\mathrm{Col}(K)/S_7=\#\mathrm{Col}(G)/S_7\cdot\#\mathrm{Col}(H)/S_7.$$

*Proof.*

*Which constraints change.*
- $H\setminus T$ has no neighbours in $G\setminus T$. So distances at most $2$ inside $G$ (or inside $H$) are the same in $K$.
- A cross pair $u\in G\setminus T$, $w\in H\setminus T$ is never adjacent, and has distance $2$ exactly when $u$ and $w$ share a neighbour in $T$.
- Hence $f$ colours $K$ if and only if $f|_G$ and $f|_H$ are colourings and, for each $t\in T$, the $G$-side and $H$-side neighbours of $t$ receive distinct pairs.

*Fixing $f_G$ and $f_H$.*
- The relabelling $\sigma$ of $f_H$ must send $f_H(T')$ to $f_G(T)$ vertex by vertex. This leaves $8$ choices (a swap or not inside each pair), with $7\mapsto7$ forced.
- For $t=a$, the $G$-link and the $H$-link are 5-cycles in $P(U_a)$ through the edge $bc$.
- By the computation in Lemma 2, the apex $x$ of the other $G$-face on $ab$ has $f(x)=\{s,7\}$ with $s\in f(c)$.
- By Lemma 3, the merged link (an 8-cycle, since $a$ has degree $8$ in $K$) is valid if and only if the $G$- and $H$-apexes on $ab$ differ and those on $ac$ differ.

*Counting.*
- The condition on $ab$ depends only on whether $\sigma$ swaps inside $f(c)$, and exactly one of the two options satisfies it.
- The same holds independently for $bc$ and for $ac$, so exactly one $\sigma$ works.
- Hence $\mathrm{Col}(K)\cong\mathrm{Col}(G)\times\mathrm{Col}(H)/S_7$. Taking the quotient by the free action (Lemma 2) gives the formula. $\square$

**Corollary.** For every $m\ge1$ there is a maximal planar graph $G_m$ on $27m+3$ vertices with $\tau_2=7$ and exactly $2^m$ colorings up to $S_7$. It has at least $2^m/(12n-24)$ colorings up to $S_7\times\mathrm{Aut}$.

*Proof.*
1. The degree-5 part of $G_{30}$ is the truncated cube, whose $8$ triangles are vertex-disjoint faces with all vertices of degree $5$.
2. Chain $m$ copies of $G_{30}$ by 3-sums. Each copy uses at most $2$ of its triangles, so the hypotheses of the product rule hold at every step.
3. Triangulations are 3-connected, so their embedding is unique (Whitney). Therefore an automorphism fixing a flag is the identity, which gives $|\mathrm{Aut}|\le 4|E|=12n-24$. $\square$

`verify.py` checks the case $m=2$: $G_{30}\oplus G_{30}$ has $57$ vertices and $4$ classes.

## 5. What is checked where

| Fact | Lean | `verify.py` |
|---|---|---|
| $G_{30}$, $G_{45}$ are connected sphere triangulations, with their $V,E,F$ | yes | yes |
| Lemma 1 and $\tau_2=7$ | yes | yes (via the degree-5 link only) |
| explicit colorings $A,B,c_1,c_2$ are proper | yes | yes |
| $A\not\sim_{S_7}B$ | yes | yes |
| $N_4$ is invariant; $N_4(c_1)\ne N_4(c_2)$ | yes (ordered count $58\ne62$) | yes |
| Conjecture 3.5 false under (S) and (A) | yes | — |
| exactly two classes for $G_{30}$, $G_{45}$; $\mathrm{Aut}$ orders | no | yes |
| Lemma 3 | yes (`petersen_merge`) | yes |
| Lemma 2, product rule, corollary | no (paper proof) | $m=2$ instance |
