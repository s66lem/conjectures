# Proof

**Scope.** This proves Ivančo's conjecture (Froncek, *Bull. ICA* 104 (2025), Conjecture 3.3) for all $C_n\square C_m$ with $n,m\ge3$ and $\min(n,m)\le5$, and for $C_7\square C_{4k}$, $k\ge1$. It does not prove the conjecture for $\min(n,m)\ge6$ in general.

## Setting

A *supermagic labeling* of a graph $G=(V,E)$ is a bijection $f:E\to\{1,\dots,|E|\}$ such that the weight $w(v)=\sum_{e\ni v}f(e)$ is the same for every vertex.

Write the vertices of $C_n\square C_m$ as $(x,y)\in\mathbb Z_n\times\mathbb Z_m$. The horizontal edge $h(x,y)$ joins $(x,y)$ and $(x,y+1)$, and the vertical edge $v(x,y)$ joins $(x,y)$ and $(x+1,y)$. Put $N=nm$. There are $2N$ edges, and each vertex has degree $4$.

Edge-column $y$ is the set of $h(x,y)$, and vertex-column $y$ is the set of $v(x,y)$, for $x\in\mathbb Z_n$.

## 1. Two-type ansatz

**Condition (S0).** Every edge $e$ has a value $L(e)\in[1,N]$ and a type, *bottom* or *top*, such that:
- each vertex has two bottom edges and two top edges;
- $L$ restricted to the bottom edges is a bijection onto $[1,N]$, and so is $L$ restricted to the top edges;
- at each vertex, the values of the bottom edges and of the top edges have the same sum.

**Lemma 1.** If (S0) holds, then $f(e)=L(e)$ for bottom edges and $f(e)=2N+1-L(e)$ for top edges is a supermagic labeling with constant $4N+2$.

*Proof.* The bottom labels are $[1,N]$ and the top labels are $[N+1,2N]$, so $f$ is a bijection onto $[1,2N]$. At a vertex with bottom values $a,b$ and top values $c,d$, where $a+b=c+d$,
$$w=a+b+(2N+1-c)+(2N+1-d)=4N+2.\qquad\blacksquare$$

The *default types* are: horizontal edges bottom, vertical edges top.

## 2. The default-type obstruction

**Lemma 2.** If $n$ is odd and $m\equiv2\pmod4$, then (S0) has no solution with the default types.

*Proof.* With the default types, the vertex equation at $(x,y)$ is
$$L(h(x,y))+L(h(x,y-1))=L(v(x,y))+L(v(x-1,y)).$$
Let $S_h(y)=\sum_xL(h(x,y))$ and $S_v(y)=\sum_xL(v(x,y))$. Summing over $x$ gives $S_h(y)+S_h(y-1)=2S_v(y)$. Hence all $S_h(y)$ have the same parity. Since $m$ is even, $\sum_yS_h(y)$ is even. But the horizontal values are $1,\dots,N$, so $\sum_yS_h(y)=N(N+1)/2$. Here $N=nm\equiv2\pmod4$, so $N/2$ and $N+1$ are odd and $N(N+1)/2$ is odd. $\blacksquare$

For $m\equiv2\pmod4$ the bases therefore swap the types on one $4$-cycle: $h(0,y_s)$ and $h(1,y_s)$ become top, and $v(0,y_s)$ and $v(0,y_s+1)$ become bottom. Every vertex still has two edges of each type.

## 3. The Insertion Lemma

**Data.** A labeling satisfying (S0) together with:
- a threshold $T$ with $n\le T\le N$;
- two distinct edge-columns $y_0,y_1$, the *sites*, whose horizontal edges are all bottom, with $A_k(x)=L(h(x,y_k))$;
- orientation flags $r_0,r_1\in\{0,1\}$;
- integer vectors $W_k,P_k:\mathbb Z_n\to\mathbb Z$ for $k=0,1$.

**Conditions.**
- (S1) $T-4n<A_k(x)\le T$ for all $x,k$.
- (S2) The $4n$ numbers $A_k(x)+4n$ and $W_k(x)$ are exactly $T+1,\dots,T+4n$.
- (S3) $P_k(x)+P_k(x-1)=A_k(x)+W_k(x)$ for all $x,k$, and the $4n$ numbers $P_k(x)$ and $P_k(x)+2n$ are exactly $T-n+1,\dots,T+3n$.
- (S4) Call an edge *high* if it is bottom with $L>T$, or top with $L>T-n$. Let $\mathrm{site}(v)$ count the $k$ such that $v$ lies in vertex-column $y_k+1$ (when $r_k=1$) or in vertex-column $y_k$ (when $r_k=0$). Then at every vertex
$$\#\{\text{high bottom edges}\}+\mathrm{site}(v)=\#\{\text{high top edges}\}.$$

For odd $n$ the equations in (S3) determine $P_k$: $P_k(x)=\tfrac12\sum_{j=0}^{n-1}(-1)^j(A_k+W_k)(x-j)$.

**Lemma 3 (Insertion).** If a labeling of $C_n\square C_m$ satisfies (S0)–(S4), then $C_n\square C_{m+4}$ has a labeling satisfying (S0)–(S4) with $T'=T+4n$, $W'=W+4n$, $P'=P+4n$ and the same flags. This holds for every $n\ge1$.

*Construction.*
- Every high edge gets value $L+4n$. Every other edge that is not a site edge keeps its value.
- Each site edge $h(x,y_k)$ is replaced by a path $(x,y_k)$–$(x,p_k)$–$(x,q_k)$–$(x,y_k+1)$ through two new vertex-columns $p_k,q_k$. All three path edges are bottom, and the new vertical cycles are top.
  - If $r_k=1$: the path values are $A_k,W_k,A_k+4n$. The vertical values are $P_k$ in column $p_k$ and $P_k+2n$ in column $q_k$.
  - If $r_k=0$: the path values are $A_k+4n,W_k,A_k$. The vertical values are $P_k+2n$ in column $p_k$ and $P_k$ in column $q_k$.
- The new sites are the path edges with value $A_k+4n$.

*Proof.*
- **Bijections.** The bottom values are: $[1,T]$ (the site values $A_k$ still occur once each), the new values $(T,T+4n]$ by (S2), and the shifted values $(T+4n,N+4n]$. The top values are: $[1,T-n]$, the new values $(T-n,T+3n]$ by (S3), and the shifted values $(T+3n,N+4n]$. Since the new graph has $N+4n$ vertices, both are bijections onto $[1,N+4n]$.
- **Old vertices.** The bottom sum grows by $4n$ for each high bottom edge and by $4n$ for each adjacent path end that carries $A_k+4n$; the second count is $\mathrm{site}(v)$. The top sum grows by $4n$ for each high top edge. The two increases are equal by (S4). The number of bottom edges does not change.
- **New vertices.** For $r_k=1$: at $(x,p_k)$ the bottom values $A_k(x)+W_k(x)$ equal the top values $P_k(x)+P_k(x-1)$ by (S3). At $(x,q_k)$, $W_k(x)+A_k(x)+4n=(P_k(x)+2n)+(P_k(x-1)+2n)$. The case $r_k=0$ is the mirror image.
- **New structure.** The new site values $A_k+4n$ lie in $(T'-4n,T']$, so (S1) holds. (S2) and (S3) shift by $4n$. All new values are low with respect to $T'$ and $T'-n$, the high status of old edges is unchanged, and $\mathrm{site}$ counts the same old vertices. So (S4) holds, with $0=0$ at the new vertices. $\blacksquare$

**Corollary 4.** If $C_n\square C_{m_0}$ has a labeling with (S0)–(S4), then $C_n\square C_{m_0+4k}$ is supermagic for every $k\ge0$.

## 4. Bases

The bases were found by a CP-SAT search and are listed in `verify.py` and in the Lean file.

| $n$ | base $m_0$ with (S0)–(S4) | covers |
|---|---|---|
| 3 | 4, 5, 6 (swapped $4$-cycle), 7 | all $m\ge4$ |
| 4 | 4, 5, 6, 7 | all $m\ge4$ |
| 5 | 4, 5, 6 (swapped $4$-cycle), 7 | all $m\ge4$ |
| 7 | 4 | $m=4k$, $k\ge1$ |

In addition, $C_3\square C_3$ has an (S0) labeling with the default types (Lemma 1 applies).

**Theorem 5.** $C_n\square C_m$ is supermagic for all $n,m\ge3$ with $\min(n,m)\le5$.

*Proof.* Since $C_n\square C_m\cong C_m\square C_n$, assume $n\le m$, so $n\in\{3,4,5\}$. If $n=m=3$, use the (S0) labeling of $C_3\square C_3$. Otherwise $m\ge4$, and $m=m_0+4k$ for the base $m_0\in\{4,5,6,7\}$ with $m_0\equiv m\pmod4$. Apply Corollary 4. $\blacksquare$

**Theorem 6.** $C_7\square C_{4k}$ is supermagic for every $k\ge1$.

*Proof.* Corollary 4 with the base $(7,4)$. $\blacksquare$

## 5. Remaining cases

The method gives $C_n\square C_m$ for all $m$ once four bases (one per residue of $m$ modulo $4$) exist for that $n$. The CP-SAT search found no base for $n=6$ with odd $m$, nor for $n=7$ with $m\equiv1,2\pmod4$, within 150 s per configuration. A proof for all $n$ would need a structure that also survives growth in the $n$ direction.
