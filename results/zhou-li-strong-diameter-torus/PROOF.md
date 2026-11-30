# Proof: SDIAM of cycle products exceeds $mn$

## Definitions

Let $D$ be a strong digraph. The strong distance $\mathrm{sd}_D(u,v)$ is the least number of arcs in a strongly connected subdigraph of $D$ that contains $u$ and $v$. The strong diameter $\mathrm{sdiam}(D)$ is the maximum of $\mathrm{sd}_D(u,v)$ over all pairs. For a graph $G$, $\mathrm{SDIAM}(G)$ is the maximum of $\mathrm{sdiam}(D)$ over all strong orientations $D$ of $G$. We write $C_n\,\square\,C_m$ for the Cartesian product of two cycles and $C_n\boxtimes C_m$ for their strong product. Vertices are pairs $(r,c)$ with $r\in\mathbb Z_n$ and $c\in\mathbb Z_m$.

Zhou and Li (JCMCC 125 (2025) 165–184, §4) conjecture:

- **Conjecture 4.1.** $\mathrm{SDIAM}(C_n\,\square\,C_m)=mn$ for $m\ge n\ge 3$ with $m$ even.
- **Conjecture 4.3.** $\mathrm{SDIAM}(C_n\boxtimes C_m)=mn$ for $m,n\ge 3$.

## Cut lemma

If $a$ reaches $b$ in a digraph, $a\in S$ and $b\notin S$, then some arc goes from $S$ to its complement. To see this, take the first vertex outside $S$ on a walk from $a$ to $b$.

## The $N+1$ lemma

**Lemma.** Let $G$ have $N\ge2$ vertices. Let $p_0,\dots,p_{N-1}$ be a Hamiltonian path of $G$ whose ends $p_0$ and $p_{N-1}$ are not adjacent. Assume the following cut condition. For each $1\le k\le N-1$, some edge $p_ip_j$ with $i<k\le j$ satisfies $j\ge i+2$. Orient each path edge as $p_i\to p_{i+1}$ and every other edge from its higher-index end to its lower-index end. Call the result $D$. Then $D$ is a strong orientation of $G$, and $\mathrm{sd}_D(p_0,p_{N-1})\ge N+1$. Hence $\mathrm{SDIAM}(G)\ge N+1$.

The cut condition holds when $G$ is 2-edge-connected, since the path edge $p_{k-1}p_k$ is then not the only edge across the cut. It also follows from two back edges. Suppose $p_0\sim p_a$ with $a\ge2$, and $p_{N-1}\sim p_b$ with $b\le a$ and $b+2\le N-1$. Use the first edge for $k\le a$ and the second for $k>a$. All constructions below use this form.

**Proof.**

1. **Orientation.** Each edge gets exactly one direction. If its ends are consecutive on the path, it points to the higher index. Otherwise it points to the lower index.
2. **Strongness.** Every $p_i$ reaches $p_j$ for $j\ge i$ along the path. We show by strong induction on $k$ that $p_k$ reaches $p_0$. Take $k\ge1$ and the cut edge $p_ip_j$ with $i<k\le j$ and $j\ge i+2$. It is oriented $p_j\to p_i$. So $p_k$ reaches $p_j$ along the path, then $p_i$, and $p_i$ reaches $p_0$ by induction.
3. **Path arcs.** Let $H$ be any set of arcs of $D$ in which $u=p_0$ and $v=p_{N-1}$ reach each other. This includes any strongly connected subdigraph containing $u$ and $v$. Fix $k<N-1$. By the cut lemma applied to $\{p_0,\dots,p_k\}$, some arc of $H$ leaves this set. Non-path arcs point to lower indices, so that arc is $p_k\to p_{k+1}$. Thus $H$ contains all $N-1$ path arcs.
4. **Two more arcs.** The cut lemma applied to $\{v\}$ and to the complement of $\{u\}$ gives an arc $v\to y$ and an arc $x\to u$ in $H$. Neither is a path arc, because no path arc leaves $p_{N-1}$ or enters $p_0$. They are distinct, because an arc $v\to u$ would make the ends adjacent.

So $|H|\ge N+1$. ∎

## Theorem A: Conjecture 4.1 is false in every case

**Theorem A.** $\mathrm{SDIAM}(C_n\,\square\,C_m)\ge nm+1$ for all $n,m\ge3$.

*Shifted snake.* Number vertex $(r,c)$ as $rm+s(r,c)$, where $s(r,c)$ is defined as follows.

- In row $0$, $s(0,c)=c-1$ for $c\ne0$, and $s(0,0)=m-1$.
- In odd rows, $s(r,c)=c$.
- In even rows $r\ge2$, $s(r,c)=m-1-c$.

The path therefore reads row $0$ cyclically from column $1$ round to column $0$. It then descends to $(1,0)$ and continues boustrophedon. Consecutive numbers are adjacent. Within a row the columns differ by one, cyclically in row $0$. Row changes keep the column fixed.

- **Ends.** The ends are $(0,1)$ and $(n-1,c)$. Here $c=m-1$ if $n-1$ is odd, and $c=0$ if $n-1$ is even. They lie in different rows and different columns, so they are not adjacent in the Cartesian product.
- **Back edges.** The first is $(0,1)\sim(1,1)$, with index $m+1$. The second is $(n-1,c)\sim(0,c)$, a vertical wrap edge with index at most $m-1$.

The lemma gives the bound. ∎

Conjecture 4.1 requires $m$ to be even and $m\ge n\ge3$. In each such case $\mathrm{SDIAM}>mn$. The smallest case is $\mathrm{SDIAM}(C_3\,\square\,C_4)\ge13>12$.

## Theorem B: Conjecture 4.3 is false

**Theorem B.** $\mathrm{SDIAM}(C_n\boxtimes C_m)\ge nm+1$ for all $n,m\ge3$ with $n\ne m$ or $n$ even.

The Cartesian product is a spanning subgraph of the strong product. A Hamiltonian path with the cut condition in $C_n\,\square\,C_m$ therefore keeps both properties in $C_n\boxtimes C_m$. Only the ends must be checked again, since diagonal edges are added.

- **Snake ($n$ even, $m\ge4$).** The ends are $(0,1)$ and $(n-1,m-1)$. Their columns differ by $2\not\equiv0,\pm1\pmod m$, so they are not adjacent.
- **Spiral ($n+2\le m$).** Row $r$ is read cyclically from column $-r$. The index of $(r,c)$ is $rm+t$ with $t=(c+r)\bmod m$. Row $r$ ends at column $m-1-r$, and row $r+1$ starts at column $-(r+1)\equiv m-1-r$, so each row change is a vertical step.
  - *Ends.* The ends are $(0,0)$ and $(n-1,m-n)$. Since $2\le m-n\le m-3$, the columns are neither equal nor adjacent.
  - *Back edges.* They are $(0,0)\sim(1,0)$, with index $m+1$, and $(n-1,m-n)\sim(0,m-n)$, with index $m-n$.
- **Transposition.** Swapping coordinates is an isomorphism $C_m\boxtimes C_n\cong C_n\boxtimes C_m$. This gives the cases $m$ even with $n\ge4$, and $m+2\le n$.
- **$(3,4)$ and $(4,3)$.** Use the explicit path $(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,2)$ and its transpose. Its back edges are $(0,0)\sim(2,3)$, with index $10$, and $(2,2)\sim(1,2)$, with index $8$.

*Case split.* Suppose none of the first four cases applies, and $(n,m)\notin\{(3,4),(4,3)\}$. Then $|n-m|\le1$.

- If $n=m$, then $n$ is even by hypothesis, so $n\ge4$ and the snake applies.
- If $m=n+1$ and $n$ is even, the snake applies.
- If $m=n+1$ and $n$ is odd, then $m$ is even, and either $n\ge5$ (transposed snake) or $(n,m)=(3,4)$.
- The case $n=m+1$ is symmetric.

Every case is covered. ∎

The smallest case is $\mathrm{SDIAM}(C_3\boxtimes C_4)\ge13>12$.

## Exact small values

These values come from SAT orientation search with exact strong-distance refutation. They were not formalized.

| Product | $\mathrm{SDIAM}$ | $mn$ |
| --- | --- | --- |
| $C_3\,\square\,C_4$ | $13$ | $12$ |
| $C_3\boxtimes C_4$ | $13$ | $12$ |
| $C_3\,\square\,C_5$ | $16$ | $15$ |

The value for $C_3\,\square\,C_5$ agrees with Conjecture 4.2. The verifier recomputes $\mathrm{sd}=13$ for the two $3\times4$ orientations above by brute force.

## Open

- **$C_n\boxtimes C_n$ with $n$ odd.** For $n=3$ the graph is $K_9$, which has no Hamiltonian path with non-adjacent ends, so the lemma does not apply. Explicit paths satisfying the lemma were found by search for $5\times5$ and $7\times7$, but no general construction is given here.
- **Conjecture 4.2** ($\mathrm{SDIAM}(C_n\,\square\,C_m)=mn+1$ for $m$ odd) is not refuted. Theorem A gives its lower bound for all $n,m\ge3$, not only for $m$ odd.
