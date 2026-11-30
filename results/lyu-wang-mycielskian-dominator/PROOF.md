# Negative answer to Lyu–Wang–Wang Problem 6.2

Graphs are finite and simple. A *dominator colouring* is a proper colouring in which every vertex $v$ dominates some colour class $C$, meaning $C\subseteq N[v]$. Colour classes are nonempty by definition. The dominator chromatic number $\chi_d(G)$ is the least number of colours in such a colouring. The Mycielskian $\mu(G)$ has vertex set $V\cup V'\cup\{u\}$, where $V'=\{x':x\in V\}$. Its edges are the edges of $G$, the edges $xy'$ for $xy\in E(G)$, and the edges $x'u$ for $x\in V$. The iterated Mycielskian is $\mu^0(G)=G$ and $\mu^{k}(G)=\mu(\mu^{k-1}(G))$.

[Problem 6.2](https://ajc.maths.uq.edu.au/download/95/ajc_v95_p172.pdf) of Lyu, Wang and Wang (*Australas. J. Combin.* 95(1) (2026), 172–189, p. 188) asks whether

$$
\chi_d(G)+2k-1\le\chi_d(\mu^k(G))\le\chi(G)+2k .
$$

Theorem A refutes the lower inequality for every $k\ge2$. Theorem B refutes the upper inequality for every $k\ge1$, including with connected bipartite graphs.

## Theorem A

**Theorem A.** For all $m\ge3$ and $k\ge0$, $\chi_d(\mu^k(K_m))=m+k$. Hence, for every $k\ge2$,

$$
\chi_d(\mu^k(K_m))=\chi_d(K_m)+k<\chi_d(K_m)+2k-1 .
$$

The smallest case is $\chi_d(\mu^2(K_3))=5<6$.

**Property $P2(a)$.** A proper colouring with classes $V_1,\ldots,V_c$ and a designated colour $a$ has property $P2(a)$ if every vertex $x$ dominates some class $V_i$ with $i\ne a$ and $x\notin V_i$. Then $V_i\subseteq N(x)$. A colouring with $P2(a)$ is a dominator colouring.

**Lemma 1 (lifting).** Suppose $H$ has at least one vertex and a $c$-colouring with property $P2(a)$. Colour $\mu(H)$ with the $c+1$ classes $V_i$ ($i\ne a$), $V_a\cup\{u\}$ and $V'$. This colouring has property $P2(a)$.

*Proof.* The colouring is proper. The set $V'$ is independent, $u$ is adjacent only to vertices of $V'$, and edges inside $V$ keep their colours. An edge $xy'$ joins colour $c(x)$ to the new colour. Fix $x\in V$ and take $i\ne a$ with $x\notin V_i\subseteq N_H(x)$.

- The vertex $x$ dominates $V_i$, which is not class $a$ and does not contain $x$.
- Since $N(x')=N_H(x)\cup\{u\}\supseteq V_i$ and $x'\notin V_i$, the vertex $x'$ also dominates $V_i$.
- Since $N(u)=V'$ and $V'$ is nonempty, $u$ dominates the new class $V'$, which is not class $a$ and does not contain $u$. ∎

**Lemma 2 (Mycielski).** If $H$ has a vertex, then $\chi(\mu(H))\ge\chi(H)+1$.

*Proof.* Let $f$ be a proper $c$-colouring of $\mu(H)$ and put $b=f(u)$. For $v\in V$, define $g(v)=f(v')$ if $f(v)=b$ and $g(v)=f(v)$ otherwise. Since $v'u$ is an edge, $g$ never takes the value $b$. Let $vw$ be an edge of $H$ with $g(v)=g(w)$. If neither endpoint has colour $b$, then $f(v)=f(w)$. If only $v$ has colour $b$, then $f(v')=f(w)$, although $v'w$ is an edge. If both have colour $b$, then $f(v)=f(w)$ again. Each case is impossible, so $g$ is a proper colouring of $H$ with $c-1$ colours. ∎

*Proof of Theorem A.* In $K_m$, colour vertex $v_j$ with $j$ and let $a=1$. Vertex $v_j$ dominates $\{v_i\}$ for any $i\notin\{1,j\}$, and such an $i$ exists because $m\ge3$. Thus this colouring has property $P2(a)$. Applying Lemma 1 $k$ times gives a dominator colouring of $\mu^k(K_m)$ with $m+k$ colours. Every dominator colouring is proper, so $\chi_d\ge\chi$. A proper colouring of $K_m$ is injective, so $\chi(K_m)\ge m$. Iterating Lemma 2 gives $\chi(\mu^k(K_m))\ge m+k$. For $k=0$ the same argument gives $\chi_d(K_m)=m$. ∎

## Theorem B

Embed $V$ in $\mu^k(G)$ as the original vertices at the bottom level. Define $\pi:V(\mu^k(G))\to V\cup\{\bot\}$ recursively. On $\mu^{j+1}(G)=\mu(\mu^j(G))$, a vertex $y$ or its copy $y'$ maps to $\pi(y)$, and the new vertex $u$ maps to $\bot$.

**Lemma 3 (projection).** If $x\in V$ and $y\in N_{\mu^k(G)}[x]$, then $\pi(y)\in N_G[x]$.

*Proof.* Induct on $k$. The case $k=0$ is trivial. In $\mu(H)$ with $H=\mu^{k-1}(G)$, the neighbours of an original vertex $x$ are its neighbours $y$ in $H$ and their copies $y'$. The vertex $u$ is not a neighbour. Both $y$ and $y'$ project to $\pi(y)$, which lies in $N_G(x)$ by induction. ∎

A *2-packing* of size $r$ in $G$ is a set of $r$ vertices whose closed neighbourhoods are pairwise disjoint.

**Corollary 4.** If $G$ has a 2-packing of size $r$, then $\chi_d(\mu^k(G))\ge r$ for every $k\ge0$.

*Proof.* Let $x_1,\ldots,x_r$ be the packing and fix a dominator colouring of $\mu^k(G)$. Each $x_j$ dominates a class $C_j\subseteq N_{\mu^k(G)}[x_j]$. Suppose $C_i=C_j$ with $i\ne j$, and pick $y\in C_i$. By Lemma 3, $\pi(y)$ lies in $N_G[x_i]\cap N_G[x_j]=\varnothing$, a contradiction. The $r$ classes are therefore distinct. ∎

**Theorem B.** Each of the following refutes $\chi_d(\mu^k(G))\le\chi(G)+2k$.

1. **Connected, every $k\ge1$.** The path $P_{6k+9}$ is connected and bipartite, with $\chi=2$. The vertices $0,3,6,\ldots,6k+6$ form a 2-packing of size $2k+3$. Corollary 4 gives $\chi_d(\mu^k(P_{6k+9}))\ge2k+3>2k+2$.
2. **Edgeless, every $k\ge1$.** Let $G=\overline{K_{2k+1}}$, so $\chi(G)=1$. An isolated vertex $x$ of $H$ stays isolated in $\mu(H)$, because $xy'$ is an edge only when $xy$ is. Each original vertex $x_j$ is therefore isolated in $\mu^k(G)$. Its dominated class lies in $N[x_j]=\{x_j\}$, so its colour class is $\{x_j\}$. The top new vertex $u$ dominates a class containing only $u$ or neighbours of $u$, so that class contains no $x_j$. This gives $2k+2$ distinct colours, so $\chi_d(\mu^k(G))\ge2k+2>1+2k$.
3. **$P_5$, $k=1$.** $\chi(P_5)=2$ and $\chi_d(\mu(P_5))=5>4$.

*Proof of 3.* Write $a_1,\ldots,a_5$ for the path, $b_i=a_i'$ for the copies, and $u$ for the new vertex. The closed neighbourhoods include

$$
N[a_1]=\{a_1,a_2,b_2\},\quad N[a_2]=\{a_1,a_2,a_3,b_1,b_3\},\quad N[b_1]=\{b_1,a_2,u\},\quad N[b_2]=\{b_2,a_1,a_3,u\},
$$

and their mirror images under $i\mapsto6-i$.

The colouring with classes $\{a_1\}$, $\{a_2,u\}$, $\{a_3,a_5\}$, $\{a_4\}$ and $\{b_1,\ldots,b_5\}$ is a dominator colouring. In it, $a_1$, $a_2$ and $b_2$ dominate $\{a_1\}$; $a_3$, $a_5$, $b_3$ and $b_5$ dominate $\{a_4\}$; $a_4$ and $b_4$ dominate $\{a_3,a_5\}$; $b_1$ dominates $\{a_2,u\}$; and $u$ dominates $V'$.

Suppose a dominator colouring uses at most four colours. Let $\alpha$ be a class dominated by $a_1$ and $\beta$ a class dominated by $a_5$. Then $\alpha\subseteq\{a_1,a_2,b_2\}$ and $\beta\subseteq\{a_4,a_5,b_4\}$, so $\alpha\ne\beta$. The class $\gamma$ of $u$ is neither of them. The class $\delta$ of $b_1$ is not $\alpha$ or $\beta$, and it differs from $\gamma$ because $b_1u$ is an edge. So the colours are exactly $\alpha,\beta,\gamma,\delta$. The vertices $b_1,b_3,b_5$ lie in $\delta$. The vertex $a_3$ lies in $\gamma\cup\delta$.

The vertex $b_1$ dominates either $\gamma$, in which case $\gamma\subseteq\{a_2,u\}$, or $\alpha=\{a_2\}$. Symmetrically, $b_5$ dominates either $\gamma\subseteq\{a_4,u\}$ or $\beta=\{a_4\}$.

- *Case $\gamma=\{u\}$.* Then $a_3\in\delta$. The vertex $a_2$ is adjacent to $b_1\in\delta$, so $a_2\in\alpha$. Likewise $a_4\in\beta$. Since $a_1$ is adjacent to $a_2$, it lies in $\delta$, and so does $a_5$. The vertex $b_2$ is adjacent to $a_1$, $a_3$ and $u$, so $b_2\in\alpha$. Likewise $b_4\in\beta$. Now $a_2$ dominates no class: $b_2\in\alpha$, $a_4\in\beta$, $u\in\gamma$ and $a_5\in\delta$ all lie outside $N[a_2]$.
- *Case $\gamma=\{a_2,u\}$.* Then $b_5$ cannot dominate $\gamma$, so $\beta=\{a_4\}$. Since $\gamma$ is full, $a_3\in\delta$, so $\delta\not\subseteq V'$. The vertex $u$ must dominate a class inside $N[u]$. The classes $\gamma$, $\beta$ and $\delta$ fail, so $\alpha=\{b_2\}$. Then $a_1$ and $a_5$ lie in $\delta$, and $b_4$ is adjacent to $a_3,a_5\in\delta$ and to $u\in\gamma$. It cannot be in $\alpha=\{b_2\}$ or $\beta=\{a_4\}$, so it has no colour.
- *Case $\gamma=\{a_4,u\}$.* This is symmetric to the previous case.
- *Otherwise.* Here $\gamma\supsetneq\{u\}$ and $\gamma$ fits neither option for $b_1$ or $b_5$, so $\alpha=\{a_2\}$ and $\beta=\{a_4\}$. The vertex $b_2$ is outside $\alpha\cup\beta$ and adjacent to $u$, so $b_2\in\delta$. Hence $a_1,a_3\in\gamma$, and symmetrically $b_4\in\delta$ and $a_5\in\gamma$. Then $b_2$ dominates no class: $a_2\in\alpha$, $a_4\in\beta$, $a_5\in\gamma$ and $b_1\in\delta$ all lie outside $N[b_2]$.

Every case is impossible, so $\chi_d(\mu(P_5))=5$. ∎

## Remarks

Iterating Theorem 1.1 of the paper, which is due to Arumugam, Bagga and Chandrasekar, gives $\chi_d(G)+k\le\chi_d(\mu^k(G))\le\chi_d(G)+2k$. Theorem A shows that the lower end is attained for every $k$ by $K_m$ with $m\ge3$.

## Verification

- The [Lean file](../../lean/Conjectures/LyuWangMycielskianDominator.lean) proves Theorem A, Lemma 3, Corollary 4, and parts 1 and 2 of Theorem B, all for every $k$. Part 3 is not formalized.
- [`verify.py`](verify.py) checks the following:
  - the $\mu^2(K_3)$ certificate and $\chi(\mu^2(K_3))=5$;
  - the lifting lemma on $K_3$ through $K_6$ for $k\le4$ and on every labelled graph with at most four vertices;
  - $\chi_d(\mu(P_5))=5$ and $\chi_d(\mu(\overline{K_3}))=5$, both exhaustively;
  - Lemma 3 and the disjoint neighbourhoods for $\mu^k(P_{6k+9})$ with $k\le3$.
