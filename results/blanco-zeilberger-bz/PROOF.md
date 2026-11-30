# The leaf fraction in spanning trees of powers of paths and cycles

## Statement

Write $P_n$ and $C_n$ for the path and cycle on $n$ vertices. In $G^k$, distinct vertices are adjacent when their distance in $G$ is at most $k$. For a finite connected graph $G$ with $n$ vertices let $\tau(G)$ count its spanning trees, let $L(T)$ be the degree-one vertices of $T$, and put
$$
b(G)=\frac{\sum_T |L(T)|}{n\tau(G)}.
$$
Thus $b(G)$ is the probability that a uniformly chosen vertex is a leaf of an independently chosen uniform spanning tree. For each fixed integer $k\ge1$, the two sequences $b(P_n^k)$ and $b(C_n^k)$ have a common limit $\beta_k$. This proves Conjecture 10.1 of Blanco and Zeilberger (Conjecture 10.0.1 in arXiv v3). All arguments about cycles use $n>2k$, which suffices for the limit.

## Counting and deleting edges

For a fixed vertex $v$ of degree $d$, deleting a leaf $v$ from a spanning tree and recording its unique neighbour gives a bijection with the pairs consisting of a spanning tree of $G-v$ and a neighbour of $v$ in $G$. The inverse attaches $v$ by the recorded edge. In particular, writing $p_G(v)$ for its leaf probability,
$$
p_G(v)= d\,\tau(G-v)/\tau(G).
$$
For $k=1$ and $n\ge3$, the path is its own unique spanning tree. Removing any one edge of the cycle gives a path, and these $n$ paths exhaust its spanning trees. Each tree has two leaves, giving $b(P_n)=b(C_n)=2/n\to0$.

Give every edge conductance one. Choose an orientation on each edge and a ground vertex $o$. The column $w_e$ of the reduced incidence matrix $B$ is the signed difference of the endpoint basis vectors with the ground coordinate omitted. The reduced Laplacian $A=BB^{\mathsf T}$ satisfies
$$
f^{\mathsf T}Af=\mathcal E_G(f)=\sum_{xy\in E(G)}(f(x)-f(y))^2,\qquad f(o)=0.
$$
In particular $A$ is positive definite when $G$ is connected. By Cauchy--Binet, $\det A$ is the sum of $\det(B_S)^2$ over edge sets $S$ of size $n-1$. If $S$ contains a cycle, its signed columns sum to zero around that cycle. An acyclic graph with $n-1$ edges on $n$ vertices is a tree, since a forest with $c$ components has $n-c$ edges. In a tree with at least two vertices a leaf distinct from $o$ exists. Expansion at its row deletes that leaf and its incident column, up to sign. Induction down to the empty determinant gives $|\det B_S|=1$. Thus $\det A=\tau(G)$, including zero for disconnected graphs on a nonempty vertex set.

For distinct $x,y$ let $w$ be the reduced column for the ordered pair $(x,y)$, whether or not $xy$ is an edge, and put $R_G(x,y)=w^{\mathsf T}A^{-1}w$. Set $R_G(x,x)=0$. Cauchy--Schwarz in the $A$ inner product gives $(f(x)-f(y))^2\le R_G(x,y)\mathcal E_G(f)$, with equality for a multiple of $A^{-1}w$. After scaling and adding a constant, this gives the Dirichlet principle
$$
C_G(x,y)=1/R_G(x,y)=\min_{f(x)=1,\,f(y)=0}\mathcal E_G(f).
$$
Clipping a minimizer to $[0,1]$ preserves its boundary values and can only decrease the energy. Choose such a clipped minimizer, called the voltage. The indicator of $x$ gives $C_G(x,y)\le\deg_G x$. Restriction to a subgraph $H$ containing $x,y$ shows $C_H\le C_G$, hence $R_G\le R_H$ when both are connected (Rayleigh monotonicity).

Deleting an edge $e=xy$ replaces $A$ by $A-w_ew_e^{\mathsf T}$. The identity $\det(I+UV)=\det(I+VU)$ follows by eliminating either off-diagonal block of the matrix with diagonal blocks $I,I$ and off-diagonal blocks $U,-V$. Factoring out $A$ and applying this identity to one column gives
$$
\frac{\tau(G-e)}{\tau(G)}
=\frac{\det(A-w_ew_e^{\mathsf T})}{\det A}=1-R_G(x,y).
$$
For $k\ge2$, fix an ordering of the $2k$ offsets $-k,\ldots,-1,1,\ldots,k$ at a vertex with the full star. Write $e_j=(v,v+u_j)$ for the edge of offset $u_j$. Let $G_r$ delete the first $r$ of these edges. In a path power, the increasing list of vertices other than $v$ has consecutive gaps at most two. Thus $G-v$ is connected. The same argument applies after cutting the cycle at $v$. Every $G_r$ with $r<2k$ retains an edge joining $v$ to this connected graph. In $G_{2k-1}$, the remaining edge is forced, giving $\tau(G_{2k-1})=\tau(G-v)$. Telescoping now yields
$$
p_G(v)=2k\prod_{r=0}^{2k-2}\bigl(1-R_{G_r}(v,v+u_{r+1})\bigr).
$$

## Lemma A. Uniform convergence in the interior of an interval

Let $F[a,b]$ be the subgraph of the $k$th power of the integer line induced on $[a,b]\cap\mathbb Z$. Center the star at zero and write $H_r[a,b]$ for $F[a,b]$ with its first $r$ marked edges deleted. Take $a\le-k$ and $b\ge k$. For a fixed marked dipole $(x,y)=(0,u_{r+1})$, define $R_r^*(x,y)$ as the infimum of $R_{H_r[a,b]}(x,y)$ over these intervals. We also use the intact case $r=0$ with any distinct $x,y\in[-k,k]$. The infimum is at least $1/(2k)$ by the degree bound and is finite by connectivity.

Nested intervals give decreasing resistances by Rayleigh monotonicity. Given $\epsilon>0$, choose an interval whose resistance is within $\epsilon$ of the infimum. Every containing interval has the same error bound. There are finitely many marked dipoles, so one $m\ge k$ works for all whenever $a\le-m$ and $b\ge m$. Translating a vertex of $P_n^k$ to zero proves uniformity for all vertices at distance at least $m$ from both ends.

## Lemma B. Decay of the energy at a free end

Let $u$ be the voltage on $H_r[a,b]$ for a dipole in $[-k,k]$. For $s\ge k+1$ let $B_s$ sum $(u(p)-u(q))^2$ over edges with both endpoints at least $s$. Write $K=1+k(k+1)/2$ and $\theta=1-1/K$. Then
$$
B_{s+k}\le\theta B_s.
$$
If $s+k-1>b$, the left side is zero. Otherwise $W=[s,s+k-1]$ is a clique. Hold $u$ fixed on $W$ and replace its values strictly to the right of $W$ by $u(s)$. Every edge meeting the changed vertices lies entirely in $[s,b]$, and the terminal values are fixed. Minimality therefore bounds $B_s$ by the energy of this competitor on $[s,b]$. The edges inside $W$ contribute their original energy $E_W$. At most $1+\cdots+k$ edges cross from $W$ into the tail, and each contributes at most the squared oscillation on $W$, which is at most $E_W$ by the clique property. This also holds for $k=1$, when the oscillation is zero. The rest contribute zero. Hence $B_s\le K E_W\le K(B_s-B_{s+k})$. Deletions at zero leave every edge used in this comparison intact.

Since $B_{k+1}\le C_{H_r}\le2k$, iteration and the clique bound give, for $b\ge2k$,
$$
\max_{p,q\in[b-k+1,b]} |u(p)-u(q)|
\le\sqrt{2k\,\theta^{\lfloor(b-2k)/k\rfloor}}.
$$
Reflection proves the same estimate at the left end, with $b$ replaced by $-a$. Reflection carries the deleted star edges to another set at zero, to which the argument applies verbatim.

## Lemma C. Resistance across the marked star in a cycle

Delete the same marked edges in $C_n^k$, and denote the resulting graph by $D_{n,r}$. A centered interval of $n$ consecutive integers maps bijectively onto its vertices modulo $n$, carrying the modified interval into $D_{n,r}$. Rayleigh monotonicity and Lemma A give $\limsup R_{D_{n,r}}(x,y)\le R_r^*(x,y)$.

For the reverse bound take $b=\lfloor n/4\rfloor$, $L=n-2b-1$, and let $u$ be the voltage on $H=H_r[-b,b]$. Use $u$ on this interval and extend it over the other $L$ vertices by
$$
f(b+\ell)=u(b)+\frac{\ell}{L+1}\bigl(u(-b)-u(b)\bigr),\qquad 1\le\ell\le L.
$$
Take $n$ large enough that $b,L\ge2k$. The edges inside the interval contribute exactly $C_H$. At most $kL$ edges lie entirely in the complementary arc. Their voltage differences are at most $k/(L+1)$ because $0\le u\le1$. At each junction there are at most $k(k+1)/2$ crossing edges, whose differences are bounded by $k/(L+1)+\omega$, where $\omega$ is the larger end-window oscillation of $u$. No deleted edge crosses a junction. The Dirichlet principle gives
$$
C_{D_{n,r}}\le C_H+\frac{k^3}{L+1}
+k(k+1)\left(\frac{k}{L+1}+\omega\right)^2 .
$$
Lemma B makes $\omega\to0$ and $C_H\le1/R_r^*$. Taking reciprocals, using $0<R_r^*<\infty$, yields $\liminf R_{D_{n,r}}\ge R_r^*$. Together the bounds give convergence for every marked dipole, including all the intact pairs specified in Lemma A.

## The common limit

Put $\beta_k=2k\prod_{r=0}^{2k-2}(1-R_r^*(0,u_{r+1}))$ for $k\ge2$. Rotation invariance, the deletion product and Lemma C give $b(C_n^k)=p_{C_n^k}(0)\to\beta_k$. In particular $0\le\beta_k\le1$. By Lemma A and continuity of the finite product, given $\epsilon>0$ there is $m$ such that $|p_{P_n^k}(v)-\beta_k|\le\epsilon$ if $v$ is at distance at least $m$ from each end. At most $2m$ vertices lie outside this range. Averaging gives $|b(P_n^k)-\beta_k|\le\epsilon+2m/n$. This proves the conjecture for every $k$, with $\beta_1=0$ as above.

## An explicit integral and determinant

Let $J=\{-k,\ldots,-1,1,\ldots,k\}$ and omit one fixed element to form $S$. In a finite graph with this full star, let $W$ consist of the grounded incidence columns indexed by $S$, oriented away from the center. Deleting them together and using the block determinant identity gives $\tau(G_{2k-1})/\tau(G)=\det(I-W^{\mathsf T}A^{-1}W)$. Polarization in the $A^{-1}$ inner product gives its Gram entries
$$
Y_{ij}=\tfrac12\bigl(R_G(0,i)+R_G(0,j)-R_G(i,j)\bigr),\qquad i,j\in S.
$$
The single surviving edge is forced, so $p_G(0)=2k\det(I-Y)$. This finite identity also holds for $k=1$ on cycles.

The Fourier vectors $n^{-1/2}(e^{2\pi \mathrm i mt/n})_{t=0}^{n-1}$ diagonalize the cycle-power Laplacian. Its eigenvalue at angle $t$ is $\lambda_k(t)=\sum_{j=1}^k(2-2\cos jt)$. The constant mode is the kernel. The squared modulus of the dipole's coefficient in mode $m$ is $(2-2\cos(2\pi md/n))/n$. Solving for the voltage on the orthogonal complement of the constants and pairing with the dipole gives
$$
R_{C_n^k}(0,d)=\frac1n\sum_{m=1}^{n-1}\frac{2-2\cos(2\pi md/n)}{\lambda_k(2\pi m/n)}.
$$
The denominator is positive on $(0,2\pi)$ because of its $j=1$ term. Taylor expansion makes the quotient continuous at both endpoints with value $d^2/\sum_{j=1}^k j^2$. The omitted grid point has weight $1/n$, so the Riemann sums converge to
$$
r_k(d)=\frac1{2\pi}\int_0^{2\pi}\frac{2-2\cos(dt)}{\lambda_k(t)}\,dt.
$$
Continuity of the finite determinant gives the promised formula
$$
\beta_k=2k\det\!\left[\delta_{ij}-\tfrac12\bigl(r_k(i)+r_k(j)-r_k(i-j)\bigr)\right]_{i,j\in S}.
$$
The choice of omitted offset has no effect, since each finite determinant has value $\tau(G-v)/\tau(G)$. Numerical quadrature gives $\beta_2\approx0.260990336999$, $\beta_3\approx0.310909594394$, and $\beta_4\approx0.330257145678$. Blanco and Zeilberger give the exact value $\beta_2=-6+14/\sqrt5$ and an isolating interval for $\beta_4$.

## Local weak limits

Root either family at a uniformly sampled vertex. For each fixed radius the rooted neighbourhood converges in law to that of the $k$th power of the integer line. This places the result in the setting of spanning trees and random weak limits studied by Lyons and by Aldous and Lyons. The finite-volume comparison above directly controls the leaf event and supplies the integral for its limit.

- P. Blanco and D. Zeilberger, *Automated Counting of Spanning Trees for Several Infinite Families of Graphs*, Enumerative Combinatorics and Applications 6:3 (2026), #S2R17. [Journal](https://doi.org/10.54550/ECA2026V6S3R17) · [arXiv v3](https://arxiv.org/abs/2507.03841v3)
- R. Lyons, *Asymptotic enumeration of spanning trees*, Combinatorics, Probability and Computing 14 (2005), 491–522. [DOI](https://doi.org/10.1017/S096354830500684X)
- D. Aldous and R. Lyons, *Processes on unimodular random networks*, Electronic Journal of Probability 12 (2007), 1454–1508. [DOI](https://doi.org/10.1214/EJP.v12-463)
