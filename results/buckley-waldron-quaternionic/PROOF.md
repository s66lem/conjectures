# A maximal reducible subgroup with a real projective line of fixed lines

Buckley and Waldron’s Conjecture 1 in Section 6 asserts that the maximal reducible subgroups of a quaternionic reflection group, or of a finite irreducible quaternionic matrix group, fix finitely many lines. We use their convention (5.28). Columns in $\mathbb H^2$ carry right scalar multiplication, and an invertible matrix $g$ fixes $v\mathbb H$ precisely when $gv=v\alpha$ for some $\alpha\in\mathbb H$, with $v\ne0$. [Published article](https://doi.org/10.13001/ela.2026.9905) · [Preprint](https://arxiv.org/abs/2509.01859)

## The three reflections

Write $D(q)=qI_2$, $S=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, and $A(q)=D(q)S$. Take $q=i,j,k$. These three $A(q)$ occur among the MUB reflections in (2.4). Each has diagonal zero, so differs from $I_2$. Since $\bar q=-q$ and $q^2=-1$, we have $A(q)^*=A(q)$ and $A(q)^2=I_2$. Each is unitary of order two.

The matrix fixes $(q,1)^t$ and its entire right line pointwise. For $v=(x,y)^t$ put $a=x-qy$. Then

$$
(I_2-A(q))v=(x-qy,y+qx)^t=(1,q)^t a.
$$

Every $a$ occurs by taking $v=(a,0)^t$. Thus the image has right dimension one. The fixed hyperplane is exactly $(q,1)^t\mathbb H$, since $x-qy=0$ forces $x=qy$.

## The group and its index-two subgroup

Let $Q_8=\{\pm1,\pm i,\pm j,\pm k\}$ and $G=\langle A(i),A(j),A(k)\rangle$. The real entries of $S$ commute with all quaternions, and $S^2=D(-1)$. Hence $A(a)A(b)=D(-ab)$. In particular $A(k)A(j)=D(i)$, $A(i)A(k)=D(j)$, and $A(j)A(i)=D(k)$. Squaring $D(i)$ gives $D(-1)$, and $D(i)^{-1}A(i)=S$. Consequently

$$
K=D(Q_8),\qquad G=D(Q_8)\,\sqcup\, D(Q_8)S.
$$

Indeed the displayed union contains the generators and is closed under multiplication and inversion. Its two parts are disjoint by their diagonal entries, and in each part the coefficient is recoverable from the first row. Thus $|K|=8$ and $|G|=16$. All elements are unitary as products of unitary generators.

## Fixed lines and irreducibility

One line is vertical, $e_2\mathbb H$. Every other line has a unique generator of the form $(1,c)^t$, obtained by multiplying on the right by the inverse of the first coordinate. The vertical line is $K$-invariant. For $q\in Q_8$, the equation

$$
D(q)(1,c)^t=(q,qc)^t=(1,c)^t\alpha
$$

forces $\alpha=q$, and then requires $qc=cq$. Writing $c=a+bi+dj+ek$, commutation with $i$ forces $d=e=0$, and commutation with $j$ also forces $b=0$. Conversely every real $c$ commutes with every quaternion. The fixed lines of $K$ are therefore exactly

$$
\{e_2\mathbb H\}\ \cup\ \{(1,r)^t\mathbb H:r\in\mathbb R\}.
$$

In particular they form a copy of $\mathbb R\mathbb P^1$. Equality of two normalized lines forces equality of their slopes by the first coordinate. The matrix $S$ interchanges the coordinate lines. For a finite real slope $r$ it sends $(1,r)^t$ to $(r,-1)^t$. If this were in the original line, the first coordinate would force the right multiplier to equal $r$ and the second would give $r^2=-1$. Thus $G$ has no invariant right line. Every proper nonzero right subspace of $\mathbb H^2$ has dimension one, so $G$ is irreducible.

The subgroup $K$ is reducible and has index two, hence its only strict overgroup inside $G$ is $G$. This makes $K$ maximal reducible. Its infinitely many fixed lines disprove both forms of Conjecture 1.

## The family

Let $T\le\mathbb H^\times$ be finite and contain $i,j$. Then $-1=i^2\in T$ and the common centralizer of $T$ in $\mathbb H$ is $\mathbb R$. Put $K_T=D(T)$ and $G_T=D(T)\sqcup D(T)S$. The same product and inverse rules give a group of order $2|T|$. The calculation with $(1,c)^t$ gives precisely the same fixed lines for $K_T$, and $S$ fixes none of them. Thus $G_T$ is irreducible and $K_T$ is maximal reducible. This gives groups of unbounded order. For instance, $T_n=\langle\cos(\pi/(2n))+i\sin(\pi/(2n)),j\rangle$ has order $8n$ for $n\ge1$. Its cyclic subgroup of order $4n$ contains $i$ as the $n$th power of its generator, and conjugation by $j$ acts by inversion.

The scalar notation $D(q)$ denotes left multiplication in each coordinate. Such matrices need not be central since $D(i)D(j)=D(k)$ while $D(j)D(i)=D(-k)$. The group $G$ is imprimitive. Its two coordinate lines give a direct-sum decomposition preserved as an unordered pair, and $S$ interchanges the summands.
