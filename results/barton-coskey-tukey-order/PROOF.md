# Proof: finite relations with $\delta(A)=\delta(A^\perp)=n$ below order $n!$

Source: R. Barton, S. Coskey, P. Ellis, *Tukey morphisms between finite relations*,
Art Discrete Appl. Math. **9** (2026) #P3.08,
doi:[10.26493/2590-9770.1621.bf9](https://doi.org/10.26493/2590-9770.1621.bf9)
([arXiv:2302.02772](https://arxiv.org/abs/2302.02772)).

## Definitions (Sections 1, 5 and 6 of the paper)

- A binary relation is $A=(A^-,A^+,A)$ with $A\subseteq A^-\times A^+$.
- **Definition 1.1.** $Y\subseteq A^+$ is *dominating* if every $a\in A^-$ has some $y\in Y$
  with $a\,A\,y$. The dominating number $\delta(A)$ is the least size of a dominating family, and
  $\delta(A)=\infty$ if there is none.
- $A^\perp=(A^+,A^-,\neg\check A)$, where $y\,\neg\check A\,x$ iff not $x\,A\,y$.
- The *order* of $A$ is $\max(|A^-|,|A^+|)$ (Section 5).
- **Theorem 6.1.** For $n\ge2$ there is $C_n$ with $|C_n^\pm|=n!$ and
  $\delta(C_n)=\delta(C_n^\perp)=n$. Here $C_2$ is the 2-ladder (identity on two points) and
  $C_{n+1}$ is the block matrix of Figure 8 built from $C_n$.

**Question 6.2.** Is there a relation of order less than $n!$ with $\delta(A)=\delta(A^\perp)=n$?

**Question 6.3.** If $A$ has order at most $n!$, $\delta(A)=\delta(A^\perp)=n$ and
$A\cong A^\perp$, is $A\cong C_n$?

## Matrix form

Write $M[x][y]=1$ iff $x\,A\,y$ (rows $A^-$, columns $A^+$). Then

- $\delta(A)\ge n$ iff every $n-1$ columns have a common $0$-row;
- $\delta(A^\perp)\ge n$ iff every $n-1$ rows have a common $1$-column.

(A family of rows is $A^\perp$-dominating iff every column has a $0$ in one of them.)

## Theorem

1. For $1\le n\le 3$, every relation with $\delta(A)=\delta(A^\perp)=n$ has order at least $n!$.
2. For every $n\ge4$ there is a relation of order $19\cdot n!/24$ with
   $\delta(A)=\delta(A^\perp)=n$.
3. For every $n\ge4$ there is a relation $A\cong A^\perp$ of order $20\cdot n!/24$ with
   $\delta(A)=\delta(A^\perp)=n$. It is not isomorphic to $C_n$, which has order $n!$.

So Question 6.2 has answer *no* for $n\le3$ and *yes* for every $n\ge4$, and Question 6.3 has
answer *no* for every $n\ge4$.

## (a) $n\le3$

*$n=1$, $n=2$.* A dominating family of size $n$ lies in $A^+$, so $|A^+|\ge n=n!$.

*$n=3$.* Suppose $|A^-|,|A^+|\le5$ and $\delta(A)=\delta(A^\perp)=3$. Let $R_x\subseteq A^+$ be the
set of columns where row $x$ has a $1$.

- Since $\delta(A^\perp)\ge3$, any two rows $x,x'$ (possibly equal) share a $1$-column.
- If $|R_x|\le2$, then $\delta(A)\ge3$ gives a row $x'$ that is $0$ on $R_x$, which contradicts the
  previous point. So $|R_x|\ge3$ for every $x$.
- For each 2-set $Y\subseteq A^+$, $\delta(A)\ge3$ gives a row $r(Y)$ that is $0$ on $Y$. Then
  $R_{r(Y)}\subseteq A^+\setminus Y$, which has at most $3$ elements, so
  $R_{r(Y)}=A^+\setminus Y$ and $|A^+|=5$.
- $Y\mapsto r(Y)$ is injective, because $Y$ is the complement of $R_{r(Y)}$. Hence
  $|A^-|\ge\binom52=10>5$, a contradiction.

## (b) The Paley relation $P_{19}$

Let $Q=\{1,4,5,6,7,9,11,16,17\}$, the nonzero squares mod $19$, and let $x\,P_{19}\,y$ iff
$y-x\in Q$ on $\mathbb Z_{19}$. Since $19\equiv3\pmod 4$, $-1\notin Q$, so $q\in Q$ implies
$-q\notin Q$.

**S3 property.** For all $a,b,c\in\mathbb Z_{19}$ there is $w$ with $w-a,w-b,w-c\in Q$.

*Proof.* If $a=b$, replace $b$ by $a+1$ (since $1\in Q$). Otherwise $b-a\in Q$ or $a-b\in Q$;
swap $a$ and $b$ if needed so that $d=b-a\in Q$. Put $c'=(c-a)d^{-1}$. A direct check gives $w'$
with $w',w'-1,w'-c'\in Q$ for each $c'\in\mathbb Z_{19}$:

| $c'$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $w'$ | 5 | 5 | 6 | 7 | 5 | 6 | 7 | 5 | 5 | 6 | 7 | 17 | 17 | 5 | 6 | 5 | 6 | 5 | 5 |

Then $w=a+dw'$ satisfies $w-a=dw'$, $w-b=d(w'-1)$ and $w-c=d(w'-c')$. All three lie in $Q$
because $Q$ is closed under multiplication. $\square$

*$\delta(P_{19}^\perp)\ge4$.* For rows $x_1,x_2,x_3$, S3 gives $w$ with $w-x_i\in Q$, so column $w$
is a common $1$-column.

*$\delta(P_{19})\ge4$.* For columns $y_1,y_2,y_3$, S3 gives $w$ with $w-y_j\in Q$. Then
$y_j-w\notin Q$, so row $w$ is $0$ on all three columns.

*Upper bounds.* The columns $\{0,1,2,4\}$ dominate, and the rows $\{0,1,2,4\}$ dual-dominate
(direct check). So $\delta(P_{19})=\delta(P_{19}^\perp)=4$ and $P_{19}$ has order $19<24$.

## (c) The block lift

**Lemma.** Let $M$ be a relation with $\delta(M)=\delta(M^\perp)=n\ge1$ and let $p=n+1$. Let $B$
have rows $(b,x)$ and columns $(c,y)$ with $b,c\in\mathbb Z_p$, and
$$B[(b,x)][(c,y)]=\begin{cases}1 & c=b,\\ 0 & c=b+1,\\ M[x][y] & \text{otherwise.}\end{cases}$$
Then $\delta(B)=\delta(B^\perp)=n+1$ and $B$ has order $p\cdot\mathrm{ord}(M)$. If
$M\cong M^\perp$, then $B\cong B^\perp$. This is Figure 8 of the paper, so $C_{n+1}=B(C_n)$.

*Cyclic step.* If $S\subseteq\mathbb Z_p$ is nonempty and $|S|<p$, some $c\in S$ has
$c-1\notin S$. Otherwise $S$ is closed under $c\mapsto c-1$ and is all of $\mathbb Z_p$.

*$\delta(B^\perp)\ge n+1$.* Take at most $n$ rows $(b_i,x_i)$ and let $S=\{b_i\}$. (No rows:
any column works, since $\delta(M^\perp)\ge1$ makes $M$ have a column.) Choose $c\in S$ with
$c-1\notin S$. Rows with $b_i=c$ are $1$ on all of block column $c$. Rows with $b_i\ne c$ also
have $b_i\ne c-1$, so they meet block column $c$ in a copy of $M$. At most $n-1$ rows remain,
because at least one has $b_i=c$, so they share a $1$-column $y$ of $M$. Then $(c,y)$ is a common
$1$-column.

*$\delta(B)\ge n+1$.* Take at most $n$ columns $(c_j,y_j)$ and let $T=\{c_j\}$. Choose $c\in T$ with
$c-1\notin T$ and set $b=c-1$. Row $(b,x)$ is $0$ on block column $c=b+1$. It meets no $J$ block,
since $b\notin T$. On the other at most $n-1$ chosen columns it agrees with row $x$ of $M$. Pick
$x$ with $M[x][y_j]=0$ on those columns.

*Upper bounds.* For any column $y_0$ of $M$, the $p$ columns $(c,y_0)$ dominate, because row
$(b,x)$ is $1$ at $(b,y_0)$. For any row $x_0$, the $p$ rows $(b,x_0)$ dual-dominate, because
column $(c,y)$ is $0$ at row $(c-1,x_0)$; here $c-1\ne c$ since $p\ge2$.

*Self-duality.* Let $\varphi:M^-\to M^+$ and $\psi:M^+\to M^-$ satisfy
$M[x][y]=1-M[\psi y][\varphi x]$. Then $(b,x)\mapsto(b,\varphi x)$ and
$(c,y)\mapsto(c-1,\psi y)$ give $B[(b,x)][(c,y)]=1-B[(c-1,\psi y)][(b,\varphi x)]$. Check the
cases $c=b$, $c=b+1$ and otherwise. $\square$

Iterating from $P_{19}$ gives orders $19\cdot5\cdot6\cdots n=19\cdot n!/24<n!$ for $n\ge4$.

## (d) Question 6.3: the self-dual circulant $Q_{20}$

Let $D=\{1,2,5,9,10,12,13,14,15,19\}\subseteq\mathbb Z_{20}$ and $x\,Q_{20}\,y$ iff $y-x\in D$.
Then $\mathbb Z_{20}\setminus D=3D+1$.

- *Self-duality.* $x\mapsto-7x$ on $A^-$ and $y\mapsto-7y+7$ on $A^+$ satisfy
  $y-x\in D\iff -7x-(-7y+7)\notin D$, so they give $Q_{20}\cong Q_{20}^\perp$.
- *$\delta(Q_{20})\ge4$.* Every $b,c$ have some $w$ with $-w,\ b-w,\ c-w\notin D$ (direct check).
  Translating by $a$ gives a common $0$-row for any three columns $a,b,c$.
- *$\delta(Q_{20})\le4$.* The columns $\{0,1,2,3\}$ dominate.
- $\delta(Q_{20}^\perp)=\delta(Q_{20})=4$ by self-duality.

Iterating the lemma from $Q_{20}$ gives self-dual relations of order $20\cdot n!/24<n!$ with
$\delta=\delta^\perp=n$ for every $n\ge4$. An isomorphism preserves the order, so none of them is
isomorphic to $C_n$.

## Remarks

- S3 is Schütte's property for the quadratic-residue tournament on $19$ vertices. Szekeres and
  Szekeres (1965) and Graham and Spencer (1971) showed that $19$ is the least order of a tournament
  with this property. The proof above does not use those results.
- A Paley tournament on $p\equiv3\pmod4$ vertices has property $S_{n-2}$ once
  $p>(n-2)^2 4^{n-2}$ (Graham–Spencer). As in (b), its relation has $\delta,\delta^\perp\ge n-1$.
  The lemma only uses these lower bounds, so one block lift gives $\delta=\delta^\perp=n$ with
  order $O(n^3 4^n)$, much smaller than $n!$. The exact minimum
  order for $n=4$ is between $11$ and $19$; the paper lists finding it as Question 6.5.
