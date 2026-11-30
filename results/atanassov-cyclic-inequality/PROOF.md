# Proof of the three relaxations

Write $a_{n+1}=a_1$, $P=\prod_{i=1}^n a_i$, $t_i=1/[a_i(1+a_{i+1})]$ and $S=\sum_{i=1}^n t_i$. All entries are positive real numbers. Adding $t_n$ to both sides of Atanassov’s (1) and multiplying by $1+P$ gives the equivalent inequality $(1+P)S\ge n$. His open problem on p. 644 asks whether the conditions in each of Theorems 1–3 can be improved or relaxed. [Source paper](https://doi.org/10.7546/nntdm.2025.31.3.639-645)

## 1. Entries at least one

Suppose $n\ge3$ and every $a_i\ge1$. For each cyclic index $i$, the three indices $i,i+1,i+2$ are distinct. Thus $P\ge a_i a_{i+1}a_{i+2}$, and $(a_i a_{i+1}-1)(a_{i+2}-1)\ge0$ gives

$$a_i a_{i+1}+a_{i+2}\le1+P.$$

Summing and cyclically reindexing $\sum_i a_{i+2}$ gives $\sum_i a_i(1+a_{i+1})\le n(1+P)$. By Cauchy–Schwarz, $n^2\le S\sum_i a_i(1+a_{i+1})\le n(1+P)S$. Division by $n$ proves the claim. Theorem 1 requires $a_1\ge\cdots\ge a_n\ge1$. The tuple $(1,3,2,4)$ satisfies the new hypotheses and violates $a_1\ge a_2$.

## 2. Small entries and the exact two-variable domain

For $n\ge3$, assume every $a_i\le1$ and $\sum_i1/a_i\ge2n$. Since $1+a_{i+1}\le2$, one has $S\ge\frac12\sum_i1/a_i\ge n$. Multiplication by $1+P$ preserves this bound. Theorem 2 assumes $1\ge a_1\ge\cdots\ge a_n>0$ and $a_i\le1/i$. The caps give $\sum_i1/a_i\ge n(n+1)/2\ge2n$ for $n\ge3$. The tuple $(1/2,1/2,1/2,1/2)$ has reciprocal sum $8$ and exceeds the third and fourth caps.

For $n=2$, clearing denominators gives the following factorization for positive $a,b$ (equivalently the identity on p. 640 of the source):

$$(1+ab)\left(\frac1{a(1+b)}+\frac1{b(1+a)}\right)-2
=\frac{(1-ab)(a+b)}{ab(1+a)(1+b)}.$$

The factor multiplying $1-ab$ is positive, so the inequality holds exactly when $ab\le1$, with equality exactly when $ab=1$. In particular this covers every two-entry input of Theorem 2, since both entries are at most one.

## 3. Mixed entries

Assume $5\le k<n\le2k-2$, $a_i\le1/i$ for $1\le i\le k$, and $a_i\ge1$ for $k<i\le n$. For $1\le i<k$,

$$t_i\ge b_i=\frac{i(i+1)}{i+2}.$$

Write $B_m=\sum_{i=1}^m b_i$. Directly $B_4=2/3+3/2+12/5+10/3=79/10$ and $B_5=B_4+30/7>10$. For $i\ge6$, $b_i>2$ because $i^2-i-4>0$. Induction gives $B_{k-1}\ge2k-2$ for $k\ge6$. Hence $S\ge n$ and $(1+P)S\ge n$.

For $k=5$, we have $6\le n\le8$. If $S\ge8$, the result follows. Suppose $S<8$. Positivity and $B_4=79/10$ give $t_5<1/10$. Thus $a_5(1+a_6)>10$, so $a_5a_6>9$ because $a_5\le1$. For $1\le i\le4$, subtract the other three lower bounds from $S<8$. This gives $t_i<b_i+1/10\le i$, since $i-b_i=i/(i+2)\ge1/3$. As $1+a_{i+1}\le2$, we get $1/(2a_i)\le t_i<i$, hence $a_i>1/(2i)$. The product of the first four entries exceeds $1/384$. Every factor after $a_6$ is at least one, so $P>9/384$, including when $n=6$. Therefore

$$(1+P)S>\left(1+\frac{9}{384}\right)\frac{79}{10}
=\frac{10349}{1280}>8\ge n.$$

Atanassov’s Theorem 3 assumes $n\ge8$, $(n+2)/2\le k\le n-3$, $0<a_k\le\cdots\le a_1\le1\le a_n\le\cdots\le a_{k+1}$, the first $k$ caps, and $(\prod_{i=1}^{k-1}a_i)(\prod_{i=k+1}^{n-1}a_i)\ge1$. Its dimension bounds imply $2k\ge n+2\ge10$, $k<n$ and $n\le2k-2$. Its order bounds give positivity and $a_i\ge1$ in the tail. Thus all original inputs satisfy the relaxed conditions. At $(n,k)=(8,5)$ the tuple $(1,1/2,1/3,1/4,1/5,1,1,1)$ obeys both original orderings and all caps. Omitting $a_5$ and $a_8$ gives product $1/24<1$, proving strict inclusion.
