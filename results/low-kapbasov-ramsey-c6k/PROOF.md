# Proof that $R(C_6^k)=2k+5$ for every $k\ge 6$

$C_6^k$ is a 6-cycle with $k$ pendant edges at one cycle vertex. A red $C_6^k$ *at $v$* is a red cycle $v\,a\,x\,y\,z\,b\,v$ on six distinct vertices together with $k$ further red neighbours of $v$ off the cycle. $R(G)$ is the least $N$ such that every red/blue colouring of $K_N$ contains a monochromatic $G$. The [Lean file](../../lean/Conjectures/LowKapbasovRamseyC6k.lean) follows this proof step by step; theorem names are given in brackets.

## 1. Lower bound [`not_ramsey_2k_add_4`]

Colour $K_{2k+4}$ with red $2K_{k+2}$ and blue $K_{k+2,k+2}$. A red $C_6^k$ is connected and has $k+6>k+2$ vertices, so it does not fit in a red component. In a blue $C_6^k$ at $v$, the vertices $a$, $b$, $y$ and the $k$ pendants lie at odd distance from $v$ along the copy, so they lie in the part not containing $v$. These are $k+3>k+2$ distinct vertices. Hence $R(C_6^k)\ge 2k+5$ for every $k$.

## 2. Two small lemmas

**Lemma A** ($R(P_5,P_5)\le 6$) [`ramsey_P5_P5`, `ramsey_P5_P5_finset`]. Every 2-colouring of a vertex set $S$ with $|S|\ge 6$ contains a monochromatic path on five vertices of $S$.

*Proof.* A vertex of $S$ has at least three neighbours of one colour in $S$, so $S$ contains a monochromatic triangle, say a red triangle $abc$. Suppose first that some $d\in S\setminus\{a,b,c\}$ is red to a triangle vertex, say $da$. Choose distinct $e,f\in S\setminus\{a,b,c,d\}$. If one of $ce$, $cf$, $be$, $bf$, $de$, $df$ is red, one of the red paths $d\,a\,b\,c\,e$, $d\,a\,b\,c\,f$, $d\,a\,c\,b\,e$, $d\,a\,c\,b\,f$, $e\,d\,a\,b\,c$, $f\,d\,a\,b\,c$ exists. Otherwise $d\,e\,b\,f\,c$ is a blue path. If no vertex outside the triangle is red to it, take three such vertices $d,e,f$; then $d\,a\,e\,b\,f$ is a blue path. $\square$

**Lemma B** [`ham_path_K5_minus_matching`]. Let $|S|=5$ and suppose every vertex of $S$ is non-adjacent to at most one other vertex of $S$. Then for every $u\in S$ there is a path $u\,w_1\,w_2\,w_3\,w_4$ through all of $S$.

*Proof.* Pick a neighbour $w$ of $u$ and let $p,q,r$ be the remaining vertices. If $pqr$ is a triangle, $w$ is adjacent to $p$ or $q$, giving $u\,w\,p\,q\,r$ or $u\,w\,q\,p\,r$. If, say, $p\not\sim q$, then $p\sim r$, $q\sim r$ and $p\sim w$, giving $u\,w\,p\,r\,q$. The cases $q\not\sim r$ and $p\not\sim r$ are symmetric. $\square$

## 3. Setup

Fix a 2-colouring of $K_{2k+5}$ with $k\ge 6$. Each vertex has $2k+4$ edges. Choose $v$ and a colour, say red after swapping colours, so that the red degree of $v$ is the largest monochromatic degree in the colouring. Let $A=N_{\mathrm{red}}(v)$ and $B=N_{\mathrm{blue}}(v)$. Then $|A|=k+2+e$ with $e\ge 0$ and $|B|=k+2-e$. Assume there is no red $C_6^k$. For $w\in B$ let $R(w)$ be the set of red neighbours of $w$ in $A$ and $N_b(w)=A\setminus R(w)$, so $|R(w)|+|N_b(w)|=|A|$.

**Lemma P** [`lemma_P`]. Suppose $a\,x\,y\,z\,b$ is a red path with $a\ne b$ in $A$, $v\notin\{x,y,z\}$, and $|\{x,y,z\}\cap A|\le e$. Then there is a red $C_6^k$.

*Proof.* The cycle is $v\,a\,x\,y\,z\,b\,v$. The set $A\setminus\{a,b,x,y,z\}$ has at least $(k+2+e)-2-e=k$ elements, and these serve as pendants. $\square$

Two special cases are used repeatedly:

* **Claim 1** [`path_ABABA`]. If $e\ge 1$, there is no red path $a\,w\,a'\,w'\,a''$ with $a,a',a''\in A$ distinct and $w\ne w'$ in $B$, since only $a'$ is an interior vertex in $A$. Consequently [`disjoint_redA`], if $w\ne w'\in B$ and $|R(w)|,|R(w')|\ge 3$, then $R(w)\cap R(w')=\emptyset$: a common $a'$, an $a\in R(w)\setminus\{a'\}$ and an $a''\in R(w')\setminus\{a',a\}$ would form such a path. Summing over pairwise disjoint sets [`sum_redA_le`], if every $w$ in a set $T\subseteq B$ has $|R(w)|\ge 3$, then $\sum_{w\in T}|R(w)|\le |A|$.
* **Claim 2** [`path_BBB`]. There is no red path $x\,y\,z$ in $B$ with distinct $a\in R(x)$ and $b\in R(z)$, since no interior vertex lies in $A$.

## 4. Case $e=0$ [`reg_side`, `case_e0`]

Here $|A|=|B|=k+2$. By the choice of $v$ every vertex has red degree and blue degree exactly $k+2$. Take $x\in B$. Its red neighbours lie in $A\cup(B\setminus\{x\})$, so $R(x)\ne\emptyset$.

We claim that $|R(x)|\ge k+1$ for every $x\in B$. Otherwise $x$ has two red neighbours $y_1\ne y_2$ in $B$. By Claim 2 applied to $y_1\,x\,y_2$, every element of $R(y_1)$ equals every element of $R(y_2)$, so $R(y_1)=R(y_2)=\{a\}$. Then $y_1$ has $k+1$ red neighbours in $B$, which is all of $B\setminus\{y_1\}$. For $w\in B\setminus\{y_1,y_2\}$, Claim 2 applied to $w\,y_1\,y_2$ gives $R(w)=\{a\}$. Hence $a$ is red to all of $B$ and to $v$, so it has red degree at least $k+3$. This is a contradiction.

If there is also no blue $C_6^k$, the same argument with the colours exchanged shows that every $w\in A$ has at least $k+1$ blue neighbours in $B$. Counting the $(k+2)^2$ edges between $A$ and $B$ gives $2(k+2)(k+1)\le(k+2)^2$, which is false.

## 5. Case $1\le e\le k-2$ [`case_low`, `case_e1_high`, `core`]

Here $|B|=k+2-e\ge 4$.

**(a) Some $u\in B$ has $|R(u)|\le e$** [`case_low`]. Two distinct $w,w'\in B$ with $|R(w)|,|R(w')|\ge k+1\ge 3$ would have disjoint red sets by Claim 1, so $|A|\ge 2k+2$. This contradicts $|A|=k+2+e\le 2k$. So at most one vertex of $B$ has $|R|>k$, and there are distinct $u_1,u_2\in B\setminus\{u\}$ with $|R(u_i)|\le k$. Then $|N_b(u)|\ge k+2$ and $|N_b(u_i)|\ge e+2$, so
$$
|N_b(u)\cap N_b(u_i)|\ge (k+2)+(e+2)-(k+2+e)=2 .
$$
Choose distinct $a_1\in N_b(u)\cap N_b(u_1)$ and $a_3\in N_b(u)\cap N_b(u_2)$. The cycle $u\,a_1\,u_1\,v\,u_2\,a_3\,u$ is blue. The set $N_b(u)\setminus\{a_1,a_3\}$ contains at least $k$ blue neighbours of $u$ off the cycle, so there is a blue $C_6^k$ [`blue_cycle`].

**(b) Every $w\in B$ has $|R(w)|\ge e+1$, and $e\ge 2$.** By Claim 1 the red sets are pairwise disjoint, so $(e+1)|B|\le |A|$. With $|B|+e=k+2$ this gives $e|B|\le 2e$, so $|B|\le 2$. This contradicts $|B|\ge 4$.

**(c) Every $w\in B$ has $|R(w)|\ge 2$, and $e=1$** [`case_e1_high`]. Here $|A|=k+3$ and $|B|=k+1$. If every $|R(w)|\ge 4$, Claim 1 gives $4(k+1)\le k+3$, which is false. So some $u\in B$ has $|R(u)|\le 3$. Choose a 5-set $S\subseteq B$ containing $u$. By Claim 2 no vertex of $S$ has two red neighbours in $S$, so Lemma B applied to the blue graph gives a blue path $u\,w_1\,w_2\,w_3\,w_4$ in $S$. The cycle $u\,w_1\,w_2\,w_3\,w_4\,v\,u$ is blue, and $N_b(u)\subseteq A$ supplies at least $k+3-3=k$ pendants.

## 6. Case $e\ge k-1$ [`exists_low_deg`, `case_e_ge`]

Here $|A|\ge 2k+1$, $|B|\le 3$ and $e\ge 5$. By Lemma P, there is no red path on five vertices of $V\setminus\{v\}$ with both ends in $A$ (an *$A$-$P_5$*): its interior meets $A$ in at most $3\le e$ vertices. For $w\in A$ write $d_A(w)$ and $d_B(w)$ for the numbers of red neighbours of $w$ in $A$ and in $B$. The red degree of $w$ is $1+d_A(w)+d_B(w)$.

**Claim.** Some $w\in A$ has red degree at most $k-1$.

Let $Y=\{w\in A: d_B(w)\ge 2\}$ and $A'=A\setminus Y$.

*Step 1: $|Y|\le 3$.* Suppose $|Y|\ge 4$. Pick $y_1\in Y$ with red neighbours $b\ne b'$ in $B$. Every $y\in Y$ is red to $b$ or $b'$, because $|B\setminus\{b,b'\}|\le 1$. No $p\ne q$ in $Y\setminus\{y_1\}$ have $p$ red to $b$ and $q$ red to $b'$, since then $p\,b\,y_1\,b'\,q$ is an $A$-$P_5$. It follows that all vertices of $Y\setminus\{y_1\}$ are red to the same $\beta\in\{b,b'\}$ and not to the other, $\beta'$. Each of them has a second red neighbour in $B\setminus\{\beta,\beta'\}$, which has at most one element $c$. For three such vertices $p_1,p_2,p_3$, the path $p_1\,\beta\,p_2\,c\,p_3$ is an $A$-$P_5$, a contradiction.

*Step 2.* Suppose every $w\in A$ has red degree at least $k$. Each $w\in A'$ has $d_B(w)\le 1$, so $d_A(w)\ge k-2\ge 4$. If $w\in A'$ had two red neighbours $n_1\ne n_2$ in $A'$, choose $z\in N_A(n_1)\setminus\{w,n_2\}$ and then $x\in N_A(n_2)\setminus\{w,n_1,z\}$. These exist because $k-2\ge 4$ and $k-2-3\ge 1$. Then $x\,n_2\,w\,n_1\,z$ is an $A$-$P_5$. So each $w\in A'$ has at least $k-3\ge 3$ red neighbours in $Y$. With $|Y|\le 3$, every $w\in A'$ is red to all of $Y$, and $|Y|=3$. Since $|A'|\ge 2k-2\ge 3$, take distinct $w_1,w_2,w_3\in A'$ and distinct $y_1,y_2\in Y$. Then $w_1\,y_1\,w_2\,y_2\,w_3$ is an $A$-$P_5$, a contradiction. This proves the claim.

*Finishing.* Let $w\in A$ have red degree $d\le k-1$ and let $W$ be its blue neighbourhood, so $|W|=2k+4-d\ge k+5$. The set $U=W\cap A$ satisfies $|U|\ge |A|-d\ge k+2\ge 6$. By Lemma A, $U$ contains a monochromatic $P_5$. A red one would be an $A$-$P_5$, so there is a blue path $p\,q\,r\,s\,t$ in $U$. The cycle $w\,p\,q\,r\,s\,t\,w$ is blue, and $W\setminus\{p,q,r,s,t\}$ supplies at least $k+5-5=k$ pendants.

## 7. Conclusion and the conjectures

Sections 4–6 cover every $e\ge 0$, so every 2-colouring of $K_{2k+5}$ contains a monochromatic $C_6^k$ when $k\ge 6$ [`ramsey_2k_add_5`]. With Section 1, $R(C_6^k)=2k+5$ for $k\ge 6$ [`ramseyC6k_eq_2k_add_5`].

For even $k$, $R(K_{1,k+3})=2k+6$ [`ramseyStar_eq`]. In $K_{2k+6}$ some colour class at a vertex has at least $k+3$ edges. On $\mathbb{Z}_{2k+5}$, join $i$ and $j$ in red when their cyclic distance is at most $k/2+1$. This colouring has red and blue degrees exactly $k+2$ everywhere [`card_nb_circ_le`, `card_nb_circ_compl_le`].

* **Conjecture 4.1** states that $R(C_6^k)=2k+6$ for even $k\ge 2$. It fails for every even $k\ge 6$ [`conjecture_4_1_false`].
* **Conjecture 4.2** states, for $n=6$ and $k\ge 3$, that $R(C_6^k)=R(K_{1,k+3})$. For even $k\ge 6$ the two sides are $2k+5$ and $2k+6$ [`conjecture_4_2_false`].

## 8. Small $k$ (not formalized)

* $k=2$: the paper proves $R(C_6^2)=10=2k+6$, so Conjecture 4.1 holds there.
* $k=4$: Sections 4 and 5 hold for $k\ge 4$. The case $e\ge 3$ is settled by computer only. The CNF "$K_{13}$, vertex 0 has red degree at least 9, no monochromatic $C_6^4$" has 1,956,300 clauses, and CaDiCaL 1.5.3 reports UNSAT in about 4.6 minutes. This gives $R(C_6^4)=13$ as a computational result. It is not part of the Lean proof.
* $k=5$ and odd $k\ge 3$: the paper's Theorem 3.8 gives $R(C_6^k)=2k+5$.
