# Ascending Ramsey indexes of 2-galaxies: proof

## Setting

For a red-blue edge colouring $c$ of a graph $G$, a *Ramsey chain* of length $\ell$ is a sequence $G_1,\dots,G_\ell$ of pairwise edge-disjoint monochromatic subgraphs with $|E(G_i)|=i$ and $G_i$ isomorphic to a subgraph of $G_{i+1}$. $AR_c(G)$ is the maximum length of a Ramsey chain, and $AR(G)=\min_c AR_c(G)$. $S_t=K_{1,t}$, and a 2-galaxy is $S_x+S_y$ with $1\le x\le y$. Write $T_k=k(k+1)/2$ and $m=x+y$.

**Theorem.** Let $1\le x\le y$, $m=x+y$, $T_k\le m<T_{k+1}$ and $k\ge4$. Then $AR(S_x+S_y)=k-1$ if $m=T_k$ and $x\le k-2$, and $AR(S_x+S_y)=k$ otherwise.

This resolves JCMCC 129 (2026) Conjecture 4.1 and EJM 10 (2025) Conjectures 4.1 and 4.2. Section 6 answers EJM Question 4.1 for $k\ge8$ and $m\in\{T_k,T_k+1\}$.

## 1. Capacity model

Let $u,v$ be the centres and let $a,b,c,d$ be the numbers of red and blue edges at $u$ and of red and blue edges at $v$, so $a+b=x$ and $c+d=y$. Every $(a,c)$ with $a\le x$, $c\le y$ occurs for some colouring.

Two edges of one star meet, so a monochromatic subgraph without isolated vertices is $S_p$ (at $u$) $+\,S_q$ (at $v$) in one colour. It uses $p$ edges of that colour at $u$ and $q$ at $v$. Let $p,q,r,s\ge 0$. Then $S_p+S_q$ embeds in $S_r+S_s$ if and only if $\max(p,q)\le\max(r,s)$ and $\min(p,q)\le\min(r,s)$. The forward direction holds because an injective homomorphism sends a vertex with $t$ neighbours to a vertex with at least $t$ neighbours, and the two centres to different components. For the converse, map centres to centres and leaves injectively to leaves. Leaves of one star are interchangeable. Hence:

**Lemma 1 (bridge).** $AR_c\ge\ell$ if and only if there are levels $(\mathrm{col}_i,p_i,q_i)$, $1\le i\le\ell$, with $p_i+q_i=i$, sorted containment between consecutive levels, and load at most capacity on each of the four classes (red-$u$, blue-$u$, red-$v$, blue-$v$).

Colour swap $(a,b,c,d)\mapsto(b,a,d,c)$ and centre swap $(a,b,c,d)\mapsto(c,d,a,b)$ preserve the model and act transitively on the four classes. A chain of length $\ell$ has total load $T_\ell$, so $T_\ell\le m$. In particular $AR\le k$ when $m<T_{k+1}$.

## 2. Upper bound $k-1$

Let $m=T_k$ and $1\le x\le k-2$. Colour exactly one edge red at each centre, so $(a,b,c,d)=(1,x-1,1,y-1)$. In a chain of length $k$ every edge is used, since the total load is $T_k=m$. A red level has at most one edge at each centre, so the red levels are exactly $G_2=$ red $S_1+S_1$. Every later level contains $S_1+S_1$, so it has at least one edge at each centre and is blue. The blue load at $u$ is then at least $k-2>x-1=b$, a contradiction. Hence $AR\le k-1$.

## 3. Packing lemmas

A *star chain* puts each $S_i$ in one class. It exists if and only if $\{1,\dots,k\}$ packs into bins of capacities $a,b,c,d$.

**Lemma P.** Let $k\ge8$ and $a+b+c+d=T_k+1$. If no three of $a,b,c,d$ are at most $4$, then $\{1,\dots,k\}$ packs.

**Lemma P0.** Let $k\ge8$ and $a+b+c+d=T_k$. If no three of $a,b,c,d$ are at most $4$, no two equal $1$, and no two equal $2$, then $\{1,\dots,k\}$ packs.

*Proof.* For $k=8,9,10$ this is an exhaustive check over sorted tuples. Packing is invariant under all permutations of the bins. For $k\ge11$, sort the tuple. The largest capacity is at least $(T_k+1)/4\ge k+5$, so place $k$ in it. The remaining tuple has sum $T_{k-1}+1$ (respectively $T_{k-1}$). Its last entry is still at least $5$, so it is again non-exceptional, and induction applies. $\square$

**Gap lemmas.** Let $\Sigma(L)$ be the set of subset sums of $L$. Then $\Sigma\{1..n\}=[0,T_n]$. For $n\ge4$, $\Sigma\{2..n\}=[0,S]\setminus\{1,S-1\}$ with $S=T_n-1$. For $n\ge6$, $\Sigma\{3..n\}=[0,S]\setminus\{1,2,S-1,S-2\}$ with $S=T_n-3$. Each follows by induction from $\Sigma(L\cup\{n+1\})=\Sigma(L)\cup(n+1+\Sigma(L))$, with the bases checked directly.

## 4. Case $m\ge T_k+1$

By monotonicity under subgraphs, it suffices to treat an arbitrary 4-tuple with sum $T_k+1$. For $k=4,\dots,7$ (and $k=3$, used in Section 5) a chain exists for every such tuple; this is checked exhaustively up to the symmetries. Let $k\ge8$. If no three capacities are at most $4$, Lemma P gives a star chain. Otherwise, by symmetry, $a,b,c\le4$ and $d$ is large. Use the following levels.

- Levels $1,\dots,4$ are stars that put total load $A\le a$ on red-$u$ and $C\le c$ on red-$v$, with $A+C\ge a+c-1$ and the rest on blue-$v$. A short finite check shows such stars exist for every $a,c\le4$.
- Levels $5,\dots,k-b$ are blue stars at $v$.
- Levels $k-b+1,\dots,k$ are blue $S_1$ (at $u$) $+\,S_{i-1}$ (at $v$).

The shapes increase, the blue-$u$ load is $b$, and the blue-$v$ load is $T_k-A-b-C\le d$.

## 5. Case $m=T_k$

**$x\ge k-1$.** For $k=4,\dots,7$ this is an exhaustive check. Let $k\ge8$. If some two capacities equal $t\in\{1,2\}$, they lie at different centres, since $2t<k-1$. By symmetry $a=t$, and the other one is $c$ (case S) or $d$ (case D).

- **S, $t=1$.** Use $G_1=$ blue $S_1$ at $u$ or $v$, $G_2=$ red $S_1+S_1$, and blue $S_{i-1}+S_1$ for $i\ge3$, oriented by a subset sum of $\{1,\dots,k-2\}$ chosen so that the blue-$u$ load equals $b$.
- **S, $t=2$.** Use $G_1=$ red $S_1(u)$, $G_2=$ blue with $u$-load $g\in\{0,1,2\}$, $G_3=$ red $S_1(u)+S_2(v)$, and blue $S_{i-1}+S_1$ for $i\ge4$. The orientations use the gap lemma for $\{2,\dots,k-2\}$, and $g$ is chosen to avoid its two gaps.
- **D, $t=1$.** Use $G_1=$ red $S_1(u)$. Stars $2,\dots,k-1$ go to blue-$u$ (a subset with sum $b-k+1$) or to red-$v$. Then $G_k=$ blue $S_{k-1}(u)+S_1(v)$. The mirror option exchanges the roles of $x$ and $y$. By the gap lemma the first option fails only for $b\in\{k-2,k\}$, and the mirror only for $c\in\{k-2,k\}$. Both cannot fail, since $b+c=T_k-2>2k$.
- **D, $t=2$.** Use $G_1=$ red $S_1(u)$ and $G_2=$ blue $S_2(v)$. Stars $3,\dots,k-1$ go to blue-$u$ (a subset with sum $b$) or to red-$v$. Then $G_k=$ red $S_1(u)+S_{k-1}(v)$. The first option fails only if $c\le k+1$, and the mirror only if $b\le k+1$. Both cannot fail, since $b+c=T_k-4>2k+2$.

If no such pair exists and three capacities are at most $4$, then two of them lie at one centre. For $k\ge10$ that centre then has at most $8<k-1$ edges, which is impossible. For $k=8,9$ these tuples are checked exhaustively. In the remaining case Lemma P0 gives a star chain.

**$x\le k-2$.** For $k\ge5$, $m=T_k\ge T_{k-1}+1$, so Section 4 at $k-1$ gives $AR\ge k-1$. For $k=4$, Section 4 at $k=3$ applies ($10\ge T_3+1$). With Section 2, $AR=k-1$. $\square$

## 6. Star chains (EJM Question 4.1)

Let $k\ge8$. Call the three smallest capacities the *small triple*.

**Theorem.** Let $m=T_k+1$. A star chain of length $k$ exists if and only if the small triple is not in $E_1=\{(1,1,1),(1,2,2),(2,2,2),(2,3,3),(3,3,3),(4,4,4)\}$.

**Theorem.** Let $m=T_k$. A star chain of length $k$ exists if and only if no two capacities equal $1$, no two equal $2$, and the small triple is not in $L_0=\{(1,3,3),(1,4,4),(2,3,3),(3,3,3),(3,4,4),(4,4,4)\}$.

*Proof.* If three capacities are at most $4$, every item $i\ge5$ must go to the fourth bin. The question therefore reduces to packing $\{1,2,3,4\}$ with a fixed fourth capacity, which is a finite check. At slack $0$ every bin is filled exactly. A bin of capacity $1$ needs item $1$, and a bin of capacity $2$ needs item $2$, so there are no twins. If at most two capacities are at most $4$, Lemmas P and P0 apply. $\square$

## Lean theorem map

File: [`ChatterjeeZhangGalaxyRamseyIndex.lean`](../../lean/Conjectures/ChatterjeeZhangGalaxyRamseyIndex.lean).

| Statement | Lean name |
|---|---|
| Main theorem | `chatterjee_zhang_twoGalaxy_ramsey_index` |
| JCMCC Conj. 4.1, EJM Conj. 4.1, 4.2 | `jcmcc_conjecture_4_1`, `ejm_conjecture_4_1`, `ejm_conjecture_4_2` |
| Star-chain characterization (Section 6) | `ejm_question_4_1_packing` |
| Lemma 1 (bridge) | `hasRamseyChain_twoGalaxy_iff`, `capacityChain_iff_mchain`, `capacities_surj` |
| Star-chain bridge | `hasStarRamseyChain_twoGalaxy_iff` |
| Upper bounds | `ascendingRamseyIndex_le_k`, `ascendingRamseyIndex_le_k_sub_one`, `prop32` |
| Lemmas P, P0 | `lemmaP`, `lemmaP0` |
| Gap lemmas | `SS_one`, `SS_two`, `SS_three` |
| Section 4 | `beta_chain`, `model_slack1`, `model_slack1_ge` |
| Section 5 | `caseS1`, `caseS2`, `caseD1`, `caseD2`, `model_slack0`, `model_lower` |
| Section 6 | `starP_iff_slack1`, `starP_iff_slack0` |
