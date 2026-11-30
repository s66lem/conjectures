# Proof

Source: G. Spahn, D. Zeilberger, *Variations on the Missionaries and Cannibals Problem*, Discrete Math. Lett. 11 (2023) 84–90, [doi:10.47443/dml.2022.186](https://doi.org/10.47443/dml.2022.186), [arXiv:2210.12269](https://arxiv.org/abs/2210.12269).

## Model

There are $M$ missionaries and $C$ cannibals, and the boat holds at most $B$ people. A group of $a$ missionaries and $b$ cannibals is *safe with margin $d$* if $a=0$, $b=0$ or $a-b\ge d$. Both banks and every boat load must be safe. A boat load has between $1$ and $B$ people.

A state is $(m,c,\beta)$. Here $m,c$ count the people on the starting bank, and $\beta$ records whether the boat is there. A *solution of length $L$* is a walk of length $L$ in the state graph from $(M,C,1)$ to $(0,0,0)$. Its vertices are the legal states, and its edges are single legal crossings. The paper's $a(r,B,d;i)$ is the number of shortest solutions for $M=r+i$, $C=i$.

Write $s=m+c$, $u=m-c$, $T=M+C=2i+r$ and $q=B-1\ge1$.

## General lemmas

**Rigidity.** Let $x$ be a state with $n$ crossings left on a walk to the goal. Then
$$2s(x)\le nq+\varepsilon(x),\qquad \varepsilon(x)=\begin{cases}B+1&\text{boat at the start},\\0&\text{otherwise,}\end{cases}$$
and the boat side is determined by the parity of $n$.

*Proof.* Use induction on $n$. A forward crossing lowers $s$ by at most $B$, and a return raises it by at least $1$. $\square$

When $T=Kq+B$ (call this *$\sigma=0$*), every solution has length at least $2K+1$. A walk of length $2K+1$ is *tight* at every state. Every forward crossing then carries exactly $B$ people and every return carries exactly $1$. At round $j$, meaning $2j+1$ crossings left, the starting bank holds $s_j=jq+B$ people. Both conjectures are $\sigma=0$ cases: $(r,B)=(5,3)$ has $T$ odd and $q=2$, and $B=2$ gives $q=1$.

**Positivity.** If some walk of length $2K+1$ exists, the shortest solutions are exactly the tight walks.

**Locality.** Let two legality tests agree on all states with $2s\le N$. Walk counts with $n$ crossings left then agree whenever $nq+2\le N$. By rigidity, a walk that contributes never leaves the region. For $m<M$ and $c<C$, the instance test is
$$m\le M,\ c\le C,\ \mathrm{safe}(m,c),\ \mathrm{safe}(M-m,C-c),$$
and it equals the *window test* $\mathrm{safe}(m,c)\wedge m+d\le r+c$. The window test does not depend on $i$.

**Confinement (dead end).** Assume $d\le B$. A tight walk from a state with $m=M$ never reaches the goal when, on the far bank, $c_2+d\ge B+1$ (boat at the start) or $c_2+d\ge 2B+1$ (boat across). Here $c_2=C-c$.

*Proof.* The far bank has no missionaries and more than $B-d$ cannibals, so a forward load cannot contain a missionary. A tight forward crossing then adds $B$ cannibals there, and a tight return removes one. So $m=M$ persists. $\square$

**Interior legality.** If $1\le m<M$ and $1\le c<C$, a state is legal iff $d\le u\le r-d$ (the *band*).

**Band step.** Let $y=(c+u,c,1)$ be tight with $c\ge B+1$, $M-m\ge2$ and $C-c\ge2$. Every state within one tight round trip of $y$ is interior, so it is legal iff its $u$-value is in the band. Hence
$$W_i(n+2,\,y)=\sum_{\substack{e\ \text{forward},\ f\ \text{return}\\ u-\Delta e\in\text{band},\ u-\Delta e+\Delta f\in\text{band}}} W_i\big(n,\,(s-q,\;u-\Delta e+\Delta f)\big).$$
Here $\Delta(e_1,e_2)=e_1-e_2$. This defines an $i$-independent operator $T_{r,B,d}$ on functions of $u$. A parity guard ($s+u$ even) keeps the vectors consistent.

**Cut formula.** Swapping the banks, $(m,c,\beta)\mapsto(M-m,C-c,1-\beta)$, is an automorphism of the state graph that exchanges the start and the goal. Since the adjacency matrix $A$ is symmetric,
$$(A^{a+b})_{\mathrm{start},\mathrm{goal}}=\sum_y (A^a)_{\bar y,\mathrm{goal}}\,(A^b)_{y,\mathrm{goal}}.$$

## Transfer theorem

Fix $(r,B,d)$ with $B\ge2$, $d\le B$, $d\le r$, $B\le r+2$, and window parameters $k,j_0$ with
$$r+4\le kq+d,\qquad 2B+2+r\le s_{j_0+1}+d .$$
Let $i$ satisfy $2i+r=(K'+k)q+B$, $j_0\le K'$, $2kq+2\le 2i-2$ and $(2j_0+1)q+2\le 2i-2$. Then
$$a_{\text{tight}}(i)=\sum_{u=d}^{r-d} V(u)\,\big(T^{\,K'-j_0}E\big)(u).$$
The vectors are computed in the window model:
- $V(u)$ counts the $2k$-crossing walks from the bank-swapped state $\big((kq+r-u)/2,\ (kq-r+u)/2,\ 0\big)$;
- $E(u)$ counts the $(2j_0+1)$-crossing walks from the round-$j_0$ band state (or is $0$ for the wrong parity).

*Proof.* Cut after $2k$ crossings. A nonzero term needs both factors nonzero, and rigidity applied to both makes $s(y)=s_{K'}$ with the boat at the start. A legal state with this $s$ is one of three kinds:
- $m=M$ or $m=0$: a dead end, the first directly and the second after the swap;
- $c=0$ or $c=C$: illegal by the margins;
- interior: in the band.

The first factor equals $V(u)$ by locality. The second is followed from round $K'$ down to round $j_0$ by the band step. The margins hold throughout because $s_j$ is monotone in $j$. At round $j_0$, locality replaces the instance by the window model, giving $E$. $\square$

The proof also runs for $\sigma\ne0$ with deficiency tracking. `prove_all.py` (strike notes) applies that version to the companion list of 139 conjectured families in Ekhad's `oRiverCrossing2.txt`. It proves 103 of them: 73 by the transfer theorem and 30 finite (polynomial) families by an unsolvability lemma. The remaining 36 agree with breadth-first search for $i\le13$ but are not proved. None is contradicted. These are computational results and are not formalized.

## Conjecture 3.1: $(r,B,d)=(5,3,1)$

Forward loads are $(3,0),(2,1),(0,3)$, since $(1,2)$ breaks the boat margin. Returns are $(1,0),(0,1)$, and the band is $1\le u\le4$. Take $k=j_0=4$. The transfer theorem holds for $i\ge11$ with $K'=i-3$. The operator satisfies
$$(Tg)(1)=g(3),\qquad (Tg)(3)=g(1)+g(3),$$
and maps functions vanishing at $2,4$ to such functions. The window vectors are $E=(5,0,8,0)$ and $V(1)=5$, $V(3)=8$ on $u=1,2,3,4$. Hence $(T^tE)(1)=F_{t+5}$ and $(T^tE)(3)=F_{t+6}$, and for $i\ge11$
$$a(i)=5F_{i-2}+8F_{i-1}=F_{i+4}.$$
The last step uses $F_{m+n+1}=F_mF_n+F_{m+1}F_{n+1}$. For $3\le i\le10$, a memoized count of the tight walks gives $13,21,\dots,377=F_7,\dots,F_{14}$. For $i=1,2$ it gives $4,4$, so the hypothesis $i\ge3$ is needed. Each of these counts is positive, so it is the shortest-solution count.

## Conjecture 4.1: $(r,B,d)=(9,2,0)$

**The printed formula is false.** Let $b(x)=N_{\mathrm{p}}(x)/D(x)$, with the printed numerator $N_{\mathrm{p}}$ and $D=4x^4-384x^3+337x^2-39x+1$. Then $b(0)=N_{\mathrm{p}}(0)/D(0)=-1$, while $a(0)=1$. Restoring only the overall sign still fails: the coefficient of $x^7$ in $a(x)D(x)$ is $-1774224$, not $+1774224$. The printed text drops the leading minus of the authors' Maple output and flips the sign of $x^7$.

**The corrected formula holds.**
$$\sum_{n\ge0}a(n)x^n=-\frac{1774224x^7-63279616x^6-54735368x^5+31754164x^4-2667061x^3-736742x^2-6726x-1}{4x^4-384x^3+337x^2-39x+1}.$$

*Proof.* Take $k=13$, $j_0=12$. For $n\ge15$ the transfer theorem gives $a(n)=\sum_{u=0}^{9}V(u)(T^{2n-18}E)(u)$. Write $p(z)=z^4-39z^3+337z^2-384z+4$ for the reversed denominator. A direct computation gives $p(T^2)E=0$ on the band. Since $T$ is linear and reads only band values, $p(T^2)T^tE=0$ for all $t$. Therefore $a(n+4)-39a(n+3)+337a(n+2)-384a(n+1)+4a(n)=0$ for $n\ge15$.

The values $a(0),\dots,a(14)$ come from memoized tight counts, and $a(15),\dots,a(18)$ from the transfer formula. They match the coefficients of $a(x)D(x)$ up to $x^{18}$. Positivity for $n\ge15$ follows from $(T^2g)(0)\ge g(0)$. $\square$
