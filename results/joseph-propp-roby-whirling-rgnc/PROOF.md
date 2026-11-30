# Proof of Joseph–Propp–Roby Conjecture 3.19

## Statement

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between finite sets*, Discrete Math. Theor. Comput. Sci. 27:3 (2025), [arXiv:1711.02411v6](https://arxiv.org/abs/1711.02411), §3.3.

- $\mathrm{RG}(n)$ is the set of restricted growth words of set partitions of $[n]$ (Def. 3.1): $f(i)=j$ when $i$ lies in the $j$-th block, blocks ordered by least element. By Prop. 3.3, $f$ is an RG-word iff whenever $j+1$ is a value, $j$ is a value and $\min f^{-1}(j)<\min f^{-1}(j+1)$. $\mathrm{RG}(n,k)$ is the subset with exactly $k$ blocks.
- $\mathrm{RG}_{nc}(n)$ and $\mathrm{RG}_{nc}(n,k)$ are the noncrossing subsets: no subsequence $abab$ with $a\ne b$ (Prop. 3.15).
- **Definition 2.3.** $w_i(f)$ repeatedly adds $1$ modulo $K$ to $f(i)$ until the word is back in $F$. Here $K=k$ for $F=\mathrm{RG}_{nc}(n,k)$ and $K=n$ for $F=\mathrm{RG}_{nc}(n)$ (the codomains $[k]$ and $[n]$, §3.1).
- For a permutation $\sigma$ of $\{2,\dots,n\}$, $w_\sigma=w_{\sigma(n)}\circ\cdots\circ w_{\sigma(2)}$ ($w_1$ is trivial since $f(1)=1$). $I_{i1}(f)=[f(i)=1]$.

> **Conjecture 3.19.** Fix $F$ to be either $\mathrm{RG}_{nc}(n)$ or $\mathrm{RG}_{nc}(n,k)$ for some $1\le k\le n$. Let $\sigma$ be a permutation of $\{2,3,\dots,n\}$. Under the action of $w_\sigma$ on $F$, $I_{21}-I_{n1}$ is $0$-mesic.

The paper proves the case $F=\mathrm{RG}_{nc}(n,k)$, $\sigma=\mathrm{id}$ (Theorem 3.18).

**Theorem.** Let $n\ge2$, let $F$ be $\mathrm{RG}_{nc}(n)$ or $\mathrm{RG}_{nc}(n,k)$, and let $\sigma$ be any permutation of $\{2,\dots,n\}$. Every $w_\sigma$-orbit $O$ satisfies $\#\{f\in O: f(2)=1\}=\#\{f\in O: f(n)=1\}$.

## Notation

Read position $n+1$ as position $1$; since $f(1)=1$, this gives $f(n+1)=1$. For $j\in[n]$ the *bond* is $e_j(f)=[f(j)=f(j+1)]$, so $e_1=I_{21}$ and $e_n=I_{n1}$. Let $s_i(f)=[\{i\}\text{ is a block of }f]$ and let $\kappa(f)$ be the number of blocks.

## Key Lemma

For $f\in F$, $2\le i\le n$ and $g=w_i(f)$:
$$e_i(g)+s_i(g)=e_{i-1}(f)+s_i(f),\qquad \kappa(g)-\kappa(f)=s_i(g)-s_i(f).$$
Each side of the first identity is $0$ or $1$, because a bond at $i$ excludes $\{i\}$ being a block.

*Block count.* $f$ and $g$ agree off $i$. If $R$ is the set of values at positions other than $i$, then $\kappa(h)=|R|+s_i(h)$ for $h\in\{f,g\}$.

*Bond identity.* Write $x=f(i)$, $y=g(i)$, $a=f(i-1)$, $b=f(i+1)$ ($b=1$ if $i=n$). Call a value $c$ *allowed* if $f$ with $f(i)$ replaced by $c$ lies in $F$. By Definition 2.3, $y$ is the first allowed value after $x$ in the cyclic order $x+1,x+2,\dots,K,1,\dots,x$. A value is *old* if it occurs before position $i$. By the RG property the old values are $\{1,\dots,N-1\}$ for some $N$, and $x\le N$.

The following facts are used. Each one is a direct check or a single $abab$ pattern.

- (A) Values $c>N$ are never allowed: $c-1$ would have to occur before $i$.
- (B) Copying the value of a cyclic neighbour ($i-1$, $i+1$, or $1$ when $i=n$) into $i$ keeps the word noncrossing. A crossing through $i$ can be moved to the neighbour.
- (C) If $c$ is old and $c>a$, then $c$ is not allowed. Take $a$ at some $q<p$ and $c$ at $p<i-1$; then $a\,c\,a\,c$ appears at $q,p,i-1,i$.
- (D) If $b=f(i+1)$ is old and $c<b$, then $c$ is not allowed. Take $b$ at $p<i$ and $c$ at some $q<p$; then $c\,b\,c\,b$ appears at $q,p,i,i+1$.
- (E) If $d=f(i+1)$ is old and $c\ne d$ occurs at some $p>i+1$, then $c$ is not allowed. The pattern $d\,c\,d\,c$ appears at $q<i$, $i$, $i+1$, $p$.
- (F) $f(i+1)\le N$, or $f(i+1)=x+1$.
- (G) If $c\le N$, $c<K$, and the label $x$ keeps a witness elsewhere (for the RG condition at later occurrences of $x+1$, and for surjectivity in $\mathrm{RG}_{nc}(n,k)$), then the substitution keeps every condition except noncrossing.

**Case I: $x<N$** ($x$ is old, so $s_i(f)=0$ and (G) applies to every $c\le N$ with $c<K$). By (C) with $c=x$, $x\le a$.

- *I.1: $x=a$ (LHS $=1$).* Values $c$ with $a<c<N$ are not allowed (C).
  - If $N$ is allowed, then $y=N$. If $f(i+1)=N$ then $y=b$. Otherwise $N$ occurs nowhere else: it does not occur before $i$, and an occurrence after $i+1$ would contradict (E) with $d=f(i+1)<N$ (by (F)). Then $\{i\}$ is a block of $g$. Either way RHS $=1$.
  - If $N$ is not allowed, then $f(i+1)\ne N$, since otherwise $N$ would be allowed by (B) and (G). So $b<N$ and $b$ is allowed by (B) and (G). Also $b\le x$ by (C), every $c<b$ is not allowed by (D), and every value in $(x,K]$ is not allowed. Hence $y=b$ and RHS $=1$.
- *I.2: $x<a$ (LHS $=0$).* $a$ is allowed by (B) and (G), so $x<y\le a$. Then $y$ is old, so $s_i(g)=0$. Also $y\ne b$: either $b=1\le x$ ($i=n$), or $b=N>y$, or $b$ is old, and then $b\le x$ by (D) applied to $f$ itself. RHS $=0$.

**Case II: $x=N$** ($i$ starts a new block, $a<x$, LHS $=s_i(f)$). By (A), $y\le N$.

- *$y=N$*: then $g=f$, and $b\ne N$. If $f(i+1)=N$, position $i+1$ is a witness for $x$, so $a$ is allowed by (B) and (G). It comes before $x$ cyclically, which contradicts $y=x$. RHS $=s_i(f)$.
- *$y<N$*: $y$ is old, so $s_i(g)=0$, and $y$ being allowed gives the witnesses needed in (G).
  - If $s_i(f)=1$, then $b$ is old. Indeed $b\ne N$; $b=N+1$ would have no RG witness once $i$ changes; and for $i=n$, $b=1$. So $b$ is allowed by (B) and (G), every $c<b$ is not allowed by (D), and $y=b$. RHS $=1$.
  - If $s_i(f)=0$, then $N$ occurs at some $p>i$. If $b$ were old, (E) applied to $f$ itself would give a crossing. So $b\ge N>y$ and RHS $=0$. $\blacksquare$

## Telescoping

Fix $\sigma$ and let $\tau(p)$ be the step ($0\le\tau(p)\le n-2$) at which position $p\in\{2,\dots,n\}$ is whirled in a round. During a round, after $s$ steps, give bond $j$ the weight
$$\alpha_j(s)=D_j(s)-D_{j+1}(s)+C_j,$$
where $D_1\equiv1$, $D_{n+1}\equiv0$, $D_p(s)=[\tau(p)<s]$ otherwise, and $C_j=[2\le j\le n-1,\ \tau(j+1)<\tau(j)]$. Then $\alpha_j(s)\in\{0,1\}$ marks the bond that carries a token. When position $i$ is whirled at step $s=\tau(i)$, the weights change only at $j=i-1$ (from $1$ to $0$) and at $j=i$ (from $0$ to $1$). Put
$$\Phi_s(h)=\kappa(h)+\sum_{j=1}^n\alpha_j(s)\,e_j(h).$$
A whirl at $i$ changes only $e_{i-1}$, $e_i$ and $\kappa$. Using both identities of the Key Lemma, $\Phi_{s+1}(w_i h)=\Phi_s(h)$. Hence $\Phi_{n-1}(w_\sigma f)=\Phi_0(f)$.

At the end of a round every $D_p$ with $2\le p\le n$ equals $1$. So $\alpha_j(n-1)=\alpha_j(0)$ for $2\le j\le n-1$, $\alpha_1$ drops from $1$ to $0$, and $\alpha_n$ rises from $0$ to $1$. With $\Psi=\Phi_0$ this gives
$$\Psi(w_\sigma f)=\Psi(f)+e_1(w_\sigma f)-e_n(w_\sigma f).$$
Sum over a periodic trajectory $f_0,\dots,f_{L-1}$, $f_L=f_0$. The left side telescopes to $0$, so $\sum_r e_1(f_r)=\sum_r e_n(f_r)$, i.e. $\sum_r I_{21}(f_r)=\sum_r I_{n1}(f_r)$. $\blacksquare$

Remarks. The argument uses neither $\sigma=\mathrm{id}$ nor the counts $C_{n-1}$ and $N(n-1,k)$, so it also reproves Theorem 3.18. Each $w_i$ is a bijection of $F$: two words with the same image agree off $i$, have the same allowed set, and their values at $i$ both have the same cyclic successor in that set.
