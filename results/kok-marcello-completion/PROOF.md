# Kok's Conjecture 1 on Marcello's completion: (a) is false, (b) is true

J. Kok, *Marcello's completion of graphs*, Open J. Discrete Appl. Math. **8**(3) (2025) 48–58,
doi:[10.30538/psrp-odam2025.0122](https://doi.org/10.30538/psrp-odam2025.0122); preprint
[arXiv:2507.02015](https://arxiv.org/abs/2507.02015) (Conjecture 5.1 there).

## 1. Definitions

All graphs are finite and simple. Let $G$ have order $n$ and let $N=\binom n2$. A vertex $v$ is
*full* if $\deg v=n-1$. A *pendant* vertex has degree $1$.

**Definition 1 (one global iteration).** Let $X=\{v : 0<\deg_G v<n-1\}$. The vertices of $X$ are
processed one at a time, in any order. When $v$ is processed, it adds at most $\deg_G v$ edges from
$v$ to vertices that are not adjacent to $v$ in the current graph. The paper's Steps 2 and 3 stop
the iteration early when the current graph is complete or no remaining vertex of $X$ can add an
edge. The *Marcello number* $\mu(G)$ (written $\varpi(G)$ in the paper) is the least number of
global iterations that turns $G$ into $K_n$.

Write $\overline G$ for the complement and $M=|E(\overline G)|=N-|E(G)|$. The *capacity* of $v$ is
$c(v)=\deg v$ if $0<\deg v<n-1$ and $c(v)=0$ otherwise. For $A\subseteq V$ let
$c(A)=\sum_{v\in A}c(v)$ and let $e_{\overline G}(A)$ be the number of edges of $\overline G$ with
both ends in $A$. Kok's quantity is

$$
S(G)=\sum_{0<\deg v<n-1}\deg v+|E(G)|=c(V)+|E(G)|,
$$

so $S(G)\ge N$ if and only if $c(V)\ge M$.

**Conjecture 1 (Kok).** Let $G$ be non-complete and connected with at most one pendant vertex.

- (a) If $S(G)>N$, then $\mu(G)=1$.
- (b) If $S(G)=N$, then $\mu(G)\in\{1,2\}$.

## 2. The assignment model

**Lemma 0.** One global iteration can turn $G$ into exactly the graphs $G+F$ such that
$F\subseteq E(\overline G)$ has an owner map $\varphi:F\to V$ with $\varphi(e)\in e$ and
$|\varphi^{-1}(v)|\le c(v)$ for every $v$.

*Proof.* Given a run, let $\varphi(e)$ be the vertex whose turn added $e$. Only vertices of $X$
take turns, each vertex takes at most one turn, and the turn of $v$ adds at most $\deg_G v=c(v)$
edges at $v$. Conversely, given $\varphi$, process the vertices of $X$ in any order and let $v$
add the edges of $\varphi^{-1}(v)$. These edges are still missing when $v$ is processed, because
every edge has one owner. A vertex outside $X$ owns no edge, since $c=0$ there. The early exits
only stop a run that cannot add any further edge of $F$. $\square$

## 3. When one iteration suffices

**Theorem 1 (Hakimi, deficiency form).** Let $\delta(G)=\max_{A\subseteq V}
\bigl(e_{\overline G}(A)-c(A)\bigr)\ge 0$. A largest set $F$ as in Lemma 0 has $|F|=M-\delta(G)$.
In particular,

$$
\mu(G)=1\iff e_{\overline G}(A)\le c(A)\ \text{ for every } A\subseteq V
\iff e_{\overline G}(A)\le \sum_{v\in A}\deg v\ \text{ for every } A\subseteq V .
$$

*Proof.* Every edge of $F$ inside $A$ is owned by a vertex of $A$, so at most $c(A)$ edges of $F$
lie inside $A$, and $|F|\le M-e_{\overline G}(A)+c(A)$. For the reverse inequality let
$d=\delta(G)$. Give each vertex $v$ exactly $c(v)$ slots and add $d$ dummy slots. An edge
$e=uv$ of $\overline G$ may use any slot of $u$, any slot of $v$, or any dummy slot. A family
$\mathcal S$ of such edges spans a vertex set $A$ with $|\mathcal S|\le e_{\overline G}(A)\le
c(A)+d$, and $c(A)+d$ is the number of slots available to $\mathcal S$ (if $\mathcal S\ne\emptyset$).
By Hall's theorem all edges of $\overline G$ get distinct slots. The edges in vertex slots form
an admissible $F$, and at most $d$ edges sit in dummy slots.

For the second equivalence, note that a full vertex is isolated in $\overline G$. Removing the
full vertices from $A$ does not change $e_{\overline G}(A)$, and on the other vertices
$c(v)=\deg v$. $\square$

Kok's Theorem 2 ($\mu=1\Rightarrow S\ge N$) is the case $A=V$.

## 4. Conjecture 1(a) is false

**Theorem 2.** Let $G_7$ have vertices $0,\dots,6$ and edges $04,06,15,16,25,26,36,46$. Then $G_7$
is connected and non-complete, vertex $3$ is its only pendant vertex, $S(G_7)=24>21$, and
$\mu(G_7)=2$.

*Proof.* The degrees are $2,2,2,1,2,2,5$. No vertex is full, so $S=16+8=24$. For
$U=\{0,\dots,5\}$ the graph $G_7[U]$ has the three edges $04,15,25$, so
$e_{\overline G}(U)=15-3=12>11=c(U)$. Theorem 1 gives $\mu\ne1$ and Theorem 3 gives $\mu\le2$.
$\square$

An exhaustive search over connected graphs with at most one pendant vertex finds no counterexample
for $n\le6$, $4$ for $n=7$ and $121$ for $n=8$.

**Theorem 2′ (pendant-free family).** For $n\ge10$ let $I=\{0,\dots,5\}$ and
$Q=\{6,\dots,n-1\}$. Let $H_n$ be the graph in which $Q$ is a clique, $I$ is independent,
$0,1,2$ are joined to $6,7$, and $3,4,5$ are joined to $8,9$. Then $H_n$ is connected and
non-complete, has no pendant vertex and no full vertex, $S(H_n)>N$, and $\mu(H_n)=2$.

*Proof.* Every vertex of $I$ has degree $2$. The vertices $6,7,8,9$ have degree $n-4$, and the
other vertices of $Q$ have degree $n-7\ge3$. Every vertex misses some other vertex ($0$ misses
$1$, any $i\in I\setminus\{0\}$ misses $0$, $6$ and $7$ miss $3$, the rest of $Q$ misses $0$), so
no vertex is full. Then $c(V)=2|E|$ and $S=3|E|$. With $a=n-6\ge4$,

$$
|E|=\binom a2+12,\qquad S-N=3\binom a2+36-\binom{a+6}2=a^2-7a+21>0 .
$$

The set $I$ spans $15$ edges of $\overline{H_n}$ and has $c(I)=12$, so $\mu\ne1$ by Theorem 1.
Theorem 3 gives $\mu\le2$. Connectivity holds because every vertex of $Q$ is adjacent to $6$,
the vertices $0,1,2$ are adjacent to $6$, and $3,4,5$ are adjacent to $8$. $\square$

## 5. Conjecture 1(b) is true

**Theorem 3.** If $G$ is non-complete and $S(G)\ge N$, then $\mu(G)\le2$.

No connectivity or pendant hypothesis is needed. With Kok's Corollary 1 ($S<N\Rightarrow\mu\ge2$)
this makes $S=N$ the threshold between $\mu\le2$ and $\mu\ge2$.

*Proof.* If $\delta(G)=0$ then $\mu(G)=1$. Otherwise choose $W$ with
$e_{\overline G}(W)-c(W)=\delta:=\delta(G)$ among the sets without full vertices; removing full
vertices from a set does not decrease $e_{\overline G}(A)-c(A)$, so $\delta$ is attained there.
Put $w=|W|$, $k=n-w$ and $z=e_{\overline G}(W,V\setminus W)$.

*Round 1.* Take $F$ with $|F|=M-\delta$ (Theorem 1) and let $R=E(\overline G)\setminus F$. At most
$c(W)$ edges of $F$ lie inside $W$, so at least $e_{\overline G}(W)-c(W)=\delta=|R|$ edges of $R$
lie inside $W$. Hence $R\subseteq\binom W2$ and $|R|=\delta$.

*Bounds on $\delta$.* For $v\in W$, $c(v)=n-1-\deg_{\overline G}v$, which gives

$$
\delta=3e_{\overline G}(W)+z-w(n-1)\le 3\binom w2+z-w(n-1). \tag{i}
$$

For every $v$, $c(v)\le n-1-\deg_{\overline G}v$. Summing over $V\setminus W$ gives
$c(V\setminus W)\le k(n-1)-2e_{\overline G}(V\setminus W)-z$. On the other hand $c(V)\ge M$
gives $c(V\setminus W)\ge\delta+e_{\overline G}(V\setminus W)+z$. Therefore

$$
\delta\le k(n-1)-2z. \tag{ii}
$$

From (ii), $3\delta\le3k(n-1)$. From (ii) plus twice (i), $3\delta\le Q:=w^2-wk+k^2-w-k$. Put
$D_3=\min(3k(n-1),Q)$.

*Round 2.* In $G_1=G+F$ the missing edges are exactly $R$. By Theorem 1 it suffices that
$e_R(Y)\le c_1(Y)$ for every $Y$, where $c_1$ is the capacity in $G_1$. Vertices not incident to
$R$ contribute nothing to $e_R(Y)$, so we may assume that every vertex of $Y$ is incident to $R$;
then $Y\subseteq W$, and on $Y$ we have $c_1(v)=n-1-\deg_R v$. With $y=|Y|\ge1$ the condition
becomes

$$
f(Y):=3e_R(Y)+e_R(Y,V\setminus Y)\le y(n-1).
$$

Three bounds hold:

- (A) $f\le3\binom y2+y(w-y)$, since $R$ lies inside $W$. This is at most $y(n-1)$ iff
  $y\le2k+1$.
- (B) $f\le3|R|=3\delta\le D_3$.
- (C) $f\le2\binom y2+|R|=y(y-1)+\delta$. This is at most $y(n-1)$ iff $\delta\le y(n-y)$.

**Lemma.** If $2k+2\le y\le w$, then $D_3\le y(n-1)$ or $D_3\le3y(n-y)$.

*Proof.* If $y\ge3k$, then $D_3\le3k(n-1)\le y(n-1)$. Otherwise $2k+2\le y\le3k-1$, so $k\ge3$.

- If $n\ge5k$: with $\delta\le k(n-1)$ it suffices that $y(n-y)\ge k(n-1)$ for $2k\le y\le3k$.
  Indeed
  $$
  y(n-y)-k(n-1)=(y-2k)(3k-y)+(y-2k)(n-5k)+k(n-4k+1)\ge0 .
  $$
- If $n<5k$, so $w\le4k-1$: put $\ell_0=y-2k-2$, $\ell_1=3k-1-y$, $\ell_2=w-y$, $\ell_3=4k-1-w$
  and $\ell_4=k-3$, all nonnegative. Then
  $$
  3y(n-y)-Q=7+3\ell_0+15\ell_2+\tfrac{15}2\ell_3+4\ell_0\ell_2+\tfrac32\ell_0\ell_3+\ell_1\ell_4
  +\ell_2^2+\tfrac52\ell_2\ell_3+\tfrac12\ell_3^2\ge0 . \qquad\square
  $$

If $y\le2k+1$, bound (A) applies. If $y\ge2k+2$ and $D_3\le y(n-1)$, bound (B) applies. In the
remaining case $3\delta\le D_3\le3y(n-y)$, and bound (C) applies. So $\mu(G_1)\le1$ and
$\mu(G)\le2$. $\square$

**Corollary.** Conjecture 1(b) holds: if $G$ is non-complete and $S(G)=N$, then
$\mu(G)\in\{1,2\}$.

**Sharpness.** Both values occur at $S=N$ for connected graphs with at most one pendant vertex.
The cycle $C_7$ has $S=14+7=21$ and satisfies the condition of Theorem 1, so $\mu(C_7)=1$. The
graph $G_9$ with edges $06,08$ and $i7,i8$ for $i=1,\dots,5$ is connected, vertex $6$ is its only
pendant vertex, and $S=24+12=36=\binom92$. For $U=\{0,\dots,6\}$,
$e_{\overline G}(U)=21-1=20>13=c(U)$, so $\mu(G_9)=2$.

## 6. Verification

- `verify.py` (standard library, about 25 s) simulates Definition 1 literally on all labelled
  graphs with $n\le5$ and compares it with the model of Lemma 0. It checks Theorem 1 against a
  brute-force assignment search on all $32768$ labelled graphs with $n=6$, checks $G_7$, $H_n$
  for $10\le n\le80$, $G_9$ and $C_7$, runs the two rounds of Theorem 3 on $32602$ graphs with
  $S\ge N$, and checks the Lemma for $n\le500$.
- The Lean file [`KokMarcelloCompletion.lean`](../../lean/Conjectures/KokMarcelloCompletion.lean)
  proves Lemma 0, Theorem 1, Theorems 2 and 2′, Theorem 3 and the sharpness examples for graphs
  on `Fin n`.

Theorem 1 is classical: S. L. Hakimi, *On the degrees of the vertices of a directed graph*,
J. Franklin Inst. **279** (1965) 290–308. The new parts are Lemma 0, the counterexamples and
Theorem 3.
