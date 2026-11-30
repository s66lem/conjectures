# Proof: svtla(P_n) for every path

Source: R. Pawar, T. Singh, J. Bagga, *Super total local antimagic coloring of graphs*,
Bull. Inst. Combin. Appl. **103** (2025) 82–113
([reprint](https://bica.the-ica.org/Volumes/103/Reprints/BICA2023-53-Reprint.pdf),
[arXiv:2303.14019](https://arxiv.org/abs/2303.14019)).

## Definitions (Section 1 of the paper)

**Definition 1.2.** A bijection $f : V\cup E\to\{1,\dots,|V|+|E|\}$ is a *total local antimagic
labeling* if $w(u)\ne w(v)$ for every edge $uv$, where $w(v)=\sum_{x\in N_T(v)} f(x)$ and
$N_T(v)$ is the set of neighbours of $v$ together with the edges at $v$. So $w(v)$ does not
include $f(v)$. The labeling is *super vertex* if $f(V)=\{1,\dots,|V|\}$. The *super vertex
total local antimagic chromatic number* $\mathrm{svtla}(G)$ is the minimum number of colours
(distinct weights) over all such labelings.

Theorem 2.4 of the paper gives $3\le\mathrm{svtla}(P_n)\le5$ for $n\ge3$, with equality $3$
for $n\equiv0\pmod 4$.

**Problem 2.5.** Show that $\mathrm{svtla}(P_n)=3$ for $n\equiv1,2\pmod4$ and
$\mathrm{svtla}(P_n)=4$ for $n\ge7$, $n\equiv3\pmod4$.

**Theorem.** For $n\ge3$, $\mathrm{svtla}(P_n)=4$ if $n=7$ and $\mathrm{svtla}(P_n)=3$
otherwise. The first claim of Problem 2.5 is true. The second claim holds for $n=7$ and fails
for every $n\ge11$ with $n\equiv3\pmod4$.

**Notation.** $P_n$ has vertices $v_1,\dots,v_n$ and edges $e_i=v_iv_{i+1}$. Write
$a_i=f(v_i)$, a permutation of $1,\dots,n$, and $b_i=f(e_i)$, a permutation of
$n+1,\dots,2n-1$. Then $w_1=a_2+b_1$, $w_n=a_{n-1}+b_{n-1}$, and
$w_i=a_{i-1}+a_{i+1}+b_{i-1}+b_i$ for $1<i<n$.

## Lower bounds

**L1 (Eq. (1) of the paper).** For $n\ge3$, $w_1,w_2,w_3$ are pairwise distinct.
$w_1\ne w_2$ and $w_2\ne w_3$ hold by adjacency. For $n=3$, $w_3-w_1=b_2-b_1\ne0$. For
$n\ge4$, $w_3-w_1=a_4+b_2+b_3-b_1\ge1+(n+1)+(n+2)-(2n-1)=5$. Hence
$\mathrm{svtla}(P_n)\ge3$.

**L2 ($P_7$ needs four colours).** Let $n=7$. Every interior weight satisfies
$w_i\ge(1+2)+(8+9)=20$, because the two neighbour labels are distinct and the two edge labels
are distinct. Every end weight satisfies $w_1,w_7\le7+13=20$.

Suppose a labeling has at most three weights. By L1 they are $w_1,w_2,w_3$.

*Parity.* Each edge has exactly one endpoint of odd index, and each even-index vertex is adjacent
to two odd-index vertices. So
$$w_1+w_3+w_5+w_7=2(a_2+a_4+a_6)+\sum_i b_i=2(a_2+a_4+a_6)+63,$$
which is odd.

*Case (i): no interior weight equals $w_1$.* Then $w_4\in\{w_2,w_3\}\setminus\{w_3\}$, so
$w_4=w_2$; likewise $w_5=w_3$ and $w_6=w_2$. Since $w_7\ne w_6$, $w_7\in\{w_1,w_3\}$.
- If $w_7=w_1$, then $w_1+w_3+w_5+w_7=2w_1+2w_3$ is even. This contradicts the parity.
- If $w_7=w_3=w_5$, then $w_5\ge20\ge w_7$ gives $w_5=w_7=20$. Now $a_6+b_6=20$ and
  $b_6\le13$ give $a_6=7$, so $w_5=a_4+a_6+b_4+b_5\ge1+7+17=25$. Contradiction.

*Case (ii): some interior $w_i$ equals $w_1$.* Then $w_1\ge20$, so $a_2+b_1=20$ forces $a_2=7$
and $b_1=13$. Hence $w_2=a_1+a_3+b_1+b_2\ge3+13+8=24$ and
$w_3=a_2+a_4+b_2+b_3\ge7+1+17=25$. As $w_7\le20$, $w_7=w_1=20$, which forces $a_6=7=a_2$.
Contradiction.

So $\mathrm{svtla}(P_7)\ge4$. The labeling $a=(1,3,6,4,5,2,7)$, $b=(8,12,13,10,11,9)$ has
weights $(11,27,32,34,27,32,11)$, so $\mathrm{svtla}(P_7)=4$.

## Upper bound 3 for $n\ne7$

Small cases, written as $(a\mid b)$ with the weight set:

| $n$ | labeling | weights |
|---|---|---|
| 3 | $(1,2,3\mid4,5)$ | $\{6,7,13\}$ |
| 5 | $(1,4,2,5,3\mid7,9,8,6)$ | $\{11,19,26\}$ |
| 6 | $(1,6,2,3,4,5\mid8,11,7,9,10)$ | $\{14,22,27\}$ |
| 9 | $(1,6,8,2,5,7,4,3,9\mid12,17,11,14,13,16,10,15)$ | $\{18,36,38\}$ |
| 10 | $(6,1,10,7,3,5,9,8,2,4\mid12,16,18,13,17,15,14,19,11)$ | $\{13,42,44\}$ |
| 11 | $(1,11,9,3,5,2,8,4,6,10,7\mid19,15,18,12,13,21,17,16,14,20)$ | $\{30,44,47\}$ |
| 15 | $(5,15,9,8,13,2,6,7,12,11,3,1,10,14,4\mid28,18,21,17,16,27,24,20,22,25,23,26,19,29)$ | $\{43,60,62\}$ |

The cases $n=9,10,15$ are the families below at their first admissible $n$.

The remaining $n$ are covered by four families. Each has a periodic middle,
$a_i=i+\delta(i\bmod4)+t$ and $b_i=2n-i+\varepsilon(i\bmod4)+s$, with fixed windows at both
ends. Window labels are affine functions of $n$. $\delta,\varepsilon$ are listed for residues
$(0,1,2,3)$.

| family | $n$ | middle | weights |
|---|---|---|---|
| F0 | $\equiv0$, $\ge4$ | all $i$: $\delta=(-1,0,0,1)$, $t=0$; $b_i=2n-i$ | $w_1=w_n=2n+1$; interior $4n$ ($i$ odd), $4n+2$ ($i$ even) |
| F1 | $\equiv1$, $\ge9$ | $5\le i\le n-4$: $\delta=(-2,0,1,1)$, $t=0$; $5\le i\le n-5$: $b_i=2n-i$ | $w_1=w_n=2n$; interior $4n$ (odd), $4n+2$ (even) |
| F2 | $\equiv2$, $\ge10$ | $5\le i\le n-4$: $\delta=(-2,-2,-1,1)$, $t=0$; $5\le i\le n-5$: $b_i=2n-i+2$ | $w_1=w_n=n+3$; interior $4n+2$ (odd), $4n+4$ (even) |
| F3 | $\equiv3$, $\ge15$ | $7\le i\le n-7$: $\delta=(0,1,-1,0)$, $t=-1$; $7\le i\le n-8$: $b_i=2n-i+1$ | $w_1=w_5=w_n=3n-2$; $w_2,w_3,w_4=4n,4n+2,4n$; for $6\le i\le n-1$: $4n+2$ ($i$ even), $4n$ ($i$ odd) |

Windows:
- F1: $(a_1..a_4)=(1,n-3,n-1,2)$, $(a_{n-3}..a_n)=(n-2,4,3,n)$;
  $(b_1..b_4)=(n+3,2n-1,n+2,2n-4)$, $(b_{n-4}..b_{n-1})=(n+4,2n-2,n+1,2n-3)$.
- F2: $(a_1..a_4)=(n-4,1,n,n-3)$, $(a_{n-3}..a_n)=(n-1,n-2,2,4)$;
  $(b_1..b_4)=(n+2,n+6,2n-2,n+3)$, $(b_{n-4}..b_{n-1})=(n+5,n+4,2n-1,n+1)$.
- F3: $(a_1..a_6)=(5,n,n-6,n-7,n-2,2)$, $(a_{n-6}..a_n)=(n-3,n-4,3,1,n-5,n-1,4)$;
  $(b_1..b_6)=(2n-2,n+3,n+6,n+2,n+1,2n-3)$,
  $(b_{n-7}..b_{n-1})=(n+5,n+7,2n-5,n+8,2n-4,n+4,2n-1)$.

Each family is valid for every $n$ in its class.

1. *Middle weights.* If $i-1,i,i+1$ lie in the middle, then
   $w_i=4n+1+2s+2t+\delta(i-1)+\delta(i+1)+\varepsilon(i-1)+\varepsilon(i)$, which depends only
   on the parity of $i$.
2. *Window weights.* Every other weight is a sum of labels at a fixed offset from an end. Each
   such label is an affine function of $n$, because $n$ has a fixed residue mod 4. For example
   the F3 junction is $w_5=a_4+a_6+b_4+b_5=(n-7)+2+(n+2)+(n+1)=3n-2$, and
   $w_n=a_{n-1}+b_{n-1}=(n-1)+(2n-1)=3n-2$.
3. *Bijectivity.* $i\mapsto i+\delta(i\bmod4)+t$ is a bijection of $\mathbb Z$, because
   $\{j+\delta(j)\}$ covers every residue mod 4. The middle values and the window values are
   disjoint and fill $\{1,\dots,n\}$; the same holds for the edge labels in
   $\{n+1,\dots,2n-1\}$.
4. The three weight values are pairwise distinct for $n\ge4$: the interior values differ by 2,
   and the end value $2n+1$, $2n$, $n+3$ or $3n-2$ is less than $4n$. Adjacent weights differ:
   the interior alternates, and the end value occurs only at positions $1$, $n$ and (F3) $5$,
   whose neighbours carry interior values.

The Lean file checks items 1–4 symbolically: every label and weight is computed by a case split
on the position class (left window, middle residue mod 4, right window), closed by linear
arithmetic with `n % 4` fixed. There it uses F1, F2, F3 from $n\ge13,14,19$; the first
members $n=9,10,15$ are checked as small cases.

## Remark: why $n\equiv3\pmod 4$ behaves differently

Write $n=2k+1$. As in L2, $\sum_{i\text{ odd}}w_i=2\sum_{j\text{ even}}a_j+\sum_i b_i$, and
$\sum_i b_i=3k(2k+1)$ is odd when $k$ is odd. If a 3-weight labeling has no interior vertex of
weight $w_1$, the interior alternates between two values and $w_n\in\{w_1,w_3\}$. The choice
$w_n=w_1$ makes the odd-position sum $2w_1+(k-1)w_3$ even, which is impossible. So for
$n\equiv3\pmod4$ either the end weight reappears at an interior vertex where the alternation
changes phase (F3 and the $n=11$ labeling), or $w_n$ equals an interior value. The paper's
constructions alternate purely, which is why they stop at 4 or 5 colours for this class.
