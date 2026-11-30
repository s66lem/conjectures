# Proofs: 1,2-efficiency in grid graphs

Source: J. T. Hedetniemi, K. D. Hedetniemi, S. M. Hedetniemi, S. T. Hedetniemi, *1,2-efficiency in
grid graphs*, Utilitas Math. 124 (2025) 171–187, doi:10.61091/um124-11.

## Definitions

$G_{m,n} = P_m \square P_n$. A set $D \subseteq V$ is *1,2-efficient* if every $v \notin D$ has
exactly one neighbour in $D$ and every $v \in D$ has at most one neighbour in $D$. This is the
paper's "1,2-efficient dominating set": a perfect dominating set in which every vertex of $S$ is
adjacent to no vertex or exactly one other vertex of $S$.

Columns of $P_n$ are $1, \dots, n$. Let $w$ be the 4-periodic word with
$w(0)=0, w(1)=1, w(2)=1, w(3)=0$, so $w(s)=1$ iff $s \equiv 1, 2 \pmod 4$. Two facts are used:

- (W1) $w(s) + w(s+2) = 1$;
- (W2) $w(s-1) + w(s+1) = 1$ for every $s$ (indices mod 4).

Let $A_n = \{j \le n : j \equiv 2, 3 \pmod 4\}$, i.e. column $j$ is in $A_n$ iff $w(j-1) = 1$.

## Lemma 1 (paths)

For $n$ even, $A_n$ and $[n] \setminus A_n$ are 1,2-efficient in $P_n$.

*Proof.* In the interior the pattern is $\dots 0110\,0110 \dots$, which satisfies the conditions by
(W2). At the left end the pattern starts $0,1$ or $1,0$. At the right end it ends $1,0$ or
$0,1$ because $n$ is even. In each case an end vertex outside the set has its single neighbour
inside, and an end vertex inside has at most one neighbour inside. ∎

(For odd $n$ both sets fail; `verify.py` checks $n \le 60$.)

## Lemma 2 (two-row extension)

Let $D$ be 1,2-efficient in $G_{m,n}$ with bottom row $R = \{j : (m,j) \in D\}$, and suppose
$R^c = [n] \setminus R$ is 1,2-efficient in $P_n$. Then
$D' = D \cup \{(m+2, j) : j \in R^c\}$ is 1,2-efficient in $G_{m+2,n}$.

*Proof.*

- Row $m+1$ contains no vertex of $D'$, so counts in rows $\le m$ are unchanged.
- A vertex $(m+1, j)$ has $D'$-neighbours only among $(m, j)$ and $(m+2, j)$. Exactly one of them
  is in $D'$ because $R$ and $R^c$ are complementary.
- A vertex in row $m+2$ has its neighbour $(m+1,j) \notin D'$; its other neighbours are in row
  $m+2$. The conditions there say exactly that $R^c$ is 1,2-efficient in $P_n$. ∎

If $n$ is even and $R \in \{A_n, A_n^c\}$, the new bottom row is the other one, so Lemma 2 can be
applied again (Lemma 1).

## Lemma 3 (frame extension)

For $a, b \ge 2$ the boundary cycle of $G_{a,b}$ is
$(1,1), (1,2), \dots, (1,b), (2,b), \dots, (a,b), (a,b-1), \dots, (a,1), (a-1,1), \dots, (2,1)$,
of length $L = 2a + 2b - 4$; let $c_s$ be its cell at position $s$. $D$ is *ringed with phase
$\varphi$* if $4 \mid L$ and $c_s \in D \iff w(s + \varphi) = 1$ for every $s$.

Let $D$ be 1,2-efficient and ringed with phase $\varphi$ in $G_{a,b}$. Let $(c'_t)$ be the boundary
cycle of $G_{a+4,b+4}$, $F = \{c'_t : w(t + \varphi) = 1\}$, and $D' = (D + (2,2)) \cup F$. Then
$D'$ is 1,2-efficient in $G_{a+4,b+4}$ and ringed with phase $\varphi$.

*Proof.* Split $G_{a+4,b+4}$ into the outer ring $L_1$, the second ring $L_2$ (containing no
vertex of $D'$) and the inner copy of $G_{a,b}$, whose boundary is $L_3$.

1. *Inner cells.* Their only new neighbours lie in $L_2$, so their counts are unchanged.
2. *$L_1$.* Two cells of $L_1$ are adjacent exactly when they are consecutive on the cycle, and
   the remaining neighbour (if any) lies in $L_2$. So the conditions on $L_1$ say that $F$ is
   1,2-efficient on a cycle of length $L + 16 \equiv 0 \pmod 4$; the word $w$ is, by (W2).
3. *Non-corner $L_2$ cells.* Such a cell has one neighbour in $L_1$, one in $L_3$ and two in $L_2$.
   On the top side, $(2, j)$ with $3 \le j \le b+2$ has $L_1$-neighbour $c'_{j-1}$ and
   $L_3$-neighbour $c_{j-3} + (2,2)$. By (W1) exactly one is in $D'$. On the other three sides the
   offsets between matching positions are $6, 10, 14$, all $\equiv 2 \pmod 4$.
4. *$L_2$ corners.* For example $(2,2)$ has the $L_1$-neighbours $c'_1$ and $c'_{L+15}$, at
   positions $1$ and $-1$ modulo 4, and two neighbours in $L_2$. By (W2), exactly one is in $D'$. The other three corners are the same.

$D'$ meets the boundary of $G_{a+4,b+4}$ in $F$, so it is ringed with phase $\varphi$. ∎

## Starting sets

- $B_{22} = \{(1,2),(2,2)\}$ on $G_{2,2}$: ringed with phase 0, bottom row $A_2$.
- $B_{24} = \{(1,1),(2,1),(1,4),(2,4)\}$ on $G_{2,4}$: ringed with phase 2, bottom row $A_4^c$.
- $B_{55} = \{(1,1),(1,2),(1,5),(2,5),(3,3),(4,1),(5,1),(5,4),(5,5)\}$ on $G_{5,5}$: ringed with
  phase 1.

**Corollary 4.** For even $n \ge 2$ let $h(n) = n$ if $n \equiv 2 \pmod 4$ and $h(n) = n - 2$ if
$n \equiv 0 \pmod 4$. Then $G_{h(n),n}$ has a 1,2-efficient set whose bottom row is $A_n$ or $A_n^c$.

*Proof.* Apply Lemma 3 $(n-2)/4$ times to $B_{22}$, or $(n-4)/4$ times to $B_{24}$. The bottom row
of a ringed set on $G_{A,B}$ is $c \mapsto w(2B + A - 2 - c + \varphi)$; since $A + \varphi$ is even
in both families, this is $w(c - 1 + \psi)$ for an even $\psi$, i.e. $A_n$ or $A_n^c$. ∎

## Theorem A (Conjectures 7.2, 7.3; Problems 5.10, 6.1)

If $m, n \ge 1$ and $m$ or $n$ is even, then $G_{m,n}$ is 1,2-efficient.

*Proof.* By symmetry assume $n$ is even.

- $m$ odd: start from the single row $A_n$ on $G_{1,n}$ (Lemma 1) and apply Lemma 2 $(m-1)/2$ times.
- $m$ even, $m \ge n$: start from Corollary 4 ($h(n) \le n \le m$) and apply Lemma 2
  $(m - h(n))/2$ times.
- $m$ even, $m < n$: the previous case gives $G_{n,m}$; transpose. ∎

Problem 6.1 and Conjecture 7.2 are the even-by-even case. Problem 5.10 asks about $G_{6,7k+3}$ and
$G_{6,7k+5}$; Theorem A covers every $G_{6,n}$.

## Theorem B (Conjecture 7.6)

$G_{4k+1,4k+1}$ is 1,2-efficient for every $k \ge 0$.

*Proof.* $k = 0$: $D = \{(1,1)\}$ in $G_{1,1}$. $k \ge 1$: apply Lemma 3 $k-1$ times to $B_{55}$. ∎

## Conjectures 7.4 and 7.5 as stated

- **7.4** (for $m = 3 + 4k$: $G_{m,n}$ is 1,2-efficient iff
  $n \notin \{3 + 4k + 2(j-1) : 1 \le j \le 2(k+1)\}$). With $k = 1$, $n = 11 = 7 + 2 \cdot 2$ is
  excluded, so $G_{7,11}$ would not be 1,2-efficient. With $k = 2$, $n = 7 < 11$ is not excluded,
  so $G_{11,7}$ would be. Since $G_{7,11} \cong G_{11,7}$, the statement is inconsistent. This needs
  no computation.
- **7.5** (for $m = 5 + 4k$: $G_{m,n}$ is 1,2-efficient iff
  $n \notin \{5 + 4k + 2(j-1) : 1 \le j \le 2(k+1) - 1\}$). With $k = 0$ the excluded set is
  $\{5\}$, so $G_{5,5}$ would not be 1,2-efficient; $B_{55}$ shows it is. The statement also
  predicts $G_{5,9}$ efficient, while the paper's Theorem 5.8 says it is not (our exhaustive search
  agrees).

## What remains open

The general odd-by-odd case is open. Exhaustive transfer-matrix search for odd $m \le 17$,
$n \le 90$ supports this rule: for odd $m \le n$, $G_{m,n}$ is **not** 1,2-efficient iff
$n \le 2m - 1$ and ($m \equiv 3 \pmod 4$ or $n \ge m + 4$). `verify.py` re-checks it for
$m \le 11$, $n \le 40$. The non-efficiency direction is not proved for infinitely many $m$, and
the Lean file does not formalize any non-efficiency claim.
