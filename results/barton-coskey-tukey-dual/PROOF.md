# Proof

Notation follows Barton, Coskey and Ellis, *Tukey morphisms between finite relations*, ADAM 9
(2026) #P3.08, §1. For a relation $A=(A^-,A^+,A)$ and $r\in A^-$ write
$N(r)=\{c\in A^+ : r\,A\,c\}$ and $Z(r)=A^+\setminus N(r)$.

## Reformulation

For $B=A^\perp$ we have $B^-=A^+$ and $B^+=A^-$. A morphism $A\to A^\perp$ is therefore a pair of
maps $f,g:A^+\to A^-$ such that

$$\text{for all } a,b\in A^+:\quad f(b)\,A\,a \;\Rightarrow\; \neg\, g(a)\,A\,b. \tag{$\star$}$$

(Lean: `hasTukeyMorphism_dual_iff`.)

## Lemma 1 (counting obstruction)

*Let $A$ be finite with $A^-\neq\emptyset$ and $m=|A^+|$. If $2|N(r)|>m$ for every $r\in A^-$,
then $A\not\to A^\perp$.*

*Proof.* Some row satisfies $m<2|N(r)|\le 2m$, so $m>0$. Suppose $(f,g)$ satisfies $(\star)$. Let
$P=\{(a,b)\in(A^+)^2 : f(b)\,A\,a\}$ and $Q=\{(a,b) : g(a)\,A\,b\}$. By $(\star)$, $P\cap Q=\emptyset$,
so $|P|+|Q|\le m^2$. But $|P|=\sum_b|N(f(b))|$ and $2|N(f(b))|>m$ for each of the $m\ge1$ values of
$b$, so $2|P|>m^2$. Likewise $2|Q|>m^2$. Then $2m^2<2(|P|+|Q|)\le2m^2$, a contradiction. $\square$

(Lean: `no_morphism_to_dual_of_row_majority`.)

## Proposition 2 ($\delta(A^\perp)\le2$ gives $A\to A^\perp$)

*If $A^\perp$ has a dominating set and $\delta(A^\perp)\le2$, then $A\to A^\perp$.*

*Proof.* A dominating set of $A^\perp$ is a set $Y\subseteq A^-$ with $\bigcup_{r\in Y}Z(r)=A^+$.
Take one with $|Y|\le2$. For $b\in A^+$ choose $f(b)\in Y$ with $b\in Z(f(b))$. For $a\in A^+$ let
$g(a)$ be an element of $Y$ different from $f(a)$ if there is one, and $g(a)=f(a)$ otherwise.
Since $|Y|\le2$, every element of $Y$ other than $f(a)$ equals $g(a)$.

Suppose $f(b)\,A\,a$. If $f(b)=f(a)$, then $a\in Z(f(a))$ contradicts $f(a)\,A\,a$. So
$f(b)\ne f(a)$, hence $g(a)=f(b)$, and $b\in Z(f(b))$ gives $\neg\,g(a)\,A\,b$. $\square$

(Lean: `morphism_to_dual_of_dual_domNum_le_two`. Corollary 3.4.7 of Barton's thesis treats the
case $\delta(A^\perp)=2$.)

## Proposition 3 (the co-Fano relation)

Let $\ell_i=\{i,i+1,i+3\}\subseteq\mathbb Z_7$ be the lines of the Fano plane. The co-Fano relation
$\bar F$ has rows the lines, columns the points, and $\ell\,\bar F\,p$ iff $p\notin\ell$. Any two
points lie on a common line, and any two lines miss a common point.

- $\delta(\bar F)=3$. A set $Y$ of points is dominating iff no line contains $Y$. A set of at most
  two points lies in a pair $\{p,q\}$, which lies on a line. The set $\{0,1,2\}$ lies on no line.
- $\delta(\bar F^\perp)=3$. A set $Y$ of lines is dominating for $\bar F^\perp$ iff it covers all
  points. Two lines miss a common point. The lines $\ell_0,\ell_4,\ell_6$ through $0$ cover
  $1+3\cdot2=7$ points.
- Every line is related to $4>7/2$ points, so Lemma 1 gives $\bar F\not\to\bar F^\perp$. $\square$

So $\delta(\bar F)\ge\delta(\bar F^\perp)$ and $\bar F\not\to\bar F^\perp$: Question 5.1 has a
negative answer. (Lean: `coFano_domNum`, `coFano_dual_domNum`, `coFano_no_morphism_to_dual`,
`barton_coskey_ellis_question_5_1_false`.)

## Proposition 4 (the family $A_k$)

Let $k\ge3$, $j=k-1$ and $m=j^2+1$. The relation $A_k$ has rows the $j$-subsets $Z\subseteq[m]$,
columns $[m]$, and $Z\,A_k\,c$ iff $c\notin Z$.

- $\delta(A_k)=k$. A set $Y\subseteq[m]$ is dominating iff $Y\not\subseteq Z$ for every row $Z$.
  If $|Y|\le j$, then $Y$ extends to a $j$-subset (as $j\le m$), so $Y$ is not dominating. Any
  $(j+1)$-subset is dominating; one exists because $j+1\le m$.
- $\delta(A_k^\perp)=k$. A dominating set of $A_k^\perp$ is a family of $j$-subsets covering
  $[m]$. A family of $t$ sets covers at most $tj$ points, and $m>j\cdot j$, so $t\ge j+1$.
  Conversely, by induction on $t$, any set of at most $tj$ points is covered by at most $t$
  $j$-subsets: remove $\min(j,|S|)$ points of $S$, extend them to a $j$-subset, and cover the rest
  with $t-1$ sets. Since $m\le(j+1)j$, $j+1$ sets suffice.
- Each row is related to $m-j$ columns, and $2(m-j)>m$ iff $m>2j$ iff $(j-1)^2>0$, which holds
  for $j\ge2$. Lemma 1 gives $A_k\not\to A_k^\perp$. $\square$

(Lean: `subsetRel_domNum`, `cover_exists`, `subsetRel_dual_domNum`,
`subsetRel_no_morphism_to_dual`, `familyA_domNum`, `familyA_dual_domNum`,
`familyA_no_morphism_to_dual`.)

## Conclusion

Question 5.1 holds for every relation with $\delta(A^\perp)\le2$ (Proposition 2) and fails at every
level $\delta(A)=\delta(A^\perp)=k\ge3$ (Propositions 3 and 4). (Lean:
`barton_coskey_ellis_question_5_1_threshold`.)

Lemma 1 is sufficient but not necessary for $A\not\to A^\perp$. The $6\times7$ relation with rows
`1011010, 0000111, 1100100, 1110011, 0101001, 0011100` has $\delta=\delta^\perp=3$, rows with 3 to
5 ones, and no morphism to its dual (exact search in `verify.py`).
