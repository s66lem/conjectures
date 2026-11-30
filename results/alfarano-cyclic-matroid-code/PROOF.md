# $C_3(9)$ is a representable cyclic matroid that is not a cyclic-code matroid

## Source

G. N. Alfarano, K. Khathuria, S. Tinani, *On cyclic matroids and their applications*, Bull. Inst. Combin. Appl. **104** (2025), 114–152; arXiv:2107.14214.

A *cyclic $k$-matroid* is a rank-$k$ matroid on $\mathbb{Z}_n = \{0, \dots, n-1\}$ whose automorphism group contains $j \mapsto j + 1$. For an $[n, k]_q$ code $C$ with generator matrix $G$, $M_C$ is the column matroid of $G$. Proposition 4.3 of the paper: if $C$ is cyclic, $M_C$ is a cyclic $k$-matroid.

> **Problem 4.8.** Verify the converse of Proposition 4.3: given a representable cyclic $k$-matroid $M$ on $n$ elements, determine if there exists a field $\mathbb{F}_q$ and an $[n, k]_q$ cyclic code $C$ with $M_C = M$.

> **Problem 4.11.** Given a representable cyclic $k$-matroid $M = (\mathbb{Z}_n, \mathcal{B})$, determine if there exists a prime power $q$ and an $(n-k)$-normal element $\alpha \in \mathbb{F}_{q^n}$ such that all the bases of the $\mathbb{F}_q$-span of $\alpha, \alpha^q, \dots, \alpha^{q^{n-1}}$ are given by the sets $\{\alpha^{q^{i_1}}, \dots, \alpha^{q^{i_k}}\}$ where $\{i_1, \dots, i_k\} \in \mathcal{B}$.

The authors conjecture a positive answer to 4.11. Both answers are negative.

## The matroid $C_3(n)$

$C_3(n)$ is the rank-3 matroid on $\mathbb{Z}_n$ whose 3-element dependent sets are the $n$ lines $\{j, j+1, j+3\}$ (mod $n$): a set is independent iff it has at most 3 elements and contains no line. For $n \ge 7$ two lines meet in at most one point, so this is a simple rank-3 paving matroid, and $j \mapsto j+1$ permutes the lines. $C_3(9)$ is the cyclic $9_3$ configuration; its non-collinearity graph is a 9-cycle, so it is not the Pappus configuration.

**$\mathbb{F}_5$ representation of $C_3(9)$** (columns indexed $0, \dots, 8$):
$$(1,0,0),\ (0,1,0),\ (0,0,1),\ (1,1,0),\ (0,1,2),\ (1,1,1),\ (1,3,4),\ (1,4,2),\ (1,0,2).$$
A $3 \times 3$ determinant check of all 84 triples shows that exactly the 9 lines are dependent.

## Lemma 1 (cyclic code ⇒ linear orbit)

Let $C \le F^n$ be a cyclic code over any field $F$, and let $g_j \in C^*$ be the coordinate functional $c \mapsto c_j$. Its coordinates in the dual basis of a basis of $C$ form column $j$ of the corresponding generator matrix, so $M_C$ is the matroid of $(g_j)_j$. There is $B \in \mathrm{End}(C^*)$ with $B^n = 1$ and $g_m = B^m g_0$ for all $m \ge 0$ (indices mod $n$).

*Proof.* The right shift $R$ maps $C$ into $C$ and is injective. Since $C$ is finite-dimensional, $R|_C$ is onto, so the left shift $L = R^{-1}$ also preserves $C$. Let $B$ be the transpose of $L|_C$, so $(B\varphi)(c) = \varphi(Lc)$. Then $(B g_j)(c) = (Lc)_j = c_{j+1}$, so $B g_j = g_{j+1}$. Since $L^n = 1$, $B^n = 1$. ∎

**Converse.** Let $V$ be a vector space over $F$, $B \in \mathrm{End}(V)$, $g \in V$ with $B^n g = g$, and $v_j = B^j g$. Put $\Phi : V^* \to F^n$, $\Phi(\varphi) = (\varphi(v_j))_j$, and $C = \Phi(V^*)$. Since $v_{j+1} = B v_j$ (indices mod $n$), the left shift maps $\Phi(\varphi)$ to $\Phi(\varphi \circ B)$, so $C$ is cyclic. The coordinate functionals $g_j$ of $C$ satisfy $\Phi^*(g_j) = \mathrm{ev}_{v_j}$. Here $\Phi^*$ is injective because $\Phi : V^* \to C$ is onto, and $\mathrm{ev} : V \to V^{**}$ is injective. Hence $M_C$ is the matroid of $(v_j)$.

So the cyclic-code matroids are exactly the matroids of orbits $g, Bg, \dots, B^{n-1} g$ with $B^n g = g$.

## Theorem 1

For every field $F$ and every cyclic code $C \le F^9$, $M_C \ne C_3(9)$.

*Proof.* Suppose $M_C = C_3(9)$ and take $B$, $g = g_0$ from Lemma 1. We use only four facts:

- $\{0,1,2\}$ is a basis, so $g, Bg, B^2 g$ are independent;
- $\{0,1,3\}$ is a line, so $B^3 g = -b\,g - a\,Bg$ for some $a, b \in F$;
- $\{0,1,4\}$ is a basis;
- $B^9 g = g$.

Then $B^m g = c_0^{(m)} g + c_1^{(m)} Bg + c_2^{(m)} B^2 g$, where $c^{(m)}$ are the coefficients of $x^m \bmod (x^3 + ax + b)$. In particular
$$x^9 \equiv (a^3 b - b^3) + (a^4 - 3ab^2)\,x - 3a^2 b\,x^2, \qquad x^4 \equiv -b\,x - a\,x^2 .$$
Since $B^9 g$ is a multiple of $g$ and $g, Bg, B^2 g$ are independent, $c_1 := a^4 - 3ab^2 = 0$ and $c_2 := -3a^2 b = 0$. In every commutative ring
$$a^8 = (a^4 + 3ab^2)\,c_1 - 3b^3\,c_2,$$
so $a^8 = 0$ and $a = 0$. Then $B^4 g = -b\,Bg$, so $g, Bg, B^4 g$ are dependent, contradicting that $\{0,1,4\}$ is a basis. ∎

The argument never uses $c_0 = 1$. It needs only that $B^9 g$ is a scalar multiple of $g$, and this is what makes the inflation below work. (With $c_0 = 1$ one can instead use $b(a^3 - b^2) = c_0$ and $a^5 b = ab\,c_1 - b^2 c_2$.)

## Problems 4.8 and 4.11

**Problem 4.8.** $C_3(9)$ is a cyclic 3-matroid, representable over $\mathbb{F}_5$, and by Theorem 1 it is not $M_C$ for any cyclic code over any field, of any dimension. This answers Problem 4.8 negatively.

**Problem 4.11.** Let $\alpha \in L = \mathbb{F}_{q^n}$ and $K = \mathbb{F}_q$. The Frobenius $\sigma(x) = x^q$ is $K$-linear with $\sigma^i(\alpha) = \alpha^{q^i}$ and $\sigma^n = \mathrm{id}$, because $|L| = q^n$. By the converse of Lemma 1, the matroid of $\alpha, \alpha^q, \dots, \alpha^{q^{n-1}}$ over $K$ is the matroid of a cyclic code over $\mathbb{F}_q$. By Theorem 1 it is never $C_3(9)$, whatever the normality degree of $\alpha$. This answers Problem 4.11 negatively.

## Infinite family on $\mathbb{Z}_{9k}$

For $k \ge 1$ let $M_k$ be the parallel inflation of $C_3(9)$ on $\mathbb{Z}_{9k}$. A set $S$ is independent iff $j \mapsto j \bmod 9$ is injective on $S$ and the image is independent in $C_3(9)$.

- $M_k$ is the matroid of the vectors $u_{j \bmod 9}$, where $u_0, \dots, u_8$ is the $\mathbb{F}_5$ representation above, so it is $\mathbb{F}_5$-representable of rank 3.
- $(j+1) \bmod 9 = ((j \bmod 9) + 1) \bmod 9$ because $9 \mid 9k$, so $M_k$ is cyclic.
- Suppose $M_k = M_C$ for a cyclic code $C$ over a field $F$, with $B$ and $g = g_0$ from Lemma 1. The elements $0, \dots, 4$ of $\mathbb{Z}_{9k}$ reduce to $0, \dots, 4$, so the first three facts of Theorem 1 hold. If $k = 1$, then $B^9 g = g$. If $k \ge 2$, then $0 \ne 9$ in $\mathbb{Z}_{9k}$, but both reduce to $0$, so $\{0, 9\}$ is dependent. Since $g \ne 0$, $B^9 g = g_9 = c\,g$ for some $c$. The proof of Theorem 1 then applies verbatim.

So $M_k$ ($k \ge 1$) is an infinite family of representable cyclic matroids that are not cyclic-code matroids.

## The dual $C_3(9)^*$

$C_3(9)^*$ is a cyclic, $\mathbb{F}_5$-representable matroid of rank 6. For a linear code $C$, $M_{C^\perp} = (M_C)^*$, and $C^\perp$ is cyclic when $C$ is. If $C_3(9)^* = M_C$ with $C$ cyclic, then $C_3(9) = M_{C^\perp}$ with $C^\perp$ cyclic, contradicting Theorem 1. So $C_3(9)^*$ is a counterexample of rank 6. This part is not formalized.

## Theorem 2: $C_3(12)$

$C_3(12)$ is representable over $\mathbb{F}_{11}$, with columns
$(1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,2), (1,1,1), (1,10,7), (1,2,3), (1,9,10), (1,6,5), (1,5,6), (1,0,6)$.
It is not $M_C$ for any cyclic code $C$ over any field. This part is not formalized.

*Proof.* As in Theorem 1, a code representation gives $B$, $g$ with $g, Bg, B^2 g$ independent, $B^3 g = -bg - aBg$ and $B^{12} g = g$. So the matroid is that of $x^j$ in $A = F[x]/(f)$, $f = x^3 + ax + b$, with $f \mid x^{12} - 1$. Let $y = x^4 \in A$, so $y^3 = 1$. The triple $\{0, 4, 8\}$ is not a line, so $1, y, y^2$ are independent. The pairs $\{0, 3\}$ and $\{1, 4\}$ are independent, so $x^3 \ne 1$ and $x^4$ is not a multiple of $x$.

- *Characteristic 3.* $y^3 - 1 = (y - 1)^3$. If $f$ is squarefree, $A$ is a product of fields and $y$ is diagonalizable with eigenvalues cube roots of unity, all equal to $1$, so $y = 1$, a contradiction. Otherwise $\gcd(f, f') \ne 1$ with $f' = a$, so $a = 0$, and $x^4 = -bx$, a contradiction.
- *Characteristic 2.* $x^{12} - 1 = (x^3 - 1)^4$. If $f$ is squarefree, its roots are distinct cube roots of unity, so $f = x^3 - 1$ and $x^3 = 1$, a contradiction. Otherwise $y$ is still diagonalizable, because $y^3 - 1$ is separable. Its eigenvalues are the $r_i^4$ for the roots $r_i$ of $f$ counted with multiplicity, so at most two are distinct and $1, y, y^2$ are dependent, a contradiction.
- *Characteristic $\ne 2, 3$.* $x^{12} - 1$ is separable, so $f$ has distinct roots $r_1, r_2, r_3$ with $\sum r_i = 0$. Scaling $B$ by $r_1^{-1}$ does not change the matroid, so assume the roots are $1, \alpha, \beta$, with $\alpha + \beta = -1$. Independence of $1, y, y^2$ means $1, \alpha^4, \beta^4$ are the three distinct cube roots of unity, so $1 + \alpha^4 + \beta^4 = 0$. With $e = \alpha\beta$, the power sums give $\alpha^4 + \beta^4 + 1 = 2(e - 1)^2$, so $e = 1$. Then $\alpha, \beta$ are the roots of $t^2 + t + 1$, so $f = x^3 - 1$ and $x^3 = 1$, a contradiction. ∎

## Computations (not formalized)

An exact search over all characteristics, using the strike scratch tools, gives: for $7 \le n \le 42$, $C_3(n)$ is a cyclic-code matroid iff $3 \nmid n$ and $n \ne 16$. Code witnesses include $n = 7$ ($\mathbb{F}_8$), $8$ ($\mathbb{F}_9$), $10$ ($\mathbb{F}_{11}$), $11$ ($\mathbb{F}_{23}$). Among all cyclic linear spaces on $\mathbb{Z}_n$, $n \le 11$, $C_3(9)$ is the smallest one that is not a code matroid. Whether $C_3(3m)$ is a non-code matroid for every $m \ge 3$ is open. The triple $\{0, m, 2m\}$ decides this only for $m \le 5$.

## Scope of the Lean formalization

[`lean/Conjectures/AlfaranoCyclicMatroidCode.lean`](../../lean/Conjectures/AlfaranoCyclicMatroidCode.lean) proves:

- Lemma 1 and its converse;
- the $\mathbb{F}_5$ representation and the cyclicity of $C_3(9)$;
- Theorem 1 over an arbitrary field;
- the negations of Problems 4.8 and 4.11;
- the $\mathbb{Z}_{9k}$ family.

$C_3(12)$, the rank-6 dual and the computational table are proved or checked only here and in `verify.py`.
