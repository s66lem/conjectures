# Proof of O'Brien–Quinlan Conjecture 8.2

**Theorem.** For every $n \ge 3$, the least $k$ such that the set $SA_k$ of singular $k \times k$ alternating sign matrices contains a multiplicative group isomorphic to $S_n$ is $k = n + 4$.

Source: C. O'Brien and R. Quinlan, *Groups of singular alternating sign matrices*, Electron. J. Linear Algebra **41** (2025), 288–303, arXiv:2405.13611, Conjecture 8.2. The upper bound $k \le n + 4$ is their Theorem 5.4 (reproved in §7). The paper verifies the conjecture for $n = 3, 4$ by computer.

## 0. Conventions

A vector $v \in \mathbb{Q}^k$ is an *ASM vector* if every initial sum $v_1 + \dots + v_j$ lies in $\{0, 1\}$ and $v_1 + \dots + v_k = 1$. A $k \times k$ rational matrix is an ASM if all its rows and columns are ASM vectors. This is the usual definition: entries lie in $\{-1, 0, 1\}$ and nonzero entries alternate $1, -1, \dots, 1$ along every row and column. Write $e_i$ for the standard basis vectors and $\mathbf{1}$ for the all-ones vector.

$SA_k$ contains a group isomorphic to $G$ iff there is an injective map $f : G \to \mathrm{Mat}_k(\mathbb{Q})$ with $f(gh) = f(g)f(h)$ whose values are singular ASMs. Put $E = f(1)$. Then $E^2 = E$, $E f(g) = f(g) = f(g) E$ and $f(g^{-1}) f(g) = E$.

All representations below are over $\mathbb{Q}$ and finite-dimensional. A *double transposition* is a product $(a\,b)(c\,d)$ of two disjoint transpositions.

## 1. Two elementary facts

**(U) Unipotence.** Let $T$ be an endomorphism with $T^m = 1$ for some $m \ge 1$, and let $X \le Y$ be subspaces with $Tx = x$ for $x \in X$ and $Ty - y \in X$ for $y \in Y$. Then $Ty = y$ for all $y \in Y$.

*Proof.* With $N = T - 1$ we have $N y \in X$ and $T(Ny) = Ny$, so by induction $T^j y = y + j\,Ny$. For $j = m$ this gives $m\,Ny = 0$, hence $Ny = 0$ since $\mathrm{char}\,\mathbb{Q} = 0$. $\square$

**(L1) Lines.** If $\dim S \le 1$ and $0 \ne v \in S$, then every $x \in S$ is a multiple of $v$.

## 2. The degree bound for $S_n$ over $\mathbb{Q}$

**Theorem A.** Let $|\alpha| = n \ge 4$ and let $\rho$ be a representation of $\mathrm{Sym}(\alpha)$ on $W$ in which every double transposition acts nontrivially. Then $\dim W \ge n - 1$.

For a transposition $t$ write $W_\pm(t) = \ker(\rho(t) \mp 1)$. Since $\rho(t)^2 = 1$, $W = W_+(t) \oplus W_-(t)$, and $x - \rho(t)x \in W_-(t)$ for every $x$.

**Lemma A1 (disjoint lines).** Suppose $\dim W_-(t) \le 1$ for all transpositions $t$. If $s, t$ are disjoint transpositions and $v \ne 0$ satisfies $\rho(s)v = \rho(t)v = -v$, then $\rho(st) = 1$, which contradicts the hypothesis of Theorem A.

*Proof.* By (L1), $x - \rho(t)x = a v$ and $x - \rho(s)x = b v$. Then $y := \rho(st)x - x = (a - b)v$. Since $s, t$ commute, $(st)^2 = 1$, so $\rho(st)y = -y$. But $\rho(st)v = v$, so $\rho(st)y = y$. Hence $y = 0$. $\square$

**Lemma A2 (reflection bound).** If $\dim W_-(t_0) \le 1$ for one transposition $t_0$, then $\dim W \ge n - 1$.

*Proof.* All transpositions are conjugate, and $\rho(g)$ maps $W_-(t)$ into $W_-(gtg^{-1})$. So $\dim W_-(t) \le 1$ for every transposition $t$.

If $W_-(t_0) = 0$, then $\rho(t_0) = 1$, hence $\rho(t) = 1$ for all transpositions, and every double transposition acts trivially. So we may fix $t = (o\,p)$ and $v \ne 0$ with $W_-(t) = \mathbb{Q}v$.

1. *Disjoint transpositions fix $v$.* Let $s = (x\,y)$ with $x, y \notin \{o, p\}$. Then $s$ commutes with $t$, so $\rho(s)v \in W_-(t)$ and $\rho(s)v = cv$. From $\rho(s)^2 = 1$ we get $c = \pm 1$, and $c = -1$ is excluded by A1.
2. *The relation in $\mathrm{Sym}\{o, p, y\}$.* Put $u_y = \rho((p\,y))v$ (so $u_p = v$). For $y \notin \{o, p\}$ write $\rho(t)u_y = u_y + c v$. The identities $(o\,y) = (p\,y)(o\,p)(p\,y)$ and $(o\,p)(p\,y) = (o\,y)(o\,p)$ give $\rho((o\,y))v = v + c\,u_y$ and $\rho(t)u_y = -v - c\,u_y$. Comparing, $(1 + c)(u_y + v) = 0$.
   - If $u_y = -v$, pick $w \notin \{o, p, y\}$. Using step 1, $(p\,w) = (y\,w)(p\,y)(y\,w)$ negates $v$, and so does $(o\,y)$. This contradicts A1.
   - Hence $c = -1$, that is, $\rho(t)u_y = u_y - v$.
3. *Star relations.* From step 2 and step 1 one gets, for $x, y \ne o$:
   - $\rho((o\,y))u_y = -u_y$;
   - $\rho((o\,y))u_x = u_x - u_y$ for $x \ne y$.
   (Use $(o\,y) = (p\,y)(o\,p)(p\,y)$, and $\rho((p\,y))u_x = u_x$ for $x, y \notin \{o, p\}$, which follows from $(p\,y)(p\,x) = (p\,x)(x\,y)$ and step 1.)
4. *Independence.* Suppose $\sum_{x \ne o} c_x u_x = 0$ and put $S = \sum_x c_x$. Applying $1 - \rho((o\,y))$ and using step 3 gives $(S + c_y)u_y = 0$, so $c_y = -S$ for every $y$. Summing, $S = -(n - 1)S$, so $S = 0$ and all $c_y = 0$.

The $n - 1$ vectors $u_x$ ($x \ne o$) are linearly independent. $\square$

**Proof of Theorem A.** Induct on $n$. Suppose $\dim W \le n - 2$ and fix a transposition $\tau = (p\,q)$. Since $\dim W_+(\tau) + \dim W_-(\tau) \le \dim W$, we claim one of $W_\pm(\tau)$ has dimension at most $1$.

- If $n \le 5$, this holds because $\dim W \le 3$.
- If $n \ge 6$, let $H = \mathrm{Sym}(\alpha \setminus \{p, q\})$, which has $n - 2 \ge 4$ points. $H$ commutes with $\tau$ and preserves $W_\pm(\tau)$.
  - Suppose some double transposition $z_1 \in H$ is trivial on $W_+$ and some $z_2 \in H$ is trivial on $W_-$. Since $z_1, z_2$ are conjugate in $H$, $z_1$ is trivial on both, hence on $W$. That is a contradiction.
  - So the hypothesis of Theorem A holds for $H$ on $W_+$ or on $W_-$. By induction that space has dimension $\ge n - 3$, and the other has dimension $\le 1$.

If $\dim W_-(\tau) \le 1$, Lemma A2 gives $\dim W \ge n - 1$. If $\dim W_+(\tau) \le 1$, apply Lemma A2 to the sign twist $\mathrm{sgn} \otimes \rho$: it negates $\rho(\tau)$, so it swaps $W_+$ and $W_-$, and it agrees with $\rho$ on double transpositions. Either way we contradict $\dim W \le n - 2$. $\square$

**Lemma A3 ($n = 3$).** If a 3-cycle acts nontrivially on $W$, then $\dim W \ge 2$. Indeed, if $\dim W \le 1$ all endomorphisms commute, and $c = (0\,1)(1\,2)(0\,1)(1\,2)$ would act as $\rho((0\,1))^2\rho((1\,2))^2 = 1$.

**Corollary A4.** Let $n \ge 3$ and fix $z \in S_n$: a 3-cycle if $n = 3$, a double transposition if $n \ge 4$. Let $A \le B$ be $S_n$-invariant subspaces of a representation $V$, and suppose $\rho(z)b - b \notin A$ for some $b \in B$. Then $\dim B - \dim A \ge n - 1$.

*Proof.* Apply Theorem A (all double transpositions are conjugate to $z$) or Lemma A3 to $B / A$. $\square$

**Corollary A5.** Every faithful representation of $S_n$ ($n \ge 3$) has dimension $\ge n - 1$. If the dimension is exactly $n - 1$, its only invariant subspaces are $0$ and $V$.

*Proof.* The bound is A4 with $A = 0$, $B = V$. For irreducibility, let $U$ be invariant.
- If $z$ moves a vector of $U$, then A4 gives $\dim U \ge n - 1$.
- Otherwise $z$ fixes $U$. If $z$ also acts trivially on $V/U$, then (U) gives $\rho(z) = 1$, a contradiction. So A4 applies to $U \le V$ and gives $\dim U = 0$. $\square$

## 3. Groups of singular ASMs

Let $f : G \to SA_k$ be as in §0, with $G$ finite, and let $V = \{x : Ex = x\}$.

- $\rho(g) = f(g)|_V$ is a faithful representation of $G$. Indeed, $f(g)y = f(g)Ey$, so $\rho(g) = 1$ forces $f(g) = E = f(1)$.
- $E \ne I$ because $\det E = 0$, and $k \ge 1$.

**The set $C''$.** Let $C''$ be the set of $c$ such that column $c$ of every $f(g)$ is a unit vector and $Ee_c = e_c$. Write $f(g)e_c = e_{\gamma_g(c)}$ for $c \in C''$.

1. **$C''$ is permuted.** For $c \in C''$:
   - $f(h)e_{\gamma_g(c)} = f(hg)e_c$ is a unit vector;
   - $Ee_{\gamma_g(c)} = f(g)e_c = e_{\gamma_g(c)}$.
   So $\gamma_g(c) \in C''$. Moreover $\gamma_{g^{-1}}\gamma_g = \mathrm{id}$ on $C''$, because $f(g^{-1})f(g) = E$. Hence every $\gamma_g$ is a permutation of $C''$.
2. **Nonempty.** Column $1$ of an ASM is a unit vector, since its entries are initial row sums of length one. If $Ee_1 = e_i$, then $i \in C''$, because $f(g)e_i = f(g)Ee_1 = f(g)e_1$ and $Ee_i = E^2e_1 = e_i$. The same holds for the last column.
3. **Proper.** If $C''$ were everything, then $E = I$.

**Fixed vectors.** $\mathbf{1} \in V$ is fixed (row sums are $1$), and $t = \sum_{c \in C''} e_c \in V$ is fixed (by 1). They are independent by 2 and 3. Let $F = \mathrm{span}(\mathbf{1}, t)$, so $\dim F = 2$.

**Faithful quotient.** $G$ acts faithfully on $V/F$. If $g$ acts trivially there, then (U) with $X = F$, $Y = V$ gives $\rho(g) = 1$. So $\dim(V/F) = \dim V - 2$.

**Lemma 3.2 (nullity $\ge 2$).** $\dim V \le k - 2$; see §4.

**Theorem B (general bound).** If $SA_k$ contains a group isomorphic to a finite group $G$, then $G$ has a faithful $\mathbb{Q}$-representation of degree $d$ with $d + 4 \le k$. For $G = S_n$, $n \ge 3$: $\dim V \ge n + 1$ by A5, and $k \ge n + 3$.

## 4. Idempotent ASMs: Lemma 3.2 and Theorem 3.3

Let $E \ne I$ be an idempotent ASM. Call $i$ *trivial* if row $i$ and column $i$ of $E$ are $e_i$. Let $a$ and $b$ be the least and the largest nontrivial index.

**Structure at the ends.** All indices before $a$ are trivial, so for $c \ge a$ the entry $E_{ac}$ equals an initial column sum, which lies in $\{0, 1\}$. For $c < a$, $E_{ac} = 0$. Hence row $a$ is a unit row $e_{j_1}^T$ with $j_1 \ge a$. The same argument applies at $b$ with final sums, and to columns via $E^T$. This gives:
- row $a = e_{j_1}^T$, row $b = e_{j_2}^T$;
- column $a = e_{i_1}$, column $b = e_{i_2}$.

Moreover:
- $j_1 \ne a$, since otherwise $E_{aa} = 1$ and $a$ is trivial.
- $j_1$ is nontrivial, since $E_{aj_1} = 1$, so $j_1 \le b$.
- $j_1 \ne b$: otherwise $(E^2)_{ab} = E_{bb} = 1$, so column $b$ has two $1$s.

So $a < j_1, j_2, i_1, i_2 < b$. The corner identities $(E^2)_{xy} = E_{xy} = 0$ for $x, y \in \{a, b\}$ give $\{i_1, i_2\} \cap \{j_1, j_2\} = \emptyset$.

**Lemma 3.2.** If $x \in V$, then $x_a = (Ex)_a = x_{j_1}$ and $x_b = x_{j_2}$. Let $K = \{x : x_a = x_{j_1},\ x_b = x_{j_2}\}$. Then $K \cap \mathrm{span}(e_a, e_b) = 0$, so $\dim V \le \dim K \le k - 2$. $\square$

**Theorem 3.3.** If $\mathrm{rank}\,E = k - 2$, there are positions $s_1 < s_2 < s_3 < s_4 < s_5$ with $E$ or $E^T$ equal to $E_1(s)$. Here $E_1(s)$ is the matrix whose columns are:
- column $s_1$: $e_{s_4}$;
- column $s_5$: $e_{s_2}$;
- column $s_3$: $e_{s_1} - e_{s_2} + e_{s_3} - e_{s_4} + e_{s_5}$;
- every other column $c$: $e_c$.

This is $E_1$ of the paper placed at $s_1, \dots, s_5$, with the identity elsewhere.

*Proof.* Now $V = K$ by dimension, so $Ex = x$ for every $x \in K$. This determines the columns:
- for $c \notin \{a, b, j_1, j_2\}$, $e_c \in K$, so column $c$ is $e_c$;
- if $j_1 = j_2 = j$, then $e_a + e_b + e_j \in K$, so column $j$ is $e_a + e_b + e_j - e_{i_1} - e_{i_2}$;
- if $j_1 \ne j_2$, then $e_a + e_{j_1}, e_b + e_{j_2} \in K$, so column $j_1$ is $e_a + e_{j_1} - e_{i_1}$ and column $j_2$ is $e_b + e_{j_2} - e_{i_2}$.

*Case $j_1 = j_2 = j$.*
- $i_1 \ne i_2$, since otherwise column $j$ has an entry $-2$.
- Row $i_1$ is $e_a + e_{i_1} - e_j$. Alternation forces $j < i_1$, since otherwise the initial sum at $i_1$ is $2$.
- Column $j$ then forces $i_2 < j$, since otherwise the initial sum at $j$ is $2$.
- Hence $E = E_1(a, i_2, j, i_1, b)$.

*Case $j_1 \ne j_2$.* If $i_1 \ne i_2$, row $i_1$ is $e_a + e_{i_1} - e_{j_1}$, which forces $j_1 < i_1$. But column $j_1$ forces $i_1 < j_1$, a contradiction. So $i_1 = i_2$. Then $E^T$ falls under the first case, because $E^T$ has the same trivial indices, its fixed space also has codimension two, and its extreme rows are $e_{i_1} = e_{i_2}$. $\square$

The proof printed in the paper is garbled; this version is self-contained.

## 5. The set $C''$ when $k = n + 3$

Let $G = S_n$, $n \ge 3$, and $k = n + 3$. Then $\dim V = n + 1$ by §3 and Lemma 3.2. Let $c = |C''|$ and $U' = \mathrm{span}(\mathbf{1}, e_x : x \in C'')$. This space is invariant, has dimension $c + 1$ and contains $F$. Let $z$ be as in A4.

- If $z$ moves some $u \in U'$ modulo $F$, A4 gives $(c + 1) - 2 \ge n - 1$. Since $c + 1 \le n + 1$, this means $c = n$.
- Otherwise (U) gives $\rho(z)|_{U'} = 1$. As $\rho(z) \ne 1$, (U) again shows that $z$ moves some vector modulo $U'$. Then A4 gives $(n + 1) - (c + 1) \ge n - 1$, so $c = 1$.

So $|C''| \in \{1, n\}$.

## 6. Excluding $k = n + 3$

By Theorem B, $k \ge n + 3$. Suppose $k = n + 3$. Then $E$ has nullity two, so by Theorem 3.3, $E$ or $E^T$ equals $E_1(s)$. The transposed group $g \mapsto f(g^{-1})^T$ is again a valid group with identity $E^T$, so we may assume $E = E_1(s)$.

**$C''$ avoids $s_1, s_3, s_5$.** Columns $s_1, s_3, s_5$ of $E$ differ from $e_{s_1}, e_{s_3}, e_{s_5}$. So $C''$ lies in the complement $R$ of $\{s_1, s_3, s_5\}$, and $|R| = n$.

**$|C''| = 1$ is impossible.** The first column of $E$ is $e_{s_4}$ if $s_1 = 1$, and $e_1$ otherwise. The last column is $e_{s_2}$ if $s_5 = k$, and $e_k$ otherwise. Both indices lie in $C''$ by §3.2. In each of the four cases two distinct indices would lie in a one-element set.

**$|C''| = n$ is impossible.** Here $C'' = R$, so $s_2, s_4 \in C''$. For $B = f(g)$:
- column $s_1$ of $B$ equals $Be_{s_4}$, and column $s_5$ equals $Be_{s_2}$, because $B = BE$;
- the row sums give column $s_3$ of $B$ as $e_{s_1} + e_{s_3} + e_{s_5} - e_{\gamma_g(s_2)} - e_{\gamma_g(s_4)}$, using $\sum_{c \in C''} B_{rc} = (Bt)_r = t_r$.

Hence $B$ is determined by $\gamma_g$. The map $g \mapsto \gamma_g \in \mathrm{Sym}(C'')$ is therefore injective, and since both groups have order $n!$ it is bijective.

Since $n \ge 3$, some $z \in C''$ differs from $s_2$ and $s_4$. Take $\gamma_g = (s_4\,z)$ if $z < s_3$, and $\gamma_g = (s_2\,z)$ if $z > s_3$. Then $\gamma_g(s_2)$ and $\gamma_g(s_4)$ lie on the same side of $s_3$, and column $s_3$ of $f(g)$ fails the ASM condition:
- if both lie below $s_3$, the initial sum at the larger of the two is at most $-1$;
- if both lie above $s_3$, the initial sum at $s_3$ is $2$. $\square$

So $k \ge n + 4$.

## 7. Theorem 5.4: $S_n \hookrightarrow SA_{n+4}$

Index $\{1, \dots, n + 4\}$ as $T_0, T_1, m_1, \dots, m_n, B_0, B_1$ in this order. Fix $i_0 \in \{1, \dots, n\}$ and let $w = e_{T_0} - e_{T_1} - e_{B_0} + e_{B_1}$. Define $\theta(\sigma)$ by its columns:
- columns $T_0$ and $B_0$: $e_{B_0}$;
- columns $T_1$ and $B_1$: $e_{T_1}$;
- column $m_x$: $e_{m_{\sigma x}}$, plus $w$ when $\sigma x = i_0$.

Then:
- **Homomorphism.** $\theta(\sigma)w = e_{B_0} - e_{T_1} - e_{B_0} + e_{T_1} = 0$, so $\theta(\sigma)\theta(\tau) = \theta(\sigma\tau)$, checked column by column.
- **Injective.** Column $m_x$ has a $1$ in row $m_{\sigma x}$.
- **Singular.** Rows $T_0$ and $B_1$ are both $e_{m_{\sigma^{-1} i_0}}^T$.
- **ASM.** The columns are $e_c$ or $e_{T_0} - e_{T_1} + e_{m_{i_0}} - e_{B_0} + e_{B_1}$. The rows are:
  - $e_{m_{\sigma^{-1} y}}$ (row $m_y$);
  - $e_{m_a}$ (rows $T_0$ and $B_1$), where $a = \sigma^{-1} i_0$;
  - $e_{T_1} - e_{m_a} + e_{B_1}$ (row $T_1$);
  - $e_{T_0} - e_{m_a} + e_{B_0}$ (row $B_0$).

  All of these alternate.

Together with §6 this proves $\min\{k : S_n \hookrightarrow SA_k\} = n + 4$ for all $n \ge 3$. $\blacksquare$
