# Proof of Tran–Tsujie Conjecture 1.17

## Setting

T. N. Tran and S. Tsujie, *A type B analog of the Ish arrangement*, Algebraic Combinatorics 8(1) (2025) 267–294, doi:10.5802/alco.405.

**Definition 1.15.** Let $G = ([\ell], E_G, L_G)$ with $L_G \subseteq [\ell]$ and $E_G \subseteq \{(i, j) : 1 \le i < j \le \ell\}$. With $\mathrm{Cox}(B_\ell) = \{x_i = 0 : i \in [\ell]\} \cup \{x_i \pm x_j = 0 : i < j\}$,
$$\mathcal S(G) = \mathrm{Cox}(B_\ell) \cup \{x_i = 1 : i \in L_G\} \cup \{x_i - x_j = 1 : (i, j) \in E_G\},$$
$$\mathcal I(G) = \mathrm{Cox}(B_\ell) \cup \{x_i = 1 : i \in L_G\} \cup \{x_i = \ell + 2 - j : (i, j) \in E_G\}.$$

**Conjecture 1.17.** $\mathcal S(G)$ and $\mathcal I(G)$ have the same characteristic polynomial for every digraph $G$.

**Board.** Let $B_G \subseteq [\ell] \times [\ell + 1]$ consist of the cells $(i, j)$ for $(i, j) \in E_G$ and $(i, \ell + 1)$ for $i \in L_G$. A $k$-rook placement is a set of $k$ cells with distinct rows and distinct columns, and $r_k(G)$ is the number of them.

## Theorem

For every $\ell \ge 0$ and every digraph $G$,
$$\chi_{\mathcal S(G)}(t) = \chi_{\mathcal I(G)}(t) = F_G(t) := \sum_{k \ge 0} (-1)^k r_k(G) \prod_{s=k}^{\ell-1} (t - 1 - 2s).$$
Moreover, for every odd $q \ge 2\ell + 1$, prime or composite, the complements of $\mathcal S(G)$ and $\mathcal I(G)$ in $(\mathbb Z/q\mathbb Z)^\ell$ both have $F_G(q)$ points.

*Checks.* For $G = \emptyset$ only $r_0 = 1$ is nonzero, and $F_G(t) = \prod_{s=0}^{\ell-1}(t - 1 - 2s)$ is $\chi$ of $\mathrm{Cox}(B_\ell)$. For an out-star at one vertex with $n$ edges and loops, $r_1 = n$ and $r_k = 0$ for $k \ge 2$, so $F_G(t) = (t - 1 - n)\prod_{s=1}^{\ell-1}(t - 1 - 2s)$. These are the exponents $\{1, 3, \dots, 2\ell - 1\}$ with $1$ replaced by $n + 1$, as in Theorem 1.16.

## Step 1: complement counts

Fix an odd $q = 2m + 1 \ge 2\ell + 1$, so $\ell \le m$. Every class of $\mathbb Z/q\mathbb Z$ other than $0$ is $\pm c$ for a unique $c \in [1, m]$. Let $C \subseteq (\mathbb Z/q\mathbb Z)^\ell$ be the complement of $\mathrm{Cox}(B_\ell)$: all $x_i \ne 0$ and the $x_i$ lie in pairwise distinct classes $\{\pm c\}$.

The non-Coxeter hyperplanes of either arrangement are indexed by the cells of $B_G$. Write $H^X_\omega$ for the hyperplane of cell $\omega$ in $X \in \{\mathcal S, \mathcal I\}$ and $H^X_T = \bigcap_{\omega \in T} H^X_\omega$. Inclusion–exclusion gives
$$N_X(q) = \sum_{T \subseteq B_G} (-1)^{|T|}\, |C \cap H^X_T|.$$

**Claim.** If $T$ is not a rook placement, then $C \cap H^X_T = \emptyset$. If $T$ is a rook placement with $|T| = k$, then
$$|C \cap H^X_T| = \prod_{s=k}^{\ell-1} 2(m - s) = \prod_{s=k}^{\ell-1} (q - 1 - 2s).$$

The claim gives $N_{\mathcal S}(q) = N_{\mathcal I}(q) = \sum_k (-1)^k r_k(G) \prod_{s=k}^{\ell-1}(q - 1 - 2s) = F_G(q)$.

### Ish side

The cell $(i, j)$ gives the equation $x_i = \ell + 2 - j$; for a loop $j = \ell + 1$ and the value is $1$. Values lie in $[1, \ell]$, and different columns give different values.

- Two cells in one row with different columns prescribe different values to one coordinate. These values differ modulo $q$ because $q > \ell$, so $H^{\mathcal I}_T = \emptyset$.
- Two cells $(i, j)$, $(i', j)$ in one column with $i \ne i'$ force $x_i = x_{i'}$, so $C \cap H^{\mathcal I}_T = \emptyset$.

If $T$ is a rook placement, it fixes $k$ coordinates to $k$ distinct values in $[1, \ell]$. They are nonzero and lie in distinct classes, since $2 \le c + c' \le 2\ell < q$. Each of the remaining $\ell - k$ coordinates chooses an unused class and a sign, which gives $2^{\ell-k}(m - k)(m - k - 1)\cdots(m - \ell + 1) = \prod_{s=k}^{\ell-1} 2(m - s)$ points.

### Shi side

The cell $(i, j)$ with $j \le \ell$ gives $x_i = x_j + 1$, and the loop cell $(i, \ell + 1)$ gives $x_i = 1$. If $T$ is not a rook placement, one of the following holds, and each forces a Coxeter equation:

- two cells $(i, j)$, $(i', j)$ with $j \le \ell$: $x_i = x_j + 1 = x_{i'}$;
- two cells $(i, j)$, $(i, j')$ with $j, j' \le \ell$: $x_j = x_i - 1 = x_{j'}$;
- cells $(i, \ell + 1)$ and $(i, j)$: $x_j = x_i - 1 = 0$;
- two loop cells $(i, \ell + 1)$, $(i', \ell + 1)$: $x_i = x_{i'} = 1$.

Let $T$ be a rook placement. Its edge cells form a directed graph with in- and out-degree at most $1$, and it has no cycles because $i < j$ on every edge. So $[\ell]$ splits into vertex-disjoint directed paths. On a path $v_1 \to \dots \to v_p$ the equations say $x_{v_a} = x_{v_p} + (p - a)$, so the path takes the values $t, t + 1, \dots, t + p - 1$ for a free $t$. There is at most one loop cell. If there is one, at vertex $i$, then $i$ has no outgoing edge, so $i$ ends its path. Its path has $a$ vertices, $t = 1$, and the values are $1, \dots, a$. Let the other $r$ paths have $p_1, \dots, p_r$ vertices. The number of paths is $\ell$ minus the number of edge cells, so $r = \ell - k$ and $a + \sum_u p_u = \ell$ (with $a = 0$ if there is no loop cell).

A point is in $C$ iff no value is $0$ and the $\ell$ values lie in pairwise distinct classes. The loop path uses the classes $1, \dots, a$. Free path $u$ uses the block $B_u = \{t_u, \dots, t_u + p_u - 1\} \subseteq \mathbb Z/q\mathbb Z$.

**Folding lemma.** Let $B = \{t, \dots, t + p - 1\} \subseteq \mathbb Z/q\mathbb Z$ with $0 \notin B$ and $B \cap (-B) = \emptyset$. Then $B \subseteq \{1, \dots, m\}$ or $B \subseteq \{m + 1, \dots, 2m\} = -\{1, \dots, m\}$.

*Proof.* Since $0 \notin B$ and $p < q$, $B$ is an interval of integers inside $[1, 2m]$. If it met both halves, it would contain $m$ and $m + 1 = -m$. $\square$

So a block in $C$ is either $I$ or $-I$ for an interval of classes $I = [c, c + p_u - 1] \subseteq [1, m]$, and each choice of $I$ and sign gives exactly one $t_u$. Hence the admissible tuples $(t_u)$ correspond to a sign vector in $\{\pm\}^r$ together with $r$ labelled, pairwise disjoint intervals of lengths $p_1, \dots, p_r$ inside $[a + 1, m]$. This uses $a \le \ell \le m$.

**Stars and bars.** The line $[a + 1, m]$ has $m - a$ cells, of which $f = m - a - \sum_u p_u = m - \ell \ge 0$ stay free. An arrangement is an ordering of the $r$ intervals ($r!$ ways) and a distribution of the $f$ free cells into $r + 1$ gaps ($\binom{f + r}{r}$ ways), so there are $r!\binom{f + r}{r} = (m - \ell + r)(m - \ell + r - 1)\cdots(m - \ell + 1)$ arrangements. The total is
$$2^r (m - \ell + r)\cdots(m - \ell + 1) = \prod_{u=1}^{r} 2(m - \ell + u) = \prod_{s=k}^{\ell-1} 2(m - s),$$
the same as on the Ish side. This proves the claim. $\square$

## Step 2: characteristic polynomials

For a finite set $\mathcal A$ of affine hyperplanes with integer coefficients, Whitney's theorem gives
$$\chi_{\mathcal A}(t) = \sum_{\substack{S \subseteq \mathcal A \\ \bigcap S \ne \emptyset}} (-1)^{|S|}\, t^{\dim \bigcap S},$$
where nonemptiness and dimension are taken over $\mathbb Q$.

**Finite field method** (Athanasiadis, Adv. Math. 122 (1996), Theorem 2.2). There is $P_0$ such that $|\mathbb F_p^\ell \setminus \bigcup \mathcal A| = \chi_{\mathcal A}(p)$ for every prime $p \ge P_0$.

*Proof.* Let $S \subseteq \mathcal A$, with system $A_S x = c_S$ of rank $r$ over $\mathbb Q$. There is a factorization $A_S = B (X A_S)$ with $B$ of width $r$ and $X B = I_r$. Clearing denominators gives integer matrices $B', X', Y'$ and a positive integer $N_S$ with $B' X' A_S = N_S A_S$ and $X' A_S Y' = N_S I_r$. For $p \nmid N_S$ these identities show that $A_S$ has rank exactly $r$ over $\mathbb F_p$. Apply the same argument to the augmented matrix $[A_S \mid c_S]$. Then for $p$ outside a finite set, the system over $\mathbb F_p$ is solvable iff it is solvable over $\mathbb Q$, and then it has $p^{\ell - r}$ solutions. Inclusion–exclusion over $S \subseteq \mathcal A$ gives $|\mathbb F_p^\ell \setminus \bigcup \mathcal A| = \chi_{\mathcal A}(p)$ for all primes beyond the finitely many divisors of $\prod_S N_S$. $\square$

By Step 1, $\chi_{\mathcal S(G)}(p) = F_G(p) = \chi_{\mathcal I(G)}(p)$ for all large primes $p$. Two polynomials that agree at infinitely many integers are equal, so $\chi_{\mathcal S(G)} = \chi_{\mathcal I(G)} = F_G$. $\blacksquare$

## Remarks

- Step 1 holds for composite odd $q \ge 2\ell + 1$ as well; only $q$ odd and $q > 2\ell$ are used.
- In the Lean file the Shi count is organized differently. Points are moved to integer vectors $y \in [-m, m]^{\ell+1}$ with an extra coordinate $y_{\ell+1} = 0$, so that the loop cell becomes an ordinary edge to that coordinate. The edges of $T$ are contracted one at a time into integer blocks (`card_Cfg_contract`). The number of placements of blocks of lengths $p_v$ with pairwise disjoint classes in $[-M, M]$ is then computed by recursion on $M$: either no block contains the class $M$, or exactly one block does, in one of two positions (`card_Cfg_empty`).
