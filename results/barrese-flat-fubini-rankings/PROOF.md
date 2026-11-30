# Flattened Fubini rankings: proofs

Source: K. Barrese, J. Elder, P. E. Harris, A. Simpson, *Enumerating flat Fubini rankings*, Art Discrete Appl. Math., accepted manuscript 1883 (2026); arXiv:2504.06466.

## Definitions

A **Fubini ranking** of length $n$ is a word $w = w_1 \cdots w_n$ of positive integers in which every entry equals one plus the number of entries strictly smaller than it. The **runs** of $w$ are its maximal strictly increasing factors, and $w$ is **flattened** if the first letters (leaders) of its runs are strictly increasing. Let $s(n,m)$ be the number of flattened Fubini rankings of length $n$ with $m$ runs, and $s_n = \sum_m s(n,m)$.

$E_2(n,k)$ are the second-order Eulerian numbers in the indexing of OEIS A340556: $E_2(0,0)=1$ and $E_2(n+1,k) = k\,E_2(n,k) + (2n+2-k)\,E_2(n,k-1)$. The unsigned Stirling numbers of the first kind satisfy $\left[{n+1 \atop k+1}\right] = n\left[{n \atop k+1}\right] + \left[{n \atop k}\right]$.

## Statements

The paper states:

* **Conjecture 4.3.** $\sum_{n \ge 0} s_n x^n = \sum_{N \ge 0} 2^{-(N+1)} \prod_{i=1}^{N} (1 + x(1+x)^i)$.
* **Conjecture 4.4.** $s(2j+1, j-1) = \sum_{i=0}^{j-1} E_2(2j+1, i)\, 2^i$.

**Proposition 1 (both literal statements fail).** $s_2 = 1$, while the coefficient of $x^2$ on the right of Conjecture 4.3 is $\sum_N N^2/2^{N+1} = 3$. For $j=2$ in Conjecture 4.4, $s(5,1) = 1$ while $E_2(5,0) + 2E_2(5,1) = 2$.

**Theorem A.** Coefficientwise in $x$,
$$\sum_{n,m \ge 0} s(n,m)\, x^n y^m = \sum_{j \ge 0} \frac{(xy)^j (1+x)^{\binom j2}}{\prod_{q=1}^{j} \bigl(2 - (1+x)^q + xy(1+x)^{q-1}\bigr)} .$$
The $j$-th summand is $O(x^j)$, so the sum converges $x$-adically.

**Corollary (corrected Conjecture 4.3).** $\sum_n s_n x^n = 1 + x A(x)$ with
$$A(x) = \sum_{j \ge 0} \frac{x^j (1+x)^{\binom{j+1}2}}{\prod_{i=1}^{j} (2 - (1+x)^i)} ,$$
which is the generating function of OEIS A338793 (its second formula). Moreover, for every $n$,
$$s_{n+1} = \sum_{N \ge 0} 2^{-(N+1)}\, [x^n] \prod_{i=1}^{N} \bigl(1 + x(1+x)^i\bigr),$$
so the printed conjecture holds after shifting the index of $s$ by one.

**Theorem B (corrected Conjecture 4.4).** Let $m \ge 1$. Every flattened ranking with $m$ runs has length at least $2m-1$, and
$$s(2m-1, m) = \sum_{i=0}^{m-1} E_2(m-1, i)\, 2^i = \mathrm{A112487}(m-1) > 0 .$$

## 1. Reduction to packed words

For a word $u$ put $\rho(u)_i = 1 + \#\{j : u_j < u_i\}$ and $\pi(u)_i = \#\{\text{distinct letters of } u \text{ below } u_i\}$. Both maps act on letters by functions that preserve and reflect the strict order of the letters of $u$. Runs, leaders, flatness and the number of runs are invariant under such relabelling (the run decomposition only compares adjacent letters). $\rho(u)$ is always a Fubini ranking, $\rho(r) = r$ for a Fubini ranking $r$, and $\pi(u) = u$ when $u$ uses exactly the letters $0, \dots, k-1$. Hence $\pi$ and $\rho$ are inverse bijections between Fubini rankings and **packed** words, and
$$s(n,m) = \sum_{k} p(n,m,k),$$
where $p(n,m,k)$ counts flattened words of length $n$ with $m$ runs that use exactly the letters $0,\dots,k-1$.

## 2. Run matrices

Write a packed flattened word as its runs $R_0, \dots, R_{m-1}$ and record the 0-1 matrix $P = \{(t, v) : v \in R_t\}$ with $m$ rows and $k$ columns. The word is recovered by listing each row increasingly and concatenating. A finite set $P \subseteq \mathbb N^2$ with rows $0, \dots, m-1$ comes from a packed flattened word on $k$ letters iff

* **(L)** every entry $(t,v)$ with $t \ge 1$ has an entry $(t-1, u)$ with $u < v$ (leaders increase);
* **(C)** every column $v < k$ is occupied;
* **(M)** for each $t < m-1$, row $t$ is not entirely to the left of row $t+1$: some $(t,v),(t+1,u) \in P$ have $u \le v$ (runs are maximal).

The bijection uses the characterization of runs: a factorization of $w$ into nonempty strictly increasing factors equals the run decomposition iff no two consecutive factors can be merged, i.e. iff (M) holds. Under the bijection $|P| = n$ and the number of rows is $m$. Condition (L) forces each entry to satisfy row $\le$ column.

## 3. Inclusion–exclusion

Call row $t$ *violated* if (M) fails at $t$. For $P$ satisfying (L) and (C),
$$[P \text{ satisfies (M)}] = \sum_{D \subseteq \mathrm{viol}(P)} (-1)^{|D|}.$$
So $\sum_{P} x^{|P|} y^{\#\mathrm{rows}}$ over flattened matrices on $k$ columns equals the signed sum over pairs $(P, D)$ with $P$ satisfying (L), (C) and $D$ a set of violated rows, weighted $(-1)^{|D|} x^{|P|} y^{\#\mathrm{rows}}$.

## 4. The column recursion

Delete the last column $k$ of a pair on $k+1$ columns. Its entries in column $k$ lie in rows $\le p$, where $p$ is the number of rows of the remaining matrix, and row $p$ is present iff column $k$ opens a new row. Call a row *open* if it is not in $D$; there are $q = p - |D|$ open rows. The pairs on $k+1$ columns over a fixed pair on $k$ columns are obtained by choosing

* a nonempty set $C$ of open rows to receive the letter $k$ (no new row): weight $(1+x)^q - 1$, $q$ unchanged;
* a set $C$ of open rows and a new row $\{k\}$, with the previous last row unmarked: weight $xy(1+x)^q$, $q \to q+1$;
* if $p \ge 1$, a set $C$ of open rows other than the last, a new row $\{k\}$, and the last row added to $D$: weight $-xy(1+x)^{q-1}$, $q$ unchanged.

A marked row cannot receive later letters, because a violated row lies entirely to the left of the next row. Hence $G_k(q)$, the signed weight of pairs on $k$ columns with $q$ open rows, satisfies $G_0(q) = [q=0]$, $G_{k+1}(0) = 0$ and
$$G_{k+1}(q+1) = w_{q+1}\, G_k(q+1) + xy(1+x)^q\, G_k(q), \qquad w_{q+1} = (1+x)^{q+1} - 1 - xy(1+x)^q .$$

## 5. Proof of Theorem A

Let $H_N(q) = \sum_{k<N} G_k(q)$ and $T_j$ the $j$-th summand of Theorem A. Every $G_k(q)$ is divisible by $x^k$, because $x \mid w_{q+1}$. From the recursion,
$$H_N(q+1)\,\bigl(2 - (1+x)^{q+1} + xy(1+x)^q\bigr) = xy(1+x)^q H_N(q) - G_N(q+1),$$
and $T_{q+1}$ satisfies the same identity without the last term. Induction on $q$ gives $x^N \mid H_N(q) - T_q$ (the base case is $H_N(0) = 1 = T_0$ for $N \ge 1$). Since $G_k(q) = 0$ for $q > k$, the coefficient of $x^n$ in $\sum_{k \le n} \sum_q G_k(q)$ is $\sum_m s(n,m) y^m$ by Sections 1–3, and it equals the coefficient of $x^n$ in $\sum_{q \le n} T_q$. Columns with $k > n$ do not contribute because a matrix covering $k$ columns has at least $k$ entries.

At $y = 1$ the $q$-th factor of the denominator is $2 - (1+x)^{q-1}$, which equals $1$ for $q = 1$. Shifting $j \to j+1$ gives the first part of the corollary.

**Hanna's form.** Write $q = 1+x$ and $E_j(N) = e_j(q, q^2, \dots, q^N)$. Splitting off the factor $1 + cq$ and substituting $c \to cq$ gives $\prod_{i=1}^N (1 + c\,q^i) = \sum_j c^j E_j(N)$ and $E_{j}(N+1) = q^{j}\bigl(E_{j}(N) + E_{j-1}(N)\bigr)$. All coefficients of $E_j(N)$ are nonnegative integers. Fix $j \ge 1$ and $n$ and put $a_N = [x^n]E_j(N)$. Then $a_0 = 0$ and $a_{N+1} = a_N + R_N$, where $R_N \ge 0$ is a fixed nonnegative combination of coefficients $[x^b]E_{j-1}(N)$ and $[x^b]E_j(N)$ with $b < n$. The partial sums satisfy $\sum_{N<K} a_N 2^{-(N+1)} + a_K 2^{-K} = \sum_{N<K} R_N 2^{-(N+1)}$, so by induction on $(j, n)$ every series $\sum_N a_N 2^{-(N+1)}$ converges. Let $S_j = \sum_N 2^{-(N+1)} E_j(N)$, coefficientwise. Shifting $N$ by one gives $S_j = \tfrac12 q^j (S_j + S_{j-1})$, i.e. $S_j (2 - q^j) = q^j S_{j-1}$, and $S_0 = 1$. Hence $S_j = q^{\binom{j+1}2}/\prod_{i=1}^j (2 - q^i)$, and
$$\sum_N 2^{-(N+1)}[x^n]\prod_{i=1}^N(1 + xq^i) = [x^n]\sum_j x^j S_j = [x^n]A(x) = s_{n+1}.$$

## 6. Proof of Theorem B

**Lower bound.** Let $R_t, R_{t+1}$ be consecutive runs of a flattened word. By (M) some letter $a \in R_t$ is $\ge$ some letter $b \in R_{t+1}$, and by (L) some letter $a' \in R_t$ is $< b$. Then $a' < b \le a$, so $|R_t| \ge 2$ for $t < m-1$, and the length is at least $2(m-1) + 1$.

**Extremal words.** Equality holds iff $|R_t| = 2$ for $t < m-1$ and $|R_{m-1}| = 1$. Writing $R_t = (l_t, r_t)$, this means the word is $l_1 r_1 l_2 r_2 \cdots r_{m-1} l_m$ with $l_t < r_t$, $l_{t+1} \le r_t$ and $l_t < l_{t+1}$. Conversely every such word is flattened with $m$ runs.

**Counting over $N$ letters.** Let $F_N$ be the number of such words with letters in $\{0, \dots, N-1\}$, and let $\Phi_N(j, l)$ count those of length $2j+1$ starting with $l$. Removing the first two letters gives
$$\Phi_N(j+1, l) = \sum_{l < c < N} (N - c)\, \Phi_N(j, c), \qquad \Phi_N(0, l) = 1,$$
so $\Phi_N(j, l) = e_j(1, \dots, N-1-l)$ and $F_N = \sum_{t<N} e_{m-1}(1, \dots, t)$, using $e_{j+1}(1,\dots,T) = \sum_{t<T} (t+1)\, e_j(1, \dots, t)$.

**GKP (6.44).** For all $n, t \ge 0$,
$$e_n(1, \dots, t) = \sum_{k=0}^{n} E_2(n,k) \binom{t+k}{2n},$$
equivalently $\left[{x \atop x-n}\right] = \sum_k E_2(n,k) \binom{x+k-1}{2n}$ for $n < x$, since $\left[{t+1 \atop t+1-n}\right] = e_n(1,\dots,t)$. Proof by induction on $n$ and then $t$. Both sides vanish at $t = 0$ when $n \ge 1$. Let $\Phi(t,n)$ denote the right side; it suffices to show $\Phi(t+1, n+1) - \Phi(t, n+1) = (t+1)\Phi(t,n)$. By Pascal's rule the left side is $\sum_k E_2(n+1,k)\binom{t+k}{2n+1}$. Substituting the recurrence for $E_2(n+1,k)$ and shifting the index reduces it to the termwise identity
$$i\binom{a}{2n+1} + (2n+1-i)\binom{a+1}{2n+1} = (t+1)\binom{a}{2n}, \qquad a = t+i,\ i \le n,$$
which follows from $\binom{a+1}{2n+1} = \binom a{2n} + \binom a{2n+1}$ and $(2n+1)\binom a{2n+1} = (a-2n)\binom a{2n}$.

**Assembly.** Put $n = m-1$. By the hockey-stick identity and $\binom{k}{2n+1} = 0$ for $k \le n$,
$$F_N = \sum_k E_2(n,k) \binom{N+k}{2n+1} = \sum_{K=0}^{2n+1} \binom NK \gamma_K, \qquad \gamma_K = \sum_k E_2(n,k)\binom{k}{2n+1-K},$$
by Vandermonde. Compressing the letter set gives $F_N = \sum_K \binom NK c_K$, where $c_K = p(2n+1, n+1, K)$: a word over $N$ letters is the same as a $K$-subset of the letters together with a packed word on $K$ letters, and the extremal property is invariant under relabelling. The coefficients in the basis $\binom NK$ are unique (evaluate at $N = 0, 1, \dots$), so $c_K = \gamma_K$. Therefore
$$s(2m-1, m) = \sum_K c_K = \sum_k E_2(n,k) \sum_{i=0}^{2n+1}\binom ki = \sum_k E_2(n,k)\, 2^k,$$
because $k \le n < 2n+2$. The sum is positive since $E_2(n,n) = n!$.

## 7. Proposition 1

$s_2 = 1$: of the Fubini rankings $11, 12, 21$ only $12$ is flattened. The coefficient of $x^2$ in $\prod_{i=1}^N (1 + x(1+x)^i)$ is $\sum_{i \le N} i + \binom N2 = N^2$, and $\sum_N N^2 2^{-(N+1)} = 3$ from $\sum_N \binom{N+k}{k} 2^{-N} = 2^{k+1}$. A flattened word with one run is strictly increasing, so $s(n,1) = 1$ for $n \ge 1$; in particular $s(5,1) = 1$, while $E_2(5,0) = 0$ and $E_2(5,1) = 1$.
