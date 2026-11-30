# Proof: range sum $kp$ below degree $(p-1)/2$

## Setting

Let $p$ be an odd prime, $m = (p-1)/2$, and for $y \in \mathbb{F}_p$ let $[y] \in \{0, \dots, p-1\}$ be its representative. The range sum of $P \in \mathbb{F}_p[x]$ is $\sum_{x \in \mathbb{F}_p} [P(x)]$. Let $\chi$ be the quadratic character with $\chi(0) = 0$.

**Problem 5.2** (Kiss, Markó, Nagy, Somlai, *Ars Math. Contemp.*, doi:10.26493/1855-3974.3884.4ae; arXiv:2311.06136). Fix $k > 1$. Suppose $\sum_x [P(x)] = kp$. Is it true that, apart from finitely many primes $p$, either $P$ is an affine translate of $c(x^{(p-1)/2} + 1) + d$, or $\deg P > (p-1)/2$?

## Three facts

1. **Euler's criterion.** $y^m = \chi(y)$ in $\mathbb{F}_p$ for every $y$, including $y = 0$.
2. **Character sums.** $\sum_{x} \chi(x + a) = 0$ for every $a$, since $x \mapsto x + a$ is a bijection and there are equally many residues and non-residues.
3. **Representatives.** If $P(x)$ is the image of an integer $v(x) \in [0, p-1]$ for every $x$, then $[P(x)] = v(x)$ and the range sum is $\sum_x v(x)$.

## Lemma (alternating sums)

For $r \ge 0$ and $j \ge 0$, let $A(r, j) = \sum_{i=0}^{r} (-1)^i \binom{r}{i} i^j$. Then $A(r, j) = (-1)^r \Delta^r[x^j](0)$, where $\Delta f(x) = f(x+1) - f(x)$. Hence $A(r, j) = 0$ for $j < r$ and $A(r, r) = (-1)^r r!$.

## Theorem B

Let $r \ge 0$, $2^r \le k$ and $k + 2^r < p$. Put
$$P_{k,r}(x) = k + \sum_{i=0}^{r} (-1)^i \binom{r}{i} (x+i)^m.$$
Then the range sum of $P_{k,r}$ is $kp$ and $\deg P_{k,r} = m - r$.

*Proof.* From $2 \cdot 2^r \le k + 2^r < p = 2m + 1$ and $r < 2^r$ we get $r < m$.

*Degree.* The coefficient of $x^t$ in $(x+i)^m$ is $\binom{m}{t} i^{m-t}$. So for $t \ge 1$ the coefficient of $x^t$ in $P_{k,r}$ is $\binom{m}{t} A(r, m-t)$. For $t > m$ it is $0$ because $\binom{m}{t} = 0$. For $m - r < t \le m$ it is $0$ by the lemma, since $m - t < r$. For $t = m - r \ge 1$ it equals $\binom{m}{r}(-1)^r r!$. This is nonzero in $\mathbb{F}_p$: $r < p$ gives $p \nmid r!$, and $m < p$ gives $p \nmid m!$, hence $p \nmid \binom{m}{r}$.

*Values.* By fact 1, $P_{k,r}(x)$ is the image of $v(x) = k + S(x)$ with $S(x) = \sum_i (-1)^i \binom{r}{i} \chi(x+i)$. Since $|S(x)| \le \sum_i \binom{r}{i} = 2^r$, we get $0 \le k - 2^r \le v(x) \le k + 2^r < p$. By fact 3 and fact 2, the range sum is $kp + \sum_i (-1)^i \binom{r}{i} \sum_x \chi(x+i) = kp$. $\square$

**Corollary.** If $2 \le k$ and $2k < p$, take $r = \lfloor \log_2 k \rfloor \ge 1$. Then $2^r \le k$ and $k + 2^r \le 2k < p$, so some polynomial of degree $m - \lfloor \log_2 k\rfloor \ge 1$ has range sum $kp$.

## Theorem A (negative answer to Problem 5.2)

Let $k \ge 2$ and let $p \ge \max(5, k+3)$ be prime. Then $P_k(x) = k + x^m - (x+1)^m$ has range sum $kp$ and degree $m - 1$, and it is not an affine translate of $c(x^m + 1) + d$.

*Proof.* $P_k = P_{k,1}$, and $2^1 \le k$, $k + 2 < p$. Theorem B gives the range sum and $\deg P_k = m - 1$. Since $p \ge 5$, $m \ge 2$ and $0 < m - 1 < m$.

Suppose $P_k(x) = c((ax + b)^m + 1) + d$ for all $x \in \mathbb{F}_p$, for some $a, b, c, d$ (we do not need $a \ne 0$). Let $R = c((ax+b)^m + 1) + d \in \mathbb{F}_p[x]$. Both $P_k$ and $R$ have degree at most $m < p$ and agree at $p$ points, so $P_k = R$. The coefficient of $x^m$ in $R$ is $ca^m$, and in $P_k$ it is $0$. So $c = 0$ or $a = 0$, and in both cases $x \mapsto R(x)$ is constant. Then $P_k - P_k(0)$ vanishes at $p$ points and has degree $< p$, so $P_k$ is constant, contradicting $\deg P_k = m - 1 \ge 1$. $\square$

So for every $k \ge 2$, every prime $p \ge \max(5, k+3)$ gives a polynomial with range sum $kp$, degree at most $(p-1)/2$, that is not an affine translate of $c(x^{(p-1)/2} + 1) + d$. There are infinitely many such primes, so the answer to Problem 5.2 is negative for every $k \ge 2$. The paper's examples for $p = 5$ ($P_2 = 1 + 3x$) and $p = 7$ ($P_2 = (2x+1)^2$) are the first members of this family.

## Theorem C (roots of unity)

Let $n \ge 1$, $n \mid p - 1$ and $4n < p$. Let $\mu_n \subset \mathbb{F}_p$ be the $n$-th roots of unity. Then
$$Q_n(x) = 2n + \sum_{a \in \mu_n} (x - a)^m - n x^m$$
has range sum $2np$ and degree $m - n$.

*Proof.* Since $\mathbb{F}_p^\times$ is cyclic of order $p - 1$ and $n \mid p - 1$, there is a primitive $n$-th root of unity $\zeta$, and $|\mu_n| = n$. For $0 < j < n$, multiplication by $\zeta$ permutes $\mu_n$, so $\sigma_j = \sum_{a \in \mu_n} a^j$ satisfies $\zeta^j \sigma_j = \sigma_j$ with $\zeta^j \ne 1$, hence $\sigma_j = 0$. Also $\sigma_0 = \sigma_n = n$.

*Degree.* From $4n < p = 2m+1$, $2n \le m$, so $1 \le m - n < m$. For $t \ge 1$ the coefficient of $x^t$ is $(-1)^{m-t}\binom{m}{t}\sigma_{m-t} - n[t = m]$. It is $0$ for $t > m$; for $t = m$ it is $\sigma_0 - n = 0$; for $m - n < t < m$ it is $0$ since $0 < m - t < n$. For $t = m - n$ it is $(-1)^n \binom{m}{n} n \ne 0$, as $n < p$ and $p \nmid \binom{m}{n}$.

*Values.* $Q_n(x)$ is the image of $v(x) = 2n + \sum_{a \in \mu_n} \chi(x - a) - n\chi(x) \in [0, 4n] \subset [0, p-1]$. The character sums vanish, so the range sum is $2np$. $\square$

## Theorem D (linear lower bound)

Let $P \in \mathbb{F}_p[x]$ have positive degree and range sum $kp$ with $k \ge 1$. Then $p \le 4k \deg P$.

*Proof.* Let $B = \{x : [P(x)] \ge 2k\}$ and $Z = \mathbb{F}_p \setminus B$. Then $2k|B| \le \sum_x [P(x)] = kp$, so $2|B| \le p$ and $2|Z| \ge p$. Let $F = \prod_{s=0}^{2k-1} (P - s)$. Each factor is nonzero because $\deg P > 0$, so $F \ne 0$, and $\deg F \le 2k \deg P$. Every $x \in Z$ is a root of $F$, since $P(x) = [P(x)] \in \{0, \dots, 2k-1\}$. So $|Z| \le 2k \deg P$, and $p \le 2|Z| \le 4k \deg P$. $\square$

If $0 < \deg P < p$, the hypothesis $k \ge 1$ is automatic: range sum $0$ forces $P$ to vanish on $\mathbb{F}_p$, hence $P = 0$.

Together, for fixed $k \ge 2$ and $p > 2k$, the least degree $D_k(p)$ of a non-constant polynomial with range sum $kp$ satisfies
$$\frac{p}{4k} \le D_k(p) \le \frac{p-1}{2} - \lfloor \log_2 k \rfloor.$$

## Scope

Problem 5.1 of the paper is not addressed. Whether $D_2(p) = (p-1)/2 - O(1)$ is open; at $p = 13$ and $p = 17$ the least degree for $k = 2$ is $m - 2$.
