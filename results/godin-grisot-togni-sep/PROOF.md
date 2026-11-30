# Separation Number of Complete Graphs: Conjectures 1, 2, and 3 of Godin–Grisot–Togni

## Problem Statements

Let $G$ be a graph and $a, b, c \ge 0$ be integers. An *$a$-list assignment* $L$ assigns each vertex $v$ a set $L(v)$ of size $a$; it is *$c$-separating* if $|L(u) \cap L(v)| \le c$ for every edge $uv$. An *$(L, b)$-coloring* chooses $b$-subsets $\varphi(v) \subseteq L(v)$ that are disjoint across edges. The separation number $\mathrm{sep}(G, a, b)$ is the largest $c$ such that every $c$-separating $a$-list assignment admits an $(L, b)$-coloring.

In *On list coloring with separation of the complete graph and set system intersections* (*Electron. J. Graph Theory Appl.* **13**(1) (2025), 57–74, DOI `10.5614/ejgta.2025.13.1.5`; `arXiv:2209.03436`), J.-C. Godin, R. Grisot, and O. Togni posed three conjectures:
- **Conjecture 1:** $|\mathcal{L}(n, a)|$ (the number of proper-intersection vectors $x = (x_S)_{\emptyset \ne S \subseteq [n]} \in \mathbb{N}^{2^n-1}$ satisfying $\sum_{S \ni i} x_S = a$ for all $i$) is a polynomial in $a$ of degree $n + 1$.
- **Conjecture 2:** For $n \ge 4$, $2 \le p \le n - 2$, and $pb \le a < (p + 1)b$, $\mathrm{sep}(K_n, a, b) = \lceil (2pa - p(p+1)b)/(n-1) \rceil + \varepsilon$ with $\varepsilon \in \{-1, 0\}$.
- **Conjecture 3:** For $K_4$ and $2b \le a < 3b$ (the sole regime left open by the paper), $\mathrm{sep}(K_4, a, b) = \lceil (4a - 6b - 1)/3 \rceil$.

## Hall Reduction and Double-Counting Lemma

On the complete graph $K_n$, an $(L, b)$-coloring is a family of pairwise disjoint $b$-subsets $\varphi(i) \subseteq L(i)$. By Hall's marriage theorem applied to $b$ copies of each vertex, an $(L, b)$-coloring exists if and only if
$$\left|\bigcup_{i \in T} L(i)\right| \ge b |T| \qquad \text{for every } T \subseteq [n].$$

**Lemma (Double Counting).** *Let $L$ be a $c$-separating $a$-list assignment on $K_n$, let $T \subseteq [n]$ have size $k$, and let $U = \bigcup_{i \in T} L(i)$. Then for every integer $m \ge 0$,*
$$2 m k a \le k(k - 1) c + m(m + 1) |U|.$$

*Proof.* For each color $x \in U$, let $d_x = |\{i \in T : x \in L(i)\}|$. Since $(d_x - m)(d_x - m - 1) \ge 0$ for all integers $d_x, m \ge 0$, we have
$$2 m d_x \le d_x(d_x - 1) + m(m + 1).$$
Summing over $x \in U$ gives $\sum_{x \in U} d_x = k a$ and $\sum_{x \in U} d_x(d_x - 1) = \sum_{i \ne j \in T} |L(i) \cap L(j)| \le k(k - 1) c$, yielding the claimed inequality. $\square$

## Proof of Conjecture 2 (Lower Half, All $n \ge 2$)

Let $n \ge 2$, $p \ge 1$, $pb \le a$, and set $c = \lfloor (2pa - p(p+1)b)/(n-1) \rfloor$. Suppose a $c$-separating $a$-list assignment $L$ on $K_n$ fails Hall's condition on some subset $T$ of size $k$. Since $|L(i)| = a \ge b$, we must have $2 \le k \le n$ and $|U| \le k b - 1$. Applying the lemma with $m = p$ yields
$$2 p k a \le k(k - 1) c + p(p + 1)(k b - 1),$$
so
$$k(2pa - p(p+1)b) + p(p + 1) \le k(k - 1) c \le k(n - 1) c \le k(2pa - p(p+1)b),$$
contradicting $p(p + 1) > 0$. Hence $K_n$ is $(a, b, c)$-choosable and $\mathrm{sep}(K_n, a, b) \ge \lfloor (2pa - p(p+1)b)/(n-1) \rfloor \ge \lceil (2pa - p(p+1)b)/(n-1) \rceil - 1$. $\square$

## Proof of Conjecture 3 ($K_4$, $2b \le a < 3b$)

Let $b \ge 1$, $2b \le a < 3b$, $r = a - 2b \in [0, b - 1]$, and put
$$c_0 = \left\lfloor \frac{4a - 6b + 1}{3} \right\rfloor = \left\lceil \frac{4a - 6b - 1}{3} \right\rceil, \qquad C = c_0 + 1 = \left\lceil \frac{8a - 12b + 3}{6} \right\rceil.$$

**Lower bound ($\mathrm{sep}(K_4, a, b) \ge c_0$).** Suppose a $c_0$-separating $a$-list assignment on $K_4$ violates Hall's condition on $T$ of size $k \in \{2, 3, 4\}$, so $|U| \le kb - 1$:
- For $k = 4$, the lemma with $m = 2$ gives $16 a \le 12 c_0 + 6(4b - 1)$, i.e., $6 c_0 \ge 8a - 12b + 3$, contradicting $6 c_0 \le 2(4a - 6b + 1) = 8a - 12b + 2$.
- For $k = 3$, the lemma with $m = 2$ gives $12 a \le 6 c_0 + 6(3b - 1)$, i.e., $c_0 \ge 2a - 3b + 1$. Since $a \ge 2b$ and $b \ge 1$, $4a - 6b + 1 \le 3(2a - 3b) + 2$, so $c_0 \le 2a - 3b$, contradiction.
- For $k = 2$, the lemma with $m = 1$ gives $4 a \le 2 c_0 + 2(2b - 1)$, i.e., $c_0 \ge 2a - 2b + 1 > 2a - 3b \ge c_0$, contradiction.

Thus every $c_0$-separating $a$-list assignment on $K_4$ is $(L, b)$-colorable.

**Upper bound ($\mathrm{sep}(K_4, a, b) \le c_0$).** Put $E = 3C - 2b - 4r - 1$. Since $3C = 3c_0 + 3 \in [4a - 6b + 2, 4a - 6b + 4] = [2b + 4r + 2, 2b + 4r + 4]$, we have $E \in \{1, 2, 3\}$. Define disjoint color blocks indexed by the $4$ triples and $6$ pairs of $\{0, 1, 2, 3\}$:
- Triple weights (missing vertex $\ell$): $(t_0, t_1, t_2, t_3) = (r + 1, r + 1, r, r)$.
- Slack bits $e_{ij} \in \{0, 1\}$:
  - $E = 1$: $e_{01} = 1$, all others $0$;
  - $E = 2$: $e_{01} = e_{02} = e_{13} = 1$, all others $0$;
  - $E = 3$: $e_{01} = e_{02} = e_{03} = e_{12} = e_{13} = 1$, $e_{23} = 0$.
- Pair weights: $x_{ij} = C - (t_k + t_\ell) - e_{ij}$, where $\{k, \ell\} = \{0, 1, 2, 3\} \setminus \{i, j\}$.
- All singleton and $4$-set weights are $0$.

Since $a < 3b$ gives $b \ge r + 1$, we have $C \ge 2r + 2$, so every $x_{ij} \ge 0$ (as $e_{23} = 0$ is the only pair with $t_0 + t_1 = 2r + 2$). Direct summation in each case $E \in \{1, 2, 3\}$ verifies:
- $|L(i)| = a$ for all $i \in \{0, 1, 2, 3\}$;
- $|L(i) \cap L(j)| = C - e_{ij} \le C$ for all $i < j$;
- $\left|\bigcup_{i=0}^3 L(i)\right| = \sum_\ell t_\ell + \sum_{i < j} x_{ij} = 4b - 1 < 4b$.

Hence this $C$-separating $a$-list assignment has no $(L, b)$-coloring, proving $\mathrm{sep}(K_4, a, b) = c_0 = \lceil (4a - 6b - 1)/3 \rceil$. $\square$

## Disproof of Conjecture 1 (All $n \ge 4$)

For $x \in \mathcal{L}(n, a)$, the $N = 2^n - n - 1$ coordinates $x_S$ with $|S| \ge 2$ uniquely determine the singleton coordinates via $x_{\{i\}} = a - \sum_{S \ni i,\, |S| \ge 2} x_S$. Every vertex belongs to exactly $2^{n-1} - 1$ subsets of size at least $2$. Therefore every choice of $x_S \in \{0, 1, \dots, \lfloor a / (2^{n-1} - 1) \rfloor\}$ for $|S| \ge 2$ satisfies $\sum_{S \ni i,\, |S| \ge 2} x_S \le a$ and yields a distinct element of $\mathcal{L}(n, a)$, giving
$$\left(\left\lfloor \frac{a}{2^{n-1} - 1} \right\rfloor + 1\right)^{2^n - n - 1} \le |\mathcal{L}(n, a)|.$$
For every $n \ge 4$, we have $2^n - n - 1 \ge n + 2$, so $|\mathcal{L}(n, a)|$ eventually strictly exceeds any polynomial in $a$ of degree at most $n + 1$. Explicitly, for $n = 4$, $|\mathcal{L}(4, a)|$ for $a = 0, \dots, 8$ is $1, 15, 139, 862, 4079, 15791, 52450, 154279, 411180$, whose $6$th finite differences are $3645, 6975, 12588 \ne 0$. $\square$
