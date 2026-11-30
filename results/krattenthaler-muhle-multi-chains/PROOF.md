# Proof of Krattenthaler–Mühle Conjecture 5.2

## Setting

C. Krattenthaler and H. Mühle, *The rank enumeration of certain parabolic non-crossing partitions*, Algebraic Combinatorics 5(3) (2022) 437–468, §5.1.

Let $T_n = \{(i, j) \mid 1 \le i < j \le n\}$ with $(i, j) \preceq (k, l)$ iff $i \ge k$ and $j \le l$. The formal sum is $(i, j) + (k, l) = (i, l)$ if $j = k$ and $\bot$ otherwise, and $A + B = \{a + b \mid a \in A, b \in B, a + b \ne \bot\}$. A filter is an up-set of $(T_n, \preceq)$, and a multi-chain of filters is a tuple $(V_m, \dots, V_1)$ of filters with $V_m \subseteq \dots \subseteq V_1$.

**Definition 5.1.** Put $V_0 = T_n$ and $V_k = V_m$ for $k > m$. The multi-chain is geometric if

- (27) $V_i + V_j \subseteq V_{i+j}$ for all $i, j \ge 1$, and
- (28) $(T_n \setminus V_i) + (T_n \setminus V_j) \subseteq T_n \setminus V_{i+j}$ for all $i, j \ge 1$ with $i + j \le m$.

For $t \in [n]$ let $T_{n;t} = \{(i, j) \in T_n \mid j > t\}$. A $t$-filter is a filter of $(T_{n;t}, \preceq)$, and a multi-chain of $t$-filters is geometric if it satisfies (27) and (28), with complements taken in $T_n$.

**Conjecture 5.2.** The number of geometric multi-chains of $t$-filters $(V_m, \dots, V_1)$ is
$$\frac{mt + 1}{mn + 1}\binom{(m + 1)n - t}{n - t}.$$

## Theorem

For all $m \ge 0$, $n \ge 1$ and $1 \le t \le n$, the number of geometric multi-chains of $t$-filters of length $m$ equals $\frac{mt+1}{mn+1}\binom{(m+1)n-t}{n-t}$. The map $(V_m, \dots, V_1) \mapsto (e_1, \dots, e_n)$ with $e_j = \sum_{i<j} \#\{l : (i, j) \in V_l\}$ is a bijection onto the sequences $0 = e_1 \le \dots \le e_n$ with $e_j \le m(j - 1)$ and $e_t = 0$, that is, the $m$-Dyck paths that begin with at least $t$ north steps.

For $m = 0$ there is one (empty) chain and the formula gives $1$.

## Proof

**Step 1 (encoding).** Given a multi-chain, put $k_{ij} = \#\{l : (i, j) \in V_l\} \in [0, m]$. Since the chain is nested, $(i, j) \in V_l$ iff $l \le k_{ij}$, so the chain is recovered from $k$. With the conventions for $V_0$ and $V_k$, $(i, j) \in V_l$ iff $\min(l, m) \le k_{ij}$ for every $l \ge 0$.

A multi-chain of filters is geometric iff for all $a < b < c$
$$(\mathrm G)\qquad \min(m, k_{ab} + k_{bc}) \le k_{ac} \le k_{ab} + k_{bc} + 1 .$$

- Lower bound. If $k_{ab}, k_{bc} \ge 1$, apply (27) with $i = k_{ab}$, $j = k_{bc}$. If $k_{ab} = 0$ the bound reads $k_{bc} \le k_{ac}$, which is the filter property for $(b, c) \preceq (a, c)$; the case $k_{bc} = 0$ is the same with $(a, b) \preceq (a, c)$.
- Upper bound. If $k_{ab} + k_{bc} + 2 \le m$, apply (28) with $i = k_{ab} + 1$, $j = k_{bc} + 1$. Otherwise it follows from $k_{ac} \le m$.
- Converse. The lower bound gives (27): if $\min(i, m) \le k_{ab}$ and $\min(j, m) \le k_{bc}$ then $\min(i + j, m) \le \min(m, k_{ab} + k_{bc}) \le k_{ac}$. The upper bound gives (28): $k_{ab} < i$ and $k_{bc} < j$ give $k_{ac} \le i + j - 1$. Applying the lower bound with one term equal to $k_{ki}$ or $k_{jl}$ shows that $k$ is monotone on $(T_n, \preceq)$, so every $V_l$ is a filter.

Every subset of $T_{n;t}$ that is a filter of $T_{n;t}$ is a filter of $T_n$, because $T_{n;t}$ is an up-set of $T_n$, and the converse holds for subsets of $T_{n;t}$. So the chain consists of $t$-filters iff $k_{ij} = 0$ for all $j \le t$.

**Step 2a (image).** For $i < j - 1$, (G) gives $k_{ij} \ge \min(m, k_{i,j-1} + k_{j-1,j}) \ge k_{i,j-1}$. Hence $e_{j-1} \le e_j$, and $e_j \le m(j-1)$ since there are $j - 1$ terms, each at most $m$. If $k_{ij} = 0$ for $j \le t$ then $e_1 = \dots = e_t = 0$.

**Step 2b (injectivity).** Fix $j$ and suppose two geometric arrays $k, k'$ agree on all columns before $j$ and have the same column sum $e_j$. Read the pair $(a, c)$ with $1 \le c \le m$ as the shadow $x_a - c$, and say that $(a, c_a)$ beats $(b, c_b)$ if

- $a = b$ and $c_a < c_b$, or
- $a < b$ and $c_a \le c_b + k_{ab}$, or
- $b < a$ and $c_a + k_{ba} < c_b$.

This relation depends only on entries of columns before $j$, so it is the same for $k$ and $k'$. For any two distinct shadows, one beats the other.

*Up-set lemma.* If $c_b \le k_{bj}$, $c_a \le m$ and $(a, c_a)$ beats $(b, c_b)$, then $c_a \le k_{aj}$. In the case $a < b$, (G) gives $k_{aj} \ge \min(m, k_{ab} + k_{bj}) \ge c_a$. In the case $b < a$, (G) gives $k_{bj} \le k_{ba} + k_{aj} + 1$, so $k_{aj} \ge c_b - k_{ba} - 1 \ge c_a$.

So $U = \{(i, c) : c \le k_{ij}\}$ and $U' = \{(i, c) : c \le k'_{ij}\}$ are up-sets of the same tournament, of the same size $e_j$. If they differed, there would be $i$ with $k'_{ij} < k_{ij}$ and $i'$ with $k_{i'j} < k'_{i'j}$, since the sums agree. The shadows $u = (i, k_{ij}) \in U \setminus U'$ and $u' = (i', k'_{i'j}) \in U' \setminus U$ are distinct, and whichever beats the other lies in both up-sets, a contradiction. By induction on $j$, the column sums determine the array.

**Step 2c (surjectivity).** Let $0 = e_1 \le \dots \le e_n$ with $e_j \le m(j-1)$. Choose rationals $x_1 > x_2 > \dots$ inductively, keeping the invariant that $x_1, \dots, x_j$ lie in $2^{-j}\mathbb Z$, that no $x_{i'}$ equals a shadow $x_i - c$ ($i < i'$, $1 \le c \le m$), and that exactly $e_l$ shadows of $x_1, \dots, x_{l-1}$ lie above $x_l$. Start with $x_1 = 0$.

Given $x_1, \dots, x_j$, the $mj$ shadows of $x_1, \dots, x_j$ are pairwise distinct: $x_i - c = x_{i'} - c'$ with $i < i'$ would make $x_{i'} = x_i - (c - c')$ a shadow, since $c > c'$. They lie in $2^{-j}\mathbb Z$, so distinct ones differ by at least $2^{-j}$. Exactly $e_j$ of them lie above $x_j$, and $x_j$ is not one of them. Let $s = e_{j+1} \in [e_j, mj]$. If $s = e_j$ put $p = x_j$. Otherwise ranks of shadows (the number of shadows at or above a given one) are distinct and fill $[1, mj]$, so there is a shadow $p$ of rank $s$, and $p < x_j$ because $s > e_j$. Put $x_{j+1} = p - 2^{-(j+1)}$. No shadow lies in $[x_{j+1}, p)$, so exactly $s$ shadows lie above $x_{j+1}$, $x_{j+1}$ is not a shadow, $x_{j+1} < x_j$ and $x_{j+1} \in 2^{-(j+1)}\mathbb Z$.

Now set $k_{ij} = \min(m, \lfloor x_i - x_j \rfloor)$. Since $\lfloor a \rfloor + \lfloor b \rfloor \le \lfloor a + b \rfloor \le \lfloor a \rfloor + \lfloor b \rfloor + 1$ for $a, b \ge 0$, the array satisfies (G). For $c \in [1, m]$, $x_i - c > x_j$ iff $c \le \lfloor x_i - x_j \rfloor$, because $x_i - x_j \ne c$. Hence $\sum_{i<j} k_{ij}$ is the number of shadows above $x_j$, which is $e_j$. If $e_t = 0$ then $e_j = 0$ for $j \le t$, so $k_{ij} = 0$ for $j \le t$.

By Steps 1–2 the geometric multi-chains of $t$-filters are in bijection with $\{e : e_t = 0\}$.

**Step 3 (count).** Put $N = n - t$, $r = mt + 1$ and $f_s = e_{t+s}$. The sequences are $0 \le f_1 \le \dots \le f_N$ with $f_s < r + m(s - 1)$. Let $g(N, r)$ be their number. Then $g(0, r) = 1$, $g(N, 0) = 0$ for $N \ge 1$, and $g(N, r) = g(N, r - 1) + g(N - 1, r + m)$: if $f_1 \ge 1$ subtract $1$ from every term, and if $f_1 = 0$ drop $f_1$. The Raney numbers $R(N, r) = \frac{r}{(m+1)N + r}\binom{(m+1)N + r}{N}$ satisfy the same recurrence. With $L = (m+1)N + r$, this follows from $\binom{L+1}{N} = \binom{L}{N} + \binom{L}{N-1}$ and $N\binom{L}{N} = (L - N + 1)\binom{L}{N-1}$. Finally $(m+1)(n-t) + mt + 1 = (m+1)n - t + 1$, and $\binom{L+1}{N}(L + 1 - N) = (L+1)\binom{L}{N}$ with $L + 1 - N = mn + 1$ for $L = (m+1)n - t$, so
$$R(n - t, mt + 1) = \frac{mt + 1}{mn + 1}\binom{(m+1)n - t}{n - t}. \qquad\blacksquare$$

For $(n, m, t) = (3, 2, 2)$ this gives $5$, as in Example 5.3.

## Remarks

The case $t = 1$ was known through Athanasiadis' bijection with dominant regions of the $m$-Shi arrangement; the proof above does not use hyperplane arrangements. Under the bijection, $t$-filters correspond to $m$-Dyck paths starting with at least $t$ north steps, which are counted by Mühle–Tzanaki (arXiv:2207.14544).
