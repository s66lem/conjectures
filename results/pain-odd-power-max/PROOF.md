# Maxima of $\sum_k (k-\sigma(k))^q$ over $S_n$ for odd $q$

## Statement

For $\sigma \in S_n$ and $q \ge 1$ put
$$
F_{q,n}(\sigma) = \sum_{k=1}^{n} (k-\sigma(k))^q .
$$
For $0 \le s \le n$ let $\sigma_{n,s} = (1+s, 2+s, \dots, n, s, s-1, \dots, 1)$ (equation (3) of Pain, *INTEGERS* **26** (2026), #A125) and
$$
F(n,s) = \sum_{i=1}^{s} (n-2i+1)^q - (n-s)s^q .
$$

**Theorem.** Let $q \ge 1$ be odd and $n \ge 2$. Then
$$
\max_{\sigma \in S_n} F_{q,n}(\sigma) = \max_{1 \le s \le \lfloor n/2 \rfloor} F(n,s) = \max_{1 \le s \le \lfloor n/2 \rfloor} F_{q,n}(\sigma_{n,s}).
$$
This is the conjecture of Section 3 of the paper, which was checked there by brute force for $n \le 12$.

**Corollary.** Any $s \in [1, \lfloor n/2 \rfloor]$ with $\Delta(s) \ge 0$, and $\Delta(s+1) \le 0$ when $s+1 \le \lfloor n/2 \rfloor$, is a global maximiser. Here $\Delta(s) = F(n,s) - F(n,s-1) = u^q + s^q - (u+s)\big(s^q-(s-1)^q\big)$ with $u = n-2s+1$.

Lean names refer to [`PainOddPowerMax.lean`](../../lean/Conjectures/PainOddPowerMax.lean). The Lean file indexes positions by $0, \dots, n-1$. This leaves every difference $k - \sigma(k)$ unchanged. In that indexing $\sigma_{n,s}$ maps $k \mapsto k+s$ for $k < n-s$ and $k \mapsto n-1-k$ otherwise (`shiftRevPerm`).

## Value of the family

For $k \le n-s$ the difference is $-s$, giving $(n-s)(-s)^q = -(n-s)s^q$ because $q$ is odd. The last $s$ positions $k = n-s+1, \dots, n$ map to $s, \dots, 1$, with differences $2k-n-1$. Reindexing by $i = n+1-k$ gives the values $n-2i+1$ for $i = 1, \dots, s$. Hence $F_{q,n}(\sigma_{n,s}) = F(n,s)$ (`F_perm_shiftRevPerm`).

## Lemma 1 (prefix bound)

For $j$ distinct positions $k_1, \dots, k_j$,
$$
\sum_{i} (k_i - \sigma(k_i)) \le \big(n + \dots + (n-j+1)\big) - (1 + \dots + j) = j(n-j) \le \sum_{i=1}^{j} p_i ,
$$
where $p_i = \max(n-2i+1, 0)$. A set of $j$ distinct integers in $[1,n]$ has sum at most the sum of the $j$ largest and at least the sum of the $j$ smallest. Both bounds follow by induction, removing the maximum or the minimum element. The last inequality holds because $\sum_{i \le j}(n-2i+1) = j(n-j)$ and $p_i \ge n-2i+1$ (`partial_sum_bound`).

## Lemma 2 (increment identity)

With $u = n-2s+1$ and $A(s) = s^q - (s-1)^q$, using $n-s = u+s-1$,
$$
\Delta(s) = u^q + s^q - (u+s)A(s), \qquad \Delta(s+1) = (u-2)^q + (s+1)^q - (u+s-1)A(s+1)
$$
(`delta_identity`, `delta_identity_succ`).

## Lemma 3

If $1 \le s$, $0 \le t \le s$ and $c \ge A(s)$, then $t^q + s^q \le c(t+s)$.

*Proof.* $A(s) - s^{q-1} = (s-1)\big(s^{q-1} - (s-1)^{q-1}\big) \ge 0$. Hence $c(t+s) \ge s^{q-1}t + s^q \ge t^{q-1}t + s^q$ (`A_ge`, `lemma_3`). ∎

## Lemma 4 (monotonicity of $\psi$)

Let $\psi(t) = (t^q + s^q)/(t+s)$. For $0 \le s \le t_1 \le t_2$, writing $q = r+1$,
$$
(t_2^q + s^q)(t_1+s) - (t_1^q + s^q)(t_2+s) = t_1t_2(t_2^r - t_1^r) + s\,t_2(t_2^r - t_1^r) + s(t_2-t_1)(t_1^r - s^r) \ge 0,
$$
so $\psi(t_1) \le \psi(t_2)$ (`psi_mono`).

## Lemma 5 (weak majorization)

Let $\varphi$ be convex and nondecreasing on $[0,\infty)$. Let $a_k \ge 0$ for $k$ in a finite set $S$, and let $p_0 \ge p_1 \ge \dots \ge p_{|S|-1} \ge 0$. Suppose every subfamily $S' \subseteq S$ satisfies $\sum_{k \in S'} a_k \le \sum_{i < |S'|} p_i$. Then
$$
\sum_{k \in S} \varphi(a_k) \le \sum_{i < |S|} \varphi(p_i).
$$
The family $a$ need not be sorted (`weak_majorization_finset`).

*Proof.* Write $D(x,y) = (\varphi(y) - \varphi(x))/(y-x)$ for $x \ne y$. Chord slopes of a convex function increase in each endpoint. So $D(x,y) \le D(x',y')$ whenever $x \le x'$, $y \le y'$, $x \ne y$ and $x' \ne y'$. Route through $(x', y)$, or through $(x, y')$ if $x' = y$; both routes are blocked only if $x = y$. Monotonicity of $\varphi$ gives $D \ge 0$ (`slope_mono2`, `slope_nonneg`).

Prove the following by induction on $|S|$. Let $T, L \ge 0$, let $D(a_k, p_i) \le L$ whenever $a_k \ne p_i$, and let every subfamily satisfy $\sum_{S'} a \le \sum_{i<|S'|} p_i + T$. Then $\sum_S \varphi(a) \le \sum_{i<|S|} \varphi(p_i) + LT$.

Choose $k_0$ with $a_{k_0}$ maximal, and pass to $S \setminus \{k_0\}$ with the shifted sequence $p_{i+1}$. Inserting $k_0$ into a subfamily of the rest shows the tail hypothesis holds with slack $T' = T + p_0 - a_{k_0}$. The singleton $\{k_0\}$ gives $T' \ge 0$.

- If $a_{k_0} = p_0$, take $T' = T$ and keep $L$.
- Otherwise let $c = D(a_{k_0}, p_0) \in [0, L]$. Then $\varphi(a_{k_0}) = \varphi(p_0) - c(p_0 - a_{k_0})$. Every tail slope $D(a_k, p_{i+1})$ is at most $c$, because $a_k \le a_{k_0}$ and $p_{i+1} \le p_0$. The induction hypothesis with slope bound $c$ gives
$$
\sum_S \varphi(a) \le \varphi(p_0) - c(p_0 - a_{k_0}) + \sum_{i} \varphi(p_{i+1}) + c(T + p_0 - a_{k_0}) \le \sum_{i<|S|} \varphi(p_i) + LT .
$$

Taking $T = 0$ and $L = \sum_{k,i} |D(a_k, p_i)|$ proves the lemma (`weak_majorization_aux`). ∎

**Tomić–Weyl.** Let $a_0 \ge \dots \ge a_{m-1} \ge 0$ and $p_0 \ge \dots \ge p_{m-1} \ge 0$ with $\sum_{i<j} a_i \le \sum_{i<j} p_i$ for all $j \le m$. Then $\sum_{i<m} \varphi(a_i) \le \sum_{i<m} \varphi(p_i)$ (`tomic_weyl_weak_majorization`).

This follows from Lemma 5. For sorted $a$, any subfamily of $\{0, \dots, m-1\}$ has sum at most the prefix of the same size (`sum_subset_le_prefix`).

## Choice of the multiplier

Fix $s \in [1, \lfloor n/2 \rfloor]$ with $\Delta(s) \ge 0$, and with $\Delta(s+1) \le 0$ when $s+1 \le \lfloor n/2 \rfloor$. Put
$$
u = n-2s+1 \ge 1, \qquad t = \max(u-2, 0) = p_{s+1}, \qquad c = \max\big(A(s), \psi(t)\big).
$$
Then $c$ satisfies the following (`exists_c`):

- **(a)** $A(s) \le c \le A(s+1)$.
  - Convexity of $x^q$ on $[s-1, s+1]$ gives $A(s) \le A(s+1)$.
  - If $t \le s$, Lemma 3 gives $\psi(t) \le A(s)$.
  - If $t > s$, then $t = u-2$ and $u \ge 4$, so $s+1 \le \lfloor n/2 \rfloor$. By Lemma 2, $\Delta(s+1) \le 0$ is equivalent to $(u-2)^q + s^q \le (u-2+s)A(s+1)$, that is, to $\psi(t) \le A(s+1)$.
- **(b)** $t^q + s^q \le c(t+s)$. This holds because $c \ge \psi(t)$.
- **(c)** $c(u+s) \le u^q + s^q$.
  - For the term $A(s)$ this is $\Delta(s) \ge 0$, by Lemma 2.
  - For the term $\psi(t)$: if $t \le s$, use $\psi(t) \le A(s)$; if $t > s$, Lemma 4 on $s \le t \le u$ gives $\psi(t) \le \psi(u)$.

Let $h(x) = x^q - cx$ and $M = cs - s^q$. Then $M \ge A(s)s - s^q \ge s^{q-1}s - s^q = 0$. Inequality (c) says $h(u) \ge M$, and inequality (b) says $h(t) \le M$.

## Bound for an arbitrary permutation

The rest is `core_bound`. Let $d_k = k - \sigma(k)$. Since $\sum_k d_k = 0$, we have $F_{q,n}(\sigma) = \sum_k h(d_k)$.

**Nonpositive displacements.** Write $d = -j$ with $j \in \mathbb{Z}_{\ge 0}$. Then $h(-j) \le M$ is equivalent to $c(j-s) \le j^q - s^q$.

- For $j \ge s+1$: the chord slope of $x^q$ on $[s, j]$ is at least its slope on $[s, s+1]$, which is $A(s+1) \ge c$.
- For $j \le s-1$: the slope on $[j, s]$ is at most the slope on $[s-1, s]$, which is $A(s) \le c$.

Both comparisons use `pow_slope`.

**Positive displacements.** Let $\Phi(x) = \max(h(x) - M, 0)$. It is convex on $[0,\infty)$ as a maximum of convex functions. It is nondecreasing there: if $h(x) > M \ge 0$ with $x > 0$, then $c \le x^{q-1}$, and $h(y) - h(x) \ge (y-x)(x^{q-1} - c) \ge 0$ for $y \ge x$ (`h_mono`).

Hence $h(d_k) \le M + \Phi(\max(d_k, 0))$ for every $k$, and
$$
F_{q,n}(\sigma) \le nM + \sum_k \Phi(\max(d_k,0)).
$$

For a set $S'$ of positions, $\sum_{k \in S'} \max(d_k, 0)$ is the sum of $d_k$ over the $j' \le |S'|$ positions in $S'$ with $d_k > 0$. By Lemma 1 it is at most $\sum_{i \le j'} p_i \le \sum_{i \le |S'|} p_i$. Lemma 5, applied with all $n$ positions and the nonincreasing sequence $p_1 \ge \dots \ge p_n \ge 0$, gives
$$
\sum_k \Phi(\max(d_k, 0)) \le \sum_{i=1}^{n} \Phi(p_i).
$$

**Evaluation.**

- For $i > s$: $p_i \le t$, so $\Phi(p_i) \le \Phi(t) = 0$.
- For $i \le s$: $p_i = n-2i+1 \ge u$. Inequality (c) and $M \ge 0$ give $cu \le u^q$. So $h(p_i) \ge h(u) \ge M$ by `h_mono`, and $\Phi(p_i) = h(p_i) - M$.

Using $\sum_{i \le s} p_i = s(n-s)$,
$$
nM + \sum_{i \le s}\big(p_i^q - c p_i - M\big) = (n-s)(cs - s^q) + \sum_{i\le s} p_i^q - c\,s(n-s) = F(n,s).
$$
Therefore $F_{q,n}(\sigma) \le F(n,s)$ (`bound_of_delta`). ∎

## Conclusion

A maximiser $s$ of $F(n, \cdot)$ on $[1, \lfloor n/2 \rfloor]$ satisfies the hypotheses of the previous two sections. For $s = 1$ we use $F(n,0) = 0 \le (n-1)^q - (n-1) = F(n,1)$ (`F_fam_zero`, `F_fam_one_nonneg`). This gives `pain_odd_power_bound`. Taking suprema over $S_n$ and over the family gives the theorem (`pain_odd_power_conjecture`).

The argument above uses only $\Delta(s) \ge 0$ and $\Delta(s+1) \le 0$. It therefore also proves the corollary (`pain_odd_power_characterization`).

Combined with the Riemann-sum computation in the paper, the theorem makes the paper's asymptotics rigorous. For example, $\max_{\sigma} F_{3,n}(\sigma) \sim 27n^4/256$.
