# Proof of Thomas–Tung Conjecture 6.1 for $k \ge 4$

## Statement

For a partition $\lambda = (\lambda_1, \dots, \lambda_\ell)$ and $k \ge 1$, let $\mathrm{pre}_k(\lambda)$ be the multiset
$\{\prod_{i \in A} \lambda_i : A \subseteq \{1, \dots, \ell\},\ |A| = k\}$. Let $P_{>k}(n)$ be the set of partitions of $n$
with more than $k$ parts.

**Conjecture 6.1** (Thomas–Tung). For each integer $k \ge 3$ there is a constant $M_k$ such that $\mathrm{pre}_k$ is not
injective on $P_{>k}(n)$ for all $n \ge M_k$.

**Theorem.** The conjecture holds for every $k \ge 4$. One can take $M_4 = 22373$ and, for $k = j + 5 \ge 5$,
$M_k = S_j T_j + 1$, where

$$
w_j = 1260 j^2 + 150127 j + 20994,\qquad S_j = 119 + j + w_j,\qquad T_j = 188 w_j + 1260 w_j j + 1260.
$$

For example $M_5 = 83356910917$. The case $k = 3$ is not settled here.

## 1. Complement duality

**Lemma 1 (flip).** Let $s$ be a multiset of $2k$ positive integers, each dividing $c$, with $\prod s = c^k$. Let
$s' = \{c/x : x \in s\}$. Then $\mathrm{pre}_k(s') = \mathrm{pre}_k(s)$.

*Proof.* Index $s$ as $x_1, \dots, x_{2k}$. For a $k$-set $A$,
$\prod_{i \in A} (c/x_i) \cdot \prod_{i \in A} x_i = c^k = \prod_{i \notin A} x_i \cdot \prod_{i \in A} x_i$, so
$\prod_{i \in A} c/x_i = \prod_{i \in A^c} x_i$. The map $A \mapsto A^c$ is a bijection on $k$-subsets of a $2k$-set. $\square$

For multisets $\alpha, \gamma$ of $k$ positive divisors of $\kappa$ and $u, v \ge 1$ put

$$
\lambda(\alpha, \gamma; u, v) = \{a u : a \in \alpha\} \cup \{(\kappa/g) v : g \in \gamma\}.
$$

**Lemma 2 (complement duality).** If $|\alpha| = |\gamma| = k$, $\prod \alpha = \prod \gamma$ and every part divides
$\kappa$, then $\mathrm{pre}_k(\lambda(\alpha,\gamma;u,v)) = \mathrm{pre}_k(\lambda(\gamma,\alpha;u,v))$.

*Proof.* Put $c = \kappa u v$. Then $c/(au) = (\kappa/a)v$ and $c/((\kappa/g)v) = gu$, so the flip of
$\lambda(\alpha,\gamma;u,v)$ is $\lambda(\gamma,\alpha;u,v)$. Every part divides $c$, there are $2k$ parts, and
$\prod \lambda(\alpha,\gamma;u,v) \cdot \prod\gamma = \prod\alpha \cdot u^k v^k \kappa^k$, so
$\prod \lambda(\alpha,\gamma;u,v) = c^k$ because $\prod\alpha = \prod\gamma > 0$. Apply Lemma 1. $\square$

## 2. Sizes

$|\lambda(\alpha,\gamma;u,v)| = Su + T'v$ and $|\lambda(\gamma,\alpha;u,v)| = S'u + Tv$, where $S = \sum\alpha$,
$S' = \sum\gamma$, $T = \sum_{a\in\alpha}\kappa/a$, $T' = \sum_{g\in\gamma}\kappa/g$. If $S = S'$ and $T = T'$, both
partitions have size $Su + Tv$ and length $2k > k$.

**Lemma 3 (two coins).** If $\gcd(S,T) = 1$ and $S, T > 1$, every $n > ST$ equals $Su + Tv$ with $u, v \ge 1$.

*Proof.* $n - S - T > ST - S - T$, the Frobenius number of $\{S, T\}$, so $n - S - T = Sa + Tb$ with $a, b \ge 0$.
Take $u = a+1$, $v = b+1$. $\square$

## 3. The base pair

Let $\alpha_0 = \{18, 28, 28, 45\}$ and $\gamma_0 = \{20, 21, 36, 42\}$. Both have sum $119$ and product
$635040 = 2^5 3^4 5 \cdot 7^2$. With $\kappa = 1260 w$ ($w \ge 1$),

$$
\lambda(\alpha_0,\gamma_0;u,v) = \{18u, 28u, 28u, 45u, 63wv, 60wv, 35wv, 30wv\},\quad
\lambda(\gamma_0,\alpha_0;u,v) = \{20u, 21u, 36u, 42u, 70wv, 45wv, 45wv, 28wv\}.
$$

Both have $\sum \kappa/x = 188 w$.

**Lemma 4 (distinct).** For $u \ge 1$ these two multisets differ.

*Proof.* Their sums of squares are $3917u^2 + 9694(wv)^2$ and $3901u^2 + 9734(wv)^2$. Equality gives
$2u^2 = 5(wv)^2$. Then $wv \ne 0$, and the exponent of $2$ is odd on the left and even on the right. $\square$

## 4. $k = 4$

Take $\alpha = \alpha_0$, $\gamma = \gamma_0$, $\kappa = 1260$. Then $S = 119$, $T = 188$, $\gcd(119, 188) = 1$. For
$n \ge 119 \cdot 188 + 1 = 22373$, Lemma 3 gives $u, v \ge 1$ with $119u + 188v = n$, and Lemmas 2 and 4 give two
distinct partitions of $n$ of length $8$ with equal $\mathrm{pre}_4$.

## 5. $k = j + 5 \ge 5$

Let $\pi = \{w_j\} \cup \{1^j\}$ and $\alpha = \alpha_0 \cup \pi$, $\gamma = \gamma_0 \cup \pi$, $\kappa = 1260 w_j$.
Both have $k$ parts, equal product, and all parts divide $\kappa$. Their sums are $S_j = 119 + j + w_j$ and

$$
\sum_{x \in \alpha} \kappa/x = 188 w_j + 1260 + 1260 w_j j = T_j = \sum_{x\in\gamma}\kappa/x.
$$

Since $(119 + j)(187 + 1260j) = w_j + 1259$, a direct expansion gives $T_j = 1 + (187 + 1260j) S_j$, so
$\gcd(S_j, T_j) = 1$. The padding contributes the same parts $\{xu : x \in \pi\} \cup \{(\kappa/x)v : x \in \pi\}$ to
both partitions, so after cancelling them Lemma 4 (with $w = w_j$) shows the partitions differ. Lemmas 2 and 3 finish
the proof with $M_k = S_jT_j + 1$.

$w_j$ is the value $A(B-1) - 1260 + 1$ with $A = 119 + j$, $B = 188 + 1260j$; it makes $S_j = AB - 1259$ and so
$T_j \equiv 1 \pmod{S_j}$.

## 6. Why $k = 3$ is not covered

The method needs two $k$-element multisets with equal sum, equal product and equal reciprocal sum that are not equal.
For $k = 3$ these three conditions fix the elementary symmetric functions $e_1, e_2, e_3$, so the multisets coincide.
More generally, any polynomial family of length-$6$ flip pairs whose size is linear in a parameter is a rescaling, so a
two-parameter family covering all large $n$ does not exist in this form. Computer search finds length-$6$ flip pairs for
every $n \in [1696, 5000]$, but no proof for all large $n$ is known.

## Formalization

`lean/Conjectures/ThomasTungPreKInjectivity.lean` proves Lemmas 1–4 and the theorem
(`pre_flip`, `pre_complement_eq`, `base_distinct`, `not_injective_pre4_of_ge`, `thomas_tung_conjecture_6_1_ge_four`).
