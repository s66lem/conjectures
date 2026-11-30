# Proof

Source: A. Bialostocki and V. Oles, *INTEGERS* **26** (2026) #A25, arXiv:2502.07921v2, Sections 2 and 4.

## Setting

A sequence $a = (a_k)_{k \ge 0}$ over $\mathbb{Z}_n$ is fixed. A *block* $(i, L)$ is $a_i, \dots, a_{i+L-1}$ with $L \ge 2$. Write $\Sigma(i, L)$ and $\Pi(i, L)$ for its sum and product. For $c = -1$ the block vanishes under $F_{-1}$ iff $\Sigma = \Pi$; call it *bad*. $F_{-1}$ is $m$-vanishing iff every sequence has $i$ and $L \ge 2$ such that the blocks $(i + rL, L)$, $0 \le r < m$, are all bad.

Two facts are used throughout.

- **Monotonicity.** $m$-vanishing implies $m'$-vanishing for $m' \le m$.
- **Divisor reduction.** Let $d \mid n$. A ring homomorphism $\mathbb{Z}_n \to \mathbb{Z}_d$ maps bad blocks to bad blocks. Lifting a sequence over $\mathbb{Z}_d$ to $\mathbb{Z}_n$ shows: if $F_{-1}$ is not $m$-vanishing mod $d$, it is not $m$-vanishing mod $n$.

By the Chinese remainder theorem, for coprime $m, n$ a block over $\mathbb{Z}_{mn}$ is bad iff it is bad mod $m$ and mod $n$.

## Theorem

Let $n > 1$ be square-free.

1. If $\omega(n) = 2$, $F_{-1}$ is 1-vanishing and not 2-vanishing (hence not $m$-vanishing for $m \ge 2$).
2. If $\omega(n) \ge 3$, $F_{-1}$ is not 1-vanishing (hence not $m$-vanishing for $m \ge 1$).

Part 2 holds for every $n$ with at least three distinct prime factors.

## Part 2: a period-3 word with no bad block

Three distinct primes of $n$ include at least two odd ones, so choose distinct primes $A, B, C \mid n$ with $C$ odd. By divisor reduction it suffices to treat $n = ABC$. By the CRT choose $w_1, w_2, w_3 \in \mathbb{Z}_{ABC}$ with

| | $w_1$ | $w_2$ | $w_3$ |
|---|---|---|---|
| mod $A$ | $1$ | $0$ | $-1$ |
| mod $B$ | $1$ | $-1$ | $0$ |
| mod $C$ | $1$ | $1$ | $-2$ |

and let $a$ be the periodic sequence $w_1 w_2 w_3 w_1 w_2 w_3 \dots$. Only $A, B, C > 1$ and $\gcd(2, C) = 1$ are used below.

Prefix sums $S(k) = \sum_{t < k} a_t$ depend only on $k \bmod 3$:

| $k \bmod 3$ | $0$ | $1$ | $2$ |
|---|---|---|---|
| $S(k)$ mod $A$ | $0$ | $1$ | $1$ |
| $S(k)$ mod $B$ | $0$ | $1$ | $0$ |
| $S(k)$ mod $C$ | $0$ | $1$ | $2$ |

Suppose the block $(i, L)$ is bad.

- **$L = 2$.** Modulo $A$ the three possible blocks are $(1, 0)$, $(0, -1)$, $(-1, 1)$, with $(\Sigma, \Pi) = (1, 0)$, $(-1, 0)$, $(0, -1)$. Since $A > 1$, $\Sigma \ne \Pi$ in each case.
- **$L \ge 3$.** The block contains a term $\equiv 0 \pmod A$ and a term $\equiv 0 \pmod B$, so $\Pi \equiv 0$ modulo $A$ and $B$. Badness forces $\Sigma = S(i + L) - S(i) \equiv 0$ modulo $A$ and $B$. The pairs $(S \bmod A, S \bmod B)$ are $(0,0), (1,1), (1,0)$ for the three residues, which are distinct, so $i + L \equiv i \pmod 3$ and $L = 3t$. Then $\Sigma \equiv 0 \pmod C$, while $\Pi \equiv (1 \cdot 1 \cdot (-2))^t = (-2)^t \pmod C$, which is a unit because $C$ is odd. So $\Sigma \ne \Pi$ mod $C$.

Both cases contradict badness. $\blacksquare$

## Part 1a: $\omega(n) = 2$ is not 2-vanishing

Let $n = pq$ and choose $b$ with $b \equiv -1 \pmod p$ and $b \equiv 0 \pmod q$. Let $a = 1, b, 1, b, \dots$, so $a \equiv 1, -1, 1, -1, \dots \pmod p$ and $a \equiv 1, 0, 1, 0, \dots \pmod q$. Suppose the consecutive blocks $(i, L)$ and $(i + L, L)$ are both bad.

- **$L$ even.** Mod $p$ the block $(i, L)$ has sum $0$ (equal numbers of $1$ and $-1$) and product $\pm 1 \ne 0$. It is not bad.
- **$L$ odd.** Each block contains a term $\equiv 0 \pmod q$, so both products are $0$ mod $q$ and both sums must be $0$ mod $q$. Mod $q$ the sum of $(j, L)$ counts the even indices in $[j, j + L)$, namely $\lceil (j+L)/2 \rceil - \lceil j/2 \rceil$. For odd $L$ the counts of the two consecutive blocks are $(L+1)/2$ and $(L-1)/2$ in some order. They differ by $1$, so they cannot both be $0$ mod $q$.

$\blacksquare$

## Part 1b: $\omega(n) = 2$ is 1-vanishing

Let $n = pq$. By the CRT it suffices to show: for any sequences $x$ over $\mathbb{F}_p$ and $y$ over $\mathbb{F}_q$ there is a block $(i, L)$, $L \ge 2$, with $\Sigma_x = \Pi_x$ and $\Sigma_y = \Pi_y$. Put $u(z) = z$ for $z \ne 0$ and $u(0) = 1$, and define prefix data

$$S_x(k) = \sum_{t<k} x_t,\quad S_y(k) = \sum_{t<k} y_t,\quad U_x(k) = \prod_{t<k} u(x_t),\quad U_y(k) = \prod_{t<k} u(y_t).$$

$U_x(k)$ and $U_y(k)$ are nonzero.

**Component lemma.** Let $k < k' = k + L$ with $S_x(k) = S_x(k')$ and $U_x(k) = U_x(k')$. Then $\Sigma_x(k, L) = 0$. If the block has no zero of $x$, then $U_x(k') = U_x(k)\,\Pi_x(k, L)$, so $\Pi_x(k, L) = 1$. The same holds for $y$.

**Extension.** If $\Sigma(k, L) = 0$ and either $\Pi(k, L) = 1$, or $\Pi(k, L) = 0$ and $x_{k+L} = 0$, then $\Sigma(k, L+1) = \Pi(k, L+1)$ (both equal $x_{k+L}$, or both equal $0$).

**Case 1: $x$ has infinitely many zeros.** Apply the infinite pigeonhole principle to the zero positions of $x$ with the finitely many values $(S_x(k), S_y(k), U_y(k))$. Some value is taken infinitely often, so there are zero positions $k$ and $k' = k + L$ with $L \ge 2$ and equal data. Then $\Sigma_x(k, L) = 0 = \Pi_x(k, L)$ because $x_k = 0$, and $\Sigma_y(k, L) = 0$.
- If the block contains a zero of $y$, then $\Pi_y = 0 = \Sigma_y$ and $(k, L)$ is bad in both components.
- Otherwise $\Pi_y(k, L) = 1$. Extend by $x_{k'} = 0$: the $x$-component is $(\Sigma, \Pi) = (0, 0)$ and the $y$-component is $(y_{k'}, y_{k'})$. So $(k, L + 1)$ is bad in both.

**Case 2: $y$ has infinitely many zeros.** Symmetric.

**Case 3: finitely many zeros.** Beyond some $N$ all terms of $x$ and $y$ are nonzero. Pigeonhole on $k > N$ with the data $(S_x, S_y, U_x, U_y)$ gives $N < k < k' = k + L$ with equal data. By the component lemma both blocks have sum $0$ and product $1$, and the extension gives a bad block $(k, L + 1)$ in both components.

Restricting to a finite word, the same argument with the finite pigeonhole principle gives an explicit length bound; `verify.py` runs that version. $\blacksquare$

## Why three primes break Part 1b

With $n = pqr$, Case 1 can end with $\Pi \equiv 0 \pmod{pq}$ but $\Pi \equiv 1 \pmod r$. The appended term would have to vanish mod $p$ and mod $q$ at once. The period-3 word of Part 2 places the zeros mod $A$ and mod $B$ at different positions.

## Classification of $F_{-1}$ for all $n > 1$

Combining with the paper:

| $n$ | $F_{-1}$ | Source |
|---|---|---|
| $p^k$ | vanishing | paper, Theorem 4 |
| $pq$, $p \ne q$ | 1-vanishing, not 2-vanishing | Part 1 |
| square-free, $\omega(n) \ge 3$ | not 1-vanishing | Part 2 |
| $pq^2 \mid n$, $p \ne q$ | not 1-vanishing | paper, Theorem 5 (also Part 2 when $\omega(n) \ge 3$) |

So $F_{-1}$ is vanishing iff $n$ is a prime power, and 1-vanishing iff $n$ is a prime power or a product of two distinct primes.
