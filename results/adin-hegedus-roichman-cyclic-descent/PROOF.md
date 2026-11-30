# Proof of Adin–Hegedüs–Roichman Conjecture 7.12

## Setting

R. M. Adin, P. Hegedüs, Y. Roichman, *Higher Lie characters and cyclic descent extension on conjugacy classes*, Algebraic Combinatorics 6(6) (2023) 1557–1591, [doi:10.5802/alco.323](https://doi.org/10.5802/alco.323), arXiv:1909.04460.

For $\pi \in S_n$, Cellini's cyclic descent set is $\mathrm{cDes}(\pi) = \{1 \le i \le n : \pi(i) > \pi(i+1)\}$ with $\pi(n+1) = \pi(1)$.

**Conjecture 7.12.** For $n > 1$, the image of Cellini's cyclic descent map on a conjugacy class $C$ is invariant under cyclic rotation if and only if $n \in \{3, 4\}$ and $C$ is the conjugacy class of $(n-1)$-cycles.

The paper proves the cases $C = (r^s)$ (Proposition 7.10) and $C = (k, 1^{n-k})$ (Proposition 7.11).

## Conventions

Below, positions and values are $0, \dots, n-1$, and $i \in \mathrm{cDes}(\sigma)$ iff $\sigma(i+1) < \sigma(i)$, indices mod $n$. This is the paper's set shifted by $-1$; the shift commutes with rotation, so closure statements are unchanged. Write $r(D) = D + 1 \pmod n$ and $S_C = \{\mathrm{cDes}(\sigma) : \sigma \in C\}$. A class $C$ is *closed* if $r(S_C) \subseteq S_C$. Call $\sigma$ *$b$-split* if it is increasing on the positions $[0, b)$ and on $[b, n)$.

## Theorem

For $n \ge 2$, $C$ is closed iff $n = 3$ and $C$ is the class of transpositions, or $n = 4$ and $C$ is the class of 3-cycles.

## Lemmas

**Lemma 0.** If $C$ is closed and $D \in S_C$, then $D - 1 \in S_C$.

*Proof.* $r$ is injective on subsets of $[0, n)$, so $r$ maps the finite set $S_C$ bijectively onto itself. ∎

**Lemma 1 (initial segment).** Let $\sigma$ be increasing on the positions $[lo, hi)$, and suppose every value $u < v$ has $\sigma^{-1}(u) \in [lo, hi)$. Then $\sigma(lo + t) = t$ for all $t < v$.

*Proof.* Strong induction on $t$. Let $m = \sigma^{-1}(t) \in [lo, hi)$. If $m < lo + t$ then $\sigma(m) = m - lo < t$ by induction. If $m > lo + t$ then $s = \sigma(lo + t) < \sigma(m) = t$, and by induction $\sigma(lo + s) = s$, so $lo + s = lo + t$. Both are contradictions. ∎

In particular, $\mathrm{cDes}(\sigma) \subseteq \{n-1\}$ implies $\sigma = \mathrm{id}$, and $\mathrm{cDes}(\mathrm{id}) = \{n-1\}$.

**Lemma 2 (split representatives).** Every conjugacy class whose elements have $\ell$ nontrivial cycles contains an $\ell$-split permutation.

*Proof.* For $\sigma \in S_M$ and $x \in [0, M]$ let $e : [0, M) \to [0, M] \setminus \{x\}$ be the increasing bijection. Define $\mathrm{ext}_x(\sigma) \in S_{M+1}$ by $x \mapsto x$ and $e(q) \mapsto e(\sigma(q))$. For $p \in [0, M)$ define $\mathrm{ins}_{x,p}(\sigma) = \mathrm{ext}_x(\sigma) \cdot (x\ e(p))$: it sends $e(p) \mapsto x \mapsto e(\sigma(p))$ and agrees with $\mathrm{ext}_x(\sigma)$ elsewhere. So $x$ is inserted into the cycle of $p$; if $p$ is fixed, $\{e(p), x\}$ becomes a 2-cycle.

*Growth step.* Let $\sigma \in S_M$ be $b$-split with $1 \le b \le M$, and $\sigma(i) \ge \sigma(0) + b$ for $1 \le i < b$. The values below $\sigma(0)$ lie at positions $\ge b$, so by Lemma 1 they occupy the positions $b, \dots, b + \sigma(0) - 1$ in order. Put $x = \sigma(0) + b \le M$. Then for positions $q \ge b$, $q < x$ iff $\sigma(q) < \sigma(0)$. Checking the pairs of positions involving $x$, $e(0) = 0$ and the remaining $e(q)$ shows that $\sigma' = \mathrm{ins}_{x,0}(\sigma)$ is $b$-split, with $\sigma'(0) = x$ and $\sigma'(i) = \sigma(i) + 1$ for $1 \le i < b$.

*Adding a cycle of length $k \ge 2$.* Let $\tau \in S_m$ be $\ell$-split with $\tau(i) \ge (k-1)\ell$ for $i < \ell$. Then $\sigma_1 = \mathrm{ext}_0(\tau)$ is $(\ell+1)$-split, $\sigma_1(0) = 0$ and $\sigma_1(i) = \tau(i-1) + 1$. Apply the growth step with $b = \ell + 1$ for $j = 1, \dots, k - 1$. Before step $j$, $\sigma_j(0) = (j-1)(\ell+1)$ and $\sigma_j(i) = \tau(i-1) + j$ for $1 \le i \le \ell$. The step condition is $\tau(i-1) \ge j\ell$, which holds since $j \le k - 1$. Every step inserts into the cycle through position $0$, so the result has the cycle type of $\tau$ plus one $k$-cycle, and all its first-block values are $\ge (k-1)(\ell+1)$.

Starting from the empty permutation, add the nontrivial cycle lengths $k_1 \ge k_2 \ge \dots \ge k_\ell$ in this order; the condition on first-block values is preserved because the lengths decrease. Finally append fixed points at the last position with $\mathrm{ext}_{M}$, which keeps the split shape. ∎

**Corollary.** If $\sigma \ne \mathrm{id}$ is $\ell$-split with $1 \le \ell \le n - 1$, then $\ell - 1 \in \mathrm{cDes}(\sigma) \subseteq \{\ell - 1, n - 1\}$.

**Lemma 3.** If $1 \le d \le n-2$ and $\mathrm{cDes}(\sigma) \subseteq \{d-1, n-2\}$, then $\sigma$ has at most $d$ nontrivial cycles.

*Proof.* $\sigma$ is increasing on $[0, d)$ and on $[d, n-1)$, and $\sigma(n-1) < \sigma(0)$. Suppose a nontrivial cycle $c$ avoids $[0, d)$. Let $m = \min c \ge d$ and $u = \sigma^{-1}(m)$, so $u \in c$, $u > m$ and $\sigma(m) \ge m$.

* If $u < n - 1$, then $m, u \in [d, n-1)$ and $\sigma(m) < \sigma(u) = m$.
* If $u = n - 1$, then $m = \sigma(n-1) < \sigma(0)$. A value $w < m$ is not at a position in $[0, d)$ (those values are $\ge \sigma(0)$) nor at $n - 1$, so by Lemma 1 $\sigma(d + t) = t$ for $t < m$. With $t = m - d < m$ this gives $\sigma(m) = m - d < m$.

Both contradict $\sigma(m) \ge m$. So every nontrivial cycle meets $[0, d)$, and distinct cycles are disjoint. ∎

**Lemma 4.** Let $n \ge 3$, $0 \in \mathrm{cDes}(\sigma) \subseteq \{0, 1\}$. Then $\sigma(i) \ne i$ for all $i \ne 1$.

*Proof.* $\sigma(1) < \sigma(0)$ gives $\sigma(0) \ne 0$. Since $n - 1 \notin \mathrm{cDes}(\sigma)$, $\sigma(n-1) < \sigma(0) \le n - 1$, and $\sigma$ is increasing on $[2, n)$, so $\sigma(i) \le \sigma(n-1) - (n - 1 - i) \le i - 1$ for $2 \le i \le n-1$. ∎

**Lemma 5.** Let $n \ge 4$. No cycle $\sigma$ has $\mathrm{cDes}(\sigma) = \{0, n-2, n-1\}$.

*Proof.* Put $a = \sigma(0)$. Then $\sigma(1) < a < \sigma(n-1) < \sigma(n-2)$ and $\sigma$ is increasing on $[1, n-1)$, so $1 \le a \le n - 3$. Values below $a$ lie in positions $[1, n-1)$, so $\sigma(1 + t) = t$ for $t < a$ (Lemma 1), and $T = [0, a]$ is $\sigma$-invariant with $\sigma(0) \ne 0$. The position $y = \sigma^{-1}(n-1)$ is not fixed ($y = n - 1$ would contradict $\sigma(n-1) < \sigma(n-2)$) and $y \notin T$ (otherwise $n - 1 = \sigma(y) \le a$). So $0$ and $y$ lie in different nontrivial cycles. ∎

**Witness.** For $n \ge 5$, $w = [n-2, 2, 0, 1, 3, 4, \dots, n-3, n-1]$ (one-line notation) is $(1\ 2)\,\rho^{-1}\,(1\ 2)$ with $\rho = (0\ 1\ \cdots\ n-2)$. It has cycle type $(n-1, 1)$ and $\mathrm{cDes}(w) = \{0, 1, n-1\}$.

## Proof of the theorem

*Identity.* $S_{\{\mathrm{id}\}} = \{\{n-1\}\}$ and $r(\{n-1\}) = \{0\}$.

Let $C \ne \{\mathrm{id}\}$ be closed, with $\ell \ge 1$ nontrivial cycles; then $2\ell \le n$. Take an $\ell$-split $\sigma \in C$ (Lemma 2).

1. $\mathrm{cDes}(\sigma) = \{\ell - 1\}$. Rotating $n - \ell$ times gives $\{n-1\} \in S_C$, so $\mathrm{id} \in C$ by Lemma 1. Contradiction.
2. $\mathrm{cDes}(\sigma) = \{\ell - 1, n - 1\}$ and $\ell \ge 2$. By Lemma 0, $\{\ell - 2, n - 2\} \in S_C$, and Lemma 3 with $d = \ell - 1$ bounds the number of nontrivial cycles by $\ell - 1$. Contradiction.
3. $\mathrm{cDes}(\sigma) = \{0, n-1\}$ and $\ell = 1$: $C$ is the class of $k$-cycles. For $n = 2$ this would need $\sigma(1) < \sigma(0) < \sigma(1)$, so $n \ge 3$. The value $n - 1$ cannot sit at position $0$ (as $\sigma(0) < \sigma(n-1)$) nor at a position in $[1, n-1)$ (as $\sigma$ is increasing on $[1, n)$), so $\sigma(n-1) = n-1$ and $k \le n - 1$. Rotation gives $\{0, 1\} \in S_C$, and Lemma 4 gives $k \ge n - 1$. Hence $k = n - 1$. For $n = 3$ and $n = 4$ these are the transpositions and the 3-cycles. For $n \ge 5$, $w \in C$, and Lemma 0 gives $\{n-2, n-1, 0\} \in S_C$, contradicting Lemma 5.

*Converse.* For $n = 3$ the transpositions have $\mathrm{cDes}$-image $\{\{0,1\}, \{0,2\}, \{1,2\}\}$, and for $n = 4$ the 3-cycles have $\mathrm{cDes}$-image equal to all six 2-subsets of $\{0,1,2,3\}$. Both are closed under rotation. ∎

## Verification

* Lean 4: [`AdinHegedusRoichmanCyclicDescent.lean`](../../lean/Conjectures/AdinHegedusRoichmanCyclicDescent.lean).
* [`verify.py`](verify.py): the conjecture by brute force for $n \le 8$, the insertion construction for every class with $n \le 16$, Lemma 3 for $n \le 9$, Lemmas 4–5 and $\mathrm{cDes}(\mathrm{id})$ for $n \le 8$, and the witness for $5 \le n \le 13$.
