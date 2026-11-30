# Proof: allow sequences of $n$-cycle patterns with loops

## Setting

A cycle pattern $\mathcal{A}$ of order $n \ge 2$ has digraph the directed cycle $1 \to 2 \to \cdots \to n \to 1$ with loops at a set $S$ of $\ell$ vertices. For a real matrix $A$ in $Q(\mathcal{A})$, $q(A)$ is the number of distinct complex eigenvalues of $A$. Question 6.1 of Cavers, Charette, Colvin and Vander Meulen (*Electron. J. Linear Algebra* **41** (2025), 669–693) asks for the allow sequence of $\mathcal{A}$, i.e. the set of values taken by $q(A)$, for $n \ge 7$.

Define $N(n, 0) = 0$ and, for $1 \le \ell \le n$,

$$N(n, \ell) = \min\left( \left\lfloor \frac{n}{2} \right\rfloor,\ \left\lfloor \frac{\ell + 1}{2} \right\rfloor + [\,n \text{ and } \ell \text{ both even}\,] \right).$$

**Theorem.** There is $A \in Q(\mathcal{A})$ with $q(A) = k$ if and only if $n - N(n, \ell) \le k \le n$.

Equivalently, for $1 \le \ell \le n - 2$: $N = \lfloor \ell / 2 \rfloor + 1$ if $n$ is even and $N = \lceil \ell / 2 \rceil$ if $n$ is odd; for $\ell \in \{n - 1, n\}$: $N = \lfloor n / 2 \rfloor$. For odd $n$ and $\ell = 2$ we get $N = 1$, so $n - 2$ distinct eigenvalues never occur, as the authors expected after their Theorem 4.10.

## 1. Reduction to a polynomial problem

Let $d_i = a_{ii}$ (so $d_i \ne 0$ iff $i \in S$) and $w = \prod_i a_{i, i+1} \ne 0$. In $\det(zI - A) = \sum_\sigma \mathrm{sgn}(\sigma) \prod_i (zI - A)_{\sigma(i), i}$, a permutation contributes only if $\sigma(i) \in \{i, i - 1\}$ for every $i$. If $\sigma(i_0) = i_0 - 1$ for one $i_0$, injectivity forces $\sigma(i) = i - 1$ for every $i$. So only the identity and the backward rotation contribute, and

$$\det(zI - A) = h(z) - w, \qquad h(z) = \prod_{i=1}^n (z - d_i) = z^{n - \ell} \prod_{i \in S} (z - d_i).$$

Conversely, any real $d_i$ with $d_i \ne 0 \iff i \in S$ and any real $w \ne 0$ are realized: put $d_i$ on the diagonal, $w$ on one cycle arc and $1$ on the others.

## 2. Repeated eigenvalues (Lemma 1)

For $z$ not a root of $h$,

$$\frac{h'(z)}{h(z)} = \sum_{a} \frac{1}{z - d_a}, \qquad \frac{h''(z)}{h(z)} = \Big(\sum_a \frac{1}{z - d_a}\Big)^2 - \sum_a \frac{1}{(z - d_a)^2},$$

by the product rule applied to $\prod_a (z - d_a)$ once and twice.

Let $\zeta \in \mathbb{C}$ be a root of $p = h - w$ with multiplicity at least two. Then $h(\zeta) = w \ne 0$ and $h'(\zeta) = 0$, so $\sum_a (\zeta - d_a)^{-1} = 0$. Its imaginary part is $-\mathrm{Im} \zeta \sum_a |\zeta - d_a|^{-2}$, hence $\zeta$ is real. At a real critical non-root, $h''(\zeta)/h(\zeta) = -\sum_a (\zeta - d_a)^{-2} < 0$, so $h''(\zeta) = p''(\zeta) \ne 0$ and the multiplicity is exactly two. Since $p$ is monic of degree $n$,

$$q(A) = n - |C_w|, \qquad C_w = \{\zeta \in \mathbb{R} : h'(\zeta) = 0,\ h(\zeta) = w\}.$$

Two further facts about a real critical non-root $\zeta$:

- **(L)** some $d_a < \zeta$ and some $d_b > \zeta$: otherwise all terms of $\sum_a (\zeta - d_a)^{-1}$ have one sign.
- **(S)** if $\zeta < \zeta'$ are real critical non-roots, some $d_a$ lies strictly between them: otherwise each term $(z - d_a)^{-1}$ is strictly decreasing on $[\zeta, \zeta']$, so the two vanishing sums would satisfy $0 = \sum_a (\zeta' - d_a)^{-1} < \sum_a (\zeta - d_a)^{-1} = 0$.

## 3. Upper bound: $|C_w| \le N(n, \ell)$

For $\zeta \in C_w$ let $\pi(\zeta) = \#\{a : d_a < \zeta\}$.

- By (S), $\pi$ is strictly increasing on $C_w$, hence injective.
- By (L), $1 \le \pi(\zeta) \le n - 1$.
- The sign of $h(\zeta) = \prod_a (\zeta - d_a)$ is $(-1)^{n - \pi(\zeta)}$, and $h(\zeta) = w$, so $\pi(\zeta) \bmod 2$ is the same for all $\zeta \in C_w$.
- Let $a_0 = \#\{a : d_a < 0\}$ and $m = n - \ell = \#\{a : d_a = 0\}$. If $\zeta < 0$ then $\pi(\zeta) \le a_0$; if $\zeta > 0$ then $\pi(\zeta) \ge a_0 + m$; if $\zeta = 0$ then $m = 0$. So $\pi(\zeta) \notin (a_0, a_0 + m)$.

Thus $\pi(C_w)$ is a set of integers of one parity $c$ in $[1, a_0] \cup [a_0 + m, n - 1]$, where $a_0 \le \ell$. A set of integers of parity $c$ in $[lo, hi]$ has at most $\lfloor (hi + 2 - c)/2 \rfloor - \lfloor (lo + 1 - c)/2 \rfloor$ elements (halving is injective on it). Bounding the two intervals separately and the whole interval $[1, n - 1]$, a case check on the parities of $n$, $\ell$, $a_0$, $c$ gives $|C_w| \le N(n, \ell)$. Together with $q(A) \le n$ this proves the "only if" direction.

## 4. Realization lemma (critical values are free)

Fix $D \ge 0$, positions $0, \dots, D$ for the distinct roots, and a surjection $\kappa$ from the $n$ root slots onto the positions (so position $k$ has multiplicity $\mu_k = |\kappa^{-1}(k)| \ge 1$). For $x_0 < \cdots < x_D$ let $h_x(z) = \prod_a (z - x_{\kappa(a)})$. Let

$$\sigma_i = (-1)^{\#\{a : \kappa(a) > i\}}, \qquad O = \{ y \in \mathbb{R}^D : \sigma_i y_i > 0 \text{ for all } i \},$$

the open orthant containing the critical values (gap $i$ is $(x_i, x_{i+1})$; $h_x$ has sign $\sigma_i$ there).

**Lemma.** For every $y \in O$, every position $k_0$ and every $t \in \mathbb{R}$ there are $x_0 < \cdots < x_D$ with $x_{k_0} = t$ and points $u_i \in (x_i, x_{i+1})$ with $h_x'(u_i) = 0$ and $h_x(u_i) = y_i$ for all $i$.

*Proof.* Let $W = \{(x, u) : x_i < u_i < x_{i+1}\}$ (open) and

$$\Phi(x, u) = \big( (h_x'(u_i))_i,\ (h_x(u_i))_i,\ x_{k_0} \big) : \mathbb{R}^{D+1} \times \mathbb{R}^D \to \mathbb{R}^D \times \mathbb{R}^D \times \mathbb{R},$$

a polynomial map between spaces of equal dimension $2D + 1$. Let $I = \{ y : \Phi(x, u) = (0, y, t) \text{ for some } (x, u) \in W \}$. Then $I \subseteq O$ by the sign rule.

*$I$ is open.* Let $\Phi(x, u) = (0, y, t)$ with $(x, u) \in W$, and suppose $D\Phi(x, u)(\delta x, \delta u) = 0$.

- The last component gives $\delta x_{k_0} = 0$.
- The middle components: since $h_x'(u_i) = 0$, the derivative of $h_x(u_i)$ is $-h_x(u_i) \sum_a \delta x_{\kappa(a)} / (u_i - x_{\kappa(a)})$, and $h_x(u_i) \ne 0$. Writing $c_k = \mu_k \delta x_k$, we get $\sum_k c_k/(u_i - x_k) = 0$ and also $\sum_k \mu_k/(u_i - x_k) = 0$ for all $i$.
- *Polynomial-degree step.* For a vector $f$ put $Q_f(z) = \sum_k f_k \prod_{r \ne k} (z - x_r)$, of degree at most $D$ with $z^D$-coefficient $\sum_k f_k$, and $Q_f(u_i) = \prod_r (u_i - x_r) \sum_k f_k/(u_i - x_k)$. So $R = (\sum \mu) Q_c - (\sum c) Q_\mu$ has degree less than $D$ and vanishes at the $D$ distinct points $u_i$; hence $R = 0$. Evaluating at $x_k$ gives $(\sum \mu)\, c_k = (\sum c)\, \mu_k$, i.e. $\delta x_k = (\sum c)/(\sum \mu)$ is constant. With $\delta x_{k_0} = 0$, $\delta x = 0$. No Cauchy determinant is needed.
- The first components then read $h_x''(u_i)\, \delta u_i = 0$, and $h_x''(u_i) \ne 0$ by Section 2, so $\delta u = 0$.

So $D\Phi(x, u)$ is injective, hence invertible, and the inverse function theorem gives that $\Phi(W)$ contains a neighbourhood of $(0, y, t)$; all $(0, y', t)$ with $y'$ near $y$ lie in it.

*$I$ is closed in $O$.* First, at a configuration in $W$ with $h_x'(u_i) = 0$, write $l = u_i - x_i$ and $r = x_{i+1} - u_i$. Split $0 = \sum_a (u_i - x_{\kappa(a)})^{-1}$ into roots left and right of the gap: the left part is at least $1/l$ and at most $n/l$, the right part is at least $-n/r$ and at most $-1/r$. Hence $r \le n l$ and $l \le n r$, so every root is at distance at least $g_i/(n + 1)$ from $u_i$, where $g_i = x_{i+1} - x_i$, and

$$\left( \frac{g_i}{n + 1} \right)^n \le |h_x(u_i)|.$$

Now let $y \in O$ be a limit of $y^{(m)} \in I$, realized by $(x^{(m)}, u^{(m)})$ with $x^{(m)}_{k_0} = t$. The $y^{(m)}$ are bounded by some $Y \ge 1$, so every gap is at most $(n + 1) Y$, and all coordinates lie in a fixed ball. A subsequence converges to some $(x, u)$ with $x_i \le u_i \le x_{i+1}$, $x_{k_0} = t$, $h_x'(u_i) = 0$ and $h_x(u_i) = y_i$. Since $y_i \ne 0$, $u_i$ is not a root, so the inequalities are strict and $y \in I$.

*$I$ is nonempty.* Take $x_k = k - k_0 + t$ and let $u_i$ be a Rolle point of $h_x$ in $(x_i, x_{i+1})$.

$O$ is convex, hence connected, and $I \subseteq O$ is nonempty, open, and closed in $O$, so $I = O$. $\square$

Only surjectivity is used; no covering-space argument is needed.

**Counting.** In a realized configuration, $C_w = \{u_i : y_i = w\}$. Indeed, by (L) a real critical non-root $\zeta$ lies between $x_0$ and $x_D$, hence in some open gap $(x_i, x_{i+1})$, and by (S) it equals $u_i$. The $u_i$ are distinct since they lie in disjoint gaps.

## 5. Lower bound

Choose multiplicities with every interior multiplicity even, so that all $\sigma_i$ are equal (say to $\sigma$), the zero root of multiplicity $m = n - \ell$ at position $k_0$, and $D \ge N(n, \ell)$ gaps:

| case | multiplicities (left to right) | $k_0$ | $D$ |
|---|---|---|---|
| $\ell < n$, not ($n$, $\ell$ even and $\ell \ge 2$) | $m, 2, \dots, 2\,[, 1]$ | $0$ | $\lceil \ell/2 \rceil$ |
| $\ell < n$, $n$ and $\ell$ even, $\ell \ge 2$ | $1, m, 2, \dots, 2, 1$ | $1$ | $\ell/2 + 1$ |
| $\ell = n$ | $1, 2, \dots, 2\,[, 1]$ | none | $\lfloor n/2 \rfloor$ |

In the second row $m$ is even, so the interior zero root does not change the sign. For $0 \le j \le N(n, \ell)$ take $w = \sigma$ and $y_i = w$ for $i < j$, $y_i = 2w$ otherwise. The realization lemma (with $t = 0$, or with $k_0 = 0$ and $t = 1$ when $\ell = n$) gives roots; the nonzero roots become the loop entries $d_i$, $i \in S$. By the counting step $|C_w| = j$, so $q(A) = n - j$. $\blacksquare$

## Formalization

[`lean/Conjectures/CaversCycleAllowSequence.lean`](../../lean/Conjectures/CaversCycleAllowSequence.lean) follows these steps: `charpoly_cyclePattern` (Section 1), `rootMultiplicity_le_two`, `one_lt_rootMultiplicity_iff`, `card_roots_toFinset_add` and `repeated_roots_eq_critical_hits` (Section 2), `critSet_card_le` and `upper_bound_distinct` (Section 3), `cauchy_kernel`, `critMap_fderiv_injective`, `isOpen_img`, `gap_bound`, `closure_inter_subset` and `critical_values_surjective` (Section 4), `realize_of_pattern` and `lower_bound` (Section 5), and the main statements `allow_sequence_iff` and `odd_n_two_loops_forbids_n_sub_2`.
