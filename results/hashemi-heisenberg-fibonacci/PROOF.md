# Proof: periods of t-Fibonacci sequences in the Heisenberg group of order $p^3$

Lean: [`HashemiHeisenbergFibonacci.lean`](../../lean/Conjectures/HashemiHeisenbergFibonacci.lean). Section numbers below follow the file.

## 0. Definitions

**Group.** For a prime $p$, $G_p = \langle x, y \mid x^p = y^p = 1,\ [x,y] \text{ central}\rangle$ has order $p^3$ and every element is uniquely $x^a y^b z^c$ with $z = [y,x] = y^{-1}x^{-1}yx$ central ([HP, Corollary 2]). In these coordinates

$$(a,b,c)(a',b',c') = (a+a',\ b+b',\ c+c'+b a').$$

Lean `Heis p` uses this law. `equivUT` identifies it with the upper unitriangular group, $(a,b,c) \mapsto \begin{pmatrix}1&b&c\\0&1&a\\0&0&1\end{pmatrix}$, and `mem_UT_iff` characterises the image as the unitriangular matrices. For $p \ne 2$, `equivSym` identifies it with symmetric coordinates $(a, b, c - ab/2)$, where the law is $(x,y,z)(x',y',z') = (x+x', y+y', z+z'+(yx'-xy')/2)$. Further checks: $x^p = y^p = 1$, $z = y^{-1}x^{-1}yx$ is central, $[x,y] = z^{-1}$ (both commutator conventions), $|G_p| = p^3$, and the normal form. $H(p,p,p)$ of [MGH] and $G_2$ with $\alpha=\beta=\gamma=1$ of [MDH] are the same group, with $a = x$, $b = y$, $c = [a,b]$.

**Sequences.** Index from $0$, so the paper's $x_{n+1}$ is `paperSeq t s n`. For a seed $s = (s_0,\dots,s_{j-1})$ with $j \le t$: $x_n = s_n$ for $n < j$; $x_n = x_0 x_1 \cdots x_{n-1}$ for $j \le n < t$; $x_n = x_{n-t} \cdots x_{n-1}$ for $n \ge t$ ([HP, Def. 1], [MDH, Def. 1.1], [MGH, Def. 2]). The window map is $\Phi(g_0,\dots,g_{t-1}) = (g_1,\dots,g_{t-1}, g_0\cdots g_{t-1})$. $\mathrm{LEN}_t(G;s)$ is the minimal period of $\Phi$ at the initial window. `LEN_spec` shows that it is the least $n > 0$ with $x_{m+n} = x_m$ for all $m$.

**Wall numbers.** $F_n(t)$ has $F_0 = \dots = F_{t-2} = 0$, $F_{t-1} = 1$ and $F_{n+t} = \sum_{k<t} F_{n+k}$. $K(t,m)$ is the period of $F_n(t) \bmod m$ (`K`, `K_spec`).

**Padding (`paperSeq_eq_padSeed`, `LEN_eq_padSeed`).** The prefix-product initialisation is the window sequence of $(1,\dots,1,s_0,\dots,s_{j-1})$ (with $t-j$ identities) shifted by $t-j$. Since $\Phi$ is a bijection of a finite set, both windows have the same period.

## 1. Coordinates and operators

Write $x_n = (a_n, b_n, c_n)$. By the product formula (`heis_prod_ofFn`), $a$ and $b$ satisfy $y_{n+t} = \sum_{k<t} y_{n+k}$, and

$$c_{n+t} = \sum_{k<t} c_{n+k} + H_n,\qquad H_n = \sum_{j<t}\Big(\sum_{i<j} b_{n+i}\Big) a_{n+j}.$$

Embed $\mathbb{F}_p$ in an algebraic closure $E$. On sequences $\mathbb{N} \to E$ let $\sigma$ be the shift and $q(\sigma)$ the operator of $q \in E[X]$. Put

$$f = X^t - \sum_{k<t} X^k,\qquad g = (X-1)f = X^{t+1} - 2X^t + 1.$$

Solutions of the linear recurrence are exactly $\ker f(\sigma)$.

**Lemma 1.1 (`fpoly_dvd_of_op_eq_zero`).** If $q(\sigma)F = 0$ for the Wall sequence $F$, then $f \mid q$.
*Proof.* Let $r = q \bmod f$, so $r(\sigma)F = 0$. If $r \ne 0$ has degree $d < t$, evaluate at $n = t-1-d$: $\sum_{k \le d} r_k F_{t-1-d+k} = r_d \ne 0$, because $F_m = 0$ for $m < t-1$ and $F_{t-1} = 1$. ∎

Since $F$ is $K$-periodic, $f \mid X^K - 1$, so every solution over $E$ is $K$-periodic (`per_K_of_isSol`).

## 2. Products of roots

**Lemma 2.1 (`root_identity`, `root_mul_root`).** In a field, a root $\alpha$ of $f$ satisfies $\alpha^t(2-\alpha) = 1$. If $2 \ne 0$ and $\alpha, \beta, \alpha\beta$ are roots, then
$$\alpha^t\beta^t \cdot 2(1-\alpha)(1-\beta) = \alpha^t(2-\alpha)\,\beta^t(2-\beta) - (\alpha\beta)^t(2-\alpha\beta) = 0,$$
so $\alpha = 1$ or $\beta = 1$. Also $f(1) = 1 - t$, so $1$ is a root iff $p \mid t-1$ (`fpoly_isRoot_one_iff_dvd`). ∎

**Lemma 2.2 (`good_mul`).** Let $q_1, q_2 \ne 0$ with $q_1(\sigma)a = 0$ and $q_2(\sigma)b = 0$, and suppose $f(\alpha\beta) \ne 0$ for all roots $\alpha$ of $q_1$ and $\beta$ of $q_2$. Then some $h$ coprime to $f$ has $h(\sigma)(ab) = 0$.
*Proof.* Factor $q_i$ into linear factors over $E$ and induct on the two factor lists, using
$$(\sigma - \alpha\beta)(ab) = \big((\sigma-\alpha)a\big)\,(\sigma b) + \alpha\, a\,(\sigma-\beta)b.$$
The two terms on the right have shorter annihilators, and $X - \alpha\beta$ is coprime to $f$. ∎

If $h(\sigma)y = 0$ with $\gcd(f,h) = 1$ and $y$ is $K$-periodic, write $uf + vh = 1$. Then $z = u(\sigma)y$ is $K$-periodic and $f(\sigma)z = y$ (`exists_solve`).

## 3. Non-resonant case $p \nmid t-1$ (`central_per_NR`)

$H$ is a sum of products $(\sigma^i b)(\sigma^j a)$ of solutions. By Lemma 2.1, $f(\alpha\beta) \ne 0$ for all roots $\alpha, \beta$ of $f$, so Lemma 2.2 gives a $K$-periodic $z$ with $f(\sigma)z = H$. Then $c - z$ solves the homogeneous recurrence and is $K$-periodic, so $c$ is $K$-periodic. ∎

## 4. Period $pK$ always (`central_per_pK`)

$H$ is $K$-periodic, so $\delta_n = c_{n+K} - c_n$ solves the homogeneous recurrence and is $K$-periodic. Hence $c_{n+jK} = c_n + j\delta_n$, and $j = p$ gives $c_{n+pK} = c_n$. ∎

## 5. Resonant case $p \mid t-1$ (`central_per_R`)

Now $t = 1$ in $E$, and $f = (X-1)f_1$ with $f_1 = \sum_{k<t}(k+1)X^k$ (`fpoly_eq_mul`), $f_1(1) = t(t+1)/2 = 1$ and $f_1(0) = 1$.

**Separability and $p \nmid K$ (`fpoly_separable_of_resonant`, `not_dvd_K`).** At a common root $\alpha$ of $f$ and $f'$, $g'(\alpha) = (t+1)\alpha^t - 2t\alpha^{t-1} = 2\alpha^{t-1}(\alpha - 1) = 0$. Since $f(0) = -1$, this forces $\alpha = 1$, but $f'(1) = f_1(1) = 1$. So $f$ is squarefree. If $K = pK'$, then $f \mid X^K - 1 = (X^{K'}-1)^p$, hence $f \mid X^{K'}-1$ and $F$ has period $K' < K$, a contradiction.

**Decomposition.** For a solution $y$, $f_1(\sigma)y$ is constant, equal to $\sum_{k<t}(k+1)y_k$. Let $a_1 = \sum(k+1)a_k$, $b_1 = \sum(k+1)b_k$ (the invariant $I = (a_1,b_1)$), $a' = a - a_1$, $b' = b - b_1$. Then $f_1(\sigma)a' = f_1(\sigma)b' = 0$. By bilinearity, using $\sum_{j<t} j = 0$ and $t - 1 - i = -i$ in $E$,
$$H_n = H'_n + \sum_{j<t} j\,D_{n+j} = H'_n - D_{n+t},\qquad D = b_1 a - a_1 b,$$
where $H'$ is $H$ for $(a',b')$. The last step uses $f_1(\sigma)D = 0$ and the recurrence for $D$.

The roots of $f_1$ are roots of $f$ different from $1$, so by Lemmas 2.1 and 2.2 there is a $K$-periodic $z$ with $f(\sigma)z = H'$. Put $Y = c - z$, so $f(\sigma)Y = -\sigma^t D$.

* If $D = 0$, then $Y$ solves the homogeneous recurrence, so $c$ is $K$-periodic.
* If $c$ is $K$-periodic, then $Y$ is killed by $X^K - 1$, which is squarefree because $p \nmid K$, and by $f_1 f$, since $f_1(\sigma)D = 0$. The gcd of these two polynomials is squarefree and divides $f_1 f \mid f^2$, so it divides $f$. Hence $f(\sigma)Y = 0$ and $\sigma^t D = 0$. Since $\gcd(X^t, f_1) = 1$, $D = 0$.

So in the resonant case $c$ is $K$-periodic iff $b_1 a_n = a_1 b_n$ for all $n$. ∎

**Invariant form (`invariant_iff`, `minimalPeriod_eq_of_invariant`).** If $\det(v_{m_1}, v_{m_2}) \ne 0$ for some $m_1, m_2$ (the seed generates $G_p$), then $b_1 a_n = a_1 b_n$ for all $n$ iff $I = 0$.

## 6. From central periodicity to LEN (`main_window`, `minimalPeriod_eq_pK`, `minimalPeriod_eq_K`)

The window is $d$-periodic iff $a$, $b$, $c$ are. If the abelian part has exact period $K$, then $K \mid \mathrm{LEN} \mid pK$, and $\mathrm{LEN} = K$ iff $c$ is $K$-periodic. Otherwise $\mathrm{LEN} = pK$, since $p$ is prime.

## 7. The three seeds (`LEN_HP`, `LEN_MDH`, `LEN_MGH`)

After padding, the abelian windows are unit vectors:

| seed | $a$-window | $b$-window | $I = (a_1, b_1)$ | exact period $K$ |
|---|---|---|---|---|
| [HP] $(x,y)$ | $e_{t-2}$ | $e_{t-1}$ | $(t-1,\ t)$ | $b = F$ |
| [MDH] $(c,a,b)$ | $e_{t-2}$ | $e_{t-1}$ | $(t-1,\ t)$ | $b = F$ |
| [MGH] $(a,b,c)$ | $e_{t-3}$ | $e_{t-2}$ | $(t-2,\ t-1)$ | $\sigma b - a = F$ |

With unit windows at distinct positions, $b_1 a_n = a_1 b_n$ for all $n$ forces $a_1 = b_1 = 0$ (`minimalPeriod_of_unit_window`). In the resonant case $b_1 = t = 1$ for [HP] and [MDH], and $a_1 = t - 2 = -1$ for [MGH]. So for all three seeds

$$\mathrm{LEN}_t = \begin{cases} p\,K(t,p) & p \mid t-1,\\ K(t,p) & \text{otherwise.}\end{cases}$$

## 8. Consequences

* [HP] conjecture false (`HP_conjecture_false`, `HP_counterexample_family`): for every odd $p$ and $t \ge 3$ with $p \mid t-1$, $\mathrm{LEN}_t(G_p) = pK \ne K$. The smallest case is $K(4,3) = 26$ and $\mathrm{LEN}_4(G_3) = 78$; [HP, Table 2] lists 26 (`K_four_three`, `LEN_four_three`). `HP_conjecture_iff`: equality holds iff $p \nmid t-1$.
* [MDH] open question true for every odd prime $p$ and $t \ge 3$ (`MDH_question_true`).
* [MGH] open question false (`MGH_question_false`): $L_3(H(3,3,3)) = K(3,3) = 13 \ne 39 = K_3(9)$ (`LEN_MGH_three`, `K_three_three`, `K_three_nine`).
