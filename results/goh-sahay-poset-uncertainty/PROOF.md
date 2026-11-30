# Proofs

## Setting

Let $P$ be a locally finite poset with bottom element $\hat 0$ and let $K$ be a field ($\mathbb C$ in Goh's paper). For incidence functions $\alpha, \beta$ write $(\alpha * \beta)(x, y) = \sum_{x \le z \le y} \alpha(x, z)\beta(z, y)$ and $\delta(x, y) = [x = y]$. Goh's transform of $g : P \to K$ is
$$(\alpha g)(y) = \sum_{x \le y} \alpha(x, y)\, g(x).$$
Following Goh (*Contrib. Discrete Math.* 21(1) (2026), 142–148), $P$ *adheres to the uncertainty principle with respect to* $(\alpha, \beta)$ if $\alpha * \beta = \beta * \alpha = \delta$ and whenever $f = \alpha g$ and $g = \beta f$ with $f, g$ not both zero, at most one of $f, g$ is finitely supported. Put $S_x = \{y : \alpha(x, y) \ne 0\}$ and $T_x = \{y : \beta(x, y) \ne 0\}$.

> **Goh, Conjecture 4.3.** Let $P$ be a locally finite join-semilattice with bottom element and let $\alpha, \beta$ be inverse to one another. Then $P$ adheres to the uncertainty principle with respect to $(\alpha, \beta)$ if and only if $S_x$ and $T_x$ are infinite for all $x$.

The "only if" direction is Goh's Proposition 4.2. The "if" direction is false.

**Lemma 0.** If $\alpha * \beta = \delta$ then $\beta(\alpha g) = g$ for every $g$. Hence for an inverse pair the uncertainty principle says exactly: no nonzero finitely supported $g$ has finitely supported $\alpha g$.

*Proof.* $\sum_{x \le y} \beta(x, y) \sum_{w \le x} \alpha(w, x) g(w) = \sum_{w \le y} g(w) (\alpha * \beta)(w, y) = g(y)$. If $g = 0$ then $f = \alpha g = 0$, so "not both zero" means $g \ne 0$. ∎

## 1. The chain

On $(\mathbb N, \le)$ let $\alpha(x, y) = a_{y-x}$ for $y \ge x$, where $a(t) = \sum a_k t^k$ is a formal power series. Then $(\alpha * \beta)(x, y) = [t^{y-x}]\, a(t) b(t)$, so Toeplitz kernels multiply like power series, and $(\alpha g)(y) = [t^y]\, a(t) G(t)$ with $G(t) = \sum g_k t^k$.

**Theorem 1.** The Toeplitz kernel of $a$ satisfies the uncertainty principle iff $a$ is not rational, i.e. there are no polynomials $P, Q$ with $Q \ne 0$ and $Q a = P$.

*Proof.* A nonzero finitely supported $g$ with finitely supported $f = \alpha g$ is the same as polynomials $G \ne 0$ and $F$ with $aG = F$. ∎

**Counterexample 1.** Take $a = (1 + 2t)/(1 - t)$ and $b = (1 - t)/(1 + 2t)$. Then $ab = 1$, $a = (1, 3, 3, 3, \dots)$ and $b_k = -3(-2)^{k-1}$ for $k \ge 1$, so every coefficient is nonzero and every $S_x$ and $T_x$ equals $\{y : y \ge x\}$. For $g = \delta_0 - \delta_1$ (that is, $G = 1 - t$) we get $F = aG = 1 + 2t$, so $f = \delta_0 + 2\delta_1$, and $g = \beta f$ by Lemma 0. Both are finitely supported, so the "if" direction of Conjecture 4.3 fails. More generally any rational $a$ that is neither a polynomial nor the reciprocal of a polynomial is a counterexample.

## 2. The divisibility lattice with a multiplicative kernel

On $(\mathbb Z_{>0}, \mid)$ let $\alpha(x, y) = a(y/x)$ for $x \mid y$, where $a(1) = 1$, $a(2^k) = 3$ for $k \ge 1$ and $a(n) = 0$ if $n$ is not a power of $2$. The function $a$ is multiplicative: if $\gcd(m, n) = 1$ and $mn$ is a power of $2$, then $m$ and $n$ are powers of $2$ and one of them is $1$; if $mn$ is not a power of $2$, one of $m, n$ is not either.

The divisors $d$ of $n$ with $a(d)\,b(n/d) \ne 0$ for functions $a, b$ supported on powers of two are the $d = 2^i$ with $n = 2^m$, $i \le m$, so $(a \star b)(2^m) = \sum_{i \le m} a(2^i) b(2^{m-i})$ and $(a \star b)(n) = 0$ otherwise. Hence $a$ has Dirichlet inverse $b(2^k) = [t^k](1 - t)/(1 + 2t)$, i.e. $b(1) = 1$, $b(2^k) = -3(-2)^{k-1}$, and $b = 0$ off powers of $2$. The map $z \mapsto z/x$ identifies $[x, y]$ with the divisors of $y/x$, so $\alpha$ and $\beta(x, y) = b(y/x)$ are inverse in the incidence algebra. Every $S_x$ and $T_x$ contains $\{x 2^k : k \ge 0\}$ and is infinite.

For $g = \delta_1 - \delta_2$: $f(y) = a(y) - [2 \mid y]\, a(y/2)$. This equals $1$ at $y = 1$, $3 - 1 = 2$ at $y = 2$, $3 - 3 = 0$ at $y = 2^m$ with $m \ge 2$, and $0$ when $y$ is not a power of $2$ (then neither is $y/2$). So $f = \delta_1 + 2\delta_2$, and Conjecture 4.3 fails on Goh's own divisibility lattice with a multiplicative kernel.

## 3. The Möbius case on join-semilattices

For $(\alpha, \beta) = (\mu, \zeta)$, Goh's uncertainty principle is Sahay's property M: no nonzero finitely supported $f$ has finitely supported $g(y) = \sum_{x \le y} f(x)$.

**Theorem 2.** Let $P$ be a locally finite join-semilattice with $\hat 0$. The following are equivalent:

- (a) $P$ has property M;
- (b) every row $\mu(x, \cdot)$ has infinite support;
- (c) every $x$ has infinitely many upper covers.

The equivalence (a) $\Leftrightarrow$ (b) is Sahay's Theorem 1.10 (arXiv:2603.01018), which settles Goh's Conjecture 1.9 by a different argument through property $H_{\mathbb N}$. The proof below is short and adds (c).

*(c) ⇒ (a).* Let $f \ne 0$ have finite support $S$ and let $u$ be a minimal element of $S$. Then $g(u) = f(u) \ne 0$. Put $m = u \vee \bigvee S$. The set $\{z : z \le m\}$ is finite, so infinitely many covers $z$ of $u$ satisfy $z \not\le m$. Fix one and take $w \in S$ with $w \le z$. If $w \not\le u$ then $u < w \vee u \le z$, so $w \vee u = z$ because $z$ covers $u$, giving $z \le m$, a contradiction. Hence $\{w \in S : w \le z\} = \{w \in S : w \le u\}$ and $g(z) = g(u) \ne 0$ for infinitely many $z$.

*(a) ⇒ (c).* Suppose $x$ has a finite set $C$ of upper covers. Let $f = \sum_{I \subseteq C} (-1)^{|I|} \delta_{x \vee \bigvee I}$, which is finitely supported. Then $g(y) = \sum_{I \subseteq C,\ x \vee \bigvee I \le y} (-1)^{|I|}$. If $x \not\le y$ this is $0$. If $x \le y$ it is $\sum_{I \subseteq C_y} (-1)^{|I|} = [C_y = \emptyset]$ with $C_y = \{c \in C : c \le y\}$. Local finiteness gives a cover of $x$ below every $y > x$, so $C_y = \emptyset$ iff $y = x$. Thus $g = \delta_x$, both $f$ and $g$ are finitely supported, and $f \ne 0$.

*(b) ⇔ (c).* $\mu(x, z) = -1$ for every cover $z$ of $x$, so (c) ⇒ (b). In the proof of (a) ⇒ (c), $g = \delta_x$ means $f$ satisfies $\sum_{x \le w \le y} f(w) = \delta(x, y)$ and vanishes off $\{w \ge x\}$, so $f = \mu(x, \cdot)$, which is then finitely supported. ∎

Goh asked (p. 148) whether his hypothesis (ii) can be dropped and whether the covering condition is necessary. Theorem 2 answers both: the covering condition alone characterizes property M.

## 4. Sahay's speculation on reduced incidence algebras

Sahay (arXiv:2603.01018, §1 and §6) calls $t : P \times P \to \mathbb N$ a *typing* if $t(x, y) = 0$ exactly when $x \not\le y$ and the convolution of two functions depending only on the type again depends only on the type. The type-dependent incidence functions form the reduced incidence algebra $R$; with $t$ surjective onto $\mathbb N_{>0}$ they are functions on $\mathbb N_{>0}$. Property R: for $f \in R$ (nonzero) and $g = \zeta * f$, at most one of $\mathrm{supp}_R f$, $\mathrm{supp}_R g$ is finite. At the end of §6 Sahay writes: "I think it may be the case that $P$ has property R precisely when $\mu_P \in R$ is not finitely supported as a function on the natural numbers."

**Counterexample 3.** Fix $c \ge 2$. Let $P = \{\hat 0\} \sqcup A_1 \sqcup A_2 \sqcup \cdots$, with each $A_i$ a $c$-element antichain and $x < y$ iff $\mathrm{lev}(x) < \mathrm{lev}(y)$. This is a binomial poset (Stanley, EC1 §3.18) with factorial function $B(n) = c^{n-1}$ for $n \ge 1$; it is locally finite with $\hat 0$. An interval $[x, y]$ of length $n$ has one element at height $0$, one at height $n$ and $c$ at each height strictly between. Hence for $t(x, y) = \mathrm{lev}(y) - \mathrm{lev}(x) + 1$,
$$\sum_{x \le z \le y} F_1\bigl(t(x, z)\bigr) F_2\bigl(t(z, y)\bigr) = \sum_{d=0}^{n} w_{n,d}\, F_1(d + 1)\, F_2(n - d + 1), \qquad w_{n,d} = \begin{cases} 1 & d \in \{0, n\} \\ c & \text{otherwise,}\end{cases}$$
which depends only on $n$, so $t$ is a surjective typing.

*Möbius function.* Let $M(0) = 1$ and $M(n) = -(1 - c)^{n-1}$ for $n \ge 1$. For $n = k + 1 \ge 1$,
$$\sum_{d=0}^{n} w_{n,d} M(d) = 1 - c\sum_{i<k} (1 - c)^i - (1 - c)^k = 0,$$
since $c \sum_{i<k} (1-c)^i = 1 - (1-c)^k$. By induction on $\mathrm{lev}(y)$, $\mu(x, y) = M(\mathrm{lev}(y) - \mathrm{lev}(x))$. As $c \ne 1$, $\mu$ is nonzero on every interval, so $\mu$ is not finitely supported in $R$.

*Property R fails.* Let $f(t = 1) = c$, $f(t = 2) = -1$ and $f = 0$ on other types. For an interval of length $n \ge 2$,
$$(\zeta * f)(x, y) = \sum_{x \le z \le y} f(z, y) = 1 \cdot c + c \cdot (-1) = 0,$$
from $z = y$ and the $c$ elements one level below $y$. So $\mathrm{supp}_R(\zeta * f) \subseteq \{1, 2\}$ and $\mathrm{supp}_R f = \{1, 2\}$: property R fails although $\mu$ is not finitely supported. This refutes the speculation.

*Property M also fails.* As a function on $P$, $f = c\,\delta_{\hat 0} - 1_{A_1}$ has $g(y) = \sum_{w \le y} f(w)$ equal to $c$ at $\hat 0$, $c - 1$ on $A_1$ and $c - c = 0$ above. Every row of $\mu$ is infinitely supported (Sahay's property G), so $P$ has G but not M. This is a two-level witness for Sahay's Theorem 1.7, which disproves Goh's general-poset Conjecture 1.6.

**Theorem 3 (binomial posets).** Let $P$ be a binomial poset with factorial function $B$, typed by length, and $Z(t) = \sum_{n \ge 0} t^n / B(n)$. Then $P$ has property R iff $Z$ is irrational, and $\mu$ is finitely supported iff $1/Z$ is a polynomial.

*Proof.* By Stanley (EC1, Theorem 3.18.4), $f \mapsto \sum_n f(n) t^n / B(n)$ (indexing by length) is an algebra isomorphism $R \cong K[[t]]$ that maps finitely supported functions to polynomials, $\zeta$ to $Z$ and $\mu$ to $1/Z$. A nonzero finitely supported $f$ with finitely supported $\zeta * f$ is a pair of polynomials $F \ne 0$, $G$ with $ZF = G$. ∎

Sahay's equivalence therefore holds for a binomial poset exactly when "$Z$ rational $\Rightarrow$ $1/Z$ polynomial". The chain has $Z = 1/(1-t)$, which is rational with polynomial reciprocal; the Boolean and subspace lattices have transcendental $Z$ ($e^t$ and its $q$-analogue). For the blown-up chain, $Z = 1 + \sum_{n \ge 1} t^n / c^{n-1} = (1 + (c - 1)t/c)/(1 - t/c)$, which is rational and its reciprocal is not a polynomial.
