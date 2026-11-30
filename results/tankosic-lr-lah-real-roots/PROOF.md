# Proof: the $(\ell,r)$-Lah polynomials have only real, non-positive roots

Source: A. Žigon Tankosič, *The $(\ell, r)$-Lah Numbers*, J. Integer Seq. **26** (2023), Article
23.2.6, Conjecture 10.

## Setup

Write $L(n,k) = \langle n,k\rangle_r^{(\ell)}$. By Theorem 4 of the paper, $L(r,r)=1$,
$L(n,k)=0$ unless $r \le k \le n$, and for $n > r$

$$L(n,k) = (n+k-1)^{\ell} L(n-1,k) + L(n-1,k-1).$$

Let $P_n(x) = \sum_{k} L(n,k) x^k$, $D = d/dx$ and $\theta = xD$. Call a real polynomial
*real-rooted* if it is zero or all its complex roots are real, that is, it has $\deg$ real roots
counted with multiplicity.

**Theorem.** For $\ell \ge 1$ and $n \ge r \ge 0$, $P_n$ is nonzero and real-rooted, and all its
roots are $\le 0$.

## Step 1: operator form

Let $R_n = x^n P_n = \sum_k L(n,k) x^{n+k}$. Since $\theta^{\ell} x^{m} = m^{\ell} x^m$,

$$\theta^{\ell} R_{n} = \sum_k (n+k)^{\ell} L(n,k)\, x^{n+k},$$

and the recurrence becomes

$$R_{n+1} = x\,(x + \theta^{\ell})\,R_n \quad (n \ge r), \qquad R_r = x^{2r}.$$

## Step 2: conjugation

Let $e = \ell - 1$ and let $E$ be the linear map $x^m \mapsto x^m/(m!)^{e}$. On a monomial,

$$(\theta^{e}x)^2(1+D)\,x^m = (m+1)^e(m+2)^e x^{m+2} + m\,m^e(m+1)^e x^{m+1}.$$

Applying $E$ gives $x^{m+2}/(m!)^e + m^{\ell} x^{m+1}/(m!)^{e}$, using
$(m+2)! = (m+2)(m+1)\,m!$ and $(m+1)! = (m+1)\,m!$. This is $x(x+\theta^{\ell})E x^m$. Hence

$$E\,(\theta^{e}x)^2(1+D) = x\,(x+\theta^{\ell})\,E,$$

and $R_n = E H_n$, where $H_r = ((2r)!)^{e} x^{2r}$ and $H_{n+1} = (\theta^{e}x)^2(1+D) H_n$.

## Step 3: operators that preserve real-rootedness

**Lemma A.** If $g \ne 0$ and $\deg g \le N(g) + 1$, where $N(g)$ is the number of real roots of $g$
counted with multiplicity, then $g$ is real-rooted.

*Proof.* $g = \prod (x - a_i)\cdot k$ over its real roots, and $\deg k \le 1$. A real polynomial of
degree at most one is real-rooted. $\square$

**Lemma B.** For every real $\beta$ and every real-rooted $p$, the polynomial $\beta p + p'$ is
real-rooted.

*Proof.* Let $g = \beta p + p'$; assume $g \ne 0$ and $p \ne 0$. Put $f(t) = e^{\beta t}p(t)$, so
$f'(t) = e^{\beta t} g(t)$.

- If $a$ is a root of $p$ of multiplicity $m$, then $(x-a)^{m-1}$ divides $p$ and $p'$, hence
  $g$.
- If $a < b$ are consecutive distinct roots of $p$, Rolle's theorem for $f$ on $[a,b]$ gives a root
  of $g$ in $(a,b)$, which is not a root of $p$.

If $p$ has $s$ distinct roots and $N(p) = \deg p$ roots with multiplicity, then
$N(g) \ge (N(p) - s) + (s - 1) = \deg p - 1 \ge \deg g - 1$. Lemma A finishes the proof. $\square$

With $\beta = 0$ and $\beta = 1$, the maps $p \mapsto p'$, $p \mapsto \theta p = xp'$, $p \mapsto xp$
and $p \mapsto p + p'$ preserve real-rootedness. By induction, every $H_n$ is real-rooted.

**Lemma C.** If $s$ and $q$ are real-rooted, then $s(D)\,q$ is real-rooted.

*Proof.* $s = c\prod_i (x - \gamma_i)$ with real $\gamma_i$, so
$s(D) = c\prod_i (D - \gamma_i)$, and each factor is the map of Lemma B with $\beta = -\gamma_i$. $\square$

**Lemma D.** Let $E_1 : x^m \mapsto x^m/m!$. If $p$ is real-rooted, so is $E_1 p$.

*Proof.* Let $N = \deg p$ and let $\tilde p(x) = x^N p(1/x)$ be the reversal of $p$. Then
$\tilde p = c\prod_i (1 - a_i x)$ over the roots $a_i$ of $p$, so $\tilde p$ is real-rooted. Since
$D^j x^N = \frac{N!}{(N-j)!}x^{N-j}$ and $\tilde p$ has coefficient $p_{N-j}$ at $x^j$,

$$\tilde p(D)\,x^N = \sum_k p_k \frac{N!}{k!} x^k = N!\,E_1 p.$$

Lemma C applies. $\square$

Since $E = E_1^{e}$, Lemma D shows that $R_n = E H_n$ is real-rooted. As $R_n = x^n P_n$ and
$x^n \ne 0$, $P_n$ is real-rooted.

## Step 4: signs of the roots

$P_n$ has nonnegative coefficients and $L(n,n) = 1$, so $P_n \ne 0$ and $P_n(x) > 0$ for $x > 0$.
Every root is therefore $\le 0$. Since $P_n$ factors over $\mathbb{R}$ into linear factors
$x - a$ with $a \le 0$, every complex root $z$ equals some such $a$, so $\mathrm{Im}\, z = 0$ and
$\mathrm{Re}\, z \le 0$. $\blacksquare$

## Conjecture 9 (corollary, not new)

Write $P_n = x^r Q$ with $Q(0) = L(n,r) > 0$. The coefficients $L(n,k)$, $r \le k \le n$, are
positive and $Q$ is real-rooted, so Newton's inequalities give

$$L(n,k)^2 \ge L(n,k-1)\,L(n,k+1)\left(1+\tfrac{1}{k-r}\right)\left(1+\tfrac{1}{n-k}\right)
> L(n,k-1)\,L(n,k+1)$$

for $r < k < n$. At $k = r$ and $k = n$ one side of the product is $0$. This is the strict
log-concavity of Conjecture 9, which was proved earlier by a different method in
arXiv:2508.12467 (EJC 33(3) P3.43, Corollary 3.7). The Lean file formalizes Conjecture 10 only.

## Remarks

- For $\ell = 1$, $E$ is the identity and $H_n = R_n$, which recovers the real-rootedness of the
  $r$-Lah polynomials.
- Lemma D is a special case of Laguerre's theorem that $(1/k!)_k$ is a multiplier sequence.
