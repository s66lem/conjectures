# Complete Proof: Exact Geodesic Riesz Energy Phase Transition on All Compact Projective Spaces

This document presents the complete, purely analytic proof of the main theorem, aligned directly with the Lean 4 formalization in `lean/Conjectures/ProjectiveGeodesicRieszPhaseTransition.lean` (namespace `ProjectiveGeodesicRieszPhaseTransition`).

## 1. Definitions and Setup

For real $\alpha > -1$, $\beta > -1$, and $n \in \mathbb{N}$, define the Jacobi polynomial $P_n^{(\alpha,\beta)}(t)$ by its explicit finite expansion
$$P_n^{(\alpha,\beta)}(t) = \sum_{k=0}^{n} (-1)^k \binom{n + \alpha}{n - k}\binom{n + \beta}{k} \left(\frac{1 - t}{2}\right)^k \left(\frac{1 + t}{2}\right)^{n - k},$$
where $\binom{x}{k} = \frac{1}{k!}\prod_{j=0}^{k-1}(x - j)$ is the generalized binomial coefficient. Note immediately the reflection symmetry $P_n^{(\alpha,\beta)}(-t) = (-1)^n P_n^{(\beta,\alpha)}(t)$ obtained by replacing $k$ with $n - k$.

For any radial kernel $f : (0, \pi/2) \to \mathbb{R}$, define its unnormalized degree-$n$ Jacobi–Fourier coefficient by
$$c_n(\alpha, \beta, f) = \int_{-1}^{1} f\!\left(\frac{\arccos t}{2}\right) P_n^{(\alpha,\beta)}(t)\,(1 - t)^{\alpha}(1 + t)^{\beta}\,dt.$$
The geodesic Riesz kernel is
$$K_s(\theta) = \begin{cases} \theta^{-s} & (s > 0), \\ -\log\theta & (s = 0), \\ -\theta^{-s} & (s < 0). \end{cases}$$

For a compact projective space $\mathbb{F}\mathrm{P}^d$ with $m = \dim_{\mathbb{R}}\mathbb{F} \in \{1, 2, 4, 8\}$, $d \ge 2$ ($d = 2$ for $\mathbb{O}$), and real dimension $D = md$, the zonal spherical functions are proportional to $P_n^{(\alpha,\beta)}(\cos(2\theta))$ with $\alpha = D/2 - 1 \ge 0$, $\beta = m/2 - 1 \ge -1/2$, $2\alpha + 2 = D$, and critical exponent
$$s_c = \alpha - \beta - 1 = \frac{D - m}{2} - 1.$$

---

## 2. Beta Integrals, Orthogonality, and Exact Power Coefficients

### Proposition 2.1 (Exact Power-Law Jacobi Coefficients and Orthogonality)
Let $\alpha > -1$, $\beta > -1$, and $n \in \mathbb{N}$.
1. For every real $\mu > -\alpha - 1$,
   $$\int_{-1}^{1} (1 - t)^{\mu} P_n^{(\alpha,\beta)}(t)\,(1 - t)^{\alpha}(1 + t)^{\beta}\,dt = 2^{\mu+\alpha+\beta+1} \frac{(-\mu)_n}{n!} \frac{\Gamma(\mu + \alpha + 1)\Gamma(n + \beta + 1)}{\Gamma(\mu + \alpha + \beta + n + 2)},$$
   where $(a)_n = \prod_{j=0}^{n-1}(a + j)$ is the rising factorial.
2. For every real $\mu > -\beta - 1$,
   $$\int_{-1}^{1} (1 + t)^{\mu} P_n^{(\alpha,\beta)}(t)\,(1 - t)^{\alpha}(1 + t)^{\beta}\,dt = (-1)^n 2^{\mu+\alpha+\beta+1} \frac{(-\mu)_n}{n!} \frac{\Gamma(\mu + \beta + 1)\Gamma(n + \alpha + 1)}{\Gamma(\mu + \alpha + \beta + n + 2)}.$$
3. *(Orthogonality)* For all $m \neq n$,
   $$\int_{-1}^{1} P_m^{(\alpha,\beta)}(t) P_n^{(\alpha,\beta)}(t)\,(1 - t)^{\alpha}(1 + t)^{\beta}\,dt = 0.$$

*Proof.*
(1) Substituting $t = 2x - 1$ gives the real Beta integral $\int_{-1}^{1} (1 - t)^u (1 + t)^v\,dt = 2^{u+v+1}\frac{\Gamma(u+1)\Gamma(v+1)}{\Gamma(u+v+2)}$ for $u, v > -1$. Expanding $P_n^{(\alpha,\beta)}(t)$ and integrating term-by-term, each $k$-th summand contains $\binom{n+\beta}{k}\Gamma(\beta + n - k + 1) = \Gamma(n + \beta + 1)/k!$ and $(-1)^k \Gamma(\mu + \alpha + k + 1)/k! = \binom{-\mu-\alpha-1}{k}\Gamma(\mu + \alpha + 1)$. Factoring out common terms leaves the Chu–Vandermonde sum
$$\sum_{k=0}^{n} \binom{n + \alpha}{n - k}\binom{-\mu - \alpha - 1}{k} = \binom{n - \mu - 1}{n} = \frac{(-\mu)_n}{n!}.$$
(2) Follows from (1) by changing variable $t \mapsto -t$ and applying $P_n^{(\alpha,\beta)}(-t) = (-1)^n P_n^{(\beta,\alpha)}(t)$.
(3) Setting $\mu = k \in \mathbb{N}$ with $k < n$ in (1) gives $(-\mu)_n = (-k)_n = 0$. Expanding any polynomial $P_m^{(\alpha,\beta)}(t)$ of degree $m < n$ as a linear combination of $(1 - t)^k$ ($0 \le k \le m$) yields orthogonality. $\square$

### Corollary 2.2 (Trigonometric Powers, Chordal Kernel, and $\cos\theta$)
Let $\theta = \frac{\arccos t}{2} \in (0, \pi/2)$ so $\sin^2\theta = (1 - t)/2$ and $\cos^2\theta = (1 + t)/2$. For $\alpha \ge 0$, $\beta > -1$, and $n \ge 1$:
1. $c_n(\cos^{2\ell}\theta) = c_n(\sin^{2\ell}\theta) = 0$ for $\ell < n$; for $\ell \ge n$,
   $$c_n(\cos^{2\ell}\theta) = 2^{\alpha+\beta+1} \frac{\ell!\,\Gamma(\alpha + n + 1)\Gamma(\beta + \ell + 1)}{n!(\ell - n)!\,\Gamma(\alpha + \beta + \ell + n + 2)} > 0,$$
   $$c_n(\sin^{2\ell}\theta) = (-1)^n 2^{\alpha+\beta+1} \frac{\ell!\,\Gamma(\alpha + \ell + 1)\Gamma(\beta + n + 1)}{n!(\ell - n)!\,\Gamma(\alpha + \beta + \ell + n + 2)} = (-1)^n |c_n(\sin^{2\ell}\theta)|.$$
2. Define $K_s^{\mathrm{ch}}(\theta) = \mathrm{sgn}(s)(\sin\theta)^{-s}$ ($s \neq 0$), $K_0^{\mathrm{ch}}(\theta) = -\log(\sin\theta)$, and $\chi_\ell(s) = |(s/2)_\ell|/\ell!$ ($s \neq 0$), $\chi_\ell(0) = 1/(2\ell)$. For every $s \in (-1, 2\alpha + 2)$,
   $$\sum_{\ell=1}^{\infty} \chi_\ell(s) c_n(\cos^{2\ell}\theta) = c_n(K_s^{\mathrm{ch}}) = \begin{cases} 2^{\alpha+\beta+1}\dfrac{\Gamma(\alpha + 1 - s/2)\Gamma(\beta + n + 1)\Gamma(n + s/2)}{n!\,|\Gamma(s/2)|\,\Gamma(\alpha + \beta + n + 2 - s/2)} & (s \neq 0), \\[8pt] 2^{\alpha+\beta}\dfrac{\Gamma(\alpha + 1)\Gamma(\beta + n + 1)\Gamma(n)}{n!\,\Gamma(\alpha + \beta + n + 2)} & (s = 0). \end{cases}$$
3. With $b_\ell = \frac{(1/2)_\ell}{\ell!(2\ell - 1)} = |\binom{1/2}{\ell}|$,
   $$\sum_{\ell=1}^{\infty} b_\ell |c_n(\sin^{2\ell}\theta)| = |c_n(\cos\theta)| = 2^{\alpha+\beta+1}\frac{\Gamma(\alpha + n + 1)\Gamma(\beta + 3/2)\Gamma(n - 1/2)}{2\sqrt{\pi}\,n!\,\Gamma(\alpha + \beta + n + 5/2)}.$$

*Proof.* Part (1) is Proposition 2.1 with $\mu = \ell$. For (2), $K_s^{\mathrm{ch}}(\theta) - c_0 = \sum_{\ell=1}^\infty \chi_\ell(s)\cos^{2\ell}\theta$ with nonnegative terms, and dominated convergence (using $c_n(c_0) = 0$) gives the sum identity; the closed form for $s \neq 0$ is Proposition 2.1(1) at $\mu = -s/2$, and $s = 0$ follows by letting $s \to 0^+$ on $((\sin\theta)^{-s} - 1)/s$ using dominated convergence (since $2y \le e^y$ for $y \ge 0$ implies $((\sin\theta)^{-s} - 1)/s \le (\sin\theta)^{-1}$ for $s \in (0, 1/2]$). Part (3) similarly follows from $1 - \cos\theta = \sum_{\ell=1}^\infty b_\ell \sin^{2\ell}\theta$ and Proposition 2.1(2) at $\mu = 1/2$. $\square$

---

## 3. Lemma 1: Master Trigonometric–Laplace Expansion

**Lemma 1.** For every $r > 0$ and every $\theta \in (0, \pi/2)$,
$$e^{-r\theta} = \frac{1 - e^{-\pi r/2}}{\sinh(\pi r/2)} + \sum_{\ell=1}^{\infty} \frac{r\,|\Gamma(\ell + ir/2)|^2}{2\pi (1/2)_\ell\,\ell!} \big(\cos^{2\ell}\theta - e^{-\pi r/2}\sin^{2\ell}\theta\big).$$

*Proof.* Set $a_\ell(r) = \frac{1}{(2\ell)!}\prod_{j=0}^{\ell-1}(4j^2 + r^2)$ (with $a_0(r) = 1$). By Euler's reflection formula $\Gamma(ir/2)\Gamma(1 - ir/2) = \pi / \sin(\pi i r/2) = \pi / (i\sinh(\pi r/2))$ and $\Gamma(1 - ir/2) = (-ir/2)\overline{\Gamma(ir/2)}$, we obtain $|\Gamma(ir/2)|^2 = \frac{2\pi}{r\sinh(\pi r/2)}$. Using $\Gamma(\ell + ir/2) = \Gamma(ir/2)\prod_{j=0}^{\ell-1}(j + ir/2)$ and $(2\ell)! = 4^\ell \ell! (1/2)_\ell$, we get
$$\frac{a_\ell(r)}{\sinh(\pi r/2)} = \frac{r\,|\Gamma(\ell + ir/2)|^2}{2\pi (1/2)_\ell\,\ell!}.$$
On $(-1, 1)$, the series $S(u) = \sum_{\ell=0}^\infty a_\ell(r) u^{2\ell}$ has radius of convergence at least $1$ (since $a_{\ell+1}/a_\ell = (4\ell^2 + r^2)/((2\ell+2)(2\ell+1)) \to 1$), so termwise differentiation gives $(1 - u^2)S''(u) - u S'(u) = r^2 S(u)$. Setting $h(\phi) = S(\sin\phi)$ on $(-\pi/2, \pi/2)$ yields $h''(\phi) = r^2 h(\phi)$ with $h(0) = 1$, $h'(0) = 0$. For $w(\phi) = h(\phi) - \cosh(r\phi)$, both $E(\phi) = e^{-r\phi}(w'(\phi) + r w(\phi))$ and $F(\phi) = e^{r\phi}(w'(\phi) - r w(\phi))$ have identically zero derivative and vanish at $0$, so $w \equiv 0$, i.e. $S(\sin\phi) = \cosh(r\phi)$. Substituting $\phi = \pi/2 - \theta$ and $\phi = \theta$ into
$$e^{-r\theta} = \frac{\cosh(r(\pi/2 - \theta)) - e^{-\pi r/2}\cosh(r\theta)}{\sinh(\pi r/2)}$$
gives the stated identity. $\square$

---

## 4. Gamma-Modulus Bounds, Lemma 2, Lemma 3, and Lemma 7(a, b)

From Euler's limit formula $\Gamma(z) = \lim_{N\to\infty} N^z N! / \prod_{j=0}^N (z + j)$, for every integer $\ell \ge 1$ and real $y > 0$:
$$\frac{|\Gamma(\ell + iy)|^2}{\Gamma(\ell)^2} = \lim_{N\to\infty} \prod_{j=0}^{N} \left(1 + \frac{y^2}{(\ell + j)^2}\right)^{-1}.$$
This yields three sharp inequalities immediately:
1. *(Uniform upper bound)* $|\Gamma(\ell + iy)|^2 \le \Gamma(\ell)^2$.
2. *(Gaussian lower bound)* Since $1 + u \le e^u$ and $\frac{1}{(\ell+j)^2} < \frac{1}{\ell+j-1/2} - \frac{1}{\ell+j+1/2}$, telescoping gives $\sum_{j=0}^N (\ell+j)^{-2} \le (\ell - 1/2)^{-1}$, hence
   $$|\Gamma(\ell + iy)|^2 \ge \Gamma(\ell)^2 e^{-y^2 / (\ell - 1/2)}.$$
3. *(Large-$y$ upper bound)* Since $x \mapsto \log(1 + y^2/x^2)$ is decreasing, $\sum_{j=0}^N \log(1 + y^2/(\ell+j)^2) \ge \int_\ell^{\ell+N+1} \log(1 + y^2/x^2)\,dx$. Using the exact antiderivative $x\log(1 + y^2/x^2) + 2y\arctan(x/y)$ and letting $N \to \infty$ gives
   $$|\Gamma(\ell + iy)|^2 \le \Gamma(\ell)^2 e^{-\ell\phi(y/\ell)}, \qquad \phi(u) := 2u\arctan u - \log(1 + u^2).$$
   For $u \in [0, 1]$, $\phi'(u) = 2\arctan u \ge u$ (as $\tan(u/2) \le u$, or by concavity $\arctan u \ge \frac{\pi}{4}u \ge \frac{1}{2}u$), so $\phi(u) \ge u^2/2$. For $u \ge 1$, $\phi'(u) \ge \pi/2$ and $\phi(1) = \pi/2 - \log 2$, so $\phi(u) \ge \frac{\pi}{2}u - \log 2$, giving $e^{-\ell\phi(y/\ell)} \le e^{\ell\log 2 - (\pi/2)y} \le e^{-y/2}$ (since $(\pi - 1)/2 > \log 2$).
4. *(Wendel's two-sided inequality)* From log-convexity $\Gamma((1-\theta)w + \theta(w+1)) \le \Gamma(w)^{1-\theta}\Gamma(w+1)^\theta$ for $w > 0$ and $\theta \in (0, 1)$, we obtain $\Gamma(w + \theta)/\Gamma(w) \le w^\theta$, and applying this at $(w+\theta, 1-\theta)$ yields $\Gamma(w + \theta)/\Gamma(w) \ge w / (w + \theta)^{1-\theta}$.

### Lemma 2 & Lemma 3 (Master Decomposition and Bounds on $A_\ell, B_\ell$)
For $s \in (-1, 2\alpha + 2)$ and $\ell \ge 1$, define $\gamma(s) = |\Gamma(s)|$ ($s \neq 0$), $\gamma(0) = 1$, and
$$A_\ell(s) = \frac{1}{2\pi (1/2)_\ell\,\ell!\,\gamma(s)} \int_0^\infty r^s |\Gamma(\ell + ir/2)|^2\,dr, \qquad B_\ell(s) = \frac{1}{2\pi (1/2)_\ell\,\ell!\,\gamma(s)} \int_0^\infty r^s e^{-\pi r/2} |\Gamma(\ell + ir/2)|^2\,dr.$$
Set $\kappa(s) = |s|(\pi/2)^{-s-1}$ ($s \neq 0$), $\kappa(0) = 2/\pi$,
$$g_\ell(s) = \frac{\Gamma(\ell)^2 (\ell - 1/2)^{(s+1)/2}}{\Gamma(\ell + 1/2)\Gamma(\ell + s/2)}, \qquad h_\ell(s) = 2\left(\frac{2}{\pi}\right)^s \frac{((s+1)/2)_\ell}{(1/2)_\ell} \left(\frac{4}{\pi^2}\right)^\ell \quad (s > 0).$$
Then for every $\ell \ge 1$:
1. $A_\ell(s) \ge g_\ell(s)\chi_\ell(s)$ (integrating the Gaussian lower bound against $r^s$ and applying Legendre's duplication formula).
2. For $s > 0$, $A_\ell(s) \ge h_\ell(s)\chi_\ell(s)$ (using $|\Gamma(\ell + iy)|^2 = \frac{\pi}{y\sinh(\pi y)}\prod_{j=0}^{\ell-1}(j^2 + y^2) \ge 2\pi y^{2\ell-1} e^{-\pi y}$ and $\Gamma(s + 2\ell)/\Gamma(s) = 4^\ell (s/2)_\ell ((s+1)/2)_\ell$).
3. $B_\ell(s) \le \kappa(s) b_\ell$ (using $|\Gamma(\ell+ir/2)|^2 \le \Gamma(\ell)^2$ and log-convexity $\Gamma(\ell)^2 \le \Gamma(\ell - 1/2)\Gamma(\ell + 1/2) = \Gamma(\ell + 1/2)^2 / (\ell - 1/2)$).
4. *(Lemma 7(a))* For all $\ell \ge \max(2, 2(s+1)(s+2)/\pi^2 + 1)$, $B_\ell(s) \ge \frac{1}{4}\kappa(s) b_\ell$ (using $e^{-u} \ge 1 - u$ in the Gaussian lower bound and log-convexity $\Gamma(\ell + 1/2)^2 \le \Gamma(\ell)\Gamma(\ell + 1) = \ell\Gamma(\ell)^2$).
5. *(Lemma 7(b))* There exists $K(s) > 0$ such that $A_\ell(s) \le K(s)\chi_\ell(s)$ for all $\ell \ge 1$. Indeed, splitting the $r$-integral at $r = 2\ell$ using the $\phi$-bound yields $\int_0^\infty r^s |\Gamma(\ell+ir/2)|^2\,dr \le C_0(s)\Gamma(\ell)^2 \ell^{(s+1)/2}$, and Wendel's inequality implies $\frac{\Gamma(\ell)^2 \ell^{(s+1)/2}}{\Gamma(\ell+1/2)\Gamma(\ell+s/2)} \le 2\sqrt{2}$ uniformly for all $\ell \ge 1$ and $s > -1$.
6. *(Master Decomposition & Unconditional Odd Positivity)* Using the Laplace identities $K_s(\theta) = \frac{1}{\Gamma(s)}\int_0^\infty r^{s-1} e^{-r\theta}\,dr$ ($s > 0$), $K_0(\theta) = \int_0^\infty \frac{e^{-r\theta} - e^{-r}}{r}\,dr$ ($s = 0$, proved via Tonelli on $\int_\theta^1 e^{-ry}\,dy$), and $K_s(\theta) = \frac{1}{|\Gamma(s)|}\int_0^\infty r^{s-1}(e^{-r\theta} - 1)\,dr$ ($s \in (-1, 0)$, proved via Tonelli on $\int_0^\theta r e^{-ry}\,dy$), Fubini's theorem and orthogonality of $P_n^{(\alpha,\beta)}$ to constants yield
   $$c_n(K_s) = \frac{1}{\gamma(s)}\int_0^\infty r^{s-1} c_n(e^{-r\theta})\,dr = \sum_{\ell=n}^{\infty} A_\ell(s) c_n(\cos^{2\ell}\theta) - (-1)^n \sum_{\ell=n}^{\infty} B_\ell(s) |c_n(\sin^{2\ell}\theta)|,$$
   where termwise integration in $t$ is justified by dominated convergence (from $|\Gamma(\ell+ir/2)|^2/(2\pi(1/2)_\ell\ell!) \le b_\ell$ with $\sum_{\ell=1}^\infty b_\ell = 1$), and Tonelli's theorem justifies interchanging $\int_0^\infty dr$ and $\sum_{\ell=n}^\infty$ since both series are bounded above by $K(s)c_n(K_s^{\mathrm{ch}}) < \infty$ and $\kappa(s)|c_n(\cos\theta)| < \infty$. In particular, for odd $n \ge 1$, $-(-1)^n = +1$, so $c_n(K_s) > 0$. $\square$

---

## 5. Lemma 4: Monotonicity of $g_\ell(s)$ and the Master Ratio $R(\alpha, \beta, n, s)$

Define $R(\alpha, \beta, n, s) = \frac{c_n(K_s^{\mathrm{ch}})}{\kappa(s)|c_n(\cos\theta)|}$ and $R_0(\alpha, \beta, n, s) = (2/\pi)^s R(\alpha, \beta, n, s)$.

**Lemma 4.**
1. For every $s \ge -1/2$, $\ell \mapsto g_\ell(s)$ is strictly increasing on $\ell \ge 1$.
2. For all $\alpha \ge 0$, $\beta \ge -1/2$, $s \in (-1, 2\alpha + 2)$, and $n \ge 1$,
   $$\frac{R(\alpha, \beta, n+1, s)}{R(\alpha, \beta, n, s)} = \frac{(n + \beta + 1)(n + s/2)(n + \alpha + \beta + 5/2)}{(n + \alpha + \beta + 2 - s/2)(n + \alpha + 1)(n - 1/2)}.$$
   In particular, for every $s \in [s_c, 2\alpha + 2)$, $n \mapsto R(\alpha, \beta, n, s)$ is strictly increasing on $n \ge 1$.

*Proof.*
(1) Set $u = 1/(2\ell) \in (0, 1/2]$. Then $\log(g_{\ell+1}(s)/g_\ell(s)) = \frac{s+1}{2}\log\frac{1+u}{1-u} - \log(1+u) - \log(1+su)$. For $s > 0$, $\log\frac{1+u}{1-u} > 2u$ and $\log(1+x) < x$ give positivity directly. For $s = 0$, it equals $-\frac{1}{2}\log(1-u^2) > 0$. For $s = -\lambda$ with $\lambda \in (0, 1/2]$, $\log\frac{1+u}{1-u} > 2(u + u^3/3)$, $-\log(1+u) \ge -u + u^2/2 - u^3/3$, and $-\log(1 - \lambda u) > \lambda u + \lambda^2 u^2/2 + \lambda^3 u^3/3$ give $> u^2(\frac{1+\lambda^2}{2} - \frac{\lambda(1-\lambda^2)}{3}u) > 0$.
(2) Immediate from Corollary 2.2. Writing $s = s_c + \delta$ ($\delta \ge 0$), the numerator minus denominator equals
$$\Delta(n, s) = \frac{(2\beta + 3)(s_c + 1)(2\beta + s_c + 4)}{4} + \delta\left(n^2 + (\alpha + \beta + 2)n + \frac{\alpha(2\beta + 1) + (2\beta + 1)(\beta + 3) + 1}{4}\right) > 0. \qquad \square$$

---

## 6. Lemmas 5 and 6 and Completion of Sufficiency

### Lemma 5 (Universal Lower Bound for $s \ge 1/2$)
For every real $s \ge 1/2$ and every integer $\ell \ge 2$,
$$\left(\frac{\pi}{2}\right)^s \max\big(g_\ell(s), h_\ell(s)\big) > \frac{1}{2}\sqrt{s + 2}.$$

*Proof.* First observe that $z \mapsto \log\Gamma(z) - (z\log z - z)$ is convex on $(0, \infty)$: by Bohr–Mollerup's limit formula, it is the pointwise limit as $N \to \infty$ of the smooth functions
$$g_N(z) = z\log N + \log N! - \sum_{k=0}^{N}\log(z + k) - (z\log z - z) + (z + N + 1)\log\!\left(1 + \frac{z}{N + 1}\right) - z,$$
whose second derivative is $g_N''(z) = \sum_{k=0}^{N}\big((z+k)^{-2} - ((z+k)(z+k+1))^{-1}\big) > 0$, while $0 \le (z+N+1)\log(1 + \frac{z}{N+1}) - z \le z^2/(N+1) \to 0$. Consequently, for any $K \ge 2$, writing
$$-\log\!\left(\left(\frac{\pi}{2}\right)^s \frac{g_K(s)}{\sqrt{s+2}}\right) = \big[\log\Gamma(K + s/2) - ((K+s/2)\log(K+s/2) - (K+s/2))\big] + \big[(K+s/2)\log(K+s/2) - (K+s/2) + \tfrac{1}{2}\log(s+2)\big] + \text{affine}(s),$$
the second derivative of the elementary bracket is $\frac{1}{4(K+s/2)} - \frac{1}{2(s+2)^2}$, which is strictly positive on $[1/2, 4]$ when $K = 2$ and on $[2K-2, 2K]$ for all $K \ge 2$. Hence $f_K(s) = \log((\pi/2)^s g_K(s)/\sqrt{s+2})$ is concave on those intervals and attains its minimum at an endpoint.

- **Case 5a ($s \in [1/2, 4]$, $\ell \ge 2$):** By Lemma 4(1), $g_\ell(s) \ge g_2(s)$. At $s = 1/2$, Wendel's upper bound $\Gamma(9/4) = \frac{5}{4}\Gamma(5/4) \le \frac{5}{4}$ gives $(\pi/2)^{1/2}g_2(1/2)/\sqrt{5/2} \ge \frac{16(3/2)^{3/4}}{15\sqrt{5}} > 1/2$ (as $221184/1265625 > 1/16$). At $s = 4$, $(\pi/2)^4 g_2(4)/\sqrt{6} = \pi^{7/2}/64 > 3^{7/2}/64 > 1/2$.
- **Case 5b ($s > 4$, $\ell \ge K := \lceil s/2 \rceil \ge 3$):** Here $s \in [2K - 2, 2K]$ and $g_\ell(s) \ge g_K(s)$. With $v_K = (\pi/2)^{2K} g_K(2K)$ and $w_K = (\pi/2)^{2K-2} g_K(2K-2) = \frac{8}{\pi^2} v_K$, concavity gives $(\pi/2)^s g_K(s)/\sqrt{s+2} \ge \frac{8}{\pi^2} v_K/\sqrt{2K+2}$. Since $(1 + \frac{1}{K-1/2})^{K+1/2} > e$, the ratio $(v_{K+1}/\sqrt{2K+4})/(v_K/\sqrt{2K+2})$ exceeds $\frac{\pi^2 e\sqrt{3}}{40} > 1$, so $\frac{8}{\pi^2} v_K/\sqrt{2K+2} \ge \frac{8}{\pi^2} v_2/\sqrt{6} = \pi^{3/2}/8 > 1/2$.
- **Case 5c ($s > 4$, $2 \le \ell \le M := \lceil s/2 \rceil - 1$):** Here $M \ge 2$ and $2M < s \le 2M + 2$. Set $\tilde{h}_\ell(s) = (\pi/2)^s h_\ell(s)$. Its consecutive ratio $\frac{\ell + (s+1)/2}{\ell + 1/2}\frac{4}{\pi^2}$ decreases in $\ell$, so the minimum on $2 \le \ell \le M$ is at $\ell = 2$ or $\ell = M$. At $\ell = 2$, $\tilde{h}_2(s)/\sqrt{s+2} = \frac{32}{3\pi^4}\frac{(s+1)(s+3)}{\sqrt{s+2}} \ge \frac{1120}{3\pi^4\sqrt{6}} > 1/2$. At $\ell = M$, $\tilde{h}_M(s)/\sqrt{s+2} > u_M/\sqrt{2M+4}$ with $u_M = 2\frac{(M+1/2)_M}{(1/2)_M}(4/\pi^2)^M$; the step ratio exceeds $\frac{396}{25\pi^2}\sqrt{4/5} > 1$, so $u_M/\sqrt{2M+4} \ge u_2/\sqrt{8} = \frac{1120}{3\pi^4\sqrt{8}} > 1/2$. $\square$

### Lemma 6 (Universal Gamma Lower Bound for $s_c \ge 1/2$)
For every real pair $(\alpha, \beta)$ with $\beta \ge -1/2$ and $s_c = \alpha - \beta - 1 \ge 1/2$, and every $s \in [s_c, 2\alpha + 2)$:
1. $s \mapsto R_0(\alpha, \beta, 2, s)$ is increasing on $[s_c, 2\alpha + 2)$.
2. $R_0(\alpha, \beta, 2, s_c)\sqrt{s_c + 2} > \frac{85\pi}{96} > 2$.

*Proof.*
(1) At $n = 2$,
$$R_0(\alpha, \beta, 2, s) = \frac{\pi(s + 2)}{2} \frac{\Gamma(\beta + 3)}{\Gamma(\beta + 3/2)} \frac{\Gamma(\alpha + \beta + 9/2)}{\Gamma(\alpha + 3)} \frac{\Gamma(\alpha + 1 - s/2)}{\Gamma(\alpha + \beta + 4 - s/2)}.$$
Log-convexity of $\Gamma$ implies that $w \mapsto \Gamma(w + \beta + 3)/\Gamma(w)$ is increasing on $w > 0$, so $s \mapsto \Gamma(\alpha + 1 - s/2)/\Gamma(\alpha + \beta + 4 - s/2)$ is increasing on $s < 2\alpha + 2$.

(2) Substitute $x = s_c + 2 \ge 5/2$ and $y = \beta + 3/2 \ge 1$, and set
$$F(x, y) = R_0(\alpha, \beta, 2, s_c)\sqrt{s_c + 2} = \frac{\pi}{2} x^{3/2} \frac{\Gamma(y + 3/2)}{\Gamma(y)} \frac{\Gamma(x + 2y + 1/2)}{\Gamma(x + y + 1/2)} \frac{\Gamma(x/2 + y - 1/2)}{\Gamma(x/2 + 2y + 1)}.$$
For each $N \in \mathbb{N}$, define the finite Bohr–Mollerup approximant
$$H_N(x) = \frac{3}{2}\log x + \sum_{k=0}^{2N+1}\big(\log(x+y+\tfrac{1}{2}+k) - \log(x+2y+\tfrac{1}{2}+k)\big) + \sum_{k=0}^{N}\big(\log(\tfrac{x}{2}+2y+1+k) - \log(\tfrac{x}{2}+y-\tfrac{1}{2}+k)\big).$$
By Bohr–Mollerup, $H_N(x_2) - H_N(x_1) \to \log F(x_2, y) - \log F(x_1, y)$ as $N \to \infty$ (the $\log(2N+1)$ and $\log N$ terms cancel identically). Using $1/A = \int_0^\infty e^{-At}\,dt$, setting $q = e^{-t} \in (0, 1)$ and $u = q^y \in (0, q]$, and summing the finite geometric series gives
$$H_N'(x) \ge \int_0^\infty e^{-xt}\frac{1 - q^{2N+2}}{1 - q^2}\left[\left(\frac{3}{2}(1 - q^2) - \frac{u^2}{q}(1 - q^3)\right) + \big((u\sqrt{q} - u^2 q^2) + (uq^{3/2} - u^3 q^2)\big)(1 - u)\right]dt > 0,$$
since $0 < u \le q < 1$ implies $u^2 q^2 < u\sqrt{q}$, $u^3 q^2 < uq^{3/2}$, and $\frac{3}{2}(1-q^2) - q(1-q^3) = \frac{1}{2}(1-q)^2(2q^2+4q+3) > 0$. Thus $H_N(x) \ge H_N(5/2)$ for every $N$, and passing to $N \to \infty$ gives $F(x, y) \ge F(5/2, y)$.

At $x = 5/2$, Wendel's two-sided inequality yields
$$F(5/2, y) \ge \mathrm{LB}(y) := \frac{\pi}{2}\left(\frac{5}{2}\right)^{3/2}\frac{y(2y + 9/4)}{(y + 2)(y + 3/2)^{1/2}(2y + 3)^{1/4}(y + 3/4)^{1/4}}.$$
Direct differentiation gives
$$\frac{d}{dy}\log\mathrm{LB}(y) = \frac{3}{4}\!\left(\frac{1}{y} - \frac{1}{y + 2}\right) + \frac{1}{4}\!\left(\frac{1}{y} - \frac{1}{y + 3/4}\right) + \frac{3}{4}\!\left(\frac{1}{y + 9/8} - \frac{1}{y + 3/2}\right) + \frac{1}{4}\!\left(\frac{1}{y + 9/8} - \frac{1}{y + 2}\right) > 0,$$
so for all $y \ge 1$, $F(x, y) \ge \mathrm{LB}(1) = \frac{85\pi}{48(35/4)^{1/4}} > \frac{85\pi}{96} > 2$. $\square$

### Completion of Sufficiency
Let $n \ge 2$ be even and $s \in [s_c, 2\alpha + 2)$.
- If $\beta \ge -1/2$ and $s_c \ge 1/2$, Lemmas 2, 3, 4(2), 5, and 6 give, for every $\ell \ge n \ge 2$,
  $$A_\ell(s) \ge \max(g_\ell(s), h_\ell(s))\chi_\ell(s) > \left(\frac{2}{\pi}\right)^s \frac{\sqrt{s + 2}}{2}\chi_\ell(s),$$
  so $\sum_{\ell=n}^\infty A_\ell(s) c_n(\cos^{2\ell}\theta) > \frac{\sqrt{s+2}}{2} R_0(\alpha,\beta,n,s)\kappa(s)|c_n(\cos\theta)| \ge \frac{1}{2} F(s_c + 2, \beta + 3/2)\kappa(s)|c_n(\cos\theta)| > \kappa(s)|c_n(\cos\theta)| \ge \sum_{\ell=n}^\infty B_\ell(s)|c_n(\sin^{2\ell}\theta)|$, hence $c_n(K_s) > 0$.
- If $(\alpha, \beta) \in \{(0, -1/2), (1/2, -1/2), (1, 0)\}$ (corresponding to $\mathbb{R}\mathrm{P}^2, \mathbb{R}\mathrm{P}^3, \mathbb{C}\mathrm{P}^2$), then $s \in [s_c, 2\alpha + 2) \subset [-1/2, 4)$. By Lemma 4, $g_\ell(s) \ge g_2(s)$ and $R(\alpha,\beta,n,s) \ge R(\alpha,\beta,2,s)$. Using $|s||\Gamma(s/2)| = 2\Gamma(1 + s/2)$,
  $$g_2(s) R(\alpha, \beta, 2, s) = \frac{8}{3\sqrt{\pi}}\left(\frac{3}{2}\right)^{(s+1)/2}\left(\frac{\pi}{2}\right)^{s+1} \frac{\Gamma(\alpha + 1 - s/2)\Gamma(\beta + 3)\Gamma(\alpha + \beta + 9/2)}{\Gamma(1 + s/2)\Gamma(\alpha + \beta + 4 - s/2)\Gamma(\beta + 3/2)\Gamma(\alpha + 3)}.$$
  By log-convexity of $\Gamma$, for $0 < u_1 < u_2 \le 3$, the secant slope of $\log\Gamma$ on $[u_1, u_2]$ is at most $\log(\Gamma(4)/\Gamma(3)) = \log 3 < \log(3\pi^2/8)$ (since $\pi > 3$), so $s \mapsto g_2(s) R(\alpha,\beta,2,s)$ is strictly increasing on $[-1/2, 4)$. Evaluating at $s = s_c$ gives $\frac{7\sqrt{6}\,\pi^{3/2}}{48} > 1$ for $\mathbb{R}\mathrm{P}^3$, $\frac{35\sqrt{6\pi}}{64} > 1$ for $\mathbb{C}\mathrm{P}^2$, and $\ge \frac{27 \cdot 24^{1/4}\pi^{3/2}}{308} > 1$ for $\mathbb{R}\mathrm{P}^2$ (via Wendel $\Gamma(3/4) = \frac{4}{3}\Gamma(7/4) \le \frac{4}{3}$ and reflection $\Gamma(1/4)\Gamma(3/4) = \pi\sqrt{2}$). Thus $c_n(K_s) > 0$. $\square$

---

## 7. Lemma 7(c): Necessity for All $s \in (-1, s_c)$

Fix $\alpha \ge 0$, $\beta \ge -1/2$, and $s \in (-1, s_c)$, and set $\delta = s_c - s > 0$. By Lemma 2 and Lemma 7(a, b), for every even $n \ge n_0(s)$,
$$c_n(K_s) \le \kappa(s)|c_n(\cos\theta)|\left(K(s) R(\alpha, \beta, n, s) - \frac{1}{4}\right).$$
By Lemma 4(2), writing the denominator as $D(n) = (n + \alpha + \beta + 2 - s/2)(n + \alpha + 1)(n - 1/2) > 0$, the numerator minus denominator is $-\delta n^2 + O(n)$, while $D(n) = n^3 + O(n^2)$. Hence there exists $n_1 \ge n_0(s)$ such that for all $k \ge n_1$,
$$\frac{R(\alpha, \beta, k + 1, s)}{R(\alpha, \beta, k, s)} \le 1 - \frac{\delta}{2k} \le \exp\!\left(-\frac{\delta}{2k}\right).$$
Telescoping yields $R(\alpha, \beta, n, s) \le R(\alpha, \beta, n_1, s)\exp\big(-\frac{\delta}{2}\sum_{k=n_1}^{n-1}\frac{1}{k}\big) \to 0$ as $n \to \infty$ (since the harmonic series diverges). Therefore $K(s) R(\alpha, \beta, n, s) < 1/4$ and $c_n(K_s) < 0$ for all sufficiently large even $n$. $\square$
