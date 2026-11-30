# Proof of Canfield–Helton–Hughes Conjecture 3.2, with sharp threshold

## Setting

For an integer $r \ge 1$ let $B_r(x) = e^x - \sum_{k=0}^{r-1} x^k/k!$. For $a \in \mathbb{R}$ write
$$c_n(a) = [x^n]\, e^{-ax} B_r(x).$$

**Conjecture 3.2** (Canfield–Helton–Hughes, *Contrib. Discrete Math.* 21(1) (2026) 227–244, arXiv:2409.01489). For each $r \ge 1$, all coefficients of the power series of $e^{-x/(r+1)} B_r(x)$ are nonnegative.

## Theorem

Let $r \ge 1$.

1. $c_n(a) \ge 0$ for all $n$ if and only if $a \le \frac{1}{r+1}$.
2. At $a = \frac{1}{r+1}$: $c_n = 0$ for $n < r$ and $c_{r+1} = 0$. For $r \ge 2$, $c_n > 0$ for every $n \ge r$ with $n \ne r+1$. For $r = 1$, $e^{-x/2}(e^x - 1) = 2\sinh(x/2)$, so $c_n = 0$ for even $n$ and $c_n > 0$ for odd $n$.

In particular Conjecture 3.2 holds, and $\frac{1}{r+1}$ is the largest exponent for which it holds.

## Proof

**Step 1 (coefficients).** Multiplying the series,
$$c_n(a) = \sum_{k=r}^{n} \frac{(-a)^{n-k}}{(n-k)!\,k!},$$
so $c_n = 0$ for $n < r$, $c_r = 1/r!$ and
$$c_{r+1}(a) = \frac{1}{(r+1)!} - \frac{a}{r!} = \frac{1 - a(r+1)}{(r+1)!}.$$

**Step 2 (integral form).** Write $n = r + m$ and $J_m(b) = \int_0^1 s^{r-1}(b - s)^m\,ds$. The Beta integral $\int_0^1 s^p (1-s)^q\,ds = p!\,q!/(p+q+1)!$ follows by induction on $q$ from $(1-s)^{q+1} = (1-s)^q - s(1-s)^q$. Expanding $(1 - a - s)^m = ((1-s) + (-a))^m$ binomially,
$$J_m(1-a) = \sum_{j=0}^{m} \binom{m}{j} (-a)^{m-j} \frac{(r-1)!\,j!}{(r+j)!} = (r-1)!\,m!\; c_{r+m}(a).$$

**Step 3 (even $m$).** The integrand $s^{r-1}(b-s)^m$ is nonnegative on $[0,1]$, so $c_{r+m}(a) \ge 0$. If $0 < b < 1$ it is positive on $(0,b)$ and on $(b,1)$, so $c_{r+m}(a) > 0$.

**Step 4 (odd $m$ at the critical point).** Let $t = \frac{1}{r+1}$, $\mu = 1 - t = \frac{r}{r+1}$, $m = 2k+1$ and $h(x) = x^m - t^{m-1}x = x\,(x^{2k} - t^{2k})$. Then $h(-x) = -h(x)$, and

- $h(x) \ge 0$ for $x \ge t$, with $h(x) > 0$ for $x > t$ when $k \ge 1$;
- $h(x) \le 0$ for $0 \le x \le t$.

By Step 1, $c_{r+1}(t) = 0$, so Step 2 gives $J_1(\mu) = \int_0^1 s^{r-1}(\mu - s)\,ds = 0$. Hence
$$J_m(\mu) = J_m(\mu) - t^{m-1} J_1(\mu) = \int_0^1 s^{r-1} h(\mu - s)\,ds.$$
Split $[0,1]$ at $1 - 2t = \frac{r-1}{r+1} \ge 0$ and at $\mu$, and substitute $s \mapsto 2\mu - s$ on $[\mu, 1]$, which maps it onto $[1-2t, \mu]$ because $2\mu - 1 = 1 - 2t$. Using $h(s - \mu) = -h(\mu - s)$,
$$J_m(\mu) = \int_0^{1-2t} s^{r-1} h(\mu - s)\,ds + \int_{1-2t}^{\mu} \bigl(s^{r-1} - (2\mu - s)^{r-1}\bigr)\, h(\mu - s)\,ds.$$
On $[0, 1-2t]$ we have $\mu - s \ge t$, so the first integrand is $\ge 0$. On $[1-2t, \mu]$ we have $0 \le s \le 2\mu - s$, so $s^{r-1} - (2\mu - s)^{r-1} \le 0$, and $0 \le \mu - s \le t$, so $h(\mu - s) \le 0$; the second integrand is $\ge 0$. Thus $J_m(\mu) \ge 0$.

If $r \ge 2$ and $k \ge 1$, the interval $(0, 1-2t)$ is nonempty and the first integrand is positive on it, so $J_m(\mu) > 0$. If $r = 1$, then $1 - 2t = 0$ and $s^{0} - (2\mu - s)^{0} = 0$, so $J_m(\mu) = 0$ for every odd $m$.

**Step 5 (odd $m$, $a < \frac{1}{r+1}$).** Odd powers are increasing, so $(1 - a - s)^m \ge (\mu - s)^m$ for $a \le t$, and $J_m(1 - a) \ge J_m(\mu) \ge 0$.

**Step 6 (sharpness).** If $a > \frac{1}{r+1}$, then $c_{r+1}(a) = \frac{1 - a(r+1)}{(r+1)!} < 0$.

Steps 1, 3, 4 and 5 give the "if" direction of part 1 and part 2; Step 6 gives the "only if" direction. $\blacksquare$

## Relation to known results

With $S \sim \mathrm{Beta}(r, 1)$ (density $r s^{r-1}$ on $[0,1]$, mean $\mu$), Step 2 says $r\,J_m(\mu) = \mathbb{E}[(\mu - S)^m]$. So Conjecture 3.2 is equivalent to the statement that the odd central moments of $\mathrm{Beta}(r, 1)$ are nonpositive. This also follows from M. Skorski, *Bernstein-type bounds for beta distribution*, Mod. Stoch. Theory Appl. (2023), arXiv:2101.02094, Corollary 3, which states that the odd central moments of $\mathrm{Beta}(\alpha, \beta)$ have the sign of $\beta - \alpha$. The proof above does not use that result. We did not find the reduction (Step 2) or the sharp threshold in the CDM paper, which states Conjecture 3.2 as open.
