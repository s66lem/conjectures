# Proof of Grinberg–Lafrenière Conjecture 15.8

**Theorem.** For every $n \ge 2$,
$$E(\tau) = \sum_{i=2}^n \frac{n}{i\,(H_n - H_{i-1})} \ \ge\ n\log n + n\log\log n .$$

Write $S(n) = E(\tau)/n$, $L = \log n$, and $x_i = H_n - H_{i-1} = \sum_{j=i}^n 1/j$ for $2 \le i \le n$,
so $x_i - x_{i+1} = 1/i$ for $i < n$ and $x_n = 1/n$. Put $a = x_2 = H_n - 1$, $u_i = 1/x_i$, $m = n - 1$.
It suffices to show $S(n) \ge L + \log L$.

## 1. An elementary inequality

**Lemma 1.** For $0 \le t < 1$: $-\log(1-t) \le t + \dfrac{t^2}{2(1-t)}$.

*Proof.* $-\log(1-t) = \sum_{k\ge0} t^{k+1}/(k+1)$. Compare termwise with $t/2 \cdot t^k + [k=0]\,t/2$
(the terms agree for $k=0$, and $1/(k+1) \le 1/2$ for $k \ge 1$). The comparison series sums to
$t/(2(1-t)) + t/2 = t + t^2/(2(1-t))$. ∎

With $t = (x-y)/x$ this gives, for $0 < y < x$,
$\log x - \log y \le \frac{x-y}{x} + \frac{(x-y)^2}{2xy}$. If moreover $x - y = 1/i$, then
$$\frac{1}{i x} \ \ge\ \log x - \log y - \tfrac12\Bigl(\frac{1}{y\,i} - \frac{1}{x\,i}\Bigr). \tag{1}$$

## 2. Telescoping with Abel summation

**Lemma 2.** For $2 \le k \le m$,
$$\sum_{i=2}^{k} \frac{1}{i x_i} \ \ge\ \log x_2 - \log x_{k+1}
 - \frac12\Bigl(\frac{u_{k+1}}{k} - \frac{u_2}{2} + \sum_{i=3}^{k} \frac{u_i}{i(i-1)}\Bigr).$$

*Proof.* Induction on $k$. The case $k = 2$ is (1) with $i = 2$. For the step $k \to k+1$, add (1) with
$i = k+1$ and use $\frac{u_{k+1}}{k} = \frac{u_{k+1}}{k+1} + \frac{u_{k+1}}{(k+1)k}$. ∎

Take $k = m$. Then $x_{m+1} = 1/n$, $u_{m+1}/m = 1 + 1/m$, and the term $i = n$ of $S(n)$ equals $1$. So, with
$T = \sum_{i=3}^{m} u_i/(i(i-1))$,
$$S(n) \ \ge\ 1 + \log a + L - \frac12\Bigl(1 + \frac1m - \frac{1}{2a} + T\Bigr). \tag{2}$$

## 3. Bound on $T$

Each $1/j$ with $j \le n$ is at least $1/n$, so $x_i \ge (n + 1 - i)/n$. Hence, for $3 \le i \le m$,
with $p = i - 1$, $q = n + 1 - i$ (so $p + q = n$),
$$\frac{u_i}{i(i-1)} \le \frac{n}{q\,i\,p} = \frac{1}{ip} + \frac{1}{n}\Bigl(\frac1p + \frac1q\Bigr) - \frac{1}{ipq}
 \le \frac{1}{i(i-1)} + \frac1n\cdot\frac{1}{i-1} + \frac1n\cdot\frac{1}{n+1-i}.$$
Using $\sum_{i=3}^m \frac{1}{i(i-1)} = \frac12 - \frac1m$ and
$\sum_{i=3}^m \frac{1}{n+1-i} = \sum_{i=3}^m \frac{1}{i-1} = H_m - 1 - \frac1m \le a$ (reflection $i \mapsto m+3-i$),
$$T \ \le\ \frac12 - \frac1m + \frac{2a}{n}. \tag{3}$$

## 4. Harmonic bounds

- $a = H_n - 1 \le \log n$ (Mathlib `harmonic_le_one_add_log`).
- $a \ge L - \tfrac12$, because $H_n - \log n > \gamma > \tfrac12$ (Mathlib
  `eulerMascheroniConstant_lt_eulerMascheroniSeq'`, `one_half_lt_eulerMascheroniConstant`).

## 5. The tail $n \ge 25$

Insert (3) into (2); the $1/m$ terms cancel:
$$S(n) - L - \log L \ \ge\ \log\frac aL + \frac14 + \frac{1}{4a} - \frac an
 \ \ge\ \frac54 - \frac La + \frac{1}{4a} - \delta, \qquad \delta = \frac an,$$
using $\log(a/L) \ge 1 - L/a$. Multiply by $a > 0$. With $a \ge L - \frac12$ and $\delta \le \frac{13}{100}$:
$$\Bigl(\frac54 - \delta\Bigr)a - L + \frac14 \ \ge\ \Bigl(\frac54-\delta\Bigr)\Bigl(L - \frac12\Bigr) - L + \frac14
 = \frac L4 - \frac38 - \delta\Bigl(L - \frac12\Bigr) \ \ge\ 0.12\,L - 0.31 \ \ge\ 0.05,$$
since $L \ge 3$. The two facts used are:
- $L \ge \log 25 > 3$, because $e^3 < 2.7182818286^3 < 25$ (Mathlib `exp_one_lt_d9`);
- $\delta \le L/n \le \log 25 / 25 \le 13/100$, because $\log x/x$ is decreasing on $[e,\infty)$
  (Mathlib `log_div_self_antitoneOn`) and $25 \le (1 + \frac{13/4}{256})^{256} \le e^{13/4}$.

## 6. The range $2 \le n \le 24$

$n = 2$: $S(2) = 1 > 2\log 2 - 1 \ge \log 2 + \log\log 2$, using $\log y \le y - 1$.

$3 \le n \le 24$: $S(n)$ is an explicit rational. For each $n$, rationals $q_1, q_2 \ge 0$ (table in
`verify.py` and the Lean file) satisfy
$n \le (1 + q_1/256)^{256}$, $q_1 \le (1 + q_2/256)^{256}$ and $q_1 + q_2 < S(n)$.
Since $(1 + q/256)^{256} \le e^q$ for $q \ge 0$, this gives $\log n \le q_1$ and
$\log\log n \le \log q_1 \le q_2$. The smallest margin $S(n) - q_1 - q_2$ is $0.239$ (at $n = 7$).

Hence $S(n) \ge \log n + \log\log n$ for all $n \ge 2$, and multiplying by $n$ proves the conjecture. ∎

## Remark

The argument also shows $E(\tau)/n - \log n - \log\log n \ge 0.05$ for $n \ge 25$. Numerically the difference
approaches $\gamma \approx 0.5772$ (it is $0.524$ at $n = 10^4$).
