# Proof of Zhang's Conjecture 3.1

## Setting

For a permutation $\sigma = \sigma_1 \cdots \sigma_n$ of $[n]$, $\mathrm{des}(\sigma)$ is the number of $i$ with $\sigma_i > \sigma_{i+1}$. The Eulerian polynomial is $A_n(y) = \sum_{\sigma \in S_n} y^{\mathrm{des}(\sigma)}$, with $A_0(y) = 1$. Zhang (*Contrib. Discrete Math.* 21(1) (2026), 49–59) defines $E_n^A(y)$ by

$$\sum_{n \ge 0} E_n^A(y) \frac{x^n}{n!} = \exp\Big(\sum_{n \ge 1} A_n(y) \frac{x^n}{n!}\Big), \qquad E_n^A(y) = \sum_k E_n^{A,k} y^k .$$

An occurrence of the dashed pattern $12\text{-}3$ in $\sigma$ is a pair $(i, j)$ with $i + 1 < j$ and $\sigma_i < \sigma_{i+1} < \sigma_j$. Let $u_1(n)$ be the number of $\sigma \in S_n$ with exactly one occurrence. $B_n$ is the $n$th Bell number.

**Conjecture 3.1 (Zhang).** For all $n \ge 0$, $E_n^{A,1} = u_1(n+1)$.

**Theorem.** For all $n \ge 0$,
$$E_n^{A,1} = u_1(n+1) = B_{n+2} - 2B_{n+1} - nB_n .$$

The first values ($n = 0, 1, \ldots, 6$) are $0, 0, 1, 7, 39, 211, 1168$.

Throughout, $\Phi(x) = \sum_n B_n x^n/n! = \exp(e^x - 1)$, so $\Phi' = e^x \Phi$, and
$$h(x) = \sum_{n \ge 0} (2^n - n - 1) \frac{x^n}{n!} = e^{2x} - e^x - x e^x, \qquad W = \Phi h .$$

## Step 1: the coefficients $A_{n,0}$ and $A_{n,1}$

$A_{n,0} = 1$: a permutation with no descent is increasing, so it is the identity.

$A_{n,1} = 2^n - n - 1$. For $T \subseteq [n]$ let $w(T)$ be the word listing $T$ increasingly followed by $[n] \setminus T$ increasingly. Then $\mathrm{des}(w(T)) \le 1$, with equality unless $T$ is an initial segment $\{1, \ldots, k\}$ ($0 \le k \le n$). Every $\sigma$ with exactly one descent, at position $i$, equals $w(T)$ for $T = \{\sigma_1, \ldots, \sigma_i\}$. This $T$ is unique: if $\sigma = uv = u'v'$ with $u, v, u', v'$ increasing and, say, $u' = ua$ with $a$ nonempty, then every letter of $u$ is below every letter of $a$, and every letter of $a$ is below every letter of $v'$, so $uv$ would be increasing. Hence $T \mapsto w(T)$ is a bijection from the $2^n - (n + 1)$ subsets that are not initial segments onto the permutations with one descent.

These formulas hold for all $n \ge 0$ (for $n \le 1$ both sides of the second are $0$).

## Step 2: $E_n^{A,1}$

Let $G = \sum_{n \ge 1} A_n(y) x^n/n!$ and $F = e^G$. Then $F' = G' F$, which in coefficients reads
$$E_{n+1}^A(y) = \sum_{k=0}^{n} \binom{n}{k} E_k^A(y) A_{n-k+1}(y), \qquad E_0^A = 1 .$$
Taking the coefficients of $y^0$ and $y^1$, with $A_m(0) = 1$ and $[y]A_m = 2^m - m - 1$:
$$E_{n+1}^{A,0} = \sum_k \binom{n}{k} E_k^{A,0}, \qquad E_{n+1}^{A,1} = \sum_k \binom{n}{k}\big(E_k^{A,1} + (2^{n-k+1} - (n-k+1) - 1) E_k^{A,0}\big).$$
The first recurrence is the Bell recurrence with the same initial value, so $E_n^{A,0} = B_n$. For $Y = \sum_n E_n^{A,1} x^n/n!$ the second recurrence says
$$Y' = e^x Y + \Phi h', \qquad Y(0) = 0 .$$
The series $W = \Phi h$ satisfies $W' = \Phi' h + \Phi h' = e^x W + \Phi h'$ and $W(0) = B_0 \cdot 0 = 0$.

**Uniqueness.** If $Y' = PY + Q$ and $Z' = PZ + Q$ with $Y(0) = Z(0)$, then $D = Y - Z$ satisfies $D' = PD$ and $D(0) = 0$. Comparing the coefficients of $x^m$, $(m + 1) [x^{m+1}] D$ is a combination of $[x^0]D, \ldots, [x^m]D$, so by induction every coefficient of $D$ is $0$.

Hence $Y = W$.

## Step 3: closed form of $W$

From $\Phi' = e^x \Phi$ we get $\Phi'' = e^x \Phi + e^{2x}\Phi$, so
$$W = e^{2x}\Phi - e^x\Phi - x e^x \Phi = (\Phi'' - \Phi') - \Phi' - x\Phi' = \Phi'' - 2\Phi' - x\Phi' .$$
The coefficient of $x^n/n!$ on the right is $B_{n+2} - 2B_{n+1} - nB_n$. This proves $E_n^{A,1} = B_{n+2} - 2B_{n+1} - nB_n$.

## Step 4: $u_1(n+1)$

Claesson and Mansour (*Adv. Appl. Math.* 29 (2002), Theorem 4; arXiv:math/0110036) prove
$$u_1(n+2) = 2u_1(n+1) + \sum_{k=0}^{n-1} \binom{n}{k}\big(u_1(k+1) + B_{k+1}\big) \qquad (n \ge -1), \qquad u_1(0) = 0 .$$
The case $n = -1$ gives $u_1(1) = 0$. Let $U = \sum_n u_1(n+1) x^n/n!$ and $c_k = u_1(k+1) + B_{k+1}$, so $\sum_k c_k x^k/k! = U + \Phi'$. Since $\sum_{k<n} \binom{n}{k} c_k = \sum_{k \le n}\binom{n}{k} c_k - c_n$, the recurrence becomes
$$U' = 2U + e^x(U + \Phi') - (U + \Phi') = (1 + e^x) U + (e^x - 1) e^x \Phi, \qquad U(0) = 0 .$$
Since $h' - h = e^{2x} - e^x$ (coefficientwise $(2^{n+1} - n - 2) - (2^n - n - 1) = 2^n - 1$),
$$W' = e^x W + \Phi h' = e^x W + \Phi h + \Phi(e^{2x} - e^x) = (1 + e^x) W + (e^x - 1)e^x\Phi ,$$
and $W(0) = 0$. By uniqueness, $U = W$, so $u_1(n+1) = B_{n+2} - 2B_{n+1} - nB_n$.

Steps 3 and 4 together give $E_n^{A,1} = u_1(n+1)$ for all $n \ge 0$. $\blacksquare$

**Corollary.** $u_1(n) = B_{n+1} - 2B_n - (n-1)B_{n-1}$ for $n \ge 1$, which Claesson and Mansour do not state (they give the recurrence and an ordinary generating function).

## What is formalized

The Lean file formalizes Steps 1–4, with $u_1$ defined by the Claesson–Mansour recurrence. The equality of that recurrence with the pattern count is Claesson–Mansour's Theorem 4. It is cited, checked in Lean for $n \le 5$, and checked in `verify.py` for $n \le 9$.
