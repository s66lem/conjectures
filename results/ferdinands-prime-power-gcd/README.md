# Prime-power binomial coefficient gcd

Let $u,v$ be coprime positive integers, $p$ a prime, $N=p^k$ with $k\ge1$,
and $n\ge0$. Reduce $(u+A)^n$ in the basis $1,A,\ldots,A^{N-1}$ of
$\mathbb Z[A]/(A^N-v)$, and let $D_n$ be the gcd of the resulting coefficients.
Put $M=N/p$, $t=v_p((-u)^N-v)$, and $v_p(0)=\infty$.

Then $D_n=p^{e(n)}$, with

| Condition | Exponent $e(n)$ |
| --- | --- |
| $t=0$ | $0$ |
| $t=1$ | $\lfloor n/N\rfloor$ |
| $t\ge2$ and $(p,t)\ne(2,2)$ | $\max(0,\lfloor(n-M)/(N-M)\rfloor)$ |
| $p=2$, $t=2$ | $a-1+[a\equiv0\pmod6\text{ or }(a\equiv3\pmod6\text{ and }r\ge\lfloor M/2\rfloor)]$, where $n=aM+r$ and $0\le r<M$ |

In the exceptional case $e(n+3N)=e(n)+6$. For $k=1$, its exponent reduces to $n-1+[3\mid n]$.

The problem is posed in Section 6 of J. Ferdinands and T. Ferdinands, *Greatest Common Divisors and Lucas’s Theorem*, Journal of Integer Sequences 28 (2025), Article 25.2.2. [Source](https://cs.uwaterloo.ca/journals/JIS/VOL28/Ferdinands/ferd5.html)

- [Proof](PROOF.md) and [paper](paper.pdf)
- [Exact integer verifier](verify.py), runnable with `python -O -W error verify.py`
- [Lean formalization](../../lean/Conjectures/FerdinandsPrimePowerGCD.lean), using finite-precision root lifting in $\mathbb Z$ and $\mathbb Z[\omega]$
