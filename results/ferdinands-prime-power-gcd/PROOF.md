# Prime-power binomial coefficient gcd

Let $u,v$ be coprime positive integers, $N=p^k$ for a prime $p$ and $k\ge1$, and $M=N/p$. Write $D_n$ for the coefficient gcd of $(u+A)^n$ in $\mathbb Z[A]/(A^N-v)$. Write $t=v_p((-u)^N-v)$, with $v_p(0)=\infty$.

## Reduction to the prime $p$

If a prime $q$ divides $D_n$, the monic polynomial $(X-u)^N-v$ divides $X^n$ over $\mathbb F_q$. The monic divisors of $X^n$ are powers of $X$, so it equals $X^N$. Its coefficient of $X^{N-1}$ gives $q\mid Nu$. If $q\ne p$, this implies $q\mid u$, and the constant term then gives $q\mid v$, contradicting coprimality. For $q=p$, the constant term forces $t\ge1$. The gcd is positive, since the sum defining the constant coefficient includes $u^n>0$. Thus $D_n$ is a power of $p$, and $D_n=1$ for $t=0$.

When $t\ge1$, coprimality implies $u\in\mathbb Z_p^\times$. Put $Y=-A/u$, $X=1-Y$, and $\varepsilon=(-1)^Nv/u^N$. The coefficients in the $A$- and $Y$-bases differ by units, and $(u+A)^n=u^nX^n$. Consequently $v_p(D_n)$ is the largest $e$ for which $X^n\in p^e\mathcal A$, where

$$
\mathcal A=\mathbb Z_p[Y]/(Y^N-\varepsilon),\qquad v_p(1-\varepsilon)=t.
$$

The change between $X$ and $Y$ preserves this membership. All quotients by monic polynomials below use the corresponding free power basis.

## An Eisenstein factor and the gluing condition

Let a monic polynomial $h(X)$ of degree $L>0$ reduce to $X^L$ modulo $p$, with $h(0)$ divisible by $p$ exactly once. In the quotient, $X^L=pU$, where $U(0)\not\equiv0\pmod p$. If $n=bL+r$ with $0\le r<L$, then $X^n=p^bU^bX^r$. The reduction of $U^bX^r$ in the truncated polynomial ring has first nonzero term at degree $r$. In particular the exact content exponent is $b$. The same argument works over an unramified extension with uniformizer $p$.

For $t=1$, the polynomial in $X$ associated to $Y^N-\varepsilon$, made monic by a sign, has these properties. This gives $v_p(D_n)=\lfloor n/N\rfloor$.

For a factorization $fg$ over a base ring $R$ used below, write $B=R[X]/(f)$, $C=R[X]/(g)$, and $Q=R[X]/(f,g)$. The factors are monic, with degrees $M$ and $L\ge M$, and reduce to $X^M$ and $X^L$ modulo $p$. In each case $g\equiv p c_0\pmod f$, where $c_0$ is a scalar unit. Therefore $Q=B/pB\simeq (R/pR)[X]/(X^M)$.

The quotient by $fg$ embeds in $B\times C$. Indeed $f,g$ are coprime over the fraction field because their relation modulo $f$ is a nonzero scalar. Monic division then gives $(f)\cap(g)=(fg)$ over $R$. The image consists of the pairs with equal images in $Q$. If $b-c=f s+g z$ for polynomial representatives $b,c$, the polynomial $b-fs=c+gz$ represents the pair. Thus $X^n\in p^eR[X]/(fg)$ exactly when $X^n/p^e$ belongs to both factor quotients and the two reductions agree in $Q$. The quotient modules are free over $R$, so the divisions by $p^e$ uniquely specify the two elements.

## The generic case

Suppose $t\ge2$ for odd $p$, or $t\ge3$ for $p=2$. Take $w^p=\varepsilon$ with $w\equiv1\pmod p$ and, for $p=2$, $w\equiv1\pmod4$. To see that such a $w$ exists, start with $w=1$ at precision $p^2$ for odd $p$ and $2^3$ for $p=2$. A lift from precision $p^{j+1}$ to $p^{j+2}$ changes the current approximation $z$ to $z+p^jd$. In the binomial expansion its $p$-th power changes by $p^{j+1}z^{p-1}d$ modulo $p^{j+2}$. This holds for $j\ge1$ when $p$ is odd and $j\ge2$ when $p=2$. The coefficient $z^{p-1}$ is a unit, so one can choose the next digit $d$ and take the $p$-adic limit. This also covers $\varepsilon=1$.

Use the factors

$$
f=Y^M-w,\qquad g=\sum_{i=0}^{p-1}Y^{Mi}w^{p-1-i},\qquad L=N-M.
$$

Signs can be applied to make the factors monic in $X$. The residue polynomials are $X^M,X^L$, up to the same signs making them monic, by Frobenius. Modulo $f$, $g$ is $p w^{p-1}$ up to sign. The constant term of $g$ in $X$ is $\sum_{i=0}^{p-1}w^i$ up to sign and is congruent to $p$ up to sign modulo $p^2$. For odd $p$ this uses that $\sum_{i=0}^{p-1}i$ is divisible by $p$. For $p=2$ it uses $w\equiv1\pmod4$. Thus $g$ has the Eisenstein relation $X^L=pU$ above. In $B$, write $X^M=pV$. When $p=2$, $V(0)\equiv0\pmod2$ by $w\equiv1\pmod4$.

For $n<M$, the reduction of $X^n$ modulo $p$ is nonzero. For $n\ge M$, set $E=\lfloor(n-M)/L\rfloor$ and $m=n-LE,\ M\le m<M+L$. Since $L\ge M$, we have $M(E+1)\le n$. In $B$, $X^n/p^E$ is divisible by $p$, and in $C$, $X^n/p^E=U^E X^m$ maps to zero in $Q$. The gluing condition proves divisibility by $p^E$.

If $m<L$, the exponent $E+1$ is impossible in $C$. Otherwise set $r=m-L<M$. In $C$, $X^n/p^{E+1}=U^{E+1}X^r$ maps to a polynomial of order exactly $r$ in $Q$. In $B$, the corresponding expression is $V^{E+1}X^{n-M(E+1)}$. For $p>2$, its explicit power of $X$ is strictly greater than $r$, since $L>M$. For $p=2$, it is $r$, and the zero constant term of $V$ modulo $2$ gives order at least $r+1$. These two reductions disagree. The exponent is therefore $\max(0,\lfloor(n-M)/(N-M)\rfloor)$.

## The exceptional case

Suppose $p=2$ and $t=2$, so $\varepsilon\equiv5\pmod8$. Let $R=\mathbb Z_2[\omega]$ with $\omega^2+\omega+1=0$. It is free over $\mathbb Z_2$ with basis $1,\omega$, so extending scalars preserves the content exponent, and $R/2R=\mathbb F_4$. An element with nonzero residue is a unit, by lifting a residue inverse and summing a convergent geometric series. This also shows $R$ is a domain, since every nonzero element is a power of $2$ times a unit.

The identity $(1+2\omega)^2=-3$ and the square-root lifting above give $w=(1+2\omega)\lambda$, where $\lambda^2=\varepsilon/(-3)$ and $\lambda\equiv1\pmod4$. Hence $w^2=\varepsilon$ and $w\equiv1+2\omega\pmod4$. In $R[X]$, use $f=Y^M-w$ and $g=Y^M+w$, with signs to make both monic. Both satisfy the Eisenstein relation. Modulo $f$, $g$ equals $2w$ up to sign. Let $X^M=2U$ in $B$ and $X^M=2V$ in $C$.

For $M\ge2$, write $(1-X)^M=1+X^M+2S(X)$. The identity

$$
\binom{M}{j}=\frac{M}{j}\binom{M-1}{j-1}\qquad(0<j<M)
$$

gives $v_2(\binom Mj)=v_2(M)-v_2(j)$, because all coefficients of $(1+X)^{M-1}$ are odd. The latter follows in characteristic $2$ by dividing $1+X^M$ by $1+X$. Thus in $Q$, $S=X^{M/2}$. Put $z=X^{M/2}$ in $Q$. Then $z^2=0$. The relations in the two factors give $U=\omega+z$, $V=\omega^2+z$ in $Q$. If $M=1$, directly $X=1-w$ and $X=1+w$, giving the same residue formulas with $z=0$. In either case $V/U=\omega(1+z)$ in $Q$.

Write $n=aM+r$, $0\le r<M$. Each factor has exact content exponent $a$. If $a>0$, the exponent $a-1$ works in the product since both divided elements have zero reduction in $Q$. The exponent $a$ works exactly when $U^aX^r=V^aX^r$ in $Q$, or equivalently when

$$
X^r\bigl(\omega^a(1+(a\bmod2)z)-1\bigr)=0.
$$

Since $r<M$ and $\omega$ has order $3$, this requires $3\mid a$. Once that holds, the condition is that $a$ is even or that $X^rz=0$. For $M\ge2$, the latter is $r\ge M/2$. For $M=1$, it always holds, consistent with $r\ge\lfloor M/2\rfloor$. This includes $a=0$, where the exponent is zero. It gives

$$
e(n)=a-1+[a\equiv0\pmod6\;\text{or}\;(a\equiv3\pmod6\;\text{and}\;r\ge\lfloor M/2\rfloor)].
$$

Replacing $n$ by $n+3N=n+6M$ adds six to $a$ and leaves $r$ and the bracket unchanged. Thus $D_{n+3N}=2^6 D_n$ in this regime. For $M=1$, the bracket is simply $[3\mid n]$.
