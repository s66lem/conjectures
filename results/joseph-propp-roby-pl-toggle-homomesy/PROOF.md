# Proof of Joseph–Propp–Roby Conjecture 2.28

Source: M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between
finite sets*, DMTCS **27**:3 (2025), doi:10.46298/dmtcs.14126, arXiv:1711.02411v6, §2.7.

## Setting

For an integer $n\ge1$ and real $0\le r\le n/2$,
$P_r(n)=\{v\in[0,1]^n : r\le v_1+\dots+v_n\le n-r\}$ (Definition 2.24). For $v\in P_r(n)$ and a
coordinate $i$, let $E=\sum_{j\ne i}v_j$, $L=\max(0,r-E)$ and $R=\min(1,n-r-E)$. The toggle $t_i$
replaces $v_i$ by $L+R-v_i$ (Definition 2.25). For a permutation $\pi$ of $[n]$ let
$T_\pi=t_{\pi(n)}\circ\dots\circ t_{\pi(1)}$, and let $s(v)=v_1+\dots+v_n$.

**Conjecture 2.28.** Under $T_\pi$ on $P_r(n)$, $s$ is homomesic with average $n/2$: for every $v$,
$\frac1K\sum_{k<K}s(T_\pi^kv)\to n/2$ (Definition 2.27).

## Theorem

For every $n\ge1$, real $0\le r\le n/2$, permutation $\pi$, $v\in P_r(n)$ and $K\ge1$,
$$\Bigl|\sum_{k=1}^{K-1}\bigl(s(T_\pi^kv)-\tfrac n2\bigr)\Bigr|\le\frac{n-r}2,\qquad
\Bigl|\sum_{k=0}^{K-1}\bigl(s(T_\pi^kv)-\tfrac n2\bigr)\Bigr|\le\frac{n-r}2 .$$
Hence the Cesàro averages converge to $n/2$, and every periodic orbit has average exactly $n/2$.

## Toggles

$v_i\in[L,R]$ because $v\in P_r(n)$. The new value $L+R-v_i$ also lies in $[L,R]\subseteq[0,1]$,
and $E+[L,R]\subseteq[r,n-r]$, so $t_i$ preserves $P_r(n)$. Toggling $i$ leaves $E$, hence $L$
and $R$, unchanged, so $t_i$ is an involution.

## Unfolding

Put $a=r$, $b=n-r$, so $a+b=n$ and $a\le b$. Use 0-based indices and run the toggles one at a time:
the toggle at time $t$ acts on coordinate $\pi(t \bmod n)$. Let $y_t$ be that coordinate's value just
before time $t$. Then:

- $y_0,\dots,y_{n-1}$ are $v_{\pi(0)},\dots,v_{\pi(n-1)}$;
- just before time $t$ the current point has coordinates $y_t,\dots,y_{t+n-1}$, so every window
  $W_t=\sum_{t\le j<t+n}y_j$ equals the coordinate sum of a point of $P_r(n)$ and lies in $[a,b]$,
  and $0\le y_t\le1$;
- with $S_u=\sum_{u<j<u+n}y_j$ (the other $n-1$ coordinates at time $u$),
  $y_{u+n}+y_u=\max(0,a-S_u)+\min(1,b-S_u)$;
- $T_\pi^k(v)_{\pi(m)}=y_{nk+m}$ and $s(T_\pi^kv)=W_{nk}$.

Call a sequence with these three properties *valid*. Everything below uses only validity.

**Complement.** If $y$ is valid then so is $\bar y=1-y$. Windows of $\bar y$ equal $n-W_t\in[a,b]$.
With $\bar S_u=(n-1)-S_u$ and $a+b=n$ we get $\max(0,a-\bar S_u)=1-\min(1,b-S_u)$ and
$\min(1,b-\bar S_u)=1-\max(0,a-S_u)$, which gives the recurrence for $\bar y$.

## Hall inequality

**Lemma.** For a valid $y$ and $0\le s\le e$,
$$\sum_{j=s}^{e}(1-y_j)\le\sum_{j=s+1}^{e+n}y_j .$$

If $n=1$ then $S_u=0$ and the recurrence gives $y_{u+1}=1-y_u$, so both sides are equal. Assume
$n\ge2$; then $b\ge n/2\ge1$. Write $h(s,e)=\sum_{j=s}^e(1-y_j)$ and
$$F(s,e)=\sum_{j=s+1}^{e+n}y_j-h(s,e),\qquad H(s,e)=b+\sum_{s<j<e}y_j-h(s,e).$$
Put $L_u=\max(0,a-S_u)$ and $R_u=\min(1,b-S_u)$. Direct computation gives:

- (R1) $F(s,e+1)=F(s,e)+L_{e+1}+R_{e+1}-1$;
- (R2) $F(s,e)=H(s,e)+L_e+R_e+S_e-b$, so $F(s,e)=H(s,e)+L_e$ when $R_e=b-S_e$;
- (R3) if $e<s+n$ then $[s,e]$ lies in the window $[s,s+n)$, so $h(s,e)\le n-W_s\le b$ and
  $H(s,e)\ge0$;
- (R4) $H(s,d+n)=F(s,d)+S_d-a$ (uses $a+b=n$).

We prove $H(s,e)\ge0$ and then $F(s,e)\ge0$ by strong induction on $e$.

*$H(s,e)$.* If $e<s+n$, use (R3). Otherwise $e=d+n$ with $s\le d<e$. If $S_d\ge a$, then
$H\ge F(s,d)\ge0$ by (R4) and induction. If $S_d<a$, then $L_d=a-S_d$:

- $d=s$: $F(s,s)=S_s+L_s+R_s-1$, so $H=S_s+R_s-1$, which is $S_s\ge0$ if $R_s=1$ and $b-1\ge0$
  otherwise;
- $d>s$, $R_d=1$: (R1) gives $F(s,d)=F(s,d-1)+a-S_d$, so $H=F(s,d-1)\ge0$;
- $d>s$, $R_d<1$: (R2) gives $F(s,d)=H(s,d)+a-S_d$, so $H(s,e)=H(s,d)\ge0$.

*$F(s,e)$.* For $e=s$: $F=S_s+L_s+R_s-1$, which is $S_s+L_s\ge0$ if $R_s=1$ and $L_s+b-1\ge0$
otherwise. For $e>s$: if $R_e=1$, (R1) gives $F(s,e)=F(s,e-1)+L_e\ge0$; otherwise (R2) gives
$F(s,e)=H(s,e)+L_e\ge0$. ∎

## Uniform bound

Let $X=\sum_{j=s}^{e}y_j$ and $\ell=e-s+1$. Since
$\sum_{j=s+1}^{e+n}y_j=X-y_s+W_{e+1}\le X+b$, the lemma gives $\ell-X\le X+b$. The lemma for
$\bar y$ gives $X\le(\ell-X)-(1-y_s)+(n-W_{e+1})\le\ell-X+b$. Hence
$$\Bigl|\sum_{j=s}^{e}\bigl(y_j-\tfrac12\bigr)\Bigr|\le\frac b2\qquad(0\le s\le e).$$
Taking $[s,e]=[n,nK-1]$ and $[0,nK-1]$ gives the two bounds of the Theorem, because
$\sum_{k}(s(T_\pi^kv)-n/2)$ over a range of $k$ is the sum of $y_j-1/2$ over the corresponding blocks.

**Asymptotics.** $|\frac1K\sum_{k<K}s(T_\pi^kv)-\frac n2|\le\frac{n-r}{2K}\to0$.

**Periodic orbits.** If $T_\pi^Lv=v$ with $L>0$ and $D=\sum_{k<L}(s(T_\pi^kv)-n/2)$, then
$\sum_{k<mL}(\dots)=mD$ is bounded by $(n-r)/2$ for every $m$, so $D=0$.

The bound $(n-r)/2$ is attained for $r=0$, $v=0$.
