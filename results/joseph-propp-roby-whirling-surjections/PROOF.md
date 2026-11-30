# Proof of Joseph–Propp–Roby Conjecture 2.11

## Statement

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between finite sets*, Discrete Math. Theor. Comput. Sci. 27:3 (2025), [arXiv:1711.02411](https://arxiv.org/abs/1711.02411).

For positive integers $m,n,k$ let $F=\mathrm{Sur}_m(n,k)$ be the set of functions $f:[n]\to[k]$ with $\#f^{-1}(j)\ge m$ for every $j$ (it is nonempty only if $n\ge mk$). Values are read in $\mathbb Z_k$.

- **Definition 2.3.** For $i\in[n]$, $w_i(f)$ is obtained by repeatedly adding $1$ (mod $k$) to $f(i)$ until the resulting function is in $F$.
- **Definition 2.6.** $w=w_n\circ\cdots\circ w_1$. For an ordering $\sigma$ of $[n]$ put $w_\sigma=w_{\sigma(n)}\circ\cdots\circ w_{\sigma(1)}$.
- **Definition 2.9.** $\eta_j(f)=\#f^{-1}(\{j\})$.

> **Conjecture 2.11.** Let $F=\mathrm{Sur}_m(n,k)$ for positive integers $m,n,k$. Then under the action of $w$ on $F$, $\eta_j$ is $n/k$-mesic for any $j\in[k]$.

The paper proves the case $m=1$ (Theorem 2.10).

**Theorem.** For all $m,n,k\ge1$ and every ordering $\sigma$, every $w_\sigma$-orbit $O\subseteq\mathrm{Sur}_m(n,k)$ satisfies
$$k\sum_{f\in O}\eta_j(f)=n\,|O|\qquad(j\in[k]).$$
Hence $\eta_j$ is $n/k$-mesic under $w_\sigma$, and $|O|$ is a multiple of $k/\gcd(n,k)$.

For $k=1$, $\eta_1\equiv n$, so assume $k\ge2$.

## Lemma 1 (one whirl)

Let $f\in F$, $p\in[n]$ and $x=f(p)$. If $\eta_x(f)=m$ then $w_p(f)=f$. Otherwise $w_p(f)$ is $f$ with $f(p)$ replaced by $x+1$.

*Proof.* Replacing $f(p)$ by $y\ne x$ lowers $\eta_x$ by one, raises $\eta_y$ by one, and leaves the other fibres unchanged. If $\eta_x(f)>m$, the first try $y=x+1$ already lies in $F$. If $\eta_x(f)=m$, each try $y=x+s$ with $1\le s<k$ has $\eta_x=m-1$, so the process passes through all of them and returns to $f$ after $k$ steps. $\square$

In particular $w_p$ maps $F$ to $F$. It is injective on $F$. Suppose $w_p(f)=w_p(g)=h$ with $f,g\in F$. Then $f$ and $g$ agree off $p$. If both whirls move, or neither moves, then $f=g$. Otherwise say $f=h$ is fixed and $g$ moves, so $f(p)=g(p)+1$. Then $\eta_{f(p)}(g)=\eta_{f(p)}(f)-1=m-1$, which contradicts $g\in F$. Hence each $w_\sigma$ is a bijection of the finite set $F$, and its orbits are cycles.

## Reading sequence

Fix $\sigma$ and an orbit $f_0,f_1=w_\sigma(f_0),\dots$ of length $L$. Put $T=nL$, $p_t=\sigma((t\bmod n)+1)$, $g_0=f_0$ and $g_{t+1}=w_{p_t}(g_t)$. Then $g_{rn}=f_r$ and $g$ is $T$-periodic. Let $a_t=g_t(p_t)$.

Position $p_t$ is whirled at times $t,t+n,t+2n,\dots$ and at no other time. So $g_{t+s}(p_{t+s})=g_t(p_{t+s})$ for $0\le s<n$. The window $W_t=(a_t,a_{t+1},\dots,a_{t+n-1})$ therefore lists the values of $g_t$ in the order $p_t,\dots,p_{t+n-1}$. Its letter counts are the fibre sizes of $g_t$. Also $a_{t+n}=g_{t+1}(p_t)$. Write $c_t(v)$ for the number of $v$'s in $W_t$. Lemma 1 gives:

> **(R)** $c_t(v)\ge m$ for all $t,v$; and $a_{t+n}=a_t$ if $c_t(a_t)=m$, while $a_{t+n}=a_t+1$ otherwise.

Call $t$ a *$v$-stop* if $a_t=a_{t+n}=v$. Put $S_v=\#\{t\in[0,T):t\text{ is a }v\text{-stop}\}$ and $O_v=\#\{t\in[0,T):a_t=v\}=\sum_{r<L}\eta_v(f_r)$.

## Step A (counting)

By (R), $a_{t+n}=v+1$ exactly when either $t$ is a $(v+1)$-stop, or $a_t=v$ and $t$ is not a $v$-stop. Since $t\mapsto t+n$ permutes $\mathbb Z_T$,
$$O_{v+1}=S_{v+1}+(O_v-S_v).$$

## Step B (potential)

Fix $i$ and write $a$ for the letter $i$ and $b$ for $i+1$; these differ since $k\ge2$. For a word $u$ over $[k]$, keep only its letters $a$ and $b$ and let
$$\mu(u)=\min_{u=u_1u_2}\bigl(\#a(u_1)+\#b(u_2)\bigr),\qquad \Psi(u)=\max(0,m-\mu(u)).$$
So $\mu(u)$ is the fewest $a$/$b$ letters to delete so that every remaining $b$ comes before every remaining $a$. Reading off the first letter gives the recursion used in Lean:
$\mu(\varepsilon)=0$, $\mu(av)=\min(\#b(v),1+\mu(v))$, and $\mu(cv)=\mu(v)$ for $c\ne a$. Clearly $\mu(v)\le\#a(v)$ and $\mu(v)\le\#b(v)$. Induction on $v$ gives:

- **(F1)** $\mu(vc)=\mu(v)$ for every letter $c\ne b$;
- **(F4)** $\mu(vb)=\min(\#a(v),1+\mu(v))$.

Going from $W_t=xv$ to $W_{t+1}=vy$ with $x=a_t$, $y=a_{t+n}$, rule (R) gives $\#a(xv)\ge m$ and $\#b(xv)\ge m$. There are five cases.

1. **$i$-stop** ($x=y=a$, $\#a(xv)=m$). Then $\mu(v)\le\#a(v)=m-1$ and $\#b(v)\ge m$, so $\mu(av)=1+\mu(v)$. By (F1), $\mu(va)=\mu(v)$. So $\Delta\Psi=+1$.
2. **$i$ moves** ($x=a$, $y=b$, $\#a(xv)>m$). Here $\#a(v)\ge m$ and $\#b(v)\ge m$. Both $\Psi(av)$ and $\Psi(vb)$ equal $\max(0,m-1-\mu(v))$. So $\Delta\Psi=0$.
3. **$(i+1)$-stop** ($x=y=b$, $\#b(xv)=m$). Then $\Psi(bv)=m-\mu(v)$ because $\mu(v)\le\#b(v)=m-1$. Also $\#a(v)\ge m$, so by (F4) $\Psi(vb)=m-1-\mu(v)$. So $\Delta\Psi=-1$.
4. **$i+1$ moves** ($x=b$, $y=i+2\ne b$). By (F1), $\mu(vy)=\mu(v)=\mu(bv)$. So $\Delta\Psi=0$. When $k=2$ this is the letter $y=a$.
5. **$x\notin\{a,b\}$.** Then $y\in\{x,x+1\}$ and $y\ne b$. By (F1), $\Delta\Psi=0$.

So $\Psi(W_{t+1})-\Psi(W_t)=[t\text{ is an }i\text{-stop}]-[t\text{ is an }(i+1)\text{-stop}]$. Summing over a period, the left side telescopes to $0$. So $S_i=S_{i+1}$.

## Conclusion

Steps A and B give $O_{i+1}=O_i$ for every $i$. Since $\sum_vO_v=T=nL$, we get $kO_j=nL$, that is, $k\sum_{r<L}\eta_j(f_r)=nL$. Nothing used $\sigma=\mathrm{id}$.

**Orbit sizes.** Let $g=\gcd(n,k)$. From $kO_j=nL$ we get $(k/g)\,O_j=(n/g)\,L$. Since $\gcd(k/g,n/g)=1$, it follows that $k/g$ divides $L$.

**Remarks.** Over any time interval, the numbers of $i$-stops and $(i+1)$-stops differ by at most $m$, because $0\le\Psi\le m$. For $m=1$, $\Psi(W_t)=1$ exactly when every $i$ in the window comes after every $i+1$. This gives a second proof of the paper's Theorem 2.10.

## Formalization

[`lean/Conjectures/JosephProppRobyWhirlingSurjections.lean`](../../lean/Conjectures/JosephProppRobyWhirlingSurjections.lean) formalizes the whole argument. Lemma 1 is `whirlAtPaper_eq`. Here `whirlAtPaper` is Definition 2.3 literally, with at most $k$ increments. Bijectivity is `whirl_bijective`. The five cases are `psi_one_step`. Steps B and A are `stoplight_balance` and `occurrence_balance`. The theorem is `joseph_propp_roby_conjecture_2_11_general` (any order, any period $L$), `joseph_propp_roby_conjecture_2_11_orbit` (orbit average $n/k$ in $\mathbb Q$) and `joseph_propp_roby_conjecture_2_11` (left-to-right order). The divisibility statement is `orbit_length_dvd`.
