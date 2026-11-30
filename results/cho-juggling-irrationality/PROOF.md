# Proof

Source: Y. Cho, J. Kim, J. S. Kim, N. Lee, *Enumeration of multiplex juggling card sequences using generalized $q$-derivatives*, Enumer. Combin. Appl. **6:2** (2026) #S2R12, arXiv:2402.09903, Section 6.

> **Problem 6.1.** Determine whether $\sum_{b,k,\ell\ge0} J(b,k,\ell)x^by^kz^\ell$ is a rational function in $x, y, z$.
>
> **Problem 6.2.** For fixed $k$ and $\ell$, find a formula for $\sum_{b\ge0}J_0(b,k,\ell)x^b$.
>
> **Problem 6.3.** Determine whether $\sum_{b,k,\ell\ge0} J_0(b,k,\ell)x^by^kz^\ell$ is a rational function in $x, y, z$.

## Definitions

A composition is a finite sequence of positive integers. A card with $b$ balls and capacity $k$ (Definition 2.2) is a triple $(\alpha,\beta,f)$:

- $\alpha=(\alpha_1,\dots,\alpha_r)$ and $\beta=(\beta_1,\dots,\beta_s)$ are compositions of $b$ with all parts at most $k$;
- $f:[r]\to\{0\}\cup[s]$ is strictly increasing;
- $\alpha_i\le\beta_{f(i)}$ whenever $f(i)\ne0$.

$J(b,k,\ell)$ counts sequences $(C_1,\dots,C_\ell)$ of such cards where the departure composition $\beta$ of $C_i$ equals the arrival composition $\alpha$ of $C_{i+1}$ (Definition 2.5). $J_0(b,k,\ell)$ also requires the departure composition of $C_\ell$ to equal the arrival composition of $C_1$. (The paper's text writes "departure of $C_1$ = arrival of $C_\ell$", which is automatic for $\ell=2$ and is evidently a transposition. For $\ell=1$ both readings say $\alpha=\beta$, and only $\ell=1$ is used below.)

A series $G$ is rational if $QG=P$ for polynomials $P,Q$ over $\mathbb R$ with $Q\ne0$. No condition $Q(0)\ne0$ is imposed, and rationality over $\mathbb Q$ implies rationality over $\mathbb R$, so this covers every usual reading.

Write $D_k(x)=1-x-\dots-x^k$, $E_k=1-D_k$, and $\mathrm{Comp}_k(n)$ for the compositions of $n$ with parts at most $k$.

## Results

**Theorem 1.** Neither $\sum_{b,k}J(b,k,1)x^by^k$ nor $\sum_{b,k}J_0(b,k,1)x^by^k$ is rational. Hence neither trivariate series of Problems 6.1 and 6.3 is rational.

**Theorem 2 (Problem 6.2 for $\ell=1$).** For every $k\ge0$,
$$\sum_{b\ge0}J_0(b,k,1)x^b=\frac{1}{(1-x-\dots-x^k)\prod_{i=1}^k(1-x^i)}.$$

## 1. Cards as matchings

For sequences $\alpha,\beta$ define $M(\alpha,\beta)$ by
$$M((),\beta)=1,\qquad M(a\alpha',())=0,\qquad M(a\alpha',c\beta')=M(a\alpha',\beta')+[a\le c]\,M(\alpha',\beta').$$

**Lemma 1.1.** $M(\alpha,\beta)$ is the number of strictly increasing $f:[r]\to[s]$ with $\alpha_i\le\beta_{f(i)}$ for all $i$.

*Proof.* Induction on $s$. Split by whether $f(1)=1$. If $f(1)\ne1$, then $f$ maps into $\{2,\dots,s\}$, giving $M(\alpha,\beta')$. If $f(1)=1$, the condition $a\le c$ must hold, and $f$ restricted to $\{2,\dots,r\}$ is a strictly increasing map into $\{2,\dots,s\}$, giving $M(\alpha',\beta')$. ∎

**Lemma 1.2.** If $\alpha,\beta$ are compositions of $b$, the number of admissible $f$ for $(\alpha,\beta)$ is $M(\alpha,(b)\beta)$.

*Proof.* Prepend a part $b$ to $\beta$ to represent the ground vertex $0$. The condition $\alpha_i\le b$ always holds because a part never exceeds the sum. Apply Lemma 1.1. ∎

So $J(b,k,1)=\sum_{\alpha,\beta\in\mathrm{Comp}_k(b)}M(\alpha,(b)\beta)$ and $J_0(b,k,1)=\sum_{\beta\in\mathrm{Comp}_k(b)}M(\beta,(b)\beta)$. When all parts of $\alpha$ are at most both $b$ and $k$, $M(\alpha,(b)\beta)=M(\alpha,(k)\beta)$, because only the comparison of the first part of $\alpha$ with the head changes.

Elementary facts used below, each proved by induction on the second argument:

- $M(\alpha,\beta)=0$ if $\alpha$ is longer than $\beta$;
- $M(\alpha,\beta)=0$ if $|\alpha|>|\beta|$;
- $M(\beta,\beta)=1$.

## 2. A first-part decomposition

For $\varphi$ defined on compositions, put $\Gamma[\varphi]=\sum_n\big(\sum_{\beta\in\mathrm{Comp}_k(n)}\varphi(\beta)\big)x^n$. Splitting off the first part of $\beta$ gives
$$\Gamma[\varphi]=\varphi(())+\sum_{a=1}^k x^a\,\Gamma[\beta\mapsto\varphi(a\beta)].\tag{2.1}$$
With $\varphi\equiv1$ this gives $C=1+E_kC$, so $C\,D_k=1$ for $C=\Gamma[1]$.

## 3. Proof of Theorem 2

Let $R_c=\Gamma[\beta\mapsto M(\beta,(c)\beta)]$.

- **Recurrence.** Since $M(a\beta,(c)a\beta)=M(a\beta,a\beta)+[a\le c]M(\beta,(a)\beta)=1+[a\le c]M(\beta,(a)\beta)$ and $M((),(c))=1$, (2.1) gives
  $$R_c=1+\sum_{a=1}^kx^a\big(C+[a\le c]R_a\big)=C+\sum_{a=1}^{\min(c,k)}x^aR_a.$$
- **Product.** For $1\le c\le k$, subtracting the formula for $R_{c-1}$ gives $R_c(1-x^c)=R_{c-1}$. With $R_0=C$, this yields $R_c\prod_{i=1}^c(1-x^i)=C$ for $c\le k$.
- **Conclusion.** By §1, $\sum_bJ_0(b,k,1)x^b=R_k$. Hence $D_k\prod_{i=1}^k(1-x^i)\sum_bJ_0(b,k,1)x^b=D_kC=1$. ∎

Equivalently, $J_0(b,k,1)=\sum_{\beta\in\mathrm{Comp}_k(b)}(1+L(\beta))$, where $L(\beta)$ is the length of the longest weakly decreasing prefix of $\beta$.

## 4. The ℓ = 1 series of $J$ modulo $D_k$

**Deficit counts.** For a composition $\beta$ and $d\ge0$ let
$$Y(\beta,d)=\sum_{\alpha\in\mathrm{Comp}_k(|\beta|-d)}M(\alpha,\beta)\quad\text{if }d\le|\beta|,\qquad Y(\beta,d)=0\text{ otherwise}.$$

**Lemma 4.1.** For $1\le c\le k$, $Y((c)\beta,d)=\sum_{u=0}^{\min(c,d)}Y(\beta,d-u)$.

*Proof.* Expand $M(\alpha,(c)\beta)$ by its recursion.

- **Skip term.** The term $M(\alpha,\beta)$ is the $u=c$ term. If $d<c$ it vanishes, because then $|\alpha|>|\beta|$.
- **Match term.** The term $[a\le c]M(\alpha',\beta)$, with $\alpha=a\alpha'$, is the $u=c-a$ term. Both sides vanish when the required size exceeds $|\beta|$.
- **Reindexing.** Matching the ranges of $a$ and $u=c-a$ is a reflection $a\mapsto c-a$ of $\{0,\dots,c\}$.

The parts of $\alpha$ are automatically at most $k$, since they are bounded by parts of $\beta$ or by the first part. ∎

**Lemma 4.2.** For $k\ge1$, $J(b,k,1)=\sum_{\beta\in\mathrm{Comp}_k(b)}\sum_{d=0}^kY(\beta,d)$.

*Proof.* By §1, $\sum_{\alpha}M(\alpha,(b)\beta)=\sum_\alpha M(\alpha,(k)\beta)=Y((k)\beta,k)$. Apply Lemma 4.1 with $c=k$. ∎

**Lemma 4.3.** Let $G_d=\Gamma[\beta\mapsto Y(\beta,d)]$. There are polynomials $N_d$ with $G_dD_k^{d+1}=N_d$, and $N_d(\rho)=1$ whenever $D_k(\rho)=0$.

*Proof.* By (2.1) and Lemma 4.1,
$$G_d=[d=0]+\sum_{a=1}^kx^a\sum_{u=0}^{\min(a,d)}G_{d-u}.$$
The $u=0$ terms give $E_kG_d$. Hence $D_kG_0=1$, and for $d\ge0$
$$D_kG_{d+1}=\sum_{a=1}^kx^a\sum_{u=0}^{\min(a-1,d)}G_{d-u}.$$
Multiplying by $D_k^{d+1}=D_k^u\,D_k^{d-u+1}$ and using induction gives the recursion
$$N_0=1,\qquad N_{d+1}=\sum_{a=1}^kx^a\sum_{u=0}^{\min(a-1,d)}D_k^uN_{d-u}.$$
At a root $\rho$ of $D_k$, only the $u=0$ terms survive. So $N_{d+1}(\rho)=E_k(\rho)N_d(\rho)=N_d(\rho)$, since $E_k(\rho)=1$. ∎

**Corollary 4.4.** For $k\ge1$, $\big(\sum_bJ(b,k,1)x^b\big)D_k^{k+1}=N^J_k:=\sum_{d=0}^kN_dD_k^{k-d}$, and $N^J_k(\rho)=N_k(\rho)=1$ at every root $\rho$ of $D_k$.

## 5. The roots $\rho_k$

- **Existence.** For $k\ge1$, $D_k(0)=1$ and $D_k(1)=1-k\le0$. By the intermediate value theorem $D_k$ has a root $\rho_k\in(0,1]$.
- **Distinctness.** If $0<x$, $j<k$ and $D_j(x)=0$, then $D_k(x)=-\sum_{i=j+1}^kx^i<0$. So a positive real is a root of at most one $D_k$, and the $\rho_k$ are pairwise distinct.

Numerically $\rho_1=1>\rho_2=0.618\ldots>\rho_3=0.543\ldots>\cdots\to1/2$.

## 6. Coefficient extraction (Lemma A)

**Lemma A.** Let $R$ be a commutative ring and $S\subseteq R$ a subring. Suppose $Q,G,P\in R[[t]]$ satisfy $QG=P$, $Q\ne0$, and all coefficients of $Q$ and $P$ lie in $S$. Let $H=[t^m]Q$ be the lowest nonzero coefficient. Then $H^{j+1}[t^j]G\in S$ for all $j$.

*Proof.* Compare the coefficients of $t^{m+j}$:
$$H\,g_j=p_{m+j}-\sum_{t=1}^{j}q_{m+t}\,g_{j-t}.$$
Multiply by $H^j=H^{t-1}H^{j-t+1}$ and use strong induction on $j$. ∎

Apply this to $\mathbb R[[x_0,\dots,x_n]]\cong\mathbb R[[x_1,\dots,x_n]][[x_0]]$ with $S$ the polynomials.

- **Three to two variables.** From a trivariate relation $QG=P$, one step in $z$ gives $H^2\,[z^1]G=P'$ with $H\ne0$ a polynomial in $x,y$. So the $\ell=1$ slice is a rational bivariate series.
- **Two variables to one.** From a bivariate relation, one step in $y$ gives a nonzero $h\in\mathbb R[x]$ and polynomials $A_k$ with $h^{k+1}F_k=A_k$ for every $k$. Here $F_k=\sum_bc(b,k)x^b$ is the $y^k$ slice.

## 7. Proof of Theorem 1

Suppose the bivariate series of $J_0(b,k,1)$ is rational, and take $h\ne0$ and $A_k$ as in §6.

- **$J_0$.** Let $W_k=D_k\prod_{i\le k}(1-x^i)$. By Theorem 2, $F_kW_k=1$, so $A_kW_k=h^{k+1}$ in $\mathbb R[[x]]$, hence in $\mathbb R[x]$. Evaluating at $\rho_k$ gives $h(\rho_k)^{k+1}=0$ for every $k\ge1$.
- **$J$.** Corollary 4.4 gives $A_kD_k^{k+1}=h^{k+1}N^J_k$. Evaluating at $\rho_k$ gives $0=h(\rho_k)^{k+1}$.
- **Contradiction.** In either case $h$ has the infinitely many distinct roots $\rho_k$ (§5), so $h=0$.

The trivariate statements follow from the three-to-two-variable step of §6. ∎

## Remarks

- **No analysis needed.** The argument only evaluates polynomials. No convergence of the series is used.
- **Sandwich bound.** Equivalently, $\#\mathrm{Comp}_k(b)\le J_0(b,k,1)\le J(b,k,1)\le(b+1)^k\#\mathrm{Comp}_k(b)$. Thus every slice has radius of convergence exactly $\rho_k$. A rational bivariate series has only the finitely many radii given by the zeros of $h$.
- **An $\ell=2$ observation (not proved).** $\sum_bJ_0(b,2,2)x^b=\dfrac{1+x+3x^2+x^3}{(1-x)^4(1+x)^2(1-x-x^2)}$ fits the data for $b\le15$.
