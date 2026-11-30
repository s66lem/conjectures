# Proof: $\{\Delta^4A_n\}_{n\ge3}$ is log-convex, and $N=3$ is sharp

Source: F.-Z. Zhao, *The log-behavior of some sequences related to a linear recurrence
sequence*, INTEGERS **25** (2025) #A100,
[doi:10.5281/zenodo.17535297](https://doi.org/10.5281/zenodo.17535297)
([PDF](https://math.colgate.edu/~integers/z100/z100.pdf)).

## Setup (Section 1 of the paper)

$\{A_n\}_{n\ge0}$ satisfies
$$(n+1)A_{n+1}=2(n+1)A_n+3(n-1)A_{n-1}\quad(n\ge1),\qquad A_0=A_1=1. \tag{1}$$
This is OEIS A005773: $1,1,2,5,13,35,96,267,750,2123,6046,\dots$ $\Delta$ is the forward
difference, $\Delta f_n=f_{n+1}-f_n$. A positive sequence $\{z_n\}_{n\ge0}$ is *log-convex* if
$z_n^2\le z_{n-1}z_{n+1}$ for each $n\ge1$.

**Conjecture 1.** There is a positive integer $N$ such that $\{\Delta^4A_n\}_{n\ge N}$ is
log-convex.

**Theorem.** Let $z_n=\Delta^4A_n$. Then $z_n>0$ for all $n\ge0$, and
$z_k^2<z_{k-1}z_{k+1}$ for every $k\ge4$. So $\{\Delta^4A_n\}_{n\ge3}$ is log-convex.
Moreover $z_3^2=2116>2096=z_2z_4$, so $\{\Delta^4A_n\}_{n\ge N}$ is log-convex if and only if
$N\ge3$.

## Proof

Write $x_n=A_{n+1}/A_n$. Shifting (1) gives
$(n+2)A_{n+2}=2(n+2)A_{n+1}+3nA_n$ for all $n\ge0$. By induction, $A_n>0$ for all $n$.

**Step 1.** $(n+2)\Delta^2A_n=2(2n+1)A_n$. Indeed
$(n+2)(A_{n+2}-2A_{n+1}+A_n)=3nA_n+(n+2)A_n$.

**Step 2 (closed form).** Eliminate $A_{n+4},A_{n+3},A_{n+2}$ with the recurrence:
$$(n+2)(n+3)(n+4)\,z_n=4\big[(4n^3+24n^2+38n+6)A_n+3(n+2)A_{n+1}\big].$$
The right side is positive, so $z_n>0$.

**Step 3 (ratio bounds).** Let $\mu_n=6n/(2n+1)$ and $\varphi_n=3(2n+1)/(2n+2)$. Then
$\mu_n\le x_n\le\varphi_n$ for all $n\ge0$. In cleared form,
$$U_n:=(2n+1)A_{n+1}-6nA_n\ge0,\qquad V_n:=3(2n+1)A_n-2(n+1)A_{n+1}\ge0.$$
Both hold at $n=0$ ($A_0=A_1=1$). For the induction step:

- $V_{n+1}\ge0$: $2(n+2)A_{n+2}=4(n+2)A_{n+1}+6nA_n$, so
  $3(2n+3)A_{n+1}-2(n+2)A_{n+2}=U_n\ge0$.
- $U_{n+1}\ge0$: by the recurrence,
  $(n+1)(n+2)\,U_{n+1}=n(n+2)V_n+3nA_n\ge0$.

The lower bound is due to Liu and Wang, and the upper bound is Lemma 1 of the paper. The
joint induction above proves both.

**Step 4 (the log-convexity gap).** With the recurrence, $z_{n+1}$ and $z_{n+2}$ are linear
in $(A_n,A_{n+1})$, and
$$D_n\,(z_nz_{n+2}-z_{n+1}^2)=\alpha_nA_{n+1}^2+\beta_nA_nA_{n+1}+\gamma_nA_n^2=:Q_n,$$
where $D_n=(n+2)^2(n+3)^2(n+4)^2(n+5)^2(n+6)$ and

- $\alpha_n=-16(n+2)^2(16n^7+384n^6+3832n^5+20496n^4+62725n^3+107478n^2+91485n+27000)$,
- $\beta_n=32(n+2)(n+3)(16n^7+368n^6+3496n^5+17576n^4+49645n^3+76133n^2+53250n+7200)$,
- $\gamma_n=48n(n+3)^2(16n^6+320n^5+2536n^4+9968n^3+19597n^2+16226n+2340)$.

**Step 5 (positivity for $n\ge5$).** Substituting
$A_n=\big(2(n+1)U_n+(2n+1)V_n\big)/3$ and
$A_{n+1}=(2n+1)U_n+2nV_n$ gives the exact identity
$$9(2n+1)^2Q_n=48(2n+1)^2p(n)\,U_n^2+96(2n+1)^2q(n)\,U_nV_n+432n(2n+1)^2r(n)\,V_n^2,$$
with

- $p(n)=80n^9+960n^8+3672n^7-3120n^6-84615n^5-377286n^4-875171n^3-1110468n^2-693180n-151200$,
- $q(n)=112n^9+1792n^8+13448n^7+62800n^6+191411n^5+361822n^4+390199n^3+226716n^2+95220n+43200$,
- $r(n)=16n^8+288n^7+2488n^6+13248n^5+45173n^4+95888n^3+119813n^2+79546n+21540$.

The polynomials $q$ and $r$ have positive coefficients. For $p$, put $n=m+5$:
$$p(m+5)=80m^9+4560m^8+114072m^7+1637400m^6+14769585m^5+85902339m^4+315950359m^3+680125317m^2+693874440m+128374200,$$
which has positive coefficients, so $p(n)>0$ for $n\ge5$. ($p(4)<0$.) Also
$2(n+1)U_n+(2n+1)V_n=3A_n>0$, so $U_n,V_n\ge0$ are not both zero. Hence $Q_n>0$, and
$z_{n+1}^2<z_nz_{n+2}$ for all $n\ge5$.

Step 5 is the same as checking that the concave quadratic $Q_n(x)$ is positive at both ends
of $[\mu_n,\varphi_n]$. The $U,V$ form makes the argument a positive combination, which is
how the Lean proof works.

**Step 6 (small indices and sharpness).** $z_0,\dots,z_6=2,6,16,46,131,376,1082$.

- $k=4$: $131^2=17161<17296=46\cdot376$.
- $k=5$: $376^2=141376<141742=131\cdot1082$.
- $k=3$: $46^2=2116>2096=16\cdot131$.

So $z_k^2<z_{k-1}z_{k+1}$ for every $k\ge4$, and the inequality fails at $k=3$. Thus
$\{z_n\}_{n\ge N}$ is log-convex if and only if $N\ge3$. ∎

## Relation to prior work

Hou and Zhang, *Asymptotic $r$-log-convexity and P-recursive sequences*
([arXiv:1609.07840](https://arxiv.org/abs/1609.07840)), give criteria for eventual
log-convexity of P-recursive sequences from their asymptotic expansions. $\Delta^4A_n$ is
P-recursive, so their framework could in principle give eventual log-convexity. It does not
give an explicit threshold, let alone the sharp $N=3$, and we found no application of it to
$\Delta^4A_n$. The atlas-lean project formalizes Theorems 1–4 of Zhao's paper (ratio bounds
and the log-behavior of $\Delta A_n,\Delta^2A_n,\Delta^3A_n$). It contains nothing on
$\Delta^4A_n$.
