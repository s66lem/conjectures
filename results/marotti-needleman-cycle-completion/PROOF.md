# One chord completes the labelled n-cycle

J. Marotti and J. Needleman, *Consecutive Cycle Sums*, arXiv:2610.08889v1, Section 5.

## Setting

Let $G$ be a graph whose Hamiltonian cycle carries the labels $1,\dots,n$ in order. A set
$C\subseteq\{1,\dots,n\}$ is *connected* if it induces a connected subgraph, and
$C^*=\sum_{i\in C} i$. $G$ is *complete* if every integer $1,\dots,T_n$, $T_n=n(n+1)/2$, equals
$C^*$ for some connected $C$. $\mathrm{mEC}(n)$ is the least number of edges that must be added
to the $n$-cycle to make it complete.

Theorem 1 of the paper: the bare $n$-cycle is incomplete for every $n\ge 8$, so
$\mathrm{mEC}(n)\ge 1$. The paper proves $\mathrm{mEC}(n)\le n/2-1$ (Proposition 1) and asks
whether $\mathrm{mEC}(n)=o(n)$. trureturing proved $\mathrm{mEC}(n)<\sqrt{2n+8}$
([the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing),
`Problems/marotti-needleman-2026-consecutive-cycle-sums.md`) and left the exact value open.

## Result

**Theorem.** For every $n\ge 8$ there is a $c$ with $3\le c\le n-1$ such that the $n$-cycle
plus the single chord $\{1,c\}$ is complete. Hence $\mathrm{mEC}(n)\le 1$, and with Theorem 1,
$\mathrm{mEC}(n)=1$ for every $n\ge 8$.

The chord is $c=11,17,33$ on $[28,48]$, $[68,268]$, $[269,1039]$, small values below $68$
(given explicitly in the `block_*` and `base_*` lemmas of the Lean file and in "Base range" below),
and for $n\ge 1040$ one of $c=4\cdot 4^a+1$ or $c=8\cdot 4^a+3\cdot 2^a$.
The chord must grow with $n$: each fixed chord $\{1,c\}$ with $3\le c\le 11$ fails for some
$n<150$ (`verify.py`, check F; for example $c=7$ fails at $n=36$).

## Notation

$G(n,c)$ is the cycle plus $\{1,c\}$. $V_t=T_n-T_{n-t}$ is the sum of the top $t$ labels.
$V(c)$ is $\{0\}$ together with all sums of runs of consecutive integers inside $[2,c-1]$.
$Y_B=\{T_b-g: c\le b\le B,\ g\in V(c)\}$.

## Proof

**Lemma 1 (witness sets).** For $1\le i\le i'<c\le b$ and $b+t\le n$, the set
$S=[1,i]\cup[i'+1,b]\cup[n-t+1,n]$ is connected in $G(n,c)$, and
$S^*+T_{i'}+T_{n-t}=T_i+T_b+T_n$.

*Proof.* $[1,i]\cup[n-t+1,n]$ is a path through the cycle edge $n$–$1$, $[i'+1,b]$ is a path
containing $c$, and the chord joins $1$ and $c$. ∎

Every interval $[x+1,x+L]\subseteq[1,n]$ is connected with sum $L(2x+L+1)/2$.

**Lemma 2 (arcs on $(n,2n]$).** If $m\le 2n$ and $m=2^v q$ with $q\ge 3$ odd, then $m$ is a
sum of consecutive integers in $[1,n]$.

*Proof.* Write $q=2r+1$ and $w=2^v$. If $v=0$, take $r,r+1$. If $v\ge1$ and $r<w$, take the
$q$ integers centred at $w$; if $r\ge w$, take the $2w$ integers centred at $q/2$. In both
cases the largest term is $w+r$, and $2(w+r)\le w(2r+1)\le 2n$ because $(w-2)(r-1)\ge0$. ∎

**Lemma 3 ($Y$ from $V$).** If $[2,B+1]\subseteq V(c)$, then
$Y_B\supseteq[T_{c-1}+1,T_B-2]$.

*Proof.* Let $b\ge c$ be least with $T_b\ge r$. Then $T_{b-1}<r$, so $g=T_b-r<b$. If
$g\ne1$, $g\in V(c)$. If $g=1$, then $b<B$ and $T_{b+1}-r=b+2\in[2,B+1]$. ∎

**Lemma 4 (row lemma).** If $c\le B\le n$, $n+T_{c-1}+2\le T_B$ and
$Y_B\supseteq[T_{c-1}+1,T_B-2]$, then every $m\in(T_{c-1},T_n-2]$ is a Lemma 1 sum.

*Proof.* Let $t\le n-B$ be largest with $V_t+T_{c-1}<m$ and $r=m-V_t$. If $t<n-B$,
maximality gives $r\le T_{c-1}+n-t\le T_B-2$. If $t=n-B$, then
$r=m-T_n+T_B\le T_B-2$. So $r=T_b-g$ with $b\le B\le n-t$, and Lemma 1 applies. ∎

**Main lemma.** Under the hypotheses of Lemma 4, suppose also that every
$m\in(n,T_{c-1}]$ is a connected sum; this holds when $T_{c-1}\le 2n$ and every power of two
in $(n,T_{c-1}]$ lies in $Y_B$ (Lemma 2 handles the rest). Then $G(n,c)$ is complete.

*Proof.* $m\le n$ is a single label, $(n,T_{c-1}]$ is the hypothesis, $(T_{c-1},T_n-2]$ is
Lemma 4, $T_n-1=\Sigma[2,n]$ and $T_n=\Sigma[1,n]$. ∎

**Lemma 5 (interval lemma for the regimes).** Let $P=2^p$, $5\le c$, $P+2\le 2c$,
$B+2\le P$, and suppose no number $2^v(2^{v+1}\pm1)$ lies in $[c,B+1]$. Then
$[2,B+1]\subseteq V(c)$.

*Proof.* $d<c$ is a single term; odd $d\ge c$ is $(d-1)/2+(d+1)/2$, and $(d+1)/2\le c-1$.
For even $d\ge c$ write $d=wq$, $w=2^v\ge2$, $q=2r+1$. Since $P/2<d<P$, $q\ge3$. If
$r\ge w+1$, take the $2w$ terms centred at $q/2$; if $r+2\le w$, take the $q$ terms centred
at $w$ (here $3w<P$ gives $4w\le P$). The remaining cases $q=2w\pm1$ are excluded. ∎

**Regimes.** Let $m=2^a$, $a\ge2$, $X=m^2$:

- $O(m)$: $c=4X+1$, $B=8X-2m-2$, $P=8X$. The only power of two in $(n,T_{4X}]$ for
  $n\ge T_{4X}/2$ is $8X^2$, and
  $8X^2=T_{4X+1}-\bigl(3X+(3X+1)\bigr)$.
- $E(m)$: $c=8X+3m$, $B=16X-2$, $P=16X$. The only power of two in $(n,T_{c-1}]$ for
  $n\ge T_{c-1}/2$ is $32X^2$, and with $u=8X-m-1$,
  $T_{u+5m}-32X^2=\Sigma[u+1,u+4m]$.

The excluded values $2^v(2^{v+1}\pm1)$ avoid $[c,B+1]$ because $2^v\le m$, $2^v=2m$
(only for $E$), or $2^v\ge 2m$ ($O$) / $2^v\ge4m$ ($E$). Lemmas 3, 5 and the Main lemma give
completeness for $T_{c-1}\le 2n$ and $n+T_{c-1}+2\le T_B$.

**Chaining.** With $m=t+4$, the polynomial identities

- $2z(z+1)=y(y+1)+2\cdot4X(4X+1)+4+(32t^4+400t^3+1679t^2+2439t+300)$, where
  $y=8X+3m-1$, $z=8X-2m-2$;
- $2z'(z'+1)=16X(16X+1)+2y(y+1)+4+(128t^4+1952t^3+11022t^2+27254t+24824)$, where
  $z'=16X-2$,

show that the window of $O(m)$ reaches the start of $E(m)$, and the window of $E(m)$ reaches
the start of $O(2m)$. The first window starts at $n=T_{64}/2=1040$. So every $n\ge1040$ is
covered.

**Base range $8\le n\le1039$.** The Main lemma with the pairs $(c,B)$ =
$(5,6),(7,8),(11,14),(17,28),(33,56)$ (blocks $[8,9]$, $[11,13]$, $[28,48]$, $[68,268]$,
$[269,1039]$) via Lemma 2, and $(7,8),(9,10),(11,13),(17,20)$ (blocks $10$, $[16,17]$,
$[18,27]$, $[49,67]$) with the low region $(n,T_{c-1}]$ checked directly. $n=14,15$ are
checked directly with $c=5$. The finite hypotheses depend only on $(c,B)$ or on small $n$.

## Lower bound

$\mathrm{mEC}(n)\ge1$ is Theorem 1 of Marotti–Needleman. Its proof shows that more than half
of $[1,T_n]$ are not sums of consecutive labels, using Dusart's explicit prime-counting bounds
for $n\ge599$ and a computer check below. It is cited here.

A sum $s$ of consecutive labels in $[1,n]$ is exactly an $s$ with $2s=LM$, $L,M$ of opposite
parity and $L+M\le2n+1$. The bare cycle misses $s$ exactly when neither $s$ nor $T_n-s$ has this
form. Empirically for $n=N=2^j$ and $n=N-1$, taking $s=(N/8)q$ with $q$ odd in
$(7N/4+7,\,9N/4-3)$ and both $q$ and $4(n+1)-q$ coprime to $15$ gives an explicit missed value,
checked in `verify.py` for $6\le j\le22$ (not proved for general $j$ or formalized in Lean). No
elementary witness is known for general $n$.

## Verification

- Lean: [`MarottiNeedlemanCycleCompletion.lean`](../../lean/Conjectures/MarottiNeedlemanCycleCompletion.lean)
  proves `single_chord_completes`, `mEC_le_one`, `mEC_eq_one_iff` and
  `mEC_eq_one_of_incomplete` with standard axioms only.
- Python: `python -O -W error verify.py` (standard library only, about 11 s).
