# Nilpotent direct summands of apportionable matrices

Let $J_m$ denote the $m\times m$ Jordan block with zeros on its diagonal and ones on its superdiagonal. A complex square matrix is uniform with modulus $\kappa$ if every entry has absolute value $\kappa$. Write $\mathcal K(A)$ for the nonnegative numbers occurring as uniform moduli among the matrices similar to $A$. Thus $A$ is apportionable if $\mathcal K(A)$ is nonempty.

**Theorem.** For every apportionable complex matrix $A$ of positive order and every complex nilpotent matrix $D$, the direct sum $A\oplus D$ is apportionable. If $A\ne0$, then $\mathcal K(A)\subseteq\mathcal K(A\oplus D)$. Taking $D=J_m$ answers Question 3.3 of Baker, Curtis, Miller and Pungello affirmatively for every $m\ge1$.

## A basis for the blow-up

An $m$-gadget consists of a matrix $C$ of order $m+1$ and columns $u,v$, all with unimodular entries, satisfying
$$
Cu=u,\qquad v^TC=v^T,\qquad v^Tu=1,\qquad
N^m=0,\qquad N^{m-1}\ne0,\qquad N=C-uv^T.
$$
The pairing is bilinear. Put $H=\ker v^T$. The decomposition $\mathbb C^{m+1}=\mathbb C u\oplus H$ identifies $C$ with $1\oplus N|_H$. For $m>1$ choose a vector on which $N^{m-1}$ is nonzero and subtract its component along $u$. For $m=1$ take any nonzero vector of $H$. This gives $y\in H$ with $N^{m-1}y\ne0$. The columns $N^{m-1}y,\ldots,Ny,y$ form a basis of $H$. Indeed, in a nontrivial relation among the $N^j y$, multiplying by $N^{m-1-j}$ for the smallest index $j$ with nonzero coefficient gives a contradiction. In particular $C$ has one-dimensional right and left kernels.

Let $B$ be uniform of positive modulus $\kappa$. Move its distinguished index to the end and write $B=\left(\begin{smallmatrix}F&g\\h&d\end{smallmatrix}\right)$. Define
$$
X=\begin{pmatrix}F&gv^T\\uh&dC\end{pmatrix}.
$$
Every entry has modulus $\kappa$. Write $M_0=[u,N^{m-1}y,\ldots,y]$. Its inverse has first row $v^T$, and $CM_0=M_0(1\oplus J_m)$. Consequently $I\oplus M_0$ intertwines $B\oplus dJ_m$ with $X$. As $d\ne0$, the diagonal matrix with entries $1,d,\ldots,d^{m-1}$ conjugates $dJ_m$ to $J_m$. This proves the blow-up assertion for any gadget, including when $B$ has order one.

## Composing gadgets

An index $i$ of $C$ is good if $C_{ii}=1$ and a left null vector $\psi^T$ satisfies $\psi_i\ne0$. Suppose $C$ is an $m$-gadget with a good index. Order that index last, so $C=\left(\begin{smallmatrix}F&g\\h&1\end{smallmatrix}\right)$. Let $(L,b,c)$ be a $k$-gadget. Choose a unimodular column $a$ satisfying $a^Tb=1$ and $a^Tw\ne0$ for a generator $w$ of $\ker L$. With $R$ denoting the retained indices, set
$$
X=\begin{pmatrix}F&ga^T\\bh&L\end{pmatrix},\qquad
U=(u_R,u_i b),\qquad V=(v_R,v_i c).
$$
All entries are unimodular. The injection $\iota(x,t)=(x,bt)$ satisfies $X\iota=\iota C$. Therefore $XU=U$. Using $c^Tb=1$, $c^TL=c^T$ and $v_R^Tg=0$ from the last column of $v^TC=v^T$, one obtains $V^TX=V^T$ and $V^TU=1$.

Write $N_X=X-UV^T$, $N_C=C-uv^T$, $N_L=L-bc^T$. The map $q(x,y)=y-b(c^Ty)$ has kernel equal to the image of $\iota$. Since $qU=0$ and $q$ removes every multiple of $b$, one has $qN_X=N_Lq$. Also $N_X\iota=\iota N_C$. Thus $N_X^k$ takes values in the image of $\iota$, which $N_X^m$ annihilates. This proves $N_X^{m+k}=0$.

If $X(x,y)=0$, set $t=a^Ty$. The retained rows give $C(x,t)=s e_i$ for some $s$. Pairing with $\psi$ gives $s=0$. The last row of $C(x,t)=0$ gives $hx=-t$, so $Ly=tb$. Hence $y=tb+\lambda w$, and applying $a^T$ gives $\lambda=0$. Thus $\ker X=\iota(\ker C)$, of dimension one. The restriction $T=N_X|_{\ker V^T}$ equals $X|_{\ker V^T}$, and every vector killed by $X$ lies in $\ker V^T$ because $V^TX=V^T$. Hence $\dim\ker T=1$. The map $T:\ker T^{r+1}\to\ker T^r$ has kernel $\ker T$ for each $r\ge0$. Rank-nullity and induction give $\dim\ker T^r\le r$. As $\dim\ker V^T=m+k$, this proves $N_X^{m+k-1}\ne0$.

If $\phi^TL=0$, then $\phi^Tb=\phi^TLb=0$. Hence $(0,\phi^T)X=0$. The left kernel of $X$ is one-dimensional, so all its left null vectors arise this way. Its diagonal on the inserted block equals that of $L$. This proves that the good indices of $X$ are precisely the good indices of $L$ in the inserted block.

## Seeds and the even family

Let $\zeta=(1+i\sqrt3)/2$ and $\eta=\bar\zeta$, so $\zeta+\eta=1$. Use the all-ones column for $u$ in both seeds. Take
$$
C_1=\begin{pmatrix}\zeta&\eta\\\zeta&\eta\end{pmatrix},
\quad v_1=(\zeta,\eta)^T,\quad a_1=(\eta,\zeta)^T.
$$
Here $N_1=0$, $v_1^Tu=1$, and $w=(\eta,-\zeta)^T$ spans $\ker C_1$. The gluing row pairs with $u$ to one and with $w$ to $\eta^2-\zeta^2=-i\sqrt3$.

The second seed is
$$
C_2=\begin{pmatrix}-1&1&1\\1&1&-1\\-1&1&1\end{pmatrix},
\quad v_2=(1,1,-1)^T,\quad a_2=(1,-1,1)^T.
$$
Its rows sum to one, $v_2^TC_2=v_2^T$, and $v_2^Tu=1$. Its residual is $(-2,0,-2)^T(1,0,-1)$, nonzero with square zero. The last index is good, witnessed by the left null vector $(1,0,-1)$. The gluing row pairs with $u$ to one and with the kernel generator $(1,0,1)^T$ to two.

Starting with $C_2$, repeatedly insert $C_2$ at the last index. The composition lemma supplies every positive even size and keeps the last index good. One final insertion of $C_1$ supplies every odd size greater than one.

For even $m$, index rows and columns from $0$ through $m$ and put $\sigma_j=(-1)^{j+1}$. The right column is all ones and $v_j=(-1)^{\lfloor j/2\rfloor}$. The entry $(C_m)_{rj}$ equals $-\sigma_j$ if either $r$ is odd and $j=r-1$, or $r$ is even and $j\ge\min(r+2,m)$. In all other positions it equals $\sigma_j$. To check the formula inductively, the retained top-left square is unchanged. Each retained row replaces its last entry $t$ by $(t,-t,t)$. The three new rows copy the old last row in the retained columns and end in the three rows of $C_2$. The last entry of $v$ becomes $(v_m,v_m,-v_m)$. These substitutions give the displayed signs at size $m+2$ and agree with the seed at size two.

## The zero matrix and arbitrary nilpotent summands

For completeness we give the cyclic change of basis for a single block used in Theorem 3.2 of Baker et al., with signs absorbed into the weights. For $m\ge2$ let $S e_j=s_j e_{j+1}$, with subscripts modulo $m$. Set $s_j=\zeta^j$ for $0\le j\le m-2$, and choose $s_{m-1}$ so that $\prod_j s_j=\delta=\zeta^2$. All weights have modulus one. Then $S^m=\delta I$ and
$$
(I-S)^{-1}=H/(1-\delta),\qquad H=I+S+\cdots+S^{m-1}.
$$
Each entry of $H$ is a single product of weights, so has modulus one. The first and last rows of $(I-S)J_mH$ are respectively $H_{1,*}$ and $-s_{m-2}H_{m-1,*}$. An interior row $r$ is $H_{r+1,*}-s_{r-1}H_{r,*}$. For $j\ne r+1$ the entry satisfies $H_{r+1,j}=s_rH_{r,j}$, giving modulus $|s_r-s_{r-1}|=|\zeta-1|=1$. For $j=r+1$ we have $H_{r+1,j}=1$ and $s_rH_{r,j}=\delta$, giving modulus $|1-\delta/\zeta|=1$. Hence $(I-S)J_m(I-S)^{-1}$ is uniform with positive modulus $1/|1-\delta|$.

For $A=0_n$ and $m=1$ the entire direct sum is zero. For $m\ge2$ start with the uniform representative of $J_m$ just constructed, append $J_1$ using the first gadget $n$ times, and permute the blocks. For $A\ne0$, every $\kappa\in\mathcal K(A)$ is positive, since similarity to a matrix of modulus zero would force $A=0$. The blow-up then appends any $J_m$ while retaining $\kappa$.

Iterating the one-block result gives apportionability for every finite list of positive block sizes. When $A\ne0$, each intermediate direct sum is nonzero and the same constant works at every step. For a general nilpotent $D$, the usual complex Jordan normal form theorem gives an invertible $P$ with $PDP^{-1}$ a direct sum of these blocks. Conjugation by $I\oplus P$ completes the reduction. The Lean theorems `apportionable_directSum_jordanBlocks` and `apportionmentConst_directSum_jordanBlocks` establish the finite-list statements. The passage from an arbitrary nilpotent matrix to its Jordan blocks uses the classical Jordan normal form theorem in this written proof. If $A=0$ and $D\ne0$, the inclusion of constants fails since $\mathcal K(0)=\{0\}$ and $0\notin\mathcal K(0\oplus D)$.

**Reference.** D. R. Baker, B. A. Curtis, J. Miller and H. Pungello, “Matrix apportionment: General cases and apportionment constants,” *Electronic Journal of Linear Algebra* **42** (2026), 708–729, Question 3.3, p. 714. [arXiv:2508.21297](https://arxiv.org/abs/2508.21297)
