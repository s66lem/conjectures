# Variance of adjacencies in standard Young tableaux

For a uniformly random standard Young tableau of the ordinary square $(n)^n$, $n\ge1$, the numbers $H$ and $V$ of horizontal and vertical adjacencies each have variance $n-1$. For a uniformly random shifted standard Young tableau of $\Delta_n=(n-1,n-2,\ldots,1)$, $n\ge3$, they each have variance $n-3$. These are the two assertions of Conjecture 6.8 of Svante Linusson, Samu Potka and Robin Sulzgruber, *On random shifted standard Young tableaux and 132-avoiding sorting networks*, Algebraic Combinatorics 3(6) (2020), 1231–1258, p. 1254. [DOI](https://doi.org/10.5802/alco.133)

## Shapes and counts

Use zero-based cells $(i,j)$ in the coordinatewise order. A diagram $S$ is a finite order ideal in the nonnegative grid, or in the region $i\le j$ for a shifted diagram. The latter gives the usual shifted diagrams of strict partitions. A tableau is an increasing bijective labeling of $S$ by $1,\ldots,|S|$. The row and column increase conditions imply the coordinatewise condition because two comparable cells can be joined in $S$ by first moving east, then south. Write $f(S)$ for the number of tableaux. Listing the cells in decreasing label order identifies the tableaux with reversed linear extensions. A nonempty diagram has a maximal cell, called a corner. Deleting the first cell from a reversed linear extension gives the recurrence

$$
f(S)=\sum_{z\in\mathrm{Cor}(S)}f(S-z),\qquad f(\varnothing)=1.
$$

In particular $f(S)>0$. Write $S-z$ for deletion of $z$. Define $X_c(T)$ to count pairs $(i,c),(i,c+1)$ with consecutive entries in that order. Thus $H=\sum_c X_c$. Define $V$ by the same rule in the south direction.

## Factorial moments

Fix $c\ge0$. Call a subset admissible if each occupied row contains one cell and each cell has column at least $c+1$. Define

$$
F_j(S)=\sum_T\binom{X_c(T)}{j},\qquad
G_j(S)=\sum_D f(S\setminus D),
$$

where $D$ ranges over admissible upsets of $S$ of size $j$. For an ordinary diagram $F_j=G_j$ for all $j$. For a shifted diagram $F_1=G_1$, and $F_2+C_c=G_2$, where $C_c(S)$ counts occurrences, over all tableaux, of consecutive entries in

$$
Q_r=\big((r,r),(r,r+1),(r+1,r+1)\big),\qquad r\ge c.
$$

Let $P$ range over pairs $(z,w)$ with $z=(i,c+1)$ a corner of $S$ and $w=(i,c)$ a corner of $S-z$. When removing the largest entry at $z$, $X_c$ increases by one over its value on the remaining tableau exactly when the next entry is at $w$. On removing both cells in this case, the removal of $w$ makes no further change to $X_c$, because its east neighbor has already been removed. For $j\ge1$, Pascal's identity gives

$$
F_j(S)=\sum_{z\in\mathrm{Cor}(S)}F_j(S-z)
       +\sum_{(z,w)\in P}F_{j-1}(S-z-w).
$$

For $G_j(S)$ expand $f(S\setminus D)$ by deleting a corner. The complement is nonempty since it contains $(0,0)$ whenever $S$ is nonempty. Reindex by the full upset $E$ of $j+1$ removed cells. The coefficient of $f(S\setminus E)$ is the number $L(E)$ of minimal cells $a\in E$ with $E-a$ admissible. Indeed, erasing a minimal cell of the upset leaves an upset, and that minimal cell is a corner of the complement of the smaller upset. The corner sum $\sum_z G_j(S-z)$ has coefficient $R_1(E)$, the number of maximal cells $b\in E$ with $E-b$ admissible. The pair sum $\sum_{(z,w)\in P}G_{j-1}(S-z-w)$ has coefficient $R_2(E)$, the number of choices of such pairs in $E$ with $E-z-w$ admissible. In this last count the two successive corner conditions may be tested in $E$ since $E$ is an upset.

Each such $E$ is order-convex in the ambient grid region. We show $L=R_1+R_2+e$, where $e$ indicates that $E$ contains $Q_r$ with $r\ge c$ and that deleting its leftmost cell $(r,r)$ leaves an admissible set.

**Admissible $E$.** Comparable cells in different rows must have the same column. If $x\le y$ had distinct rows and columns, the cell in the row of $x$ and column of $y$ would be in the region and between $x$ and $y$, making two cells in one row. Each occupied column is a chain with one minimum and one maximum, so $L=R_1$. The pair and correction both require a row with two cells.

**No single deletion restores admissibility.** Then $L=R_1=e=0$. If removing a pair $(z,w)$ contributed to $R_2$, deleting $w$ alone would also restore admissibility. Every other cell in the row of $z$ would have column at least $c+1$, and would either be $z$ or lie strictly to its east, violating maximality of $z$. Hence $R_2=0$.

**A single deletion restores admissibility and each row has at most one cell.** Exactly one cell $a$ has column at most $c$. It is minimal, since any predecessor would also have column at most $c$. It is maximal, since any distinct successor would be in a different row and would give a second cell in the row of $a$ by projecting its column to that row. Thus $L=R_1=1$ and $R_2=e=0$.

**A single deletion restores admissibility and there is a row with two cells.** It is the only such row, and convexity gives its cells as $a=(r,s)$ and $b=(r,s+1)$. All other rows form an admissible set. The cell $a$ is minimal because any predecessor in a different row would yield a second cell in that row by projecting the column of $b$. The cell $b$ is the only possible maximal deletion. Therefore

$$
L=[c\le s],\qquad R_1=[c+1\le s,\ b\text{ maximal}],\qquad
R_2=[s=c,\ b\text{ maximal}].
$$

For the last formula, when $s=c$ and $b$ is maximal, any successor of $a$ other than $b$ would have column at least $c+1$ and would then also be a successor of $b$. This proves the second corner condition.

If $b$ is nonmaximal, let $x=(u,v)>b$ in $E$. We have $u>r$. If $(u,s)$ is in the region then convexity puts it in $E$, a second cell in row $u$. Thus the region is shifted and $u>s$. The cell $(s+1,s+1)$ lies between $b$ and $x$, hence in $E$. If $r<s$, both $(r+1,s)$ and $(r+1,s+1)$ would be in the region and in $E$, again a second cell in another row. Thus $r=s$ and $E$ contains $Q_r$. Conversely the presence of that block makes $b$ nonmaximal. This gives $e=[c\le s,\ b\text{ nonmaximal}]$ and proves the identity.

In ordinary diagrams the correction is absent. In shifted diagrams it is absent for $j=1$. For $j=2$ the upset has size three, so the correction is exactly one for each upset $E=Q_r$ with $r\ge c$. The contribution is $f(S\setminus Q_r)$. This is also the extra term in the recursion for $C_c$. An occurrence either survives deletion of the largest entry or uses it as the last entry of $Q_r$. In the latter case that block comprises the three largest labels, and it can be deleted exactly when it is an upset. Its chain order forces all three entries, leaving $f(S\setminus Q_r)$ choices. The empty shape and $j=0$ give the common initial values. Induction using the recursions proves the factorial moment identities.

For later use the case $j=1$ says

$$
\sum_T X_c(T)=\sum_{z\in\mathrm{Cor}(S)}[z_2\ge c+1]f(S-z),
$$

where $z_2$ denotes the column of $z$.

## Mixed moments

For $c<d$, write $M(S)=\sum_T X_c(T)X_d(T)$ and let $W(S)$ sum $X_c(T)$ over tableaux whose largest entry has column at least $d+1$. We prove $M=W$ on both kinds of diagrams.

Let $R(z)=[z_2\ge d+1]$, and write $A(z,w)$ and $B(z,w)$ for the indicators that the ordered pair $z,w$ is a horizontal adjacency across columns $c,c+1$ and $d,d+1$, respectively, with the east cell first. Sum over ordered pairs of successive corners $z,w$, and set $U=S-z-w$. Write $J_i(U)=\sum_T X_i(T)$ and $L_c(w,U)$ for the number of tableaux of $U$ whose largest entry occupies the cell immediately west of $w$ in column $c$. Set this last count to zero for empty $U$.

On removing the first cell $z$ from the decreasing list, the increments of $X_c$ and $X_d$ cannot both be one. If $A(z,w)=1$, $w$ is in column $c$ and cannot start an adjacency in column $d$. Expanding the product by its increments and then deleting $w$ gives

$$
M(S)-\sum_z M(S-z)
=\sum_{z,w}\big(B(z,w)(J_c(U)+L_c(w,U))+A(z,w)J_d(U)\big).
$$

When $R(z)=1$, removing $z$ leaves $X_c$ unchanged. Therefore

$$
W(S)=\sum_{z,w} R(z)(J_c(U)+L_c(w,U)),\qquad
\sum_z W(S-z)=\sum_{z,w} R(w)J_c(U).
$$

The terms with $J_c(U)$ agree in total. If $w<z$ then $z$ covers $w$, since they are successive corners. Covers in this region are unit east and south steps, as seen by taking an east step first if the columns differ and a south step otherwise. Hence $R(z)=R(w)+B(z,w)$. If $w,z$ are incomparable the two orders of removal are both permitted, have the same $U$, and their two coefficients agree after adding, because both $B$ indicators vanish.

For the remaining terms it suffices to match $A(z,w)J_d(U)$ with $(R(y)-B(y,z))L_c(z,S-y-z)$ after summation. Expand $J_d$ using the first moment identity and $L_c$ by selecting the third successive corner. On the first side one obtains triples $(z,w,y)$ of successive corners with $A(z,w)=1$ and $R(y)=1$. On the second side the triples are $(y,z,w)$ with those same conditions and $B(y,z)=0$. Each triple has weight $f(S-z-w-y)$.

For the forward rotation, $y$ has column greater than those of $z,w$, so neither $z$ nor $w$ can obstruct removing $y$ first. Also $B(y,z)=0$, since $z$ was originally maximal. For the inverse, suppose $(y,z,w)$ is a triple on the second side. If $y$ were below the row of $z$, the cell in the row of $z$ and column of $y$ would be in the diagram by downward closure. It would still be present after removing $y$ and would obstruct $z$. If $y$ were in the row of $z$, it would either be immediately east of $z$, making $B(y,z)=1$, or leave a cell strictly between $z$ and $y$ in that row. Therefore $y$ lies strictly above the row of $z,w$. Its column is strictly to their right, so it is incomparable with both and can be moved past both removals. This is the inverse map and preserves the weight. Induction from the empty diagram proves $M=W$.

## Evaluation on the two families

Write $K$ for the largest column index. On the square $K=n-1$, and on the shifted staircase $K=n-2$. Both fit in $0\le i,j\le K$, with the staircase restricted to $i\le j$. Put $N=f(S)$. The unique corner is $(K,K)$. When $K>0$, after deleting it the square has corners $(K-1,K)$ and $(K,K-1)$, and the shifted staircase has only $(K-1,K)$. These assertions follow because every remaining cell is dominated by one of the listed corners in its region.

The first moment identity gives $\sum_T X_c=N$ for each $c<K$. The mixed moment identity gives $\sum_T X_cX_d=N$ for $c<d<K$ because the first corner satisfies the threshold $d+1$, and every second corner satisfies $c+1\le K-1$.

The unique admissible upset of size two for $c<K$ is $\{(K,K),(K-1,K)\}$. An upset must contain $(K,K)$, so the other cell is in a smaller row and forces $(K-1,K)$ to be included. The two cells form an admissible upset. For the square, transposition exchanges the two possible choices of second corner and bijects the remaining tableaux. Hence $2G_2=N$, so $2F_2=N$ for every $c<K$.

For the shifted staircase the first two corners are forced, so $G_2=N$ for every $c<K$. In this paragraph write $F_{2,c}$ to show the column parameter. Column zero only has row zero, so $F_{2,0}=0$ and $C_0=N$. Anti-transposition $(i,j)\mapsto(K-j,K-i)$ followed by complementing all labels is an involution on the tableaux. It carries an occurrence at $Q_r$ to one at $Q_{K-1-r}$. Thus for $1\le c<K$, the occurrences counted by $C_c$ and those counted after reflection by $C_{K-c}$ partition the occurrences of $C_0$. Consequently $F_{2,c}+F_{2,K-c}=N$. Summing over $1\le c<K$ and using $F_{2,0}=0$ gives $2\sum_{c<K}F_{2,c}=(K-1)N$.

In both families put $D=K$ for the square and $D=K-1$ for the staircase. Using $x^2=x+2\binom{x}{2}$ and the diagonal and mixed counts gives

$$
\sum_T H=KN,\qquad
\sum_T H^2=(K+D)N+K(K-1)N=(K^2+D)N.
$$

For $K=0$ the square has one cell, and the same formula holds with all moment sums zero. Hence $\mathrm{Var}(H)=(K^2+D)-K^2=D$. The same anti-transposition and label complement preserve each shape and exchange horizontal and vertical adjacencies. Thus $\mathrm{Var}(V)=D$ as well.
