# Proof: integral graphs of diameter $D$ with fewer than $D(D+3)/4$ vertices

**Source.** C. M. da Fonseca and P. Saraiva, *On a lower bound for the number of vertices of an integral graph with a given diameter*, *Discrete Math. Lett.* 16 (2025) 116–120, `doi:10.47443/dml.2025.170`.

> **Problem 2.1.** Does there exist an integral graph of diameter $D$ with fewer than $D(D+3)/4$ vertices?

**Answer.** Yes: there is one for $D = 8$ ($n = 20 < 22$) and one for $D = 12$ ($n = 42 < 45$).

## The family $G_p$

Let $p \ge 2$ be even and $b_i = i(p+1-i)/2$ for $1 \le i \le p$. Then $b_i$ is an integer: $i$ and $p+1-i$ have different parity. Let $G_p$ have blocks $V_0, V_1, \dots, V_{2p}$, where:

- $V_{2j}$ ($0 \le j \le p$) induces $K_2$;
- $V_{2i-1}$ ($1 \le i \le p$) is an independent set of size $b_i$;
- every vertex of $V_a$ is adjacent to every vertex of $V_{a+1}$;
- there are no other edges.

In Schwenk's notation, $G_p = P_{2p+1}[K_2, S_{b_1}, K_2, \dots, S_{b_p}, K_2]$. Write $s_a = |V_a|$. Let $\delta_a = 1$ if $a$ is even and $\delta_a = 0$ if $a$ is odd; this is the degree of a vertex inside its own block. Since $\sum_{i=1}^p i(p+1-i) = p(p+1)(p+2)/6$,
$$n_p := |V(G_p)| = 2(p+1) + \frac{p(p+1)(p+2)}{12}.$$

**Theorem.** For even $p$, $G_p$ is connected with diameter $2p$. Its spectrum is
$$\{p+1, p, \dots, 2, 1\} \cup \{-2, -3, \dots, -p\} \cup \{(-1)^{p+2}\} \cup \{0^{\sum b_i - p}\},$$
so $G_p$ is integral. For $p = 4$: $D = 8$ and $n = 20 < 22 = D(D+3)/4$. For $p = 6$: $D = 12$ and $n = 42 < 45$.

For $p = 2$ we get $n = 8 > 7$. For $p \ge 8$ the order $n_p$ grows cubically, so $4n_p > 2p(2p+3)$; at $p = 8$, $n = 78 > 76$. So the family answers Problem 2.1 only at $D = 8$ and $D = 12$.

## Diameter

Let $\beta(v)$ be the index of the block containing $v$. Along every edge, $\beta$ changes by at most $1$. So every walk from $V_0$ to $V_{2p}$ has length at least $2p$, and $\mathrm{diam}$ is at least $2p$.

For the upper bound, fix a vertex $c \in V_p$. Since $p$ is even, $V_p$ is a $K_2$ block. Let $v \in V_a$.

- If $a \ne p$, pick one vertex in each block strictly between $V_p$ and $V_a$. Together with $c$ and $v$ they form a path of length $|a-p| \le p$.
- If $a = p$, then $v = c$ or $v$ is adjacent to $c$.

Hence every vertex is within distance $p$ of $c$. Then $d(u,v) \le d(u,c) + d(c,v) \le 2p$, and $G_p$ is connected.

## Spectrum

**Step 1: splitting off the block-local eigenvectors.** Two vertices of one block have the same neighbours outside the block.

- For $\{x, y\} = V_{2j}$, the vector $e_x - e_y$ has eigenvalue $-1$. This gives $p+1$ vectors.
- On an independent block $V_{2i-1}$, every vector with zero sum supported on the block has eigenvalue $0$. This gives $\sum_i (b_i - 1) = \sum b_i - p$ independent vectors.

These are orthogonal to the $(2p+1)$-dimensional space of block-constant vectors. That space is $A$-invariant: on block-constant vectors, $A$ acts by the quotient matrix $B$ with $B_{aa} = \delta_a$ and $B_{a,a\pm1} = s_{a\pm1}$. The dimensions add up to $(p+1) + (\sum b_i - p) + (2p+1) = n_p$. So
$$\mathrm{Spec} A = \{(-1)^{p+1}\} \cup \{0^{\sum b_i - p}\} \cup \mathrm{Spec} B.$$

**Step 2: symmetrization.** $B$ is similar to the symmetric tridiagonal matrix $T = S^{1/2} B S^{-1/2}$, where $S = \mathrm{diag}(s_a)$. Then $T_{aa} = \delta_a$ and $T_{a,a+1} = \sqrt{s_a s_{a+1}}$. The two edges at the independent block $V_{2i-1}$ carry the entry $\sqrt{2 b_i}$, whose square is
$$w_i := 2b_i = i(p+1-i).$$

**Step 3: $T^2 - T = X^2$.** Write $T = \Delta + X$ with $\Delta = \mathrm{diag}(\delta_a)$ and $X$ the off-diagonal part. $X$ only joins indices of opposite parity, and $\delta_a + \delta_{a+1} = 1$, so $\Delta X + X \Delta = X$. Also $\Delta^2 = \Delta$. Therefore
$$T^2 - T = \Delta^2 - \Delta + (\Delta X + X\Delta - X) + X^2 = X^2.$$

Order the indices as even ones, then odd ones, and write $X = \begin{pmatrix} 0 & N \\ N^{\mathsf T} & 0 \end{pmatrix}$, so $X^2 = NN^{\mathsf T} \oplus N^{\mathsf T}N$. Index the even positions by $j = 0, \dots, p$. Then $NN^{\mathsf T}$ has diagonal $w_j + w_{j+1}$ (with $w_0 = w_{p+1} = 0$) and entries $w_{j+1}$ at $(j, j+1)$ and $(j+1, j)$. This is the signless Laplacian of the path $0, 1, \dots, p$ whose edge $\{j-1, j\}$ has weight $w_j$. Conjugating by $\mathrm{diag}((-1)^j)$ turns it into the ordinary weighted Laplacian $L_w$.

**Moran lemma.** $\mathrm{Spec} L_w = \{t(t+1) : 0 \le t \le p\}$.

*Proof.* For $f : \{0, \dots, p\} \to \mathbb{R}$,
$$(L_w f)(x) = x(p+1-x)\,(f(x) - f(x-1)) - (x+1)(p-x)\,(f(x+1) - f(x)).$$
The weights $w_x = x(p+1-x)$ and $w_{x+1} = (x+1)(p-x)$ vanish at $x = 0$ and $x = p$, respectively. So the formula is valid at every $x$, and the values $f(-1)$ and $f(p+1)$ never matter. Hence, if $f$ is the restriction of a polynomial, $L_w f$ is the restriction of the polynomial on the right-hand side.

Take $f = x^t$. Then $f(x) - f(x-1) = t x^{t-1} - \binom t2 x^{t-2} + \cdots$ and $f(x+1) - f(x) = t x^{t-1} + \binom t2 x^{t-2} + \cdots$. Also $x(p+1-x) = -x^2 + (p+1)x$ and $(x+1)(p-x) = -x^2 + (p-1)x + p$. In the difference, the $x^{t+1}$ terms cancel, and the coefficient of $x^t$ is
$$\left[\tbinom t2 + (p+1)t\right] - \left[-\tbinom t2 + (p-1)t\right] = t(t-1) + 2t = t(t+1).$$
So $L_w x^t = t(t+1)x^t + (\text{lower degree})$. Polynomials of degree at most $p$ restrict bijectively onto functions on $p+1$ points (Lagrange interpolation). In the basis $1, x, \dots, x^p$, $L_w$ is therefore upper triangular with diagonal $t(t+1)$, $0 \le t \le p$. $\square$

So $\mathrm{Spec} NN^{\mathsf T} = \{t(t+1) : 0 \le t \le p\}$, with no repeated value. The $p \times p$ matrix $N^{\mathsf T}N$ has the same nonzero eigenvalues, $\{t(t+1) : 1 \le t \le p\}$, and no eigenvalue $0$.

**Step 4: eigenvalues of $T$.** For $\mu = t(t+1)$, let $E_\mu$ be the $\mu$-eigenspace of $X^2 = T^2 - T$. It is $T$-invariant, and on it $T^2 - T = \mu$. So the eigenvalues of $T|_{E_\mu}$ are among $t+1$ and $-t$.

- **Case $t \ge 1$.** $E_\mu$ is spanned by an even-supported $e$ and an odd-supported $o$. Since $\Delta e = e$ and $\Delta o = 0$, $\Delta$ preserves $E_\mu$, hence so does $X = T - \Delta$. In the basis $(e, o)$, $\Delta = \mathrm{diag}(1, 0)$ and $X$ is off-diagonal, so $\mathrm{tr} T|_{E_\mu} = 1$. Of $2(t+1)$, $-2t$ and $(t+1) + (-t)$, only the last equals $1$. So $T|_{E_\mu}$ has eigenvalues $t+1$ and $-t$.
- **Case $t = 0$.** $E_0$ is spanned by one even-supported $e_0$. $X e_0$ lies in $E_0$ and is odd-supported, so $X e_0 = 0$ and $T e_0 = e_0$.

Hence $\mathrm{Spec} B = \mathrm{Spec} T = \{1\} \cup \{t+1, -t : 1 \le t \le p\}$, which is $2p+1$ values. With Step 1, this gives the stated spectrum. The eigenvalue $-1$ (the case $t = 1$) is counted $p+1$ times from Step 1 and once from $T$, so $p+2$ times in total. $\blacksquare$

**$G_4$ explicitly.** The blocks are $(K_2, S_2, K_2, S_3, K_2, S_3, K_2, S_2, K_2)$ and the spectrum is $5, 4, 3, 2, 1, (-1)^6, -2, -3, -4, 0^6$.

## Remarks

- Problem 2.1 is answered at $D = 8$ and $D = 12$. Whether integral graphs below the bound $D(D+3)/4$ exist for infinitely many $D$ is left open.
- The strike notes (`scratch/strike_192a_opus/NOTES.md`) record two searches that are not part of `verify.py`:
  - an exhaustive search over connected graphs on at most 9 vertices found no integral graph below the bound, so no example has $D \le 5$;
  - a search over persymmetric block chains with $D \le 14$ found only $G_4$ and $G_6$.

## Lean theorem map

The file is [`lean/Conjectures/DaFonsecaIntegralGraphDiameter.lean`](../../lean/Conjectures/DaFonsecaIntegralGraphDiameter.lean), in namespace `DaFonsecaIntegralGraphDiameter`.

| Statement | Lean |
|---|---|
| $\mathrm{diam} G = \max_{u,v} d(u,v)$ | `diam` (via `SimpleGraph.dist`) |
| integral graph: $\chi_A$ splits over $\mathbb{Z}$ | `IsIntegralGraph` |
| every complex root of $\chi_A$ is an integer | `eigenvalue_int_of_isIntegralGraph` |
| every complex eigenvalue of $A$ is an integer | `eigenvector_int_of_isIntegralGraph` |
| $AP = P\,\mathrm{diag}(\lambda)$, $QP = \mathrm{diag}(d)$, $d \ne 0$ $\Rightarrow$ $\chi_A = \prod (X - \lambda_i)$ | `charpoly_eq_of_cert` |
| block index is 1-Lipschitz | `blk_le_of_walk` |
| centre at radius $k$ + blocks $0$, $2k$ $\Rightarrow$ connected, diameter $2k$ | `connected_and_diam` |
| $G_4$ connected, diameter 8, integral, $4 \cdot 20 < 8 \cdot 11$ | `G4_connected`, `G4_diam`, `G4_isIntegral`, `G4_below_bound` |
| Problem 2.1 answered (by $G_4$) | `da_fonseca_saraiva_problem_2_1` |

In Lean, integrality is certified by data rather than by the general proof above:

- $P$ has pairwise orthogonal integer eigenvector columns, and $Q = P^{\mathsf T}$;
- $AP = P\,\mathrm{diag}(\lambda)$ and $P^{\mathsf T}P = \mathrm{diag}(d)$ are checked entrywise by `decide +kernel`;
- the radius bound is a kernel-checked breadth-first search.

The general-$p$ theorem, including $G_6$, is proved here and checked exactly in `verify.py`, not in Lean.
