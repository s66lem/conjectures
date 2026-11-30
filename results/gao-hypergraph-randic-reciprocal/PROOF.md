# Proof: Conjecture 5.1(2) of Gao is false for every $k \ge 2$

## Setting

W. Gao, *On the Sum of the Randić Index and the Reciprocal Randić Index of Uniform Hypergraphs*, *Discrete Math. Lett.* **17** (2026) 7–14, doi:10.47443/dml.2025.164. For a $k$-uniform hypergraph $H$ with degrees $d_v$ and $P_e = \prod_{v \in e} d_v$, eq. (1)–(2) give

$$(R+RR)(H) = \sum_{e \in E(H)} \Bigl(\sqrt{P_e} + \frac{1}{\sqrt{P_e}}\Bigr).$$

**Conjecture 5.1(2).** If $\binom{n}{k} < m < \binom{n+1}{k}$, a connected $k$-uniform hypergraph with $m$ edges that maximises $R+RR$ has $n+1$ vertices and satisfies $|d(v_1) - d(v_2)| \le 1$ for all $v_1, v_2$ ("almost regular").

## Theorem

Fix $k \ge 2$, $n \ge k+1$, and let $M = \binom{n}{k}$, $m = M+1$, $D = \binom{n-1}{k-1}$. Then $\binom nk < m < \binom{n+1}k$ and $m \ge 3$. Let $G^*$ be $K_n^{(k)}$ on $\{0,\dots,n-1\}$ plus the edge $f = \{0,\dots,k-2,n\}$. Then $G^*$ is connected, has $n+1$ vertices and $m$ edges, and is not almost regular: $d(n) = 1$ and $d(0) = D+1 \ge 3$. Every almost-regular $k$-uniform $H$ on $n+1$ vertices with $m$ edges satisfies $(R+RR)(H) < (R+RR)(G^*)$.

**Corollary.** No maximiser satisfies the conclusion of Part (2). A maximiser $H$ with $n+1$ vertices that is almost regular would give $(R+RR)(H) < (R+RR)(G^*) \le (R+RR)(H)$. Maximisers exist because a connected hypergraph with $m$ edges has at most $1+(k-1)m$ vertices, so there are finitely many isomorphism classes. Part (2) is therefore false for every $k \ge 2$ and $n \ge k+1$. The smallest instance is $k=2$, $m=4$, $n=3$, where $G^*$ is the paw.

## Proof

Write $N = n+1$ and $S = km$. Double counting gives $\sum_v d_v = S$, and $kM = nD$, so $S = nD + k$.

**Degree window.** Let $H$ be almost regular. For any vertex $v$, every $d_w \ge d_v - 1$ and $d_v > d_v - 1$, so $N d_v < S + N$. Every $d_w \le d_v + 1$ and $d_v < d_v + 1$, so $S < N(d_v+1)$. These two inequalities give all the degree bounds below.

**Lemma 1 (upper bounds for $H$).**
1. If $a \le d_v \le b$ for every $v$, with $a \ge 1$, then $\sqrt{a}^{\,k} \le \sqrt{P_e} \le \sqrt{b}^{\,k}$, so $(R+RR)(H) \le m(\sqrt b^{\,k} + \sqrt a^{\,-k})$.
2. For $k=2$ with all $d_v \ge 1$, AM–GM gives $\sqrt{d_a d_b} \le (d_a+d_b)/2$ and $1/\sqrt{d_a d_b} \le (1/d_a + 1/d_b)/2$. Summing over edges gives $(R+RR)(H) \le \frac12 \sum_v (d_v^2 + 1)$.

**Lemma 2 (lower bound for $G^*$).** Let $X = \{0,\dots,k-2\}$. The degrees of $G^*$ are $D+1$ on $X$, $D$ on the other vertices $< n$, and $1$ at $n$. Put $s = \sqrt D$, $t = \sqrt{D+1}$, and $\delta_v = t-s$ for $v \in X$, $\delta_v = 0$ otherwise. By induction on $|e|$, $s\prod_{v\in e}(s+\delta_v) \ge s^{|e|+1} + s^{|e|}\sum_{v \in e}\delta_v$. Each vertex of $X$ lies in $D$ edges of $K_n^{(k)}$, so $\sum_{e}\sum_{v\in e}\delta_v = (k-1)D(t-s)$. Each $P_e \le (D+1)^k$, $\sqrt{P_f} = t^{k-1}$, and therefore

$$s\,(R+RR)(G^*) \ge M s^{k+1} + (k-1)D s^k (t-s) + s\bigl(t^{k-1} + M t^{-k} + t^{1-k}\bigr) =: L.$$

**Case $k = 2$.** Here $D = n-1 \ge 2$, $2M = (D+1)D$, and the degree window forces $d_v \in \{D-1, D\}$. So $d_v^2 + 1 = (2D-1)d_v - (D(D-1)-1)$, and Lemma 1.2 gives $(R+RR)(H) \le (D^3+6D)/2$. With $p = st = \sqrt{D(D+1)}$, $L = s\bigl(MD + Dp - D^2 + t + D/2 + 1/t\bigr)$. From $p^2 = D^2 + D$ and $D - \tfrac12 \le p \le D + \tfrac12$ we get $(p - D + \tfrac12)(D + \tfrac12 - p) \ge 0$, i.e. $Dp \ge D(D+\tfrac12) - \tfrac18$. Hence

$$\frac{L}{s} - \frac{D^3+6D}{2} \ge \frac{(D-2)^2}{2} - \frac{17}{8} + t + \frac1t.$$

For $D = 2$, $t = \sqrt3$ and $t + 1/t = 4t/3 > 2.3$. For $D \ge 3$, $t \ge 2$. In both cases the right side is positive.

**Case $n = k+1$.** Here $D = k$, $M = k+1$, $S = k(k+2) = Nk$, and the degree window forces every $d_v = k$. So $(R+RR)(H) = (k+2)(X + X^{-1})$ with $X = s^k$, $X^2 = k^k$.
- $k \ge 4$. From $(4k+1)^2(k+1) - (4k+3)^2 k = 1$ we get $2s \le (4k+1)(t-s)$. With $c = 2k^2 - 6k - 1 \ge 1$ and $X^2 \ge k^4 \ge (4k+1)(k+2)$ we get $(4k+1)(k+2)X^{-1} \le Xc$. Then
  $(4k+1)\bigl(sX + (k+2)sX^{-1}\bigr) \le sX(4k+1+c) = 2sXk(k-1) \le (4k+1)(t-s)Xk(k-1)$,
  so $sX + (k+2)sX^{-1} \le X(t-s)k(k-1)$. Since $s\,t^{k-1} > 0$, this gives $s(k+2)(X+X^{-1}) < L$.
- $k = 3$. Here $t = 2$, $L = 4s^4 + 6s^3(2-s) + \tfrac{19}4 s = \tfrac{163}4 s - 18 > 52$, while $s(R+RR)(H) = 5(s^4 + s/s^3) = 45 + 5/3$.

**Case $(k,n) = (3,5)$.** $D = 6$, $M = 10$, degrees in $[5,6]$. With $s = \sqrt6$, $t = \sqrt7$, $u = \sqrt5$: $L \ge 72st + 7s - 72 \ge 411.7$, and $s(R+RR)(H) \le 11(s^4 + s/u^3) \le 396 + 11 \cdot 2.45/11 < 398.5$.

**Case $(k,n) = (4,6)$.** $D = 10$, $M = 15$, degrees in $[9,10]$. With $s = \sqrt{10}$, $t = \sqrt{11}$: $L \ge 3000t - 1500s + 11st > 5321$, and $s(R+RR)(H) \le 16(100s + s/81) < 5061$.

**Case $k \ge 3$, $n \ge k+2$, $(k,n) \notin \{(3,5),(4,6)\}$.** Then $D \ge n + k + 1$. The base cases are $\binom{k+1}{2} \ge 2k+3$ for $k \ge 5$, $\binom52 = 10$ and $\binom63 = 20$, and $D$ grows by at least $1$ with $n$. The degree window gives $1 \le d_v \le D-1$, so Lemma 1.1 gives $(R+RR)(H) \le (M+1)(a^k + 1)$ with $a = \sqrt{D-1}$. Write $k = j+2$ and $Y = s^j \ge 1$. Then $a^k \le (D-1)Y$ and $s^k = DY$. We claim $M \le Y(M-D+1)$:
- $j \ge 2$: $Y \ge s^2 = D$ and $D(M-D+1) - M = (D-1)(M-D) \ge 0$, using $M \ge D$, which follows from $kM = nD$.
- $j = 1$ ($k=3$, $n \ge 6$): $D(n-3)^2 \ge (n+4)(n-3)^2 \ge n^2$, so $s(n-3) \ge n$. With $3M = nD$ this gives $3s(M-D+1) \ge sD(n-3) \ge nD = 3M$.

Hence $(M+1)(a^k+1) \le MDY + 1$. On the other side, $L > Ms^{k+1} + s = s(MDY + 1)$, since $t^{k-1} \ge 1$ and $t^{1-k} > 0$. $\blacksquare$

## Lean theorem map

File: [`lean/Conjectures/GaoHypergraphRandicReciprocal.lean`](../../lean/Conjectures/GaoHypergraphRandicReciprocal.lean).

| Step | Lean |
|---|---|
| Definitions (1)–(2) | `UniformHypergraph`, `deg`, `edgeProd`, `primal`, `Connected`, `AlmostRegular`, `randicSum` |
| Graphs as 2-uniform hypergraphs | `ofGraph`, `toGraph`, `ofGraph_toGraph`, `toGraph_ofGraph`, `ofGraph_deg`, `ofGraph_card`, `ofGraph_randicSum` |
| Double counting, degree window | `sum_edges_sum`, `sum_deg`, `deg_bounds` |
| Lemma 1 | `randicSum_le_of_deg_bounds`, `randicSum_le_two` |
| $G^*$ | `Gstar`, `Gstar_edges`, `Gstar_deg_base`, `Gstar_deg_last`, `Gstar_card`, `Gstar_card_bounds`, `Gstar_connected`, `Gstar_not_almostRegular` |
| Lemma 2 | `prod_add_lower`, `lbExpr`, `Gstar_lower` |
| Cases | `final_two`, `final_regular`, `final_3_4`, `final_3_5`, `final_4_6`, `final_regime_one`, `regime_one`, `sqrt_gap` |
| Theorem | `randicSum_lt_Gstar`, `gao_conjecture_5_1_part2_false_all_k_n` |
| Corollary | `IsMaximizer`, `Conjecture51Part2`, `no_maximizer_satisfies_part2`, `conjecture51Part2_implies_no_maximizer` |
| Paw | `paw`, `pawGraph`, `paw_connected`, `paw_edges_card`, `paw_not_almostRegular`, `paw_randicSum_eq`, `paw_randicSum_gt`, `almostRegular_four_four_eq_ten`, `almostRegular_four_four_eq_ten_graph`, `gao_conjecture_5_1_part2_false_paw` |

The existence of a maximiser (finiteness up to isomorphism) is not formalised. The formal corollary states that no maximiser satisfies Part (2), and that Part (2) implies that no maximiser exists.
