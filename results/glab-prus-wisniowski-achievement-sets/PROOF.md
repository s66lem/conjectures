# Complete Proof: Resolutions of Problems 23(i), 23(ii), and 34 of Głąb–Prus-Wiśniowski

This document presents the complete, self-contained proofs of all theorems formalized in `lean/Conjectures/GlabPrusWisniowskiAchievementSets.lean` (namespace `GlabPrusWisniowskiAchievementSets`).

---

## Part A: Problem 34 — Center of Distances Rigidity, Disproof, and Sharp Positive Contrast

For a subset $K \subseteq \mathbb{R}$, its center of distances is
$$\mathcal{C}(K) := \{\alpha \ge 0 : \forall x \in K,\ \exists y \in K,\ |x - y| = \alpha\}.$$

### A.1 Local Midpoint Convexity and Scale-$2r$ Convexity of $K^c$

**Lemma A.1 (`compl_midpoint_mem_of_Icc_subset`).** If $[0, r] \subseteq \mathcal{C}(K)$ and $y_1, y_2 \notin K$ satisfy $|y_1 - y_2| \le 2r$, then $(y_1 + y_2)/2 \notin K$.

*Proof.* Suppose $x := (y_1 + y_2)/2 \in K$. Put $\alpha := |y_1 - y_2|/2 \in [0, r] \subseteq \mathcal{C}(K)$. Then some $y \in K$ satisfies $|x - y| = \alpha$. Squaring gives $(x - y)^2 = ((y_1 - y_2)/2)^2$, which rearranges to $(y - y_1)(y - y_2) = 0$, forcing $y \in \{y_1, y_2\} \subseteq K^c$, contradiction. $\square$

**Lemma A.2 (`compl_Icc_subset_of_le_two_r`).** If $K \subseteq \mathbb{R}$ is closed, $[0, r] \subseteq \mathcal{C}(K)$, and $y_1, y_2 \notin K$ satisfy $y_1 < y_2$ and $y_2 - y_1 \le 2r$, then $[y_1, y_2] \subseteq K^c$.

*Proof.* Since $K^c$ is open, choose $\varepsilon > 0$ such that $y_1 + \eta \notin K$ and $y_2 + \eta \notin K$ whenever $|\eta| < \varepsilon$. By induction on $m \ge 0$, for every integer $0 \le j \le 2^m$ and every $|\eta| < \varepsilon$,
$$y_1 + \frac{j}{2^m}(y_2 - y_1) + \eta \notin K.$$
The base $m = 0$ holds by choice of $\varepsilon$. In the step $m \to m + 1$, even $j = 2k$ reduces to level $m$; for odd $j = 2k + 1$ with $k + 1 \le 2^m$, the point is the midpoint of $z_1 = y_1 + \frac{k}{2^m}(y_2 - y_1) + \eta \notin K$ and $z_2 = y_1 + \frac{k+1}{2^m}(y_2 - y_1) + \eta \notin K$, which satisfy $|z_1 - z_2| = 2^{-m}(y_2 - y_1) \le 2r$, so Lemma A.1 applies.

Pick $m \in \mathbb{N}$ with $(y_2 - y_1)/2^m < \varepsilon$. For any $x \in [y_1, y_2]$, set $j := \lfloor \frac{x - y_1}{y_2 - y_1} 2^m \rfloor \le 2^m$ and $\eta := x - (y_1 + \frac{j}{2^m}(y_2 - y_1))$. Then $0 \le \eta < (y_2 - y_1)/2^m < \varepsilon$, yielding $x \notin K$. $\square$

### A.2 Finite Decomposition into Closed Intervals of Width $\ge 2r$

**Proposition A.3 (`compact_eq_biUnion_Icc_of_Icc_subset`).** If $K \subseteq \mathbb{R}$ is nonempty and compact, $r > 0$, and $[0, r] \subseteq \mathcal{C}(K)$, then there exist $N \in \mathbb{N}$ and $u, v : \mathrm{Fin}\,N \to \mathbb{R}$ with $2r \le v_i - u_i$, $v_i < u_j$ for $i < j$, and $K = \bigcup_i [u_i, v_i]$.

*Proof.* Put $M := \sup K$. By induction on $n \in \mathbb{N}$, we show that for every $a \in \mathbb{R}$ satisfying $M - a < 2nr$ and $(a - \delta, a) \subseteq K^c$ for some $\delta > 0$, the set $K \cap [a, \infty)$ is a finite union of pairwise separated closed intervals $[u_i, v_i] \subseteq [a, \infty)$ of length $\ge 2r$.

- **Base $n = 0$:** $M < a$, so $K \cap [a, \infty) = \emptyset$.
- **Step $n \to n + 1$:** If $K \cap [a, \infty) = \emptyset$, take $N = 0$. Otherwise set $m := \inf(K \cap [a, \infty)) \in K$, so $(m - \delta', m) \subseteq K^c$ for some $\delta' > 0$ ($\delta$ if $m = a$, or $m - a$ if $m > a$). Set
  $$v_0 := \sup \{x \in [m, M] : [m, x] \subseteq K\}.$$
  Closedness of $K$ gives $[m, v_0] \subseteq K$, and for every $w > v_0$ there exists $y \in (v_0, w) \setminus K$.
  1. *Width $\ge 2r$:* If $v_0 - m < 2r$, set $\varepsilon := \min(\delta'/2, (2r - (v_0 - m))/4) > 0$. Then $y_1 := m - \varepsilon \notin K$ and some $y_2 \in (v_0, v_0 + \varepsilon) \setminus K$ satisfies $y_2 - y_1 < 2r$. Lemma A.2 forces $[y_1, y_2] \subseteq K^c$, contradicting $m \in K$.
  2. *Next interval separation:* If $K \cap (v_0, \infty) = \emptyset$, then $K \cap [a, \infty) = [m, v_0]$. Otherwise put $u_1 := \inf(K \cap (v_0, \infty)) \ge v_0$. If $u_1 = v_0$, choose $y_1 \in (v_0, v_0 + r) \setminus K$, then $w \in K \cap (v_0, y_1)$, then $y_0 \in (v_0, w) \setminus K$; Lemma A.2 on $[y_0, y_1]$ (length $< r < 2r$) contradicts $w \in K$. Thus $v_0 < u_1$, $(v_0, u_1) \subseteq K^c$, and $M - u_1 < M - v_0 \le (M - a) - 2r < 2nr$. Applying the induction hypothesis at $u_1$ and prepending $[m, v_0]$ completes the step.

Applying this to $a = \inf K$ with $\delta = 1$ and $n > (M - \inf K)/(2r)$ yields the proposition. $\square$

### A.3 Finiteness of Connected Components of $\mathcal{C}(K)$

**Lemma A.4 (Interval Covering Criterion).** For $a < b$ and finitely many closed intervals $[L_k, R_k]$, we have $[a, b] \subseteq \bigcup_k [L_k, R_k]$ if and only if (i) $\exists k,\ L_k \le a < R_k$, and (ii) $\forall k_1,\ a < R_{k_1} < b \implies \exists k_2,\ L_{k_2} \le R_{k_1} < R_{k_2}$.

*Proof.* Set $U := \bigcup_k [L_k, R_k]$. If $[a, b] \subseteq U$ and $c \in [a, b)$, pick $\varepsilon > 0$ smaller than $b - c$ and every positive $L_k - c$; then $c + \varepsilon/2 \in U$ yields $k$ with $L_k \le c < R_k$, giving (i) and (ii). Conversely, assuming (i) and (ii), if $D := [a, b] \setminus U$ is nonempty, let $t := \inf D$. Then $[a, t) \subseteq U$, (i) forces $a < t$, and closedness of $U$ forces $t < b$. Every $k$ with $L_k \le t$ must satisfy $R_k \le t$ (else $[a, \min(b, R_k)) \subseteq U$ contradicts $t = \inf D$). Choosing $\varepsilon > 0$ smaller than $t - a$ and every positive $t - R_k$, the point $t - \varepsilon/2 \in U$ lies in some $[L_{k_1}, R_{k_1}]$, forcing $R_{k_1} = t \in (a, b)$; applying (ii) gives $k_2$ with $L_{k_2} \le t < R_{k_2}$, contradiction. $\square$

**Theorem A.5 (`centerOfDistances_rigidity`).** Let $K \subseteq \mathbb{R}$ be nonempty and compact with $[0, r] \subseteq \mathcal{C}(K)$ ($r > 0$). Then $K = \bigcup_{i=0}^{N-1} [u_i, v_i]$ as in Proposition A.3 and `ConnectedComponents (centerOfDistances K)` is finite.

*Proof.* Let $P := \{u_i, v_i : 0 \le i < N\}$ and define the finite critical set
$$E := \{0\} \cup \{|p - q| : p, q \in P\} \cup \{|p - q|/2 : p, q \in P\}.$$
For $\alpha \ge 0$, $\alpha \in \mathcal{C}(K) \iff \forall i,\ [u_i, v_i] \subseteq \bigcup_j ([u_j - \alpha, v_j - \alpha] \cup [u_j + \alpha, v_j + \alpha])$. By Lemma A.4, this is determined solely by comparisons between affine functions $p + s\alpha$ ($p \in P$, $s \in \{-1, 0, 1\}$), whose truth values are constant on each open cell of $E$. Defining $\mathrm{tag}(x) := (|\{e \in E : e < x\}|, \mathbf{1}_{x \in E}) \in \{0, \dots, |E|\} \times \{0, 1\}$, any two points $x, y \in \mathcal{C}(K)$ with $\mathrm{tag}(x) = \mathrm{tag}(y)$ either coincide (if in $E$) or lie in the same open cell of $E$, so $[\min(x, y), \max(x, y)] \subseteq \mathcal{C}(K)$ connects them. Hence each of the finitely many $\mathrm{tag}$-fibers maps to at most one connected component of $\mathcal{C}(K)$. $\square$

**Corollary A.6 (`problem34_disproof`).** Let $C := [0, 1] \cup \{2\} \cup \{2 + 1/(n + 1) : n \in \mathbb{N}\}$. Then $C$ is compact with $0 \in C \subseteq [0, \infty)$, and no compact $K \subseteq \mathbb{R}$ satisfies $\mathcal{C}(K) = C$.

*Proof.* Compactness follows from $2 + 1/(n+1) \to 2$. If $\mathcal{C}(K) = C$ with $K$ compact, then $K \neq \emptyset$ (as $\mathcal{C}(\emptyset) = [0, \infty)$) and $[0, 1] \subseteq \mathcal{C}(K)$, so Theorem A.5 forces `ConnectedComponents C` to be finite. Yet for every $m < n$, $2 + 1/(m + 3/2) \notin C$ separates $2 + 1/(n+1)$ from $2 + 1/(m+1)$, giving infinitely many connected components. $\square$

**Theorem A.7 (`problem34_positive_contrast`).** For any $M > 0$ and compact $C \subseteq \{0\} \cup [M/2, M]$ with $0, M \in C$, the compact set $K := C \cup [M, 3M] \cup (4M - C) \cup [100M, 102M] \cup [250M, 252M]$ satisfies $\mathcal{C}(K) = C$.

*Proof.* Every $\alpha \in C$ is realized at every $x \in K$ by $x$, $x + \alpha$, or $x - \alpha$ in the appropriate block. Conversely, for $\alpha \in \mathcal{C}(K)$, testing $x \in \{2M, 101M, 251M\}$ intersects three disjoint-above-$M$ distance sets to force $\alpha \le M$, and testing $x = 0 \in K$ gives $\alpha \in K \cap [0, M] = C$. $\square$

---

## Part B: Shared Telescoping Block Framework and Problem 23

Given positive integer block entries $b_{k, j}$ ($0 \le j < \ell_k$) with total sum $S_k = \sum_{j} b_{k, j}$, positive scales $s_k \to 0$ with $s_0 = 1$, $s_{k+1} \le \frac{1}{12} s_k$, and telescoping identity $S_k s_{k+1} = \frac{3}{2}(s_k - s_{k+1})$, let $\mathbf{x}$ be the concatenated positive series with entries $b_{k,j} s_{k+1}$ and let $\Sigma_k$ be the subset-sum set of block $k$. The achievement set $E(\mathbf{x})$ is compact (`isCompact_achievementSet`, continuous image of $\{0,1\}^{\mathbb{N}}$) and equals the $0$-th tail set $E_0$, where $E_k := \{\sum_{j=0}^{\infty} c_j s_{k+j+1} : c_j \in \Sigma_{k+j}\} \subseteq [0, \frac{3}{2} s_k]$.

Whenever $0 < \mathrm{lo}_k \le \mathrm{hi}_k$ satisfy $\mathrm{lo}_k + \mathrm{hi}_k = S_k$, $\{\mathrm{lo}_k, \dots, \mathrm{hi}_k\} \subseteq \Sigma_k$, and $\alpha_k := \sum_{j=0}^{\infty} \mathrm{lo}_{k+j} s_{k+j+1} < \frac{1}{4} s_k$:
1. **Constructive interval inclusion (`blockTailSet_Icc_subset`):** $I_k := [\alpha_k, \frac{3}{2} s_k - \alpha_k] \subseteq E_k$ for all $k$, via the greedy digits $c_j := \min(\mathrm{hi}_{k+j}, \lfloor (y_j - \alpha_{k+j+1})/s_{k+j+1} \rfloor)$.
2. **Regular closedness (`blockTailSet_closure_interior`):** For any $y = \sum_{j=0}^{\infty} c_j s_{j+1} \in E_0$, the points $p_k + \frac{3}{4} s_k$ (with $p_k = \sum_{j < k} c_j s_{j+1}$) lie in $\mathrm{int}(E_0)$ and converge to $y$, giving $\overline{\mathrm{int}(E_0)} = E_0$.
3. **Infinitely many disjoint open gaps (`blockTailSet_gaps`):** If $0, 2 \in \Sigma_k$ and $1 \notin \Sigma_k$ for all $k$, then $(\frac{3}{2} s_{k+1}, 2 s_{k+1}) \subseteq E_0^c$ separates $0 \in E_0$ from $2 s_{k+1} \in E_0$, and $2 s_{k+2} < \frac{3}{2} s_{k+1}$.

### B.1 Problem 23(ii): Achievable Cantorval with $\dim_{\mathrm{H}}(\mathrm{Fr}\,E) = 0$ (`problem23_dim_zero`)

Take $m_k = 2^{k+2}$, block $B_k^{(0)} = (3^{m_k}, 2^{m_k})$ (total sum $5 m_k$), and $s_{k+1} = \frac{3}{10 m_k + 3} s_k$.
- **Sumset:** $\Sigma_k = \{0\} \cup \{2, \dots, 5m_k - 2\} \cup \{5m_k\}$, with $\mathrm{lo}_k = 2$, $\mathrm{hi}_k = 5m_k - 2$, $s_{k+1} \le \frac{1}{14} s_k$, and $\alpha_k \le \frac{2}{13} s_k < \frac{1}{4} s_k$. The shared framework gives all Cantorval properties.
- **4-branch boundary recursion (`frontier_tailSet0_step`):** Any $x \in \mathrm{Fr}(E_k) = E_k \setminus \mathrm{int}(E_k)$ writes as $x = d s_{k+1} + y$ with $d \in \Sigma_k$ and $y \in \mathrm{Fr}(E_{k+1})$. If $3 \le d \le 5m_k - 3$, then $\alpha_{k+1} < \frac{1}{4} s_{k+1}$ forces $x \in (\alpha_k, \frac{3}{2} s_k - \alpha_k) \subseteq \mathrm{int}(E_k)$, contradiction. Hence $d \in \{0, 2, 5m_k - 2, 5m_k\}$.
- **Zero Hausdorff dimension:** Inductively, $\mathrm{Fr}(E_0)$ is covered by $4^k$ closed intervals of diameter $\frac{3}{2} s_k$. Since $s_{j+1} \le 2^{-(j+3)} s_j$, we have $s_k \le 2^{-k(k+5)/2}$, so for every $t > 0$, $4^k (\frac{3}{2} s_k)^t \to 0$, yielding $\mathcal{H}^t(\mathrm{Fr}\,E_0) = 0$ and hence $\dim_{\mathrm{H}}(\mathrm{Fr}\,E_0) = 0$.

### B.2 Problem 23(i): Achievable Cantorval with $\dim_{\mathrm{H}}(\mathrm{Fr}\,E) = 1$ (`problem23_dim_one`)

Take block $B_k^{(1)} = (2, 4, \dots, 2^{k+3}, 2^{k+1} + 1)$ (total sum $S_k = 9 \cdot 2^{k+1} - 1$) and $s_{k+1} = \frac{3}{18 \cdot 2^{k+1} + 1} s_k$.
- **Sumset (`mem_blockSums1_iff`):** $\Sigma_k = W_k^- \cup M_k \cup W_k^+$ where $M_k = \{2^{k+1}, \dots, 2^{k+4} - 1\}$ and $W_k = W_k^- \cup W_k^+$ has size $2^{k+1}$ with $|a - w| \ge 2$ for every $w \in W_k$ and $a \in \Sigma_k \setminus \{w\}$. With $\mathrm{lo}_k = 2^{k+1}$, $\mathrm{hi}_k = 2^{k+4} - 1$, $s_{k+1} \le \frac{1}{12} s_k$, and $2^{j+1} s_{j+1} \le \frac{1}{6} s_j$, we get $\alpha_k \le \frac{2}{11} s_k < \frac{1}{4} s_k$. The shared framework gives all Cantorval properties.
- **Embedded Moran Cantor set (`moranSet_subset_frontier`):** Let $\Lambda = \{\sum_{j=0}^{\infty} d_j s_{j+1} : d_j \in W_j\}$. Then $\Lambda$ is compact (`moranSet_isCompact`) and $\Lambda \subseteq \mathrm{Fr}(E_0)$ because for every $x \in \Lambda$ and $k \ge 0$, the point $x_k + \frac{7}{4} s_{k+1}$ lies outside $E_0$ (by the separation $|c_m - d_m| \ge 2$ at the first differing index $m \le k$) and approaches $x$ as $k \to \infty$.
- **Discrete Frostman bound and $\dim_{\mathrm{H}}(\Lambda) = 1$ (`discrete_frostman_bound`, `moranSet_hausdorffMeasure_ne_zero`):** For any $K \ge 1$ and bounded nonempty $V \subseteq \mathbb{R}$ with $\frac{3}{2} s_K \le r := \mathrm{diam}(V) < \frac{3}{2}$, choose the least $k \le K$ with $\frac{3}{2} s_k \le r$. Distinct level-$k$ Moran cylinders are separated by $\ge \frac{1}{2} s_k$, which yields both $\mu_K(V) \le 2 / N_{k-1}$ and $\mu_K(V) \le (2r / s_k) / N_k$ where $N_k = 2^{k(k+1)/2}$ and $\mu_K(V) = N_K^{-1} |\{\mathbf{d} \in \mathrm{MoranCode}\,K : x(\mathbf{d}) \in V\}|$. For any $t \in (0, 1)$, interpolating via $\mu_K(V) = \mu_K(V)^{1-t} \mu_K(V)^t$ and $s_k 2^k \ge (3/19)^k N_{k-1}^{-1}$ gives $\mu_K(V) \le C_t r^t$ with $C_t$ independent of $k$ and $K$. Thickening any countable cover $(U_n)$ of $\Lambda$ (with $\mathrm{diam}(U_n) \le 1$) to open sets $V_n$, extracting a finite subcover by compactness of $\Lambda$, and choosing $K$ with $\frac{3}{2} s_K \le \min_{n \in F} \mathrm{diam}(V_n)$ yields $\sum \mathrm{diam}(U_n)^t \ge C_t^{-1}$. Thus $\mathcal{H}^t(\Lambda) > 0$ for all $t \in (0, 1)$, so $1 \le \dim_{\mathrm{H}}(\Lambda) \le \dim_{\mathrm{H}}(\mathrm{Fr}\,E_0) \le \dim_{\mathrm{H}}(\mathbb{R}) = 1$. $\blacksquare$
