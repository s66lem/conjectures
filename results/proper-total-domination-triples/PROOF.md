# Complete Characterization of Realizable Proper Total Domination Triples (Chartrand–Salehi–Zhang, `DML` 17, 2026, Problem 3.1)

## 1. Problem Statement

Let $G = (V, E)$ be a finite simple connected graph without isolated vertices. A subset $S \subseteq V$ is a **total dominating set** (TD set) of $G$ if $\sigma_S(v) := |N_G(v) \cap S| \ge 1$ for every $v \in V$. It is a **proper total dominating set** (pt-dominating set) if in addition $\sigma_S(u) \neq \sigma_S(v)$ for every edge $uv \in E$. Let:
- $\gamma_t(G)$ be the minimum cardinality of a total dominating set of $G$;
- $\gamma_{pt}(G)$ and $\Gamma_{pt}(G)$ be the minimum and maximum cardinalities of a pt-dominating set of $G$ (when one exists).

A triple $(a, b, c)$ of integers with $2 \le a \le b \le c$ is **realizable** if there exists a connected graph $G$ with $(\gamma_t(G), \gamma_{pt}(G), \Gamma_{pt}(G)) = (a, b, c)$.

In *Realizability in Proper Total Domination in Graphs* (*Discrete Mathematics Letters* **17** (2026), 37–44, DOI `10.47443/dml.2026.029`), G. Chartrand, E. Salehi, and P. Zhang recall Theorem 1.3 (that $(\gamma_t, \gamma_{pt}) = (a, b)$ is realizable if and only if either $a \in \{2, 3, 4\}$ and $b \ge a + 1$, or $5 \le a \le b$), realize all triples with $a = 2$ ($3 \le b \le c$), $a \in \{3, 4\}$ outside four exceptional triples, and $a \ge 5$ with $b \ge 2a - 1$, and ask:

> **Problem 3.1 (Chartrand–Salehi–Zhang, 2026).** Does there exist a triple $a, b, c$ with $(a, b, c) \in \{(3, 4, 4), (3, 4, 5), (4, 5, 5), (4, 5, 6)\}$ or $5 \le a \le b \le 2a - 2$ ($b \le c$) that is not realizable?

## 2. Main Theorem

**Theorem.** *The answer to Problem 3.1 is **No**: every triple in $\{(3, 4, 4), (3, 4, 5), (4, 5, 5), (4, 5, 6)\}$ and every triple $(a, b, c)$ with $5 \le a \le b \le c$ is realizable by a connected graph. Combined with Theorem 1.3 and Section 3 of Chartrand–Salehi–Zhang (2026), a triple $(a, b, c)$ with $2 \le a \le b \le c$ is realizable if and only if either $2 \le a \le 4$ and $b \ge a + 1$, or $a \ge 5$.*

## 3. Preliminary Lemmas

A **support** is a vertex adjacent to a leaf (degree-$1$ vertex). A **blade** attached to a vertex $h$ is a pair of adjacent vertices $\{u, w\}$ with $N(u) = \{w, h\}$ and $N(w) = \{u, h\}$.

- **Lemma 1 (Support lemma).** Every total dominating set $S$ contains every support vertex (since a leaf has only one neighbor).
- **Lemma 2 (Blade lemma).** Let $\{u, w\}$ be a blade at $h$, and let $S$ be any pt-dominating set. Then $h \in S$ and $|S \cap \{u, w\}| = 1$.
  - *Proof.* If $S \cap \{u, w\} = \emptyset$, then $\sigma_S(u) = \sigma_S(w) = [h \in S]$, contradicting $uw \in E$. If $\{u, w\} \subseteq S$, then again $\sigma_S(u) = \sigma_S(w) = 1 + [h \in S]$, contradicting $uw \in E$. Thus $|S \cap \{u, w\}| = 1$; say $u \in S$ and $w \notin S$. Then $\sigma_S(u) = [h \in S] \ge 1$ forces $h \in S$, yielding $\sigma_S(u) = 1$ and $\sigma_S(w) = 2$. $\square$

For a leaf $\ell_v$ attached to $v$, write $\lambda_v = [\ell_v \in S] \in \{0, 1\}$. Every leaf has $\sigma_S(\ell_v) = 1$ whenever its support lies in $S$.

## 4. Explicit Witnesses for the Four Exceptional Triples

Exhaustive $2^n$ enumeration (and Lean 4 kernel verification) certifies that the following four connected graphs realize the four exceptional triples:

| Triple | Order | Edges |
|---|---|---|
| $(3, 4, 4)$ | $8$ | $04, 14, 24, 05, 15, 35, 06, 26, 36, 07, 47, 57, 67$ |
| $(3, 4, 5)$ | $9$ | $04, 14, 05, 25, 06, 16, 26, 07, 37, 47, 57, 08, 38, 48, 58, 68$ |
| $(4, 5, 5)$ | $8$ | $04, 15, 06, 16, 26, 07, 17, 37, 67$ |
| $(4, 5, 6)$ | $8$ | $04, 14, 05, 25, 16, 26, 36, 37, 47, 57$ |

## 5. Infinite Families Realizing All Triples with $5 \le a \le b \le c$

Each construction starts from a complete bipartite core $K_{k-1, k}$ ($k \ge 3$) with parts $A = \{x_1, \dots, x_{k-1}\}$ and $B = \{m_1, \dots, m_k\}$, plus auxiliary vertices $t$ and $z$ (or $w$).

### 5.1. Odd Rigid Triples $(2k - 1, 2k - 1, 2k - 1)$ ($k \ge 3$): Family $O(k)$

Let $F = A \cup B$ ($|F| = 2k - 1$), attach one leaf $\ell_v$ to every $v \in F$, add $t$ with $N(t) = B$, and add $z$ with $N(z) = A \cup \{m_1, m_2\}$. The graph $O(k)$ is connected of order $4k$.

- **$\gamma_t(O(k)) = 2k - 1$:** By Lemma 1, $F \subseteq S$ for every TD set $S$. Conversely, $F$ is a TD set (each $x \in A$ sees $B$, each $m \in B$ sees $A$, $t$ sees $B$, $z$ sees $A$, and each leaf sees its support).
- **Unique pt-dominating set $S = F$:** Let $S$ be any pt-dominating set, so $F \subseteq S$. Set $\tau = [t \in S]$ and $\zeta = [z \in S]$. Since $N(t), N(z) \subseteq F$, we have $\sigma_S(t) = k$ and $\sigma_S(z) = k + 1$. For $x \in A$, $\sigma_S(x) = k + \lambda_x + \zeta$; for $m \in B$, $\sigma_S(m) = k - 1 + \lambda_m + \tau + \zeta \cdot [m \in \{m_1, m_2\}]$.
  - Since $x z \in E$, $k + \lambda_x + \zeta \neq k + 1$, forcing $\lambda_x = \zeta$ for all $x \in A$.
  - If $\zeta = 1$, then $\sigma_S(x_1) = k + 2$ and $\sigma_S(m_1) = k + \lambda_{m_1} + \tau$. Since $m_1$ is adjacent to $t$ ($\sigma = k$), $z$ ($\sigma = k + 1$), and $x_1$ ($\sigma = k + 2$), no choice of $\lambda_{m_1}, \tau \in \{0, 1\}$ avoids $\{k, k + 1, k + 2\}$ — contradiction.
  - Thus $\zeta = 0$ and $\lambda_x = 0$ for all $x \in A$, giving $\sigma_S(x) = k$. Every $m \in B$ is adjacent to $t$ ($\sigma = k$), so $k - 1 + \lambda_m + \tau \neq k$, forcing $\lambda_m = \tau$. Since $m_1 z \in E$, $k - 1 + 2\tau \neq k + 1$, forcing $\tau = 0$ and hence $\lambda_m = 0$ for all $m \in B$.
  - Therefore $S = F$. Checking $S = F$ directly gives $\sigma_F(x) = k$, $\sigma_F(m) = k - 1$, $\sigma_F(t) = k$, $\sigma_F(z) = k + 1$, and $\sigma_F(\ell_v) = 1 < 2 \le k - 1$, with no adjacent vertices sharing a value. Hence $\gamma_{pt} = \Gamma_{pt} = 2k - 1$.

### 5.2. Odd Non-Rigid Triples $(2k - 1, 2k - 1 + p, 2k - 1 + p + q)$ ($k \ge 3$, $p + q \ge 1$): Family $H(k, p, q)$

Start from $K_{k-1, k}$ ($k \ge 3$). Let $F_0 = (A \setminus \{x_1\}) \cup B$ ($|F_0| = 2k - 2$), attach one leaf to every vertex of $F_0$, add $t$ with $N(t) = B$ and $w$ with $N(w) = (A \setminus \{x_1\}) \cup \{m_1, m_2, m_3\}$, and attach $p$ blades and $q$ leaves to $x_1$.

- **$\gamma_t = 2k - 1$:** By Lemma 1, $F_0 \subseteq S$ for every TD set $S$. Since the blades and leaves at $x_1$ have no neighbor in $F_0$, $|S| \ge 2k - 1$. Conversely, $F_0 \cup \{x_1\}$ is a TD set (each blade vertex sees $x_1$, and $x_1$ sees $B$).
- **Exact pt-dominating sets:** Let $S$ be a pt-dominating set. Then $F_0 \subseteq S$ (Lemma 1), $x_1 \in S$ (Lemma 1 if $q \ge 1$, Lemma 2 if $p \ge 1$), and $S$ picks exactly one vertex from each of the $p$ blades (Lemma 2). Let $\tau = [t \in S]$, $\omega = [w \in S]$, $W = \{m_1, m_2, m_3\}$, and $j \in \{0, \dots, q\}$ be the number of $x_1$'s leaves in $S$. Then $\sigma_S(t) = k$, $\sigma_S(w) = (k - 2) + 3 = k + 1$, $\sigma_S(x_i) = k + \lambda_{x_i} + \omega$ ($i \ge 2$), $\sigma_S(m) = k - 1 + \lambda_m + \tau + \omega \cdot [m \in W]$, and $\sigma_S(x_1) = k + p + j$.
  - Edge $x_i w$ ($i \ge 2$) forces $\lambda_{x_i} = \omega$.
  - For $m \in W$, edges $m t$ and $m w$ exclude $k, k + 1$, so $\lambda_m + \tau + \omega \in \{0, 3\}$.
  - If $\omega = 1$, then $\sigma_S(m_1) = k + 2 = \sigma_S(x_2)$ (since $k \ge 3 \implies x_2 \in A \setminus \{x_1\}$), contradicting $m_1 x_2 \in E$.
  - Hence $\omega = 0$, $\lambda_{x_i} = 0$ ($i \ge 2$), $\tau = 0$, and $\lambda_m = 0$ for $m \in W$. For $m \in B \setminus W$, edge $m t$ gives $k - 1 + \lambda_m \neq k$, so $\lambda_m = 0$.
  - Thus $S = F_0 \cup \{x_1\} \cup (\text{one vertex per blade}) \cup L$ where $L$ is any subset of the $q$ leaves of $x_1$. Every such $S$ is proper: $\sigma_S(x_1) = k + p + j \ge k \ge 3$ (adjacent only to $B$ with $\sigma = k - 1$, blade vertices with $\sigma \in \{1, 2\}$, and leaves with $\sigma = 1$), $\sigma_S(x_i) = k$, $\sigma_S(m) = k - 1$, $\sigma_S(t) = k$, $\sigma_S(w) = k + 1$. Therefore $\gamma_{pt} = 2k - 1 + p$ and $\Gamma_{pt} = 2k - 1 + p + q$.

### 5.3. Even Non-Rigid Triples $(2k, 2k + p, 2k + p + q)$ ($k \ge 3$, $p + q \ge 1$): Family $\mathrm{Ev}(k, p, q)$

Start from $K_{k-1, k}$ ($k \ge 3$) with $F = A \cup B$, attach one leaf to every vertex of $F$, add $t$ with $N(t) = B$ and $z$ with $N(z) = A \cup \{m_1, m_2, m_3\}$, and add a hub $h$ adjacent to $A \cup B \cup \{t\}$ (not $z$) carrying $p$ blades and $q$ leaves.

- **$\gamma_t = 2k$:** By Lemma 1, $F \subseteq S$; dominating the hub's blades/leaves requires at least one additional vertex, and $F \cup \{h\}$ is a TD set.
- **Exact pt-dominating sets:** Any pt-dominating set $S$ contains $F \cup \{h\}$ (Lemmas 1–2) and one vertex per blade. Here $\sigma_S(t) = k + 1$, $\sigma_S(z) = k + 2$, $\sigma_S(x) = k + 1 + \lambda_x + \zeta$, $\sigma_S(m) = k + \lambda_m + \tau + \zeta \cdot [m \in W]$, and $\sigma_S(h) = 2k - 1 + \tau + p + j$.
  - Edge $x z$ forces $\lambda_x = \zeta$; edges $m t, m z$ for $m \in W$ force $\lambda_m + \tau + \zeta \in \{0, 3\}$.
  - If $\zeta = 1$, then $\sigma_S(m_1) = k + 3 = \sigma_S(x_1)$, contradicting $m_1 x_1 \in E$.
  - Thus $\zeta = \tau = \lambda_x = \lambda_m = 0$ for all $x \in A, m \in B$, and $S = F \cup \{h\} \cup (\text{one vertex per blade}) \cup L$.
  - Every such $S$ is proper: $\sigma_S(h) = 2k - 1 + p + j \ge 2k - 1 \ge k + 2$ (adjacent only to $A, t$ with $\sigma = k + 1$, $B$ with $\sigma = k$, and blades/leaves with $\sigma \in \{1, 2\}$), and $\sigma_S(z) = k + 2$ is adjacent only to $A$ ($k + 1$) and $W$ ($k$). Hence $(\gamma_t, \gamma_{pt}, \Gamma_{pt}) = (2k, 2k + p, 2k + p + q)$.

### 5.4. Even Rigid Triples $(a, a, a)$ ($a \ge 6$ even)

- **Case $a \ge 10$ even ($a = 2k + 4$, $k \ge 3$): Family $J(3, k)$.** Take disjoint copies of $O(k_1)$ and $O(k_2)$ with $k_1 = 3$, $k_2 = k \ge 3$ (so $k_1 \neq k_2 + 1$) and join them by the single edge $t_1 z_2$.
  - $\gamma_t = |F_1| + |F_2| = (2k_1 - 1) + (2k_2 - 1) = 2k_1 + 2k_2 - 2 = a$ by Lemma 1, since $F_1 \cup F_2$ is a TD set.
  - For any pt-dominating set $S \supseteq F_1 \cup F_2$: $\sigma_S(z_1) = k_1 + 1$, $\sigma_S(t_2) = k_2$, $\sigma_S(t_1) = k_1 + \zeta_2$, and $\sigma_S(z_2) = k_2 + 1 + \tau_1$.
  - In Block 1: edge $x z_1$ forces $\lambda_x = \zeta_1$.
    - If $\zeta_1 = 0$, then $\sigma_S(m) = k_1 - 1 + \lambda_m + \tau_1$ avoids $\sigma_S(x) = k_1$ (hence $\lambda_m = \tau_1$), and also avoids $k_1 + 1$ (from $m_1 z_1$ when $\zeta_2 = 0$, or from $m_1 t_1$ when $\zeta_2 = 1$), forcing $\tau_1 = 0$.
    - If $\zeta_1 = 1$, then $\sigma_S(m_1) = k_1 + \lambda_{m_1} + \tau_1$ avoids $k_1 + 1$ ($z_1$) and $k_1 + 2$ ($x_1$), forcing $\lambda_{m_1} = \tau_1 = 0$.
  - Thus $\tau_1 = 0$ unconditionally, so $\sigma_S(z_2) = k_2 + 1$ and $\sigma_S(t_2) = k_2$. Applying the Theorem $O(k_2)$ proof verbatim to Block 2 forces all extras and leaves in Block 2 (including $\zeta_2$) to be $0$. Then $\sigma_S(t_1) = k_1$, so Theorem $O(k_1)$ forces all extras and leaves in Block 1 to be $0$.
  - Finally, for $S = F_1 \cup F_2$, the bridge $t_1 z_2$ joins $\sigma(t_1) = k_1 = 3$ and $\sigma(z_2) = k_2 + 1 \ge 4$, which differ. Hence $S = F_1 \cup F_2$ is the unique pt-dominating set, giving $(a, a, a)$.
- **Case $a = 6$ ($E_2$, order $15$):** $\mathrm{Ev}(3, 0, 1)$ plus one vertex $y$ adjacent to $A \cup B \cup \{t, h\}$. Direct verification over all $2^9 = 512$ supersets of the $6$-vertex support set $F \cup \{h\}$ proves $F \cup \{h\}$ is the unique pt-dominating set, giving $(6, 6, 6)$.
- **Case $a = 8$ ($R_8$, order $18$):** Core on $\{0, \dots, 7\}$ with edges $05, 15, 25, 06, 36, 46, 17, 27, 37, 47$, a pendant leaf at every vertex $0, \dots, 7$, plus $y_1 \sim \{0, 1, 5, 6\}$ and $y_2 \sim \{0, 1, 2, 5, 7\}$. Direct verification over all $2^{10} = 1024$ supersets of the $8$-vertex support set $\{0, \dots, 7\}$ proves $\{0, \dots, 7\}$ is the unique pt-dominating set, giving $(8, 8, 8)$. $\square$

## 6. Lean 4 Formalization

[`lean/Conjectures/ProperTotalDominationTriples.lean`](../../lean/Conjectures/ProperTotalDominationTriples.lean) formalizes the entire resolution of Problem 3.1—all four exceptional witnesses $(3, 4, 4), (3, 4, 5), (4, 5, 5), (4, 5, 6)$, the two small even rigid witnesses $E_2$ and $R_8$, and all four infinite families $O(k)$, $H(k, p, q)$, $\mathrm{Ev}(k, p, q)$, and $J(3, k)$—yielding a single universal theorem `problem_3_1_resolved` covering every triple in Problem 3.1 (and every $5 \le a \le b \le c$), using only standard axioms with zero `sorry`, `admit`, or `native_decide`.
