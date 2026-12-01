# Complete Proof: NP-Completeness of Type-A and Type-B Vertex Orderings

This document gives the complete, self-contained proof resolving Zsolt Tuza's Problems 7.1 and 7.2 (*Open problems of the 32nd Workshop on Cycles and Colourings*, `arXiv:2411.10046v1`, Section 7; originally posed in Y. Caro and Z. Tuza, `arXiv:2408.04257`, Section 6.2). All graph-theoretic theorems, structural characterizations, gadget equivalences, Tovey `(2,1)`-CNF splitting, size and degree bounds, and the 18-vertex bipartite dichotomy witness are formally verified in [CaroTuzaOddOrderingComplexity.lean](../../lean/Conjectures/CaroTuzaOddOrderingComplexity.lean).

---

## 1. Definitions and Problem Statements

Let $G = (V, E)$ be a finite simple undirected graph on $n = |V|$ vertices. For a linear ordering $\pi = (v_1, \dots, v_n)$ of $V$ (equivalently a bijection $\pi : V \to \{0, \dots, n-1\}$), write $u <_\pi v$ when $\pi(u) < \pi(v)$, and define for each $v \in V$:
$$d^-_\pi(v) = |\{u \in N_G(v) : u <_\pi v\}|, \qquad d^+_\pi(v) = |\{u \in N_G(v) : v <_\pi u\}|.$$
Clearly $d^-_\pi(v) + d^+_\pi(v) = \deg_G(v)$. Let $V_{\mathrm{even}}(G) = \{v \in V : \deg_G(v) \equiv 0 \pmod 2\}$.

- **Type-A order (Odd-Majority Orientation, OMO):** for every $v \in V$, $d^-_\pi(v) = 0$ or $d^-_\pi(v)$ is odd.
- **Type-B order (Odd-Even Ordering, OEO):** for every $v \in V$, either $d^-_\pi(v) = 0$ or $d^-_\pi(v)$ is odd, or else $d^-_\pi(v)$ is even and $d^+_\pi(v) = 0$.
- **Tagged Type-A order:** given a tagged graph $(H, R)$ with $R \subseteq V(H)$, a linear ordering $\pi$ of $V(H)$ such that $d^-_\pi(v)$ is odd for every $v \in R$, and $d^-_\pi(u) \in \{0\} \cup (2\mathbb{Z}_{\ge 0} + 1)$ for every $u \in V(H) \setminus R$.

**Tuza's Problems 7.1 and 7.2 (`arXiv:2411.10046v1`, §7):**
- *Problem 7.1:* Can it be decided in polynomial time whether a graph $G$ admits a Type-A order, or a Type-B order?
- *Problem 7.2:* If a Type-A or Type-B order exists, can it be found in polynomial time?

---

## 2. Structural Characterizations

### Lemma 1 (Backward Odd-Peeling Characterization of Type-A Orders)
*A finite simple graph $G = (V, E)$ admits a Type-A order if and only if $G$ can be reduced to the empty graph by repeatedly deleting a vertex whose current degree is $0$ or odd.*

*(Lean 4: `hasTypeAOrder_iff_oddPeeling`)*

**Proof.**
($\Rightarrow$) Let $\pi = (v_1, \dots, v_n)$ be a Type-A order of $G$. For $k = n, n-1, \dots, 1$, the last remaining vertex $v_k$ in $G_k = G[\{v_1, \dots, v_k\}]$ has degree $\deg_{G_k}(v_k) = d^-_\pi(v_k) \in \{0, 1, 3, \dots\}$. Deleting $v_n, v_{n-1}, \dots, v_1$ in reverse order removes a vertex of degree $0$ or odd at every step.

($\Leftarrow$) Proceed by induction on the peeling sequence. The empty graph trivially admits a Type-A order. If $v \in V(G)$ has degree $0$ or odd in $G$ and $G - v$ has a Type-A order $\pi'$, placing $v$ after $\pi'$ leaves $d^-(u) = d^-_{\pi'}(u)$ unchanged for every $u \neq v$ and sets $d^-(v) = \deg_G(v) \in \{0, 1, 3, \dots\}$. $\square$

### Lemma 2 (Independent Even-Sink Characterization of Type-B Orders)
*A finite simple graph $G = (V, E)$ admits a Type-B order if and only if there exists an independent set $B \subseteq V_{\mathrm{even}}(G)$ such that $G - B$ admits a Type-A order.*

*(Lean 4: `hasTypeBOrder_iff_indepEvenSink`)*

**Proof.**
($\Rightarrow$) Let $\pi$ be a Type-B order of $G$ and define $B = \{v \in V(G) : d^-_\pi(v) > 0 \text{ is even}\}$. Every $v \in B$ fails the Type-A condition and therefore satisfies $d^+_\pi(v) = 0$.
- *Even degree:* $\deg_G(v) = d^-_\pi(v) + d^+_\pi(v) = d^-_\pi(v)$ is even for all $v \in B$.
- *Independence:* If $u, v \in B$ were adjacent with $u <_\pi v$, then $d^+_\pi(u) \ge 1$, contradicting $d^+_\pi(u) = 0$.
- *Type-A on $G - B$:* Let $\pi'$ be the restriction of $\pi$ to $V \setminus B$. No vertex $v \in B$ can precede a neighbor $u \in V \setminus B$ (else $d^+_\pi(v) \ge 1$), so $d^-_{\pi'}(u) = d^-_\pi(u)$ is $0$ or odd for every $u \in V \setminus B$.

($\Leftarrow$) Given an independent set $B \subseteq V_{\mathrm{even}}(G)$ and a Type-A order $\pi'$ of $G - B$, form $\pi$ by placing $\pi'$ first followed by $B$ in arbitrary order. For $u \in V \setminus B$, $d^-_\pi(u) = d^-_{\pi'}(u)$ is $0$ or odd. For $v \in B$, independence of $B$ implies all neighbors of $v$ lie in $V \setminus B$ and precede $v$, so $d^+_\pi(v) = 0$ and $d^-_\pi(v) = \deg_G(v)$ is even. $\square$

### Proposition (Every Bipartite Graph Admits a Type-B Order — Caro–Tuza Theorem 3.7(i))
*Every finite bipartite simple graph $G$ admits a Type-B order.*

*(Lean 4: `IsBipartite.hasTypeBOrder`)*

**Proof.**
Let $c : V(G) \to \{0, 1\}$ be a proper 2-coloring of $G$. Form $\pi$ by placing all color-$0$ vertices before all color-$1$ vertices. Every color-$0$ vertex has $d^-_\pi(v) = 0$, and every color-$1$ vertex has $d^+_\pi(v) = 0$ (hence either $d^-_\pi(v)$ is odd, or $d^-_\pi(v)$ is even with $d^+_\pi(v) = 0$). $\square$

---

## 3. Gadget Tagging Lemmas

### Lemma 3 (Pendant-$K_3$, Pendant-$C_4$, and Pendant-$K_4$)
Let $(H, R)$ be a tagged finite simple graph. Construct three simple graphs by attaching to each $v \in R$ a private set of fresh satellite vertices adjacent to nothing outside the gadget:
- $G_{K_3}(H, R)$: satellites $b_v, c_v$ forming a triangle $\{v, b_v, c_v\}$.
- $G_{C_4}(H, R)$: satellites $a_v, b_v, c_v$ forming a 4-cycle $(v, a_v, b_v, c_v)$.
- $G_{K_4}(H, R)$: satellites $a_v, b_v, c_v$ forming a 4-clique $\{v, a_v, b_v, c_v\}$.

Then:
1. $G_{K_3}(H, R)$ admits a Type-A order $\iff$ $(H, R)$ admits a Tagged Type-A order.
2. $G_{C_4}(H, R)$ admits a Type-A order $\iff$ $(H, R)$ admits a Tagged Type-A order. If $H$ is bipartite (resp. planar), then $G_{C_4}(H, R)$ is bipartite (resp. planar).
3. $G_{K_4}(H, R)$ admits a Type-A order $\iff$ $(H, R)$ admits a Tagged Type-A order. Moreover, if every untagged vertex $u \in V(H) \setminus R$ has odd degree in $H$, then every Type-B order of $G_{K_4}(H, R)$ is a Type-A order, so:
   $$G_{K_4}(H, R) \text{ admits a Type-B order} \iff G_{K_4}(H, R) \text{ admits a Type-A order} \iff (H, R) \text{ admits a Tagged Type-A order}.$$
   If $H$ is planar, then $G_{K_4}(H, R)$ is planar.

*(Lean 4: `hasTypeAOrder_pendantK3_iff`, `hasTypeAOrder_pendantC4_iff`, `isBipartite_pendantC4Graph`, `hasTypeAOrder_pendantK4_iff`, `isTypeBOrder_pendantK4_imp_isTypeAOrder`, `hasTypeBOrder_pendantK4_iff`)*

**Proof.**
**(1) Pendant-$K_3$:** In any Type-A order $\pi$ of $G_{K_3}(H, R)$, neither $b_v$ nor $c_v$ can appear last among $\{v, b_v, c_v\}$ (else its $d^-_\pi$ would equal $2$, positive even). Hence both $b_v, c_v$ precede $v$, giving $d^-_\pi(v) = d^-_{\pi_H}(v) + 2 \ge 2$, which forces $d^-_{\pi_H}(v)$ to be odd. Conversely, given a Tagged Type-A order $\pi_H$, placing all pairs $(b_v, c_v)$ ($v \in R$) before $\pi_H$ gives $d^-(b_v) = 0$, $d^-(c_v) = 1$, and $d^-(v) = d^-_{\pi_H}(v) + 2$ (odd).

**(2) Pendant-$C_4$:** Each satellite $a_v, b_v, c_v$ has degree $2$ inside the 4-cycle $C_v = (v, a_v, b_v, c_v)$ and no other neighbors. Whoever appears last in $C_v$ has both cycle neighbors preceding it ($d^- = 2$), so $v$ must appear last in $C_v$. Thus both $a_v$ and $c_v$ precede $v$, forcing $d^-_\pi(v) = d^-_{\pi_H}(v) + 2$ and hence $d^-_{\pi_H}(v)$ odd. Conversely, placing all triples $(b_v, a_v, c_v)$ ($v \in R$) before $\pi_H$ gives $d^-(b_v) = 0$, $d^-(a_v) = d^-(c_v) = 1$, and $d^-(v) = d^-_{\pi_H}(v) + 2$. Extending a proper 2-coloring $c$ of $H$ via $c(a_v) = c(c_v) = 1 - c(v)$ and $c(b_v) = c(v)$ preserves bipartiteness; drawing each 4-cycle inside an incident face preserves planarity.

**(3) Pendant-$K_4$:**
- *Type-A ($\Leftarrow$):* Place all pairs $(a_v, b_v)$ before $\pi_H$ ($d^-(a_v)=0$, $d^-(b_v)=1$), then $\pi_H$ ($d^-(v) = d^-_{\pi_H}(v) + 2$ odd for $v \in R$), then all $c_v$ at the end ($d^-(c_v) = 3$).
- *Type-A ($\Rightarrow$):* In $Q_v = \{v, a_v, b_v, c_v\}$, the third vertex in $\pi$ has exactly $2$ preceding neighbors in $Q_v$. None of $a_v, b_v, c_v$ can be third (else its $d^-_\pi = 2$), so $v$ is third, giving $d^-_\pi(v) = d^-_{\pi_H}(v) + 2$ and forcing $d^-_{\pi_H}(v)$ odd.
- *Type-B Locking:* Assume every $u \in V(H) \setminus R$ has odd degree in $H$, and let $\pi$ be any Type-B order of $G_{K_4}(H, R)$. Suppose for contradiction some $x$ fails the Type-A condition; then $d^+_\pi(x) = 0$ and $\deg_G(x) = d^-_\pi(x)$ is even.
  - $x \notin V(H) \setminus R$ because $\deg_G(u) = \deg_H(u)$ is odd.
  - $x \notin \{a_v, b_v, c_v\}$ because $\deg_G(s) = 3$ is odd.
  - If $x = v \in R$, then $d^+_\pi(v) = 0$ forces all three satellites $a_v, b_v, c_v$ to precede $v$. Letting $s^*$ be the last of $\{a_v, b_v, c_v\}$ in $\pi$, we obtain $d^-_\pi(s^*) = 2$ (positive even) and $d^+_\pi(s^*) = 1 > 0$, contradicting Type-B at $s^*$.
  Thus every Type-B order is a Type-A order. Drawing each $K_4$ with $v$ on the outer face inside an incident face preserves planarity. $\square$

---

## 4. CNF-to-Graph Reduction and Main Theorems

Let $\Phi = C_1 \wedge \dots \wedge C_m$ be a CNF formula with nonempty clauses $C_j = (\ell_{j,1} \vee \dots \vee \ell_{j, s_j})$ ($s_j \ge 1$) and $L = \sum_{j=1}^m s_j$ literal occurrences.

Construct the tagged graphs $(H(\Phi), R)$ and $(H_{\mathrm{bip}}(\Phi), R)$:
1. **Literal occurrences (untagged):** For each $(j, k)$, create $u_{j,k} \notin R$. Let $U = \{u_{j,k}\}$.
2. **Clause paths (tagged):** For each clause $j$, create a tagged clause path $W_j \subseteq R$ with edges $u_{j,k} w_{j,k}$:
   - in $H(\Phi)$: path $w_{j,1} - w_{j,2} - \dots - w_{j, s_j}$;
   - in $H_{\mathrm{bip}}(\Phi)$: subdivided path $w_{j,1} - z_{j,1} - w_{j,2} - \dots - z_{j, s_j - 1} - w_{j, s_j}$.
3. **Consistency 2-bridges (tagged):** For each unordered pair $\{u, v\} \subseteq U$ of complementary literal occurrences ($X_i$ and $\neg X_i$), add two fresh tagged vertices $p, q \in R$ adjacent to $u$ and $v$.

Every $u \in U$ has $\deg_{H(\Phi)}(u) = 1 + 2 \cdot |\{v \in U : v \text{ complementary to } u\}|$, which is always odd. Also $H_{\mathrm{bip}}(\Phi)$ is properly 2-colored by assigning color $0$ to $U \cup \{z_{j,r}\}$ and color $1$ to $\{w_{j,k}\} \cup \{p, q\}$.

### Theorem 1 (Core Equisatisfiability)
*For every CNF formula $\Phi$ with nonempty clauses:*
$$\Phi \text{ is satisfiable} \iff (H(\Phi), R) \text{ admits a Tagged Type-A order} \iff (H_{\mathrm{bip}}(\Phi), R) \text{ admits a Tagged Type-A order}.$$
*Consequently, setting $G_B(\Phi) = G_{K_4}(H(\Phi), R)$ and $G_{\mathrm{bip}, A}(\Phi) = G_{C_4}(H_{\mathrm{bip}}(\Phi), R)$:*
1. $\Phi \text{ is satisfiable} \iff G_B(\Phi) \text{ admits a Type-A order} \iff G_B(\Phi) \text{ admits a Type-B order}$, with $|V(G_B(\Phi))| \le 5L + 8L^2$.
2. $\Phi \text{ is satisfiable} \iff G_{\mathrm{bip}, A}(\Phi) \text{ admits a Type-A order}$, $G_{\mathrm{bip}, A}(\Phi)$ is bipartite, and $|V(G_{\mathrm{bip}, A}(\Phi))| \le 9L + 8L^2$.

*(Lean 4: `satisfiable_iff_hasTaggedTypeAOrder_HGraph`, `satisfiable_iff_hasTaggedTypeAOrder_HBipGraph`, `satisfiable_iff_hasTypeAOrder_and_hasTypeBOrder`, `satisfiable_iff_hasTypeAOrder_bip`, `card_GTypeBVert_poly`, `card_GBipTypeAVert_poly`)*

**Proof.**
($\Rightarrow$) Given a satisfying assignment $\alpha$, choose one true literal occurrence $u_{j, k_j}$ per clause and set $S = \{u_{j, k_j} : 1 \le j \le m\}$. Since all literals in $S$ evaluate to true, no 2-bridge has both endpoints in $S$. Order $V$ in four layers:
- *Layer 1:* All $u \in S$ (each has $d^- = 0$, valid since $u \notin R$).
- *Layer 2:* All 2-bridge vertices $\{p, q\}$ with exactly one endpoint in $S$ (each has $d^- = 1$).
- *Layer 3:* For each clause $j$, order $W_j$ outward from $w_{j, k_j}$ toward $w_{j, 1}$ and toward $w_{j, s_j}$ (in $H_{\mathrm{bip}}$, interleaving $z_{j,r}$ along the path). Since $u_{j, k_j}$ is in Layer 1 and all other $u_{j,k}$ ($k \neq k_j$) are in Layer 4, every vertex of $W_j$ has $d^- = 1$.
- *Layer 4:* Order $U \setminus S = (v_1, \dots, v_r)$ arbitrarily, inserting immediately after each $v_t$ all remaining 2-bridge pairs $\{p, q\}$ connecting $v_t$ to some $v_{t'}$ with $t' > t$. Every such bridge vertex has $d^- = 1$, and every $v_t \in U \setminus S$ has $d^-(v_t) = 1 + 2 c_t$ (from its clause neighbor in Layer 3 plus both vertices of every bridge whose other endpoint precedes $v_t$), which is odd.

($\Leftarrow$) Let $\pi$ be any Tagged Type-A order of $(H(\Phi), R)$ (or $(H_{\mathrm{bip}}(\Phi), R)$) and set $S = \{u_{j,k} \in U : u_{j,k} <_\pi w_{j,k}\}$.
- *Clause activation:* For each clause $j$, let $y$ be the earliest vertex of $W_j$ in $\pi$. In $H_{\mathrm{bip}}(\Phi)$, $y$ cannot be any $z_{j,r}$ (all its neighbors lie in $W_j$, which would give $d^-_\pi(z_{j,r}) = 0$, contradicting $z_{j,r} \in R$). Thus $y = w_{j, k}$ for some $k$, and since $d^-_\pi(w_{j,k}) \ge 1$ is odd and no other vertex of $W_j$ precedes $w_{j,k}$, we must have $u_{j,k} <_\pi w_{j,k}$, i.e., $u_{j,k} \in S$.
- *2-bridge parity inhibition:* For any 2-bridge $\{p, q\} \subseteq R$ between $u$ and $v$, since $\deg(p) = \deg(q) = 2$ and $d^-_\pi(p), d^-_\pi(q)$ are odd, both equal $1$; thus both $p$ and $q$ lie strictly between $u$ and $v$ in $\pi$.
- *Consistency of $S$:* Suppose $u, v \in S$ are complementary with $u <_\pi v$. Since $v \in S$, its clause neighbor $w_v$ follows $v$. Every 2-bridge incident to $v$ contributes $+2$ if its other endpoint precedes $v$ and $0$ otherwise. Because $u <_\pi v$ is a complementary partner of $v$, $d^-_\pi(v) \ge 2$ is a positive even integer, contradicting the Tagged Type-A condition at $v$.
Defining $\alpha(X_i) = \mathrm{true}$ iff $X_i$ occurs positively in $S$ satisfies every literal in $S$ and hence satisfies $\Phi$.

Applying Lemma 3(3) to $H(\Phi)$ and Lemma 3(2) to $H_{\mathrm{bip}}(\Phi)$ yields (1) and (2). $\square$

### Theorem 2 (NP-Completeness and Search Hardness — Resolves Problems 7.1 and 7.2)
1. `TYPE-A ORDER` (OMO) and `TYPE-B ORDER` (OEO) are both $\mathsf{NP}$-complete.
2. Unless $\mathsf{P} = \mathsf{NP}$, no deterministic polynomial-time algorithm constructs a Type-A (resp. Type-B) order on every YES-instance. Unless $\mathsf{NP} = \mathsf{RP}$, no randomized polynomial-time algorithm succeeds with probability $\ge 1/2$ on every YES-instance.

**Proof.**
Checking whether a given permutation $\pi$ is Type-A or Type-B takes $O(|V| + |E|)$ time, so both problems lie in $\mathsf{NP}$. By Theorem 1 and Cook–Levin (`3-SAT` is $\mathsf{NP}$-complete), both decision problems are $\mathsf{NP}$-complete. For Problem 7.2, any polynomial-time search algorithm $\mathcal{A}$ with time bound $p(n)$ on YES-instances yields a polynomial-time decider: run $\mathcal{A}(G)$ for at most $p(n)$ steps and accept iff it halts and outputs a valid Type-A (resp. Type-B) order (verified in linear time). Thus search in deterministic (resp. randomized) polynomial time implies $\mathsf{P} = \mathsf{NP}$ (resp. $\mathsf{NP} = \mathsf{RP}$). $\square$

---

## 5. Tovey `(2,1)`-SAT Splitting, Bounded-Degree, Planarity, ETH, and Bipartite Dichotomy

### Theorem 3 (Tovey Splitting and Bounded-Degree Linear-Size Reductions)
For any `3-CNF` formula $\Phi$ with $L$ literal occurrences, Tovey's cycle-of-implications splitting $\Phi' = \mathrm{toveySplit}(\Phi)$ replaces the $d$ occurrences of each variable $X$ with fresh variables $X^{(0)}, \dots, X^{(d-1)}$ and (when $d \ge 2$) adds the $d$ binary clauses $(\neg X^{(i)} \vee X^{(i+1 \bmod d)})$. Then:
1. $\Phi$ is satisfiable $\iff$ $\Phi'$ is satisfiable, $\Phi'$ is a `(2,1)-CNF` formula (every clause has size $2$ or $3$, and every variable has at most $3$ occurrences with at most $2$ of either sign), and $L(\Phi') \le 3 L$.
2. $G_{\mathrm{bip}, A}(\Phi')$ is bipartite, has maximum degree $\Delta \le 5$, has at most $51 L$ vertices, and admits a Type-A order iff $\Phi$ is satisfiable.
3. $G_B(\Phi')$ has maximum degree $\Delta \le 6$, has at most $39 L$ vertices, and admits a Type-A order iff it admits a Type-B order iff $\Phi$ is satisfiable.

*(Lean 4: `satisfiable_toveySplit_iff`, `is21CNF_toveySplit`, `totalLiterals_toveySplit_le`, `degree_GBipTypeAGraph_le_five`, `degree_GTypeBGraph_le_six`, `end_to_end_3SAT_to_bipTypeA`, `end_to_end_3SAT_to_typeB`)*

**Proof.**
(1) The cycle of implications forces $X^{(0)} = \dots = X^{(d-1)}$ in any satisfying assignment; each fresh variable appears once in its original 3-clause and (when $d \ge 2$) once negatively and once positively in the binary cycle clauses, giving total literal count $\le L + 2L = 3L$.
(2)–(3) Since every literal in $\Phi'$ has at most $2$ complementary occurrences, double counting gives $|\mathrm{CompPair}(\Phi')| \le L(\Phi')$, so $|V(G_B(\Phi'))| \le 13 L(\Phi') \le 39 L$ and $|V(G_{\mathrm{bip}, A}(\Phi'))| \le 17 L(\Phi') \le 51 L$. Degree audit:
- In $G_{\mathrm{bip}, A}(\Phi')$: $\deg(u) \le 1 + 2 \cdot 2 = 5$, $\deg(w) \le 1 + 2 + 2 = 5$, $\deg(z) = 2 + 2 = 4$, $\deg(p) = \deg(q) = 2 + 2 = 4$, and $C_4$-satellites have degree $2$.
- In $G_B(\Phi')$: $\deg(u) \le 5$, $\deg(w) \le 1 + 2 + 3 = 6$, $\deg(p) = \deg(q) = 2 + 3 = 5$, and $K_4$-satellites have degree $3$. $\square$

### Corollary (Planar, ETH, and Bipartite Dichotomy Sharpenings)
1. **Planarity:** Starting from `PLANAR 3-SAT` (Lichtenstein 1982), ordering the occurrences of each variable cyclically around its vertex in a planar embedding preserves planarity under Tovey splitting (Dahlhaus–Johnson–Papadimitriou–Seymour–Yannakakis 1994). Around each `(2,1)`-variable, the complementary pairs form at most a star $K_{1,2}$ (planar), replacing each edge by a 2-bridge preserves planarity, replacing each clause vertex by a path preserves planarity, and attaching pendant $C_4$'s or $K_4$'s inside incident faces preserves planarity. Thus `TYPE-A ORDER` is $\mathsf{NP}$-complete on planar bipartite graphs with $\Delta \le 5$, and `TYPE-B ORDER` is $\mathsf{NP}$-complete on planar graphs with $\Delta \le 6$.
2. **ETH Lower Bounds:** By the Sparsification Lemma (Impagliazzo–Paturi–Zane 2001), `3-SAT` requires $2^{\Omega(n+m)}$ time under ETH; by Theorem 3's linear vertex blowup, neither `TYPE-A ORDER` (bipartite, $\Delta \le 5$) nor `TYPE-B ORDER` (general, $\Delta \le 6$) admits a $2^{o(|V|)}$ algorithm under ETH. On planar graphs, the quadratic reduction from `3-SAT` to `PLANAR 3-SAT` combined with our linear blowup rules out $2^{o(\sqrt{|V|})}$ algorithms under ETH.
3. **Bipartite Dichotomy Witness:** The explicit 18-vertex bipartite graph $G_{\mathrm{bip}, A}((x_0) \wedge (\neg x_0))$ admits a Type-B order (by Caro–Tuza Theorem 3.7(i)) yet admits no Type-A order (by Theorem 1). *(Lean 4: `dichotomyGraph_card`, `dichotomyGraph_isBipartite`, `dichotomyGraph_hasTypeBOrder`, `dichotomyGraph_not_hasTypeAOrder`)*
