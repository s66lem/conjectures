# Proof: Wei–Fu Conjecture 2.10 is false

Source: Z. Wei, W. Fu, *Neighbor-isolated scattering number of graphs*, Utilitas Math. 126 (2026) 159–169, doi:10.61091/um126-07.

## Definitions

Let $G = (V, E)$ be a graph and $S \subseteq V$. Write $N[S] = S \cup N(S)$ and $G/S = G - N[S]$. The paper calls $S$ a cut strategy if $G/S$ is disconnected, a clique, or empty, and defines, for connected non-complete $G$,

$$NIS(G) = \max\{\, i(G/S) - |S| \,\},$$

over cut strategies $S$ such that every component of $G/S$ is a clique and $i(G/S) \ge 1$; $i$ counts components. If every component of $G/S$ is a clique and $G/S \neq \emptyset$, then $G/S$ is a clique (one component) or disconnected, so the cut-strategy condition is automatic. Hence $S$ is admissible iff $G/S$ is a nonempty disjoint union of cliques, i.e. nonempty with no induced $P_3$.

**Conjecture 2.10.** If $G$ is connected, non-complete and of order $n$, then $NIS(G) \ge 2 - \lfloor\sqrt n\rfloor$ when $\lfloor\sqrt n\rfloor^2 \le n < \lfloor\sqrt n\rfloor\lceil\sqrt n\rceil$, and $NIS(G) \ge 2 - \lceil\sqrt n\rceil$ when $\lfloor\sqrt n\rfloor\lceil\sqrt n\rceil \le n < \lceil\sqrt n\rceil^2$.

For a perfect square both ranges are empty and both formulas give $2 - \sqrt n$.

## The graphs

For $q \ge 1$ let $W_q = K_1 \vee qC_6$: a hub $h$ and hexagons $H_1, \dots, H_q$, each an induced $C_6$ on $\mathbb Z_6$, with $h$ adjacent to every other vertex. $W_q$ is connected, has $n = 6q + 1$ vertices, and is not complete (opposite hexagon vertices are non-adjacent).

## Hexagon lemma

For $T \subseteq \mathbb Z_6$ let $R(T) = \mathbb Z_6 \setminus N_{C_6}[T]$. Suppose $R(T)$ contains no three consecutive vertices $x, x+1, x+2$. Then:

1. $T \ne \emptyset$;
2. any two distinct vertices of $R(T)$ are adjacent in $C_6$;
3. if $R(T) \ne \emptyset$, then $|T| \ge 2$.

*Proof.* (1) $R(\emptyset) = \mathbb Z_6$. (2) Let $T \ne \emptyset$ and $R(T) \ne \emptyset$. Each maximal cyclic arc of $N[T]$ contains some $v \in T$ together with $v \pm 1$, so it has at least 3 vertices. Arcs of $N[T]$ and runs of $R(T)$ alternate around the cycle, so with $k \ge 1$ runs, $6 \ge 3k + k$ and $k = 1$. A single run has at most two vertices by hypothesis, so its vertices are pairwise adjacent. (3) If $T = \{a\}$, then $R(T) = \{a+2, a+3, a+4\}$ is three consecutive vertices. $\square$

Together: if $T \neq \emptyset$ and $R(T)$ has no three consecutive vertices, then $R(T)$ has at most $|T| - 1$ components. Equality holds for $T = \{0, 1\}$, where $R(T) = \{3, 4\}$.

In $C_6$, an induced $P_3$ $x - y - z$ has $y = x \pm 1$ and $z = y \pm 1$ with $z \neq x$, so it is three consecutive vertices. Thus "no three consecutive vertices in $R(T)$" is exactly "$C_6[R(T)]$ has no induced $P_3$".

## Theorem. $NIS(W_q) = -q$ for every $q \ge 1$.

*Upper bound.* Let $S$ be admissible and $R = V \setminus N[S]$.

- $h \notin S$: otherwise $N[S] = V$ and $R = \emptyset$.
- Put $T_j = \{a : (j, a) \in S\}$. A hexagon vertex has neighbours only in its hexagon and $h$, and $h \notin S$, so $R \cap H_j = R(T_j)$.
- $W_q[R]$ has no induced $P_3$, so $R(T_j)$ has no three consecutive vertices. By the lemma every $T_j \neq \emptyset$. Hence $h \in N(S)$ and $R = \bigcup_j R(T_j)$.
- No edges join different hexagons, so every component of $W_q[R]$ lies in one hexagon, and by part (2) each $R(T_j)$ lies in at most one component. So $i(W_q/S) \le |J|$, where $J = \{j : R(T_j) \ne \emptyset\}$.
- By parts (1) and (3), $|T_j| \ge 1 + [j \in J]$, so $|S| = \sum_j |T_j| \ge q + |J|$.

Therefore $i(W_q/S) - |S| \le |J| - q - |J| = -q$.

*Lower bound.* Take $S^* = \{(j, 0), (j, 1) : j \le q\}$, so $|S^*| = 2q$. Then $h \in N(S^*)$ and $R = \{(j, 3), (j, 4) : j \le q\}$, which is $q$ disjoint copies of $K_2$. So $S^*$ is admissible with value $q - 2q = -q$. $\square$

## Comparison with the conjectured bound

For $n = 19$: $\lfloor\sqrt{19}\rfloor = 4$, $\lceil\sqrt{19}\rceil = 5$ and $16 \le 19 < 20$, so the bound is $2 - 4 = -2 > -3 = NIS(W_3)$.

In general the bound is at least $2 - \lceil\sqrt n\rceil$. For $q \ge 4$, $6q + 1 \le (q+1)^2$ (since $q^2 \ge 4q$), so $\lceil\sqrt{6q+1}\rceil \le q + 1$ and the bound is at least $1 - q > -q$. Hence $W_q$ is a counterexample for every $q \ge 3$. For $q = 6(k+1)^2$ we have $6q + 1 \le (6k + 7)^2$, so the bound exceeds $NIS(W_q)$ by at least $6k^2 + 6k + 1 \ge k$: the gap is unbounded. $W_1$ and $W_2$ meet the bound with equality.

## Lean formalization map

File: `lean/Conjectures/WeiFuNeighborIsolatedScattering.lean`, namespace `WeiFuNeighborIsolatedScattering`.

| Step | Lean |
|---|---|
| $N[S]$, $G/S$, admissibility, $i(G/S)$, $NIS$ | `closedNbhd`, `survivalSet`, `survivalGraph`, `IsAdmissible`, `compCount`, `nisValue`, `NIS` |
| Agreement with the paper's wording | `isAdmissible_iff_paper`, `isAdmissible_iff_p3Free` |
| $\lceil\sqrt n\rceil$ and the bound | `ceilSqrt`, `ceilSqrt_le_iff`, `conjBound`, `conjBound_of_lower`, `conjBound_of_upper`, `conjBound_sq`, `Conjecture_2_10` |
| Hexagon lemma (kernel `decide` over all 64 subsets) | `hexagon_lemma`, `hexSurv_zero_one` |
| $W_q$ | `W`, `W_connected`, `W_not_complete`, `W_card` |
| $h \notin S$; $R \cap H_j = R(T_j)$ | `hub_not_mem`, `mem_survival_some_iff` |
| Lemma hypotheses per hexagon | `hex_of_admissible` |
| Components map injectively to $J$ | `compIdx`, `compIdx_injective`, `compCount_le` |
| $\lvert S\rvert = \sum_j \lvert T_j\rvert \ge q + \lvert J\rvert$ | `card_eq_sum_fiber`, `sum_fiber_ge` |
| Upper bound, witness, exact value | `nisValue_W_le`, `Sstar_admissible`, `Sstar_nisValue`, `NIS_W` |
| Bound comparison | `conjBound_19`, `neg_lt_conjBound`, `W_gap_unbounded` |
| Main results | `wei_fu_conjecture_2_10_false_infinite`, `wei_fu_conjecture_2_10_false_n19`, `not_conjecture_2_10` |
