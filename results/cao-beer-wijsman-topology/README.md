# Strong Choquet games on Wijsman hyperspaces of arbitrary metrizable spaces

## Status

- **Problems:** J. Cao, *Three open problems on the Wijsman topology*, [arXiv:1609.03119v1](https://arxiv.org/abs/1609.03119v1), *Questions Answers Gen. Topology* 35 (2017), 49–58 (catalog ID `ARXM-30058`): Questions 3.9, 3.10, and 4.7 (Zsilinszky's 2006 Prague Symposium Problem), together with the all-compatible-metrics characterization related to G. Beer's Problem 2 / Problem 3.1.
- **Outcome:** **Questions 3.9, 3.10, and 4.7 are resolved affirmatively in ZFC, without separability assumptions.** Previously Question 3.10 was known for locally separable spaces (Piątkiewicz–Zsilinszky 2010) and Question 4.7 for almost locally separable spaces (Zsilinszky 2007). Note on Beer's fixed-metric Problem 3.1 (Problem 2 in Cao's introduction): as Cao's Example 3.8 shows, the strong Choquet property for a single fixed metric $d$ does not characterize complete metrizability of $X$; Theorem 2 instead gives the complete all-compatible-metrics characterization (Question 3.10).
- **Lean 4 formalization:** [`lean/Conjectures/CaoBeerWijsmanTopology.lean`](../../lean/Conjectures/CaoBeerWijsmanTopology.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For a metric space $(X,d)$ let $\mathrm{CL}(X)$ be the nonempty closed subsets of $X$ with the Wijsman topology $\tau_W(d)$, the weakest topology making every map $A \mapsto d(x,A)$ continuous. In the strong Choquet game player $\beta$ plays $(y_n, U_n)$ with $y_n \in U_n$ open and $U_{n+1} \subseteq V_n$, player $\alpha$ answers with an open $V_n$ with $y_n \in V_n \subseteq U_n$, and $\alpha$ wins if $\bigcap_n V_n \neq \emptyset$. A space is strongly Choquet if $\alpha$ has a winning strategy and strongly $\alpha$-favorable if $\alpha$ has a winning tactic (a strategy depending only on the last move of $\beta$).

**Theorem 1 (Question 3.9).** If $X$ is completely metrizable, then $(\mathrm{CL}(X), \tau_W(d))$ is strongly $\alpha$-favorable for every compatible metric $d$.

**Theorem 2 (Question 3.10; all-metrics counterpart of Beer's Problem 2 / Problem 3.1).** For every metrizable $X$ the following are equivalent: (1) $(\mathrm{CL}(X), \tau_W(d))$ is strongly $\alpha$-favorable for every compatible metric $d$; (2) it is strongly Choquet for every compatible metric $d$; (3) $X$ is completely metrizable.

**Theorem 3 (Question 4.7).** If $X$ is metrizable and $(\mathrm{CL}(X), \tau_W(d))$ is a Baire space for every compatible metric $d$, then $X$ is a Baire space.

## Proof outline

1. **Winning tactic.** Fix a complete metric $\rho$ for the topology of $X$. For a point $p$ and $\beta$'s open set $B$, the hitting size $\Delta(p,B)$ is the infimum of $\rho$-radii of open sets around $p$ that meet every member of $B$. The tactic hits a basic neighbourhood of $A$ with small balls around points $p_x \in A$ whose $\rho$-size is at most $\Delta(p_x,B)/3$. If $\Delta(p_x,B) = 0$, then $p_x$ is isolated. Along a play these sizes contract by a factor $2/3$, so the hitting points form $\rho$-Cauchy threads. The closure of their limits lies in every move.
2. **Choquet's theorem without separability.** A strongly Choquet metric space is a $G_\delta$ in its completion. The proof uses point-finite open refinements and Kőnig's lemma.
3. **Kernel.** If $X$ is not strongly Choquet, the set $K$ of points without strongly Choquet neighbourhoods is nonempty. Every ball around a point of $K$ contains an infinite closed discrete subset of $K$. Otherwise a strategy that shrinks balls while $\beta$ stays in $K$, and switches to a local winning strategy when $\beta$ leaves $K$, would win.
4. **Isolation metric.** Let $q_j$ be centres with discrete balls far from open sets $O_j$. Then $D(x,y) = \max(\min(1,\rho(x,y)), \sup_j |g_j(x) - g_j(y)|)$ is a compatible metric with $\{z : D(q_j,z) \le 1\} = X \setminus O_j$, where $g_j(z) = \min(1, \rho(z,q_j)/r_j) + \tfrac14 \min(1, \rho(z, X \setminus O_j))$.
5. **Enough centres.** Work in a region of minimal separation cardinal $\kappa$. Either a region has no separated set of size $\kappa$ or every region has one; in both cases the finite unions of balls around maximal separated sets of a ball $W$ inject into separated sets placed in a discrete sequence of balls around kernel points.
6. **Theorems 2 and 3.** With this metric, the hyperspace set $\{A : D(q_j,A) > 1\}$ forces $A \subseteq O_j$. A hyperspace strategy therefore yields a winning strategy on $W$, which contradicts $W \cap K \neq \emptyset$. In the Baire case, the sets $\{A : D(q_j, A) > 1\}$ with $O_j$ missing the $k$-th nowhere dense set give countably many dense open sets with empty intersection in a nonempty open subset of the hyperspace.

## Lean definitions and theorems

- `NonemptyClosed X`, `wijsmanTopology t m`: the hyperspace of the space `(X, t)` and the topology induced by `A ↦ (Metric.infDist x A)ₓ` for the metric `m`.
- `IsCompatibleMetric t m`: `m` induces the topology `t`.
- `IsWinningStrategyOn`, `IsStronglyChoquet`, `IsWinningTactic`, `IsStronglyAlphaFavorable`: the strong Choquet game, with strategies as maps of the round and `β`'s moves that depend only on moves already played.

| Theorem | Statement |
|---|---|
| `question_3_9` | Theorem 1. |
| `question_3_10` | Theorem 2, as `List.TFAE`. |
| `beer_problem_2` | All-compatible-metrics characterization (from `question_3_10`): `IsCompletelyMetrizableSpace X ↔` the hyperspace is strongly Choquet for every compatible metric. |
| `question_4_7` | Theorem 3. |
| `stronglyAlphaFavorable_of_homeomorph` | Winning tactic when `X` is homeomorphic to a complete metric space. |
| `isCompletelyMetrizableSpace_of_isStronglyChoquet` | Choquet's theorem for arbitrary metric spaces. |
| `exists_noCluster_seq_kernel` | Escaping sequences in the kernel. |
| `exists_isolation_metric` | The isolation metric. |
| `exists_centres` | Centres, radii and finite-union base in a region of minimal separation cardinal. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks, with exact rational arithmetic on finite models in $\mathbb{Q}^2$, the discrete-ball radii, maximal separated sets and the finite-union base property, the metric axioms and the closed-unit-ball identity of the isolation metric, and the contraction bookkeeping of the tactic.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
