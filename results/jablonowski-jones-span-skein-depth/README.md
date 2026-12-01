# Jabłonowski candidate (c7): Jones span versus skein tree depth

## Status

- **Problem:** Candidate (c7) of M. Jabłonowski, *Integer Knot Invariants: Inequalities, Computations, and Open Problems*, [arXiv:2605.22652v5](https://arxiv.org/abs/2605.22652v5), Section 5 (catalog ID `ARXM-30128`): $\lceil \mathrm{sp}V_t(K)/2 \rceil \le \mathrm{td}(K)$ for every knot $K$. The source screened it against 12,965 prime knots through 13 crossings with no contradiction (1,759 rows unresolved).
- **Outcome:** False. $K = P(-3,-3,-3,1,3)$ (13-crossing diagram, prime, non-alternating) has $\mathrm{sp}V_t(K) = 11$ and $\mathrm{td}(K) = 5$, so $\lceil 11/2 \rceil = 6 > 5$. Every $K(a_1,a_2,a_3,b) = P(-(2a_1+1), -(2a_2+1), -(2a_3+1), 1, 2b+1)$ with $a_i, b \ge 1$ is a counterexample, and $K^{\# m}$ has gap $\lceil \mathrm{sp}V_t/2\rceil - \mathrm{td} \ge \lceil m/2 \rceil$. Replacement: $\mathrm{sp}V_t(K) \le 4\,\mathrm{td}(K) - 2$ for every nontrivial knot, and (c7) holds whenever $\mathrm{td}(K) \le 2$.
- **Lean 4 formalization:** [`lean/Conjectures/JablonowskiJonesSpanSkeinDepth.lean`](../../lean/Conjectures/JablonowskiJonesSpanSkeinDepth.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only). It formalizes abstract oriented binary skein trees, the HOMFLY-PT and Jones polynomials computed along them, all algebraic statements below, and the column bookkeeping of the explicit tree of $K$. Knot-theoretic identifications are proved in the paper (see "Scope").
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Conventions

Convention 1.2 of the source: $a P_{L_+} - a^{-1} P_{L_-} = z P_{L_0}$, $P_{U_r} = ((a - a^{-1})/z)^{r-1}$. The Jones polynomial is $V_L(t) = P_L(t^{-1}, t^{1/2} - t^{-1/2})$, so $t^{-1} V_{L_+} - t V_{L_-} = (t^{1/2} - t^{-1/2}) V_{L_0}$ and $V_{U_r} = (-t^{1/2} - t^{-1/2})^{r-1}$. $\mathrm{sp}V_t = \max\deg_t V - \min\deg_t V$. $\mathrm{td}(L)$ is the minimum depth of an ordinary oriented binary skein tree (Appendix A, item 4): leaves are unlink diagrams, an internal vertex switches or smooths one crossing, Reidemeister moves are free, depth counts both edge types.

## Results

**Theorem A.** $V_K = t^{-8} - t^{-7} + t^{-6} - t^{-5} - 3t^{-4} + 4t^{-3} - 4t^{-2} + 7t^{-1} - 5 + 4t - 3t^2 + t^3$, $P_K = (3a^2 - 2a^4 - a^6 + a^8) + (a^{-2} - 1 - a^6)z^2 - (1 + a^2)z^4$, $\mathrm{sp}V_t(K) = 11$, $\mathrm{td}(K) = 5$.

**Theorem B.** For $a_1, a_2, a_3, b \ge 1$: $\mathrm{sp}V_t(K(a_1,a_2,a_3,b)) = 2(a_1+a_2+a_3+b) + 3$ and $\mathrm{td} \le a_1+a_2+a_3+b+1$.

**Theorem C.** $\mathrm{sp}V_t(K^{\# m}) = 11m$, $\mathrm{td}(K^{\# m}) \le 5m$, hence $\lceil \mathrm{sp}V_t/2\rceil - \mathrm{td} \ge \lceil m/2\rceil$ and $\mathrm{sp}V_t/\mathrm{td} \ge 11/5$.

**Theorem D.** For a $c$-component link, $\lvert\deg_t V_L\rvert \le 2\,\mathrm{td}(L) + (c-1)/2$, so $\mathrm{sp}V_t(L) \le 4\,\mathrm{td}(L) + c - 1$. For a nontrivial knot, $\mathrm{sp}V_t(K) \le 4\,\mathrm{td}(K) - 2$; if $\mathrm{td}(K) \le 2$ then $\mathrm{sp}V_t(K) \le 2\,\mathrm{td}(K)$. The bound $\max\deg_t V \le 2\,\mathrm{td}$ is attained by $T(2,3)^{\# m}$ for every $m$. The uncorrected link bound $\mathrm{sp}V_t(L) \le 4\,\mathrm{td}(L)$ fails for unlinks $U_c$, $c \ge 2$ ($\mathrm{td} = 0$, $\mathrm{sp}V_t = c - 1$).

## Proof outline

1. **Pretzel moves.** With the antiparallel orientation of an all-odd pretzel diagram, every crossing of column $i$ has sign $\mathrm{sgn}\,p_i$; switching replaces $p_i$ by $p_i - 2\,\mathrm{sgn}\,p_i$, smoothing deletes column $i$, adjacent $\pm1, \mp1$ columns cancel by Reidemeister II, and $P(x,y)$ is the antiparallel torus link $T(2, x+y)$.
2. **Trees.** Resolving the negative columns left to right gives a depth-5 tree for $K$ (29 vertices) and depth-$(a_1+a_2+a_3+b+1)$ trees for the family.
3. **Exact extremes.** Along the family tree the lowest $q$-term $q^{-4(a_1+a_2+a_3+1)}$ comes only from the switch branch and the highest $q^{4b+2}$ only from the smoothing branch, both with coefficient $1$; there is no cancellation at either end.
4. **Lower bound.** In a tree of depth $\le d$, $\deg_z P \le d$ and $[z^d]P$ is $0$ or $(-1)^q a^{2q-d}$ (source, Theorem 3.1). $[z^4]P_K = -1 - a^2$, so $\mathrm{td}(K) \ge 5$.
5. **Degree bound.** Induction on a tree: $q^{\pm4}$ times the switch child and $(q^3 - q)$ or $(q^{-1} - q^{-3})$ times the smoothing child. At a knot's root the switch child is a knot and the smoothing child has two components, giving $\mathrm{sp}V_t \le 4d - 2$. For $d \le 2$ the switch child has $V = 1$ and the smoothing child is supported in $[-1,5]$ or $[-5,1]$ (in $q$).
6. **Connected sums.** Grafting a tree of $K_2$ (with $r-1$ split unknots) at each leaf $U_r$ of a tree of $K_1$ gives a tree of $K_1 \# K_2$ of depth $\le d_1 + d_2$ with $V = V_{K_1} V_{K_2}$, $P = P_{K_1} P_{K_2}$; extreme terms of products multiply.

## Lean coverage

`td c P V` is the minimal depth of a valid abstract tree for a `c`-component link with invariants $(P, V)$. Every diagrammatic skein tree of $L$ maps to such a tree with the same depth (the invariants satisfy the skein relations), so `td c P_L V_L` $\le \mathrm{td}(L)$ and Lean lower bounds transfer to $\mathrm{td}(L)$.

| Declaration | Statement |
|---|---|
| `SkeinTree`, `Valid`, `SkeinTree.depth`, `jones`, `homfly`, `td` | Abstract skein trees, component bookkeeping, depth, invariants along a tree, skein tree depth. |
| `jones_skein_positive`, `jones_skein_negative`, `homfly_skein_positive`, `homfly_skein_negative`, `unlinkV_eq_pow`, `unlinkP_eq_pow` | Skein relations of Convention 1.2 and its Jones specialization; unlink values. |
| `jones_suppIn`, `jones_suppIn_td`, `link_spV_le_td`, `knot_suppIn_td` | $\lvert\deg_t V\rvert \le 2d + (c-1)/2$; $\mathrm{sp}V_t \le 4\,\mathrm{td} + c - 1$; knots: $\lvert\deg_t V\rvert \le 2\,\mathrm{td}$. |
| `knot_spanQ_le`, `knot_spV_le`, `knot_spV_le_td` | $\mathrm{sp}V_t \le 4d - 2$ for knot trees of depth $d \ge 1$; $\mathrm{sp}V_t \le 4\,\mathrm{td} - 2$ when $V \ne 1$. |
| `jones_knot_depth_le_one`, `knot_spanQ_depth_le_two`, `c7_of_td_le_two` | $V = 1$ for depth $\le 1$; (c7) for depth $\le 2$. |
| `homfly_zdeg`, `leading_z_coeff` | $\deg_z P \le d$; $[z^d]P \in \{0\} \cup \{(-1)^q a^{2q-d}\}$ (source, Theorem 3.1). |
| `kTree_depth`, `valid_kTree`, `jones_kTree`, `homfly_kTree`, `spV_jonesK` | Explicit depth-5 tree of $K$ and its exact $V_K$, $P_K$; $\mathrm{sp}V_t = 11$. |
| `depth_ge_five`, `td_K`, `not_C7` | Every tree with $P = P_K$ has depth $\ge 5$; $\mathrm{td} = 5$; (c7) fails. |
| `kPretzelTree_label`, `kPretzelTree_check`, `kPretzelTree_toSkein` | The tree of $K$ is generated from $P(-3,-3,-3,1,3)$ by the column rules of step 1 (checked by `decide`). |
| `family_depth_le`, `valid_family`, `family_spV`, `family_violates_c7` | Theorem B. |
| `jones_graft`, `homfly_graft`, `td_mul_le` | Multiplicativity on grafted trees; $\mathrm{td}(K_1 \# K_2) \le \mathrm{td}(K_1) + \mathrm{td}(K_2)$ on invariants. |
| `K_pow_spV`, `K_pow_td_le`, `K_pow_gap`, `K_pow_ratio` | Theorem C. |
| `trefoil_pow_sharp` | `td` of $(P_{T(2,3)}^m, V_{T(2,3)}^m)$ is $2m$ and $\max\deg_t V = 4m$. |

## Scope

Proved in [`paper.tex`](paper.tex), not in Lean:

- The pretzel moves of step 1 (orientation, crossing signs, component count, Reidemeister moves). Lean checks that the explicit tree of $K$ follows these column rules, but the rules themselves are diagrammatic.
- Upper bounds $\mathrm{td}(K) \le 5$, $\mathrm{td}(K(a_1,a_2,a_3,b)) \le a_1+a_2+a_3+b+1$, $\mathrm{td}(K^{\# m}) \le 5m$ for the actual knots: they need the identification of the abstract trees with resolutions of the pretzel diagrams (and of grafting with a connected-sum diagram).
- $V_K$ and the family spans are also derived from the Kauffman bracket of the pretzel diagram in the paper; `verify.py` checks the agreement by a $2^{13}$-state sum.
- Primality (Lickorish 1981, Montesinos links with $\ge 3$ rational tangles), non-alternation (Kauffman–Murasugi–Thistlethwaite) and $g(K) = 2$ are cited or proved in the paper; $c(K) \in \{12, 13\}$.
- $\mathrm{td}(K(a_1,a_2,a_3,b)) \ge 5$ via $[z^4]\nabla = -a_1a_2a_3(b+1)$, and $\mathrm{td}(K^{\# m}) \ge 4m+1$, are proved in the paper only.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` computes $V_K$ by a $2^{13}$-state Kauffman bracket sum on the 13-crossing diagram and checks every node of the depth-5 tree (Reidemeister II invariance, leaves, skein identities), $P_K$, its Jones specialization and Conway polynomial, the closed-form bracket and spans for 81 family members, the Lean family trees for $1 \le a_i, b \le 4$, $\mathrm{sp}V_t(K^{\# m}) = 11m$ for $m \le 10$, and all abstract knot trees of depth $\le 3$ (maximum span $4$ at depth 2 and $10 = 4 \cdot 3 - 2$ at depth 3).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

No solution of (c7) found: arXiv lists v5 as the latest version of 2605.22652; searches of arXiv, Zenodo, GitHub code and the unsolved-science submissions for `ARXM-30128`, `2605.22652` and "skein tree depth" returned only catalog mirrors and a catalog spec audit.
