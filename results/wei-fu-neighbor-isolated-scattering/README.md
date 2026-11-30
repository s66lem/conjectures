# Neighbor-isolated scattering number (Wei–Fu, Conjecture 2.10)

## Status

- **Conjecture:** Conjecture 2.10 of Z. Wei and W. Fu, *Neighbor-isolated scattering number of graphs*, *Utilitas Math.* **126** (2026), 159–169, [doi:10.61091/um126-07](https://doi.org/10.61091/um126-07). For a connected non-complete graph $G$ of order $n$ it states $NIS(G) \ge 2 - \lfloor\sqrt n\rfloor$ if $\lfloor\sqrt n\rfloor^2 \le n < \lfloor\sqrt n\rfloor\lceil\sqrt n\rceil$, and $NIS(G) \ge 2 - \lceil\sqrt n\rceil$ if $\lfloor\sqrt n\rfloor\lceil\sqrt n\rceil \le n < \lceil\sqrt n\rceil^2$.
- **Outcome:** **Disproved.** The windmill of hexagons $W_q = K_1 \vee qC_6$ (a hub joined to every vertex of $q$ disjoint hexagons, $n = 6q + 1$) has $NIS(W_q) = -q$. This is below the conjectured bound for every $q \ge 3$, and the gap grows without bound. The smallest case is $W_3$: $n = 19$, $NIS = -3 < -2$.
- **Lean 4 formalization:** [`lean/Conjectures/WeiFuNeighborIsolatedScattering.lean`](../../lean/Conjectures/WeiFuNeighborIsolatedScattering.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`).
- **Python verification:** [`verify.py`](verify.py), standard library only. It computes $NIS(W_1), NIS(W_2), NIS(W_3)$ exhaustively over all $2^n$ vertex sets, checks the hexagon lemma over all 64 subsets of $C_6$, and checks the bound comparison for $q \le 60$.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Definitions

For $S \subseteq V$, the survival subgraph is $G/S = G - N[S]$ with $N[S] = S \cup N(S)$. The paper defines
$NIS(G) = \max\{ i(G/S) - |S| \}$ over cut strategies $S$ (that is, $G/S$ is disconnected, a clique, or empty) such that every component of $G/S$ is a clique and $i(G/S) \ge 1$, where $i$ counts components. Equivalently, $S$ ranges over the sets for which $G/S$ is a nonempty disjoint union of cliques.

## Lean theorems

| Theorem | Statement |
|---|---|
| `isAdmissible_iff_paper` | `IsAdmissible G S` ⇔ cut strategy ∧ every component of $G/S$ is a clique ∧ $i(G/S) \ge 1$. |
| `isAdmissible_iff`, `isAdmissible_iff_p3Free` | The same condition via reachability, and as "nonempty and no induced $P_3$". |
| `hexagon_lemma` | In $C_6$: if $C_6 - N[T]$ has no three consecutive vertices, then $T \ne \emptyset$, the survivors are pairwise adjacent, and a survivor forces $\lvert T\rvert \ge 2$. |
| `W_connected`, `W_not_complete`, `W_card` | $W_q$ is connected, non-complete ($q \ge 1$) and has $6q + 1$ vertices. |
| `nisValue_W_le` | Every admissible $S$ has $i(W_q/S) - \lvert S\rvert \le -q$. |
| `Sstar_admissible`, `Sstar_nisValue` | $S^* = \{(j,0),(j,1)\}_j$ is admissible with value $\ge -q$. |
| `NIS_W` | $NIS(W_q) = -q$ for every $q \ge 1$. |
| `wei_fu_conjecture_2_10_false_infinite` | For $q \ge 3$: $W_q$ is connected, non-complete, of order $6q+1$, $NIS(W_q) = -q$ and $NIS(W_q) <$ `conjBound (6q+1)`. |
| `W_gap_unbounded` | For every $k$ there is $q \ge 3$ with $-q + k \le$ `conjBound (6q+1)`. |
| `wei_fu_conjecture_2_10_false_n19` | Not every connected non-complete graph on `Fin 19` has $NIS \ge$ `conjBound 19` $= -2$. |
| `not_conjecture_2_10` | The literal statement `Conjecture_2_10` (both ranges, graphs on `Fin n`) is false. |
| `NIS_eq_of_iso` | $NIS$ is invariant under graph isomorphism (used to move $W_3$ to `Fin 19`). |

### Definitions in Lean

- `closedNbhd G S`, `survivalSet G S` ($V \setminus N[S]$), `survivalGraph G S` (`G.induce`).
- `IsAdmissible G S`: `survivalSet G S` is nonempty and every connected component of `survivalGraph G S` is a clique.
- `compCount G S = Nat.card (survivalGraph G S).ConnectedComponent`, `nisValue G S = compCount G S - |S|`.
- `NIS G : WithBot ℤ` is the supremum of `nisValue G S` over admissible `S` (`⊥` if none exists).
- `ceilSqrt n` $= \lceil\sqrt n\rceil$ (`ceilSqrt_le_iff`: `ceilSqrt n ≤ m ↔ n ≤ m * m`). `conjBound n` is the piecewise bound (`conjBound_of_lower`, `conjBound_of_upper`). For a perfect square $n = m^2$ both ranges of the paper are empty; both formulas give $2 - m$, which is the value of `conjBound` (`conjBound_sq`). The family is a counterexample for all $q \ge 3$ under this reading; with the literal statement, the non-square orders $6q + 1$ still give counterexamples, and $n = 19$ is one of them.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (under 1 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
