# Outer-Independent Roman Domination of Cacti: the Equality Clause of Jafari Rad–Khodkar–Kamarulhaili Conjecture 6.1 Is False

**Conjecture:** Conjecture 6.1 of N. Jafari Rad, A. Khodkar, H. Kamarulhaili, *Bounds on the
outer-independent Roman domination number of unicyclic and bicyclic graphs*, Australas. J. Combin.
**88**(3) (2024), 385–397,
[ajc_v88_p385.pdf](https://ajc.maths.uq.edu.au/download/88/ajc_v88_p385.pdf).

**Status:** **Equality characterization disproved** for every order $12k$, $k \ge 2$. The inequality
$\gamma_{oiR}(G) \le 11n/12$ remains open. Formalized in Lean 4 with standard axioms only.

## Conjecture

> **Conjecture 6.1.** If $G \ne K_3$ is a cactus graph of order $n$, then
> $\gamma_{oiR}(G) \le 11n/12$, with equality if and only if $G = H_4$, where $H_4$ is the graph
> depicted in Figure 2.

A cactus is a graph in which no two distinct cycles have a common edge. An outer-independent Roman
dominating function is $f : V \to \{0,1,2\}$ such that every vertex with $f(v) = 0$ has a neighbour
with value 2 and $f^{-1}(0)$ is independent; $\gamma_{oiR}(G)$ is its minimum weight.

## Result

$H_4$ is a central triangle $a_1a_2a_3$ with bridges $a_ib_i$ to pendant triangles $b_ic_ic_i'$
(12 vertices, $\gamma_{oiR} = 11$). Let $G_k$ be $k$ copies of $H_4$ with a bridge from $a_3$ of
copy $j$ to $a_1$ of copy $j+1$.

**Theorem.** For every $k \ge 2$, $G_k$ is a connected cactus of order $n = 12k$, $G_k \ne K_3$,
$G_k \ne H_4$, and $\gamma_{oiR}(G_k) = 11k = 11n/12$. Smallest case: $G_2$, $n = 24$,
$\gamma_{oiR} = 22$.

The upper bound puts 2 on $b_2$ and 0 on $a_2$, $c_2$ in each copy. The lower bound is a port lemma:
each copy has weight at least 11 even if its central vertices are dominated from outside, because
each block $\{a_i, b_i, c_i, c_i'\}$ has weight at least 4, or at least 3 with $f(a_i) = 0$, and at
most one $a_i$ is 0. See [PROOF.md](PROOF.md).

**Scope.** Only the "only if" half of the equality clause is refuted (also within connected
cacti). The bound $\gamma_{oiR}(G) \le 11n/12$ is not settled. The refutation uses only
$|V(H_4)| = 12$, so it does not depend on how Figure 2 is read.

## Lean 4

[`JafariRadCactusOIRoman.lean`](../../lean/Conjectures/JafariRadCactusOIRoman.lean), namespace
`JafariRadCactusOIRoman`. Definitions: `IsOIRDF`, `weight`, `oirNumber` (`sInf` of OIRDF weights),
`IsCactus` (two cycles sharing an edge have equal edge sets), `K3`, `H4`, `chain k` on
`Fin k × Fin 12`, `Conjecture61`, `EqualityClause` (connected version of the "only if" half).

| Theorem | Statement |
|---|---|
| `port_lemma` | per-copy weight `≥ 11` when only non-central zeros need a 2-neighbour in the copy |
| `wit_isOIRDF`, `weight_wit` | explicit OIRDF of `chain k` with weight `11 * k` |
| `weight_ge` | every OIRDF of `chain k` has weight `≥ 11 * k` |
| `oirNumber_chain` | `oirNumber (chain k) = 11 * k` |
| `oirNumber_H4` | `oirNumber H4 = 11` |
| `chain_connected` | `1 ≤ k → (chain k).Connected` |
| `chain_isCactus` | `IsCactus (chain k)` |
| `card_chain` | `Fintype.card (Fin k × Fin 12) = 12 * k` |
| `chain_not_iso_K3`, `chain_not_iso_H4` | `IsEmpty (chain k ≃g K3)`; `2 ≤ k → IsEmpty (chain k ≃g H4)` |
| `chain_counterexample` | all of the above for `k ≥ 2`, with `12 * oirNumber = 11 * n` |
| `smallest_counterexample` | `n = 24`, `oirNumber (chain 2) = 22`, not `≃g H4` |
| `not_equalityClause` | `¬ EqualityClause` |
| `not_conjecture61` | `¬ Conjecture61` |

Build and axiom check run on Tincan (`lake env lean`, no messages); every theorem depends on at most
`[propext, Classical.choice, Quot.sound]`. No `native_decide`.

## Files

- [PROOF.md](PROOF.md): self-contained proof.
- [verify.py](verify.py): standalone checks (`python -O -W error verify.py`, about 1 s): the
  reformulation $\gamma_{oiR} = n - \max(|I| - |S|)$ against brute force on 150 random graphs,
  $\gamma_{oiR}(H_4) = 11$ and the port lemma exhaustively, cactus structure and the weight-$11k$
  witness of $G_k$ for $k \le 6$, exhaustive $\gamma_{oiR}(G_2) = 22$, and the two finite
  inequalities used in Lean.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.
