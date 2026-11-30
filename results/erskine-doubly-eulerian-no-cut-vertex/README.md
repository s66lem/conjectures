# 4-regular graphs without a cut vertex that are not doubly Eulerian (Erskine–Griggs–Lewis–Tuite, Problem 6.9)

## Status

- **Problem:** Problem 6.9 of G. Erskine, T. S. Griggs, R. Lewis and J. Tuite, *Mutually avoiding Eulerian circuits*, *Ars Math. Contemp.* **26** (2026) #P3.09, DOI [`10.26493/1855-3974.3220.12a`](https://doi.org/10.26493/1855-3974.3220.12a), arXiv [`2304.11021`](https://arxiv.org/abs/2304.11021): "Investigate whether for every $n \ge 14$, there exists a 4-regular graph of order $n$ which is not doubly Eulerian and does not contain a cut vertex."
- **Outcome:** **Answered affirmatively for every $n \ge 15$.** An explicit infinite family of simple 4-regular graphs without a cut vertex that are not doubly Eulerian covers every order $n \ge 15$. **The single order $n = 14$ remains open.**
- **Lean 4 formalization:** [`lean/Conjectures/ErskineDoublyEulerianNoCutVertex.lean`](../../lean/Conjectures/ErskineDoublyEulerianNoCutVertex.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Construction

$K = K_5 - e$ (attachments $\alpha, \omega$ of degree 3), $F_r = C_r(1,2) - \{0,1\}$ for $5 \le r \le 9$, and

$$G(b, d, r) = \mathrm{ring}(B_0, K^b, C, F_r, K^d), \qquad B_0 = C = K,$$

the blocks in this cyclic order joined by single edges $\omega_i\alpha_{i+1}$. It is simple, 4-regular, Hamiltonian (hence without a cut vertex) and of order $10 + 5(b+d) + r$. With $d \ge 0$, $b \in \{d, d+1\}$, $5 \le r \le 9$ these orders are exactly the integers $n \ge 15$. No pair of avoiding Eulerian circuits starts at $s = \alpha(B_0)$: a two-edge-cut counting lemma fixes the times at which the two walkers enter $C$ at $10b + 10$ and $10d + 2r + 1$, which differ by at most 9, and two walkers inside $K_5 - e$ at consecutive times always meet or are adjacent. See [`PROOF.md`](PROOF.md).

The order-15 member is $\mathrm{ring}(K, K, F_5)$, three copies of $K_5 - e$ in a ring ($b = d = 0$, $r = 5$).

## Definitions (as in the paper, §1)

For an Eulerian graph with $m$ edges, Eulerian circuits $C_1 = u, v_1, \dots, v_{m-1}, u$ and $C_2 = u, w_1, \dots, w_{m-1}, u$ are *avoiding* if $v_i \ne w_i$ and $v_i \not\sim w_i$ for $1 \le i \le m-1$. A graph is *doubly Eulerian* if it has a pair of avoiding Eulerian circuits starting from every vertex. The Lean definitions `IsEulerianCircuit`, `AreAvoiding`, `HasAvoidingPairAt`, `IsDoublyEulerian` are copied from [`ErskineDoublyEulerianGamma.lean`](../../lean/Conjectures/ErskineDoublyEulerianGamma.lean) (Problem 6.8). `IsFourRegular G` is `∀ v, G.degree v = 4`, and `HasNoCutVertex G` is `G.Connected ∧ ∀ v, (G.induce {w | w ≠ v}).Connected`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `erskine_problem_6_9_ge_fifteen` | `∀ n, 15 ≤ n → ∃ G : SimpleGraph (Fin n), IsFourRegular G ∧ HasNoCutVertex G ∧ ¬IsDoublyEulerian G`. |
| `ringGraph_fourRegular` | `ringGraph b d r` is 4-regular for $r \ge 5$. |
| `ringGraph_noCutVertex` | `ringGraph b d r` is connected and has no cut vertex. |
| `ringGraph_not_hasAvoidingPairAt` | For $5 \le r \le 9$, $b \in \{d, d+1\}$: no avoiding pair starts at $\alpha(B_0)$ (label $5d$). |
| `ringGraph_not_doublyEulerian` | Hence `¬IsDoublyEulerian (ringGraph b d r)`. |
| `two_edge_cut_contiguous` | In a 4-regular graph, a circuit starting outside a set $S$ with two boundary edges is in $S$ during one interval of $2\lvert S\rvert$ steps, entering and leaving through different boundary edges. |
| `k5_minus_e_no_consec_avoid` | In $K_5 - e$, two walkers at distinct non-adjacent vertices are equal or adjacent after one step each. |
| `visits_eq_two`, `card_times` | An Eulerian circuit of a 4-regular graph departs from each vertex exactly twice. |
| `hasNoCutVertex_of_cycle` | A graph on `Fin n` ($n \ge 3$) containing the cycle $0, 1, \dots, n-1, 0$ has no cut vertex. |

`ringGraph b d r := ringGraphK (10 + 5(b+d)) r` on `Fin (10 + 5(b+d) + r)` uses labels for which $0, 1, \dots, n-1, 0$ is a Hamiltonian cycle; the module docstring and `verify.py` give the isomorphism with $\mathrm{ring}(B_0, K^b, C, F_r, K^d)$.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (about 20 s). It checks structure, the isomorphism with the block description and the cut boundaries for $d \le 3$, the $K_5 - e$ lemma, the cut lemma on random Eulerian circuits, the timing window and coverage of $15 \le n \le 2000$, and runs an exhaustive search showing no avoiding pair at $s$ for $n = 15, 16, 20$ (with a positive control on $C_{10}(2,3)$).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
