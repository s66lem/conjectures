# Doubly Eulerian graphs $\Gamma(a, b, c)$ (Erskine–Griggs–Lewis–Tuite, Problem 6.8)

## Status

- **Problem:** Problem 6.8 of G. Erskine, T. S. Griggs, R. Lewis and J. Tuite, *Mutually avoiding Eulerian circuits*, *Ars Math. Contemp.* **26** (2026) #P3.09, DOI [`10.26493/1855-3974.3220.12a`](https://doi.org/10.26493/1855-3974.3220.12a), arXiv [`2304.11021`](https://arxiv.org/abs/2304.11021): "Prove necessary and sufficient conditions on the parameters $a, b, c$ for the graph $\Gamma(a, b, c)$ to be doubly Eulerian. In particular, prove that there exists a Hamiltonian edge-minimal doubly Eulerian graph of order $n$ and edge excess 3 for all odd $n \ge 15$."
- **Outcome:** **Resolved.** For $a, b, c \ge 1$, $\Gamma(a, b, c)$ is doubly Eulerian iff $a, b, c$ are even, $\min(a, b, c) \ge 4$ and $\max(a, b, c) - \min(a, b, c) \le 2$. Hence a doubly Eulerian $\Gamma$ of order $n$ exists iff $n$ is odd and $n \ge 15$, and it is unique up to isomorphism: $\Gamma(2k, 2k, 2k)$, $\Gamma(2k, 2k, 2k+2)$, $\Gamma(2k, 2k+2, 2k+2)$ for $n = 6k+3, 6k+5, 6k+7$ ($k \ge 2$).
- **Lean 4 formalization:** [`lean/Conjectures/ErskineDoublyEulerianGamma.lean`](../../lean/Conjectures/ErskineDoublyEulerianGamma.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only) checks the theorem by brute force for all $\Gamma(a, b, c)$ with $n \le 39$, simulates the explicit circuit pairs for all region triples with $\max \le 40$, reproduces the exhaustive searches for $\Gamma(2,2,2)$, $\Gamma(2,2,4)$, $\Gamma(2,4,4)$, and checks the closed-form circuits used in Lean.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Definitions (as in the paper, §1)

For an Eulerian graph with $m$ edges, Eulerian circuits $C_1 = u, v_1, \dots, v_{m-1}, u$ and $C_2 = u, w_1, \dots, w_{m-1}, u$ are *avoiding* if $v_i \ne w_i$ and $v_i \not\sim w_i$ for $1 \le i \le m-1$. A graph is *doubly Eulerian* if it has a pair of avoiding Eulerian circuits starting from every vertex. $\Gamma(a, b, c)$ is the Hamiltonian cycle $u\,A\,v\,B\,w\,C\,u$ ($a, b, c$ internal vertices on $A, B, C$) plus the triangle $uvw$; every Hamiltonian Eulerian graph of edge excess 3 has this form.

## Lean theorems

| Theorem | Statement |
|---|---|
| `isDoublyEulerian_gamma_iff` | For $a, b, c \ge 1$: `IsDoublyEulerian (Gamma a b c) ↔ Even a ∧ Even b ∧ Even c ∧ 4 ≤ min a (min b c) ∧ max a (max b c) - min a (min b c) ≤ 2`. |
| `isDoublyEulerian_gamma_iff_sorted` | For $1 \le a \le b \le c$: doubly Eulerian iff all even, $a \ge 4$, $c \le a + 2$. |
| `exists_doublyEulerian_gamma_iff` | Some $\Gamma(a, b, c)$ with $a + b + c + 3 = n$ is doubly Eulerian iff $n$ is odd and $n \ge 15$. |
| `existsUnique_doublyEulerian_gamma` | For odd $n \ge 15$ there is exactly one sorted triple of order $n$. |
| `doublyEulerian_gamma_family` | $\Gamma(2k,2k,2k)$, $\Gamma(2k,2k,2k+2)$, $\Gamma(2k,2k+2,2k+2)$ are doubly Eulerian for $k \ge 2$. |
| `not_isDoublyEulerian_gamma_of_order` | No $\Gamma$ of even order or order $\le 13$ is doubly Eulerian. |
| `not_de_of_odd`, `not_de_of_unbal` | Necessity: parity and balance ($b \ge c + 4$ excluded when $a$ is even). |
| `not_de_222`, `not_de_224`, `not_de_244` | The three exceptional graphs, by `decide +kernel` on a search with soundness lemma `sound_nat`. |
| `suff` | Sufficiency: an avoiding pair from every vertex in the region (`pair_u`, `pair_A`, `pair_H` plus `rotIso`, `reflIso`). |

`IsEulerianCircuit G x m p` requires `p 0 = x`, `p m = x`, consecutive vertices adjacent, and `t ↦ s(p t, p (t+1))` a bijection from `{t < m}` onto `G.edgeSet`. `AreAvoiding G m p q` requires `p t ≠ q t ∧ ¬ G.Adj (p t) (q t)` for `0 < t < m`.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (about 15 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
