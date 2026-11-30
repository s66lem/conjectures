# Allow sequences of $n$-cycle patterns with loops (Cavers–Charette–Colvin–Vander Meulen, Question 6.1)

## Status

- **Question:** Question 6.1 of M. Cavers, C. Charette, E. Colvin and K. N. Vander Meulen, *Combinatorial considerations for the number of distinct eigenvalues of a matrix*, *Electronic Journal of Linear Algebra* **41** (2025), 669–693, DOI [`10.13001/ela.2025.9507`](https://doi.org/10.13001/ela.2025.9507): "What is the allow sequence for the $n$-cycle based on the number of loops, for $n \ge 7$?" The paper settles $n \le 6$ (Theorem 4.12).
- **Outcome:** **Resolved for all $n \ge 2$ and all $0 \le \ell \le n$.** A real matrix whose digraph is the directed $n$-cycle with $\ell$ loops can have exactly $k$ distinct eigenvalues iff

$$n - N(n, \ell) \le k \le n, \qquad N(n, 0) = 0, \quad N(n, \ell) = \min\left( \left\lfloor \frac{n}{2} \right\rfloor,\ \left\lfloor \frac{\ell + 1}{2} \right\rfloor + [\,n, \ell \text{ both even}\,] \right) \ (\ell \ge 1).$$

  This confirms the authors' expectation that for odd $n$ and $\ell = 2$ the value $n - 2$ never occurs.
- **Lean 4 formalization:** [`lean/Conjectures/CaversCycleAllowSequence.lean`](../../lean/Conjectures/CaversCycleAllowSequence.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only). It proves the full theorem, including the analytic realization lemma.
- **Python verification:** [`verify.py`](verify.py) (`mpmath`) checks the closed form of $N(n, \ell)$ against a brute-force search over root arrangements for $n \le 12$, reproduces Theorem 4.12 of the paper for $n \le 6$, builds explicit matrices realizing every allowed value for $n = 7, 8$, and checks the characteristic-polynomial formula on random cycle-pattern matrices.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Lean theorems

| Theorem | Statement |
|---|---|
| `charpoly_cyclePattern` | For $A$ with the cycle pattern, $\det(zI - A) = \prod_i (z - a_{ii}) - \prod_i a_{i, i+1}$. |
| `repeated_roots_eq_critical_hits`, `card_roots_toFinset_add` | Lemma 1: for real $d$ and $w \ne 0$, the number of distinct roots of $h - w$ plus $\lvert C_w \rvert$ equals $n$, where $h = \prod (z - d_i)$ and $C_w$ is the set of real critical points of $h$ with $h = w$. |
| `rootMultiplicity_le_two`, `one_lt_rootMultiplicity_iff` | Every root of $h - w$ has multiplicity at most $2$; multiplicity $2$ exactly on $C_w$. |
| `critSet_card_le` | $\lvert C_w \rvert \le N(n, \ell)$, with $\ell$ the number of nonzero $d_i$. |
| `upper_bound_distinct` | $n - N(n, \ell) \le q(A) \le n$ for every $A$ with the pattern. |
| `critical_values_surjective` | Realization lemma: for any multiplicities, every vector of critical values in the sign-rule orthant is attained (open, closed and connected image). |
| `lower_bound` | Every $n - j$ with $j \le N(n, \ell)$ is attained. |
| `allow_sequence_iff` | Main theorem: $(\exists A,\ \text{pattern} \land q(A) = k) \iff n - N(n, \ell) \le k \le n$. |
| `odd_n_two_loops_forbids_n_sub_2` | For odd $n \ge 3$ and $\ell = 2$, $q(A) = n - 2$ is impossible. |

Here $q(A)$ is `numDistinctEigenvalues A`, the number of distinct complex roots of the characteristic polynomial, and $N(n, \ell)$ is `N_max n ℓ`.

## Allow sequences for $n = 7$

Entry $k$ of the sequence is $1$ iff some matrix has exactly $k$ distinct eigenvalues.

| $\ell$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $N(7, \ell)$ | 0 | 1 | 1 | 2 | 2 | 3 | 3 | 3 |
| allow sequence | 0000001 | 0000011 | 0000011 | 0000111 | 0000111 | 0001111 | 0001111 | 0001111 |

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (about 30 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
