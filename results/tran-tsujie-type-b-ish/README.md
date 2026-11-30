# Type B deleted Shi and Ish arrangements (Tran–Tsujie, ALCO 8(1), Conjecture 1.17)

## Status

- **Problem:** Conjecture 1.17 of T. N. Tran and S. Tsujie, *A type B analog of the Ish arrangement*, *Algebraic Combinatorics* **8**(1) (2025), 267–294, [doi:10.5802/alco.405](https://doi.org/10.5802/alco.405), [arXiv:2304.12022](https://arxiv.org/abs/2304.12022): for every digraph $G$ the type B deleted Shi arrangement $\mathcal S(G)$ and the type B deleted Ish arrangement $\mathcal I(G)$ have the same characteristic polynomial. The paper proves this when the cones are free (Theorem 1.16).
- **Outcome:** **Proved** for every $\ell$ and every digraph $G$, with the explicit common value
  $$\chi_{\mathcal S(G)}(t) = \chi_{\mathcal I(G)}(t) = \sum_{k \ge 0} (-1)^k r_k(G) \prod_{s=k}^{\ell-1} (t - 1 - 2s),$$
  where $r_k(G)$ is the number of $k$-rook placements on the board with a cell $(i, j)$ for each edge $(i, j)$ and a cell $(i, \ell+1)$ for each loop $i$. The complements in $(\mathbb Z/q\mathbb Z)^\ell$ have this many points for every odd $q \ge 2\ell + 1$, prime or not.
- **Lean 4 formalization:** [`lean/Conjectures/TranTsujieTypeBIsh.lean`](../../lean/Conjectures/TranTsujieTypeBIsh.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`). Both the $\mathbb Z/q\mathbb Z$ point counts and the characteristic polynomial identity are proved without hypotheses; the finite field method is proved in the file.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

Let $G = ([\ell], E_G, L_G)$ with $L_G \subseteq [\ell]$ and $E_G \subseteq \{(i, j) : 1 \le i < j \le \ell\}$ (Definition 1.15). With $\mathrm{Cox}(B_\ell) = \{x_i = 0\} \cup \{x_i \pm x_j = 0 : i < j\}$,
$$\mathcal S(G) = \mathrm{Cox}(B_\ell) \cup \{x_i = 1 : i \in L_G\} \cup \{x_i - x_j = 1 : (i, j) \in E_G\},$$
$$\mathcal I(G) = \mathrm{Cox}(B_\ell) \cup \{x_i = 1 : i \in L_G\} \cup \{x_i = \ell + 2 - j : (i, j) \in E_G\}.$$

For odd $q = 2m + 1 \ge 2\ell + 1$, inclusion–exclusion over the board cells reduces both counts to rook placements. A set of cells that is not a rook placement forces two coordinates into the same $\pm$-class or a coordinate to $0$. For a rook placement $T$ with $|T| = k$ both sides give $\prod_{s=k}^{\ell-1} 2(m - s)$ points. On the Ish side $k$ coordinates are fixed to distinct values in $[1, \ell]$. On the Shi side the cells form vertex-disjoint paths whose values are consecutive integers, and the count comes from a folding lemma and stars and bars. See [`PROOF.md`](PROOF.md).

## Lean definitions

Indices are `0`-based, so an edge $(i, j)$ gives the Ish hyperplane $x_i = \ell + 1 - j$. A hyperplane is `AffineHyperplane ℓ := (Fin ℓ → ℤ) × ℤ`, read as $\sum_k a_k x_k = c$. `Digraph ℓ` has fields `L`, `E` and `lt_of_mem`. `coxArr`, `shiArr G` and `ishArr G` are explicit `Finset`s of hyperplanes, and `inCompl 𝒜 x` (with `inS`, `inI`) says that `x` lies on none of them. `board G : Finset (Fin ℓ × Fin (ℓ + 1))` is the rook board, `rookNum G k` counts its `k`-rook placements, and `rookVal G q` and `rookPoly G` are the rook formula as an integer and as a polynomial.

`charPoly 𝒜` is Whitney's formula: the sum over subsets `S ⊆ 𝒜` whose system is solvable over `ℚ` (`ConsistentQ S`) of `(-1)^|S| * X^(ℓ - rankQ S)`, where `rankQ S` is the rank over `ℚ` of the coefficient matrix `coeffMat S`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `card_complement_S_eq_rook` | `Odd q → 2ℓ + 1 ≤ q →` the number of `x : Fin ℓ → ZMod q` off `S(G)` equals `rookVal G q`. |
| `card_complement_I_eq_rook` | The same for `I(G)`. |
| `card_complement_S_eq_I` | The two complement counts are equal for every odd `q ≥ 2ℓ + 1`. |
| `finite_field_method` | For every finite set `𝒜` of integer hyperplanes there is `P₀` with `#{x : Fin ℓ → ZMod p off 𝒜} = (charPoly 𝒜).eval p` for all primes `p ≥ P₀`. |
| `charPoly_eq_rookPoly` | If the complement counts of `𝒜` agree with `rookVal G q` for all odd `q ≥ 2ℓ + 1`, then `charPoly 𝒜 = rookPoly G`. |
| `tran_tsujie_conjecture_1_17` | `charPoly (shiArr G) = charPoly (ishArr G) ∧ charPoly (shiArr G) = rookPoly G`. |

Supporting results: `card_IE` (inclusion–exclusion), `card_IT` and `card_ST` (count for one cell set on each side), `card_ExtCfg` (Ish side), `card_Cfg_contract`, `card_Cfg_empty` and `card_Cfg` (Shi side), `count_subsystem`, `rank_map_eq` and `card_solutions` (linear algebra for the finite field method). The Lean proof of the Shi count contracts each path into an integer block and counts block placements by recursion on the largest class, instead of the stars-and-bars argument in `PROOF.md`.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 6 s. It computes $\chi$ exactly by Whitney's formula over $\mathbb Q$ for all 144 arrangements with $\ell \le 3$, checks the complement counts in $(\mathbb Z/q\mathbb Z)^\ell$ for every digraph and every odd $q$ with $5 \le q \le 13$ ($\ell = 2$), $7 \le q \le 15$ ($\ell = 3$), $9 \le q \le 15$ ($\ell = 4$) and $q = 11$ ($\ell = 5$), including the composite moduli $9$ and $15$, and checks the block-placement count directly.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
