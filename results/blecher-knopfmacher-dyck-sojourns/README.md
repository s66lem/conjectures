# Dyck paths with first sojourn highest (Blecher–Knopfmacher, CDM 20(2), p. 106)

## Status

- **Problem:** Conjecture at the end of Section 5 (p. 106) of A. Blecher and A. Knopfmacher, *Dyck paths with first sojourn highest*, *Contributions to Discrete Mathematics* **20**(2) (2025), 98–108, [cdm.ucalgary.ca/article/view/74008](https://cdm.ucalgary.ca/article/view/74008): "The number of Dyck paths of semilength n having r sojourns with the first sojourn being strictly the highest is equal to the number of Dyck paths of the same semilength having at least r + 1 sojourns in which the first is weakly highest."
- **Outcome:** **Proved** for all $n, r \ge 1$ with $(n, r) \ne (1, 1)$, by an explicit bijection that lowers the height of the first sojourn by exactly $1$. At $(n, r) = (1, 1)$ the counts are $1$ (the path $ud$) and $0$.
- **Lean 4 formalization:** [`lean/Conjectures/BlecherKnopfmacherDyckSojourns.lean`](../../lean/Conjectures/BlecherKnopfmacherDyckSojourns.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

Let $V_H(n, r)$ be the set of Dyck paths of semilength $n$ with exactly $r$ sojourns whose first sojourn has height $H$ and is strictly higher than the others, and $W_H(n, r)$ the set of Dyck paths of semilength $n$ with at least $r + 1$ sojourns whose first sojourn has height $H$ and is at least as high as the others. Then $|V_{h+1}(n, r)| = |W_h(n, r)|$ for all $r, h \ge 1$. Write a path of $V_{h+1}(n, r)$ as $u\,Q\,d\,E_1 \cdots E_{r-1}$ and split $Q = A D' B$ at its first sojourn $D'$ of height $h$; the bijection is
$$u(AD'B)d\,E_1\cdots E_{r-1} \;\longmapsto\; D'\,(uAd)\,E_1\cdots E_{r-1}\,B.$$
Summing over $h$ gives the conjecture, since the first sojourn of a path in $V(n, r)$ has height $\ge 2$ unless the path is $ud$.

## Lean definitions

Step words are `List Bool` (`true` = $u$). `IsDyck w` says `level w = 0` and every prefix `w.take k` has nonnegative level; `height` is the maximal prefix level (`height_spec`); `dyckPaths n` is the `Finset` of Dyck words of length `2 * n`. `sojourns w` cuts `w` after each return to level `0`; `IsPrimitive s` says `s` is a nonempty Dyck path with positive level strictly inside. `V n r` and `W n r` filter `dyckPaths n` by the sojourn count (`= r`, resp. `≥ r + 1`) and by `FirstStrictlyHighest` / `FirstWeaklyHighest` on the sojourn list; `Vh n r h` and `Wh n r h` further fix the height of the first sojourn.

## Lean theorems

| Theorem | Statement |
|---|---|
| `sojourns_bijection` | For a Dyck path `w`, `(sojourns w).flatten = w` and every sojourn is primitive; for a list `L` of primitive paths, `L.flatten` is a Dyck path and `sojourns L.flatten = L`. |
| `blecher_knopfmacher_refined` | `1 ≤ r → 1 ≤ h → (Vh n r (h + 1)).card = (Wh n r h).card`. |
| `blecher_knopfmacher_conjecture` | `1 ≤ r → (n, r) ≠ (1, 1) → (V n r).card = (W n r).card`. |
| `blecher_knopfmacher_one_one` | `(V 1 1).card = 1 ∧ (W 1 1).card = 0`. |

The maps are `phi` and `psi`; `phi_mem` and `psi_mem` show that they map between the refined sets and are mutually inverse.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 15 s. It checks $|V(n,r)| = |W(n,r)|$ for $n \le 11$ (with the $(1,1)$ exception), the refined identity for $n \le 10$, the paper's printed values $1, 2, 6, 19, 61, 200, 671$ of $|V(n, 2)|$ for $3 \le n \le 9$, and that the map is a bijection with the stated inverse and height shift for $n \le 9$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

arXiv, Zenodo, GitHub and web searches for the conjecture found only the source paper and earlier work on sojourns (Prodinger, DMTCS 2008; Baril–Kirgizov–Petrossian); no resolution was found.
