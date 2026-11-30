# Disproof of Conjecture 5.1 on anti-van der Waerden numbers of graph products with trees

## Status

- **Conjecture 5.1.** Berikkyzy, Miller, Sprangel, Walker, and Warnberg conjectured that $\mathrm{aw}(T\square G,k)=k$ whenever $T$ is a $k$-peripheral tree and $G$ is nontrivial and connected. [EJGTA 14(2) (2026), 273–290](https://doi.org/10.5614/ejgta.2026.14.2.2) · [arXiv:2310.20462](https://arxiv.org/abs/2310.20462)
- **Disproved for every $k\ge4$.** The star $K_{1,k}$ and $K_2$ meet the hypotheses, yet $\mathrm{aw}(K_{1,k}\square K_2,k)>k$. For $k=4$, the exact value under the paper's consecutive-distance definition is $5$. [Proof](PROOF.md)
- **Preprint.** Zenodo DOI pending. [PDF](paper.pdf) · [TeX source](paper.tex)
- **Audit.** [`AUDIT.md`](AUDIT.md) (independent cross-model audit: `PASS`).

## Proof

The coloring assigns one color to an entire class of the bipartite product graph and distributes the other $k-1$ colors across the other class. Distinct vertices in the same class are at distance $2$. Vertices in opposite classes are at distance $1$ or $3$. In any rainbow ordering, exactly one position belongs to the monochromatic class. An edge incident to that position has odd length. At least one of the disjoint pairs of positions $(1,2)$ and $(3,4)$ avoids it and has length $2$.

## Verification

The Lean module uses Mathlib's graph distance, diameter, tree predicate, and Cartesian product. All public theorems below belong to the namespace `AntiVanDerWaerdenCartesian`. [Lean source](../../lean/Conjectures/AntiVanDerWaerdenCartesian.lean)

- `star_is_tree`, `star_dist_formula`, `star_k_peripheral`, and `kTwo_nontrivial_connected` establish the factor hypotheses and star distances.
- `box_distance_formula` computes the product graph distance. `counterColor_surjective` proves exactness.
- `counterexample_all_k` excludes rainbow consecutive-distance progressions for every $k\ge4$. `genuine_implies_consecutive` and `counterexample_no_genuine_ap` cover the all-pairs distance definition.
- `anti_van_der_waerden_above_all_k` proves the strict inequality for the least positive forcing color count.

The independent Python verifier computes shortest paths by breadth-first search, checks the construction under both definitions for $4\le k\le8$, and checks all $42{,}525$ partitions of the ten vertices into five colors. This exhaustive step supplies the upper bound at $k=4$. Run `python -O -W error verify.py` from this directory. [Verifier](verify.py)
