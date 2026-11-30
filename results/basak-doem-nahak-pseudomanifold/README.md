# Disproof of Basak–Doem–Nahak Pseudomanifold Coloring Conjectures (`EJGTA` 14(1), 2026)

## Status

- **Conjectures:** Conjectures 1 and 2 (and claimed Theorem 3.1) of B. Basak, V. Doem, and C. Nahak, *Coloring discrete pseudomanifolds*, *Electronic Journal of Graph Theory and Applications* 14(1) (2026), 127–137, DOI [`10.5614/ejgta.2026.14.1.8`](https://doi.org/10.5614/ejgta.2026.14.1.8) ([arXiv:2601.03592v1](https://arxiv.org/abs/2601.03592v1)): asking whether every discrete $d$-pseudomanifold $K$ satisfies $\chi(K) \le 2d + 1$ (Conjecture 1) or $\chi(K) \le \lceil 3(d + 1)/2 \rceil$ (Conjecture 2), alongside the paper's claimed upper bound $\chi(K) \le 2d + 2$ (Theorem 3.1) and join bounds (Theorems 5.1 and 5.2).
- **Outcome:** **Disproved for every $d \ge 2$:** finite discrete $d$-pseudomanifolds have **unbounded chromatic number**. In particular, for $d = 2$ (closed orientable discrete $2$-manifolds in Knill's sense), thickening the Mycielski graph $M_m$ produces a discrete $2$-pseudomanifold $T(M_m)$ with $\chi(T(M_m)) \ge m$, refuting Conjectures 1 and 2, Theorem 3.1, Knill's claimed $2d + 2$ bound at $d = 2$ (`arXiv:2106.14374`), and Knill's open question on whether every discrete $2$-manifold is $5$-colorable. Concrete verified witnesses include $T_6 = T(M_6)$ ($522$ vertices, $2124$ edges, $1416$ triangles, $\chi(T_6) \ge 6 > 5$) and $T_7 = T(M_7)$ ($1609$ vertices, $\chi(T_7) \ge 7 > 6$).
- **Prior-art note:** A. Newman (*Chromatic numbers of flag $3$-spheres*, `arXiv:2311.08499`, 2023) constructed flag $3$-spheres with unbounded chromatic number, which implicitly yields counterexamples for $d \ge 3$ via suspension. The $d = 2$ discrete surface construction here is new.
- **Lean 4 formalization:** [`lean/Conjectures/PseudomanifoldChromatic.lean`](../../lean/Conjectures/PseudomanifoldChromatic.lean) (complete, Lean 4 `v4.33.1` + Mathlib, standard axioms only).
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)) · Zenodo DOI pending.
- **Audit:** [`AUDIT.md`](AUDIT.md) (independent read-only Sonnet audit: `PASS` after doc/provenance fixes).

## Lean 4 Theorems

All public declarations live in `Conjectures.PseudomanifoldChromatic` (`PseudomanifoldChromatic` namespace):
- `mycielskian_triangleFree`, `mycielskian_twoNeighbors`, `mycielskian_not_colorable`, `triangleFree_unbounded`
- `rotationSystem_exists`, `thickening_isDiscretePseudomanifold`
- `suspension_isDiscretePseudomanifold`, `suspension_colorable_iff`, `suspension_chromaticNumber`
- `pseudomanifold_unbounded`: for every $d \ge 2$ and every $M \in \mathbb{N}$, there exists a finite discrete $d$-pseudomanifold $G$ with no $k$-coloring for any $k < M$.

## Files

- [`PROOF.md`](PROOF.md): Complete self-contained proof, consequences (Conjectures 1–2, Theorems 3.1, 5.1, 5.2, and Knill's $d = 2$ question), and explicit witness counts.
- [`verify.py`](verify.py): Standalone verification script (`python -O -W error results/basak-doem-nahak-pseudomanifold/verify.py`).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): Self-contained preprint.
