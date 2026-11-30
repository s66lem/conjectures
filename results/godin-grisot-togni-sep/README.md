# Resolution of Godin–Grisot–Togni Conjectures on Separation List Coloring of $K_n$ (`EJGTA` 13(1), 2025)

## Status

- **Conjectures:** Conjectures 1, 2, and 3 of J.-C. Godin, R. Grisot, and O. Togni, *On list coloring with separation of the complete graph and set system intersections*, *Electronic Journal of Graph Theory and Applications* **13**(1) (2025), 57–74, DOI [`10.5614/ejgta.2025.13.1.5`](https://doi.org/10.5614/ejgta.2025.13.1.5) ([arXiv:2209.03436](https://arxiv.org/abs/2209.03436)).
- **Outcomes:**
  - **Conjecture 3 (`2b ≤ a < 3b`, the sole open case):** **Proved completely:** $\mathrm{sep}(K_4, a, b) = \lceil (4a - 6b - 1)/3 \rceil$ for all $b \ge 1$ and $2b \le a < 3b$. Combined with the paper's Propositions 4.2 and 4.3, this completes the exact formula for $\mathrm{sep}(K_4, a, b)$ for all $a, b$.
  - **Conjecture 1:** **Disproved for every $n \ge 4$:** the number $|\mathcal{L}(n, a)|$ of proper-intersection vectors grows at least as $(\lfloor a / (2^{n-1} - 1) \rfloor + 1)^{2^n - n - 1}$, so it cannot equal any polynomial in $a$ of degree at most $n + 1$.
  - **Conjecture 2 (lower half):** **Proved for all $n \ge 2$, $p \ge 1$, $pb \le a$:** $\mathrm{sep}(K_n, a, b) \ge \lfloor (2pa - p(p+1)b)/(n-1) \rfloor \ge \lceil (2pa - p(p+1)b)/(n-1) \rceil - 1$. (The upper half $\varepsilon \le 0$ for general $n \ge 5$ remains open.)
- **Lean 4 formalization:** [`lean/Conjectures/GodinGrisotTogniSep.lean`](../../lean/Conjectures/GodinGrisotTogniSep.lean) (Lean 4 `v4.33.1` + Mathlib, standard axioms only). Proves all three results end-to-end: `hasBColoring_iff_hall`, `counting_lemma`, `conjecture_2_lower_bound`, `conjecture_3_lower_bound`, `conjecture_3_upper_bound`, `conjecture_3_exact`, `properVec_card_lower_bound`, and `conjecture_1_disproved`.
- **Python verification:** [`verify.py`](verify.py) (stdlib-only) independently checks the construction, lower-bound inequalities, and closed form for all $45{,}150$ pairs $(a, b)$ with $b \le 300$, brute-forces $\mathrm{sep}(K_4, a, b)$ for $b \le 3$, reproduces Proposition 2.1 for $n = 3$, and computes exact $|\mathcal{L}(4, a)|$ for $0 \le a \le 8$ with nonzero $6$th finite differences.
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Files

- [`PROOF.md`](PROOF.md): Complete self-contained proofs of Conjecture 3, Conjecture 1 disproof, and Conjecture 2 lower bound.
- [`verify.py`](verify.py): Standalone verifier (`python -O -W error results/godin-grisot-togni-sep/verify.py`, printing `ALL CHECKS PASSED`).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): Self-contained preprint.
