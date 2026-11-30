# Proof of Bickel–Hong Conjecture 1.4 (`ELA` 42, 2026)

## Status

- **Conjecture:** Conjecture 1.4 of K. Bickel and Y. Hong, *Stable polynomials via undirected colored graphs*, *Electronic Journal of Linear Algebra* **42** (2026), 213–238, DOI [`10.13001/ela.2026.9645`](https://doi.org/10.13001/ela.2026.9645) ([arXiv:2506.12624](https://arxiv.org/abs/2506.12624)): for an $n$-vertex simple graph $G_A$ with shortest $v_1$–$v_n$ path of length $\ell \ge 1$, the stable polynomial $p_A^t$ has contact order $2\ell + 2$ at $(-1, -1)$ for every $t \in (0, 1)$ (the $t = 0$ half, contact order $2\ell$ at $(-1, 1)$, was proved by Adlin–Thai–Tiscareno–Tully-Doyle, *Linear Algebra Appl.* **731** (2026), 1–21 / `arXiv:2410.10695v2`, who explicitly left $t \in (0, 1)$ open).
- **Outcome:** **Proved for every graph with $v_1, v_n$ connected and every $t \in (0, 1)$** via a half-page Schur-complement Wronskian identity $W = (1 - t)\,\delta^4 w_1^4 \rho_{1c}^2$, which also yields a short independent proof of the $t = 0$ case $2\ell$.
- **Lean 4 formalization:** [`lean/Conjectures/BickelHongContactOrder.lean`](../../lean/Conjectures/BickelHongContactOrder.lean) (Lean 4 `v4.33.1` + Mathlib, standard axioms only). Formalizes the complete algebraic core: `block_inverse_topLeft`, `delta_coeff_zero`, `wronskianPos_eq`, `wronskianZero_eq`, `remark_hypotheses_pos`, `remark_hypotheses_zero`, `P1c_natTrailingDegree`, `contact_order_pos` ($2\ell + 2$), and `contact_order_zero` ($2\ell$). The analytic bridge from the bidisk contact-order definition to the algebraic Wronskian order uses Bickel–Hong's Remark 3.1 (independently sanity-checked on the paper's printed Figure 1 polynomials in `verify.py` Part C).
- **Python verification:** [`verify.py`](verify.py) (stdlib-only) checks Remark 3.1 in exact arithmetic across $1{,}106$ connected graphs $\times 4$ values of $t \in \{0, 1/2, 1/3, 9/10\}$, verifies the closed-form Wronskian identity, and directly applies the bidisk definition to the paper's Figure 1 polynomials.
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Files

- [`PROOF.md`](PROOF.md): Complete self-contained proof.
- [`verify.py`](verify.py): Standalone verifier (`python -O -W error results/bickel-hong-contact-order/verify.py`, printing `ALL CHECKS PASSED`).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): Self-contained preprint.
