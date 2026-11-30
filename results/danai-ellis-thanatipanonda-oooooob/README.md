# Disproof of Danai–Ellis–Thanatipanonda Conjecture 2.2 (`DML` 18, 2026)

## Status

- **Conjecture:** Version B of Generalized OOOOOOB, Conjecture 2.2 in A. Danai, P. Ellis, and T. A. Thanatipanonda, *Generalizing OOOOOOB*, *Discrete Mathematics Letters* **18** (2026), 129–136, DOI [`10.47443/dml.2026.142`](https://doi.org/10.47443/dml.2026.142) ([arXiv:2605.23213v1](https://arxiv.org/abs/2605.23213v1)).
- **Outcome:** **Disproved.** At $n = 6$, the positions $A = (0,1,0,0,0,8)$ (P) and $A' = (0,1,0,0,6,8)$ (N, moving to the P-position $Q = (0,1,0,0,7,7)$) have identical lower parities and top count $a_6 = 8 = 2 \cdot 6 - 4$. By a $\kappa_7$-periodicity certificate, the same pair $(0,1,0,0,0,t)$ (P) vs $(0,1,0,0,6,t)$ (N) works for every $t \ge 3$, so no threshold repairs $n = 6$. Further counterexamples occur at $n = 7$ (including all even $a_7 \ge 8$) and $n = 8$. Conversely, Conjecture 2.2 holds for $n = 3, 4, 5$, with sharp threshold $2n - 4$.
- **Lean 4 formalization:** [`lean/Conjectures/OooooobVersionB.lean`](../../lean/Conjectures/OooooobVersionB.lean) (Lean 4 `v4.33.1` + Mathlib, standard axioms only). Proves `isP_iff`, the general transfer lemma `kappa_periodicity_transfer`, the $n = 6$ disproof (`A_isP`, `Q_isP`, `Aprime_moves_to_Q`, `Aprime_isN`, `conjecture_2_2_false`), and the positive cases `parity_above_3` and `parity_above_4`.
- **Python verification scope:** [`verify.py`](verify.py) (stdlib-only) independently verifies the $n = 6, 7, 8$ direct witnesses, the $\kappa_c$-periodicity certificates for $n = 3, 4, 5, 6, 7$, the $n = 5$ positive case, threshold sharpness for $n = 3, 4, 5$, the $n = 6$ infinite family ($t \ge 3$) and $16$ mixed parity classes, and the $n = 7$ even-top-count family.
- **Preprint:** [`paper.pdf`](paper.pdf), compiled from [`paper.tex`](paper.tex) · Zenodo DOI pending.
- **Audit:** [`AUDIT.md`](AUDIT.md) (independent read-only Sonnet audit: `PASS` after Gate 1 & Gate 5 fixes).

## Contents

- [`PROOF.md`](PROOF.md) gives the self-contained recurrence, certificate, transfer lemma, witnesses, and positive cases.
- [`verify.py`](verify.py) is a standalone standard-library verifier (`python -O -W error results/danai-ellis-thanatipanonda-oooooob/verify.py`, printing `ALL CHECKS PASSED`).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) is the accompanying preprint.
