# Exact Formula and Disproof of Tout–Goupil–Al-Ayyoub Conjecture 4.1

## Status

- **Conjecture:** Conjecture 4.1, eq. (14), p. 107 of O. Tout, A. Goupil and I. Al-Ayyoub, *Explicit expression for the product of the classes of fixed-point free involutions*, *Discrete Mathematics Letters* **16** (2025), 100–107, [`doi:10.47443/dml.2025.140`](https://doi.org/10.47443/dml.2025.140). For $\lambda = (1^a, 2^{2b}) \vdash a+4b$, $a \ge 0$ and $b > 0$, it states
$$
c^{\lambda}_{\lambda\lambda} = \frac{(2b)!}{2\,b!}\Big(2 + a(a-1)b + \sum_{i=2}^{\lfloor a/2\rfloor}\binom{a}{2i}\binom{b}{i}(2i-1)\Big).
$$
- **Outcome:** **Disproved, with the exact value proved for all $a, b$:**
$$
c^{\lambda}_{\lambda\lambda} = \sum_{r=0}^{\min(b,\lfloor a/2\rfloor)} (2b-1)!!\; 2^{b-r}\binom{a}{2r}\binom{b}{r}\binom{2r}{r}.
$$
  The conjecture holds exactly when $a \le 7$ or $b \le 3$, and undercounts for every $a \ge 8$, $b \ge 4$. The two formulas differ by replacing $\binom{2i}{i}/2^{i-1}$ with $2i-1$, and these agree only for $i \le 3$. The smallest counterexample is $(a,b) = (8,4)$ in $S_{24}$: $c^{\lambda}_{\lambda\lambda} = 1\,725\,990$, while eq. (14) gives $1\,724\,520$.
- **Lean 4 formalization:** [`lean/Conjectures/ToutGoupilInvolutionClass.lean`](../../lean/Conjectures/ToutGoupilInvolutionClass.lean) (Lean `v4.33.1` + Mathlib, standard axioms only, no `sorry`). The structure coefficient is defined literally as a cardinality over $S_{a+4b}$ = `Equiv.Perm (Fin (a + 4 * b))`. The exact formula and the characterization are proved for all $a$ and $b$, not by computation. Only the final numerical evaluation at $(8,4)$ uses `decide`, and it runs on the closed formula.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, about 7 s) checks:
  - brute force over $S_n$ for 17 cases with $n \le 14$, and for a second representative $\sigma$;
  - an independent Frobenius character-table computation at $(6,3)$, $(8,4)$ and $(9,4)$;
  - the exact failure set for $a \le 16$, $b \le 8$;
  - the auxiliary identities used in the Lean file.
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)). Zenodo DOI pending.

## Lean theorems

| Lean name | Statement |
|---|---|
| `involution_prod_comm` | For involutions $p, \sigma$ in a group: $(p\sigma)^2 = 1 \iff p\sigma = \sigma p$ |
| `involution_count` | The involutions of an $n$-set with exactly $r$ transpositions number $\binom{n}{2r}(2r-1)!!$ |
| `isInvolutionClass_iff_isConj` | `IsInvolutionClass a b p` $\iff$ $p$ is conjugate to `canonSigma a b` in $S_{a+4b}$ (the class $C_\lambda$ of eq. (4)) |
| `coeffAt_eq_structCoeff` | The count at any $\sigma$ of type $\lambda$, on any finite type, equals `structCoeff a b` |
| `prefactor_eq` | $(2b)!/(2\cdot b!) = 2^{b-1}(2b-1)!!$ for $b \ge 1$ |
| `structCoeff_formula` | $c^{\lambda}_{\lambda\lambda} = \sum_{r \le \min(b,\lfloor a/2\rfloor)} (2b-1)!!\,2^{b-r}\binom{a}{2r}\binom{b}{r}\binom{2r}{r}$ for all $a, b$ |
| `structCoeff_formula_factorial` | $2^b c^{\lambda}_{\lambda\lambda} = \frac{(2b)!}{b!}\sum_{r} 2^{b-r}\binom{a}{2r}\binom{b}{r}\binom{2r}{r}$ |
| `central_binom_two`, `central_binom_three` | $\binom{4}{2} = 3 \cdot 2$, $\binom{6}{3} = 5 \cdot 2^2$ |
| `central_binom_gt` | $\binom{2i}{i} > (2i-1)2^{i-1}$ for $i \ge 4$ |
| `conjecture_4_1_iff` | For $b \ge 1$: `structCoeff a b = conjecturedCoeff a b` $\iff a \le 7 \lor b \le 3$ |
| `conjecture_4_1_lt_iff` | For $b \ge 1$: `conjecturedCoeff a b < structCoeff a b` $\iff 8 \le a \land 4 \le b$ |
| `smallest_counterexample` | `structCoeff 8 4 = 1725990` and `conjecturedCoeff 8 4 = 1724520` |
| `conjecture_4_1_false` | $\neg\,\forall a\, b,\ 1 \le b \to$ `structCoeff a b = conjecturedCoeff a b` |

`conjecturedCoeff a b` is eq. (14) with the prefactor read as $(2b)!/(2\cdot b!)$. This is the only reading that matches the small cases; [`PROOF.md`](PROOF.md) explains why.

## Files

- [`PROOF.md`](PROOF.md): complete self-contained proof with Lean names, the reading of eq. (14), and the character-table check.
- [`verify.py`](verify.py): standalone verifier. Running `python -O -W error results/tout-goupil-involution-class/verify.py` prints `ALL CHECKS PASSED`.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
