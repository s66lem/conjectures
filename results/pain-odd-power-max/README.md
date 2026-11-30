# Proof of Pain's Odd-Power Conjecture on Maxima of Partial Sums over the Symmetric Group

## Status

- **Conjecture:** Section 3 of J.-C. Pain, *Maxima of Partial Sums over the Symmetric Group*, *INTEGERS* **26** (2026), #A125 (published November 23, 2026), [`doi:10.5281/zenodo.24472869`](https://doi.org/10.5281/zenodo.24472869). For odd $q$, the paper conjectures that the maximum of $F_{q,n}(\sigma) = \sum_{k=1}^n (k-\sigma(k))^q$ over $S_n$ is attained in the shift-and-reverse family $\sigma_{n,s} = (1+s, \dots, n, s, s-1, \dots, 1)$ with $1 \le s \le \lfloor n/2 \rfloor$. The paper checked this by brute force for $n \le 12$ only.
- **Outcome:** **Proved for every odd $q \ge 1$ and every $n \ge 2$:**
$$
\max_{\sigma \in S_n} F_{q,n}(\sigma) = \max_{1 \le s \le \lfloor n/2 \rfloor} \Big( \sum_{i=1}^{s} (n-2i+1)^q - (n-s)s^q \Big).
$$
  Any $s$ with $\Delta(s) \ge 0 \ge \Delta(s+1)$ is a global maximiser. The proof is elementary:
  - choose a linear correction $h(x) = x^q - cx$ at a local maximiser $s$;
  - bound the nonpositive displacements by convexity;
  - bound the positive displacements by a weak-majorization (Tomić–Weyl) inequality against $p_i = \max(n-2i+1, 0)$.
- **Lean 4 formalization:** [`lean/Conjectures/PainOddPowerMax.lean`](../../lean/Conjectures/PainOddPowerMax.lean) (Lean `v4.33.1` + Mathlib, standard axioms only, no `sorry`). The file proves the complete theorem for all odd $q$ and all $n \ge 2$, with no computational steps.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, about 13 s) checks:
  - the paper's Tables 1 and 2 and its equation (4);
  - the 0-based Lean encoding of $\sigma_{n,s}$;
  - brute force over $S_n$ for $n \le 8$ and $q \in \{1, 3, 5, 7, 9\}$;
  - Lemmas 2 and 3;
  - exact proof certificates for $q \in \{3, 5, 7, 9, 11, 13, 21\}$ and $2 \le n \le 120$.
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)). Zenodo DOI pending.

## Lean theorems

| Lean name | Statement |
|---|---|
| `F_perm_shiftRevPerm` | $F_{q,n}(\sigma_{n,s}) = F(n,s) := \sum_{i=1}^{s}(n-2i+1)^q - (n-s)s^q$ for odd $q$ and $s \le n$ |
| `partial_sum_bound` | Lemma 1: $\sum_{k \in S}(k - \sigma(k)) \le j(n-j) \le \sum_{i<j} \max(n-2i-1, 0)$ for $\lvert S \rvert = j$ |
| `delta_identity` | Lemma 2: $F(n,s) - F(n,s-1) = u^q + s^q - (u+s)\big(s^q - (s-1)^q\big)$, $u = n-2s+1$ |
| `lemma_3` | Lemma 3: $0 \le t \le s$, $1 \le s$, $c \ge s^q - (s-1)^q$ imply $t^q + s^q \le c(t+s)$ |
| `tomic_weyl_weak_majorization` | Sorted $a, p \ge 0$ with dominated prefix sums give $\sum \varphi(a_i) \le \sum \varphi(p_i)$ for convex nondecreasing $\varphi$ on $[0,\infty)$, over any linearly ordered field |
| `weak_majorization_finset` | The same inequality with $a$ unsorted and subfamily sums dominated by prefix sums of $p$ |
| `pain_odd_power_bound` | For odd $q$ and $n \ge 2$ there is $s \in [1, \lfloor n/2 \rfloor]$ with $F_{q,n}(\sigma) \le F(n,s) = F_{q,n}(\sigma_{n,s})$ for every $\sigma$ |
| `pain_odd_power_conjecture` | $\max_{\sigma \in S_n} F_{q,n}(\sigma) = \max_{1 \le s \le \lfloor n/2 \rfloor} F(n,s)$ |
| `pain_odd_power_characterization` | $\Delta(s) \ge 0$, and $\Delta(s+1) \le 0$ when $s+1 \le \lfloor n/2 \rfloor$, imply that $s$ is a global maximiser |

## Files

- [`PROOF.md`](PROOF.md): complete self-contained proof, with Lean names.
- [`verify.py`](verify.py): standalone verifier. Running `python -O -W error results/pain-odd-power-max/verify.py` prints `ALL CHECKS PASSED`.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
