# A representable cyclic matroid that is not a cyclic-code matroid (Alfarano–Khathuria–Tinani, BICA 104)

## Status

- **Problems:** Problems 4.8 and 4.11 of G. N. Alfarano, K. Khathuria and S. Tinani, *On cyclic matroids and their applications*, *Bull. Inst. Combin. Appl.* **104** (2025), 114–152 ([arXiv:2107.14214](https://arxiv.org/abs/2107.14214)).
  - Problem 4.8: is every representable cyclic $k$-matroid the matroid of an $[n,k]_q$ cyclic code?
  - Problem 4.11: is every representable cyclic $k$-matroid the matroid of the Frobenius conjugates of an $(n-k)$-normal element of $\mathbb{F}_{q^n}$?
- **Outcome:** **Both answered negatively.** The rank-3 cyclic matroid $C_3(9)$ on $\mathbb{Z}_9$, whose dependent triples are $\{j, j+1, j+3\}$, is representable over $\mathbb{F}_5$. It is not the matroid of any cyclic code over any field, of any characteristic. Further counterexamples:
  - the parallel inflations of $C_3(9)$ on $\mathbb{Z}_{9k}$, one for each $k \ge 1$;
  - the rank-6 dual $C_3(9)^*$;
  - $C_3(12)$, which is $\mathbb{F}_{11}$-representable.
- **Lean 4 formalization:** [`lean/Conjectures/AlfaranoCyclicMatroidCode.lean`](../../lean/Conjectures/AlfaranoCyclicMatroidCode.lean). It uses Lean `v4.33.1` + Mathlib and the axioms `propext`, `Classical.choice`, `Quot.sound` only, with no `native_decide`. It covers $C_3(9)$, Problems 4.8 and 4.11, and the $\mathbb{Z}_{9k}$ family. $C_3(12)$ and the dual are proved in [`PROOF.md`](PROOF.md) only.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Key argument

By the cyclic shift, the generator-matrix columns of a cyclic code form an orbit $g, Bg, \dots, B^{n-1}g$ with $B^n = 1$. The facts used about $C_3(9)$ are:

- $\{0,1,2\}$ is a basis;
- $\{0,1,3\}$ is a line, so $B^3 g = -bg - aBg$;
- $\{0,1,4\}$ is a basis.

Write $x^9 \bmod (x^3 + ax + b) = c_0 + c_1 x + c_2 x^2$. Since $B^9 g \in Fg$, we get $c_1 = a^4 - 3ab^2 = 0$ and $c_2 = -3a^2 b = 0$. Then $a^8 = (a^4 + 3ab^2)c_1 - 3b^3 c_2 = 0$, so $a = 0$ and $B^4 g = -b\,Bg$, contradicting the third fact. For Problem 4.11, the Frobenius map $x \mapsto x^q$ turns any conjugate matroid into a cyclic-code matroid.

## Lean definitions

| Name | Meaning |
|---|---|
| `linearMatroid F v` | Sets `S : Finset (Fin n)` with `LinearIndependent F (v ∘ Subtype.val)` on `S`. |
| `IsCyclicCode C` | `C ≤ Fin n → F` is closed under `c ↦ c ∘ (finRotate n).symm`. |
| `codeCol C j`, `codeMatroid C` | The coordinate functional `c ↦ c j` on `C`, and the linear matroid of these functionals. `codeMatroid_eq_columns` identifies it with the column matroid of a generator matrix. |
| `IsCyclicMatroid`, `HasRank`, `IsRepresentable` | Invariance under `finRotate n`, rank, and representability by vectors in `Fin k → F`. |
| `conjMatroid K L n α` | The matroid of `α ^ (card K ^ i)`, `i < n`, over `K`. |
| `c39Indep`, `C39` | $C_3(9)$: at most 3 points and no subset `{j, j+1, j+3}`. |
| `rep5` | The nine vectors over `ZMod 5`. |
| `inflate k M` | Parallel inflation on `Fin (9 * k)` via `mod9`. |
| `Problem_4_8`, `Problem_4_11` | The two problems as propositions. The representability hypothesis is over a finite field. |

## Lean theorems

| Theorem | Statement |
|---|---|
| `cyclicCode_orbit` | For a cyclic code, `∃ B, B ^ n = 1 ∧ ∀ m, (B ^ m) (codeCol C 0) = codeCol C m`. |
| `orbit_isCodeMatroid` | If `(B ^ n) g = g`, the matroid of `B ^ j g` is `codeMatroid C` for a cyclic code `C`. |
| `conjMatroid_isCodeMatroid` | Every conjugate matroid over `𝔽_{q^n}/𝔽_q` is a cyclic-code matroid. |
| `C39_dependent_triples` | The dependent 3-sets of `C39` are exactly the nine lines. |
| `C3_9_isCyclic`, `C3_9_hasRank` | `C39` is cyclic, of rank 3. |
| `C3_9_representable_F5` | `linearMatroid (ZMod 5) rep5 = C39`. |
| `C3_9_not_cyclicCode` | For every field `F` and cyclic `C ≤ Fin 9 → F`, `codeMatroid C ≠ C39`. |
| `problem_4_8_false`, `problem_4_11_false` | `¬ Problem_4_8`, `¬ Problem_4_11`. |
| `infinite_family_not_cyclicCode` | For `k ≥ 1`, `inflate k C39` is cyclic, of rank 3, and `𝔽₅`-representable, and is not a cyclic-code matroid over any field. |

## Files

- [`PROOF.md`](PROOF.md): complete proof, including the $\mathbb{Z}_{9k}$ family, the dual, and $C_3(12)$.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in under 10 s. It checks:
  - the $\mathbb{F}_5$ and $\mathbb{F}_{11}$ representations;
  - the coefficients of $x^9$ and the polynomial certificates;
  - a brute force over all cubics $f \mid x^9 - 1$ and $f \mid x^{12} - 1$ over $\mathbb{F}_p$, $p < 50$;
  - positive controls $C_3(10)$ and $C_3(11)$, which are code matroids;
  - cyclicity of the inflations and of the dual.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

The following found no resolution of Problem 4.8 or 4.11:

- repository ledger and `tools/prior_art.py`;
- arXiv, which returned only the source paper and the unrelated Brettell–Semple–Toft *Cyclic matroids*;
- Zenodo;
- GitHub code search;
- the authors' repository `simran-tinani/Cyclic-matroids`, last pushed 2023;
- web search.
