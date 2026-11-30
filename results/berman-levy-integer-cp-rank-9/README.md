# The integer cp-rank of a 2 × 2 matrix is at most 9

Zenodo DOI pending

Berman and Levy (ELA 41 (2025), Section 5) conjecture that every 2 × 2 integer doubly nonnegative matrix factors as $BB^T$ with $B$ a nonnegative integer $2\times 9$ matrix (Conjecture 5.1), and reduce this to two statements about vectors in $\mathbb N^5$ (Conjectures 5.2 and 5.3). This settles the question of Laffey and Šmigoc (2019) whether their bound 11 can be lowered. [PROOF.md](PROOF.md) proves all three conjectures, assuming the "if" direction of Legendre's three-square theorem, as the paper's own argument does. The bound 9 is attained by $\left[\begin{smallmatrix}8&1\\1&8\end{smallmatrix}\right]$.

| Lean theorem in `BermanLevyIntegerCPRank9` | Hypotheses | Conclusion |
| --- | --- | --- |
| `conj53_implies_conj52` | `Conj53 a b` | `Conj52 a b` |
| `conj52_implies_conj51` | Conjecture 5.2 for all $a>b$ | $b^2\le ac\Rightarrow$ `HasIntCPFactor2 a b c 9` |
| `sharpness_eight_one_eight` | none | `¬ HasIntCPFactor2 8 1 8 8 ∧ HasIntCPFactor2 8 1 8 9` |
| `berman_levy_conjecture_5_3` | `hLeg : LegendreThreeSquares` | $b<a\Rightarrow$ `Conj53 a b` |
| `berman_levy_conjecture_5_2` | `hLeg` | $b<a\Rightarrow$ `Conj52 a b` |
| `berman_levy_conjecture_5_1` | `hLeg` | $b^2\le ac\Rightarrow$ `HasIntCPFactor2 a b c 9` |
| `hasIntCPFactor2_iff` | none | `B * B.transpose = !![a, b; b, c]` for some `B` iff row vectors $u,v$ with $\lvert u\rvert^2=a$, $u\cdot v=b$, $\lvert v\rvert^2=c$ exist |

`HasIntCPFactor2 a b c r` is the literal statement $\exists B\in\mathbb N^{2\times r},\ B B^T = \left[\begin{smallmatrix}a&b\\b&c\end{smallmatrix}\right]$.

**Legendre's theorem.** Mathlib (toolchain v4.33.1) contains Lagrange's four-square theorem but not Legendre's three-square theorem (Legendre 1798, Gauss 1801). Its "if" direction is the explicit proposition `LegendreThreeSquares` (every $n\ne 4^e(8k+7)$ is a sum of three squares) and enters only as the hypothesis `hLeg`. The reductions $5.3\Rightarrow5.2\Rightarrow5.1$, the descent, the sharpness example and the whole covering argument for Conjecture 5.3 are proved in Lean without it. The file uses only the standard axioms and no `native_decide`; the 1639 small-case certificates are checked by `decide +kernel`.

The proof of Conjecture 5.3 places $b$ in two coordinates $(t,s)$ of $u$ and fills the remaining three coordinates by the three-square theorem. Three pairs $(t+4,t+5)$, $(t+2,t+3)$, $(t,t+1)$ shift $a-t^2-s^2$ by $8t+28$ and $16t+40$, which always reaches a residue mod 32 that is a sum of three squares. Explicit linear witnesses cover all $b\ge 1640$ in ten ranges; smaller $b$ use a certificate table.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean source](../../lean/Conjectures/BermanLevyIntegerCPRank9.lean)

## Verification

Run `python -O -W error verify.py` in this directory (stdlib only, about 20 s). It checks the residue lemmas, the triple covering, the witness formulas and zone partition for $35\le q<1200$, regenerates the certificate table and checks the table in the Lean file, brute-forces Conjecture 5.3 for $a\le 400$, confirms by exhaustive search that $\left[\begin{smallmatrix}8&1\\1&8\end{smallmatrix}\right]$ has no 8-column factor, and builds explicit $2\times9$ factors for all 30 317 DNN matrices with entries at most 40.

**Source.** A. Berman and E. Levy, “11 can be reduced to 10,” *Electronic Journal of Linear Algebra* **41** (2025), 588–594, Conjectures 5.1–5.3. [arXiv:2506.19868](https://arxiv.org/abs/2506.19868). Background: T. Laffey and H. Šmigoc, “The integer cp-rank of 2 × 2 matrices,” *Special Matrices* **7** (2019), 272–275. [arXiv:1909.12645](https://arxiv.org/abs/1909.12645)
