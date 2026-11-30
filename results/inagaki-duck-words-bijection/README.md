# Inagaki–Pramatarova Open Problem 6.1 (Duck words and 3D Balanced ballot paths by peaks)

**Outcome: Resolved.** The bijection is an explicit involution. It works in every dimension $d \ge 2$. The proof
is formalized in Lean 4 with Mathlib.

## Statement

A $d$-dimensional Balanced ballot path with $dn$ steps is a word in the letters $1, \dots, d$ with each letter used $n$
times and $\#1 \ge \#2 \ge \dots \ge \#d$ on every prefix. A peak is a point reached by an up-step $1$ and left by a
down-step. $N_{3,\ell,n}$ counts the 3-dimensional paths with $\ell$ peaks. An $(n,i)$-Duck word (Axelrod-Freed,
OEIS A338403) is such a word for $d = 3$ with exactly $i$ letters $Y = 2$ not immediately preceded by $X = 1$.

**Open Problem 6.1.** Establish a bijection between the $(n, \ell)$-Duck words and the 3-dimensional Balanced
ballot paths with $3n$ steps and $\ell$ peaks.

Duck words are indexed by $i = 0, \dots, n-1$ and peak counts by $\ell = 1, \dots, n$. The paper matches the triangles
row by row, so the bijection pairs $i$ with $\ell = i + 1$. With $\ell = i$ the claim fails at $n = 1$: $XYZ$ is a
$(1,0)$-Duck word and no path has $0$ peaks. This is proved in Lean as `literal_open_problem_6_1_off_by_one`.

## Result

Write $w = (v, Q, (A, J))$:

- $v$ is the subword of letters $\ge 2$;
- $Q$ is the set of positions in $v$ of letters $\ge 3$ immediately preceded by $1$;
- $a \in A$ iff the $a$-th $1$ is followed by a letter $\ne 1$;
- $j \in J$ iff the $(j+1)$-th $2$ is preceded by $1$.

Here $A, J \subseteq \{1, \dots, n-1\}$. This is a bijection onto the triples with $|A| = |J| + |Q|$ and
$|A \cap [1,s]| \le |J \cap [1,s]| + q(s+1)$ for $s < n$, where $q(s+1)$ counts the elements of $Q$ before the $(s+1)$-th
$2$. The involution $\Phi : (A, J) \mapsto ([1,n-1] \setminus J, [1,n-1] \setminus A)$ fixes $v$ and $Q$. It satisfies
$\#12(\Phi w) = \#11(w) + 1$ and $\mathrm{peaks}(\Phi w) = n + 1 - \#12(w)$.

For $d = 3$ the Duck parameter is $n - \#12(w)$, so $\Phi$ maps $(n,i)$-Duck words onto paths with $i + 1$ peaks, and
$\mathrm{Duck}(n,i) = N_{3,i+1,n}$. For $d = 2$ it gives Narayana symmetry. Open Problem 6.2 (a closed form for
$N_{3,\ell,n}$) is not addressed.

## Artifacts

- [PROOF.md](PROOF.md): complete proof.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): preprint.
- [verify.py](verify.py): standalone check (`python -O -W error verify.py`, about 20 s). It tests $\Phi$ and the
  decomposition on all 120,588 words with $d = 2, n \le 8$; $d = 3, n \le 6$; $d = 4, n \le 4$. It checks
  $\mathrm{Duck}(n,i) = N_{3,i+1,n}$ for $n \le 11$ by exact DP. It also reproduces the paper's Tables 3 and 4 and
  A338403 row 7.
- [InagakiDuckWordsBijection.lean](../../lean/Conjectures/InagakiDuckWordsBijection.lean): Lean 4 proof using only
  the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

| Statement | Lean declaration |
| --- | --- |
| Ballot words, statistics | `IsBallotWord`, `BallotWord`, `count11`, `count12`, `peaks`, `upDownPeaks`, `duckParam` |
| $\mathrm{peaks} = n - \#11$; peaks are up-down corners | `peaks_eq_n_sub_count11`, `peaks_add_count11`, `peaks_eq_upDownPeaks` |
| Duck parameter $= n - \#12$ | `duckParam_eq`, `duckParam_add_count12` |
| Decomposition $w \leftrightarrow (v, Q, (A, J))$ | `decomp`, `ValidTriple`, `TripleOK`, `skelOf_decomp`, `Qof_decomp` |
| $\#12 = \lvert J \rvert + 1$, $\mathrm{peaks} = \lvert A \rvert + 1$ | `count12_eq_card`, `peaks_eq_card` |
| Involution and its properties | `phi`, `phi_involutive`, `phi_preserves_v_Q`, `phi_swaps_11_12`, `phi_peaks` |
| All $d \ge 2$: $\{n - \#12 = i\} \simeq \{\mathrm{peaks} = i + 1\}$ | `ballotPeakEquiv`, `ballot_card_symm` |
| Open Problem 6.1 ($d = 3$) | `inagaki_open_problem_6_1_bijection`, `inagaki_open_problem_6_1_bijection_apply`, `inagaki_open_problem_6_1_card` |
| Indexing check at $n = 1$ | `duck_word_one_zero`, `no_path_with_zero_peaks`, `literal_open_problem_6_1_off_by_one` |
| Narayana symmetry ($d = 2$) | `count12_eq_peaks_d2`, `narayana_symmetry_d2` |

## Source

- R. Inagaki and D. Pramatarova, *On Weighted and Bounded Multidimensional Catalan Numbers*, Enumerative
  Combinatorics and Applications **6**:2 (2026), #S2R14, Open Problem 6.1.
  [doi:10.54550/ECA2026V6S2R14](https://doi.org/10.54550/ECA2026V6S2R14) ·
  [arXiv:2510.14956](https://arxiv.org/abs/2510.14956)
- I. Axelrod-Freed, *312-avoiding reduced valid hook configurations and Duck words*, Enumerative Combinatorics and
  Applications **1** (2021), #S2R14, Def. 5.1. [arXiv:2010.11834](https://arxiv.org/abs/2010.11834) · OEIS A338403
