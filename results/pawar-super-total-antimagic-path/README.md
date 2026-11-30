# svtla(P_n) for every path

R. Pawar, T. Singh, J. Bagga, *Super total local antimagic coloring of graphs*,
Bull. Inst. Combin. Appl. **103** (2025) 82–113
([reprint](https://bica.the-ica.org/Volumes/103/Reprints/BICA2023-53-Reprint.pdf),
[arXiv:2303.14019](https://arxiv.org/abs/2303.14019)):

> **Problem 2.5.** Show that: $\mathrm{svtla}(P_n)=3$ for $n\equiv1$ or $2\pmod4$ and
> $\mathrm{svtla}(P_n)=4$ for $n\ge7$ and $n\equiv3\pmod4$.

A super vertex total local antimagic labeling of $G$ is a bijection
$f:V\cup E\to\{1,\dots,|V|+|E|\}$ with $f(V)=\{1,\dots,|V|\}$ such that adjacent vertices get
distinct weights $w(v)=\sum_{x\in N_T(v)}f(x)$, where $N_T(v)$ is the set of neighbours of $v$
and edges at $v$. $\mathrm{svtla}(G)$ is the least number of distinct weights.

**Answer.** For $n\ge3$, $\mathrm{svtla}(P_n)=4$ if $n=7$ and $\mathrm{svtla}(P_n)=3$
otherwise. The first claim of Problem 2.5 is true. The second claim holds for $n=7$ and is
false for every $n\ge11$ with $n\equiv3\pmod4$; for example $P_{11}$ has the 3-weight labeling
$a=(1,11,9,3,5,2,8,4,6,10,7)$, $b=(19,15,18,12,13,21,17,16,14,20)$ with weights
$30,44,47,44,30,47,44,47,44,47,30$.

The lower bound for $P_7$ is a short parity and bounding argument. The upper bound uses seven
explicit small labelings and four period-4 families. Details are in [`PROOF.md`](PROOF.md) and
the [preprint](paper.pdf).

## Lean theorems

All results are in
[`PawarSuperTotalAntimagicPath.lean`](../../lean/Conjectures/PawarSuperTotalAntimagicPath.lean)
and depend only on `propext`, `Classical.choice` and `Quot.sound`. `P_n` is Mathlib's
`pathGraph n`; edge `j : Fin (n - 1)` joins vertices `j` and `j + 1`. `Labeling n` has injective
vertex labels in $\{1,\dots,n\}$ and injective edge labels in $\{n+1,\dots,2n-1\}$.
`svtlaPath n` is the `sInf` of `numColors` over labelings with `IsLocalAntimagic`.

| Theorem | Statement |
|---|---|
| `Labeling.vtx_image`, `Labeling.edge_image` | the vertex labels are exactly $\{1,\dots,n\}$, the edge labels exactly $\{n+1,\dots,2n-1\}$ |
| `Labeling.weight_eq_sum` | `weight v` is the sum of the labels of the neighbours of `v` in `pathGraph n` and of the edges at `v` |
| `svtla_path_ge_three` | every labeling of $P_n$, $n\ge3$, has at least 3 weights (Eq. (1) of the paper) |
| `svtla_path_seven_ge_four` | every labeling of $P_7$ has at least 4 weights |
| `svtla_path_le_three_of_ne_seven` | for $n\ge3$, $n\ne7$, some labeling of $P_n$ has at most 3 weights |
| `svtla_set_nonempty` | the set in the definition of `svtlaPath n` is nonempty for $n\ge3$ |
| `svtla_path_seven_eq_four` | `svtlaPath 7 = 4` |
| `pawar_problem_2_5_complete` | `∀ n ≥ 3, svtlaPath n = if n = 7 then 4 else 3` |
| `pawar_problem_2_5_part1_true` | `n % 4 = 1 ∨ n % 4 = 2 → svtlaPath n = 3` |
| `pawar_problem_2_5_part2_false` | `∀ n ≥ 11, n % 4 = 3 → svtlaPath n = 3` |
| `pawar_problem_2_5_part2_not` | `¬ ∀ n ≥ 7, n % 4 = 3 → svtlaPath n = 4` |

The $P_7$ lower bound is proved by the hand argument, not by search. The families are proved
for all $n$ in their residue class by case analysis on the position and `omega`. Only the seven
small labelings and the $P_7$ labeling are checked by `decide +kernel` on explicit lists.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in a few
  seconds. It checks the small labelings, the four families for every $n\le1200$ in their
  classes, that $P_7$ has no labeling with at most 3 weights (exhaustive search), and that no
  $P_n$ with $4\le n\le7$ has a labeling with at most 2 weights.

Zenodo DOI pending.
