# 1,2-Efficiency in Grid Graphs: Conjectures 7.2, 7.3, 7.6 Proved, Conjectures 7.4 and 7.5 False as Stated

**Problems:** Conjectures 7.2–7.6 and Open Problems 5.10 and 6.1 of J. T. Hedetniemi,
K. D. Hedetniemi, S. M. Hedetniemi, S. T. Hedetniemi, *1,2-efficiency in grid graphs*,
Utilitas Math. 124 (2025) 171–187, [doi:10.61091/um124-11](https://doi.org/10.61091/um124-11).
The $G_{6,n}$ cases are restated as open in Hedetniemi–Rall,
[arXiv:2511.07248](https://arxiv.org/abs/2511.07248) (2026).

**Status:**

- Conjectures 7.2 and 7.3 are **proved**. This answers Problem 6.1 (yes) and Problem 5.10
  (every $G_{6,n}$ is 1,2-efficient).
- Conjecture 7.6 is **proved**, including $k = 0$.
- Conjectures 7.4 and 7.5 are **false as stated**. 7.4 contradicts $G_{7,11} \cong G_{11,7}$, and
  7.5 with $k = 0$ says $G_{5,5}$ is not 1,2-efficient, but it is.
- The general odd-by-odd characterization remains **open**.

All of this is formalized in Lean 4 with standard axioms only.

## Statements (verbatim)

> A perfect dominating set S is … (iii) a 1,2-efficient dominating set if every vertex in S either
> [is] adjacent to no vertices in S or to exactly one other vertex in S.

> Problem 5.10 (Open problem.). This leaves one to settle the 1,2-efficiency of G6,7k+3 and G6,7k+5.

> Problem 6.1 (Open problem.). Are all even-by even grid graphs G2m,2n 1,2-efficient?

> Conjecture 7.2. For all m, n ≥ 1, G2m,2n is 1,2-efficient.
>
> Conjecture 7.3. For all m, n ≥ 1, Gm,n is 1,2-efficient if either m or n is even.
>
> Conjecture 7.4. For all odd m = 3 + 4k, k ≥ 0, Gm,n is 1,2-efficient if and only if
> n ∉ {3 + 4k + 2(j − 1) : 1 ≤ j ≤ 2(k + 1)}.
>
> Conjecture 7.5. For all odd m = 5 + 4k, k ≥ 0, Gm,n is 1,2-efficient if and only if
> n ∉ {5 + 4k + 2(j − 1) : 1 ≤ j ≤ 2(k + 1) − 1}.
>
> Conjecture 7.6. For all k ≥ 1, G4k+1,4k+1 is 1,2-efficient.

## Method

Let $w = 0110\,0110\dots$ (period 4). Two extension steps build every set:

- **Two-row extension.** If $n$ is even and the bottom row of a 1,2-efficient set on $G_{m,n}$ is
  $w$ or its complement, append an empty row and then the complementary row. This gives
  $G_{m+2,n}$, and the step repeats.
- **Frame extension.** If the clockwise boundary of a 1,2-efficient set on $G_{a,b}$ reads $w$,
  surround it with an empty ring and then a ring reading $w$. This gives $G_{a+4,b+4}$, again with
  boundary $w$.

Starting sets: a single row $A_n$ for odd heights; 2-row sets on $G_{2,2}$ and $G_{2,4}$, framed
up to $G_{n,n}$ or $G_{n-2,n}$, for even heights; a 9-cell set on $G_{5,5}$ for the odd squares.
See [PROOF.md](PROOF.md).

## Lean 4

[`HedetniemiGrid12Efficiency.lean`](../../lean/Conjectures/HedetniemiGrid12Efficiency.lean),
namespace `HedetniemiGrid12Efficiency`.

Definitions:

- `gridGraph m n := pathGraph m □ pathGraph n` on `Fin m × Fin n`.
- `Is12EfficientSet G D`: for every `v`, `v ∉ D → (G.neighborFinset v ∩ D).card = 1` and
  `v ∈ D → (G.neighborFinset v ∩ D).card ≤ 1`.
- `Is12Efficient m n := ∃ D, Is12EfficientSet (gridGraph m n) D`.

The proofs work with an arithmetic model `Eff m n D` on `ℕ → ℕ → Bool`.
`is12EfficientSet_toFin_iff` proves it equivalent to `Is12EfficientSet` via the exact
neighbour-count identity `card_eq_cnt`.

| Theorem | Statement |
|---|---|
| `is12Efficient_comm` | `Is12Efficient m n ↔ Is12Efficient n m` (transposition) |
| `two_row_extension` | `1 ≤ m`, `Even n`, `ψ` even, `S` 1,2-efficient on `G_{m,n}` with `BottomRowPattern S ψ` ⇒ some `S'` on `G_{m+2,n}` with `BottomRowPattern S' (ψ + 2)` |
| `two_row_extension_iter` | under the same hypotheses, `Is12Efficient (m + 2 * k) n` for all `k` |
| `frame_extension` | `2 ≤ a, b`, `S` 1,2-efficient on `G_{a,b}` with `BoundaryPattern S φ` ⇒ the same on `G_{a+4,b+4}` |
| `frame_extension_iter` | the same on `G_{a+4k,b+4k}` for all `k` |
| `starting_sets` | the sets on `G_{2,2}`, `G_{2,4}`, `G_{5,5}` (`decide +kernel`) |
| `hedetniemi_conjecture_7_3` | `1 ≤ m → 1 ≤ n → Even m ∨ Even n → Is12Efficient m n` |
| `hedetniemi_conjecture_7_2`, `hedetniemi_problem_6_1` | `1 ≤ m → 1 ≤ n → Is12Efficient (2 * m) (2 * n)` |
| `hedetniemi_conjectures_7_2_and_7_3` | both together |
| `six_by_n`, `hedetniemi_problem_5_10` | `Is12Efficient 6 n` for `n ≥ 1`; `G_{6,7k+3}`, `G_{6,7k+5}` |
| `hedetniemi_conjecture_7_6` | `∀ k, Is12Efficient (4 * k + 1) (4 * k + 1)` |
| `hedetniemi_conjecture_7_4_inconsistent` | `¬ Conjecture74` (literal statement, `n ≥ 1`) |
| `hedetniemi_conjecture_7_5_false` | `¬ Conjecture75` (literal statement, `n ≥ 1`) |

`BottomRowPattern S ψ`: cell `(m-1, j)` is in `S` iff `w (j + ψ)`. `BoundaryPattern S φ`:
`a + b` is even and the boundary cell at clockwise position `s` from `(0,0)` is in `S` iff
`w (s + φ)`. Cells are 0-indexed.

The range `m, n ≥ 1` in 7.2/7.3 is the paper's. It includes `m = 1`: `G_{1,n}` with `n` even
is covered (single row `A_n`), and `G_{m,1}` with `m` even by transposition.

Build and axiom check (Tincan): `lake env lean Conjectures/HedetniemiGrid12Efficiency.lean`
returns 0 with no messages. The main declarations depend only on
`[propext, Classical.choice, Quot.sound]`. The file uses no `native_decide`.

## Files

- [PROOF.md](PROOF.md): self-contained proofs.
- [verify.py](verify.py): standalone check (`python -O -W error verify.py`, about 3 s). It
  checks the lemmas, the bases, all 1,200 even-side grids with $m, n \le 40$, Problem 5.10
  for $k \le 12$, the odd squares up to $41 \times 41$, an independent transfer-matrix search
  ($m \le 11$, $n \le 40$) for the 7.4/7.5 witnesses and the odd-by-odd rule, and a 0-indexed
  model of the exact Lean construction.
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf): write-up.

## Open

The odd-by-odd case is not settled. Exhaustive search for odd $m \le 17$, $n \le 90$ supports this
rule: for odd $m \le n$, $G_{m,n}$ is not 1,2-efficient iff $n \le 2m - 1$ and
($m \equiv 3 \pmod 4$ or $n \ge m + 4$). This is consistent with Open Problem 8.i's guess
$f(m) \approx 2m$. No non-efficiency statement is proved here for infinitely many $m$.
