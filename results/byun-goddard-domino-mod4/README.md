# One-Hole Domino Tilings Modulo 4 (Byun–Goddard, `BICA` 107, 2026)

## Status

- **Conjecture:** S. H. Byun and W. Goddard, *A note on one-hole domino tilings of squares and rectangles*, *Bull. Inst. Combin. Appl.* 107 (2026), 32–43 (`arXiv:2502.05918`), Conjecture 2:

  > Except sometimes when $r$ and $c$ are both congruent to $3$ modulo $4$, the count $a(r,c;h)$ is a multiple of $4$ for any even white hole $h$.

  Here $a(r,c;h)$ is the number of domino tilings of the odd $r \times c$ board with the cell $h$ removed. White is the majority colour, and an even white cell $h = (2i, 2j)$ has both coordinates even (1-indexed).
- **Outcome:** **Proved, with the exceptions identified exactly.** For an even white hole $h = (2i, 2j)$,
  $$a(r,c;h) \equiv 2 \pmod 4 \iff r \equiv c \equiv 3 \pmod 4,\ i, j \text{ odd},\ \gcd(r+1, c+1) = 4,$$
  and $4 \mid a(r,c;h)$ in every other case.
  - Examples of the exceptions:
    - $3 \times 3$ with hole $(2,2)$: $a = 2$;
    - $7 \times 11$ with holes $(2,2)$ and $(2,6)$.
  - Boards of sizes $7 \times 7$, $11 \times 11$, $7 \times 15$ and $15 \times 15$ have no exceptions.
- **By-products:**
  - **Theorem A:** $a(r,c;(2i,2j)) \equiv 2\,a\bigl(\tfrac{r-1}{2}, \tfrac{c-1}{2}; (i,j)\bigr) \pmod 4$.
  - **Theorem C:** the number of spanning trees of $P_p \square P_q$ is odd iff $\gcd(p, q) = 1$.
- **Lean 4 formalization:** [`lean/Conjectures/ByunGoddardDominoMod4.lean`](../../lean/Conjectures/ByunGoddardDominoMod4.lean). Tilings are counted as perfect matchings of the grid graph on the board minus the hole, recorded as partner maps. Spanning trees use Mathlib's `pathGraph p □ pathGraph q` and `SimpleGraph.IsTree`. Main theorems:
  - `byun_goddard_conjecture_2`: the exact criterion for $a \equiv 2 \pmod 4$;
  - `four_dvd_tilingCount`: Conjecture 2 as stated;
  - `tilingCount_mod_four`: $a \bmod 4 \in \{0, 2\}$;
  - `theorem_A`;
  - `spanningTreeCount_grid_odd_iff` (Theorem C).

  The formalization uses standard axioms only and no `native_decide`.
- **Preprint:** [`paper.pdf`](paper.pdf), compiled from [`paper.tex`](paper.tex).

## Summary of Proof

- **Temperley split.** Each black cell is an edge of the grid $P_p \square P_q$ on the odd-odd cells and, dually, an edge between even-even cells. Grouping tilings by the set $D$ of black cells matched to even white cells gives
  $$a = \sum_D N(U, D)\, N(W_o, B \setminus D),$$
  where $U = W_e \setminus \{h\}$.
- **Parity tools.** Modulo $2$, a permanent is a determinant, so oddness of $N(X, D)$ is a kernel condition over $\mathbb F_2$. The two kernel conditions become connectivity statements via face parity around even and odd cells.
- **Theorem A.**
  - $N(W_o, \cdot)$ is always even.
  - If $N(U, D)$ is odd, then $B \setminus D$ is connected, and then $N(W_o, B \setminus D) = 2$. Existence comes from a parity argument. The upper bound $2$ comes from the fact that two orientations differ on a union of cycles, and connectivity leaves one cycle.
  - So $a \equiv 2 \sum_D N(U, D) \pmod 4$.
  - A combinatorial Cauchy–Binet identity modulo $2$ turns $\sum_D N(U, D)$ into a perfect-matching count of the half-size board.
- **Odd holes.** Dual independence of a primal spanning tree gives $a \equiv \det(\text{reduced Laplacian}) \pmod 2$. This determinant is odd iff every even cut of $P_p \square P_q$ is constant.
- **Even cuts (Theorem C).**
  - If $\gcd(p, q) = 1$: unfold the cut by reflections to $\mathbb Z^2$, use Bézout to make it diagonal-invariant with period $2$, and rule out the checkerboard with a vertex of odd degree.
  - If $\gcd(p, q) = d > 1$: the zigzag fold of period $2d$ gives a nonconstant even cut.
- **Theorem B.** Theorem A reduces the question to the parity of a one-hole count on the half-size board. That count is $0$ unless both dimensions are odd and the hole is white. An even hole gives an even count by Theorem A again, and an odd hole is governed by the gcd criterion.

## Files

- [`PROOF.md`](PROOF.md): the complete proof.
- [`verify.py`](verify.py): standalone checks, run as `python -O -W error verify.py` (about 7 s). It checks:
  - Theorem B and Theorem A on 127 even-white-hole cases;
  - the Temperley split facts on small boards;
  - the odd-hole parity;
  - the gcd criterion for $p, q \le 25$, including the fold construction.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): the preprint.
