# Independent audit of `FORM-20069` (`Conjectures.PeevaStillmanToricBetti`)

All five gates passed on 2026-12-01. Gates 1–3 carry forward the prior independent audit (`5d6565fe`), because `Conjectures/PeevaStillmanToricBetti.lean`, `verify.py`, and `README.md` were unchanged after that run; the final re-check used `--skip-lean`.

| Gate | Verdict | Evidence |
|---|---|---|
| 1. Build, axioms, and forbidden tokens | **PASS** | Tincan `lake build Conjectures.PeevaStillmanToricBetti` on `tars` (job `45eb3d271c2b05ca2832dc09`): `rc=0`, 0 diagnostics, `autoImplicit = false`. Tincan `axioms` check on `tars` (job `15fcb26bb93357696ecfbd2c`): `rc=0`, all 85/85 public theorems depend only on `[propext, Classical.choice, Quot.sound]`. Local forbidden-token scan: 0 hits. |
| 2. Mathematical fidelity and anti-tautology | **PASS** | Carried forward from the prior independent audit of `Conjectures.PeevaStillmanToricBetti` (negative answer to Peeva–Stillman Problem 6.4 over every field via the 4x8 prism configuration $A_8$, non-regular unimodular triangulation ideal $M$, and toric ideal $P=I_{A_8}$, plus the projective-join and height-$h$ prism families). |
| 3. Independent computation | **PASS** | `python -O -W error verify.py` printed `ALL CHECKS PASSED`. Verified exact geometry, 9+9 unimodular facets, non-coherence, closed-form bijections up to degree 8, Gröbner basis and Buchberger S-pairs, exact integer SNF Koszul/Hochster Betti tables (max invariant factor 1, torsion-free over $\mathbb{Z}$), 8 strict multigraded slots, and infinite Families 1 and 2 (including full $\mathbb{Z}$-SNF Betti verification for $h=2$). |
| 4. Package and LaTeX quality | **PASS** | Verified all four `paper.tex` updates against `verify.py` and re-ran `python tools/verify_result.py --lean Conjectures.PeevaStillmanToricBetti --dir results/peeva-stillman-toric-betti --skip-lean`: `ALL GOLD-STANDARD LOCAL GATES PASSED`, clean Markdown/LaTeX style lint, and `paper.pdf` compiled with 0 TeX warnings (106,253 bytes). All 5 bibliography entries (`GPW`, `MS`, `PS02`, `PS09`, `St`) are cited in the body. |
| 5. Prior art and attribution | **PASS** | Properly attributes Problem 6.4 to Peeva–Stillman (2002, 2009), cites Gasharov–Peeva–Welker for lcm-lattice Betti formulas, Miller–Sturmfels for Koszul/Hochster formulas, and Sturmfels Ch. 10 for $A$-graded Stanley–Reisner ideals of unimodular triangulations. |

## Verified Gate-4 fixes in `paper.tex`

1. `paper.tex:237-244`: Corrected the Koszul homological degree identity to $b_{i,\alpha}(S/I)=\dim_k H_i((S/I\otimes_S K_\bullet(x))_\alpha; k)=\dim_k\widetilde H_{i-2}(K^\alpha(I); k)$ for $i\ge 1$ and $\alpha\in L_I\setminus\{0\}$ (`\cite[Thm.~1.34]{MS}`), matching `monomial_ideal_betti_snf` in `verify.py` (which computes $H_i((S/I\otimes_S K_\bullet(x))_\alpha;\mathbb{Z})$ by integer Smith normal forms of the boundary matrices).
2. `paper.tex:40-41`: Replaced "twisted triangular prism" with "vertices and triangle barycenters of a triangular prism" and "Schönhardt-twisted non-regular unimodular triangulation".
3. `paper.tex:111-112`: Added `\cite[Ch.~10]{St}` for $A_8$-gradedness of the Stanley–Reisner ideal of $\Delta$, eliminating the uncited bibliography entry.
4. `paper.tex:169`: Changed $b_1+b_2+b_3=3t$ to $b_1+b_2+b_3=3d$, resolving the variable clash with the Hilbert-series indeterminate $t$.
