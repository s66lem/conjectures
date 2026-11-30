# Integral Graphs Below the Diameter Bound $D(D+3)/4$ (da Fonseca–Saraiva, DML 16, 2025)

## Status

- **Problem:** C. M. da Fonseca and P. Saraiva, *On a lower bound for the number of vertices of an integral graph with a given diameter*, *Discrete Math. Lett.* 16 (2025) 116–120, `doi:10.47443/dml.2025.170`, Problem 2.1: *Does there exist an integral graph of diameter $D$ with fewer than $D(D+3)/4$ vertices?*
- **Outcome:** **Answered affirmatively.**
  - $G_4 = P_9[K_2, S_2, K_2, S_3, K_2, S_3, K_2, S_2, K_2]$ is integral, with diameter $8$ and $20 < 22$ vertices.
  - $G_6 = P_{13}[K_2, S_3, K_2, S_5, K_2, S_6, K_2, S_6, K_2, S_5, K_2, S_3, K_2]$ is integral, with diameter $12$ and $42 < 45$ vertices.
- **Scope:** both examples come from the family $G_p$ ($p$ even). That family beats the bound only at $p = 4, 6$. Whether such graphs exist for infinitely many $D$ remains open.
- **Lean 4 formalization:** [`lean/Conjectures/DaFonsecaIntegralGraphDiameter.lean`](../../lean/Conjectures/DaFonsecaIntegralGraphDiameter.lean). Standard axioms only; no `native_decide`.

## Summary of Proof

$G_p = P_{2p+1}[K_2, S_{b_1}, K_2, \dots, S_{b_p}, K_2]$ with $b_i = i(p+1-i)/2$. The $K_2$ blocks sit at even positions, and consecutive blocks are completely joined.

- **Diameter $2p$.**
  - Lower bound: the block index is 1-Lipschitz along edges.
  - Upper bound: every vertex is within distance $p$ of the middle $K_2$ block.
- **Block-local eigenvectors.** These give $-1$ ($p+1$ times) and $0$ ($\sum b_i - p$ times). The rest of the spectrum is that of the symmetrized quotient $T$.
- **Quotient.** $T$ has diagonal $1,0,1,\dots,0,1$, so $T^2 - T = X^2$, where $X$ is the off-diagonal part. $X^2$ splits into a path Laplacian with weights $i(p+1-i)$ and its companion.
- **Moran lemma.** That Laplacian has spectrum $\{t(t+1) : 0 \le t \le p\}$, because it is triangular on the monomial basis.
- **Conclusion.** A trace argument on each two-dimensional eigenspace gives $\mathrm{Spec}\, T = \{1\} \cup \{t+1, -t : 1 \le t \le p\}$.

| Lean declaration | Statement |
|---|---|
| `diam` | maximum of `SimpleGraph.dist` over all pairs |
| `IsIntegralGraph` | $\chi_A = \prod_i (X - \lambda_i)$ with $\lambda_i \in \mathbb{Z}$ |
| `eigenvalue_int_of_isIntegralGraph` | every complex root of $\chi_A$ is an integer |
| `eigenvector_int_of_isIntegralGraph` | every complex eigenvalue of $A$ is an integer |
| `charpoly_eq_of_cert` | $AP = P\,\mathrm{diag}(\lambda)$, $QP = \mathrm{diag}(d)$, $d_i \ne 0$ $\Rightarrow$ $\chi_A = \prod (X - \lambda_i)$ |
| `connected_and_diam` | block chain with radius-$k$ centre and blocks $0$, $2k$ is connected of diameter $2k$ |
| `G4_connected`, `G4_diam`, `G4_isIntegral` | $G_4$ connected, $\mathrm{diam} = 8$, integral |
| `da_fonseca_saraiva_problem_2_1` | $\exists\, n, D, G$: connected, $\mathrm{diam}\, G = D$, integral, $4n < D(D+3)$ |

Lean covers $G_4$. $G_6$ is checked exactly in `verify.py` and by the general proof. Its $42 \times 42$ kernel certificate also builds cleanly, but the build takes over 10 minutes, so it is not included. In Lean, integrality uses an orthogonal integer eigenvector matrix $P$ (with $Q = P^{\mathsf T}$), checked entrywise by `decide +kernel`. The general-$p$ spectrum is proved in [`PROOF.md`](PROOF.md), not in Lean.

## Files

- [`PROOF.md`](PROOF.md): the complete proof for the whole family $G_p$.
- [`verify.py`](verify.py): exact checks, run as `python -O -W error verify.py`. It checks:
  - the Moran lemma for $p \le 12$;
  - order, diameter and spectrum of $G_2$, $G_4$, $G_6$, $G_8$;
  - the bound comparison;
  - the Lean certificate data for $G_4$, read back from the `.lean` file;
  - a negative control.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): the preprint.
