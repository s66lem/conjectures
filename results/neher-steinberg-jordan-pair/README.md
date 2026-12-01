# Disproof of Neher's Conjecture (C) on Jordan-Pair Steinberg Groups

## Status

- **Problem:** Conjecture (C) of Erhard Neher, *Steinberg groups for Jordan pairs — an introduction with open problems*, [arXiv:1901.01313v1](https://arxiv.org/abs/1901.01313v1) (2019), Section 3.2(a) (catalog ID `ARXM-30122`): for a Jordan pair $V$ over a field $F$ equipped with a fully idempotent division grading $\mathcal{R}$ of rank $2 \le \mathrm{rank}\, R \le 4$, if $\mathrm{St}(V, \mathcal{R})$ is not centrally closed, must $\dim_F V_\alpha = 1$ for all $\alpha \in R_1$ (with $F$ restricted by Table (3.2.1))?
- **Outcome:** **Disproved unconditionally.** The rank-$2$ Hermitian matrix Jordan pair $V = \mathbb{H}_2(\mathbb{F}_4, *)$ over $F = \mathbb{F}_2$, equipped with its standard fully idempotent $C_2^{\mathrm{her}}$-division grading $\mathcal{R} = (V_{2\epsilon_1}, V_{\epsilon_1+\epsilon_2}, V_{2\epsilon_2})$, has exact centroid $\Gamma(V) \cong \mathbb{F}_2$ and short root space dimension $\dim_{\mathbb{F}_2} V_{\epsilon_1+\epsilon_2} = 2 \neq 1$, yet its Steinberg group $\mathrm{St}(V, \mathcal{R})$ is perfect and not centrally closed.
- **Lean 4 formalization:** [`lean/Conjectures/NeherSteinbergJordanPair.lean`](../../lean/Conjectures/NeherSteinbergJordanPair.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $F = \mathbb{F}_2$, let $\mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1)$ carry the Frobenius involution $a^* = a^2$, and let $V = \mathbb{H}_2(\mathbb{F}_4, *) = (V^+, V^-)$ be the special Jordan pair of $2 \times 2$ Hermitian matrices over $(\mathbb{F}_4, *)$ with $Q(X)Y = XYX$ and $\{X, Y, Z\} = XYZ + ZYX$, equipped with its $C_2^{\mathrm{her}}$-grading $\mathcal{R} = (V_{2\epsilon_1}, V_{\epsilon_1+\epsilon_2}, V_{2\epsilon_2})$.

**Theorem (Disproof of Conjecture (C)).**
1. $V$ is a special Jordan pair over $\mathbb{F}_2$ with exact centroid $\Gamma(V) \cong \mathbb{F}_2$.
2. $\mathcal{R}$ is a fully idempotent $C_2^{\mathrm{her}}$-division grading of rank $2 \in [2, 4]$ with $\dim_{\mathbb{F}_2} V_{\epsilon_1+\epsilon_2} = 2 \neq 1$.
3. The Steinberg group $\mathrm{St}(V, \mathcal{R})$ is perfect: $\mathrm{St}(V, \mathcal{R}) = [\mathrm{St}(V, \mathcal{R}), \mathrm{St}(V, \mathcal{R})]$.
4. There is an explicit surjective homomorphism $\pi : \mathrm{St}(V, \mathcal{R}) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3)$ constructed from $4 \times 4$ symplectic matrices over $\mathbb{F}_3$.
5. The pullback central extension $1 \to \{\pm I_4\} \to E \xrightarrow{p_1} \mathrm{St}(V, \mathcal{R}) \to 1$ of $1 \to \{\pm I_4\} \to \mathrm{Sp}_4(\mathbb{F}_3) \xrightarrow{q} \mathrm{PSp}_4(\mathbb{F}_3) \to 1$ along $\pi$ does not split. Hence $\mathrm{St}(V, \mathcal{R})$ is not centrally closed.

## Proof outline

1. **Exact centroid and division grading:** Direct matrix computations establish strict (JP1)–(JP3) over every commutative $\mathbb{F}_2$-algebra scalar extension, (RG1)–(RG2), full idempotency (Eq. (2.6.2)) for the idempotents $e_{2\epsilon_1} = h_{11}(1)$, $e_{\epsilon_1+\epsilon_2} = h_{12}(1)$, $e_{2\epsilon_2} = h_{22}(1)$, invertibility of $Q(x)|_{V_\alpha}$ for every nonzero $x \in V_\alpha$, $\dim_{\mathbb{F}_2} V_{\epsilon_1+\epsilon_2} = 2$, and $\Gamma(V) = \mathbb{F}_2$.
2. **Perfection:** Applying (St3) to $(h_{11}(1), h_{12}(b), h_{22}(1))$ for $b \in \mathbb{F}_4^\times$ places $x_+(h_{12}(b) + h_{11}(1))$ in $[\mathrm{St}, \mathrm{St}]$; pairwise products recover all generators $x_+(V^+)$, and symmetry yields $x_-(V^-)$.
3. **Explicit homomorphism $\pi : \mathrm{St}(V, \mathcal{R}) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3)$:** Define basis lifts $B_0 = R_1 \otimes I_2$, $B_1 = R_2 \otimes I_2$, $B_2 = I_2 \otimes I_q$, $B_3 = I_2 \otimes J_q$ in $\mathrm{Sp}_4(\mathbb{F}_3)$ for $\widehat{E}_+$ and conjugate by the unipotent symplectic matrix $W = I_4 + N$ for $\widehat{E}_-$. Relations (St1)–(St3) hold modulo $\{\pm I_4\}$. Surjectivity follows from the 6-generator transvection word $B_0 \widehat{E}_-(h_{12}(1)) B_1 \widehat{E}_-(h_{12}(\omega)) B_2 \widehat{E}_-(h_{12}(\omega)) = -T_{(0,1,0,1),1}$, depth-$\le 3$ transitivity on all $40$ projective lines of $\mathbb{F}_3^4$, and transvection generation of $\mathrm{Sp}_4(\mathbb{F}_3)$.
4. **Non-splitting pullback extension:** Any splitting $s : \mathrm{St}(V, \mathcal{R}) \to E$ of $p_1$ yields a lift $\tilde{\pi} : \mathrm{St}(V, \mathcal{R}) \to \mathrm{Sp}_4(\mathbb{F}_3)$ with $q \circ \tilde{\pi} = \pi$. By (St1), $x_+(h_{11}(1))$ and $x_+(h_{22}(1))$ commute in $\mathrm{St}(V, \mathcal{R})$, yet their lifts $\pm B_0$ and $\pm B_1$ satisfy $[B_0, B_1] = -I_4 \neq I_4$ in $\mathrm{Sp}_4(\mathbb{F}_3)$.

## Lean definitions and theorems

- `F4`, `H2F4`, `H2F4.Q`, `H2F4.T`: finite field $\mathbb{F}_4$ with Frobenius involution and Hermitian matrix Jordan pair $\mathbb{H}_2(\mathbb{F}_4, *)$ over $\mathbb{F}_2$.
- `Centroid`, `Root1`, `VRoot`, `peirceSpace`: Jordan pair centroid, $C_2^{\mathrm{her}}$ root system, root spaces, and Peirce spaces.
- `StRel`, `StH2F4`: Steinberg group $\mathrm{St}(V, \mathcal{R})$ as a `PresentedGroup` on Neher's relations (St1)–(St3).
- `Sp4F3`, `PSp4F3`, `pi`, `PullbackExt`, `p1`, `IsCentralExtension`, `CentrallyClosed`: symplectic group $\mathrm{Sp}_4(\mathbb{F}_3)$, projective quotient $\mathrm{PSp}_4(\mathbb{F}_3)$, explicit homomorphism $\pi$, pullback extension, and central closedness.

| Theorem | Statement |
|---|---|
| `H2F4.jordan_pair_JP1`, `JP2`, `JP3`; `H2Ext.jordan_pair_JP1_ext`, `JP2_ext`, `JP3_ext` | Special Jordan pair identities for $V = \mathbb{H}_2(\mathbb{F}_4, *)$ and strict validity over every commutative $\mathbb{F}_2$-algebra scalar extension. |
| `centroid_eq_F2` | Exact centroid $\Gamma(V) \cong \mathbb{F}_2$. |
| `root_direct_sum`, `root_grading_RG1_Q`, `RG1_T`, `RG2` | $C_2^{\mathrm{her}}$-root grading axioms (RG1)–(RG2). |
| `fully_idempotent`, `division_grading` | Full idempotency (Eq. (2.6.2)) and division grading on all $V_\alpha$. |
| `finrank_short_root`, `finrank_short_root_ne_one` | $\dim_{\mathbb{F}_2}(V_{\epsilon_1+\epsilon_2}) = 2 \neq 1$. |
| `StH2F4_perfect` | Perfection of $\mathrm{St}(V, \mathcal{R})$ (`commutator StH2F4 = ⊤`). |
| `pi`, `pi_surjective` | Well-defined surjective homomorphism $\pi : \mathrm{St}(V, \mathcal{R}) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3)$. |
| `comm_B0_B1` | Commutator obstruction $[B_0, B_1] = -I_4$ in $\mathrm{Sp}_4(\mathbb{F}_3)$. |
| `pullback_isCentralExtension`, `pullback_ker_nontrivial`, `pullback_not_split` | Pullback along $\pi$ is a nontrivial non-splitting central extension. |
| `StH2F4_not_centrallyClosed`, `neher_conjecture_C_false` | $\mathrm{St}(V, \mathcal{R})$ is not centrally closed; complete disproof of Conjecture (C). |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` verifies all $4096$ Jordan pair triples, all $65536$ $\mathbb{F}_2$-linear maps for $\Gamma(V)$, all (RG1)/(RG2)/Eq. (2.6.2)/division-grading/perfection identities, all $1800$ evaluations of (St1)–(St3), the 6-generator transvection word and $40$-line projective orbit, full breadth-first surjectivity onto all $25920$ elements of $\mathrm{PSp}_4(\mathbb{F}_3) \cong \mathrm{SU}_4(\mathbb{F}_2)$, and the exhaustive $2$-rank bound across all $90$ non-central involutions of $\mathrm{Sp}_4(\mathbb{F}_3)$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

Checks across the problem ledger, local results, competitor repositories, GitHub, arXiv, Google Scholar, and Zenodo found no prior resolution or counterexample to Conjecture (C) of Section 3.2(a) of `arXiv:1901.01313v1`.
