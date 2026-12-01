# Quadratic Poisson brackets without polynomial integrable systems

## Status

- **Problem:** A. Bolsinov, V. S. Matveev, E. Miranda, S. Tabachnikov, *Open problems, questions and challenges in finite-dimensional integrable systems*, Phil. Trans. R. Soc. A 376 (2018), 20170430, arXiv:1804.03737, Question 5.9: "Is it true that for any quadratic Poisson bracket (defined on a vector space), there exists a polynomial integrable system?" An integrable system for a Poisson tensor of generic corank $\mathrm{corank}\,A$ has $\tfrac12(n+\mathrm{corank}\,A)$ independent commuting first integrals.
- **Outcome:** No, in every dimension $n\ge3$; also for algebraic functions when $n=3$, for an integer-coefficient bracket on $\mathbb R^3$, and for a generically symplectic integer-coefficient bracket on $\mathbb R^4$. For $n\le2$ the answer is trivially yes.
- **Lean 4 formalization:** [`lean/Conjectures/BolsinovMatveevMirandaTabachnikovPoisson.lean`](../../lean/Conjectures/BolsinovMatveevMirandaTabachnikovPoisson.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). See the scope section.
- **Python verification:** [`verify.py`](verify.py) (standard library only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For a skew-symmetric $C=(c_{ij})$ over a field $k$ of characteristic $0$, the log-canonical bracket is $\{f,g\}=\sum_{i,j}c_{ij}x_ix_j\,\partial_if\,\partial_jg$, so $\{x_i,x_j\}=c_{ij}x_ix_j$. Call $C$ generic if $\{c_{ij}\}_{i<j}$ is linearly independent over $\mathbb Q$.

**Theorem 1.** If $C$ is generic and $\{f,g\}=0$ for $f,g\in k[x_1,\dots,x_n]$, then $f,g$ are algebraically dependent. For $n\ge3$ there is no polynomial integrable system, since one needs at least $n/2>1$ independent commuting integrals. Generic real $C$ exist for every $n$.

**Theorem 2.** For $n=3$ and generic $C$ over $\mathbb C$, any two commuting algebraic functions are algebraically dependent.

**Theorem 3.** (a) The integer bracket on $\mathbb R^3$ with $\{x_1,x_2\}=-3x_1^2-5x_1x_2-3x_1x_3+2x_2^2+x_2x_3+x_3^2$, $\{x_1,x_3\}=-2x_1^2-x_1x_2-2x_1x_3-x_2^2+3x_2x_3+3x_3^2$, $\{x_2,x_3\}=x_1^2-3x_1x_2+8x_1x_3-3x_2^2+2x_2x_3+9x_3^2$ (rank $2$) admits no two independent commuting algebraic functions. (b) With $T$ the column companion matrix of $t^4-4t^2-t+1$ (last column $(-1,1,4,0)^\top$, subdiagonal ones), $A(x)=(Tx)x^\top-x(Tx)^\top+(T^2x)(T^3x)^\top-(T^3x)(T^2x)^\top$ is an integer quadratic Poisson tensor on $\mathbb R^4$ with $\det A=N(x)^2$, $N(x)=\det(x_1I+x_2T+x_3T^2+x_4T^3)$, and no polynomial integrable system.

## Proof outline

1. Fix a monomial order. The coefficient of $x^{\deg p+\deg q}$ in $\{p,q\}$ is $\mathrm{lc}(p)\,\mathrm{lc}(q)\sum_{i,j}c_{ij}(\deg p)_i(\deg q)_j$. If $\{p,q\}=0$, genericity forces all $2\times2$ minors of $(\deg p,\deg q)$ to vanish.
2. For commuting, algebraically independent $f,g$ and $K=(\deg f)_{i_0}+(\deg g)_{i_0}$ with $(\deg f)_{i_0}>0$, the $(K+1)^2$ products $f^ag^b$ ($a,b\le K$) are linearly independent, commute with $f$, and have leading exponents on the ray of $\deg f$ with $i_0$-coordinate at most $K^2$. Reading off the coefficients at these $K^2+1$ ray points is injective on their span, so $(K+1)^2\le K^2+1$, a contradiction.
3. Theorem 2: $df\wedge dg\wedge\sum_i\lambda_i\,dx_i/x_i=\{f,g\}\,\bigwedge_i dx_i/x_i$ with $\lambda=(c_{23},-c_{13},c_{12})$, so $\sum\lambda_i\,dx_i/x_i=0$ in $\Omega^1_{M/\mathbb C(f,g)}$. Taking residues at a discrete valuation of $M$ trivial on $\mathbb C(f,g)$ gives a nontrivial $\mathbb Z$-relation $\sum\lambda_iv(x_i)=0$.
4. Theorem 3: a Vandermonde change of variables in the roots of $t^3+t^2-2t-1$ (cyclic) or $t^4-4t^2-t+1$ (Galois group $S_4$) turns the integer brackets into log-canonical brackets. Genericity comes from a $\mathbb Z$-basis of the cubic field, and in the quartic case from $S_4$-equivariance on $\Lambda^2\mathbb Q^4=V_{(3,1)}\oplus V_{(2,1,1)}$ with nonvanishing on both summands.

## Scope

Lean declarations (namespace `BolsinovMatveevMirandaTabachnikovPoisson`):

| Declaration | Statement |
|---|---|
| `IsSkew`, `IsQIndep`, `logBracket`, `bil`, `IsCommutingFamily` | Skew matrices, $\mathbb Q$-independence of $\{c_{ij}\}_{i<j}$, the bracket over `MvPolynomial σ k`, the form $\sum c_{ij}\alpha_i\beta_j$, pairwise commuting families. |
| `logBracket_X_X`, `logBracket_swap`, `logBracket_self`, `logBracket_add_left`, `logBracket_add_right`, `logBracket_smul_right`, `logBracket_mul_right`, `logBracket_one_right`, `logBracket_zero_right`, `logBracket_pow_right` | $\{x_i,x_j\}=c_{ij}x_ix_j$, skew-symmetry, bilinearity and the Leibniz rule. |
| `logBracket_eq_euler`, `logBracket_monomial`, `bil_add_right`, `bil_swap`, `jacobi_monomial`, `logBracket_jacobi` | Monomial formula and the Jacobi identity. |
| `coeff_X_mul_pderiv`, `degree_X_mul_pderiv_le`, `coeff_degree_add_logBracket` | The leading-term formula for any `MonomialOrder`. |
| `sum_subtype_lt`, `sum_sum_eq_sum_lt`, `minors_eq_zero`, `degree_minors_of_logBracket_eq_zero` | Genericity forces vanishing minors of leading exponents. |
| `le_of_minors`, `ray_coord_le` | Monomial orders restricted to a ray. |
| `not_algebraicIndependent_of_logBracket_eq_zero` | Theorem 1, first part, for finite linearly ordered `σ` and any field `k` of characteristic $0$. |
| `card_le_one_of_commuting_family`, `no_polynomial_integrable_system` | Algebraically independent commuting families have size $\le1$; none with $n\le2r$ when $n\ge3$. |
| `skewOfUpper`, `skewOfUpper_isSkew`, `isQIndep_skewOfUpper`, `exists_isSkew_isQIndep_real` | Generic real skew matrices exist for every $n$ (from $\dim_{\mathbb Q}\mathbb R=\mathfrak c$). |
| `question_5_9_negative` | For every $n\ge3$: a real skew $C$ whose bracket is quadratic on coordinates, satisfies Jacobi, has no two algebraically independent commuting polynomials, and has no algebraically independent commuting family of size $r$ with $n\le2r$. |

The Lean statement encodes integrability through its consequence $n\le2r$ and uses algebraic independence over the coefficient field; the equivalence with functional independence (Jacobian criterion) is in `paper.tex` only. **Not formalized** (proved in `paper.tex`, checked in `verify.py`): Theorem 2, Theorem 3, and the generic-corank statement of Lemma 2.1(iii).

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the Jacobi identity for log-canonical brackets in $n=3,4,5$, centralizer dimensions for formally generic $C$, the determinant identity of Theorem 2, the arithmetic of $t^3+t^2-2t-1$ and $t^4-4t^2-t+1$ (roots, irreducibility, discriminant $1957$, cubic resolvent, $S_4$ characters, the factorization used for $V_{(2,1,1)}$), the Jacobi identities and change-of-variables identities for both integer brackets, $\det A=N^2$, small centralizers, and the leading-term formula on random examples.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint with complete proofs.
