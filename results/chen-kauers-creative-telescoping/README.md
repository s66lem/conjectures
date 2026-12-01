# Chen–Kauers Problem 12: multivariate binomial sums are block diagonals of rational power series

## Status

- **Problem:** S. Chen and M. Kauers, *Some open problems related to creative telescoping*, J. Syst. Sci. Complex. 30 (2017) 154–172, arXiv:1609.03768, Section 6, Problem 12 (catalog ID `ARXC-30042`): is a sequence $b_{k_1,\dots,k_s}$ a binomial sum in the sense of Bostan–Lairez–Salvy if and only if there are a rational power series $\sum a_{n}x^{n}$ in $r$ variables and $i_1+\dots+i_s=r$ with $b_{k_1,\dots,k_s}=a_{k_1,\dots,k_1,\dots,k_s,\dots,k_s}$ ($k_j$ repeated $i_j$ times)?
- **Outcome:** Yes, for every $s\ge1$. In the forward direction all $i_j\ge1$. The proof uses no roots of unity and no assumption on the characteristic.
- **Lean 4 formalization:** [`lean/Conjectures/ChenKauersCreativeTelescoping.lean`](../../lean/Conjectures/ChenKauersCreativeTelescoping.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). See the scope section for what is and is not formalized.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact rational and finite-field arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

A power series $S\in K[[x_1,\dots,x_r]]$ is rational if $QS=P$ for polynomials $P,Q$ with $Q(0)\ne0$. For $i\in\mathbb N^s$ with $\sum_j i_j=r$, $b:\mathbb N^s\to K$ is an $i$-block diagonal of $S=\sum a_nx^n$ if $b_k=a_{\pi_i(k)}$ with $\pi_i(k)=(k_1^{\times i_1},\dots,k_s^{\times i_s})$. A sequence on $\mathbb N^s$ is a binomial sum if it agrees on $\mathbb N^s$ with a binomial sum on $\mathbb Z^s$ (Bostan–Lairez–Salvy, Definition 1) that vanishes outside $\mathbb N^s$.

**Theorem.** For every $s\ge1$, $b:\mathbb N^s\to K$ is a binomial sum if and only if it is a block diagonal of a rational power series.

**Splitting lemma (any field).** For every map $f:\tau\to\sigma$ of finite variable sets and every rational $F\in K[[x_\sigma]]$, the series $f^\ast F=\sum_{e\in\mathbb N^\tau}([x^{f_\ast e}]F)\,x^e$, with $(f_\ast e)_i=\sum_{f(t)=i}e_t$, is rational. In particular, splitting $y$ into $u_1,\dots,u_A$ gives a rational series with $[u^a x^c]F^{(A)}=[y^{a_1+\dots+a_A}x^c]F$.

## Proof outline

1. **Merge step.** For $a\ne b$, let $W$ have coefficients $[x^e]W=[x^{e'}]G$, where $e'$ moves the $x_b$-exponent onto $x_a$. With $A=G|_{x_b=0}$ and $B=A|_{x_a\to x_b}$, $(x_a-x_b)W=x_aA-x_bB$. Clearing denominators gives $(x_a-x_b)Q_0Q_1W=N$ with $N$ a polynomial vanishing under $x_b\mapsto x_a$, so $x_a-x_b$ divides $N$ and $W$ is rational. Induction on the number of variables gives the splitting lemma.
2. **Shift.** $\sum_e([x^{e+m}]R)x^e$ is rational when $R$ is ($R-R|_{x_i=0}=x_iT$).
3. **Constant terms** (as in Bostan–Lairez–Salvy, Theorem 2): every binomial sum is $b_k=[t^kz^0]\widetilde R$ for a rational function $\widetilde R(t,z)$, coefficients taken in the Hahn series field over $\mathbb Z^{s+p}$ with lex order.
4. **Monomial order.** A product of nonnegative integer shears $M$ (lower unitriangular, lex-increasing) makes the denominator $Cy^m(1+g)$, so $b_k=[y^{M(k,0)+m}]R$ for a rational power series $R$.
5. **Block diagonal.** Split each $y_i$ into $\sum_jM_{ij}$ variables, the $M_{ij}$ of them in block $j$; by steps 1–2 the result is rational and its $(\sum_iM_{ij})_j$-block diagonal is $b$.
6. **Converse.** For $S=x^{m_0}/(1+\sum_\ell c_\ell x^{m_\ell})$, $a_{\pi_i(k)}$ is a sum over $\nu\in[0,L(k)]^e$, $L(k)=\sum_j i_jk_j$, of multinomial coefficients times Kronecker deltas of affine forms; directed sums with affine upper limits and Heaviside factors make this a binomial sum on $\mathbb Z^s$.

For $s=1$, Bostan–Lairez–Salvy average over roots of unity to pass from $[y^{kM+m}]R$ to a diagonal; the splitting lemma replaces that step by a rational one.

## Scope of the Lean formalization

| Declaration | Statement |
|---|---|
| `IsPoly`, `IsRat`, `isRat_add`, `isRat_mul`, `isRat_smul`, `isRat_map` | Polynomials and rational power series (`Q * F = P`, `Q(0) ≠ 0`) and their closure properties. |
| `isRat_rename`, `isRat_killCompl`, `coeff_kill`, `isRat_kill` | Renaming variables and setting variables to `0` preserve rationality. |
| `coeff_splitB`, `dvd_sub_rename_merge`, `isRat_merge` | Merge step: identity $(x_a-x_b)W=x_aA-x_bB$, divisibility by $x_b-x_a$, rationality of $W$. |
| `pull`, `coeff_pull`, `pull_pull`, `isRat_pull_card`, `isRat_pull` | Splitting lemma for every map of finite variable sets. |
| `rational_variable_splitting` | $A$-way splitting of one variable with spectator variables. |
| `shift`, `isRat_shift_single`, `isRat_shift` | Shift by a monomial preserves rationality. |
| `blockExp`, `blockExp_offset`, `IsBlockDiagonal` | The block exponent $\pi_i(k)$ on `Fin (i₀+⋯+i_{s-1})`, laid out as consecutive blocks; the right-hand side of Problem 12. |
| `isBlockDiagonal_of_labels`, `isBlockDiagonal_of_linear_exponents` | Step 5: if $b_k=[y^{Mk+m}]T$ with $T$ rational and $M\ge0$, then $b$ is a block diagonal of a rational power series. |

**Not formalized** (proved in `paper.tex`, checked in `verify.py`): the definition of binomial sums, the constant-term representation (step 3), Hahn series and the monomial-order lemma (step 4), and the converse (step 6). The Lean file therefore proves the splitting lemma and the passage from linear exponent forms to block diagonals, not the theorem itself.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` runs the full constructive pipeline in exact arithmetic: 3-way splitting (256 monomials); the forward direction end to end for seven binomial sums with $s=2,3$, including a cross-block overlap that forces splitting and a nonzero pole-clearing case; the converse formula on three rational series, including a zero block; and $p$-way splitting over $\mathbb F_2,\mathbb F_3,\mathbb F_5$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint with complete proofs.

## Prior art

Bostan, Lairez and Salvy (*Multiple binomial sums*, J. Symbolic Comput. 80 (2017) 351–386, arXiv:1510.07487) prove the case $s=1$ in characteristic $0$. Chen–Kauers state Problem 12 because that paper gives no characterization in several variables.
