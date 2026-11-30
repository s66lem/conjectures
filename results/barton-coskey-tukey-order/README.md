# Finite relations with $\delta(A)=\delta(A^\perp)=n$ below order $n!$

R. Barton, S. Coskey, P. Ellis, *Tukey morphisms between finite relations*,
Art Discrete Appl. Math. **9** (2026) #P3.08,
doi:[10.26493/2590-9770.1621.bf9](https://doi.org/10.26493/2590-9770.1621.bf9)
([arXiv:2302.02772](https://arxiv.org/abs/2302.02772)), Section 6:

> **Question 6.2.** Does there exist a binary relation $A$ such that the order of $A$ is less
> than $n!$, and $\delta(A)=\delta(A^\perp)=n$?
>
> **Question 6.3.** Suppose that $A$ is a binary relation of order at most $n!$, that
> $\delta(A)=\delta(A^\perp)=n$, and that $A$ is isomorphic to $A^\perp$. Does it follow that $A$
> is isomorphic to $C_n$?

Here $\delta(A)$ is the least size of a family $Y\subseteq A^+$ such that every $a\in A^-$ is
related to some $y\in Y$. The dual is $A^\perp=(A^+,A^-,\neg\check A)$, where $y\,A^\perp\,x$ iff
not $x\,A\,y$. The order of $A$ is $\max(|A^-|,|A^+|)$. $C_n$ is the relation of Theorem 6.1,
with $|C_n^\pm|=n!$. The authors report that $n!$ is optimal for $n=2,3$.

**Answer.**

- **Question 6.2:** for $n\ge1$, such a relation exists **iff $n\ge4$**. For $n\le3$ every
  relation with $\delta(A)=\delta(A^\perp)=n$ has order at least $n!$. For $n\ge4$ there is one of
  order $19\cdot n!/24$.
- **Question 6.3:** **no for every $n\ge4$.** There is a relation $A\cong A^\perp$ with
  $\delta(A)=\delta(A^\perp)=n$ and order $20\cdot n!/24<n!$. It is not isomorphic to $C_n$,
  whose order is $n!$.

The base cases are the Paley relation on $\mathbb Z_{19}$ ($x\,A\,y$ iff $y-x$ is a nonzero square)
and a self-dual circulant on $\mathbb Z_{20}$. Both have $\delta=\delta^\perp=4$. The block
construction of Figure 8 lifts any relation with $\delta=\delta^\perp=n$ to one with
$\delta=\delta^\perp=n+1$ and $n+1$ times the order, and it preserves self-duality. The proof
is in [`PROOF.md`](PROOF.md) and the [preprint](paper.pdf).

## Lean theorems

All results are in
[`BartonCoskeyTukeyOrder.lean`](../../lean/Conjectures/BartonCoskeyTukeyOrder.lean). They depend
only on `propext`, `Classical.choice` and `Quot.sound`. `BinRel` is a relation between two
finite types. `Dominating`, `domNum` (valued in `ℕ∞`, `⊤` when no dominating family exists),
`dual`, `order`, `Iso`, `IsSelfDual`, `lift` (Figure 8) and `canon` ($C_n$) are defined there.

| Theorem | Statement |
|---|---|
| `domNum_eq_iff` | `domNum A = n` iff a dominating family of size $n$ exists and every one has size at least $n$ |
| `canon_spec` | Theorem 6.1: for $n\ge2$, `order (canon n) = n !`, $\delta=\delta^\perp=n$, `canon n` is self-dual |
| `no_subfactorial_le_three` | $1\le n\le3$ and $\delta(A)=\delta(A^\perp)=n$ imply `n ! ≤ order A` |
| `block_lift` | $n\ge1$ and $\delta(A)=\delta(A^\perp)=n$ imply $\delta=\delta^\perp=n+1$ for `lift n A`, of order $(n+1)\cdot$`order A` |
| `block_lift_selfDual` | `lift n A` is self-dual when `A` is ($n\ge1$) |
| `paley_S3` | every $a,b,c\in\mathbb Z_{19}$ have $w$ with $w-a,w-b,w-c$ nonzero squares |
| `P19_domNum`, `P19_dual_domNum` | the Paley relation on `ZMod 19` has $\delta=\delta^\perp=4$ |
| `paley_tower` | for $n\ge4$ there is `A` with `order A * 24 = 19 * n !` and $\delta=\delta^\perp=n$ |
| `barton_question_6_2_iff` | for $n\ge1$: a relation of order `< n !` with $\delta=\delta^\perp=n$ exists iff $4\le n$ |
| `Q20_selfDual`, `Q20_domNum`, `Q20_dual_domNum` | the circulant on `ZMod 20` is self-dual with $\delta=\delta^\perp=4$ |
| `selfDual_tower` | for $n\ge4$ there is a self-dual `A` with `order A * 24 = 20 * n !` and $\delta=\delta^\perp=n$ |
| `barton_question_6_3_false` | for $n\ge4$ there is a self-dual `A` of order `< n !` with $\delta=\delta^\perp=n$ and `¬ Iso A (canon n)` |
| `barton_question_6_3_negative` | for $n\ge4$ the implication in Question 6.3 fails |

`P19_rel_iff` checks that the Paley relation is "$y-x$ is a nonzero square", and `D20_compl`
checks $\mathbb Z_{20}\setminus D=3D+1$. The finite checks use `decide +kernel`. These are the
19 normalized S3 witnesses, closure of the squares under multiplication, the dominating 4-sets,
the $\mathbb Z_{20}$ translate witnesses and the self-duality map. The $n=3$ bound and the lift
lemma are proved without enumeration.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages. All 58 theorems
  use only standard axioms.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in about
  2 s. It checks the Paley relation (δ, δ⊥, the 17 S3 certificates, affine reduction over all
  969 triples), the lift of $P_{19}$ (order 95, $\delta=\delta^\perp=5$), $C_4$ as the lift of
  the paper's $C_3$, the circulant $Q_{20}$ and its self-dual lift of order 100, and the $n=3$
  bound by exhaustive search.

The least order for $n=4$ is still open (it lies between 11 and 19). This is part of the
paper's Question 6.5. Question 6.3 for $n=2,3$ is not addressed here.

Zenodo DOI pending.
