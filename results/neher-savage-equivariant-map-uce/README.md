# Neher–Savage: universal central extensions of equivariant map algebras

## Status

- **Problem:** E. Neher and A. Savage, *A survey of equivariant map algebras with open problems*, Contemp. Math. 602 (2013), [arXiv:1211.1024v2](https://arxiv.org/abs/1211.1024v2), Section 7.2.4 (catalog ID `ARXM-30074`): relate $\mathfrak{uce}((\mathfrak g\otimes A)^\Gamma)$ to $\mathfrak{uce}(\mathfrak g\otimes A)$; "the formula one is aiming for is then very natural: $\mathfrak{uce}((\mathfrak g\otimes A)^\Gamma)\cong(\mathfrak{uce}(\mathfrak g\otimes A))^\Gamma$."
- **Outcome:** **Negative in general.** The canonical map $\Phi:\mathfrak{uce}(\mathfrak M)\to(\mathfrak{uce}(\mathfrak g\otimes A))^\Gamma$ (for perfect $\mathfrak M=(\mathfrak g\otimes A)^\Gamma$) can have infinite-dimensional kernel or cokernel, for faithful actions on simple $\mathfrak g$ and on affine spaces. Three mechanisms are exhibited, $H_2(\mathfrak M)$ is computed for all perfect $\mathbb Z/2$-equivariant map algebras and all $\mathfrak{so}_8$-triality map algebras, and a sufficient condition for $\Phi$ to be an isomorphism for every $A$ is given.
- **Lean 4 formalization:** [`lean/Conjectures/NeherSavageEquivariantMapUCE.lean`](../../lean/Conjectures/NeherSavageEquivariantMapUCE.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It proves the three counterexamples in their cohomological (dual) form; see the coverage section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Throughout, $k$ is an algebraically closed field of characteristic $0$ (note that the Lean 4 counterexamples are proved over $\mathbb{Q}$ and over any characteristic-$0$ field containing a primitive cube root $\omega$, hence hold over $k$), $\Phi$ restricts on centres to $\phi:H_2(\mathfrak M)\to(\Omega^1_A/dA)^\Gamma$, and $\phi^*$ sends $\lambda$ to the Kassel cocycle $(x\otimes a,y\otimes b)\mapsto\kappa(x,y)\lambda(a\,db)$ on $\mathfrak M$. Then $(\ker\Phi)^*\cong\mathrm{coker}\,\phi^*$ and $(\mathrm{coker}\,\Phi)^*\cong\ker\phi^*$.

**Obstruction I** ($\mathbb Z/2$, $\mathfrak g^\Gamma$ not simple). $\mathfrak g=\mathfrak{sp}_4$, $\sigma=\mathrm{Ad}(\mathrm{diag}(1,-1,1,-1))$ with $\mathfrak g_0=\mathfrak{sl}_2\oplus\mathfrak{sl}_2$, $A=k[x,y,z]$, $\sigma(x,y,z)=(-x,y,z)$. Both $X=\mathbb A^3$ and $X/\Gamma$ are smooth, $\mathfrak M$ is perfect, $\Phi$ is onto, and $\ker\Phi\cong k[y,z]\,dy\wedge dz$.

**Obstruction II** ($\mathfrak g^\Gamma$ simple). $\mathfrak g=\mathfrak{so}_8$ with triality, $\mathfrak g^\Gamma=G_2$, $A=k[x,y,z]$, $\sigma(x,y,z)=(\omega x,\omega y,z)$. Then $\ker\Phi\cong\Lambda^2_{A_0}(A_1/A_2^2)\cong k[z]\,(x\wedge y)$, although $\Omega^1_{A/I_\Gamma}/d(A/I_\Gamma)=0$.

**Obstruction III** (non-surjectivity). $\mathfrak g=\mathfrak{sp}_8$ on $k^8=V_0\oplus V_1\oplus V_2\oplus V_3$ with $\Gamma=(\mathbb Z/2)^3$ acting by characters $0,\chi_1,\chi_2,\chi_3$; $A=k[x_1,x_2,u,v,z]$ with weights $(\chi_1,\chi_2,\chi_*,\chi_*,0)$, $\chi_*=\chi_1+\chi_2+\chi_3$. The weight $\chi_*$ does not occur in $\mathfrak g$, and $\mathrm{coker}\,\Phi$ is infinite-dimensional.

**Theorem 2** (all perfect $\mathbb Z/2$-cases). $0\to(\Omega^1_{A_0/A_1^2}/d)^{\oplus(r-1)}\to H_2(\mathfrak M)\to(\Omega^1_A/dA)^{\mathbb Z/2}\to0$, split, where $r$ is the number of simple ideals of $[\mathfrak g_0,\mathfrak g_0]$; $\Phi$ is an isomorphism iff $r=1$ or $\Omega^1_{A_0/A_1^2}=d(A_0/A_1^2)$.

**Theorem 3** (triality). $H_2(\mathfrak M)\cong(\Omega^1_A/dA)^{\mathbb Z/3}\oplus\Lambda^2_{A_0}(A_1/A_2^2)\oplus\Lambda^2_{A_0}(A_2/A_1^2)$ for every $A$.

## Proof outline

1. Every class in $H^2(\mathfrak M)$ has a $\mathfrak g^\Gamma$-invariant representative (Casimir projection), and a coboundary that is $\mathfrak g^\Gamma$-invariant comes from an invariant 1-cochain because $\mathfrak M$ is perfect.
2. By Schur's lemma an invariant 2-cochain is a tuple of bilinear forms on the isotypic pieces of $A$; the cocycle identity on each type of triple gives cyclic-cocycle conditions (Kassel) plus extra freedom: a separate cyclic cocycle on $A/I_\Gamma$ for each further simple ideal of $\mathfrak g^\Gamma$ (Obstruction I), or $A_0$-balanced skew forms on $A_1/A_2^2$ when $\mathfrak g_1\cong\mathfrak g_2$ is self-dual (Obstruction II).
3. Obstruction III: the functional $\lambda_n(\omega)=[z^n](\partial_u\omega_v-\partial_v\omega_u)|_{x_1=x_2=u=v=0}$ only sees coefficients of weight $\chi_*$, so its Kassel cocycle vanishes on $\mathfrak M$.
4. The image of $\phi$ equals the span of all Kassel values when $\mathfrak M=[\mathfrak g^\Gamma\otimes 1,\mathfrak M]$; in general it is the image of the 2-cycles. The hypothesis holds in all examples above.

## Lean coverage

| Declaration | Statement |
|---|---|
| `IsLie2Cocycle`, `coboundary`, `IsLie2Coboundary`, `coboundary_isLie2Cocycle`, `IsLie2Cocycle.comp` | Chevalley–Eilenberg 2-cocycles and coboundaries with trivial coefficients; pull-back along Lie maps. |
| `IsPerfectLie`, `IsCentralExtension`, `IsUniversalCentralExtension` | Definitions. |
| `perfect_coboundary_invariant` | If $L$ is perfect and $\delta f$ is $\mathrm{ad}X$-invariant, then $f\circ\mathrm{ad}X=0$. |
| `kaehlerForm`, `kaehlerForm_isCyclicCocycle`, `kasselCocycle`, `kasselCocycle_isLie2Cocycle` | For $\lambda$ on Mathlib's `KaehlerDifferential` vanishing on $dA$: $B_\lambda(a,b)=\lambda(a\,db)$ is a cyclic 1-cocycle and $\sum_{ij}\lambda(X_{ij}\,dY_{ji})$ is a 2-cocycle on $\mathfrak{gl}_n(A)$. |
| `traceKassel_isLie2Cocycle`, `poissonForm_isCyclicCocycle`, `pderiv_comm`, `pderiv_scaleHom` | Kassel cocycles for any cyclic $B$; Poisson-type cyclic cocycles on polynomial rings. |
| `IsSp`, `isSp_iff_mem_sp`, `isSp_iff`, `emaSp`, `emaSp_isPerfect` | $(\mathfrak{sp}_{2n}\otimes A)^\Gamma$ for $\Gamma$ generated by diagonal inner involutions and algebra automorphisms (matching Mathlib's `LieAlgebra.Symplectic.sp`); every such algebra is perfect. |
| `MI`, `MI_isPerfect`, `psiI_isLie2Cocycle`, `obstructionI_ker`, `obstructionI_ker_kaehler` | Obstruction I over $\mathbb Q$: the cocycles $\psi_n$, $n\in\mathbb N$, are linearly independent modulo coboundaries and modulo every cocycle $\sum_{ij}B(X_{ij},Y_{ji})$ ($B$ any bilinear form, in particular every $B_\lambda$). |
| `restrictI`, `restrictI_mem`, `restrictI_surjective` | The fixed-locus restriction $\mathfrak M_I\to\mathfrak g^\Gamma\otimes A/I_\Gamma$ is a Lie map onto the block-diagonal $x$-free matrices. |
| `MIII`, `MIII_isPerfect`, `exists_even_char`, `lamIII_D`, `kaehlerForm_lamIII_invariant`, `obstructionIII_vanish`, `lamIII_linearIndependent` | Obstruction III over $\mathbb Q$: $\lambda_n\in(\Omega^1_A)^*$ vanish on $dA$, are $\Gamma$-invariant and linearly independent, and $\phi^*(\lambda_n)=0$ on the nose. |
| `octT`, `octT_cyclic`, `act`, `act_lie`, `act_shift`, `MII`, `mem_MII`, `shift_preserves` | Octonion form $t=\mathrm{Re}((xy)z)$, its stabilizer in $\mathfrak{so}_8^3$ (local triality model), triality $(A,B,C)\mapsto(B,C,A)$, and the map algebra $(\mathfrak g_t\otimes A)^{\mathbb Z/3}$ for any $\tau$. |
| `cmat_col0`, `avec_lie`, `core_cyclic`, `psiII_isLie2Cocycle` | Over any char-0 field $k\ni\omega$: the exterior-square cocycles $\psi_n$ on $\mathfrak M_{II}$ are 2-cocycles. |
| `Uk`, `shiftM_Uk`, `trace_Uk_sq`, `psiII_test`, `obstructionII_ker` | Obstruction II: the $\psi_n$ are linearly independent modulo coboundaries and all cocycles $\sum B(X_{PQ},Y_{QP})$ (24-dimensional trace form). |

Not formalized (proved in `paper.tex`): the Casimir reduction lemma; $H^2=H_2^*$ and the passage from $\mathrm{coker}\,\phi^*$, $\ker\phi^*$ to $\ker\Phi$, $\mathrm{coker}\,\Phi$; the image formula and fixed-locus lower bound of Theorem 1; the full computations of Theorems 2, 3, 4; the identification of the local-triality algebra with $\mathfrak{so}_8$ (checked in exact arithmetic in `verify.py`) and perfection of $\mathfrak M_{II}$ (checked on truncations in `verify.py`). The Lean statements compare with Kassel-type cocycles for the trace form of the defining (respectively 24-dimensional) representation, which is a nonzero multiple of the Killing form.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks Jacobi for $\mathfrak{sl}_2,\mathfrak{sl}_3,\mathfrak{sp}_4,G_2,\mathfrak{so}_8$; brute-force Chevalley–Eilenberg $H^2$ and perfection of truncated map algebras against Theorems 2–4 (exact or modulo two large primes); graded $\dim(\ker\Phi)_d=d-1$ for $\mathfrak{sp}_4$ on $\mathbb Q[x,y,z]$, $d=2,3,4$; the $\mathfrak{sp}_8$ example including the $\lambda_n$; and the local-triality model ($\dim\mathfrak g_t=28$, bijective projections, bracket closure, $\dim\mathfrak g_t^\sigma=14$, the test element $U$).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

A literature check (arXiv, MathOverflow, the problem catalog; November 2026) found positive results only for twisted forms with Galois actions, including multiloop Lie tori (Sun, arXiv:1011.4086; Neher), and for gauge algebras with free actions (Janssens–Wockel, arXiv:1010.3569). No treatment of non-free actions, no counterexample, and no competing solution for `ARXM-30074` was found.
