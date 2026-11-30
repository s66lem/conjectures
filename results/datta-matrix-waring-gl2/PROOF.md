# Proof: matrix Waring problem with coefficients in $\mathrm{GL}(2, \mathbb{F}_p)$

Source: S. Datta, S. Ghosh, A. Maji, A. Manik, *Matrix Waring Problem in finite fields with
coefficients from GL(2, F_p)*, [arXiv:2611.16651v1](https://arxiv.org/abs/2611.16651) (Nov 2026),
Question 1.

## Statement

**Theorem.** Let $p$ be an odd prime and $k \ge 1$. The following are equivalent.

1. For all $A, B \in \mathrm{GL}_2(\mathbb{F}_p)$ and $C \in M_2(\mathbb{F}_p)$ there are
   $X, Y \in \mathrm{GL}_2(\mathbb{F}_p)$ with $A X^k + B Y^k = C$.
2. $\gcd(k, p-1) = 1$.

The paper proves (2) ⇒ (1) for sufficiently large $p$, with no explicit bound, using non-abelian
Gauss sums. The proof below works for every odd $p$, is elementary, and adds the converse.

Lean: `waring_gl2_iff` in
[`DattaMatrixWaringGL2.lean`](../../lean/Conjectures/DattaMatrixWaringGL2.lean).

**Scope.** Question 1 is phrased for fixed $k, A, B, C$. Read pointwise, it has trivial negative
instances once $\gcd(k, p-1) > 1$: for example, if $k$ is a multiple of the exponent of
$\mathrm{GL}_2(\mathbb{F}_p)$ then $X^k = Y^k = I$ and only $C = A + B$ is reachable. The paper's
theorem is uniform in $A, B, C$, and so is the result here.

## Notation

Write $F = \mathbb{F}_p$, $\mathrm{tr}$ and $\det$ for trace and determinant, and
$\mathrm{disc}(M) = (\mathrm{tr}\, M)^2 - 4 \det M$. Let

$$T = \{ M : \det M \ne 0, \text{ and } M \text{ is scalar or } \mathrm{disc}(M) \text{ is a nonzero square} \}.$$

So $T$ consists of the invertible matrices that are scalar or have two distinct eigenvalues in $F$.
Let $\mathrm{comp}(t, d) = \begin{pmatrix} 0 & -d \\ 1 & t \end{pmatrix}$, the companion matrix with
trace $t$ and determinant $d$.

For a set $S \subseteq M_2(F)$ and a matrix $B$, say $B$ is **$S$-good** if every $C$ can be written
as $C = N_1 + B N_2$ with $N_1, N_2 \in S$.

## 1. Every element of $T$ is a $k$-th power

**Lemma 1.** If $\gcd(k, p-1) = 1$ and $M \in T$, then $M = X^k$ for some $X \in \mathrm{GL}_2(F)$.

*Proof.* Choose $u$ with $ku \equiv 1 \pmod{p-1}$. For $x \in F^\times$, $x^{p-1} = 1$ gives
$(x^u)^k = x$. If $M = cI$, take $X = c^u I$. Otherwise $\mathrm{disc}(M) = s^2$ with $s \ne 0$.
Set $\lambda_{1,2} = (\mathrm{tr}\, M \pm s)/2$. Then $\lambda_1 + \lambda_2 = \mathrm{tr}\, M$,
$\lambda_1 \lambda_2 = \det M \ne 0$, and $\lambda_1 - \lambda_2 = s \ne 0$. $M$ is not scalar,
so by Lemma 2 below $M h = h \,\mathrm{comp}(\lambda_1 + \lambda_2, \lambda_1 \lambda_2)$ for an
invertible $h$. With $V = \begin{pmatrix} \lambda_2 & \lambda_1 \\ -1 & -1 \end{pmatrix}$
($\det V = \lambda_1 - \lambda_2$) one checks
$\mathrm{comp}(\lambda_1 + \lambda_2, \lambda_1 \lambda_2) V = V \,\mathrm{diag}(\lambda_1, \lambda_2)$.
Hence $M = H \,\mathrm{diag}(\lambda_1, \lambda_2) H^{-1}$ with $H = hV$, and
$X = H \,\mathrm{diag}(\lambda_1^u, \lambda_2^u) H^{-1}$ satisfies $X^k = M$. Since $\det M \ne 0$
and $k \ge 1$, $X$ is invertible. ∎

The argument is valid for $p \mid k$ as well.

## 2. Reduction to $B = I$ and companion matrices

**Lemma 2 (companion form).** If $B = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ is not scalar,
then $B h = h \,\mathrm{comp}(a + d, ad - bc)$ for

$$h = \begin{pmatrix} 1 & a \\ 0 & c \end{pmatrix} \ (c \ne 0), \quad
h = \begin{pmatrix} 0 & b \\ 1 & d \end{pmatrix} \ (c = 0,\ b \ne 0), \quad
h = \begin{pmatrix} 1 & a \\ 1 & d \end{pmatrix} \ (b = c = 0,\ a \ne d),$$

with $\det h = c$, $-b$, $d - a$ respectively. Each identity is a direct $2 \times 2$
multiplication. ∎

**Lemma 3 (invariance).** Suppose $S$ is closed under multiplication by nonzero scalars and under
conjugation $N \mapsto g N g^{-1}$.

- If $B$ is $S$-good, so is $cB$ for $c \ne 0$: $C = N_1 + (cB)(c^{-1} N_2)$.
- If $B$ is $S$-good, so is $g B g^{-1}$: write $g^{-1} C g = N_1 + B N_2$; then
  $C = g N_1 g^{-1} + (g B g^{-1})(g N_2 g^{-1})$.
- For $\ell \ne 0$, $\mathrm{comp}(t, d) = \ell^{-1}\, g\, \mathrm{comp}(\ell t, \ell^2 d)\, g^{-1}$ with
  $g = \mathrm{diag}(\ell^{-1}, 1)$. So $\mathrm{comp}(\ell t, \ell^2 d)$ $S$-good implies
  $\mathrm{comp}(t, d)$ $S$-good.

By Lemma 2, every invertible $B$ is scalar or conjugate to $\mathrm{comp}(\mathrm{tr}\, B, \det B)$
with $\det B \ne 0$. Hence: **if $I$ and all $\mathrm{comp}(t, d)$ with $d \ne 0$ are $S$-good, every
invertible $B$ is $S$-good**, and the third item lets one restrict $(t, d)$ to representatives of
the orbits $(t, d) \sim (\ell t, \ell^2 d)$.

$T$ satisfies the hypotheses of Lemma 3: $\det(cN) = c^2 \det N$,
$\mathrm{disc}(cN) = c^2 \mathrm{disc}(N)$, and trace, determinant, and scalarity are conjugation
invariant.

**Assembly.** Let $S \subseteq H_k := \{X^k : X \in \mathrm{GL}_2(F)\}$ and suppose every invertible
$B$ is $S$-good. Given $A, B, C$, write $A^{-1} C = N_1 + A^{-1} B N_2$ with $N_i = Z_i^k \in S$.
Then $A Z_1^k + B Z_2^k = C$. So (2) ⇒ (1) follows once some $S \subseteq H_k$ makes $I$ and the
companion matrices $S$-good.

## 3. Primes $p \ge 11$

**Lemma 4.** Let $p \ge 11$ and let $D \in T$ with $B D = E := \begin{pmatrix} 0 & e \\ 1 & 0 \end{pmatrix}$,
where $e = s_0^2$, $s_0 \ne 0$. Then $B$ is $T$-good.

*Proof.* Fix $C = \begin{pmatrix} c_{11} & c_{12} \\ c_{21} & c_{22} \end{pmatrix}$. For
$\mu \in F^\times$ put $N_2 = \mu D \in T$ and

$$N_1 = C - \mu E = \begin{pmatrix} c_{11} & c_{12} - \mu e \\ c_{21} - \mu & c_{22} \end{pmatrix},$$

so that $N_1 + B N_2 = C$. It remains to choose $\mu \ne 0$ with $N_1 \in T$. Directly,

$$\det N_1 = -e \mu^2 + (c_{12} + e c_{21}) \mu + (c_{11} c_{22} - c_{12} c_{21}),$$
$$\mathrm{disc}(N_1) = 4 e \mu^2 - 4 (c_{12} + e c_{21}) \mu + (c_{11} - c_{22})^2 + 4 c_{12} c_{21}.$$

Let $\beta = (c_{12} + e c_{21}) / s_0$, $\delta = \beta^2 - (c_{11} - c_{22})^2 - 4 c_{12} c_{21}$,
and $w = 2 s_0 \mu - \beta$. Then $\mathrm{disc}(N_1) = w^2 - \delta$, and $\mu \mapsto w$ is a
bijection of $F$.

For $t \in F^\times$ put $w(t) = (t + \delta/t)/2$ and $s(t) = (t - \delta/t)/2$; then
$w(t)^2 - \delta = s(t)^2$, and $s(t) \ne 0$ iff $t^2 \ne \delta$. Also $w(t) = w_0$ iff
$t^2 - 2 w_0 t + \delta = 0$. Let $R$ be the set of roots $\mu$ of $\det N_1 = 0$; $|R| \le 2$
since the leading coefficient $-e$ is nonzero. Let
$W = \{-\beta\} \cup \{2 s_0 \mu - \beta : \mu \in R\}$, so $|W| \le 3$. Exclude

- $t = 0$ (one value),
- $t^2 = \delta$ (at most two values),
- $t^2 - 2 w_0 t + \delta = 0$ for $w_0 \in W$ (at most six values).

At most $9 < p$ values are excluded, so some $t$ remains. Take $w = w(t)$ and
$\mu = (w + \beta)/(2 s_0)$. Then $w \notin W$, so $\mu \ne 0$ (as $w \ne -\beta$) and
$\det N_1 \ne 0$ (as $\mu \notin R$). Also $\mathrm{disc}(N_1) = s(t)^2 \ne 0$. Hence
$N_1 \in T$. ∎

**Choice of $D$.** For $B = I$ take $D = E = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
($\det = -1$, $\mathrm{disc} = 4$). For $B = \mathrm{comp}(t, d)$, $d \ne 0$, take $e = 1, s_0 = 1$
if $d \ne -1$, and $e = 4, s_0 = 2$ if $d = -1$, and

$$D = \begin{pmatrix} 1 & t e / d \\ 0 & -e / d \end{pmatrix}.$$

Then $B D = E$, $\det D = -e/d \ne 0$, and $\mathrm{disc}(D) = (1 + e/d)^2$. This is nonzero
because $d + e \ne 0$: when $d = -1$ and $e = 4$, $d + e = 3 \ne 0$ since $p \ne 3$.

With Lemma 1 (for $S = T$) and Lemma 3, this proves (2) ⇒ (1) for $p \ge 11$.

## 4. Primes $p = 3, 5, 7$

The counting in Lemma 4 needs $p > 9$. For $p \le 7$ the statement is checked by a finite
computation. By Lemma 3, it suffices to check $B = I$ and one companion matrix per orbit
$(t, d) \sim (\ell t, \ell^2 d)$.

- $p = 5$ (orbit representatives $(0,1), (0,2), (1,1), (1,2), (1,3), (1,4)$) and $p = 7$
  ($(0,1), (0,3), (1,1), \dots, (1,6)$): $S = T$. For each representative $B$ there is a list of at
  most 11 matrices $N \in T$ such that every $C \in M_2(F)$ has $C - B N \in T$ for some $N$ in the
  list. So $T + B T = M_2(F)$ for every $B$, independently of $k$.
- $p = 3$: $T + B T = M_2(\mathbb{F}_3)$ fails (66 failing pairs $(B, C)$ over the
  representatives), so a larger set is used: $S = \{Z : Z^{16} = I\}$. Since
  $|\mathrm{GL}_2(\mathbb{F}_3)| = 48$, every cube satisfies $(X^3)^{16} = I$, and conversely
  $Z^{16} = I$ gives $Z = (Z^{11})^3$; so $S$ is the set of cubes. If $k$ is odd (equivalently
  $\gcd(k, 2) = 1$), pick $u$ with $ku \equiv 1 \pmod{16}$; then $(Z^u)^k = Z$ for $Z \in S$, so
  $S \subseteq H_k$. $S$ is closed under scalars ($c^{16} = 1$ for $c \in \mathbb{F}_3^\times$) and
  conjugation. Lists of at most 6 elements of $S$ per representative
  ($I$, $(0,1), (0,2), (1,1), (1,2)$) cover all 81 matrices $C$.
- The orbit claim, that every $(t, d)$ with $d \ne 0$ is $(\ell^{-1} t', \ell^{-2} d')$ for a listed
  $(t', d')$, is a finite check over $F^2$.

The lists are in the Lean file (`certI3`, `certs3`, `certI5`, `certs5`, `certI7`, `certs7`). They
are checked by `decide +kernel` (`check3`, `check5`, `check7`, `norm3`, `norm5`, `norm7`). The
membership test for $T$ uses Euler's criterion for the discriminant. [verify.py](verify.py) [1]
repeats the check over all distinct sets $H_k$.

## 5. Necessity

Suppose $d = \gcd(k, p-1) > 1$ and let $q$ be a prime factor of $d$. By Cauchy's theorem
$F^\times$ has an element $y \ne 1$ with $y^q = 1$, so $y^k = 1 = 1^k$. The map $x \mapsto x^k$ on
the finite group $F^\times$ is not injective, hence not surjective. Pick $g \in F^\times$ that is
not a $k$-th power. Take $A = I$, $B = \mathrm{diag}(g, 1)$, $C = 0$. A solution gives
$X^k = -B Y^k$, and taking determinants,
$(\det X)^k = (-1)^2 g (\det Y)^k$, so $g = (\det X / \det Y)^k$. Contradiction. ∎

## Lean theorem map

File: [`lean/Conjectures/DattaMatrixWaringGL2.lean`](../../lean/Conjectures/DattaMatrixWaringGL2.lean),
namespace `DattaMatrixWaringGL2`.

| Result | Lean |
|---|---|
| Main theorem | `waring_gl2_iff` |
| Necessity (§5) | `waring_gl2_necessity` |
| Sufficiency, $p \ge 11$ (§3) | `waring_gl2_sufficient_ge_eleven` |
| Sufficiency, $p \in \{3, 5, 7\}$ (§4) | `waring_gl2_sufficient_small` |
| Lemma 1 | `root_of_InT`, `root_of_eigen` (set $T$: `InT`) |
| Lemma 2 | `companion_exists`, `companion_exists'` |
| Lemma 3 | `good_smul`, `good_conj`, `good_comp_scale`, `good_all`, `waring_of_good` |
| Lemma 4 and choice of $D$ | `good_of_D`, `exists_t`, `card_quad`, `good_one_generic`, `good_comp_generic` |
| §4 certificates | `check3`, `check5`, `check7`, `norm3`, `norm5`, `norm7`, `good_of_cert`, `good_small` |
| §4, $p = 3$ | `S16`, `root16`, `S16_smul`, `S16_conj` |
