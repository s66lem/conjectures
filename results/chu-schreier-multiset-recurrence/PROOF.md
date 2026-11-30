# Proof: the recurrence for $|A^{(s)}_{p,q,n}|$

## Setting

Fix integers $s, p, q \ge 1$. Following Chu, Geng, King, Miller, Tresch and Vasseur (*INTEGERS* 26 (2026), #A53, Section 5),
$$A^{(s)}_{p,q,n} = \{F \subseteq \{1^s, 2^s, \dots, (n-1)^s, n\} : n \in F,\ q \min F \ge p|F|\},$$
where $F$ is a sub-multiset: each $i < n$ occurs at most $s$ times and $n$ occurs once. Put $a_n = |A^{(s)}_{p,q,n}|$, so $a_0 = 0$.

Let $C \in M_q(\mathbb{Z}[y])$ be the companion matrix of $x^q - y^p$: $Ce_j = e_{j+1}$ for $j + 1 < q$ and $Ce_{q-1} = y^p e_0$ (indices $0, \dots, q-1$). Let $S(C) = I + C + \dots + C^s$, $d = q + ps$ and
$$D(y) = \det(I - yS(C)) \in \mathbb{Z}[y].$$

**Theorem.** $\deg D = d$, $D(0) = 1$, and the leading coefficient of $D$ is $\pm 1$. For every $n \ge d$,
$$\sum_{k=0}^{d} [y^k]D(y)\, a_{n-k} = 0.$$
In particular this holds for $n \ge q + ps + \lceil p/q \rceil$.

For $q = 1$, $D = 1 - \sum_{i=0}^{s} y^{1+ip}$, which is Theorem 1 of the paper. For $s = 1$, $D = (1-y)^q - y^{p+q}$, which is the recurrence of Beanland et al. (arXiv:2506.14312, the paper's reference [2]).

## Step 0: powers of $C$

Write $\langle m \rangle = m \bmod q$ and $\lfloor m \rfloor = \lfloor m/q \rfloor$. By induction on $k$,
$$C^k e_c = y^{p\lfloor c+k \rfloor} e_{\langle c+k \rangle}.$$
The induction step uses $\langle\langle c+1\rangle + k\rangle = \langle c+k+1\rangle$ and $\lfloor\langle c+1\rangle + k\rfloor + \lfloor c+1\rfloor = \lfloor c+k+1\rfloor$. Hence
$$K := I - yS(C), \qquad K_{rc} = [r = c] - \sum_{k=0}^{s} [r = \langle c+k\rangle]\, y^{1 + p\lfloor c+k\rfloor}.$$
(Lean: `cyc_pow_apply`, `Kmat_apply`.) Taking $k = q$ gives $C^q = y^p I$.

## Step 1: a slack family

For $n, j \ge 0$ let $G(n, j)$ be the number of sub-multisets $F$ of $\{1^s, \dots, (n-1)^s, n\}$ with $n \in F$ and
$$p(|F| + j) \le qx \quad \text{for all } x \in F.$$
Then $a_n = G(n, 0)$, because $q\min F \ge p|F|$ is the same as $qx \ge p|F|$ for all $x \in F$. Also $G(0, j) = 0$, since $0 \in F$ would force $p(|F|+j) \le 0$.

**Lemma 1 (peeling).** For $n, j \ge 0$,
$$G(n+1, j) + [p(1+j) \le qn] = \sum_{i=0}^{s} G(n, j+i) + [p(1+j) \le q(n+1)].$$

*Proof.* Let $F$ be counted by $G(n+1, j)$ with $F \ne \{n+1\}$, and let $i \le s$ be the multiplicity of $n$ in $F$. Write $F = L + i\cdot\{n\} + \{n+1\}$ with all elements of $L$ below $n$, and map $F \mapsto (i, F')$ with $F' = L + \{n\}$. Then $|F'| + i = |F|$, so $p(|F'| + j + i) = p(|F| + j)$. Every element of $F'$ other than $n$ is in $F$. For $x = n$: since $F \ne \{n+1\}$, either $i \ge 1$ and $n \in F$, or $L$ has an element $y < n$, and in both cases $p(|F|+j) \le qn$. So $F'$ is counted by $G(n, j+i)$, and $(i, F') \ne (0, \{n\})$.

Conversely, given $(i, F')$ counted by $G(n, j+i)$ with $(i, F') \ne (0, \{n\})$, write $F' = L + \{n\}$ and set $F = L + i\cdot\{n\} + \{n+1\}$. Here $n \ge 1$, because $p(|F'| + j + i) \le qn$ and $p \ge 1$. The conditions for $F$ follow from those for $F'$, using $q(n+1) \ge qn$ for the new element $n + 1$, and $F \ne \{n+1\}$. The two maps are inverse to each other. The excluded elements $\{n+1\}$ and $(0, \{n\})$ are counted exactly when $p(1+j) \le q(n+1)$ and $p(1+j) \le qn$, respectively. $\square$

(Lean: `G_succ`, by `Finset.card_bij'` on the two erased sets.)

Let $\nu_j = \lceil p(1+j)/q \rceil$. Since $p(1+j) \le qm \iff \nu_j \le m$, Lemma 1 becomes
$$G(n+1, j) = \sum_{i=0}^{s} G(n, j+i) + [n+1 = \nu_j]. \tag{1}$$

**Lemma 2 (shift).** $G(n, j+q) = G(n-p, j)$ if $p \le n$, and $G(n, j+q) = 0$ otherwise.

*Proof.* Induction on $n$, using only Lemma 1 and $G(0,\cdot) = 0$. If $n + 1 = m + 1 + p$, Lemma 1 at $(n, j+q)$, the induction hypothesis and $p(1+j+q) \le q(n+1) \iff p(1+j) \le q(m+1)$ turn it into Lemma 1 at $(m, j)$. If $n + 1 \le p$, then $q(n+1) \le pq < p(1+j+q)$, so both indicators vanish, the sum vanishes by induction, and $G(n+1, j+q) = 0$. $\square$

Iterating, $G(m, r + qt) = G(m - pt, r)$ if $pt \le m$ and $0$ otherwise. (Lean: `G_shift`, `G_shift_mul`.)

## Step 2: the linear system

For $r = 0, \dots, q-1$ let $g_r(y) = \sum_{n \ge 0} G(n, r) y^n \in \mathbb{Z}[[y]]$. Combining (1) with Lemma 2 for $j + i = \langle c+i\rangle + q\lfloor c+i\rfloor$, comparing coefficients gives
$$g_c - \sum_{k=0}^{s} y^{1 + p\lfloor c+k\rfloor}\, g_{\langle c+k\rangle} = y^{\nu_c} \qquad (0 \le c < q).$$
By Step 0, the left side is $\sum_r K_{rc}\, g_r$. So $K^{\mathsf T} g = v$ with $v_c = y^{\nu_c}$. (Lean: `gps_identity`, `mulVec_gps`.)

## Step 3: Cramer's rule

Over $\mathbb{Z}[[y]]$, $\mathrm{adj}(K^{\mathsf T})K^{\mathsf T} = \det(K)\, I$, so
$$D(y)\, g_0(y) = \det\big(K^{\mathsf T} \text{ with column } 0 \text{ replaced by } v\big) =: Q(y) \in \mathbb{Z}[y].$$
Since $g_0 = \sum a_n y^n$, the coefficient of $y^n$ gives
$$\sum_{k=0}^{n} [y^k]D \cdot a_{n-k} = [y^n]Q. \tag{2}$$
(Lean: `D_mul_gps`, `sum_antidiagonal_eq_coeff_Q`.)

## Step 4: degrees through $y = t^q$

Substitute $y = t^q$ (`expand`). For $0 \le r, c < q$ put
$$K''_{rc}(t) = [r = c] - \sum_{k=0}^{s} [r = \langle c+k\rangle]\, t^{q + pk}.$$
Since $\langle c+k\rangle + q\lfloor c+k\rfloor = c + k$, the identity
$$t^{pr} K_{rc}(t^q) = K''_{rc}(t)\, t^{pc} \tag{3}$$
holds entrywise (Lean: `entry_identity`). In matrix form, $\Lambda K(t^q) = K''\Lambda$ with $\Lambda = \mathrm{diag}(t^{pr})$. Therefore $D(t^q) = \det K''$ (`expand_D`). In $K''$ every entry has degree at most $d$, and the coefficient of $t^d$ in $K''_{rc}$ is $-[r = \langle c+s\rangle]$. This is $-P^s$, where $P$ is the cyclic permutation matrix.

**Lemma 3.** If every entry of $B \in M_q(\mathbb{Z}[t])$ has degree at most $m$, then $\deg \det B \le qm$ and $[t^{qm}]\det B = \det([t^m]B_{ij})$. (Expand the determinant over permutations. Lean: `natDegree_det_le_weighted` with zero weights, `coeff_det_of_natDegree_le`.)

So $[t^{qd}] D(t^q) = \det(-P^s) = (-1)^q (\det P)^s$. Since $P^q = I$, $(\det P)^q = 1$ and $|\det P| = 1$. Comparing degrees gives $\deg D = d$ and $[y^d]D = \pm 1$. Also $D(0) = \det(K(0)) = \det I = 1$. (Lean: `D_natDegree`, `D_degree`, `D_leadingCoeff_abs_one`, `D_coeff_zero`.)

**Lemma 4 (weighted degree).** Let $B \in M_q(\mathbb{Z}[t])$ and $w, b : \{0,\dots,q-1\} \to \mathbb{N}$ with $\deg B_{ij} + w_j \le b_j + w_i$ whenever $B_{ij} \ne 0$. Then $\deg \det B \le \sum_j b_j$.

*Proof.* For a permutation $\sigma$ with $\prod_j B_{\sigma(j) j} \ne 0$, sum the inequalities over $j$. The weights cancel because $\sum_j w_{\sigma(j)} = \sum_j w_j$. $\square$

Apply Lemma 4 to $B = $ ($K^{\mathsf T}$ with column $0$ replaced by $v$), after $y = t^q$, with $w_i = pi$:

- Column $0$: $\deg t^{q\nu_\rho} = q\nu_\rho \le p(1+\rho) + q - 1$, so $b_0 = p + q - 1$.
- Column $c \ne 0$: the entry is $K_{c\rho}(t^q)$, and (3) gives $\deg K_{c\rho}(t^q) + pc \le d + p\rho$. So $b_c = d$.

Hence $q \deg Q \le (p + q - 1) + (q-1)d < qd$, because $p \le ps$. So $\deg Q < d$ (Lean: `natDegree_Q_lt`).

## Step 5: conclusion

For $n \ge d$, the right side of (2) vanishes. Also $[y^k]D = 0$ for $k > d$, so the sum in (2) is $\sum_{k=0}^{d} [y^k]D \cdot a_{n-k}$. This proves the theorem (Lean: `schreier_multiset_recurrence_of_le`, `schreier_multiset_recurrence`). $\blacksquare$

## Special cases

- $q = 1$: $K$ is $1 \times 1$, so $D = 1 - \sum_{i=0}^{s} y^{1+ip}$, i.e. $a_n = \sum_{i=0}^{s} a_{n-1-ip}$ for $n \ge 1 + ps$ (`D_q_eq_one`, `recurrence_q_eq_one`).
- $s = 1$: $K = (1-y)I - yC$. Laplace expansion along row $0$ leaves a lower-triangular minor with diagonal $1 - y$ and an upper-triangular minor with diagonal $-y$, so $D = (1-y)^q - y^{p+q}$ (`D_s_eq_one`).
- Section 5 of the paper. For $(2,1,3)$ and $(2,1,5)$, $D$ equals the conjectured characteristic polynomial, so those two conjectured recurrences hold, from $n \ge 5$ and $n \ge 7$ respectively (`D_2_1_3`, `D_2_1_5`, `recurrence_2_1_3`, `recurrence_2_1_5`). For $(2,1,2)$, $(2,1,4)$ and $(2,3,2)$, $D = (1-y)\,C_{\text{conj}}(y)$ (`D_2_1_2`, `D_2_1_4`, `D_2_3_2`). The theorem then gives the first difference of the conjectured recurrence. The undifferenced form needs one more initial check per case; the $(2,1,2)$ case was proved separately by trureturing.

## Observed sharpening (not proved)

$D(1) = 0$ if and only if $\gcd(s, q) > 1$. This follows from the factorization $D = \prod_{\omega^q = 1}(1 - yS(\omega y^{p/q}))$: the factor at $y = 1$ is $1 - S(\omega)$, which vanishes iff $\omega \ne 1$ and $\omega^{s+1} = \omega$, i.e. $\omega^s = 1$. In every case checked by `verify.py` ($s, p, q \le 4$, 40 further terms), $D/(1-y)$ already annihilates $(a_n)$ when $D(1) = 0$. That would give the $(2,1,4)$ and $(2,3,2)$ conjectures in their printed form. We do not prove this sharpening.
