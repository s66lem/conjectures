# Exact value of $c^{(1^a,2^{2b})}_{(1^a,2^{2b})(1^a,2^{2b})}$ and the failure of Conjecture 4.1

Lean names refer to [`ToutGoupilInvolutionClass.lean`](../../lean/Conjectures/ToutGoupilInvolutionClass.lean).

## Statement

Let $\lambda = (1^a, 2^{2b}) \vdash n = a + 4b$ and let $C_\lambda \subset S_n$ be the class of cycle type $\lambda$. Following eqs. (2)–(4) of Tout, Goupil and Al-Ayyoub (*Discrete Math. Lett.* **16** (2025) 100–107), fix $\sigma \in C_\lambda$ and put
$$
c(a,b) = c^{\lambda}_{\lambda\lambda} = \#\{\, p \in C_\lambda : p^{-1}\sigma \in C_\lambda \,\}.
$$
Conjecture 4.1 (eq. (14), p. 107) states that for $a \ge 0$ and $b > 0$
$$
c(a,b) = \frac{(2b)!}{2\,b!}\Big(2 + a(a-1)b + \sum_{i=2}^{\lfloor a/2\rfloor}\binom{a}{2i}\binom{b}{i}(2i-1)\Big).
$$

**Theorem.** For all $a, b \ge 0$,
$$
c(a,b) = \sum_{r=0}^{\min(b,\lfloor a/2\rfloor)} (2b-1)!!\; 2^{b-r}\binom{a}{2r}\binom{b}{r}\binom{2r}{r}
= \frac{(2b)!}{b!}\sum_{r}\binom{a}{2r}\binom{b}{r}\frac{\binom{2r}{r}}{2^r}.
$$

**Corollary.** For $b \ge 1$, eq. (14) holds if and only if $a \le 7$ or $b \le 3$. For $a \ge 8$ and $b \ge 4$ it undercounts. The smallest counterexample is $(a,b) = (8,4)$ in $S_{24}$, where $c(8,4) = 1\,725\,990$ and eq. (14) gives $1\,724\,520$.

## Lean definitions

- `IsInvolutionClass a b p`: $p^2 = 1$, $p$ has $a$ fixed points and $4b$ moved points. On $\mathrm{Fin}(a+4b)$ this is the class of `canonSigma a b` (`isInvolutionClass_iff_isConj`), and on any finite type it is equivalent to cycle type $(2^{2b})$ plus cardinality $a+4b$ (`isInvolutionClass_iff_cycleType`).
- `canonSigma a b`: the involution of $\mathrm{Fin}(a+4b)$ that fixes $0,\dots,a-1$ and swaps $a+2j$ with $a+2j+1$. It is defined by transporting `sigma0` along `canonEquiv`.
- `structCoeff a b`: $\#\{p \in S_{a+4b} : p \in C_\lambda,\ p^{-1}\,\mathtt{canonSigma}\ a\ b \in C_\lambda\}$. The theorem `coeffAt_eq_structCoeff` shows that the same count at any $\sigma$ of type $\lambda$, on any finite type, equals `structCoeff a b`. So the choice of $\sigma$ in eq. (4) does not matter.
- `conjecturedCoeff a b`: the right side of eq. (14), written with natural-number division `(2 * b).factorial / (2 * b.factorial)`. For $b \ge 1$ this division is exact and equals $2^{b-1}(2b-1)!!$ (`prefactor_eq`).

## Reading of eq. (14)

The prefactor is printed as "$(2b)!/(2b!)$". We read it as $(2b)!/(2\cdot b!)$. This is the only reading that matches brute force on every small case: with $b = 1$ for $a \le 8$, with $b = 2$ for $a \le 4$, and with $b = 3$ for $a \le 2$ (`verify.py`, check 1). The alternative $(2b)!/(2^b b!)$ already fails at $(a,b) = (0,2)$, where it gives $6$ against the true value $12$. The summand is $(2i-1)$ as printed. Reading it as $(2i-1)!!$ fails earlier, at $(6,3)$: that gives $14520$ against the true $13920$, whereas the printed $(2i-1)$ matches there.

## Proof of the theorem

We use the model $X = F \sqcup (B \times \{0,1\})$ with $F = \mathrm{Fin}(a)$ and $B = \mathrm{Fin}(2b)$, and $\sigma_0 = \mathrm{id}_F \sqcup (\mathrm{id}_B \times \text{flip})$ (`sigma0`). Since $\sigma_0$ has type $\lambda$ (`sigma0_isInvolutionClass`), and the count is invariant under transport along bijections and under conjugation (`coeffAt_permCongr`, `coeffAt_conj`), we have $c(a,b) = \#S$ with
$$
S = \{\, p : p \in C_\lambda,\ p^{-1}\sigma_0 \in C_\lambda \,\}.
$$
On a set of size $a+4b$, membership in $C_\lambda$ means: $p^2 = 1$ and $p$ has exactly $a$ fixed points (`isInvolutionClass_iff_of_card`).

**Step 1 (commutation).** For involutions $p, \sigma$ in any group, $(p\sigma)^2 = 1 \iff p\sigma = \sigma p$ (`involution_prod_comm`). Indeed, $(p\sigma)^2 = 1$ means $p\sigma = (p\sigma)^{-1} = \sigma^{-1}p^{-1} = \sigma p$. For $p \in S$ we have $p^{-1} = p$, so $p$ commutes with $\sigma_0$.

**Step 2 (commuting permutations).** For $q \in \mathrm{Sym}(F)$, $\pi \in \mathrm{Sym}(B)$ and $E \subseteq B$ define
$$
L(q,\pi,E)\colon\ x \mapsto q(x)\ (x \in F), \qquad (j,t) \mapsto (\pi(j),\ t \oplus [j \in E])
$$
(`liftPerm`). Every $L(q,\pi,E)$ commutes with $\sigma_0$, and the triple is determined by $L(q,\pi,E)$ (`liftPerm_injective`). Conversely, every $p$ commuting with $\sigma_0$ is of this form (`exists_liftPerm_of_commute`). To see this, note that $p$ preserves $F = \mathrm{Fix}(\sigma_0)$. The relation $p(j,1) = \sigma_0 p(j,0)$ shows that $p(j,t) = (\pi(j),\ t \oplus e_j)$, where $(\pi(j), e_j) = p(j,0)$. Finally, $\pi$ is injective because $p$ is.

**Step 3 (conditions).** We have the following.
- $L(q,\pi,E)^2 = 1$ if and only if $q^2 = 1$, $\pi^2 = 1$ and $\pi(E) = E$ (`liftPerm_mul_self_iff`).
- $L(q,\pi,E)\,\sigma_0 = L(q,\pi,B \setminus E)$ (`liftPerm_mul_sigma0`).
- The number of fixed points of $L(q,\pi,E)$ is $\mathrm{fix}(q) + 2u$, where $u = \#\{j \in \mathrm{Fix}(\pi) : j \notin E\}$ (`fixCard_liftPerm`).

Put $v = \#\{j \in \mathrm{Fix}(\pi) : j \in E\}$. Then $p = L(q,\pi,E) \in S$ if and only if $q$ and $\pi$ are involutions, $E$ is $\pi$-invariant, and $\mathrm{fix}(q) + 2u = a = \mathrm{fix}(q) + 2v$. Hence $u = v =: r$ and $\mathrm{fix}(q) = a - 2r$. So $\#S$ is the number of such triples (`coeffAt_sigma0`, `dataSet`). Since $u + v = \mathrm{fix}(\pi) \le 2b$, we get $r \le b$. Grouping the triples by $r$ gives (`card_dataSet`)
$$
\#S = \sum_{r=0}^{b} Q_r\, P_r ,
$$
where $Q_r$ counts the involutions $q$ of $F$ with $r$ transpositions and $P_r$ counts the pairs $(\pi, E)$ with $u = v = r$.

**Step 4 (involution count).** An involution of an $m$-set with exactly $r$ transpositions is the same as a permutation of cycle type $(2^r)$ (`mul_self_and_fixCard_iff`). Mathlib's class-size formula `Equiv.Perm.card_of_cycleType` gives
$$
\frac{m!}{(m-2r)!\,2^r\,r!} = \binom{m}{2r}(2r-1)!!
$$
such permutations for $2r \le m$, and none otherwise (`involution_count`). Hence $Q_r = \binom{a}{2r}(2r-1)!!$ (`card_Qset`).

**Step 5 (invariant sets).** Let $\pi$ be an involution of $B$ with $2r$ fixed points, and put $M = \{j : j < \pi(j)\}$. Then $\{j : \pi(j) \ne j\} = M \sqcup \pi(M)$, so $2\#M + 2r = 2b$ (`two_mul_card_lt_add_fixCard`). The map
$$
E \mapsto \big(E \cap \mathrm{Fix}(\pi),\ E \cap M\big), \qquad (A, D) \mapsto A \cup D \cup \pi(D)
$$
is a bijection. It takes the $\pi$-invariant sets $E$ with $v = r$ (and hence $u = r$) to the pairs consisting of an $r$-subset $A$ of $\mathrm{Fix}(\pi)$ and an arbitrary subset $D$ of $M$ (`card_invariant`). So, for each such $\pi$, there are $\binom{2r}{r}2^{b-r}$ admissible sets $E$. By Step 4 there are $\binom{2b}{2b-2r}(2b-2r-1)!!$ such $\pi$. Hence
$$
P_r = \binom{2b}{2(b-r)}(2(b-r)-1)!!\,\binom{2r}{r}2^{b-r}
$$
(`card_Pset`).

**Step 6 (simplification).** For $r \le b$,
$$
(2r-1)!!\binom{2b}{2(b-r)}(2(b-r)-1)!! = (2b-1)!!\binom{b}{r}
$$
(`odd_choose_identity`). Multiplying both sides by $2^b r!(b-r)!$ turns each into $(2b)!$, using $(2k)! = 2^k k!(2k-1)!!$ (`factorial_two_mul`). So
$$
c(a,b) = \sum_{r=0}^{b}(2b-1)!!\,2^{b-r}\binom{a}{2r}\binom{b}{r}\binom{2r}{r}
$$
(`structCoeff_eq_sum`). The terms with $2r > a$ vanish, which gives `structCoeff_formula`. Since $(2b)!/b! = 2^b(2b-1)!!$, the cleared form is
$$
2^b c(a,b) = \frac{(2b)!}{b!}\sum_r 2^{b-r}\binom{a}{2r}\binom{b}{r}\binom{2r}{r}
$$
(`structCoeff_formula_factorial`). $\blacksquare$

## Comparison with eq. (14)

Let $b \ge 1$ and $K = (2b)!/(2\,b!) = 2^{b-1}(2b-1)!!$. Write both sides as sums over $0 \le i \le a+1$ with the common factor $(2b-1)!!\,2^{b-i}\binom{a}{2i}\binom{b}{i}$ (`tTerm`, `sTerm`):
- in $c(a,b)$ this factor multiplies $\binom{2i}{i}$;
- in eq. (14) it multiplies $g(i)$, where $g(0) = 1$, $g(1) = 2$ and $g(i) = (2i-1)2^{i-1}$ for $i \ge 2$ (`gcoef`, `conjecturedCoeff_eq_range`).

For $i \ge 2$ and $i \le b$ we have $2^{b-i}\,2^{i-1} = 2^{b-1}$. If $i > b$, then $\binom{b}{i} = 0$ on both sides. The terms $2K$ and $K\,a(a-1)b$ of eq. (14) are the $i = 0$ and $i = 1$ terms, because $2\binom{a}{2} = a(a-1)$.

**Lemma.** $\binom{2i}{i} = (2i-1)2^{i-1}$ for $i = 2, 3$ (values $6$ and $20$; `central_binom_two`, `central_binom_three`), and $\binom{2i}{i} > (2i-1)2^{i-1}$ for $i \ge 4$ (`central_binom_gt`).

*Proof.* For $i = 4$ we have $70 > 56$. Going from $i$ to $i+1$ multiplies the left side by $2(2i+1)/(i+1)$ and the right side by $2(2i+1)/(2i-1)$. The first factor is at least the second because $2i - 1 \ge i + 1$. In Lean the step uses `Nat.succ_mul_centralBinom_succ`. $\square$

So every term of eq. (14) is at most the corresponding term of $c(a,b)$ (`sTerm_le`). Two such terms are equal if and only if not all of $i \ge 4$, $i \le b$ and $2i \le a$ hold (`sTerm_eq_iff`). Hence the sums are equal if and only if no index $i$ satisfies all three conditions, which happens exactly when $a \le 7$ or $b \le 3$ (`conjecture_4_1_iff`). Otherwise eq. (14) is strictly smaller (`conjecture_4_1_lt_iff`).

At $(8,4)$ only the $i = 4$ term differs. The gap is
$$
K\Big(\frac{70}{8} - 7\Big) = 840 \cdot \frac{7}{4} = 1470,
$$
and $1\,725\,990 - 1\,724\,520 = 1470$ (`smallest_counterexample`, `conjecture_4_1_false`).

## Independent check by characters

`verify.py` also evaluates the Frobenius formula
$$
c^{\lambda}_{\lambda\lambda} = \frac{|C_\lambda|^2}{n!}\sum_{\chi \in \mathrm{Irr}(S_n)}\frac{\chi(\lambda)^3}{\chi(1)}
$$
with exact rational arithmetic. The characters come from the Murnaghan–Nakayama rule, summed over all $1575$ partitions of $24$ at $(8,4)$. This computation does not use the combinatorial argument above. It gives $13920$ at $(6,3)$, where eq. (14) holds, and $1\,725\,990$ at $(8,4)$ and $3\,626\,070$ at $(9,4)$. In both of the latter cases eq. (14) gives less: $1\,724\,520$ and $3\,612\,840$.
