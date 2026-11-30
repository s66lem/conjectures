# Complete Classification of Dedekind $\psi$-Quadratic Triples (Dimitrov, `NNTDM` 32(1), 2026, Question 1)

## 1. Problem Statement

The Dedekind psi function is the multiplicative arithmetic function defined on positive integers by $\psi(1) = 1$ and
$$\psi(n) = n \prod_{p \mid n} \left(1 + \frac{1}{p}\right) = \prod_{p \mid n} p^{\nu_p(n) - 1}(p + 1).$$

In Section 4 of *On $\psi$-quadratic $k$-tuples and their generalizations* (*Notes on Number Theory and Discrete Mathematics* **32**(1) (2026), 162–172, DOI `10.7546/nntdm.2026.32.1.162-172`), Stoyan Dimitrov defines a **$\psi$-quadratic triple** as positive integers $a \le b$ and $c$ satisfying
$$\psi(a)^2 = \psi(b)^2 = a^2 + b^2 + c^2.$$
After proving that every symmetric solution ($a = b$) has the form $(2^k, 2^k, 2^{k-1})$ with $k \ge 1$ (Theorem 4.1), Dimitrov poses:

> **Question 1 (Dimitrov, 2026).** Are there any $\psi$-quadratic triples other than those of the form $(2^k, 2^k, 2^{k-1})$, $k \ge 1$?

## 2. Main Theorem

**Theorem.** *Let $a, b, c$ be positive integers (not necessarily ordered). Then*
$$\psi(a)^2 = \psi(b)^2 = a^2 + b^2 + c^2$$
*if and only if there exists an integer $k \ge 1$ such that $(a, b, c) = (2^k, 2^k, 2^{k-1})$. In particular, the answer to Dimitrov's Question 1 is **No**.*

### Proof

**Sufficiency.** For $k \ge 1$, $\psi(2^k) = 3 \cdot 2^{k-1}$, and
$$(2^k)^2 + (2^k)^2 + (2^{k-1})^2 = (4 + 4 + 1) \cdot 2^{2(k-1)} = (3 \cdot 2^{k-1})^2 = \psi(2^k)^2.$$

**Necessity.** Suppose $a, b, c \ge 1$ satisfy $\psi(a)^2 = \psi(b)^2 = a^2 + b^2 + c^2$. Since $\psi(a), \psi(b) > 0$, we have $\psi(a) = \psi(b) =: V > 0$ and $a^2 + b^2 + c^2 = V^2$. Write $V = 2^e u$ with $e \ge 0$ and $u$ odd.

1. **Step 1 (2-adic descent).** We prove by induction on $e$ that $2^e \mid a$, $2^e \mid b$, $2^e \mid c$, and that $2^{e+1} \mid a$ or $2^{e+1} \mid b$:
   - *Base case ($e = 0$):* Here $a^2 + b^2 + c^2 = u^2$ with $u$ odd, so $u^2 \equiv 1 \pmod{8}$. If $a$ and $b$ were both odd, then $a^2 \equiv b^2 \equiv 1 \pmod{8}$ and $c^2 \in \{0, 1, 4\} \pmod{8}$, giving $a^2 + b^2 + c^2 \in \{2, 3, 6\} \pmod{8}$, contradicting $u^2 \equiv 1 \pmod{8}$. Thus at least one of $a, b$ is even.
   - *Inductive step ($e \to e + 1$):* Here $a^2 + b^2 + c^2 = 4(2^e u)^2 \equiv 0 \pmod{4}$. Since squares modulo $4$ are $0$ or $1$, the only way three squares sum to $0 \pmod{4}$ is for all three to be even: $a = 2a'$, $b = 2b'$, $c = 2c'$. Cancelling $4$ gives $(a')^2 + (b')^2 + (c')^2 = (2^e u)^2$, and the induction hypothesis on $(a', b', c')$ multiplies back by $2$ to give the claim.

2. **Step 2 (2-adic rigidity of $\psi$).** By symmetry between $a$ and $b$, assume without loss of generality that $2^{e+1} \mid a$. Write $a = 2^k m$ with $m$ odd; since $2^{e+1} \mid 2^k m$ and $\gcd(2^{e+1}, m) = 1$, we have $k \ge e + 1 \ge 1$. By multiplicativity of $\psi$,
   $$2^e u = \psi(a) = \psi(2^k)\,\psi(m) = 3 \cdot 2^{k-1}\,\psi(m).$$
   Dividing both sides by $2^e$ yields
   $$u = 3 \cdot 2^{k - 1 - e}\,\psi(m).$$
   Since $u$ is odd, we must have $k - 1 - e = 0$ (so $k = e + 1$) and $2 \nmid \psi(m)$. However, if $m > 1$ is odd, then $m$ has an odd prime divisor $p \ge 3$, so $2 \mid (p + 1) \mid \psi(m)$, a contradiction. Therefore $m = 1$, $\psi(m) = 1$, $a = 2^{e+1}$, and $u = 3$.

3. **Step 3 (Solving for $b$ and $c$).** Write $b = 2^e B$ and $c = 2^e C$ with positive integers $B, C \ge 1$. Substituting $a = 2^{e+1} = 2^e \cdot 2$ and $V = 2^e \cdot 3$ into $a^2 + b^2 + c^2 = V^2$ and cancelling $2^{2e}$ gives
   $$4 + B^2 + C^2 = 9 \implies B^2 + C^2 = 5.$$
   The only positive integer solutions are $(B, C) = (2, 1)$ and $(B, C) = (1, 2)$.
   - If $(B, C) = (1, 2)$, then $b = 2^e$, so $3 \cdot 2^e = V = \psi(2^e)$. For $e = 0$ this gives $3 = \psi(1) = 1$, impossible; for $e \ge 1$ this gives $3 \cdot 2^e = 3 \cdot 2^{e-1}$, also impossible.
   - Hence $(B, C) = (2, 1)$, giving $a = b = 2^{e+1}$ and $c = 2^e$. Setting $k = e + 1 \ge 1$ yields $(a, b, c) = (2^k, 2^k, 2^{k-1})$. $\square$

## 3. Lean 4 Formalization

[`lean/Conjectures/DimitrovPsiQuadraticTriples.lean`](../../lean/Conjectures/DimitrovPsiQuadraticTriples.lean) formalizes the full unordered classification (`psi_quadratic_triple_classification`), the ordered equivalence (`isPsiQuadraticTriple_iff`), and the negative answer to Question 1 (`dimitrov_question_1_answer_no`), using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, or `native_decide`.
