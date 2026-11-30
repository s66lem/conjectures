# Proof: periodic points of $s_{213,231}$

## Setting

A permutation $\pi = \pi_1 \cdots \pi_n$ of $\{1, \dots, n\}$ is fed left to right into a stack. Write the stack top to bottom as $a_1 a_2 \cdots a_k$. The machine $s_T$ (Berlow; Cerbai–Claesson–Ferrari) handles each new entry $x$ as follows:
- If the stack $x a_1 \cdots a_k$, read top to bottom, avoids every pattern in $T$, push $x$.
- Otherwise, pop $a_1$ to the output and test again.

An entry arriving at an empty stack is always pushed. At the end the stack is popped to the output.

Here $T = \{213, 231\}$, and $s = s_{213,231}$.

**Theorem.** For every $n \ge 1$, the periodic points of $s$ on $S_n$ are exactly $\mathrm{id}_n = 12\cdots n$ and $\mathrm{rev}_n = n \cdots 21$. For $n \ge 2$, $s$ swaps them.

## 1. The push rule

A stack $x a_1 \cdots a_k$ avoids $213$ and $231$ iff:
- $a_1 \cdots a_k$ avoids both patterns, and
- there are no $a_i < x < a_j$.

The reason is that an occurrence either lies inside $a_1 \cdots a_k$, or it uses $x$ as its first letter, and then $x$ lies strictly between the other two letters.

Each stack that occurs is legal, since every push produces a legal stack and pops preserve legality. So the rule is: push $x$ iff $k \le 1$ or $x \notin (\min S, \max S)$. In particular every entry of a legal stack is the minimum or the maximum of the entries at or below it.

Two consequences:
- $s(\pi)$ is a rearrangement of $\pi$, so $s$ maps $S_n$ to $S_n$.
- The rule depends only on the relative order of the entries, and it is symmetric under reversing that order. So $s$ commutes with the complement $c(x) = n + 1 - x$: $s(c\pi) = c\, s(\pi)$.

## 2. Two stack facts

Fix $\pi = b w$ with $b = \pi_1$.

**(F1)** Pushing onto the one-entry stack $b$ is always legal, so popping stops before $b$, and $b$ is never popped before the end. Hence the stack always has the form $X b$, and $s(\pi)$ ends with $b$.

**(F2)** In a legal stack $X b$:
- the entries of $X$ above $b$ increase going up;
- the entries of $X$ below $b$ decrease going up.

Suppose $x > b$ sits above $y > b$ with $x < y$. Then $b < x < y$ with $b, y$ below $x$, which is illegal. The other case is symmetric.

## 3. The monovariant

For a sequence $u$, let $\mathrm{ext}(u)$ be the number of positions $i$ such that $u_i$ is the minimum or maximum of $u_i \cdots u_{\mathrm{end}}$.

**Lemma A.** $\mathrm{ext}(s(\pi)) \ge \mathrm{ext}(\pi) + [\pi_1 \notin \{1, n\}]$.

*Proof.* Write $\pi = b w$ and $\sigma = s(\pi)$.

**Step 1: $\mathrm{ext}(\pi) \le \mathrm{ext}(w) + [\pi_1 \in \{1, n\}]$.** If $b \notin \{1, n\}$, then $w$ contains both $1$ and $n$, so $b$ is neither the minimum nor the maximum of $\pi$. Then $\mathrm{ext}(\pi) = \mathrm{ext}(w)$. Otherwise $\mathrm{ext}(\pi) \le \mathrm{ext}(w) + 1$.

**Step 2: the extremal positions of $\sigma$.** Every extremal position of $w$ gives an extremal position of $\sigma$ with the same value. Together with the last position of $\sigma$, which holds $b$ by (F1), this gives at least $\mathrm{ext}(w) + 1$ extremal positions in $\sigma$. That proves the lemma.

**Step 3: proof of Step 2's claim.** Let $z$ be an entry of $w$ that is, say, the maximum of its suffix $z q$ in $\pi$. Right after $z$ is pushed, the stack is $z A b$, and it is legal. Consider two cases.
- **$z > b$.** Every $u \in A b$ satisfies $u \le z$, because otherwise $b < z < u$ would be illegal.
  - The remaining input $q$ is $\le z$.
  - So whatever is output after $z$ comes from $A b$ or from $q$, and all of it is $\le z$.
  - This uses only that entries popped after $z$ were in the stack below $z$ or arrived later.
- **$z < b$.** Every $u \in A b$ satisfies $u \ge z$, by the same argument.
  - Every later input $y$ satisfies $y \le z$, so it can be pushed directly onto any stack whose top part consists of entries pushed after $z$ on top of $z A b$.
  - Indeed, inductively the stack is $A' z A b$, and $z$ is a minimum of $z A b$. If the stack is exactly $z A b$, then $y \le z$ is a new minimum and is pushed. Otherwise popping stops at the latest when $z$ is the top.
  - So $z$ stays in the stack until the end, and everything output after it comes from $A b$, all of it $\ge z$.
  - So $z$ is a minimum of its suffix in $\sigma$.

The case where $z$ is the minimum of its suffix is the complement of this one. In each case $z$ is extremal in its suffix of $\sigma$.

This map from extremal positions of $w$ to extremal positions of $\sigma$ is injective, because entries are distinct. It misses the last position, which holds $b \notin w$. $\blacksquare$

## 4. Proof of the Theorem

**Identity and reverse.**
- On $\mathrm{id}_n$, every arriving entry is a new maximum, so it is pushed. Hence $s(\mathrm{id}_n) = \mathrm{rev}_n$.
- On $\mathrm{rev}_n$, every arriving entry is a new minimum, so $s(\mathrm{rev}_n) = \mathrm{id}_n$.

Both are therefore periodic. For $n = 1$ there is only one permutation.

**No other periodic points.** Let $n \ge 2$ and $s^k(\pi) = \pi$ with $k > 0$. Write $\pi^{(i)} = s^i(\pi)$.

1. By Lemma A, $\mathrm{ext}(\pi^{(i)})$ is non-decreasing in $i$ and returns to its starting value after $k$ steps. So it is constant, and the strict case of Lemma A forces $\pi^{(i)}_1 \in \{1, n\}$ for all $i$.
2. By (F1), the last entry of $\pi = s(\pi^{(k-1)})$ is $\pi^{(k-1)}_1 \in \{1, n\}$. The same applies to $\sigma = s(\pi)$.
3. **Case $\pi_1 = 1$.** Entries are distinct, so $\pi = 1 w n$. Also $\sigma$ ends with $1$, so $\sigma_1 = n$.
   - The entry $n$ arrives last. If any pop occurred while reading $1 w n$, the first popped entry would be output before $n$, contradicting $\sigma_1 = n$.
   - So nothing is popped, and the stack after reading all of $\pi$ is $\pi$ reversed.
   - It is legal, with bottom $1$ and all other entries $> 1$. By (F2) these entries increase going up.
   - So $\pi$ is increasing, which means $\pi = \mathrm{id}_n$.
4. **Case $\pi_1 = n$.** Apply case 3 to $c\pi$, using that $c$ commutes with $s$. This gives $c\pi = \mathrm{id}_n$, so $\pi = \mathrm{rev}_n$. $\blacksquare$

## Lean theorem map

The file is [`lean/Conjectures/BerlowZhangStackSorting213231.lean`](../../lean/Conjectures/BerlowZhangStackSorting213231.lean). Its conventions:
- values are $0, \dots, n - 1$;
- `IsPerm n π := π.Perm (List.range n)`;
- `idPerm n = List.range n`, and `revPerm n` is its reverse;
- the complement is `complement n x = n - 1 - x`.

| Statement | Lean |
|---|---|
| §1 push rule (literal patterns ⇔ no $a < x < c$ below) | `legal_cons_iff` |
| §1 literal test ⇔ min/max test; machines equal | `legal_cons_iff_pushOK`, `s213_231_eq_fast` |
| §1 $s$ maps $S_n$ to $S_n$ | `s213_231_perm` |
| §1 complement symmetry | `s213_231_comp` |
| (F1) | `s213_231_getLast` |
| (F2) | `stack_invariant` |
| Lemma A | `ext_monovariant` |
| Step 3 of Lemma A | `extList_sub` (via `run_after_of_input`, `run_after_of_stuck`) |
| $s(\mathrm{id}) = \mathrm{rev}$, $s(\mathrm{rev}) = \mathrm{id}$ | `s213_231_id`, `s213_231_rev` |
| §4 case $\pi_1 = 1$ | `eq_id_of_head_zero` |
| Theorem | `berlow_conjecture_5_1_213_231` |
