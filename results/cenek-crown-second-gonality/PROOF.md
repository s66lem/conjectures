# Second gonality of crown graphs: proof

## Setting

The crown graph $\mathrm{Cr}_{2n}$ has vertices $u_1, \dots, u_n$ and $w_1, \dots, w_n$, with $u_i \sim w_j$ iff $i \ne j$. It is $(n-1)$-regular. Write $U = \{u_i\}$ and $W = \{w_j\}$.

We use Baker–Norine chip-firing.

- A divisor is a function $D : V \to \mathbb{Z}$. It is effective if $D \ge 0$.
- $D \sim D'$ if $D' = D - Lf$ for some $f : V \to \mathbb{Z}$, where $(Lf)(v) = \sum_{u \sim v} (f(v) - f(u))$.
- $\mathrm{rank}(D) \ge r$ if $D - E$ is equivalent to an effective divisor for every effective $E$ of degree $r$.
- $\mathrm{gon}_r(G)$ is the least degree of an effective divisor of rank $\ge r$.

The 2-independence number $\alpha_2$ is the largest size of a vertex set with pairwise distance $> 2$.

Cenek et al. (*Australas. J. Combin.* 96(3) (2026), 395–411, p. 403) conjecture that $\mathrm{gon}_2(\mathrm{Cr}_{2n}) = |V| - \alpha_2(\mathrm{Cr}_{2n})$.

**Theorem.**
1. $\alpha_2(\mathrm{Cr}_{2n}) = 2$ for $n \ge 3$.
2. $\mathrm{gon}_2(\mathrm{Cr}_{2n}) = 2n - 2$ for $n \ge 4$.
3. $\mathrm{gon}_2(\mathrm{Cr}_6) = 3 < 4$.

So the conjecture holds for every $n \ge 4$ and fails for $n = 3$. For $n \le 2$ the graph is disconnected, and the paper's bound (Theorem 1.2) does not apply.

## 1. $\alpha_2 = 2$

The pair $u_1, w_1$ is at distance 3: they are not adjacent, and their neighbourhoods lie on opposite sides.

Two distinct vertices on the same side, say $u_i, u_j$, have a common neighbour $w_k$ with $k \notin \{i, j\}$, since $n \ge 3$. So a 2-independent set has at most one vertex per side.

## 2. Upper bound: $\mathrm{rank}((n-1)u_1 + (n-1)w_1) \ge 2$

Let $A = (n-1)u_1 + (n-1)w_1$, and write $\delta_v$ for one chip at $v$. Firing the vectors below from $A$ gives:

| firing vector $f$ | $A - Lf$ |
|---|---|
| $\delta_{u_1} + \delta_{w_1}$ | $B = \sum_{k \ge 2} (u_k + w_k)$ |
| $\delta_{w_1}$ | $C = (n-1)u_1 + \sum_{k \ge 2} u_k$ |
| $\delta_{u_1} - \delta_{u_k}$ ($k \ge 2$) | $F_k = (n-1)u_k + (n-2)w_1 + w_k$ |

The mirror images $C'$ and $F'_k$ are obtained by swapping $U$ and $W$. They use $L\delta_a = (n-1)\delta_a - \sum_{b \sim a} \delta_b$.

Every two-chip debt $E = x + y$ is dominated by one of these divisors:
- $E \le A$ if $x, y \in \{u_1, w_1\}$;
- $E \le C$ (or $C'$) if $x = u_1$ and $y = u_k$ (or the mirror case);
- $E \le F'_k$ if $x = u_1$ and $y = w_k$ (or the mirror case), using $n - 2 \ge 1$;
- $E \le B$ if $x \ne y$ both have index $\ge 2$;
- $E \le F_k$ (or $F'_k$) if $E = 2u_k$ (or $2w_k$).

So $\mathrm{gon}_2(\mathrm{Cr}_{2n}) \le 2n - 2$ for $n \ge 3$.

## 3. Certificate lemma (multi-source Dhar)

**Lemma.** Suppose $F \sim F' \ge 0$ with $F' = F - Lf$. Let $M = \arg\max f$. Then $M$ is nonempty and $\mathrm{outdeg}_M(v) \le F(v)$ for every $v \in M$, where $\mathrm{outdeg}_M(v)$ is the number of neighbours of $v$ outside $M$.

*Proof.* For $v \in M$, every term $f(v) - f(u)$ is $\ge 0$, and it is $\ge 1$ when $u \notin M$. So $(Lf)(v) \ge \mathrm{outdeg}_M(v)$, and $F(v) = F'(v) + (Lf)(v) \ge \mathrm{outdeg}_M(v)$. $\square$

Call a nonempty set $S$ with $\mathrm{outdeg}_S \le F$ on $S$ *legal*. If no legal set exists, then $F$ is not equivalent to any effective divisor.

Legal subsets of $W$ survive the pruning step $W \mapsto \{v \in W : \mathrm{outdeg}_W(v) \le F(v)\}$, because $\mathrm{outdeg}_W \le \mathrm{outdeg}_S$ when $S \subseteq W$. So if iterated pruning from $V$ reaches $\emptyset$, no legal set exists.

## 4. Lower bound for $n \ge 5$

Rank is monotone in $D$, so it suffices to show that $\mathrm{rank}(D) \le 1$ for every effective $D$ with $\deg D = 2n - 3$.

**Normalization ($n \ge 4$).** Among the effective divisors equivalent to $D$, take one, again called $D$, that minimizes $\Phi(D) = \sum_v D(v)^2$. Firing a set $S$ changes $D$ by $h = -L\mathbf{1}_S$.

Suppose that $h = -c$ on $S$ and $h \in \{0, 1\}$ off $S$. Since $\sum_v h(v) = 0$,
$$\Phi(D + h) \le \Phi(D) - 2(c+1)\sum_{S} D + |S|(c^2 + c) + 2\deg D.$$

There are two moves.
- A vertex with $D(v) \ge n - 1$: here $c = n - 1$, and $\Phi$ changes by at most $-(n-2)(n-3) < 0$.
- An edge $\{u_i, w_j\}$ with both values $\ge n - 2$: here $c = n - 2$, and $\Phi$ changes by at most $-2n^2 + 10n - 10 < 0$.

Both moves keep $D$ effective. By minimality, neither applies. Hence $D \le n - 2$ everywhere, and no edge has both ends $\ge n - 2$.

**Debt.** There are $2n$ vertices and only $2n - 3$ chips, so $D$ has at least 3 zeros. Two of them, $x$ and $y$, lie on the same side, say $U$. Put $E = x + y$ and suppose $S$ is legal for $D - E$. Then $x, y \notin S$.

Let $a = |S \cap U|$ and $b = |S \cap W|$, and let $m$ be the number of matched pairs $\{u_i, w_i\} \subseteq S$. A vertex $u_i \in S$ has
$$\mathrm{outdeg}_S(u_i) = n - 1 - b + [w_i \in S],$$
and the formula for $w_j$ is symmetric. We also have:
- $a \ge 1$ and $b \ge 1$: otherwise some vertex of $S$ has $\mathrm{outdeg}_S = n - 1 > D$;
- $a \le n - 2$, because $x, y \notin S$;
- $\max(0, a + b - n) \le m \le \min(a, b)$.

Summing the legality condition over $S$ gives
$$a(n-1-b) + b(n-1-a) + 2m \le \sum_S D \le 2n - 3.$$

For $n \ge 5$ this forces $a = b = 1$ and $m = 0$. The integer case analysis uses $(x-2)(x-3) \ge 0$ for $x \in \mathbb{Z}$; see `crown_arith` in the Lean file.

So $S = \{u_i, w_j\}$ with $i \ne j$. Both vertices have $\mathrm{outdeg}_S = n - 2$, so $D(u_i), D(w_j) \ge n - 2$ on an edge, which normalization excludes. Hence no legal set exists, and $\mathrm{rank}(D) \le 1$.

## 5. The cube $n = 4$

$\mathrm{Cr}_8$ is the cube $Q_3$. After normalization, $D$ takes values in $\{0, 1, 2\}$ and has no edge with both ends equal to 2.

Permuting the index set is an automorphism, and rank is invariant under automorphisms. So we may sort the columns $(D(u_i), D(w_i))$ by the code $3D(u_i) + D(w_i)$.

- There are 34 sorted normalized divisors of degree 5. They lie in 17 orbits of $\mathrm{Aut}(\mathrm{Cr}_8)$ on the 432 normalized divisors.
- For each of the 34, pruning reaches $\emptyset$ for the debt $u_1 + u_3$ or the debt $u_1 + w_3$.

In Lean this finite check is the single kernel computation `cube_table`.

## 6. The exception $n = 3$

$\mathrm{Cr}_6$ is the 6-cycle.

- $D = u_1 + u_2 + u_3$ has rank $\ge 2$. There are 36 explicit firing vectors, one for each debt $x + y$.
- No divisor of degree $\le 2$ has rank 2. Degrees below 2 are impossible. If $\deg D = 2$ and $\mathrm{rank}(D) \ge 2$, then $D \sim 2u_1$ and $D \sim u_1 + w_2$, so $w_2 - u_1 \sim 0$. Pruning rules this out.

Hence $\mathrm{gon}_2(\mathrm{Cr}_6) = 3$.
