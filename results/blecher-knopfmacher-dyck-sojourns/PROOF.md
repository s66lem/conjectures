# Proof of the Blecher–Knopfmacher sojourn conjecture

## Setting

A *Dyck path* of semilength $n$ is a word in $\{u, d\}$ with $n$ letters $u$ and $n$ letters $d$ such that every prefix has at least as many $u$ as $d$. The *level* after a prefix is $\#u - \#d$, and the *height* of a path is its maximal level. A *sojourn* (primitive Dyck path) is a nonempty Dyck path that returns to level $0$ only at its end; equivalently it has the form $uQd$ with $Q$ a Dyck path, and then $\mathrm{height}(uQd) = \mathrm{height}(Q) + 1$.

Cutting a Dyck path after each return to level $0$ writes it uniquely as a concatenation $S_1 S_2 \cdots S_k$ of sojourns, and every concatenation of sojourns is a Dyck path whose sojourns are exactly the given ones. For Dyck paths $P, R$, $\mathrm{height}(PR) = \max(\mathrm{height}(P), \mathrm{height}(R))$.

Let $V(n, r)$ be the set of Dyck paths of semilength $n$ with exactly $r$ sojourns whose first sojourn is strictly higher than every other sojourn, and $W(n, r)$ the set of Dyck paths of semilength $n$ with at least $r + 1$ sojourns whose first sojourn is at least as high as every other sojourn. Refine both by the height of the first sojourn: $V_H(n, r)$ and $W_H(n, r)$.

**Conjecture** (Blecher–Knopfmacher, CDM 20(2) (2025), p. 106). $|V(n, r)| = |W(n, r)|$.

## Theorem

1. For $n \ge 0$, $r \ge 1$ and $h \ge 1$, $|V_{h+1}(n, r)| = |W_h(n, r)|$.
2. For $n, r \ge 1$ with $(n, r) \ne (1, 1)$, $|V(n, r)| = |W(n, r)|$.
3. $|V(1, 1)| = 1$ and $|W(1, 1)| = 0$.

## Proof

**The map $\varphi$.** Let $p \in V_{h+1}(n, r)$ with $h \ge 1$, and write its sojourns as $D, E_1, \dots, E_{r-1}$. Then $D = uQd$ with $Q$ a Dyck path of height $h \ge 1$, and $\mathrm{height}(E_i) \le h$ for all $i$. The sojourns of $Q$ all have height $\le h$, and one of them has height exactly $h$ (otherwise $\mathrm{height}(Q) \le h - 1$). Let $D'$ be the first sojourn of $Q$ of height $h$, and write $Q = A D' B$, where $A$ is the concatenation of the sojourns of $Q$ before $D'$ (each of height $< h$) and $B$ of those after $D'$ (each of height $\le h$). Put
$$\varphi(p) = D' \,(uAd)\, E_1 \cdots E_{r-1}\, B.$$

The semilength is unchanged. The sojourns of $\varphi(p)$ are $D'$, $uAd$, $E_1, \dots, E_{r-1}$ and the sojourns of $B$: at least $r + 1$ of them. The first has height $h$, $\mathrm{height}(uAd) = \mathrm{height}(A) + 1 \le h$, and all other sojourns have height $\le h$. Hence $\varphi(p) \in W_h(n, r)$.

**The map $\psi$.** Let $w \in W_h(n, r)$. It has at least $r + 1$ sojourns, so we can write them as $D', S, E_1, \dots, E_{r-1}$ followed by the remaining sojourns, whose concatenation we call $B$. Here $\mathrm{height}(D') = h$, $S = uAd$ with $A$ a Dyck path, and $\mathrm{height}(S) \le h$ gives $\mathrm{height}(A) \le h - 1$. Put
$$\psi(w) = u\,(A D' B)\,d\; E_1 \cdots E_{r-1}.$$
The path $Q = A D' B$ has height exactly $h$ (all sojourns of $B$ have height $\le h$), so the first sojourn $uQd$ of $\psi(w)$ has height $h + 1 > h \ge \mathrm{height}(E_i)$, and $\psi(w)$ has exactly $r$ sojourns. Hence $\psi(w) \in V_{h+1}(n, r)$.

**Inverse maps.** For $p \in V_{h+1}(n, r)$ as above, the sojourns of $\varphi(p)$ are $D', uAd, E_1, \dots, E_{r-1}$ followed by the sojourns of $B$, so $\psi(\varphi(p)) = u(AD'B)d\,E_1\cdots E_{r-1} = p$. For $w \in W_h(n, r)$ as above, the sojourns of $Q = AD'B$ are the sojourns of $A$, then $D'$, then the sojourns of $B$. The sojourns of $A$ have height $< h$ and $D'$ has height $h$, so $D'$ is the first sojourn of $Q$ of maximal height and the split of $Q$ used by $\varphi$ is $A, D', B$. Hence $\varphi(\psi(w)) = D'(uAd)E_1\cdots E_{r-1}B = w$. This proves part 1.

**Part 2.** Let $p \in V(n, r)$ with first sojourn $D$. If $\mathrm{height}(D) = 1$ then $D = ud$, and every other sojourn would have height $< 1$, which is impossible; so $p = ud$ and $(n, r) = (1, 1)$. Hence for $(n, r) \ne (1, 1)$ every path of $V(n, r)$ lies in some $V_{h+1}(n, r)$ with $h \ge 1$. Every path of $W(n, r)$ lies in $W_h(n, r)$ where $h \ge 1$ is the height of its first sojourn. Summing part 1 over $h \ge 1$ gives $|V(n, r)| = |W(n, r)|$.

**Part 3.** The only Dyck path of semilength $1$ is $ud$, which has one sojourn; it lies in $V(1, 1)$ and not in $W(1, 1)$. $\blacksquare$

## Remarks

- For $r = 1$, $V(n, 1)$ is the set of sojourns of semilength $n$, so $|V(n, 1)| = C_{n-1}$; the theorem gives $|W(n, 1)| = C_{n-1}$ for $n \ge 2$.
- In generating function terms, part 1 says that the coefficient of the height-$(h+1)$ term of the paper's (5.2) equals the height-$h$ term of $\sum_{i \ge r+1}$ of (5.3); the decomposition $D = u(AD'B)d$ is the identity $S_{h+1} = S_h \cdot z^2 A_{h-1} \cdot A_h$, where $S_h$ counts sojourns of height $h$ and $A_h$ Dyck paths of height $\le h$.
