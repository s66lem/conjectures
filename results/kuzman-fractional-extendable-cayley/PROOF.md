# Proof: Kuzman–Šparl Question 21

Source: B. Kuzman, P. Šparl, *On the fractional matching extendability of Cayley graphs of Abelian
groups*, Electron. J. Combin. 32(3) (2025) #P3.9, [doi:10.37236/13360](https://doi.org/10.37236/13360),
[arXiv:2409.01729](https://arxiv.org/abs/2409.01729).

> **Question 21.** Does there exist a positive integer $t \ge 2$ and a connected Cayley graph $\Gamma$ of
> an Abelian group of odd order, such that $\Gamma$ is fractional $t$-extendable, but is not
> $t\tfrac12$-extendable? If so, what is the smallest $t$ for which such a graph exists?

**Answer.** Yes, and the smallest $t$ is $t = 2$, the least value the question allows. An example is
$\Gamma_{13} = \mathrm{Circ}(13; \{\pm 2, \pm 3\}) = \mathrm{Cay}(\mathbb{Z}_{13}; \{\pm 2, \pm 3\})$.
More generally $\Gamma_n = \mathrm{Circ}(n; \{\pm2,\pm3\})$ is an example for every odd $n \ge 13$,
$n \ne 15$ (the general case uses the paper's Theorem 19).

## Definitions

All graphs are finite and simple. A *$t$-matching* is a set of $t$ pairwise vertex-disjoint edges. A
*fractional perfect matching* (FPM) of $\Gamma$ is a map $f : E(\Gamma) \to [0,1]$ with
$\sum_{e \ni v} f(e) = 1$ for every vertex $v$.

- $\Gamma$ is *fractional $t$-extendable* if $|V(\Gamma)| \ge 2t+1$, $\Gamma$ has a $t$-matching, and
  every $t$-matching $M$ extends to an FPM $f$ with $f(e) = 1$ for $e \in M$.
- $\Gamma$ is *$t$-extendable* if it is connected, of even order at least $2t+2$, has a $t$-matching,
  and every $t$-matching lies in a perfect matching.
- (Yu) $\Gamma$ is *$t\tfrac12$-extendable* if it has odd order at least $2t+3$ and $\Gamma - v$ is
  $t$-extendable for every vertex $v$.

$\mathrm{Circ}(n; \pm D)$ has vertex set $\mathbb{Z}_n$ and $a \sim b$ iff $a \ne b$ and
$b - a \in D \cup (-D)$. It equals $\mathrm{Cay}(\mathbb{Z}_n; D \cup (-D))$.

## Lemma 1 (FPMs from permutations)

Let $\sigma$ be a permutation of $V(H)$ with $w \sim \sigma(w)$ for every $w$. Then
$f(\{v,u\}) = \tfrac12\bigl([\sigma v = u] + [\sigma u = v]\bigr)$ is an FPM of $H$. If $\sigma$ swaps
$a$ and $b$, then $f(\{a,b\}) = 1$.

*Proof.* $f \ge 0$, and $f(\{v,u\}) \ne 0$ forces $u = \sigma v$ or $v = \sigma u$, so $vu$ is an edge.
At a vertex $v$,
$\sum_u f(\{v,u\}) = \tfrac12\bigl(\#\{u : u = \sigma v\} + \#\{u : \sigma u = v\}\bigr) = \tfrac12(1+1) = 1$.
If $\sigma a = b$ and $\sigma b = a$, both indicators equal $1$. $\square$

This is the easy direction of the paper's Proposition 1, and it avoids linear programming.

## Lemma 2 (extension)

Let $M$ be a matching of $\Gamma$ and $U = V(\Gamma) \setminus V(M)$. If $\Gamma[U]$ has an FPM $g$, then
$f = \mathbf 1_M + g$ (with $g$ extended by $0$ to edges not inside $U$) is an FPM of $\Gamma$ with
$f = 1$ on $M$.

*Proof.* A vertex of $U$ meets no edge of $M$, so its sum is that of $g$, which is $1$. A vertex $v \notin U$
lies on exactly one edge of $M$, since the edges of $M$ are disjoint. $g$ vanishes at $v$, so the sum at
$v$ is $1$. Edges of $M$ have at least one endpoint outside $U$, so $f = 1 + 0$ on $M$. $\square$

This is the direction of the paper's Proposition 4 used below.

## Theorem 1 ($\Gamma_n$ is not $2\tfrac12$-extendable, $n \ge 9$)

Let $n \ge 8$. Delete $v = 0$ and take $M = \{\{-1, 1\}, \{4, 6\}\}$ in $\Gamma_n - 0$. Both pairs differ
by $2$, and the eight residues $0, \pm1, 2, 3, 4, 5, 6$ are distinct because $n \ge 8$, so $M$ is a
2-matching. Suppose $P$ is a perfect matching of $\Gamma_n - 0$ containing $M$. In $\Gamma_n$,
$N(2) = \{4, 5, 0, -1\}$ and $N(3) = \{5, 6, 1, 0\}$. The partner of $2$ in $P$ is not $0$ (deleted),
not $4$ (matched to $6$), and not $-1$ (matched to $1$), so it is $5$. The partner of $3$ is likewise
not $0$, $6$ or $1$, so it is also $5$. This contradicts that $P$ is a matching. So $\Gamma_n - 0$ is
not 2-extendable, and $\Gamma_n$ is not $2\tfrac12$-extendable. $\square$

For odd $n$ this covers every odd $n \ge 9$.

## Theorem 2 ($\Gamma_{13}$ is fractional 2-extendable)

$|V| = 13 \ge 5$, and $\{\{0,2\},\{3,5\}\}$ is a 2-matching. Let $M = \{\{a,b\},\{c,d\}\}$ be any
2-matching. The translation $v \mapsto v - a$ is an automorphism, so $\{0, x\}$ and $\{c', d'\}$ with
$x = b - a \in \{\pm2, \pm3\}$, $c' = c - a$, $d' = d - a$ form a 2-matching through $0$. There are
$4 \cdot 19 = 76$ of these: each of the 4 edges at $0$ is disjoint from 19 of the 26 edges. For each, the
Lean table `certs` lists a permutation $\tau$ of $\mathbb{Z}_{13}$ with $\tau(0) = x$, $\tau(x) = 0$,
$\tau(c') = d'$, $\tau(d') = c'$ and $w \sim \tau(w)$ for all $w$. It was found by bipartite matching
on the remaining 9 vertices, and the kernel checks all 76 entries. Then
$\sigma(v) = \tau(v - a) + a$ moves every vertex along an edge and swaps $a \leftrightarrow b$ and
$c \leftrightarrow d$. By Lemma 1 it gives an FPM with value $1$ on $M$. $\square$

## Theorem 3 (connectivity, Cayley structure, answer)

$\Gamma_n$ is connected for odd $n \ge 3$: $2$ is invertible modulo $n$, so the steps $+2$ reach
$m = 2 \cdot \tfrac{n+1}{2} m$ for every $m$. $\Gamma_n = \mathrm{Cay}(\mathbb{Z}_n; \{\pm2,\pm3\})$ is a
Cayley graph of an Abelian group of odd order. By Theorems 1 and 2, $\Gamma_{13}$ is fractional
2-extendable and not $2\tfrac12$-extendable. Question 21 requires $t \ge 2$, so $t = 2$ is the
smallest possible value. $\square$

## Theorem 4 (the family, using the paper's Theorem 19)

For odd $n \ge 7$, $\Gamma_n$ is fractional 2-extendable iff $n \ge 13$ and $n \ne 15$.

Theorem 19 of the source says that a connected Cayley graph of an Abelian group of order at least $5$
is fractional 2-extendable iff it is not isomorphic to one of the graphs (i)–(x) listed there. For odd
$n$, the graphs (i) and (ix) have valency 2 and 6, and (ii), (iii), (vi) need even order. For the rest:

- **(iv) $\mathrm{Circ}(n; \{\pm1,\pm2\})$** contains the triangle $0,1,2$. $\Gamma_n$ is triangle-free
  for $n \ge 10$: a sum of three elements of $\{\pm2,\pm3\}$ is a nonzero integer of absolute value at
  most $9$.
- **(v) $\mathrm{Circ}(n; \{\pm1,\pm3\})$, $n$ odd.** Let $n \ge 13$. A zero sum of four elements of
  $\{\pm2,\pm3\}$ has absolute value at most $12 < n$, so it is zero over $\mathbb{Z}$. The only such
  sums are $\{2,-2,3,-3\}$ and $\{a,a,-a,-a\}$, the latter giving no 4-cycle. So the 4-cycles of
  $\Gamma_n$ are exactly the $n$ squares $x, x+2, x+5, x+3$. $\mathrm{Circ}(n;\{\pm1,\pm3\})$ has the
  corresponding $n$ squares and also the 4-cycle $0,1,2,3$, so it has more than $n$ 4-cycles.
- **(vii), (viii), (x), which need $n = 3m$ with $m$ odd.** $\Gamma_n$ has the 5-cycle $0,2,4,6,3$. For
  $m \ge 7$ none of $\mathrm{Circ}(3m; \{\pm1, \pm(m \mp 1)\})$ or
  $\mathrm{Cay}(\mathbb{Z}_m \times \mathbb{Z}_3; \{\pm(1,0), \pm(1,1)\})$ has a 5-cycle.
  - A 5-cycle needs $a \cdot 1 + b \cdot g \equiv 0$ with $|a| + |b| \le 5$ and $a + b$ odd, where $g$
    is the second generator.
  - For $g = m \mp 1$ and $|b| \le 5$, the value $b g + a$ lies strictly between consecutive multiples
    of $3m$ once $m \ge 7$.
  - For $\mathbb{Z}_m \times \mathbb{Z}_3$ the condition needs $b \in \{0, \pm3\}$ and $m \mid a+b$ with
    $0 < |a+b| \le 5 < m$, or $a = b = 0$ (even).

So for odd $n \ge 13$, $n \ne 15$, $\Gamma_n$ is fractional 2-extendable. Conversely:
- $\Gamma_7 \cong$ (iv) via $x \mapsto 4x$.
- $\Gamma_9 \cong$ (v) via $x \mapsto 5x$.
- $\Gamma_{11} \cong$ (v) via $x \mapsto 4x$.
- $\Gamma_{15} \cong \mathrm{Circ}(15;\{\pm1,\pm6\})$, which is (viii) with $m = 5$, via
  $x \mapsto 2x$.

`verify.py` checks directly that these four graphs are not fractional 2-extendable. It also checks
fractional 2-extendability of $\Gamma_n$ without Theorem 19, for all odd $13 \le n \le 61$, $n \ne 15$,
using bipartite double covers (the paper's Proposition 1). $\square$

With Theorem 1, every odd $n \ge 13$, $n \ne 15$, gives an example for Question 21. No connected Cayley
graph of an Abelian group of order $7$, $9$ or $11$ is an example; `verify.py` checks all 63 of them.
So $13$ is the least order of an example.

## Scope

- Question 21 is resolved: an example exists, and the minimal $t$ is $2$.
- The companion Question 20 (even order, fractional $t$-extendable but not $t$-extendable) remains
  open. The paper excludes $t \le 2$. A search over orders at most 14 and valency at most 7 found no
  example for $t = 3$.

## Lean theorem map

File: [`lean/Conjectures/KuzmanFractionalExtendableCayley.lean`](../../lean/Conjectures/KuzmanFractionalExtendableCayley.lean).

| Statement | Lean |
|---|---|
| $\mathrm{Circ}(n;\pm D) = \mathrm{Cay}(\mathbb{Z}_n; D \cup -D)$ | `circ_isCayley` |
| Lemma 1 | `isFPM_permWeight`, `hasFPM_of_adj_perm`, `permWeight_swap` |
| Lemma 2 | `extendWeight_spec`, `extend_of_hasFPM_induce`, `isFracTExtendable_of_induce` |
| Theorem 1 | `circ23_not_twoHalfExtendable` (all $n \ge 8$) |
| Theorem 2 | `circ13_fracTwoExtendable` (`certs`, `cert_ok`, `certs_adj`, `certs_inj`) |
| Theorem 3 | `circ23_connected`, `kuzman_sparl_question_21` |
| Theorem 4, triangle-freeness | `circ23_triangleFree` ($n \ge 10$) |

The 4-cycle and 5-cycle invariants and the application of Theorem 19 are proved above but not
formalized.
