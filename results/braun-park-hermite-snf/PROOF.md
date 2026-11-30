# Proof of Braun–Park Conjecture 4.11

## Statement

Let $n \ge 1$, let $G$ be an increasing directed acyclic graph (DAG) on $[n] = \{1, \dots, n\}$ (meaning every directed edge $(i, j) \in E(G)$ satisfies $i < j$), and let $p$ be a prime. Following Braun and Park (*Electronic Journal of Linear Algebra* **42** (2026), 654–667), define the graphical Hermite simplex matrix
$$
A_{p,G} := p I_n + \sum_{(i, j) \in E(G)} E_{i, j} \in \mathbb{Z}^{n \times n},
$$
and let $B := \sum_{(i, j) \in E(G)} E_{i, j} \in \mathbb{F}_p^{n \times n}$ be the directed adjacency matrix of $G$ over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$, with rank $r := \mathrm{rank}_{\mathbb{F}_p}(B)$. Let $1 \le \alpha_1 \mid \alpha_2 \mid \cdots \mid \alpha_n$ be the elementary divisors (Smith normal form diagonal entries) of $A_{p,G}$.

**Theorem (Braun–Park Conjecture 4.11).** For every increasing DAG $G$ on $[n]$ ($n \ge 1$) and every prime $p$:
1. $0 \le r \le n - 1$;
2. $\alpha_i = 1$ for every $1 \le i \le r$ (in particular, $\alpha_r = 1$ whenever $r \ge 1$, i.e., $E(G) \ne \emptyset$);
3. $p \mid \alpha_i$ and hence $\alpha_i \ge p > 1$ for every $r + 1 \le i \le n$ (in particular, $\alpha_{r+1} > 1$).

More generally, the same characterization holds for $A_{p^e, G}$ for every integer $e \ge 1$ and every DAG $G$, and for arbitrary $m \ge 1$ and any prime $p \mid m$, the number of elementary divisors of $A_{m, G}$ not divisible by $p$ equals $\mathrm{rank}_{\mathbb{F}_p}(B)$.

## Proof

Let $S, T \in \mathrm{GL}_n(\mathbb{Z})$ be unimodular integer matrices (so $\det S, \det T \in \{\pm 1\}$) giving the Smith normal form
$$
S A_{p,G} T = \mathrm{diag}(\alpha_1, \alpha_2, \dots, \alpha_n),
$$
with positive integers $\alpha_1 \mid \alpha_2 \mid \cdots \mid \alpha_n$.

**Step 1: Every elementary divisor is a power of $p$.**
Because $G$ is an increasing DAG, $A_{p,G}$ is upper triangular with all diagonal entries equal to $p$, so $\det(A_{p,G}) = p^n$. Since $\det S, \det T \in \{\pm 1\}$,
$$
\prod_{i=1}^n \alpha_i = |\det(S A_{p,G} T)| = |\det A_{p,G}| = p^n.
$$
Because $p$ is prime and every $\alpha_i \ge 1$ divides $p^n$, each $\alpha_i$ is a power of $p$. In particular, for each $i \in \{1, \dots, n\}$:
$$
\alpha_i = 1 \iff p \nmid \alpha_i, \qquad \alpha_i > 1 \iff p \mid \alpha_i.
$$

**Step 2: Reduction modulo $p$.**
Let $\pi : \mathbb{Z} \to \mathbb{F}_p$ be the canonical projection, applied entrywise to matrices. Since $\pi(p) = 0$, we have $\pi(A_{p,G}) = B$, and hence
$$
\pi(S)\, B\, \pi(T) = \mathrm{diag}\bigl(\pi(\alpha_1), \dots, \pi(\alpha_n)\bigr)
$$
over the field $\mathbb{F}_p$. Because $\det(\pi(S)) = \pi(\det S) = \pm 1 \ne 0$ and $\det(\pi(T)) = \pi(\det T) = \pm 1 \ne 0$ in $\mathbb{F}_p$, both $\pi(S)$ and $\pi(T)$ are invertible in $M_n(\mathbb{F}_p)$.

Multiplying a matrix over a field on the left or right by an invertible matrix preserves its rank. Therefore,
$$
r = \mathrm{rank}_{\mathbb{F}_p}(B)
  = \mathrm{rank}_{\mathbb{F}_p}\!\bigl(\mathrm{diag}(\pi(\alpha_1), \dots, \pi(\alpha_n))\bigr)
  = \#\bigl\{i \in [n] : \pi(\alpha_i) \ne 0\bigr\}
  = \#\bigl\{i \in [n] : p \nmid \alpha_i\bigr\}.
$$
By Step 1, this count is precisely $\#\{i \in [n] : \alpha_i = 1\}$.

**Step 3: Monotonicity and upper bound on $r$.**
Since $\alpha_1 \mid \alpha_2 \mid \cdots \mid \alpha_n$ and $\alpha_i \ge 1$, whenever $\alpha_j = 1$ we have $\alpha_i \mid 1$, hence $\alpha_i = 1$, for all $i \le j$. Thus the indices with $\alpha_i = 1$ form a prefix $\{1, \dots, k\}$ of $[n]$. By Step 2, $k = r$. Hence $\alpha_i = 1$ for all $1 \le i \le r$, and $p \mid \alpha_i$ (so $\alpha_i \ge p > 1$) for all $r + 1 \le i \le n$.

Finally, because $G$ is an increasing DAG, the $n$-th row (and first column) of $B$ is identically zero, so $\mathrm{rank}_{\mathbb{F}_p}(B) \le n - 1$. Thus $r + 1 \le n$, so $\alpha_{r+1}$ always exists and satisfies $\alpha_{r+1} > 1$. When $r \ge 1$ (equivalently $E(G) \ne \emptyset$), $\alpha_r$ exists and satisfies $\alpha_r = 1$. (When $E(G) = \emptyset$, $r = 0$, $A_{p,G} = p I_n$, and all $n$ elementary divisors equal $p > 1$, so $\alpha_1 = \alpha_{r+1} > 1$ while there are $r = 0$ unit elementary divisors.)

**Generalizations.**
- For any constant diagonal $m \ge 1$ and any prime $p \mid m$, Step 2 applies identically to any DAG $G$ (since relabeling by a topological ordering preserves the SNF and conjugates $B$ by a permutation matrix, preserving $\mathrm{rank}_{\mathbb{F}_p}(B)$), showing $\#\{i : p \nmid \alpha_i\} = \mathrm{rank}_{\mathbb{F}_p}(B)$.
- When $m = p^e$ ($e \ge 1$), $\det(A_{p^e, G}) = p^{en}$, so Step 1 again gives $\alpha_i = 1 \iff p \nmid \alpha_i$, yielding $\#\{i : \alpha_i = 1\} = \mathrm{rank}_{\mathbb{F}_p}(B)$.

**Remark on higher exponents.**
Braun and Park note prior to Conjecture 4.11 that $r$ seems to influence how powers of $p$ are distributed across the nonunit elementary divisors. While $r$ fixes the exact number $n - r$ of nonunit elementary divisors (whose exponents sum to $n$), it does not determine the remaining exponent partition: for $n = 4$ and any prime $p$, the increasing DAGs $G_1 = \{(1, 2), (2, 3)\}$ and $G_2 = \{(1, 2), (3, 4)\}$ both have $\mathrm{rank}_{\mathbb{F}_p}(B) = 2$, yet $A_{p, G_1}$ has SNF $\mathrm{diag}(1, 1, p, p^3)$ while $A_{p, G_2}$ has SNF $\mathrm{diag}(1, 1, p^2, p^2)$.

## Reference

- B. Braun and A. Park, *Smith normal forms of graphical Hermite simplices*, Electronic Journal of Linear Algebra **42** (2026), 654–667. [DOI](https://doi.org/10.13001/ela.2026.10075) · [arXiv:2511.03822v2](https://arxiv.org/abs/2511.03822v2)
