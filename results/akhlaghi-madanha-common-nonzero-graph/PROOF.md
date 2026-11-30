# Akhlaghi–Madanha Conjecture 1 is false

## Statement

Z. Akhlaghi and S. Y. Madanha, *Common non-zero graphs of groups with few edges*, arXiv:2609.39290v3 (26 Oct 2026). For a finite group $G$ let $\mathrm{Irr}(G)$ be its irreducible complex characters and

$$\mathrm{Van}(G) = \{ g \in G : \chi(g) = 0 \text{ for some } \chi \in \mathrm{Irr}(G) \}.$$

The common non-zero graph $\Gamma_{\mathrm{nv}}(G)$ has as vertices the non-linear $\chi \in \mathrm{Irr}(G)$; distinct $\chi_1, \chi_2$ are adjacent if $\chi_1(g)\chi_2(g) \neq 0$ for some $g \in \mathrm{Van}(G)$.

> **Conjecture 1.** Let $G$ be a finite non-abelian group with triangle-free common non-zero graph. Then $\Gamma_{\mathrm{nv}}(G)$ has at most one edge.

We show the conjecture is false. $S_3 \times S_3$ (order 36) gives $\Gamma_{\mathrm{nv}} = 2K_2 \sqcup K_1$ (Section 1). An infinite family $G_k$ of $2$-groups of order $2^{2k+3}$ gives $\Gamma_{\mathrm{nv}} = 3K_2$ (Sections 2–3). Section 4 shows that among direct products of two strongly $H_1'$-groups, $S_3 \times S_3$ is the only counterexample.

## 1. The counterexample $S_3 \times S_3$

$S_3$ has three irreducible characters on the classes $(1, (12), (123))$:

| | $1$ | $(12)$ | $(123)$ |
|---|---|---|---|
| $1$ | $1$ | $1$ | $1$ |
| $\mathrm{sgn}$ | $1$ | $-1$ | $1$ |
| $\rho$ | $2$ | $0$ | $-1$ |

$\mathrm{Irr}(S_3 \times S_3) = \{\alpha \otimes \beta : \alpha, \beta \in \mathrm{Irr}(S_3)\}$, with $(\alpha\otimes\beta)(g,h) = \alpha(g)\beta(h)$. These are nine distinct irreducible characters (each has norm 1, and they are pairwise orthogonal), and $\sum (\alpha\otimes\beta)(1)^2 = (1+1+4)^2 = 36 = |G|$, so the list is complete.

The non-linear characters are $\rho\otimes 1$, $\rho\otimes\mathrm{sgn}$, $1\otimes\rho$, $\mathrm{sgn}\otimes\rho$ and $\rho\otimes\rho$.

- $\rho$ is the only character of $S_3$ with a zero, and it vanishes exactly on transpositions. Hence $\mathrm{Van}(S_3\times S_3) = \{(g,h) : g \text{ or } h \text{ is a transposition}\}$.
- $\rho\otimes\lambda$ ($\lambda$ linear) is non-zero at $(g,h)$ iff $g$ is not a transposition. Symmetrically, $\lambda\otimes\rho$ is non-zero iff $h$ is not a transposition.
- $\rho\otimes\rho$ is non-zero only where neither coordinate is a transposition, that is, off $\mathrm{Van}$. So it is isolated.

Edges:

- $\rho\otimes 1 \sim \rho\otimes\mathrm{sgn}$, witnessed by $(1,(12)) \in \mathrm{Van}$.
- $1\otimes\rho \sim \mathrm{sgn}\otimes\rho$, witnessed by $((12),1)$.
- $\rho\otimes\lambda \not\sim \mu\otimes\rho$: an element where both are non-zero has neither coordinate a transposition, so it is not in $\mathrm{Van}$.

So $\Gamma_{\mathrm{nv}}(S_3\times S_3) = 2K_2 \sqcup K_1$. It is triangle-free with two edges, and $S_3\times S_3$ is non-abelian (and solvable). $\blacksquare$

## 2. Theorem 1 (nilpotency class 2)

**Theorem 1.** Let $G$ be non-abelian with $G' \le Z = Z(G)$. For $\mu \in \mathrm{Irr}(Z)$ put $R_\mu = \{ g \in G : \mu([g,x]) = 1 \text{ for all } x \in G \}$, a subgroup containing $Z$. Then:

1. For $\chi \in \mathrm{Irr}(G \mid \mu)$: $\chi(g) \neq 0 \iff g \in R_\mu$. Moreover $\chi(1)^2 = |G:R_\mu|$ and $|\mathrm{Irr}(G\mid\mu)| = |R_\mu : Z|$.
2. $\mathrm{Van}(G) = G \setminus Z$.
3. Distinct non-linear $\chi \in \mathrm{Irr}(G\mid\mu)$ and $\chi' \in \mathrm{Irr}(G\mid\mu')$ are adjacent iff $R_\mu \cap R_{\mu'} \neq Z$.
4. $\Gamma_{\mathrm{nv}}(G)$ is triangle-free iff (a) $|R_\mu : Z| \le 2$ for every $\mu$ non-trivial on $G'$, and (b) $\mu \mapsto R_\mu$ is injective on $\{\mu : |R_\mu:Z| = 2\}$. In that case $\Gamma_{\mathrm{nv}}(G) = e K_2 \sqcup (\text{isolated vertices})$, with $e = \#\{\mu : |R_\mu:Z| = 2\}$.

*Proof.*

1. Since $G' \le Z$, the map $x \mapsto [g,x]$ is a homomorphism $G \to Z$, so $R_\mu$ is a subgroup. Let $\chi$ lie over $\mu$, so $\chi(gz) = \chi(g)\mu(z)$ for $z \in Z$.
   - If $g \notin R_\mu$, choose $x$ with $c = [g,x]$ and $\mu(c) \ne 1$. Then $\chi(g) = \chi(x^{-1}gx) = \chi(gc) = \mu(c)\chi(g)$, so $\chi(g) = 0$.
   - If $g \in R_\mu$, the image of $g$ in $G/\ker\mu$ is central, since $[g,x] \in \ker\mu$ for all $x$. As $\ker\mu \le \ker\chi$, Schur's lemma gives $|\chi(g)| = \chi(1)$.
   - Hence $1 = \langle\chi,\chi\rangle = |R_\mu|\chi(1)^2/|G|$, so $\chi(1)^2 = |G:R_\mu|$.
   - Frobenius reciprocity gives $\mathrm{Ind}_Z^G\mu = \sum_{\chi\in\mathrm{Irr}(G\mid\mu)} \chi(1)\chi$, so $\sum \chi(1)^2 = |G:Z|$. Therefore $|\mathrm{Irr}(G\mid\mu)| = |R_\mu:Z|$.
2. Central elements are non-zero in every character. If $g \notin Z$, pick $x$ with $c = [g,x] \ne 1$ and $\mu \in \mathrm{Irr}(Z)$ with $\mu(c) \ne 1$. Then $g \notin R_\mu$, and any $\chi$ over $\mu$ vanishes at $g$.
3. By 1 and 2, $\chi,\chi'$ are both non-zero at some $g \in \mathrm{Van}$ iff $(R_\mu\cap R_{\mu'})\setminus Z \ne \emptyset$.
4. Write $N_\mu$ for the set of characters over $\mu$; all are non-linear iff $\mu$ is non-trivial on $G'$.
   - If $|R_\mu:Z| \ge 3$, then $N_\mu$ has at least 3 members, pairwise adjacent by 3: a triangle.
   - If $\mu\ne\mu'$ have $R_\mu = R_{\mu'}$ of index 2, then $N_\mu \cup N_{\mu'}$ is a $K_4$.
   - Otherwise, distinct index-2 radicals meet in $Z$, so there are no edges between different $\mu$. Radicals equal to $Z$ give isolated vertices, and each $\mu$ with $|R_\mu:Z| = 2$ gives one edge. $\blacksquare$

## 3. Theorem 2 (an infinite family)

Let $k \ge 1$, $A = \mathbb{F}_2^{2k+1}$ with coordinates $x_0,\dots,x_{2k}$, and $Z = \mathbb{F}_2^2$. Define alternating forms

$$B_1 = \sum_{i=1}^{k} x_{2i-1}\wedge x_{2i}, \qquad B_2 = \sum_{i=0}^{k-1} x_{2i}\wedge x_{2i+1}, \qquad B_1 + B_2 = \sum_{j=0}^{2k-1} x_j \wedge x_{j+1}.$$

Let $\beta : A \times A \to Z$ be the bilinear map whose components are the strictly upper-triangular parts of $B_1$ and $B_2$, so $\beta(a,b) - \beta(b,a) = B(a,b) := (B_1(a,b), B_2(a,b))$. Put $G_k = A \times Z$ with $(a,z)(a',z') = (a+a', z+z'+\beta(a,a'))$.

**Theorem 2.** $|G_k| = 2^{2k+3}$ and $\Gamma_{\mathrm{nv}}(G_k) = 3K_2$. In particular $G_k$ is a counterexample to Conjecture 1 for every $k$.

*Proof.*

- $\beta$ is bilinear, so $G_k$ is a group (a central extension of $A$ by $Z$). Its commutator is $[(a,z),(a',z')] = (0, B(a,a'))$.
- Radicals:
  - $\mathrm{Rad}\,B_1 = \langle e_0\rangle$, since $B_1$ is a perfect matching on coordinates $1,\dots,2k$.
  - $\mathrm{Rad}\,B_2 = \langle e_{2k}\rangle$, since $B_2$ is a perfect matching on $0,\dots,2k-1$.
  - $\mathrm{Rad}(B_1+B_2) = \langle e_0 + e_2 + \dots + e_{2k}\rangle$. The path adjacency equations mod 2 read $x_1 = 0$, $x_{j-1} + x_{j+1} = 0$ and $x_{2k-1} = 0$. These force every odd coordinate to vanish and all even coordinates to be equal.
- The three radical lines are distinct, so $Z(G_k) = (\mathrm{Rad}\,B_1 \cap \mathrm{Rad}\,B_2)\times Z = Z$. Also $G_k' = \langle B(A,A)\rangle = Z$.
- For the three non-trivial $\mu_f$ ($f \in \mathbb{F}_2^2\setminus 0$ a functional), $\mu_f([g,x]) = (-1)^{(f\cdot B)(a,a')}$. So $R_{\mu_f} = \mathrm{Rad}(f\cdot B)\times Z$, of index 2 over $Z$, and the three are distinct.
- Theorem 1 gives exactly three disjoint edges among the six characters of degree $2^k$. As a check, $2^{2k+1}\cdot 1 + 6\cdot 4^k = 2^{2k+3}$. $\blacksquare$

$k = 1$ gives order 32, with the same graph as SmallGroup(32, $27$–$35$), e.g. $(C_2\times C_2)\wr C_2$. With $Z = \mathbb{F}_2^3$ and $A = \mathbb{F}_2^3$, the seven non-zero forms have distinct radicals, giving $\Gamma_{\mathrm{nv}} = 7K_2$ (order 64).

## 4. Theorem 3 (direct products)

Call $H$ *strongly $H_1'$* if every non-linear $\chi \in \mathrm{Irr}(H)$ has zero set exactly $\mathrm{Van}(H)$. Let $N_H$ be the set of non-linear irreducible characters of $H$.

**Theorem 3.** For non-abelian strongly $H_1'$-groups $H, K$:

$$\Gamma_{\mathrm{nv}}(H\times K) = K_a \sqcup K_b \sqcup \text{isolated vertices}, \qquad a = |N_H|\,|K:K'|,\quad b = |N_K|\,|H:H'|.$$

So $\Gamma_{\mathrm{nv}}(H\times K)$ is triangle-free with at least two edges iff $H \cong K \cong S_3$.

*Proof.*

- $\mathrm{Irr}(H\times K) = \mathrm{Irr}(H)\otimes\mathrm{Irr}(K)$, and $\mathrm{Van}(H\times K) = \mathrm{Van}(H)\times K \cup H\times\mathrm{Van}(K)$.
- For $\chi\in N_H$ and $\lambda$ linear, $\chi\otimes\lambda$ is non-zero exactly on $(H\setminus\mathrm{Van}\,H)\times K$, which meets $\mathrm{Van}$ in $(H\setminus\mathrm{Van}\,H)\times\mathrm{Van}(K)$ (non-empty since $K$ is non-abelian). So these $a$ characters form a clique, and symmetrically the $b$ characters $\lambda\otimes\psi$ do too.
- The two cliques are not joined: both are non-zero only on $(H\setminus\mathrm{Van}\,H)\times(K\setminus\mathrm{Van}\,K)$, which is disjoint from $\mathrm{Van}$. For the same reason $\chi\otimes\psi$ with $\chi \in N_H$, $\psi \in N_K$ is isolated.
- Triangle-free with $\ge 2$ edges forces $a = b = 2$. Strongly $H_1'$-groups are solvable (Akhlaghi–Madanha, Lemma 1.2), so $|H:H'|, |K:K'| \ge 2$. Hence $|N_H| = |N_K| = 1$ and $|H:H'| = |K:K'| = 2$.
- By Seitz's classification, a group with exactly one non-linear irreducible character is extraspecial of order $2^{2n+1}$ (with $|H:H'| \ge 4$) or a Frobenius group $C_p^n\rtimes C_{p^n-1}$ (with $|H:H'| = p^n - 1$). $|H:H'| = 2$ forces $p^n = 3$, i.e. $H \cong S_3$. $\blacksquare$

## 5. Computational evidence

A GAP scan of all non-abelian solvable groups of order $\le 255$ (orders 512, 768, 1024, 1536 lie outside the range) found 60 groups whose $\Gamma_{\mathrm{nv}}$ is triangle-free with at least two edges:

| Order | Groups | Notes |
|---|---|---|
| 32 | 9 | SmallGroup ids 27–35, $3K_2$ |
| 36 | 1 | $S_3\times S_3$ |
| 64 | 10 | ids 73–82, $7K_2$ |
| 72 | 1 | id 40 |
| 108 | 1 | id 40 |
| 128 | 37 | |
| 200 | 1 | |

The minimum order is 32. The scan also reproduces the paper's one-edge examples ($S_4$ and SmallGroup(32,6)).

## Verification scope

- **Lean 4** ([`AkhlaghiMadanhaCommonNonZeroGraph.lean`](../../lean/Conjectures/AkhlaghiMadanhaCommonNonZeroGraph.lean)) proves Section 1 in full:
  - Irreducible characters are traces of irreducible (`Representation.IsIrreducible`) finite-dimensional complex representations.
  - The nine representations of $S_3\times S_3$ are constructed, and each is proved irreducible.
  - Every irreducible character is proved to be one of the nine.
  - The conclusion is `akhlaghi_madanha_conjecture_1_false`.
- **Not formalized in Lean:** Theorems 1–3 and the family $G_k$. They are proved above, and `verify.py` checks them computationally:
  - the form conditions of Theorem 2 for $k \le 40$;
  - certified character tables and $\Gamma_{\mathrm{nv}} = 3K_2$ for $G_1, G_2, G_3$ and $(C_2\times C_2)\wr C_2$.
