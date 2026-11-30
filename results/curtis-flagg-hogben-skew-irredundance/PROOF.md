# Skew irredundance parameters of forests

Let $G=(V,E)$ be a finite simple graph with adjacency matrix $A$ over $\mathbb{Q}$, and write $N(v)$ for the neighbourhood of $v$. The following definitions are those of Curtis, Flagg and Hogben (Sections 1.3 and 3.2).

- **Skew colour change rule.** Vertices are blue or white. A vertex $z$ of either colour whose only white neighbour is $w$ turns $w$ blue. Starting from a blue set $Y$, the rule is applied until no further change is possible. The final blue set $\mathrm{cl}(Y)$ does not depend on the order of the forces. $Y$ is a **skew forcing set** if $\mathrm{cl}(Y)=V$.
- **Skew fort.** A nonempty set $F\subseteq V$ such that $|N(v)\cap F|\neq 1$ for every $v\in V$.
- **Z-Ir-set.** A set $S$ such that every $u\in S$ has a skew fort $F$ with $F\cap S=\{u\}$.
- $Z_-(G)$ is the minimum size of a skew forcing set, and $\bar Z_-(G)$ is the maximum size of an inclusion-minimal skew forcing set. $Z_-\mathrm{IR}(G)$ and $z_-\mathrm{ir}(G)$ are the maximum and minimum sizes of an inclusion-maximal Z-Ir-set.

Question 3.47 asks whether $z_-\mathrm{ir}(T)=Z_-(T)=\bar Z_-(T)=Z_-\mathrm{IR}(T)$ for every forest $T$.

**Theorem.** If $T$ is a finite forest, then every inclusion-maximal Z-Ir-set and every inclusion-minimal skew forcing set of $T$ has exactly $\dim\ker A$ elements. Hence
$$z_-\mathrm{ir}(T)=Z_-(T)=\bar Z_-(T)=Z_-\mathrm{IR}(T)=\dim\ker A.$$

Let $K=\ker A$. A set $C$ is **closed** if $w\in C$ whenever some $z$ adjacent to $w$ has $N(z)\setminus\{w\}\subseteq C$. Then $\mathrm{cl}(Y)$ is the least closed set containing $Y$. For $Y\subseteq V$ define
$$\mathrm{Lin}(Y)=\{w\in V:\ x_w=0\text{ for every }x\in K\text{ with }x|_Y=0\}.$$

## Lemma 1 (forts and the closure; any graph)

(a) If $F$ is a skew fort disjoint from $Y$, then $F\cap\mathrm{cl}(Y)=\emptyset$.
(b) If $w\notin\mathrm{cl}(Y)$, then every vertex adjacent to $w$ has a second neighbour outside $\mathrm{cl}(Y)$. In particular $V\setminus\mathrm{cl}(Y)$ is a skew fort whenever it is nonempty.
(c) $S$ is a Z-Ir-set if and only if $u\notin\mathrm{cl}(S\setminus\{u\})$ for every $u\in S$.

*Proof.* (a) The set $V\setminus F$ contains $Y$ and is closed: if $z$ is adjacent to $w\in F$ and $N(z)\setminus\{w\}$ misses $F$, then $|N(z)\cap F|=1$. (b) Otherwise $N(z)\setminus\{w\}\subseteq\mathrm{cl}(Y)$ for some $z$ adjacent to $w$, and closedness gives $w\in\mathrm{cl}(Y)$. (c) If $F\cap S=\{u\}$ for a skew fort $F$, then (a) applied with $Y=S\setminus\{u\}$ gives $u\notin\mathrm{cl}(S\setminus\{u\})$. Conversely, if $u\notin\mathrm{cl}(S\setminus\{u\})$, then by (b) $F=V\setminus\mathrm{cl}(S\setminus\{u\})$ is a skew fort, and $F\cap S=\{u\}$. ∎

## Lemma 2 ($\mathrm{cl}(Y)\subseteq\mathrm{Lin}(Y)$; any graph)

$\mathrm{Lin}(Y)$ contains $Y$ and is closed. Let $z$ be adjacent to $w$ with $N(z)\setminus\{w\}\subseteq\mathrm{Lin}(Y)$, and let $x\in K$ vanish on $Y$. Then $0=(Ax)_z=\sum_{y\in N(z)}x_y=x_w$. ∎

## Lemma 3 (forests)

**(i)** If $G$ is acyclic, $U\subseteq V$ and $w\in V$, then the following cannot hold simultaneously: $U\neq\emptyset$, every $v\in U\setminus\{w\}$ has two neighbours in $U$, and $w$ has a neighbour in $U$ if $w\in U$.

*Proof.* We build paths in $G[U]$ of every length, contradicting finiteness. Every such path ends at a vertex $b\neq w$ and contains $w$ when $w\in U$. Start with the edge $wc$ if $w\in U$, and with a single vertex of $U$ otherwise. Given such a path ending at $b$, the vertex $b$ has two neighbours in $U$. Choose one, $c$, different from the penultimate vertex. If $c$ lay on the path, the path segment from $c$ to $b$ together with the edge $bc$ would form a cycle. Hence $c$ is new and extends the path. Also $c\neq w$, since $w$ is on the path or $w\notin U$. ∎

Applied with any $w\in U$, (i) shows that no nonempty $U$ in an acyclic graph has every vertex with two neighbours in $U$.

**(ii)** Let $G$ be acyclic. Let $W\subseteq U\subseteq V$ with $W$ independent. Suppose that every $v\in U$ adjacent to some $a\in W$ has a second neighbour in $W$. Then for every $w\in W$ there is $x\in\mathbb{Q}^V$ supported in $W$ with $x_w\neq 0$ and $\sum_{u\in N(v)}x_u=0$ for all $v\in U$.

*Proof.* Induction on $|U|$. A vector supported in $W$ has zero neighbourhood sum at every vertex without neighbours in $W$. In particular this holds at every vertex of $W$.

1. If $w$ has no neighbour in $U$, take $x=e_w$.
2. If some $u\in U\setminus W$ has no neighbour in $W$, apply induction to $(U\setminus\{u\},W)$. The sum at $u$ vanishes.
3. If some $w'\in W\setminus\{w\}$ has no neighbour in $U$, apply induction to $(U\setminus\{w'\},W\setminus\{w'\})$. No vertex of $U$ loses a neighbour in $W$.
4. Suppose some $w'\in W\setminus\{w\}$ has exactly one neighbour $z$ in $U$. Then $z\notin W$ by independence. Apply induction to $(U\setminus\{w',z\},W\setminus\{w'\})$, which is valid since only $z$ in $U$ is adjacent to $w'$. This gives $x'$. Put $x=x'+t\,e_{w'}$ with $t=-\sum_{u\in N(z)}x'_u$. The sum at $z$ becomes $0$. The sums at the other vertices of $U$ are unchanged. The coordinate $x_w=x'_w$ is still nonzero.
5. Otherwise every $v\in U\setminus W$ has a neighbour in $W$, hence two. Every $v\in W\setminus\{w\}$ has two neighbours in $U$, and $w$ has a neighbour in $U$. This contradicts (i). ∎

**(iii)** On a forest, $\mathrm{Lin}(Y)\subseteq\mathrm{cl}(Y)$.

*Proof.* Let $w\notin\mathrm{cl}(Y)$ and $W=V\setminus\mathrm{cl}(Y)$. By Lemma 1(b), a vertex of $W$ with a neighbour in $W$ has two. The consequence of (i) shows that $W$ is independent. Apply (ii) with $U=V$. Lemma 1(b) supplies the hypothesis. The resulting $x$ lies in $K$, vanishes on $\mathrm{cl}(Y)\supseteq Y$, and satisfies $x_w\neq 0$. Hence $w\notin\mathrm{Lin}(Y)$. ∎

So $\mathrm{cl}=\mathrm{Lin}$ on forests. The triangle shows that acyclicity is needed: $V$ is a skew fort, so $\mathrm{cl}(\emptyset)=\emptyset$, while $K=0$ gives $\mathrm{Lin}(\emptyset)=V$.

## Proof of the theorem

By Lemma 1(c) and $\mathrm{cl}=\mathrm{Lin}$, on a forest:

- $S$ is a Z-Ir-set if and only if for each $u\in S$ there is $x^u\in K$ vanishing on $S\setminus\{u\}$ with $x^u_u\neq 0$. These vectors are linearly independent, so $|S|\le\dim K$.
- $S$ is skew forcing if and only if the only $x\in K$ vanishing on $S$ is $x=0$. Then restriction $K\to\mathbb{Q}^S$ is injective, so $\dim K\le|S|$.

*Maximal Z-Ir-sets.* Let $S$ be inclusion-maximal and suppose $x\in K$ vanishes on $S$ with $x_w\neq 0$. Then $w\notin S$. We claim $S\cup\{w\}$ is a Z-Ir-set. For $w$ use $x$. For $u\in S$ use $x^u-(x^u_w/x_w)\,x$, which vanishes on $(S\setminus\{u\})\cup\{w\}$ and equals $x^u_u\neq 0$ at $u$. This contradicts maximality. Hence $S$ is also skew forcing, and $|S|=\dim K$.

*Minimal skew forcing sets.* Let $S$ be inclusion-minimal and $u\in S$. Since $S\setminus\{u\}$ is not forcing, some nonzero $x\in K$ vanishes on $S\setminus\{u\}$. If $x_u=0$, then $x$ vanishes on $S$, so $x=0$. Hence $x_u\neq 0$. So $S$ is a Z-Ir-set, and $|S|=\dim K$.

Every skew forcing set has at least $\dim K$ elements. A forcing set of minimum size is inclusion-minimal, so $Z_-(T)=\dim K$. Every inclusion-minimal forcing set and every inclusion-maximal Z-Ir-set has size $\dim K$, so $\bar Z_-(T)=Z_-\mathrm{IR}(T)=z_-\mathrm{ir}(T)=\dim K$. Both families are nonempty: $V$ is forcing, and $\emptyset$ is a Z-Ir-set. ∎

For forests, $\dim\ker A=n-2\nu(T)$, where $\nu$ is the matching number (Cvetković and Gutman, 1972). This identity is not needed above.
