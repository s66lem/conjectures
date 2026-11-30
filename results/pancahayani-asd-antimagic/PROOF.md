# A super total labeling for every edge partition

Let $G=(V,E)$ be a finite simple graph with $p$ vertices and $q$ edges. For $A\subseteq E$, write $V(A)$ for the set of endpoints of the edges in $A$. A total labeling is a bijection $f:V\sqcup E\to\{1,\ldots,p+q\}$. It is super if $f(V)=\{1,\ldots,p\}$. The weight of the subgraph on $A$ and its endpoints is

$$
w_f(A)=\sum_{v\in V(A)}f(v)+\sum_{e\in A}f(e).
$$

**Theorem.** Let $A_1,\ldots,A_t$ partition $E$ into nonempty parts. Every bijection $g:V\to\{1,\ldots,p\}$ extends to a super total labeling for which the $t$ weights are pairwise distinct.

**Proof.** Set $f(v)=g(v)$ for each vertex. Reserve one edge $r_i\in A_i$ for each $i$. Disjointness makes these $t$ edges distinct and leaves exactly $q-t$ other edges. Assign those other edges the labels from $p+1$ through $p+q-t$ in any order. For each part set

$$
s_i=\sum_{v\in V(A_i)}g(v)+
\sum_{e\in A_i\setminus\{r_i\}}f(e).
$$

The first sum includes the endpoints of $r_i$, even when they have no other incident edge in the part. A vertex shared by several parts contributes its fixed label to each of them.

Take any permutation $\sigma$ with $s_{\sigma(1)}\le\cdots\le s_{\sigma(t)}$. Give $r_{\sigma(k)}$ the label $p+q-t+k$ for $1\le k\le t$. The three groups of labels fill consecutive disjoint intervals, so $f$ is a super total labeling extending $g$. Each part contains exactly its own reserved edge. For $k<\ell$,

$$
w_f(A_{\sigma(\ell)})-w_f(A_{\sigma(k)})
=s_{\sigma(\ell)}-s_{\sigma(k)}+\ell-k\ge\ell-k>0.
$$

This also separates parts with equal $s_i$. If $t=0$, the partition requires $E=\varnothing$ and $g$ itself is the required labeling.

**Conjecture 3.1.** In an ascending subgraph decomposition (ASD), $t$ satisfies $\binom{t+1}{2}\le q<\binom{t+2}{2}$. The parts cover each edge once, have no isolated vertices, and each part is isomorphic to a proper subgraph of its successor. Thus their vertex sets are exactly the endpoint sets above. Apply the theorem to the edge sets of any given ASD and any vertex numbering. Sorting determines the labels while preserving the original sequence of subgraphs. The resulting weights satisfy Definition 1.2, so every ASD graph is super ASD-antimagic and consequently ASD-antimagic. [Source, pp. 384–385, 391](https://doi.org/10.5614/ejgta.2025.13.2.11)

In the Lean definition, a copy of $H_i$ inside $H_{i+1}$ is represented by its edges and their endpoints. If it used every edge of $H_{i+1}$, it would contain every vertex as well, since $H_{i+1}$ has no isolated vertices. Thus a proper copy corresponds exactly to a strict edge subset whose endpoint graph is isomorphic to $H_i$.

**Empty first part.** Under a convention allowing the null graph as a part, it can occur only first, since it has no proper subgraph. Omit it and apply the theorem to the remaining parts, which still partition $E$. The omitted part has weight zero, whereas every nonempty part contains an edge with a positive label. Reinstating it preserves distinctness.
