# Disproof of Conjecture 4.3 of Imrich, Kalinowski, Lehner, Pilśniak and Stawiski

Source: W. Imrich, R. Kalinowski, F. Lehner, M. Pilśniak, M. Stawiski, *Distinguishing finite and infinite trees of arbitrary cardinality*, Ars Math. Contemp., [doi:10.26493/1855-3974.3485.2c5](https://doi.org/10.26493/1855-3974.3485.2c5), [arXiv:2506.14402v1](https://arxiv.org/abs/2506.14402) (Conjecture 10 there).

## Definitions

All graphs are simple. A set $S\subseteq V(T)$ *distinguishes* $T$ if the identity is the only automorphism of $T$ with $\varphi(S)=S$. $T$ is *2-distinguishable* if some set distinguishes it. For a rooted tree $(T,w)$, $S$ distinguishes $(T,w)$ if the identity is the only element of $\mathrm{Aut}(T,w)$ preserving $S$. Two distinguishing sets of $(T,w)$ are *equivalent* if some element of $\mathrm{Aut}(T,w)$ maps one onto the other. $a(T,w)$ is the number of equivalence classes.

For adjacent $w,x$ let $T_x$ be the component of $T-w$ containing $x$, rooted at $x$, and write $a(T_x)=a(T_x,x)$. The multiplicity $\mu(w,x)$ is the number of neighbours $y$ of $w$ with $(T_y,y)\cong(T_x,x)$, counting $x$ itself. In a tree this is the size of the twin class of $x$ in $(T,w)$.

> **Conjecture 4.3.** A tree $T$ is 2-distinguishable if and only if for every vertex $w$ and every neighbour $x$ of $w$, $\mu(w,x)\le a(T_x)$ if $T_x$ is finite and $\mu(w,x)\le 2^{|T_x|}$ if $T_x$ is infinite.

## Two gluing facts

Let $w$ be a vertex of a tree $T$ and let $x,y$ be neighbours of $w$.

**(G1)** If $x\ne y$ then $T_x\cap T_y=\emptyset$. The only edge between $T_x$ and $V(T)\setminus T_x$ is $xw$.

**(G2)** Let $\varphi:(T_x,x)\to(T_y,y)$ be a rooted isomorphism. Define $\sigma$ by $\sigma=\varphi$ on $T_x$, $\sigma=\varphi^{-1}$ on $T_y\setminus T_x$, and $\sigma=\mathrm{id}$ elsewhere. Then $\sigma\in\mathrm{Aut}(T)$ and $\sigma(w)=w$. If $x=y$ this extends a rooted automorphism of $T_x$ by the identity. If $x\ne y$ it swaps the two branches.

(G1) holds because a vertex in $T_x\cap T_y$, or a second edge leaving $T_x$, would give a cycle through $w$. (G2) follows from (G1) by checking each pair of regions. Edges inside a region are preserved by $\varphi$, $\varphi^{-1}$ or the identity, and the only edges between regions are $xw$ and $yw$, which go to $yw$ and $xw$.

## Lemma 1 (necessity, every tree)

**Lemma 1.** If $T$ is 2-distinguishable, then $\mu(w,x)\le a(T_x)$ for every vertex $w$ and neighbour $x$. Here $T_x$ may be finite or infinite.

*Proof.* Fix a distinguishing set $S$. For each twin $y$ of $x$ at $w$, fix a rooted isomorphism $\iota_y:(T_x,x)\to(T_y,y)$ and put $S_y=\iota_y^{-1}(S\cap T_y)$.

$S_y$ distinguishes $(T_x,x)$. Suppose $\psi\in\mathrm{Aut}(T_x,x)$ preserves $S_y$. Then $\iota_y\psi\iota_y^{-1}\in\mathrm{Aut}(T_y,y)$ preserves $S\cap T_y$. By (G2) with $x=y$, its extension by the identity is an automorphism of $T$ preserving $S$. It is therefore the identity, so $\psi=\mathrm{id}$.

The map $y\mapsto[S_y]$ is injective. If $[S_y]=[S_{y'}]$ then some $\chi\in\mathrm{Aut}(T_x,x)$ maps $S_y$ onto $S_{y'}$. The rooted isomorphism $\varphi=\iota_{y'}\chi\iota_y^{-1}:T_y\to T_{y'}$ maps $S\cap T_y$ onto $S\cap T_{y'}$. The automorphism $\sigma$ of (G2) preserves $S$, so it is the identity. Since $\sigma(y)=\varphi(y)=y'$, we get $y=y'$. Hence $\mu(w,x)\le a(T_x)$. $\square$

Since $a(T_x)$ is at most the number of subsets of $T_x$, Lemma 1 gives the "only if" direction of Conjecture 4.3.

## The counterexample

Let $Y$ be the rooted tree with root $x$ in which, for every $n\ge1$, exactly $2^n$ paths on $n$ vertices are attached to $x$ at an end. Let $T$ consist of a vertex $w$ joined to the roots $x_1,x_2,x_3$ of three disjoint copies $Y_1,Y_2,Y_3$ of $Y$. $T$ is a countable tree.

**Claim A.** $a(Y,x)=2$.

A path rooted at an end has trivial automorphism group. The branches of $Y$ at $x$ are the attached paths, and paths of different lengths are not isomorphic, so $\mathrm{Aut}(Y,x)$ is the unrestricted product over $n$ of the symmetric groups on the $2^n$ paths of length $n$. Record the intersection of $S$ with a length-$n$ path as a word in $\{0,1\}^n$. If two length-$n$ paths carry the same word, the transposition of these paths preserves $S$. Otherwise every $S$-preserving automorphism fixes every path, so it is trivial. Hence $S$ distinguishes $(Y,x)$ if and only if, for every $n$, the $2^n$ words are pairwise distinct, that is, each word in $\{0,1\}^n$ occurs exactly once. Two such sets with the same root membership are equivalent: matching paths that carry equal words gives an element of $\mathrm{Aut}(Y,x)$. Sets with different root membership are inequivalent because the root is fixed. So $a(Y,x)=2$. Claim A is not needed for Claims B and C below.

**Claim B.** $T$ is not 2-distinguishable.

Let $S\subseteq V(T)$ and suppose $S$ distinguishes $T$. Fix a copy $i$ and a length $n$. If two length-$n$ paths of $Y_i$ carried the same word, swapping them would be a nontrivial automorphism of $T$ preserving $S$. So, within each copy and length, the $2^n$ words are distinct, and each word in $\{0,1\}^n$ occurs exactly once. Two of the three roots $x_a,x_b$ ($a\ne b$) have the same membership in $S$. Map $Y_a$ onto $Y_b$ by sending $x_a$ to $x_b$ and each length-$n$ path of $Y_a$ to the length-$n$ path of $Y_b$ carrying the same word. Map $Y_b$ back by the inverse, and fix $w$ and the third copy. This is an automorphism of $T$ preserving $S$ and moving $x_a$, a contradiction.

**Claim C.** The hypothesis of Conjecture 4.3 holds at every vertex $u$ and neighbour $x'$.

Every infinite branch of a countable tree satisfies the infinite clause: $\mu(u,x')\le|V(T)|=\aleph_0\le|T_{x'}|<2^{|T_{x'}|}$. It remains to classify the branches.

- $u=w$, $x'=x_i$: $T_{x'}=Y_i$ is infinite.
- $u=x_i$, $x'=w$: $T_{x'}$ contains $w$ and the other two copies, so it is infinite.
- $u$ a path vertex, $x'$ its neighbour towards $x_i$: $T_{x'}$ contains the other two copies, so it is infinite.
- $u=x_i$, $x'$ the first vertex of a path on $n$ vertices: $T_{x'}$ is that path, with $n$ vertices. A twin $y$ of $x'$ at $x_i$ has a branch with $n$ vertices. This excludes $w$, whose branch is infinite, and every path of another length. Hence $\mu(x_i,x')\le2^n$. The rooted path is rigid, so every subset distinguishes it and distinct subsets are inequivalent, giving $a(T_{x'})=2^n$.
- $u$ a path vertex, $x'$ its neighbour away from $x_i$: $T_{x'}$ is a path on $k\ge1$ vertices. The only other neighbour of $u$ has an infinite branch, so $\mu(u,x')=1\le2^k=a(T_{x'})$.

By Claims B and C, $T$ satisfies the right-hand side of Conjecture 4.3 and is not 2-distinguishable. Conjecture 4.3 is false. $\blacksquare$

The conjecture's infinite clause $\mu\le2^{|T_x|}$ is too weak because an infinite branch can have $a(T_x)=2$ (Claim A). Lemma 1 shows that the condition $\mu(w,x)\le a(T_x)$ for all branches is necessary.

## Theorem 2 (corrected statement for trees with a fixed vertex or edge)

**Theorem 2.** Let $T$ be a tree such that $\mathrm{Aut}(T)$ fixes a vertex or leaves an edge invariant. Then $T$ is 2-distinguishable if and only if $\mu(w,x)\le a(T_x)$ for every vertex $w$ and neighbour $x$.

This covers every finite tree, because the centre is a vertex or an edge invariant under all automorphisms. For finite trees the condition is exactly the right-hand side of Conjecture 4.3, so the conjecture holds for finite trees. It also covers rayless trees, where $\mathrm{Aut}(T)$ fixes a vertex or an edge (Halin; Polat and Sabidussi).

*Proof.* Necessity is Lemma 1.

*Fixed vertex $c$.* Partition the neighbours of $c$ into twin classes. For a class with representative $x_0$, the hypothesis $\mu(c,x_0)\le a(T_{x_0})$ gives an injection from the class into the equivalence classes of distinguishing sets of $(T_{x_0},x_0)$. For $y$ in the class, choose a rooted isomorphism $\iota_y:T_{x_0}\to T_y$ and a representative $S'_y$ of the class assigned to $y$, and put $S_y=\iota_y(S'_y)$. Let $S$ be the union of all $S_y$. Let $\varphi\in\mathrm{Aut}(T)$ preserve $S$. Then $\varphi(c)=c$, so $\varphi$ permutes the neighbours of $c$ and maps $T_y$ onto $T_{\varphi(y)}$ by a rooted isomorphism. Thus $y$ and $\varphi(y)$ are twins, and $\iota_{\varphi(y)}^{-1}\varphi\iota_y$ maps $S'_y$ onto $S'_{\varphi(y)}$. They are therefore equivalent, so $\varphi(y)=y$ by injectivity. The restriction of $\varphi$ to $T_y$ is then an element of $\mathrm{Aut}(T_y,y)$ preserving the distinguishing set $S_y$, hence the identity. Every vertex other than $c$ lies in some $T_y$, so $\varphi=\mathrm{id}$.

*Invariant edge $uv$ and no fixed vertex.* Put $A=T_u$ at $v$ and $B=T_v$ at $u$. The hypothesis at $(v,u)$ and $(u,v)$ gives $a(A),a(B)\ge1$. For a rooted tree, complementation $S\mapsto V\setminus S$ maps distinguishing sets to distinguishing sets. It maps no set to an equivalent one, because a root-fixing automorphism mapping $S$ onto its complement would send the root, which lies in exactly one of them, to itself. Hence $a(A),a(B)\ge2$ or infinite. If $(A,u)\cong(B,v)$, choose inequivalent distinguishing sets $S_A$ of $A$ and $S_B$ of $B$, transported along a fixed isomorphism, and let $S=S_A\cup S_B$. An automorphism preserving $S$ that swaps $u$ and $v$ would map $S_A$ onto $S_B$ by a rooted isomorphism, which contradicts inequivalence. An automorphism fixing $u$ and $v$ restricts to rooted automorphisms of $A$ and $B$ preserving $S_A$ and $S_B$, so it is the identity. If $(A,u)\not\cong(B,v)$, every automorphism fixes $u$ and $v$, and any distinguishing $S_A$ and $S_B$ work. $\square$

The general question remains open: is $\mu(w,x)\le a(T_x)$ for all $w,x$ sufficient for every tree? This is the case in which $\mathrm{Aut}(T)$ fixes an end or contains translations.

## Verification

- The Lean 4 file [`ImrichInfiniteTreeDistinguishing.lean`](../../lean/Conjectures/ImrichInfiniteTreeDistinguishing.lean) defines the notions above and proves Lemma 1 (`lemma1_mu_le_a`), the "only if" direction (`conjecture_only_if`), that $T$ is a tree (`T_isTree`), Claim C (`T_condition`), Claim B (`T_not_two_dist`), `conjecture_4_3_false`, and Theorem 2 (`theorem2`). Claim A, and the fact that the centre of a finite tree is invariant, are not formalized.
- [`verify.py`](verify.py) checks Theorem 2 by brute force on all 95 trees with at most 9 vertices. It also checks the Polat–Sabidussi product formula on every rooting, and checks $a(Y_N)=2$, $a(T_N,w)=0$ and the finite clause on the truncations $T_N$.
