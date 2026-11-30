# Proof: convex subgraphs of k-median graphs are 1-median graphs

Source: M. Hellmuth and S. Thekkumpadan Puthiyaveedu, *On a generalization of median graphs:
k-median graphs*, Ars Math. Contemp. **25** (2025) #P3.06,
doi:[10.26493/1855-3974.3134.87b](https://doi.org/10.26493/1855-3974.3134.87b)
([arXiv:2304.06453](https://arxiv.org/abs/2304.06453)).

## Definitions (Sections 2–3 of the paper)

Let $G$ be a connected graph with distance $d$.

- $I(x,y)=\{z : d(x,z)+d(z,y)=d(x,y)\}$ is the set of vertices on shortest $(x,y)$-paths.
- $I(u,v,w)=I(u,v)\cap I(u,w)\cap I(v,w)$. If $I(u,v,w)=\{x\}$, then $\mathrm{med}(u,v,w)=x$
  is *well-defined*.
- A subgraph $H$ is *convex* if all shortest $(u,v)$-paths lie in $H$ for $u,v\in V(H)$.
  Equivalently, $H=G[S]$ for a vertex set $S$ with $I(u,v)\subseteq S$ for all $u,v\in S$.
- **Definition 3.1.** $\mu$ is a *medico* vertex if $\mathrm{med}(\mu,v,w)$ is well-defined for
  all distinct $v,w\in V\setminus\{\mu\}$. $G$ is a *k-median graph* if it has $k\ge1$ medico
  vertices.

**Problem 3** (Section 5.1). Is every convex subgraph of a k-median graph a 1-median graph?
The paper proves this for modular k-median graphs (Proposition 5.19) and lists Problem 3 as open
in Section 6.

Two remarks on the definitions.

1. If $v=\mu$, $w=\mu$ or $v=w$, then $I(\mu,v,w)$ is already a singleton:
   $\{\mu\}$, $\{\mu\}$ or $\{v\}$, because $I(a,a)=\{a\}$ and $a,b\in I(a,b)$. So $\mu$ is medico
   if and only if $|I(\mu,v,w)|=1$ for **all** $v,w$. This is the form used in the paper's
   proofs, and it is `isMedico_iff_isMedicoAll` in Lean.
2. "1-median graph" means a graph with at least one medico vertex. Every vertex of a median graph
   is medico, and a median graph is a convex subgraph of itself, so the reading "exactly one
   medico vertex" would already fail for $K_2$.

## Theorem

Let $G$ be a connected graph, $\mu$ a medico vertex of $G$, and $S$ a nonempty convex vertex set.
Let $v\in S$ minimise $d(\mu,\cdot)$ on $S$. Then

1. (gate) $v\in I(\mu,w)$ for every $w\in S$, and $v$ is the unique closest vertex;
2. $v$ is a medico vertex of $H=G[S]$.

Hence every nonempty convex subgraph of a k-median graph is a 1-median graph. Neither finiteness
nor modularity is used. A closest vertex exists because distances are natural numbers.

## Proof

**Step 0 ($H$ is isometric).** Let $x,y\in S$ and let $P$ be a shortest $(x,y)$-path in $G$. If $z$
lies on $P$, splitting $P$ at $z$ gives $d(x,z)+d(z,y)\le |P|=d(x,y)$, and the triangle
inequality gives equality, so $z\in I(x,y)\subseteq S$. Hence $P$ is a path of $H$, and
$d_H(x,y)\le d(x,y)$. Every path of $H$ is a path of $G$, so $d(x,y)\le d_H(x,y)$. Thus
$d_H=d$ on $S$, $H$ is connected, and $I_H(x,y)=I(x,y)$ and $I_H(x,y,z)=I(x,y,z)$ for
$x,y,z\in S$. It suffices to show $|I(v,x,y)|=1$ for all $x,y\in S$.

**Lemma (Lemma 2.2 of the paper).** If $v\in I(\mu,x)$ and $t\in I(v,x)$, then $t\in I(\mu,x)$.

*Proof.* $d(\mu,t)+d(t,x)\le d(\mu,v)+d(v,t)+d(t,x)=d(\mu,v)+d(v,x)=d(\mu,x)$, and the reverse
inequality is the triangle inequality. $\square$

**Step 1 (gate).** Let $w\in S$ and $m=\mathrm{med}(\mu,v,w)$. Then $m\in I(v,w)\subseteq S$, so
$d(\mu,m)\ge d(\mu,v)$. Since $m\in I(\mu,v)$, we have $d(\mu,m)+d(m,v)=d(\mu,v)$, so $d(m,v)=0$
and $m=v$. Therefore $v=m\in I(\mu,w)$. If $v'\in S$ is another closest vertex, then
$v\in I(\mu,v')$ gives $d(\mu,v)+d(v,v')=d(\mu,v')=d(\mu,v)$, so $v'=v$.

**Step 2 (at most one median).** Let $x,y\in S$ and $z=\mathrm{med}(\mu,x,y)$. By Step 1,
$v\in I(\mu,x)$ and $v\in I(\mu,y)$. By the Lemma, $I(v,x)\subseteq I(\mu,x)$ and
$I(v,y)\subseteq I(\mu,y)$. So
$I(v,x,y)\subseteq I(\mu,x)\cap I(\mu,y)\cap I(x,y)=I(\mu,x,y)=\{z\}$.

**Step 3 ($z$ is a median of $v,x,y$).** We have $z\in I(x,y)\subseteq S$, so $v\in I(\mu,z)$ by
Step 1. Then
$$d(\mu,v)+d(v,x)=d(\mu,x)=d(\mu,z)+d(z,x)=d(\mu,v)+d(v,z)+d(z,x),$$
so $d(v,z)+d(z,x)=d(v,x)$ and $z\in I(v,x)$. Symmetrically $z\in I(v,y)$, so $z\in I(v,x,y)$.

Steps 2 and 3 give $I(v,x,y)=\{z\}$ for all $x,y\in S$, so $v$ is medico in $H$. $\blacksquare$

The proof of Proposition 5.19 in the paper uses modularity only to get $I(v,x,y)\ne\emptyset$.
Step 3 obtains this from the gate property.

## Sharpness

The conclusion cannot be raised to "k-median". $K_2$ is a 2-median graph (both vertices are
vacuously medico), and the convex set $\{0\}$ induces $K_1$, which has one vertex and so is not a
2-median graph. The paper also notes that the medico vertices of a convex subgraph need not be
medico in $G$: in its graph $G_4$ (Figure 2), each induced $K_{2,3}$ is convex and 2-median, while
none of its medico vertices is medico in $G_4$.
