# $D_4(C_3)=K_{4,4,4}$ has no absolute mean graceful labeling

## 1. Definitions and statement

Let $G$ be a graph with $q$ edges. Following Jani and Kaneria (§1, Definition 1.1), an injective map $f\colon V(G)\to\{0,\pm1,\dots,\pm q\}$ is an *absolute mean graceful (AMG) labeling* if the edge labels
$$f^*(uv)=\left\lceil \frac{|f(u)-f(v)|}{2}\right\rceil=\left\lfloor\frac{|f(u)-f(v)|+1}{2}\right\rfloor$$
are exactly $1,2,\dots,q$. The $m$-shadow graph $D_m(G)$ (Definition 1.5) consists of $m$ copies $G_1,\dots,G_m$ of $G$, where each vertex $u$ of $G_i$ is joined to the neighbours of the corresponding vertex in every $G_j$. Thus $(i,u)\sim(j,v)$ iff $uv\in E(G)$, so $D_m(G)=G[\overline{K_m}]$ has $m^2q$ edges. In particular $D_m(C_3)=K_{m,m,m}$, whose parts are the sets $\{(i,u):1\le i\le m\}$ for $u\in V(C_3)$.

The Open Problem in §3 of the paper asks whether $\mathrm{Spl}_m(C_{2k+1})$ and $D_m(C_{2k+1})$ have AMG labelings.

**Theorem.** $D_4(C_3)=K_{4,4,4}$ has no AMG labeling. $D_2(C_3)$, $D_3(C_3)$ and $D_2(C_5)$ have AMG labelings.

So the answer for the shadow graphs is negative, and $D_4(C_3)$ is the smallest counterexample among the $D_m(C_3)$.

## 2. Positive cases

The labelings below are listed as copy $\times$ cycle position, with cycle positions $0,\dots,n-1$ in cyclic order.

| Graph | $q$ | Copy 1 | Copy 2 | Copy 3 |
| --- | --- | --- | --- | --- |
| $D_2(C_3)$ | 12 | $-12, 5, 9$ | $-4, 7, 12$ | |
| $D_3(C_3)$ | 27 | $-27, -25, -2$ | $7, -23, 19$ | $13, -20, 27$ |
| $D_2(C_5)$ | 20 | $-20, -19, 4, 13, -15$ | $20, 17, -12, 19, 1$ | |

Each is checked directly: injectivity, $|f|\le q$, and every label $1,\dots,q$ occurring on exactly one edge. `verify.py` also checks $D_3(C_5)$ and $D_2(C_7)$.

## 3. Reduction for $K_{4,4,4}$

Let $V=\{0,1,2,3\}\times\{0,1,2\}$, where $x$ and $y$ are adjacent iff their second coordinates (parts) differ. Here $q=48$. Given an AMG labeling $f$, put $g=f+48$, so that $g\colon V\to[0,96]$. Write $\mathrm{lab}(a,b)=\lfloor(|a-b|+1)/2\rfloor$. Then $g$ satisfies:

- (V1) $g$ is injective and $g(x)\le 96$;
- (V2) for cross pairs, $\mathrm{lab}(g(x),g(y))=\mathrm{lab}(g(x'),g(y'))$ implies $\{x,y\}=\{x',y'\}$;
- (V3) every $l\in[1,48]$ equals $\mathrm{lab}(g(x),g(y))$ for some cross pair.

Call such $g$ *valid*. Two operations preserve validity: negation $g\mapsto 96-g$, since $\mathrm{lab}(96-a,96-b)=\mathrm{lab}(a,b)$, and renaming the parts by a permutation of $\{0,1,2\}$.

**Normalisation.** By (V3), label $48$ is realised by a cross pair with $|g(x)-g(y)|\in\{95,96\}$. Its values are therefore $\{0,96\}$, $\{0,95\}$ or $\{1,96\}$. In the last case we negate. After renaming the parts we may assume that some $x_0$ in part $0$ has $g(x_0)=0$ and some $y_0$ in part $1$ has $g(y_0)=b\in\{95,96\}$.

**Second normalisation for $b=96$.** Label $47$ needs $|g(x)-g(y)|\in\{93,94\}$, and its pair contains the vertex valued $0$ or the vertex valued $96$ (lemma `edge47`). Otherwise the smaller value $u$ is $1$ or $2$ and the larger value $v$ is $94$ or $95$. There are three cases:

- If $u$ lies in part $0$, then $\mathrm{lab}(u,96)$ is $48$ or $47$, and this label is already taken.
- If $v$ lies in part $1$, then $\mathrm{lab}(0,v)$ is $48$ or $47$, which is again taken.
- Otherwise $\mathrm{lab}(0,u)=\mathrm{lab}(v,96)=1$, so two pairs share label $1$.

Now apply $g\mapsto 96-g$ and swap parts $0$ and $1$. This preserves $x_0,y_0$ up to exchanging their roles, and it moves a label-$47$ pair at $0$ to one at $96$ (`sym96`). So we may assume label $47$ joins $y_0$ to a vertex $z$ outside part $1$ with $g(z)\in\{2,3\}$. That leaves four starting states, `init3 p v` with $p\in\{0,2\}$ and $v\in\{2,3\}$, at level $46$. This halves the $b=96$ search.

## 4. The search

A state lists the values placed in each part. It also records the set $S$ of used labels, which always contains $0$ so that equal values are blocked. The search `search L s` handles the labels $L, L-1,\dots,1$:

- If $L\in S$, continue with $L-1$.
- Otherwise branch over `children L s`, the states that realise $L$ in one of two ways:
  - **(a)** add one value $v$ to a part $p$ with $\mathrm{lab}(v,w)=L$ for a placed $w$ outside $p$;
  - **(b)** add $v$ to part $p$ and $v+d$ to part $p'\ne p$, with $d\in\{2L-1,2L\}$.

A value $v$ may enter part $p$ only if the part has fewer than $4$ values and the labels $\mathrm{lab}(v,w)$, for the placed $w$ outside $p$, are pairwise distinct and not in $S$. The search starts at $L=47$ from the state $\{0\},\{b\},\emptyset$ with $S=\{0,48\}$.

**Completeness.** Fix a normalised valid $g$, and let $Q$ be the set of placed vertices. The invariant at level $L$ has three parts:

- the state lists exactly the values $g(Q)$, part by part;
- $S$ is $\{0\}$ together with the labels of the cross pairs inside $Q$;
- every cross pair with label $>L$ lies inside $Q$.

It holds initially by (V2), because label $48$ belongs to the pair $\{x_0,y_0\}$. At level $L$:

- If $L\in S$, then by (V2) the unique pair with label $L$ lies inside $Q$, and the invariant holds at $L-1$.
- Otherwise let $\{x,y\}$ be the pair with label $L$, given by (V3). It does not lie inside $Q$.
  - If $x\in Q$ and $y\notin Q$, adding $g(y)$ to the part of $y$ is a child of type (a).
  - If $x,y\notin Q$ and $g(x)<g(y)$, adding $g(x)$ and then $g(y)=g(x)+d$ is a child of type (b).

In each case the value is accepted by the following argument. Its new labels are not in $S$ and are pairwise distinct: by (V2) a coincidence would put the new vertex inside $Q$. The part has room because $Q$ holds at most $3$ vertices of that part besides the new one. After the addition, every pair with label $\ge L$ lies inside the new $Q$. By induction `search` returns `true` at level $0$. Hence a normalised valid $g$ makes the search succeed from `initSt 95` at level $47$ (`search_complete`) or from one of the four states `init3 p v` at level $46$ (`search_complete96`). The same invariant argument starts from three placed vertices, using that labels $48$ and $47$ belong to $\{x_0,y_0\}$ and $\{y_0,z\}$.

**Exhaustion.** Evaluation gives `false` from all five starting states, so no AMG labeling exists.

## 5. Bitmask encoding

Values lie in $[0,96]$, so all sets are stored as natural-number bitmasks.

- **Used differences `D`.** Bit $d$ of `D` is set iff $d\le 96$ and $\lceil d/2\rceil\in S$. Bit $0$ is always set.
- **Mirror `R`.** Bit $j$ of `R` equals bit $96-j$ of `D`.
- **Recording label $l$.** This ORs `3 <<< (2l-1)` into `D` and `3 <<< (96-2l)` into `R`.
- **`spread D R w = (D <<< w) ||| (R >>> (96 - w))`.** Its set bits are the $v$ with bit $|v-w|$ of `D` set (lemma `testBit_spread`).
- **`allowed s p`.** It complements the union of the spreads over the placed $w$ outside $p$. It contains $g(y)$ for every unplaced $y$ in part $p$ (lemma `allowed_new`).
- **Candidates.** The candidates of type (a) are the set bits of `allowed s p &&& forb (dl L) (rl L) (s.cross p)`. Those of type (b) are the set bits of `allowed s p &&& (allowed s p' >>> d)`. In both cases the bits are listed by binary splitting (`bitsOf`).

Because every label above $L$ is already used, `allowed` also enforces the window $|v-w|\le 2L$.

## 6. Kernel evaluation

The search tree has 79,571 nodes with an unused label: 38,702 from the four `init3` states and 40,869 from `initSt 95`. Without the second normalisation, the $b=96$ part alone has 77,405 nodes. The tree is cut into 138 lemmas `n*` over literal states. Each internal lemma uses `node`, which needs four facts, all checked by `decide +kernel`:

- the skipped labels are used;
- the current label is unused;
- `children` equals the listed literal states;
- every child is closed by its own lemma.

Leaf lemmas cover at most 3,000 nodes and are checked by `decide +kernel`. The lemma statements were generated by a script, but they need not be trusted: a wrong child list or a wrong leaf would fail to check.

The hot functions use direct `Nat.*` calls and `cond`, which the kernel evaluates with GMP arithmetic. `force` evaluates a number once before it is shared. Each such definition has a `rfl` or short lemma (`lab_eq`, `tb_eq`, `children_eq`, `search_succ`) that restates it for the proofs.

## 7. Independent check

`verify.py` is a separate Python implementation of the same exhaustive idea. It enumerates candidates with explicit windows instead of bitmasks. Its full solution sets agree with brute force on $K_{1,1,1}$, $K_{1,1,1,1}$, $K_{2,2}$ and $K_{1^5}$. It finds labelings of $K_{2,2,2}$ and $K_{3,3,3}$ and none of $K_{4,4,4}$. That run makes 118,274 recursive calls, without the second normalisation.

## 8. Lean theorem map

Module `Conjectures.JaniKaneriaAMGShadow`:

| Lean name | Content |
| --- | --- |
| `cycleGraph`, `shadowGraph`, `edgeLabel`, `IsAMG`, `HasAMG` | Definitions 1.1 and 1.5 |
| `D4_C3_not_AMG` | `¬ HasAMG (shadowGraph (cycleGraph 3) 4)` |
| `jani_kaneria_open_problem_negative` | `¬ ∀ m k, 1 ≤ m → 1 ≤ k → HasAMG (shadowGraph (cycleGraph (2k+1)) m)` |
| `D2_C3_hasAMG`, `D3_C3_hasAMG`, `D2_C5_hasAMG` | explicit witnesses |
| `valid_of_isAMG`, `normalise`, `edge47`, `sym96` | §3 |
| `search_complete`, `search_complete96` | §4 completeness |
| `root95`, `root96_0_2`, `root96_0_3`, `root96_2_2`, `root96_2_3` | §6 exhaustion |

## 9. Scope

Only the shadow-graph half of the Open Problem is answered, and only negatively. The following remain open:

- the full set of $m$ for which $D_m(C_3)$ is AMG ($m=5$ also fails by the same search, which is not formalised);
- $D_4(C_5)$, and $D_m(C_{2k+1})$ for $m\ge4$, $k\ge2$;
- the splitting graphs $\mathrm{Spl}_m(C_{2k+1})$. They are AMG in every case tested.
