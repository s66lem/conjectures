# $D_4(C_3)$ has no absolute mean graceful labeling

Zenodo DOI pending

## Status

- **Question.** Jani and Kaneria, *Absolute mean graceful labeling of various m-shadow and m-splitting related graphs*, Utilitas Mathematica **127** (2026) 93–104, [doi:10.61091/um127-06](https://doi.org/10.61091/um127-06), §3:

  > **Open Problem.** Does there exist an absolute mean graceful labeling for the graphs $\mathrm{Spl}_m(C_{2k+1})$ and $D_m(C_{2k+1})$?

- **Outcome.** The answer for the shadow graphs is **no** in general. $D_4(C_3)=K_{4,4,4}$ has no absolute mean graceful (AMG) labeling, and it is the smallest counterexample among the $D_m(C_3)$.
- **Positive cases.** $D_2(C_3)$, $D_3(C_3)$ and $D_2(C_5)$ are AMG in Lean, and `verify.py` also checks $D_3(C_5)$ and $D_2(C_7)$.

[Proof](PROOF.md) · [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean source](../../lean/Conjectures/JaniKaneriaAMGShadow.lean)

## Definitions

An injective map $f\colon V(G)\to\{0,\pm1,\dots,\pm q\}$, where $q=|E(G)|$, is AMG if the edge labels $\lceil|f(u)-f(v)|/2\rceil$ are exactly $1,\dots,q$ (Definition 1.1). The $m$-shadow graph $D_m(G)$ has vertex set $\{1,\dots,m\}\times V(G)$, with $(i,u)\sim(j,v)$ iff $uv\in E(G)$ (Definition 1.5). Hence $D_m(C_3)=K_{m,m,m}$.

## Proof outline

- **Shift.** Adding $48$ turns an AMG labeling of $K_{4,4,4}$ into an injective $g$ with values in $[0,96]$ whose 48 cross pairs have distinct labels $\lfloor(|g(x)-g(y)|+1)/2\rfloor$ covering $1,\dots,48$.
- **Normalisation.** Label $48$ needs values $\{0,96\}$, $\{0,95\}$ or $\{1,96\}$. Negation $g\mapsto 96-g$ and renaming the parts reduce this to $\{0,96\}$ or $\{0,95\}$. For $\{0,96\}$, the same symmetry also places label $47$ at the vertex valued $96$. This leaves five starting states.
- **Search.** The search assigns the remaining labels in decreasing order. The edge with the largest unused label $L$ has one placed end, or two new ends at distance $2L-1$ or $2L$. Completeness is proved in Lean (`search_complete`, `search_complete96`).
- **Exhaustion.** The kernel evaluates the search to `false` from all five starting states. The search has 79,571 nodes, split into 138 `decide +kernel` lemmas over literal states.

## Lean 4 formalization

The module is `Conjectures.JaniKaneriaAMGShadow`, built with Lean 4 v4.33.1 and Mathlib. It uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. It contains no `native_decide`, and every computation is checked by `decide +kernel`.

| Lean name | Statement |
| --- | --- |
| `cycleGraph n`, `shadowGraph G m` | $C_n$ on `Fin n`; $D_m(G)$ on `Fin m × V` |
| `edgeLabel f`, `IsAMG G f`, `HasAMG G` | Definition 1.1, with `Set.BijOn` from the edges onto `Finset.Icc 1 q` |
| `D4_C3_not_AMG` | `¬ HasAMG (shadowGraph (cycleGraph 3) 4)` |
| `jani_kaneria_open_problem_negative` | `¬ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → HasAMG (shadowGraph (cycleGraph (2 * k + 1)) m)` |
| `D2_C3_hasAMG`, `D3_C3_hasAMG`, `D2_C5_hasAMG` | explicit labelings |
| `sym96`, `search_complete`, `search_complete96` | an AMG labeling makes the search succeed from `initSt 95` or from some `init3 p v` |
| `root95`, `root96_p_v` | the search fails from each starting state |

## Verification

`python -O -W error verify.py` (standard library only, about 5 s) does three things:

- checks the explicit labelings;
- validates an independent exhaustive search against brute force on small complete multipartite graphs;
- runs that search on $K_{4,4,4}$, where it finds no labeling.

## Scope

- **Answered.** The question for $D_m(C_{2k+1})$ is answered negatively. $D_4(C_3)$ is the smallest counterexample in the family $D_m(C_3)$. $D_5(C_3)$ also fails by the same search, which is not formalised.
- **Open.**
  - $D_m(C_3)$ for $m\ge6$;
  - $D_4(C_5)$, and $D_m(C_{2k+1})$ for $m\ge4$, $k\ge2$;
  - the splitting graphs $\mathrm{Spl}_m(C_{2k+1})$, which were AMG in every case tested.
