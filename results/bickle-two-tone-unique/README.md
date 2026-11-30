# Disproof of Bickle's 2-tone uniqueness conjecture

## Status

- **Conjecture.** If $G$ is a maximal planar graph with $\tau_2(G)=7$, then the 2-tone 7-coloring of $G$ is unique. A. Bickle stated this as Conjecture 3.5 in *2-tone coloring of planar graphs*, *Bull. Inst. Combin. Appl.* **103** (2025), 114–129. [Journal reprint](https://bica.the-ica.org/Volumes/103//Reprints/BICA2023-46-Reprint.pdf)
- **Outcome.** Disproved under both readings of "unique":
  - **Up to colour permutations.** $G_{30}$, the truncated cube with its six octagons coned, has two colourings not related by any $\pi\in S_7$.
  - **Up to automorphisms and colour permutations.** This is the convention of Bickle's 2-tone cactus paper. $G_{45}$, a 45-vertex triangulation, has two colourings $c_1,c_2$ with $c_2\ne\pi\circ c_1\circ\varphi$ for every $\pi\in S_7$ and every $\varphi\in\mathrm{Aut}(G_{45})$.
  - **Unbounded counts.** A gluing product rule gives maximal planar graphs on $27m+3$ vertices with $\tau_2=7$ and exactly $2^m$ colourings up to $S_7$.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [TeX source](paper.tex)

## Summary of proof

- **Lower bound.** A vertex adjacent to a path $w_0w_1w_2$ forces $\tau_2\ge7$. With $k\le6$ colours, $f(w_0)$ and $f(w_2)$ would both equal the complement of $f(v)\cup f(w_1)$, which has at most two elements. Every triangulation on at least four vertices contains such a configuration.
- **$G_{30}$.** Vertices $0$ and $26$ share a colour pair in one colouring but not in the other.
- **$G_{45}$.** Count the vertex pairs at distance $4$ with equal colour pairs. The count is invariant under automorphisms and colour permutations, and it equals $29$ for $c_1$ and $31$ for $c_2$.
- **Unbounded family.** Glue along face triangles whose six vertices have degree $5$. Each vertex link then merges two Petersen-graph 5-cycles into an 8-cycle, and exactly one of the $8$ admissible relabellings is valid. Hence the class counts multiply.

[Complete proof](PROOF.md)

## Lean 4 formalization

The module uses Lean 4 v4.33.1 and Mathlib. [Lean source](../../lean/Conjectures/BickleTwoToneUnique.lean)

Definitions:
- `IsToneColoring G t k f` is the Fonger et al. definition: each vertex gets a `t`-subset of `Fin k`, and $|f(u)\cap f(v)|<d(u,v)$ for distinct vertices in one component. `tau G t` is the least such `k`.
- `ColorEquivalent` is $g=\pi\circ f$. `AutColorEquivalent` is $g=\pi\circ f\circ\varphi$ with `φ : G ≃g G`.
- `IsSphereTriangulation G rot` requires all of the following:
  - `G` is connected;
  - `rot v` lists the neighbours of `v` once each;
  - every face orbit of the rotation system has three darts;
  - $V-E+F=2$.

  `IsMaximalPlanar` is the existence of such a rotation system. Mathlib has no planar embedding theory, so this combinatorial-map form stands in for maximal planarity. For simple graphs on at least three vertices the two notions are equivalent.
- `Conjecture35` and `Conjecture35UpToAut` state the conjecture under the two readings.

Theorems:
- `not_isToneColoring_of_fan` and `tau_two_eq_seven_of_fan` give the general lower bound and $\tau_2=7$.
- `G30_is_triangulation` ($V=30$, $E=84$, $F=56$), `G30_tau2_eq_seven` and `G30_two_colorings_not_color_equiv` cover $G_{30}$.
- `G45_is_triangulation` ($V=45$, $E=129$, $F=86$), `G45_tau2_eq_seven`, `G45c1_valid`, `G45c2_valid`, `G45c1_count`, `G45c2_count` and `G45_not_equiv` cover $G_{45}$.
  - The Lean count is over ordered pairs, giving $58\ne62$.
  - `distPairCount_iso` proves its invariance.
  - Distances are certified by `dist_eq_of_certificate` from a BFS table.
- `bickle_conjecture_3_5_false` proves `¬ Conjecture35 ∧ ¬ Conjecture35UpToAut`.
- `petersen_merge` and `linkPaths_spec` give the Petersen merge lemma used by the product rule.

Finite checks run in the kernel with `decide +kernel`. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Scope.** The Lean file does not formalize the following, which rest on the paper proof and `verify.py`:
- the exhaustive counts (exactly two classes for $G_{30}$ and $G_{45}$);
- the automorphism group orders ($48$ and $1$);
- Lemma 2 (free action of $S_7$);
- the product rule and the $2^m$ family.

## Finite checks

The verifier is standalone and uses only the Python standard library. [Verifier](verify.py)

It checks:
- both graphs are sphere triangulations;
- exhaustive backtracking gives two classes up to $S_7$ for $G_{30}$ and two up to $S_7\times\mathrm{Aut}$ for $G_{45}$;
- flag-map automorphism groups of orders $48$ and $1$;
- the distance-4 invariant $29\ne31$;
- the Petersen merge lemma;
- $4$ classes for $G_{30}\oplus G_{30}$.

```sh
python -O -W error results/bickle-two-tone-unique/verify.py
```
