# Ivančo's supermagic torus conjecture: all $C_n\square C_m$ with $\min(n,m)\le5$, and $C_7\square C_{4k}$

## Status

- **Conjecture.** $C_n\square C_m$ has a supermagic labeling for all $n,m\ge3$. J. Ivančo stated it in *On supermagic regular graphs*, *Math. Bohem.* **125** (2000), 99–114. D. Froncek restates it as open in *Bull. Inst. Combin. Appl.* **104** (2025), 80–94, Conjecture 3.3.
- **Previously known.** $n=m$ and $n,m$ both even (Ivančo); $n,m$ both odd with $\gcd(n,m)>1$ (Froncek, arXiv:2212.14836). Open before this note: one of $n,m$ odd and the other even, and coprime odd $n,m$.
- **Outcome.** This is a resolution of part of the conjecture, not of all of it.
  - $C_n\square C_m$ is supermagic for all $n,m\ge3$ with $\min(n,m)\le5$. For $n\in\{3,4,5\}$ this settles every previously open mixed-parity case, and for $n\in\{3,5\}$ every previously open coprime odd case.
  - $C_7\square C_{4k}$ is supermagic for every $k\ge1$.
  - The conjecture stays open for $\min(n,m)\ge6$, apart from $C_7\square C_{4k}$ and the cases known before.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [TeX source](paper.tex)

## Summary of proof

- **Two-type ansatz (S0).** Give every edge a value $L\in[1,nm]$ and a type, bottom or top. Each vertex has two bottom and two top edges with equal value sums, and each type uses every value once. Label bottom edges $L$ and top edges $2nm+1-L$. Every vertex weight is then $4nm+2$.
- **Insertion Lemma.** A labeling with (S0) and the site structure (S1)–(S4) on $C_n\square C_m$ gives one on $C_n\square C_{m+4}$, for every $n$. Two site columns are each replaced by a path through two new columns. High edges shift by $4n$, and condition (S4) balances the shift at every old vertex.
- **Bases.** Thirteen base labelings, found by CP-SAT, cover every residue of $m$ modulo $4$ for $n=3,4,5$ and the residue $0$ for $n=7$. A direct (S0) labeling covers $C_3\square C_3$, and transposition covers $n>m$.
- **Obstruction.** For odd $n$ and $m\equiv2\pmod 4$, (S0) has no solution with all horizontal edges bottom. Summing the vertex equations over a column forces every horizontal column sum to have the same parity, but the total $N(N+1)/2$ is odd. The bases for $m\equiv2\pmod4$ therefore swap the types on one $4$-cycle.

[Complete proof](PROOF.md)

## Lean 4 formalization

The module uses Lean 4 v4.33.1 and Mathlib. [Lean source](../../lean/Conjectures/IvancoSupermagicTorus.lean)

Definitions:
- `cycleZ n` is the cycle on `ZMod n`. `torusGraph n m = cycleZ n □ cycleZ m` uses Mathlib's Cartesian product, so $(x,y)\sim(x',y')$ iff $x=x'$ and $y'=y\pm1$, or $y=y'$ and $x'=x\pm1$.
- `HasSupermagicLabeling G` asks for a bijection `f : G.edgeSet ≃ Fin |E|` and a constant `c` such that the labels `f e + 1` (that is, $1,\dots,|E|$) sum to `c` over `G.incidenceSet v` for every vertex `v`.
- `Col` stores one column of a labeling. `TwoType n l` is condition (S0) and `Good n T l` is (S0)–(S4) for a list `l` of columns.

Theorems:
- `twoType_supermagic`: (S0) on $m$ columns gives `HasSupermagicLabeling (torusGraph n m)`.
- `insertion_lemma`: `Good n T l` implies `Good n (T + 4n) l'` for the inserted list `l'`, which has `l.length + 4` columns. There is no restriction on $n$.
- `insertion_family`: iterating, `HasSupermagicLabeling (torusGraph n m)` for every $m=m_0+4k$.
- `default_type_obstruction`: no default-type (S0) labeling for odd $n$ and $m\equiv2\pmod4$.
- `torusGraph_symm` and `hasSupermagicLabeling_torus_comm`: transposition.
- `ivanco_min_le_five`: `HasSupermagicLabeling (torusGraph n m)` for $n,m\ge3$, $\min(n,m)\le5$.
- `ivanco_seven_four_mul`: `HasSupermagicLabeling (torusGraph 7 (4 * k))` for $k\ge1$.

The statements carry `NeZero` instance arguments. They only make `ZMod n × ZMod m` a `Fintype`, and they follow from the hypotheses $n,m\ge3$ and $k\ge1$.

The base labelings are checked in the kernel by `checkGood` and `checkTwoType` with `decide +kernel`. Every case with $\min(n,m)\le5$ is proved inside Lean, with no appeal to the earlier theorems of Ivančo or Froncek. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks

The verifier is standalone and uses only the Python standard library. [Verifier](verify.py)

It checks:
- each base labeling is supermagic and satisfies (S1)–(S4);
- the insertion, applied repeatedly up to $m\ge40$, gives supermagic labelings that again satisfy (S1)–(S4);
- the (S0) labeling of $C_3\square C_3$;
- the parity identity behind the obstruction;
- coverage of every $C_n\square C_m$ with $\min(n,m)\le5$, $n,m\le400$, of every $C_7\square C_{4k}$, and of the period-4 tail.

Run `python -O -W error verify.py`. It finishes in under a second.

## Open cases

- $\min(n,m)\ge6$, except $C_7\square C_{4k}$ and the cases known before. For $n=6$ (odd $m$) and $n=7$ with $m\equiv1,2\pmod4$, the CP-SAT base search found nothing within 150 s per configuration.
