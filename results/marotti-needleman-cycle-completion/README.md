# One chord completes the labelled n-cycle: mEC(n) = 1 for n ≥ 8

J. Marotti and J. Needleman, *Consecutive Cycle Sums*,
[arXiv:2610.08889](https://arxiv.org/abs/2610.08889) (v1), Section 5:

> The question becomes, "How many edges are needed to make an n-cycle complete?" … We would say
> mEC(n) is the solution to this problem for a given n.

The vertices of the $n$-cycle carry the labels $1,\dots,n$ in order. A graph containing this cycle
is *complete* if every integer from $1$ to $T_n=n(n+1)/2$ is the label sum of a vertex set that
induces a connected subgraph. The paper proves that the bare cycle is incomplete for $n\ge8$
(Theorem 1) and that $\mathrm{mEC}(n)\le n/2-1$ (Proposition 1), and asks whether
$\mathrm{mEC}(n)=o(n)$. trureturing proved $\mathrm{mEC}(n)<\sqrt{2n+8}$
([the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing),
`Problems/marotti-needleman-2026-consecutive-cycle-sums.md`), leaving the exact value open.

**Result: $\mathrm{mEC}(n)=1$ for every $n\ge8$.** For each $n\ge8$ there is a $c$ with
$3\le c\le n-1$ such that the cycle plus the single chord $\{1,c\}$ is complete. The chord is
$c=33$ for $269\le n\le1039$, and for $n\ge1040$ one of $c=4\cdot4^a+1$ or
$c=8\cdot4^a+3\cdot2^a$, so $c\approx\sqrt n$. Witness sets are intervals and sets
$[1,i]\cup[i'+1,b]\cup[n-t+1,n]$ joined by the chord. No fixed chord works for all $n$. The lower
bound $\mathrm{mEC}(n)\ge1$ is the paper's Theorem 1. Its proof uses Dusart's explicit
prime-counting bounds and is cited, not reproved. The proof is in [`PROOF.md`](PROOF.md) and the
[preprint](paper.pdf).

## Lean theorems

All results are in
[`MarottiNeedlemanCycleCompletion.lean`](../../lean/Conjectures/MarottiNeedlemanCycleCompletion.lean)
and depend only on `propext`, `Classical.choice` and `Quot.sound`. `cycleGraph n` is the cycle on
`Fin n` (vertex `v` has label `v.val + 1`, `i` adjacent to `i + 1 mod n`). `IsSumComplete` and
`mEC` follow the paper's definitions: `mEC n` is the infimum of
`(G.edgeFinset \ (cycleGraph n).edgeFinset).card` over complete `G ≥ cycleGraph n`.

| Theorem | Statement |
|---|---|
| `single_chord_completes` | for `n ≥ 8` there is `c`, `3 ≤ c ≤ n - 1`, with `cycleGraph n ≤ chordGraph n c` complete |
| `chord_new_edge` | the chord `{1, c}` is the only edge of `chordGraph n c` outside the cycle |
| `mEC_le_one` | `mEC n ≤ 1` for `n ≥ 8` |
| `mEC_eq_one_iff` | for `n ≥ 8`, `mEC n = 1` iff the bare cycle is not complete |
| `mEC_eq_one_of_incomplete` | the bare cycle being incomplete gives `mEC n = 1` |
| `marotti_needleman_mEC_eq_one` | Theorem 1 of the paper, taken as a hypothesis, gives `mEC n = 1` for all `n ≥ 8` |
| `good_large`, `good_base` | every `n ≥ 1040`, resp. `8 ≤ n ≤ 1039`, has a completing chord |

The finite checks for $8\le n\le1039$ are Boolean certificates evaluated by `decide +kernel`.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in about
  11 s. It re-evaluates the Lean certificates, checks completeness exhaustively for
  $8\le n\le80$ and five larger $n$, checks the regime identities and the chain polynomials,
  checks the explicit witness sets by BFS, checks that the bare cycle is incomplete for
  $8\le n\le200$, and checks that each fixed chord $\{1,c\}$, $3\le c\le11$, fails for some
  $n<150$.
- For $n=2^j$ and $2^j-1$ ($6\le j\le22$), `verify.py` also checks an elementary witness that
  the bare cycle is incomplete. No elementary witness is known for general $n$.
