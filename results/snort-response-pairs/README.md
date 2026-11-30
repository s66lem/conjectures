# Last-move strategies in Snort and the Wagner graph

## Status

- **Problem.** Ashmore, Austin, Davies, Dyer and Kellough ask whether response pairs covering every opening characterize opposable graphs. The discussion specifies that Red should need only Blue's most recent move. [INTEGERS 26 (2026), #G2, §3, Open Problem 1](https://doi.org/10.5281/zenodo.20931487) · [arXiv:2506.20669v1, Open Problem 3.2](https://arxiv.org/abs/2506.20669v1)
- **Outcome.** **Answered no.** On the Wagner graph $V_8$, Red wins by applying $(0\,2\,4\,6)(1\,7\,5\,3)$ after every blue move. The graph has no opposition. Every opposition does give a winning fixed reply.
- **Preprint.** Zenodo DOI pending. [Paper](paper.pdf) · [LaTeX source](paper.tex)
- **Audit.** [`AUDIT.md`](AUDIT.md) (independent read-only Sonnet audit: `PASS`).

## Summary of proof

A reply map $r$ wins if and only if it is injective, $r(x)\notin N[x]$ for every $x$, and $r(u)\in N[w]\iff r(w)\in N[u]$ for distinct $u,w$. Each condition is forced within the first two rounds. Together they ensure every prescribed reply stays legal. The involutive winning maps are exactly the oppositions.

On the Möbius ladder of order $4s$ for even $s\ge2$, take $r(i)=i+(-1)^i s$ modulo $4s$. Separating vertices by parity verifies the criterion. Four-cycles distinguish rim edges from rungs, so any opposition would have to be a rotation or reflection of the rim. Every involution of either form fixes a vertex or sends some vertex to a neighbor.

The finite enumeration finds no smaller counterexample and identifies every eight-vertex example with $V_8$. The disjoint union $P_3\sqcup K_3$ distinguishes the paper's opening-only definition of response pairs from a fixed reply strategy. [Complete proof and enumeration method](PROOF.md)

## Lean formalization

The module uses Lean 4.33.1 and Mathlib. The game is defined inductively from legal play. The parameter $m\ge0$ indexes ladders of order $8(m+1)$. All public theorems are in the namespace `SnortResponsePairs`. [Lean source](../../lean/Conjectures/SnortResponsePairs.lean)

- `SnortResponsePairs.isLastMoveStrategy_iff` gives the exact winning criterion.
- `SnortResponsePairs.involutive_strategy_iff` identifies the automorphism with the given reply map.
- `SnortResponsePairs.isOpposable_iff` states the corresponding existence equivalence.
- `SnortResponsePairs.ladder_response_is_strategy` and `SnortResponsePairs.ladder_not_opposable` prove the infinite family.
- `SnortResponsePairs.v8_response_is_strategy` and `SnortResponsePairs.v8_not_opposable` specialize to the Wagner graph.

## Computational verification

From the repository root, run `python -O -W error results/snort-response-pairs/verify.py`. The standard-library script checks legal play, the six-vertex example, the characterization on small labelled graphs, and minimality through eight vertices. [Verifier](verify.py)

