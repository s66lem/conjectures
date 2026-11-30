# Disproof of Pereira–Campos Conjecture 3.1 on LP0-snarks (*Ars Math. Contemp.* 25 (2025) #P3.01)

## Status

- **Conjecture:** Conjecture 3.1 of A. A. Pereira and C. N. Campos, *The domination and independent domination
  numbers of some families of snarks*, Ars Math. Contemp. 25 (2025) #P3.01 (AMC 3285,
  doi:10.26493/1855-3974.3285.dc4): every LP0-snark $G$ with $7k + \sigma$ vertices, $0 < \sigma \le \lfloor k/3 \rfloor$,
  satisfies $\gamma(G) = 2k - \mu$, where $\mu$ is the maximum number of disjoint copies of $G_T^3$.
- **Outcome:** **Disproved** by an infinite family. For every $j \ge 1$ there is an LP0-snark with $k = 6j + 7$,
  $\sigma = 1$, $n = 42j + 50$ and an independent dominating set of size $11j + 13 = 2k - (j+1)$. Since
  $50\mu \le n$ under any reading of $G_T^3$, $2k - \mu - \gamma \ge \lceil 4j/25 \rceil$, which is unbounded.
  Smallest case: $k = 13$, $n = 92$, $\gamma = i = 24 < 25 \le 26 - \mu$.
- **Lean 4 formalization:**
  [`lean/Conjectures/PereiraCamposLP0SnarkDomination.lean`](../../lean/Conjectures/PereiraCamposLP0SnarkDomination.lean)
  (all $j \ge 1$, standard axioms only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Summary of proof

- $G_j$: $k = 6j + 7$ Petersen-minus-$P_3$ blocks in a cycle with parallel links; central graph $K_2$ on
  $\{w_{2m}, w_{2m+1}\}$ ($m \le 3j + 1$) and one $K_{1,3}$ on the last three blocks.
- Each block forces the two link pairs at its ends to have opposite "monochromatic" status, so an odd number of
  blocks admits no 3-edge-colouring. Every edge lies on a cycle, so $G_j$ is a snark.
- Blocks take $\{w\}$, $\{u, v\}$, $\{x, y\}$ by index mod 3 (block $k-1$: $\{x, y\}$), plus one $w$ per $K_2$ pair of
  type $(uv, xy)$ and the link vertex: an independent dominating set of size $11j + 13$.

## Lean theorems

| Theorem | Content |
| --- | --- |
| `block_is_petersen_minus_path` | the block plus the path $p\,q\,r$ is $K(5,2)$ |
| `block_monochromatic_parity` | exactly one link pair of a block is monochromatic |
| `lp0Snark_cubic`, `lp0Snark_connected`, `lp0Snark_bridgeless` | structure of $G_j$, all $j$ |
| `lp0Snark_not_threeEdgeColorable`, `lp0Snark_isSnark` | $G_j$ is a snark |
| `central_isLP0`, `lp0Snark_isLP0Snark` | the central graph satisfies the LP0 conditions |
| `lp0Snark_domSet` | independent dominating set of size $11j + 13$ |
| `pereira_campos_mu_bound` | disjoint 50-vertex copies: $50\mu \le 7k + 1$ |
| `pereira_campos_conjecture_3_1_false_infinite` | $\gamma + \lfloor (4j+24)/25 \rfloor \le 2k - \mu$ for all $50\mu \le 7k+1$ |
| `pereira_campos_conjecture_3_1_false_packing` | same, for $\mu$ realised by disjoint 50-vertex sets |
| `pereira_campos_conjecture_3_1_false_n92` | $k = 13$: $\gamma \le 24 < 25 \le 26 - \mu$ |

## Files

- [`PROOF.md`](PROOF.md): full argument.
- [`verify.py`](verify.py): stdlib-only checks (Petersen isomorphism, block lemma, snark properties for
  $j \le 6$, dominating set, gap bound for $j \le 2000$, exact $\gamma(G_1) = i(G_1) = 24$).
  Run `python -O -W error verify.py`.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
