# Periodic points of the $\{213, 231\}$-avoiding stack-sorting map (Berlow Conj. 5.1, Zhang Conj. 4.2)

## Status

- **Problem:** K. Berlow, *Restricted stacks as functions*, *Discrete Math.* **344**(11) (2021) 112571, [arXiv:2008.01164](https://arxiv.org/abs/2008.01164), Conjecture 5.1: "The only periodic points of $s_{132,213}$ and $s_{231,213}$ are the identity and its reverse." O. Zhang, *The order of the (123,132)-avoiding stack sort*, *Enumer. Combin. Appl.* **5**:3 (2025) #S2R18, [doi:10.54550/ECA2025V5S3R18](https://doi.org/10.54550/ECA2025V5S3R18), [arXiv:2405.01854](https://arxiv.org/abs/2405.01854), restates it as Conjecture 4.2 for $(\sigma, \tau) = (213, 231), (132, 213), (231, 312)$. Zhang writes "inverse" where "reverse" is meant.
- **Outcome:** the $s_{213,231}$ half is **proved** for all $n \ge 1$. The periodic points of $s_{213,231}$ on $S_n$ are exactly $\mathrm{id}_n$ and $\mathrm{rev}_n$, and for $n \ge 2$ the map swaps them.
- **Scope:** the companion map $s_{132,213}$, and with it its complement $s_{231,312}$, is **not** covered and remains open. An exhaustive search, not part of this package, finds that its periodic points are $\{\mathrm{id}_n, \mathrm{rev}_n\}$ for $n \le 10$.
- **Lean 4 formalization:** [`lean/Conjectures/BerlowZhangStackSorting213231.lean`](../../lean/Conjectures/BerlowZhangStackSorting213231.lean). It uses Lean `v4.33.1` + Mathlib, the axioms `propext`, `Classical.choice` and `Quot.sound` only, and no `native_decide`.
- **Python verification:** [`verify.py`](verify.py), stdlib only.
- **Preprint:** [`paper.pdf`](paper.pdf), built from [`paper.tex`](paper.tex).

## Statement

The machine $s_T$ of Berlow and Cerbai–Claesson–Ferrari reads $\pi$ left to right. Each entry $x$ is pushed onto the stack $S$ if the stack $xS$, read top to bottom, avoids every pattern in $T$. Otherwise the top of $S$ is popped to the output and the test is repeated. At the end the stack is popped.

For $T = \{213, 231\}$ the push test is "$|S| \le 1$ or $x \notin (\min S, \max S)$". The proof uses three facts:
- $\mathrm{ext}(u)$, the number of entries of $u$ that are the minimum or maximum of their suffix, satisfies $\mathrm{ext}(s(\pi)) \ge \mathrm{ext}(\pi) + [\pi_1 \notin \{1, n\}]$.
- The last entry of $s(\pi)$ is $\pi_1$.
- The map commutes with the complement.

Together these force every element of a periodic orbit to start and end with $1$ or $n$. A direct argument then leaves only $\mathrm{id}_n$ and $\mathrm{rev}_n$. See [`PROOF.md`](PROOF.md).

## Lean definitions

The Lean conventions are:
- Permutations are lists with `IsPerm n π := π.Perm (List.range n)`, with values $0, \dots, n - 1$.
- `idPerm n = List.range n` and `revPerm n = (List.range n).reverse`.
- Stacks are lists with the top first.

The definitions are:
- `Avoids213 l` / `Avoids231 l`: no `[a, b, c] <+ l` with `b < a < c` / `c < a < b`.
- `Legal`: their conjunction.
- `sT P`: the literal machine for any decidable stack condition `P`.
- `s213_231 = sT Legal`.
- `ext`: counts entries that are extremal in their suffix.
- `complement n x = n - 1 - x`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `legal_cons_iff` | `Legal (x :: S) ↔ Legal S ∧ ¬ ∃ a ∈ S, ∃ c ∈ S, a < x ∧ x < c` |
| `legal_cons_iff_pushOK` | for legal `S`: `Legal (x :: S) ↔ S.length ≤ 1 ∨ ¬ (min S < x ∧ x < max S)` |
| `s213_231_eq_fast` | the literal machine equals the min/max machine |
| `s213_231_perm` | `IsPerm n π → IsPerm n (s213_231 π)` |
| `s213_231_getLast` | (F1) `(s213_231 π).getLast? = π.head?` |
| `stack_invariant` | (F2) after reading `b :: p` the stack is `X ++ [b]`, legal, entries `> b` increasing upward, entries `< b` decreasing upward |
| `s213_231_comp` | `s213_231 (π.map (complement n)) = (s213_231 π).map (complement n)` for entries `< n` |
| `ext_monovariant` | `ext π + (if π.head? = some 0 ∨ π.head? = some (n - 1) then 0 else 1) ≤ ext (s213_231 π)` |
| `s213_231_id`, `s213_231_rev` | `s213_231 (idPerm n) = revPerm n`, `s213_231 (revPerm n) = idPerm n` |
| `berlow_conjecture_5_1_213_231` | `1 ≤ n → IsPerm n π → ((∃ k, 0 < k ∧ s213_231^[k] π = π) ↔ π = idPerm n ∨ π = revPerm n)` |

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 2 s. It checks:
  - the literal machine against the min/max machine, (F1), (F2) and complement symmetry for $n \le 7$;
  - Lemma A for $n \le 8$;
  - $s(\mathrm{id}) = \mathrm{rev}$ and $s(\mathrm{rev}) = \mathrm{id}$ for $n \le 30$;
  - the periodic points for $n \le 8$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-29)

arXiv, Zenodo, GitHub and web searches found no resolution. MathDB lists the Berlow periodic-point conjecture as open. Zhang (2025) states it as open.
