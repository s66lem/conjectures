# Whirling $m$-surjections: proof of Joseph–Propp–Roby Conjecture 2.11

**Status:** Proved for all $m,n,k\ge1$ and for every whirling order. Formalized in Lean 4 in [`lean/Conjectures/JosephProppRobyWhirlingSurjections.lean`](../../lean/Conjectures/JosephProppRobyWhirlingSurjections.lean).

## Source

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between finite sets*, Discrete Math. Theor. Comput. Sci. 27:3 (2025), [arXiv:1711.02411](https://arxiv.org/abs/1711.02411).

$\mathrm{Sur}_m(n,k)$ is the set of $f:[n]\to[k]$ with $\#f^{-1}(j)\ge m$ for all $j$. The whirl $w_i$ repeatedly adds $1$ (mod $k$) to $f(i)$ until the result is back in $\mathrm{Sur}_m(n,k)$ (Def. 2.3), and $w=w_n\circ\cdots\circ w_1$ (Def. 2.6). The statistic is $\eta_j(f)=\#f^{-1}(\{j\})$ (Def. 2.9).

> **Conjecture 2.11.** Let $F=\mathrm{Sur}_m(n,k)$ for positive integers $m,n,k$. Then under the action of $w$ on $F$, $\eta_j$ is $n/k$-mesic for any $j\in[k]$.

The paper proves $m=1$ (Theorem 2.10) and reports computer checks for $n\le10$.

## Result

**Theorem.** Let $\sigma$ be any ordering of $[n]$ and $w_\sigma=w_{\sigma(n)}\circ\cdots\circ w_{\sigma(1)}$. Then every $w_\sigma$-orbit $O$ of $\mathrm{Sur}_m(n,k)$ satisfies $k\sum_{f\in O}\eta_j(f)=n|O|$ for every $j$. In particular $|O|$ is a multiple of $k/\gcd(n,k)$.

The proof reads the whirling process as a single sequence $a_t$ of values. Lemma 1 shows that a whirl either leaves the function unchanged (a *stop*) or increments one value by $1$. Fix $i$. A potential $\Psi=\max(0,m-\mu)$ is defined on the length-$n$ window of $a$. Here $\mu$ is the fewest deletions needed to put every $i+1$ before every $i$. One step changes $\Psi$ by $[i\text{-stop}]-[(i+1)\text{-stop}]$. Telescoping over a period shows that $i$-stops and $(i+1)$-stops are equinumerous. A counting identity then shows that $i$ and $i+1$ occur equally often over each orbit. Full proof: [`PROOF.md`](PROOF.md). Paper: [`paper.pdf`](paper.pdf).

## Lean theorems

| Statement | Lean name |
|---|---|
| Lemma 1: literal Def. 2.3 equals the closed form on $\mathrm{Sur}_m(n,k)$ | `whirlAtPaper_eq`, `whirlPaper_eq` |
| $w_\sigma$ is a bijection of $\mathrm{Sur}_m(n,k)$ | `whirl_bijective` |
| One-step potential change (five cases) | `psi_one_step`, `psi_step_readVal` |
| Stop counts balance over a period | `stoplight_balance` |
| Occurrence counts balance over a period | `occurrence_balance` |
| $k\sum_{r<L}\eta_j(w_\sigma^r f)=nL$ whenever $w_\sigma^L f=f$ | `joseph_propp_roby_conjecture_2_11_general` |
| Orbit average of $\eta_j$ is $n/k$ (any order) | `joseph_propp_roby_conjecture_2_11_orbit` |
| Conjecture 2.11 (left-to-right order) | `joseph_propp_roby_conjecture_2_11` |
| $k/\gcd(n,k)$ divides every orbit length | `orbit_length_dvd` |

The Lean file uses only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Verification

`python -O -W error verify.py` (stdlib only, about 30 s) runs two kinds of checks. First, it checks the five-case word lemma on every $\{a,b\}$-word with at least $m$ of each letter, for $m\le3$ and length up to $2m+7$. Second, it enumerates all orbits for $m\le3$, $k\le4$, $mk\le n\le mk+3$ and $k^n\le2\cdot10^4$, using the literal Definition 2.3. It tries every whirling order when $k^n\le300$ and $n\le5$, and two orders otherwise. Each orbit is checked for Lemma 1, rule (R), the potential identity, both balances, homomesy and orbit-size divisibility.
