# Whirling noncrossing RG-words: proof of Joseph–Propp–Roby Conjecture 3.19

**Status:** Proved for $\mathrm{RG}_{nc}(n)$ and every $\mathrm{RG}_{nc}(n,k)$, for every whirling order. Formalized in Lean 4 in [`lean/Conjectures/JosephProppRobyWhirlingRGnc.lean`](../../lean/Conjectures/JosephProppRobyWhirlingRGnc.lean).

## Source

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between finite sets*, Discrete Math. Theor. Comput. Sci. 27:3 (2025), [arXiv:1711.02411v6](https://arxiv.org/abs/1711.02411), §3.3. In older arXiv versions this is Conjecture 5.18.

$\mathrm{RG}_{nc}(n)$ and $\mathrm{RG}_{nc}(n,k)$ are the restricted growth words of noncrossing partitions of $[n]$, in the second case with exactly $k$ blocks. The whirl $w_i$ repeatedly adds $1$ to $f(i)$, modulo $n$ or $k$ respectively, until the word is back in the family (Def. 2.3). For a permutation $\sigma$ of $\{2,\dots,n\}$, $w_\sigma=w_{\sigma(n)}\circ\cdots\circ w_{\sigma(2)}$.

> **Conjecture 3.19.** Fix $F$ to be either $\mathrm{RG}_{nc}(n)$ or $\mathrm{RG}_{nc}(n,k)$ for some $1\le k\le n$. Let $\sigma$ be a permutation of $\{2,3,\dots,n\}$. Under the action of $w_\sigma$ on $F$, $I_{21}-I_{n1}$ is $0$-mesic.

The paper proves the case $\mathrm{RG}_{nc}(n,k)$ with $\sigma=\mathrm{id}$ (Theorem 3.18). That proof needs $\sigma=\mathrm{id}$.

## Result

**Theorem.** For $n\ge2$, either family, and every order $\sigma$, every $w_\sigma$-orbit contains as many words with $f(2)=1$ as words with $f(n)=1$.

The proof rests on a Key Lemma. Read position $n+1$ as position $1$ and let $e_j(f)=[f(j)=f(j+1)]$. Whirling position $i$ turns "$i$ is in the block of $i-1$, or $\{i\}$ is a block" into "$i$ is in the block of $i+1$, or $\{i\}$ is a block", and the block count changes by the change of the singleton flag. A potential on one round of whirls (block count plus the bonds that carry a token) is therefore invariant. Over a full round it changes by $e_1-e_n$, so summing over an orbit gives the homomesy. Full proof: [`PROOF.md`](PROOF.md). Paper: [`paper.pdf`](paper.pdf).

## Lean theorems

Positions and labels are 0-indexed in Lean: the paper's $f(2)=1$ is `f ⟨1, _⟩ = 0` and $f(n)=1$ is `f ⟨n - 1, _⟩ = 0`. An order is `σ : Equiv.Perm (Fin (n - 1))`, which whirls positions `σ 0 + 1, …, σ (n - 2) + 1` in that order.

| Statement | Lean name |
|---|---|
| Families (Prop. 3.3, 3.15) | `IsRG`, `IsNoncrossing`, `RGnc`, `RGncK`, `mem_RGnc`, `mem_RGncK` |
| Literal whirl (Def. 2.3) and $w_\sigma$ | `whirlAt`, `whirl` |
| $w_i$ and $w_\sigma$ are bijections | `whirlAt_bijective_rgnc`, `whirlAt_bijective_rgnck`, `whirl_bijective_rgnc`, `whirl_bijective_rgnck` |
| Key Lemma (bond form) | `key_lemma_iff`, `key_lemma_rgnc`, `key_lemma_rgnck`, `key_lemma` |
| Block-count identity | `blocks_whirlAt` |
| Round potential invariance and boundary change | `Phi_step`, `Phi_round`, `Phi_boundary` |
| Conjecture 3.19, $w_\sigma^L f=f$ | `joseph_propp_roby_conjecture_3_19_rgnc`, `joseph_propp_roby_conjecture_3_19_rgnck` |
| Conjecture 3.19 on the orbit as a set, with `minimalPeriod` | `joseph_propp_roby_conjecture_3_19_rgnc_orbit`, `joseph_propp_roby_conjecture_3_19_rgnck_orbit` |

The `RGncK` theorems hold for every `k` (the family is empty when `k = 0` or `k > n`). The Lean file uses only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Verification

`python -O -W error verify.py` (stdlib only, about 10 s) implements Definition 2.3 literally and checks the following:

- the family sizes (Catalan and Narayana numbers);
- the Key Lemma and the block-count identity, exhaustively for $n\le8$ and every family;
- invariance of the round potential and its boundary change, for $n\le6$ and every order;
- Conjecture 3.19 and bijectivity on every orbit, for every order with $n\le6$ and for random orders with $n=7,8$.
