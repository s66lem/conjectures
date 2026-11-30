# Disproof of the Imrich–Kalinowski–Lehner–Pilśniak–Stawiski Conjecture 4.3

W. Imrich, R. Kalinowski, F. Lehner, M. Pilśniak and M. Stawiski, *Distinguishing finite and infinite trees of arbitrary cardinality*, *Ars Math. Contemp.*, [doi:10.26493/1855-3974.3485.2c5](https://doi.org/10.26493/1855-3974.3485.2c5), [arXiv:2506.14402v1](https://arxiv.org/abs/2506.14402), conjecture (Conjecture 4.3; Conjecture 10 on arXiv) that a tree $T$ is 2-distinguishable if and only if, for every vertex $w$ and neighbour $x$, $\mu(w,x)\le a(T_x)$ when the branch $T_x$ is finite and $\mu(w,x)\le 2^{|T_x|}$ when it is infinite.

The "if" direction is false. Let $Y$ have a root with $2^n$ pendant paths on $n$ vertices for every $n\ge1$, and join a new vertex $w$ to the roots of three copies of $Y$. The resulting countable tree satisfies the conjecture's condition at every vertex and neighbour. It is not 2-distinguishable: an infinite branch can have $a(Y)=2$, so three copies cannot all be distinguished.

The "only if" direction holds. More strongly, every 2-distinguishable tree satisfies $\mu(w,x)\le a(T_x)$ for all branches, finite or infinite (Lemma 1). Conversely, this condition suffices whenever $\mathrm{Aut}(T)$ fixes a vertex or leaves an edge invariant (Theorem 2). In particular, Conjecture 4.3 holds for finite trees.

## Verification and proof scope

- **Lean 4.** The [formal proof](../../lean/Conjectures/ImrichInfiniteTreeDistinguishing.lean) defines distinguishing sets, branches as components of $T-w$, $\mu$ as a cardinal count of neighbours with rooted-isomorphic branches, and $a(T_x)$ as the cardinality of the quotient of the distinguishing sets of $(T_x,x)$ by $\mathrm{Aut}(T_x,x)$. It constructs the counterexample, and `T_isTree`, `T_condition` and `T_not_two_dist` give `conjecture_4_3_false`. It also proves `lemma1_mu_le_a` for every acyclic graph, the "only if" direction `conjecture_only_if`, and Theorem 2 (`theorem2`, with the hypothesis that every automorphism fixes a vertex or leaves an edge invariant). The identity $a(Y)=2$ and the existence of an invariant centre in finite trees are proved only on paper.
- **Python.** The [standalone verifier](verify.py) checks Theorem 2 by brute force on all 95 trees with at most 9 vertices, and checks the Polat–Sabidussi product formula on every rooting. For truncations of the counterexample it checks $a(Y_N)=2$, $a(T_N,w)=0$ and the finite clause.
- **Paper.** The [proof](PROOF.md) and [preprint](paper.pdf) give the counterexample, Lemma 1 and Theorem 2.
