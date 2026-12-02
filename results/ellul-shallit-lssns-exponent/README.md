# Longest shortest string outside a binary regular language: exponent 1/2

## Status

- **Problem:** K. Ellul, B. Krawetz, J. Shallit and M.-w. Wang, *Regular expressions: new results and open problems*, J. Autom. Lang. Comb. 10 (2005), 407–437, Open Problem 6: for $h(n)=\max_{|\mathrm{alph}(E)|=n}\mathrm{lssns}(E)$ over $\{0,1\}$, find a closed form or better bounds than $2^{n/75}<h(n)\le 2^n$.
- **Outcome:** Exponent resolved. $\lim_{n\to\infty}\log_2 h(n)/n=\lim_{n\to\infty}\log_2 h_1(n)/n=1/2$, also for every fixed alphabet with at least two letters. No closed form for finite $n$.
- **Credit:** the upper bound is the RE-to-DFA bound of O. Martynova and A. Okhotin, [arXiv:2504.20555](https://arxiv.org/abs/2504.20555) (2025), Theorem 1; the paper gives a self-contained version of their argument for $\{0,1\}$. The lower-bound construction is new.
- **Lean 4 formalization:** [`lean/Conjectures/EllulShallitLssnsExponent.lean`](../../lean/Conjectures/EllulShallitLssnsExponent.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the definitions, the construction with its width bound, the combinatorial lemmas and the counting of the upper bound; the singleton-complement theorem and the Glushkov/Landau inputs are paper-only. See Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

$\mathrm{lssns}(E)$ is the length of a shortest word outside $L(E)$ ($0$ if $L(E)=\{0,1\}^*$); $|\mathrm{alph}(E)|$ counts symbol occurrences. $h_1(n)$ is the largest $|W|$ with $\{0,1\}^*\setminus L(E)=\{W\}$ for some $E$ of width $n$, so $h_1\le h$.

**Main Theorem.**
$$\frac n2-\Big(\frac14+o(1)\Big)\frac{n\log_2\log_2 n}{\log_2 n}\le\log_2 h_1(n)\le\log_2 h(n)\le\frac n2+\Big(\frac{\log_2 e}{2\sqrt2}+o(1)\Big)\sqrt{n\ln n}.$$

## Proof outline

1. **Upper bound.** The Glushkov automaton has states $\{q_0\}\sqcup Q_0\sqcup Q_1$ with $a$-transitions into $Q_a$. Reachable subsets number at most $1+2^{n_0}+2^{n_1}$, and also at most $(1+2^{n_0})U$ where $U$ bounds the sets on a unary trajectory. A unary trajectory on $m$ states satisfies $R_k\subseteq R_{k+P}$ for $k\ge10m^3$ with $P\le g(m)$ (Landau's function), so $U\le10m^3+(m+1)g(m)$. Balancing gives $2^{n/2+O(\sqrt{n\log n})}$ reachable subsets, and a shortest rejected word is shorter than that.
2. **Lower bound.** Words $W_{b,s}=\#1B_01\#\cdots\#1B_{M^s-1}1\#$ list a least-significant-first base-$M$ counter whose digits are the $M=\binom b{b/2}$ words of length $b$ and weight $b/2$; $\#=0^{b+1}$.
3. $E(b,s,(m_i))$ rejects exactly $W_{b,s}$: syntax checks; CRT checks $|C_t|/b\equiv s$ modulo moduli of $\mathrm{lcm}>s$ (forcing $|C_t|\ge sb$); and one transition checker $\Sigma^*(A_{\mathrm{delim}}+A_{\mathrm{carry0}}+A_{\mathrm{carry1}})\Sigma^{sb+2}1\Sigma^*$. Every branch only forbids a `1` at distance $L$, so one copy of $\Sigma^{sb+2}$ serves all checks; equal weights turn the one-sided zero constraints into equalities (Lemma 5).
4. Width $2sb+O(n/\log n)$ with $b\approx\log_2 n$, so $\log_2|W_{b,s}|\ge s\log_2 M\ge n/2-o(n)$.

## Scope

Formalized in Lean (namespace `EllulShallitLssnsExponent`):

| Declaration | Statement |
|---|---|
| `RE`, `alphaWidth`, `exprSize`, `alphaWidth_le_exprSize`, `alphaWidth_zero`, `alphaWidth_one`, `alphaWidth_char`, `alphaWidth_add`, `alphaWidth_mul`, `alphaWidth_star` | Binary regular expressions (Mathlib `RegularExpression Bool`), alphabetic width and total size. |
| `mem_char`, `mem_add`, `mem_mul`, `mem_one`, `not_mem_zero`, `mem_star` | Membership in the language of each constructor. |
| `lit`, `mem_lit`, `alphaWidth_lit`, `anyC`, `mem_anyC`, `alphaWidth_anyC`, `rep`, `alphaWidth_rep`, `mem_rep_anyC`, `opt`, `alphaWidth_opt`, `mem_opt`, `mem_rep_opt_anyC`, `allC`, `alphaWidth_allC`, `mem_allC` | Words, $\Sigma$, $r^n$, $r^?$, $\Sigma^*$: exact languages ($\Sigma^n$ = length $n$, $(\Sigma^?)^n$ = length $\le n$) and widths. |
| `sumL`, `mem_sumL`, `alphaWidth_sumL`, `alphaWidth_sumL_le`, `sumW`, `mem_sumW`, `alphaWidth_sumW_le` | Finite unions of expressions and of words. |
| `factorR`, `mem_factorR`, `alphaWidth_factorR`, `gapR`, `mem_gapR`, `alphaWidth_gapR`, `gapR_add` | $\Sigma^*X\Sigma^*$ and the checker $\Sigma^*A\Sigma^g1\Sigma^*$; its branches share one $\Sigma^g$ (width $|A|+2g+5$). |
| `lssns`, `lssns_eq_zero`, `lssns_spec`, `lssns_of_singleton`, `h`, `h1`, `h1_le_h`, `h_le_of_forall`, `le_h1_of_witness` | $\mathrm{lssns}$, $h$, $h_1$; a singleton complement $\{W\}$ gives $\mathrm{lssns}=|W|$. |
| `pad`, `alphaWidth_pad`, `matches_pad` | Lemma 6(2): padding with `+ 0`. |
| `count_le_of_zeros`, `eq_of_zeros_of_count` | Lemma 5: equal weight and one-sided zero constraints force equality. |
| `digit`, `succ_div_eq`, `digit_succ_idx`, `digit_succ`, `digit_lt`, `block_step` | Carry rule of the least-significant-first counter; one counter step at the block level (Step 5 of Theorem 2). |
| `lcmList`, `lcmList_dvd`, `le_of_modEq_lcmList` | Step 3 of Theorem 2: congruences modulo moduli of $\mathrm{lcm}>s$ force $s\le s_t$. |
| `allWords`, `mem_allWords`, `length_allWords`, `length_filter_allWords`, `wts`, `Mb`, `Mb_eq_choose`, `Mb_pos`, `mem_wts`, `gw`, `gw_mem`, `length_gw`, `count_gw` | The sub-block alphabet $S_{b,b/2}$ in lexicographic order; $M=\binom b{b/2}$. |
| `delim`, `piW`, `sigW`, `oneZ`, `block`, `Wd`, `length_flatMap_const`, `length_block`, `length_Wd` | The counter word; $\lvert W_{b,s}\rvert=M^s(sb+b+3)+b+1$. |
| `Rrem`, `E1a`, `E1b`, `E1c`, `E1d`, `Sbar`, `E1e`, `Elen`, `gLast`, `Estart`, `Eend1`, `Eend2`, `Adelim`, `Acarry0`, `zeroPos`, `Acarry1`, `Estep`, `Elower` | The expression $E(b,s,(m_i))$, component by component. |
| `Omega`, `alphaWidth_sumW_wts`, `length_piW`, `length_sigW`, `alphaWidth_E1a`, `alphaWidth_E1b`, `alphaWidth_E1e`, `alphaWidth_Rrem`, `alphaWidth_Elen`, `alphaWidth_Acarry1`, `alphaWidth_Estep`, `alphaWidth_Elower`, `false_mem_Elower` | Lemma 6(1) with explicit constants: $\lvert\mathrm{alph}(E)\rvert\le 2sb+\Omega(b,(m_i))$; $0\in L(E)$. |
| `SingletonComplementStatement`, `two_pow_le_mul_Mb`, `block_choice`, `rate_arith`, `lcmList_pair`, `moduli_pair_ge`, `Omega_pair`, `lower_rate`, `lower_rate_real` | Block width $b=2^{2N+2}$ with $2^{b-c}\le M$; moduli $q,q+1$ ($q=\lfloor\sqrt n\rfloor+2$) with $\mathrm{lcm}=q(q+1)$; the exponent arithmetic. Assuming Theorem 2 (stated as a predicate on the Lean `Elower` and `Wd`): for all large $n$ an expression of width exactly $n$ with singleton complement $\{W\}$ and $(1/2-\varepsilon)n\le\log_2\lvert W\rvert$. |
| `stepSet`, `runSet`, `runSet_append`, `exists_short_reject`, `runSet_subset_class` | Subset construction; pigeonhole: some rejected word is shorter than any family containing all reachable subsets. |
| `exists_reach_family_trivial`, `exists_reach_family_unary`, `exists_traj_family`, `balance_sq`, `short_reject_sq` | For NFAs with $a$-transitions into $Q_a$: the counts $1+2^{n_0}+2^{n_1}$ and $(1+2^{n_0})U$; at most $K+P(m+1)$ sets on a trajectory with $X_k\subseteq X_{k+P}$ ($k\ge K$); $\min(A,B)^2\le9\cdot2^{n_0+n_1+2d}$; combined: a rejected word with $\lvert w\rvert^2<9\cdot2^{n+2d}$. |

Proved in `paper.tex` and checked by `verify.py` only: Theorem 2 (the complement of $L(E(b,s,(m_i)))$ is $\{W_{b,s}\}$), used in Lean as the hypothesis `SingletonComplementStatement`; the Glushkov construction; the existence of a period $P\le g(m)$ after $10m^3$ steps in Lemma 3 (Schur's lemma and the component analysis); Landau's asymptotics $\ln g(m)\sim\sqrt{m\ln m}$; the sharper second-order terms, the prime-moduli choice and the Chebyshev bound $\vartheta(x)>x/2$; the extension to larger alphabets. Hence the limit $\log_2 h(n)/n\to1/2$ itself is not a Lean theorem.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` builds Glushkov automata for $E(b,s,(m_i))$ and determines its complement exactly (product automaton, acyclicity, path count) for $(b,s)\in\{(4,1),(4,2),(4,3),(6,1)\}$ with prime and composite moduli and both the revolving-door and the lexicographic (Lean) enumeration; checks the paper's width accounting and the Lean bound $2sb+\Omega$; the carry rule, Lemma 5, $M=\binom b{b/2}$; the reachable-subset counts, trajectory count and balancing inequality on random partitioned NFAs; the Lean parameter choice of `lower_rate` with exact integers; Lemma 3 on extremal and random unary automata; the central binomial and Chebyshev bounds.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
