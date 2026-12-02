# Width and height of rank-2 bundles on $Z_k$ (Ballico–Gasparim–Rubilar, Question 19)

## Status

- **Problem:** E. Ballico, E. Gasparim and F. Rubilar, *25 open questions about vector bundles and their moduli*, Proyecciones **41** (2022), 405–437 ([arXiv:2106.06434](https://arxiv.org/abs/2106.06434)), Section 5, Question 19: for $Z_k=\mathrm{Tot}(\mathcal O_{\mathbb P^1}(-k))$, is every pair $(w,h)$ satisfying the bounds of Ballico–Gasparim–Köppe (Comm. Algebra **37** (2009), Cor. 2.18) the width and height of a rank-2 bundle?
- **Outcome:** **No**, for every $k\ge1$ and every splitting type $j\ge k+2$, and also when $j$ is not fixed. The realized set $\mathcal R(k,j)$ is determined exactly for all $k,j\ge1$. For $k=1$ this contradicts Ballico–Gasparim, Forum Math. **15** (2003), Theorem 0.2 ($j\ge3$) and Proposition 0.4 (iii)⇒(i) ($j\ge2$). Every value of $\chi=w+h$ between the sharp bounds is attained, and for $k\ge2$ the instanton charges are exactly $\{0,k-1,k\}\cup[2k-1,\infty)$ (the existence of intermediate $\chi$ values is listed as open in [arXiv:2503.16657](https://arxiv.org/abs/2503.16657)).
- **Lean 4 formalization:** [`lean/Conjectures/BallicoGasparimEulerRange.lean`](../../lean/Conjectures/BallicoGasparimEulerRange.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers all combinatorial statements; the geometric reduction is listed under Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Throughout $c_1(E)=0$ and $E|_\ell\cong\mathcal O(j)\oplus\mathcal O(-j)$. Let $f_k(d)=w_k(\mathcal O(d))=\sum_{u=1}^d\lfloor u/k\rfloor$, $h_k(\mathcal O(t))=\sum_{r\ge0}\max(-t-1-rk,0)$, $g_k(S)=f_k(\lceil S/2\rceil)+f_k(\lfloor S/2\rfloor)$, $H(k,j;m)=\sum_{i<m}(j-1-ik)$, and $w_{\min}(1)=1$, $w_{\min}(k)=0$ for $k\ge2$.

**Theorem 2.** For $k,j\ge1$: $(w,h)\in\mathcal R(k,j)$ iff $g_k(mk)\le w$ for some $m\ge1$ with $h\le H(k,j;m)$, and $w\le f_k(d)$ for some $0\le d\le j$ with $h_k(\mathcal O(k-d))\le h-(j-1)$. Each $h$-slice is the interval $[g_k(m_0k),f_k(d_0)]$ with $m_0$ least and $d_0$ largest as above.

**Theorem 3.** (1) The rectangle $[w_{\min}(k),f_k(j)]\times[j-1,h_k(\mathcal O(-j))]$ lies in $\mathcal R(k,j)$ iff $j\le k+1$; for $j\ge k+2$ the corners $(f_k(j),j-1)$ and $(w_{\min}(k),h_k(\mathcal O(-j)))$ are missing. (2) $\mathcal R(1,3)=\{(1,2),(2,2),(3,2),(2,3),(3,3),(4,3),(5,3),(6,3)\}$; on $Z_1$ the maximal height $j(j-1)/2$ is attained with width $<j(j+1)/2$ for all $j\ge2$. (3) For $h\ge1$, $(w,h)$ is realized for some $j$ iff $w_{\min}(k)\le w\le f_k(d)$ for some $d\ge0$ with $h_k(\mathcal O(-d))\le h$; so $(f_k(k+2),k+1)$ is never realized.

**Theorem 4.** Every integer $\chi\in[w_{\min}(k)+j-1,\,f_k(j)+h_k(\mathcal O(-j))]$ is $w+h$ for some $(w,h)\in\mathcal R(k,j)$; for $k\ge2$ and $j=nk$ the charges are $\{0,k-1,k\}\cup[2k-1,\infty)$.

## Proof outline

1. Theorem 1 of the paper reduces $(w_k(E),h_k(E))$ to $k$-admissible balancing sequences $(a_i,b_i)$ obtained by negative elementary transformations along $\ell$, with $h=h_k(\mathcal O(a_t))+h_k(\mathcal O(b_t))+\sum_{i<t}\max(-b_i-1,0)$ and $w=f_k(a_t)+f_k(b_t)-\sum_{i<t}\max(b_i+1,0)$; every sequence is realized.
2. Lemma 4.2: step identities and discrete convexity of $f_k$, $h_k(\mathcal O(t))=f_k(k-2-t)$, and $g_k(S+k)-g_k(S)\ge\lfloor(S-k)/2\rfloor+1$.
3. Lemma 6.1: tails starting at $b\ge-1$ have height $0$ and realize exactly an integer interval of widths (overlapping-interval argument).
4. Theorem 2 is proved for every state $(S+c+1,-c-1)$ by induction on $c$; the next step is chosen as $c^*=\min(c-k,\,h-c-h_k(\mathcal O(S+2k-e)))$ with $e$ the least $d$ with $w\le f_k(d)$.
5. Theorems 3 and 4 follow from Theorem 2 by monotonicity, a direct choice of $j$ for $\mathcal R_{\mathrm{all}}$, and a common width at adjacent heights for $\chi$.

## Scope

Formalized in Lean (namespace `BallicoGasparimEulerRange`, `k : ℤ` with `1 ≤ k` where needed). `R k j` is defined from Definition 5.1 and the formulas of Theorem 1; `Bal` is the equivalent recursive form.

| Declarations | Statement |
|---|---|
| `fw`, `hl`, `g`, `Hs`, `wMin` | $f_k(d)$ and $h_k(\mathcal O(t))$ as the sums of Lemma 4.2(1),(4); $g_k$; $H$; $w_{\min}(k)$. |
| `fw_of_nonpos`, `fw_nonneg`, `fw_succ`, `fw_sub_one`, `fw_of_lt`, `fw_add_k`, `fw_self`, `fw_mono`, `fw_convex`, `fw_closed` | Lemma 4.2(1)–(3) for $f_k$, including the closed form $(d+1)q-kq(q+1)/2$. |
| `g_le`, `g_mono`, `g_nonneg`, `g_of_le`, `g_self`, `g_two_mul`, `g_step`, `g_bridge`, `wMin_le_fw`, `wMin_bounds` | Properties of $g_k$; Lemma 4.2(5),(6); $g_k(k)=w_{\min}(k)$. |
| `hl_nonneg`, `hl_of_nonneg`, `hl_rec`, `hl_eq_zero`, `hl_pos`, `hl_eq_fw`, `hl_anti`, `hl_neg`, `hl_closed`, `hl_mul` | Lemma 4.2(4); $h_k(\mathcal O(t))=f_k(k-2-t)$; the closed form of $h_k(\mathcal O(-d))$. |
| `Hs_zero`, `Hs_one`, `Hs_succ`, `Hs_succ_right`, `Hs_closed`, `Hs_mono`, `Hs_nonpos`, `Hs_le_hl`, `exists_Hs_eq_hl`, `exists_min_arg` | $H(k,j;m)=m(j-1)-km(m-1)/2$ and the height-sum facts used in the proofs. |
| `chain_down`, `cover_children` | Covering an integer interval by a chain of overlapping intervals. |
| `IsAdmissible`, `seqWidth`, `seqHeight`, `Bal`, `bal_iff_seq`, `R`, `Rall`, `mem_R_iff_bal` | Definition 5.1, the formulas of Theorem 1, $\mathcal R(k,j)$, $\mathcal R_{\mathrm{all}}(k)$. |
| `tailLow`, `tailLow_near`, `tailLow_ge_g`, `tail_nec`, `tail_suff` | Lemma 6.1. |
| `nec_low`, `nec_up`, `suff_aux`, `bal_iff` | Theorem 2 for a general state $(S+c+1,-c-1)$. |
| `mem_R_iff_core`, `mem_R_iff`, `mem_R_iff_envelope`, `bgk_bounds`, `mem_R_between`, `R_zero` | Theorem 2 (existential and envelope forms); the BGK sharp bounds; slices are intervals; $\mathcal R(k,0)=\{(0,0)\}$. |
| `bottom_mem`, `split_mem`, `g_mul_lt_fw`, `max_height_widths`, `exists_nonsplit_max_height` | The extreme corners are realized; maximal height with non-maximal width for $j\ge k+1$. |
| `fw_succ_succ_lt`, `corner_top_not_mem`, `corner_left_not_mem`, `hl_gt_of_ge`, `rectangle_subset_iff`, `question19_negative` | Theorem 3(1): the negative answer to Question 19. |
| `fw_one`, `hl_one`, `bg2003_thm02_false`, `bg2003_prop04_false`, `bg2003_prop04_witness`, `R_one_three`, `R_two_four`, `R_three_six` | Theorem 3(2) and the exact sets $\mathcal R(1,3)$, $\mathcal R(2,4)$, $\mathcal R(3,6)$. |
| `mem_Rall_zero`, `mem_Rall_pos`, `unfixed_corner_not_mem`, `unfixed_corner_admissible` | Theorem 3(3). |
| `common_width`, `chi_complete`, `chi_max_mul`, `instanton_spectrum`, `instanton_gaps` | Theorem 4. |

Proved in `paper.tex` only: the cohomological expressions $h_k(E)=h^1(Z_k,E)$ and $w_k(E)=\dim H^0(Z_k\setminus\ell,E)/H^0(Z_k,E)$; Theorem 1 (that the invariants of every bundle are given by a $k$-admissible sequence and that every such sequence comes from a bundle); the identification of the split bundle's width with $f_k(j)$; the Čech block-matrix formula for $(w_k,h_k)$ of $E(j,p)$ and the explicit polynomial witnesses.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks Lemma 4.2 for $k\le25$, Lemma 6.1, Theorem 2 against direct enumeration of balancing sequences for $k\le8$, $j\le22$, Theorems 3 and 4, the general-state form used in Lean, and evaluates $(w_k,h_k)$ of explicit transition matrices by exact rank computations over $\mathbb Q$ (polynomial witnesses for every point of $\mathcal R(1,3)$, $\mathcal R(2,4)$, $\mathcal R(3,6)$ and 1500 random polynomials).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
