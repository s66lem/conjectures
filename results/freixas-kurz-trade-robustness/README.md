# Trade robustness of complete simple games (Freixas, Freixas and Kurz, Section 8)

## Status

- **Source:** J. Freixas, M. Freixas and S. Kurz, *On the characterization of weighted simple games*, Theory and Decision 83 (2017) 469–498, [arXiv:1603.00329](https://arxiv.org/abs/1603.00329) (v2 title: *Characterization of threshold functions: state of the art, some new contributions and open problems*), Section 8. Catalog entry `ARXC-30163`.
- **Question 8.5:** for which numbers $t$ of voter types is there, for every $k\ge2$, a complete simple game with $t$ types that is $k$-trade robust but not $(k+1)$-trade robust? The previous record is $t=9$ (Gvozdeva and Slinko, Math. Soc. Sci. 61 (2011), as cited in Section 7 of the source).
- **Outcome:** answered positively for every $t\ge5$ (Theorem A). Also: four-type games with an exact gap $3$ at $(r,t)=(3,4)$ and $4$ at $(4,4)$ (Theorem B), a proof of Lemma 8.3 (stated without proof in the source), a reduction of trades to partial-sum inequalities (Theorem C) and a planar separation theorem (Theorem D). Question 8.5 for $t\le4$, the Table 3 entries in the sense of "some $m$", Questions 8.1, 8.2, 8.6 and the necessity half of Conjecture 8.4 remain open.
- **Lean 4 formalization:** [`lean/Conjectures/FreixasKurzTradeRobustness.lean`](../../lean/Conjectures/FreixasKurzTradeRobustness.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers Theorems A and B and Lemma 8.3; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statements

A complete simple game on $\bar n\in\mathbb Z_{>0}^t$ is a partition $\Lambda(\bar n)=\prod_c\{0,\dots,n_c\}=\mathcal W\sqcup\mathcal L$ into nonempty sets with $\mathcal W$ an upper set for shift dominance $x\succeq y\iff S_c(x)\ge S_c(y)$ for all $c$, where $S_c(x)=\sum_{i\le c}x_i$. A trade of length $j$ is $x^{(1)},\dots,x^{(j)}\in\mathcal W$, $y^{(1)},\dots,y^{(j)}\in\mathcal L$ with $\sum x^{(i)}=\sum y^{(i)}$; $k$-trade robust means no trade of length $1\le j\le k$.

**Theorem A.** For every $t\ge5$ and $k\ge2$ there is a complete simple game with exactly $t$ distinct types that is $k$-trade robust and not $(k+1)$-trade robust (hence not weighted). Exact gap $2$ occurs for all $t\ge3$, gaps $3$ and $4$ for all $t\ge4$.

**Theorem B.** On $\bar n=(3,4,3,4)$, $\mathcal W=\{12x_1+9x_2+8x_3+7x_4>88\}\cup\{(2,3,2,3)\}$ has $r=3$, $t=4$ and is $3$- but not $4$-trade robust. On $\bar n=(4,5,4,5)$, $\mathcal W=\{20x_1+16x_2+15x_3+13x_4>205\}\cup\{(3,3,3,4)\}$ has $r=4$, $t=4$ and is $4$- but not $5$-trade robust.

**Lemma 8.3 (source).** The families $\mathcal M_1$, $\mathcal M_2$ (all $k_1,k_2,k_3,l\ge0$) are $2$-trade robust and not $3$-trade robust.

## Proof outline

1. **Five-type family.** For $m\ge2$, $M=2m+3$, $\bar n=(m,m+1,m+1,m+1,1)$, $w=(M(m+1),Mm+1,Mm,M(m-1)+1,m+1)$, $S=Mm(m+1)+m+1$: the hyperplane $w\cdot x=S$ meets the box in exactly $a_1,a_2,a_3,b_1,b_2$ (split $w\cdot x-S=ME_0+E_1$ with $|E_1|<M$). With $\mathcal W=\{w\cdot x>S\}\cup\{a_1,a_2,a_3\}$, $a_1+a_2+ma_3=(m+1)b_1+b_2$, and every trade lies on the hyperplane, where $x_3+x_5$ equals $1$ on losing points and $(m+2)x_5$ on winning points, so trades have length $\ge m+2$.
2. **Adding a type.** A new single voter as vetoer ($y=1$ and $x\in\mathcal W$) or passer ($y=1$ or $x\in\mathcal W$) preserves completeness and the set of trade lengths; one of the two keeps the new pair of types distinct whenever the game has a trade. These are the one-bit steps of the binary-prefix lifting.
3. **Theorem B.** Each hyperplane meets the box in an interior point $p^*$ and four vertices with $4p^*=\sum v_i$ (resp. $5p^*=v_1+2v_2+v_3+v_4$); the last coordinate gives $3j\in4\mathbb N$ (resp. $4j\in5\mathbb N$).
4. **Lemma 8.3.** Explicit $3$-trades $3m^{(1)}=y_1+y_2+y_3$; $2$-trade robustness is a finite disjunction of linear integer systems in the coordinates and parameters.
5. **Theorems C and D** (paper only): potential-function lifting from partial-sum inequalities to exact trades; Kirchberger, Pick and a pigeonhole argument on $r_y=py\bmod q$ in primitive-edge lattice triangles.

## Scope

Formalized in Lean (namespace `FreixasKurzTradeRobustness`):

| Declaration | Statement |
|---|---|
| `psum`, `Dominates`, `InBox`, `SimpleGame`, `IsComplete`, `TypesDistinct`, `HasTrade`, `TradeRobust`, `dot`, `IsWeighted`, `ExactGap`, `ofRows` | Partial sums, shift dominance, the box $\Lambda(\bar n)$, complete simple games, distinct consecutive types (a winning vector turns losing when one voter moves from type $c$ to $c+1$), trades, $k$-trade robustness, weighted games (real weights and quota), exact gaps, games given by rows. |
| `dot_sum`, `tradeRobust_of_weighted`, `not_weighted_of_not_tradeRobust`, `not_weighted_of_exactGap`, `tradeRobust_mono`, `not_hasTrade_one`, `tradeRobust_of_forall`, `trade_on_slice` | Weighted games are $k$-trade robust for every $k$; trades between $\{w\cdot x\ge S\}$ and $\{w\cdot x\le S\}$ lie on $w\cdot x=S$. |
| `psum_eq_add`, `eq_of_psum_eq`, `dotP`, `dotP_le_of_dominates`, `eq_of_dominates_of_dotP_eq`, `upper_of_threshold`, `dominates_trans`, `ofRows_isComplete` | Abel summation form of the weight, strict monotonicity under dominance, threshold-plus-hyperplane sets are upper sets. |
| `dot_five`, `psum_five`, `nA`, `wA`, `SA`, `dA`, `aOne`, `aTwo`, `aThree`, `bOne`, `bTwo`, `gameA`, `wA_eq_dotP`, `dA_pos`, `dot_aOne`, `dot_aTwo`, `dot_aThree`, `dot_bOne`, `dot_bTwo` | The game $G_{5,m}$, its weights, quota and the five hyperplane points. |
| `sliceA_int`, `eq_five`, `sliceA` | The hyperplane meets $\Lambda(\bar n)$ in exactly five points. |
| `gameA_W_ge`, `gameA_L_le`, `gameA_lose_of_lt`, `gameA_bOne_lose`, `gameA_bTwo_lose`, `gameA_isComplete`, `gameA_typesDistinct`, `gameA_tradeRobust`, `gameA_hasTrade`, `gameA_exactGap` | $G_{5,m}$ ($m\ge2$) is a complete simple game with five distinct types, $(m+1)$-trade robust and not $(m+2)$-trade robust. |
| `psum_head`, `psum_succ_tail`, `inBox_tail`, `inBox_cons`, `dominates_head`, `dominates_tail`, `vetoLift`, `passLift`, `vetoLift_W`, `passLift_W` | The veto and passer lifts adding one voter type. |
| `vetoLift_isComplete`, `passLift_isComplete`, `typesDistinct_of_cons`, `vetoLift_typesDistinct`, `passLift_typesDistinct`, `hasTrade_vetoLift_iff`, `hasTrade_passLift_iff`, `tradeRobust_vetoLift_iff`, `tradeRobust_passLift_iff`, `liftable_of_hasTrade` | Both lifts are complete, have the same trades as the original game, and one of them keeps all types distinct. |
| `exists_exactGap_succ`, `exists_exactGap_of_le` | An exact gap $k$ on $t_0\ge1$ types gives one on every $t\ge t_0$. |
| `dot_four`, `psum_four`, `dominates_four`, `fun_eq_iff_four`, `exists_fin_three_iff`, `exists_fin_four_iff` | Coordinate forms for four types. |
| `nB34`, `wB34`, `dB34`, `pB34`, `vB34`, `rowsB34`, `gameB34`, `dot_wB34`, `wB34_eq_dotP`, `gameB34_W_iff`, `rowsB34_iff`, `rowsB34_nat`, `sliceB34_nat`, `gameB34_shiftMinimal` | The $(r,t)=(3,4)$ game; its winning set is the upper closure of the three pairwise incomparable rows $\mathcal M_{(3,4)}$. |
| `gameB34_W_ge`, `gameB34_L_le`, `gameB34_isComplete`, `gameB34_typesDistinct`, `gameB34_tradeRobust`, `pB34_box`, `gameB34_hasTrade`, `gameB34_exactGap` | It is $3$-trade robust and not $4$-trade robust. |
| `nB44`, `wB44`, `dB44`, `pB44`, `vB44`, `rowsB44`, `gameB44`, `dot_wB44`, `wB44_eq_dotP`, `gameB44_W_iff`, `rowsB44_iff`, `rowsB44Prop`, `rowsB44_nat0`, `rowsB44_nat1`, `rowsB44_nat2`, `rowsB44_nat3`, `rowsB44_nat4`, `rowsB44_nat`, `sliceB44_nat`, `gameB44_shiftMinimal` | The $(r,t)=(4,4)$ game with the four rows $\mathcal M_{(4,4)}$. |
| `gameB44_W_ge`, `gameB44_L_le`, `gameB44_isComplete`, `gameB44_typesDistinct`, `gameB44_tradeRobust`, `pB44_box`, `gameB44_hasTrade`, `gameB44_exactGap` | It is $4$-trade robust and not $5$-trade robust. |
| `psum_three`, `dominates_three`, `vec3_pos`, `typesDistinct_three` | Coordinate forms for three types. |
| `nM1`, `rowsM1`, `gameM1`, `gameM1_W_iff`, `gameM1_box_iff`, `gameM1_W_vec`, `gameM1_box_vec`, `gameM1_isComplete`, `gameM1_typesDistinct`, `gameM1_rows_incomparable`, `gameM1_tradeRobust`, `gameM1_hasTrade`, `lemma_8_3_first` | Lemma 8.3 for $\mathcal M_1$, all $k_1,k_2,k_3,l$. |
| `nM2`, `rowsM2`, `gameM2`, `gameM2_W_iff`, `gameM2_box_iff`, `gameM2_W_vec`, `gameM2_box_vec`, `gameM2_isComplete`, `gameM2_typesDistinct`, `gameM2_rows_incomparable`, `gameM2_tradeRobust`, `gameM2_hasTrade`, `lemma_8_3_second` | Lemma 8.3 for $\mathcal M_2$, all $k_1,k_2,l$. |
| `exactGap_two_of_three_le`, `question_8_5_answer`, `exactGap_three_four_of_four_le` | Theorem A and the corollaries for $k=2$ ($t\ge3$) and $k=3,4$ ($t\ge4$). |

Proved in `paper.tex` and checked by `verify.py` only: Theorem C (dominance-to-exact trade reduction), Theorem D (planar lattice separation, including the use of Kirchberger's and Pick's theorems), and the cap-vector description of shift-maximal losing vectors for $r=2$. The multi-bit binary-prefix lift of the source notes is replaced in Lean by iterating the one-bit veto and passer lifts.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` enumerates the hyperplane slices of $G_{5,m}$ ($2\le m\le6$) and of both Theorem B games, checks completeness, shift-minimal rows, type witnesses and trades, absence of shorter trades on the slices, the Theorem C lifting on 200 random instances and against brute force on 60 games, the Theorem D pigeonhole trade for odd $q\le51$, Lemma 8.3 for $0\le l,k_i\le3$ (with brute-force $2$-trade robustness for small parameters), and the veto/passer lifts of $\mathcal M_1$ to $t=5$ and $G_{5,2}$ to $t=6$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
