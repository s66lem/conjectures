# Proof of the Joseph–Propp–Roby piecewise-linear toggling conjecture

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between finite
sets*, Discrete Math. Theor. Comput. Sci. **27**:3 (2025),
doi:[10.46298/dmtcs.14126](https://doi.org/10.46298/dmtcs.14126),
[arXiv:1711.02411v6](https://arxiv.org/abs/1711.02411), §2.7, Conjecture 2.28:

> Let $n>0$ be an integer and $0\le r\le n/2$ be a real number. Let $\pi$ be a permutation on $[n]$
> and $T_\pi := t_{\pi(n)}\circ\cdots\circ t_{\pi(2)}\circ t_{\pi(1)}$. Then under the action of
> $T_\pi$ on $P_r(n)$, the cardinality statistic is homomesic with average $n/2$.

Here $P_r(n)=\{v\in[0,1]^n : r\le\sum v_i\le n-r\}$, and the toggle $t_i$ replaces $v_i$ by
$L+R-v_i$, where $L=\max(0,r-\sum_{j\ne i}v_j)$ and $R=\min(1,n-r-\sum_{j\ne i}v_j)$. Homomesy is
in Vorland's asymptotic sense (Definition 2.27).

**The conjecture is true.** For every $n\ge1$, real $0\le r\le n/2$, order $\pi$, point
$v\in P_r(n)$ and $K\ge1$,
$$\Bigl|\sum_{k=1}^{K-1}\bigl(s(T_\pi^kv)-\tfrac n2\bigr)\Bigr|\le\frac{n-r}2
\quad\text{and}\quad
\Bigl|\sum_{k=0}^{K-1}\bigl(s(T_\pi^kv)-\tfrac n2\bigr)\Bigr|\le\frac{n-r}2,$$
where $s(v)=\sum v_i$. So the Cesàro averages converge to $n/2$ at rate $O(1/K)$, uniformly in $v$,
and every periodic orbit (for example every orbit with rational data) has average exactly $n/2$.

The proof unfolds the orbit into one sequence $y$ with $y_{u+n}+y_u=L+R$ and proves a fractional
Hall inequality $\sum_{j=s}^{e}(1-y_j)\le\sum_{j=s+1}^{e+n}y_j$ by a joint induction. The same
inequality for $1-y$ gives the two-sided bound. See [`PROOF.md`](PROOF.md) and the
[preprint](paper.pdf).

## Lean theorems

All results are in
[`JosephProppRobyPLToggleHomomesy.lean`](../../lean/Conjectures/JosephProppRobyPLToggleHomomesy.lean)
(namespace `JosephProppRobyPLToggle`) and depend only on `propext`, `Classical.choice` and
`Quot.sound`. `P n r`, `toggle r i` and `toggleOrder r π` follow Definitions 2.24–2.25 literally;
`toggleOrder r π` applies `toggle (π 0)`, …, `toggle (π (n-1))` in this order.

| Theorem | Statement |
|---|---|
| `toggle_mem` | `toggle r i` maps `P n r` into itself |
| `toggle_involutive` | `toggle r i` is an involution |
| `unfold_valid` | The orbit unfolds into a `Valid` sequence `ySeq` with `ySeq (n*k+m) = (T^[k] v) (π m)` and `coordSum (T^[k] v)` equal to the block sum |
| `complement_valid` | `Valid n a b y → Valid n a b (1 - y)` when `a + b = n` |
| `hall_inequality` | $\sum_{j\in[s,e]}(1-y_j)\le\sum_{j\in(s,e+n]}y_j$ for valid $y$, $s\le e$ |
| `window_dev_bound` | $\lvert\sum_{j\in[s,e]}(y_j-1/2)\rvert\le b/2$ |
| `uniform_deviation_bound` | $\lvert\sum_{k\in[1,K)}(s(T^kv)-n/2)\rvert\le(n-r)/2$ for $K\ge1$ |
| `uniform_deviation_bound_range` | $\lvert\sum_{k\in[0,K)}(s(T^kv)-n/2)\rvert\le(n-r)/2$ |
| `uniform_deviation_bound_range_weak` | the same sum is at most $(n-r)/2+\lvert s(v)-n/2\rvert$ and at most $n-r$ |
| `joseph_propp_roby_conjecture_2_28_asymptotic` | $\frac1K\sum_{k<K}s(T^kv)\to n/2$ |
| `joseph_propp_roby_conjecture_2_28_periodic` | $T^Lv=v$, $L>0$ implies the orbit average is exactly $n/2$ |

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in about 12 s.
  In exact rational arithmetic it checks orbit averages for 70,447 complete orbits (all orders for
  $n\le4$), the unfolding, the complement symmetry, the identities and inequalities of the Hall
  induction on 11,860 instances, the $b/2$ bound on long orbits with denominators up to $10^6$, and
  the two orbit-level bounds with literal toggles for $1\le n\le7$.

Zenodo DOI pending.
