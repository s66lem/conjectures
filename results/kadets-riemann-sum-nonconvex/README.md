# Non-convex Riemann-sum limit set in $c_0$

## Status

- **Problem:** Problem 3.3 of J. Rodríguez, *Open problems in Banach spaces and measure theory*, [arXiv:1607.07787v1](https://arxiv.org/abs/1607.07787v1) (2016) / *Quaest. Math.* 40 (2017), 413–443 (originally posed in M. I. Kadets and V. M. Kadets, *Series in Banach Spaces*, Birkhäuser, 1997, Appendix; catalog ID `ARXM-30107`): "Is the set $I(f)$ convex for any bounded function $f : [0, 1] \to c_0$?"
- **Outcome:** **Disproved unconditionally.** We construct an explicit function $f : [0, 1] \to c_0$ with $\|f(t)\|_\infty \le 1$, values in $c_{00} \subset c_0$, and countable support in $(0, 1)$ (hence Borel measurable and Bochner integrable with $\int_0^1 f(t)\,dt = 0$) whose Riemann-sum limit set is identically the non-convex L-shaped union $I(f) = [0, e_1] \cup [0, e_2]$. Quantitatively, every tagged partition $P$ with $|S_1(f, P) - \frac{1}{2}| \le \frac{1}{100}$ and $|S_2(f, P) - \frac{1}{2}| \le \frac{1}{100}$ satisfies $\|S(f, P) - \frac{1}{2}(e_1 + e_2)\|_\infty > \frac{1}{17}$. The same construction transports to every Banach space containing an isomorphic copy of $c_0$.
- **Lean 4 formalization:** [`lean/Conjectures/KadetsRiemannSumNonConvex.lean`](../../lean/Conjectures/KadetsRiemannSumNonConvex.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For a Banach space $X$, a tagged partition $P = (0 = t_0 \le t_1 \le \dots \le t_M = 1;\, \xi_1, \dots, \xi_M)$ with $\xi_j \in [t_{j-1}, t_j]$ has mesh $\delta(P) := \max_{1 \le j \le M} (t_j - t_{j-1})$ and Riemann sum $S(f, P) := \sum_{j=1}^M (t_j - t_{j-1}) f(\xi_j)$. Its Riemann-sum limit set is
$$I(f) := \bigl\{ x \in X : \exists (P_q)_{q=1}^\infty,\ \delta(P_q) \to 0 \text{ and } \|S(f, P_q) - x\|_X \to 0 \bigr\}.$$

**Theorem 1 (Disproof of Kadets–Kadets Problem 3.3).** There exists an explicit function $f : [0, 1] \to c_0$ (valid over both $\mathbb{R}$ and $\mathbb{C}$) such that $\|f(t)\|_\infty \le 1$ and $f(t) \in c_{00}$ for all $t \in [0, 1]$, $f$ is Borel measurable and Bochner integrable on $[0, 1]$ with $\int_0^1 f(t)\,dt = 0$, and
$$I(f) = [0, e_1] \cup [0, e_2].$$
In particular, $e_1, e_2 \in I(f)$ while $\frac{1}{2}(e_1 + e_2) \notin I(f)$, so $I(f)$ is not convex. Moreover, every tagged partition $P$ with $\max(|S_1(f, P) - \frac{1}{2}|, |S_2(f, P) - \frac{1}{2}|) \le \frac{1}{100}$ satisfies $\|S(f, P) - \frac{1}{2}(e_1 + e_2)\|_\infty > \frac{1}{17}$.

**Corollary 2 (Banach spaces containing $c_0$).** Every Banach space $X$ admitting a continuous linear isomorphic embedding $T : c_0 \to X$ admits a bounded, Borel-measurable, Bochner-integrable function $g := T \circ f : [0, 1] \to X$ with $\int_0^1 g(t)\,dt = 0$ and non-convex limit set $I(g) = [0, T e_1] \cup [0, T e_2]$.

## Proof outline

1. **Interleaved dyadic scales:** Set $n_r := (2r + 4)^2$ and $m_r := (2r + 5)^2$ for $r \ge 1$ (0-indexed in Lean as $(2r + 6)^2, (2r + 7)^2$), so $m_r - n_r = 4r + 9 \ge 13$ and $n_{r+1} - m_r = 4r + 11 \ge 15$. Let $L(e) := \{(2j - 1)/2^e : 1 \le j \le 2^{e-1}\} \subset (0, 1)$, $A_r := L(n_r)$, $B_r := L(m_r)$, and $C := [0, 1] \setminus (A \cup B)$.
2. **Coordinatewise definition of $f$:** Index $c_0(\Gamma)$ by $\Gamma := \{1, 2\} \cup (\{A, B\} \times \{(k, D) : k \ge 1,\, D \in \mathcal{F}_k\})$, where $\mathcal{F}_k$ consists of all unions of level-$k$ half-open dyadic intervals. Set $f = 0$ on $C$; on $A_r$, set $f_1 = 1$, $f_{(A, k, D)}(t) = \mathbf{1}_D(t) - \lambda(D)$ for $1 \le k < n_r$, and all other coordinates $0$; define $f$ symmetrically on $B_s$.
3. **Exact inclusion $[0, e_1] \cup [0, e_2] \subseteq I(f)$:** Uniform midpoint partitions on $L(n_r)$ (and symmetric three-piece scaled refinements using $C$-tags) hit every level-$k$ dyadic interval ($k < n_r$) with exact uniform multiplicity $2^{n_r - 1 - k}$, cancelling every auxiliary coordinate identically.
4. **Inner dyadic approximation and interleaving separation:** Given any tagged partition $P$ with $\eta := \min(S_1(f, P), S_2(f, P)) > 0$, choose minimal half-mass thresholds $r_0, s_0$ for $A$- and $B$-weights. Comparing $r_0 \le s_0$ against $s_0 < r_0$, the sparser family's union of tagged intervals up to $t^* := \min(r_0, s_0)$ decomposes into at most $2^{n_{r_0}}$ (resp. $2^{m_{s_0}}$) pairwise-disjoint open tag-fiber intervals, which are approximated from inside at level $k^* = m_{r_0} - 1$ (resp. $n_{s_0 + 1} - 1$) with measure error $< 2^{-(4t^* + 7)}$. The complementary dyadic union $D$ contains every higher-level tag of the opposite family, forcing $S_{\gamma^*}(f, P) > \frac{\eta}{2}(\frac{\eta}{2} - 2^{-(4t^* + 7)})$.
5. **Exact equality $I(f) = [0, e_1] \cup [0, e_2]$:** For any $z \in I(f)$, sending $\delta(P_q) \to 0$ drives $t^*(P_q) \to \infty$ whenever $z_1, z_2 > 0$, contradicting $z \in c_0$. Lifting a fixed $D_0 \in \mathcal{F}_{k_0}$ to all levels $k \ge k_0$ shows $z_{(A, k, D_0)} = z_{(A, k_0, D_0)}$ for all $k \ge k_0$, forcing every auxiliary coordinate of $z$ to vanish.

## Lean definitions and theorems

All declarations live in `namespace KadetsRiemannSumNonConvex` inside [`lean/Conjectures/KadetsRiemannSumNonConvex.lean`](../../lean/Conjectures/KadetsRiemannSumNonConvex.lean), modeling $c_0$ via Mathlib's Banach space `ZeroAtInftyContinuousMap ℕ ℝ` (sequences `ℕ → ℝ` tending to `0` at `Filter.atTop` with the supremum norm).

- `TaggedPartition`, `TaggedPartition.mesh`, `riemannSum`, `LimitSet`: general Riemann-sum limit set over any real normed space.
- `Coord`, `coordEquivNat`, `c0CoordEquiv`: countable coordinate index set and isometric linear isomorphism `ZeroAtInftyContinuousMap Coord ℝ ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ` sending `e_1 ↦ 0` and `e_2 ↦ 1`.
- `fSeq : ℝ → ZeroAtInftyContinuousMap ℕ ℝ`, `e1Seq`, `e2Seq`: the explicit counterexample and first two unit basis vectors in `ZeroAtInftyContinuousMap ℕ ℝ`.

| Theorem | Statement |
|---|---|
| `fSeq_norm_le_one` | `‖fSeq t‖ ≤ 1` for all `t : ℝ`. |
| `fSeq_finite_support` | `(Function.support (fSeq t)).Finite` (values lie in $c_{00} \subset c_0$). |
| `fSeq_measurable` | `Measurable fSeq` (Borel measurable). |
| `fSeq_integrableOn`, `fSeq_setIntegral_eq_zero` | `fSeq` is Bochner integrable on `[0, 1]` with `∫ t in Set.Icc 0 1, fSeq t = 0`. |
| `inner_dyadic_approx` | Lemma 3: tag-fiber structure, inner dyadic approximation, and tag separation. |
| `interleaving_separation` | Lemma 4: constructive auxiliary-coordinate lower bound for partitions with positive $A$- and $B$-mass. |
| `riemannSum_fSeq_dist_midpoint_gt` | Quantitative gap `‖riemannSum fSeq P - (1/2) • (e1Seq + e2Seq)‖ > 1/17` whenever `S_1, S_2` are within `1/100` of `1/2`. |
| `limitSet_fSeq_eq` | Theorem 1: exact characterization `LimitSet fSeq = [0, e1Seq] ∪ [0, e2Seq]`. |
| `not_convex_limitSet_fSeq` | Disproof of Kadets–Kadets Problem 3.3: `¬ Convex ℝ (LimitSet fSeq)`. |
| `exists_nonconvex_limitSet_of_c0_embedding` | Corollary 2: bounded, Borel-measurable, Bochner-integrable counterexample in every Banach space admitting an isomorphic embedding of `c_0`. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` performs exact `Fraction` verification of the exponent schedule, exact dyadic cancellation, constructive Case 1 / Case 2 witnesses on adversarial and randomized multi-level partitions, and the tail-stability inequality.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): self-contained preprint.

## Prior art (checked 2026-11-30)

Checks across the problem catalog, repository ledger, competitor repositories, GitHub, arXiv, Zenodo, and OpenAlex found no prior resolution of Problem 3.3 of `arXiv:1607.07787v1`; Denys Slobodianiuk (`arXiv:2308.03178v1`, August 2023) explicitly notes that convexity of $I(f)$ for bounded $c_0$-valued functions remained open.
