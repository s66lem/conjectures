# Asymptotic constant-factor gap for the type of numerical semigroups

## Status

- **Problem:** Problem 6 of A. Moscariello and A. Sammartano, *Open problems on relations of numerical semigroups*, [arXiv:2406.00790v3](https://arxiv.org/abs/2406.00790v3) (updated September 28, 2026), Section 2 (catalog ID `ARXM-30032`), originally Conjecture 5.3 of A. Moscariello and A. Sammartano, *On minimal presentations of numerical monoids*, *Bull. Lond. Math. Soc.* **57** (2025), 878–894 ([arXiv:2405.19810](https://arxiv.org/abs/2405.19810)): "For each fixed value of $e \ge 3$, we have $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ for all $m \gg 0$."
- **Outcome:** **Resolved affirmatively for every fixed $e \ge 2$ (in particular $e \ge 3$).** We prove a strict asymptotic constant-factor gap $\limsup_{m \to \infty} \mathscr{T}(e, m) / \mathscr{D}(e, m) \le \theta_e < 1$ and an explicit effective threshold $R_0(e)$ such that $\mathrm{t}(\Gamma) < \mathscr{D}(e, m)$ for every numerical semigroup $\Gamma$ with $\mathrm{edim}(\Gamma) = e + 1$ and $\mathrm{mult}(\Gamma) = m \ge \binom{e + R_0(e)}{e}$.
- **Lean 4 formalization:** [`lean/Conjectures/MoscarielloSammartanoMinimalPresentation.lean`](../../lean/Conjectures/MoscarielloSammartanoMinimalPresentation.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $\Gamma \subseteq \mathbb{N}$ be a numerical semigroup (cofinite additive submonoid of $\mathbb{N}$) with minimal generating set $g_0 < g_1 < \dots < g_e$, multiplicity $\mathrm{mult}(\Gamma) = g_0$, embedding dimension $\mathrm{edim}(\Gamma) = e + 1$, pseudo-Frobenius set $\mathrm{PF}(\Gamma) = \{p \in \mathbb{Z} \setminus \Gamma : p + \gamma \in \Gamma \text{ for all } \gamma \in \Gamma \setminus \{0\}\}$, and type $\mathrm{t}(\Gamma) = |\mathrm{PF}(\Gamma)|$. For $2 \le e < m$, let $r \ge 2$ be the unique integer with $\binom{e + r - 1}{r - 1} \le m < \binom{e + r}{r}$, put $s = m - \binom{e + r - 1}{r - 1}$, and write $s_{\langle r \rangle} = \sum \binom{n_k - 1}{k}$ for the lower-shadow operator on the $r$-th Macaulay binomial representation $s = \sum \binom{n_k}{k}$ ($n_r > \dots > n_j \ge j \ge 1$). Set
$$\mathscr{T}(e, m) = \sup\{\mathrm{t}(\Gamma) : \mathrm{edim}(\Gamma) = e + 1,\; \mathrm{mult}(\Gamma) = m\}, \qquad \mathscr{D}(e, m) = \binom{e + r - 2}{r - 1} + s_{\langle r \rangle}.$$

**Theorem (Asymptotic gap and effective threshold).** For every integer $e \ge 2$, define
$$c_e := \left(\frac{2^e}{\binom{2e}{e}}\right)^{1/e} \in (0, 1), \qquad \delta_e := (1 - c_e)^e \in (0, 1),$$
$$\theta_e := (1 - \delta_e)^{(e - 1) / e} + (1 + \delta_e)^{(e - 1) / e} - 1, \qquad R_0(e) := \left\lfloor \frac{36 e^2 (3e + 2)}{(1 - c_e)^{2e}} \right\rfloor + 1.$$
1. $\theta_e \le 1 - \frac{e - 1}{e^2} \delta_e^2 < 1$ and $\limsup_{m \to \infty} \mathscr{T}(e, m) / \mathscr{D}(e, m) \le \theta_e < 1$.
2. For every $m \ge \binom{e + R_0(e)}{e}$ and every numerical semigroup $\Gamma$ with $\mathrm{edim}(\Gamma) = e + 1$ and $\mathrm{mult}(\Gamma) = m$, we have $\mathrm{t}(\Gamma) < \mathscr{D}(e, m)$, hence $\mathscr{T}(e, m) < \mathscr{D}(e, m)$.

**Corollary (Problem 6 / Conjecture 5.3).** For every fixed $e \ge 3$, $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ for all sufficiently large $m$.

## Proof outline

Passing to the associated graded ideal $\overline{I}_\Gamma^*$ and forcing a single low-degree relation does not enforce strict inequality on $\beta_{e-1}^S(\overline{I}_\Gamma^*)$ (Moscariello–Sammartano, Remark 2.11). Instead, the proof bypasses commutative algebra and Gröbner degenerations in five elementary steps:

1. **Lex-minimal Apéry order ideal (Lemma 1):** Map each $w \in \mathrm{Ap}(\Gamma, m)$ to its lexicographically minimal factorization $u(w) \in \mathbb{N}^e$ in the non-multiplicity minimal generators $g_1, \dots, g_e$. The image $A \subseteq \mathbb{N}^e$ is an order ideal of size $m$ packing the index-$m$ lattice $L = \{v \in \mathbb{Z}^e : \sum v_i g_i \equiv 0 \pmod m\}$ with $\mathrm{t}(\Gamma) \le |\mathrm{Max}(A)|$.
2. **Weighted lower-shadow double count (Lemma 2):** Double counting pairs $(\alpha, j)$ with $\alpha \in A_d$ and $\alpha_j \ge 1$ gives $d |A_d| \le (e + d - 1) |\partial(A_d)|$, which telescopes to $|\mathrm{Max}(A)| \le 1 + \sum_{d \ge 1} \frac{e - 1}{e + d - 1} |A_d|$.
3. **Signed-box lattice pigeonhole (Lemma 3):** Exact counting on $Q_N = \{z \in \mathbb{Z}^e : \|z^+\|_1 \le N,\; \|z^-\|_1 \le N\}$ gives $e! |Q_N| \ge \binom{2e}{e} (N - e + 1)^e$. Choosing $N = \lfloor (e!\,m / \binom{2e}{e})^{1/e} \rfloor + e$ produces $v \in L \setminus \{0\}$ with $M = \max(\|v^+\|_1, \|v^-\|_1) \le c_e (e!\,m)^{1/e} + 2e$, where $c_e \le (2/3)^{(e-1)/e} < 1$.
4. **Directed-path injection exclusion (Lemma 4):** Sliding points of $A \cap \Delta_R$ maximally along $v$ injects $A \cap \Delta_R$ into $\Delta_R \setminus T$, where $|T| \ge |\Delta_{R - M}| = \binom{e + R - M}{e}$, forcing $A$ to omit a positive fraction $\approx \delta_e$ of $\Delta_R$.
5. **Discrete rearrangement and concavity gap (Lemmas 5–6):** Exact telescoping $\sum_{d=0}^k w_d \binom{e+d-1}{d} = \binom{e+k-1}{e-1}$ and rearrangement transfer the omitted mass above degree $R$, giving $\mathrm{t}(\Gamma) \le \binom{e+a-1}{e-1} + \binom{e+b-1}{e-1} - \binom{e+R-1}{e-1}$. Strict concavity of $t \mapsto t^{(e-1)/e}$ yields the constant-factor drop $\theta_e \le 1 - \frac{e-1}{e^2}\delta_e^2 < 1$, overcoming the $O_e(1/R)$ discretization terms for all $R \ge R_0(e)$.

## Lean definitions and theorems

- `NumericalSemigroup`, `NumericalSemigroup.mult`, `NumericalSemigroup.minGens`, `NumericalSemigroup.edim`, `NumericalSemigroup.aperySet`, `NumericalSemigroup.pseudoFrobenius`, `NumericalSemigroup.type`: first-principles numerical semigroup definitions and finiteness proofs.
- `macaulayExpand`, `IsMacaulayRep`, `macaulayLower`, `macaulayBaseRank`, `macaulayRank`, `D`, `T`: exact Macaulay binomial representation (with existence and uniqueness), $\mathscr{D}(e, m)$, and $\mathscr{T}(e, m)$.
- `cConst`, `deltaConst`, `thetaConst`, `thresholdR0`: explicit constants $c_e$, $\delta_e$, $\theta_e$, and $R_0(e)$.

| Theorem | Statement |
|---|---|
| `NumericalSemigroup.exists_with_edim_mult` | Nonemptiness witness $\langle m, m+1, \dots, m+e \rangle$ for $1 \le e < m$. |
| `NumericalSemigroup.pseudoFrobenius_pos` | Every $p \in \mathrm{PF}(\Gamma)$ is strictly positive when $\mathrm{edim}(\Gamma) \ge 2$. |
| `macaulayExpand_isMacaulayRep`, `isMacaulayRep_unique` | Existence and uniqueness of the $d$-th Macaulay binomial representation. |
| `lex_order_ideal_of_semigroup` | Lemma 1: reduction to a lattice-packing order ideal $A \subseteq \mathbb{N}^e$ with $\mathrm{t}(\Gamma) \le |\mathrm{Max}(A)|$. |
| `double_counting_shadow_bound`, `max_card_le_weighted_sum` | Lemma 2: lower-shadow double count and weighted-sum bound on $|\mathrm{Max}(A)|$. |
| `card_signedBox_eq`, `card_signedBox_ge`, `exists_short_lattice_vector` | Lemma 3: exact $|Q_N|$ formula, lower bound, and short vector $v \in L \setminus \{0\}$. |
| `card_inter_simplex_le` | Lemma 4: injection exclusion $|A \cap \Delta_R| \le \binom{e+R}{e} - \binom{e+R-M}{e}$. |
| `weighted_sum_simplex_eq`, `master_corollary` | Lemma 5: exact telescoping identity and discrete rearrangement bound. |
| `concavity_gap` | Lemma 6: $(1 - \delta)^{(e-1)/e} + (1 + \delta)^{(e-1)/e} \le 2 - \frac{e-1}{e^2}\delta^2$. |
| `thetaConst_le`, `thetaConst_lt_one` | $\theta_e \le 1 - \frac{e-1}{e^2}\delta_e^2 < 1$. |
| `limsup_T_div_D_le` | Main Theorem, Part 1: $\limsup_{m \to \infty} \mathscr{T}(e, m) / \mathscr{D}(e, m) \le \theta_e < 1$ for $e \ge 2$. |
| `type_lt_D_of_ge_threshold`, `T_lt_D_of_ge_threshold` | Main Theorem, Part 2: $\mathrm{t}(\Gamma) < \mathscr{D}(e, m)$ and $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ for $m \ge \binom{e + R_0(e)}{e}$. |
| `moscariello_sammartano_conj_5_3` | Corollary: unconditional resolution of `ARXM-30032` Problem 6 / Conjecture 5.3 for all $e \ge 3$. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` verifies nonemptiness witnesses across 185 pairs $(e, m)$, Lemmas 1–2 across 71 concrete numerical semigroups ($e = 2..5$), the exact telescoping identity, brute-force $|Q_N|$ enumeration and lower bounds, Lemma 4 injection and Master Corollary on concrete semigroups, Lemma 6 concavity gap, and exact arbitrary-precision integer Master Corollary checks at $R_0(e)$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

Checks across the `unsolvedscience.org` catalog and PRs, the local ledger, competitor repositories, GitHub, Zenodo, and arXiv (including the authors' September 28, 2026 update `arXiv:2406.00790v3` where Problem 6 remains explicitly open) found no prior proof or refutation of Conjecture 5.3.
