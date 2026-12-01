# A scattered Valdivia compactum containing $[0,\omega_1]$ without an extension operator

## Status

- **Problem:** Problem 5.10 (first question) of P. Hájek and T. Russo, *Norming Markushevich bases: recent results and open problems*, [arXiv:2402.18442v3](https://arxiv.org/abs/2402.18442v3) (2025), catalog ID `ARXM-30127`: "Let $K$ be a scattered Valdivia compactum that contains $[0,\omega_1]$. Is there a linear extension operator from $C([0,\omega_1])$ to $C(K)$?"
- **Outcome:** **Resolved negatively in ZFC.** There is a scattered Valdivia compactum $K \subseteq \{0,1\}^{\omega_1}$ containing a closed copy $L \cong [0,\omega_1]$ such that no bounded linear operator $T : C(L) \to C(K)$ satisfies $(Tf)|_L = f$. For the subspaces $K_k \subseteq K$ the least norm of such an operator is exactly $2k+1$. The second question of Problem 5.10 (embedding $C([0,\omega_1])$ into $C(K)$) is not resolved in general; for this $K$ the answer is positive, with a $1$-complemented isometric copy.
- **Lean 4 formalization:** [`lean/Conjectures/HajekRussoValdiviaExtensionOperator.lean`](../../lean/Conjectures/HajekRussoValdiviaExtensionOperator.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $\Lambda_1, \Lambda_2, \dots$ be pairwise disjoint stationary subsets of the countable limit ordinals (Ulam). In $\{0,1\}^{\omega_1}$ put

$$L = \{\mathbf 1_{[0,\alpha)} : \alpha \le \omega_1\}, \qquad K_k = \{\mathbf 1_{A \cup F} : \mathbf 1_A \in L,\ F \subseteq \Lambda_k,\ |F| \le k\}, \qquad K = \bigcup_{k} K_k .$$

**Theorem A.** For $k \ge 1$, $(T_k f)(\mathbf 1_{[0,\alpha) \cup F}) = f(\alpha) + \sum_{\beta \in F}(f(\beta+1) - f(\beta))$ (with $F \subseteq (\alpha,\omega_1)$) defines a linear extension operator $C(L) \to C(K_k)$ with $\|T_k\| = 2k+1$, and every linear extension operator $C(L) \to C(K_k)$ has norm at least $2k+1$.

**Theorem B.** $K$ is a scattered Valdivia compactum containing $L \cong [0,\omega_1]$, and there is no bounded linear extension operator $C(L) \to C(K)$.

**Theorem C.** $K$ and $K_k$ are closed; $K \cap \Sigma(\omega_1) = K \setminus \{\vec 1\}$ is dense in $K$; $K$ is scattered; $\vec 1$ is a P-point; $r_\gamma(x) = x \cdot \mathbf 1_{[0,\gamma)}$ is a commutative retractional skeleton.

**Theorem D.** There are continuous $q : K \to [0,\omega_1]$ and $s : [0,\omega_1] \to L$ with $q \circ s = \mathrm{id}$, so $f \mapsto f \circ q$ is an isometry $C([0,\omega_1]) \to C(K)$ onto a $1$-complemented subspace.

## Proof outline

1. **Fodor and Ulam.** Fodor's pressing-down lemma is proved from the diagonal intersection of clubs; Ulam's matrix gives the disjoint stationary sets $\Lambda_k$.
2. **Compactness.** $K_k$ is the image of $L \times P_k$ under coordinatewise `or`, where $P_k = \{\mathbf 1_F : F \subseteq \Lambda_k, |F| \le k\}$ is cut out by clopen conditions; $\bigcup_k P_k$ is closed for the same reason.
3. **Upper bound.** On the coordinate functions $e_\gamma = \mathbf 1_{(\gamma,\omega_1]}$ the formula for $T_k$ returns the coordinate $x(\gamma)$. These functions and $1$ span a dense subalgebra of $C(L)$ (Stone–Weierstrass), and the formula is $(2k+1)$-Lipschitz in the sup norm, so $T_k f$ is continuous for every $f$.
4. **Lower bound.** With $E_x(\gamma) = (Te_\gamma)(x)$, the conditions $E_x(\beta) - E_x(\beta+1) > 1 - \varepsilon$ and $|E_x(\beta+1)| < \varepsilon$ are open. A $k$-step induction alternates two limits in $K_k$: $\mathbf 1_{[0,\alpha) \cup \{\beta\} \cup G} \to \mathbf 1_{[0,\beta+1) \cup G}$ as $\alpha \uparrow \beta$, and sequences with pairwise separated finite parts converging to a point of $L$. Fodor's lemma fixes the threshold below $\beta$ at each step. A signed test function of sup norm $\le 1$ built from $e_\gamma$'s then gives $\|T\| \ge 2k+1-(4k+1)\varepsilon$.
5. **Theorem B** follows by restricting an operator into $C(K)$ to each $K_k$.
6. **Theorem D.** $q_0(x)(\gamma) = x(\gamma+1)$ maps $K$ into $L$ because $\gamma+1$ is never in $\bigcup_k \Lambda_k$, and $s_0(y)(\gamma) = y(\mathrm{pred}\,\gamma)$ satisfies $q_0 \circ s_0 = \mathrm{id}_L$.

## Lean definitions and theorems

- `Ω₁` = `Set.Iio ω₁`, `Cube` = `Ω₁ → Bool`, `L`, `Kk S k`, `K S` for a `Splitting S`; `Λs` is a fixed splitting obtained from `ulam`.
- `IsExtOp X T`: `T : C(L, ℝ) →L[ℝ] C(X, ℝ)` satisfies `T f x = f x` on `L`.
- `IsScattered`, `IsValdivia` (embedding into `[-1,1]^Γ` with dense countable-support part), `IsPPoint`.

| Theorem | Statement |
|---|---|
| `fodor` | Fodor's pressing-down lemma on `ω₁` (Mathlib `IsClub`/`IsStationary`). |
| `ulam_omega1`, `ulam` | `ω₁` (and countably many) pairwise disjoint stationary sets of limit ordinals. |
| `iotaHomeomorph` | `[0, ω₁] ≃ₜ L`. |
| `mem_Kk_iff_canonical` | Canonical form `1_{[0,α) ∪ F}` with `F ⊆ Λ_k ∩ (α, ω₁)`, `card F ≤ k`. |
| `isCompact_Kk`, `isCompact_K` | Theorem C(1). |
| `sigma_part`, `valdivia` | Theorem C(2): `K ∩ Σ(ω₁) = K \ {1⃗}`, and `K` is Valdivia. |
| `skeleton_comp`, `skeleton_metrizable`, `skeleton_tendsto`, `skeleton_sigma` | Theorem C(3). |
| `pPoint` | Theorem C(4). |
| `scattered` | Theorem C(5). |
| `Tk`, `Tk_ext`, `Tk_norm` | Theorem A(1): `‖T_k‖ = 2k + 1`. |
| `norm_ge`, `optimal_norm` | Theorem A(2): every extension operator into `C(K_k)` has norm `≥ 2k + 1`; the least norm is `2k + 1`. |
| `no_extension` | Theorem B. |
| `qK_sK`, `qK_surjective`, `isometry_embJ`, `projP_embJ`, `projection_JP` | Theorem D. |
| `hajek_russo_problem_5_10_part1` | Headline statement for `K Λs`. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks, on finite ordinal models, Ulam's matrix identities, the canonical decoding and closed description of $K_k$, scatteredness and the retractions, $T_k e_\gamma = x(\gamma)$ and $\max_x \|\mu_x\|_1 = 2k+1$, the chain test-function bound and the $2k+1-(4k+1)\varepsilon$ estimate, and $q \circ s = \mathrm{id}$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

Problem 5.10 is stated as open in the latest arXiv version (v3, 2025-09-30). arXiv, web, MathOverflow, and repository searches found no construction of a scattered Valdivia compactum containing $[0,\omega_1]$ without a linear extension operator. Avilés and Plebanek's examples cited by Hájek and Russo drop one of the two hypotheses.
