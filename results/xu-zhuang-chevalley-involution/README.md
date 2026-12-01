# Xu–Zhuang Problem 30(3): symplectic quotients without a graded Chevalley involution

## Status

- **Problem:** Problem 30(3) (Strong) of Chenyang Xu and Ziquan Zhuang, *Open problems in K-stability of Fano varieties*, [arXiv:2601.15576v2](https://arxiv.org/abs/2601.15576v2), Section 3.1, p. 11 (catalog ID `ARXM-30105`): for a conical symplectic singularity $X = \mathrm{Spec}\, R$ with the conical action of the volume minimizer, is there a graded Chevalley involution $\tau : R \to R$ compatible with the Chevalley involution $C$ of $R_r = \mathrm{Lie}(G_R)$?
- **Outcome:** **Negative answer.** For the metacyclic groups $\Gamma_{p,d} = \mathbb{Z}/p \rtimes_{r_0} \mathbb{Z}/d^2$ ($d \ge 3$, $r_0$ of order $d$ in $(\mathbb{Z}/p)^\times$) and their $d$-dimensional faithful irreducible representation $W$, the flat hyperkähler cone $X_{p,d} = (W \oplus W^*)/\Gamma_{p,d}$ has no graded $\mathbb{C}$-algebra automorphism inverting the torus $\mathbb{T} = G_R$. The smallest cases are $\Gamma_{7,3}$ ($|\Gamma| = 63$, $\dim X = 6$, weight $r = 2$) and $\Gamma_{5,4}$ ($|\Gamma| = 80$, $\dim X = 8$, weight $r = 1$). Problems 28, 29, 30(1), 30(2) hold for these $X$.
- **Lean 4 formalization:** [`lean/Conjectures/XuZhuangChevalleyInvolution.lean`](../../lean/Conjectures/XuZhuangChevalleyInvolution.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). It covers the group theory and linear algebra; the geometric reduction is proved in the paper only (see below).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $W$ be a faithful irreducible representation of a finite group $\Gamma$ with $W \not\cong W^*$, $V = W \oplus W^*$ with the canonical form $\omega$, $h(w, \xi) = \xi(w)$, and $\widetilde{\mathbb{T}} = \{\mathrm{diag}(t I_W, t^{-1} I_{W^*})\}$. For $X = V/\Gamma$, $R_r = \mathbb{C} h$, $G_R = \mathbb{T} = \widetilde{\mathbb{T}}/(\widetilde{\mathbb{T}} \cap \Gamma)$ and $C(h) = -h$.

**Theorem 1 (criterion).** $R$ has a graded algebra automorphism $\tau$ with $\tau(t \cdot f) = t^{-1} \cdot \tau(f)$ for $t \in \mathbb{T}$ if and only if some linear $A \in \mathrm{GL}(V)$ normalizes $\rho_V(\Gamma)$ and inverts $\widetilde{\mathbb{T}}$, if and only if $W^\alpha \cong W^*$ for some $\alpha \in \mathrm{Aut}(\Gamma)$.

**Theorem 2.** Every automorphism of $\Gamma_{p,d}$ fixes the central element $z = b^d$. Since $\rho_W(z) = \omega_d I$ and $\rho_{W^*}(z) = \omega_d^{-1} I$ with $\omega_d$ a primitive $d$-th root of unity and $d \ge 3$, $\mathrm{Hom}_\Gamma(W^*, W^\alpha) = 0$ for all $\alpha$. Hence Problem 30(3) fails for $X_{p,d}$.

**Theorem 3.** Every Kleinian surface ($\dim X = 2$) and every fourfold $(W \oplus W^*)/\Gamma$ with $W$ faithful, irreducible, and non-self-dual ($\dim W \le 2$) admits an order-$2$ graded involution compatible with $C$ (and the required $\alpha \in \mathrm{Aut}(\Gamma)$).

**Theorem 4.** Problems 28, 29, 30(1), 30(2) hold for every $V/\Gamma$ with $\Gamma \subset \mathrm{Sp}(V)$ finite.

## Proof outline

1. Faithfulness gives no pseudoreflections, so $X^{\mathrm{sm}} = U/\Gamma$ with $U \subset V$ simply connected. A $\mathbb{T}$-inverting automorphism lifts to $U$, extends to $V$ by Hartogs, and its differential at $0$ is a linear $A$ normalizing $\rho_V(\Gamma)$ and inverting $\widetilde{\mathbb{T}}$.
2. Inverting $\widetilde{\mathbb{T}}$ forces $A = \begin{pmatrix} 0 & M \\ N & 0 \end{pmatrix}$ with $M \ne 0$, and conjugation by $A$ gives $\alpha \in \mathrm{Aut}(\Gamma)$ with $M \rho_{W^*}(g) = \rho_W(\alpha g) M$.
3. In $\Gamma_{p,d}$, $\alpha(a)$ has order $p$, so $\alpha(a) = a^m$; the relation $ba = a^{r_0} b$ forces $\alpha(b) = a^j b^s$ with $s \equiv 1 \pmod d$; then $\alpha(b)^d = b^d$ because $1 + r_0 + \dots + r_0^{d-1} = 0$ in $\mathbb{Z}/p$.
4. Evaluating the intertwining relation at $z$ gives $\omega_d M = \omega_d^{-1} M$, so $M = 0$.

## Lean coverage

Formalized, for all $p$ prime, $r_0$ of order $d$, and any field $K$ with a primitive $p$-th root $\zeta$ and primitive $d^2$-th root $\xi$:

| Declaration | Statement |
|---|---|
| `Gamma`, `ga`, `gb`, `gz`, `gb_mul_ga`, `gz_eq_gb_pow`, `gz_comm`, `card_Gamma` | $\Gamma_{p,d}$ as a semidirect product, $ba = a^{r_0} b$, $z = b^d$ central, $\lvert\Gamma_{p,d}\rvert = p d^2$. |
| `aut_fixes_z` | Every $\alpha \in \mathrm{Aut}(\Gamma_{p,d})$ fixes $z$ ($d \ge 3$). |
| `rhoW`, `rhoWdual`, `rhoV` | $\rho_W$, $\rho_{W^*}(g) = \rho_W(g^{-1})^{\mathsf T}$, $\rho_V = \rho_W \oplus \rho_{W^*}$. |
| `rhoW_injective`, `rhoW_irreducible`, `commutant_W` | $W$ faithful, every invariant subspace is $0$ or $W$, commutant $= K \cdot I$. |
| `no_aut_twist_dual`, `not_twist_iso_dual`, `not_self_dual`, `char_obstruction` | $\mathrm{Hom}_\Gamma(W^*, W^\alpha) = 0$ for all $\alpha$; $W \not\cong W^*$; $\chi_W(\alpha z) \ne \overline{\chi_W(z)}$ over $\mathbb{C}$. |
| `rhoV_symplectic`, `rhoV_mem_symplecticGroup`, `rhoV_no_pseudoreflection` | $\rho_V$ preserves $\omega$; $\mathrm{rank}(\rho_V(g) - I) \ge 2$ for $g \ne 1$. |
| `commutant_V`, `centralizer_symplectic` | $\mathrm{End}_\Gamma(V) = \{\mathrm{diag}(\lambda I, \mu I)\}$; $Z_{\mathrm{Sp}(V)}(\Gamma) = \widetilde{\mathbb{T}}$. |
| `invariant_forms`, `symmetric_invariant_forms` | Invariant bilinear forms are off-diagonal scalars; symmetric ones are $K \cdot h$ (identifying with $(\mathrm{Sym}^2 V^*)^\Gamma = K h$ when $\mathrm{char}\,K \neq 2$). |
| `lift_gives_aut`, `no_T_inverting_lift` | A linear $A$ normalizing $\rho_V(\Gamma)$ induces $\alpha \in \mathrm{Aut}(\Gamma)$; no such $A$ inverts $\widetilde{\mathbb{T}}$. |
| `scalar_sq_eq_one`, `gamma73_scalars`, `gamma73_neg_one_not_mem`, `gamma54_rhoV_gz_sq`, `gamma54_scalars` | $\rho_V(\Gamma) \cap K^* I$ is $\{I\}$ for $\Gamma_{7,3}$ and $\{I, -I\}$ (two elements) for $\Gamma_{5,4}$. |
| `gamma73_card`, `gamma54_card`, `gamma73_W`, `gamma54_W`, `gamma73_no_T_inverting_lift`, `gamma54_no_T_inverting_lift` | The two instances over $\mathbb{C}$ with $\zeta = e^{2\pi i/p}$, $\xi = e^{2\pi i/d^2}$. |
| `abelian_inversion_twist`, `kleinian_An_lift`, `sl2_self_dual` | Low-dimensional contrast: inversion for diagonal abelian actions, the $A_n$ swap, and $J (A^{-1})^{\mathsf T} = A J$ on $\mathrm{SL}_2$. |

Not formalized (proved in `paper.tex`): that $X$ is a conical symplectic singularity with the stated volume minimizer and weight $r$; the lift of a graded automorphism of $R$ to a linear map of $V$ (universal cover of the smooth locus, Hartogs extension); the constructions (c) $\Rightarrow$ (d) $\Rightarrow$ (a) of Theorem 1; Theorem 4; the case analysis $D_n, A_4, S_4, A_5$ of Theorem 3; the Molien series and the $M_{11}$ remark.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks $\Gamma_{p,d}$ for six parameter sets (exhaustive automorphism groups of $\Gamma_{7,3}$ and $\Gamma_{5,4}$: $126$ and $80$ automorphisms, all fixing $z$ and none twisting $W$ to $W^*$), unitarity, faithfulness, irreducibility, absence of pseudoreflections and the $-I$ test; the bigraded Molien series of $X_{7,3}$ up to degree 12 and explicit invariants in exact $\mathbb{Z}[\omega]$ arithmetic with Poisson brackets and the antilinear map $\rho$; five two-dimensional representatives for Theorem 3; and $\lvert M_{11}\rvert = 7920$, trivial center, $11A \ne 11B$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

No resolution of Problem 30(3) was found on arXiv, MathOverflow, the problem ledger, or author pages. A preprint on Jihao Liu's webpage (October 2026) states that it resolves Problems 27–29 and 30(1)–(2) of the survey and leaves 30(3) open.
