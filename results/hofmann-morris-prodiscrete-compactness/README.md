# Compactly generated abelian prodiscrete groups are locally compact

## Status

- **Problem:** Questions 7 and 8 of K. H. Hofmann and S. A. Morris, *Pro-Lie Groups: A Survey with Open Problems*, [arXiv:1506.06852v2](https://arxiv.org/abs/1506.06852v2) (*Axioms* 4 (2015), 294–312), catalog ID `ARXM-30108`:
  - Question 7: "Is an abelian prodiscrete compactly generated group without nondegenerate compact subgroups a discrete group?"
  - Question 8: "Is a compactly generated abelian prodiscrete compact-free group a finitely generated free abelian group?"
- **Outcome:** **Both answered affirmatively.** More generally, every compactly generated abelian prodiscrete group $G$ is locally compact, its compact subgroups lie in a largest compact subgroup $C$, $C$ is open, and $G \cong C \times \mathbb{Z}^r$ as topological groups for a unique $r$.
- **Lean 4 formalization:** [`lean/Conjectures/HofmannMorrisProdiscreteCompactness.lean`](../../lean/Conjectures/HofmannMorrisProdiscreteCompactness.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

An abelian topological group $G$ is *prodiscrete* if it is Hausdorff, complete for its group uniformity, and has a neighbourhood basis of $0$ consisting of open subgroups (equivalently, a closed subgroup of a product of discrete groups). It is *compactly generated* if a compact subset generates it algebraically (Hofmann–Morris 2007, Definition 5.6), and *compact-free* if its only compact subgroup is $\{0\}$.

**Theorem 1.** Let $G$ be a compactly generated abelian prodiscrete group. Then $G$ is locally compact, it has a largest compact subgroup $C$, $C$ is open, and $G \cong C \times \mathbb{Z}^r$ as topological groups ($\mathbb{Z}^r$ discrete). If $G \cong D \times \mathbb{Z}^s$ with $D$ compact, then $s = r$.

**Corollary 2 (Questions 7 and 8).** A compactly generated, compact-free, abelian prodiscrete group is discrete and isomorphic, topologically and algebraically, to $\mathbb{Z}^r$ for a unique $r$.

## Proof outline

Let $L$ be the group of continuous homomorphisms $G \to \mathbb{Z}$ and $K$ a compact generating set.

1. **Finite-level coordinates.** For an open subgroup $U$, the image of $K$ in $G/U$ is finite, so $G/U$ is finitely generated. Coordinates on the free quotient $(G/U)/\mathrm{tor}$ give $\chi_1, \dots, \chi_n \in L$ that span all homomorphisms killing $U$, are jointly surjective onto $\mathbb{Z}^n$, and whose common kernel is covered by finitely many cosets of $U$.
2. **Realisation.** For a homomorphism $\psi : L \to \mathbb{Z}$, the sets $S_U = \{g : \varphi(g) = \psi(\varphi)$ for all $\varphi \in L$ vanishing on $U\}$ are nonempty and form a filter base. An ultrafilter containing them contains a coset of every open subgroup, so it is Cauchy; its limit $x$ satisfies $\varphi(x) = \psi(\varphi)$ for all $\varphi \in L$.
3. **$L$ is finitely generated.** $K$ is profinite, so $C(K, \mathbb{Z})$ is free (Nöbeling), and restriction embeds $L$ in it. If $L$ were not finitely generated, one could choose nonzero $\varphi_n \in L$ ($n \ge 1$) with pairwise disjoint supports in a basis and a functional $\psi$ with $|\psi(\varphi_n)| > n \max_K |\varphi_n|$. By step 2, $\psi$ is evaluation at some $x$, which is a sum of $m \ge 0$ elements of $\pm K$; putting $n = \max(1, m)$ gives $|\varphi_n(x)| \le m \max_K |\varphi_n| \le n \max_K |\varphi_n|$, a contradiction.
4. **Splitting.** With a basis $\varphi_1, \dots, \varphi_r$ of $L$, the map $e = (\varphi_i) : G \to \mathbb{Z}^r$ is continuous and (by step 2) surjective. Its kernel $C$ is open, complete, and totally bounded by step 1, hence compact; every compact subgroup lies in $C$; and a section of $e$ gives $G \cong C \times \mathbb{Z}^r$.

## Lean definitions and theorems

- `IsProdiscrete G`: `T2Space G`, `(𝓝 0).HasBasis` by open `AddSubgroup`s, and `CompleteSpace` for `IsTopologicalAddGroup.rightUniformSpace G`.
- `IsCompactlyGenerated G`: `∃ K, IsCompact K ∧ AddSubgroup.closure K = ⊤`.
- `IsCompactFree G`: `∀ H : AddSubgroup G, IsCompact (H : Set G) → H = ⊥`.
- `contHom G`: the `ℤ`-submodule of continuous maps in `G →+ ℤ`.

| Theorem | Statement |
|---|---|
| `isProdiscrete_of_isClosed_pi` | A closed subgroup of a product of discrete abelian groups satisfies `IsProdiscrete`. |
| `fg_quotient` | `G ⧸ U` is finitely generated for open `U`. |
| `exists_coords` | Step 1: finite-level coordinates at an open subgroup. |
| `exists_realize` | Step 2: every `ψ : contHom G →ₗ[ℤ] ℤ` is evaluation at a point. |
| `exists_escape`, `finite_contHom` | Step 3: `contHom G` is a finitely generated `ℤ`-module. |
| `exists_split`, `splitEquiv` | Step 4: `e : G →+ (Fin r → ℤ)` continuous, surjective, compact open kernel containing all compact subgroups; `G ≃ₜ+ e.ker × (Fin r → ℤ)`. |
| `rank_le_of_equiv` | `D₁ × ℤ^r ≃ₜ+ D₂ × ℤ^s` with `D₁` compact implies `s ≤ r`. |
| `structure_theorem` | Theorem 1. |
| `questions_7_8` | Corollary 2: `DiscreteTopology G`, `∃! r, Nonempty (G ≃ₜ+ (Fin r → ℤ))`, and `∃! r, Nonempty (G ≃+ (Fin r → ℤ))`. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks finite algebraic shadows of selected steps (Nöbeling colex bases of $\mathbb{Z}^X$ for $X \subseteq \{0,1\}^n$, Smith-form coordinates and torsion of $\mathbb{Z}^m / A\mathbb{Z}^k$, the disjoint-support escape functional, the word-length bound, and the splitting map; the ultrafilter realization step is proved in Lean rather than sampled in Python).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

The problem ledger, local results, competitor repositories, GitHub code search, Zenodo, arXiv, and the 16 works citing the 2015 survey (OpenAlex, including Hofmann–Morris 2021 and Morris 2023) contain no resolution of Questions 7–8.
