# Groups of singular ASMs: the minimal size for $S_n$ (O'Brien–Quinlan, Conjecture 8.2)

## Status

- **Conjecture:** Conjecture 8.2 of C. O'Brien and R. Quinlan, *Groups of singular alternating sign matrices*, *Electronic Journal of Linear Algebra* **41** (2025), 288–303, arXiv:[`2405.13611`](https://arxiv.org/abs/2405.13611): for $n > 2$, the least $k$ for which the set $SA_k$ of singular $k \times k$ alternating sign matrices contains a multiplicative group isomorphic to $S_n$ is $k = n + 4$. The paper proves $k \le n + 4$ (Theorem 5.4) and checks $n = 3, 4$ by exhaustive search.
- **Outcome:** **Proved for every $n \ge 3$.**
- **By-product:** a general bound. If $SA_k$ contains a group isomorphic to a finite group $G$, then $G$ has a faithful $\mathbb{Q}$-representation of degree $d \le k - 4$. The proof also gives a corrected proof of the paper's Theorem 3.3 (classification of nullity-two idempotent ASMs).
- **Lean 4 formalization:** [`lean/Conjectures/OBrienQuinlanASMGroup.lean`](../../lean/Conjectures/OBrienQuinlanASMGroup.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only). It has no hypotheses beyond the statement. The representation-theoretic input, that a faithful $\mathbb{Q}$-representation of $S_n$ has degree at least $n - 1$, is proved inside the file by an elementary reflection argument.
- **Python verification:** [`verify.py`](verify.py) (standard library, exact arithmetic) checks:
  - Lemma 3.2 and Theorem 3.3 for all ASMs of size $\le 7$;
  - the Theorem 5.4 construction for $n \le 5$;
  - that no 2-generated subgroup of a nullity-two $X_E$ of size $6$ or $7$ is isomorphic to $S_3$ or $S_4$.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Definitions in the Lean file

- `IsASMVec v`: every initial sum $v_0 + \dots + v_j$ lies in $\{0, 1\}$, and the total is $1$.
- `IsASM M`: all rows and columns of $M$ are ASM vectors (rational entries).
- `IsSingularASM M`: `IsASM M` and $\det M = 0$.
- `HasASMGroup k G`: there is an injective multiplicative map `G →ₙ* Matrix (Fin k) (Fin k) ℚ` with singular ASM values. Its image is a group under matrix multiplication isomorphic to $G$, and every such group arises this way.

## Lean theorems

| Theorem | Statement |
|---|---|
| `L_main` | A $\mathbb{Q}$-representation of $\mathrm{Sym}(\alpha)$, $\lvert\alpha\rvert \ge 4$, on which double transpositions act nontrivially has dimension $\ge \lvert\alpha\rvert - 1$. |
| `sn_min_faithful_dim` | Every faithful $\mathbb{Q}$-representation of $S_n$, $n \ge 3$, has dimension $\ge n - 1$. |
| `sn_faithful_irreducible` | In dimension exactly $n - 1$ its only invariant subspaces are $\bot$ and $\top$. |
| `idem_nullity_two` | Lemma 3.2: an idempotent ASM $E \ne 1$ satisfies $\dim \mathrm{Fix}(E) + 2 \le k$. |
| `nullity_two_idempotent_asm` | Theorem 3.3: an idempotent ASM of rank $k - 2$ is `E1ext s₁ s₂ s₃ s₄ s₅` or its transpose, with $s_1 < \dots < s_5$. |
| `asm_group_lower_bound` | `HasASMGroup k G`, $G$ finite $\Rightarrow$ a faithful representation $G \to \mathrm{Mat}_d(\mathbb{Q})$ with $d + 4 \le k$. |
| `no_sn_in_SA_n_add_three` | $\neg$ `HasASMGroup (n+3) (Perm (Fin n))` for $n \ge 3$. |
| `sn_lower` | `HasASMGroup k (Perm (Fin n))`, $n \ge 3$ $\Rightarrow$ $n + 4 \le k$. |
| `exists_sn_in_SA_n_add_four` | Theorem 5.4: `HasASMGroup (n+4) (Perm (Fin n))` for $n \ge 1$. |
| `obrien_quinlan_conjecture_8_2` | `sInf {k \| HasASMGroup k (Perm (Fin n))} = n + 4` for $n \ge 3$. |

`E1ext s₁ s₂ s₃ s₄ s₅` is the matrix with columns:
- column $s_1$: $e_{s_4}$;
- column $s_5$: $e_{s_2}$;
- column $s_3$: $e_{s_1} - e_{s_2} + e_{s_3} - e_{s_4} + e_{s_5}$;
- every other column $c$: $e_c$.

That is, the paper's $E_1$ placed at positions $s_1, \dots, s_5$, with the identity elsewhere.

## Proof outline

See [`PROOF.md`](PROOF.md).

1. Let $E$ be the identity of the group and $V = \mathrm{Fix}(E)$. The group acts faithfully on $V$.
2. The all-ones vector and the indicator $t$ of $C''$ are fixed and independent. Here $C''$ is the set of columns that are unit vectors in every group element and fixed by $E$, and it is permuted by the group. So the action on $V / \mathrm{span}(\mathbf{1}, t)$ is still faithful (unipotence in characteristic $0$), and $\dim V \ge n + 1$.
3. Lemma 3.2 gives nullity $\ge 2$, hence $k \ge n + 3$.
4. For $k = n + 3$, Theorem 3.3 makes $E$ (or $E^T$) an $E_1$ placement.
5. The degree bound applied to subquotients gives $\lvert C''\rvert \in \{1, n\}$.
6. Both values contradict the ASM condition: in the second case $g \mapsto \gamma_g$ is onto $\mathrm{Sym}(C'')$, and a suitable transposition breaks the alternation of column $s_3$.
7. The degree bound is proved by induction on $n$ with step $2$:
   - some transposition has a $\pm 1$-eigenspace of dimension $\le 1$;
   - after a sign twist all transpositions act as reflections;
   - the $n - 1$ root vectors $u_x = \rho((p\,x))v$ satisfy $\rho((o\,y))u_x = u_x - u_y$, which makes them independent.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (about 15 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
