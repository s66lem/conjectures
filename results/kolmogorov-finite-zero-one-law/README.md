# A finite Kolmogorov 0–1 law for complexity profiles

## Status

- **Problem:** Question 5 of A. Romashchenko, A. Shen, and M. Zimand, *27 Open Problems in Kolmogorov Complexity*, [arXiv:2203.15109v1](https://arxiv.org/abs/2203.15109v1) (2022), Section 3 (catalog ID `ARXC-30014`): "For a given string $x$ and given $k$, we consider the set of profiles of $(k+1)$-tuples $(x, y_1, \ldots, y_k)$ for all $k$-tuples $y_1,\ldots,y_k$. This set depends only on $x$; is it true that this set (for given $k$), considered with logarithmic precision, depends only on the *complexity* of $x$?"
- **Outcome:** **Resolved affirmatively for every fixed $k \ge 1$.** Whenever $\mathrm{C}(x^*) = \mathrm{C}(x)$, every $(k+1)$-tuple complexity profile realized by $(x^*, y_1^*, \dots, y_k^*)$ is matched by some $(x, v_1, \dots, v_k)$ within $C_k \lfloor \log_2(\mathrm{C}(x^*, y_1^*, \dots, y_k^*) + 2) \rfloor$ on every nonempty subset $I \subseteq \{0, \dots, k\}$. The same proof yields a mutually independent $m$-tuple extension, an $m$-copy independent profile-preserving sampling theorem, and a sharp cover-size lower bound at the Gács–Körner density boundary.
- **Lean 4 formalization:** [`lean/Conjectures/KolmogorovFiniteZeroOneLaw.lean`](../../lean/Conjectures/KolmogorovFiniteZeroOneLaw.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Fix an optimal universal plain decompressor $U : \{0,1\}^* \times \{0,1\}^* \rightharpoonup \{0,1\}^*$ and define plain conditional and unconditional Kolmogorov complexity $\mathrm{C}(z \mid y) := \min \{|p| : U(p, y) = z\}$ and $\mathrm{C}(z) := \mathrm{C}(z \mid \varepsilon)$. For a tuple $u = (u_0, \dots, u_{r-1})$ and nonempty $I \subseteq \{0, \dots, r-1\}$, let $u_I$ denote the canonical encoding of the sub-tuple indexed by $I$ in ascending order.

**Theorem 1 (Finite Kolmogorov 0–1 law, Question 5).** For every integer $k \ge 1$ and optimal universal decompressor $U$, there exists a constant $C_k$ such that for all strings $x^*, x \in \{0,1\}^*$ with $\mathrm{C}(x^*) = \mathrm{C}(x)$ and every $k$-tuple $(y_1^*, \dots, y_k^*)$, there exists a $k$-tuple $(v_1, \dots, v_k)$ such that for every nonempty $I \subseteq \{0, \dots, k\}$,
$$\bigl| \mathrm{C}((x, v)_I) - \mathrm{C}((x^*, y^*)_I) \bigr| \le C_k \lfloor \log_2(\mathrm{C}(x^*, y^*) + 2) \rfloor.$$

**Theorem 2 (Mutually independent $m$-tuple extension).** For fixed $m, k \ge 1$ and independence slack $\alpha \ge 0$, if $\mathrm{C}(x_i^*) = \mathrm{C}(x_i) = n_i$ for all $i$ and both $(x_1^*, \dots, x_m^*)$ and $(x_1, \dots, x_m)$ have joint complexity at least $\sum_{i=1}^m n_i - \alpha \lfloor \log_2(N + 2) \rfloor$, then every extending $(m+k)$-tuple profile of $x^*$ transfers to $x$ within $C_{m,k,\alpha} \lfloor \log_2(N + 2) \rfloor$.

**Theorem 3 (Independent profile-preserving copies).** For fixed $k \ge 1$, every $k$-tuple $x$ with $N = \mathrm{C}(x)$, and every $m \ge 1$, there exist $m$ tuples $y^{(0)}, \dots, y^{(m-1)}$ each matching the profile of $x$ within $C_k \lfloor \log_2(N + 2) \rfloor$ while satisfying $\mathrm{C}(y^{(j)} \mid x, y^{(0)}, \dots, y^{(j-1)}) \ge \mathrm{C}(y^{(j)}) - C_k \lfloor \log_2(N + 2) \rfloor$ and $\mathrm{I}(x : y^{(j)}) \le C_k \lfloor \log_2(N + 2) \rfloor$.

**Proposition 4 (Gács–Körner cover-size obstruction).** Any product XOR-shift cover of $\mathbb{F}_2^{n_1} \times \mathbb{F}_2^{n_2}$ by a subset $A$ of cardinality at most $2^{n_1 + n_2 - I}$ requires at least $2^I$ shifts and therefore contains a shift of complexity at least $I$.

## Proof outline

For $k \ge 3$, the entropic cone is not finitely generated (Matúš 2007), so no explicit profile synthesis is used. Instead:

1. **Step 0 (Canonical shortest programs):** Replace $x^*, x$ by their first halting programs $p^*, p \in \{0,1\}^n$ in a canonical dovetailing of $U$, changing sub-tuple complexities by $O(\log N)$.
2. **Step 1 ($\Sigma_1^0$ profile-tight enumeration $S(P)$):** Enumerate all tuples satisfying both $\mathrm{C}(u_I) \le P_I$ and the Kolmogorov–Levin conditional upper bounds $\mathrm{C}(u_J \mid u_I) \le N + c_0 L_N - P_I$. Index coding gives $|S(P)| \ge 2^{N - c_1 L_N}$.
3. **Step 2 (Computable heavy-fiber snapshot):** Pure-integer double counting with threshold $L = 2^{\max(0, N - (n + (c_1 + 2) L_N))}$ yields a computable snapshot $(A^*, F^*)$ determined solely from $(n, P)$ (independent of the later slack $d$), with $|A^*| \ge 2^{n - c_3 L_N}$ and $|F^*(w)| \ge L$.
4. **Step 3 (Deterministic greedy XOR-shift cover):** Using $2(D - 1)^D < D^D$ and double counting on $\mathbb{F}_2^n$, $M = n \cdot 2^{c_3 L_N}$ deterministic greedy shifts cover $\mathbb{F}_2^n$, each of complexity $O_k(L_N)$.
5. **Step 4 ($P_I$-cancellation and $\Sigma_1^0$ bad-fiber elimination):** Multiplying the $< 2^{P_I - d}$ low-complexity projections by the $< 2^{N + c_0 L_N - P_I + 1}$ conditional completions cancels $P_I$ identically. Because $(A^*, F^*)$ is fixed and finite before enumerating $B(d)$, every element of $\mathrm{Bad}(A^*, d)$ has complexity strictly smaller than $\mathrm{C}(p \oplus r_j^*)$, guaranteeing a good fiber element $(u_0, v) \in S(P) \setminus B(d)$ whose first coordinate shifts back to $p$ and decodes to $x$.

## Lean definitions and theorems

- `UniversalDecompressor` / `stdUniversal`: optimal `Partrec₂` plain decompressor; `stdUniversal` is constructed directly from Mathlib's `Nat.Partrec.Code.eval`.
- `C U z y`, `C0 U z`, `mutualInfo U a b`: plain conditional complexity, unconditional complexity, and algorithmic mutual information over `Str := List Bool`.
- `encodeTuple`, `subtuple`: canonical tuple and sub-tuple encodings (`subtuple u {i} = u i`, `subtuple u Finset.univ = encodeTuple u`).
- `greedyXorCover`: deterministic `Primrec` greedy XOR-shift cover on `{0,1}^n`.

| Theorem | Statement |
|---|---|
| `stdUniversal` | Concrete `UniversalDecompressor` built from `Nat.Partrec.Code.eval`. |
| `C_le_of_partrec`, `C_invariance` | Invariance theorem for plain Kolmogorov complexity. |
| `C_first_program_close` | Step 0 reduction from arbitrary strings to fixed-length canonical shortest programs. |
| `kolmogorov_levin_complexity_scale` | Lemma 1: $\mathrm{C}(b \mid a) + \mathrm{C}(a) \le \mathrm{C}(a, b) + c_{\mathrm{KL}} \lfloor \log_2(\mathrm{C}(a, b) + 2) \rfloor$. |
| `greedy_xor_cover_complete` | Pure-integer greedy XOR-shift covering in $M = n D$ shifts. |
| `heavy_fiber_lower_bound`, `bad_fiber_upper_bound` | Pure-integer heavy-fiber double counting and bad-fiber cancellation. |
| `profile_transport_fixed_length` | Core profile-transport engine for fixed-length incompressible $m$-tuples. |
| `kolmogorov_zero_one_law_independent_m_tuples` | Theorem 2: mutually independent $m$-tuple 0–1 law for all $m, k \ge 1$. |
| `kolmogorov_finite_zero_one_law`, `kolmogorov_finite_zero_one_law_hausdorff` | Theorem 1: affirmative resolution of `ARXC-30014` Question 5 (and bounded-complexity Hausdorff form) for all $k \ge 1$. |
| `kolmogorov_zero_one_law_near_equal` | Near-equal complexity corollary for $|\mathrm{C}(x^*) - \mathrm{C}(x)| \le \Delta$. |
| `exists_independent_profile_copies` | Theorem 3: $m$ mutually independent profile-matching copies for any $k$-tuple. |
| `gacs_korner_cover_lower_bound` | Proposition 4: sharp cover-size and shift-complexity lower bound for correlated pairs. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks bijective coding, prefix-free bounds, pure-integer greedy XOR covers, heavy-fiber double counting, acyclicity of the 20-constant dependency DAG, an end-to-end concrete finite model ($n = 5, k = 2$), and the Gács–Körner cover bound.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

Checks across the problem ledger, local results, competitor repositories, GitHub, Zenodo, arXiv, and OpenAlex found no proof for general $k \ge 1$ (in particular $k \ge 3$). Recent arXiv papers by Romashchenko and Vereshchagin resolve other problems from `arXiv:2203.15109v1` (Questions 1, 19, and 20), and a 2026 SSRN note by T. Topal treats only the elementary $k = 1$ case.
