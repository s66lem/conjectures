# Cross-Provider Audit: `ARXP-30028` (`Conjectures.AgatesBombieriWeylEDDegree`)

- **Target:** *Geometry of tensors: open problems and research directions* (AGATES kickoff workshop, Warsaw 2022, arXiv:2304.10570), Part 2, Problem 14: determine the Bombieri–Weyl (Frobenius) Euclidean distance degree $\mathrm{EDdeg}_{\mathrm{BW}}(\sigma_2(v_d(\mathbb{P}^1)))$ for $d \ge 4$.
- **Files audited:**
  - `lean/Conjectures/AgatesBombieriWeylEDDegree.lean` (525 lines)
  - `results/agates-bombieri-weyl-ed-degree/README.md` (63 lines)
  - `results/agates-bombieri-weyl-ed-degree/verify.py` (1,089 lines)
  - `results/agates-bombieri-weyl-ed-degree/paper.tex` (450 lines) and `paper.pdf` (112,628 bytes)
- **Overall verdict:** **PASS** (all 5 gates passed; 0 blocking issues after remediation of the three `paper.tex` defects from prior review `9ac01204`).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement faithfulness:** `paper.tex`, `README.md`, and `AgatesBombieriWeylEDDegree.lean` accurately formulate AGATES Part 2, Problem 14: for $X_d = \sigma_2(v_d(\mathbb{P}^1)) \subset \mathbb{P}^d$ ($d \ge 4$) under the Bombieri–Weyl inner product,
  $$\mathrm{EDdeg}_{\mathrm{BW}}(X_d) = \frac{3d^2 - 9d + 2}{2} = \mathrm{gEDdeg}(X_d) - 2\mu_d,$$
  where $\mathrm{gEDdeg}(X_d) = \frac{9d^2 - 39d + 38}{2}$ (generic inner product, Ottaviani–Spaenlehauer–Sturmfels 2014) and $\mu_d = 3\binom{d-2}{2}$ is the local length at each of the two isotropic points $P_\pm = [(x \pm iy)^2]$.
- **Verbatim Scope table check:** All **45 / 45** Lean declaration names listed in `README.md`'s Scope table match verbatim in `AgatesBombieriWeylEDDegree.lean` (0 missing).
- **Honest scope:** Both `README.md` (Status and Scope sections) and `paper.tex` (Section 6) accurately separate what is formalized in Lean from what is proved in `paper.tex` and verified numerically in `verify.py`:
  - **Formalized in Lean:** polar degrees (`polar1`, `polar2`, `polar3`), `gEDdeg`, `porteousDeg`, `mu`, `bwEDdeg`, closed forms and small-$d$ tables (`porteousDeg_eq_gEDdeg`, `two_mul_gEDdeg`, `two_mul_mu`, `two_mul_mu_le_gEDdeg`, `two_mul_bwEDdeg`, `gEDdeg_sub_bwEDdeg`, `bwEDdeg_table`, `gEDdeg_table`), Chern-class inverse (`one_sub_three_X_pow`, `porteous_chern_inverse`), Hilbert series identity and evaluation at $t = 1$ (`hilbertNum`, `hilbertPoly`, `hilbert_series_identity`, `hilbertPoly_eval_one`), chart entries and weighted homogeneity / anti-diagonal / origin rank-drop properties of $L(Q)$ (`qc`, `q2c`, `bwWeight`, `Lent`, `rhs`, `Lent_weighted_homogeneous`, `Lent_eq_zero_of_lt`, `Lent_antidiag`, `Lent_origin_eq_zero_of_lt`, `Lent_origin_rank_drop`, `rhs_origin`), $d = 4$ explicit entries (`Lent_four_one`, `Lent_four_two`, `d4_isolated`), the distinct-root base-locus core (`base_locus_distinct_roots`), all three cases of the isolatedness theorem for $M_{\mathrm{bot}}$ including strict convexity (`isolated_case_c_zero`, `isolated_case_double_root`, `isolated_case_distinct_roots`, `eq_of_normSq_eq`), and the apolar monomial coefficient identity (`apolar_coeff_identity`).
  - **Proved in `paper.tex` only (not formalized in Lean):** the catalecticant characterization of $\widehat{X}_d$, $\widehat{C}_d$, and tangent spaces (Proposition 2); reduction to the degeneracy locus $D(\Phi_f)$ and reduction of the kernel argument to the three cases; the Thom–Porteous degree count and generic smoothness (Proposition 4); Schur-complement elimination and row reduction; the Hilbert–Burch resolution, Cohen–Macaulayness, and flat degeneration identifying $\mu_d = H_d(1)$; and the polar-degree intersection integrals.

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Lean file integrity:** `lean/Conjectures/AgatesBombieriWeylEDDegree.lean` (525 lines, 23,974 bytes, SHA-256 `7864858DC6DCE2ED0785F964F1AEA3F403916659CEC8CEFF710834649BBB2819`, last modified `2026-12-01 08:28:59`) was not modified after the prior Gate-2 Tincan verification; no Tincan re-run was required.
- **Independent build on Tincan (`tars`):**
  - `lake build Conjectures.AgatesBombieriWeylEDDegree` — Tincan Job ID `b0d04f589707afadff5a1bda` (`rc=0`, 0 diagnostics).
- **Independent `#print axioms` audit on ALL public theorems (`tars`):**
  - Tincan Job ID `0fbed6ef0d5f92a4490f2a69`.
  - Public theorems audited: **31 / 31** (100% coverage).
  - Allowed axioms only: union across all 31 public theorems is strictly `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- Re-ran `python tools/verify_result.py --lean Conjectures.AgatesBombieriWeylEDDegree --dir results/agates-bombieri-weyl-ed-degree --skip-lean` after the `paper.tex` fixes and `paper.pdf` rebuild:
  - `[PASS] Forbidden tokens: 0 hits in AgatesBombieriWeylEDDegree.lean`
  - `[PASS] Markdown & LaTeX style lint clean in agates-bombieri-weyl-ed-degree`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (112,628 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **File & LaTeX hygiene checks:**
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 disallowed operator macros, 7/7 citations (`AGATES`, `DHOST`, `Eisenbud`, `Fulton`, `Matsumura`, `OSS`, `Panah`) matching 7/7 bibitems (0 missing, 0 uncited), all `\ref`/`\eqref` resolving cleanly.
  - `paper.pdf`: freshly compiled after the final `paper.tex` edit (`08:46:38` vs `08:46:11`).
  - `README.md` and `verify.py`: untouched since the prior audit; `verify.py` is stdlib-only and passes under `-O -W error`.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Remediation verification of prior review `9ac01204` findings:**
  1. `paper.tex:220-233` (proof of Proposition 4 / `prop:count`): replaced the ill-defined trivial product with the total space $E$ of the vector bundle $\mathcal{O}_{\mathbb{P}^2}(-2) \otimes S^{d-4}V$ over $\mathbb{P}^2 \setminus \{P_\pm\}$ (smooth of dimension $2 + (d - 3) = d - 1$). Under scaling $Q \mapsto \lambda Q$, fibers of $\mathcal{O}_{\mathbb{P}^2}(-2)$ scale as $\lambda^{-2}$, so $Q^2 R \in S^d V$ is canonically well-defined via $\mathcal{O}_{\mathbb{P}^2}(2) \otimes \mathcal{O}_{\mathbb{P}^2}(-2) \cong \mathcal{O}_{\mathbb{P}^2}$, consistent with $\Phi_f : \mathcal{O}_{\mathbb{P}^2}(-3)^{d-3} \oplus \mathcal{O}_{\mathbb{P}^2}(-1) \to \mathcal{O}_{\mathbb{P}^2}^{d-1}$. The incidence variety $\mathcal{I} \subset E \times S^d V$ is an affine rank-$2$ bundle over $E$ (smooth of dimension $d + 1$), the singular locus $g \in \widehat{C}_d$ has dimension at most $2 + 1 + (d - 3) = d$, and every smooth critical point determines a unique $R$ in the fiber over $[Q]$ (equivalently a unique $Q^2 R \in Q^2 S^{d-4}V$) by full rank of $L(Q)$ (Theorem 3).
  2. `paper.tex:141-146` (proof of Proposition 2 / `prop:tangent`): explicitly handles both cases of $\mathrm{rank}\,\mathrm{Cat}_2(g) \le 1$: if $\dim\ker\mathrm{Cat}_2(g) = 3$, then $g = 0 \in \widehat{C}_d$; if $\dim\ker\mathrm{Cat}_2(g) = 2$ (so $g \ne 0$), any two independent $Q_1, Q_2 \in \ker\mathrm{Cat}_2(g)$ cannot be coprime (else the Koszul sequence gives $(Q_1, Q_2)_d = S^d V$ for $d \ge 3$, forcing $g \perp S^d V$, i.e. $g = 0$), hence share a linear factor $m$, giving $\ker\mathrm{Cat}_2(g) = m \cdot V$, whence $\partial_x(m(\partial)g) = \partial_y(m(\partial)g) = 0$ and (since $d - 1 > 0$) $m(\partial)g = 0$, so $g$ is a $d$-th power of a linear form.
  3. `paper.tex:90` & `426-429`: added author `B.~Sefat Panah`, journal details `Comm.\ Algebra 54 (2026), no.~2, 610--618; arXiv:2306.13464`, and updated cite key `CEL` $\to$ `Panah` consistently throughout (`0` stale `CEL` references remain).
- **End-to-end consistency:** All sections of `paper.tex` and all exact/numerical checks in `verify.py` (apolar identity, isotropic pairing, tangent spaces for $4 \le d \le 9$, rank/weights/colength $\mu_d$ over two primes for $4 \le d \le 12$, $d = 4$ resultant check, Hilbert series and Chern inverse for $3 \le d \le 39$, and direct Newton solves finding $7, 16, 28$ critical points for $d = 4, 5, 6$) are mutually consistent with zero blocking gaps.

---

## Gate 5 — Sign-Off: PASS

All five gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying `lean/Conjectures.lean`, root `README.md`, `AgatesBombieriWeylEDDegree.lean`, `verify.py`, `results/agates-bombieri-weyl-ed-degree/README.md`, or `paper.tex`.
