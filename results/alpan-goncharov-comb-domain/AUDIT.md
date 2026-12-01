# Cross-Provider Audit: `FORM-21137` (`Conjectures.AlpanGoncharovCombDomain`)

- **Target:** G. Alpan and A. Goncharov, *Some open problems concerning orthogonal polynomials on fractals and related questions*, Dolomites Res. Notes Approx. **10** (2017) (arXiv:1612.00862), Problem 9: whether every regular, non-polar compact $K \subset \mathbb{R}$ with $\mu_K([\alpha, c]) \in \mathbb{Q}$ for all $c \in \mathbb{R} \setminus K$ ($\alpha = \min K$) is a polynomial generalized Julia set or a decreasing intersection $K = \bigcap_n F_n^{-1}([-1, 1])$ for compositions $F_n = f_n \circ \dots \circ f_1$ of admissible polynomials.
- **Files audited:**
  - `lean/Conjectures/AlpanGoncharovCombDomain.lean` (494 lines)
  - `results/alpan-goncharov-comb-domain/README.md` (46 lines)
  - `results/alpan-goncharov-comb-domain/verify.py` (430 lines)
  - `results/alpan-goncharov-comb-domain/paper.tex` (366 lines) and `paper.pdf` (105,276 bytes)
- **Overall verdict:** **PASS** (all 5 gates passed; 0 blocking issues after remediation of the two `paper.tex` defects and minor polish from prior review `42e91fc9`).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement faithfulness:** `paper.tex`, `README.md`, and `AlpanGoncharovCombDomain.lean` accurately formulate Alpan–Goncharov Problem 9 and construct uncountably many affinely inequivalent regular non-polar compact counterexamples $K = [x_*, \beta] \cup \bigcup_{k \ge 1} [a_k, b_k] \subset \mathbb{R}$ via comb domains $\Omega = \{0 < u < \pi,\ v > 0\} \setminus \bigcup_{k \ge 1} \{\pi q_k + it : 0 < t \le h_k\}$ with $q_k = (2^k - 1)/2^{k+1}$ and $h_k \to 0$, showing negative answers to both yes/no questions (both Parreau–Widom and non-Parreau–Widom families) while explicitly noting that totally disconnected $K$ and non-composed decreasing $T$-sets remain open.
- **Verbatim Scope table check:** All **26 / 26** Lean declaration names (4 definitions, 22 public theorems) listed in `README.md`'s Scope table match verbatim in `AlpanGoncharovCombDomain.lean` (0 missing).
- **Honest scope:** Both `README.md` (Status and Scope sections) and `paper.tex` (Section 5, `paper.tex:336-348`) clearly separate Lean-verified results from paper-only proofs:
  - **Formalized in Lean:** local degree and finite-set preimage multiplicity counting (`localDegree`, `preimageFinset`, `mem_preimageFinset`, `sum_count_le_card_multiset`, `sum_localDegree_fiber`, `sum_localDegree_preimage`, `sum_localDegree_sub_one_le`, `riemann_hurwitz_preimage_card`, `single_value_high_ramification`), the angle-separation and complex root-escape bounds (`sin_le_abs_sin_add_abs_sin`, `exists_angle_escape`, `exists_root_escape`), real fibers of polynomials under alternation hypotheses (`eval_map_ofReal`, `fiber_real_of_alternating_strict`, `fiber_real_of_alternating`), quadratic reflection symmetry from a singleton fiber (`single_fiber_quadratic`), rational slit abscissa properties (`combQ`, `combQ_eq`, `combQ_pos`, `combQ_lt_half`, `combQ_strictMono`, `combQ_tendsto`, `combQ_index`), and asymmetry of comb-type sets (`combSet`, `combSet_not_reflection_symmetric`, `combSet_ne_symmetric_preimage`).
  - **Proved in `paper.tex` only (not formalized in Lean):** component counting for polynomial preimages and $\mathrm{Acc}$-invariance (Lemmas 1–2), complete invariance of generalized Julia sets (Lemma 3), the local normal form $F_n - y = \phi^e$ and error bound in Theorem 1, the Rolle step in Lemma 6, the decreasing-intersection reductions of Theorem 2, the conformal comb construction and potential theory of Theorem 3, and their combination in the main theorem.

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Lean file integrity:** `lean/Conjectures/AlpanGoncharovCombDomain.lean` (494 lines, 24,011 bytes, SHA-256 `D3153EDAB515887ED3D622C279B88DE0F5076B48ABE3B4A1727991FD411A757C`, last modified `2026-12-01 08:42:12`) was not modified after the prior Gate-2 Tincan verification; no Tincan re-run was required.
- **Independent build on Tincan (`mickeyd`):**
  - `lake build Conjectures.AlpanGoncharovCombDomain` — Tincan Job ID `bc87f7242f9179942d48190b` (`rc=0`, 0 diagnostics).
- **Independent `#print axioms` audit on ALL public theorems (`mickeyd`):**
  - Tincan Job ID `202413cffb34ab3c959a957e`.
  - Public theorems audited: **22 / 22** (100% coverage).
  - Allowed axioms only: union across all 22 public theorems is strictly `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- Re-ran `python tools/verify_result.py --lean Conjectures.AlpanGoncharovCombDomain --dir results/alpan-goncharov-comb-domain --skip-lean` after the `paper.tex` fixes and `paper.pdf` rebuild:
  - `[PASS] Forbidden tokens: 0 hits in AlpanGoncharovCombDomain.lean`
  - `[PASS] Markdown & LaTeX style lint clean in alpan-goncharov-comb-domain`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (105,276 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **File & LaTeX hygiene checks:**
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 disallowed operator macros, 7/7 citations (`AG`, `EY`, `FS`, `MO`, `Pom`, `Ran`, `Totik`) matching 7/7 bibitems (0 missing, 0 uncited), all cross-references resolving cleanly (0 undefined refs).
  - `paper.pdf`: freshly compiled after the final `paper.tex` edit (`09:21:55` vs `09:21:23`).
  - `README.md` (46 lines) and `verify.py` (430 lines, SHA-256 `C8CA5A6719332C041586AA1DD1E533EB0529FAADFC5679685FB0D8169437004B`): untouched since the prior audit; `verify.py` is stdlib-only and passes under `-O -W error`.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Remediation verification of prior review `42e91fc9` findings:**
  1. `paper.tex:264-269` (proof of Theorem 3 / `thm:comb`, boundary correspondence at $\pi/2$): replaced the half-disc with the thin rectangle $((\pi/2 - \delta, \pi/2 + \delta) \times (0, \varepsilon)) \cap \Omega$, choosing $\delta > 0$ with $\pi/2 - \delta \ne \pi q_k$ small enough that every slit $S_k$ meeting $(\pi/2 - \delta, \pi/2)$ has $h_k < \varepsilon$. Because $h_k \to 0$, $\max\{h_k : \pi q_k \in (\pi/2 - \delta, \pi/2)\} < \varepsilon$, leaving an unobstructed horizontal top strip inside the rectangle to which every point connects vertically; hence the neighborhood is connected and separated from $\Omega$ by a single polygonal crosscut of diameter $\sqrt{(2\delta)^2 + \varepsilon^2} \le 2\delta + \varepsilon \to 0$, proving that $\pi/2$ carries a unique prime end.
  2. `paper.tex:278-282` (proof of Theorem 3 / `thm:comb`, Green's function asymptotics): clarified that $w \mapsto -\cos w$ maps the full half-strip $\{0 < u < \pi,\ v > 0\}$ conformally onto $\mathbb{C}_+$ (sending horizontal lines $v = \text{const}$ to confocal upper half-ellipses), so with $M := \max_k h_k > 0$ it maps the slit-free region $\{0 < u < \pi,\ v > M\} \subset \Omega$ conformally onto the exterior of a closed half-ellipse in $\mathbb{C}_+$ (a punctured neighborhood of $\infty$ in $\mathbb{C}_+$). Since $\Phi = -\cos \Theta$ is real on large real $z$, Schwarz reflection makes $\Phi$ conformal in a punctured neighborhood of $\infty$ with a simple pole $\Phi(z) = Az + B + O(1/z)$ ($A > 0$).
  3. `paper.tex:345-348` (Section 5, Formalisation): minor polish applied so that the paper-only list explicitly includes the decreasing-intersection reductions of `Theorem~\ref{thm:admissible}` and the combination in `Theorem~\ref{thm:main}`, matching `README.md`.
- **End-to-end consistency:** All lemmas, theorems, and remarks in `paper.tex` and all exact/numerical checks in `verify.py` (exact asymmetric admissible quartic, finite comb $T$-set polynomials for $N \le 3$ with contour-integral gap mass checks to $< 10^{-11}$, Riemann–Hurwitz, angle-escape, and asymmetry checks) are mutually consistent with zero blocking gaps.

---

## Gate 5 — Sign-Off: PASS

All five gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying `lean/Conjectures.lean`, root `README.md`, `AlpanGoncharovCombDomain.lean`, `verify.py`, `results/alpan-goncharov-comb-domain/README.md`, or `paper.tex`.
