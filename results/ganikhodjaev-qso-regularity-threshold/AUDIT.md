# Cross-Provider Audit: `FORM-20023` (`Conjectures.GanikhodjaevQsoRegularityThreshold`)

- **Target:** R. N. Ganikhodzhaev & U. A. Rozikov, *Quadratic stochastic operators: results and open problems*, arXiv:0902.4207v2 (also R. Ganikhodjaev, F. Mukhamedov & U. Rozikov, IDAQP 14(2) (2011), 279–335, doi:10.1142/S0219025711004365), Problem 12: find the least threshold $\alpha_m$ ($m \ge 3$) such that every quadratic stochastic operator (QSO) $V(x)_k = \sum_{i,j} P_{ij,k} x_i x_j$ on $S^{m-1}$ with $P_{ij,k} > \alpha_m$ is regular.
- **Files audited:**
  - `lean/Conjectures/GanikhodjaevQsoRegularityThreshold.lean` (1,534 lines, 81,882 bytes)
  - `results/ganikhodjaev-qso-regularity-threshold/README.md` (79 lines, 10,245 bytes)
  - `results/ganikhodjaev-qso-regularity-threshold/verify.py` (576 lines, 23,838 bytes)
  - `results/ganikhodjaev-qso-regularity-threshold/paper.tex` (307 lines, 16,444 bytes) and `paper.pdf` (98,408 bytes)
- **Overall verdict:** **PASS** (all 5 gates passed independently; 0 blocking issues).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement faithfulness:** `paper.tex`, `README.md`, and `GanikhodjaevQsoRegularityThreshold.lean` faithfully formulate Problem 12 of Ganikhodzhaev–Rozikov / Ganikhodjaev–Mukhamedov–Rozikov with zero vacuous or weakened definitions:
  - `simplex m` is $\{x \in \mathbb{R}^m : (\forall i,\, 0 \le x_i) \wedge \sum_i x_i = 1\}$, and `simplexAlpha m α` is $S_\alpha = \{x \in \mathbb{R}^m : (\forall i,\, \alpha \le x_i) \wedge \sum_i x_i = 1\}$.
  - `IsHeredity α P` encodes $P_{ij,k} \ge \alpha$, symmetry $P_{ij,k} = P_{ji,k}$, and row stochasticity $\sum_k P_{ij,k} = 1$ (with a standard QSO given by `IsHeredity 0 P`).
  - `qso P x k = ∑ i, ∑ j, P i j k * x i * x j` and `IsRegular P` requires that every trajectory `(qso P)^[n] x` starting in `simplex m` converges (`∃ y, Tendsto (fun n => (qso P)^[n] x) atTop (𝓝 y)`).
  - `alphaStar m = (1 - 1 / Real.sqrt (m + 1)) / (2 * m)`, and `alphaStar_isLeast` establishes `IsLeast {a : ℝ | ∀ P, IsHeredity 0 P → (∀ i j k, a < P i j k) → IsRegular P} (alphaStar (n + 3))` for every $m = n + 3 \ge 3$, with sufficiency proved in closed form (`P_{ij,k} ≥ α_m` via `regular_of_alphaStar_le` / `isRegular_of_alphaStar_le`) and necessity witnessed by the explicit period-2 QSO family `cycP` (`not_regular_below`, `exists_not_regular_above`).
- **Verbatim Scope table check:** All **150 / 150** public Lean declarations (**21** definitions, **129** public theorems, **0** private declarations) listed in `README.md`'s Scope table match verbatim in `GanikhodjaevQsoRegularityThreshold.lean` (0 missing, 0 extra, 0 duplicates).
- **No hardcoded row numbers:** Verified 0 occurrences of hardcoded row numbers or `FORM`/`ARXM` IDs in `results/ganikhodjaev-qso-regularity-threshold/README.md`.
- **Honest scope and attribution:** Both `README.md` (Status and Scope sections) and `paper.tex` (Sections 1, 6, 7, 8) accurately credit prior work—Ganikhodzhaev–Sarymsakov (1988) for $\alpha_m \le 1/(2m)$, Ganikhodjaev–Mukhamedov–Rozikov (2011) for Problem 12, and Y. Shmalo (`doi:10.5281/zenodo.24237325`, 2026) for $\alpha_2 = (3 - \sqrt{7})/4$, the lower-bound period-2 family used here, and a non-matching upper bound—and cleanly separate Lean-proved results from paper/Python-only items:
  - **Formalized in Lean:** full setup and reduction to $S_\alpha$; threshold identities for $\alpha_m, \lambda_m^*, s_m$ (including $\alpha_3 = 1/12$, the root equation $8\alpha_2^2 - 12\alpha_2 + 1 = 0$, and $\alpha_2^\Phi < (3 - \sqrt{7})/2$); hybrid $\ell^1$–Thompson metric $\Phi_s$ (metric axioms, equivalence with $\ell^1$, continuity on $S_\alpha \times S_\alpha$); pair inequalities, one-step $\ell^1$ and Thompson contractions (including strict forms), uniform contraction and geometric convergence for $\alpha > \alpha_m$ (`uniform_contraction`, `geometric_rate`); Edelstein-type convergence principle (`tendsto_of_sq_strict`) and closed-threshold regularity for all $m \ge 1$ (`regular_of_alphaStar_le`, `isRegular_of_alphaStar_le`); `theorem7_two_not_least`; Shmalo's period-2 family `cycP` and necessity for all $m \ge 3$ (`not_regular_below`, `exists_not_regular_above`, `alphaStar_isLeast`).
  - **Proved in `paper.tex` and checked by `verify.py` only (not formalized in Lean):** Shmalo's exact $m = 2$ threshold proof $\alpha_2 = (3 - \sqrt{7})/4$ (Lean proves only the quadratic root identity and that $(3 - \sqrt{7})/2$ is not least) and the $m = 2$ rational 2-cycle example at $\alpha = 2/23$.

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Lean file integrity:** `lean/Conjectures/GanikhodjaevQsoRegularityThreshold.lean` (1,534 lines, 81,882 bytes, SHA-256 `6A658456CBDFFD9BC97883B87E6C5B8DA68167D426F3FEC8035FA18A8C240E54`, last modified `2026-12-01 18:08:01`).
- **Independent build on Tincan (`tars`):**
  - `python tools/tincan_run.py --node tars lean Conjectures.GanikhodjaevQsoRegularityThreshold` — Tincan Job ID `16c3fc7fdcddf1b43b39ace3` (`ok=True`, `rc=0`, `184.75s`, `leanprover/lean4:v4.33.1`, `Build completed successfully (8706 jobs)`, 0 errors/warnings/info).
- **Independent `#print axioms` audit on ALL public theorems (`tars`):**
  - `python tools/tincan_run.py --node tars --wait 300 axioms Conjectures.GanikhodjaevQsoRegularityThreshold ...` (ephemeral staged `Conjectures/_AxiomCheck.lean`; zero files added to `lean/`) — Tincan Job ID `45ec19d92d5ccc62a6b2dc1f` (`ok=True`, `rc=0`, `22.94s`).
  - Public theorems audited: **129 / 129** (100% coverage; 125 with axioms, 4 axiom-free; 0 missing, 0 extra).
  - Allowed axioms only: union across all 129 public theorems is strictly `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- Ran `python tools/verify_result.py --lean Conjectures.GanikhodjaevQsoRegularityThreshold --dir results/ganikhodjaev-qso-regularity-threshold --skip-lean`:
  - `[PASS] Forbidden tokens: 0 hits in GanikhodjaevQsoRegularityThreshold.lean`
  - `[PASS] Markdown & LaTeX style lint clean in ganikhodjaev-qso-regularity-threshold`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (98,408 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **File & LaTeX hygiene checks:**
  - `GanikhodjaevQsoRegularityThreshold.lean`: 0 forbidden tokens even inside comments (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `ofReduceBool`, `trustCompiler`, `TODO`, `FIXME`, `HACK`); all 150 public declaration names (129 theorems, 21 definitions) are ASCII and non-dotted.
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 disallowed operator macros, 4/4 citations (`GMR`, `GR`, `GS`, `Sh`) matching 4/4 bibitems (0 missing, 0 uncited), and 13/13 labels matching 13/13 cross-references (0 undefined, 0 unreferenced).
  - `README.md`: 0 disallowed operator macros, 0 hardcoded row numbers.
  - `verify.py` (576 lines, 23,838 bytes, SHA-256 `094238B09F280D153FD456150459765313FABFFD0039254073F55DF0172B1C35`): stdlib-only (`decimal`, `fractions`, `itertools`, `math`, `random`) and passes cleanly under `python -O -W error`.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Metric and one-step estimates (`paper.tex:88-186`):** Checked every algebraic identity in Lemma 1 (`lem:metric`, including all sign-case polynomial factorizations for the triangle inequality of $|a-b|/(a+b)$), Lemma 2 (`lem:pair`, both the $\ell^1$ pair inequality and the four-quadrant inequality), Lemma 3 (`lem:l1`, $\beta X \le 2\beta\ell - \frac12\ell^2 \le 8s(1-s)\beta^2$ and strict form), and Lemma 4 (`lem:tau`, both $\beta \ge 1$ and $\beta < 1$ branches). All inequalities match Lean and `verify.py` verbatim.
- **Sufficiency (`paper.tex:187-230`):** Checked $\lambda_m^* s_m^2 = \alpha_m$, $2\lambda_m^*(1 - s_m) = 1$, $s_m \le 1/2$, uniform contraction $q(m, \alpha, s_m) < 1$ for $\alpha > \alpha_m$, strict $\Phi_{s_m}$-contraction of $V^2$ for $\alpha \ge \alpha_m$, and Proposition 1 (`prop:edel`) on compact $S_\alpha$.
- **Necessity (`paper.tex:232-265`):** Checked Shmalo's offspring map $t(i,j)$ (matching `cycTarget` in Lean and `cyc_target` in `verify.py`), the discriminant identity $m D = (m+1)(2\lambda - 1)^2 - 1 > 0$, positivity $c\lambda = \alpha((m-3)(1-\lambda) + 3) > 0$, and the exact period-2 equations $Vu = v$, $Vv = u$ with $u, v \in S_\alpha$, $u \ne v$.
- **Case $m = 2$ and attributions (`paper.tex:267-278`):** Checked $\alpha_2^\Phi = \frac14(1 - 1/\sqrt{3}) \approx 0.1057 < \frac12(3 - \sqrt{7}) \approx 0.1771$, Shmalo's exact value $\alpha_2 = \frac14(3 - \sqrt{7}) \approx 0.0886$ (root of $8\alpha^2 - 12\alpha + 1 = 0$), the factor-of-2 diagnosis ($\gamma = m\alpha = 2\alpha_2$), and the exact rational 2-cycle $\frac{6}{19} \leftrightarrow \frac{9}{19}$ for $V(t, 1-t)_1 = \frac{2}{23} + \frac{19}{23}(1-t)^2$ at $\alpha = \frac{2}{23} < \alpha_2$. All 7 test suites in `verify.py` agree with `paper.tex` and Lean, and attributions to Ganikhodzhaev–Sarymsakov (1988), Ganikhodjaev–Mukhamedov–Rozikov (2011), and Shmalo (2026) are accurate and complete.

---

## Gate 5 — Sign-Off: PASS

All five gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying `lean/Conjectures.lean`, root `README.md`, `GanikhodjaevQsoRegularityThreshold.lean`, `verify.py`, `results/ganikhodjaev-qso-regularity-threshold/README.md`, `paper.tex`, or `paper.pdf`.
