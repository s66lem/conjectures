# Independent 5-Gate Gold-Standard Audit — `Conjectures.GarciaRamosTorusUniqueMME` (`FORM-21805`)

- **Problem:** F. García-Ramos, *Open questions in descriptive set theory and dynamical systems* (`arXiv:2305.00248`, Section 2.1, Question 2.6; catalog umbrella `FORM-21805`).
- **Auditor:** Independent cross-provider review sub-agent (`gemini-4-neon`).
- **Date:** 2026-12-01.
- **Lean module:** [`lean/Conjectures/GarciaRamosTorusUniqueMME.lean`](../../lean/Conjectures/GarciaRamosTorusUniqueMME.lean) (namespace `GarciaRamosTorusUniqueMME`, 1,542 lines).
- **Lean file SHA-256:** `29759382af7f5962ac8880aaa536d0c68678046e13548403c9737a9daad4c1f1`
- **Package directory:** `results/garcia-ramos-torus-unique-mme/` ([`README.md`](README.md), [`verify.py`](verify.py), [`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)).
- **Overall Verdict:** **PASS (5/5 gates passed; 0 blocking defects)**

---

## Gate Summary

| Gate | Verdict | Key Evidence |
|---|---|---|
| Gate 1: Faithfulness & Scope | **PASS** | Explicit construction matches `SOLUTION.md`; 213/213 public declarations matched in `README.md` Scope table (0 missing, 0 extra, 0 duplicates); honest Lean-vs-paper separation, open diffeomorphism variant, and PR `#1853` Q1.6 caveat present in both `README.md` and `paper.tex`; 0 hardcoded row numbers, 0 forbidden operatorname macros, 0 local file-URI links. |
| Gate 2: Independent Tincan Build & Axiom Audit | **PASS** | `lake build Conjectures.GarciaRamosTorusUniqueMME` passed on Tincan node `ash` (job `23b8ecb2098faea96e4f6d8c`, `rc=0`, 0 errors/warnings/info); `#print axioms` audited all 213 public declarations (172 theorems + 41 defs) on Tincan node `samantha` (job `7b78d1bfb5d60dae37b79b0e`, `rc=0`), all strictly within `[propext, Classical.choice, Quot.sound]`. |
| Gate 3: Zero Forbidden Tokens & Naming | **PASS** | `verify_result.py --skip-lean` printed `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`; independent scan confirmed 0 forbidden tokens even in comments across all 11 tokens; all 213 public declaration names are ASCII and non-dotted. |
| Gate 4: Independent Verifier (`verify.py`) | **PASS** | `python -O -W error results/garcia-ramos-torus-unique-mme/verify.py` exited `0` and printed `ALL CHECKS PASSED`; AST check confirmed stdlib-only (`math` only) and 0 `assert` statements. |
| Gate 5: Manuscript (`paper.tex` / `paper.pdf`) | **PASS** | `\author{Salem Levinstein}`, 0 `\thanks`, no overclaims, faithful alignment with Lean and `verify.py`; `paper.pdf` is a valid 6-page PDF (118,411 bytes) compiled via `tectonic` with 0 TeX warnings. |

---

## Detailed Gate Findings

### Gate 1 — Faithfulness & Scope: **PASS**

- **Construction fidelity against `scratch/pr31_sources/217_garcia_ramos/SOLUTION.md`:**
  - *Smoothness & periodicity of the lift:* `fLift δ (x, y) = (gLift δ x y, ELift y)` with `gLift δ x y = gam δ y * Fprof x + Phi (1/4 + s2 δ y * (1/4 + Aamp * sin (2 * π * x)))` is proved `ContDiff ℝ ∞` for every `δ ∈ (0, 1/8)` (`fLift_contDiff`), `1`-periodic in `x` (`fLift_add_one_left`), and degree-3 in `y` (`fLift_add_one_right`, `ELift_add_one`). The bump constant `c_b = alpha / 4` in `bump` concretely satisfies `max b ≤ α/4` and `max |b'| ≤ 1/100` (independently checked in `verify.py`).
  - *Descent to the torus:* `ECirc`, `gCirc`, `fTorus`, `fTorus_coe`, and `fTorus_zero_circle` descend the lift to `UnitAddCircle × UnitAddCircle`.
  - *Four regimes of `F` and `g_y`:* `Fprof_eq_Pm` (`[1/4, 3/4]`), `Fprof_left` (`[1/4 - η₀, 1/4]`), `Fprof_right` (`[3/4, 3/4 + η₀]`), and `Fprof_flat` (`|x| ≤ R_f`) match the four pieces of $F$ with smooth gluing (`Hc_eq_Qc`, `Hc_eq_alpha`, `Fprof_contDiff`, `Fprof_periodic`). `gLift_inner`, `gLift_mid`, `gLift_trans`, `gLift_mix`, and `gLift_zero` recover all four regimes of $g_y$ from the single smooth formula.
  - *Base map `E` and topological exactness:* `ELift_add_one`, `ELift_neg`, `ELift_zero`, `ELift_half`, `hasDerivAt_ELift` ($E'(y) = 1 + \frac{16}{3}\sin^4(\pi y)$), `one_lt_deriv_ELift`, `ELift_le_parabolic` ($E(y) \le y + A_0 y^5$), `ELift_quarter_bounds` ($E(3/4) - E(1/4) > 2$), and `ECirc_exact` ($\forall U$ nonempty open in $\mathbb{T}^1$, $\exists N, \forall n \ge N, E^n(U) = \mathbb{T}^1$).
  - *Invariant segment:* `fTorus_image_Jseg` proves $f([1/4, 3/4] \times \{0\}) = [1/4, 3/4] \times \{0\}$ and `Jseg_ne_univ` proves $[1/4, 3/4] \times \{0\} \neq \mathbb{T}^2$.
  - *Tent-map conjugacy and $M$ laps:* `gLift_zero_Theta` proves $g_0 \circ \Theta = \Theta \circ \hat T$ with $M = 80000$, `Theta_injOn` proves injectivity on $[0, \pi]$, and `tent_bijOn_lap` proves each lap $[k\pi/M, (k+1)\pi/M]$ maps bijectively onto $[0, \pi]$.
  - *Band surjectivity and onto:* `fLift_product` proves $f = g_{\mathrm{mix}} \times E$ on $\mathbb{T}^1 \times [2\delta, 1 - 2\delta]$, `fTorus_image_Band` proves $f(\mathbb{T}^1 \times [1/4, 3/4]) = \mathbb{T}^2$, and `fTorus_surjective` proves $f$ is onto $\mathbb{T}^2$.
  - *Analytic entropy-estimate inequalities:* `phiAmp_ge` ($\phi(y) \ge \varepsilon_1 y^2/\delta^2$), `arcsine_identity`, `arcsine_ratio_le`, `one_sub_cos_sq_le`, `lambda_small` ($\lambda = 4A_0\delta^4 < 10^{-4}$ for $0 \le \delta \le 0.021$), `regime_one_factor`, and `gibbs_constant` ($S < 0.39$).
- **Honest scope separation:** Both [`README.md`](README.md) and [`paper.tex`](paper.tex) (Abstract, Remark 2, Section 6) explicitly state that Lemma 2 (bounds on $Q', H, \alpha$), Lemma 4 (exactness of $g_{\mathrm{mix}}$), the remaining steps of Theorem 2, Lemma 5 off $J$, the summation in Lemma 6, Theorem 3 (Kac/Abramov/conditional entropy), and Theorem 4 (symbolic coding, Bernoulli isomorphism, variational principle, ergodic decomposition) are proved in `paper.tex` only. Both explicitly state that the invertible diffeomorphism variant ($f \in \mathrm{Diff}^\infty(\mathbb{T}^2)$) remains open and flag that `FORM-21805` has open spec-audit PR `#1853` proposing Su Gao's Question 1.6.
- **Scope table exact match:** Automated extraction found **213 public declarations** in `GarciaRamosTorusUniqueMME.lean` (172 `theorem`s + 41 `def`s; 0 `private` declarations) and **213 declarations** in the `README.md` Scope table: **0 missing, 0 extra, 0 duplicates**.
- **Document hygiene:** `README.md` has 0 hardcoded row numbers, 0 forbidden operatorname macros, and 0 local file-URI links.

### Gate 2 — Independent Tincan Build & Axiom Audit: **PASS**

*Node note:* `ultron`'s CPU slot was continuously occupied by an unrelated `pequalnp` job (`cd8bcc3a2a2bc6897d34db5b`) throughout the audit window, so the independent Tincan verification ran on idle CPU nodes `ash` and `samantha` (Lean toolchain `leanprover/lean4:v4.33.1`, Mathlib cache hit, no local Lean/Lake executed on Windows).

1. **Full module build (`lake build Conjectures.GarciaRamosTorusUniqueMME`):**
   - **Command:** `python -u tools/tincan_run.py --node ash --slot cpu --wait 120 --timeout 1800 lean Conjectures.GarciaRamosTorusUniqueMME`
   - **Tincan Job ID:** `23b8ecb2098faea96e4f6d8c` (node `ash`, `slot=cpu`, `threads=18`)
   - **Exit code:** `0` (`ok=true`, `elapsed_s=1042.97`, Lean compile `443s`, `Build completed successfully (8706 jobs).`)
   - **Diagnostics:** `0` errors, `0` warnings, `0` info lines.
   - **SHA-256 of `.lean`:** `29759382af7f5962ac8880aaa536d0c68678046e13548403c9737a9daad4c1f1`

2. **Full `#print axioms` audit (all public declarations):**
   - **Command:** `tools/tincan_run.py --node auto --slot cpu --wait 900 --timeout 1800 axioms Conjectures.GarciaRamosTorusUniqueMME <all 213 qualified public declarations>`
   - **Tincan Job ID:** `7b78d1bfb5d60dae37b79b0e` (node `samantha`, `slot=cpu`, `threads=16`)
   - **Exit code:** `0` (`ok=true`, `elapsed_s=856.26`)
   - **Declarations audited:** **213 / 213** unique public declarations (all **172** public theorems + all **41** public definitions).
   - **Axioms used:** strictly a subset of `[propext, Classical.choice, Quot.sound]` (`GarciaRamosTorusUniqueMME.Mdeg` depends on no axioms; the remaining 212 declarations depend only on `[propext, Classical.choice, Quot.sound]`). Zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms; 0 unexpected output lines.

### Gate 3 — Zero Forbidden Tokens & Naming: **PASS**

- `python tools/verify_result.py --lean Conjectures.GarciaRamosTorusUniqueMME --dir results/garcia-ramos-torus-unique-mme --skip-lean` exited `0` and printed:
  `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- Independent line-by-line scan of `GarciaRamosTorusUniqueMME.lean` (including all comments and docstrings) confirmed **0 hits** for all 11 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`).
- All 213 public declaration names (including all 172 public theorem names) match `^[A-Za-z0-9_']+$` (ASCII, non-dotted).

### Gate 4 — Verifier Gate (`verify.py`): **PASS**

- `python -O -W error results/garcia-ramos-torus-unique-mme/verify.py` exited `0` and printed `ALL CHECKS PASSED`, verifying:
  - Base map $E(y)$ derivative identity, fixed points, parabolic bound, $[1/4, 3/4]$ coverage, preimage locations, and $u_j - u_{j+1} \le 4A_0$;
  - Smooth amplitude $\phi(y) \ge \varepsilon_1 y^2/\delta_1^2$;
  - Arcsine-metric contraction bound (algebraic and direct numerical check for $m \in \{10, 40\}$);
  - Collar function $H(t)$ and flat region ($\alpha \approx 0.006277 \in [1/400, 0.0102]$, $\max \sqrt{t} H'/\sqrt{H}/M \approx 1.0033 \le 2.028$, $\tilde\rho_{\min} \approx 0.081735 > 0.064$);
  - Inflection homeomorphism $\Phi$ and $C_{\mathrm{mix}}$ ($\max \tilde\rho(\Phi)\Phi' \approx 2.000000 \le \sqrt{2\pi}$, $C_{\mathrm{mix}} \approx 4912.7 < M/14 \approx 5714.3$);
  - Weighted expansion of $g_{\mathrm{mix}}$ (global minimum $\approx 2.5121 > 2.2$; zone bounds $Z_1 = 71.02, Z_2 = 4.92, Z_3 = 10.33, Z_4 = 2.25$);
  - Gibbs sum for $\delta_1 \in \{0.019, 0.020, 0.021\}$ ($S_{\mathrm{analytic}} \approx 0.381052 < 0.39$, $S_{\mathrm{exact}} \approx 0.286721 < 0.30$, $\log S < -0.94$);
  - Arcsine measure invariance for $g_0|_J$ to $10^{-12}$;
  - Agreement of the Lean single-formula `gam0` and `s2` with all four regimes, Chebyshev symmetry, tent conjugacy/laps, `gMix` values, $E$ iterate growth, and bump derivative bound $|b'| \le 0.01$.
- Python AST inspection confirmed stdlib-only imports (`['math']`) and **0 `assert` statements** (all checks use explicit `RuntimeError`).

### Gate 5 — Manuscript Gate (`paper.tex` & `paper.pdf`): **PASS**

- Inspected [`paper.tex`](paper.tex) via Python (386 lines, 21,395 bytes):
  - `\author{Salem Levinstein}` present; **0** `\thanks` occurrences.
  - No overclaims: Theorem 1, Remark 2, and Section 6 accurately describe the endomorphism counterexample, the open diffeomorphism variant, the `FORM-21805` / PR `#1853` distinction, and the exact boundary between Lean-proved and paper-only results.
  - Matches `GarciaRamosTorusUniqueMME.lean` and `verify.py` faithfully on all constants ($M = 80000$, $A = 20$, $\varepsilon_1 = 1 - 10^{-5}$, $\eta_0 = 1/(100 M^2)$, $K = 200 M^2$, $\delta_1 \in (0.019, 0.021)$), definitions, and verified claims.
- Inspected [`paper.pdf`](paper.pdf) visually and via `tectonic`: valid 6-page PDF (118,411 bytes), clean typography with 0 TeX warnings or errors.

---

## Non-Blocking Observations

1. **Cross-document theorem numbering offset:** `README.md` refers to lemma/theorem numbers from `SOLUTION.md` (Lemmas 1–6, Proposition 1, Theorems 2–4), whereas `paper.tex` uses a single shared theorem counter (`Theorem 1`, `Remark 2`, `Lemma 3`, `Proposition 4`, `Lemma 5`, `Theorem 6`, `Lemma 7`, `Lemma 8`, `Lemma 9`, `Theorem 10`, `Theorem 11`). Both documents are internally consistent and describe each result explicitly by content, so this does not affect mathematical validity or scope accuracy.
2. **Minor phrasing in `paper.tex` Theorem 11 proof (p. 5):** The proof states that "every point of the right collar enters the left collar in one step"; strictly speaking, $g_0(3/4 + t) = 1/4 - H(t) \in [1/4 - \alpha, 1/4)$ lands in $(I_L \setminus \{1/4\}) \cup I_{\mathrm{flat}}$ (since $\alpha > \eta_0$), so points with $H(t) > \eta_0$ enter the flat region directly rather than passing through $I_L$. The dynamical conclusion (no orbit returns to $I_R \setminus \{3/4\}$ and every orbit off $J$ enters $I_{\mathrm{flat}}$) is unaffected.
