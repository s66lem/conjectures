# Independent 5-Gate Audit: `ARXM-30192` (`CsordasForgacsLaguerrePolya`)

- **Problem:** G. Csordas and T. Forgács, *Multiplier sequences, classes of generalized Bessel functions and open problems*, J. Math. Anal. Appl. 433 (2016) 1369–1389 (arXiv:1505.00355), Problem 40.
- **Target claim:** For every real $s > 0$ and every integer $m \ge 30$, $f_{s,m}(z) = \sum_{k \ge 1} k^s z^k / (k!)^m$ is entire of order $1/m$, has a simple zero at $0$ and infinitely many simple negative zeros and no other zeros, hence lies in $\mathcal{LP}^+$.
- **Verdict:** **PASS (all 5 gates passed)**, with minor non-blocking editorial notes listed under Gate 4.

---

## Gate 1 — Mathematical Faithfulness: PASS

- **Problem statement and definitions:** `CsordasForgacsLaguerrePolya.lean` defines `coeff` (lines 60–61), `f` (line 126), `fReal` (line 129), `LPplus` (lines 735–738), `Problem40` (line 741), `UniformAnswer` (line 744), and proves `uniformAnswer_imp_problem40` (lines 746–747). `LPplus` faithfully encodes type-I Laguerre–Pólya functions $c z^p e^{\sigma z} \prod_k (1 + y_k z)$ with $c \ge 0$, $\sigma \ge 0$, $y_k \ge 0$, and $\sum_k y_k < \infty$. Zero trivialized definitions.
- **Reduction ($z\,d/dz$):** `paper.tex` lines 85–136 reduce $s = n + \alpha$ ($n \in \mathbb{N}_0$, $\alpha \in (0, 1]$) via $f_{s,m} = (z\,d/dz)^n f_{\alpha,m}$. Lemma 2.2 proves that for order $< 1$ entire functions with nonnegative coefficients, $g(0) = 0 \ne g'(0)$, and simple nonpositive zeros, $h(z) = z g'(z)$ preserves all properties: non-real zeros are excluded by $\mathrm{Im}(g'/g) \ne 0$, positive zeros by $g'(x) > 0$, and simplicity of negative zeros by $(g'/g)'(\xi) = g''(\xi)/g(\xi) = -\xi^{-2} - \sum_j (\xi + x_j)^{-2} < 0$. Lean proves the coefficient action (`coeff_succ_exponent`, `coeff_add_nat`, lines 80–94) and the finite-degree Gauss–Lucas analogue (`euler_operator_nonpos_roots`, lines 678–691).
- **Small-radius regime ($1 \le N \le \lfloor m/3 \rfloor$):** Both `paper.tex` (Lemma 3.1, lines 148–173) and Lean (`rho_right`, `rho_left`, `regimeI_tsum_lt`, `regimeI_rouche`, `regimeI_sign`, `regimeI_zero_between`, `regimeI_real_zeros`, lines 284–560) establish single-term dominance at $R_N = (N + \frac{1}{2})^m$, the Rouché inequality $|f(z) - a_N z^N| < |a_N z^N|$ on $|z| = R_N$, sign alternation $(-1)^N f(-R_N) > 0$, and at least $\lfloor m/3 \rfloor$ distinct real zeros in $(-R_{\lfloor m/3 \rfloor}, 0]$.
- **Binet symmetric Stirling remainder:** `paper.tex` Lemma 4.1 (lines 175–205) derives $\tilde\mu(v) = \mu(2v) - \mu(v) = \int_0^\infty (\frac{1}{2\sinh(u/2)} - \frac{1}{u}) \frac{e^{-uv}}{u}\,du$ and $|\tilde\mu(v)| \le \frac{1}{24\,\mathrm{Re}\,v}$, $|\tilde\mu'(v)| \le \frac{1}{24(\mathrm{Re}\,v)^2}$. Lean formalizes $(6 - x^2)\sinh x \le 6x$ (`sinh_kernel_bound`, lines 565–594) and $0 < \frac{1}{u} - \frac{1}{2\sinh(u/2)} \le \frac{u}{24}$ (`binet_kernel_bounds`, lines 597–610).
- **Large-radius steepest descent, remainders, phase coherence, and branch tracking:** Checked line-by-line in `paper.tex` Sections 5–9 (lines 207–508): Abel–Plana decomposition $f = J_1 + J_2 + R_+ + R_-$ (Proposition 5.1); $|J(\theta) - S(K e^{i\theta})| \le 0.1981 |S(K e^{i\theta})|$ (Lemma 6.1); $|R_+| < 0.012 |S(v_1)|$ and $|R_-| < 3 \cdot 10^{-5} |S(v_1)|$ (Lemma 7.1); $\Phi'(K) > 3.12$ and $\Phi(K_*) < N_1 \pi + 1.40$ giving unique $K_N > K_*$ with $\Phi(K_N) = N\pi$ (Lemma 8.1); phase coherence / separated bound $|h(\phi)| \ge 0.97 |S(v_1)|$ and error budget $|f - h| < 0.43 |h|$ (Lemma 8.2); continuous branch tracking $\arg g = \arg S(v_1) + \xi + \eta$ locking $\xi(0) + \eta(0) = 0$ and $\arg g(\pi) = N\pi$, yielding $N$ zeros in $|z| < K_N^m$ and $(-1)^N f(-K_N^m) > 0$ (Section 9). Lean formalizes the complex-number combination steps (`norm_le_norm_add_of_re_nonneg`, `norm_add_ge_of_small`, `regimeII_budget`, `arg_lock`, lines 615–661) and Turán inequalities (`turan_inequality`, lines 706–728).
- **Scope honesty:** `CsordasForgacsLaguerrePolya.lean` (lines 41–50), `README.md` (lines 7, 39), and `paper.tex` (lines 518–523) all explicitly state that `UniformAnswer` is stated but not proved in Lean, and accurately enumerate the analytical components proved in `paper.tex` and verified numerically in `verify.py`.

---

## Gate 2 — Lean 4 Compile, Axioms & Hygiene (via Tincan): PASS

- **`lakefile.toml`:** `autoImplicit = false` (line 7), `relaxedAutoImplicit = false` (line 8), toolchain `leanprover/lean4:v4.33.1`.
- **Build (`lake build Conjectures.CsordasForgacsLaguerrePolya`):**
  - Tincan job ID: `ed2310eb1beb3e85256631f1` (node `johnny5`, slot `cpu`, elapsed `6.64s`, cache hit `True`).
  - Result: `ok=True`, `rc=0`, `Build completed successfully (8706 jobs)`, 0 errors, 0 warnings, 0 info messages.
- **Axiom check (all 46 public theorems in `CsordasForgacsLaguerrePolya`):**
  - Tincan job ID: `9de0dcd978597d9207a713bf` (node `johnny5`, slot `cpu`, elapsed `33.0s`, cache hit `True`).
  - Result: `ok=True`, `rc=0`. Every one of the 46 public theorems (`coeff_zero`, `coeff_of_ne_zero`, `coeff_nonneg`, `coeff_pos`, `coeff_succ_exponent`, `coeff_add_nat`, `coeff_le`, `summable_coeff_mul_pow`, `norm_term`, `summable_norm_terms`, `f_differentiable`, `fReal_zero`, `fReal_continuousOn`, `term_nonneg`, `term_pos`, `term_succ_eq`, `term_succ_le`, `term_le_succ`, `exp_bound_right`, `exp_bound_left`, `one_sub_pow_le_exp`, `rho_right`, `rho_left`, `term_right_tail`, `term_left_tail`, `summable_term`, `regimeI_tsum_lt`, `regimeI_rouche`, `regimeI_sign`, `exists_zero_of_mul_neg`, `radI_pos`, `radI_mono`, `radI_lt`, `regimeI_zero_between`, `regimeI_real_zeros`, `sinh_kernel_bound`, `binet_kernel_bounds`, `norm_le_norm_add_of_re_nonneg`, `norm_add_ge_of_small`, `regimeII_budget`, `arg_lock`, `convex_negRay`, `euler_operator_nonpos_roots`, `gammaSeq_eq`, `turan_inequality`, `uniformAnswer_imp_problem40`) depends solely on `[propext, Classical.choice, Quot.sound]`.
- **Forbidden tokens:** 0 hits anywhere in `lean/Conjectures/CsordasForgacsLaguerrePolya.lean` (including comments), verified by both `verify_result.py` and independent regex scan.

---

## Gate 3 — Verification Scripts: PASS

- **`python -O -W error results/csordas-forgacs-laguerre-polya/verify.py`:**
  - Exit code `0`, prints `ALL CHECKS PASSED`.
  - Stdlib-only (`cmath`, `math`, `sys`, `fractions.Fraction`). Sections 1–6 use outward-rounded rational interval arithmetic (`PREC = 2 ** 400`); Section 7 runs exact rational Sturm sequences on degree 2..12 Jensen polynomials of $f_{s,30}(x)/x$ for $s \in \{1, 2, 3\}$; Section 8 corroborates the Abel–Plana identity (max rel. error `1.2e-09`) and semicircle approximation (max $|f - h|/|h| = 0.0019 \ll 0.43$).
- **`python tools/verify_result.py --lean Conjectures.CsordasForgacsLaguerrePolya --dir results/csordas-forgacs-laguerre-polya --skip-lean`:**
  - Exit code `0`, prints `ALL GOLD-STANDARD LOCAL GATES PASSED`:
    - `[PASS] Forbidden tokens: 0 hits in CsordasForgacsLaguerrePolya.lean`
    - `[PASS] Markdown & LaTeX style lint clean in csordas-forgacs-laguerre-polya`
    - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
    - `[PASS] paper.pdf compiled with 0 TeX warnings (142,143 bytes)`

---

## Gate 4 — Preprint (`paper.tex` / `paper.pdf`) & `README.md` Quality: PASS

- **Metadata & hygiene:** `\author{Salem Levinstein}` (`paper.tex` line 30); 0 `\thanks`; 0 internal/AI/strike references in `paper.tex`; Markdown math style lint clean in `README.md`; 0 TeX warnings (`paper.pdf` 142,143 bytes, newer than `paper.tex`).
- **Consistency of key constants and arguments:**
  - Arc bracket: `paper.tex` lines 296–299 gives $K c_0 - \log K - 1 - \frac{1}{24c_0} - \frac{1}{24Kc_0} \approx 6.432 > 6.38$ (arc ratio $\approx 3.43 \times 10^{-85} < 10^{-80}$); `verify.py` lines 292–295 checks the conservatively smaller bracket $\approx 6.388 > 6.38$ (arc ratio $\approx 8.51 \times 10^{-85} < 10^{-80}$).
  - Horizontal segment factor `0.583`: `paper.tex` lines 374–376 matches `verify.py` lines 348–350 ($0.24(1 + \log(100/24)) \approx 0.58251 < 0.583$).
  - Remainder bound `0.012`: consistent across `paper.tex` (lines 355, 398, 485), `verify.py` (lines 368, 380, 402), `CsordasForgacsLaguerrePolya.lean` (lines 31, 46, 635), and `README.md` (line 21).
  - Simplicity under $z\,d/dz$ (`paper.tex` lines 121–128) and phase-branch tracking (`paper.tex` lines 490–500) are complete and rigorous.
- **Minor non-blocking notes (no impact on Theorem 1 or any verified bound):**
  1. `paper.tex` line 209 states `Fix $K > 0$`, whereas the decay bound in line 238 uses $m(\mathrm{Re}\,v)\log K \le m M \log K$, which assumes $K \ge 1$ (or requires $\max(\log K, 0)$). Every invocation of Proposition 5.1 in the paper has $K \ge m/3 \ge 10 > 1$, so the proof of Theorem 1 is unaffected.
  2. `paper.tex` lines 135–136 cite `Section~\ref{sec:conclusion}` for infinitely many zeros of $f_{s,m}$; for $n \ge 1$ this follows immediately from the order $1/m > 0$ (Lemma 2.1) or Rolle's theorem applied to $f_{\alpha,m}$, since Section 9 directly treats $\alpha \in [0, 1]$.
  3. `verify.py` lines 292–294 retains an extra `- 4 * PI * PI / M0 ** 2` in `bracket` and uses `2 * PI / M0` instead of `3 * PI / M0` from `paper.tex` line 296; the net value checked in `verify.py` ($8.51 \times 10^{-85}$) is conservatively larger than the paper's bound ($3.43 \times 10^{-85}$), both well below $10^{-80}$.
  4. `paper.tex` line 492 cites Lemma 8.2(i) for $\mathrm{Re}(1 + S(v_2)/S(v_1)) > 0$; this uses the strict inequality $|S(v_2)| < |S(v_1)|$ for $\delta > 0$ proved in line 463 (together with $S(v_2) = S(v_1)$ at $\phi = \pi$), and also follows directly from Lemma 8.2(ii).

---

## Gate 5 — Verdict: PASS

All 5 audit gates pass. `AUDIT.md` written at `results/csordas-forgacs-laguerre-polya/AUDIT.md` with zero modifications to source, script, or preprint files.
