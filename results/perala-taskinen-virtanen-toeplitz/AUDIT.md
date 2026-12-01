# Audit Report — `FORM-20299` (`PeralaTaskinenVirtanenToeplitz`)

**Verdict:** **PASS** (all 5 gates passed)
**Target:** Problem 8 of A. Perälä, J. Taskinen, and J. A. Virtanen, *New York J. Math.* 17a (2011), 147–164 — sharp order-shift resolution for distributional Bergman Toeplitz symbols.
**Files Audited:**
- `lean/Conjectures/PeralaTaskinenVirtanenToeplitz.lean` (831 lines, 72 public theorems)
- `results/perala-taskinen-virtanen-toeplitz/paper.tex` (621 lines)
- `results/perala-taskinen-virtanen-toeplitz/paper.pdf` (132,979 bytes)
- `results/perala-taskinen-virtanen-toeplitz/README.md` (15 lines)
- `results/perala-taskinen-virtanen-toeplitz/verify.py` (427 lines)

---

## Gate 1 — Mathematical Faithfulness: PASS

- **Problem statement:** `paper.tex:42-71` and `README.md:3` faithfully reproduce Problem 8 of PTV (*NYJM* 17a, 2011) for $W^{-m,\infty}_\nu(\mathbb{D})$ with normalized area measure $dA = \pi^{-1}\,dx\,dy$, $\nu(z) = 1 - |z|^2$, and Berezin transform $\tilde a(z) = \langle |k_z|^2, a \rangle$.
- **Part I (negative at exact order $m$, `paper.tex:337-433`):** Construction of $b(z) = \sum_{k\ge 3} \nu_k^m \psi((z-z_k)/r_k)$ and $a = (-1)^m \partial_x^m b$ with $\psi = \partial_x^{m+1}\theta$ is rigorous for all $m \ge 0$ (including $m = 0$). Disk inclusions $B_k \subset \tilde B_k \subset \mathbb{D}$, pairwise disjointness of $\tilde B_k$, weight comparability $\frac{4}{5}\nu_k \le \nu(z) \le \frac{6}{5}\nu_k$, Harnack ratio $5/3$ and factor $(5/3)^4$, $L^1$ summability, explicit vanishing order-$(m+1)$ representation $b_{m+1}$, Berezin decay $\tilde a(z) \to 0$, and the duality contradiction via $\Phi_k$ with $\langle \Phi_k, a \rangle = I_0 > 0$ and $\|\Phi_k; W^{m,1}_\nu\| \le M_\eta$ are all verified.
- **Part II (sharp affirmative at order $m+1$, `paper.tex:179-335, 434-525`):** Density of $C_c^\infty(\mathbb{D})$, separability and isometric duality $(W^{m,1}_\nu)^* \cong W^{-m,\infty}_\nu$ (Lemma 4), Möbius covariance of $U_z f = (f \circ \varphi_z)|\varphi_z'|^2$ (Lemma 5), Berezin injectivity via double power series and $C^m$ Weierstrass approximation (Lemma 6), weak-$*$ convergence $a \circ \varphi_z \to 0$ (Lemma 7), Rellich–Kondrachov compact embedding $W^{m+1,1}_0(B) \hookrightarrow W^{m,1}_\nu(\mathbb{D})$ (Lemma 8), hyperbolic covering and partition of unity with overlap bound $112$ and weight factor $64/7$ (Lemma 9), local Hahn–Banach representations, transport, and Leibniz gluing with exact weight-exponent cancellation are all sound.
- **Part III ($A^p$ compactness criterion, `paper.tex:91-104, 526-580`):** Sufficiency follows from Part II via PTV (*Proc. Edinb. Math. Soc.* 54, 2011, Theorem 4.2) at order $m+1$ and is also proved directly by inner/outer splitting plus Montel/Cauchy estimates. Necessity uses $k_{z,p} = \nu(z)^{2/p'} K_z$, uniform $A^p$ boundedness across $p \ge 2$, $1 < p < 2$ ($|z| < 1/2$ and $|z| \ge 1/2$), weak convergence to $0$, reproducing property, and Hölder's inequality. Prior literature — Isralowitz–Mitkovski–Wick (2015, Theorem 1.5 and Proposition 2.2), Lou–Rasila–Zhu (2026, Theorem B), and Looi (2026) — is credited honestly in `paper.tex:91-104` and `README.md:7`.
- **Lean scope & faithfulness (`PeralaTaskinenVirtanenToeplitz.lean:10-43, 53-828`):** All definitions (`nu`, `phi`, `phiDerSucc`, `ksq`, `berezinDxSum`, `zc`, `nuc`, `rtil`, `epsk`, `rk`, `hypArea`) are non-degenerate and match `paper.tex`. The 72 public theorems cover:
  - Möbius geometry & `iteratedDeriv` closed form + weight-cancellation bound (lines 66–298, 23 theorems);
  - Berezin combinatorial identity $\sum_{j=0}^m \binom{m}{j}(j+1)!(m-j+1)! = (m+3)!/6$ and bounds on `berezinDxSum` (lines 302–430, 6 theorems);
  - Part I disk geometry, weight comparability $4/5$–$6/5$, Harnack $(5/3)^4$, scaling identity, abstract duality contradiction, coefficient bounds/decay, and $L^1$ series summability (lines 449–684, 26 theorems);
  - Part II constants $4/5$, $1/63$, $112$, $7/64$, exponent cancellation, and boundary vanishing (lines 689–745, 7 theorems);
  - Part III conjugate exponents, kernel product, pointwise bounds for $p \ge 2$ and $1 < p < 2$, Mathlib `intervalIntegral` radial integral, Jacobian bound, and Hölder necessity step (lines 749–827, 10 theorems).
  - The Lean/paper scope split in `.lean:19-42`, `README.md:11-15`, and `paper.tex:106-109, 581-594` is consistent and honest.

---

## Gate 2 — Lean 4 Compile, Axioms & Hygiene: PASS

- **Compiler options:** `lean/lakefile.toml` enforces `autoImplicit = false` and `relaxedAutoImplicit = false` on toolchain `leanprover/lean4:v4.33.1`.
- **Tincan `lake build`:**
  - Command: `python tools/tincan_run.py --slot cpu --node mickeyd --timeout 600 --wait 180 lake build Conjectures.PeralaTaskinenVirtanenToeplitz`
  - Job ID: `4299dc845e6ffd7af67f2152` (node `mickey17`, `threads=18`, `elapsed_s=3.02`)
  - Result: `ok=True`, `rc=0`, `Build completed successfully (3381 jobs).`, 0 errors, 0 warnings, 0 info messages.
- **Tincan `axioms` check (all 72 public theorems):**
  - Command: `python tools/tincan_run.py --slot cpu --node mickeyd --timeout 600 --wait 180 axioms Conjectures.PeralaTaskinenVirtanenToeplitz <all 72 fully qualified names>`
  - Job ID: `ef9beab377f8c219d7ac15b2` (node `mickey17`, `threads=18`, `elapsed_s=305.88`)
  - Result: `ok=True`, `rc=0`. All 72 theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`leibniz_exponent_cancel` depends only on `[propext]`; the remaining 71 depend on `[propext, Classical.choice, Quot.sound]`). Zero `sorryAx` or custom axioms.
- **Hygiene:** 0 forbidden tokens anywhere in `lean/Conjectures/PeralaTaskinenVirtanenToeplitz.lean` (including comments).

---

## Gate 3 — Verification Scripts: PASS

- `python -O -W error results/perala-taskinen-virtanen-toeplitz/verify.py`: exited `0`, printed `ALL CHECKS PASSED`. Stdlib-only imports (`__future__`, `cmath`, `fractions`, `math`; lines 10–14).
  - *Minor non-blocking note:* In `verify.py:393`, the analytical bound check for $1 < p < 2$ uses `2^(2p-1)/(2p-2)` $= 2^{2p-2}/(p-1)$ (omitting the factor $4$ from $|z|^{-2} \le 4$ in `paper.tex:565`); this is a tighter bound that still holds on all tested $(p, z)$, and `paper.tex:565` states the exact proved bound $4 \cdot 2^{2p-2}/(p-1)$.
- `python tools/verify_result.py --lean Conjectures.PeralaTaskinenVirtanenToeplitz --dir results/perala-taskinen-virtanen-toeplitz --skip-lean`: exited `0`, printed `ALL GOLD-STANDARD LOCAL GATES PASSED` (0 forbidden tokens, Markdown & LaTeX style lint clean, `verify.py` passed, `paper.pdf` 132,979 bytes with 0 TeX warnings).

---

## Gate 4 — Preprint (`paper.tex` / `paper.pdf`) & `README.md` Quality: PASS

- `\author{Salem Levinstein}` verified (`paper.tex:20`, `pdfauthor` at `paper.tex:22`).
- 0 `\thanks`, 0 internal/AI/strike references in `paper.tex` and `README.md`, 0 unsupported operator-name macros in `README.md` (and in `paper.tex`).
- 0 TeX warnings on `paper.pdf` compilation (`132,979` bytes).
- Complete bibliography (`paper.tex:596-620`) including `IMW` (2015), `Looi` (2026), `LRZ` (2026), `PTV-PEMS` (2011), and `PTV` (2011).
- Line-by-line proof scrutiny found all analytical, combinatorial, and functional-analytic arguments complete and consistent with Lean and `verify.py`.

---

## Gate 5 — Verdict

All 5 gates **PASS**. No blocking issues found.
