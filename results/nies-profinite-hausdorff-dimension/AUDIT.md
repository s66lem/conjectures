# Cross-Provider Audit: `ARXM-30160` (`Conjectures.NiesProfiniteHausdorffDimension`)

- **Target:** G. Barmpalias et al., *Open problems in computability theory and descriptive set theory*, arXiv:2507.03972 (2025), Section 6 (Nies), Problem 16: every left-$\Sigma_2$ real $r \in [0, 1]$ is the Hausdorff dimension of a computable subgroup of some computable profinite group; which values occur when $G$ is also topologically finitely generated?
- **Files audited:**
  - `lean/Conjectures/NiesProfiniteHausdorffDimension.lean` (462 lines)
  - `results/nies-profinite-hausdorff-dimension/README.md` (52 lines)
  - `results/nies-profinite-hausdorff-dimension/verify.py` (811 lines)
  - `results/nies-profinite-hausdorff-dimension/paper.tex` (382 lines) and `paper.pdf` (115,729 bytes)
- **Overall verdict:** **PASS** (all 5 gates passed; 0 blocking issues after remediation of the blocking `paper.tex` defect and application of both polish notes from prior review `a28ce23c`).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement faithfulness:** `paper.tex`, `README.md`, and `NiesProfiniteHausdorffDimension.lean` accurately formulate Nies's Problem 16 and establish that the Hausdorff dimensions $\dim_H(U)$ of computable closed subgroups $U$ of topologically finitely generated computable profinite groups are exactly the left-$\Sigma^0_2$ reals in $[0, 1]$, via a general $\Pi^0_1$ upper bound (Lemma 2) and two independent realization constructions: Theorem A in the $2$-generated pro-$p$ group $W = \mathbb{F}_p[[T]] \rtimes \mathbb{Z}_p \cong C_p \mathbin{\hat{\wr}} \mathbb{Z}_p$ (both Jennings–Zassenhaus and wreath filtrations, plus packing dimension) and Theorem B in the $2$-generated product $G = \prod_{k \ge 1} \mathrm{Alt}(2k + 3)$ with a characteristic filtration.
- **Verbatim Scope table check:** All **42 / 42** Lean declaration names (8 definitions, 34 public theorems) listed in `README.md`'s Scope table match verbatim in `NiesProfiniteHausdorffDimension.lean` (0 missing, 0 extra).
- **Honest scope:** Both `README.md` (Status and Scope sections) and `paper.tex` (Section 6, `paper.tex:345-366`) clearly distinguish Lean-verified results from paper-only / Python-checked parts:
  - **Formalized in Lean:** true-stage sets and $\liminf$ approximation (`deadSet`, `newSet`, `mStage`, `qStage`, `mem_deadSet`, `deadSet_mono`, `mem_deadSet_of_kill`, `exists_stage_all`, `qStage_eventually_ge`, `qStage_frequently_le`, `trueStage_liminf`, `sigma2Kill`, `leftSigma2_trueStage`), arithmetic equivalence for the Lemma 2 upper bound (`div_le_log_ratio_iff`, `log_ratio_lt_div_iff`, `exists_lt_eventually_iff`), Lemma 4 one-step density identities and hold invariant (`rho_step_include`, `rho_step_exclude`, `hold_step`), semidirect-product group laws and characteristic-$p$ / $T$-adic identities for Lemma 5 (`wmul`, `winv`, `wpow`, `wmul_assoc`, `one_wmul`, `wmul_one`, `winv_wmul`, `act_neg_mul`, `wmul_winv`, `commutator_formula`, `act_nsmul`, `wpow_formula`, `geom_sum_charP`, `wpow_char`, `frobenius_sub_one`, `conj_formula`, `pow_eq_binomial_sum`, `commutator_dvd`, `pth_power_dvd`, `clog_ceil_div`, `le_pow_clog_self`), and exact integer / prime-power ratio identities (`weight_ratio_lt_iff`, `log_ratio_prime_pow`).
  - **Proved in `paper.tex` and checked by `verify.py` only (not formalized in Lean):** Lemma 1 (Barnea–Shalev formula) and the packing-dimension remark; computability of the constructed sequences, sets, and subgroups; the steer-and-hold recursion of Lemma 4 as a whole; the identification of $W$ with $\mathbb{F}_p[[T]] \rtimes \mathbb{Z}_p$ via $\chi(\alpha) = (1 + T)^\alpha$, of its quotients, and of $D_m(W)$; and Lemma 6(1)–(3) together with the weight bound $w_k / W_k \le 16 / k$.

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Lean file integrity:** `lean/Conjectures/NiesProfiniteHausdorffDimension.lean` (462 lines, 23,171 bytes, SHA-256 `25F7B3101095DC46D0DF4F658580355A172A010E5DB440363B950F6F6D6B155C`, last modified `2026-12-01 09:14:24`) was not modified after the prior Gate-2 Tincan verification; no Tincan re-run was required.
- **Independent build on Tincan (`tars`):**
  - `lake build Conjectures.NiesProfiniteHausdorffDimension` — Tincan Job ID `f4acf665ff762d406fc4bbeb` (`rc=0`, `4.44s`, 0 diagnostics).
- **Independent `#print axioms` audit on ALL public theorems (`tars`):**
  - Tincan Job ID `077621a18d7566c54abacb75` (`16.38s`).
  - Public theorems audited: **34 / 34** (100% coverage).
  - Allowed axioms only: union across all 34 public theorems is strictly `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- Re-ran `python tools/verify_result.py --lean Conjectures.NiesProfiniteHausdorffDimension --dir results/nies-profinite-hausdorff-dimension --skip-lean` after the `paper.tex` fixes and `paper.pdf` rebuild:
  - `[PASS] Forbidden tokens: 0 hits in NiesProfiniteHausdorffDimension.lean`
  - `[PASS] Markdown & LaTeX style lint clean in nies-profinite-hausdorff-dimension`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (115,729 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **File & LaTeX hygiene checks:**
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 disallowed operator macros, 5/5 citations (`BBCetal`, `BS`, `DDMS`, `Fal`, `MN`) matching 5/5 bibitems (0 missing, 0 uncited), all cross-references resolving cleanly (0 undefined refs).
  - `paper.pdf`: freshly compiled after the final `paper.tex` edit (`09:31:06` vs `09:30:09`).
  - `README.md` (52 lines, last modified `09:14:54`) and `verify.py` (811 lines, SHA-256 `901EFD8B276D7F24D3D5286BF2912B715AA2916250C139D758FD30F2E5010D57`, last modified `09:08:34`): untouched since the prior audit; `verify.py` is stdlib-only and passes under `-O -W error`.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Remediation verification of prior review `a28ce23c` findings:**
  1. `paper.tex:60-62` and `138-155` (Conventions and Lemma 2 / `lem:upper`, blocking defect resolved): a $\Pi^0_1$ closed subgroup $U \le G$ is now defined cleanly via $U = [T]$ for a computable tree $T \subseteq \bigcup_n L_n$ (equivalently $\{(n, x) : x \in U_n\}$ is $\Pi^0_1$ by compactness/finite levels). In Lemma 2, $u(n, s) \ge 1$ counts elements of $L_n$ with an extension to level $n + s$ in $T$, which is computable and non-increasing in $s$; by Kőnig's lemma (finite levels $L_n$ and $1 \in U$), $|U_n| = \min_s u(n, s)$. Using $|L_n| \to \infty$ (hence $|L_n| > 1$ for all sufficiently large $n$), the equivalence between $q < \dim_H(U)$ and $\exists a, b, N \, [a/b > q \wedge \forall n \ge N \, \forall s \, |L_n|^a \le u(n, s)^b]$ (taking $a = 0, b = 1$ when $q < 0$) holds in both directions and places the lower cut of $\dim_H(U)$ in $\Sigma^0_2$.
  2. `paper.tex:86-87` and `230-231` (optional polish applied): Theorem A and Lemma 5(2) explicitly set $L_0 = \{1\}$ and $W_0 = \{1\}$ alongside $W_k = C_p \wr C_{p^k}$ ($k \ge 1$), matching the inverse-system convention $L_0 = \{1\}$.
  3. `paper.tex:317-319` (optional polish applied): in Lemma 6(2), the Goursat step explicitly notes that a quotient of $L_{n-1}$ isomorphic to the simple group $S_n$ must be a single factor $S_k$ ($k < n$), contradicting distinct orders $|S_k|$.
- **End-to-end consistency:** All lemmas, theorems, and remarks in `paper.tex` and all exact checks in `verify.py` are mutually consistent with zero blocking gaps.

---

## Gate 5 — Sign-Off: PASS

All five gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying `lean/Conjectures.lean`, root `README.md`, `NiesProfiniteHausdorffDimension.lean`, `verify.py`, `results/nies-profinite-hausdorff-dimension/README.md`, or `paper.tex`.
