# Cross-Provider Audit: `FORM-22044` (`Conjectures.SwisherVanHammeC3`)

- **Target:** H. Swisher, *On the supercongruence conjectures of van Hamme*, Res. Math. Sci. **2** (2015), Article 18 (arXiv:1504.01028), Section 7, Conjecture (C.3), and the companion (CC) of V. J. W. Guo and S.-D. Wang (Proc. Roy. Soc. Edinburgh Sect. A, 2019).
- **Files audited:**
  - `lean/Conjectures/SwisherVanHammeC3.lean` (920 lines)
  - `results/swisher-van-hamme-c3/README.md` (60 lines)
  - `results/swisher-van-hamme-c3/verify.py` (858 lines)
  - `results/swisher-van-hamme-c3/paper.tex` (422 lines) and `paper.pdf` (123,601 bytes)
- **Overall verdict:** **PASS** (all 5 gates passed; 0 blocking issues after remediation of the two `paper.tex` defects from prior review `d455bfbf`).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement faithfulness:** `paper.tex`, `README.md`, and `SwisherVanHammeC3.lean` accurately formulate Swisher's Conjecture (C.3) ($S((p^r-1)/2) \equiv p\,S((p^{r-1}-1)/2) \pmod{p^{4r}}$ for primes $p \ge 5$, $r \ge 1$), Guo–Wang's companion (CC) ($S(p^r-1) \equiv p\,S(p^{r-1}-1) \pmod{p^{4r}}$), and the sharp $p = 3$ result ($3^{4r-1}$ for all $r \ge 1$, failing modulo $3^4$ at $r = 1$ since $S(1) - 3S(0) = -27/16$).
- **Verbatim Scope table check:** All **55 / 55** Lean declaration names listed in `README.md`'s Scope table exist verbatim in `SwisherVanHammeC3.lean` (0 missing).
- **Honest scope & certificate-polynomial bridge:** Both `README.md` (Status and Scope sections) and `paper.tex` cleanly and accurately state the boundary between Lean and the paper:
  - **Formalized in Lean:** exact statements (`S`, `pochHalf`, `SwisherC3`, `GuoWangCC`, `ThreeAdicC3`, `ThreeAdicCC`, `IsPInt`), Pochhammer/central-binomial equivalences and $p$-integrality of $S(m)$, explicit base cases ($r = 1$ for $p \in \{3, 5, 7\}$ and failure modulo $3^4$), telescoping and Piece B/C coefficient identities, the $x$-shifted $q$-WZ pair (`wzF`, `wzG`, `wz_pair`, `wz_telescope`, `wz_sum`), the unit-product cancellation lemma modulo $\delta^3$ and the $H_{a,t}$ weight/prefactor identities, the partial-fraction step (`lemma4_partial_fraction`), the upper-triangular backward-recursion peeling lemma (`peel`, `peel_spec`, `peelCoeff_isPInt` giving $v_p(c_j) \ge j - 1 - \delta_{p,3}$), and the monic cyclotomic division bridge (`bridge`, `Certificate`, `of_certificate`, `swisherC3_of_certificate`, `guoWangCC_of_certificate`, `threeAdic_of_certificate`).
  - **Proved in `paper.tex` only (not formalized in Lean):** Jackson's terminating ${}_6\phi_5$ specialization (Gasper–Rahman (II.21)), the cyclotomic root-of-unity sum beyond the partial-fraction step (Lemma 5), the $q$-WZ specialization $F(am+n, am+b) = P_{am}^2 P_{2am} F_{q^{2am}}(n,b)$, the local-ring congruences in $\mathbb{Q}[q]_{(\Phi_m)}$ for Pieces A, B, and C, Theorems 1 and 2, the $\Phi_{p^j}^4$-congruences for $D_{r,d}$ and values of $E_k$, and the existence/divisibility of the certificate polynomial $F = p^{\delta_{p,3}} M_r (D - R) \in \mathbb{Z}_{(p)}[q]$. Accordingly, Theorem 3 in Lean (`swisherC3_of_certificate`, `guoWangCC_of_certificate`, `threeAdic_of_certificate`) is explicitly conditional on `Certificate`.

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Lean file integrity:** `lean/Conjectures/SwisherVanHammeC3.lean` (SHA-256 `3CB21BEE4E5C0D74BE0073BD746B7B31838CA4F6E7E15E9EFF9C90F8E8E73C2E`, last modified `2026-12-01 08:05:18`) was not modified after the prior Gate-2 Tincan verification; no Tincan re-run was required.
- **Independent build on Tincan (`johnny5`):**
  - `lake build Conjectures.SwisherVanHammeC3` — Tincan Job ID `0b4029df0e5db6fdb9198361` (PASS, 0 errors, 0 warnings).
  - `lake env lean` check — Tincan Job ID `28d90a17aef65ef2b8960938` (PASS, 0 errors, 0 warnings).
- **Independent `#print axioms` audit on ALL public theorems (`johnny5`):**
  - Tincan Job ID `1caae8b55fd909385735877e`.
  - Public theorems audited: **60 / 60** (100% coverage).
  - Allowed axioms only: union across all 60 public theorems is strictly `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- Re-ran `python tools/verify_result.py --lean Conjectures.SwisherVanHammeC3 --dir results/swisher-van-hamme-c3 --skip-lean` after the `paper.tex` / `README.md` fixes and `paper.pdf` rebuild:
  - `[PASS] Forbidden tokens: 0 hits in SwisherVanHammeC3.lean`
  - `[PASS] Markdown & LaTeX style lint clean in swisher-van-hamme-c3`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (123,601 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **File & LaTeX hygiene checks:**
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 disallowed operator macros, 0 tabs/control characters, 7/7 citations matching 7/7 bibitems, 16/16 cross-references resolving with 0 undefined refs.
  - `paper.pdf`: freshly compiled after the final `paper.tex` edit (`08:41:25` vs `08:40:50`).
  - `README.md`: clean markdown, 0 disallowed operator macros, `Lemma 5` reference at line 55 matches `lem:cyc` (the 5th lemma in `paper.tex`).
  - `verify.py` (SHA-256 `998DFBAA5ADCF76C176C35795E9B6F8E4DFBA52152EDCC4970EB137D830449D9`): untouched, stdlib-only, passes under `-O -W error`.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Remediation verification of prior review `d455bfbf` findings:**
  1. `paper.tex:63`: corrupted `<TAB>te{GZ}.` fixed to `\cite{GZ}.`, resolving to `\bibitem{GZ}` (Guo–Zudilin, J. Combin. Theory Ser. A 178, 2021).
  2. `paper.tex:259-260` (proof of Lemma 7 / `lem:C`): dropped factor in $\mathcal{M}_0(x; q)$ restored to
     $$\frac{(x^2q^{1+m};q^2)_b\,(q^{1-m};q^2)_b}{(x^2q^{2+m};q^2)_b\,(q^{2-m};q^2)_b} \quad\text{replaced by}\quad \frac{(x^2q;q^2)_b\,(q;q^2)_b}{(x^2q^2;q^2)_b\,(q^2;q^2)_b},$$
     matching Lemma 2 (`lem:jackson`, lines 139–145) and the subsequent first-order comparison with $\mathcal{K}_0$.
  3. `paper.tex:323-331` (Section 3, $\Phi_{p^j}$-adic to $p$-adic lifting): the $j = 1$ edge case is now cleanly separated from $2 \le j \le r$. For $j = 1$, Theorem 2 with $m = p$, $N = p^{r-1}$ directly yields $D(q) \equiv \alpha_1 (1-q)^2 q^{(1-p)/2} [p]_q^3 \pmod{\Phi_p(q)^4}$ with $\alpha_1 = \frac{p^2-1}{24}\tau_{r-1,d}$. For $2 \le j \le r$, subtracting $q^{(1-p)/2}[p]_q$ times Theorem 2 applied to $L_d(p^{r-1}; q^p)$ with base $q^p$, $m = p^{j-1}$, $N = p^{r-j}$ cancels the main term and combines the error terms via $\Phi_{p^{j-1}}(q^p) = \Phi_{p^j}(q)$ and $[p]_q [p^{j-1}]_{q^p} = [p^j]_q$ to yield $\alpha_j = \frac{p^{2j}-p^{2j-2}}{24}\tau_{r-j,d}$.
  4. `README.md:55`: `Lemma 4` updated to `Lemma 5`, matching the numbering of `lem:cyc` in `paper.tex`.
- **End-to-end proof consistency:** Theorems 1–3, Lemmas 1–9, and `verify.py` (checking WZ/Jackson identities, Lemma 5, $H_{a,t} \equiv 1$, Theorems 1–2 in $\mathbb{F}_P[[t]]/(t^6)$, exact division by $\prod \Phi_{p^j}^4$, $v_p(c_j)$ bounds, and (C.3)/(CC) numerically for $p \in [3, 31]$) are mutually consistent with zero blocking gaps.

---

## Gate 5 — Sign-Off: PASS

All five gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying `lean/Conjectures.lean`, root `README.md`, `SwisherVanHammeC3.lean`, `verify.py`, or `paper.tex`.
