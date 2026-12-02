# Cross-Provider Audit: `FORM-20050` (`Conjectures.EllulShallitLssnsExponent`)

- **Target:** K. Ellul, B. Krawetz, J. Shallit, and M.-w. Wang, *Regular expressions: new results and open problems*, J. Autom. Lang. Comb. 10 (2005), 407–437, Open Problem 6 (`FORM-20050`): growth of $h(n) = \max_{|\mathrm{alph}(E)| = n} \mathrm{lssns}(E)$ over binary regular expressions, resolving the exponential growth constant $\lim_{n\to\infty}\log_2 h(n)/n = \lim_{n\to\infty}\log_2 h_1(n)/n = 1/2$.
- **Files audited:**
  - `lean/Conjectures/EllulShallitLssnsExponent.lean` (1,340 lines, 61,590 bytes, SHA-256 `f218724859aba7a8373018f4241a3efbc8f80699cb3ba7bfb25a686ac732a414`)
  - `results/ellul-shallit-lssns-exponent/README.md` (55 lines, 8,615 bytes, SHA-256 `a0e891adbd9b36a91e2e4624bf8d7a06b8788e851ef80c77dfca6122bcf1a136`)
  - `results/ellul-shallit-lssns-exponent/verify.py` (898 lines, 32,543 bytes, SHA-256 `86ee0e179d0768d402a1adde3f6bee0261b21d5cc8e80779ab0be3cd62c663bc`)
  - `results/ellul-shallit-lssns-exponent/paper.tex` (385 lines, 20,868 bytes, SHA-256 `10d0bd01b0d0879b4f84f2b7884d077e82508c65a98af28e1fe9685cd4a415fa`)
  - `results/ellul-shallit-lssns-exponent/paper.pdf` (6 pages, 116,662 bytes, SHA-256 `67a02ddb7c300e9898192b3445348c0b356109c03eab0b7413ef2605d4fc1bfc`)
- **Reference source compared:** `scratch/pr28_sources/211_ellul/SOLUTION.md` (48,371 bytes).
- **Overall verdict:** **PASS** (all 5 gates passed; 0 blocking defects).

---

## Gate 1 — Mathematical Faithfulness & Scope: PASS

- **Problem statement and object faithfulness:** Compared `EllulShallitLssnsExponent.lean`, `README.md`, and `paper.tex` against Ellul–Krawetz–Shallit–Wang (2005, Open Problem 6) and `scratch/pr28_sources/211_ellul/SOLUTION.md`:
  - Binary regular expressions are formalized as Mathlib's `RegularExpression Bool` (`RE`), with exact alphabetic width `alphaWidth` (0 on `0`/`1`, 1 on `char`, additive on `+`/`*`, invariant on `.star`) and total size `exprSize` (`alphaWidth_le_exprSize`).
  - `lssns`, `h`, and `h1` match the exact definitions (`lssns E = 0` when $L(E) = \{0,1\}^*$, otherwise the minimum length of a word outside $L(E)$), with `lssns_eq_zero`, `lssns_spec`, `lssns_of_singleton`, `h1_le_h`, `h_le_of_forall`, `le_h1_of_witness`.
  - Lower-bound construction `Elower b s ms` (`E1a`, `E1b`, `E1c`, `E1d`, `E1e`, `Elen` with `Rrem`, `Estart`, `Eend1`, `Eend2`, and the single factored transition checker `Estep = gapR (Adelim + Acarry0 + Acarry1) (s * b + 2)`) and counter word `Wd b s` faithfully match the construction, with `gapR_add`, `alphaWidth_Elower` ($\le 2sb + \Omega(b, ms)$), `false_mem_Elower`, `length_Wd`, `Mb_eq_choose`, Lemma 5 (`eq_of_zeros_of_count`), carry rule (`digit_succ`, `block_step`), CRT length bound (`le_of_modEq_lcmList`), and conditional asymptotic lower-rate theorems (`lower_rate`, `lower_rate_real`) parameterized explicitly by `SingletonComplementStatement`.
  - Abstract partitioned-NFA upper-bound infrastructure (`stepSet`, `runSet`, `runSet_append`, `exists_short_reject`, `runSet_subset_class`, `exists_reach_family_trivial`, `exists_reach_family_unary`, `exists_traj_family`, `balance_sq`, `short_reject_sq`) faithfully formalizes the Glushkov-class subset counts, eventually-monotone trajectory count, and balancing inequality.
- **Honest scope separation:** Both `README.md` (Status and Scope sections) and `paper.tex` (Section 4 and inline remarks) explicitly state that Theorem 2 (`SingletonComplementStatement`), the Glushkov position automaton construction, the existence of a period $P \le g(m)$ after $10m^3$ steps in Lemma 3, Landau's asymptotics, the sharper prime-moduli/Chebyshev second-order bounds, and the extension to larger alphabets are proved in `paper.tex` (and checked on finite instances in `verify.py`) rather than unconditionally in Lean. Martynova–Okhotin (`arXiv:2504.20555`, 2025) are properly credited for the upper-bound method.
- **100% Scope table match:** Parsed all public declarations in `EllulShallitLssnsExponent.lean`: **141 public declarations** (91 public theorems/lemmas, 50 public definitions/abbreviations, 0 private declarations) vs **141 unique entries** in `README.md`'s Scope table (**0 missing, 0 extra, 0 duplicates**).
- **Documentation hygiene:** `results/ellul-shallit-lssns-exponent/README.md` has **0** hardcoded catalog row numbers, **0** disallowed LaTeX operator macros, and **0** local file-URI links.

---

## Gate 2 — Independent Tincan `ash` Build & Axiom Audit: PASS

- **Lean file SHA-256:** `f218724859aba7a8373018f4241a3efbc8f80699cb3ba7bfb25a686ac732a414` (`lean/Conjectures/EllulShallitLssnsExponent.lean`, 1,340 lines, 61,590 bytes).
- **Independent `lake build` on Tincan (`ash`):**
  - Command: `python tools/tincan_run.py --node ash --wait 120 lean Conjectures.EllulShallitLssnsExponent`
  - Tincan Job ID: `8d368dbc0e999b43c9a67b93` (`node=ash`, `slot=cpu`, `threads=18`, `toolchain=leanprover/lean4:v4.33.1`, `cache_hit=True`, `elapsed_s=8.05`)
  - Result: `rc=0`, `Build completed successfully (8706 jobs).`, **0 errors, 0 warnings, 0 info diagnostics**.
- **Independent full `#print axioms` audit on Tincan (`ash`):**
  - Command: `python tools/tincan_run.py --node ash --wait 120 axioms Conjectures.EllulShallitLssnsExponent <all 91 public theorems>`
  - Tincan Job ID: `ae128515aafe6dc8e5232f83` (`node=ash`, `slot=cpu`, `threads=18`, `toolchain=leanprover/lean4:v4.33.1`, `elapsed_s=48.36`, full re-elaboration of `Conjectures/_AxiomCheck.lean`)
  - Result: `rc=0`, **91 / 91 public theorems audited** (100% coverage; 10 zero-axiom theorems, 81 using subsets of `[propext, Classical.choice, Quot.sound]`).
  - Axiom union across all 91 theorems: strictly `[propext, Classical.choice, Quot.sound]` (**0** disallowed axioms; **0** warnings/errors/info diagnostics).

---

## Gate 3 — Zero Forbidden Tokens & Naming: PASS

- **Local gate runner:** Ran `python tools/verify_result.py --lean Conjectures.EllulShallitLssnsExponent --dir results/ellul-shallit-lssns-exponent --skip-lean` (exit code 0):
  - `[PASS] Forbidden tokens: 0 hits in EllulShallitLssnsExponent.lean`
  - `[PASS] Markdown & LaTeX style lint clean in ellul-shallit-lssns-exponent`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (116,662 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **Independent full-file scan (including comments):** **0 hits** across all 11 forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`).
- **Naming check:** All **141 / 141** public declarations (including all **91 / 91** public theorems) use pure ASCII non-dotted identifiers (`[A-Za-z0-9_]+`).

---

## Gate 4 — Verifier Gate: PASS

- **Execution:** Ran `python -O -W error results/ellul-shallit-lssns-exponent/verify.py` (exit code 0, prints `ALL CHECKS PASSED`).
- **Static AST audit:**
  - Imports: `collections`, `fractions`, `math`, `random` (**stdlib only**).
  - `assert` statements: **0** (all checks use explicit `check(...)` raising `RuntimeError`).
- **Coverage verified:**
  - Revolving-door Hamiltonian cycles $J(b, b/2)$ for $b \in \{2, 4, 6, 8, 10, 12\}$.
  - Exhaustive exact complement verification ($\{0,1\}^* \setminus L(E) = \{W_{b,s}\}$ via product DFA, co-reachability, acyclicity, and path count $= 1$) for $(b,s) \in \{(4,1), (4,2), (4,3), (6,1)\}$ with both revolving-door and lexicographic (Lean) orderings, prime and composite moduli (`[2]`, `[3]`, `[4]`, `[2, 3]`), exact per-component widths, and both paper and Lean `Omega` width bounds.
  - Finite Lean lemmas: carry rule `digit_succ`, $M = \binom{b}{b/2}$, Lemma 5, pigeonhole/reachable-subset/trajectory counts across 300 random partitioned NFAs, `balance_sq`, and exact integer replay of `lower_rate` parameters for $N \in \{1, 2, 3\}$.
  - Analytical lemmas: central binomial inequality ($1 \le m \le 200$), Chebyshev bound $\vartheta(x) > x/2$ ($11 \le x \le 2000$), unary NFA bound $10m^3 + (m+1)g(m)$ (Wielandt, coprime cycles, 200 random NFAs), and monotone asymptotic progression of the lower-bound exponent ratio to $0.47262$.

---

## Gate 5 — Manuscript Gate: PASS

- **Metadata & lint (`paper.tex`, inspected via Python):**
  - Line 19: `\author{Salem Levinstein}` present; **0** occurrences of `\thanks`.
  - **0** undefined `\ref`/`\eqref` (all 18 labels valid), **0** undefined or unused citations (6/6 `\bibitem` keys `EKSW`, `Glushkov`, `Landau`, `MO`, `NW`, `RS` cited and defined).
  - **0** hardcoded catalog row numbers, **0** disallowed LaTeX operator macros, **0** local file-URI links.
- **Faithfulness & no overclaims:** `paper.tex` matches the mathematical proofs of `SOLUTION.md`, the Lean formalization (`EllulShallitLssnsExponent.lean`), and `verify.py`. Section 4 states the exact Lean coverage and explicitly enumerates every paper-only ingredient (Theorem 2, Glushkov construction, periodicity $P \le g(m)$ in Lemma 3, Landau's theorem, and prime-sum asymptotics).
- **PDF artifact (`paper.pdf`):** Exists (116,662 bytes, valid `%PDF-1.5` document, 6 pages), and `tectonic` compilation via `tools/verify_result.py` succeeded with **0 TeX warnings**.
