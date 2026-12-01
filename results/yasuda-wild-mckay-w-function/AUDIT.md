# Independent 5-Gate Audit: `ARXM-30115` (`YasudaWildMcKayWFunction`)

- **Target:** T. Yasuda, *Open problems in the wild McKay correspondence and related fields* (`arXiv:2107.07073v1`, Section 7, Problem 7.3 — comparison of $w^{\mathrm{WY}}$ and $w^{\mathrm{Yas}}$).
- **Audited files:**
  - `lean/Conjectures/YasudaWildMcKayWFunction.lean` (819 lines, 56 public theorems, 10 definitions)
  - `results/yasuda-wild-mckay-w-function/README.md`
  - `results/yasuda-wild-mckay-w-function/verify.py`
  - `results/yasuda-wild-mckay-w-function/paper.tex` (548 lines) and `paper.pdf` (142,633 bytes)
- **Overall Verdict:** **PASS** (all 5 gates passed).

---

## Gate 1 — Mathematical Faithfulness: PASS

- **Problem fidelity:** Accurately addresses Problem 7.3 of Yasuda (`arXiv:2107.07073v1`, Section 7), comparing Wood–Yasuda's weight $w^{\mathrm{WY}}(M) = \mathrm{codim}((V_k)^{H_0}) - \mathbf{v}_V(M)$ (`arXiv:1309.2879`, Def. 3.5, 3.7) with Yasuda's modified weight $w^{\mathrm{Yas}}(M) = \dim \eta_k^{-1}(o) - \mathbf{v}_V(M)$ (`arXiv:1412.5260`, Def. 8.1).
- **Conventions & general theory (`paper.tex:105-232`):** Right $G$-action on $M$ ($\sigma_{h_1 h_2} = \sigma_{h_2}\sigma_{h_1}$), tuning module $\Xi_L = \{v \in \mathcal{O}_L^n : \sigma_h(v) = \rho(h)v\}$, twisted right action $\tau_h(v) = \rho(h)^{-1}\sigma_h(v)$, and linear reduction $\bar\psi\colon y \mapsto \sum_j y_j \bar\psi_j$ on each reduced component of the special fibre match `WY15` and `Yas17b`. Theorem 1 (`paper.tex:170-201`), Proposition 3.1 (`paper.tex:203-222`, Sylow $p$-subgroup lifting via $H_0 = P \rtimes C$, recovering all three cases of `Yas17b`, Lemma 8.3), and Proposition 3.2 (`paper.tex:224-232`, additivity and unramified base-change invariance of $a_V(M) = \dim \eta_k^{-1}(o)$) are verified complete.
- **Counterexamples & mass sums (`paper.tex:236-315`):**
  - Case (A) ($K = \mathbb{Q}_2$, $\rho(\sigma) = -I_n$): exact classification over all 8 classes $d \in \{1, 5, -1, 3, 2, -2, 6, -6\}$ of $\mathbb{Q}_2^\times/(\mathbb{Q}_2^\times)^2$; $\Delta_V = 0$ for $d \in \{1, 5, -1, 3\}$ and $\Delta_V = n$ ($w^{\mathrm{WY}} = -n/2$, $w^{\mathrm{Yas}} = n/2$) for $d \in \{2, -2, 6, -6\}$. For $n = 2$, the mass sums are $\frac{1}{2}(4 \cdot 2^0 + 4 \cdot 2^1) = 6$ for $w^{\mathrm{Yas}}$ (matching the $A_1$ blowup stringy point count $2 \cdot \#\mathbb{P}^1(\mathbb{F}_2) = 6$) versus $\frac{1}{2}(4 \cdot 2^0 + 4 \cdot 2^{-1}) = 3$ for $w^{\mathrm{WY}}$.
  - Cases (B) ($K = \mathbb{Q}_p(\zeta_p)$, $\Delta_V = 2r$) and (C) ($K = k((t))$, Artin–Schreier phase transition at $m = ps$) verified.
- **Equal- and mixed-characteristic criteria (`paper.tex:317-503`):**
  - Theorem 3 (`paper.tex:359-384`): Smith normal form (`lem:snf`), arbitrarily deep totally ramified $P$-extensions via Artin–Schreier, Herbrand's theorem, freeness of $G_K(p)$, and Burnside's basis theorem (`lem:deep`), and valuation bound $v_L(w_i) \ge N + 1 - \#P \cdot a_i \ge 1$ are rigorous.
  - Theorem 4 (`paper.tex:386-442`): $G = (\mathbb{Z}/2)^2$ on $\mathbb{A}^3_{\mathbb{F}_4[[t]]}$ verified end-to-end ($\Delta_V = 0$ on every proper subgroup; $L : z_1^2 + z_1 = t^{-5}, z_2^2 + z_2 = t^{-7}$ yields $\mathbf{v}_V = 5$, $w^{\mathrm{WY}} = -4$, $w^{\mathrm{Yas}} = -3$, $\Delta_V = 1$).
  - Theorem 5 (`paper.tex:446-503`): cyclotomic companion matrix over finite $K/\mathbb{Q}_p$; trace-unit equivalence, Hilbert's different formula ($\mathrm{Tr}(\mathfrak{m}_L) = \mathfrak{p}_K^{\lfloor(\delta+1)/p\rfloor}$), local class field theory, and Hensel's lemma establish $\Delta_V(L) = 1 \iff t = pe/(p-1)$ and $w^{\mathrm{Yas}} \equiv w^{\mathrm{WY}} \iff \zeta_p \notin K$.
- **Scope honesty & definitions:** Clear, consistent boundary between formalized results (56 public theorems) and paper-only proofs in `YasudaWildMcKayWFunction.lean:16-53`, `README.md:34-50`, and `paper.tex:505-531`. Zero trivialized definitions.

---

## Gate 2 — Lean 4 Compile, Axioms & Hygiene (via Tincan): PASS

- **Configuration:** `lean/lakefile.toml` enforces `autoImplicit = false` and `relaxedAutoImplicit = false` (`leanprover/lean4:v4.33.1` + Mathlib).
- **`lake build` (Tincan):**
  - Command: `python tools/tincan_run.py --slot cpu --node mickeyd --timeout 600 --wait 180 lake build Conjectures.YasudaWildMcKayWFunction`
  - Job ID: `f4232a3eef1f41b154910f0b` (assigned to `mickeyd` / `mickey17`, 18 threads, `cache_hit=True`, `elapsed_s=508.58`)
  - Result: `ok=True`, `rc=0`, `Build completed successfully (8706 jobs).`, 0 errors, 0 warnings, 0 info messages.
- **Axioms check (Tincan):**
  - Command: `python tools/tincan_run.py --slot cpu --node mickeyd --timeout 600 --wait 180 axioms Conjectures.YasudaWildMcKayWFunction <all 56 public theorems>`
  - Job ID: `39425d7d3e500af2b77621d1` (assigned to `mickeyd` / `mickey17`, 18 threads, `cache_hit=True`, `elapsed_s=37.0`)
  - Result: `ok=True`, `rc=0`, 0 errors/warnings/info on full file elaboration. All 56 public theorems (`YasudaWildMcKayWFunction.discrepancy_eq_finrank_quotient` at line 76 through `YasudaWildMcKayWFunction.plateau_val` at line 813) depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]` (44 use `[propext, Classical.choice, Quot.sound]`, 11 use `[propext, Quot.sound]`, and `artinSchreier_equivariance` uses `[propext]`).
- **Hygiene:** 0 hits for all 11 forbidden tokens across `YasudaWildMcKayWFunction.lean` (including comments).

---

## Gate 3 — Verification Scripts: PASS

- `python -O -W error results/yasuda-wild-mckay-w-function/verify.py`:
  - Exit code `0`, stdlib-only (`fractions`, `math`), exact arithmetic, no bare `assert` (uses `require`).
  - Passed all 6 sections (Sections 1, 2, 3, 4, 4b direct truncated power-series kernel solver, and 5) and printed `ALL CHECKS PASSED`.
- `python tools/verify_result.py --lean Conjectures.YasudaWildMcKayWFunction --dir results/yasuda-wild-mckay-w-function --skip-lean`:
  - Exit code `0`, printed `ALL GOLD-STANDARD LOCAL GATES PASSED` (forbidden-token scan, Markdown/LaTeX lint, `verify.py`, and `paper.pdf` compilation with 0 TeX warnings, 142,633 bytes).

---

## Gate 4 — Preprint (`paper.tex` / `paper.pdf`) & `README.md` Quality: PASS

- **Metadata & lint:** `\author{Salem Levinstein}` verified (`paper.tex:43`); 0 `\thanks`; 0 internal/AI/strike references in `paper.tex`; 0 forbidden LaTeX macros in `README.md`; 0 TeX warnings under `tectonic.exe`.
- **Citations & cross-consistency:** All bibliographic entries (`SerreGC`, `SerreLF`, `WY15`, `Yas17a`, `Yas17b`, `Yas21`) and section/proposition references match the cited literature and are consistent across `paper.tex`, `README.md`, `YasudaWildMcKayWFunction.lean`, and `verify.py`.
- **Minor non-blocking comment notes:**
  1. `lean/Conjectures/YasudaWildMcKayWFunction.lean:9` cites `arXiv:1412.5260, Def. 8.2` in the module docstring, whereas `paper.tex:119` and `README.md:5` correctly cite `Def. 8.1` (JEMS 2017 numbering).
  2. `results/yasuda-wild-mckay-w-function/verify.py:293` labels Section 3 `(Theorem 4)` in a comment (it corresponds to Theorem 5 in `paper.tex`), and `verify.py:8` parenthetically writes `(SL_{p-1}(O_K))` whereas for $p = 2$ the $1 \times 1$ companion matrix $(-1)$ has determinant $-1 \in \mathrm{GL}_1(\mathcal{O}_K)$ (the explicit matrix test in `verify.py` uses $p = 3$, and `paper.tex:448-452` makes no $\mathrm{SL}_{p-1}$ claim).

---

## Gate 5 — Verdict: PASS

All five gates passed with zero blocking issues.
