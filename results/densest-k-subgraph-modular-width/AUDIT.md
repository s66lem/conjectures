# Independent Audit of `ARXC-30020` (`Conjectures.DensestKSubgraphModularWidth`)

Independent cross-provider 5-Gate Gold-Standard Audit of the negative resolution of Open Question 1 in Section 6.3 (*FPT in Decomposition*) of *Open Problems in (Hyper)Graph Decomposition* (Dagstuhl Seminar 23331, arXiv:2310.11812), performed on 2026-12-02.

**Overall Verdict:** **PASS** (all 5 gates passed; 0 blocking issues, 0 non-blocking issues).

## Artifact & Build Summary

- **Lean module:** `lean/Conjectures/DensestKSubgraphModularWidth.lean`
- **SHA-256:** `706fb891a4cede1e482ca316c8b15b4ebc4e3113de5bdeae765908edb69ad5c1`
- **Size:** `131,160` bytes (`2,868` lines)
- **Toolchain & options:** `leanprover/lean4:v4.33.1` + Mathlib (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Public declarations:** `211` public non-instance declarations (`128` `theorem`, `75` `def`, `4` `abbrev`, `2` `structure`, `2` `inductive`), plus `8` anonymous `instance`s; `0` `private`/`protected` declarations
- **Tincan `lake build` job:** `3834a203ad1efcfc0894b064` on node `ash` (`rc = 0`, `585.59s`, `8706` jobs, `0` errors / `0` warnings / `0` info)
- **Tincan `#print axioms` job:** `5f19936c0559d10332885d60` on node `tars` (`rc = 0`, `300.61s`, `128/128` public theorems verified)

## 5-Gate Summary

| Gate | Verdict | Key Evidence |
|---|---|---|
| 1. Faithfulness & Scope | **PASS** | Exact faithfulness to `SOLUTION.md` across Lemmas 1–6, Theorem 1 (parts 1–2), and Corollary 4 edge identity; both documented adaptations (`T* = ceil(D/2)` and weaker Lemma 5 `L` bound) are mathematically sound and truthfully disclosed; honest paper-only separation; `211/211` exact Scope table match (`0` missing, `0` extra, `0` duplicates); `0` hardcoded row numbers, `0` `operatorname` macros, `0` `file:///` links in `README.md`. |
| 2. Independent Tincan Build & Axiom Audit | **PASS** | `lake build Conjectures.DensestKSubgraphModularWidth` succeeded on `ash` (`3834a203ad1efcfc0894b064`, `rc = 0`, `0` diagnostics). Independent `#print axioms` on `tars` (`5f19936c0559d10332885d60`, `rc = 0`) confirmed all `128/128` public theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`0` non-standard axioms). |
| 3. Forbidden Tokens & Naming | **PASS** | `verify_result.py --skip-lean` passed cleanly. Independent scan of all `2,868` lines (including comments) found `0` hits for all 14 forbidden tokens. All `211/211` public declaration names are pure ASCII and non-dotted. |
| 4. Verifier (`verify.py`) | **PASS** | `python -O -W error results/densest-k-subgraph-modular-width/verify.py` exited `0` with `ALL CHECKS PASSED`. Stdlib-only imports (`itertools`, `random`), `0` `assert` statements. |
| 5. Manuscript (`paper.tex` / `paper.pdf`) | **PASS** | `\author{Salem Levinstein}`, `0` `\thanks`, `0` overclaims, accurate formalization scope disclosure, valid `%PDF-1.5` (`4` pages, `99,105` bytes), compiled with `0` TeX warnings. |

---

## Detailed Gate Findings

### Gate 1: Faithfulness & Scope — **PASS**

1. **Mathematical faithfulness vs. `SOLUTION.md`, `README.md`, and `paper.tex`:**
   - **Graph model & DkS:** `edgeCount`, `two_mul_edgeCount`, and `DkS` formalize undirected induced edge counts and the exact decision problem ($\exists S, |S| \le k \land |E(G[S])| \ge T$). Lemma 1 is proved in `dks_iff_exists_card_eq`.
   - **Modular-width & parse trees:** `ModTree` models (O1)–(O4) (`introduce`, `union`, `join`, `substitute`) with `ModTree.width` equal to the largest quotient graph size used in (O4) (`0` for cographs), matching the Dagstuhl 23331 definition verbatim. `HasModularWidthAtMost` and `IsCographRealizable` match the paper.
   - **Threshold graphs (Lemmas 3 & 4):** `threshold_peel_vertex`, `threshold_isCographRealizable`, and `threshold_modularWidth_le_two` establish cograph realizability and $\mathrm{mw} \le 2$. `thrVal` and `threshold_dks_exact` prove the exact densest-$s$ edge bound and attainment by prefix sets.
   - **Substitution edge counts & width:** `pairCount_substGraph_le`, `pairCount_substGraph_prefix`, and `substGraph_hasModularWidthAtMost` prove the exact blow-up edge bound, prefix equality, and modular-width bound $|\iota|$ for one substitution of cographs into a quotient on $\iota$.
   - **Sidon encoding (Lemma 2):** `sidonCode`, `sidonCode_even`, `sidonCode_bounds`, and `sidonCode_sidon` prove parity, range $[2, 4p^2]$, and the $B_2$ uniqueness property for odd primes $p$.
   - **Chord interpolation (Lemma 5):** `chordSlope`, `chord_residual`, and `companion_residual` prove the exact peak characterization on $[L - \sigma, L + a_r]$ and the $\kappa = 0$ companion case.
   - **Reduction, anchor swap, sum-of-squares, and PSI equivalence (Lemma 6 & Theorem 1):** `RedData`, `RedData.Valid`, `RedData.quot`, `RedData.redGraph`, `RedData.key_identity`, `RedData.blowup_identity`, `RedData.anchor_full`, `RedData.dks_iff`, `RedData.modularWidth_le`, `psi_iff_dks`, `psiData_modularWidth`, and `psi_reduction` faithfully carry out the full construction, anchor-clique swap, sum-of-squares decomposition $(\star)$, completeness, soundness, modular-width bound $(d + 2)q + 4$, and empty-edge-class handling (mapping to the edgeless 2-vertex graph with $k = 2, T = 1$).
   - **Complementation (Corollary 4):** `edgeCount_compl_add` proves $2|E(\overline{G}[S])| + 2|E(G[S])| = |S|(|S| - 1)$.

2. **Verification of documented adaptations:**
   - **`T* = ceil(D / 2)` (`RedData.Tstar := ((R.Dtwo + 1) / 2).toNat`):** Soundness (`dks_imp`) uses `2 * (R.Tstar : ℤ) ≥ R.Dtwo`, which holds unconditionally for integer ceiling division; completeness (`imp_dks`) constructs a prefix witness whose exact doubled edge count equals `R.Dtwo`, forcing `R.Dtwo` to be even and `R.Tstar = R.Dtwo / 2 = edgeCount` on every yes-instance. Both `paper.tex` and `README.md` describe this accurately.
   - **Weaker Lemma 5 `L` bound:** `chord_residual` requires `(κ + 1) * slack + κ * N + 3 ≤ L` (and `companion_residual` requires `slack + 3 ≤ L`), strictly strengthening Lemma 5 relative to the looser `(κ + 2) N_slack + (κ + 1) N + 10` (and `2 N_slack + 10`) in `SOLUTION.md`. On $[L - \sigma, L - 1]$, $2(R(L) - R(s)) = (L - s)((\kappa + 1)(L + s) - 2B - 1) \ge (L - s)((\kappa + 1)\sigma + 1) > 0$ (and $(L - s)(L + s - 3) > 0$ for $\kappa = 0$ with $s \ge 3$), and $d_1 \le \kappa N + 3 \le L$. Meanwhile, `RedData.LX`, `LY`, `LZ`, and `LU` retain the exact `SOLUTION.md` definitions (`LX_ge`, `LY_ge`, `LZ_ge`, `LU_ge`). `paper.tex` Lemma 4 matches Lean verbatim.

3. **Honest paper-only separation:** Both `README.md` (Scope section) and `paper.tex` (Abstract and Section 6) explicitly state that W[1]-hardness, the ETH lower bound transfer via Marx (2010), running-time claims (polynomial construction time and $O((k+1)^{\mathrm{mw}}|V|)$ XP DP), the asymptotic polynomial size bound beyond $|V(G)| = Q_{\mathrm{tot}} + N_{\mathrm{rest}}$, and modular-width invariance under complementation are proved in `paper.tex` only and not formalized in Lean.

4. **`README.md` Scope table & lint:**
   - Scope table entries: `211` entries (`211` unique) vs. `211` public non-instance Lean declarations (`0` missing, `0` extra, `0` duplicates).
   - Lint checks: `0` hardcoded row numbers or catalog IDs, `0` occurrences of `operatorname`, `0` `file:///` links.

---

### Gate 2: Independent Tincan Build & Axiom Audit — **PASS**

- **Build command:** `python tools/tincan_run.py --node ash --wait 1800 lake build Conjectures.DensestKSubgraphModularWidth`
  - **Job ID / Node:** `3834a203ad1efcfc0894b064` on `ash` (`cpu` slot, `18` threads, `cache_hit = true`)
  - **Result:** Exit code `0`, `585.59s`, `Build completed successfully (8706 jobs)`, `0` errors, `0` warnings, `0` info diagnostics.
- **Axiom command:** `python tools/tincan_run.py --wait 1800 axioms Conjectures.DensestKSubgraphModularWidth <all 128 public theorems>`
  - **Job ID / Node:** `5f19936c0559d10332885d60` on `tars` (`cpu` slot, `18` threads, `cache_hit = true`)
  - **Result:** Exit code `0`, `300.61s`, `128/128` unique public theorems reported (`0` missing, `0` extra, `0` non-axiom diagnostic lines).
  - **Axiom distribution:**
    - `115` theorems: `[propext, Classical.choice, Quot.sound]`
    - `5` theorems: `[propext, Quot.sound]`
    - `3` theorems: `[propext]`
    - `5` theorems: no axioms (`[]`)
  - **Non-standard axioms:** `0`.

---

### Gate 3: Forbidden Tokens & Naming — **PASS**

- **Local gate script:** `python tools/verify_result.py --lean Conjectures.DensestKSubgraphModularWidth --dir results/densest-k-subgraph-modular-width --skip-lean` exited `0` (`ALL GOLD-STANDARD LOCAL GATES PASSED`).
- **Independent forbidden-token scan (all `2,868` lines including comments):** `0` hits for every required token: `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial `, `set_option`, `local instance`, `Classical.choose`, `macro`, `syntax`, `elab`.
- **Declaration naming:** All `211/211` public declaration names are pure ASCII and non-dotted (`0` non-ASCII names, `0` dotted raw names).

---

### Gate 4: Verifier (`verify.py`) — **PASS**

- **Execution:** `python -O -W error results/densest-k-subgraph-modular-width/verify.py` exited `0` and printed `ALL CHECKS PASSED`.
- **Coverage verified:**
  1. Even Sidon encoding across 6 `(q, n)` parameter pairs (Bertrand bound, parity/range, pairwise sum uniqueness).
  2. Threshold cograph parse trees, edge-set equivalence, $P_4$-freeness, and brute-force DkS over all subsets on 5 graphs.
  3. Full PSI / Multicolored Clique reduction on 8 YES/NO instances (`MC_K3`, `MC_K4`, `PSI_Prism3`, `PSI_K33`), checking exhaustive module residual peaks, direct-vs-identity equality on 50 random feasible tuples per instance, exact $T^*$ attainment on YES instances, complement Sparsest $k$-Subgraph identity, and $< T^*$ on NO instances.
  4. Exact XP modular-decomposition DP vs. brute force on `P4` and `C5` prime-quotient graphs.
  5. Cross-checks of Lean conventions (`chordSlope`, `T*` ceiling rounding, threshold peeling, complement identity, handshake identity).
- **Hygiene (AST audit):** Imports strictly stdlib (`itertools`, `random`); `0` `assert` statements (all checks use `require(...)`).

---

### Gate 5: Manuscript (`paper.tex` & `paper.pdf`) — **PASS**

- **`paper.tex` (`13,227` bytes, `238` lines):**
  - `\author{Salem Levinstein}` verified; `0` `\thanks` commands; `0` row numbers or catalog IDs; `0` `file:///` links.
  - Mathematical arguments (Lemmas 1–4, construction, anchor-swap inequality $|A \cap W_{\mathrm{anc}}| > |A \cap \mathrm{core}|$, sum-of-squares decomposition, completeness, soundness, width/size, and XP dynamic program) are rigorous and free of overclaims.
  - Section 6 (*Formal verification*) accurately reports formalized vs. paper-only items.
- **`paper.pdf`:** Valid `%PDF-1.5`, `4` pages, `99,105` bytes, compiled via `tectonic` with `0` TeX warnings.
