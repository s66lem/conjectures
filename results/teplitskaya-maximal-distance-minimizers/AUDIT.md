# Cross-Provider Audit: `ARXM-30148` (`Conjectures.TeplitskayaMaximalDistanceMinimizers`)

- **Target:** Y. Teplitskaya, *Open problems on Steiner trees and maximal distance minimizers*, arXiv:2511.18217 (2025), Question 1.6 (whether the set $G_\Sigma$ of energetic points determines an $r$-minimizer $\Sigma$ for fixed $M \subset \mathbb{R}^d$ and $r > 0$) and Question 2.8 (whether a Steiner tree $S$ of a compact totally disconnected $\mathcal{A} \subset \mathbb{R}^d$ with at least two Steiner trees $S, T$ can be a maximal distance minimizer).
- **Files audited:**
  - `lean/Conjectures/TeplitskayaMaximalDistanceMinimizers.lean` (921 lines, 46,534 bytes)
  - `results/teplitskaya-maximal-distance-minimizers/README.md` (54 lines, 7,585 bytes)
  - `results/teplitskaya-maximal-distance-minimizers/verify.py` (355 lines, 13,781 bytes)
  - `results/teplitskaya-maximal-distance-minimizers/paper.tex` (418 lines, 26,362 bytes) and `paper.pdf` (110,817 bytes)
- **Overall verdict:** **PASS** (all 5 gates passed independently; 0 blocking issues).

---

## Gate 1 — Mathematical Faithfulness & Honesty of Scope: PASS

- **Problem statement faithfulness:** `paper.tex`, `README.md`, and `TeplitskayaMaximalDistanceMinimizers.lean` faithfully formulate Teplitskaya's Questions 1.6 and 2.8 and accurately cite Basok–Cherkashin–Teplitskaya (arXiv:2212.01903, v2 Corollary 2.16 / v1 Corollary 2.13) regarding the $n$-point restriction for $n$ terminals. Theorem 1 constructs the explicit eight-point set $M_8(r) = \{p_i - r u_i, p_i - r v_i\}$ for the unit square in $\mathbb{R}^2 \times \{0\} \subset \mathbb{R}^d$ ($d \ge 2$) and proves that for $0 < r < (2 - \sqrt{3})/24$ the $r$-minimizers are exactly the two full Steiner trees $\mathcal{S}_1, \mathcal{S}_2$, both with energetic set $\{p_1, p_2, p_3, p_4\}$ under both $G^{\mathrm{ball}}_\Sigma$ and $G^{\mathrm{loc}}_\Sigma$. Theorem 2 establishes sharpness ($|G| \le 3$ forces uniqueness; $|M| \ge 8$ whenever $\mathcal{S}_1, \mathcal{S}_2$ are both $r$-minimizers for finite $M$). Theorem 3 proves that for every finite $\mathcal{A} \subset \mathbb{R}^d$ ($n \ge 2$) and small $r > 0$, the $r$-minimizers for every compact $M$ between $M_{\mathrm{fin}}(\mathcal{A}, r)$ and $\bigcup_i \partial B_r(p_i)$ are exactly $\mathcal{S}(\mathcal{A})$. Theorem 4 gives an infinite compact totally disconnected planar example $\mathcal{A}_\infty = \{p_1, \dots, p_4\} \cup K$ realized by a nine-point set $M_{\mathrm{fin}}(\mathcal{A}_5, r)$.
- **Verbatim Scope table check:** All **73 / 73** public Lean theorems listed in `README.md`'s Scope table match verbatim in `TeplitskayaMaximalDistanceMinimizers.lean` (0 missing, 0 extra, 0 duplicates), and the definitions referenced in the Scope prose (`Frame`, `stdFrame`, `energeticBall`, `energeticLoc`) match verbatim as well (32 public definitions/structures total, 0 private declarations).
- **No hardcoded row numbers:** Verified 0 occurrences of hardcoded row numbers or `ARXM` IDs in `results/teplitskaya-maximal-distance-minimizers/README.md`.
- **Honest scope:** Both `README.md` (Status and Scope sections) and `paper.tex` (Section 7, `paper.tex:383-396`) accurately separate Lean-proved ingredients from paper-only / Python-checked arguments:
  - **Formalized in Lean:** Lemma 1 and contact inequalities (`inner_le_dist`, `sq_dist_foot`, `dist_foot`, `ball_support`, `ball_support_dir`, `contact`, `inner_nonpos_of_ball`, `eq_of_ball_inner_zero`); two-hub and tripod calibrations (`five_path_calibration`, `tripod_calibration`, `calibrated_split`); Lemma 2 for Mathlib `μH[1]` in any metric space (`eq_of_subset_of_hausdorff_le`); frame coordinate geometry (`inner_pt` through `cornerDir_of`, `cornerDir_u1`–`cornerDir_v4`, `St1_sq`, `St2_sq`, `corners_sub_St1`, `corners_sub_St2`); tree distinctness and polygonal lengths (`sB_mem_St2`, `sB_not_mem_St1`, `St1_ne_St2`, `St_polygon_lengths`); admissibility and exact energetic sets under both definitions (`foot_covered`, `M8_covered`, `energeticBall_eq`, `energeticLoc_eq`, `equal_energetic_sets`); Cases 1–4 calibration and margin bounds (`u14_norm` through `hub_bound`); Theorem 2(2) local/counting steps (`separating_direction` through `eight_le_card`); Theorem 3 rigidity and bent-terminal norm bound (`rigidity`, `bent_norm_le_one`); Theorem 4 tail calibration for pairing $14|23$ and margins (`tail_facts`, `tail_calibration`, `tail_margins`).
  - **Proved in `paper.tex` only (not formalized in Lean):** existence and finiteness of Steiner trees and shortest-tree reduction of a competitor continuum; Lemma 3 (four-point splitting of finite trees) and the full case assembly into Theorem 1; equivalence of `energeticLoc` with the local-removal definition for finite $M$ and compact $\Sigma$; Theorem 2(1) via Paolini–Stepanov and Gordeev–Teplitskaya regularity; global perturbation step of Theorem 2(2); Blaschke/Gołąb compactness, Eilenberg surgery, and boundary-bumping steps of Theorem 3; diagonal-reflection case and Steiner-set containment of Theorem 4.

---

## Gate 2 — Independent Tincan Lean 4 & Axiom Verification: PASS

- **Lean file integrity:** `lean/Conjectures/TeplitskayaMaximalDistanceMinimizers.lean` (921 lines, 46,534 bytes, SHA-256 `93FE41F7B86EDC5FF91FEF5424B78245BF983DC2AD7061F0381028E9A8A54E79`, last modified `2026-12-01 09:42:17`).
- **Independent build on Tincan (`johnnys`):**
  - `python tools/tincan_run.py --node johnnys lean Conjectures.TeplitskayaMaximalDistanceMinimizers` — Tincan Job ID `9855627277780bd06c07566a` (`ok=True`, `rc=0`, `263.56s`, `leanprover/lean4:v4.33.1`, `Build completed successfully (3180 jobs)`, 0 errors/warnings/info).
- **Independent `#print axioms` audit on ALL public theorems (`johnnys`):**
  - `python tools/tincan_run.py --node johnnys --wait 180 axioms Conjectures.TeplitskayaMaximalDistanceMinimizers ...` (ephemeral staged `_AxiomCheck.lean`; zero files added to `lean/`) — Tincan Job ID `bc3b2ed00c23c0fe2bcf82af` (`ok=True`, `rc=0`, `244.05s`).
  - Public theorems audited: **73 / 73** (100% coverage; 0 missing, 0 extra).
  - Allowed axioms only: union across all 73 public theorems is strictly `[propext, Classical.choice, Quot.sound]`.
  - Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

---

## Gate 3 — Independent Local Gates & Style Lint: PASS

- Ran `python tools/verify_result.py --lean Conjectures.TeplitskayaMaximalDistanceMinimizers --dir results/teplitskaya-maximal-distance-minimizers --skip-lean`:
  - `[PASS] Forbidden tokens: 0 hits in TeplitskayaMaximalDistanceMinimizers.lean`
  - `[PASS] Markdown & LaTeX style lint clean in teplitskaya-maximal-distance-minimizers`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (110,817 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`
- **File & LaTeX hygiene checks:**
  - `TeplitskayaMaximalDistanceMinimizers.lean`: 0 forbidden tokens even inside comments (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `ofReduceBool`, `trustCompiler`, `TODO`, `FIXME`, `HACK`); all 73 public theorem names are ASCII and non-dotted.
  - `paper.tex`: `\author{Salem Levinstein}`, 0 `\thanks`, 0 disallowed operator macros, 9/9 citations (`ambrosiotilli2004`, `basok2022inverse`, `cherkashin2022overview`, `federer1969`, `gilbertpollak1968`, `gordeev2022regularity`, `hwang1992`, `paolini2004`, `teplitskaya2025`) matching 9/9 bibitems (0 missing, 0 uncited), and 7/7 labels matching 7/7 cross-references (0 undefined, 0 unreferenced).
  - `README.md`: 0 disallowed operator macros, 0 hardcoded row numbers.
  - `verify.py` (355 lines, SHA-256 `6C5BA9B9B53F1EE02E40B720F869EC1FD948E4B6A365B0CDFEB161A34F8594CD`): stdlib-only (`math`, `random`, `sys`, `fractions`) and passes cleanly under `python -O -W error`.

---

## Gate 4 — Independent `paper.tex` & `verify.py` Mathematical Check: PASS

- **Theorem 1 (`paper.tex:90-97, 180-252`):** All calibration identities, sign conventions, symmetries of Case 4 ($C_2 \times C_2$ generated by reflections in $x_1 = \frac{1}{2}$ and $x_2 = \frac{1}{2}$), disjoint-interior path decompositions in Cases 1–4b, and the exact threshold $r < (2 - \sqrt{3})/24$ (making $2 + \frac{\sqrt{3}}{2} - 12r > 1 + \sqrt{3} = L_0$) were checked line by line and agree with Lean and `verify.py`.
- **Theorem 2 (`paper.tex:99-106, 253-286`):** Part (1) cleanly verifies $G^{\mathrm{loc}}_\Sigma \subseteq G^{\mathrm{ball}}_\Sigma$ for positive-length $r$-minimizers and classifies all cases with $|G| \le 3$ (including the collinear $G^{\mathrm{loc}}_{\Sigma_1} \subsetneq G$ subcase). Part (2) disjointness of $K_1, \dots, K_4$ and the local shortening perturbation match Lean (`separating_direction`, `shortening`, `perturbed_cover`, `contactSet_disjoint`, `u_ne_v`, `eight_le_card`) and `verify.py`.
- **Theorem 3 (`paper.tex:108-116, 287-352`):** Checked in arbitrary dimension $d \ge 2$: every vertex of a Steiner tree has degree $\le 3$ and any degree-3 vertex (Steiner point or terminal) has coplanar $120^\circ$ outgoing unit vectors summing to $0$ (since $0 \le |\sum_{a=1}^m u_a|^2 \le m(3 - m)/2$). The Eilenberg-inequality surgery constants ($N = \lfloor 6L/\ell \rfloor + 1$, at most $2N - 2$ slice segments of length $\le 2\varepsilon_k$ plus one bridge segment of length $\le t_2 - t_1 + 2\varepsilon_k$, net saving $\ge \ell/6 - (4N - 2)\varepsilon_k > 0$), hub-median calibration cancellation across leaves/straight/bent/degree-3 vertices, and forest-leaf rigidity step (`rigidity`, `bent_norm_le_one`) are completely sound.
- **Theorem 4 (`paper.tex:122-128, 353-382`):** Tail calibration for $14|23$ (`tail_facts`, `tail_calibration`, `tail_margins`), reflection reduction for $12|34$, boundary-bumping proof that every Steiner set of a compact totally disconnected $\mathcal{A}$ contains $\mathcal{A}$, and the nine-point set $M_{\mathrm{fin}}(\mathcal{A}_5, r)$ are all mutually consistent with Lean and `verify.py` (all 15 full topologies of $\mathcal{A}_5$ verified).

---

## Gate 5 — Sign-Off: PASS

All five gates passed independently with zero blocking defects. `AUDIT.md` recorded cleanly without modifying `lean/Conjectures.lean`, root `README.md`, `TeplitskayaMaximalDistanceMinimizers.lean`, `verify.py`, `results/teplitskaya-maximal-distance-minimizers/README.md`, or `paper.tex`.
