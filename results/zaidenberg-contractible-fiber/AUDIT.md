# Audit: Zaidenberg Question 2.2 (`ARXM-30040`)

- **Target:** `Conjectures.ZaidenbergContractibleFiber` ([`lean/Conjectures/ZaidenbergContractibleFiber.lean`](../../lean/Conjectures/ZaidenbergContractibleFiber.lean)), [`results/zaidenberg-contractible-fiber/`](.) (`README.md`, `verify.py`, `paper.tex`, `paper.pdf`).
- **Date:** 2026-12-01.
- **Verdict:** **PASS** (all 5 gates passed).

## Gate 1 — Mathematical Faithfulness

- **Problem statement:** Matches Zaidenberg's Question 2.2 in *Open problems on open algebraic varieties* (Montreal 1994, `arXiv:alg-geom/9506006v1`, Section 2.2, p. 17): whether a polynomial $p \in \mathbb{C}[x_1,\dots,x_n]$ with contractible zero fibre must be isotrivial.
- **Smoothness and irreducibility:** For $p(x,y,z,t) = x^2 y + z^2 + t^3 + x(1+t)$, the gradient $(2xy+1+t, x^2, 2z, 3t^2+x)$ is nowhere vanishing (`paper.tex` lines 94–110; Lean `grad_ne_zero` lines 98–108, `fiber_chart` lines 133–138, unit-ideal certificate `gradIdeal_eq_top` lines 161–186; `verify.py` lines 76–93, 176–190). Irreducibility of every fibre $X_c$ follows by Gauss's lemma since $p - c = x^2 y + f(x,z,t)$ is primitive of degree $1$ in $y$ over $\mathbb{C}[x,z,t]$ (`paper.tex` lines 111–119).
- **Decomposition and contractibility of $X_0$:** $U_c \cong \mathbb{C}^* \times \mathbb{C}^2$ (`uHomeo`, lines 195–238) and $D_c \cong \mathbb{C} \times C_c$ (`dHomeo`, lines 241–276). The cusp parametrization $u \mapsto (u^3, -u^2)$ (`cusp_mem`, `cusp_injective`, `cusp_surjective`, `cusp_inv`, lines 281–321) and link sphere computation $|u|^6 + |u|^4 = \varepsilon^2$ (`link_radius`, `link_eq_sphere`, lines 325–375) support Lemma 3.1 (`paper.tex` lines 145–166): transversality of $\partial B$ to $C_0 \setminus \{0\}$ inside $Y$ together with $T_q B + T_q(D \setminus L) = T_q X$ gives $T_q(\partial B) + T_q(D \setminus L) = T_q X$, so $\partial : H_4(X, X') \to H_3(X', U)$ is an isomorphism. The triple sequence for $(X, X', U)$, the pair sequence for $(X, U)$ via the transverse disc $\Delta$, transversality for $\pi_1(U) \twoheadrightarrow \pi_1(X) = 1$, Milnor's theorem, Hurewicz, and Whitehead (`paper.tex` lines 168–196) rigorously establish contractibility of $X_0$.
- **Nonzero fibres and period invariant:** For $c \ne 0$, $\bar{C}_c$ is a smooth plane cubic with one point at infinity, giving $H_3(X_c; \mathbb{Z}) \cong H_1(C_c; \mathbb{Z}) \cong \mathbb{Z}^2$ (`paper.tex` lines 200–212) and Weierstrass model $Y^2 = X^3 + c$ with $\Delta = -432 c^2$ and $j = 0$ (`W_equation_iff`, `W_disc`, `W_isElliptic`, `W_nonsingular`, `W_c4`, `W_j`, lines 398–425). The Gelfand–Leray form satisfies $\Omega_c = x^{-2}\,dx \wedge dz \wedge dt = d(-z x^{-2}\,dx \wedge dt)$ on $U_c$ (all orientation and permutation signs verified), and $\mathcal{O}(X_c)^* = \mathbb{C}^*$ (`paper.tex` lines 229–248) yields projective invariance of $I_c$ up to $\mathrm{GL}_2(\mathbb{Z})$. The lift $Z(x) = z_0(1 - x(1+t)/z_0^2)^{1/2}$ (`exists_lift`, `lift_deriv`, `fiber_residue`, `period_integrand`, lines 458–534) and Stokes on $T - B$ (`paper.tex` lines 255–288) yield $I_c(\sigma) = -2\pi i \int_\gamma (1+t)\,dt/(2z)$.
- **Period variation and non-isotriviality:** Under $\psi_s(Z,T) = (s^3 Z, s^2 T)$ (`scaleEquiv`, lines 428–445), $\psi_s^* \omega_{s^6} = s^{-1}\alpha + s\beta$ (`pullback_integrand`, lines 449–452). At infinity of $\bar{C}_1$, the unique odd branch $V$ of $v + u^3 = v^3$ (`chart_unique`, `chart_odd`, lines 539–566) yields $\alpha = -du/(1 - 3V^2)$ (`alpha_at_infinity`, lines 571–590) and even double-pole coefficient for $\beta$ with zero residue (`beta_coeff_even`, `circleIntegral_eq_zero_of_even`, lines 593–628). The residue theorem on $F\alpha$ (`paper.tex` lines 321–328) gives linear independence of $P_\alpha, P_\beta$, and `period_line_inj`, `countable_class`, `uncountably_many_classes` (lines 640–748) deduce uncountably many pairwise non-isomorphic nonzero fibres in every nonempty Zariski-open (cofinite) subset of $\mathbb{C}$.
- **Higher dimensions and scope:** For $n \ge 5$, `pn_fiber_chart` (lines 777–783) and `paper.tex` Section 7 (lines 349–357) honestly claim smooth fibres $X_c \times \mathbb{C}^{n-4}$ with contractible $X_0 \times \mathbb{C}^{n-4}$ and $H_3 \cong \mathbb{Z}^2$ for $c \ne 0$, explicitly leaving pairwise non-isomorphism open as a cancellation problem. The split between Lean-formalized steps and paper-only steps is consistent across `ZaidenbergContractibleFiber.lean` (lines 14–57), `README.md` (lines 31–48), and `paper.tex` (lines 359–379).

## Gate 2 — Lean 4 Compile, Axioms, and Hygiene (via Tincan)

- **Configuration:** `lean/lakefile.toml` lines 7–8 enforce `autoImplicit = false` and `relaxedAutoImplicit = false`; Mathlib pinned to `v4.33.1`.
- **Build:** `python tools/tincan_run.py --slot cpu --node ash --timeout 1200 --wait 180 lake build Conjectures.ZaidenbergContractibleFiber`
  - Tincan job `00f2673169c0bae67b29c65f` on `ash` (`cpu`, 18 threads, `leanprover/lean4:v4.33.1`, `cache_hit=True`, `elapsed_s=609.47`).
  - Result: `ok=True`, `rc=0`, `Build completed successfully (8706 jobs).`, 0 errors, 0 warnings, 0 info messages.
- **Axioms:** `python tools/tincan_run.py --slot cpu --node ash --timeout 600 --wait 180 axioms Conjectures.ZaidenbergContractibleFiber ...` across all 47 public declarations (44 theorems + `uHomeo`, `dHomeo`, `scaleEquiv`).
  - Tincan job `a737bdf4653ee83e6154a74a` on `ash` (`cpu`, 18 threads, `leanprover/lean4:v4.33.1`, `cache_hit=True`, `elapsed_s=523.31`).
  - Result: `ok=True`, `rc=0`; all 47/47 declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- **Forbidden tokens:** 0 hits across all 787 lines of `ZaidenbergContractibleFiber.lean`.

## Gate 3 — Verification Scripts

- `python -O -W error results/zaidenberg-contractible-fiber/verify.py`: stdlib-only (`collections`, `fractions`), exit code `0`, output `ALL CHECKS PASSED`.
- `python tools/verify_result.py --lean Conjectures.ZaidenbergContractibleFiber --dir results/zaidenberg-contractible-fiber --skip-lean`: exit code `0`, output:
  - `[PASS] Forbidden tokens: 0 hits in ZaidenbergContractibleFiber.lean`
  - `[PASS] Markdown & LaTeX style lint clean in zaidenberg-contractible-fiber`
  - `[PASS] verify.py (-O -W error): ALL CHECKS PASSED`
  - `[PASS] paper.pdf compiled with 0 TeX warnings (107,836 bytes)`
  - `=== ALL GOLD-STANDARD LOCAL GATES PASSED ===`

## Gate 4 — Preprint and `README.md` Quality

- `paper.tex`: `\author{Salem Levinstein}` (line 26), 0 `\thanks`, 0 internal/AI/draft references, compiles cleanly to `paper.pdf` (107,836 bytes) with 0 TeX warnings.
- `README.md`: clean Markdown style lint, 0 internal/AI/draft references, exact agreement with Lean declarations and `paper.tex`.
- Citations verified accurate: Russell/Zaidenberg (`arXiv:alg-geom/9506006`, Section 2.2, p. 17), Kaliman–Zaidenberg (*Transform. Groups* 4 (1999), 53–95, `arXiv:math/9801076`), Dubouloz–Moser-Jauslin–Poloni (`arXiv:1309.7363`), Bredon [VI.11], Hatcher [4.32, 4.5], Milnor (1959).
