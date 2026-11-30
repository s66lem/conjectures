# Second Gonality of Crown Graphs (Cenek et al., `AJC` 96(3), 2026)

## Status

- **Conjecture:** L. Cenek, L. Ferguson, E. Gebre, C. Marcussen, J. Meintjes, R. Morrison, L. Ostermeyer, S. Ramakrishna, *Bounds on higher graph gonality*, *Australas. J. Combin.* 96(3) (2026), 395–411, p. 403 (`arXiv:2206.06907`). They conjecture that the second gonality of every crown graph $\mathrm{Cr}_{2n}$ equals their upper bound $|V| - \alpha_2 = 2n - 2$. The paper proves it for $\mathrm{Cr}_{10}$.
- **Outcome:** **Resolved.**
  - $\mathrm{gon}_2(\mathrm{Cr}_{2n}) = 2n - 2$ for every $n \ge 4$.
  - The case $n = 3$ is an exception: $\mathrm{Cr}_6 = C_6$ and $\mathrm{gon}_2(\mathrm{Cr}_6) = 3 < 4$.
  - $\alpha_2(\mathrm{Cr}_{2n}) = 2$ for $n \ge 3$.
- **Lean 4 formalization:** [`lean/Conjectures/CenekCrownSecondGonality.lean`](../../lean/Conjectures/CenekCrownSecondGonality.lean). It defines Baker–Norine chip-firing, rank, $\mathrm{gon}_2$ and $\alpha_2$ from scratch, and proves:
  - `gon2_crown_eq` ($n \ge 4$);
  - `gon2_crown_eq_bound`;
  - `alpha2_crown_eq_two`;
  - `gon2_crown_three`.

  It uses standard axioms only and no `native_decide`. The case $n = 4$ is one `decide +kernel` computation.
- **Preprint:** [`paper.pdf`](paper.pdf), compiled from [`paper.tex`](paper.tex).

## Summary of Proof

- **Upper bound:** $(n-1)u_1 + (n-1)w_1$ has rank $\ge 2$. Explicit firing families ($A$, $B$/$C$/$F_k$, and their mirrors) produce equivalent divisors that dominate every two-chip debt.
- **Certificate:** if $D - E \sim F \ge 0$, then the argmax set $M$ of the firing vector satisfies $\mathrm{outdeg}_M \le D - E$ on $M$.
- **Lower bound for $n \ge 5$:**
  - A $\sum D^2$-minimal equivalent divisor has every value $\le n - 2$ and no edge with both ends $\ge n - 2$.
  - With $2n - 3$ chips, two zeros $x, y$ lie on one side.
  - The cut count $a(n-1-b) + b(n-1-a) + 2m \le 2n - 3$ forces a legal set for $D - x - y$ to be an edge with both ends $\ge n - 2$. Normalization excludes this.
- **$n = 4$:** after normalization and sorting the columns by an automorphism, 34 cases remain. They lie in 17 automorphism orbits. Each is certified by the debt $u_1 + u_3$ or $u_1 + w_3$.

## Files

- [`PROOF.md`](PROOF.md): the complete proof.
- [`verify.py`](verify.py): standalone checks, run as `python -O -W error verify.py`. It checks:
  - $\mathrm{gon}_2$ exhaustively for $\mathrm{Cr}_6$, $\mathrm{Cr}_8$, $\mathrm{Cr}_{10}$;
  - the upper-bound cover for $n \le 10$;
  - the cut formula and the boundary lemma;
  - the lower-bound pipeline on all degree-7 divisors of $\mathrm{Cr}_{10}$;
  - the Lean tables for $n = 3, 4$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): the preprint.
