# Hamiltonicity of directed Toeplitz graphs $T_n\langle 1,3,7;t\rangle$ (Malik–Qureshi, Conjecture 5.1)

## Status

- **Conjecture:** Conjecture 5.1 of S. Malik and A. M. Qureshi, *Hamiltonicity in directed Toeplitz graphs with $s_1 = 1$ and $s_2 = 3$*, *Discrete Math. Lett.* **16** (2025) 35–42, DOI [10.47443/dml.2025.109](https://doi.org/10.47443/dml.2025.109) ([PDF](https://www.dmlett.com/archive/v16/DML25_v16_pp35-42.pdf)). For even $t \ge 16$: (i) $T_n\langle 1,3,7;t\rangle$ is Hamiltonian for all $n \equiv 1, 2 \pmod 4$; (ii) if $t \equiv 2 \pmod 4$, it is Hamiltonian for all $n \equiv 3 \pmod 4$.
- **Outcome:** **Proved.** For every even $t \ge 16$ and every $n \ge t+1$, $T_n\langle 1,3,7;t\rangle$ is Hamiltonian unless $t \equiv 0 \pmod 4$ and $n = t+2$. With the paper's Theorem 5.1 (that exception is non-Hamiltonian), this is the full characterization the paper anticipates: Hamiltonian if and only if $n \ne t+2$ when $t \equiv 0 \pmod 4$.
- **Nuance in part (i):** for $t \equiv 0 \pmod 4$ the value $n = t+2$ is $\equiv 2 \pmod 4$, so part (i) read literally contradicts the paper's own Theorem 5.1 at that single point. The paper's earlier formulation ("all $n$ different from $t+2$") and its closing "if and only if" statement exclude it. `conjecture_5_1_part_i` proves part (i) with that point excluded; part (ii) needs no exclusion.
- **Lean 4 formalization:** [`lean/Conjectures/MalikQureshiToeplitzHamiltonian.lean`](../../lean/Conjectures/MalikQureshiToeplitzHamiltonian.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`). The 210 certificates are checked by the kernel through a Boolean checker proved sound (about 0.5–1 s each).
- **Python verification:** [`verify.py`](verify.py), standard library only, certificates embedded. It calibrates against the paper (Theorem 5.1 at $t = 16$, $T_n\langle 1,3,7;4\rangle$, Theorem 3.1), checks all certificates and lift hypotheses, checks the coverage argument, and builds and checks 1021 explicit Hamiltonian cycles.
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Lean theorems

| Theorem | Statement |
|---|---|
| `toeplitz_hamiltonian_of_even` | Even $t \ge 16$, $n \ge t+1$, not ($4 \mid t$ and $n = t+2$) $\Rightarrow$ `IsHamiltonian n t`. |
| `conjecture_5_1_part_i` | Conjecture 5.1(i) for $n \equiv 1, 2 \pmod 4$, with the point $n = t+2$, $4 \mid t$ excluded. |
| `conjecture_5_1_part_ii` | Conjecture 5.1(ii): $t \equiv 2 \pmod 4$, $n \equiv 3 \pmod 4$. |
| `isHamiltonian_of_hcf` | A successor function tracing one cycle with Toeplitz arcs gives `IsHamiltonian`. |
| `subdiv_hcf` | Subdivision principle (Lemma 1 of `PROOF.md`). |
| `lift_hcf`, `lift_arcs` | Subdivision lift at one cut (Lemma S). |
| `Inv.stepM`, `Inv.stepD`, `iterM`, `iterD`, `Cert.cone` | M- and D-lifts preserve the certificate invariant; each certificate covers its cone. |
| `lemmaA` | The paper's Remark 2.1 extension $n \mapsto n + t - 1$. |
| `hasHC_d1`, `hasHC_mid`, `hasHC_large` | The cases $d = 1$, $6 \le d \le t+4$ and $d \ge 6$. |
| `coverage`, `coverG`, `cover4`, `cover5`, `cover6` | Window check plus reduction for each family. |
| `certs4_ok`, `certs5_ok`, `certs6_ok`, `certsG_ok` | Kernel check of all 210 certificates. |

### Definitions

- `ToeplitzArc n t u v`: $v = u+1$, $u+3$ or $u+7$, or $u = v + t$, on `Fin n` (the paper's vertex $i$ is `i - 1`).
- `IsHamiltonian n t`: there is `cyc : Fin n ≃ Fin n` with `ToeplitzArc n t (cyc i) (cyc (finRotate n i))` for all `i`.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` (under 1 s).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
