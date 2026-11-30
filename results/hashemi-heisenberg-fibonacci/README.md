# t-Fibonacci Periods in the Heisenberg Group of Order $p^3$: Hashemi–Pirzadeh, Mehraban–Deveci–Hincal and Mehraban–Gulliver–Hincal

**Problems:**
* **[HP]** Conjecture at the end of §3 of M. Hashemi, M. Pirzadeh, *The t-Fibonacci sequences in some finite groups with center Z(G) = G′*, J. Combin. Math. Combin. Comput. **120** (2024) 91–100, [doi:10.61091/jcmcc120-008](https://doi.org/10.61091/jcmcc120-008).
* **[MDH]** Open question at the end of §3 of E. Mehraban, Ö. Deveci, E. Hincal, *The t-Fibonacci sequences in the 2-generator p-groups of nilpotency class 2*, Notes Number Theory Discrete Math. **29**(4) (2023) 827–841, [doi:10.7546/nntdm.2023.29.4.827-841](https://doi.org/10.7546/nntdm.2023.29.4.827-841).
* **[MGH]** Open question in §3 of E. Mehraban, T. A. Gulliver, E. Hincal, *Codes based on the k-Fibonacci sequence of the Heisenberg group*, Appl. Math. E-Notes **25** (2025) 348–359.

**Status:** [HP] **disproved** (infinite family; smallest case $t = 4$, $p = 3$). [MDH] **proved** for every odd prime $p$. [MGH] **disproved** ($L_3(H(3,3,3)) = 13 \ne 39 = K_3(9)$). All three follow from one theorem, formalized in Lean 4 with standard axioms only.

## Problem

Let $p$ be a prime and let $G_p = \langle x, y \mid x^p = y^p = 1,\ [x,y]^x = [x,y]^y = [x,y]\rangle$, the Heisenberg group of order $p^3$. A t-Fibonacci sequence with seed $(x_1,\dots,x_j)$, $j \le t$, is given by $x_n = x_1 \cdots x_{n-1}$ for $j < n \le t$ and $x_n = x_{n-t} \cdots x_{n-1}$ for $n > t$. $\mathrm{LEN}_t$ is its period. $K(t,m)$ is the period of the t-step Fibonacci numbers $F_n(t)$ modulo $m$, where $F_0 = \dots = F_{t-2} = 0$ and $F_{t-1} = 1$.

> **[HP] Conjecture.** For every $t \ge 3$ and prime $p > 2$, $\mathrm{LEN}_t(G_p) = K(t,p)$ (seed $(x, y)$).

> **[MDH] Question.** For $G_2$ with $\alpha=\beta=\gamma=1$ and seed $(c, a, b)$: if $p \mid t-1$ then $L_t = pK_t(p)$, and otherwise $L_t = K_t(p)$.

> **[MGH] Question.** Prove or disprove that $L_k(H(p,p,p)) = K_k(p^2)$ for $p$ prime and seed $(a, b, c)$.

Here $c = [a,b]$. The groups $G_2$ ($\alpha=\beta=\gamma=1$) and $H(p,p,p)$ are $G_p$.

## Result

**Theorem.** Let $p$ be an odd prime and $t \ge 2$ ($t \ge 3$ for the three-element seeds). For each of the seeds $(x,y)$, $(c,a,b)$ and $(a,b,c)$,

$$\mathrm{LEN}_t(G_p) = \begin{cases} p\,K(t,p) & \text{if } p \mid t-1,\\ K(t,p) & \text{otherwise.}\end{cases}$$

More generally, every t-Fibonacci sequence in $G_p$ has period dividing $pK$. If the seed generates $G_p$ and its abelianization has exact period $K$, the period is $pK$ iff $p \mid t-1$ and $I = \sum_{k<t}(k+1)\bar v_k \ne 0$, where $\bar v_k \in \mathbb{F}_p^2$ is the image of the $k$-th window entry.

Consequences:
1. The [HP] conjecture fails for every pair with $p \mid t-1$. For $t = 4$, $p = 3$: $K(4,3) = 26$ and $\mathrm{LEN}_4(G_3) = 78$. [HP, Table 2] lists 26.
2. The [MDH] answer is yes for all odd primes $p$ and $t \ge 3$.
3. The [MGH] answer is no: $L_3(H(3,3,3)) = K(3,3) = 13$, while $K_3(9) = 39$.

Proof outline ([PROOF.md](PROOF.md)). In coordinates $x^a y^b z^c$ the abelian part satisfies the linear recurrence with characteristic polynomial $f = X^t - \sum_{k<t}X^k$, and the central coordinate satisfies the same recurrence plus a bilinear term in the abelian window. Every root of $f$ satisfies $\alpha^t(2-\alpha) = 1$, so if $\alpha$, $\beta$ and $\alpha\beta$ are roots then $2(1-\alpha)(1-\beta) = 0$. If $p \nmid t-1$, no product of two roots is a root, so the bilinear forcing is non-resonant and the central part has period $K$. If $p \mid t-1$, then $f = (X-1)f_1$ is separable and $p \nmid K$. The forcing has a resonant part $-\sigma^t(b_1 a - a_1 b)$, and the central part is $K$-periodic iff $b_1 a = a_1 b$. The drift is always killed after $p$ periods.

## Lean 4

[`HashemiHeisenbergFibonacci.lean`](../../lean/Conjectures/HashemiHeisenbergFibonacci.lean), namespace `HashemiHeisenbergFibonacci`.

`Heis p` has coordinates $(a,b,c)$ with $(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ba')$. `paperSeq t s` is the paper's sequence, 0-indexed: below the seed length it is the seed, up to $t$ prefix products, then products of the previous $t$ terms. `LEN t s` is the minimal period of the window map `step t`. `wallNat t n` is $F_n(t)$ and `K t m` is the period of $F_n(t) \bmod m$.

| Theorem | Statement |
|---|---|
| `Heis.equivUT`, `Heis.mem_UT_iff` | `Heis p ≃*` the group of upper unitriangular $3\times 3$ matrices over `ZMod p` |
| `HeisSym.equivSym` | `Heis p ≃*` symmetric (BCH) coordinates, $p \ne 2$ |
| `Heis.card`, `Heis.normal_form`, `Heis.hz_eq`, `Heis.commutatorElement_hx_hy`, `Heis.hx_pow_p` | $\lvert G_p\rvert = p^3$, normal form, $z = [y,x]$, $[x,y] = z^{-1}$, $x^p = y^p = 1$ |
| `LEN_spec`, `K_spec` | `LEN`, `K` are least periods of the sequences |
| `root_identity`, `root_mul_root` | $\alpha^t(2-\alpha) = 1$; roots $\alpha, \beta, \alpha\beta$ force $\alpha = 1 \lor \beta = 1$ ($2 \ne 0$) |
| `fpoly_isRoot_one_iff_dvd` | $f(1) = 0 \iff p \mid t-1$ in characteristic $p$ |
| `fpoly_separable_ZMod`, `not_dvd_K` | $p \mid t-1 \Rightarrow f$ separable over `ZMod p` and $p \nmid K(t,p)$ |
| `central_per_NR`, `central_per_pK`, `central_per_R` | central coordinate: period $K$ (non-resonant); always $pK$; resonant criterion $b_1 a = a_1 b$ |
| `main_window` | window form for every t-Fibonacci sequence in `Heis p`, every odd $p$, $t \ge 2$ |
| `minimalPeriod_eq_pK`, `minimalPeriod_eq_K`, `minimalPeriod_eq_of_invariant` | the period is $pK$ or $K$; invariant form with $I = (I_a, I_b)$ |
| `LEN_HP`, `LEN_MDH`, `LEN_MGH` | the displayed formula for the three published seeds |
| `HP_conjecture_false`, `HP_conjecture_iff`, `HP_counterexample_family` | [HP] conjecture false; holds iff $p \nmid t-1$ |
| `MDH_question_true` | [MDH] question true |
| `MGH_question_false` | [MGH] question false |
| `K_four_three`, `LEN_four_three`, `K_three_three`, `K_three_nine`, `LEN_MGH_three` | $K(4,3) = 26$, $\mathrm{LEN}_4(G_3) = 78$, $K(3,3) = 13$, $K_3(9) = 39$, $L_3(H(3,3,3)) = 13$ (`decide`) |

## Verification

* [`verify.py`](verify.py) (`python -O -W error verify.py`, stdlib, about 4 s). It checks a coordinate implementation against a matrix implementation and recomputes $\mathrm{LEN}_4(G_3) = 78$. It confirms the theorem for 30 pairs $(t,p)$, 6 of them resonant, for all three seeds. It covers the [HP] counterexamples at $(t,p) = (4,3), (6,5), (7,3), (8,7), (10,3)$ and the [MGH] counterexample. It also checks the invariant criterion, the polynomial identities, and the window criterion on 175 random windows.
* Lean: `lake env lean` on Tincan with 0 errors, 0 warnings and 0 info messages. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

## Files

* [`PROOF.md`](PROOF.md): full proof.
* [`verify.py`](verify.py): independent finite checks.
* [`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf): write-up.
