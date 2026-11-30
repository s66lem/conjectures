# Proof of Bickel–Hong Conjecture 1.4 ($t \in (0, 1)$ and $t = 0$)

## Statement

Let $G_A$ be a finite simple graph on vertices $v_1, \dots, v_n$ ($n \ge 2$) with adjacency matrix $A$, and suppose $v_1$ and $v_n$ are connected at graph distance $\ell = d(v_1, v_n) \ge 1$. Following K. Bickel and Y. Hong (*Stable polynomials via undirected colored graphs*, *Electron. J. Linear Algebra* **42** (2026), 213–238, DOI `10.13001/ela.2026.9645`; `arXiv:2506.12624`), set $Y_t = \mathrm{diag}(1, \dots, 1, t)$, $zY = z_1 Y_t + z_2(I - Y_t)$, $f_A^t(z) = ((A - zY)^{-1})_{11}$, and $\Phi_A^t = \beta \circ f_A^t \circ \beta^{-1}$ where $\beta(z) = (1 + iz)/(1 - iz)$, with reduced denominator $p_A^t$.

**Theorem (Bickel–Hong Conjecture 1.4).** *For every $t \in (0, 1)$, $p_A^t$ has contact order $2\ell + 2$ at $(-1, -1)$. For $t = 0$, $p_A$ has contact order $2\ell$ at $(-1, 1)$.*

## Proof

Write $A = \begin{pmatrix} A_0 & c \\ c^T & 0 \end{pmatrix}$, where $A_0$ is the adjacency matrix of $G_A - v_n$ and $c \in \{0, 1\}^{n-1}$ is the neighbor indicator vector of $v_n$. Let $X(w) = I + w A_0$, $\delta(w) = \det X(w) \in \mathbb{Z}[w]$ (so $\delta(0) = 1$), and define the polynomial numerators via $\mathrm{adj}(X)$:
$$P_{11}(w) = (\mathrm{adj}\, X)_{11}, \qquad P_{1c}(w) = e_1^T (\mathrm{adj}\, X)\, c, \qquad P_{cc}(w) = c^T (\mathrm{adj}\, X)\, c,$$
so $\rho_{11} = P_{11}/\delta$, $\rho_{1c} = P_{1c}/\delta$, and $\rho_{cc} = P_{cc}/\delta$.

**Lemma 1 (Walk expansion and trailing degree).** *The polynomial $P_{1c}(w)$ is nonzero and vanishes at $w = 0$ to exact order $\ell - 1$.*

*Proof.* From $X(w)\,\mathrm{adj}(X(w)) = \delta(w) I$, multiplying on the right by $c$ yields the vector recurrence
$$u_0 = c, \qquad u_{k+1} + A_0 u_k = \delta_{k+1} c$$
for the coefficient vector $u_k$ of $w^k$ in $\mathrm{adj}(X) c$. By induction on $k$,
$$u_k = \sum_{r=0}^k (-1)^r \delta_{k-r}\, A_0^r c.$$
The entry $(A_0^r c)_1$ counts walks of length $r + 1$ from $v_1$ to $v_n$ that visit $v_n$ only at the final step. For $r < \ell - 1$, no walk of length $r + 1$ connects $v_1$ to $v_n$, so $(A_0^r c)_1 = 0$ and hence $[w^k] P_{1c} = (u_k)_1 = 0$ for all $k < \ell - 1$. At $k = \ell - 1$, every earlier term vanishes and $\delta_0 = 1$, leaving $[w^{\ell - 1}] P_{1c} = (-1)^{\ell - 1} (A_0^{\ell - 1} c)_1$. Any shortest $v_1$–$v_n$ walk is a simple path of length $\ell$ and therefore avoids $v_n$ until the final step, so $(A_0^{\ell - 1} c)_1 \ge 1$. Hence $\mathrm{ord}_0(P_{1c}) = \ell - 1$. $\square$

**Lemma 2 (Symmetric block inverse).** *If $M = \begin{pmatrix} P & c \\ c^T & \mu \end{pmatrix}$ with $P$ symmetric invertible and Schur complement $S = \mu - c^T P^{-1} c \ne 0$, then*
$$(M^{-1})_{11} = (P^{-1})_{11} + \frac{(e_1^T P^{-1} c)^2}{S}.$$

**Case 1: $t \in (0, 1)$ at $(-1, -1)$.** By Bickel–Hong Remark 3.1 (using $\beta^{-1}(-z) = -1/\beta^{-1}(z)$), the contact order at $(-1, -1)$ is computed from $g(w_1, w_2) = f_A^t(-1/w_1, -1/w_2)$. Setting $z_1 = -1/w_1$ and $z_2 = -1/w_2$ gives $P = A_0 + w_1^{-1} I = w_1^{-1} X(w_1)$ and $\mu = t/w_1 + (1 - t)/w_2$. By Lemma 2,
$$g(w_1, w_2) = w_1 \rho_{11} + \frac{w_1^2 \rho_{1c}^2}{\mu - w_1 \rho_{cc}} = \frac{w_1 \rho_{11} D + w_1^3 w_2 \rho_{1c}^2}{D}, \qquad D = (1 - t) w_1 + w_2(t - w_1^2 \rho_{cc}).$$
Clearing denominators by $\delta^2$ gives $g = q_1 / q_2$ with real polynomials $q_2 = a_1(w_1) + w_2 a_2(w_1)$ and $q_1 = b_1(w_1) + w_2 b_2(w_1)$ of $w_2$-degree at most $1$:
$$a_1 = (1 - t) w_1 \delta^2, \qquad a_2 = t \delta^2 - w_1^2 \delta P_{cc},$$
$$b_1 = (1 - t) w_1^2 \delta P_{11}, \qquad b_2 = w_1 P_{11}(t \delta - w_1^2 P_{cc}) + w_1^3 P_{1c}^2.$$
Direct expansion cancels the $P_{11}$ terms identically, yielding the Wronskian
$$W(w_1) = a_1 b_2 - a_2 b_1 = (1 - t)\, w_1^4 \delta^2 P_{1c}^2 = (1 - t)\, \delta^4 w_1^4 \rho_{1c}^2.$$
All hypotheses of Bickel–Hong Remark 3.1 hold:
- $a_1(0) = b_1(0) = 0$, so $r(0, 0) = 0$ (matching $p_A^t(-1, -1) = 0$);
- $a_2(0) = t \ne 0$ (since $t > 0$), so $r_2(0) \ne 0$ and $q_1, q_2$ share no factor $w_1$;
- $W \not\equiv 0$ (since $1 - t \ne 0$, $\delta \not\equiv 0$, $P_{1c} \not\equiv 0$), so $q_1, q_2$ share no factor depending on $w_2$; any common factor $m(w_1)$ satisfies $m(0) \ne 0$ and multiplies $W$ by $m(w_1)^2$, leaving $\mathrm{ord}_0(W)$ unchanged.

By Lemma 1 and $\delta(0) = 1$,
$$K = \mathrm{ord}_0(W) = 4 + 2\,\mathrm{ord}_0(\delta) + 2\,\mathrm{ord}_0(P_{1c}) = 4 + 0 + 2(\ell - 1) = 2\ell + 2.$$

**Case 2: $t = 0$ at $(-1, 1)$.** Setting $g(w_1, w_2) = f_A^0(-1/w_1, w_2)$ gives $\mu = -w_2$, $a_1 = w_1 \delta P_{cc}$, $a_2 = \delta^2$ ($a_2(0) = 1 \ne 0$), $b_1 = w_1^2(P_{11} P_{cc} - P_{1c}^2)$, $b_2 = w_1 \delta P_{11}$, and
$$W_0(w_1) = a_1 b_2 - a_2 b_1 = w_1^2 \delta^2 P_{1c}^2,$$
whence $K = \mathrm{ord}_0(W_0) = 2 + 2(\ell - 1) = 2\ell$. $\square$

## Verification Scope

- **Lean 4 (`lean/Conjectures/BickelHongContactOrder.lean`):** Machine-checks Lemma 2 (`block_inverse_topLeft`), `delta_coeff_zero`, the exact Wronskian polynomial identities (`wronskianPos_eq`, `wronskianZero_eq`), the constant-term hypotheses (`remark_hypotheses_pos`, `remark_hypotheses_zero`), Lemma 1 (`P1c_natTrailingDegree`), and the main algebraic contact-order theorems (`contact_order_pos`: $2\ell + 2$; `contact_order_zero`: $2\ell$) over arbitrary finite simple graphs, citing Remark 3.1 of Bickel–Hong for the analytic bridge to bidisk contact order.
- **Python (`verify.py`):** Independently checks Remark 3.1 across $1{,}106$ connected graphs $\times 4$ values of $t$, checks the closed-form Wronskian series, and directly applies the bidisk contact-order definition to the paper's printed Figure 1 polynomials.
