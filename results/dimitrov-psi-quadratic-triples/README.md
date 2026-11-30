# Complete Classification of Dedekind $\psi$-Quadratic Triples (Dimitrov, `NNTDM` 32(1), 2026, Question 1)

## Status

- **Question:** Question 1 of Stoyan Dimitrov, *On $\psi$-quadratic $k$-tuples and their generalizations*, *Notes on Number Theory and Discrete Mathematics* **32**(1) (2026), 162–172, DOI `10.7546/nntdm.2026.32.1.162-172`: are there any $\psi$-quadratic triples $(a, b, c)$ of positive integers ($a \le b$, $\psi(a)^2 = \psi(b)^2 = a^2 + b^2 + c^2$) other than $(2^k, 2^k, 2^{k-1})$ for $k \ge 1$?
- **Outcome:** **Resolved (No — complete classification proved).** Every positive integer solution to $\psi(a)^2 = \psi(b)^2 = a^2 + b^2 + c^2$ (even without assuming $a \le b$) has the form $(a, b, c) = (2^k, 2^k, 2^{k-1})$ for some $k \ge 1$.
- **Lean 4 formalization:** [`lean/Conjectures/DimitrovPsiQuadraticTriples.lean`](../../lean/Conjectures/DimitrovPsiQuadraticTriples.lean) (complete, standard axioms only).
- **Preprint:** [`paper.pdf`](paper.pdf) (compiled from [`paper.tex`](paper.tex)).

## Summary of Proof

Let $V = \psi(a) = \psi(b) = 2^e u$ with $u$ odd.
1. **2-adic descent:** Modulo $4$, $4 \mid a^2 + b^2 + c^2 \implies 2 \mid a, b, c$. Repeating $e$ times gives $2^e \mid a, b, c$ and $(a/2^e)^2 + (b/2^e)^2 + (c/2^e)^2 = u^2 \equiv 1 \pmod{8}$, so at most one of $a/2^e, b/2^e$ is odd; hence $2^{e+1} \mid a$ or $2^{e+1} \mid b$.
2. **2-adic rigidity of $\psi$:** By symmetry assume $2^{e+1} \mid a$, and write $a = 2^k m$ ($m$ odd, $k \ge e + 1$). Then $2^e u = \psi(a) = 3 \cdot 2^{k-1} \psi(m)$, so $u = 3 \cdot 2^{k-1-e} \psi(m)$. Because $u$ is odd and $2 \mid \psi(m)$ for every odd $m > 1$, this forces $k = e + 1$, $m = 1$, $a = 2^{e+1}$, and $u = 3$.
3. **Final equation:** Setting $b = 2^e B$, $c = 2^e C$ yields $4 + B^2 + C^2 = 9$, i.e., $B^2 + C^2 = 5$, so $(B, C) \in \{(2, 1), (1, 2)\}$. Since $\psi(2^e) < 3 \cdot 2^e = V$, $(B, C) = (1, 2)$ is impossible, forcing $(a, b, c) = (2^{e+1}, 2^{e+1}, 2^e)$.

## Files

- [`PROOF.md`](PROOF.md): Complete elementary proof of the classification.
- [`verify.py`](verify.py): Standalone verification script checking all residue lemmas, the 2-adic rigidity lemma for $n \le 300{,}000$, the infinite family for $k \le 200$, and an exhaustive search over all $a \le b \le 300{,}000$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): Self-contained preprint.
