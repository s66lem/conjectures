# Proof: Hamiltonicity of $T_n\langle 1,3,7;t\rangle$ for even $t \ge 16$

## Statement

$T_n\langle 1,3,7;t\rangle$ is the digraph on $\{1,\dots,n\}$, $n > \max(7,t)$, with arcs $v \to v+1$, $v \to v+3$, $v \to v+7$ and $v \to v-t$ (Malik–Qureshi, *Discrete Math. Lett.* **16** (2025) 35–42).

**Theorem.** Let $t \ge 16$ be even and $n \ge t+1$. Then $T_n\langle 1,3,7;t\rangle$ is Hamiltonian, except when $t \equiv 0 \pmod 4$ and $n = t+2$.

The exception is non-Hamiltonian by the paper's Theorem 5.1, so the theorem is the full characterization stated at the end of Section 5 of the paper. It implies both parts of Conjecture 5.1 (part (i) with the point $n = t+2$, $t \equiv 0 \pmod 4$ excluded; see the remark below).

**Remark on the statement of Conjecture 5.1(i).** Part (i) asks for Hamiltonicity for all $n \equiv 1, 2 \pmod 4$. When $t \equiv 0 \pmod 4$, the value $n = t+2$ satisfies $n \equiv 2 \pmod 4$, yet the paper's Theorem 5.1 shows $T_{t+2}\langle 1,3,7;t\rangle$ is non-Hamiltonian. Section 5 opens with the earlier form of the conjecture ("for all $n$ different from $t+2$" when $t \equiv 0 \pmod 4$) and ends with "Hamiltonian if and only if $n \ne t+2$ when $t \equiv 0 \pmod 4$". Read literally, part (i) is false at exactly this point; the intended statement excludes it, and that is what is proved here.

Throughout, vertices are $0$-indexed: vertex $v$ here is the paper's $v+1$.

## Encoding

A Hamiltonian cycle is given by its successor function $s$. Its **step word** lists $s(v) - v \in \{1,3,7\}$, or `B` for a backward arc $v \to v - t$. Let $d = n - t$; backward tails lie in $[t, n-1]$ and heads in $[0, d-1]$.

## Lemma 1 (subdivision principle)

Let $s$ trace one cycle through $\{0,\dots,N-1\}$, and let $s'$ map $\{0,\dots,N'-1\}$ into itself. Suppose there is a map $\rho$ with $\rho(0) = 0$ such that

1. for every $x < N$ there is $\ell \ge 1$ with $s'^{\ell}(\rho x) = \rho(s x)$, and
2. every $u < N'$ equals $s'^{m}(\rho x)$ for some $x < N$ and $m \ge 0$.

Then $s'$ traces one cycle through $\{0,\dots,N'-1\}$.

*Proof.* By induction on $k$, $s'^{m_k}(0) = \rho(s^k 0)$ for some $m_k \ge k$. Taking $k$ with $s^k 0 = 0$, $k \ge 1$, shows $0$ is periodic for $s'$. By 2, the orbit of $0$ covers $\{0,\dots,N'-1\}$. An orbit that stays in an $N'$-element set, is periodic and covers the set is a single $N'$-cycle. ∎

## Lemma A (the paper's Remark 2.1)

If a Hamiltonian cycle of $T_n\langle 1,3,7;t\rangle$ uses the arc $(n-3, n-2)$, replace it by the path $n-3 \to n \to n+1 \to \dots \to n+t-2 \to n-2$. The result is a Hamiltonian cycle of $T_{n+t-1}\langle 1,3,7;t\rangle$ that uses $(n+t-4, n+t-3)$. This is Lemma 1 with $\rho = \mathrm{id}$: the replaced arc takes $t$ steps and every other arc one step.

## Lemma S (subdivision lift)

Fix a cut $c$ (between $c$ and $c+1$) and a word $w \in \{1,3,7\}^S$. Define $\rho(x) = x$ for $x \le c$ and $\rho(x) = x + S$ otherwise. The lifted successor is
$$
s'(v) = \begin{cases} s(v) & v \le c,\\ v + w_{v-c-1} & c < v \le c+S,\\ \rho(s(v-S)) & v > c+S. \end{cases}
$$
Assume $6 \le c$, $c + 8 \le N$, every arc has length at most $7$ forward or is backward, and the vertices $c-6,\dots,c$ step forward by $p_0,\dots,p_6$. Also assume the **local condition**: for every $r \le 6$ with $r + p_r > 6$, the walk from offset $r$ through the window $c-6,\dots,c+S$ (steps $p$, then $w$) leaves the block exactly at offset $r + p_r + S$, and these walks cover the block. Then $s'$ is a Hamiltonian cycle on $N + S$ vertices.

*Proof.* Lemma 1 with this $\rho$. An arc crossing the cut has its tail in $[c-6, c]$, and the local condition gives its path through the block and its exit at $\rho(s x)$. Every other arc is relabelled and takes one step. The block is covered by the walks. ∎

The local condition depends only on $p$ and $w$, so it is a finite check. Each forward arc keeps its length. A backward arc $(v, u)$ becomes $(\rho v, \rho u)$, so its length grows by $S$ exactly when it crosses the cut ($u \le c < v$). Crossing of any other cut $x$ is preserved, with $x$ moved to $\rho(x)$. The vertices $c-6,\dots,c$ keep their steps, so the same lift can be applied again at $c$.

A base certificate carries:

- an **M-lift**: one cut that every backward arc crosses, with $|w| = a$. It maps $(t, d) \mapsto (t+a, d)$;
- a **D-lift**: two cuts $c_1 + 7 \le c_2$ such that each backward arc crosses exactly one of them, with words of equal length $b$. Lifting at $c_2$ and then at $c_1$ adds $b$ to every backward arc and maps $(t, d) \mapsto (t+b, d+b)$.

When both are present, $c_1 + 7 \le c_M$ and $c_M + 7 \le c_2$. All cut data, the top arc $(N-3, N-2)$ and the crossing pattern are preserved by both lifts. Each certificate therefore yields Hamiltonian cycles at every point of its cone $\{(t_0 + a i + b j,\; d_0 + b j) : i, j \ge 0\}$, where $i > 0$ needs an M-lift and $j > 0$ a D-lift.

## Certificates

| Family | Count | Targets | Lift sizes |
|---|---|---|---|
| G | 24 | $2 \le d \le 5$, excluding $d = 2$ with $4 \mid t$ | M: $a \in \{8, 10, 14\}$ |
| H4 | 70 | even $d \ge 6$, $d \le t$ | M: $10$, D: $10$ |
| H5 | 97 | odd $7 \le d \le t+3$ | M: $14$, D: $10$ |
| H6 | 19 | $d \in \{t+2, t+4\}$ | D: $10$ |

Every H certificate uses the top arc $(n-3, n-2)$.

## Coverage

Fix a family with step sizes $A, B$, thresholds $D_{hi}, M_{hi}$ and a window bound $T \ge M_{hi} + A + D_{hi} + B$. A finite check shows that every target $(t, d)$ with $t \le T$ lies in some cone. For $t > T - \max(A, B)$ the witness additionally has

- an M-lift if $d < D_{hi}$;
- a D-lift if $t - d < M_{hi}$;
- both lifts otherwise.

A target with $t > T$ reduces by $(A, 0)$ or $(B, B)$ to a target with smaller $t$, chosen by these three cases. The inequality on $T$ keeps the reduced point in the required case. Each reduction uses a lift the witness has, so the cone of the window witness contains the original target.

Parameters: G uses $(A, B, T, D_{hi}, M_{hi}) = (280, 1, 296, 6, 0)$ (all G certificates have M-lifts dividing $280$); H4 uses $(10, 10, 80, 26, 24)$; H5 uses $(14, 10, 80, 27, 24)$; H6 uses $(10, 10, 80, 0, 0)$.

## Assembly

Let $d = n - t$.

- $d = 1$: the cycle $0 \to 1 \to \dots \to t \to 0$.
- $2 \le d \le 5$: family G.
- $6 \le d \le t+4$: families H4, H5, H6.
- $d > t+4$: the point $(t, d - (t-1))$ has $d - (t-1) \ge 6$; by induction it has a cycle through the top arc, and Lemma A gives $(t, d)$.
