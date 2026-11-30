# Proof: the last letter on 123-avoiding Jacobi permutations

Source: A. G. Henke, K. R. Hoffman, D. H. Stephens, Y. Yuan, Y. Zhuang, *Restricted Jacobi permutations*, *Enumerative Combinatorics and Applications* **7:1** (2027) #S2R2, arXiv:2509.11494. Problem 9.1: "Determine the distribution of last over $J_n(123)$." Section 6.2 of the paper states that no formula was known.

## Definitions

For a word $w$ with distinct letters and a letter $x$ of $w$, write $w = u\,x\,v$ and let $\rho(x)$ be the maximal prefix of $v$ all of whose letters exceed $x$. The word is *Jacobi* if $|\rho(x)|$ is even for every letter $x$. $J_n(123)$ is the set of $123$-avoiding Jacobi permutations of $[n]$, $j_n = |J_n(123)|$, $\mathrm{last}(\sigma) = \sigma_n$, and

$$a(n, \ell) = \#\{\sigma \in J_n(123) : \mathrm{last}(\sigma) = \ell\}, \qquad F(x) = \sum_{n \ge 0} j_n x^n, \qquad A_\ell(x) = \sum_{n \ge 0} a(n, \ell) x^n .$$

Both properties depend only on the relative order of the letters.

## Theorem

1. $F$ is the power series solution of $(1 - x^2F^2)(F - 1) = xF$, i.e. $F = 1 + xF + x^2F^2(F - 1)$.
2. $a(n, 1) = j_{n-1}$ for $n \ge 1$.
3. For $\ell \ge 2$, $A_\ell = x^2 F^{3-\ell} (F - 1)^{\ell - 1}$.
4. For $2 \le \ell \le n - 1$, with $M = n - \ell + 1$,
$$a(n, \ell) = \frac{2}{M}\,[u^{M-2}]\,\bigl(1 + (\ell - 2)u^2\bigr)(1 + u - u^2)^M (1 - u^2)^{-(n+1)} = \frac{2}{M}\bigl(S(M-2) + (\ell - 2)S(M-4)\bigr),$$
where $S(r) = \sum_{i + 2j + 2k = r} (-1)^j \binom{M}{j}\binom{M-j}{i}\binom{n+k}{k}$. Also $a(n, n) = 0$ for $n \ge 2$.

Consequences: $\sum_{n, \ell} a(n, \ell) x^n t^\ell = xtF + x^2t^2F^2(F - 1)/(F - t(F - 1))$, $a(n, n-1) = 1$ for $n \ge 3$ and $a(n, n-2) = 2$ for $n \ge 4$. Row $n = 12$: $4600, 3982, 2354, 1230, 580, 248, 96, 34, 11, 2, 1, 0$.

Parts 1–3 are formalized in Lean. Part 4 is proved below by Lagrange inversion and checked in `verify.py`.

## 1. Appending letters

For $\tau \in S_n$ and $v \in [n+1]$ let $\tau \oplus v \in S_{n+1}$ be obtained by adding $1$ to every letter $\ge v$ and appending $v$. Every $\sigma \in S_{n+1}$ is $\tau \oplus v$ for exactly one pair $(\tau, v)$: $v = \sigma_{n+1}$ and $\tau$ is the standardization of $\sigma_1 \cdots \sigma_n$.

An *ascent top* of a word is a letter with a smaller letter to its left. For $\tau \in S_n$ let $\kappa(\tau)$ be the least ascent top minus $1$, or $n$ if $\tau$ is decreasing. For $0 \le c \le n$, every ascent top of $\tau$ exceeds $c$ if and only if $c \le \kappa(\tau)$. If $n \ge 1$ then $\kappa(\tau) \ge 1$.

**Lemma 1 (123).** For a word $l$ and a new letter $z$, $l\,z$ avoids $123$ iff $l$ avoids $123$ and no ascent top of $l$ is smaller than $z$.

**Lemma 2 (Jacobi and a suffix).** Let $w = l\,m$. For a letter $x$ of $l$: if some letter of $l$ to the right of $x$ is smaller than $x$, then $\rho_w(x) = \rho_l(x)$; otherwise ($x$ is a right-to-left minimum of $l$) $\rho_w(x)$ is the whole suffix of $l$ after $x$ followed by the maximal prefix $\rho_m(x)$ of $m$ with letters $> x$. Letters of $m$ have the same $\rho$ in $w$ and in $m$. Hence, if $m$ is Jacobi and $|\rho_m(x)|$ is even for every right-to-left minimum $x$ of $l$, then $w$ is Jacobi iff $l$ is Jacobi.

**Lemma 3 (Jacobi words end in a descent).** If $\sigma$ is Jacobi of length $\ge 2$ then $\sigma_{n-1} > \sigma_n$, since otherwise $\rho(\sigma_{n-1}) = \sigma_n$ has length $1$.

**Lemma 4 (last letter 1).** For $\tau \in S_n$: $\tau \oplus 1 \in J_{n+1}(123)$ iff $\tau \in J_n(123)$, and $\kappa(\tau \oplus 1) = \kappa(\tau) + 1$.

*Proof.* The appended $1$ is smaller than every letter, so $\rho_{(1)}(x) = \emptyset$ for all $x$ and Lemma 2 applies. No ascent top is below $1$, so Lemma 1 applies. The ascent tops of $\tau \oplus 1$ are those of $\tau$ shifted up by $1$. $\square$

**Lemma 5 (last letter at least 2).** Let $\tau \in S_n$ and $2 \le \ell < m \le n + 2$, and let $\sigma = (\tau \oplus (m - 1)) \oplus \ell$; this is the relabelling of $\tau$ onto $[n+2] \setminus \{\ell, m\}$ followed by $m\,\ell$. Then $\sigma \in J_{n+2}(123)$ iff $\tau \in J_n(123)$ and $m \le \kappa(\tau) + 2$. In that case $\kappa(\sigma) = \ell - 1$.

*Proof.* Let $l$ be the relabelled copy of $\tau$, so $\sigma = l\,m\,\ell$. A letter $b$ of $\tau$ becomes $b$, $b + 1$ or $b + 2$ according as $b < \ell$, $\ell \le b < m - 1$, $b \ge m - 1$; hence its image is at least $m$ iff $b \ge m - 1$. Write (NA) for: every ascent top of $l$ is at least $m$. By the above, (NA) holds iff every ascent top of $\tau$ is at least $m - 1$, i.e. iff $m - 2 \le \kappa(\tau)$.

*123.* By Lemma 1 twice, $\sigma$ avoids $123$ iff $l$ avoids $123$, (NA) holds, and no ascent top of $l\,m$ is below $\ell$. The last condition follows from (NA) because $\ell < m$, and $m$ is not below $\ell$. So $\sigma$ avoids $123$ iff $\tau$ avoids $123$ and $m \le \kappa(\tau) + 2$.

*Jacobi, assuming (NA).* The word $m\,\ell$ is Jacobi. For a letter $x$ of $l$, $|\rho_{m\ell}(x)| = 2$ if $x < \ell$, $0$ if $x > m$, and $1$ if $\ell < x < m$. Suppose $x$ is a right-to-left minimum of $l$ with $\ell < x < m$. Since $n \ge m - 2 \ge 1$, the letter $1$ belongs to $l$ and $x \ne 1$. It is not to the right of $x$ ($x$ is a right-to-left minimum), so it is to the left, and $x$ is an ascent top below $m$, contradicting (NA). By Lemma 2, $\sigma$ is Jacobi iff $l$ is, iff $\tau$ is.

Both directions follow: if $\sigma \in J_{n+2}(123)$ then (NA) holds by the 123 part, and then the Jacobi part applies; conversely $m \le \kappa(\tau) + 2$ gives (NA).

*$\kappa$.* Under (NA) the ascent tops of $\sigma$ are those of $l$ (all $\ge m$), $m$ and $\ell$ (both have $1$ to their left). The least is $\ell$, so $\kappa(\sigma) = \ell - 1$. $\square$

**Lemma 6.** Every $\sigma \in J_{n+2}(123)$ with $\mathrm{last}(\sigma) = \ell \ge 2$ has the form of Lemma 5 for a unique pair $(\tau, m)$; in particular $\kappa(\sigma) = \mathrm{last}(\sigma)$ minus $1$.

*Proof.* Write $\sigma = (\sigma' \oplus v') \oplus \ell$ uniquely. The second-to-last letter of $\sigma$ is $v'$ or $v' + 1$, and by Lemma 3 it exceeds $\ell$. So it is $m = v' + 1$ with $\ell < m$, and Lemma 5 gives $\tau = \sigma' \in J_n(123)$ and $m \le \kappa(\tau) + 2$. $\square$

## 2. Recurrences

Let $N(n, c) = \#\{\sigma \in J_n(123) : \kappa(\sigma) = c\}$ for $0 \le c \le n$, $T(n, e) = \#\{\sigma \in J_n(123) : \kappa(\sigma) \ge e\} = \sum_{L = e}^{n} N(n, L)$ and $V(n, d) = \sum_{e = d}^{n} T(n, e)$. Split $J_{n+1}(123)$ by whether the last letter is $1$. Lemmas 4–6 give

* $N(0, c) = [c = 0]$ and $N(n+1, 0) = 0$;
* $N(1, c+1) = N(0, c)$, since every element of $J_1(123)$ ends in $1$;
* $N(n+2, c+1) = N(n+1, c) + V(n, c+1)$, because the elements with $\kappa = c+1$ and last letter $\ne 1$ have last letter $c+2$ and correspond to pairs $(\tau, m)$ with $\tau \in J_n(123)$ and $c + 3 \le m \le \kappa(\tau) + 2$; for each value $e = m - 2$ there are $T(n, e)$ choices of $\tau$;
* $a(n+1, 1) = j_n$ (Lemma 4), $a(0, \ell) = a(1, \ell) = 0$ for $\ell \ge 2$, and $a(n+2, \ell) = V(n, \ell - 1)$ for $\ell \ge 2$ (Lemmas 5–6).

## 3. Generating functions

$F$ has constant term $j_0 = 1$, so it is invertible in $\mathbb{Z}[[x]]$. Put $q = 1 - F^{-1}$. Then $q$ has constant term $0$ and $qF = F - 1$.

**Truncation.** For any series $S$ and $d \ge 0$,
$$[x^n]\, q^d S F = \sum_{e = d}^{n} [x^n]\, q^e S .$$
Indeed $q^e S F = q^e S + q^{e+1} S F$ (from $F - qF = 1$), and $[x^n]\,q^{n+1}(\cdot) = 0$ because $x \mid q$. In particular, if $N(n, L) = [x^n]q^L$ for all $L$, then $T(n, e) = [x^n]\,q^eF$ and $V(n, d) = [x^n]\,q^dF^2$, and $j_n = \sum_{c=0}^{n} N(n,c)$ while $[x^n]F = \sum_{c=0}^{n}[x^n]q^c$.

**Claim.** For every $n$: $N(n, c) = [x^n]q^c$ for all $c$, and $[x^n]E = 0$, where $E = q - x - x^2qF^2$.

*Proof by strong induction on $n$.* For $n = 0$ both sides of the first statement are $[c = 0]$, and $E$ has constant term $0$. Let $n \ge 1$.

* $c = 0$: $N(n, 0) = 0 = [x^n]1$.
* $c \ge 2$, $n = 1$: $N(1, c) = N(0, c - 1) = 0$ and $[x^1]q^c = 0$.
* $c = c' + 2$, $n = k + 2$: by the induction hypothesis $x^{k+2} \mid E$. Since $q^{c'+2} = q^{c'+1}(x + x^2qF^2 + E)$ and $x \mid q^{c'+1}$,
$$[x^{k+2}]q^{c'+2} = [x^{k+1}]q^{c'+1} + [x^k]q^{c'+2}F^2 = N(k+1, c'+1) + V(k, c'+2) = N(k+2, c'+2).$$
* $c = 1$: $\sum_{c=0}^{n} N(n, c) = j_n = [x^n]F = \sum_{c=0}^{n}[x^n]q^c$, and all other terms agree.
* $E$: for $n = 1$, $[x]E = [x]q - 1 = N(1, 1) - 1 = 0$. For $n = k + 2$, $[x^{k+2}]E = [x^{k+2}]q - [x^k]qF^2 = N(k+2, 1) - V(k, 1) = N(k+1, 0) = 0$. $\square$

Hence $q = x + x^2 q F^2$. Multiplying by $F$ and using $qF = F - 1$ gives $F - 1 = xF + x^2F^2(F - 1)$, which is part 1. Part 2 is $a(n+1, 1) = j_n$. For $\ell \ge 2$, $a(n+2, \ell) = V(n, \ell - 1) = [x^n]\,q^{\ell-1}F^2$, so
$$A_\ell = x^2 q^{\ell - 1} F^2 = x^2 F^{3-\ell}(F - 1)^{\ell - 1},$$
which is part 3. Summing the geometric series in $t$ gives the bivariate form.

## 4. Closed form

Let $u = xF$. Part 1 gives $F = 1 + u/(1 - u^2)$, so $u = x\varphi(u)$ with $\varphi(u) = (1 + u - u^2)/(1 - u^2)$, and $F - 1 = u/(1 - u^2)$. Then $A_\ell = x^{\ell - 1} H(u)$ with $H(u) = u^2 (1 - u^2)^{1 - \ell}$, so $a(n, \ell) = [x^M]H(u)$ with $M = n - \ell + 1$. For $M \ge 1$, Lagrange inversion gives $[x^M]H(u) = \frac{1}{M}[u^{M-1}]H'(u)\varphi(u)^M$, and $H'(u) = 2u(1 - u^2)^{-\ell}(1 + (\ell - 2)u^2)$. This is part 4. Expanding $(1 + u - u^2)^M = \sum_{i,j} \binom{M}{j}\binom{M-j}{i}(-1)^j u^{i+2j}$ and $(1 - u^2)^{-(n+1)} = \sum_k \binom{n+k}{k}u^{2k}$ gives the sum $S$. For $\ell = n \ge 2$, $M = 1$ and $[u^{-1}] = 0$.

## 5. Relation to the paper's Dyck paths

Write $\sigma \in S_n(123)$ as $v_1W_1v_2W_2\cdots v_mW_m$ with left-to-right minima $v_1 > \cdots > v_m = 1$. The paper's bijection to Dyck paths sends $\sigma$ to $U^{d_1}D^{1+w_1}\cdots U^{d_m}D^{1+w_m}$, with $d_k = v_{k-1} - v_k$ ($v_0 = n + 1$) and $w_k = |W_k|$, and $\sigma$ is Jacobi iff all descent runs are odd (Proposition 6.1 of the paper). In these terms $\mathrm{last}(\sigma) = 1$ iff the last descent run is $D$. Otherwise $\mathrm{last}(\sigma) = t + 2$, where $t$ is the number of trailing ascent runs of length $1$ among $d_2, \dots, d_m$. A first-ascent decomposition of the reversed paths gives the same formula for $A_\ell$. The Lean proof uses the two-letter decomposition of Section 1 instead of this bijection.
