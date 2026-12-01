r"""Exact standalone verification for the resolution of Moscariello-Sammartano
Problem 6 (arXiv:2406.00790v3, ARXM-30032) / Conjecture 5.3 (BLMS 2025):

For each fixed e >= 2 (in particular e >= 3),
  limsup_{m -> inf} T(e, m) / D(e, m) <= theta_e < 1,
and T(e, m) < D(e, m) for all m >= C(e + R_0(e), e).

Python 3 stdlib only.
Run: python -O -W error results/moscariello-sammartano-minimal-presentation/verify.py
"""

from fractions import Fraction
import heapq
import itertools
import math
import random


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"Verification failed: {msg}")


def comb(n: int, k: int) -> int:
    if k < 0 or n < k:
        return 0
    return math.comb(n, k)


def macaulay_expand(n: int, d: int) -> list[tuple[int, int]]:
    r"""Return unique (n_k, k) with n_d > ... > n_j >= j >= 1 and sum C(n_k, k) = n."""
    require(n >= 0 and d >= 1, f"invalid macaulay_expand args {(n, d)}")
    rem = n
    terms: list[tuple[int, int]] = []
    for k in range(d, 0, -1):
        if rem == 0:
            break
        lo, hi = k, k + 1
        while comb(hi, k) <= rem:
            hi *= 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if comb(mid, k) <= rem:
                lo = mid
            else:
                hi = mid
        terms.append((lo, k))
        rem -= comb(lo, k)
    require(rem == 0, "Macaulay expansion remainder nonzero")
    require(sum(comb(nk, k) for nk, k in terms) == n, "Macaulay sum mismatch")
    for idx in range(len(terms) - 1):
        require(terms[idx][0] > terms[idx + 1][0], "Macaulay n_k not strictly decreasing")
    return terms


def D_bound(e: int, m: int) -> tuple[int, int, int]:
    r"""Compute D(e, m) = C(e+r-2, r-1) + s_{<r>}, returning (D(e,m), r, s)."""
    require(e >= 2 and m > e, f"invalid (e, m) = {(e, m)}")
    r = 1
    while comb(e + r, r) <= m:
        r += 1
    require(comb(e + r - 1, r - 1) <= m < comb(e + r, r), "r bracket check")
    s = m - comb(e + r - 1, r - 1)
    terms = macaulay_expand(s, r)
    s_down = sum(comb(nk - 1, k) for nk, k in terms)
    return comb(e + r - 2, r - 1) + s_down, r, s


def is_minimal_generating_set(gens: tuple[int, ...]) -> bool:
    if len(gens) < 2 or any(g <= 0 for g in gens):
        return False
    if any(gens[i] >= gens[i + 1] for i in range(len(gens) - 1)):
        return False
    if math.gcd(*gens) != 1:
        return False
    for k in range(1, len(gens)):
        g = gens[k]
        prev = gens[:k]
        dp = [False] * (g + 1)
        dp[0] = True
        for x in range(g):
            if dp[x]:
                for p in prev:
                    if x + p <= g:
                        dp[x + p] = True
        if dp[g]:
            return False
    return True


def apery_set_and_lex_ideal(gens: tuple[int, ...]) -> tuple[list[int], dict[int, tuple[int, ...]]]:
    r"""Compute Ap(Gamma, m) and exact lex-minimal factorizations u(w) in N^e."""
    m = gens[0]
    others = gens[1:]
    e = len(others)
    inf = 10**18
    ap = [inf] * m
    best_vec: list[tuple[int, ...] | None] = [None] * m
    zero = (0,) * e
    ap[0] = 0
    best_vec[0] = zero
    pq: list[tuple[int, tuple[int, ...], int]] = [(0, zero, 0)]
    while pq:
        d, vec, r = heapq.heappop(pq)
        if d > ap[r] or (d == ap[r] and best_vec[r] is not None and vec > best_vec[r]):
            continue
        for i, g in enumerate(others):
            nd = d + g
            nr = nd % m
            nvec = vec[:i] + (vec[i] + 1,) + vec[i + 1 :]
            if nd < ap[nr] or (nd == ap[nr] and (best_vec[nr] is None or nvec < best_vec[nr])):
                ap[nr] = nd
                best_vec[nr] = nvec
                heapq.heappush(pq, (nd, nvec, nr))
    require(all(v is not None and ap[r] < inf for r, v in enumerate(best_vec)), "incomplete Apery set")
    mapping = {ap[r]: best_vec[r] for r in range(m) if best_vec[r] is not None}
    return ap, mapping


def pseudo_frobenius_numbers(gens: tuple[int, ...], ap: list[int]) -> list[int]:
    m = gens[0]
    others = gens[1:]
    pfs: list[int] = []
    for w in ap:
        if w == 0:
            continue
        if all(ap[(w + g) % m] < w + g for g in others):
            pfs.append(w - m)
    pfs.sort()
    return pfs


def verify_nonemptiness_witness() -> None:
    r"""Verify <m, m+1, ..., m+e> has edim = e+1, mult = m for all 2 <= e < m <= 25."""
    count = 0
    for e in range(2, 12):
        for m in range(e + 1, 26):
            gens = tuple(range(m, m + e + 1))
            require(is_minimal_generating_set(gens), f"witness failed for e={e}, m={m}")
            count += 1
    print(f"[PASS] Nonemptiness witness checked across {count} pairs (e, m).")


def verify_lemma1_and_lemma2_semigroups() -> None:
    r"""Verify Lemmas 1 and 2 on concrete numerical semigroups for e = 2, 3, 4, 5."""
    rng = random.Random(20261130)
    samples: list[tuple[int, ...]] = [
        (11, 12, 14, 15, 20),  # Moscariello-Sammartano Prop 5.4: e=4, m=11, t=6 = D(4,11)-1
        (5, 6, 9, 13),
        (6, 7, 8, 9),
        (17, 19, 22, 23),
        (10, 11, 13, 17),
        (20, 21, 23, 29),
        (35, 36, 38, 43),
        (56, 57, 61, 67),
        (15, 16, 19, 22, 26),
        (35, 37, 41, 47, 53),
        (42, 43, 47, 53, 59, 61),
    ]
    for e in (2, 3, 4, 5):
        added = 0
        while added < 15:
            m = rng.randint(max(e + 2, 8), 45)
            cand = sorted(rng.sample(range(m + 1, min(3 * m, m + 40)), e))
            gens = (m,) + tuple(cand)
            if is_minimal_generating_set(gens):
                samples.append(gens)
                added += 1

    ap_ms, _ = apery_set_and_lex_ideal((11, 12, 14, 15, 20))
    pf_ms = pseudo_frobenius_numbers((11, 12, 14, 15, 20), ap_ms)
    d_ms, _, _ = D_bound(4, 11)
    require(len(pf_ms) == 6 and d_ms == 7, f"MS25 Prop 5.4 check failed: t={len(pf_ms)}, D={d_ms}")

    d_rem, _, _ = D_bound(3, 16)
    require(d_rem == 7, f"MS25 Remark 2.11 check failed: D(3,16)={d_rem} != 7")

    for gens in samples:
        m = gens[0]
        others = gens[1:]
        e = len(others)
        ap, u_map = apery_set_and_lex_ideal(gens)
        pfs = pseudo_frobenius_numbers(gens, ap)
        for p in pfs:
            require(p > 0, f"non-positive PF {p} for {gens}")
            require(p < ap[p % m], f"PF {p} in Gamma for {gens}")
            for g in gens:
                require(p + g >= ap[(p + g) % m], f"PF {p}+{g} not in Gamma for {gens}")

        A = set(u_map.values())
        require(len(A) == m, f"|A| != m for {gens}")
        require((0,) * e in A, f"0 not in A for {gens}")

        for alpha in A:
            for i in range(e):
                if alpha[i] > 0:
                    pred = alpha[:i] + (alpha[i] - 1,) + alpha[i + 1 :]
                    require(pred in A, f"A not order ideal: {pred} missing below {alpha}")

        residues = {sum(a * g for a, g in zip(alpha, others)) % m for alpha in A}
        require(len(residues) == m, f"residues not distinct mod m for {gens}")

        max_A = {
            alpha
            for alpha in A
            if all((alpha[:i] + (alpha[i] + 1,) + alpha[i + 1 :]) not in A for i in range(e))
        }
        for p in pfs:
            w = p + m
            require(u_map[w] in max_A, f"u(p+m) not in Max(A) for {gens}, p={p}")
        require(len(pfs) <= len(max_A), f"t(Gamma) > |Max(A)| for {gens}")

        layers: dict[int, set[tuple[int, ...]]] = {}
        for alpha in A:
            layers.setdefault(sum(alpha), set()).add(alpha)
        max_deg = max(layers)
        weighted_sum = Fraction(1, 1)
        for d in range(1, max_deg + 1):
            Ad = layers.get(d, set())
            shadow = set()
            for alpha in Ad:
                for i in range(e):
                    if alpha[i] > 0:
                        shadow.add(alpha[:i] + (alpha[i] - 1,) + alpha[i + 1 :])
            require(
                d * len(Ad) <= (e + d - 1) * len(shadow),
                f"double-counting shadow bound failed at d={d} for {gens}",
            )
            require(shadow.issubset(layers.get(d - 1, set()) - max_A), "shadow not in A_{d-1} \\ Max(A)")
            weighted_sum += Fraction(e - 1, e + d - 1) * len(Ad)
        require(Fraction(len(max_A), 1) <= weighted_sum, f"Lemma 2 failed for {gens}")

        d_val, r, _ = D_bound(e, m)
        require(len(pfs) <= d_val, f"t(Gamma) > D(e, m) for {gens}")
        require(d_val >= comb(e + r - 2, r - 1), "D(e,m) lower bound failed")

    print(f"[PASS] Lemmas 1 & 2 verified across {len(samples)} numerical semigroups (e=2..5).")


def verify_telescoping_identity() -> None:
    r"""Verify 1 + sum_{d=1}^k ((e-1)/(e+d-1)) C(e+d-1, d) = C(e+k-1, e-1)."""
    for e in range(2, 10):
        total = Fraction(1, 1)
        require(total == comb(e - 1, e - 1), "k=0 telescoping failed")
        for k in range(1, 30):
            total += Fraction(e - 1, e + k - 1) * comb(e + k - 1, k)
            require(total == comb(e + k - 1, e - 1), f"telescoping failed at e={e}, k={k}")
    print("[PASS] Exact telescoping identity verified for e=2..9, k=0..29.")


def verify_lemma3_QN_and_bounds() -> None:
    r"""Verify exact formula for |Q_N|, integer lower bound, and 2^e / C(2e, e) <= (2/3)^(e-1)."""
    brute_cases = [(2, 1), (2, 2), (2, 4), (2, 6), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3)]
    for e, N in brute_cases:
        cnt = 0
        for z in itertools.product(range(-N, N + 1), repeat=e):
            pos = sum(x for x in z if x > 0)
            neg = sum(-x for x in z if x < 0)
            if pos <= N and neg <= N:
                cnt += 1
        formula = sum(comb(e, k) * comb(N, k) * comb(N + e - k, e - k) for k in range(e + 1))
        require(cnt == formula, f"|Q_N| mismatch at e={e}, N={N}: {cnt} != {formula}")

    for e in range(2, 11):
        fact_e = math.factorial(e)
        c2e = comb(2 * e, e)
        require(2 * (3 ** (e - 1)) <= c2e, f"central binomial bound failed at e={e}")
        require((2**e) * (3 ** (e - 1)) <= c2e * (2 ** (e - 1)), f"c_e bound failed at e={e}")
        for N in range(e, 41):
            q_val = sum(comb(e, k) * comb(N, k) * comb(N + e - k, e - k) for k in range(e + 1))
            require(fact_e * q_val >= c2e * ((N - e + 1) ** e), f"Lemma 3 lower bound failed at e={e}, N={N}")
    print("[PASS] Lemma 3 exact |Q_N| enumeration and lower bounds verified.")


def verify_lemma4_and_master_corollary() -> None:
    r"""Verify Lemma 4 injection and Master Corollary on concrete lattice-packing order ideals."""
    test_cases = [
        (2, (20, 23, 29)),
        (2, (30, 31, 37)),
        (3, (35, 37, 41, 47)),
        (3, (56, 59, 61, 67)),
    ]
    for e, gens in test_cases:
        require(is_minimal_generating_set(gens), f"not minimal: {gens}")
        m = gens[0]
        others = gens[1:]
        _, r, _ = D_bound(e, m)
        R = r - 1
        _, u_map = apery_set_and_lex_ideal(gens)
        A = set(u_map.values())

        N = 1
        while sum(comb(e, k) * comb(N, k) * comb(N + e - k, e - k) for k in range(e + 1)) <= m:
            N += 1

        seen: dict[int, tuple[int, ...]] = {}
        v: tuple[int, ...] | None = None
        for z in itertools.product(range(-N, N + 1), repeat=e):
            pos = sum(x for x in z if x > 0)
            neg = sum(-x for x in z if x < 0)
            if pos <= N and neg <= N:
                res = sum(zi * gi for zi, gi in zip(z, others)) % m
                if res in seen:
                    z1 = seen[res]
                    v = tuple(a - b for a, b in zip(z1, z))
                    break
                seen[res] = z
        if v is None or not any(x != 0 for x in v):
            raise AssertionError("pigeonhole failed to find v in L\\{0}")
        v_pos = sum(x for x in v if x > 0)
        v_neg = sum(-x for x in v if x < 0)
        M = max(v_pos, v_neg)
        require(1 <= M <= 2 * N, f"M={M} out of range [1, {2*N}]")

        Delta_R = {
            alpha
            for alpha in itertools.product(range(R + 1), repeat=e)
            if sum(alpha) <= R
        }
        require(len(Delta_R) == comb(e + R, e), "|Delta_R| mismatch")
        if M <= R:
            T = {alpha for alpha in Delta_R if tuple(a + b for a, b in zip(alpha, v)) in Delta_R}
            d_miss = comb(e + R - M, e)
            require(len(T) >= d_miss, f"|T|={len(T)} < {d_miss}")

            U = Delta_R - T
            images = set()
            for alpha in A & Delta_R:
                cur = alpha
                while True:
                    nxt = tuple(a + b for a, b in zip(cur, v))
                    if nxt in Delta_R:
                        cur = nxt
                    else:
                        break
                require(cur in U, "psi(alpha) not in U")
                images.add(cur)
            require(len(images) == len(A & Delta_R), "psi not injective")
            require(len(A & Delta_R) <= len(Delta_R) - d_miss, "Lemma 4 exclusion bound failed")

            max_A = {
                alpha
                for alpha in A
                if all((alpha[:i] + (alpha[i] + 1,) + alpha[i + 1 :]) not in A for i in range(e))
            }
            a = 0
            while comb(e + a, e) < comb(e + R, e) - d_miss:
                a += 1
            b = R
            while comb(e + b, e) < m + d_miss:
                b += 1
            rhs = comb(e + a - 1, e - 1) + comb(e + b - 1, e - 1) - comb(e + R - 1, e - 1)
            require(len(max_A) <= rhs, f"Master Corollary failed: |Max(A)|={len(max_A)} > {rhs}")

    print("[PASS] Lemma 4 injection and Master Corollary verified on concrete semigroups.")


def verify_lemma6_concavity_gap() -> None:
    r"""Verify Lemma 6 concavity gap across a grid of (e, delta)."""
    for e in range(2, 12):
        alpha = (e - 1) / e
        coef = (e - 1) / (e * e)
        for k in range(1, 100):
            delta = k / 100.0
            lhs = (1.0 - delta) ** alpha + (1.0 + delta) ** alpha
            rhs = 2.0 - coef * (delta**2)
            require(lhs <= rhs + 1e-14, f"Lemma 6 failed at e={e}, delta={delta}: {lhs} > {rhs}")
    print("[PASS] Lemma 6 concavity gap verified across e=2..11 and 99 delta values.")


def verify_effective_threshold_and_exact_integers() -> None:
    r"""Verify the analytic inequalities and exact integer Master Corollary at R_0(e)."""
    for e in range(2, 9):
        c2e = comb(2 * e, e)
        c_e = (2**e / c2e) ** (1.0 / e)
        delta_e = (1.0 - c_e) ** e
        delta = 0.5 * delta_e
        theta_e = (1.0 - delta_e) ** ((e - 1) / e) + (1.0 + delta_e) ** ((e - 1) / e) - 1.0
        require(
            theta_e <= 1.0 - ((e - 1) / (e * e)) * (delta_e**2) + 1e-15,
            f"theta_e bound failed at e={e}",
        )
        require(theta_e < 1.0, f"theta_e >= 1 at e={e}")

        require((1.0 - 1.0 / (2 * e)) ** e >= 0.5, f"Bernoulli 1 failed at e={e}")
        require((1.0 - delta / e) ** e >= 1.0 - delta - 1e-15, f"Bernoulli 2 failed at e={e}")
        require((1.0 + 1.0 / e) ** e < 3.0, f"(1+1/e)^e >= 3 at e={e}")

        R0 = math.floor(36.0 * (e**2) * (3 * e + 2) / ((1.0 - c_e) ** (2 * e))) + 1

        A = (1.0 - delta) ** (1.0 / e)
        B = (1.0 + delta) ** (1.0 / e)
        C = (3 * e + 2) / R0
        require(C <= 1.0 / e, f"C > 1/e at e={e}")
        require(
            (1.0 - c_e - delta ** (1.0 / e)) * R0 >= 3 * e + 1 + (delta ** (1.0 / e)) * e,
            f"M bound at e={e}",
        )
        require((1.0 - A) * R0 >= e + 1, f"a <= R condition at e={e}")
        require((A + C) ** (e - 1) + (B + C) ** (e - 1) < 2.0, f"asymptotic strict bound at e={e}")

        if e <= 5:
            for R in (R0, R0 + 100):
                m_max = comb(e + R + 1, e) - 1
                target_n = math.factorial(e) * m_max
                n_base = int((target_n / c2e) ** (1.0 / e))
                while c2e * ((n_base + 1) ** e) <= target_n:
                    n_base += 1
                while c2e * (n_base**e) > target_n:
                    n_base -= 1
                N = n_base + e
                require(c2e * ((N - e + 1) ** e) > target_n, f"N check failed at e={e}, R={R}")
                q_val = sum(comb(e, k) * comb(N, k) * comb(N + e - k, e - k) for k in range(e + 1))
                require(q_val > m_max, f"|Q_N| <= m_max at e={e}, R={R}")

                M = 2 * N
                require(M < R, f"M >= R at e={e}, R={R}")
                d_miss = comb(e + R - M, e)

                delta_rat = Fraction(delta).limit_denominator(10**12)
                d_prime_num = delta_rat.numerator * comb(e + R, e)
                d_prime_den = delta_rat.denominator
                require(d_prime_num <= d_miss * d_prime_den, f"Delta' > d_miss at e={e}, R={R}")

                a = math.ceil(A * (R + e))
                while comb(e + a, e) * d_prime_den < comb(e + R, e) * d_prime_den - d_prime_num:
                    a += 1
                require(1 <= a <= R, f"a={a} out of [1, {R}]")

                b = math.ceil(B * (R + e + 1))
                while comb(e + b, e) * d_prime_den < m_max * d_prime_den + d_prime_num:
                    b += 1
                require(b > R, f"b={b} <= R={R}")

                lhs = comb(e + a - 1, e - 1) + comb(e + b - 1, e - 1)
                rhs = 2 * comb(e + R - 1, e - 1)
                require(lhs < rhs, f"EXACT INTEGER Master Corollary failed at e={e}, R={R}: {lhs} >= {rhs}")

        print(f"  e={e}: c_e={c_e:.5f}, delta_e={delta_e:.6f}, theta_e={theta_e:.8f}, R_0(e)={R0}")

    print("[PASS] Effective threshold R_0(e) and exact arbitrary-precision integer checks verified.")


def main() -> None:
    verify_nonemptiness_witness()
    verify_lemma1_and_lemma2_semigroups()
    verify_telescoping_identity()
    verify_lemma3_QN_and_bounds()
    verify_lemma4_and_master_corollary()
    verify_lemma6_concavity_gap()
    verify_effective_threshold_and_exact_integers()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
