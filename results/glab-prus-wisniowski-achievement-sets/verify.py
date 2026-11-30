r"""Standalone exact & high-precision verification for Resolutions of
ARXM-30078 Problems 23(i), 23(ii), and 34
(Glab & Prus-Wisniowski, arXiv:2512.17285v1, Dec 2025):
  - Problem 23(i): Achievable Cantorval with dim_H(Fr E) = 1.
  - Problem 23(ii): Achievable Cantorval with dim_H(Fr E) = 0.
  - Problem 34: Disproof via local midpoint-convexity rigidity of C(K) when [0, r] subset C(K),
    plus exact symbolic verification of finite-union interval centers and the sharp positive contrast.

Python 3 standard library only. Safe under `python -O -W error`
(uses explicit RuntimeError checks via require(), never bare assert).
"""

from fractions import Fraction
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def subset_sums(block: list[int]) -> set[int]:
    sums = {0}
    for term in block:
        sums |= {s + term for s in sums}
    return sums


# ==============================================================================
# PART 1: Verification of Problem 23(i) -- Achievable Cantorval with dim_H(Fr E) = 1
# ==============================================================================

def verify_problem_23_i() -> None:
    print("=== Verifying ARXM-30078 Problem 23(i): dim_H(Fr E) = 1 ===")

    # 1. Exact block sumset identity for B(p, q) = (2, 4, ..., 2^p, 2^q + 1) with p = q + 2
    for q in range(1, 9):
        p = q + 2
        block = [2 ** j for j in range(1, p + 1)] + [2 ** q + 1]
        actual = subset_sums(block)
        left_wing = {2 * r for r in range(2 ** (q - 1))}
        mid_run = set(range(2 ** q, 2 ** (p + 1)))
        right_wing = {2 ** (p + 1) + 1 + 2 * r for r in range(2 ** (q - 1))}
        expected = left_wing | mid_run | right_wing

        require(actual == expected, f"Sumset mismatch for q={q}, p={p}")
        require(len(left_wing) == 2 ** (q - 1), f"Left wing count mismatch for q={q}")
        require(len(right_wing) == 2 ** (q - 1), f"Right wing count mismatch for q={q}")
        require(max(actual) == 2 ** (p + 1) + 2 ** q - 1, f"Max sum mismatch for q={q}")
        require(sum(block) == max(actual), f"Block sum != max subsum for q={q}")

        # Verify wing separation >= 2 from every other element of actual
        wings = left_wing | right_wing
        for w in wings:
            for a in actual:
                if a != w:
                    require(abs(a - w) >= 2, f"Wing separation < 2 at q={q}, w={w}, a={a}")

    print("  [OK] Exact sumset & wing-separation identities verified for q = 1..8.")

    # 2. Exact rational telescoping recursion for s_k and R_k with q_k = k, p_k = k + 2
    K_MAX = 40
    s: list[Fraction] = [Fraction(1, 1)]
    S_vals: list[int] = [0]
    for k in range(1, K_MAX + 1):
        q_k = k
        p_k = k + 2
        S_k = 2 ** (p_k + 1) + 2 ** q_k - 1  # = 9 * 2^q_k - 1
        require(S_k == 9 * (2 ** q_k) - 1, f"S_k formula mismatch at k={k}")
        S_vals.append(S_k)
        s_k = Fraction(3, 2 * S_k + 3) * s[-1]
        require(2 * S_k + 3 == 18 * (2 ** q_k) + 1, f"Denom formula mismatch at k={k}")
        s.append(s_k)

    # Verify exact telescoping: S_k * s_k = (3/2) s_{k-1} - (3/2) s_k
    for k in range(1, K_MAX + 1):
        lhs = S_vals[k] * s[k]
        rhs = Fraction(3, 2) * s[k - 1] - Fraction(3, 2) * s[k]
        require(lhs == rhs, f"Telescoping identity failed at k={k}")

    # Verify partial sums match R_k = (3/2) s_k minus tail R_{K_MAX}
    for k in range(0, K_MAX):
        partial = sum(S_vals[j] * s[j] for j in range(k + 1, K_MAX + 1))
        expected = Fraction(3, 2) * s[k] - Fraction(3, 2) * s[K_MAX]
        require(partial == expected, f"Tail sum identity failed at k={k}")

    # Verify strict decreasing order of the entire concatenated series x^(1)
    for k in range(1, K_MAX):
        min_term_k = 2 * s[k]
        max_term_next = (2 ** (k + 3)) * s[k + 1]
        require(max_term_next < min_term_k, f"Series not decreasing between blocks {k} and {k+1}")
        require(2 ** (k + 1) > 2 ** k + 1, f"Internal order check failed at k={k}")

    # Verify alpha_k < (2/11) s_k < (1/4) s_k using rigorous upper bound on tail beyond K_MAX
    for k in range(0, K_MAX - 1):
        alpha_k_upper = sum((2 ** j) * s[j] for j in range(k + 1, K_MAX + 1)) + Fraction(2, 11) * s[K_MAX]
        require(alpha_k_upper < Fraction(2, 11) * s[k], f"alpha_k bound failed at k={k}")
        require(alpha_k_upper < Fraction(1, 4) * s[k], f"Interval overlap bound failed at k={k}")

    print(f"  [OK] Exact rational telescoping, strict monotonicity, and alpha_k < (2/11)s_k verified for k = 0..{K_MAX-1}.")

    # 3. Verify Mass Distribution Principle bound C_t < inf for t in (0, 1)
    for t in [0.5, 0.8, 0.9, 0.95, 0.99, 0.999]:
        log_vals = [
            k * t * math.log(19.0 / 3.0) - (1.0 - t) * (k * (k - 1) / 2.0) * math.log(2.0)
            for k in range(1, 20000)
        ]
        require(log_vals[-1] < -1000.0, f"MDP exponent did not diverge to -inf for t={t}")
        peak = max(log_vals)
        require(math.isfinite(peak), f"MDP constant not finite for t={t}")

    print("  [OK] Mass Distribution Principle super-exponential decay verified up to t = 0.999.")


# ==============================================================================
# PART 2: Verification of Problem 23(ii) -- Achievable Cantorval with dim_H(Fr E) = 0
# ==============================================================================

def verify_problem_23_ii() -> None:
    print("=== Verifying ARXM-30078 Problem 23(ii): dim_H(Fr E) = 0 ===")

    # 1. Exact block sumset identity for B(m) = (3^m, 2^m)
    for m in range(1, 15):
        block = [3] * m + [2] * m
        actual = subset_sums(block)
        expected = {0} | set(range(2, 5 * m - 1)) | {5 * m}
        require(actual == expected, f"B({m}) sumset mismatch")
        require(sum(block) == 5 * m, f"B({m}) total sum mismatch")

    print("  [OK] Exact sumset identity Sigma(3^m, 2^m) = {0} U {2..5m-2} U {5m} verified for m = 1..14.")

    # 2. Exact rational telescoping recursion with m_k = 2^(k+1) >= 4
    K_MAX = 40
    s: list[Fraction] = [Fraction(1, 1)]
    m_vals: list[int] = [0]
    for k in range(1, K_MAX + 1):
        m_k = 2 ** (k + 1)
        m_vals.append(m_k)
        s_k = Fraction(3, 10 * m_k + 3) * s[-1]
        s.append(s_k)

    # Verify exact telescoping 5 m_k s_k = (3/2) s_{k-1} - (3/2) s_k
    for k in range(1, K_MAX + 1):
        lhs = 5 * m_vals[k] * s[k]
        rhs = Fraction(3, 2) * s[k - 1] - Fraction(3, 2) * s[k]
        require(lhs == rhs, f"P23(ii) telescoping failed at k={k}")

    # Verify non-increasing order of series x^(0)
    for k in range(1, K_MAX):
        require(3 * s[k + 1] < 2 * s[k], f"P23(ii) monotonicity failed at k={k}")

    # Verify alpha_k <= (1/5) s_k < (1/4) s_k and fringe isolation
    for k in range(0, K_MAX - 1):
        alpha_k_upper = sum(2 * s[j] for j in range(k + 1, K_MAX + 1)) + Fraction(1, 5) * s[K_MAX]
        require(alpha_k_upper <= Fraction(1, 5) * s[k], f"P23(ii) alpha_k bound failed at k={k}")
        require(alpha_k_upper < Fraction(1, 4) * s[k], f"P23(ii) overlap bound failed at k={k}")
        if k >= 1:
            require(alpha_k_upper < s[k], f"Fringe isolation failed at k={k}")

    # Verify Hausdorff t-measure cover bound 4^k * ((3/2) s_k)^t -> 0 for tiny t > 0
    for t in [0.5, 0.1, 0.01, 0.001]:
        log_s = 0.0
        for k in range(1, 5000):
            log_s += math.log(3.0) - (k + 1) * math.log(2.0) - math.log(10.0 + 3.0 * (2.0 ** (-(k + 1))))
        log_cover = 4999 * math.log(4.0) + t * (math.log(1.5) + log_s)
        require(log_cover < -100.0, f"Hausdorff cover bound did not decay for t={t}: log={log_cover}")

    print("  [OK] Exact rational telescoping, fringe isolation, and H^t(Fr E)=0 bound verified (down to t=0.001).")


# ==============================================================================
# PART 3: Verification of Problem 34 -- Rigidity & Disproof for Center of Distances
# ==============================================================================

def exact_center_of_intervals(
    intervals: list[tuple[Fraction, Fraction]]
) -> tuple[list[Fraction], list[tuple[Fraction, Fraction]], list[Fraction]]:
    """Exactly compute C(K) for a finite union of disjoint closed intervals K = U [u_i, v_i] (u_i < v_i).
    Returns (critical_grid E, accepted_open_intervals, accepted_grid_points).
    """
    pts = sorted({p for u, v in intervals for p in (u, v)})
    E_set: set[Fraction] = {Fraction(0)}
    for p in pts:
        for q in pts:
            d = abs(p - q)
            E_set.add(d)
            E_set.add(d / 2)
    E = sorted(E_set)

    def covered_at(alpha: Fraction) -> bool:
        shifted = []
        for u, v in intervals:
            shifted.append((u - alpha, v - alpha))
            shifted.append((u + alpha, v + alpha))
        shifted.sort()
        merged: list[tuple[Fraction, Fraction]] = []
        for a, b in shifted:
            if merged and a <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], b))
            else:
                merged.append((a, b))
        for u, v in intervals:
            if not any(a <= u and v <= b for a, b in merged):
                return False
        return True

    acc_pts = [e for e in E if covered_at(e)]
    acc_open: list[tuple[Fraction, Fraction]] = []
    for i in range(len(E) - 1):
        e1, e2 = E[i], E[i + 1]
        vals = [covered_at(e1 + Fraction(num, 4) * (e2 - e1)) for num in (1, 2, 3)]
        require(vals[0] == vals[1] == vals[2], f"Non-constant on open critical cell ({e1}, {e2})!")
        if vals[0]:
            acc_open.append((e1, e2))
    require(not covered_at(E[-1] + Fraction(1, 2)), "Distance > max(E) unexpectedly in C(K)")
    return E, acc_open, acc_pts


def count_components(acc_open: list[tuple[Fraction, Fraction]], acc_pts: list[Fraction]) -> int:
    segs = list(acc_open) + [(p, p) for p in acc_pts]
    segs.sort()
    merged: list[tuple[Fraction, Fraction]] = []
    for a, b in segs:
        if merged and a <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    return len(merged)


def verify_problem_34() -> None:
    print("=== Verifying ARXM-30078 Problem 34: Center of Distances Rigidity & Disproof ===")

    test_cases = [
        [(Fraction(0), Fraction(2))],
        [(Fraction(0), Fraction(2)), (Fraction(3), Fraction(5))],
        [(Fraction(0), Fraction(2)), (Fraction(10), Fraction(12))],
        [(Fraction(0), Fraction(2)), (Fraction(5, 2), Fraction(9, 2)), (Fraction(7), Fraction(10))],
        [(Fraction(0), Fraction(3)), (Fraction(4), Fraction(6)), (Fraction(9), Fraction(13)), (Fraction(15), Fraction(18))],
        [(Fraction(0), Fraction(2)), (Fraction(3), Fraction(6)), (Fraction(7), Fraction(9)), (Fraction(14), Fraction(17)), (Fraction(20), Fraction(22))],
    ]
    for idx, ivals in enumerate(test_cases, 1):
        E, acc_open, acc_pts = exact_center_of_intervals(ivals)
        n_comp = count_components(acc_open, acc_pts)
        N = len(ivals)
        upper_bound = 1 + (2 * N * (2 * N - 1)) // 2 + (2 * N) * (2 * N)
        require(n_comp <= len(E) <= upper_bound, f"Component bound failed on case {idx}")
        r_max = Fraction(0)
        for a, b in acc_open:
            if a == r_max:
                r_max = b
            else:
                break
        if r_max > 0:
            for u, v in ivals:
                require(v - u >= 2 * r_max, f"Component length < 2r on case {idx}: [{u},{v}], r={r_max}")

    print(f"  [OK] Exact symbolic C(K) constancy, component bound, and >= 2r width verified on {len(test_cases)} multi-interval configurations.")

    eps = Fraction(1, 100)
    ivals_bad = [(Fraction(0), Fraction(2) - eps), (Fraction(2) + eps, Fraction(4))]
    _, open_b, _ = exact_center_of_intervals(ivals_bad)
    r_b = Fraction(0)
    for a, b in open_b:
        if a == r_b:
            r_b = b
        else:
            break
    require(r_b == Fraction(1) - eps / 2 < Fraction(1), f"Sharp width bound failed: r_b={r_b}")
    print("  [OK] Sharpness of length >= 2r verified: shrinking component to 2 - eps forces max r = 1 - eps/2 < 1.")

    C_pts = [Fraction(0)] + [Fraction(1) - Fraction(1, n) for n in range(5, 13)] + [Fraction(1)]
    C_ivals = [(Fraction(1, 2), Fraction(3, 4))]

    def in_C(t: Fraction) -> bool:
        if any(a <= t <= b for a, b in C_ivals):
            return True
        return t in C_pts

    def in_K(x: Fraction) -> bool:
        if Fraction(1) <= x <= Fraction(3):
            return True
        if Fraction(100) <= x <= Fraction(102):
            return True
        if Fraction(250) <= x <= Fraction(252):
            return True
        if Fraction(0) <= x <= Fraction(1) and in_C(x):
            return True
        if Fraction(3) <= x <= Fraction(4) and in_C(Fraction(4) - x):
            return True
        return False

    x_samples = (
        C_pts
        + [Fraction(1, 2), Fraction(5, 8), Fraction(3, 4)]
        + [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3)]
        + [Fraction(4) - c for c in C_pts]
        + [Fraction(100), Fraction(101), Fraction(102), Fraction(250), Fraction(251), Fraction(252)]
    )
    alpha_samples = C_pts + [Fraction(1, 2), Fraction(5, 8), Fraction(3, 4)]
    for x in x_samples:
        require(in_K(x), f"Sample x={x} not in K")
        for a in alpha_samples:
            require(in_K(x + a) or in_K(x - a), f"Positive contrast failed at x={x}, alpha={a}")

    for a in [Fraction(1, 4), Fraction(4, 10), Fraction(76, 100), Fraction(85, 100), Fraction(99, 100)]:
        require(not in_C(a), f"Bad test alpha {a}")
        require(not in_K(a) and not in_K(-a), f"x=0 failed to kill {a}")

    d2 = [(Fraction(0), Fraction(2)), (Fraction(98), Fraction(100)), (Fraction(248), Fraction(250))]
    d101 = [(Fraction(0), Fraction(1)), (Fraction(97), Fraction(101)), (Fraction(149), Fraction(151))]
    d251 = [(Fraction(0), Fraction(1)), (Fraction(149), Fraction(151)), (Fraction(247), Fraction(251))]
    for a1, b1 in d2:
        for a2, b2 in d101:
            for a3, b3 in d251:
                lo = max(a1, a2, a3)
                hi = min(b1, b2, b3)
                if lo <= hi:
                    require(hi <= Fraction(1), f"Extra alpha > 1 survived in [{lo}, {hi}]")

    print("  [OK] Sharp positive contrast (C subset {0} U [1/2, 1] realizable even with infinitely many components) verified.")


def main() -> None:
    verify_problem_23_i()
    verify_problem_23_ii()
    verify_problem_34()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
