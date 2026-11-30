r"""
Standalone exact rational verification script for ARXM-30078:
Resolutions of Open Problems 36, 20, and 19 of Glab and Prus-Wisniowski,
"Achievement sets -- current results and open problems", arXiv:2512.17285v1 (Dec 2025).

All checks use exact fractions.Fraction arithmetic (zero floating-point error)
and explicit require() helpers (no bare assert statements; safe under `python -O -W error`).
"""

from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def finite_subsums(terms):
    res = {Fraction(0)}
    for t in terms:
        ft = Fraction(t)
        res = res | {x + ft for x in res}
    return sorted(res)


def merge_closed_intervals(ints):
    ints = sorted(ints)
    merged = []
    for a, b in ints:
        if a > b:
            raise RuntimeError(f"Invalid interval [{a}, {b}]")
        if not merged or a > merged[-1][1]:
            merged.append((a, b))
        else:
            if b > merged[-1][1]:
                merged[-1] = (merged[-1][0], b)
    return merged


def verify_problem_36():
    r"""
    Problem 36 (Kula 2023; conjectured negative by Glab & Prus-Wisniowski 2025):
    Disproof of the conjecture via exact identity:
        \widehat{E(126, 12; 1/14)} = E(42, 35, 28, 21, 12; 1/14)
    (equivalently, normalized to [0, 1], with periodic dissection ratios
     a_{2j-1} = 16/23, a_{2j} = 3/49).
    """
    print("=== Verifying Problem 36 (Adjoint Cantorval Achievability) ===")
    q = Fraction(1, 14)
    x1 = Fraction(126)
    x2 = Fraction(12)
    r0 = (x1 + x2) / (1 - q)
    r1 = r0 - x1
    r2 = r1 - x2
    x3 = x1 * q
    r3 = r2 - x3
    g1 = x1 - r1
    g2 = x2 - r2
    g3 = x3 - r3

    require(r0 == Fraction(1932, 13), f"r0 mismatch: {r0}")
    require(r1 == Fraction(294, 13), f"r1 mismatch: {r1}")
    require(r2 == Fraction(138, 13), f"r2 mismatch: {r2}")
    require(x3 == Fraction(9, 1), f"x3 mismatch: {x3}")
    require(r3 == Fraction(21, 13), f"r3 mismatch: {r3}")
    require(g1 == Fraction(1344, 13), f"g1 mismatch: {g1}")
    require(g2 == Fraction(18, 13), f"g2 mismatch: {g2}")
    require(g3 == Fraction(96, 13), f"g3 mismatch: {g3}")

    # Strict monotonicity and fast convergence for all j >= 1
    require(x1 > x2 > x3 > 0, "Not strictly decreasing")
    require(x1 > r1 and x2 > r2, "Not fast convergent")
    require(r2 == q * r0, "Periodicity r2 == q*r0 failed")

    # Normalized unit-interval dissection ratios a_1 = 16/23, a_2 = 3/49
    a1 = (x1 - r1) / r0
    a2 = (x2 - r2) / r1
    require(a1 == Fraction(16, 23), f"a1 mismatch: {a1}")
    require(a2 == Fraction(3, 49), f"a2 mismatch: {a2}")
    require(((1 - a1) / 2) * ((1 - a2) / 2) == q, "Dissection ratio product mismatch")
    require((1 + a1) / 2 == x1 / r0, "Inverse formula x1' mismatch")
    require(((1 + a2) / 2) * ((1 - a1) / 2) == x2 / r0, "Inverse formula x2' mismatch")

    # Unit-interval scaled achieving block
    unit_block = [Fraction(w) / r0 for w in (42, 35, 28, 21, 12)]
    expected_unit_block = [
        Fraction(13, 46),
        Fraction(65, 276),
        Fraction(13, 69),
        Fraction(13, 92),
        Fraction(13, 161),
    ]
    require(unit_block == expected_unit_block, f"Unit block mismatch: {unit_block}")

    # Verify F = E(42, 35, 28, 21) and Sigma = E(42, 35, 28, 21, 12)
    w_F = [Fraction(42), Fraction(35), Fraction(28), Fraction(21)]
    F = finite_subsums(w_F)
    expected_F = [Fraction(0)] + [Fraction(7 * k) for k in range(3, 16)] + [Fraction(126)]
    require(F == expected_F, f"F mismatch: {F}")

    w_all = w_F + [Fraction(12)]
    Sigma = finite_subsums(w_all)
    require(len(Sigma) == 30, f"|Sigma| expected 30, got {len(Sigma)}")
    require(Sigma[0] == 0 and Sigma[-1] == 138, "Sigma endpoints mismatch")
    require(Sigma[-1] + q * r0 == r0, "Attractor interval endpoint mismatch")
    require(q * w_all[0] <= w_all[-1], "Achieving sequence not non-increasing")

    # Inclusion Sigma + A subset C_hat
    for f in F:
        if f in (0, 126):
            continue
        if f == 21:
            require(f == x2 + x3, "21 != x2 + x3")
            require(f + r3 == r1 and f + r2 <= x1, "21 + (A cap [r3, r2]) not in [r1, x1]")
            require(r1 <= f + x2 and f + x2 + r2 <= x1, "33 + A not in [r1, x1]")
        elif f == 105:
            require(r1 <= f and f + r2 <= x1, "105 + A not in [r1, x1]")
            require(f + x2 + x3 == x1, "117 + 9 != 126")
            require(r1 <= f + x2, "117 < r1")
        else:
            require(r1 <= f and f + r2 <= x1, f"{f} + A not in [r1, x1]")
            require(r1 <= f + x2 and f + x2 + r2 <= x1, f"{f + x2} + A not in [r1, x1]")

    # Reverse inclusion [r1, x1] subset Sigma + [r3, x3]
    cov_mid = merge_closed_intervals([(s + r3, s + x3) for s in Sigma if s not in (0, 12, 126, 138)])
    require(cov_mid == [(r1, x1)], f"Middle interval coverage failed: {cov_mid}")

    # Independent finite-depth verification: T(K_{d-1}) == K_d for d = 1..4
    def adjoint_depth(depth):
        xs = []
        for j in range(depth):
            xs.append(x1 * (q ** j))
            xs.append(x2 * (q ** j))
        rs = [Fraction(0)] * (2 * depth + 1)
        rs[2 * depth] = r0 * (q ** depth)
        for i in range(2 * depth - 1, -1, -1):
            rs[i] = xs[i] + rs[i + 1]
        require(rs[0] == r0, "Remainder sum mismatch")
        c_ints = [(Fraction(0), rs[0])]
        gaps = []
        for k in range(1, 2 * depth + 1):
            nxt = []
            for a, b in c_ints:
                nxt.append((a, a + rs[k]))
                nxt.append((a + xs[k - 1], b))
                if k % 2 == 0:
                    gaps.append((a + rs[k], a + xs[k - 1]))
            c_ints = nxt
        gaps.sort()
        res = []
        cur = Fraction(0)
        for gl, gr in gaps:
            if gl > cur:
                res.append((cur, gl))
            if gr > cur:
                cur = gr
        if cur < r0:
            res.append((cur, r0))
        return res

    K_prev = [(Fraction(0), r0)]
    for d in range(1, 5):
        K_cur = adjoint_depth(d)
        TK = merge_closed_intervals([(s + q * a, s + q * b) for s in Sigma for a, b in K_prev])
        require(TK == K_cur, f"Depth {d} IFS mismatch")
        K_prev = K_cur
        print(f"  Depth {d}: exact rational match ({len(K_cur)} disjoint closed intervals)")

    print("  [PASS] Problem 36 verified with 100% exact rational arithmetic.\n")


def verify_problem_20():
    r"""
    Problem 20 (Glab & Prus-Wisniowski 2025):
    Affirmative resolution via two 5-term multigeometric Cantorvals:
        E1 = E(8, 5, 4, 3, 3; 1/9),   E2 = E(7, 6, 5, 4, 1; 1/9)
    satisfying E1 U E2 = [0, 23/8] (in GPW5 j >= 1 convention; [0, 207/8] in j >= 0).
    """
    print("=== Verifying Problem 20 (Union of Two Achievable Cantorvals is an Interval) ===")
    q = Fraction(1, 9)
    a = [Fraction(8), Fraction(5), Fraction(4), Fraction(3), Fraction(3)]
    b = [Fraction(7), Fraction(6), Fraction(5), Fraction(4), Fraction(1)]

    S_a = sum(a)
    S_b = sum(b)
    require(S_a == S_b == 23, f"Sum mismatch: {S_a}, {S_b}")
    r0 = S_a / (1 - q)
    require(r0 == Fraction(207, 8), f"r0 mismatch: {r0}")
    qr0 = q * r0
    require(qr0 == Fraction(23, 8), f"q*r0 mismatch: {qr0}")

    require(a == sorted(a, reverse=True) and q * a[0] <= a[-1], "Sequence a not non-increasing")
    require(b == sorted(b, reverse=True) and q * b[0] <= b[-1], "Sequence b not non-increasing")

    require(a[4] > qr0, f"a5 <= q*r0: {a[4]} <= {qr0}")
    require(b[3] > b[4] + qr0, f"b4 <= b5 + q*r0: {b[3]} <= {b[4] + qr0}")

    Sig1 = finite_subsums(a)
    Sig2 = finite_subsums(b)
    expected_Sig1 = [Fraction(0)] + [Fraction(k) for k in range(3, 21)] + [Fraction(23)]
    expected_Sig2 = [Fraction(0), Fraction(1)] + [Fraction(k) for k in range(4, 20)] + [Fraction(22), Fraction(23)]
    require(Sig1 == expected_Sig1, f"Sig1 mismatch: {Sig1}")
    require(Sig2 == expected_Sig2, f"Sig2 mismatch: {Sig2}")

    I1 = (Fraction(27, 8), Fraction(45, 2))
    I2 = (Fraction(9, 2), Fraction(171, 8))

    cov1 = merge_closed_intervals([(s + q * I1[0], s + q * I1[1]) for s in Sig1])
    require(any(u <= I1[0] and I1[1] <= v for u, v in cov1), f"I1 not invariant: {cov1}")
    cov2 = merge_closed_intervals([(s + q * I2[0], s + q * I2[1]) for s in Sig2])
    require(any(u <= I2[0] and I2[1] <= v for u, v in cov2), f"I2 not invariant: {cov2}")

    require(0 in Sig1 and 0 in Sig2, "0 not in Sig1 cap Sig2")
    require(23 in Sig1 and 23 in Sig2, "23 not in Sig1 cap Sig2")
    require(1 in Sig2 and 22 in Sig2, "1 or 22 not in Sig2")

    five_pieces = [
        (Fraction(0), qr0),
        (1 + q * I2[0], 1 + q * I2[1]),
        I1,
        (22 + q * I2[0], 22 + q * I2[1]),
        (Fraction(23), Fraction(23) + qr0),
    ]
    expected_five = [
        (Fraction(0), Fraction(23, 8)),
        (Fraction(3, 2), Fraction(27, 8)),
        (Fraction(27, 8), Fraction(45, 2)),
        (Fraction(45, 2), Fraction(195, 8)),
        (Fraction(23, 1), Fraction(207, 8)),
    ]
    require(five_pieces == expected_five, f"Five pieces mismatch: {five_pieces}")
    merged_five = merge_closed_intervals(five_pieces)
    require(merged_five == [(Fraction(0), r0)], f"Union failed to cover [0, r0]: {merged_five}")

    A_cur = [(Fraction(0), r0)]
    B_cur = [(Fraction(0), r0)]
    for d in range(1, 5):
        A_cur = merge_closed_intervals([(s + q * u, s + q * v) for s in Sig1 for u, v in A_cur])
        B_cur = merge_closed_intervals([(s + q * u, s + q * v) for s in Sig2 for u, v in B_cur])
        U_cur = merge_closed_intervals(A_cur + B_cur)
        require(len(A_cur) > 1 and len(B_cur) > 1, f"Depth {d}: one set has no gaps")
        require(U_cur == [(Fraction(0), r0)], f"Depth {d}: union has a gap: {U_cur}")
        print(f"  Depth {d}: |A_d|={len(A_cur)} intervals, |B_d|={len(B_cur)} intervals, A_d U B_d = [0, 207/8] EXACT")

    print("  [PASS] Problem 20 verified with 100% exact rational arithmetic.\n")


def verify_problem_19():
    r"""
    Problem 19 (Glab & Prus-Wisniowski 2025):
    Negative resolution (even for multigeometric Cantorvals):
        K = E(6, 5, 4, 3; 1/8)  (j >= 0 scaling; sum r0 = 144/7)
    is an achievable Cantorval whose boundary Fr(K) is NOT an achievement set.
    """
    print("=== Verifying Problem 19 (Non-Achievable Boundary of a Multigeometric Cantorval) ===")
    q = Fraction(1, 8)
    a = [Fraction(6), Fraction(5), Fraction(4), Fraction(3)]
    S = sum(a)
    r0 = S / (1 - q)
    qr0 = q * r0

    require(S == 18 and r0 == Fraction(144, 7) and qr0 == Fraction(18, 7), "Parameter mismatch")
    require(a == sorted(a, reverse=True) and q * a[0] <= a[-1], "Sequence not non-increasing")
    require(a[3] > qr0, "Kakeya condition at a_4 = 3 failed")

    Sig = finite_subsums(a)
    expected_Sig = [Fraction(0)] + [Fraction(k) for k in range(3, 16)] + [Fraction(18)]
    require(Sig == expected_Sig, f"Sig mismatch: {Sig}")

    u = Fraction(24, 7)
    v = Fraction(120, 7)
    require(u + v == r0, "Central interval not symmetric")
    cov = merge_closed_intervals([(s + q * u, s + q * v) for s in Sig])
    require(any(l <= u and v <= r for l, r in cov), "I = [24/7, 120/7] not invariant")

    require(qr0 < 3, "U_0 empty")
    for m in range(1, 6):
        um_l = u - Fraction(6, 7) * (q ** m)
        um_r = u - Fraction(3, 7) * (q ** m)
        require(qr0 < 3 < um_l < um_r < u < 4, f"U_{m} isolation failed")
        prev_l = u - Fraction(6, 7) * (q ** (m - 1))
        prev_r = u - Fraction(3, 7) * (q ** (m - 1))
        require(um_l == 3 + q * prev_l and um_r == 3 + q * prev_r, f"U_{m} recursion failed")

    gap_len = v - u
    require(gap_len == Fraction(96, 7) and 2 * gap_len > v, "2*(v-u) > v failed")
    require(u < r0 / 3, "u < r0/3 failed")

    t = Fraction(18, 7)
    refl = u - t
    require(refl == Fraction(6, 7), f"Reflection mismatch: {refl}")
    require(q * u < refl < q * v, "Reflection not strictly inside (1/8)*I")
    require(q * u == Fraction(3, 7) and q * v == Fraction(15, 7), "Scaled interval endpoints mismatch")

    A_cur = [(Fraction(0), r0)]
    for _ in range(3):
        A_cur = merge_closed_intervals([(s + q * l, s + q * r) for s in Sig for l, r in A_cur])
    require(any(r == t for _, r in A_cur), "18/7 is not a right endpoint of A_3")
    require(any(l < refl < r for l, r in A_cur), "6/7 is not strictly interior to A_3")

    print("  [PASS] Problem 19 verified with 100% exact rational arithmetic.\n")


def main():
    verify_problem_36()
    verify_problem_20()
    verify_problem_19()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
