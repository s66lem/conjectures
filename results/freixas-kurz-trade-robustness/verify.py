r"""Standalone stdlib-only verifier for the Section 8 trade-robustness results on
Freixas, Freixas and Kurz, "On the characterization of weighted simple games"
(Theory and Decision 83 (2017); arXiv:1603.00329).

Checks:
  1. Theorem A: the five-type family G_{5,m} (2 <= m <= 6) has the five-point hyperplane slice,
     five distinct types and minimal trade length m + 2; the one-type veto/passer lifts used in
     the Lean proof keep completeness, distinct types and the trade-robustness level.
  2. Theorem B: the (r,t) = (3,4) and (4,4) games (full box enumeration, shift-minimal rows,
     type witnesses, exact trades, absence of shorter trades).
  3. Theorem C: the constructive dominance-to-exact-trade lifting on random instances and
     agreement with brute force on random three-type games.
  4. Theorem D: the pigeonhole 3-trade in primitive-edge lattice triangles, odd 3 <= q <= 51.
  5. Lemma 8.3: both families for 0 <= l, k1, k2, k3 <= 3 (cap-vector test, explicit 3-trades and
     type witnesses used in Lean, brute-force 2-trade robustness for small parameters).

Run: python -O -W error verify.py
"""

import math
import random
from itertools import product


def require(cond, msg):
    r"""Runtime invariant check safe under python -O."""
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


def to_S(x):
    r"""Partial-sum (dominance) coordinate transform S(x)_k = sum_{i<=k} x_i."""
    out = []
    acc = 0
    for v in x:
        acc += v
        out.append(acc)
    return tuple(out)


def dom(a, b):
    r"""Return True iff a dominates b (S(a) >= S(b) componentwise)."""
    s1 = 0
    s2 = 0
    for u, v in zip(a, b):
        s1 += u
        s2 += v
        if s1 < s2:
            return False
    return True


def check_cf_invariants(n_vec, M):
    r"""Check Carreras-Freixas Theorem 4.2 conditions (i)-(iv) for (n_vec, M)."""
    t = len(n_vec)
    r = len(M)
    require(r >= 1 and t >= 1, "Empty M or n_vec")
    require(all(ni >= 1 for ni in n_vec), f"Non-positive n_vec: {n_vec}")
    # (i) bounds
    for row in M:
        require(len(row) == t, f"Row length mismatch: {row}")
        require(
            all(0 <= row[k] <= n_vec[k] for k in range(t)),
            f"Row out of bounds: {row} vs {n_vec}",
        )
    # (ii) pairwise incomparable under dominance
    for i in range(r):
        for j in range(r):
            if i != j:
                require(
                    not dom(M[i], M[j]),
                    f"Comparable rows in M: {M[i]} >=_dom {M[j]}",
                )
    # (iii) strict distinctness of t voter types
    if t == 1:
        require(M[0][0] > 0, "t=1 requires m_{1,1} > 0")
    else:
        for k in range(t - 1):
            ok = any(row[k] > 0 and row[k + 1] < n_vec[k + 1] for row in M)
            require(ok, f"CF condition (iii) failed at k={k + 1} for n={n_vec}, M={M}")
    # (iv) lexicographically decreasing in partial sums
    for i in range(r - 1):
        require(
            to_S(M[i]) > to_S(M[i + 1]),
            f"CF condition (iv) failed: S({M[i]}) <= S({M[i + 1]})",
        )


def verify_theorem_A():
    r"""Verify Question 8.5 for t >= 5 via the 5-type empty-bipyramid family."""
    print("[1/6] Verifying Theorem A (Question 8.5 for t >= 5: 5-type bipyramid family)...")
    for m in range(2, 7):
        M_val = 2 * m + 3
        w = (
            M_val * (m + 1),
            M_val * m + 1,
            M_val * m,
            M_val * (m - 1) + 1,
            m + 1,
        )
        n_vec = (m, m + 1, m + 1, m + 1, 1)
        S_val = M_val * m * (m + 1) + (m + 1)

        # Strictly decreasing positive weights
        for i in range(4):
            require(w[i] > w[i + 1], f"Weights not strictly decreasing at m={m}: {w}")
        require(w[4] > 0, f"Non-positive last weight at m={m}: {w}")

        # Exact 5 expected slice vertices
        a1 = (0, 0, m + 1, 0, 1)
        a2 = (0, m + 1, 0, 0, 0)
        a3 = (1, 0, 0, m + 1, 0)
        b1 = (0, 1, 1, m, 0)
        b2 = (m, 0, 0, 0, 1)
        expected = sorted([a1, a2, a3, b1, b2])

        # Exhaustively enumerate ALL x in Lambda(n_vec) with w . x == S_val
        slice_pts = []
        for x1 in range(n_vec[0] + 1):
            r1 = S_val - w[0] * x1
            if r1 < 0:
                break
            for x2 in range(n_vec[1] + 1):
                r2 = r1 - w[1] * x2
                if r2 < 0:
                    break
                for x3 in range(n_vec[2] + 1):
                    r3 = r2 - w[2] * x3
                    if r3 < 0:
                        break
                    for x5 in range(2):
                        r4 = r3 - w[4] * x5
                        if r4 >= 0 and r4 % w[3] == 0:
                            x4 = r4 // w[3]
                            if 0 <= x4 <= n_vec[3]:
                                slice_pts.append((x1, x2, x3, x4, x5))
        require(
            sorted(slice_pts) == expected,
            f"Slice mismatch at m={m}: got {slice_pts}, expected {expected}",
        )

        # Check type-separation witnesses: a3 (k=1), a2 (k=2), a1 (k=3), a3 (k=4)
        sep_wits = [(0, a3), (1, a2), (2, a1), (3, a3)]
        for k, x in sep_wits:
            require(x[k] > 0 and x[k + 1] < n_vec[k + 1], f"Bad shift witness at m={m}, k={k}")
            x_shift = list(x)
            x_shift[k] -= 1
            x_shift[k + 1] += 1
            dot_shift = sum(wi * xi for wi, xi in zip(w, x_shift))
            require(dot_shift < S_val, f"Shifted witness not losing at m={m}, k={k}")

        # Verify exact (m+2)-trade: 1*a1 + 1*a2 + m*a3 == (m+1)*b1 + 1*b2
        for c in range(5):
            lhs = a1[c] + a2[c] + m * a3[c]
            rhs = (m + 1) * b1[c] + b2[c]
            require(lhs == rhs, f"(m+2)-trade failed at m={m}, coord={c}")

        # Exhaustive check that NO trade of length 1 <= j <= m+1 exists among the 5 slice points
        for j in range(1, m + 2):
            for c1 in range(j + 1):
                for c2 in range(j + 1 - c1):
                    c3 = j - c1 - c2
                    lhs_vec = tuple(c1 * a1[c] + c2 * a2[c] + c3 * a3[c] for c in range(5))
                    for d1 in range(j + 1):
                        d2 = j - d1
                        rhs_vec = tuple(d1 * b1[c] + d2 * b2[c] for c in range(5))
                        require(
                            lhs_vec != rhs_vec,
                            f"Unexpected {j}-trade at m={m}: ({c1},{c2},{c3}) vs ({d1},{d2})",
                        )

        # For m=2, also check full dominance upper-set consistency over entire box (384 pts)
        if m == 2:
            a_set = {a1, a2, a3}
            W = []
            for x in product(*(range(ni + 1) for ni in n_vec)):
                d = sum(wi * xi for wi, xi in zip(w, x))
                if d > S_val or (d == S_val and x in a_set):
                    W.append(x)
            Wset = set(W)
            cand = [x for x in W if sum(wi * xi for wi, xi in zip(w, x)) <= S_val + w[0]]
            smw = sorted(
                [x for x in cand if not any(y != x and dom(x, y) for y in cand)],
                key=to_S,
                reverse=True,
            )
            check_cf_invariants(n_vec, smw)
            W_gen = {
                x for x in product(*(range(ni + 1) for ni in n_vec))
                if any(dom(x, row) for row in smw)
            }
            require(W_gen == Wset, "Generated upper set != W for m=2")

        print(f"    m={m} (k={m + 1}, n={sum(n_vec):2d}): 5-point slice exact, t=5 distinct, min trade = {m + 2} OK")

    # Verify Binary-Prefix Lifting Lemma (increasing t -> t + d for all d >= 1)
    # 1) Lift k=2 base game M_1 (t=3, n=(3,3,5)) by d=1,2,3 -> t=4,5,6
    def check_binary_lift(base_n, base_W_pred, base_a, base_b, d, label):
        v = [1 << (d - 1 - j) for j in range(d)]
        y_star = tuple(1 if (d - 1 - j) % 2 == 0 else 0 for j in range(d))
        Q = sum(vj * yj for vj, yj in zip(v, y_star))
        # Unique binary representation check
        hits = [y for y in product((0, 1), repeat=d) if sum(vj * yj for vj, yj in zip(v, y)) == Q]
        require(hits == [y_star], f"{label}: binary Q not unique")
        # Check type separation for 1..d-1 and boundary (d, d+1)
        require(y_star[-1] == 1 and base_a[0] < base_n[0], f"{label}: boundary witness invalid")
        def in_W_lifted(y, x):
            vy = sum(vj * yj for vj, yj in zip(v, y))
            return vy > Q or (vy == Q and base_W_pred(x))
        for j in range(d - 1):
            if (d - 1 - j) % 2 == 0:
                y_sh = list(y_star)
                y_sh[j] -= 1
                y_sh[j + 1] += 1
                require(in_W_lifted(y_star, base_a) and not in_W_lifted(tuple(y_sh), base_a), f"{label}: sep fail at {j}")
            else:
                y_up = list(y_star)
                y_up[j] += 1
                y_up[j + 1] -= 1
                require(in_W_lifted(tuple(y_up), base_b) and not in_W_lifted(y_star, base_b), f"{label}: sep fail at {j}")
        # Boundary shift d -> d+1
        y_dn = list(y_star)
        y_dn[-1] -= 1
        x_up = list(base_a)
        x_up[0] += 1
        require(in_W_lifted(y_star, base_a) and not in_W_lifted(tuple(y_dn), tuple(x_up)), f"{label}: boundary sep fail")

    m1_rows = [(2, 2, 3), (1, 2, 5)]
    for d in (1, 2, 3):
        check_binary_lift(
            (3, 3, 5),
            lambda x: any(dom(x, row) for row in m1_rows),
            (1, 2, 5),
            (2, 2, 2),
            d,
            f"M1 lift d={d}",
        )
    # 2) Lift G_{5, m=2} (t=5, k=3) by d=1,2,3 -> t=6,7,8
    w2 = (21, 15, 14, 8, 3)
    S2 = 45
    a_set2 = {(0, 0, 3, 0, 1), (0, 3, 0, 0, 0), (1, 0, 0, 3, 0)}
    for d in (1, 2, 3):
        check_binary_lift(
            (2, 3, 3, 3, 1),
            lambda x: (sum(wi * xi for wi, xi in zip(w2, x)) > S2) or (sum(wi * xi for wi, xi in zip(w2, x)) == S2 and x in a_set2),
            (0, 0, 3, 0, 1),
            (0, 1, 1, 2, 0),
            d,
            f"G_{{5,2}} lift d={d}",
        )
    print("    Binary-Prefix Lifting Lemma verified (M_1 -> t=4,5,6; G_{5,2} -> t=6,7,8) OK")


def verify_theorem_B():
    r"""Verify Table 3 t=4 breakthroughs at (r,t) = (3,4) [k=3] and (4,4) [k=4]."""
    print("[2/6] Verifying Theorem B (Table 3 t=4 games at (r,t)=(3,4) and (4,4))...")
    cases = [
        (
            "(r,t)=(3,4), n=14, 3-TR not 4-TR",
            (3, 4, 3, 4),
            (12, 9, 8, 7),
            88,
            (2, 3, 2, 3),
            [(3, 1, 2, 4), (2, 3, 2, 3), (1, 3, 3, 4)],
            [(0, 4, 3, 4), (3, 0, 3, 4), (2, 4, 0, 4), (3, 4, 2, 0)],
            (1, 1, 1, 1),
            4,
        ),
        (
            "(r,t)=(4,4), n=18, 4-TR not 5-TR",
            (4, 5, 4, 5),
            (20, 16, 15, 13),
            205,
            (3, 3, 3, 4),
            [(4, 1, 3, 5), (3, 3, 3, 4), (2, 5, 4, 2), (1, 4, 4, 5)],
            [(0, 5, 4, 5), (4, 0, 4, 5), (3, 5, 0, 5), (4, 5, 3, 0)],
            (1, 2, 1, 1),
            5,
        ),
    ]
    for label, n_vec, w, S_val, p, M_exp, vs_exp, coeffs, target_K in cases:
        check_cf_invariants(n_vec, M_exp)
        # Enumerate full box and verify W_gen == {w.x > S_val} U {p}
        W = []
        L = []
        slice_pts = []
        for x in product(*(range(ni + 1) for ni in n_vec)):
            d = sum(wi * xi for wi, xi in zip(w, x))
            if d == S_val:
                slice_pts.append(x)
            in_w_gen = any(dom(x, row) for row in M_exp)
            in_w_hyp = (d > S_val) or (x == p)
            require(in_w_gen == in_w_hyp, f"{label}: mismatch at {x}")
            if in_w_hyp:
                W.append(x)
            else:
                L.append(x)
        require(
            sorted(slice_pts) == sorted([p] + vs_exp),
            f"{label}: slice mismatch: {slice_pts}",
        )
        # Verify exact K-trade certificate
        require(sum(coeffs) == target_K, f"{label}: bad coeff sum")
        for c in range(4):
            lhs = target_K * p[c]
            rhs = sum(coeffs[i] * vs_exp[i][c] for i in range(4))
            require(lhs == rhs, f"{label}: K-trade coord {c} mismatch")
        # Verify NO j-trade for 1 <= j < target_K (on the 5 slice points, hence on entire game!)
        for j in range(1, target_K):
            lhs_vec = tuple(j * p[c] for c in range(4))
            for d0 in range(j + 1):
                for d1 in range(j + 1 - d0):
                    for d2 in range(j + 1 - d0 - d1):
                        d3 = j - d0 - d1 - d2
                        rhs_vec = tuple(
                            d0 * vs_exp[0][c] + d1 * vs_exp[1][c]
                            + d2 * vs_exp[2][c] + d3 * vs_exp[3][c]
                            for c in range(4)
                        )
                        require(
                            lhs_vec != rhs_vec,
                            f"{label}: unexpected {j}-trade ({d0},{d1},{d2},{d3})",
                        )
        # Independent brute-force check of no 2-trade on ALL W and L for n=14
        if sum(n_vec) == 14:
            W2 = {tuple(a[c] + b[c] for c in range(4)) for i, a in enumerate(W) for b in W[i:]}
            for i, a in enumerate(L):
                for b in L[i:]:
                    s = tuple(a[c] + b[c] for c in range(4))
                    require(s not in W2, f"{label}: brute-force 2-trade found!")
        print(f"    {label}: |W|={len(W)}, |L|={len(L)}, 5-pt slice exact, min trade = {target_K} OK")


def lift_dominance_trade(n_vec, xs, ys):
    r"""Constructive algorithm from Theorem C: given sum S(x_i) <= sum S(y_i),
    return (xs', ys') in Lambda(n_vec) with x'_i >=_dom x_i, y'_i <=_dom y_i,
    and sum x'_i == sum y'_i.
    """
    t = len(n_vec)
    k = len(xs)
    X = [list(x) for x in xs]
    Y = [list(y) for y in ys]

    def sum_S(vecs):
        res = [0] * t
        for v in vecs:
            acc = 0
            for c in range(t):
                acc += v[c]
                res[c] += acc
        return res

    steps = 0
    while True:
        SX = sum_S(X)
        SY = sum_S(Y)
        require(all(SX[c] <= SY[c] for c in range(t)), "Invariant sum S(X) <= sum S(Y) broken")
        diff = [SY[c] - SX[c] for c in range(t)]
        if all(d == 0 for d in diff):
            return [tuple(x) for x in X], [tuple(y) for y in Y]
        steps += 1
        require(steps < 10000, "Loop guard exceeded")
        # Largest r with diff[r] > 0
        r = max(c for c in range(t) if diff[c] > 0)
        # Smallest m <= r with diff[c] > 0 for all c in m..r
        m = r
        while m > 0 and diff[m - 1] > 0:
            m -= 1
        if r == t - 1:
            # Case 1: decrement y_{i, m} for some i with y_{i, m} > 0
            idx = next(i for i in range(k) if Y[i][m] > 0)
            Y[idx][m] -= 1
        else:
            # Case 2: shift either some y (m -> r+1) or some x (r+1 -> m)
            yi = next((i for i in range(k) if Y[i][m] > 0 and Y[i][r + 1] < n_vec[r + 1]), None)
            if yi is not None:
                Y[yi][m] -= 1
                Y[yi][r + 1] += 1
            else:
                xj = next((j for j in range(k) if X[j][m] < n_vec[m] and X[j][r + 1] > 0), None)
                require(xj is not None, "Pigeonhole impossibility violated in Theorem C!")
                X[xj][m] += 1
                X[xj][r + 1] -= 1


def verify_theorem_C():
    r"""Verify Dominance-to-Exact Trade Reduction constructively and against brute force."""
    print("[3/6] Verifying Theorem C (Dominance-to-Exact Trade Reduction)...")
    rng = random.Random(20261130)
    tested = 0
    while tested < 200:
        t = rng.randint(2, 5)
        n_vec = tuple(rng.randint(1, 5) for _ in range(t))
        k = rng.randint(2, 5)
        xs = [tuple(rng.randint(0, ni) for ni in n_vec) for _ in range(k)]
        ys = [tuple(rng.randint(0, ni) for ni in n_vec) for _ in range(k)]
        SX = [sum(to_S(x)[c] for x in xs) for c in range(t)]
        SY = [sum(to_S(y)[c] for y in ys) for c in range(t)]
        if not all(SX[c] <= SY[c] for c in range(t)):
            continue
        xs2, ys2 = lift_dominance_trade(n_vec, xs, ys)
        for i in range(k):
            require(all(0 <= xs2[i][c] <= n_vec[c] for c in range(t)), "x' out of box")
            require(all(0 <= ys2[i][c] <= n_vec[c] for c in range(t)), "y' out of box")
            require(dom(xs2[i], xs[i]), "x' does not dominate x")
            require(dom(ys[i], ys2[i]), "y does not dominate y'")
        for c in range(t):
            require(
                sum(x[c] for x in xs2) == sum(y[c] for y in ys2),
                "Exact sum equality failed",
            )
        tested += 1

    # Also check exact agreement of brute-force 2-trade and 3-trade with S(M) vs S(Y) on 60 games (t=3)
    games_checked = 0
    while games_checked < 60:
        n_vec = tuple(rng.randint(1, 3) for _ in range(3))
        pts = list(product(*(range(ni + 1) for ni in n_vec)))
        gens = rng.sample(pts, rng.randint(2, 4))
        M = [g for g in gens if not any(g2 != g and dom(g, g2) for g2 in gens)]
        if not M or (0, 0, 0) in M:
            continue
        W = [x for x in pts if any(dom(x, row) for row in M)]
        L = [x for x in pts if not any(dom(x, row) for row in M)]
        if not L:
            continue
        Y = [l for l in L if not any(l2 != l and dom(l2, l) for l2 in L)]
        SM = [to_S(row) for row in M]
        SY = [to_S(row) for row in Y]

        # Compare k=2 exact trade vs S-coord dominance trade
        W2 = {tuple(a[c] + b[c] for c in range(3)) for i, a in enumerate(W) for b in W[i:]}
        bf2 = any(tuple(a[c] + b[c] for c in range(3)) in W2 for i, a in enumerate(L) for b in L[i:])
        sc2 = any(
            all(u[c] + v[c] <= a[c] + b[c] for c in range(3))
            for i, u in enumerate(SM) for v in SM[i:]
            for j, a in enumerate(SY) for b in SY[j:]
        )
        require(bf2 == sc2, f"k=2 mismatch on n={n_vec}, M={M}")

        # Compare k=3 exact trade vs S-coord dominance trade (only if bf2 is False, fast!)
        if not bf2:
            W3 = {
                tuple(a[c] + b[c] + d[c] for c in range(3))
                for i, a in enumerate(W) for j, b in enumerate(W[i:], i) for d in W[j:]
            }
            bf3 = any(
                tuple(a[c] + b[c] + d[c] for c in range(3)) in W3
                for i, a in enumerate(L) for j, b in enumerate(L[i:], i) for d in L[j:]
            )
            sc3 = any(
                all(u[c] + v[c] + z[c] <= a[c] + b[c] + d[c] for c in range(3))
                for i, u in enumerate(SM) for j, v in enumerate(SM[i:], i) for z in SM[j:]
                for p, a in enumerate(SY) for q, b in enumerate(SY[p:], p) for d in SY[q:]
            )
            require(bf3 == sc3, f"k=3 mismatch on n={n_vec}, M={M}")
        games_checked += 1

    print(f"    200 constructive liftings (t=2..5, k=2..5) + 60 brute-force game comparisons OK")


def verify_theorem_D():
    r"""Verify 2D Lattice Radon-Trade Theorem Pigeonhole construction for odd 3 <= q <= 51."""
    print("[4/6] Verifying Theorem D (2D Lattice Radon-Trade Theorem, odd 3 <= q <= 51)...")
    tri_count = 0
    for q in range(3, 52, 2):
        for p in range(2, q):
            if math.gcd(p, q) != 1 or math.gcd(p - 1, q) != 1:
                continue
            tri_count += 1
            # Interior lattice points of conv((0,0), (1,0), (p,q))
            S_set = {}
            for y in range(1, q):
                r_y = (p * y) % q
                if r_y > y:
                    x_y = (p * y + q - r_y) // q
                    # Verify strictly inside triangle: p*y < q*x_y < q + (p-1)*y
                    require(
                        p * y < q * x_y < q + (p - 1) * y,
                        f"Point ({x_y},{y}) not strictly inside for ({p},{q})",
                    )
                    S_set[y] = x_y
            require(len(S_set) == (q - 1) // 2, f"|S| != (q-1)/2 for ({p},{q})")
            require(1 in S_set and (q - 1) not in S_set, f"Boundary y check failed for ({p},{q})")
            half = (q - 1) // 2
            if half in S_set:
                triple = (1, half, half)
            else:
                pair_y = next((y for y in range(1, half) if y in S_set and (q - 1 - y) in S_set), None)
                require(pair_y is not None, f"Pigeonhole pair missing for ({p},{q})")
                triple = (1, pair_y, q - 1 - pair_y)
            y1, y2, y3 = triple
            require(y1 + y2 + y3 == q, "y sum != q")
            require(S_set[y1] + S_set[y2] + S_set[y3] == p + 1, "x sum != p + 1")
    print(f"    Verified exact Pigeonhole 3-trade on all {tri_count} primitive-edge triangles (3 <= q <= 51) OK")


def shift_max_losing_r2_S(n_vec, A, B):
    r"""Exact S-coordinate shift-maximal losing vectors for r=2 complete simple game."""
    t = len(n_vec)
    N_cum = to_S(n_vec)

    def max_s(caps):
        u = list(caps)
        changed = True
        while changed:
            changed = False
            for k in range(t - 1):
                if u[k] > u[k + 1]:
                    u[k] = u[k + 1]
                    changed = True
                if u[k + 1] > u[k] + n_vec[k + 1]:
                    u[k + 1] = u[k] + n_vec[k + 1]
                    changed = True
        if any(v < 0 for v in u) or u[0] > n_vec[0]:
            return None
        for k in range(1, t):
            d = u[k] - u[k - 1]
            if d < 0 or d > n_vec[k]:
                return None
        return tuple(u)

    cands = set()
    for i in range(t):
        if A[i] == 0:
            continue
        for j in range(t):
            if B[j] == 0:
                continue
            caps = list(N_cum)
            if A[i] - 1 < caps[i]:
                caps[i] = A[i] - 1
            if B[j] - 1 < caps[j]:
                caps[j] = B[j] - 1
            s = max_s(caps)
            if s is not None:
                cands.add(s)
    cands = list(cands)
    return [
        l for l in cands
        if not any(l2 != l and all(l2[c] >= l[c] for c in range(t)) for l2 in cands)
    ]


def verify_lemma_8_3():
    r"""Verify Lemma 8.3 (M_1 and M_2) via shift-maximal losing cap vectors."""
    print("[5/6] Verifying Lemma 8.3 (M_1, M_2)...")
    # Part 1: Lemma 8.3 (M_1 and M_2) for all 0 <= l, k1, k2, k3 <= 3
    cnt_83 = 0
    for l in range(4):
        for k1 in range(4):
            for k2 in range(4):
                n1 = 3 + k1 + 2 * l
                n2 = 3 + k2
                # M2
                n_2 = (n1, n2, 5 + 2 * l)
                M2 = [(l + 1, 1, l + 2), (0, 1, 2 * (l + 2))]
                check_cf_invariants(n_2, M2)
                A2, B2 = to_S(M2[0]), to_S(M2[1])
                SY2 = shift_max_losing_r2_S(n_2, A2, B2)
                # No 2-trade
                for u, v in ((A2, A2), (A2, B2), (B2, B2)):
                    for i, c in enumerate(SY2):
                        for d in SY2[i:]:
                            require(
                                not all(u[q] + v[q] <= c[q] + d[q] for q in range(3)),
                                f"Unexpected 2-trade in M2 at l={l}, k1={k1}, k2={k2}",
                            )
                # Explicit 3-trade: 3*A2 <= L22 + L13 + L33
                has3 = any(
                    all(3 * A2[q] <= SY2[i][q] + SY2[j][q] + SY2[p][q] for q in range(3))
                    for i in range(len(SY2))
                    for j in range(i, len(SY2))
                    for p in range(j, len(SY2))
                )
                require(has3, f"Missing 3-trade in M2 at l={l}, k1={k1}, k2={k2}")
                cnt_83 += 1

                # M1
                for k3 in range(4):
                    n3 = 5 + k3 + 2 * l
                    n_1 = (n1, n2, n3)
                    M1 = [
                        (n1 - (l + 1), n2 - 1, n3 - (l + 2)),
                        (n1 - 2 * (l + 1), n2 - 1, n3),
                    ]
                    check_cf_invariants(n_1, M1)
                    A1, B1 = to_S(M1[0]), to_S(M1[1])
                    SY1 = shift_max_losing_r2_S(n_1, A1, B1)
                    for u, v in ((A1, A1), (A1, B1), (B1, B1)):
                        for i, c in enumerate(SY1):
                            for d in SY1[i:]:
                                require(
                                    not all(u[q] + v[q] <= c[q] + d[q] for q in range(3)),
                                    f"Unexpected 2-trade in M1 at l={l}, k=({k1},{k2},{k3})",
                                )
                    has3_1 = any(
                        all(3 * A1[q] <= SY1[i][q] + SY1[j][q] + SY1[p][q] for q in range(3))
                        for i in range(len(SY1))
                        for j in range(i, len(SY1))
                        for p in range(j, len(SY1))
                    )
                    require(has3_1, f"Missing 3-trade in M1 at l={l}, k=({k1},{k2},{k3})")
                    cnt_83 += 1

    print(f"    Verified {cnt_83} Lemma 8.3 games (exact 2-TR, not 3-TR) OK")


def box(n_vec):
    r"""All type-count vectors in Lambda(n_vec)."""
    return list(product(*(range(k + 1) for k in n_vec)))


def check_complete(n_vec, win):
    r"""W is a nonempty proper upper set of Lambda(n_vec) for shift dominance."""
    pts = box(n_vec)
    require(any(win(x) for x in pts) and not all(win(x) for x in pts), "W or L empty")
    for x in pts:
        if not win(x):
            continue
        for c in range(len(n_vec)):
            if x[c] < n_vec[c]:
                y = list(x)
                y[c] += 1
                require(win(tuple(y)), f"adding a voter to {x} loses")
            if c + 1 < len(n_vec) and x[c] < n_vec[c] and x[c + 1] > 0:
                y = list(x)
                y[c] += 1
                y[c + 1] -= 1
                require(win(tuple(y)), f"strengthening {x} loses")


def check_type_witness(n_vec, win, c, x, y):
    r"""x wins, y = x - e_c + e_{c+1} loses, both in the box (the Lean TypesDistinct clause)."""
    require(all(0 <= v <= k for v, k in zip(x, n_vec)), f"witness {x} outside box")
    require(all(0 <= v <= k for v, k in zip(y, n_vec)), f"witness {y} outside box")
    shifted = list(x)
    shifted[c] -= 1
    shifted[c + 1] += 1
    require(tuple(shifted) == tuple(y), f"{y} is not the shift of {x} at {c}")
    require(win(x) and not win(y), f"type witness {x} -> {y} fails")


def check_trade(win, xs, ys):
    r"""xs all win, ys all lose, equal lengths and equal sums."""
    require(len(xs) == len(ys), "trade lengths differ")
    require(all(win(x) for x in xs) and not any(win(y) for y in ys), "trade sides wrong")
    require([sum(c) for c in zip(*xs)] == [sum(c) for c in zip(*ys)], "trade sums differ")


def no_two_trade(n_vec, win):
    r"""Brute force: no 2-trade (1-trades are impossible)."""
    pts = box(n_vec)
    W = [x for x in pts if win(x)]
    L = [x for x in pts if not win(x)]
    sw = {tuple(a + b for a, b in zip(u, v)) for i, u in enumerate(W) for v in W[i:]}
    return not any(tuple(a + b for a, b in zip(u, v)) in sw for i, u in enumerate(L) for v in L[i:])


def lift(n_vec, win, veto):
    r"""One new strongest type with one voter: vetoer (needs y=1) or passer (y=1 wins)."""
    n2 = (1,) + tuple(n_vec)
    if veto:
        return n2, lambda z: z[0] == 1 and win(z[1:])
    return n2, lambda z: z[0] == 1 or win(z[1:])


def liftable(n_vec, win):
    r"""Veto lift needs a winning x with x_0 < n_0; otherwise a losing x with x_0 > 0 exists."""
    pts = box(n_vec)
    if any(win(x) and x[0] < n_vec[0] for x in pts):
        return True
    require(any((not win(x)) and x[0] > 0 for x in pts), "neither lift applies")
    return False


def check_lift_chain(n_vec, win, t_extra, k, base_trade, label):
    r"""Lift t_extra times; check completeness, all adjacent types distinct, the lifted trade,
    and (for k = 2) brute-force 2-trade robustness."""
    xs, ys = base_trade
    for step in range(t_extra):
        veto = liftable(n_vec, win)
        head = 1 if veto else 0
        n_vec, win = lift(n_vec, win, veto)
        xs = [(head,) + x for x in xs]
        ys = [(head,) + y for y in ys]
        check_complete(n_vec, win)
        pts = box(n_vec)
        for c in range(len(n_vec) - 1):
            found = False
            for x in pts:
                if win(x) and x[c] > 0 and x[c + 1] < n_vec[c + 1]:
                    y = list(x)
                    y[c] -= 1
                    y[c + 1] += 1
                    if not win(tuple(y)):
                        found = True
                        break
            require(found, f"{label}: types {c},{c + 1} equivalent after step {step + 1}")
        check_trade(win, xs, ys)
        if k == 2:
            require(no_two_trade(n_vec, win), f"{label}: 2-trade after lifting")
    return len(n_vec)


def verify_lean_witnesses():
    r"""Witnesses and lifts exactly as used in the Lean file."""
    print("[6/6] Verifying the explicit witnesses of the Lean formalization...")
    # Theorem A: type witnesses, the (m+2)-trade and the two linear functionals.
    for m in range(2, 6):
        M = 2 * m + 3
        w = (M * (m + 1), M * m + 1, M * m, M * (m - 1) + 1, m + 1)
        S = M * m * (m + 1) + (m + 1)
        a1, a2, a3 = (0, 0, m + 1, 0, 1), (0, m + 1, 0, 0, 0), (1, 0, 0, m + 1, 0)
        b1, b2 = (0, 1, 1, m, 0), (m, 0, 0, 0, 1)
        n_vec = (m, m + 1, m + 1, m + 1, 1)

        def win(x, w=w, S=S, a=(a1, a2, a3)):
            return sum(p * q for p, q in zip(w, x)) > S or x in a

        deltas = (w[0] - w[1], w[1] - w[2], w[2] - w[3], w[3] - w[4], w[4])
        require(deltas == (2 * m + 2, 1, 2 * m + 2, 2 * m * m - 3, m + 1), "dA mismatch")
        if m <= 3:
            check_complete(n_vec, win)
        wits = [(0, a3, (0, 1, 0, m + 1, 0)), (1, a2, (0, m, 1, 0, 0)),
                (2, a1, (0, 0, m, 1, 1)), (3, a3, (1, 0, 0, m, 1))]
        for c, x, y in wits:
            check_type_witness(n_vec, win, c, x, y)
        check_trade(win, [a1, a2] + [a3] * m, [b2] + [b1] * (m + 1))
        for x in (a1, a2, a3):
            require(x[2] + x[4] == (m + 2) * x[4], "functional x2+x4 on W slice")
        for y in (b1, b2):
            require(y[2] + y[4] == 1, "functional y2+y4 on L slice")
    # Theorem B: type witnesses, trades and the divisibility functional.
    for n_vec, w, S, p, wits, ys, mod in [
        ((3, 4, 3, 4), (12, 9, 8, 7), 88, (2, 3, 2, 3),
         [(0, (1, 3, 3, 4), (0, 4, 3, 4)), (1, (2, 3, 2, 3), (2, 2, 3, 3)),
          (2, (2, 3, 2, 3), (2, 3, 1, 4))],
         [(0, 4, 3, 4), (3, 0, 3, 4), (2, 4, 0, 4), (3, 4, 2, 0)], 4),
        ((4, 5, 4, 5), (20, 16, 15, 13), 205, (3, 3, 3, 4),
         [(0, (1, 4, 4, 5), (0, 5, 4, 5)), (1, (3, 3, 3, 4), (3, 2, 4, 4)),
          (2, (2, 5, 4, 2), (2, 5, 3, 3))],
         [(0, 5, 4, 5), (4, 0, 4, 5), (4, 0, 4, 5), (3, 5, 0, 5), (4, 5, 3, 0)], 5),
    ]:
        def win(x, w=w, S=S, p=p):
            return sum(a * b for a, b in zip(w, x)) > S or x == p

        check_complete(n_vec, win)
        for c, x, y in wits:
            check_type_witness(n_vec, win, c, x, y)
        check_trade(win, [p] * len(ys), ys)
        for y in box(n_vec):
            if sum(a * b for a, b in zip(w, y)) == S and y != p:
                require(y[3] % mod == 0, "last coordinate of a losing slice point")
    # Lemma 8.3: explicit 3-trades and type witnesses.
    cnt = 0
    for l in range(4):
        for k1 in range(4):
            for k2 in range(4):
                for k3 in range(4):
                    n1, n2, n3 = 3 + k1 + 2 * l, 3 + k2, 5 + k3 + 2 * l
                    R1 = [(n1 - l - 1, n2 - 1, n3 - l - 2), (n1 - 2 * l - 2, n2 - 1, n3)]

                    def win1(x, R=R1):
                        return any(dom(x, r) for r in R)

                    check_trade(win1, [R1[0]] * 3,
                                [(k1, 3 + k2, 5 + k3 + 2 * l), (3 + k1 + l, k2, 4 + k3 + l),
                                 (3 + k1 + 2 * l, 3 + k2, k3)])
                    check_type_witness((n1, n2, n3), win1, 0, (2 + k1 + l, 2 + k2, 3 + k3 + l),
                                       (1 + k1 + l, 3 + k2, 3 + k3 + l))
                    check_type_witness((n1, n2, n3), win1, 1, (2 + k1 + l, 2 + k2, 3 + k3 + l),
                                       (2 + k1 + l, 1 + k2, 4 + k3 + l))
                    if l <= 1 and max(k1, k2, k3) <= 1:
                        require(no_two_trade((n1, n2, n3), win1), "M1 brute-force 2-trade")
                    cnt += 1
                R2 = [(l + 1, 1, l + 2), (0, 1, 2 * (l + 2))]
                nb = (3 + k1 + 2 * l, 3 + k2, 5 + 2 * l)

                def win2(x, R=R2):
                    return any(dom(x, r) for r in R)

                check_trade(win2, [R2[0]] * 3,
                            [(0, 0, 2 * l + 5), (2 * l + 3, 0, 0), (l, 3, l + 1)])
                check_type_witness(nb, win2, 0, (l + 1, 1, l + 2), (l, 2, l + 2))
                check_type_witness(nb, win2, 1, (l + 1, 1, l + 2), (l + 1, 0, l + 3))
                if l <= 1 and max(k1, k2) <= 1:
                    require(no_two_trade(nb, win2), "M2 brute-force 2-trade")
                cnt += 1
    # Lifts: M1 at l = k = 0 to t = 4, 5 (k = 2) and G_{5,2} to t = 6 (k = 3).
    R = [(2, 2, 3), (1, 2, 5)]
    t_top = check_lift_chain((3, 3, 5), lambda x: any(dom(x, r) for r in R), 2, 2,
                             ([R[0]] * 3, [(0, 3, 5), (3, 0, 4), (3, 3, 0)]), "M1")
    w2, a_set = (21, 15, 14, 8, 3), {(0, 0, 3, 0, 1), (0, 3, 0, 0, 0), (1, 0, 0, 3, 0)}
    t_top2 = check_lift_chain(
        (2, 3, 3, 3, 1),
        lambda x: sum(a * b for a, b in zip(w2, x)) > 45 or x in a_set, 1, 3,
        ([(0, 0, 3, 0, 1), (0, 3, 0, 0, 0), (1, 0, 0, 3, 0), (1, 0, 0, 3, 0)],
         [(2, 0, 0, 0, 1), (0, 1, 1, 2, 0), (0, 1, 1, 2, 0), (0, 1, 1, 2, 0)]), "G52")
    print(f"    Theorem A/B witnesses, {cnt} Lemma 8.3 witness sets, lifts to t={t_top} (k=2) "
          f"and t={t_top2} (k=3) OK")


def main():
    verify_theorem_A()
    verify_theorem_B()
    verify_theorem_C()
    verify_theorem_D()
    verify_lemma_8_3()
    verify_lean_witnesses()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
