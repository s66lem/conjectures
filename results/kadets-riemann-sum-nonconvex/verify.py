r"""Exact stdlib-only verifier for the counterexample to Kadets-Kadets (1997) /
Rodriguez (2016) Problem 3.3 (arXiv:1607.07787v1, ARXM-30107):
  "Is the set I(f) convex for any bounded function f: [0,1] -> c_0?"

Answer: NO. The explicit bounded (norm <= 1), Borel-measurable, Bochner-integrable,
c_00-valued function f: [0,1] -> c_0 has Riemann-sum limit set
    I(f) = [0, e_1] U [0, e_2].

This script verifies in exact rational (Fraction) arithmetic:
  1. The full interleaved exponent schedule n_r = (2r + 4)^2, m_r = (2r + 5)^2
     (0-indexed: (2r + 6)^2, (2r + 7)^2), cardinality bounds, and the quantitative
     midpoint gap > 1/17.
  2. Exact Riemann-sum cancellation S(f, P_r^(alpha)) = alpha * e_1 and
     S(f, Q_r^(beta)) = beta * e_2 on dyadic partitions.
  3. Constructive witness verification (Case 1 and Case 2) on adversarial and
     randomized multi-level tagged partitions.
  4. The c_0 tail-stability inequality on lifted dyadic subsets.
"""

from fractions import Fraction
import math
import random


def require(condition, message):
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


def dyadic_level_set(exp_n):
    r"""Return exact Fraction points of {(2j - 1) / 2^exp_n : 1 <= j <= 2^(exp_n - 1)}."""
    denom = 1 << exp_n
    half = 1 << (exp_n - 1)
    return [Fraction(2 * j - 1, denom) for j in range(1, half + 1)]


def exact_dyadic_exponent(x):
    r"""If x in (0, 1) has denominator a power of 2 in lowest terms, return k with denom = 2^k; else None."""
    if x <= 0 or x >= 1:
        return None
    d = x.denominator
    if d >= 2 and (d & (d - 1)) == 0:
        return d.bit_length() - 1
    return None


def verify_full_schedule():
    r"""Verify exact arithmetic properties of n_r = (2r + 4)^2, m_r = (2r + 5)^2 (r >= 1)."""
    prev_m = 0
    sum_A = 0
    sum_B = 0
    for r in range(1, 201):
        nr = (2 * r + 4) ** 2
        mr = (2 * r + 5) ** 2
        n_next = (2 * (r + 1) + 4) ** 2
        # Verify alignment with 0-indexed Lean definitions (2*(r-1)+6)^2 and (2*(r-1)+7)^2
        require(nr == (2 * (r - 1) + 6) ** 2, f"0-indexed nExp mismatch at r={r}")
        require(mr == (2 * (r - 1) + 7) ** 2, f"0-indexed mExp mismatch at r={r}")
        require(nr > prev_m, f"Interleaving violated at r={r}")
        require(mr > nr, f"mr <= nr at r={r}")
        gap_ab = mr - nr
        gap_ba = n_next - mr
        require(gap_ab == 4 * r + 9 and gap_ab >= 13, f"Bad gap_ab at r={r}")
        require(gap_ba == 4 * r + 11 and gap_ba >= 15, f"Bad gap_ba at r={r}")

        if r <= 12:
            sum_A += 1 << (nr - 1)
            sum_B += 1 << (mr - 1)
            require(sum_A < (1 << nr), f"sum_A bound failed at r={r}")
            require(sum_B < (1 << mr), f"sum_B bound failed at r={r}")

        err_case1 = Fraction(1, 1 << (gap_ab - 2))
        err_case2 = Fraction(1, 1 << (gap_ba - 2))
        require(err_case1 <= Fraction(1, 2048), f"Case 1 error bound failed at r={r}")
        require(err_case2 <= Fraction(1, 8192), f"Case 2 error bound failed at r={r}")

        # Quantitative lower bound for (e_1 + e_2) / 2 with eta >= 49/100
        eta = Fraction(49, 100)
        lb1 = (eta * Fraction(1, 2)) * (eta * Fraction(1, 2) - err_case1)
        lb2 = (eta * Fraction(1, 2)) * (eta * Fraction(1, 2) - err_case2)
        require(lb1 > Fraction(1, 17), f"Case 1 quantitative lower bound failed at r={r}")
        require(lb2 > Fraction(1, 17), f"Case 2 quantitative lower bound failed at r={r}")
        prev_m = mr

    # Verify exact closed-form midpoint gap
    exact_gap = Fraction(49, 200) * (Fraction(49, 200) - Fraction(1, 2048))
    require(exact_gap == Fraction(613431, 10240000), f"Unexpected exact gap: {exact_gap}")
    require(exact_gap > Fraction(1, 17), "Exact midpoint gap did not exceed 1/17")


class FiniteScaleModel:
    r"""Exact rational oracle for f: [0, 1] -> c_0 on a finite prefix of interleaved levels."""

    def __init__(self, n_exps, m_exps):
        require(len(n_exps) == len(m_exps) and len(n_exps) >= 2, "Need >= 2 paired levels")
        self.n_exps = list(n_exps)
        self.m_exps = list(m_exps)
        self.n_to_r = {e: idx + 1 for idx, e in enumerate(self.n_exps)}
        self.m_to_s = {e: idx + 1 for idx, e in enumerate(self.m_exps)}
        all_exps = []
        for nr, mr in zip(self.n_exps, self.m_exps):
            require(mr > nr, "Require mr > nr")
            all_exps.extend([nr, mr])
        for i in range(len(all_exps) - 1):
            require(all_exps[i] < all_exps[i + 1], "Exponents must strictly interleave")

    def classify_tag(self, xi):
        r"""Return ('A', r), ('B', s), or ('C', 0) for an exact Fraction tag xi in [0, 1]."""
        e = exact_dyadic_exponent(xi)
        if e is None:
            return ("C", 0)
        if e in self.n_to_r:
            return ("A", self.n_to_r[e])
        if e in self.m_to_s:
            return ("B", self.m_to_s[e])
        return ("C", 0)

    def coord_value(self, xi, kind, k, D_set):
        r"""Compute coordinate f_(kind, k, D)(xi) for kind in {'A', 'B'}, k >= 1."""
        cls, idx = self.classify_tag(xi)
        if cls != kind:
            return Fraction(0)
        exp_val = self.n_exps[idx - 1] if kind == "A" else self.m_exps[idx - 1]
        if k >= exp_val:
            return Fraction(0)
        cell = math.floor(xi * (1 << k))
        require(0 <= cell < (1 << k), "Cell index out of range")
        lam_D = Fraction(len(D_set), 1 << k)
        ind = Fraction(1) if cell in D_set else Fraction(0)
        val = ind - lam_D
        require(Fraction(-1) <= val <= Fraction(1), "Coordinate exceeded unit norm")
        return val

    def riemann_e1_e2(self, partition):
        r"""Compute exact (S_1, S_2) for a tagged partition [(a_j, b_j, xi_j)]."""
        s1 = Fraction(0)
        s2 = Fraction(0)
        for a, b, xi in partition:
            cls, _ = self.classify_tag(xi)
            length = b - a
            if cls == "A":
                s1 += length
            elif cls == "B":
                s2 += length
        return s1, s2

    def riemann_coord(self, partition, kind, k, D_set):
        total = Fraction(0)
        for a, b, xi in partition:
            total += (b - a) * self.coord_value(xi, kind, k, D_set)
        return total


def validate_partition(partition):
    r"""Check that partition is a valid tagged partition of [0, 1] with positive-length intervals."""
    require(len(partition) >= 1, "Empty partition")
    require(partition[0][0] == Fraction(0), "Partition must start at 0")
    require(partition[-1][1] == Fraction(1), "Partition must end at 1")
    for j, (a, b, xi) in enumerate(partition):
        require(a < b, f"Non-positive interval at index {j}")
        require(a <= xi <= b, f"Tag {xi} outside [{a}, {b}]")
        if j > 0:
            require(partition[j - 1][1] == a, f"Discontinuity at index {j}")


def build_scaled_dyadic_partition(exp_val, alpha):
    r"""Build P_r^(alpha) witnessing alpha * e_1 (or alpha * e_2) in I(f)."""
    require(Fraction(0) <= alpha <= Fraction(1), "alpha out of [0, 1]")
    m = 1 << (exp_val - 1)
    h = Fraction(1, m)
    part = []
    if alpha == 0:
        for j in range(m):
            a = Fraction(j, m)
            b = Fraction(j + 1, m)
            tag = a + h * Fraction(1, 3)
            require(exact_dyadic_exponent(tag) is None, "Tag unexpectedly dyadic")
            part.append((a, b, tag))
        return part
    if alpha == 1:
        for j in range(m):
            a = Fraction(j, m)
            b = Fraction(j + 1, m)
            xi = Fraction(2 * j + 1, 2 * m)
            part.append((a, b, xi))
        return part
    half_alpha = alpha * Fraction(1, 2)
    for j in range(m):
        a = Fraction(j, m)
        b = Fraction(j + 1, m)
        xi = Fraction(2 * j + 1, 2 * m)
        c1 = xi - half_alpha * h
        c2 = xi + half_alpha * h
        t_left = a + (c1 - a) * Fraction(1, 3)
        if exact_dyadic_exponent(t_left) is not None:
            t_left = a + (c1 - a) * Fraction(1, 5)
        t_right = c2 + (b - c2) * Fraction(1, 3)
        if exact_dyadic_exponent(t_right) is not None:
            t_right = c2 + (b - c2) * Fraction(1, 5)
        require(exact_dyadic_exponent(t_left) is None, "Left tag unexpectedly dyadic")
        require(exact_dyadic_exponent(t_right) is None, "Right tag unexpectedly dyadic")
        part.append((a, c1, t_left))
        part.append((c1, c2, xi))
        part.append((c2, b, t_right))
    return part


def verify_positive_membership():
    r"""Verify S(f, P_r^(alpha)) = alpha * e_1 and S(f, Q_r^(beta)) = beta * e_2 exactly."""
    model = FiniteScaleModel([2, 7], [5, 10])
    alphas = [Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1)]
    rng = random.Random(20261130)

    for r_idx, nr in enumerate(model.n_exps, start=1):
        for alpha in alphas:
            part = build_scaled_dyadic_partition(nr, alpha)
            validate_partition(part)
            s1, s2 = model.riemann_e1_e2(part)
            require(s1 == alpha, f"Expected S_1={alpha}, got {s1}")
            require(s2 == 0, f"Expected S_2=0, got {s2}")

            for k in range(1, min(nr + 2, 9)):
                num_cells = 1 << k
                if k <= 3:
                    for mask in range(1 << num_cells):
                        D_set = frozenset(i for i in range(num_cells) if (mask >> i) & 1)
                        val_a = model.riemann_coord(part, "A", k, D_set)
                        val_b = model.riemann_coord(part, "B", k, D_set)
                        require(val_a == 0, f"Nonzero (A,{k},D)={val_a} on P_{r_idx}^({alpha})")
                        require(val_b == 0, f"Nonzero (B,{k},D)={val_b} on P_{r_idx}^({alpha})")
                else:
                    test_sets = [
                        frozenset(range(0, num_cells, 2)),
                        frozenset(range(1, num_cells, 2)),
                        frozenset(range(num_cells // 2)),
                        frozenset([0]),
                        frozenset([num_cells - 1]),
                    ]
                    for _ in range(25):
                        test_sets.append(frozenset(i for i in range(num_cells) if rng.random() < 0.5))
                    for D_set in test_sets:
                        val_a = model.riemann_coord(part, "A", k, D_set)
                        val_b = model.riemann_coord(part, "B", k, D_set)
                        require(val_a == 0, f"Nonzero (A,{k},D)={val_a} on P_{r_idx}^({alpha})")
                        require(val_b == 0, f"Nonzero (B,{k},D)={val_b} on P_{r_idx}^({alpha})")

    for beta in alphas:
        part = build_scaled_dyadic_partition(model.m_exps[0], beta)
        validate_partition(part)
        s1, s2 = model.riemann_e1_e2(part)
        require(s1 == 0 and s2 == beta, f"Expected (0, {beta}), got ({s1}, {s2})")
        for k in range(1, 7):
            num_cells = 1 << k
            D_set = frozenset(range(0, num_cells, 2))
            require(model.riemann_coord(part, "A", k, D_set) == 0, "Nonzero A coord on Q")
            require(model.riemann_coord(part, "B", k, D_set) == 0, "Nonzero B coord on Q")


def merge_closed_intervals(intervals):
    r"""Merge closed intervals [(a, b)] with a < b into sorted pairwise-disjoint closed intervals."""
    if not intervals:
        return []
    pts = sorted(intervals)
    merged = [pts[0]]
    for a, b in pts[1:]:
        pa, pb = merged[-1]
        if a <= pb:
            merged[-1] = (pa, b if b > pb else pb)
        else:
            merged.append((a, b))
    return merged


def construct_and_check_witness(model, partition):
    r"""Run the constructive Case 1 / Case 2 witness algorithm and check every bound."""
    validate_partition(partition)
    num_levels = len(model.n_exps)
    alpha_vec = [Fraction(0)] * num_levels
    beta_vec = [Fraction(0)] * num_levels
    intervals_A = [[] for _ in range(num_levels)]
    intervals_B = [[] for _ in range(num_levels)]

    for a, b, xi in partition:
        cls, idx = model.classify_tag(xi)
        if cls == "A":
            alpha_vec[idx - 1] += b - a
            intervals_A[idx - 1].append((a, b, xi))
        elif cls == "B":
            beta_vec[idx - 1] += b - a
            intervals_B[idx - 1].append((a, b, xi))

    lam_A = sum(alpha_vec, Fraction(0))
    lam_B = sum(beta_vec, Fraction(0))
    eta = lam_A if lam_A < lam_B else lam_B
    require(eta > 0, "Partition must have positive mass on both A and B")
    thresh = eta * Fraction(1, 2)

    acc = Fraction(0)
    r0 = None
    for idx, val in enumerate(alpha_vec, start=1):
        acc += val
        if acc >= thresh:
            r0 = idx
            break
    acc = Fraction(0)
    s0 = None
    for idx, val in enumerate(beta_vec, start=1):
        acc += val
        if acc >= thresh:
            s0 = idx
            break
    require(r0 is not None and s0 is not None, "Threshold index must exist")

    if r0 <= s0:
        r_star = r0
        U_raw = [(a, b) for r in range(r_star) for (a, b, _) in intervals_A[r]]
        V_full = [(a, b, xi) for s in range(r_star - 1, num_levels) for (a, b, xi) in intervals_B[s]]
        U_comp = merge_closed_intervals(U_raw)
        lam_U = sum((b - a for a, b in U_comp), Fraction(0))
        lam_V = sum((b - a for a, b, _ in V_full), Fraction(0))
        n_rstar = model.n_exps[r_star - 1]
        m_rstar = model.m_exps[r_star - 1]
        max_pts_U = sum(1 << (model.n_exps[r] - 1) for r in range(r_star))
        require(len(U_comp) <= max_pts_U < (1 << n_rstar), "Component count bound failed in Case 1")
        k = m_rstar - 1
        gap = m_rstar - n_rstar
        kind = "B"
    else:
        s_star = s0
        require(s_star < num_levels, "Need level s_star + 1 in finite model")
        U_raw = [(a, b) for s in range(s_star) for (a, b, _) in intervals_B[s]]
        V_full = [(a, b, xi) for r in range(s_star, num_levels) for (a, b, xi) in intervals_A[r]]
        U_comp = merge_closed_intervals(U_raw)
        lam_U = sum((b - a for a, b in U_comp), Fraction(0))
        lam_V = sum((b - a for a, b, _ in V_full), Fraction(0))
        m_sstar = model.m_exps[s_star - 1]
        n_next = model.n_exps[s_star]
        max_pts_U = sum(1 << (model.m_exps[s] - 1) for s in range(s_star))
        require(len(U_comp) <= max_pts_U < (1 << m_sstar), "Component count bound failed in Case 2")
        k = n_next - 1
        gap = n_next - m_sstar
        kind = "A"

    require(lam_U >= thresh, "lam(U) < thresh")
    require(lam_V > thresh, "lam(V) <= thresh")

    two_k = 1 << k
    J_out = set()
    for a_l, b_l in U_comp:
        p_l = math.floor(two_k * a_l) + 1
        q_l = math.ceil(two_k * b_l) - 1
        for i in range(p_l, q_l):
            left_ep = Fraction(i, two_k)
            right_ep = Fraction(i + 1, two_k)
            require(a_l < left_ep and right_ep < b_l, "Dyadic cell not strictly inside open component")
            J_out.add(i)

    D_set = frozenset(i for i in range(two_k) if i not in J_out)
    lam_D_out = Fraction(len(J_out), two_k)

    N_comp = len(U_comp)
    require(lam_D_out >= lam_U - Fraction(2 * N_comp, two_k), "Dyadic inner bound violated")
    require(lam_D_out > lam_U - Fraction(1, 1 << (gap - 2)), "Strict exponential error bound violated")

    for a_j, b_j, xi_j in V_full:
        for a_l, b_l in U_comp:
            require(b_j <= a_l or a_j >= b_l, "V interval overlapped interior of U")
        cell = math.floor(xi_j * two_k)
        require(cell in D_set, f"Tag {xi_j} unexpectedly landed in D_out")

    s_val = model.riemann_coord(partition, kind, k, D_set)
    expected = lam_V * lam_D_out
    require(s_val == expected, f"Identity failed: S={s_val} != lam(V)*lam(D_out)={expected}")
    theo_lb = lam_V * (lam_U - Fraction(1, 1 << (gap - 2)))
    require(s_val > theo_lb, "Strict theoretical lower bound failed")
    return kind, k, s_val, theo_lb


def verify_adversarial_partitions():
    r"""Test constructive witness bounds on adversarial and randomized multi-level partitions."""
    model = FiniteScaleModel([2, 12], [7, 17])
    A1 = dyadic_level_set(2)
    B1 = dyadic_level_set(7)

    # Test 1: Endpoint-sharing partition (adjacent intervals share tag 1/4 in A1)
    p1 = [
        (Fraction(0), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
    ]
    for j in range(32, 64):
        p1.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    kind, k, val, lb = construct_and_check_witness(model, p1)
    require(kind == "B" and k == 6 and val > Fraction(1, 8), f"Test 1 unexpected: {(kind, k, val, lb)}")

    # Test 2: High-frequency alternation between A1 and B1
    p2 = []
    for j in range(0, 8):
        p2.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    p2.append((Fraction(1, 8), Fraction(3, 8), Fraction(1, 4)))
    for j in range(24, 40):
        p2.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    p2.append((Fraction(5, 8), Fraction(7, 8), Fraction(3, 4)))
    for j in range(56, 64):
        p2.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    kind, k, val, lb = construct_and_check_witness(model, p2)
    require(kind == "B" and k == 6 and val > Fraction(1, 16), f"Test 2 unexpected: {(kind, k, val, lb)}")

    # Test 3: Case 2 trigger (s0 = 1 < r0 = 2, active kind = A at k = 11)
    p3 = []
    for j in range(0, 8):
        p3.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    p3.append((Fraction(1, 8), Fraction(1, 4), Fraction(1, 4)))
    for j in range(16, 40):
        p3.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    for j in range(1280, 2048):
        p3.append((Fraction(j, 2048), Fraction(j + 1, 2048), Fraction(2 * j + 1, 4096)))
    kind, k, val, lb = construct_and_check_witness(model, p3)
    require(kind == "A" and k == 11 and val > Fraction(1, 16), f"Test 3 unexpected: {(kind, k, val, lb)}")

    # Test 4: Boundary-hugging tags sitting directly on shared endpoints between U and V
    p4 = [
        (Fraction(0), Fraction(31, 128), Fraction(31, 128)),
        (Fraction(31, 128), Fraction(63, 128), Fraction(1, 4)),
        (Fraction(63, 128), Fraction(95, 128), Fraction(63, 128)),
        (Fraction(95, 128), Fraction(127, 128), Fraction(3, 4)),
        (Fraction(127, 128), Fraction(1), Fraction(127, 128)),
    ]
    kind, k, val, lb = construct_and_check_witness(model, p4)
    require(kind == "B" and k == 6 and val > Fraction(1, 16), f"Test 4 unexpected: {(kind, k, val, lb)}")

    # Test 5: 30 randomized multi-level partitions mixing A1, B1, A2, and C
    rng = random.Random(30107)
    checked_random = 0
    for trial in range(30):
        part = []
        mode_case2 = (trial % 2 == 1)
        for j in range(64):
            a = Fraction(j, 64)
            b = Fraction(j + 1, 64)
            if not mode_case2 and (a <= Fraction(1, 4) <= b or a <= Fraction(3, 4) <= b):
                tag = Fraction(1, 4) if a <= Fraction(1, 4) <= b else Fraction(3, 4)
                part.append((a, b, tag))
                continue
            r = rng.random()
            if mode_case2:
                if r < 0.45:
                    tag = Fraction(2 * j + 1, 128)
                elif r < 0.90:
                    idx_a2 = j * 32 + rng.randrange(32)
                    tag = Fraction(2 * idx_a2 + 1, 4096)
                else:
                    tag = a + Fraction(1, 192)
            else:
                if r < 0.50:
                    tag = Fraction(2 * j + 1, 128)
                elif r < 0.90:
                    idx_a2 = j * 32 + rng.randrange(32)
                    tag = Fraction(2 * idx_a2 + 1, 4096)
                else:
                    tag = a + Fraction(1, 192)
            part.append((a, b, tag))
        s1, s2 = model.riemann_e1_e2(part)
        if s1 >= Fraction(1, 4) and s2 >= Fraction(1, 4):
            a1_mass = sum((b - a for a, b, xi in part if xi in A1), Fraction(0))
            b1_mass = sum((b - a for a, b, xi in part if xi in B1), Fraction(0))
            eta = s1 if s1 < s2 else s2
            if a1_mass >= eta * Fraction(1, 2) or b1_mass >= eta * Fraction(1, 2):
                kind, k, val, lb = construct_and_check_witness(model, part)
                require(val > 0 and val > lb, f"Random trial {trial} failed")
                checked_random += 1
    require(checked_random >= 10, f"Too few random trials exercised: {checked_random}")


def verify_tail_stability_lemma():
    r"""Verify |S_{(A, k, D_0)}(f, P) - S_{(A, k_0, D_0)}(f, P)| <= 2 * |F_k| * delta(P)."""
    model = FiniteScaleModel([2, 5], [3, 7])
    D_k0 = frozenset([0])
    D_k = frozenset([0, 1, 2, 3])
    part = []
    for j in range(16):
        a = Fraction(j, 16)
        b = Fraction(j + 1, 16)
        if a <= Fraction(1, 4) <= b:
            tag = Fraction(1, 4)
        elif j % 2 == 0:
            tag = Fraction(2 * j + 1, 32)
        else:
            tag = a + Fraction(1, 48)
        part.append((a, b, tag))
    validate_partition(part)
    delta_P = max(b - a for a, b, _ in part)
    s_k0 = model.riemann_coord(part, "A", 1, D_k0)
    s_k = model.riemann_coord(part, "A", 3, D_k)
    card_Fk = 2
    diff = abs(s_k - s_k0)
    bound = Fraction(2 * card_Fk) * delta_P
    require(diff <= bound, f"Stability bound violated: {diff} > {bound}")


def main():
    verify_full_schedule()
    verify_positive_membership()
    verify_adversarial_partitions()
    verify_tail_stability_lemma()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
