"""Verification for the O*(1.7765^|E|) algorithm for Okamoto's bicriteria spanning tree problem.

Run: python -O -W error verify.py   (standard library only)

[1/5] Exact integer certificate mirroring lean/Conjectures/OkamotoBicriteriaMst.lean: weight
      tables omega1, psi2 (scale 10^5), monotonicity, tails, edge-count bases 1.7437 and
      1.7765 < sqrt(27/8), the enumeration `gen` and both branching checks on all 2884 sorted
      configurations, the same checks on every ordered configuration, completeness of the
      sorted enumeration, agreement of the rational weights with the logarithmic potentials
      W1, W2, and the truncation of Lemma 4 on actual neighbour degrees up to 16 (d <= 4).
[2/5] The logarithmic potentials W1, W2 of Theorem 1 in 50-digit Decimal arithmetic.
[3/5] The elementary potential W_tree of Proposition 6.1 and McKay's regular-graph rates.
[4/5] The full algorithm (branching, deferred bundles, balanced meet-in-the-middle leaves,
      dominance sweep) against brute force on 113 instances, the partition identity
      sum_leaves tau(G') B(L) = tau(G), and T1 <= 2^mu1, T2 <= 2^mu2 on every instance.
[5/5] tau(G) <= 1.9178^|E| on circulant and complete graphs.
"""

import decimal
import math
import random
import sys
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

CTX = decimal.Context(prec=50)
D = CTX.create_decimal
LN2 = D(2).ln(CTX)


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def d_log2(x):
    return D(x).ln(CTX) / LN2


def d_pow2(x):
    return (D(x) * LN2).exp(CTX)


def partitions_ge2(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions_ge2(n - first, first):
            yield (first,) + rest


# ============================================================================
# Part 1: exact integer certificate (mirror of the Lean definitions)
# ============================================================================

SCALE = 100000
OMEGA1_SMALL = [100000, 100000, 154007, 220916, 304048, 401194, 491639]
PSI2_SMALL = [100000, 100000, 247598, 528535, 995899, 1769169, 2864080]
PSI2_TAIL = 785712


def omega1(d):
    return OMEGA1_SMALL[d] if d < 7 else SCALE * d


def psi2(d):
    return PSI2_SMALL[d] if d < 7 else PSI2_TAIL * d


def drop_w(w, p):
    return w(10) if p[1] == 10 else w(p[1] - p[0])


def subset_data(w, l):
    if not l:
        return [(0, 1, 0, 1)]
    p = l[0]
    out = []
    for c, pm, s, pd in subset_data(w, l[1:]):
        out.append((c + 1, pm * p[0], s + (p[1] - p[0]), pd))
        out.append((c, pm, s, pd * drop_w(w, p)))
    return out


def branch_terms(w, leaf_mul, use_m, l):
    res = []
    for c, pm, s, pd in subset_data(w, l):
        if c == 0:
            res.append(leaf_mul * SCALE * pd)
        elif c >= 2:
            res.append((pm if use_m else 1) * SCALE ** c * w(s) * pd)
    return res


def branch_denom(w, d, l):
    p = w(d)
    for _, a in l:
        p *= w(a)
    return p


def sqrt_up(n):
    x = 1
    for _ in range(40):
        if x * x < n:
            x *= 1024
        else:
            break
    for _ in range(200):
        y = (x + n // x) // 2
        if y < x:
            x = y
        else:
            break
    return x if n <= x * x else x + 1


def check1(d, l):
    return sum(branch_terms(omega1, 1, False, l)) < branch_denom(omega1, d, l)


def check2(d, l):
    t = branch_terms(psi2, d, True, l)
    if not all(n <= sqrt_up(n) ** 2 for n in t):
        return False
    return sum(sqrt_up(n) for n in t) ** 2 < branch_denom(psi2, d, l)


def code(p):
    return 16 * p[0] + p[1]


def cands(d):
    return [(m, a) for m in range(d + 1) for a in range(11) if 1 <= m and d <= a]


def gen(d, f, c, b):
    if f == 0:
        return [[]]
    out = [[]]
    for p in cands(d):
        if code(p) <= c and p[0] <= b:
            out.extend([p] + rest for rest in gen(d, f - 1, code(p), b - p[0]))
    return out


def ordered_configs(d):
    """All ordered neighbour lists (m_i >= 1, sum m_i = d, t >= 2, class a_i in [d, 10])."""
    classes = list(range(d, 11))

    def comps(n):
        if n == 0:
            yield ()
            return
        for k in range(1, n + 1):
            for rest in comps(n - k):
                yield (k,) + rest

    for ms in comps(d):
        if len(ms) < 2:
            continue
        for as_ in product(classes, repeat=len(ms)):
            yield list(zip(ms, as_))


def phi_values(d, l):
    """Branching numbers: Phi1 exact (Fraction), Phi2 as a float."""
    p1 = branch_denom(omega1, d, l)
    p2 = branch_denom(psi2, d, l)
    v1 = Fraction(sum(branch_terms(omega1, 1, False, l)), p1)
    v2 = sum(math.sqrt(n / p2) for n in branch_terms(psi2, d, True, l))
    return v1, v2


def actual_phi(d, ms, degs):
    """Branching numbers for actual neighbour degrees (no degree classes)."""
    t = len(ms)
    v1 = Fraction(0)
    v2 = 0.0
    for mask in range(1 << t):
        idx = [i for i in range(t) if mask >> i & 1]
        if len(idx) == 1:
            continue
        r1 = Fraction(SCALE, omega1(d))
        r2 = Fraction(SCALE, psi2(d))
        lam2 = d if not idx else 1
        if idx:
            s = sum(degs[i] - ms[i] for i in idx)
            r1 *= Fraction(omega1(s), SCALE)
            r2 *= Fraction(psi2(s), SCALE)
            for i in idx:
                r1 *= Fraction(SCALE, omega1(degs[i]))
                r2 *= Fraction(SCALE, psi2(degs[i]))
                lam2 *= ms[i]
        for j in range(t):
            if j not in idx:
                r1 *= Fraction(omega1(degs[j] - ms[j]), omega1(degs[j]))
                r2 *= Fraction(psi2(degs[j] - ms[j]), psi2(degs[j]))
        v1 += r1
        v2 += math.sqrt(lam2 * r2)
    return v1, v2


def verify_exact_certificate():
    print("[1/5] Exact integer certificate (mirror of the Lean file)...")
    for d in range(0, 80):
        check(omega1(d) <= omega1(d + 1) and psi2(d) <= psi2(d + 1), f"monotone at {d}")
    for d in range(7, 80):
        check(omega1(d) == SCALE * d and SCALE * d <= psi2(d), f"tail at {d}")
    for d in range(2, 7):
        check(SCALE < omega1(d) and d * SCALE < psi2(d), f"t=1 branch at d={d}")
    # Edge-count bases; d >= 7 follows from d = 7 and the induction steps below.
    g1 = Fraction(17437, 10000)
    g2 = Fraction(17765, 10000)
    for d in range(0, 8):
        check(Fraction(omega1(d), SCALE) ** 2 <= g1 ** d, f"gamma1 at d={d}")
        check(Fraction(psi2(d), SCALE) <= g2 ** d, f"gamma2 at d={d}")
    check(all((d + 1) ** 2 * 10000 <= 17437 * d * d for d in range(7, 200)), "gamma1 tail step")
    check(all((d + 1) * 10000 <= 17765 * d for d in range(7, 200)), "gamma2 tail step")
    check(g1 < g2 and g2 * g2 < Fraction(27, 8), "1.7437 < 1.7765 < sqrt(27/8)")
    check(g2 ** 5 < Fraction(65536, 3375), "1.7765 < McKay(5)")
    # Rational weights versus the logarithmic potentials W1 = log2 omega1, W2 = log2(psi2) / 2.
    w1_log = [0.6230, 1.1435, 1.6043, 2.0043, 2.2976]
    w2_log = [0.6540, 1.2010, 1.6580, 2.0725, 2.4200]
    for i, d in enumerate(range(2, 7)):
        check(abs(math.log2(omega1(d) / SCALE) - w1_log[i]) < 1e-5, f"W1 match d={d}")
        check(abs(0.5 * math.log2(psi2(d) / SCALE) - w2_log[i]) < 1e-5, f"W2 match d={d}")
    check(abs(0.5 * math.log2(PSI2_TAIL / SCALE) - 1.4870) < 1e-5, "W2 tail constant")
    # Sorted enumeration exactly as in Lean (certOK d).
    total = 0
    worst1 = Fraction(0)
    worst2 = 0.0
    sorted_sets = {}
    for d in range(2, 7):
        valid = [l for l in gen(d, d, 1000, d) if len(l) >= 2 and sum(p[0] for p in l) == d]
        for l in valid:
            check(check1(d, l) and check2(d, l), f"certificate fails at d={d}, {l}")
            v1, v2 = phi_values(d, l)
            worst1 = max(worst1, v1)
            worst2 = max(worst2, v2)
        sorted_sets[d] = {tuple(l) for l in valid}
        check(len(sorted_sets[d]) == len(valid), f"duplicate configurations at d={d}")
        total += len(valid)
    check(total == 2884, f"expected 2884 sorted configurations, got {total}")
    # All ordered configurations: same checks; their sorted forms are exactly the sorted set.
    n_ordered = 0
    for d in range(2, 7):
        reps = set()
        for l in ordered_configs(d):
            n_ordered += 1
            check(check1(d, l) and check2(d, l), f"ordered certificate fails at d={d}, {l}")
            reps.add(tuple(sorted(l, key=code, reverse=True)))
        check(reps == sorted_sets[d], f"sorted enumeration incomplete at d={d}")
    # Truncation (Lemma 4): actual degrees >= 10 never exceed the class-10 value.
    n_trunc = 0
    for d in range(2, 5):
        for l in sorted_sets[d]:
            ms = [m for m, _ in l]
            ranges = [range(a, 17) if a == 10 else [a] for _, a in l]
            s1, s2 = phi_values(d, list(l))
            for degs in product(*ranges):
                v1, v2 = actual_phi(d, ms, list(degs))
                n_trunc += 1
                check(v1 <= s1 and v2 <= s2 + 1e-9, f"truncation fails at d={d}, {l}, {degs}")
    print(f"    {total} sorted and {n_ordered} ordered configurations pass both checks; "
          f"max Phi1 = {float(worst1):.8f}, max Phi2 = {worst2:.8f}")
    print(f"    truncation checked on {n_trunc} actual-degree configurations (d <= 4, degrees <= 16)")


# ============================================================================
# Part 2: 50-digit Decimal verification of Measure-and-Conquer potentials
# ============================================================================

def verify_theorem1_potentials():
    print("[2/5] Theorem 1 log-potentials W1, W2 (50-digit Decimal)...")
    D_stop = 6
    M_S = 10

    # Clean 4-decimal exact rational weights
    W1_small = [D(0), D(0), D("0.6230"), D("1.1435"), D("1.6043"), D("2.0043"), D("2.2976")]
    W2_small = [D(0), D(0), D("0.6540"), D("1.2010"), D("1.6580"), D("2.0725"), D("2.4200")]

    specs = [
        ("W1 (T1 sum)", W1_small, D("1.0"), D("0.0"), D("1.0"),
         lambda d: D(1), lambda m: D(1), D("1.7437")),
        ("W2 (T2 sum)", W2_small, D("0.5"), D("1.4870"), D("0.5"),
         lambda d: D(d).sqrt(CTX), lambda m: D(m).sqrt(CTX), D("1.7765")),
    ]

    for name, ws, c_tail, C0, c_min, leaf_fn, par_fn, gamma_bound in specs:
        def W(d):
            if d <= 1:
                return D(0)
            if d <= D_stop:
                return ws[d]
            return c_tail * d_log2(d) + C0

        # 1a. Check tail dominance over Kirchhoff-Hadamard bound for d >= D_stop + 1
        check(c_tail >= c_min, f"{name}: c_tail < c_min")
        check(W(D_stop + 1) >= c_min * d_log2(D_stop + 1), f"{name}: leaf dominance failed")

        # 1b. Check monotonicity W(d) >= W(d-1) for d = 1 .. M_S + 10
        #     (For d >= D_stop + 2, c_tail * log2(d) + C0 is strictly increasing since c_tail > 0.)
        for d in range(1, M_S + 10):
            check(W(d) >= W(d - 1), f"{name}: monotonicity failed at d={d}")

        # 1c. Check global base bound 2^{2 W(d) / d} < gamma_bound for all d >= 2
        #     For d >= D_stop + 1 = 7, derivative of (c_tail * log2(d) + C0)/d is
        #     (c_tail / ln(2) - c_tail * log2(d) - C0) / d^2.
        #     Verify numerator < 0 at d = 7, which guarantees strict decrease for all d >= 7.
        deriv_num = c_tail / LN2 - (c_tail * d_log2(D_stop + 1) + C0)
        check(deriv_num < D(0), f"{name}: tail ratio not decreasing at d={D_stop+1}")
        max_base = D(0)
        for d in range(2, D_stop + 3):
            b = d_pow2(D(2) * W(d) / D(d))
            if b > max_base:
                max_base = b
        check(max_base < gamma_bound, f"{name}: max_base {max_base} >= {gamma_bound}")

        # 1d. Exhaustive analytic configuration verification for d = 2 .. D_stop
        #     Neighbor types: {d, d+1, ..., M_S - 1} and symbolic BIG (-1) representing all a_i >= M_S.
        worst_ratio = D(0)
        worst_cfg = None
        configs_checked = 0
        for d in range(2, D_stop + 1):
            wd = W(d)
            c_leaf = leaf_fn(d)
            # Case t = 1: single neighbor u_1 with multiplicity d
            r_t1 = c_leaf * d_pow2(-wd)
            configs_checked += 1
            check(r_t1 < D("0.9995"), f"{name}: t=1 failed at d={d}: {r_t1}")
            if r_t1 > worst_ratio:
                worst_ratio = r_t1
                worst_cfg = f"t=1, d={d}"

            # Case t >= 2: all integer partitions of d with >= 2 parts
            types = list(range(d, M_S)) + [-1]
            nt = len(types)
            con_deg = [M_S if tp == -1 else tp for tp in types]
            con_w = [W(cd) for cd in con_deg]

            for part in [p for p in partitions_ge2(d) if len(p) >= 2]:
                t = len(part)
                # Group equal multiplicities to avoid redundant permutations
                groups = []
                i = 0
                while i < t:
                    j = i
                    while j < t and part[j] == part[i]:
                        j += 1
                    groups.append((part[i], j - i))
                    i = j

                del_by_m = {
                    m: [D(0) if tp == -1 else (W(tp) - W(tp - m)) for tp in types]
                    for m, _ in groups
                }
                par_mult = [par_fn(m) for m in part]
                masks = []
                for mask in range(1, 1 << t):
                    if mask.bit_count() >= 2:
                        pm = D(1)
                        for idx in range(t):
                            if (mask >> idx) & 1:
                                pm *= par_mult[idx]
                        masks.append((mask, pm))

                group_iters = [list(combinations_with_replacement(range(nt), cnt)) for _, cnt in groups]
                for gcomb in product(*group_iters):
                    configs_checked += 1
                    comb = [x for sub in gcomb for x in sub]
                    dd_leaf = wd
                    for idx in range(t):
                        dd_leaf += del_by_m[part[idx]][comb[idx]]
                    total = c_leaf * d_pow2(-dd_leaf)
                    for mask, pm in masks:
                        S = 0
                        dF = wd
                        for idx in range(t):
                            cidx = comb[idx]
                            m = part[idx]
                            if (mask >> idx) & 1:
                                S += con_deg[cidx] - m
                                dF += con_w[cidx]
                            else:
                                dF += del_by_m[m][cidx]
                        total += pm * d_pow2(-(dF - W(S)))
                    check(total < D("0.9995"),
                          f"{name}: branching inequality failed at d={d}, p={part}, comb={comb}: {total}")
                    if total > worst_ratio:
                        worst_ratio = total
                        worst_cfg = f"d={d}, p={part}, a={tuple(types[x] for x in comb)}"

        print(f"    {name}: {configs_checked} analytic configs verified; "
              f"max ratio = {worst_ratio:.8f} ({worst_cfg}); "
              f"gamma = {max_base:.8f} < {gamma_bound}")


def verify_prop61_potential():
    print("[3/5] Proposition 6.1 potential W_tree (50-digit Decimal)...")
    D_stop = 5
    K = 6
    M_S = K + D_stop  # = 11: exact for all a_i >= 11!
    alpha = D("0.3515")
    g = [D(0), D(0), D("0.2355"), D("0.3535"), D("0.4725"), D("0.5910"), D("0.6760")]
    beta = g[K]
    gamma_bound = D("1.9178")

    def W(d):
        if d <= 1:
            return D(0)
        return alpha * D(d) + (g[d] if d <= K else beta)

    # Check non-decreasing g (so W(a) - W(a-1) >= alpha for all a >= 2)
    for d in range(2, K + 1):
        check(g[d] >= g[d - 1], f"W_tree: g not non-decreasing at {d}")

    # Check Kirchhoff-Hadamard leaf condition W(d) >= log2(d) for all d >= 6
    # Since f(d) = alpha*d + beta - log2(d) has f'(d) = alpha - 1/(d*ln 2) > 0 for d >= 5,
    # checking d = 6 guarantees f(d) > 0 for all d >= 6.
    check(alpha - D(1) / (D(6) * LN2) > D(0), "W_tree: leaf derivative check failed")
    check(W(6) >= d_log2(6), "W_tree: W(6) < log2(6)")

    # Check global base bound 2^{2 W(d) / d} < gamma_bound for all d >= 2
    # For d >= K = 6, 2 W(d)/d = 2*alpha + 2*beta/d is strictly decreasing in d.
    max_base = D(0)
    for d in range(2, K + 1):
        b = d_pow2(D(2) * W(d) / D(d))
        if b > max_base:
            max_base = b
    check(max_base < gamma_bound, f"W_tree: max_base {max_base} >= {gamma_bound}")

    # Verify all branching configurations for d = 2 .. 5
    worst_ratio = D(0)
    worst_cfg = None
    configs_checked = 0
    for d in range(2, D_stop + 1):
        wd = W(d)
        # t = 1: W(a1) - W(a1 - d) >= alpha * d for all a1 >= d
        r_t1 = D(d) * d_pow2(-(wd + alpha * D(d)))
        configs_checked += 1
        check(r_t1 < D("0.9995"), f"W_tree: t=1 failed at d={d}: {r_t1}")
        if r_t1 > worst_ratio:
            worst_ratio = r_t1
            worst_cfg = f"t=1, d={d}"

        types = list(range(d, M_S + 1))  # M_S = 11 represents ALL a_i >= 11 EXACTLY
        nt = len(types)
        con_w = [W(cd) for cd in types]
        for part in [p for p in partitions_ge2(d) if len(p) >= 2]:
            t = len(part)
            groups = []
            i = 0
            while i < t:
                j = i
                while j < t and part[j] == part[i]:
                    j += 1
                groups.append((part[i], j - i))
                i = j
            del_by_m = {m: [W(tp) - W(tp - m) for tp in types] for m, _ in groups}
            masks = []
            for mask in range(1, 1 << t):
                if mask.bit_count() >= 2:
                    pm = D(1)
                    for idx in range(t):
                        if (mask >> idx) & 1:
                            pm *= D(part[idx])
                    masks.append((mask, pm))
            group_iters = [list(combinations_with_replacement(range(nt), cnt)) for _, cnt in groups]
            for gcomb in product(*group_iters):
                configs_checked += 1
                comb = [x for sub in gcomb for x in sub]
                dd_leaf = wd + sum(del_by_m[part[idx]][comb[idx]] for idx in range(t))
                total = D(d) * d_pow2(-dd_leaf)
                for mask, pm in masks:
                    S = 0
                    dF = wd
                    for idx in range(t):
                        cidx = comb[idx]
                        m = part[idx]
                        if (mask >> idx) & 1:
                            S += types[cidx] - m
                            dF += con_w[cidx]
                        else:
                            dF += del_by_m[m][cidx]
                    total += pm * d_pow2(-(dF - W(S)))
                check(total < D("0.9995"),
                      f"W_tree: failed at d={d}, p={part}, comb={comb}: {total}")
                if total > worst_ratio:
                    worst_ratio = total
                    worst_cfg = f"d={d}, p={part}, a={tuple(types[x] for x in comb)}"

    print(f"    W_tree: {configs_checked} exact configs verified; "
          f"max ratio = {worst_ratio:.8f} ({worst_cfg}); "
          f"gamma_tree = {max_base:.8f} < {gamma_bound}")

    # Verify McKay's asymptotic per-edge spanning-tree constants for d-regular graphs
    print("    McKay asymptotic spanning-tree bases per edge:")
    for d in [3, 4, 5, 6]:
        # c_McKay(d) = ((d-1)^{d-1} / (d^2 - 2d)^{d/2 - 1})^{2/d}
        num = (d - 1) ** (d - 1)
        den = (d * d - 2 * d) ** (d / 2.0 - 1.0)
        base = (num / den) ** (2.0 / d)
        print(f"      d={d}: {base:.6f}")
        if d in (4, 5):
            check(1.7765 < base, f"Expected 1.7765 < McKay({d})={base}")


# ============================================================================
# Part 3: Exact Kirchhoff Matrix-Tree determinant (Bareiss fraction-free)
# ============================================================================

def is_connected(n, edges):
    if n <= 1:
        return True
    adj = [[] for _ in range(n)]
    for u, v, _, _, _ in edges:
        if u != v:
            adj[u].append(v)
            adj[v].append(u)
    seen = [False] * n
    stack = [0]
    seen[0] = True
    cnt = 1
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if not seen[y]:
                seen[y] = True
                cnt += 1
                stack.append(y)
    return cnt == n


def kirchhoff_tau(n, edges):
    """Exact integer spanning tree count of a multigraph using Bareiss determinant."""
    if n <= 1:
        return 1
    if not is_connected(n, edges):
        return 0
    m = n - 1
    mat = [[0] * m for _ in range(m)]
    for u, v, _, _, _ in edges:
        if u == v:
            continue
        if u < m:
            mat[u][u] += 1
        if v < m:
            mat[v][v] += 1
        if u < m and v < m:
            mat[u][v] -= 1
            mat[v][u] -= 1
    # Bareiss fraction-free Gaussian elimination
    sign = 1
    prev_piv = 1
    for k in range(m):
        if mat[k][k] == 0:
            swap = -1
            for r in range(k + 1, m):
                if mat[r][k] != 0:
                    swap = r
                    break
            if swap == -1:
                return 0
            mat[k], mat[swap] = mat[swap], mat[k]
            sign = -sign
        piv = mat[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                mat[i][j] = (mat[i][j] * piv - mat[i][k] * mat[k][j]) // prev_piv
            mat[i][k] = 0
        prev_piv = piv
    return sign * mat[m - 1][m - 1]


# ============================================================================
# Part 4: Full deterministic Bicriteria Minimum-Cost Spanning Tree algorithm
# ============================================================================

def clean_and_relabel(n, edges, merge_groups=None, drop_vertices=None):
    """Contract vertex groups / drop vertices, strip self-loops, relabel 0..n'-1."""
    drop_set = set(drop_vertices) if drop_vertices else set()
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    if merge_groups:
        for grp in merge_groups:
            r0 = find(grp[0])
            for x in grp[1:]:
                parent[find(x)] = r0

    remap = {}
    nxt = 0
    for v in range(n):
        if v in drop_set:
            continue
        r = find(v)
        if r not in remap:
            remap[r] = nxt
            nxt += 1

    new_edges = []
    for u, v, c1, c2, eid in edges:
        if u in drop_set or v in drop_set:
            continue
        nu = remap[find(u)]
        nv = remap[find(v)]
        if nu != nv:
            new_edges.append((nu, nv, c1, c2, eid))
    return nxt, new_edges


def enumerate_spanning_trees_dc(n, edges):
    """
    Self-contained O*(tau(G)) spanning-tree enumerator via bridge-checked
    deletion-contraction. Yields (c1_sum, c2_sum, edge_id_tuple).
    """
    if n <= 1:
        yield (Fraction(0), Fraction(0), ())
        return
    if not is_connected(n, edges):
        return
    # Strip any self-loops
    edges = [e for e in edges if e[0] != e[1]]
    # Pick first edge e; check if e is a bridge
    e = edges[0]
    rest = edges[1:]
    u, v, c1, c2, eid = e
    # Contract branch (always valid since u != v)
    nc, ec = clean_and_relabel(n, rest, merge_groups=[[u, v]])
    for sc1, sc2, tids in enumerate_spanning_trees_dc(nc, ec):
        yield (sc1 + c1, sc2 + c2, (eid,) + tids)
    # Delete branch (only if rest is still connected)
    if is_connected(n, rest):
        for sc1, sc2, tids in enumerate_spanning_trees_dc(n, rest):
            yield (sc1, sc2, tids)


def solve_leaf_mitm(n, edges, deferred_lists, base_c1, base_c2, base_ids, b1, b2):
    """
    Exact balanced Horowitz-Sahni Meet-in-the-Middle + 2D Dominance Sweep at a
    leaf node (G', L). Returns (found_bool, witness_edge_ids_or_None, leaf_tau, leaf_B).
    """
    A = kirchhoff_tau(n, edges)
    if A == 0:
        return False, None, 0, 1
    B = 1
    for elist in deferred_lists:
        B *= len(elist)

    # Partition deferred_lists into L1 (merged with T(G')) and L2 to balance sizes
    L1 = []
    L2 = list(deferred_lists)
    size_left = A
    size_right = B
    idx = 0
    while idx < len(L2) and size_left < size_right:
        k = len(L2[idx])
        L1.append(L2[idx])
        size_left *= k
        size_right //= k
        idx += 1
    L2 = L2[idx:]

    # Build left list: T(G') x prod_{E in L1} E
    left_items = [(base_c1 + sc1, base_c2 + sc2, base_ids + tids)
                  for sc1, sc2, tids in enumerate_spanning_trees_dc(n, edges)]
    for elist in L1:
        nxt = []
        for lc1, lc2, lids in left_items:
            for c1, c2, eid in elist:
                nxt.append((lc1 + c1, lc2 + c2, lids + (eid,)))
        left_items = nxt

    # Build right list: prod_{E in L2} E
    right_items = [(Fraction(0), Fraction(0), ())]
    for elist in L2:
        nxt = []
        for rc1, rc2, rids in right_items:
            for c1, c2, eid in elist:
                nxt.append((rc1 + c1, rc2 + c2, rids + (eid,)))
        right_items = nxt

    # 2D dominance sweep: sort left by c1 asc, right by c1 desc
    left_items.sort(key=lambda t: (t[0], t[1]))
    right_items.sort(key=lambda t: (t[0], t[1]), reverse=True)

    best_left_c2 = None
    best_left_ids = None
    li = 0
    nl = len(left_items)
    for rc1, rc2, rids in right_items:
        rem_c1 = b1 - rc1
        while li < nl and left_items[li][0] <= rem_c1:
            lc2 = left_items[li][1]
            if best_left_c2 is None or lc2 < best_left_c2:
                best_left_c2 = lc2
                best_left_ids = left_items[li][2]
            li += 1
        if best_left_c2 is not None and best_left_c2 + rc2 <= b2:
            return True, best_left_ids + rids, A, B

    return False, None, A, B


def bicriteria_mst_solve(n, edges, b1, b2, D_stop=6, collect_stats=True):
    """
    Exact deterministic solver for Bicriteria Minimum-Cost Spanning Tree
    (Theorem 1). Strips self-loops, executes Unified Minimum-Degree Vertex
    Branching for delta(G) <= D_stop, and solves leaves via Balanced MITM.

    Returns (found, witness_ids, stats_dict).
    """
    # Strip initial self-loops
    clean_edges = [(u, v, Fraction(c1), Fraction(c2), eid)
                   for u, v, c1, c2, eid in edges if u != v]
    b1_f = Fraction(b1)
    b2_f = Fraction(b2)

    stats = {
        "leaves": 0,
        "sum_tau_B": 0,
        "T1": 0.0,
        "T2": 0.0,
        "witness": None,
        "found": False,
    }

    def recurse(cn, cedges, deferred, bc1, bc2, bids):
        if not is_connected(cn, cedges):
            return
        if cn <= 1:
            found, wit, A, B = solve_leaf_mitm(cn, cedges, deferred, bc1, bc2, bids, b1_f, b2_f)
            stats["leaves"] += 1
            stats["sum_tau_B"] += A * B
            stats["T1"] += float(A)
            stats["T2"] += math.sqrt(float(A) * float(B))
            if found and not stats["found"]:
                stats["found"] = True
                stats["witness"] = wit
            return

        # Compute degrees and adjacency bundles
        deg = [0] * cn
        adj_bundles = [{} for _ in range(cn)]
        for u, v, c1, c2, eid in cedges:
            deg[u] += 1
            deg[v] += 1
            adj_bundles[u].setdefault(v, []).append((c1, c2, eid))
            adj_bundles[v].setdefault(u, []).append((c1, c2, eid))

        # Find minimum-degree vertex
        v_min = min(range(cn), key=lambda x: deg[x])
        d = deg[v_min]

        # Base case: delta(G) >= D_stop + 1
        if d > D_stop:
            found, wit, A, B = solve_leaf_mitm(cn, cedges, deferred, bc1, bc2, bids, b1_f, b2_f)
            stats["leaves"] += 1
            stats["sum_tau_B"] += A * B
            stats["T1"] += float(A)
            stats["T2"] += math.sqrt(float(A) * float(B))
            if found and not stats["found"]:
                stats["found"] = True
                stats["witness"] = wit
            return

        # Reduction Rule 1: degree-1 vertex (bridge)
        if d == 1:
            (u, blist), = adj_bundles[v_min].items()
            c1, c2, eid = blist[0]
            n2, e2 = clean_and_relabel(cn, cedges, merge_groups=[[v_min, u]])
            recurse(n2, e2, deferred, bc1 + c1, bc2 + c2, bids + (eid,))
            return

        # Unified Vertex-Branching Rule for 2 <= d <= D_stop
        neighbors = list(adj_bundles[v_min].keys())
        t = len(neighbors)
        all_inc = []
        for u in neighbors:
            all_inc.extend(adj_bundles[v_min][u])

        # Case t = 1: single neighbor with d parallel edges
        if t == 1:
            n2, e2 = clean_and_relabel(cn, cedges, drop_vertices=[v_min])
            recurse(n2, e2, deferred + [all_inc], bc1, bc2, bids)
            return

        # Case t >= 2:
        #   (a) Leaf branch: deg_T(v_min) = 1
        n_leaf, e_leaf = clean_and_relabel(cn, cedges, drop_vertices=[v_min])
        recurse(n_leaf, e_leaf, deferred + [all_inc], bc1, bc2, bids)

        #   (b) Non-leaf branches: subset I of neighbors with |I| >= 2
        rem_edges_no_v = [e for e in cedges if e[0] != v_min and e[1] != v_min]
        for mask in range(1, 1 << t):
            if mask.bit_count() < 2:
                continue
            chosen = [neighbors[i] for i in range(t) if (mask >> i) & 1]
            new_def = list(deferred)
            add_c1 = bc1
            add_c2 = bc2
            add_ids = bids
            for u in chosen:
                blist = adj_bundles[v_min][u]
                if len(blist) == 1:
                    c1, c2, eid = blist[0]
                    add_c1 += c1
                    add_c2 += c2
                    add_ids = add_ids + (eid,)
                else:
                    new_def.append(blist)
            # Contract chosen vertices together (v_min is dropped and edges incident to v_min removed)
            n_sub, e_sub = clean_and_relabel(
                cn, rem_edges_no_v, merge_groups=[chosen], drop_vertices=[v_min]
            )
            recurse(n_sub, e_sub, new_def, add_c1, add_c2, add_ids)

    recurse(n, clean_edges, [], Fraction(0), Fraction(0), ())
    return stats["found"], stats["witness"], stats


def is_valid_spanning_tree(n, edges, chosen_ids):
    id_set = set(chosen_ids)
    if len(id_set) != len(chosen_ids) or len(chosen_ids) != n - 1:
        return False, None, None
    picked = [e for e in edges if e[4] in id_set]
    if len(picked) != n - 1:
        return False, None, None
    if not is_connected(n, picked):
        return False, None, None
    sc1 = sum((Fraction(e[2]) for e in picked), Fraction(0))
    sc2 = sum((Fraction(e[3]) for e in picked), Fraction(0))
    return True, sc1, sc2


def brute_force_bicriteria_mst(n, edges, b1, b2):
    b1_f = Fraction(b1)
    b2_f = Fraction(b2)
    clean = [(u, v, Fraction(c1), Fraction(c2), eid) for u, v, c1, c2, eid in edges if u != v]
    best = None
    count = 0
    for sc1, sc2, tids in enumerate_spanning_trees_dc(n, clean):
        count += 1
        if sc1 <= b1_f and sc2 <= b2_f:
            best = tids
    return (best is not None), best, count


def compute_potentials(n, edges):
    deg = [0] * n
    m = 0
    for u, v, *_ in edges:
        if u != v:
            deg[u] += 1
            deg[v] += 1
            m += 1
    W1_s = [0.0, 0.0, 0.6230, 1.1435, 1.6043, 2.0043, 2.2976]
    W2_s = [0.0, 0.0, 0.6540, 1.2010, 1.6580, 2.0725, 2.4200]
    g_tr = [0.0, 0.0, 0.2355, 0.3535, 0.4725, 0.5910, 0.6760]

    def w1(d): return 0.0 if d <= 1 else (W1_s[d] if d <= 6 else math.log2(d))
    def w2(d): return 0.0 if d <= 1 else (W2_s[d] if d <= 6 else 0.5 * math.log2(d) + 1.4870)
    def wt(d): return 0.0 if d <= 1 else (0.3515 * d + (g_tr[d] if d <= 6 else 0.6760))

    mu1 = sum(w1(d) for d in deg)
    mu2 = sum(w2(d) for d in deg)
    mut = sum(wt(d) for d in deg)
    return m, mu1, mu2, mut


# ============================================================================
# Part 5: Exhaustive computational test suite
# ============================================================================

def make_graph_edges(edge_pairs, rng, negative_ok=False):
    edges = []
    for idx, (u, v) in enumerate(edge_pairs):
        if negative_ok:
            c1 = Fraction(rng.randint(-15, 25), rng.choice([1, 2, 3]))
            c2 = Fraction(rng.randint(-15, 25), rng.choice([1, 2, 3]))
        else:
            c1 = Fraction(rng.randint(0, 30), rng.choice([1, 2, 4]))
            c2 = Fraction(rng.randint(0, 30), rng.choice([1, 2, 4]))
        edges.append((u, v, c1, c2, idx))
    return edges


def run_algorithm_tests():
    print("[4/5] End-to-end algorithm vs brute force, bijection and potential bounds...")
    rng = random.Random(314159)

    named_graphs = []
    # 1. Single vertex (n=1, m=0)
    named_graphs.append(("K1", 1, []))
    # 2. Single edge K2
    named_graphs.append(("K2", 2, [(0, 1)]))
    # 3. 2-vertex multigraph with 5 parallel edges
    named_graphs.append(("K2_5par", 2, [(0, 1)] * 5))
    # 4. Triangle K3
    named_graphs.append(("K3", 3, [(0, 1), (1, 2), (0, 2)]))
    # 5. K4
    named_graphs.append(("K4", 4, list(combinations(range(4), 2))))
    # 6. K5 (4-regular!)
    named_graphs.append(("K5", 5, list(combinations(range(5), 2))))
    # 7. Octahedron K_{2,2,2} (4-regular, n=6, m=12)
    oct_e = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i // 2) != (j // 2)]
    named_graphs.append(("Octahedron_K222", 6, oct_e))
    # 8. K_{3,3} (3-regular, n=6, m=9)
    k33_e = [(i, 3 + j) for i in range(3) for j in range(3)]
    named_graphs.append(("K33", 6, k33_e))
    # 9. Cube Q3 (3-regular, n=8, m=12)
    q3_e = [(i, j) for i in range(8) for j in range(i + 1, 8) if (i ^ j).bit_count() == 1]
    named_graphs.append(("Cube_Q3", 8, q3_e))
    # 10. Petersen graph (3-regular, n=10, m=15, tau=2000)
    pet_e = [(i, (i + 1) % 5) for i in range(5)] + \
            [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + \
            [(i, 5 + i) for i in range(5)]
    named_graphs.append(("Petersen", 10, pet_e))
    # 11. Graph with bridges, cut-vertices, parallel edges, and self-loops
    mixed_e = [(0, 1), (1, 2), (1, 2), (2, 3), (2, 3), (2, 3), (3, 1), (3, 4),
               (4, 5), (5, 6), (6, 4), (4, 4), (2, 2), (6, 7)]
    named_graphs.append(("Mixed_multigraph_loops_bridges", 8, mixed_e))
    # 12. Multigraph on 4 vertices with all degrees 9 > D_stop: the root is a leaf.
    dense_multi = []
    for i, j in combinations(range(4), 2):
        dense_multi.extend([(i, j)] * 3)
    named_graphs.append(("Dense_multi_deg9_leaf", 4, dense_multi))

    # Add 25 random simple graphs and multigraphs (n = 4..8, m = 4..14)
    for idx in range(25):
        n = rng.randint(4, 8)
        # Start with a random spanning tree to guarantee connectivity
        ep = []
        for v in range(1, n):
            ep.append((v, rng.randint(0, v - 1)))
        extra = rng.randint(1, min(8, 14 - len(ep)))
        allow_multi = (idx % 2 == 1)
        for _ in range(extra):
            u = rng.randint(0, n - 1)
            v = rng.randint(0, n - 1)
            if not allow_multi and (u == v or (u, v) in ep or (v, u) in ep):
                continue
            ep.append((u, v))
        named_graphs.append((f"Random_{idx}_{'multi' if allow_multi else 'simple'}", n, ep))

    total_instances = 0
    for gname, n, ep in named_graphs:
        neg = gname.startswith("Mixed") or gname.endswith("multi")
        edges = make_graph_edges(ep, rng, negative_ok=neg)
        tau_exact = kirchhoff_tau(n, edges)
        m_clean, mu1, mu2, mut = compute_potentials(n, edges)

        # Pick 3 tight budget pairs per graph:
        #   - One feasible (exact costs of a real spanning tree)
        #   - One strictly infeasible (below minimum achievable)
        #   - One mid-range boundary test (median c1, median c2)
        all_trees = list(enumerate_spanning_trees_dc(n, [e for e in edges if e[0] != e[1]]))
        check(len(all_trees) == tau_exact,
              f"{gname}: DC tree count {len(all_trees)} != Kirchhoff {tau_exact}")

        # Pick budgets
        pick_tree = all_trees[rng.randrange(len(all_trees))]
        min_c1 = min(t[0] for t in all_trees)
        min_c2 = min(t[1] for t in all_trees)
        c1_sorted = sorted(t[0] for t in all_trees)
        c2_sorted = sorted(t[1] for t in all_trees)
        med_c1 = c1_sorted[len(c1_sorted) // 2]
        med_c2 = c2_sorted[len(c2_sorted) // 2]

        budgets = [
            (pick_tree[0], pick_tree[1]),
            (min_c1 - Fraction(1, 10), min_c2 + Fraction(100)),
            (med_c1, med_c2),
        ]

        for b1, b2 in budgets:
            total_instances += 1
            bf_ok, _, bf_cnt = brute_force_bicriteria_mst(n, edges, b1, b2)
            alg_ok, wit, st = bicriteria_mst_solve(n, edges, b1, b2, D_stop=6)

            check(alg_ok == bf_ok, f"{gname} ({b1},{b2}): alg={alg_ok} != bf={bf_ok}")
            check(st["sum_tau_B"] == tau_exact,
                  f"{gname}: bijection sum {st['sum_tau_B']} != tau {tau_exact}")
            if alg_ok:
                ok_tree, wc1, wc2 = is_valid_spanning_tree(n, edges, wit)
                check(ok_tree, f"{gname}: witness {wit} is not a valid spanning tree")
                check(wc1 <= b1 and wc2 <= b2,
                      f"{gname}: witness cost ({wc1},{wc2}) exceeds ({b1},{b2})")

            # Empirical potential bounds
            check(st["T1"] <= (2.0 ** mu1) * (1.0 + 1e-9),
                  f"{gname}: T1={st['T1']} > 2^mu1={2**mu1}")
            check(st["T2"] <= (2.0 ** mu2) * (1.0 + 1e-9),
                  f"{gname}: T2={st['T2']} > 2^mu2={2**mu2}")
            check(tau_exact <= (2.0 ** mut) * (1.0 + 1e-9),
                  f"{gname}: tau={tau_exact} > 2^mut={2**mut}")
            check(st["T1"] <= (1.7437 ** m_clean) * (1.0 + 1e-9),
                  f"{gname}: T1={st['T1']} > 1.7437^{m_clean}")
            check(st["T2"] <= (1.7765 ** m_clean) * (1.0 + 1e-9),
                  f"{gname}: T2={st['T2']} > 1.7765^{m_clean}")
            check(tau_exact <= (1.9178 ** m_clean) * (1.0 + 1e-9),
                  f"{gname}: tau={tau_exact} > 1.9178^{m_clean}")

    # Non-supported Pareto point: bundle costs (0,10), (6,6), (10,0) plus a bridge of cost (0,0).
    # (6,6) is Pareto-optimal but lies above the segment from (0,10) to (10,0); with budget (6,6)
    # it is the only feasible choice.
    ns_edges = [
        (0, 1, Fraction(0), Fraction(10), 0),
        (0, 1, Fraction(6), Fraction(6), 1),
        (0, 1, Fraction(10), Fraction(0), 2),
        (1, 2, Fraction(0), Fraction(0), 3),
    ]
    ok_ns, wit_ns, st_ns = bicriteria_mst_solve(3, ns_edges, Fraction(6), Fraction(6), D_stop=6)
    check(ok_ns and set(wit_ns) == {1, 3}, f"Non-supported Pareto test failed: {ok_ns}, {wit_ns}")
    ok_ns2, _, _ = bicriteria_mst_solve(3, ns_edges, Fraction(5), Fraction(5), D_stop=6)
    check(not ok_ns2, "Non-supported Pareto infeasible test failed")

    # Larger Kirchhoff-only check on 4-regular circulant graphs C_n(1,2) for n=6..14
    print("[5/5] Proposition 6.1 bound on circulant and complete graphs...")
    for n in range(6, 15):
        ep = []
        for i in range(n):
            ep.append((i, (i + 1) % n))
            ep.append((i, (i + 2) % n))
        edges = [(u, v, 0, 0, idx) for idx, (u, v) in enumerate(ep)]
        tau_c = kirchhoff_tau(n, edges)
        m_c = len(edges)
        check(tau_c <= 1.9178 ** m_c, f"C_{n}(1,2): tau={tau_c} > 1.9178^{m_c}")
    # Complete graphs K_3 .. K_12
    for n in range(3, 13):
        tau_kn = n ** (n - 2)
        m_kn = n * (n - 1) // 2
        check(tau_kn <= 1.9178 ** m_kn, f"K_{n}: tau={tau_kn} > 1.9178^{m_kn}")

    print(f"    Verified {total_instances + 2} Bicriteria MST instances (100% agreement with brute force & Kirchhoff).")


def main():
    verify_exact_certificate()
    verify_theorem1_potentials()
    verify_prop61_potential()
    run_algorithm_tests()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
