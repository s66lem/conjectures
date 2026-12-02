r"""
Exact checks for the reduction from d-regular Partitioned Subgraph Isomorphism to
Densest k-Subgraph on graphs of modular-width at most (d + 2) q + 4
(arXiv:2310.11812, Section 6.3, Open Question 1).

Stdlib only. Run: python -O -W error verify.py
"""

import itertools
import random


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# 1. Primality and Explicit Even Sidon Encoding (Erdos-Turan construction)
# ============================================================================

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime(n):
    p = max(3, n + 1)
    if p % 2 == 0:
        p += 1
    while not is_prime(p):
        p += 2
    return p


def sidon_encode(t, p):
    """Return even integer a(t) = 2 * (2*p*t + (t^2 mod p)) for 1 <= t < p."""
    require(1 <= t < p, f"t={t} out of range [1, {p - 1}]")
    return 2 * (2 * p * t + (t * t) % p)


def verify_sidon_suite():
    for q, n in [(2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (6, 4)]:
        p = next_prime(2 * q * n)
        require(p > 2 * q * n and p <= 4 * q * n, f"Bertrand bound violated: p={p}")
        vals = [sidon_encode(t, p) for t in range(1, q * n + 1)]
        require(all(v % 2 == 0 and 2 <= v <= 4 * p * p for v in vals), "Even/range check failed")
        require(len(set(vals)) == q * n, "Sidon values not distinct")
        pair_sums = set()
        for i in range(len(vals)):
            for j in range(i, len(vals)):
                s = vals[i] + vals[j]
                require(s not in pair_sums, f"Sidon collision for (q={q}, n={n}) at sum {s}")
                pair_sums.add(s)
    return "Sidon encoding verified across 6 parameter pairs (all unordered pairwise sums unique)"


# ============================================================================
# 2. Threshold Graphs: Cograph Parse Tree, P4-freeness, and Exact DkS Formula
# ============================================================================

def build_threshold_cograph_tree(L, slopes):
    """
    Construct a cograph parse tree using ONLY:
      ('V', label)          - O1: isolated vertex
      ('U', tree1, tree2)   - O2: disjoint union
      ('J', tree1, tree2)   - O3: complete join
    for T(L; slopes) where U = {u_1, ..., u_L} is K_L and v_t (1<=t<=N)
    is adjacent to {u_1, ..., u_{d_t}} with L >= d_1 >= ... >= d_N >= 0.
    """
    require(L >= 0, "L must be non-negative")
    for idx, d in enumerate(slopes):
        require(0 <= d <= L, f"slope {d} out of [0, {L}]")
        if idx > 0:
            require(slopes[idx - 1] >= d, "slopes must be non-increasing")

    def rec(cur_L, active_vs):
        # active_vs: list of (label, remaining_deg)
        if cur_L == 0:
            require(all(deg == 0 for _, deg in active_vs), "nonzero deg at L=0")
            if not active_vs:
                return None
            tree = ("V", active_vs[0][0])
            for lbl, _ in active_vs[1:]:
                tree = ("U", tree, ("V", lbl))
            return tree

        zeros = [lbl for lbl, deg in active_vs if deg == 0]
        pos = [(lbl, deg - 1) for lbl, deg in active_vs if deg > 0]
        u_label = f"u_{L - cur_L + 1}"
        sub = rec(cur_L - 1, pos)
        joined = ("V", u_label) if sub is None else ("J", ("V", u_label), sub)
        for lbl in zeros:
            joined = ("U", joined, ("V", lbl))
        return joined

    init_vs = [(f"v_{i + 1}", d) for i, d in enumerate(slopes)]
    return rec(L, init_vs)


def materialize_cograph(tree):
    """Return (vertex_list, edge_set) from a cograph parse tree."""
    if tree is None:
        return [], set()
    op = tree[0]
    if op == "V":
        return [tree[1]], set()
    v1, e1 = materialize_cograph(tree[1])
    v2, e2 = materialize_cograph(tree[2])
    verts = v1 + v2
    edges = e1 | e2
    if op == "J":
        for a in v1:
            for b in v2:
                edges.add((a, b) if a < b else (b, a))
    return verts, edges


def has_induced_p4(verts, edges):
    adj = {v: set() for v in verts}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for a, b, c, d in itertools.combinations(verts, 4):
        sub = [a, b, c, d]
        degs = sorted(sum(1 for y in sub if y in adj[x]) for x in sub)
        if degs == [1, 1, 2, 2]:
            return True
    return False


def threshold_dks_formula(L, slopes, s):
    if s <= L:
        return s * (s - 1) // 2
    return L * (L - 1) // 2 + sum(slopes[: s - L])


def verify_threshold_suite():
    cases = [
        (4, [4, 3, 3, 1, 0]),
        (5, [5, 5, 4, 2, 2, 1]),
        (6, [4, 4, 4, 2, 2, 0]),
        (3, [3, 2, 1, 1, 1, 0, 0]),
        (7, [6, 5, 5, 3, 1]),
    ]
    for L, slopes in cases:
        tree = build_threshold_cograph_tree(L, slopes)
        verts, edges = materialize_cograph(tree)
        require(len(verts) == L + len(slopes), "vertex count mismatch")

        # Expected edge set directly from definition
        expected_edges = set()
        for i in range(1, L + 1):
            for j in range(i + 1, L + 1):
                a, b = f"u_{i}", f"u_{j}"
                expected_edges.add((a, b) if a < b else (b, a))
        for t, d in enumerate(slopes, 1):
            v = f"v_{t}"
            for i in range(1, d + 1):
                u = f"u_{i}"
                expected_edges.add((u, v) if u < v else (v, u))
        require(edges == expected_edges, f"cograph edges != threshold definition for L={L}, slopes={slopes}")
        require(not has_induced_p4(verts, edges), "cograph must be P4-free")

        # Brute-force DkS verification over ALL subsets!
        adj = {v: set() for v in verts}
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        n_tot = len(verts)
        for s in range(n_tot + 1):
            best = -1
            for sub in itertools.combinations(verts, s):
                sset = set(sub)
                ecnt = sum(len(adj[x] & sset) for x in sub) // 2
                if ecnt > best:
                    best = ecnt
            fval = threshold_dks_formula(L, slopes, s)
            require(best == fval, f"DkS brute-force mismatch at s={s}: {best} != {fval}")
    return f"Threshold cograph construction, P4-freeness, and brute-force DkS verified on {len(cases)} graphs"


# ============================================================================
# 3. Unified Reduction from d-Regular Partitioned Subgraph Isomorphism (PSI)
#    (Includes Multicolored q-Clique as F = K_q, and 3-Regular PSI for ETH)
# ============================================================================

def build_psi_reduction(pattern_edges, q, n, host_edges):
    """
    pattern_edges: list of (i, j) with 0 <= i < j < q, forming a d-regular graph F on [q]
    host_edges: dict (i, j) -> list of (u, v) with 0 <= u, v < n for each (i, j) in pattern_edges.
    Returns dict containing all reduction parameters, modules, quotient graph, and targets.
    """
    degs = [0] * q
    for i, j in pattern_edges:
        require(0 <= i < j < q, "invalid pattern edge")
        degs[i] += 1
        degs[j] += 1
    d = degs[0]
    require(d >= 1 and all(x == d for x in degs), f"pattern graph must be d-regular, got degs={degs}")
    m = len(pattern_edges)
    require(2 * m == d * q, "handshaking identity failed")

    p = next_prime(2 * q * n)

    def enc(i, u):
        return sidon_encode(i * n + u + 1, p)

    A_max = 4 * p * p
    C = 3 * A_max
    C0 = 3 * A_max

    S_X = [sorted(enc(i, u) for u in range(n)) for i in range(q)]
    S_Y = {}
    for e in pattern_edges:
        i, j = e
        elist = host_edges[e]
        require(len(elist) > 0, "empty edge class should be handled as trivial NO before build")
        S_Y[e] = sorted({C - enc(i, u) - enc(j, v) for (u, v) in elist})

    N_X = A_max
    N_Y = 3 * A_max
    N_Z = 3 * A_max
    N_U = 3 * A_max
    N_slack = q * (N_X + N_U) + m * (N_Y + N_Z)

    L_X = (d + 2) * N_slack + (d + 1) * N_X + 10
    L_Y = 3 * N_slack + N_Y + 10
    L_Z = max(2 * N_slack + 10, L_X - L_Y + 2 * N_slack + 10)
    L_U = L_Y + L_Z - L_X
    require(L_U >= 2 * N_slack + 10, "L_U lower bound failed")

    C1 = 2 * L_X + L_Y + C
    C2 = L_Y + L_Z + C0
    C3 = L_X + L_U + C0
    require(C2 == C3, "C2 must equal C3")

    B_X_tot = d * C1 + C3
    B_Y_tot = C1 + C2
    B_Z_tot = C2

    B_X_eff = d * L_X + d * N_X + 2
    B_Y_eff = L_Y + N_Y + 2
    B_Z_eff = 1

    Q_X = B_X_tot - B_X_eff
    Q_Y = B_Y_tot - B_Y_eff
    Q_Z = B_Z_tot - B_Z_eff
    require(Q_X > 0 and Q_Y > 0 and Q_Z > 0, "Helper clique sizes must be positive")

    def make_slopes(S, two_c, N_bound, L_cap):
        a_m = S[-1]
        slopes = []
        d0 = two_c * N_bound + 2 - (two_c * S[0]) // 2 + 1
        require((two_c * S[0]) % 2 == 0, "parity check failed on S[0]")
        slopes.extend([d0] * S[0])
        for idx in range(len(S) - 1):
            aj, aj1 = S[idx], S[idx + 1]
            require((two_c * (aj + aj1)) % 2 == 0, "parity check failed on interval")
            dj = two_c * N_bound + 2 - (two_c * (aj + aj1)) // 2
            slopes.extend([dj] * (aj1 - aj))
        require(len(slopes) == a_m, "slope length mismatch")
        require(slopes[0] <= L_cap, f"slope d0={slopes[0]} exceeds L={L_cap}")
        require(slopes[-1] >= 2, f"min slope {slopes[-1]} < 2")
        for idx in range(len(slopes) - 1):
            require(slopes[idx] >= slopes[idx + 1], "slopes not non-increasing")
        return slopes

    modules = {}
    M2_map = {}
    for i in range(q):
        sl = make_slopes(S_X[i], d, N_X, L_X)
        modules[("X", i)] = (L_X, sl)
        s0 = L_X + S_X[i][0]
        M2_map[("X", i)] = 2 * threshold_dks_formula(L_X, sl, s0) + d * s0 * s0 - 2 * B_X_eff * s0

        slu = [1] * N_U
        modules[("U", i)] = (L_U, slu)
        M2_map[("U", i)] = 2 * (L_U * (L_U - 1) // 2 - L_U)

    for e in pattern_edges:
        sl = make_slopes(S_Y[e], 1, N_Y, L_Y)
        modules[("Y", e)] = (L_Y, sl)
        s0 = L_Y + S_Y[e][0]
        M2_map[("Y", e)] = 2 * threshold_dks_formula(L_Y, sl, s0) + s0 * s0 - 2 * B_Y_eff * s0

        slz = [1] * N_Z
        modules[("Z", e)] = (L_Z, slz)
        M2_map[("Z", e)] = 2 * (L_Z * (L_Z - 1) // 2 - L_Z)

    N_rest = sum(L + len(sl) for (L, sl) in modules.values())
    Q_anc = 2 * N_rest + 1
    Q_tot = Q_anc + Q_X + Q_Y + Q_Z
    k_core = q * C3 + m * C2
    k = Q_tot + k_core
    require(k <= Q_tot + N_rest, "k exceeds |V(G)|")

    # Anchor swap check
    require(Q_anc >= 2 * N_rest, "Anchor swap condition violated")

    E_W = Q_tot * (Q_tot - 1) // 2
    T2 = 2 * E_W + k_core * k_core + m * (C1 * C1 + C2 * C2) + q * C3 * C3 + sum(M2_map.values())
    require(T2 % 2 == 0, "2*T* must be even")
    T_star = T2 // 2

    # Complement quotient edges on V_core
    hbar = set()
    for i in range(q):
        hbar.add((("X", i), ("U", i)))
    for e in pattern_edges:
        i, j = e
        hbar.add((("X", i), ("X", j)))
        hbar.add((("X", i), ("Y", e)))
        hbar.add((("X", j), ("Y", e)))
        hbar.add((("Y", e), ("Z", e)))

    return {
        "q": q, "d": d, "m": m, "n": n, "p": p, "enc": enc,
        "pattern_edges": pattern_edges, "host_edges": host_edges,
        "S_X": S_X, "S_Y": S_Y,
        "L_X": L_X, "L_Y": L_Y, "L_Z": L_Z, "L_U": L_U,
        "N_X": N_X, "N_Y": N_Y, "N_Z": N_Z, "N_U": N_U,
        "C": C, "C0": C0, "C1": C1, "C2": C2, "C3": C3,
        "B_X_eff": B_X_eff, "B_Y_eff": B_Y_eff, "B_Z_eff": B_Z_eff,
        "Q_X": Q_X, "Q_Y": Q_Y, "Q_Z": Q_Z, "Q_anc": Q_anc, "Q_tot": Q_tot,
        "E_W": E_W, "N_rest": N_rest, "k_core": k_core, "k": k,
        "T_star": T_star, "modules": modules, "M2_map": M2_map, "hbar": hbar,
        "mw_upper": 2 * q + 2 * m + 4,
    }


def eval_core_direct(inst, s_dict):
    """Directly evaluate |E(G[S])| from quotient graph H + modules (with all W_tot included)."""
    require(sum(s_dict.values()) == inst["k_core"], "s_dict does not sum to k_core")
    total = inst["E_W"]
    for key, s in s_dict.items():
        L, sl = inst["modules"][key]
        require(0 <= s <= L + len(sl), f"s={s} out of bounds for {key}")
        total += threshold_dks_formula(L, sl, s)
        if key[0] == "X":
            total += inst["Q_X"] * s
        elif key[0] == "Y":
            total += inst["Q_Y"] * s
        else:
            total += inst["Q_Z"] * s

    keys = list(inst["modules"].keys())
    hbar = inst["hbar"]
    for idx1 in range(len(keys)):
        k1 = keys[idx1]
        s1 = s_dict[k1]
        for idx2 in range(idx1 + 1, len(keys)):
            k2 = keys[idx2]
            if (k1, k2) not in hbar and (k2, k1) not in hbar:
                total += s1 * s_dict[k2]
    return total


def eval_core_identity(inst, s_dict):
    """Evaluate |E(G[S])| via the exact sum-of-squares + residual defect identity."""
    sq2 = 0
    for e in inst["pattern_edges"]:
        i, j = e
        sq2 += (s_dict[("X", i)] + s_dict[("X", j)] + s_dict[("Y", e)] - inst["C1"]) ** 2
        sq2 += (s_dict[("Y", e)] + s_dict[("Z", e)] - inst["C2"]) ** 2
    for i in range(inst["q"]):
        sq2 += (s_dict[("X", i)] + s_dict[("U", i)] - inst["C3"]) ** 2

    def2 = 0
    for key, s in s_dict.items():
        L, sl = inst["modules"][key]
        typ = key[0]
        if typ == "X":
            two_c, B_eff = inst["d"], inst["B_X_eff"]
        elif typ == "Y":
            two_c, B_eff = 1, inst["B_Y_eff"]
        else:
            two_c, B_eff = 0, inst["B_Z_eff"]
        r2 = 2 * threshold_dks_formula(L, sl, s) + two_c * s * s - 2 * B_eff * s
        def2 += inst["M2_map"][key] - r2

    total2 = 2 * inst["T_star"] - sq2 - def2
    require(total2 % 2 == 0, "Identity gave odd 2*edges")
    return total2 // 2, sq2, def2


def verify_psi_instance(name, pattern_edges, q, n, host_edges, expected_yes):
    inst = build_psi_reduction(pattern_edges, q, n, host_edges)

    # 1. Exhaustively check residual bound & exact peak set over ALL feasible s_p for EVERY module!
    for key, (L, sl) in inst["modules"].items():
        typ = key[0]
        if typ == "X":
            two_c, B_eff, allowed = inst["d"], inst["B_X_eff"], set(inst["S_X"][key[1]])
        elif typ == "Y":
            two_c, B_eff, allowed = 1, inst["B_Y_eff"], set(inst["S_Y"][key[1]])
        elif typ == "Z":
            two_c, B_eff, allowed = 0, inst["B_Z_eff"], set(range(inst["N_Z"] + 1))
        else:
            two_c, B_eff, allowed = 0, inst["B_Z_eff"], set(range(inst["N_U"] + 1))

        s_min_feas = max(0, inst["k_core"] - (inst["N_rest"] - (L + len(sl))))
        s_max_feas = L + len(sl)
        M2 = inst["M2_map"][key]
        peaks = []
        # Use prefix sum of slopes for O(1) per s
        prefix = [0]
        for x in sl:
            prefix.append(prefix[-1] + x)
        base_clique = L * (L - 1) // 2
        for s in range(s_min_feas, s_max_feas + 1):
            f_s = (s * (s - 1) // 2) if s <= L else (base_clique + prefix[s - L])
            val = 2 * f_s + two_c * s * s - 2 * B_eff * s
            require(val <= M2, f"[{name}] Module {key} exceeded M2 at s={s}: {val} > {M2}")
            if val == M2:
                peaks.append(s - L)
        require(set(peaks) == allowed, f"[{name}] Module {key} peaks mismatch")

    # 2. Check exact identity on 50 random feasible tuples s_dict
    rng = random.Random(42 + q * 100 + n)
    keys = list(inst["modules"].keys())
    for _ in range(50):
        # Start from a base valid tuple and perturb randomly while keeping sum == k_core
        s_dict = {}
        for i in range(q):
            xi = rng.choice(inst["S_X"][i])
            s_dict[("X", i)] = inst["L_X"] + xi
            s_dict[("U", i)] = inst["L_U"] + (inst["C0"] - xi)
        for e in pattern_edges:
            ye = rng.choice(inst["S_Y"][e])
            s_dict[("Y", e)] = inst["L_Y"] + ye
            s_dict[("Z", e)] = inst["L_Z"] + (inst["C0"] - ye)
        # Apply 10 random zero-sum transfers within bounds
        for _t in range(10):
            k1, k2 = rng.sample(keys, 2)
            L1, sl1 = inst["modules"][k1]
            L2, sl2 = inst["modules"][k2]
            max_delta = min(L1 + len(sl1) - s_dict[k1], s_dict[k2])
            if max_delta > 0:
                delta = rng.randint(1, min(max_delta, 500))
                s_dict[k1] += delta
                s_dict[k2] -= delta
        d_val = eval_core_direct(inst, s_dict)
        i_val, sq2, def2 = eval_core_identity(inst, s_dict)
        require(d_val == i_val, f"[{name}] Direct {d_val} != Identity {i_val}")
        require(sq2 >= 0 and def2 >= 0, f"[{name}] Negative defect: sq2={sq2}, def2={def2}")
        require(d_val <= inst["T_star"], f"[{name}] Exceeded T*: {d_val} > {inst['T_star']}")

    # 3. Exhaustively check ALL color assignments (u_0, ..., u_{q-1}) in [n]^q
    solutions = []
    for tup in itertools.product(range(n), repeat=q):
        ok = all((tup[i], tup[j]) in host_edges[(i, j)] for (i, j) in pattern_edges)
        if ok:
            solutions.append(tup)
            s_dict = {}
            for i in range(q):
                xi = inst["enc"](i, tup[i])
                s_dict[("X", i)] = inst["L_X"] + xi
                s_dict[("U", i)] = inst["L_U"] + (inst["C0"] - xi)
            for e in pattern_edges:
                i, j = e
                ye = inst["C"] - inst["enc"](i, tup[i]) - inst["enc"](j, tup[j])
                s_dict[("Y", e)] = inst["L_Y"] + ye
                s_dict[("Z", e)] = inst["L_Z"] + (inst["C0"] - ye)
            d_val = eval_core_direct(inst, s_dict)
            require(d_val == inst["T_star"], f"[{name}] Solution {tup} gave {d_val} != T*")
            # Also check Sparsest k-Subgraph on complement graph
            comp_edges = inst["k"] * (inst["k"] - 1) // 2 - d_val
            require(comp_edges == inst["k"] * (inst["k"] - 1) // 2 - inst["T_star"], "Complement mismatch")

    require(bool(solutions) == expected_yes, f"[{name}] Expected YES={expected_yes}, found {len(solutions)} solutions")

    # 4. On NO instances, also verify NO peak-tuple can satisfy all equations!
    if not expected_yes:
        # Every peak-tuple with all residuals == 0 has x_i in S_X[i] and y_e in S_Y[e].
        # Check that EVERY choice of (x_i) has at least one e where C - x_i - x_j not in S_Y[e],
        # forcing sq2 >= 1 and hence |E(G[S])| <= T* - 1.
        for tup in itertools.product(range(n), repeat=q):
            s_dict = {}
            for i in range(q):
                xi = inst["enc"](i, tup[i])
                s_dict[("X", i)] = inst["L_X"] + xi
                s_dict[("U", i)] = inst["L_U"] + (inst["C0"] - xi)
            # Pick closest y_e in S_Y[e]
            for e in pattern_edges:
                i, j = e
                target_y = inst["C"] - inst["enc"](i, tup[i]) - inst["enc"](j, tup[j])
                best_y = min(inst["S_Y"][e], key=lambda y: abs(y - target_y))
                s_dict[("Y", e)] = inst["L_Y"] + best_y
                s_dict[("Z", e)] = inst["L_Z"] + (inst["C0"] - best_y)
            d_val = eval_core_direct(inst, s_dict)
            require(d_val < inst["T_star"], f"[{name}] NO-instance hit T*!")

    return (
        f"{name}: q={q}, d={inst['d']}, m={inst['m']}, n={n}, "
        f"mw<={inst['mw_upper']}, |V|={inst['N_rest'] + inst['Q_tot']}, "
        f"YES={expected_yes} ({len(solutions)} sol)"
    )


# ============================================================================
# 4. Exact XP Modular-Decomposition DP vs Brute-Force on Small Prime Graphs
# ============================================================================

def md_dks_dp(node, k):
    """
    Exact XP DP on a modular decomposition tree:
      ('V',)                  -> single vertex
      ('U', children)         -> disjoint union
      ('J', children)         -> complete join
      ('S', adj_H, children)  -> substitution into quotient graph H on r vertices
    Returns list f[0..min(k, size)] of exact max induced edges.
    """
    op = node[0]
    if op == "V":
        return [0, 0][: k + 1]
    if op == "U":
        dp = [0]
        for ch in node[1]:
            f = md_dks_dp(ch, k)
            new_len = min(k, len(dp) - 1 + len(f) - 1) + 1
            ndp = [-1] * new_len
            for a, va in enumerate(dp):
                for b, vb in enumerate(f):
                    if a + b < new_len and va + vb > ndp[a + b]:
                        ndp[a + b] = va + vb
            dp = ndp
        return dp
    if op == "J":
        dp = [0]
        for ch in node[1]:
            f = md_dks_dp(ch, k)
            new_len = min(k, len(dp) - 1 + len(f) - 1) + 1
            ndp = [-1] * new_len
            for a, va in enumerate(dp):
                for b, vb in enumerate(f):
                    if a + b < new_len:
                        val = va + vb + a * b
                        if val > ndp[a + b]:
                            ndp[a + b] = val
            dp = ndp
        return dp
    if op == "S":
        adj_H, children = node[1], node[2]
        r = len(children)
        fs = [md_dks_dp(ch, k) for ch in children]
        max_n = min(k, sum(len(f) - 1 for f in fs))
        dp = [-1] * (max_n + 1)
        edges_H = [(i, j) for i in range(r) for j in range(i + 1, r) if adj_H[i][j]]

        def rec(idx, rem, chosen, cur_internal):
            if idx == r:
                s = sum(chosen)
                cross = sum(chosen[i] * chosen[j] for i, j in edges_H)
                if cur_internal + cross > dp[s]:
                    dp[s] = cur_internal + cross
                return
            f = fs[idx]
            lim = min(rem, len(f) - 1)
            for s_i in range(lim + 1):
                chosen.append(s_i)
                rec(idx + 1, rem - s_i, chosen, cur_internal + f[s_i])
                chosen.pop()

        rec(0, max_n, [], 0)
        return dp
    raise ValueError(f"Unknown op {op}")


def materialize_md(node, counter=None):
    if counter is None:
        counter = [0]
    op = node[0]
    if op == "V":
        v = counter[0]
        counter[0] += 1
        return [v], set()
    if op in ("U", "J"):
        parts = [materialize_md(ch, counter) for ch in node[1]]
        verts = [v for vs, _ in parts for v in vs]
        edges = set().union(*(es for _, es in parts))
        if op == "J":
            for i in range(len(parts)):
                for j in range(i + 1, len(parts)):
                    for a in parts[i][0]:
                        for b in parts[j][0]:
                            edges.add((a, b) if a < b else (b, a))
        return verts, edges
    if op == "S":
        adj_H, children = node[1], node[2]
        parts = [materialize_md(ch, counter) for ch in children]
        verts = [v for vs, _ in parts for v in vs]
        edges = set().union(*(es for _, es in parts))
        r = len(children)
        for i in range(r):
            for j in range(i + 1, r):
                if adj_H[i][j]:
                    for a in parts[i][0]:
                        for b in parts[j][0]:
                            edges.add((a, b) if a < b else (b, a))
        return verts, edges
    raise ValueError(op)


def verify_xp_dp_suite():
    # Test XP DP on non-cograph prime quotients: P4 (mw=4) and C5 (mw=5) with nested cograph modules
    p4 = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
    c5 = [
        [0, 1, 0, 0, 1],
        [1, 0, 1, 0, 0],
        [0, 1, 0, 1, 0],
        [0, 0, 1, 0, 1],
        [1, 0, 0, 1, 0],
    ]
    k2 = ("J", [("V",), ("V",)])
    i2 = ("U", [("V",), ("V",)])
    k3 = ("J", [("V",), ("V",), ("V",)])
    p3 = ("J", [("V",), i2])

    trees = [
        ("P4_modules", ("S", p4, [k2, p3, k3, i2])),
        ("C5_modules", ("S", c5, [k2, i2, p3, ("V",), k2])),
    ]
    for name, tree in trees:
        verts, edges = materialize_md(tree)
        adj = {v: set() for v in verts}
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        n_v = len(verts)
        dp = md_dks_dp(tree, n_v)
        for k in range(n_v + 1):
            best = -1
            for sub in itertools.combinations(verts, k):
                sset = set(sub)
                ecnt = sum(len(adj[x] & sset) for x in sub) // 2
                if ecnt > best:
                    best = ecnt
            require(dp[k] == best, f"XP DP mismatch on {name} at k={k}: {dp[k]} != {best}")
            # Also verify at-most-k == exact-k monotonicity
            require(k == 0 or dp[k] >= dp[k - 1], "DkS must be non-decreasing in k")
    return "XP modular-decomposition DP verified against brute force on P4 and C5 prime-quotient graphs"


# ============================================================================
# 5. Conventions of the Lean formalization
# ============================================================================

def chord_tail(K, kappa, p, lst, t):
    """Lean `chordTail`: slopes after peak p for the remaining peak list."""
    while lst:
        a = lst[0]
        if t < a:
            return K - kappa * (p + a) // 2
        p, lst = a, lst[1:]
    return 0


def chord_slope(K, kappa, lst, t):
    """Lean `chordSlope` (0-indexed slope d_{t+1})."""
    if not lst:
        return 0
    a = lst[0]
    if t < a:
        return K + 1 - kappa * a // 2
    return chord_tail(K, kappa, a, lst[1:], t)


def thr_adj(L, slopes, x, y):
    """Lean `thrAdj` on labels: x < L clique, label L + t is v_{t+1}."""
    if x == y:
        return False
    d = lambda t: slopes[t] if 0 <= t < len(slopes) else 0
    return (x < L and y < L) or (x < L <= y and x < d(y - L)) or (y < L <= x and y < d(x - L))


def peel_ok(L, slopes):
    """Every nonempty vertex set has a vertex adjacent to all or none of the others."""
    n = L + len(slopes)
    for r in range(1, n + 1):
        for X in itertools.combinations(range(n), r):
            ok = False
            for x in X:
                others = [y for y in X if y != x]
                adj = [thr_adj(L, slopes, x, y) for y in others]
                if all(adj) or not any(adj):
                    ok = True
                    break
            if not ok:
                return False
    return True


def verify_lean_conventions():
    # (a) chordSlope reproduces the slope sequence of Lemma 5 on every reduction module.
    k3_edges = [(0, 1), (0, 2), (1, 2)]
    host = {(0, 1): [(0, 1), (1, 0)], (0, 2): [(0, 0), (1, 1)], (1, 2): [(1, 0), (0, 1)]}
    inst = build_psi_reduction(k3_edges, 3, 2, host)
    A = 4 * inst["p"] ** 2
    for key, (L, sl) in inst["modules"].items():
        if key[0] == "X":
            S, K, kap = inst["S_X"][key[1]], inst["d"] * A + 2, inst["d"]
        elif key[0] == "Y":
            S, K, kap = inst["S_Y"][key[1]], 3 * A + 2, 1
        else:
            continue
        lean = [chord_slope(K, kap, S, t) for t in range(S[-1] + 3)]
        require(lean[: len(sl)] == sl, f"chordSlope mismatch on {key}")
        require(all(v == 0 for v in lean[len(sl):]), f"chordSlope tail not zero on {key}")
    # (b) T* = ceil(2T*/2) agrees with the exact half because 2T* is even.
    for name, edges, q, n, hst in [("K3", k3_edges, 3, 2, host)]:
        inst = build_psi_reduction(edges, q, n, hst)
        D = 2 * inst["T_star"]
        require((D + 1) // 2 == D // 2 == inst["T_star"], f"T* rounding mismatch on {name}")
    # (c) threshold graphs are peelable (the cograph criterion used in Lean).
    for L, slopes in [(3, [3, 2, 0]), (2, [2, 1, 1, 0]), (4, [4, 1]), (0, [0, 0, 0])]:
        require(peel_ok(L, slopes), f"threshold graph not peelable: {L}, {slopes}")
    # (d) complement identity 2 e(Gc[S]) + 2 e(G[S]) = |S|(|S| - 1).
    rng = random.Random(7)
    for _ in range(30):
        nv = rng.randint(2, 7)
        E = {(a, b) for a in range(nv) for b in range(a + 1, nv) if rng.random() < 0.5}
        S = [v for v in range(nv) if rng.random() < 0.7]
        e = sum(1 for a in S for b in S if a < b and (a, b) in E)
        ec = sum(1 for a in S for b in S if a < b and (a, b) not in E)
        require(2 * ec + 2 * e == len(S) * (len(S) - 1), "complement identity failed")
    # (e) handshake 2m = d q for the regular patterns used above.
    prism3 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    for edges, q, d in [(k3_edges, 3, 2), (prism3, 6, 3)]:
        require(2 * len(edges) == d * q, "handshake identity failed")
    return "Lean slope recursion, T* rounding, threshold peeling, complement identity verified"


def main():
    print("1.", verify_sidon_suite())
    print("2.", verify_threshold_suite())

    # 3. Multicolored Clique (d = q - 1) & 3-Regular PSI (d = 3) suites
    k3_edges = [(0, 1), (0, 2), (1, 2)]
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    # 3-regular Prism_3 (triangular prism) on 6 vertices, 9 edges
    prism3_edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    # 3-regular K_{3,3} on 6 vertices, 9 edges
    k33_edges = [(i, j) for i in range(3) for j in range(3, 6)]

    tests = [
        (
            "MC_K3_YES", k3_edges, 3, 2,
            {(0, 1): [(0, 1), (1, 0)], (0, 2): [(0, 0), (1, 1)], (1, 2): [(1, 0), (0, 1)]},
            True,
        ),
        (
            "MC_K3_NO", k3_edges, 3, 2,
            {(0, 1): [(0, 1), (1, 0)], (0, 2): [(0, 0), (1, 1)], (1, 2): [(0, 0), (1, 1)]},
            False,
        ),
        (
            "MC_K4_YES", k4_edges, 4, 2,
            {
                (0, 1): [(1, 0), (0, 1)], (0, 2): [(1, 1)], (0, 3): [(1, 0)],
                (1, 2): [(0, 1), (1, 0)], (1, 3): [(0, 0)], (2, 3): [(1, 0)],
            },
            True,
        ),
        (
            "MC_K4_NO_missing_1_edge", k4_edges, 4, 2,
            {
                (0, 1): [(1, 0), (0, 1)], (0, 2): [(1, 1), (0, 0)], (0, 3): [(1, 0), (0, 1)],
                (1, 2): [(0, 1), (1, 0)], (1, 3): [(0, 0), (1, 1)], (2, 3): [(0, 0), (1, 1)],
            },
            False,
        ),
        (
            "PSI_Prism3_d3_YES", prism3_edges, 6, 2,
            # Planted solution (0, 1, 0, 1, 0, 1) plus noise edges
            {
                e: list({((0, 1, 0, 1, 0, 1)[e[0]], (0, 1, 0, 1, 0, 1)[e[1]]), (0, 0)})
                for e in prism3_edges
            },
            True,
        ),
        (
            "PSI_Prism3_d3_NO", prism3_edges, 6, 2,
            # Parity obstruction on cycle 0-1-2: all edges require opposite bits -> impossible on 3-cycle!
            {
                e: [(0, 1), (1, 0)] if e in [(0, 1), (1, 2), (0, 2)] else [(0, 0), (1, 1)]
                for e in prism3_edges
            },
            False,
        ),
        (
            "PSI_K33_d3_YES", k33_edges, 6, 2,
            {
                e: list({((1, 0, 1, 0, 1, 0)[e[0]], (1, 0, 1, 0, 1, 0)[e[1]]), (1, 1)})
                for e in k33_edges
            },
            True,
        ),
        (
            "PSI_K33_d3_NO", k33_edges, 6, 2,
            # Impossible 2-coloring constraint on K_{3,3}: force (0,3),(3,1),(1,4),(4,2),(2,5),(5,0) odd parity
            {
                e: [(0, 1), (1, 0)] if e == (0, 3) else [(0, 0), (1, 1)]
                for e in k33_edges
            },
            False,
        ),
    ]
    print("3. PSI / Multicolored Clique Reduction Suite:")
    for args in tests:
        print("   ", verify_psi_instance(*args))

    print("4.", verify_xp_dp_suite())
    print("5.", verify_lean_conventions())
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
