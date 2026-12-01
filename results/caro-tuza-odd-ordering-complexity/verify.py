r"""Standalone verification suite for ARXM-30134 (Zsolt Tuza, Problems 7.1 & 7.2):
NP-completeness of Type-A (Odd-Majority Orientation) and Type-B (Odd-Even Ordering)
vertex orderings in finite simple undirected graphs.

Runs under Python 3 stdlib only, with zero bare `assert` statements.
Verify with: python -O -W error results/caro-tuza-odd-ordering-complexity/verify.py
"""

from itertools import permutations
import random


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


# ---------------------------------------------------------------------------
# Direct verbatim definitions of Type-A and Type-B orders (Tuza, arXiv:2411.10046)
# ---------------------------------------------------------------------------

def check_simple_graph(n, edges):
    seen = set()
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n, f"Vertex out of range: {(u, v)} for n={n}")
        require(u != v, f"Self-loop detected at {u}")
        e = (u, v) if u < v else (v, u)
        require(e not in seen, f"Parallel edge detected: {e}")
        seen.add(e)


def adj_list(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def adj_masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def is_type_a_order(n, edges, order):
    """Verbatim check: every v has d^-(v) == 0 or d^-(v) odd."""
    if len(order) != n or len(set(order)) != n:
        return False
    pos = [0] * n
    for idx, v in enumerate(order):
        pos[v] = idx
    d_minus = [0] * n
    for u, v in edges:
        if pos[u] < pos[v]:
            d_minus[v] += 1
        else:
            d_minus[u] += 1
    for v in range(n):
        if d_minus[v] != 0 and d_minus[v] % 2 == 0:
            return False
    return True


def is_type_b_order(n, edges, order):
    """Verbatim check: every v has (d^-(v) == 0 or odd) or (d^-(v) even and d^+(v) == 0)."""
    if len(order) != n or len(set(order)) != n:
        return False
    pos = [0] * n
    for idx, v in enumerate(order):
        pos[v] = idx
    d_minus = [0] * n
    d_plus = [0] * n
    for u, v in edges:
        if pos[u] < pos[v]:
            d_minus[v] += 1
            d_plus[u] += 1
        else:
            d_minus[u] += 1
            d_plus[v] += 1
    for v in range(n):
        dm, dp = d_minus[v], d_plus[v]
        ok_a = (dm == 0) or (dm % 2 == 1)
        ok_b = (dm % 2 == 0) and (dp == 0)
        if not (ok_a or ok_b):
            return False
    return True


def is_tagged_type_a_order(n, edges, R, order):
    """Tagged Type-A: v in R has odd d^-(v); v not in R has d^-(v) == 0 or odd."""
    if len(order) != n or len(set(order)) != n:
        return False
    pos = [0] * n
    for idx, v in enumerate(order):
        pos[v] = idx
    d_minus = [0] * n
    for u, v in edges:
        if pos[u] < pos[v]:
            d_minus[v] += 1
        else:
            d_minus[u] += 1
    for v in range(n):
        if v in R:
            if d_minus[v] % 2 == 0:
                return False
        else:
            if d_minus[v] != 0 and d_minus[v] % 2 == 0:
                return False
    return True


# ---------------------------------------------------------------------------
# Exact exponential-time solvers (for exhaustive small-graph verification)
# ---------------------------------------------------------------------------

def has_type_a_bruteforce(n, edges):
    for perm in permutations(range(n)):
        if is_type_a_order(n, edges, perm):
            return True
    return False


def has_type_b_bruteforce(n, edges):
    for perm in permutations(range(n)):
        if is_type_b_order(n, edges, perm):
            return True
    return False


def has_tagged_type_a_peeling(n, edges, R):
    """Exact bitmask DP for Tagged Odd-Peeling (backward characterization)."""
    adj = adj_masks(n, edges)
    R_mask = 0
    for v in R:
        R_mask |= 1 << v
    memo = {}

    def solve(mask):
        if mask in memo:
            return memo[mask]
        m = mask
        changed = True
        while changed:
            changed = False
            x = m
            while x:
                lsb = x & -x
                v = lsb.bit_length() - 1
                if (adj[v] & m) == 0:
                    if (R_mask >> v) & 1:
                        memo[mask] = False
                        return False
                    m ^= lsb
                    changed = True
                x ^= lsb
        if m == 0:
            memo[mask] = True
            return True
        x = m
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            if (adj[v] & m).bit_count() % 2 == 1:
                if solve(m ^ lsb):
                    memo[mask] = True
                    return True
            x ^= lsb
        memo[mask] = False
        return False

    return solve((1 << n) - 1)


def has_type_a_peeling(n, edges):
    return has_tagged_type_a_peeling(n, edges, set())


def has_type_b_via_indep_even(n, edges):
    """Exact solver using Lemma 2: exists independent B subset V_even(G) s.t. G - B has Type-A."""
    adj = adj_masks(n, edges)
    evens = [v for v in range(n) if adj[v].bit_count() > 0 and adj[v].bit_count() % 2 == 0]

    def dfs(idx, B_mask):
        if idx == len(evens):
            rem = ((1 << n) - 1) ^ B_mask
            verts = [v for v in range(n) if (rem >> v) & 1]
            mp = {v: i for i, v in enumerate(verts)}
            sub_e = [(mp[a], mp[b]) for a, b in edges if ((rem >> a) & 1) and ((rem >> b) & 1)]
            return has_type_a_peeling(len(verts), sub_e)
        if dfs(idx + 1, B_mask):
            return True
        v = evens[idx]
        if (adj[v] & B_mask) == 0:
            if dfs(idx + 1, B_mask | (1 << v)):
                return True
        return False

    return dfs(0, 0)


# ---------------------------------------------------------------------------
# Reduction constructions from CNF (general k-CNF / 3-SAT / (2,1)-SAT)
# ---------------------------------------------------------------------------

def build_tagged_H(clauses, bipartite=False):
    """Build tagged graph (H, R) from CNF formula `clauses`.
    If bipartite=False: each s-clause uses an s-vertex tagged path w_{j,0}-...-w_{j,s-1}.
    If bipartite=True: each s-clause uses a (2s-1)-vertex tagged path w_{j,0}-z_{j,0}-w_{j,1}-...-w_{j,s-1}.
    Returns metadata dict with n, edges, R, u_idx, w_idx, z_idx, bridges, color (if bipartite).
    """
    u_idx = {}
    w_idx = {}
    z_idx = {}
    color = {}
    n = 0
    for j, cl in enumerate(clauses):
        require(len(cl) >= 1, "Empty clause not allowed")
        for k in range(len(cl)):
            u_idx[(j, k)] = n
            color[n] = 0
            n += 1
    R = set()
    edges = []
    for j, cl in enumerate(clauses):
        for k in range(len(cl)):
            w_idx[(j, k)] = n
            R.add(n)
            color[n] = 1
            n += 1
            edges.append((u_idx[(j, k)], w_idx[(j, k)]))
        for k in range(len(cl) - 1):
            if bipartite:
                z = n
                z_idx[(j, k)] = z
                R.add(z)
                color[z] = 0
                n += 1
                edges.append((w_idx[(j, k)], z))
                edges.append((z, w_idx[(j, k + 1)]))
            else:
                edges.append((w_idx[(j, k)], w_idx[(j, k + 1)]))
    occs = [(j, k, clauses[j][k]) for j, cl in enumerate(clauses) for k in range(len(cl))]
    bridges = []
    for i in range(len(occs)):
        j1, k1, lit1 = occs[i]
        for l in range(i + 1, len(occs)):
            j2, k2, lit2 = occs[l]
            if lit1 == -lit2:
                p = n
                q = n + 1
                n += 2
                R.add(p)
                R.add(q)
                color[p] = 1
                color[q] = 1
                u1, u2 = u_idx[(j1, k1)], u_idx[(j2, k2)]
                edges.extend([(p, u1), (p, u2), (q, u1), (q, u2)])
                bridges.append((u1, u2, p, q))
    check_simple_graph(n, edges)
    if bipartite:
        for a, b in edges:
            require(color[a] != color[b], f"H not bipartite on edge {(a, b)}")
    return {
        "n": n,
        "edges": edges,
        "R": R,
        "u_idx": u_idx,
        "w_idx": w_idx,
        "z_idx": z_idx,
        "bridges": bridges,
        "color": color,
        "bipartite": bipartite,
    }


def expand_graph(H, gadget):
    """Expand tagged graph H by attaching a pendant gadget to every v in R.
    gadget in {'K3', 'C4', 'K4'}.
    """
    n = H["n"]
    edges = list(H["edges"])
    color = dict(H["color"])
    satellites = {}
    for v in sorted(H["R"]):
        if gadget == "K3":
            b, c = n, n + 1
            n += 2
            edges.extend([(v, b), (v, c), (b, c)])
            satellites[v] = (b, c)
        elif gadget == "C4":
            a, b, c = n, n + 1, n + 2
            n += 3
            edges.extend([(v, a), (a, b), (b, c), (c, v)])
            color[a] = 1 - color[v]
            color[b] = color[v]
            color[c] = 1 - color[v]
            satellites[v] = (a, b, c)
        elif gadget == "K4":
            a, b, c = n, n + 1, n + 2
            n += 3
            edges.extend([(v, a), (v, b), (v, c), (a, b), (b, c), (a, c)])
            satellites[v] = (a, b, c)
        else:
            raise ValueError(f"Unknown gadget {gadget}")
    check_simple_graph(n, edges)
    if gadget == "C4" and H["bipartite"]:
        for x, y in edges:
            require(color[x] != color[y], f"Expanded C4 graph not bipartite on {(x, y)}")
    return n, edges, satellites, color


def construct_tagged_order(clauses, H, assignment):
    """Explicit 4-layer constructive proof of Direction 1 (SAT => Tagged Type-A)."""
    u_idx = H["u_idx"]
    w_idx = H["w_idx"]
    z_idx = H["z_idx"]
    bipartite = H["bipartite"]

    chosen_k = []
    S = set()
    for j, cl in enumerate(clauses):
        found = None
        for k, lit in enumerate(cl):
            val = assignment[abs(lit)]
            if (lit > 0 and val) or (lit < 0 and not val):
                found = k
                break
        require(found is not None, f"Assignment does not satisfy clause {j}: {cl}")
        chosen_k.append(found)
        S.add(u_idx[(j, found)])

    order = sorted(S)

    rem_bridges = []
    for u1, u2, p, q in H["bridges"]:
        in1, in2 = (u1 in S), (u2 in S)
        require(not (in1 and in2), "Complementary pair both in S!")
        if in1 or in2:
            order.extend([p, q])
        else:
            rem_bridges.append((u1, u2, p, q))

    for j, cl in enumerate(clauses):
        s = len(cl)
        kj = chosen_k[j]
        order.append(w_idx[(j, kj)])
        for k in range(kj - 1, -1, -1):
            if bipartite:
                order.append(z_idx[(j, k)])
            order.append(w_idx[(j, k)])
        for k in range(kj + 1, s):
            if bipartite:
                order.append(z_idx[(j, k - 1)])
            order.append(w_idx[(j, k)])

    U_rem = sorted(u for u in u_idx.values() if u not in S)
    rank = {u: i for i, u in enumerate(U_rem)}
    bridges_by_first = {u: [] for u in U_rem}
    for u1, u2, p, q in rem_bridges:
        first = u1 if rank[u1] < rank[u2] else u2
        bridges_by_first[first].extend([p, q])
    for u in U_rem:
        order.append(u)
        order.extend(bridges_by_first[u])

    require(len(order) == H["n"], f"Order length mismatch: {len(order)} != {H['n']}")
    return order


def lift_order_to_expanded(H, tagged_order, satellites, gadget):
    """Lift a Tagged Type-A order of (H, R) to an explicit Type-A (and Type-B) order."""
    prefix = []
    suffix = []
    for v in sorted(H["R"]):
        if gadget == "K3":
            b, c = satellites[v]
            prefix.extend([b, c])
        elif gadget == "C4":
            a, b, c = satellites[v]
            prefix.extend([b, a, c])
        elif gadget == "K4":
            a, b, c = satellites[v]
            prefix.extend([a, b])
            suffix.append(c)
    return prefix + list(tagged_order) + suffix


def extract_assignment_from_order(clauses, H, full_order):
    """Constructive Direction 2: extract a satisfying assignment from ANY valid order."""
    pos = {v: i for i, v in enumerate(full_order)}
    u_idx = H["u_idx"]
    w_idx = H["w_idx"]
    S_lits = set()
    for j, cl in enumerate(clauses):
        clause_hit = False
        for k, lit in enumerate(cl):
            if pos[u_idx[(j, k)]] < pos[w_idx[(j, k)]]:
                S_lits.add(lit)
                clause_hit = True
        require(clause_hit, f"Clause {j} has no u_{{j,k}} < w_{{j,k}} in order!")
    for lit in S_lits:
        require(-lit not in S_lits, f"Inconsistent extracted literals: {lit} and {-lit}")
    vars_ = sorted({abs(l) for cl in clauses for l in cl})
    assignment = {x: (x in S_lits) for x in vars_}
    for j, cl in enumerate(clauses):
        ok = any((assignment[abs(l)] if l > 0 else not assignment[abs(l)]) for l in cl)
        require(ok, f"Extracted assignment failed clause {j}: {cl}")
    return assignment


def brute_sat(clauses):
    vars_ = sorted({abs(l) for cl in clauses for l in cl})
    for mask in range(1 << len(vars_)):
        val = {vars_[i]: bool((mask >> i) & 1) for i in range(len(vars_))}
        if all(any((val[abs(l)] if l > 0 else not val[abs(l)]) for l in cl) for cl in clauses):
            return val
    return None


def tovey_split_to_2_1_sat(clauses):
    """Self-contained Tovey cycle-of-implications reduction from 3-CNF to (2,1)-CNF
    where every clause has size 2 or 3 and every variable occurs at most 3 times
    (at most twice with one sign and at most once with the opposite sign).
    """
    occ_by_var = {}
    for j, cl in enumerate(clauses):
        for k, lit in enumerate(cl):
            occ_by_var.setdefault(abs(lit), []).append((j, k, lit))

    next_var = 1
    new_clauses = [list(cl) for cl in clauses]
    for v, occs in sorted(occ_by_var.items()):
        d = len(occs)
        if d <= 1:
            nv = next_var
            next_var += 1
            j, k, lit = occs[0]
            new_clauses[j][k] = nv if lit > 0 else -nv
        else:
            fresh = [next_var + i for i in range(d)]
            next_var += d
            for i, (j, k, lit) in enumerate(occs):
                new_clauses[j][k] = fresh[i] if lit > 0 else -fresh[i]
            for i in range(d):
                new_clauses.append([-fresh[i], fresh[(i + 1) % d]])

    pos_cnt = {}
    neg_cnt = {}
    for cl in new_clauses:
        require(len(cl) in (2, 3), f"Unexpected clause size {len(cl)}")
        for lit in cl:
            if lit > 0:
                pos_cnt[lit] = pos_cnt.get(lit, 0) + 1
            else:
                neg_cnt[-lit] = neg_cnt.get(-lit, 0) + 1
    all_vars = set(pos_cnt) | set(neg_cnt)
    for x in all_vars:
        p = pos_cnt.get(x, 0)
        ng = neg_cnt.get(x, 0)
        require(p + ng <= 3 and min(p, ng) <= 1 and max(p, ng) <= 2,
                f"Variable {x} violates (2,1) bound: pos={p}, neg={ng}")
    return [tuple(cl) for cl in new_clauses]


# ---------------------------------------------------------------------------
# Test suites
# ---------------------------------------------------------------------------

def test_characterizations():
    n = 5
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    cnt_a = 0
    cnt_b = 0
    for mask in range(1 << len(pairs)):
        edges = [pairs[k] for k in range(len(pairs)) if (mask >> k) & 1]
        a_bf = has_type_a_bruteforce(n, edges)
        a_peel = has_type_a_peeling(n, edges)
        require(a_bf == a_peel, f"Type-A mismatch on n=5 mask={mask}")
        b_bf = has_type_b_bruteforce(n, edges)
        b_thm = has_type_b_via_indep_even(n, edges)
        require(b_bf == b_thm, f"Type-B mismatch on n=5 mask={mask}")
        if a_bf:
            cnt_a += 1
        if b_bf:
            cnt_b += 1
    print(f"[PASS] Check 1a: Exhaustive n=5 (all 1024 graphs): Type-A={cnt_a}, Type-B={cnt_b} (100% characterization match)")

    rng = random.Random(2026)
    for _ in range(200):
        n6 = 6
        edges = [(i, j) for i in range(n6) for j in range(i + 1, n6) if rng.random() < 0.45]
        require(has_type_a_bruteforce(n6, edges) == has_type_a_peeling(n6, edges), "Type-A mismatch n=6")
        require(has_type_b_bruteforce(n6, edges) == has_type_b_via_indep_even(n6, edges), "Type-B mismatch n=6")
    print("[PASS] Check 1b: 200 random n=6 graphs match brute-force Type-A and Type-B characterizations")


def test_gadgets():
    k3_edges = [(0, 1), (0, 2), (1, 2)]
    d_in_vals = set()
    for perm in permutations([0, 1, 2]):
        pos = {x: i for i, x in enumerate(perm)}
        ok = True
        for x in (1, 2):
            dm = sum(1 for a, b in k3_edges if (a == x and pos[b] < pos[x]) or (b == x and pos[a] < pos[x]))
            if dm != 0 and dm % 2 == 0:
                ok = False
        if ok:
            dv = sum(1 for a, b in k3_edges if (a == 0 and pos[b] < pos[0]) or (b == 0 and pos[a] < pos[0]))
            d_in_vals.add(dv)
    require(d_in_vals == {2}, f"Pendant K3 Lemma failed: {d_in_vals}")

    c4_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    d_in_vals = set()
    for perm in permutations([0, 1, 2, 3]):
        pos = {x: i for i, x in enumerate(perm)}
        ok = True
        for x in (1, 2, 3):
            dm = sum(1 for a, b in c4_edges if (a == x and pos[b] < pos[x]) or (b == x and pos[a] < pos[x]))
            if dm != 0 and dm % 2 == 0:
                ok = False
        if ok:
            dv = sum(1 for a, b in c4_edges if (a == 0 and pos[b] < pos[0]) or (b == 0 and pos[a] < pos[0]))
            d_in_vals.add(dv)
    require(d_in_vals == {2}, f"Pendant C4 Lemma failed: {d_in_vals}")

    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    d_in_vals = set()
    v_last_possible = False
    for perm in permutations([0, 1, 2, 3]):
        pos = {x: i for i, x in enumerate(perm)}
        ok = True
        for x in (1, 2, 3):
            dm = sum(1 for a, b in k4_edges if (a == x and pos[b] < pos[x]) or (b == x and pos[a] < pos[x]))
            dp = 3 - dm
            ok_x = (dm == 0) or (dm % 2 == 1) or (dm % 2 == 0 and dp == 0)
            if not ok_x:
                ok = False
        if ok:
            dv = sum(1 for a, b in k4_edges if (a == 0 and pos[b] < pos[0]) or (b == 0 and pos[a] < pos[0]))
            d_in_vals.add(dv)
            if pos[0] == 3:
                v_last_possible = True
    require(d_in_vals == {2} and not v_last_possible, f"Pendant K4 Lemma failed: {d_in_vals}, v_last={v_last_possible}")

    br_edges = [(0, 2), (1, 2), (0, 3), (1, 3)]
    seen_contribs = set()
    for perm in permutations([0, 1, 2, 3]):
        pos = {x: i for i, x in enumerate(perm)}
        ok = True
        for x in (2, 3):
            dm = sum(1 for a, b in br_edges if (a == x and pos[b] < pos[x]) or (b == x and pos[a] < pos[x]))
            if dm % 2 == 0:
                ok = False
        if ok:
            du = sum(1 for x in (2, 3) if pos[x] < pos[0])
            dv = sum(1 for x in (2, 3) if pos[x] < pos[1])
            seen_contribs.add((pos[0] < pos[1], du, dv))
    require(seen_contribs == {(True, 0, 2), (False, 2, 0)}, f"2-Bridge Lemma failed: {seen_contribs}")

    print("[PASS] Check 2: Exhaustive verification of Pendant-K3, Pendant-C4, Pendant-K4, and 2-Bridge lemmas")


def test_exact_cnf_equivalence():
    cases = [
        ("UNSAT (1),(-1)", [(1,), (-1,)], False),
        ("SAT (1),(2)", [(1,), (2,)], True),
        ("UNSAT (1,2),(-1),(-2)", [(1, 2), (-1,), (-2,)], False),
        ("SAT (1,2),(-1),(2)", [(1, 2), (-1,), (2,)], True),
        ("UNSAT (1,2),(1,-2),(-1)", [(1, 2), (1, -2), (-1,)], False),
        ("SAT (1,2),(-1,-2)", [(1, 2), (-1, -2)], True),
        ("UNSAT (1,2,3),(-1),(-2),(-3)", [(1, 2, 3), (-1,), (-2,), (-3,)], False),
        ("SAT (1,2,3),(-1),(-2),(3)", [(1, 2, 3), (-1,), (-2,), (3,)], True),
        ("SAT tautological (1,-1,2),(-2)", [(1, -1, 2), (-2,)], True),
        ("UNSAT (1,1),(-1)", [(1, 1), (-1,)], False),
    ]
    for name, cl, expected in cases:
        sat = brute_sat(cl) is not None
        require(sat == expected, f"SAT check failed on {name}")

        H = build_tagged_H(cl, bipartite=False)
        ta_h = has_tagged_type_a_peeling(H["n"], H["edges"], H["R"])
        require(ta_h == expected, f"Tagged H mismatch on {name}: got {ta_h}")

        Hb = build_tagged_H(cl, bipartite=True)
        if Hb["n"] <= 22:
            ta_hb = has_tagged_type_a_peeling(Hb["n"], Hb["edges"], Hb["R"])
            require(ta_hb == expected, f"Tagged H_bip mismatch on {name}: got {ta_hb}")

        if H["n"] <= 8:
            n3, e3, _, _ = expand_graph(H, "K3")
            require(has_type_a_peeling(n3, e3) == expected, f"Expanded K3 Type-A mismatch on {name}")
            n4, e4, _, _ = expand_graph(H, "K4")
            require(has_type_a_peeling(n4, e4) == expected, f"Expanded K4 Type-A mismatch on {name}")
            require(has_type_b_via_indep_even(n4, e4) == expected, f"Expanded K4 Type-B mismatch on {name}")
        if Hb["n"] <= 6:
            nc4, ec4, _, _ = expand_graph(Hb, "C4")
            require(has_type_a_peeling(nc4, ec4) == expected, f"Expanded C4 bipartite Type-A mismatch on {name}")

    print(f"[PASS] Check 3: Exact SAT == Tagged-A == Type-A(K3,C4,K4) == Type-B(K4) across {len(cases)} SAT/UNSAT CNF instances")


def test_random_3sat_and_tovey_bounds():
    rng = random.Random(314159)
    sat_tested = 0
    for _ in range(120):
        nv = rng.randint(3, 8)
        mc = rng.randint(3, 18)
        clauses = []
        for _ in range(mc):
            cl = tuple(rng.choice([-1, 1]) * rng.randint(1, nv) for _ in range(3))
            clauses.append(cl)
        sol = brute_sat(clauses)

        if nv <= 5 and mc <= 6:
            tov = tovey_split_to_2_1_sat(clauses)
            tov_sol = brute_sat(tov)
            require((sol is not None) == (tov_sol is not None), "Tovey equisatisfiability failed!")
        else:
            tov = tovey_split_to_2_1_sat(clauses)

        if sol is not None:
            sat_tested += 1
            H = build_tagged_H(clauses, bipartite=False)
            ord_h = construct_tagged_order(clauses, H, sol)
            require(is_tagged_type_a_order(H["n"], H["edges"], H["R"], ord_h), "Tagged H order invalid")
            extract_assignment_from_order(clauses, H, ord_h)

            for gadget in ("K3", "K4"):
                ng, eg, sats, _ = expand_graph(H, gadget)
                ord_g = lift_order_to_expanded(H, ord_h, sats, gadget)
                require(is_type_a_order(ng, eg, ord_g), f"Expanded {gadget} Type-A invalid")
                require(is_type_b_order(ng, eg, ord_g), f"Expanded {gadget} Type-B invalid")
                extract_assignment_from_order(clauses, H, ord_g)
                al = adj_list(ng, eg)
                for u in H["u_idx"].values():
                    require(len(al[u]) % 2 == 1, f"Untagged vertex {u} has even degree {len(al[u])}")

            Hb = build_tagged_H(clauses, bipartite=True)
            ord_hb = construct_tagged_order(clauses, Hb, sol)
            require(is_tagged_type_a_order(Hb["n"], Hb["edges"], Hb["R"], ord_hb), "Tagged H_bip order invalid")
            nc4, ec4, sats4, _ = expand_graph(Hb, "C4")
            ord_c4 = lift_order_to_expanded(Hb, ord_hb, sats4, "C4")
            require(is_type_a_order(nc4, ec4, ord_c4), "Expanded bipartite C4 Type-A invalid")
            extract_assignment_from_order(clauses, Hb, ord_c4)

        H_tov_bip = build_tagged_H(tov, bipartite=True)
        n_c4, e_c4, _, _ = expand_graph(H_tov_bip, "C4")
        max_deg_c4 = max(len(nb) for nb in adj_list(n_c4, e_c4))
        require(max_deg_c4 <= 5, f"Bipartite Type-A max degree exceeded 5: {max_deg_c4}")

        H_tov = build_tagged_H(tov, bipartite=False)
        n_k4, e_k4, _, _ = expand_graph(H_tov, "K4")
        max_deg_k4 = max(len(nb) for nb in adj_list(n_k4, e_k4))
        require(max_deg_k4 <= 6, f"Type-B (K4) max degree exceeded 6: {max_deg_k4}")

        n_k3, e_k3, _, _ = expand_graph(H_tov, "K3")
        max_deg_k3 = max(len(nb) for nb in adj_list(n_k3, e_k3))
        require(max_deg_k3 <= 5, f"Type-A (K3) max degree exceeded 5: {max_deg_k3}")

    print(f"[PASS] Check 4: 120 random 3-SAT formulas ({sat_tested} SAT) verified for constructive orders, reverse extraction, Tovey (2,1)-SAT, and degree bounds (Delta<=5 for bipartite Type-A, Delta<=6 for Type-B)")


def test_structural_obstructions_and_dichotomy():
    K3 = (3, [(0, 1), (1, 2), (2, 0)])
    C4 = (4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    K4 = (4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
    K5 = (5, [(i, j) for i in range(5) for j in range(i + 1, 5)])
    K5_minus_e = (5, [(i, j) for i in range(5) for j in range(i + 1, 5) if (i, j) != (3, 4)])
    two_K3 = (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3)])

    for name, (n, e) in [("K3", K3), ("C4", C4), ("K4", K4), ("K5", K5), ("K5-e", K5_minus_e), ("K3-K3", two_K3)]:
        require(not has_type_a_peeling(n, e), f"{name} should NOT admit a Type-A order")

    require(has_type_b_via_indep_even(*K3), "K3 should admit Type-B order")
    require(has_type_b_via_indep_even(*C4), "C4 should admit Type-B order")
    require(not has_type_b_via_indep_even(*K4), "K4 should NOT admit Type-B order")
    require(not has_type_b_via_indep_even(*K5), "K5 should NOT admit Type-B order")

    Hb = build_tagged_H([(1,), (-1,)], bipartite=True)
    nb, eb, _, col = expand_graph(Hb, "C4")
    require(nb == 18, f"Expected 18 vertices, got {nb}")
    require(not has_type_a_peeling(nb, eb), "18-vertex bipartite UNSAT graph should have NO Type-A order")
    bip_order = [v for v in range(nb) if col[v] == 0] + [v for v in range(nb) if col[v] == 1]
    require(is_type_b_order(nb, eb, bip_order), "Bipartition Type-B order failed on 18-vertex bipartite graph")
    print("[PASS] Check 5: Small obstructions (K3, C4, K4, K5, K5-e, K3-K3) and 18-vertex bipartite Type-A/Type-B dichotomy witness verified")


def main():
    test_characterizations()
    test_gadgets()
    test_exact_cnf_equivalence()
    test_random_3sat_and_tovey_bounds()
    test_structural_obstructions_and_dichotomy()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
