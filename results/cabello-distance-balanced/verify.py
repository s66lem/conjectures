"""
Checks for "Making graphs distance-balanced" (S. Cabello, Dagstuhl 09511 open problems;
Cabello-Luksic, Electron. J. Combin. 18(1) (2011) #P49).

1. Theorem 1: builds H(G0, k) (Dominating Set -> DBEA with budget 2k), checks every
   hypothesis of the Lean structure `AddFrame` on it, checks that the 2k solution edges of a
   dominating set balance H, and that mismatched / non-dominating edge sets do not.
2. Theorem 2: compares the FPT procedures and the Lean candidate families
   (`addCandidates`, `delCandidates`) with exhaustive search, and checks the bound
   (2k^2+1)^k on the family size.
3. Theorem 3: builds H_del(G, k) (cubic Dominating Set -> DBED / Strong-DBED with budget n),
   checks every hypothesis of the Lean structure `DelFrame`, and the solution / rejection
   behaviour.
4. Lemma 2.1 of Cabello-Luksic and the identity sigma(v) + deg(v) = 2(N-1) + excess(v) on
   random small graphs.

Standard library only; run as `python -O -W error verify.py`.
"""

from collections import deque
from itertools import combinations
import random


def fail(msg):
    raise RuntimeError(msg)


def check(cond, msg):
    if not cond:
        fail(msg)


def bfs_distances(adj, start):
    n = len(adj)
    dist = [-1] * n
    dist[start] = 0
    q = deque([start])
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = du
                q.append(w)
    return dist


def all_pairs_profiles(adj):
    """Returns (connected, diameter, transmissions, distance_degree_profiles)."""
    n = len(adj)
    diam = 0
    trans = []
    profiles = []
    for v in range(n):
        d = bfs_distances(adj, v)
        if any(x == -1 for x in d):
            return False, -1, [], []
        md = max(d)
        if md > diam:
            diam = md
        trans.append(sum(d))
        prof = [0] * (n)
        for x in d:
            prof[x] += 1
        profiles.append(tuple(prof))
    return True, diam, trans, profiles


def is_distance_balanced(adj):
    conn, _, trans, _ = all_pairs_profiles(adj)
    return conn and len(set(trans)) == 1


def is_strongly_distance_balanced(adj):
    n = len(adj)
    if n == 0:
        return True
    d0 = len(adj[0])
    if any(len(adj[v]) != d0 for v in range(1, n)):
        return False
    # Bitset BFS with early exit on profile mismatch
    masks = [0] * n
    for u in range(n):
        mk = 0
        for v in adj[u]:
            mk |= (1 << v)
        masks[u] = mk
    full = (1 << n) - 1
    first_prof = None
    for u in range(n):
        visited = 1 << u
        frontier = visited
        prof = [1]
        while frontier:
            nxt = 0
            x = frontier
            while x:
                lsb = x & -x
                w = lsb.bit_length() - 1
                nxt |= masks[w]
                x ^= lsb
            nxt &= ~visited
            if nxt == 0:
                break
            prof.append(nxt.bit_count())
            visited |= nxt
            frontier = nxt
        if visited != full:
            return False
        pt = tuple(prof)
        if first_prof is None:
            first_prof = pt
        elif pt != first_prof:
            return False
    return True


def finish_padding_graph(adj, P, D):
    """
    Completes internal edges inside P (of size L divisible by 4) so every p in P
    reaches degree D, given that need(p) = D - deg(p) lies in {r_min, r_min+1},
    sum(need) is even, 2 <= r_min, and r_max <= L/2 - 2.
    """
    L = len(P)
    check(L % 4 == 0, f"L={L} must be divisible by 4")
    need = [D - len(adj[p]) for p in P]
    r_min = min(need)
    r_max = max(need)
    check(r_max - r_min <= 1, f"P need spread > 1: {r_min}..{r_max}")
    check(r_min >= 2, f"r_min={r_min} < 2")
    check(r_max <= L // 2 - 2, f"r_max={r_max} > L/2 - 2 = {L // 2 - 2}")

    high = [P[i] for i in range(L) if need[i] == r_min + 1]
    low = [P[i] for i in range(L) if need[i] == r_min]
    check(len(high) % 2 == 0, f"Odd number of high-remainder vertices in P: {len(high)}")
    t = len(high) // 2

    P_ord = [None] * L
    for j in range(t):
        P_ord[j] = high[j]
        P_ord[L // 2 + j] = high[t + j]
    rem_pos = [j for j in range(L) if P_ord[j] is None]
    for pos, v in zip(rem_pos, low):
        P_ord[pos] = v

    def add_e(u, v):
        if u == v or v in adj[u]:
            fail(f"Duplicate or loop edge inside P: {u} - {v}")
        adj[u].add(v)
        adj[v].add(u)

    for step in range(1, r_min // 2 + 1):
        for i in range(L):
            add_e(P_ord[i], P_ord[(i + step) % L])

    if r_min % 2 == 1:
        s_odd = L // 2 - 1  # odd because L % 4 == 0 => L // 2 is even
        check(s_odd > r_min // 2, f"s_odd={s_odd} collides with circulant step {r_min // 2}")
        for j in range(L // 2):
            add_e(P_ord[2 * j], P_ord[(2 * j + s_odd) % L])

    for j in range(t):
        add_e(P_ord[j], P_ord[L // 2 + j])


# =============================================================================
# THEOREM 1: W[2]-hardness & ETH lower bound for DBEA (regular, diameter 3)
# =============================================================================

def build_dbea_reduction(G0_adj, k):
    """
    Reduction from Dominating Set (G0, k) (m >= 1, k >= 2) to DBEA (H, 2k).
    H is D-regular of diameter 3.
    """
    m = len(G0_adj)
    check(m >= 1 and k >= 2, f"Invalid Dominating Set parameters: m={m}, k={k}")
    n = m + 8 * k + 2

    # Build closed neighborhoods for color classes S_0..S_{k-1}
    closed_nbhds = [set(G0_adj[v]) | {v} for v in range(m)]
    S_sets = [closed_nbhds + [set() for _ in range(n - m)] for _ in range(k)]

    b = 6
    M0 = 6 * k * n + 3 * m + 18 * k + 32
    while M0 % 4 != 0:
        M0 += 1
    c = 4 * M0
    D = c + b  # 4*M0 + 6, even
    L = 5 * M0  # divisible by 4 since M0 % 4 == 0

    rev = []

    def add_v(label):
        idx = len(rev)
        rev.append(label)
        return idx

    z = add_v(("z",))
    zp = [add_v(("zp", i)) for i in range(k)]
    S = [[add_v(("S", i, a)) for a in range(n)] for i in range(k)]
    Sp = [[add_v(("Sp", i, a)) for a in range(n)] for i in range(k)]
    U = [add_v(("U", t)) for t in range(m)]
    B0 = [add_v(("B0", r)) for r in range(b)]
    Bi = [[add_v(("Bi", i, r)) for r in range(b)] for i in range(k)]
    # Two-half C0: C0_halves[0] (size 2*M0) joined to B0[0..2], Bi[i][0..2];
    #              C0_halves[1] (size 2*M0) joined to B0[3..5], Bi[i][3..5].
    C0_halves = [[add_v(("C0", h, q)) for q in range(2 * M0)] for h in range(2)]
    C0 = C0_halves[0] + C0_halves[1]
    P = [add_v(("P", p)) for p in range(L)]

    N = len(rev)
    adj = [set() for _ in range(N)]

    def add_e(u, v):
        if u == v or v in adj[u]:
            fail(f"Duplicate or loop edge: {rev[u]} - {rev[v]}")
        adj[u].add(v)
        adj[v].add(u)

    # 1. Co-matching between S_i and S'_i
    for i in range(k):
        for a in range(n):
            for a2 in range(n):
                if a != a2:
                    add_e(S[i][a], Sp[i][a2])

    # 2. Incidence edges between S_i and U
    for i in range(k):
        for a in range(n):
            for t in S_sets[i][a]:
                add_e(S[i][a], U[t])

    # 3. Edges from z to B0 and C0
    for x in B0:
        add_e(z, x)
    for y in C0:
        add_e(z, y)

    # 4. Edges from z'_i to B_i and C0
    for i in range(k):
        for x in Bi[i]:
            add_e(zp[i], x)
        for y in C0:
            add_e(zp[i], y)

    # 5. Edges from B0 to all S
    for x in B0:
        for i in range(k):
            for u in S[i]:
                add_e(x, u)

    # 6. Edges from B_i to all S', all U, and all S_j (j != i)
    for i in range(k):
        for x in Bi[i]:
            for j in range(k):
                for u in Sp[j]:
                    add_e(x, u)
                if j != i:
                    for u in S[j]:
                        add_e(x, u)
            for u in U:
                add_e(x, u)

    # 7. Half h in {0, 1} of C0 joined to B0[3h..3h+2] and Bi[i][3h..3h+2] for all i
    for h in range(2):
        for y in C0_halves[h]:
            for r in range(3 * h, 3 * h + 3):
                add_e(y, B0[r])
                for i in range(k):
                    add_e(y, Bi[i][r])

    # 8. Pad V0 = C0 (half-grouped) + B0 (ordered 0..5) + B1..Bk + S + S' + U into P
    V0 = (
        C0
        + B0
        + [x for grp in Bi for x in grp]
        + [u for grp in S for u in grp]
        + [u for grp in Sp for u in grp]
        + U
    )
    ptr = 0
    for v in V0:
        df = D - len(adj[v])
        check(0 <= df <= L, f"Bad deficit {df} for {rev[v]} (D={D}, L={L})")
        for _ in range(df):
            add_e(v, P[ptr])
            ptr = (ptr + 1) % L

    # 9. Finish internal edges inside P
    finish_padding_graph(adj, P, D)

    return {
        "adj": adj,
        "rev": rev,
        "z": z,
        "zp": zp,
        "S": S,
        "Sp": Sp,
        "U": U,
        "B0": B0,
        "Bi": Bi,
        "C0": C0,
        "P": P,
        "D": D,
        "n": n,
        "m": m,
        "k": k,
    }


def check_add_frame(name, data, G0, d3_pairs):
    """Checks each field of the Lean structure `AddFrame` on H(G0, k)."""
    adj = data["adj"]
    z, zp, S, Sp, U = data["z"], data["zp"], data["S"], data["Sp"], data["U"]
    k, n, m = data["k"], data["n"], data["m"]
    active = {z, *zp, *U}
    for i in range(k):
        active.update(S[i])
        active.update(Sp[i])
    aux = [v for v in range(len(adj)) if v not in active]
    # far_of_dist and the three dist_* fields: the distance-3 pairs are exactly FarRel.
    far = set()
    for i in range(k):
        for a in range(n):
            far.add(frozenset((z, Sp[i][a])))
            far.add(frozenset((zp[i], S[i][a])))
    for b in range(m):
        far.add(frozenset((z, U[b])))
    check({frozenset(p) for p in d3_pairs} == far, f"{name}: distance-3 pairs differ from FarRel")
    # hub_adj, shub_adj
    check(all(w not in active for w in adj[z]), f"{name}: hub_adj fails")
    check(all(w not in active for i in range(k) for w in adj[zp[i]]), f"{name}: shub_adj fails")
    pos_s = {S[i][a]: (i, a) for i in range(k) for a in range(n)}
    pos_sp = {Sp[i][a]: (i, a) for i in range(k) for a in range(n)}
    u_set = set(U)
    for i in range(k):
        for a in range(n):
            s = S[i][a]
            # sel_shd
            for j in range(k):
                for b in range(n):
                    check((Sp[j][b] in adj[s]) == (i == j and a != b), f"{name}: sel_shd fails")
            # sel_elt: s_{i,a} t_b iff a < m and v_b in N[v_a]
            for b in range(m):
                want = a < m and (b == a or b in G0[a])
                check((U[b] in adj[s]) == want, f"{name}: sel_elt fails")
            # sel_act: active neighbours of s_{i,a} are shadows or universe vertices
            for w in adj[s]:
                if w in active:
                    check(w in pos_sp or w in u_set, f"{name}: sel_act fails")
            # shd_act: active neighbours of s'_{i,a} lie in S_i
            for w in adj[Sp[i][a]]:
                if w in active:
                    check(w in pos_s and pos_s[w][0] == i, f"{name}: shd_act fails")
    check(m + 4 * k < n, f"{name}: slots fails")
    check(4 * k < len(aux), f"{name}: aux_large fails")


def verify_theorem_1():
    print("[Theorem 1] Verifying W[2]-hardness DBEA construction on regular diameter-3 graphs...")
    # Instances: (name, G0_adj, k, dominating_set_or_None)
    # 1. Path P4 (0-1-2-3), k=2, dom set {1, 2} (overlapping closed nbhd at 1,2)
    P4 = [[1], [0, 2], [1, 3], [2]]
    # 2. Cycle C5, k=2, dom set {0, 2} (non-overlapping except 1)
    C5 = [[1, 4], [0, 2], [1, 3], [2, 4], [3, 0]]
    # 3. Disconnected graph K2 u K1 (0-1, 2), k=2, dom set {0, 2}
    disc = [[1], [0], []]
    # 4. Path P5 (0-1-2-3-4), k=3, dom set {0, 2, 4} (k=3 test, also tests non-minimal/duplicate)
    P5 = [[1], [0, 2], [1, 3], [2, 4], [3]]

    # Verify all-pairs exact distances on diameter-<=3 graphs using integer adjacency bitmasks.
    def exact_distances_bitset(adj):
        n = len(adj)
        masks = [0] * n
        for u in range(n):
            mk = 0
            for v in adj[u]:
                mk |= (1 << v)
            masks[u] = mk
        full = (1 << n) - 1
        d3_pairs = set()
        trans = [0] * n
        max_d = 0
        for u in range(n):
            d1 = masks[u]
            # d2 = union of masks[w] for w in adj[u], minus {u} and d1
            d2_or = 0
            for w in adj[u]:
                d2_or |= masks[w]
            seen = (1 << u) | d1
            d2 = d2_or & ~seen
            seen2 = seen | d2
            rem = full ^ seen2
            if rem == 0:
                if d2 != 0 and max_d < 2:
                    max_d = 2
                elif max_d < 1:
                    max_d = 1
                trans[u] = d1.bit_count() + 2 * d2.bit_count()
            else:
                # Check if everything in rem is at distance 3
                d3_or = 0
                x = d2
                while x:
                    lsb = x & -x
                    w = lsb.bit_length() - 1
                    d3_or |= masks[w]
                    x ^= lsb
                d3 = d3_or & rem
                if d3 != rem:
                    # distance >= 4 exists -> fall back to BFS for exact transmission
                    d = bfs_distances(adj, u)
                    check(all(val >= 0 for val in d), "Graph disconnected!")
                    md = max(d)
                    if md > max_d:
                        max_d = md
                    trans[u] = sum(d)
                    for v in range(u + 1, n):
                        if d[v] == 3:
                            d3_pairs.add((u, v))
                else:
                    if max_d < 3:
                        max_d = 3
                    trans[u] = d1.bit_count() + 2 * d2.bit_count() + 3 * d3.bit_count()
                    x = d3
                    while x:
                        lsb = x & -x
                        v = lsb.bit_length() - 1
                        if v > u:
                            d3_pairs.add((u, v))
                        x ^= lsb
        return max_d, d3_pairs, trans

    for name, G0, k, dom in [
        ("K2_u_K1 (m=3, k=2)", disc, 2, [0, 2]),
        ("P4 (m=4, k=2)", P4, 2, [1, 2]),
        ("C5 (m=5, k=2)", C5, 2, [0, 2]),
        ("P4_alt (m=4, k=2, dom={0,2})", P4, 2, [0, 2]),
    ]:
        data = build_dbea_reduction(G0, k)
        adj = data["adj"]
        N = len(adj)
        D = data["D"]
        z, zp, S, Sp, U = data["z"], data["zp"], data["S"], data["Sp"], data["U"]
        aux_nodes = set(data["B0"]) | {x for g in data["Bi"] for x in g} | set(data["C0"]) | set(data["P"])

        # Check D-regularity
        degs = {len(adj[v]) for v in range(N)}
        check(degs == {D}, f"{name}: not D-regular: {degs}")

        # Check N(z) <= Aux and N(zp[i]) <= Aux
        check(adj[z].issubset(aux_nodes), f"{name}: N(z) not in Aux")
        for i in range(k):
            check(adj[zp[i]].issubset(aux_nodes), f"{name}: N(zp[{i}]) not in Aux")

        # Check exact diameter 3 and exact set of distance-3 pairs
        diam, d3_pairs, trans_H = exact_distances_bitset(adj)
        check(diam == 3, f"{name}: diameter(H)={diam} != 3")

        expected_d3 = set()
        for i in range(k):
            for s in S[i]:
                expected_d3.add((min(zp[i], s), max(zp[i], s)))
            for sp in Sp[i]:
                expected_d3.add((min(z, sp), max(z, sp)))
        for t in U:
            expected_d3.add((min(z, t), max(z, t)))
        check(d3_pairs == expected_d3, f"{name}: d3_pairs mismatch ({len(d3_pairs)} vs {len(expected_d3)})")

        # Forward direction: add F = {z - S[i][dom[i]], zp[i] - Sp[i][dom[i]]}
        adj2 = [set(s) for s in adj]
        for i, a in enumerate(dom):
            adj2[z].add(S[i][a])
            adj2[S[i][a]].add(z)
            adj2[zp[i]].add(Sp[i][a])
            adj2[Sp[i][a]].add(zp[i])
        diam2, _, trans2 = exact_distances_bitset(adj2)
        tau = 2 * (N - 1) - D
        check(set(trans2) == {tau}, f"{name}: H+F not distance-balanced: {set(trans2)}")
        check(diam2 == 3, f"{name}: expected diam(H+F)=3, got {diam2}")
        # Verify H+F is NOT strongly distance-balanced (degrees differ: deg(z)=D+k != D)
        check(len(adj2[z]) == D + k and len(adj2[data["B0"][0]]) == D, "Unexpected degrees in H+F")

        # Adversarial soundness checks on bad edge sets of size 2k:
        # (a) Mismatched choice: z - S[0][dom[0]] paired with zp[0] - Sp[0][dom[0]+1]
        adj_mis = [set(s) for s in adj]
        for i, a in enumerate(dom):
            adj_mis[z].add(S[i][a])
            adj_mis[S[i][a]].add(z)
            a_sp = (a + 1) if i == 0 else a
            adj_mis[zp[i]].add(Sp[i][a_sp])
            adj_mis[Sp[i][a_sp]].add(zp[i])
        _, _, trans_mis = exact_distances_bitset(adj_mis)
        check(len(set(trans_mis)) > 1, f"{name}: mismatched F unexpectedly balanced!")
        check(trans_mis[S[0][dom[0]]] == tau - 1, f"{name}: mismatched drop check failed")

        # (b) Non-dominating choice (e.g., picking empty sets for all colors)
        adj_empty = [set(s) for s in adj]
        empty_idx = data["m"]
        for i in range(k):
            adj_empty[z].add(S[i][empty_idx])
            adj_empty[S[i][empty_idx]].add(z)
            adj_empty[zp[i]].add(Sp[i][empty_idx])
            adj_empty[Sp[i][empty_idx]].add(zp[i])
        _, _, trans_emp = exact_distances_bitset(adj_empty)
        check(len(set(trans_emp)) > 1, f"{name}: non-dominating F unexpectedly balanced!")
        check(trans_emp[U[0]] == tau + 1, f"{name}: uncovered element drop check failed")

        # (c) Verify Strong-DBEA returns NO on this exact same regular graph H!
        check(not solve_strong_dbea(adj, 2 * k), f"{name}: Strong-DBEA should be NO on regular non-DDR H!")

        check_add_frame(name, data, G0, d3_pairs)

        print(f"  OK {name}: N={N}, D={D}, diam(H)=3, |d3|={len(d3_pairs)}, tau={tau}, H+F balanced, Strong-DBEA=NO")


# =============================================================================
# THEOREM 2: Exact FPT algorithms for Strong-DBEA and Strong-DBED
# =============================================================================

def _generate_edge_sets_matching_deficits(vertices, avail_edges, deficits, idx, chosen, results):
    """Exact backtracking over edges inside avail_edges realizing exact degree map `deficits`."""
    if all(d == 0 for d in deficits.values()):
        results.append(tuple(chosen))
        return
    if idx == len(avail_edges):
        return
    # Pruning: check remaining capacity for every vertex
    rem_deg = {v: 0 for v in vertices}
    for j in range(idx, len(avail_edges)):
        u, v = avail_edges[j]
        rem_deg[u] += 1
        rem_deg[v] += 1
    for v in vertices:
        if deficits[v] > rem_deg[v]:
            return
    u, v = avail_edges[idx]
    if deficits[u] > 0 and deficits[v] > 0:
        deficits[u] -= 1
        deficits[v] -= 1
        chosen.append((u, v))
        _generate_edge_sets_matching_deficits(vertices, avail_edges, deficits, idx + 1, chosen, results)
        chosen.pop()
        deficits[u] += 1
        deficits[v] += 1
    _generate_edge_sets_matching_deficits(vertices, avail_edges, deficits, idx + 1, chosen, results)


def solve_strong_dbea(adj, k):
    """Exact FPT algorithm for Strongly Distance-Balanced Edge Addition (Theorem 2)."""
    n = len(adj)
    if is_strongly_distance_balanced(adj):
        return True
    if k == 0:
        return False

    if n <= 2 * k:
        non_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if v not in adj[u]]
        for r in range(1, min(k, len(non_edges)) + 1):
            for F in combinations(non_edges, r):
                adj2 = [set(s) for s in adj]
                for u, v in F:
                    adj2[u].add(v)
                    adj2[v].add(u)
                if is_strongly_distance_balanced(adj2):
                    return True
        return False

    # Case n > 2k: unique target degree D* = max deg(G)
    degs = [len(adj[v]) for v in range(n)]
    D_star = max(degs)
    U = [v for v in range(n) if degs[v] < D_star]
    s = sum(D_star - degs[v] for v in U)
    if s == 0 or s % 2 == 1 or s > 2 * k:
        return False
    avail = [(U[i], U[j]) for i in range(len(U)) for j in range(i + 1, len(U)) if U[j] not in adj[U[i]]]
    deficits = {v: D_star - degs[v] for v in U}
    candidates = []
    _generate_edge_sets_matching_deficits(U, avail, deficits, 0, [], candidates)
    for F in candidates:
        adj2 = [set(s_nb) for s_nb in adj]
        for u, v in F:
            adj2[u].add(v)
            adj2[v].add(u)
        if is_strongly_distance_balanced(adj2):
            return True
    return False


def solve_strong_dbed(adj, k):
    """Exact FPT algorithm for Strongly Distance-Balanced Edge Deletion (Theorem 2)."""
    n = len(adj)
    if is_strongly_distance_balanced(adj):
        return True
    if k == 0:
        return False

    if n <= 2 * k:
        edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
        for r in range(1, min(k, len(edges)) + 1):
            for F in combinations(edges, r):
                adj2 = [set(s) for s in adj]
                for u, v in F:
                    adj2[u].remove(v)
                    adj2[v].remove(u)
                if is_strongly_distance_balanced(adj2):
                    return True
        return False

    # Case n > 2k: unique target degree D* = min deg(G)
    degs = [len(adj[v]) for v in range(n)]
    D_star = min(degs)
    U = [v for v in range(n) if degs[v] > D_star]
    s = sum(degs[v] - D_star for v in U)
    if s == 0 or s % 2 == 1 or s > 2 * k:
        return False
    avail = [(U[i], U[j]) for i in range(len(U)) for j in range(i + 1, len(U)) if U[j] in adj[U[i]]]
    deficits = {v: degs[v] - D_star for v in U}
    candidates = []
    _generate_edge_sets_matching_deficits(U, avail, deficits, 0, [], candidates)
    for F in candidates:
        adj2 = [set(s_nb) for s_nb in adj]
        for u, v in F:
            adj2[u].remove(v)
            adj2[v].remove(u)
        if is_strongly_distance_balanced(adj2):
            return True
    return False


def brute_strong_dbea(adj, k):
    n = len(adj)
    if is_strongly_distance_balanced(adj):
        return True
    non_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if v not in adj[u]]
    for r in range(1, min(k, len(non_edges)) + 1):
        for F in combinations(non_edges, r):
            adj2 = [set(s) for s in adj]
            for u, v in F:
                adj2[u].add(v)
                adj2[v].add(u)
            if is_strongly_distance_balanced(adj2):
                return True
    return False


def brute_strong_dbed(adj, k):
    n = len(adj)
    if is_strongly_distance_balanced(adj):
        return True
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    for r in range(1, min(k, len(edges)) + 1):
        for F in combinations(edges, r):
            adj2 = [set(s) for s in adj]
            for u, v in F:
                adj2[u].remove(v)
                adj2[v].remove(u)
            if is_strongly_distance_balanced(adj2):
                return True
    return False


def verify_theorem_2():
    print("[Theorem 2] Cross-checking FPT algorithms for Strong-DBEA & Strong-DBED against brute force...")
    rng = random.Random(20260401)
    checked = 0
    yes_add = 0
    yes_del = 0

    # Test structured + random connected graphs on n=4..7, k=0..3 (covers both n <= 2k and n > 2k!)
    test_graphs = []
    # Cycles with 1 chord, paths, complete minus 1..2 edges, prism minus 1 edge, random connected
    for n in [4, 5, 6, 7]:
        # Path
        adj = [set() for _ in range(n)]
        for i in range(n - 1):
            adj[i].add(i + 1)
            adj[i + 1].add(i)
        test_graphs.append(adj)
        # Cycle + 1 chord
        adj = [set() for _ in range(n)]
        for i in range(n):
            adj[i].add((i + 1) % n)
            adj[(i + 1) % n].add(i)
        adj[0].add(2)
        adj[2].add(0)
        test_graphs.append(adj)
        # Complete minus 1 or 2 edges
        for drop in [1, 2]:
            adj = [set(range(n)) - {i} for i in range(n)]
            for d in range(drop):
                u, v = 2 * d, 2 * d + 1
                if v < n:
                    adj[u].remove(v)
                    adj[v].remove(u)
            test_graphs.append(adj)
        # Random connected graphs
        for _ in range(12):
            adj = [set() for _ in range(n)]
            for i in range(1, n):
                p = rng.randrange(i)
                adj[i].add(p)
                adj[p].add(i)
            prob = rng.uniform(0.2, 0.7)
            for u in range(n):
                for v in range(u + 1, n):
                    if v not in adj[u] and rng.random() < prob:
                        adj[u].add(v)
                        adj[v].add(u)
            test_graphs.append(adj)

    for adj in test_graphs:
        n = len(adj)
        max_k = 3 if n <= 6 else 2
        for k in range(0, max_k + 1):
            r_add = solve_strong_dbea(adj, k)
            b_add = brute_strong_dbea(adj, k)
            check(r_add == b_add, f"Strong-DBEA mismatch at n={n}, k={k}: fpt={r_add}, brute={b_add}")
            r_del = solve_strong_dbed(adj, k)
            b_del = brute_strong_dbed(adj, k)
            check(r_del == b_del, f"Strong-DBED mismatch at n={n}, k={k}: fpt={r_del}, brute={b_del}")
            checked += 1
            if r_add:
                yes_add += 1
            if r_del:
                yes_del += 1
    print(f"  OK {checked} (graph, k) pairs verified with 100% exact brute-force match (YES_add={yes_add}, YES_del={yes_del})")

    # The Lean candidate families `addCandidates` / `delCandidates`.
    fam_checked = 0
    for adj in test_graphs:
        n = len(adj)
        max_k = 3 if n <= 6 else 2
        for k in range(0, max_k + 1):
            for mode in ("add", "del"):
                fam = lean_candidates(adj, k, mode)
                check(len(fam) <= (2 * k * k + 1) ** k, f"candidate bound fails ({mode}, n={n}, k={k})")
                via_fam = any(is_strongly_distance_balanced(apply_edges(adj, E, mode)) for E in fam)
                brute = brute_strong_dbea(adj, k) if mode == "add" else brute_strong_dbed(adj, k)
                check(via_fam == brute, f"candidate family mismatch ({mode}, n={n}, k={k})")
                fam_checked += 1
    print(f"  OK {fam_checked} Lean candidate families agree with brute force and have size <= (2k^2+1)^k")


def lean_candidates(adj, k, mode):
    """`addCandidates` / `delCandidates` from the Lean file, as lists of edge tuples."""
    n = len(adj)
    degs = [len(adj[v]) for v in range(n)]
    if n <= 2 * k:
        base = list(range(n))
    elif mode == "add":
        base = [v for v in range(n) if degs[v] < max(degs)]
    else:
        base = [v for v in range(n) if degs[v] > min(degs)]
    if len(base) > 2 * k:
        return []
    want_edge = mode == "del"
    pairs = [(u, v) for u, v in combinations(base, 2) if (v in adj[u]) == want_edge]
    fam = []
    for r in range(0, min(k, len(pairs)) + 1):
        fam.extend(combinations(pairs, r))
    return fam


def apply_edges(adj, E, mode):
    adj2 = [set(s) for s in adj]
    for u, v in E:
        if mode == "add":
            adj2[u].add(v)
            adj2[v].add(u)
        else:
            adj2[u].discard(v)
            adj2[v].discard(u)
    return adj2


# =============================================================================
# Lemma 2.1 of Cabello-Luksic and the transmission identity
# =============================================================================

def verify_lemma_a():
    print("[Lemma 2.1] Diameter <= 2: balanced <=> strongly balanced <=> regular; sigma identity...")
    rng = random.Random(20261201)
    seen_diam2 = 0
    for _ in range(400):
        n = rng.randrange(3, 9)
        adj = [set() for _ in range(n)]
        for i in range(1, n):
            p = rng.randrange(i)
            adj[i].add(p)
            adj[p].add(i)
        prob = rng.uniform(0.1, 0.9)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < prob:
                    adj[u].add(v)
                    adj[v].add(u)
        conn, diam, trans, _ = all_pairs_profiles(adj)
        check(conn, "random graph should be connected")
        for v in range(n):
            d = bfs_distances(adj, v)
            excess = sum(max(x - 2, 0) for x in d)
            check(trans[v] + len(adj[v]) == 2 * (n - 1) + excess, "transmission identity fails")
        regular = len({len(s) for s in adj}) == 1
        db = is_distance_balanced(adj)
        sdb = is_strongly_distance_balanced(adj)
        check(db or not sdb, "strongly balanced but not balanced")
        check(regular or not sdb, "strongly balanced but not regular")
        if diam <= 2:
            seen_diam2 += 1
            check(db == regular and sdb == regular, "Lemma 2.1 fails")
    # regular diameter-2 examples: K_5, C_4, C_5
    for adj in ([set(range(5)) - {i} for i in range(5)],
                [{1, 3}, {0, 2}, {1, 3}, {0, 2}],
                [{1, 4}, {0, 2}, {1, 3}, {2, 4}, {3, 0}]):
        check(is_strongly_distance_balanced(adj) and is_distance_balanced(adj), "regular diam-2 example")
    print(f"  OK 400 random connected graphs ({seen_diam2} of diameter <= 2)")


# =============================================================================
# THEOREM 3: NP-completeness of DBED & Strong-DBED on diameter-2 graphs
# =============================================================================

def build_dbed_reduction(G_adj, k):
    """
    Reduction from Dom_3 (cubic graph G on n >= 6 even vertices, 2 <= k <= 3n/8)
    to diameter-2 DBED / Strong-DBED (H_del, n).
    """
    n = len(G_adj)
    check(n >= 6 and n % 2 == 0, f"n={n} must be even >= 6")
    check(all(len(G_adj[v]) == 3 for v in range(n)), "G must be cubic")
    check(2 <= k <= (3 * n) // 8, f"k={k} out of range for n={n}")

    a = 8 * n
    c = 12 * n
    b = n + a - 2 * k  # 9n - 2k
    if (b + c + k) % 2 == 1:
        c += 1
    D = b + c + k  # even
    L = 14 * n  # divisible by 4 since n is even

    rev = []

    def add_v(label):
        idx = len(rev)
        rev.append(label)
        return idx

    z = add_v(("z",))
    w0 = add_v(("w0",))
    V = [add_v(("V", v)) for v in range(n)]
    A = [add_v(("A", i)) for i in range(a)]
    B = [add_v(("B", i)) for i in range(b)]
    C = [add_v(("C", i)) for i in range(c)]
    P = [add_v(("P", i)) for i in range(L)]

    N = len(rev)
    adj = [set() for _ in range(N)]

    def add_e(u, v):
        if u == v or v in adj[u]:
            fail(f"Duplicate or loop edge in H_del: {rev[u]} - {rev[v]}")
        adj[u].add(v)
        adj[v].add(u)

    for u in range(n):
        for v in G_adj[u]:
            if u < v:
                add_e(V[u], V[v])
    for v in V:
        add_e(z, v)
        add_e(w0, v)
    for y in B:
        add_e(z, y)
    for y in C:
        add_e(z, y)
        add_e(w0, y)
    for x in A:
        add_e(w0, x)
        for v in V:
            add_e(x, v)
        for y in C:
            add_e(x, y)

    ptr = 0
    for x in A:
        for _ in range(2 * n):
            add_e(x, B[ptr])
            ptr = (ptr + 1) % b

    ptr = 0
    for y in B:
        for _ in range(9 * n):
            add_e(y, C[ptr])
            ptr = (ptr + 1) % c

    V_set = set(V)
    ptr = 0
    for v in C + A + B + V:
        target = (D + 1) if v in V_set else D
        df = target - len(adj[v])
        check(0 <= df <= L, f"Bad deficit {df} for {rev[v]}")
        for _ in range(df):
            add_e(v, P[ptr])
            ptr = (ptr + 1) % L

    finish_padding_graph(adj, P, D)
    return {
        "adj": adj,
        "rev": rev,
        "z": z,
        "w0": w0,
        "V": V,
        "A": A,
        "B": B,
        "C": C,
        "P": P,
        "D": D,
        "n": n,
        "k": k,
    }


def verify_theorem_3():
    print("[Theorem 3] Verifying NP-completeness DBED & Strong-DBED construction on diameter-2 graphs...")
    G_K33 = [[3, 4, 5], [3, 4, 5], [3, 4, 5], [0, 1, 2], [0, 1, 2], [0, 1, 2]]
    G_prism = [[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 4, 5], [1, 3, 5], [2, 3, 4]]
    G_Q3 = [[1, 2, 4], [0, 3, 5], [0, 3, 6], [1, 2, 7], [0, 5, 6], [1, 4, 7], [2, 4, 7], [3, 5, 6]]
    G_petersen = [
        [1, 4, 5], [0, 2, 6], [1, 3, 7], [2, 4, 8], [3, 0, 9],
        [0, 7, 8], [1, 8, 9], [2, 9, 5], [3, 5, 6], [4, 6, 7],
    ]

    cases = [
        ("K3,3 (n=6, k=2)", G_K33, 2, {0, 3}, {0, 1}),
        ("Prism K3xK2 (n=6, k=2)", G_prism, 2, {0, 4}, {0, 1}),
        ("Cube Q3 (n=8, k=2)", G_Q3, 2, {0, 7}, {0, 1}),
        ("Cube Q3 (n=8, k=3)", G_Q3, 3, {0, 3, 7}, {0, 1, 2}),
        ("Petersen (n=10, k=3)", G_petersen, 3, {0, 2, 6}, {0, 1, 2}),
    ]

    for name, G_adj, k, U_dom, U_bad in cases:
        data = build_dbed_reduction(G_adj, k)
        adj = data["adj"]
        z, w0, V, A, B, C, P, D, n = (
            data["z"], data["w0"], data["V"], data["A"], data["B"], data["C"], data["P"], data["D"], data["n"]
        )
        N = len(adj)
        aux_set = set(A + B + C + P)

        # Check exact degrees
        check(len(adj[z]) == D + n - k, f"{name}: deg(z) wrong")
        check(len(adj[w0]) == D + k, f"{name}: deg(w0) wrong")
        check(all(len(adj[v]) == D + 1 for v in V), f"{name}: deg(V) wrong")
        check(all(len(adj[x]) == D for x in aux_set), f"{name}: deg(Aux) wrong")

        # Check NO vertex in Aux is adjacent to both z and V
        for x in aux_set:
            if z in adj[x] and any(v in adj[x] for v in V):
                fail(f"{name}: Aux vertex adjacent to both z and V")

        # Check diameter 2 and >= n+1 common neighbors for ALL non-adj pairs and all (w0, V) pairs
        min_cn = 10 ** 9
        for u in range(N):
            for v in range(u + 1, N):
                if v not in adj[u]:
                    cn = len(adj[u] & adj[v])
                    if cn < min_cn:
                        min_cn = cn
        min_cn_w0V = min(len(adj[w0] & adj[v]) for v in V)
        check(min_cn >= n + 1, f"{name}: min_cn={min_cn} < n+1={n+1}")
        check(min_cn_w0V >= n + 1, f"{name}: min_cn(w0, V)={min_cn_w0V} < n+1")

        # Forward direction: delete F for dominating set U_dom
        adj_yes = [set(s) for s in adj]
        for vi in range(n):
            if vi in U_dom:
                adj_yes[w0].remove(V[vi])
                adj_yes[V[vi]].remove(w0)
            else:
                adj_yes[z].remove(V[vi])
                adj_yes[V[vi]].remove(z)
        check(all(len(adj_yes[u]) == D for u in range(N)), f"{name}: H_del - F not D-regular")
        for u in range(N):
            for v in range(u + 1, N):
                if v not in adj_yes[u]:
                    check(len(adj_yes[u] & adj_yes[v]) >= 1, f"{name}: H_del - F not diameter 2")
        # Regular + diameter 2 <=> strongly distance-balanced (hence also distance-balanced)

        # Soundness check: non-dominating U_bad fails!
        adj_bad = [set(s) for s in adj]
        for vi in range(n):
            if vi in U_bad:
                adj_bad[w0].remove(V[vi])
                adj_bad[V[vi]].remove(w0)
            else:
                adj_bad[z].remove(V[vi])
                adj_bad[V[vi]].remove(z)
        undom = [vi for vi in range(n) if vi not in U_bad and not (set(G_adj[vi]) & U_bad)]
        check(len(undom) >= 1, f"{name}: U_bad was actually dominating!")
        u0 = undom[0]
        check(len(adj_bad[z] & adj_bad[V[u0]]) == 0, f"{name}: expected d(z, V[u0]) >= 3 for undominated u0")
        d_z = bfs_distances(adj_bad, z)
        d_a = bfs_distances(adj_bad, A[0])
        check(d_z[V[u0]] >= 3, f"{name}: expected d(z, V[u0]) >= 3")
        check(sum(d_z) > sum(d_a), f"{name}: H_del - F_bad unexpectedly balanced")

        check_del_frame(name, data, G_adj)
        check(is_strongly_distance_balanced(adj_yes), f"{name}: H_del - F not strongly balanced")

        print(f"  OK {name}: N={N}, D={D}, diam=2, min_cn={min_cn} (>={n+1}), H_del-F exact DDR, non-dom rejected")


def check_del_frame(name, data, G_adj):
    """Checks each field of the Lean structure `DelFrame` on H_del(G, k)."""
    adj = data["adj"]
    z, w0, V, D, n, k = data["z"], data["w0"], data["V"], data["D"], data["n"], data["k"]
    v_set = set(V)
    aux = [x for x in range(len(adj)) if x != z and x != w0 and x not in v_set]
    for u in range(n):
        for v in range(n):
            check((V[v] in adj[V[u]]) == (v in G_adj[u]), f"{name}: adj_iv fails")
    check(all(V[v] in adj[z] and V[v] in adj[w0] for v in range(n)), f"{name}: z_adj/w_adj fail")
    check(w0 not in adj[z], f"{name}: not_zw fails")
    check(len(adj[z]) == D + (n - k) and len(adj[w0]) == D + k, f"{name}: deg_z/deg_w fail")
    check(all(len(adj[V[v]]) == D + 1 for v in range(n)), f"{name}: deg_iv fails")
    check(all(len(adj[x]) == D for x in aux), f"{name}: deg_aux fails")
    # mid: a common neighbour of z and a vertex of V lies in V
    for c in adj[z]:
        if c not in v_set:
            check(not (adj[c] & v_set), f"{name}: mid fails")
    check(k <= n, f"{name}: k_le fails")
    check(2 * n < len(aux), f"{name}: aux_large fails")


def main():
    verify_lemma_a()
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
