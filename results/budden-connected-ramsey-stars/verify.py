"""Independent checks for the disproof of Budden et al., AJC 95(2) 364-380, Conjecture 4.1.

No SAT solver: calibration colourings are built explicitly, and the counterexamples
(3,3,4) on K_8 and (3,3,5) on K_9 are refuted by exhaustive enumeration
(colour 1 = fixed Hamiltonian cycle by symmetry, colour 2 = every Hamiltonian cycle
of the complement, colour 3 = the rest).  Uses no `assert` so it is valid under -O.
"""
import itertools, sys


def check(cond, msg):
    if not cond:
        sys.exit("FAIL: " + msg)


def connected(vs, edges):
    vs = set(vs)
    if len(vs) <= 1:
        return True
    adj = {v: [] for v in vs}
    for u, w in edges:
        if u in vs and w in vs:
            adj[u].append(w); adj[w].append(u)
    start = next(iter(vs)); seen = {start}; st = [start]
    while st:
        for w in adj[st.pop()]:
            if w not in seen:
                seen.add(w); st.append(w)
    return seen == vs


def strongly_connected(p, t, col, order=None):
    """col: dict edge->colour. If order given, it is the removal sequence x1..xk;
    otherwise search all removal sequences of length p-2t."""
    k = p - 2 * t
    classes = [[e for e, c in col.items() if c == i] for i in range(t)]
    def ok(removed):
        vs = [v for v in range(p) if v not in removed]
        return all(connected(vs, classes[i]) for i in range(t))
    if not ok(()):
        return False
    if order is not None:
        return all(ok(tuple(order[:l])) for l in range(1, k + 1))
    def rec(removed):
        if len(removed) == k:
            return True
        return any(rec(removed + (v,)) for v in range(p)
                   if v not in removed and ok(removed + (v,)))
    return rec(())


def max_degrees(p, t, col):
    d = [[0] * t for _ in range(p)]
    for (u, w), c in col.items():
        d[u][c] += 1; d[w][c] += 1
    return [max(d[v][c] for v in range(p)) for c in range(t)]


def burr_roberts(ns):
    t = len(ns); k = sum(n % 2 == 0 for n in ns)
    return sum(ns) - t + (1 if k >= 2 and k % 2 == 0 else 2)


E = lambda u, w: (min(u, w), max(u, w))

# --- Burr-Roberts values used below (paper eq. (2)) ---
check(burr_roberts([3, 3, 3]) == 8 and burr_roberts([3, 4, 4]) == 9, "BR calibration")
check(burr_roberts([3, 3, 4]) == 9 and burr_roberts([3, 3, 5]) == 10, "BR counterexample values")

# --- Calibration 1 (paper Thm 2.1, n=3, t=3): Walecki K_7 = 3 Hamiltonian cycles ---
inf = 6
col = {}
for k in range(3):
    seq = [k]
    for j in range(1, 3):
        seq += [(k + j) % 6, (k - j) % 6]
    seq.append((k + 3) % 6)
    cyc = [inf] + seq
    for a, b in zip(cyc, cyc[1:] + cyc[:1]):
        check(E(a, b) not in col, "Walecki overlap"); col[E(a, b)] = k
check(len(col) == 21, "K7 fully coloured")
check(max_degrees(7, 3, col) == [2, 2, 2], "K7 caps")
check(strongly_connected(7, 3, col), "K7 strongly connected")
print("calibration rc_3(K_{1,3}) lower-bound colouring of K_7: OK")

# --- Calibration 2 (paper Thm 2.2): (3,4,4) on K_8, paper's construction ---
col = {}
leaves = {}
for k in range(3):                      # Walecki Hamiltonian paths of K_6 on Z_6
    seq = [k]
    for j in range(1, 3):
        seq += [(k + j) % 6, (k - j) % 6]
    seq.append((k + 3) % 6)
    for a, b in zip(seq, seq[1:]):
        check(E(a, b) not in col, "path overlap"); col[E(a, b)] = k
    leaves[k] = (seq[0], seq[-1])
(a, b), (c, d), (e, f) = leaves[0], leaves[1], leaves[2]
u, v = 6, 7
for x, y, cc in [(a, u, 0), (b, v, 0), (b, u, 1), (c, u, 1), (d, u, 1), (a, v, 1),
                 (d, v, 1), (c, v, 1), (e, u, 2), (f, u, 2), (e, v, 2), (f, v, 2), (u, v, 2)]:
    col[E(x, y)] = cc
check(len(col) == 28, "K8 fully coloured")
check(max_degrees(8, 3, col) == [2, 3, 3], "K8 caps (3,4,4)")
check(strongly_connected(8, 3, col, order=[v, u]), "K8 strongly connected")
print("calibration rc(K13,K14,K14) lower-bound colouring of K_8: OK")


# --- Counterexamples: exhaustive refutation ---
def ham_cycles_avoiding(p, banned):
    """All Hamiltonian cycles of K_p avoiding banned edges, each once (start 0, a<b orientation)."""
    out = []
    def rec(path, used):
        if len(path) == p:
            if E(path[-1], 0) not in banned and path[1] < path[-1]:
                out.append(list(path))
            return
        for w in range(1, p):
            if w not in used and E(path[-1], w) not in banned:
                used.add(w); path.append(w); rec(path, used); path.pop(); used.discard(w)
    rec([0], {0})
    return out


def refute(ns):
    """ns = (3,3,m), Case A: colours 1,2 must be 2-regular and connected (Hamiltonian cycles)."""
    t = 3; p = burr_roberts(ns) - 1
    check(sum(n - 1 for n in ns) == p - 1, "Case A: caps sum to p-1, so every degree is exact")
    c1 = [E(i, (i + 1) % p) for i in range(p)]   # WLOG by Sym(p)
    count = 0
    for cyc in ham_cycles_avoiding(p, set(c1)):
        count += 1
        c2 = [E(cyc[i], cyc[(i + 1) % p]) for i in range(p)]
        col = {e: 2 for e in itertools.combinations(range(p), 2)}
        for e_ in c1: col[e_] = 0
        for e_ in c2: col[e_] = 1
        check(max_degrees(p, t, col) == [2, 2, ns[2] - 1], "degree bookkeeping")
        if strongly_connected(p, t, col):
            return False, count
    return True, count


for ns in ([3, 3, 4], [3, 3, 5]):
    refuted, cnt = refute(ns)
    check(refuted, f"{ns}: found strongly connected critical colouring")
    print(f"{ns}: r={burr_roberts(ns)}; all {cnt} colour-2 cycles checked; "
          f"no strongly connected colouring of K_{burr_roberts(ns)-1} avoids -> rc < r (Conj 4.1 false)")

# --- Witness that rc(K13,K13,K14) = 8 exactly: an avoiding SC colouring of K_7 (caps 2,2,3) ---
found = False
c1 = [E(i, (i + 1) % 7) for i in range(7)]
for cyc in ham_cycles_avoiding(7, set(c1)):
    c2 = [E(cyc[i], cyc[(i + 1) % 7]) for i in range(7)]
    col = {e: 2 for e in itertools.combinations(range(7), 2)}
    for e_ in c1: col[e_] = 0
    for e_ in c2: col[e_] = 1
    if max_degrees(7, 3, col)[2] <= 3 and strongly_connected(7, 3, col):
        found = True; break
check(found, "K_7 witness for (3,3,4)")
print("(3,3,4): SC colouring of K_7 avoiding exists; with K_6 (3 Hamiltonian paths) -> rc = 8 = r-1")

# --- The exact K_6 / K_7 witnesses used in the Lean file (tbl6, tbl7, removal vertex 0) ---
tbl6 = [[0, 0, 1, 1, 2, 2], [0, 0, 1, 2, 2, 0], [1, 1, 0, 2, 0, 0], [1, 2, 2, 0, 0, 1],
        [2, 2, 0, 0, 0, 1], [2, 0, 0, 1, 1, 0]]
tbl7 = [[0, 0, 1, 2, 2, 1, 0], [0, 0, 0, 2, 1, 2, 1], [1, 0, 0, 0, 1, 2, 2],
        [2, 2, 0, 0, 0, 1, 1], [2, 1, 1, 0, 0, 0, 2], [1, 2, 2, 1, 0, 0, 0],
        [0, 1, 2, 1, 2, 0, 0]]
for p, tbl, order in ((6, tbl6, []), (7, tbl7, [0])):
    check(all(tbl[u][v] == tbl[v][u] for u in range(p) for v in range(p)), f"K_{p} table symmetric")
    col = {E(u, v): tbl[u][v] for u, v in itertools.combinations(range(p), 2)}
    md = max_degrees(p, 3, col)
    check(all(md[c] < [3, 3, 4][c] for c in range(3)), f"K_{p} avoids (3,3,4)")
    check(strongly_connected(p, 3, col, order=order), f"K_{p} strongly connected")
print("Lean witnesses tbl6 (K_6) and tbl7 (K_7, removal 0): avoiding and strongly connected -> rc(3,3,4) = 8")


# --- Algebraic checks: Lean's explicit factorisations and the obstruction arithmetic ---
def rr_idx(q, u, v):
    if u == q: return v
    if v == q: return u
    if (u + v) % 2 == 0: return (u + v) // 2
    return (u + v - q) // 2 if u + v >= q else (u + v + q) // 2

for m in range(1, 16):
    q = 2 * m - 1
    for v in range(q + 1):
        idx = [rr_idx(q, u, v) for u in range(q + 1) if u != v]
        check(sorted(idx) == list(range(q)), f"round-robin 1-factorisation K_{2*m}")
        check(all(rr_idx(q, u, v) == rr_idx(q, v, u) for u in range(q + 1)), "rrIdx symmetric")
        check(all(u == v or (2 * rr_idx(q, u, v) - u - v) % q == 0 for u in range(q)
                  if v < q), "rrIdx congruence")

def cdist(p, u, v): return u - v if v <= u else u + p - v
for m in range(0, 16):
    p = 2 * m + 1
    for v in range(p):
        cls = [min(cdist(p, u, v), cdist(p, v, u)) - 1 for u in range(p) if u != v]
        check(all(cls.count(j) == 2 for j in range(m)) and len(cls) == 2 * m, f"length classes K_{p}")
print("round-robin (K_2m, m<=15) and length-class (K_2m+1, m<=15) factorisations: OK")

def obstruction_applies(ns):
    t = len(ns); p = burr_roberts(ns) - 1
    delta = sum(n - 1 for n in ns) - (p - 1)
    s = sum(n == 3 for n in ns)
    return p >= 2 * t + 2 and s >= delta + 2, delta

for t in range(3, 12):
    for m in range(4, 14):
        ok_, d = obstruction_applies([3] * (t - 1) + [m])
        check(ok_ and d == 0, f"Case A family t={t}, m={m}")
    if t >= 5:
        ok_, d = obstruction_applies([3] * (t - 2) + [4, 4])
        check(ok_ and d == 1, f"Case B family t={t}")
check(not obstruction_applies([3, 4, 4])[0] and not obstruction_applies([3, 3, 3])[0],
      "obstruction silent on the paper's proven cases")
print("obstruction hypotheses hold for (3^(t-1), m), t<=11, m<=13 and (3^(t-2), 4, 4), 5<=t<=11: OK")
print("ALL CHECKS PASSED")
