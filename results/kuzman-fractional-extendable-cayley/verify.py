r"""Verifier for Kuzman-Sparl, Electron. J. Combin. 32(3) (2025) #P3.9, Question 21.

Claim: for odd n >= 13 with n != 15, Gamma_n = Circ(n; {+-2, +-3}) is fractional
2-extendable but not 2 1/2-extendable. Stdlib only. Run:
    python -O -W error verify.py
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# ---------- graphs on abelian groups (elements = tuples) ----------

def group(orders):
    return [tuple(x) for x in itertools.product(*[range(m) for m in orders])]


def add(orders, x, y):
    return tuple((a + b) % m for a, b, m in zip(x, y, orders))


def neg(orders, x):
    return tuple((-a) % m for a, m in zip(x, orders))


def cayley(orders, conn):
    V = group(orders)
    S = set(conn) | {neg(orders, s) for s in conn}
    return {v: {add(orders, v, s) for s in S} for v in V}


def circ(n, D):
    return cayley((n,), [(d % n,) for d in D])


def edges(adj):
    return sorted({tuple(sorted((u, v))) for u in adj for v in adj[u]})


def induced(adj, keep):
    keep = set(keep)
    return {v: adj[v] & keep for v in keep}


def connected(adj):
    if not adj:
        return True
    start = next(iter(adj))
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(adj)


# ---------- matchings ----------

def has_fpm(adj):
    r"""Fractional perfect matching <=> bipartite double cover has a perfect matching
    (a perfect matching of the cover is a permutation sigma with v~sigma(v); its cycles
    give edges and odd cycles, i.e. Proposition 1 of the source paper)."""
    V = list(adj)
    match = {}

    def aug(u, seen):
        for w in adj[u]:
            if w in seen:
                continue
            seen.add(w)
            if w not in match or aug(match[w], seen):
                match[w] = u
                return True
        return False

    return all(aug(u, set()) for u in V)


def has_pm(adj):
    r"""Exact perfect matching test by bitmask recursion (small graphs only)."""
    V = sorted(adj)
    idx = {v: i for i, v in enumerate(V)}
    nb = [0] * len(V)
    for v in V:
        for w in adj[v]:
            nb[idx[v]] |= 1 << idx[w]
    memo = {}

    def rec(mask):
        if mask == 0:
            return True
        if mask in memo:
            return memo[mask]
        i = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << i)
        cand = nb[i] & rest
        ok = False
        while cand and not ok:
            j = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            ok = rec(rest & ~(1 << j))
        memo[mask] = ok
        return ok

    return len(V) % 2 == 0 and rec((1 << len(V)) - 1)


def t_matchings(E, t, must=None):
    r"""All t-matchings; if must is given, only those covering vertex `must`."""
    for M in itertools.combinations(E, t):
        verts = [x for e in M for x in e]
        if len(set(verts)) == 2 * t and (must is None or must in verts):
            yield M


def frac_t_ext(adj, t, transitive_root=None):
    r"""Fractional t-extendable (Proposition 4): every t-matching M leaves G - V(M) with an FPM.
    For a Cayley graph every t-matching has a translate covering the identity, so it is
    enough to test matchings covering transitive_root."""
    E = edges(adj)
    found = False
    for M in t_matchings(E, t, transitive_root):
        found = True
        if not has_fpm(induced(adj, set(adj) - {x for e in M for x in e})):
            return False, M
    return found, None


def not_half_ext(adj, t, v):
    r"""Returns a witness that G - v is not t-extendable (Yu's t 1/2-extendability, at vertex v)."""
    g0 = induced(adj, set(adj) - {v})
    if not connected(g0):
        return "disconnected"
    for M in t_matchings(edges(g0), t):
        if not has_pm(induced(g0, set(g0) - {x for e in M for x in e})):
            return M
    return None


# ---------- 1. explicit witness: Gamma_n is not 2 1/2-extendable (n >= 9) ----------

for n in range(9, 81, 2):
    G = circ(n, [2, 3])
    v = (0,)
    M = [((n - 1,), (1,)), ((4,), (6,))]
    for a, b in M:
        require(b in G[a], f"n={n}: {a}-{b} is an edge")
    removed = {v} | {x for e in M for x in e}
    require(len(removed) == 5, f"n={n}: witness vertices distinct")
    rest = induced(G, set(G) - removed)
    require(rest[(2,)] == {(5,)} and rest[(3,)] == {(5,)}, f"n={n}: 2 and 3 pendant at 5")
    if n <= 21:
        require(not has_pm(rest), f"n={n}: no perfect matching after deleting witness")
print("[1] witness (v=0, M={-1 1, 4 6}): vertices 2,3 pendant at 5 for all odd 9<=n<=79; no PM checked n<=21")

# ---------- 2. fractional 2-extendability, odd 13 <= n <= 61, n != 15 ----------

for n in range(13, 62, 2):
    if n == 15:
        continue
    ok, M = frac_t_ext(circ(n, [2, 3]), 2, (0,))
    require(ok, f"n={n}: fractional 2-extendable (bad M={M})")
ok_full, _ = frac_t_ext(circ(13, [2, 3]), 2, None)
require(ok_full, "n=13: fractional 2-extendable without the translation reduction")
print("[2] Circ(n;{+-2,+-3}) fractional 2-extendable for odd 13<=n<=61, n!=15 (n=13 also unreduced)")

# ---------- 3. the excluded small orders are not fractional 2-extendable ----------

for n in (7, 9, 11, 15):
    ok, M = frac_t_ext(circ(n, [2, 3]), 2, (0,))
    require(not ok and M is not None, f"n={n}: not fractional 2-extendable")
print("[3] n in {7,9,11,15}: Circ(n;{+-2,+-3}) is not fractional 2-extendable")

# ---------- 4. invariants used for non-isomorphism with Theorem 19 exceptions ----------

def count_cycles(adj, k):
    r"""Number of k-cycles (k>=3) via rooted non-backtracking closed walks on distinct vertices."""
    V = sorted(adj)
    order = {v: i for i, v in enumerate(V)}
    total = 0
    for s in V:
        stack = [(s, (s,))]
        while stack:
            u, path = stack.pop()
            if len(path) == k:
                if s in adj[u]:
                    total += 1
                continue
            for w in adj[u]:
                if order[w] > order[s] and w not in path:
                    stack.append((w, path + (w,)))
    return total // 2


for n in range(13, 42, 2):
    G = circ(n, [2, 3])
    require(count_cycles(G, 3) == 0, f"n={n}: triangle-free")
    require(count_cycles(G, 4) == n, f"n={n}: exactly n 4-cycles")
    require(count_cycles(G, 5) > 0, f"n={n}: has 5-cycles")
    require(count_cycles(circ(n, [1, 2]), 3) > 0, f"n={n}: Circ(n;1,2) has triangles")
    require(count_cycles(circ(n, [1, 3]), 4) > n, f"n={n}: Circ(n;1,3) has > n 4-cycles")
    if n % 3 == 0 and n >= 21:
        m = n // 3
        for D in ([1, m - 1], [1, m + 1]):
            require(count_cycles(circ(n, D), 5) == 0, f"n={n}: Circ(n;{D}) has no 5-cycle")
        Gx = cayley((m, 3), [(1, 0), (1, 1)])
        require(count_cycles(Gx, 5) == 0, f"n={n}: Cay(Z{m}xZ3) has no 5-cycle")
require({(2 * x) % 15 for x in (1, 14, 6, 9)} == {2, 13, 12, 3}, "n=15: x->2x maps {+-1,+-6} to {+-2,+-3}")
print("[4] triangle/4-cycle/5-cycle invariants separate Gamma_n from Theorem 19 exceptions (n<=41)")

# ---------- 5. no example of order < 13 (all abelian groups, all connection sets) ----------

def inverse_pairs(orders):
    V = group(orders)
    zero = V[0]
    out, seen = [], set()
    for x in V[1:]:
        if x not in seen:
            seen |= {x, neg(orders, x)}
            out.append(x)
    return zero, out


examples = 0
tested = 0
frac_count = 0
for orders in [(7,), (9,), (3, 3), (11,)]:
    zero, invs = inverse_pairs(orders)
    for r in range(1, len(invs) + 1):
        for C in itertools.combinations(invs, r):
            G = cayley(orders, C)
            if not connected(G):
                continue
            tested += 1
            ok, _ = frac_t_ext(G, 2, zero)
            frac_count += ok
            if ok and not_half_ext(G, 2, zero) is not None:
                examples += 1
require(examples == 0 and tested == 63 and frac_count > 0, f"no example of order 7, 9, 11 ({tested} graphs)")
print(f"[5] ({tested} graphs, {frac_count} fractional 2-ext) no connected abelian Cayley graph of order 7, 9 or 11 is fractional 2-ext but not 2 1/2-ext")

# ---------- 6. the Lean certificate table for n = 13 ----------

def lean_certs(n=13):
    r"""Rebuild the table `certs` of the Lean file: for each 2-matching {0x, cd} (x in +-2, +-3)
    a permutation sigma of Z_13 with sigma(0)=x, sigma(x)=0, sigma(c)=d, sigma(d)=c and v ~ sigma(v)."""
    G = circ(n, [2, 3])
    out = []
    for x in (2, 3, n - 2, n - 3):
        for c in range(n):
            for d in range(c + 1, n):
                if (d,) in G[(c,)] and not {c, d} & {0, x}:
                    rest = induced(G, set(G) - {(0,), (x,), (c,), (d,)})
                    match = {}

                    def aug(u, seen):
                        for w in rest[u]:
                            if w not in seen:
                                seen.add(w)
                                if w not in match or aug(match[w], seen):
                                    match[w] = u
                                    return True
                        return False

                    require(all(aug(u, set()) for u in rest), f"cert ({x},{c},{d}) exists")
                    sigma = {u[0]: w[0] for w, u in match.items()}
                    sigma.update({0: x, x: 0, c: d, d: c})
                    out.append([sigma[v] for v in range(n)])
    return out


C = lean_certs()
require(len(C) == 76, "76 two-matchings through 0")
for l in C:
    require(sorted(l) == list(range(13)), "certificate is a permutation")
    require(all(((l[v] - v) % 13) in (2, 3, 10, 11) for v in range(13)), "certificate moves along edges")
print("[6] 76 permutation certificates for Circ(13;{+-2,+-3}) (the Lean table) are valid")

print("ALL CHECKS PASSED")
