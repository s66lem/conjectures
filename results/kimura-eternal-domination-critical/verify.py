r"""Standalone check of the counterexample to Kimura-Matsumoto-Sato, DML 17 (2026) 45-50, Conjecture 2.1.

G15 = K13 + ear 0-13-14-1, where K13 (graph6 L?`@?boNAsOwYO) is a 13-vertex triangle-free
factor-critical graph with alpha = 5, gamma_inf = 6, theta = 7.
Checks: triangle-free, connected, vertex-critical, |E| = 27 <= 2n-3,
gamma_inf(G15) <= 7 < 8 = theta(G15), and gamma_inf(G15 - v) = 7 = theta(G15 - v) for all v.
Eternal domination = one-guard model, at most one guard per vertex; a k-guard defence exists iff the
greatest family of dominating k-sets closed under single-guard responses is nonempty.
"""
from itertools import combinations

K13 = [(0, 4), (0, 8), (0, 11), (1, 5), (1, 8), (1, 10), (1, 12), (2, 6), (2, 8), (2, 9), (2, 12),
       (3, 7), (3, 8), (3, 9), (3, 10), (4, 9), (4, 10), (4, 12), (5, 9), (5, 11), (6, 10), (6, 11),
       (7, 11), (7, 12)]
EAR = [(0, 13), (13, 14), (14, 1)]


def require(cond, msg="check failed"):
    # Explicit checks, since python -O strips assert statements.
    if not cond:
        raise SystemExit("FAIL: " + str(msg))


def masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def has_pm(adj, m):
    if not m:
        return True
    v = (m & -m).bit_length() - 1
    r = m & ~(1 << v)
    return any(has_pm(adj, r & ~(1 << u)) for u in bits(adj[v] & r))


def max_matching(adj, m):
    # nu(G[m]) by brute force: either the lowest vertex is unmatched or matched to a neighbour.
    if not m:
        return 0
    v = (m & -m).bit_length() - 1
    r = m & ~(1 << v)
    best = max_matching(adj, r)
    for u in bits(adj[v] & r):
        best = max(best, 1 + max_matching(adj, r & ~(1 << u)))
    return best


def defence_family(adj, m, k):
    verts = list(bits(m))
    fam = set()
    for c in combinations(verts, k):
        s = sum(1 << v for v in c)
        dom = s
        for v in c:
            dom |= adj[v]
        if dom & m == m:
            fam.add(s)
    changed = True
    while changed:
        changed = False
        for s in list(fam):
            for v in bits(m & ~s):
                if not any((s & ~(1 << u)) | (1 << v) in fam for u in bits(adj[v] & s)):
                    fam.discard(s)
                    changed = True
                    break
    return fam


def is_closed_family(adj, m, fam):
    """Independent re-check that fam is a valid eternal-domination strategy on G[m]."""
    for s in fam:
        dom = s
        for v in bits(s):
            dom |= adj[v]
        if dom & m != m:
            return False
        for v in bits(m & ~s):
            if not any((s & ~(1 << u)) | (1 << v) in fam for u in bits(adj[v] & s)):
                return False
    return True


def main():
    n = 15
    edges = K13 + EAR
    adj = masks(n, edges)
    full = (1 << n) - 1
    require(len(set(map(frozenset, edges))) == len(edges) == 27 <= 2 * n - 3)
    require(all(not (adj[u] & adj[v]) for u, v in edges), "triangle")
    seen, stack = 1, [0]
    while stack:
        for u in bits(adj[stack.pop()] & ~seen):
            seen |= 1 << u
            stack.append(u)
    require(seen == full, "connected")
    # triangle-free => theta = n - nu. theta(G) = 8; theta(G - v) = 7 for all v (vertex-critical).
    require(n - max_matching(adj, full) == 8)
    for v in range(n):
        require(has_pm(adj, full & ~(1 << v)))
    # Upper bound: 7 guards defend G15, so gamma_inf(G15) <= 7 < 8 = theta.
    fam = defence_family(adj, full, 7)
    require(fam and is_closed_family(adj, full, fam))
    require(len(fam) == 2196, len(fam))  # the family checked in Lean (famOK_true)
    # Hypothesis of Conj. 2.1: for every v, no defence of G15 - v with <= 6 guards.
    for v in range(n):
        m = full & ~(1 << v)
        for k in range(1, 7):
            require(not defence_family(adj, m, k), (v, k))
        require(defence_family(adj, m, 7))  # theta(G - v) = 7 guards suffice
    # The base K13 itself: gamma_inf = 6 < 7 = theta.
    adj13 = masks(13, K13)
    f13 = defence_family(adj13, (1 << 13) - 1, 6)
    require(f13 and is_closed_family(adj13, (1 << 13) - 1, f13))
    require(not defence_family(adj13, (1 << 13) - 1, 5))
    print("ALL CHECKS PASSED")
    print("G15 (n=15, m=27) is triangle-free, vertex-critical, gamma_inf(G-v)=theta(G-v)=7 for all v, "
          "but gamma_inf(G)=7<8=theta(G). Conjecture 2.1 is false.")


if __name__ == "__main__":
    main()
