r"""Standalone verifier: a bounded-degree non-prunable infinite tree with locating chromatic
number at most 5, refuting the "only if" direction of Conjecture 1 of Hafidh, Primaskun and
Baskoro (EJGTA 14(2) (2026) 291-302; arXiv:2104.04914 Conjecture 2.1).

T is the infinite binary tree whose level-j edges are subdivided into paths of length
L_j = 2^(j+3).  Branch vertices beta(j,n) (0 <= n < 2^j); the path P(j,n,b) joins beta(j,n) to
beta(j+1, 2n+b) and its interior vertex at distance t from beta(j,n) is x(j,n,b,t),
1 <= t <= L_j - 1.

Colouring (paper's colours 1..5): root -> 3; x(j,n,b,n+1) -> 4+b; every other vertex -> 1 or 2
by parity of depth.

Checks, on the truncation to levels 0..J:
  1. tree structure, degrees in {2,3} away from the truncation boundary, no leaves, and no
     degree-2 segment longer than its bound (so no end-path and maximal pruning is trivial);
  2. properness and surjectivity of the colouring;
  3. BFS distances to colours 3, 4, 5 equal the closed forms used in the Lean file
     (depth, and FmX) on every vertex whose distances the truncation cannot affect;
  4. the local certificate (zero set, 1-Lipschitz on edges, a descending neighbour) that the
     Lean proof uses to identify the closed forms with the distances;
  5. the distance codes are pairwise distinct on those vertices;
  6. the arithmetic lemmas FmX_lip, FmX_desc and FmX_inj of the Lean file, exhaustively for
     j <= JA.
"""
import sys
from collections import deque

J = 7
JA = 6


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def L(j):
    return 8 * 2 ** j


def D(j):
    return 8 * 2 ** j - 8


def FmX(c, j, n, b, t):
    """Closed form of d(., X_{4+c}) at distance t from beta(j,n) on the path P(j,n,b)."""
    C = L(j) - t + (2 * n + b + 1)
    if b == c:
        return min(abs(t - (n + 1)), C)
    return min(t + (n + 1), C)


# ---------------------------------------------------------------- truncated tree
ids = {}
key = []


def vid(k):
    if k not in ids:
        ids[k] = len(key)
        key.append(k)
    return ids[k]


def node(j, n, b, t):
    if t == 0:
        return ("B", j, n)
    if t == L(j):
        return ("B", j + 1, 2 * n + b)
    return ("X", j, n, b, t)


adj = []


def add_edge(u, v):
    while len(adj) <= max(u, v):
        adj.append([])
    adj[u].append(v)
    adj[v].append(u)


for j in range(J + 1):
    for n in range(2 ** j):
        for b in (0, 1):
            prev = vid(node(j, n, b, 0))
            for t in range(1, L(j) + 1):
                cur = vid(node(j, n, b, t))
                add_edge(prev, cur)
                prev = cur
N = len(key)
while len(adj) < N:
    adj.append([])


def depth(k):
    return D(k[1]) if k[0] == "B" else D(k[1]) + k[4]


def colour(k):
    if k == ("B", 0, 0):
        return 3
    if k[0] == "X" and k[4] == k[2] + 1:
        return 4 + k[3]
    return 1 + depth(k) % 2


col = [colour(k) for k in key]

# 1. structure
edges = sum(len(a) for a in adj) // 2
require(edges == N - 1, "truncation is a tree (connected by construction, |E| = |V| - 1)")
for i, k in enumerate(key):
    deg = len(adj[i])
    if k[0] == "B" and k[1] == 0:
        require(deg == 2, "root has degree 2")
    elif k[0] == "B" and k[1] <= J:
        require(deg == 3, "branch vertices beta(j,n), j >= 1, have degree 3")
    elif k[0] == "X":
        require(deg == 2, "interior vertices have degree 2")
inner = [i for i, k in enumerate(key) if not (k[0] == "B" and k[1] == J + 1)]
require(all(len(adj[i]) >= 2 for i in inner), "no leaves away from the truncation boundary")

# Degree-2 segments: every maximal run of degree-2 vertices is finite and ends at degree-3
# vertices on both sides, so no ray starting at a branch avoids further branches.
seen = [False] * N
for s in inner:
    if seen[s] or len(adj[s]) != 2:
        continue
    comp, dq, ends = [], deque([s]), set()
    seen[s] = True
    while dq:
        u = dq.popleft()
        comp.append(u)
        for w in adj[u]:
            if len(adj[w]) != 2:
                ends.add(w)
            elif not seen[w]:
                seen[w] = True
                dq.append(w)
    top = max(key[u][1] if key[u][0] == "X" else 0 for u in comp)
    require(len(comp) < 16 * 2 ** top, "segment length bound (Lean pos_lt)")
    if top < J:
        require(len(ends) == 2 and all(len(adj[w]) == 3 for w in ends),
                "each degree-2 segment ends at two branch vertices")

# 2. properness and surjectivity
for u in range(N):
    for v in adj[u]:
        require(col[u] != col[v], "proper colouring")
require(set(col) == {1, 2, 3, 4, 5}, "all five colours used")


# 3. distances
def bfs(cls):
    dist = [-1] * N
    dq = deque()
    for i in range(N):
        if col[i] == cls:
            dist[i] = 0
            dq.append(i)
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                dq.append(v)
    return dist


def closed(k, cls):
    if cls == 3:
        return depth(k)
    if k[0] == "B":
        return k[2] + 1
    _, j, n, b, t = k
    return FmX(cls - 4, j, n, b, t)


checked = [i for i, k in enumerate(key)
           if (k[0] == "X" and k[1] <= J - 2) or (k[0] == "B" and k[1] <= J - 1)]
dists = {c: bfs(c) for c in (3, 4, 5)}
for c in (3, 4, 5):
    for i in checked:
        require(dists[c][i] == closed(key[i], c), f"closed form colour {c} at {key[i]}")

# 4. local certificate
for c in (3, 4, 5):
    for u in checked:
        fu = closed(key[u], c)
        require((fu == 0) == (col[u] == c), f"zero set colour {c}")
        for v in adj[u]:
            require(abs(fu - closed(key[v], c)) <= 1, f"Lipschitz colour {c}")
        if fu > 0:
            require(any(closed(key[v], c) == fu - 1 for v in adj[u]),
                    f"descent colour {c} at {key[u]}")

# 5. codes distinct
codes = {}
for i in checked:
    code = tuple(dists[c][i] for c in (3, 4, 5))
    require(code not in codes, f"code clash {key[i]} vs {key[codes.get(code, i)]}")
    codes[code] = i

# 6. arithmetic lemmas of the Lean file
lemma_cases = 0
for j in range(JA + 1):
    for t in range(1, L(j)):
        seen_codes = {}
        for n in range(2 ** j):
            for b in (0, 1):
                for c in (0, 1):
                    for s in (t - 1, t):
                        a0, a1 = FmX(c, j, n, b, s), FmX(c, j, n, b, s + 1)
                        require(abs(a0 - a1) <= 1, "FmX_lip")
                    v = FmX(c, j, n, b, t)
                    if v > 0:
                        require(FmX(c, j, n, b, t - 1) + 1 == v or FmX(c, j, n, b, t + 1) + 1 == v,
                                "FmX_desc")
                    lemma_cases += 1
                cd = (FmX(0, j, n, b, t), FmX(1, j, n, b, t))
                require(cd not in seen_codes, f"FmX_inj at j={j} t={t}")
                seen_codes[cd] = (n, b)
        # Boundary values used by the Lean proof (FmX at t = 0 and t = L j).
        for n in range(2 ** j):
            for b in (0, 1):
                for c in (0, 1):
                    require(FmX(c, j, n, b, 0) == n + 1, "FmX at beta(j,n)")
                    require(FmX(c, j, n, b, L(j)) == 2 * n + b + 1, "FmX at beta(j+1,2n+b)")

print(f"vertices built {N}, distance-checked {len(checked)}, distinct codes {len(codes)}, "
      f"lemma cases {lemma_cases}")
print("ALL CHECKS PASSED")
