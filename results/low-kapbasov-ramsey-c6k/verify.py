"""Finite checks for R(C6^k) = 2k + 5 (Low-Kapbasov, AJC 94(1) 2026, 221-234).

C6^k is a 6-cycle with k pendant edges at one cycle vertex. The proof for all
k >= 6 is in PROOF.md and is formalized in Lean; this script checks the finite
facts the proof uses and stress-tests the theorem on structured colourings.
Run: python -O -W error verify.py   (no assert statements: -O would strip them)
"""
import itertools
import random
import sys


def fail(msg):
    sys.exit("FAIL: " + msg)


def mono_c6k(col, n, k):
    """col[i][j] in {0,1}. Return a monochromatic C6^k (colour, v, cycle, pendants) or None."""
    for c in (0, 1):
        adj = [{j for j in range(n) if j != i and col[i][j] == c} for i in range(n)]
        for v in range(n):
            if len(adj[v]) < k + 2:
                continue
            for a, b in itertools.combinations(sorted(adj[v]), 2):
                for x in adj[a] - {v, b}:
                    for y in adj[x] - {v, a, b}:
                        for z in adj[y] - {v, a, x, b}:
                            if b in adj[z]:
                                rest = sorted(adj[v] - {a, b, x, y, z})
                                if len(rest) >= k:
                                    return c, v, (v, a, x, y, z, b), rest[:k]
    return None


def check_witness(col, k, w):
    c, v, cyc, pend = w
    if len(set(cyc) | set(pend)) != 6 + k:
        fail("witness vertices not distinct")
    for i in range(6):
        if col[cyc[i]][cyc[(i + 1) % 6]] != c:
            fail("cycle edge has the wrong colour")
    if any(col[v][p] != c for p in pend):
        fail("pendant edge has the wrong colour")


def matrix(n, red_edges):
    col = [[1] * n for _ in range(n)]
    for i, j in red_edges:
        col[i][j] = col[j][i] = 0
    return col


# 1. Lower bound: red 2K_{k+2}, blue K_{k+2,k+2} on 2k+4 vertices has no monochromatic C6^k.
for k in range(1, 11):
    h = k + 2
    red = [(i, j) for i, j in itertools.combinations(range(2 * h), 2) if (i < h) == (j < h)]
    if mono_c6k(matrix(2 * h, red), 2 * h, k) is not None:
        fail(f"lower-bound colouring contains C6^{k}")
print("ok  R(C6^k) > 2k+4 construction, k=1..10")

# 2. R(P5,P5) <= 6: every 2-colouring of K6 has a monochromatic path on 5 vertices.
E6 = list(itertools.combinations(range(6), 2))
paths = [p for p in itertools.permutations(range(6), 5) if p[0] < p[-1]]
for mask in range(1 << 15):
    col = [[0] * 6 for _ in range(6)]
    for t, (i, j) in enumerate(E6):
        col[i][j] = col[j][i] = mask >> t & 1
    if not any(len({col[p[i]][p[i + 1]] for i in range(4)}) == 1 for p in paths):
        fail("K6 colouring without monochromatic P5")
print("ok  R(P5,P5) <= 6 (all 2^15 colourings of K6)")

# 3. K5 minus a matching has a Hamiltonian path from every vertex.
E5 = list(itertools.combinations(range(5), 2))
nmatch = 0
for r in range(3):
    for M in itertools.combinations(E5, r):
        if len({x for e in M for x in e}) != 2 * r:
            continue
        nmatch += 1
        adj = {e for e in E5 if e not in M}
        for u in range(5):
            if not any(p[0] == u and all(tuple(sorted(p[i:i + 2])) in adj for i in range(4))
                       for p in itertools.permutations(range(5))):
                fail("K5 minus matching without Hamiltonian path")
print(f"ok  Hamiltonian paths from every vertex in K5 minus a matching ({nmatch} matchings)")

# 4. k = 2 is the exception: a colouring of K9 with no monochromatic C6^2 (R(C6^2) = 10).
red9 = [(0, j) for j in range(1, 9)] + [(1, j) for j in range(2, 9)] + [(2, 3)]
if mono_c6k(matrix(9, red9), 9, 2) is not None:
    fail("K9 example for k=2 broken")
print("ok  K9 colouring without C6^2 (k=2 exception)")

# 5. R(K_{1,k+3}) = 2k+6 for even k: the circulant on Z_{2k+5} with distances
#    1..k/2+1 is (k+2)-regular with (k+2)-regular complement.
for k in range(0, 21, 2):
    n = 2 * k + 5
    for i in range(n):
        red = sum(1 for j in range(n) if j != i and min((i - j) % n, (j - i) % n) <= k // 2 + 1)
        if red != k + 2 or (n - 1 - red) != k + 2:
            fail(f"circulant degrees wrong for k={k}")
print("ok  circulant star colouring of K_{2k+5}, even k=0..20")


# 6. Regular-case lemma: for (k+2)-regular red graphs on 2k+5 vertices, one colour has C6^k.
def random_regular(n, d, rng):
    es = {(min(i, (i + s) % n), max(i, (i + s) % n)) for i in range(n) for s in range(1, d // 2 + 1)}
    for _ in range(20 * n * d):
        (a, b), (c, e) = rng.sample(sorted(es), 2)
        if len({a, b, c, e}) < 4:
            continue
        n1, n2 = (min(a, c), max(a, c)), (min(b, e), max(b, e))
        if n1 in es or n2 in es:
            continue
        es -= {(a, b), (c, e)}
        es |= {n1, n2}
    return es


rng = random.Random(116)
for k in (2, 4, 6):
    n = 2 * k + 5
    for _ in range(25):
        col = matrix(n, random_regular(n, k + 2, rng))
        w = mono_c6k(col, n, k)
        if w is None:
            fail(f"regular colouring of K{n} without C6^{k}")
        check_witness(col, k, w)
print("ok  regular case on random (k+2)-regular colourings, k=2,4,6")

# 7. Stress test on K_17 (k = 6): every proof case e = 1..8 at a fixed vertex, and the
#    extremal colouring of K_16 extended by one vertex.
k, n, h = 6, 17, 8
cases = 0
for e in range(1, k + 3):
    for _ in range(5):
        col = [[0] * n for _ in range(n)]
        for i, j in itertools.combinations(range(n), 2):
            col[i][j] = col[j][i] = rng.randrange(2)
        for j in range(1, n):
            col[0][j] = col[j][0] = 0 if j <= k + 2 + e else 1
        w = mono_c6k(col, n, k)
        if w is None:
            fail(f"K{n} colouring (e={e}) without C6^{k}")
        check_witness(col, k, w)
        cases += 1
base = [(i, j) for i, j in itertools.combinations(range(2 * h), 2) if (i < h) == (j < h)]
for mask in [rng.randrange(1 << (2 * h)) for _ in range(120)] + [0, (1 << h) - 1]:
    col = matrix(n, base + [(i, 2 * h) for i in range(2 * h) if mask >> i & 1])
    w = mono_c6k(col, n, k)
    if w is None:
        fail(f"extended extremal colouring without C6^{k}")
    check_witness(col, k, w)
    cases += 1
print(f"ok  {cases} structured colourings of K17 contain C6^6")

print("ALL CHECKS PASSED")
