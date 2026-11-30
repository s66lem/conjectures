r"""Standalone verifier: Spahn-Zeilberger, Discrete Math. Lett. 11 (2023) 84-90, Conjectures 3.1 and 4.1.

a(r, B, d; i) = number of shortest solutions with M = r + i missionaries, C = i cannibals, boat <= B,
safety margin d (banks and boat).  Conj 3.1: a(5,3,1; i) = F_{i+4} (i >= 3).
Conj 4.1 (as in the authors' Maple output): sum a(9,2,0; n) x^n = -(N(x))/(4x^4-384x^3+337x^2-39x+1).
Run: python -O -W error verify.py   (no asserts, single process, < 10 s)
Also checks the window vectors used in the Lean file
lean/Conjectures/SpahnZeilbergerRiverCrossing.lean (Evec31, Vvec31, E41, V41, A41_vals).
"""
import sys
from fractions import Fraction
from collections import defaultdict


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# ---------------------------------------------------------------- ground truth: BFS over (m, c, boat)
def legal_mc(m, c, M, C, d):
    if m < 0 or c < 0 or m > M or c > C:
        return False
    if m > 0 and c > 0 and m - c < d:
        return False
    return not (M - m > 0 and C - c > 0 and (M - m) - (C - c) < d)


def loads(B, d):
    return [(e1, e2) for e1 in range(B + 1) for e2 in range(B + 1 - e1)
            if e1 + e2 > 0 and (e1 == 0 or e2 == 0 or e1 - e2 >= d)]


def nbrs(v, M, C, B, d):
    m, c, b = v
    sg = -1 if b == 1 else 1
    for e1, e2 in loads(B, d):
        w = (m + sg * e1, c + sg * e2, 1 - b)
        if legal_mc(w[0], w[1], M, C, d):
            yield w


def bfs(src, M, C, B, d):
    dist, ways, layer = {src: 0}, {src: 1}, [src]
    while layer:
        nxt = defaultdict(int)
        for v in layer:
            for w in nbrs(v, M, C, B, d):
                if w not in dist:
                    nxt[w] += ways[v]
        for w, k in nxt.items():
            dist[w], ways[w] = dist[layer[0]] + 1, k
        layer = list(nxt)
    return dist, ways


def a_bfs(r, B, d, i):
    M, C = r + i, i
    if M + C == 0:
        return 0
    dist, ways = bfs((M, C, 1), M, C, B, d)
    return ways.get((0, 0, 0), 0)


# ---------------------------------------------------------------- transfer formula (proof objects)
def ok1(s, u, d):
    return abs(u) <= s and (s - u) % 2 == 0 and (u == s or u == -s or u >= d)


def moves(B, d):
    return [(e1 + e2, e1 - e2) for e1, e2 in loads(B, d)]


def K_sigma(i, r, B):
    T = 2 * i + r
    K = max(0, -(-(T - B) // (B - 1)))
    return K, K * (B - 1) + B - T


def setup(r, B, d):
    D = max(2 * B, r - d)                      # confinement radius
    k = 1
    while not (k * (B - 1) - (B - 2) > D and k * (B - 1) + 2 - B > D):
        k += 1
    i0 = max(k * B, k * (B - 1) + B) + 1       # windows see s2 < i resp. s < i
    while K_sigma(i0, r, B)[0] < 2 * k:
        i0 += 1
    return D, k, i0


def walk(cur, steps, B, d, legal, cap, sign):
    """sign=+1: coordinates (s2, u) of the start window; sign=-1: (s, u) of the end window."""
    mv = moves(B, d)
    for _ in range(steps):
        for phase in (0, 1):
            nxt = defaultdict(int)
            for (p, u, de), w in cur.items():
                for f, dl in mv:
                    nd = de + (B - f if phase == 0 else f - 1)
                    if nd > cap:
                        continue
                    if phase == 0:
                        pn, un = p + sign * f, u - dl
                    else:
                        pn, un = p - sign * f, u + dl
                    if legal(pn, un):
                        nxt[(pn, un, nd)] += w
            cur = nxt
    return cur


def transfer_data(r, B, d):
    D, k, i0 = setup(r, B, d)
    cur = walk({(0, r, 0): 1}, k, B, d, lambda s2, u: u >= d and ok1(s2, r - u, d), B - 2, +1)
    V = defaultdict(int)
    for (s2, u, de), w in cur.items():
        V[(u, de)] += w
    states = [(u, de) for de in range(B - 1) for u in range(d, r - d + 1)]
    idx = {x: n for n, x in enumerate(states)}
    A = [[0] * len(states) for _ in states]
    mv = moves(B, d)
    for (u, de) in states:
        for f, dl in mv:
            d1, u1 = de + B - f, u - dl
            if d1 > B - 2 or not d <= u1 <= r - d:
                continue
            for b, dl2 in mv:
                d2, u2 = d1 + b - 1, u1 + dl2
                if d2 <= B - 2 and d <= u2 <= r - d:
                    A[idx[(u, de)]][idx[(u2, d2)]] += 1
    return dict(D=D, k=k, i0=i0, V=V, states=states, idx=idx, A=A, W={})


def end_vec(r, B, d, T, sigma):
    if sigma in T['W']:
        return T['W'][sigma]
    k, mv, W = T['k'], moves(B, d), {}
    for de in range(sigma + 1):
        s0 = k * (B - 1) + B - sigma + de
        for u in range(d, r - d + 1):
            if not ok1(s0, u, d):
                continue
            cur = walk({(s0, u, de): 1}, k, B, d, lambda s, x: ok1(s, x, d) and r - x >= d, sigma, -1)
            tot = sum(w for (s, x, e), w in cur.items()
                      if 1 <= s <= B and e + B - s == sigma and (s, x) in mv)
            if tot:
                W[(u, de)] = tot
    T['W'][sigma] = W
    return W


def a_transfer_list(r, B, d, T, imax):
    """a(i) for i0 <= i < imax from V . A^L . W_sigma."""
    out = {}
    idx, A, k = T['idx'], T['A'], T['k']
    for sigma in range(B - 1):
        vec = [0] * len(T['states'])
        for (u, de), w in T['V'].items():
            if (u, de) in idx and de <= sigma:
                vec[idx[(u, de)]] += w
        vecs = [vec]
        Lmax = K_sigma(imax, r, B)[0] - 2 * k
        for _ in range(Lmax):
            vec = [sum(vec[a] * A[a][b] for a in range(len(vec))) for b in range(len(vec))]
            vecs.append(vec)
        for i in range(T['i0'], imax):
            K, s = K_sigma(i, r, B)
            if s == sigma:
                W = end_vec(r, B, d, T, sigma)
                out[i] = sum(vecs[K - 2 * k][idx[x]] * w for x, w in W.items())
    return out


def positivity(r, B, d, T, cls):
    """for each residue class: some x with (V A^L0)[x] > 0, (A^g)[x][x] > 0, W[x] > 0."""
    from math import gcd
    q = (B - 1) // gcd(B - 1, 2)
    g = 2 * q // (B - 1)
    n, A, idx = len(T['states']), T['A'], T['idx']
    P = [[int(a == b) for b in range(n)] for a in range(n)]
    for _ in range(g):
        P = [[sum(P[a][c] * A[c][b] for c in range(n)) for b in range(n)] for a in range(n)]
    for i in range(T['i0'], T['i0'] + q):
        K, s = K_sigma(i, r, B)
        vec = [0] * n
        for (u, de), w in T['V'].items():
            if (u, de) in idx and de <= s:
                vec[idx[(u, de)]] += w
        for _ in range(K - 2 * T['k']):
            vec = [sum(vec[a] * A[a][b] for a in range(n)) for b in range(n)]
        W = end_vec(r, B, d, T, s)
        if not any(vec[idx[x]] > 0 and P[idx[x]][idx[x]] > 0 for x in W):
            return False
    return True


def series(num, den, N):
    out = []
    for n in range(N):
        s = Fraction(num[n] if n < len(num) else 0)
        for j in range(1, len(den)):
            if n - j >= 0:
                s -= den[j] * out[n - j]
        out.append(s / den[0])
    return out


def confinement_check(r, B, d, i):
    """every state on a shortest solution with s > D and s2 > D lies in the band d <= m-c <= r-d."""
    M, C = r + i, i
    D = max(2 * B, r - d)
    ds, _ = bfs((M, C, 1), M, C, B, d)
    dg, _ = bfs((0, 0, 0), M, C, B, d)  # graph is symmetric under reversal of a crossing
    L = ds[(0, 0, 0)]
    for v, x in ds.items():
        if x + dg.get(v, 10 ** 9) == L:
            s, s2 = v[0] + v[1], M + C - v[0] - v[1]
            if s > D and s2 > D and not d <= v[0] - v[1] <= r - d:
                return False
    return True


def check_family(r, B, d, conj_coeff, istart, label):
    T = transfer_data(r, B, d)
    i0, n = T['i0'], len(T['states'])
    from math import gcd
    q = (B - 1) // gcd(B - 1, 2)
    Nreq = i0 + q * n + 12  # >= i0 + q*dim + deg(den) + slack: difference recurrence closes
    tr = a_transfer_list(r, B, d, T, Nreq)
    for i in range(i0, i0 + 4):
        require(tr[i] == a_bfs(r, B, d, i), f"{label}: transfer = BFS at i={i}")
    require(positivity(r, B, d, T, None), f"{label}: positivity certificate")
    a = [a_bfs(r, B, d, i) for i in range(i0)] + [tr[i] for i in range(i0, Nreq)]
    c = conj_coeff(Nreq)
    bad = [i for i in range(istart, Nreq) if a[i] != c[i]]
    require(not bad, f"{label}: mismatch at {bad[:3]}")
    require(confinement_check(r, B, d, i0 + 2), f"{label}: confinement on BFS geodesic DAG")
    print(f"{label}: OK (D={T['D']}, k0=k1={T['k']}, i0={i0}, dim={n}, terms checked={Nreq})")
    return T



# ---------------------------------------------------------------- constants used in the Lean proof
def loc_count(r, B, d, n, x):
    """walk count W(locB r d) of the Lean file: window legality, no box, n crossings to (0,0,0)."""
    memo = {}

    def legal(m, c):
        return (m == 0 or c == 0 or c + d <= m) and m + d <= r + c

    def go(k, v):
        if k == 0:
            return int(v == (0, 0, 0))
        if (k, v) in memo:
            return memo[(k, v)]
        m, c, b = v
        tot = 0
        for e1, e2 in loads(B, d):
            if b == 1:
                if e1 <= m and e2 <= c and legal(m - e1, c - e2):
                    tot += go(k - 1, (m - e1, c - e2, 0))
            elif legal(m + e1, c + e2):
                tot += go(k - 1, (m + e1, c + e2, 1))
        memo[(k, v)] = tot
        return tot
    return go(n, x)


def lean_vectors(r, B, d, k, j0):
    s = j0 * (B - 1) + B
    E = [loc_count(r, B, d, 2 * j0 + 1, ((s + u) // 2, s - (s + u) // 2, 1)) if (s + u) % 2 == 0 else 0
         for u in range(r + 1)]
    kq = k * (B - 1)
    V = [loc_count(r, B, d, 2 * k, ((kq + r - u) // 2, kq - (kq + r - u) // 2, 0)) for u in range(r + 1)]
    return E, V


def check_lean_constants():
    E, V = lean_vectors(5, 3, 1, 4, 4)
    require(E[1:5] == [5, 0, 8, 0] and V[1] == 5 and V[3] == 8, "Lean Evec31 / Vvec31")
    E, V = lean_vectors(9, 2, 0, 13, 12)
    require(E == [23518778, 0, 44777602, 0, 56997682, 0, 51941742, 0, 30682918, 0], "Lean E41")
    require(V == [30682918, 82624660, 82624660, 108939424, 108939424, 101775284, 101775284,
                  68296380, 68296380, 23518778], "Lean V41")
    vals = [1, 6765, 1000240, 39397000, 1170245712, 32801594236, 900077096916, 24498084513376,
            664690445564748, 18012571294856260, 487893264488822784, 13212743927456338684,
            357791151653506475316, 9688439174212494924832, 262345251782140898650476,
            7103799769053120918866788, 192356770620781217015828544,
            5208635354967210969061289116, 141039356874827227528306300884]
    require([a_bfs(9, 2, 0, n) for n in range(19)] == vals, "Lean A41_vals")
    print("Lean window constants: OK")

if __name__ == "__main__":
    # Conjecture 3.1: a(5,3,1; i) = F_{i+4}, i >= 3
    def fib_shift(N):
        F = [0, 1]
        while len(F) < N + 6:
            F.append(F[-1] + F[-2])
        return [F[i + 4] for i in range(N)]
    T31 = check_family(5, 3, 1, fib_shift, 3, "Conj 3.1 (r,B,d)=(5,3,1)")
    # hand-proof matrix: band u in {1..4}, deficiency 0; odd u at bank-1 times -> [[0,1],[1,1]]
    idx, A = T31['idx'], T31['A']
    sub = [[A[idx[(x, 0)]][idx[(y, 0)]] for y in (1, 3)] for x in (1, 3)]
    require(sub == [[0, 1], [1, 1]], "Conj 3.1 middle matrix is Fibonacci")
    require([a_bfs(5, 3, 1, i) for i in (1, 2)] == [4, 4], "Conj 3.1 fails at i=1,2 (hence i>=3)")

    # Conjecture 4.1 (authors' Maple form; the DML print drops the leading minus and flips x^7)
    num = [1, 6726, 736742, 2667061, -31754164, 54735368, 63279616, -1774224]  # -(1774224x^7-...-1)
    den = [1, -39, 337, -384, 4]
    check_family(9, 2, 0, lambda N: series(num, den, N), 0, "Conj 4.1 (r,B,d)=(9,2,0)")
    printed = [-1, -6726, -736742, -2667061, 31754164, -54735368, -63279616, -1774224]
    require(series(printed, den, 1)[0] == -1, "printed DML formula gives a(0) = -1 (typo)")
    require(series(printed, den, 8)[7] != a_bfs(9, 2, 0, 7), "printed formula also wrong at n=7")
    check_lean_constants()
    print("ALL CHECKS PASSED")
