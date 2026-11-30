r"""Counterexamples to Akhlaghi-Madanha, arXiv:2609.39290v3, Conjecture 1.

nv(G): vertices = non-linear irreducible characters; distinct chi, psi are
adjacent iff some g in Van(G) has chi(g) psi(g) != 0, where Van(G) is the set
of g with chi(g) = 0 for some chi in Irr(G).  Conjecture 1: G non-abelian and
nv(G) triangle-free => nv(G) has at most one edge.

Part A: S3 x S3 (order 36): nv = 2K2 + K1 (edges rho(x)1 ~ rho(x)sgn and
        1(x)rho ~ sgn(x)rho, rho(x)rho isolated).
Part B: (C2 x C2) wr C2 (order 32): nv = 3K2.
Part C: Theorem 2 forms B1, B2, B1+B2 on F2^(2k+1): rank 2k, three distinct
        radical lines, k <= 40.
Part D: the groups G_k, k = 1, 2, 3 (orders 32, 128, 512): Irr(G_k)
        certified, nv(G_k) = 3K2.
Irr(G) is certified by: each candidate is a character (homomorphism or
induced from a linear character), the candidates are orthonormal, and
sum chi(1)^2 = |G| (or #candidates = #classes), so the list is complete.
Usage: python -O -W error verify.py   (checks use require(), not assert)
"""
from itertools import permutations, product
import cmath

def require(cond, *msg):
    """explicit check that survives python -O"""
    if not cond:
        raise SystemExit("CHECK FAILED: %r" % (msg,))



def induced(G, H, mul, inv, phi):
    Hs = set(H)

    def ind(g):
        s = 0
        for x in G:
            y = mul(mul(x, g), inv(x))
            if y in Hs:
                s += phi(y)
        return s / len(H)
    return ind


def to_int_table(G, f):
    out = {}
    for g in G:
        v = f(g)
        r = round(v.real)
        require(abs(v - r) < 1e-9, v)  # all characters here are rational
        out[g] = r
    return out


def certify_irr(G, chars):
    n = len(G)
    for c in chars:
        require(sum(c[g] * c[g] for g in G) == n)          # norm 1 (real values)
    for i in range(len(chars)):
        for j in range(i + 1, len(chars)):
            require(any(chars[i][g] != chars[j][g] for g in G))


def nv_graph(G, irr, ident):
    van = [g for g in G if any(c[g] == 0 for c in irr)]
    nl = [c for c in irr if c[ident] > 1]
    k = len(nl)
    adj = [[i != j and any(nl[i][g] * nl[j][g] != 0 for g in van)
            for j in range(k)] for i in range(k)]
    edges = [(i, j) for i in range(k) for j in range(i + 1, k) if adj[i][j]]
    tri = any(adj[i][j] and adj[j][l] and adj[i][l]
              for i in range(k) for j in range(i + 1, k) for l in range(j + 1, k))
    return k, edges, tri


def check(G, irr, ident, mul):
    certify_irr(G, irr)
    require(sum(c[ident] ** 2 for c in irr) == len(G))    # complete Irr(G)
    for c in irr:                                       # linear => homomorphism
        if c[ident] == 1:
            require(all(c[mul(x, y)] == c[x] * c[y] for x in G for y in G))
    return nv_graph(G, irr, ident)


def s3xs3():
    S3 = list(permutations(range(3)))
    pm = lambda p, q: tuple(p[q[i]] for i in range(3))   # p o q
    pinv = lambda p: tuple(sorted(range(3), key=lambda i: p[i]))
    mul = lambda x, y: (pm(x[0], y[0]), pm(x[1], y[1]))
    inv = lambda x: (pinv(x[0]), pinv(x[1]))
    G = [(a, b) for a in S3 for b in S3]
    e = ((0, 1, 2), (0, 1, 2))

    def sgn(p):
        return -1 if sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) % 2 else 1
    w = cmath.exp(2j * cmath.pi / 3)
    C3 = [p for p in S3 if sgn(p) == 1]
    r = (1, 2, 0)
    def om(p):  # faithful linear character of C3 = <r>
        return {(0, 1, 2): 1, r: w, pm(r, r): w * w}[p]
    lin = [lambda p: 1, sgn]
    irr = []
    for f, g in product(lin, lin):
        irr.append({x: f(x[0]) * g(x[1]) for x in G})
    for f in lin:   # rho x f  and  f x rho, induced from C3 x S3 / S3 x C3
        H = [(a, b) for a in C3 for b in S3]
        irr.append(to_int_table(G, induced(G, H, mul, inv, lambda x, f=f: om(x[0]) * f(x[1]))))
        H = [(a, b) for a in S3 for b in C3]
        irr.append(to_int_table(G, induced(G, H, mul, inv, lambda x, f=f: f(x[0]) * om(x[1]))))
    H = [(a, b) for a in C3 for b in C3]
    irr.append(to_int_table(G, induced(G, H, mul, inv, lambda x: om(x[0]) * om(x[1]))))
    return G, irr, e, mul


def wreath_c2c2():
    # elements (a, b, s): a, b in F2^2 (as ints 0..3), s in {0,1};
    # (a,b,s)(a',b',s') = (a + pi_s(a',b'), s+s'), pi_1 swaps the factors
    mul = lambda x, y: ((x[0] ^ (y[1] if x[2] else y[0])),
                        (x[1] ^ (y[0] if x[2] else y[1])), x[2] ^ y[2])
    inv = lambda x: ((x[1], x[0], 1) if x[2] else (x[0], x[1], 0))
    G = [(a, b, s) for a in range(4) for b in range(4) for s in range(2)]
    e = (0, 0, 0)
    require(all(mul(x, inv(x)) == e for x in G))
    require(all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x in G for y in G for z in G))
    chi = lambda l, a: -1 if bin(l & a).count("1") % 2 else 1   # dual of F2^2
    irr = []
    for l in range(4):
        for eps in (1, -1):
            irr.append({x: chi(l, x[0]) * chi(l, x[1]) * (eps if x[2] else 1) for x in G})
    H = [x for x in G if x[2] == 0]
    for l in range(4):
        for m in range(l + 1, 4):
            irr.append(to_int_table(G, induced(
                G, H, mul, inv, lambda x, l=l, m=m: chi(l, x[0]) * chi(m, x[1]))))
    return G, irr, e, mul


def forms(k):
    """B1 = sum x_{2i-1}^x_{2i}, B2 = sum x_{2i}^x_{2i+1} on F2^(2k+1) (as 0/1 matrices)"""
    n = 2 * k + 1
    B1 = [[0] * n for _ in range(n)]
    B2 = [[0] * n for _ in range(n)]
    for i in range(1, k + 1):
        B1[2 * i - 1][2 * i] = B1[2 * i][2 * i - 1] = 1
    for i in range(k):
        B2[2 * i][2 * i + 1] = B2[2 * i + 1][2 * i] = 1
    return n, B1, B2


def radical(n, B):
    """kernel of B over F2, as the sorted list of its elements (bitmasks)"""
    rows = [sum(B[i][j] << j for j in range(n)) for i in range(n)]
    piv, basis_rows = {}, []
    for r in rows:                       # row-reduce
        for p, pr in piv.items():
            if r >> p & 1:
                r ^= pr
        if r:
            p = r.bit_length() - 1
            for q in list(piv):
                if piv[q] >> p & 1:
                    piv[q] ^= r
            piv[p] = r
    free = [j for j in range(n) if j not in piv]
    kern = []
    for f in free:                       # x_f = 1, pivots solved from reduced rows
        v = 1 << f
        for p, pr in piv.items():
            if pr >> f & 1:
                v |= 1 << p
        kern.append(v)
    span = {0}
    for v in kern:
        span |= {s ^ v for s in span}
    for a in span:                       # direct check: a is in the radical
        require(all(bin(rows[i] & a).count("1") % 2 == 0 for i in range(n)))
    return sorted(span)


def gk_forms_ok(k):
    """Every nonzero form in <B1,B2> has radical of order 2; radicals distinct."""
    n, B1, B2 = forms(k)
    B3 = [[(B1[i][j] + B2[i][j]) % 2 for j in range(n)] for i in range(n)]
    rads = [radical(n, B) for B in (B1, B2, B3)]
    require(all(len(r) == 2 for r in rads), rads)
    require(len({tuple(r) for r in rads}) == 3)
    return rads


def gk_group(k):
    """G_k = F2^(2k+1) x F2^2, (a,z)(a',z') = (a+a', z+z'+beta(a,a')), beta = upper part of (B1,B2)."""
    n, B1, B2 = forms(k)
    def beta(a, b):
        z = 0
        for i in range(n):
            if a >> i & 1:
                for j in range(i + 1, n):
                    if b >> j & 1:
                        z ^= B1[i][j] | (B2[i][j] << 1)
        return z
    BT = [[beta(a, b) for b in range(1 << n)] for a in range(1 << n)]
    mul = lambda x, y: (x[0] ^ y[0], x[1] ^ y[1] ^ BT[x[0]][y[0]])
    inv = lambda x: (x[0], x[1] ^ BT[x[0]][x[0]])
    G = [(a, z) for a in range(1 << n) for z in range(4)]
    return n, G, mul, inv, BT


def check_gk(k):
    """Certify Irr(G_k) and nv(G_k) = 3K2.  Candidates: 2^(2k+1) linear chars and
    six class functions Ind_{R}^{G}(phi)/2^k (R = preimage of a radical, phi linear).
    If the candidates are orthonormal, as many as the classes, and each is a
    nonnegative multiple of a character, the change-of-basis matrix to Irr(G) is
    orthogonal with nonnegative entries, hence a permutation: candidates = Irr(G)."""
    rads = gk_forms_ok(k)
    n, G, mul, inv, BT = gk_group(k)
    e = (0, 0)
    N = len(G)
    require(all(mul(x, inv(x)) == e for x in G))
    for x in G[:64]:                                   # bilinear cocycle => associative
        for y in G:
            for z in G[:64]:
                require(mul(mul(x, y), z) == mul(x, mul(y, z)))
    # conjugacy classes
    cls, seen = [], set()
    for g in G:
        if g not in seen:
            c = {mul(mul(x, g), inv(x)) for x in G}
            seen |= c
            cls.append(sorted(c))
    rep = {g: i for i, c in enumerate(cls) for g in c}
    par = lambda v, a: -1 if bin(v & a).count("1") % 2 else 1
    cand = [[par(v, c[0][0]) for c in cls] for v in range(1 << n)]   # through G -> A
    mult = [1.0] * len(cand)
    for f in (1, 2, 3):                                # nonzero functionals on F2^2
        mu = lambda z, f=f: par(f, z)
        r = rads[f - 1][1]                             # radical generator
        R = [(a, z) for a in (0, r) for z in range(4)]
        sq = mu(BT[r][r])                              # phi(r,0)^2 = mu((r,0)^2)
        for s in ((1, -1) if sq == 1 else (1j, -1j)):
            phi = lambda x, s=s, mu=mu: mu(x[1]) * (s if x[0] else 1)
            Rs = set(R)
            require(all(abs(phi(mul(x, y)) - phi(x) * phi(y)) < 1e-12 for x in R for y in R))
            require(all(mul(x, y) in Rs for x in R for y in R))
            ind = induced(G, R, mul, inv, phi)
            cand.append([ind(c[0]) / 2 ** k for c in cls])
            mult.append(2 ** k)
    h = len(cls)
    require(len(cand) == h, len(cand), h)
    sizes = [len(c) for c in cls]
    for i in range(h):
        for j in range(i, h):
            ip = sum(sz * cand[i][t] * complex(cand[j][t]).conjugate()
                     for t, sz in enumerate(sizes)) / N
            require(abs(ip - (1 if i == j else 0)) < 1e-9, i, j, ip)
    i0 = rep[e]
    require(abs(sum(abs(c[i0]) ** 2 for c in cand) - N) < 1e-9)
    # nv graph from the certified table
    van = [t for t in range(h) if any(abs(c[t]) < 1e-9 for c in cand)]
    nl = [c for c in cand if abs(c[i0]) > 1.5]
    m = len(nl)
    adj = [[i != j and any(abs(nl[i][t] * nl[j][t]) > 1e-9 for t in van)
            for j in range(m)] for i in range(m)]
    edges = [(i, j) for i in range(m) for j in range(i + 1, m) if adj[i][j]]
    deg = [sum(r) for r in adj]
    require(m == 6 and len(edges) == 3 and deg == [1] * 6, m, edges)
    print("G_%d (order %d): %d classes, nonlinear degrees %s, nv edges %s = 3K2"
          % (k, N, h, sorted({round(abs(c[i0])) for c in nl}), edges))


def main():
    for k in range(1, 41):
        gk_forms_ok(k)
    print("forms B1, B2, B1+B2 on F2^(2k+1): rank 2k, distinct radicals, k <= 40")
    for k in (1, 2, 3):
        check_gk(k)

    G, irr, e, mul = s3xs3()
    k, edges, tri = check(G, irr, e, mul)
    require(len(G) == 36 and k == 5 and len(edges) == 2 and not tri, (k, edges, tri))
    require({frozenset(x) for x in edges} == {frozenset((0, 2)), frozenset((1, 3))})
    print("S3xS3: |Irr|=%d, nonlinear=%d, edges=%s, triangle-free" % (len(irr), k, edges))

    G, irr, e, mul = wreath_c2c2()
    k, edges, tri = check(G, irr, e, mul)
    require(len(G) == 32 and k == 6 and len(edges) == 3 and not tri, (k, edges, tri))
    deg = [sum((i, j) in edges or (j, i) in edges for j in range(k)) for i in range(k)]
    require(deg == [1] * 6)  # perfect matching 3K2
    print("(C2xC2) wr C2: |Irr|=%d, nonlinear=%d, edges=%s, triangle-free" % (len(irr), k, edges))
    print("OK: Conjecture 1 of arXiv:2609.39290 is false")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
