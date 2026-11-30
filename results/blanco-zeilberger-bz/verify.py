"""Checks for the proof that BZ(C^k) = BZ(P^k) (Blanco-Zeilberger, ECA 6:3 (2026) #S2R17, Conj 10.1).

Stdlib only. Run: python -O -W error verify.py
Exact (Fraction) checks cover the finite ingredients of the proof; float checks compare
the limit formula with the closed forms printed in the paper.
"""
import math
import sys
from fractions import Fraction
from itertools import combinations

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ---------- graphs ----------
def edges_cyc(n, k):
    return sorted({tuple(sorted((i, (i + j) % n))) for i in range(n) for j in range(1, k + 1)})


def edges_int(a, b, k):
    """F[a,b]: induced subgraph of Gamma_k on the integer interval [a,b]."""
    return [(i, i + j) for i in range(a, b + 1) for j in range(1, k + 1) if i + j <= b]


# ---------- exact linear algebra ----------
def bareiss_det(M):
    M = [r[:] for r in M]
    n = len(M)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for c in range(n - 1):
        if M[c][c] == 0:
            p = next((r for r in range(c + 1, n) if M[r][c] != 0), None)
            if p is None:
                return 0
            M[c], M[p] = M[p], M[c]
            sign = -sign
        for r in range(c + 1, n):
            for cc in range(c + 1, n):
                M[r][cc] = (M[r][cc] * M[c][c] - M[r][c] * M[c][cc]) // prev
        prev = M[c][c]
    return sign * M[n - 1][n - 1]


def laplacian(V, E):
    idx = {v: i for i, v in enumerate(V)}
    L = [[0] * len(V) for _ in V]
    for a, b in E:
        i, j = idx[a], idx[b]
        L[i][i] += 1
        L[j][j] += 1
        L[i][j] -= 1
        L[j][i] -= 1
    return L, idx


def tau(V, E):
    L, _ = laplacian(V, E)
    return bareiss_det([r[1:] for r in L[1:]])


def solve(A, rhs):
    n = len(A)
    M = [[Fraction(x) for x in A[i]] + [Fraction(rhs[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def voltage(V, E, x, y):
    """Exact unit-current potential phi (phi(y)=0) for current x->y; R = phi(x)."""
    L, idx = laplacian(V, E)
    keep = [v for v in V if v != y]
    A = [[L[idx[a]][idx[b]] for b in keep] for a in keep]
    rhs = [1 if a == x else 0 for a in keep]
    sol = solve(A, rhs)
    phi = {a: s for a, s in zip(keep, sol)}
    phi[y] = Fraction(0)
    return phi


def reff(V, E, x, y):
    return Fraction(0) if x == y else voltage(V, E, x, y)[x]


def det_frac(M):
    M = [[Fraction(x) for x in r] for r in M]
    n, d = len(M), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def det_float(M):
    M = [r[:] for r in M]
    n, d = len(M), 1.0
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if M[p][c] == 0:
            return 0.0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


# ---------- the polynomial Phi_k (transfer-current theorem) ----------
def phi_leaf(star, R, det):
    """P(v is a leaf) = sum_e P(T cap star = {e}), via Burton-Pemantle with
    Y(e,f) = (R(e-,f+) + R(e+,f-) - R(e-,f-) - R(e+,f+))/2."""
    def Y(e, f):
        return (R(e[0], f[1]) + R(e[1], f[0]) - R(e[0], f[0]) - R(e[1], f[1])) / 2
    tot = 0
    for e in star:
        M = [[Y(g, h) if g == e else (1 if g == h else 0) - Y(g, h) for h in star] for g in star]
        tot += det(M)
    return tot


def deletion_product(vertices, edges, v):
    """Compare each one-edge count ratio to an independent unit-current solve."""
    incident = [edge for edge in edges if v in edge]
    current = edges[:]
    initial = count = tau(vertices, current)
    product = Fraction(1)
    for e in incident[:-1]:
        resistance = reff(vertices, current, *e)
        current.remove(e)
        following = tau(vertices, current)
        check(following > 0, f"connected after deleting {e}")
        check(Fraction(following, count) == 1 - resistance, f"deletion ratio {e}")
        product *= 1 - resistance
        count = following
    remaining = [w for w in vertices if w != v]
    pruned = tau(remaining, [e for e in edges if v not in e])
    check(count == pruned, f"forced edge at {v}")
    check(product == Fraction(pruned, initial), f"telescoping product at {v}")
    return len(incident) * product


def gram_leaf(star, resistance, determinant):
    """Delete all star edges except the last and evaluate the smaller determinant."""
    offsets = [w for _, w in star[:-1]]
    v = star[0][0]
    matrix = [[int(i == j) - (resistance(v, i) + resistance(v, j) - resistance(i, j)) / 2
               for j in offsets] for i in offsets]
    return len(star) * determinant(matrix)


def leaf_frac_exact(V, E):
    """Prop 3.1 of the paper: sum_T |L(T)| / (n tau) = (1/n) sum_v deg(v) tau(G-v)/tau(G)."""
    t = tau(V, E)
    deg = {v: 0 for v in V}
    for a, b in E:
        deg[a] += 1
        deg[b] += 1
    s = Fraction(0)
    for v in V:
        V2 = [w for w in V if w != v]
        E2 = [e for e in E if v not in e]
        s += Fraction(deg[v] * tau(V2, E2), t)
    return s / len(V)


def brute_leaf_total(V, E):
    """Enumerate spanning trees directly: (number of trees, total leaves)."""
    n = len(V)
    cnt = leaves = 0
    for S in combinations(E, n - 1):
        parent = {v: v for v in V}

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        ok = True
        for a, b in S:
            ra, rb = find(a), find(b)
            if ra == rb:
                ok = False
                break
            parent[ra] = rb
        if ok:
            cnt += 1
            deg = {v: 0 for v in V}
            for a, b in S:
                deg[a] += 1
                deg[b] += 1
            leaves += sum(1 for v in V if deg[v] == 1)
    return cnt, leaves


def main():
    for n in range(3, 10):
        vertices = list(range(n))
        for edges, count in ((edges_cyc(n, 1), n), (edges_int(0, n-1, 1), 1)):
            check(brute_leaf_total(vertices, edges) == (count, 2 * count), f"first powers n={n}")

    # 1. Prop 3.1 vs brute-force tree enumeration (C_7^2, P_7^2).
    for V, E, name in [(list(range(7)), edges_cyc(7, 2), "C_7^2"), (list(range(1, 8)), edges_int(1, 7, 2), "P_7^2")]:
        cnt, lv = brute_leaf_total(V, E)
        check(cnt == tau(V, E), f"tau matrix-tree {name}")
        check(Fraction(lv, cnt * len(V)) == leaf_frac_exact(V, E), f"Prop 3.1 {name}")
    print("[1] Prop 3.1 / matrix-tree agree with enumeration")

    # 2. Step 1: per-vertex leaf probability = Phi(resistances on N[v]), exact.
    for k, n in [(2, 9), (2, 11), (3, 10), (3, 13)]:
        V, E = list(range(n)), edges_cyc(n, k)
        Rm = {}

        def R(a, b, V=V, E=E, Rm=Rm):
            key = (min(a, b), max(a, b))
            if key not in Rm:
                Rm[key] = reff(V, E, a, b)
            return Rm[key]
        star = [(0, j % n) for j in range(-k, k + 1) if j]
        actual = leaf_frac_exact(V, E)
        check(deletion_product(V, E, 0) == actual, f"deletion product C_{n}^{k}")
        check(gram_leaf(star, R, det_frac) == actual, f"grounded determinant C_{n}^{k}")
        check(phi_leaf(star, R, det_frac) == actual, f"Phi = leaf prob C_{n}^{k}")
        # path, bulk vertex v and boundary vertex 1
        Vp, Ep = list(range(1, n + 1)), edges_int(1, n, k)
        Rp = {}

        def Rq(a, b, Vp=Vp, Ep=Ep, Rp=Rp):
            key = (min(a, b), max(a, b))
            if key not in Rp:
                Rp[key] = reff(Vp, Ep, a, b)
            return Rp[key]
        t = tau(Vp, Ep)
        for v in (1, (n + 1) // 2):
            starp = [(v, w) for w in Vp if w != v and abs(w - v) <= k]
            deg = len(starp)
            direct = Fraction(deg * tau([w for w in Vp if w != v], [e for e in Ep if v not in e]), t)
            check(deletion_product(Vp, Ep, v) == direct, f"deletion product P_{n}^{k} v={v}")
            check(gram_leaf(starp, Rq, det_frac) == direct, f"grounded determinant P_{n}^{k} v={v}")
            check(phi_leaf(starp, Rq, det_frac) == direct, f"Phi = leaf prob P_{n}^{k} v={v}")
    print("[2] transfer-current formula reproduces leaf probabilities exactly")

    # 3. Rayleigh monotonicity on intervals and C_n^k <= F[a,b] (spanning subgraph).
    for k in (2, 3):
        prev = None
        for b in range(k + 1, k + 9):
            r = reff(list(range(-b, b + 1)), edges_int(-b, b, k), 0, 1)
            check(prev is None or r <= prev, f"Rayleigh F[-b,b] k={k} b={b}")
            prev = r
        n = 4 * k + 7
        a = -((n - 1) // 2)
        for d in range(1, k + 1):
            rc = reff(list(range(n)), edges_cyc(n, k), 0, d)
            rf = reff(list(range(a, a + n)), edges_int(a, a + n - 1, k), 0, d)
            check(rc <= rf, f"R_C <= R_F k={k} d={d}")
    print("[3] Rayleigh monotonicity checks pass")

    # 4. Lemma B (energy decay) exactly: B_{s+k} <= (1 - 1/K) B_s, K = 1 + k(k+1)/2.
    for k in (2, 3, 4):
        K = 1 + Fraction(k * (k + 1), 2)
        theta = 1 - 1 / K
        a, b = -(3 * k + 2), 6 * k + 3
        V, E = list(range(a, b + 1)), edges_int(a, b, k)
        for x, y in [(0, 1), (-k, k), (k, -1)]:
            marked = sorted(e for e in E if 0 in e)
            deleted = set(marked[:-1]) if x == 0 else set()
            edges = [e for e in E if e not in deleted]
            u = voltage(V, edges, x, y)

            def B(s):
                return sum((u[p] - u[q]) ** 2 for p, q in edges if p >= s and q >= s)
            for s in range(k + 1, b + 1):
                check(B(s + k) <= theta * B(s), f"decay k={k} xy={x},{y} s={s}")
    print("[4] energy decay lemma holds exactly on test strips")

    # 5. Lemma C test function: the explicit f on C_n^k has energy >= C_{C_n}, and the
    #    bound C_H + k^3/(L+1) + k(k+1)(k/(L+1)+omega)^2 dominates E(f).
    for k, n in [(2, 30), (3, 40)]:
        bb = n // 4
        L = n - 2 * bb - 1
        H_V, H_E = list(range(-bb, bb + 1)), edges_int(-bb, bb, k)
        for x, y in [(0, 1), (0, k), (-k, k)]:
            marked = sorted(e for e in H_E if 0 in e)
            deleted = set(marked[:-1]) if y == k and x == 0 else set()
            edges = [e for e in H_E if e not in deleted]
            deleted_cycle = {tuple(sorted((a % n, b % n))) for a, b in deleted}
            cycle = [e for e in edges_cyc(n, k) if e not in deleted_cycle]
            phi = voltage(H_V, edges, x, y)
            Rh = phi[x]
            u = {t: phi[t] / Rh for t in H_V}  # u(x)=1, u(y)=0
            CH = 1 / Rh
            f = {}
            for t in H_V:
                f[t % n] = u[t]
            for l in range(1, L + 1):
                f[(bb + l) % n] = u[bb] + (u[-bb] - u[bb]) * Fraction(l, L + 1)
            check(f[x % n] == 1 and f[y % n] == 0, "test function admissible")
            Ef = sum((f[p] - f[q]) ** 2 for p, q in cycle)
            Cc = 1 / reff(list(range(n)), cycle, x % n, y % n)
            check(Cc <= Ef, f"Dirichlet C_C <= E(f) k={k} n={n}")
            om = max(max(u[p] for p in range(bb - k + 1, bb + 1)) - min(u[p] for p in range(bb - k + 1, bb + 1)),
                     max(u[p] for p in range(-bb, -bb + k)) - min(u[p] for p in range(-bb, -bb + k)))
            bound = CH + Fraction(k ** 3, L + 1) + k * (k + 1) * (Fraction(k, L + 1) + om) ** 2
            check(Ef <= bound, f"energy bound for f k={k} n={n}")
    print("[5] cycle test-function bounds hold")

    # 6. Limit value: R_inf(d) via circulant/Fourier formula, Phi_k(R_inf), comparison with paper.
    def lam(t, k):
        return sum(2 - 2 * math.cos(j * t) for j in range(1, k + 1))

    def Rinf(d, k, N=8192):
        s = d * d / sum(j * j for j in range(1, k + 1))
        for j in range(1, N):
            t = 2 * math.pi * j / N
            s += 2 * (1 - math.cos(d * t)) / lam(t, k)
        return s / N

    # circulant formula equals direct resistance on C_n^k (exact vs float)
    for k, n in [(2, 13), (3, 17)]:
        for d in range(1, 2 * k + 1):
            direct = float(reff(list(range(n)), edges_cyc(n, k), 0, d))
            circ = sum(2 * (1 - math.cos(2 * math.pi * j * d / n)) / lam(2 * math.pi * j / n, k) for j in range(1, n)) / n
            check(abs(direct - circ) < 1e-12, f"circulant formula k={k} d={d}")

    lams = {}
    for k in (1, 2, 3, 4):
        Rv = {d: Rinf(d, k) for d in range(2 * k + 1)}
        star = [(0, j) for j in range(-k, k + 1) if j]
        def resistance(a, b):
            return Rv[abs(a - b)]
        lams[k] = gram_leaf(star, resistance, det_float)
        check(abs(lams[k] - phi_leaf(star, resistance, det_float)) < 1e-12,
              f"star determinants k={k}")
    check(abs(lams[1]) < 1e-12, "lambda_1 = 0 (cycles/paths)")
    check(abs(lams[2] - (-6 + 14 / math.sqrt(5))) < 1e-10, "lambda_2 = -6 + 14/sqrt5 (paper Thm 5.3.1/6.3.1)")
    check(Fraction(117451, 355635) < lams[4] < Fraction(117452, 355635), "lambda_4 in paper Cor 5.1 interval")
    print("[6] lambda_k:", {k: round(v, 12) for k, v in lams.items()})

    # 7. Finite-n leaf fractions approach lambda_k from both families (exact rationals).
    for k in (2, 3):
        rows = []
        for n in (16, 24, 32):
            c = float(leaf_frac_exact(list(range(n)), edges_cyc(n, k)))
            p = float(leaf_frac_exact(list(range(1, n + 1)), edges_int(1, n, k)))
            rows.append((n, c, p))
            check(abs(c - lams[k]) * n < 3 * k and abs(p - lams[k]) * n < 3 * k, f"O(1/n) approach k={k} n={n}")
        print(f"[7] k={k}:", [(n, round(c, 6), round(p, 6)) for n, c, p in rows], "limit", round(lams[k], 6))

    if FAILS:
        print(f"{len(FAILS)} CHECKS FAILED")
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
