"""Stdlib checks for the Abate OP6 / Favre-Wulcan counterexamples.

Run: python -O -W error verify.py
"""
import math
from fractions import Fraction
from itertools import product

A = [[0, 1, 1], [2, 1, 0], [0, 4, 1]]
B = [[1, 2, 0], [0, 2, 2], [1, 0, 1]]
K_MAX = 200


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def charpoly3(M):
    """Coefficients of t^3 + c2 t^2 + c1 t + c0."""
    tr = M[0][0] + M[1][1] + M[2][2]
    m2 = sum(M[i][i] * M[j][j] - M[i][j] * M[j][i] for i in range(3) for j in range(i + 1, 3))
    return [-det3(M), m2, -tr]


def rowsums(M, n):
    v, out = [1, 1, 1], []
    for _ in range(n + 1):
        out.append(v)
        v = matvec(M, v)
    return out


# --- polynomials as {exponent tuple: coeff} ---
def pmul(P, Q):
    R = {}
    for a, x in P.items():
        for b, y in Q.items():
            e = tuple(i + j for i, j in zip(a, b))
            R[e] = R.get(e, 0) + x * y
    return {e: c for e, c in R.items() if c}


def padd(P, Q):
    R = dict(P)
    for e, c in Q.items():
        R[e] = R.get(e, 0) + c
    return {e: c for e, c in R.items() if c}


def ppow(P, k):
    R = {(0, 0, 0): 1}
    for _ in range(k):
        R = pmul(R, P)
    return R


def compose(f, g):
    """(f o g)_i = f_i(g)."""
    out = []
    for fi in f:
        acc = {}
        for e, c in fi.items():
            term = {(0, 0, 0): c}
            for j in range(3):
                term = pmul(term, ppow(g[j], e[j]))
            acc = padd(acc, term)
        out.append(acc)
    return out


def mono(e):
    return {tuple(e): 1}


def hankel_rank(seq, L):
    rows = [[Fraction(seq[i + j]) for j in range(L)] for i in range(L)]
    rank, col = 0, 0
    for col in range(L):
        piv = next((i for i in range(rank, L) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(L):
            if i != rank and rows[i][col]:
                f = rows[i][col] / rows[rank][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def main():
    # Spectral data.
    check(det3(A) == 6 and det3(B) == 6, "determinants")
    check(charpoly3(A) == [-6, -1, -2], "charpoly A = t^3-2t^2-t-6 = (t-3)(t^2+t+2)")
    check(charpoly3(B) == [-6, 5, -4], "charpoly B = t^3-4t^2+5t-6 = (t-3)(t^2-t+2)")
    for p in (1, -1):
        mu = complex(p / 2, math.sqrt(7) / 2)
        check(abs(mu * mu - p * mu + 2) < 1e-12 and abs(abs(mu) - math.sqrt(2)) < 1e-12, "|mu|")

    r, s = rowsums(A, K_MAX), rowsums(B, K_MAX)
    for k in range(K_MAX + 1):
        a, b, c = r[k]
        check(2 * a + 3 * b + c == 6 * 3 ** k, "left eigenvector identity")
        check(min(a, b, c) >= 1 and a <= c and b + c <= 6 * a and 2 * a <= 5 * b
              and 4 * b <= 5 * c, "invariant cone for A")
        check(min(a, b) <= 4 ** k, "4^k bound")
        x, y, z = s[k]
        check(min(x, y, z) >= 1 and z <= x and z <= y and x <= 2 * y + z, "invariant cone for B")

    # d-sequences: recurrence, oddness, closed form.
    for rows, p in ((r, -1), (s, 1)):
        d = [v[0] - v[1] for v in rows]
        check(d[0] == 0 and d[1] == -1, "initial values")
        theta = math.acos(p * math.sqrt(2) / 4)
        K = 1 / (math.sqrt(2) * math.sin(theta))
        for k in range(K_MAX - 1):
            check(d[k + 2] == p * d[k + 1] - 2 * d[k], "d recurrence")
        for k in range(1, K_MAX + 1):
            check(d[k] % 2 == 1, "d odd")
        for k in range(60):
            pred = -K * math.sqrt(2) ** k * math.sin(k * theta)
            check(abs(d[k] - pred) <= 1e-9 * max(1.0, abs(pred)), "closed form")

    # Iterates of the germs (3 nontrivial coordinates; extra ones decouple).
    f0 = [mono((0, 1, 1)), mono((2, 1, 0)), mono((0, 4, 1))]
    ff = [padd(f0[0], mono((6, 0, 0))), padd(f0[1], mono((0, 6, 0))), padd(f0[2], mono((0, 0, 6)))]
    gg = [mono((1, 2, 0)), mono((0, 2, 2)), mono((1, 0, 1))]
    i0, ifin, ig = f0, ff, gg
    for k in range(1, 4):
        for i in range(3):
            check(min(map(sum, i0[i])) == r[k][i], "order of f0^k")
            check(min(map(sum, ifin[i])) == r[k][i], "order of f^k")
            check(max(map(sum, ig[i])) == s[k][i], "degree of g^k")
            check(min(ifin[i].values()) > 0, "nonnegative coefficients")
        if k < 3:
            i0, ifin, ig = compose(f0, i0), compose(ff, ifin), compose(gg, ig)

    # Evaluated Jacobian blocks at (1,1,1).
    check(det3([[6, 1, 1], [2, 7, 0], [0, 4, 7]]) == 288, "finite germ Jacobian")

    # Finite germ: nonzero solutions have z2^66 = -1, so |z2| = 1.
    for t in range(66):
        z2 = complex(math.cos((2 * t + 1) * math.pi / 66), math.sin((2 * t + 1) * math.pi / 66))
        z1sq, z3 = -z2 ** 5, z2 ** 14
        check(abs(z2 * z3 + z1sq ** 3) < 1e-9 and abs(z2 ** 4 * z3 + z3 ** 6) < 1e-9, "zero set")

    # No short recurrences: Hankel matrices of c(f0^k) and deg(g^k) have full rank.
    c = [min(v[0], v[1]) for v in r[1:]]
    deg = [max(v[0], v[1]) for v in s[1:]]
    for seq in (c, deg, c[1::2], deg[2::3]):
        for L in range(2, 13):
            check(hankel_rank(seq, L) == L, "Hankel rank")

    # Density step: Dirichlet approximants of theta/pi never hit sin(n theta) = 0.
    for p in (1, -1):
        theta = math.acos(p * math.sqrt(2) / 4)
        check(min(abs(math.sin(n * theta)) for n in range(1, 2000)) > 1e-4, "sin(n theta)")

    # Spot check the Cesaro coefficient of |sin| at frequency 2 (Lemma 2 heuristics).
    theta = math.acos(-math.sqrt(2) / 4)
    N = 200000
    avg = sum(abs(math.sin(m * theta)) * math.cos(2 * m * theta) for m in range(N)) / N
    check(abs(avg + 2 / (3 * math.pi)) < 1e-3, "Fourier coefficient of |sin|")

    for q, r0 in product((1, 2, 3), (0, 1)):
        sub = [min(v[0], v[1]) for v in r[q + r0::q]][:30]
        check(hankel_rank(sub, 10) == 10, "progression Hankel rank")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
