r"""Checks for the answer to Problem 2.1 of da Fonseca--Saraiva, Discrete Math. Lett. 16 (2025) 116-120.

G_p (p even) = P_{2p+1}[K_2, S_{b_1}, K_2, S_{b_2}, ..., S_{b_p}, K_2],  b_i = i(p+1-i)/2.
All arithmetic is exact (integers and fractions).

  1. Moran lemma: the path Laplacian with weights w_x = x(p+1-x) has spectrum {t(t+1) : 0 <= t <= p}
     (p <= 12, by exact nullities; and symbolically, L x^t = t(t+1) x^t + lower terms, for t <= 12).
  2. For p = 2, 4, 6, 8: order 2(p+1) + p(p+1)(p+2)/12, BFS diameter 2p, and the claimed integral
     spectrum (exact nullity of A - lam I for each claimed lam; A symmetric, multiplicities sum to n).
  3. The bound 4n < D(D+3) holds exactly for p in {4, 6} among p = 2, 4, ..., 20.
  4. The certificate data in the Lean file (blk, lam, d, P for G4) is read back and checked:
     A P = P diag(lam), P^T P = diag(d), d != 0, and blk matches the block chain.
  5. Negative control: a wrong eigenvalue claim is rejected.

Run: python -O -W error verify.py
"""
from collections import deque
from fractions import Fraction
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[2] / "lean" / "Conjectures" / "DaFonsecaIntegralGraphDiameter.lean"


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def rank(M):
    """Exact rank of an integer matrix (Bareiss fraction-free elimination)."""
    A = [row[:] for row in M]
    n, m = len(A), len(A[0])
    r, prev = 0, 1
    for c in range(m):
        piv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(r + 1, n):
            for j in range(c + 1, m):
                A[i][j] = (A[i][j] * A[r][c] - A[i][c] * A[r][j]) // prev
            A[i][c] = 0
        prev = A[r][c]
        r += 1
        if r == n:
            break
    return r


def build(p):
    """Adjacency matrix and block index of G_p."""
    sizes = []
    for i in range(p + 1):
        sizes.append(2)
        if i < p:
            sizes.append((i + 1) * (p - i) // 2)
    blk = [a for a, s in enumerate(sizes) for _ in range(s)]
    n = len(blk)
    A = [[int(u != v and ((blk[u] == blk[v] and blk[u] % 2 == 0) or abs(blk[u] - blk[v]) == 1))
          for v in range(n)] for u in range(n)]
    return A, blk


def diameter(A):
    n = len(A)
    nb = [[j for j in range(n) if A[i][j]] for i in range(n)]
    best = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in nb[u]:
                if dist[v] < 0:
                    dist[v] = dist[u] + 1
                    q.append(v)
        require(min(dist) >= 0, "disconnected")
        best = max(best, max(dist))
    return best


def has_spectrum(A, spec):
    """spec: eigenvalue -> multiplicity. For symmetric A, nullities summing to n pin the spectrum."""
    n = len(A)
    if sum(spec.values()) != n:
        return False
    for lam, mult in spec.items():
        M = [[A[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)]
        if n - rank(M) != mult:
            return False
    return True


def claimed_spectrum(p, n):
    spec = {lam: 1 for lam in range(1, p + 2)}
    spec.update({-lam: 1 for lam in range(2, p + 1)})
    spec[-1] = p + 2
    spec[0] = n - sum(spec.values())
    return spec


def moran_numeric(p):
    w = [i * (p + 1 - i) for i in range(p + 2)]
    L = [[0] * (p + 1) for _ in range(p + 1)]
    for x in range(p + 1):
        L[x][x] = w[x] + w[x + 1]
        if x > 0:
            L[x][x - 1] = -w[x]
        if x < p:
            L[x][x + 1] = -w[x + 1]
    for t in range(p + 1):
        M = [[L[i][j] - (t * (t + 1) if i == j else 0) for j in range(p + 1)] for i in range(p + 1)]
        require(p + 1 - rank(M) == 1, f"Moran p={p} t={t}")


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_shift(f, s):
    """Coefficients of f(x + s) (s = +1 or -1), coefficients low to high."""
    out = [0] * len(f)
    pw = [1]
    for c in f:
        for k, x in enumerate(pw):
            out[k] += c * x
        pw = poly_mul(pw, [s, 1])
    return out


def moran_symbolic(p, t):
    """L x^t as a polynomial in x, with p symbolic only through the given integer p."""
    f = [0] * t + [1]
    d_back = [a - b for a, b in zip(f, poly_shift(f, -1))]  # f(x) - f(x-1)
    d_fwd = [a - b for a, b in zip(poly_shift(f, 1), f)]    # f(x+1) - f(x)
    w_x = [0, p + 1, -1]                                     # x(p+1-x)
    w_x1 = [p, p - 1, -1]                                    # (x+1)(p-x)
    t1, t2 = poly_mul(w_x, d_back), poly_mul(w_x1, d_fwd)
    Lf = [a - b for a, b in zip(t1, t2)]
    while len(Lf) > 1 and Lf[-1] == 0:
        Lf.pop()
    require(len(Lf) == t + 1 and Lf[t] == t * (t + 1), f"symbolic Moran p={p} t={t}")


def lean_vec(text, name):
    m = re.search(rf"def {name} : Fin \d+ → [ℕℤ] := !\[([^\]]*)\]", text)
    require(m is not None, f"{name} not found in Lean file")
    return [int(x) for x in m.group(1).split(",")]


def lean_mat(text, name):
    m = re.search(rf"def {name} : Matrix[^\n]*\n\s*!!\[(.*?)\]", text, re.S)
    require(m is not None, f"{name} not found in Lean file")
    return [[int(x) for x in row.split(",")] for row in m.group(1).split(";")]


def check_lean_certificate(text, p):
    A, blk = build(p)
    n = len(A)
    require(lean_vec(text, f"blk{p}") == blk, f"blk{p} mismatch")
    lam, d, P = lean_vec(text, f"lam{p}"), lean_vec(text, f"d{p}"), lean_mat(text, f"P{p}")
    require(len(P) == n and all(len(r) == n for r in P), f"P{p} shape")
    for i in range(n):
        for j in range(n):
            require(sum(A[i][k] * P[k][j] for k in range(n)) == P[i][j] * lam[j], f"A P{p} != P diag")
            require(sum(P[k][i] * P[k][j] for k in range(n)) == (d[i] if i == j else 0), f"P{p}^T P")
    require(all(x != 0 for x in d), f"d{p} has a zero")
    spec = {}
    for x in lam:
        spec[x] = spec.get(x, 0) + 1
    require(spec == claimed_spectrum(p, n), f"lam{p} is not the claimed spectrum")
    c = blk.index(p)
    require(blk[c] == p and blk[0] == 0 and blk[n - 1] == 2 * p, f"centre/ends of G{p}")


def main():
    for p in range(1, 13):
        moran_numeric(p)
        for t in range(p + 1):
            moran_symbolic(p, t)
    print("Moran lemma: spec(L_w) = {t(t+1)} for p = 1..12, numerically and symbolically  OK")

    for p in (2, 4, 6, 8):
        A, _ = build(p)
        n = len(A)
        D = diameter(A)
        require(n == 2 * (p + 1) + p * (p + 1) * (p + 2) // 12, "order formula")
        require(D == 2 * p, "diameter")
        require(has_spectrum(A, claimed_spectrum(p, n)), f"spectrum of G_{p}")
        print(f"p={p}: n={n}, D={D}, D(D+3)/4={Fraction(D * (D + 3), 4)}, integral spectrum OK")

    below = [p for p in range(2, 21, 2)
             if 4 * (2 * (p + 1) + p * (p + 1) * (p + 2) // 12) < 2 * p * (2 * p + 3)]
    require(below == [4, 6], f"bound comparison {below}")
    print("4n < D(D+3) exactly for p in {4, 6} among even p <= 20")

    text = LEAN.read_text(encoding="utf-8")
    check_lean_certificate(text, 4)
    print("Lean certificate for G4: A P = P diag(lam), P^T P = diag(d), d != 0  OK")

    A, _ = build(4)
    bad = claimed_spectrum(4, 20)
    bad[5] -= 1
    bad[6] = 1
    require(not has_spectrum(A, bad), "negative control accepted a wrong spectrum")
    print("Negative control (eigenvalue 6 in place of 5) rejected  OK")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
