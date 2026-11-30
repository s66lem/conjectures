r"""Standalone check for Cho-Kim-Kim-Lee, ECA 6:2 (2026) #S2R12, Problems 6.1-6.3.

Exact integer arithmetic, standard library only. Checks:
 1. Brute force of Definition 2.2 cards against Theorem 3.5 of the paper, A003480, A370304.
 2. sum_b J0(b,k,1) x^b = 1/((1-x-...-x^k) prod_{i<=k}(1-x^i))  (Theorem 2).
 3. M-recursion used in the Lean proof: #cards(alpha, beta) = M(alpha, b::beta).
 4. (sum_b J(b,k,1) x^b) * D_k^(k+1) is a polynomial N_k with N_k(rho_k) = 1.
 5. rho_k strictly decreasing in k (pairwise distinct roots).
 6. Sandwich #Comp_k(b) <= J0(b,k,1) <= J(b,k,1) <= (b+1)^k #Comp_k(b).
Run: python -O -W error verify.py
"""
from fractions import Fraction
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def comps(n, k):
    if n == 0:
        yield ()
        return
    for p in range(1, min(n, k) + 1):
        for c in comps(n - p, k):
            yield (p,) + c


def n_cards(a, b):
    """Cards (a, b, f) of Definition 2.2: f:[r]->{0}u[s] strictly increasing with
    a_i <= b_f(i) when f(i) != 0. By monotonicity only f(1) can be 0."""
    if not a:
        return 1
    r, s = len(a), len(b)
    tot = 0
    for start in (1, 0):  # start = 1 means f(1) = 0
        idx = range(start, r)
        for img in combinations(range(s), r - start):
            if all(a[i] <= b[j] for i, j in zip(idx, img)):
                tot += 1
    return tot


def M(a, b):
    if not a:
        return 1
    if not b:
        return 0
    return M(a, b[1:]) + (M(a[1:], b[1:]) if a[0] <= b[0] else 0)


N = 41


def mul(p, q):
    out = [0] * N
    for i, x in enumerate(p[:N]):
        if x:
            for j in range(N - i):
                out[i + j] += x * q[j]
    return out


def inv(p):
    require(p[0] == 1, "inv needs constant term 1")
    out = [0] * N
    out[0] = 1
    for n in range(1, N):
        out[n] = -sum(p[i] * out[n - i] for i in range(1, n + 1))
    return out


def poly(c):
    return (list(c) + [0] * N)[:N]


def D(k):
    return poly([1] + [-1] * k)


def thm35(k):
    Dinv = inv(D(k))
    tot = [0] * N
    for a in comps(k, k):
        sgn = (-1) ** sum(1 for p in a if p >= 2)
        term = poly([0] * (k - len(a)) + [sgn])
        for _ in range(1 + len(a)):
            term = mul(term, Dinv)
        tot = [u + v for u, v in zip(tot, term)]
    return tot


def j0_formula(k):
    den = D(k)
    for i in range(1, k + 1):
        den = mul(den, poly([1] + [0] * (i - 1) + [-1]))
    return inv(den)


# 1-3. brute force
BMAX = {1: 9, 2: 9, 3: 8, 4: 8}
for k, bmax in BMAX.items():
    T, F0 = thm35(k), j0_formula(k)
    for b in range(bmax + 1):
        cs = list(comps(b, k))
        for a in cs:
            for c in cs:
                require(n_cards(a, c) == M(a, (b,) + c), f"M-recursion k={k} {a} {c}")
        J = sum(n_cards(a, c) for a in cs for c in cs)
        J0 = sum(n_cards(a, a) for a in cs)
        require(J == T[b], f"Thm 3.5 k={k} b={b}")
        require(J0 == F0[b], f"Theorem 2 k={k} b={b}")
A003480 = [1, 2, 7, 24, 82, 280, 956, 3264]
for b, v in enumerate(A003480):
    cs = list(comps(b, max(b, 1)))
    require(sum(n_cards(a, c) for a in cs for c in cs) == v, f"A003480 b={b}")
A370304 = [1, 2, 7, 17, 41, 91, 195, 403, 812, 1601, 3102, 5922, 11165, 20824, 38477]
require(thm35(2)[:15] == A370304, "A370304")
print("1-3. brute force = Theorem 3.5 = M-recursion; Theorem 2 (k<=4, b<=8/9); A003480, A370304")


# 4. N_k = F_k * D_k^(k+1) is a polynomial with N_k(rho_k) = 1
def rho(k, iters=200):
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if 1 - sum(mid ** i for i in range(1, k + 1)) > 0:
            lo = mid
        else:
            hi = mid
    return lo


for k in range(1, 6):
    prod = thm35(k)
    for _ in range(k + 1):
        prod = mul(prod, D(k))
    deg = k * (k + 1) + k
    require(deg < N - 1 and all(x == 0 for x in prod[deg + 1:]), f"N_{k} not polynomial")
    r = rho(k, 60)
    val = sum(Fraction(c) * r ** i for i, c in enumerate(prod[:deg + 1]))
    require(abs(val - 1) < Fraction(1, 10 ** 6), f"N_{k}(rho_{k}) != 1")
print("4. F_k * D_k^(k+1) polynomial with N_k(rho_k) = 1 for k <= 5")

# 5. rho_k strictly decreasing
rs = [rho(k, 80) for k in range(1, 16)]
require(all(rs[i] > rs[i + 1] > Fraction(1, 2) for i in range(len(rs) - 1)), "rho_k")
print("5. rho_k:", ", ".join(f"{float(x):.6f}" for x in rs[:6]), "... strictly decreasing")

# 6. sandwich
for k in range(1, 9):
    T, F0, C = thm35(k), j0_formula(k), inv(D(k))
    for b in range(N):
        require(C[b] <= F0[b] <= T[b] <= (b + 1) ** k * C[b], f"sandwich k={k} b={b}")
print("6. #Comp_k(b) <= J0 <= J <= (b+1)^k #Comp_k(b) for k<=8, b<=40")
print("ALL CHECKS PASSED")
