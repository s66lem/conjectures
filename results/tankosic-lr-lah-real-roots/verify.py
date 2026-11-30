r"""Verifier for the real-rootedness of the (l,r)-Lah polynomials (Tankosic, JIS 26 (2023),
Article 23.2.6, Conjectures 9 and 10).

Polynomials are coefficient lists (index = degree) of Python ints / Fractions; all arithmetic is
exact. Single process, stdlib only.
Run: python -O -W error verify.py
"""
from fractions import Fraction
from math import factorial
import random


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def lah_row(n, l, r):
    """Row n of (l,r)-Lah numbers from the source recurrence (Theorem 4)."""
    row = {r: 1}
    for m in range(r + 1, n + 1):
        new = {}
        for k, v in row.items():
            new[k] = new.get(k, 0) + (m + k - 1) ** l * v
            new[k + 1] = new.get(k + 1, 0) + v
        row = new
    return [row.get(k, 0) for k in range(n + 1)]


# operators on coefficient lists
def mul_x(p):
    return [0] + list(p)


def theta(p):
    return [m * c for m, c in enumerate(p)]


def one_plus_D(p):
    out = list(p)
    for m in range(1, len(p)):
        out[m - 1] += m * p[m]
    return out


def E(p, l):  # x^m -> x^m / (m!)^(l-1)
    return [Fraction(c, factorial(m) ** (l - 1)) for m, c in enumerate(p)]


def Einv(p, l):
    return [c * factorial(m) ** (l - 1) for m, c in enumerate(p)]


def add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def power(op, p, e):
    for _ in range(e):
        p = op(p)
    return p


# exact real-root counting (Sturm)
def pdiv(a, b):
    a = [Fraction(c) for c in a]
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 1)
    while len(trim(a)) >= len(b):
        a = trim(a)
        s = len(a) - len(b)
        f = a[-1] / b[-1]
        q[s] = f
        for i, c in enumerate(b):
            a[i + s] -= f * c
    return q, trim(a)


def deriv(p):
    return [m * c for m, c in enumerate(p)][1:]


def gcd_poly(a, b):
    a, b = trim(a), trim(b)
    while b:
        _, rem = pdiv(a, b)
        a, b = b, rem
    return a


def sign_changes(vals):
    s = [v for v in vals if v != 0]
    return sum(1 for i in range(1, len(s)) if (s[i] > 0) != (s[i - 1] > 0))


def roots_all_negative_simple_count(p):
    """Number of distinct roots of p in (-inf, 0), via Sturm; p(0) != 0 assumed."""
    seq = [trim(p), trim(deriv(p))]
    while len(seq[-1]) > 1:
        _, rem = pdiv(seq[-2], seq[-1])
        if not rem:
            break
        seq.append([-c for c in rem])
    at_minus_inf = [c[-1] * (-1) ** (len(c) - 1) for c in seq]
    at_zero = [c[0] for c in seq]
    return sign_changes(at_minus_inf) - sign_changes(at_zero)


def real_rooted(p):
    """All roots of p real (exact): shift by c > max |root| bound so all roots become negative."""
    p = trim(p)
    bound = 1 + sum(abs(Fraction(c, 1) / p[-1]) for c in p[:-1])  # Cauchy bound
    # q(x) = p(x + bound): roots of q are roots of p minus bound, all real ones < 0
    q = [Fraction(0)] * len(p)
    for i, c in enumerate(p):
        for j in range(i + 1):
            q[j] += c * Fraction(factorial(i), factorial(j) * factorial(i - j)) * bound ** (i - j)
    return real_nonpositive_rooted(q)


def real_nonpositive_rooted(p):
    """All roots of p real and <= 0 (exact)."""
    p = trim(p)
    z = 0
    while p[z] == 0:
        z += 1
    q = p[z:]
    deg = len(q) - 1
    if deg == 0:
        return True
    g = gcd_poly(q, deriv(q))
    if len(g) > 1:  # repeated roots: check the squarefree part and the gcd recursively
        sq, rem = pdiv(q, g)
        require(not rem, "exact division")
        return real_nonpositive_rooted(sq) and real_nonpositive_rooted(g)
    return roots_all_negative_simple_count(q) == deg


# 1. source data
require(lah_row(4, 2, 2)[3] == 52, "Example 3: <4,3>^(2)_2 = 52")
require(lah_row(6, 1, 1)[3] == 1200, "l=1, r=1 is the Lah number L(6,3)=1200")

checked = 0
for l in range(1, 6):
    for r in range(0, 5):
        R = [0] * (2 * r) + [1]  # R_r = x^r P_r = x^(2r)
        H = Einv(R, l)
        for n in range(r + 1, 17):
            row = lah_row(n, l, r)  # r = 0: P_0 = 1, same recurrence
            # 2. R_n = x (x + theta^l) R_{n-1}
            R = mul_x(add(mul_x(R), power(theta, R, l)))
            require(trim(R) == trim([0] * n + row), "R_n = x^n P_n (l=%d r=%d n=%d)" % (l, r, n))
            # 3. H_n = (theta^(l-1) x)^2 (1+D) H_{n-1}, and E H_n = R_n
            H = one_plus_D(H)
            for _ in range(2):
                H = power(theta, mul_x(H), l - 1)
            require(trim(E(H, l)) == trim(R), "E H_n = R_n (l=%d r=%d n=%d)" % (l, r, n))
            if n <= 14 and l <= 4:
                # 4. Conjecture 10: real non-positive roots (exact Sturm)
                require(real_nonpositive_rooted(row), "real-rooted P_n (l=%d r=%d n=%d)" % (l, r, n))
                require(real_nonpositive_rooted(H), "real-rooted H_n (l=%d r=%d n=%d)" % (l, r, n))
            # 5. Conjecture 9: strict log-concavity for max(r,1) <= k <= n
            for k in range(max(r, 1), n + 1):
                left = row[k - 1] if k >= 1 else 0
                right = row[k + 1] if k + 1 <= n else 0
                require(row[k] > 0 and row[k] ** 2 > left * right, "strict LC (l=%d r=%d n=%d k=%d)" % (l, r, n, k))
            checked += 1

# 6. lemma checks on random nonpositive-rooted polynomials
rng = random.Random(222)
for _ in range(60):
    roots = [-rng.randint(0, 9) for _ in range(rng.randint(1, 7))]
    p = [1]
    for a in roots:  # multiply by (x - a), a <= 0
        p = add(mul_x(p), [-a * c for c in p])
    for name, q in (("1+D", one_plus_D(p)), ("theta", theta(mul_x(p))), ("1/m!", E(p, 2))):
        require(real_nonpositive_rooted(q), "lemma %s preserves real non-positive roots" % name)
    # N! * E1(p) = (reverse p)(D) x^N with N = deg p (the identity used for E1)
    N = len(p) - 1
    rev = p[::-1]
    lhs = [0] * (N + 1)
    for j, c in enumerate(rev):  # c * D^j x^N = c * N!/(N-j)! x^(N-j)
        lhs[N - j] += c * factorial(N) // factorial(N - j)
    require(lhs == [c * (factorial(N) // factorial(m)) for m, c in enumerate(p)],
            "N! E1(p) = rev(p)(D) x^N")
    # beta*q + q' is real-rooted for any real beta and any real-rooted q (roots of any sign)
    q = [1]
    for a in [rng.randint(-6, 6) for _ in range(rng.randint(1, 6))]:
        q = add(mul_x(q), [-a * c for c in q])
    for beta in (-3, -1, 2, 5):
        g = add([beta * c for c in q], deriv(q))
        require(real_rooted(g), "beta*q + q' real-rooted (beta=%d)" % beta)

# 7. sanity: the checker rejects a polynomial with complex roots (x^2 + x + 1)
require(not real_nonpositive_rooted([1, 1, 1]), "checker rejects x^2+x+1")
require(not real_nonpositive_rooted([-1, 0, 1]), "checker rejects a positive root")
require(real_rooted([-1, 0, 1]) and not real_rooted([1, 0, 1]), "real_rooted checker")

print("checked %d rows (l<=5, r<=4, n<=16; Sturm for l<=4, n<=14)" % checked)
print("ALL CHECKS PASSED")
