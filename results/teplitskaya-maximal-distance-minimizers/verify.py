r"""Checks for the unit-square construction answering Teplitskaya's Questions 1.6 and 2.8.

Run:  python -O -W error verify.py

1. Exact arithmetic in Q(sqrt 3): unit directions, balancing identities, Steiner points,
   120-degree angles, edge lengths, calibration constants, contact inequalities.
2. Energetic sets of St1 and St2 for M8(r) on a dense sample of both trees.
3. Margins of every case of the minimality proof at the threshold r* = (2 - sqrt 3)/24,
   and randomized tests of the calibration bounds in R^3.
4. Numerical minimization of two-hub trees through the contact balls.
5. The shortening and covering steps behind |M| >= 8.
6. The five-terminal example: all 15 full topologies, the two optimal trees, |M_fin| = 9.
"""

import math
import random
import sys
from fractions import Fraction as Q

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------- exact Q(sqrt 3)
class S3:
    """a + b*sqrt(3) with rational a, b."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, o):
        o = lift(o)
        return S3(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = lift(o)
        return S3(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return lift(o) - self

    def __neg__(self):
        return S3(-self.a, -self.b)

    def __mul__(self, o):
        o = lift(o)
        return S3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = lift(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def sign(self):
        """Exact sign of a + b*sqrt(3)."""
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return int(a > 0 or b > 0)
        if a <= 0 and b <= 0:
            return -int(a < 0 or b < 0)
        d = a * a - 3 * b * b
        if d == 0:
            return 0
        return (1 if a > 0 else -1) if d > 0 else (1 if b > 0 else -1)


def lift(x):
    return x if isinstance(x, S3) else S3(x)


R3 = S3(0, 1)
H = Q(1, 2)


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def scal(c, p):
    return (c * p[0], c * p[1])


P = [(S3(0), S3(0)), (S3(1), S3(0)), (S3(1), S3(1)), (S3(0), S3(1))]
U = [(S3(H), H * R3), (S3(-H), H * R3), (S3(-H), -H * R3), (S3(H), -H * R3)]
V = [(H * R3, S3(H)), (-H * R3, S3(H)), (-H * R3, S3(-H)), (H * R3, S3(-H))]
SL = (R3 * Q(1, 6), S3(H))
SR = (1 - R3 * Q(1, 6), S3(H))
SB = (S3(H), R3 * Q(1, 6))
ST = (S3(H), 1 - R3 * Q(1, 6))
ZERO = (S3(0), S3(0))
L0 = 1 + R3


def exact_checks():
    for i in range(4):
        check(dot(U[i], U[i]) == 1 and dot(V[i], V[i]) == 1, f"unit norm at corner {i + 1}")
        check(dot(U[i], V[i]) == H * R3, f"<u{i + 1},v{i + 1}> = sqrt3/2")
    check(add(U[0], U[3]) == (S3(1), S3(0)), "u1 + u4 = (1,0)")
    check(add(U[1], U[2]) == (S3(-1), S3(0)), "u2 + u3 = (-1,0)")
    check(add(V[0], V[1]) == (S3(0), S3(1)), "v1 + v2 = (0,1)")
    check(add(V[2], V[3]) == (S3(0), S3(-1)), "v3 + v4 = (0,-1)")
    check(-sum((dot(U[i], P[i]) for i in range(4)), S3(0)) == L0, "-sum <u_i,p_i> = 1 + sqrt3")
    check(-sum((dot(V[i], P[i]) for i in range(4)), S3(0)) == L0, "-sum <v_i,p_i> = 1 + sqrt3")
    # Steiner points lie on the rays p_i + t u_i at distance sqrt3/3, angles 120 degrees
    leg = R3 * Q(1, 3)
    for corner, d, s in ((0, U, SL), (3, U, SL), (1, U, SR), (2, U, SR),
                         (0, V, SB), (1, V, SB), (2, V, ST), (3, V, ST)):
        check(sub(s, P[corner]) == scal(leg, d[corner]), f"Steiner point on ray {corner + 1}")
    check(dot(U[0], U[3]) == S3(-H), "120 degrees at sL")
    check(dot(U[1], U[2]) == S3(-H), "120 degrees at sR")
    bar = sub(SR, SL)
    check(dot(bar, bar) == (1 - leg) * (1 - leg), "|sL sR| = 1 - sqrt3/3")
    check(4 * leg + (1 - leg) == L0, "tree length 1 + sqrt3")
    # contact: <w, z - p> >= 0 at the four square vertices (hence on the square)
    for d in (U, V):
        for i in range(4):
            for z in P:
                check(dot(d[i], sub(z, P[i])).sign() >= 0, "direction points into the square")
    # tripod used in Case 4b: e_q = v1 + v2, e3 = v3, e4 = v4
    eq = add(V[0], V[1])
    val = -(dot(eq, P[0]) + dot(V[2], P[2]) + dot(V[3], P[3]))
    check(val == 1 + H * R3, "tripod constant 1 + sqrt3/2")
    print("[ok] exact identities in Q(sqrt3)")


# ---------------------------------------------------------------- floating point
s2, s3 = math.sqrt(2.0), math.sqrt(3.0)
Lf = 1.0 + s3
pf = [(0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (1.0, 1.0, 0.0), (0.0, 1.0, 0.0)]
uf = [(0.5, s3 / 2, 0.0), (-0.5, s3 / 2, 0.0), (-0.5, -s3 / 2, 0.0), (0.5, -s3 / 2, 0.0)]
vf = [(s3 / 2, 0.5, 0.0), (-s3 / 2, 0.5, 0.0), (-s3 / 2, -0.5, 0.0), (s3 / 2, -0.5, 0.0)]
sLf, sRf = (s3 / 6, 0.5, 0.0), (1 - s3 / 6, 0.5, 0.0)
sBf, sTf = (0.5, s3 / 6, 0.0), (0.5, 1 - s3 / 6, 0.0)
St1 = [(pf[0], sLf), (pf[3], sLf), (sLf, sRf), (sRf, pf[1]), (sRf, pf[2])]
St2 = [(pf[0], sBf), (pf[1], sBf), (sBf, sTf), (sTf, pf[2]), (sTf, pf[3])]


def fsub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def fadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def fmul(c, a):
    return tuple(c * x for x in a)


def fdot(a, b):
    return sum(x * y for x, y in zip(a, b))


def fdist(a, b):
    return math.sqrt(fdot(fsub(a, b), fsub(a, b)))


def sample(tree, n=400):
    for a, b in tree:
        for k in range(n + 1):
            yield fadd(a, fmul(k / n, fsub(b, a)))


def energetic_checks():
    for r in (1e-3, 1e-2, (2 - s3) / 24):
        M8 = [fsub(pf[i], fmul(r, uf[i])) for i in range(4)] + \
             [fsub(pf[i], fmul(r, vf[i])) for i in range(4)]
        for name, tree in (("St1", St1), ("St2", St2)):
            pts = list(sample(tree))
            for j, y in enumerate(M8):
                c = pf[j % 4]
                dmin = min(fdist(z, y) for z in pts)
                check(abs(dmin - r) < 1e-12, f"{name}: dist(M8 point, tree) = r")
                near = [z for z in pts if fdist(z, y) < r + 1e-9]
                check(all(fdist(z, c) < 1e-6 for z in near), f"{name}: unique contact at corner")
    # sB lies on St2 but not on St1
    d = min(fdist(sBf, z) for z in sample(St1, 4000))
    check(d > 0.1, "sB is far from St1")
    print("[ok] energetic sets {p1,p2,p3,p4} for both trees; St1 != St2")


def margin_checks():
    r = (2 - s3) / 24
    check(2 * s2 - 8 * r > Lf, "Case 3 margin")
    check(Lf + (2 * s3 - 3) * r > Lf, "Case 4a margin")
    check(2 + s2 - 14 * r > Lf, "Case 4b legs margin")
    check(abs((2 + s3 / 2 - 12 * r) - Lf) < 1e-12, "Case 4b hub: threshold is exact")
    check(r > 1 / 100, "r* exceeds 1/100")
    print(f"[ok] case margins; threshold r* = {r:.7f}")


def rand_ball(c, rad, rng):
    while True:
        x = tuple(rng.uniform(-1, 1) for _ in range(3))
        if fdot(x, x) <= 1:
            return fadd(c, fmul(rad, x))


def random_bound_checks(rng):
    r = 0.011
    worst_u = worst_v = worst_d = 1e9
    for _ in range(20000):
        z = [rand_ball(fsub(pf[i], fmul(r, uf[i])), r, rng) for i in range(4)]
        w = [rand_ball(fsub(pf[i], fmul(r, vf[i])), r, rng) for i in range(4)]
        s = rand_ball((0.3, 0.5, 0.0), 0.3, rng)
        t = rand_ball((0.7, 0.5, 0.0), 0.3, rng)
        du = fdist(z[0], s) + fdist(z[3], s) + fdist(s, t) + fdist(z[1], t) + fdist(z[2], t)
        dv = fdist(w[0], s) + fdist(w[1], s) + fdist(s, t) + fdist(w[2], t) + fdist(w[3], t)
        dd = fdist(z[0], s) + fdist(z[1], s) + fdist(s, t) + fdist(z[2], t) + fdist(z[3], t) + r
        worst_u, worst_v, worst_d = min(worst_u, du), min(worst_v, dv), min(worst_d, dd)
        check(fdist(z[0], z[2]) + fdist(z[1], z[3]) > Lf, "Case 3 random")
        q = rand_ball(pf[0], 3 * r * 0.999, rng)
        check(fdist(z[0], z[1]) + fdist(q, z[2]) + fdist(q, z[3]) > Lf, "Case 4b leg random")
        h = rand_ball((0.5, 0.7, 0.0), 0.3, rng)
        check(fdist(z[1], q) + fdist(q, h) + fdist(z[2], h) + fdist(z[3], h) > Lf,
              "Case 4b hub random")
    check(worst_u >= Lf and worst_v >= Lf and worst_d > Lf, "calibration bounds random")
    print("[ok] 20000 random configurations in R^3 respect all calibration bounds")


def two_hub_min(balls, rng, iters=4000):
    """Minimize |z1 s|+|z4 s|+|s t|+|z2 t|+|z3 t| over z_i in balls and hubs (alternating)."""
    z = [c for c, _ in balls]
    s, t = (0.3, 0.5, 0.0), (0.7, 0.5, 0.0)
    eps = 1e-15
    for _ in range(iters):
        for _ in range(3):  # Weiszfeld steps for the hubs
            ws = [1 / (fdist(s, x) + eps) for x in (z[0], z[3], t)]
            s = fmul(1 / sum(ws), fadd(fadd(fmul(ws[0], z[0]), fmul(ws[1], z[3])), fmul(ws[2], t)))
            wt = [1 / (fdist(t, x) + eps) for x in (z[1], z[2], s)]
            t = fmul(1 / sum(wt), fadd(fadd(fmul(wt[0], z[1]), fmul(wt[1], z[2])), fmul(wt[2], s)))
        for i, hub in ((0, s), (3, s), (1, t), (2, t)):
            c, rad = balls[i]
            x = fsub(hub, c)
            n = math.sqrt(fdot(x, x))
            z[i] = hub if n <= rad else fadd(c, fmul(rad / n, x))
    length = fdist(z[0], s) + fdist(z[3], s) + fdist(s, t) + fdist(z[1], t) + fdist(z[2], t)
    return length, z


def minimization_checks(rng):
    r = 0.01
    balls = [(fsub(pf[i], fmul(r, uf[i])), r) for i in range(4)]
    length, z = two_hub_min(balls, rng)
    check(abs(length - Lf) < 1e-6, f"(14)|(23) minimum {length} = 1 + sqrt3")
    check(max(fdist(z[i], pf[i]) for i in range(4)) < 1e-4, "minimum attained at corners")
    print(f"[ok] two-hub minimum through the u-contact balls = {length:.10f}")


def shortening_checks(rng):
    r, delta = 0.01, 0.1
    for _ in range(2000):
        u = uf[0]
        a = rng.uniform(0, 2 * math.pi)
        b = rng.uniform(-1, 1)
        nu = (math.sqrt(1 - b * b) * math.cos(a), math.sqrt(1 - b * b) * math.sin(a), b)
        if fdist(nu, u) < 1e-3:
            continue
        w = fsub(u, nu)
        check(fdot(w, u) > 0 and fdot(w, nu) < 0, "separating direction")
        eps = 0.5 * min(2 * delta * fdot(w, u), -2 * r * fdot(w, nu)) / (fdot(w, w) + 1e-300)
        check(fdist(fmul(delta, u), fmul(eps, w)) < delta, "shortening")
        check(fdist(fmul(eps, w), fmul(-r, nu)) < r, "perturbed endpoint covers")
    print("[ok] single-contact shortening (|K_i| >= 2, hence |M| >= 8)")


def five_terminal_checks():
    q0 = (-0.01, -0.01)
    pts = [q0, (0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]
    L5 = Lf + s2 / 100
    eps = 1e-14

    def d2(a, b):
        return math.hypot(a[0] - b[0], a[1] - b[1])

    def wavg(ws, xs):
        tot = sum(ws)
        return (sum(w * x[0] for w, x in zip(ws, xs)) / tot, sum(w * x[1] for w, x in zip(ws, xs)) / tot)

    lengths = []
    for mid in range(5):
        rest = [i for i in range(5) if i != mid]
        a = rest[0]
        for b in rest[1:]:
            c, e = [i for i in rest if i not in (a, b)]
            A, B, C, D, E = (pts[k] for k in (a, b, mid, c, e))
            x, y, w = wavg([1, 1, 1], [A, B, C]), wavg([1] * 5, [A, B, C, D, E]), wavg([1, 1, 1], [C, D, E])
            for _ in range(3000):
                x = wavg([1 / (d2(x, A) + eps), 1 / (d2(x, B) + eps), 1 / (d2(x, y) + eps)], [A, B, y])
                y = wavg([1 / (d2(y, x) + eps), 1 / (d2(y, C) + eps), 1 / (d2(y, w) + eps)], [x, C, w])
                w = wavg([1 / (d2(w, y) + eps), 1 / (d2(w, D) + eps), 1 / (d2(w, E) + eps)], [y, D, E])
            lengths.append(d2(x, A) + d2(x, B) + d2(x, y) + d2(y, C) + d2(y, w) + d2(w, D) + d2(w, E))
    lengths.sort()
    check(len(lengths) == 15, "15 full topologies")
    check(abs(lengths[0] - L5) < 1e-8 and abs(lengths[1] - L5) < 1e-8, "two optimal trees of length L5")
    check(lengths[2] > L5 + 0.05, "third topology strictly longer")
    check(2 * s2 > L5 and 2 + s3 / 2 - 4 * s2 / 100 > L5 and 2 + s2 - 4 * s2 / 100 > L5,
          "five-terminal case margins")
    d1 = (s2 / 2, s2 / 2)
    for tree_dir in (uf[0], vf[0]):
        wsum = (tree_dir[0] - d1[0], tree_dir[1] - d1[1])
        check(math.hypot(*wsum) < 1, "bent terminal: |w| < 1")
        ang = math.degrees(math.acos(-(tree_dir[0] * d1[0] + tree_dir[1] * d1[1])))
        check(abs(ang - 165) < 1e-9, "angle at p1 is 165 degrees")
    r = 1e-3
    m = {(round(q0[0] - r * d1[0], 12), round(q0[1] - r * d1[1], 12))}
    for tree_dir in (uf[0], vf[0]):
        wsum = (tree_dir[0] - d1[0], tree_dir[1] - d1[1])
        n = math.hypot(*wsum)
        m.add((round(-r * wsum[0] / n, 12), round(-r * wsum[1] / n, 12)))
    for i in (1, 2, 3):
        for dd in (uf[i], vf[i]):
            m.add((round(pf[i][0] - r * dd[0], 12), round(pf[i][1] - r * dd[1], 12)))
    check(len(m) == 9, "|M_fin(A5, r)| = 9")
    print(f"[ok] five-terminal example: L5 = {L5:.10f}, gap to third topology {lengths[2] - L5:.4f}")


def main():
    rng = random.Random(20261201)
    exact_checks()
    energetic_checks()
    margin_checks()
    random_bound_checks(rng)
    minimization_checks(rng)
    shortening_checks(rng)
    five_terminal_checks()
    if FAILURES:
        print(f"{len(FAILURES)} CHECK(S) FAILED")
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
