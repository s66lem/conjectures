"""Verify the answer to Cavers-Charette-Colvin-Vander Meulen, ELA 41 (2025) 669-693, Question 6.1.

Claim: if D(A) is an n-cycle with exactly l loops (n >= 2), then q_k(A) = 1 iff n - N(n, l) <= k <= n, where
N(n, 0) = 0 and, for 1 <= l <= n, N(n, l) = min(n // 2, (l + 1) // 2 + [n and l both even]).

Checks (explicit raises, so `python -O` keeps them):
 1. N(n, l) equals the brute-force maximum of same-sign gaps over all admissible root arrangements (n <= 12).
 2. The formula reproduces Theorem 4.12 of the paper (n <= 6).
 3. For n = 7, 8 and every l, j in 0..N(n, l): an explicit real matrix with digraph an n-cycle plus l loops
    is built; its eigenvalues, computed at 40 digits, form exactly n - j clusters (coincident values agree
    within 1e-10, distinct values are separated by more than 1e-6).
 4. The characteristic polynomial of random cycle-pattern matrices (loops at arbitrary vertices) equals
    prod(z - a_ii) - prod a_{i,i+1}.
"""
import mpmath as mp

mp.mp.dps = 40


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def N_formula(n, l):
    if l == 0:
        return 0
    return min(n // 2, (l + 1) // 2 + (1 if n % 2 == 0 and l % 2 == 0 else 0))


def compositions(t):
    if t == 0:
        yield ()
        return
    for a in range(1, t + 1):
        for rest in compositions(t - a):
            yield (a,) + rest


def best_same_sign(mults):
    # Gap i lies between distinct roots i and i+1; adjacent gaps share an interior root and
    # differ in sign of h exactly when that root has odd multiplicity.
    if len(mults) < 2:
        return 0
    s, signs = 1, [1]
    for mu in mults[1:-1]:
        if mu % 2:
            s = -s
        signs.append(s)
    return max(signs.count(1), signs.count(-1))


def N_brute(n, l):
    m, best = n - l, 0
    for c in compositions(l):
        if m == 0:
            best = max(best, best_same_sign(c))
        else:
            for pos in range(len(c) + 1):
                best = max(best, best_same_sign(c[:pos] + (m,) + c[pos:]))
    return best


# ---- 1, 2: combinatorics ----
for n in range(2, 13):
    for l in range(n + 1):
        check(N_brute(n, l) == N_formula(n, l), f"brute N({n},{l})")

paper = {  # Theorem 4.12: l -> allow sequence
    2: {0: "01", 1: "11", 2: "11"},
    3: {0: "001", 1: "011", 2: "011", 3: "011"},
    4: {0: "0001", 1: "0011", 2: "0111", 3: "0111", 4: "0111"},
    5: {0: "00001", 1: "00011", 2: "00011", 3: "00111", 4: "00111", 5: "00111"},
    6: {0: "000001", 1: "000011", 2: "000111", 3: "000111", 4: "001111", 5: "001111", 6: "001111"},
}


def qseq(n, l):
    lo = n - N_formula(n, l)
    return "".join("1" if lo <= k <= n else "0" for k in range(1, n + 1))


for n, rows in paper.items():
    for l, s in rows.items():
        check(qseq(n, l) == s, f"paper table n={n} l={l}")


# ---- 3: explicit realizations ----
def arrangement(n, l):
    """Root multiplicities left to right (index of the root at 0, or None if l = n); all interior
    multiplicities are even, so every gap has the same sign and there are N(n, l) gaps."""
    m = n - l
    if l == n:
        mults = [1] + [2] * ((n - 1) // 2) if n % 2 else [1] + [2] * ((n - 2) // 2) + [1]
        return mults, None
    if l % 2:
        return [m] + [2] * ((l - 1) // 2) + [1], 0
    if n % 2:
        return [m] + [2] * (l // 2), 0
    return [1, m] + [2] * ((l - 2) // 2) + [1], 1


def crit_points(xs, mus):
    out = []
    for i in range(len(xs) - 1):
        a, b = xs[i], xs[i + 1]
        S = lambda z: mp.fsum(mu / (z - x) for x, mu in zip(xs, mus))
        lo, hi = a, b  # S decreases from +inf to -inf on (a, b)
        for _ in range(40):
            mid = (lo + hi) / 2
            if S(mid) > 0:
                lo = mid
            else:
                hi = mid
        z = (lo + hi) / 2
        for _ in range(12):  # S' < 0 on the gap; Newton converges quadratically from the bracket
            z -= S(z) / -mp.fsum(mu / (z - x) ** 2 for x, mu in zip(xs, mus))
        check(a < z < b, "critical point left its gap")
        out.append(z)
    return out


def hval(z, xs, mus):
    return mp.fprod((z - x) ** mu for x, mu in zip(xs, mus))


def positions(loggaps):
    xs = [mp.mpf(0)]
    for g in loggaps:
        xs.append(xs[-1] + mp.e ** g)
    return xs


def logcrit(loggaps, mus):
    xs = positions(loggaps)
    return [mp.log(abs(hval(u, xs, mus))) for u in crit_points(xs, mus)]


def solve(mus, targets):
    """Find gaps so that |critical values| = |targets| (signs are forced by the multiplicities)."""
    G = len(mus) - 1
    y = [mp.mpf(0)] * G
    start = logcrit(y, mus)
    goal = [mp.log(abs(t)) for t in targets]
    steps = 5
    for s in range(1, steps + 1):
        tgt = [a + (b - a) * mp.mpf(s) / steps for a, b in zip(start, goal)]
        for _ in range(60):
            F = [a - b for a, b in zip(logcrit(y, mus), tgt)]
            if max(abs(f) for f in F) < mp.mpf(10) ** -30:
                break
            h = mp.mpf(10) ** -15
            J = mp.matrix(G, G)
            for k in range(G):
                yk = list(y)
                yk[k] += h
                Fk = [a - b for a, b in zip(logcrit(yk, mus), tgt)]
                for i in range(G):
                    J[i, k] = (Fk[i] - F[i]) / h
            d = mp.lu_solve(J, mp.matrix(F))
            y = [y[i] - d[i] for i in range(G)]
        else:
            raise SystemExit("FAIL: Newton did not converge")
    return positions(y)


def count_distinct(vals, tol):
    reps = []
    for v in vals:
        if all(abs(v - r) > tol for r in reps):
            reps.append(v)
    return len(reps)


for n in (7, 8):
    for l in range(n + 1):
        Nn = N_formula(n, l)
        for j in range(Nn + 1):
            if l == 0:
                d, w = [], mp.mpf(1)
            else:
                mus, zi = arrangement(n, l)
                check(sum(mus) == n and len(mus) - 1 == Nn, f"arrangement {n},{l}")
                sign = (-1) ** mus[-1]  # sign of h on the rightmost gap; all gaps share it
                w = mp.mpf(sign)
                targets = [w if i < j else w * (2 + i) for i in range(Nn)]
                xs = solve(mus, targets)
                shift = xs[zi] if zi is not None else xs[0] - mp.mpf(1) / 3  # put the m-fold root at 0
                xs = [x - shift for x in xs]
                d = [x for x, mu, k in zip(xs, mus, range(len(mus))) if k != zi for _ in range(mu)]
            check(len(d) == l and all(abs(x) > mp.mpf(10) ** -10 for x in d), "loops nonzero")
            A = mp.zeros(n, n)
            for i in range(n - 1):
                A[i, i + 1] = 1
            A[n - 1, 0] = w  # cycle weight; char poly = z^(n-l) prod(z - d_i) - w
            for i, x in enumerate(d):
                A[i, i] = x
            ev = mp.eig(A, left=False, right=False)
            k = count_distinct(ev, mp.mpf(10) ** -10)
            minsep = min(abs(a - b) for a in ev for b in ev if abs(a - b) > mp.mpf(10) ** -10) if k > 1 else 1
            check(k == n - j, f"n={n} l={l} j={j}: got {k} distinct eigenvalues")
            check(minsep > mp.mpf(10) ** -6, f"n={n} l={l} j={j}: separation {minsep}")
    print(f"n={n}: qseq for l=0..{n}:", [qseq(n, l) for l in range(n + 1)])

# ---- 4: characteristic polynomial ----
import random

rng = random.Random(9507)
for n in range(2, 8):
    for _ in range(5):
        S = [i for i in range(n) if rng.random() < 0.5]
        A = mp.zeros(n, n)
        for i in range(n):
            A[i, (i + 1) % n] = mp.mpf(rng.choice([-3, -2, -1, 1, 2, 3]))
            if i in S:
                A[i, i] = mp.mpf(rng.choice([-2, -1, 1, 2, 5]))
        w = mp.fprod(A[i, (i + 1) % n] for i in range(n))
        for z in (mp.mpf("0.37"), mp.mpf(-2), mp.mpc(1, 1)):
            lhs = mp.det(z * mp.eye(n) - A)
            rhs = mp.fprod(z - A[i, i] for i in range(n)) - w
            check(abs(lhs - rhs) < mp.mpf(10) ** -30, f"charpoly n={n}")

print("ALL CHECKS PASSED")
