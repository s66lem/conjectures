"""Standalone verifier for Godin-Grisot-Togni (EJGTA 13(1), 2025, 57-74).

Run: python -O -W error results/godin-grisot-togni-sep/verify.py

Checks:
  1-3. Explicit K4 construction, lower-bound inequalities, and closed form
       for all 45,150 pairs (a, b) with 1 <= b <= 300 and 2b <= a < 3b.
  4. Independent brute-force sep(K4, a, b) over all proper-intersection vectors
     for b <= 3, a < 3b.
  5. Exact |L(3, a)| (Prop. 2.1) and |L(4, a)| for a = 0..8 with nonzero 6th
     finite differences, plus cube lower bound.
"""
import itertools
import sys

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)


def cdiv(x, y):
    return -((-x) // y)


SUBS4 = [S for r in range(1, 5) for S in itertools.combinations(range(4), r)]
PAIRS4 = list(itertools.combinations(range(4), 2))


def construction(a, b):
    r = a - 2 * b
    C = cdiv(8 * a - 12 * b + 3, 6)
    E = 3 * C - 2 * b - 4 * r - 1
    x = {S: 0 for S in SUBS4}
    t = {0: r + 1, 1: r + 1, 2: r, 3: r}
    for l in range(4):
        x[tuple(i for i in range(4) if i != l)] = t[l]
    slack = {
        1: [(0, 1)],
        2: [(0, 1), (0, 2), (1, 3)],
        3: [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)],
    }[E]
    for (i, j) in PAIRS4:
        k, l = [v for v in range(4) if v not in (i, j)]
        T = t[k] + t[l]
        x[(i, j)] = C - T - (1 if (i, j) in slack else 0)
    return x, C


def stats(x, n=4):
    deg = [sum(v for S, v in x.items() if i in S) for i in range(n)]
    pair = {
        p: sum(v for S, v in x.items() if p[0] in S and p[1] in S)
        for p in itertools.combinations(range(n), 2)
    }
    return deg, pair, sum(x.values())


cnt = 0
for b in range(1, 301):
    for a in range(2 * b, 3 * b):
        x, C = construction(a, b)
        deg, pair, U = stats(x)
        check(min(x.values()) >= 0, f"neg entry a={a} b={b}")
        check(deg == [a] * 4, f"degree a={a} b={b}")
        check(max(pair.values()) <= C, f"pair a={a} b={b}")
        check(U == 4 * b - 1, f"union a={a} b={b}")
        c = C - 1
        check(6 * c < 8 * a - 3 * (4 * b - 1), f"k4 a={a} b={b}")
        check(3 * c < 6 * a - 3 * (3 * b - 1), f"k3 a={a} b={b}")
        check(c < 2 * a - (2 * b - 1), f"k2 a={a} b={b}")
        check(C - 1 == cdiv(4 * a - 6 * b - 1, 3), f"formula a={a} b={b}")
        check(0 <= C - 1 <= a, f"range a={a} b={b}")
        cnt += 1
print(f"[1-3] construction + lower bound + closed form: {cnt} (a,b) pairs, b<=300")

for d in range(0, 60):
    for m in range(0, 60):
        check(d * (d - 1) // 2 >= m * d - m * (m + 1) // 2, f"ineq d={d} m={m}")


def vectors(n, a):
    subs = [S for r in range(2, n + 1) for S in itertools.combinations(range(n), r)]
    cap = [a] * n

    def rec(i, cur):
        if i == len(subs):
            x = dict(cur)
            for v in range(n):
                x[(v,)] = cap[v]
            yield x
            return
        S = subs[i]
        mx = min(cap[v] for v in S)
        for k in range(mx + 1):
            for v in S:
                cap[v] -= k
            cur[S] = k
            yield from rec(i + 1, cur)
            for v in S:
                cap[v] += k
        del cur[S]

    yield from rec(0, {})


def sep_brute(n, a, b):
    best = a + 1
    Ts = [T for r in range(2, n + 1) for T in itertools.combinations(range(n), r)]
    for x in vectors(n, a):
        _, pair, _ = stats(x, n)
        mp = max(pair.values())
        if mp >= best:
            continue
        for T in Ts:
            if sum(v for S, v in x.items() if set(S) & set(T)) < b * len(T):
                best = mp
                break
    return min(best - 1, a)


def known_or_conj(n, a, b):
    if a < 2 * b:
        return (2 * (a - b)) // (n - 1)
    if a >= n * b:
        return a
    if a >= (n - 1) * b:
        return 2 * a - n * b
    return cdiv(4 * a - 6 * b - 1, 3)


bc = 0
for b in (1, 2, 3):
    for a in range(b, 3 * b):
        s = sep_brute(4, a, b)
        check(s == known_or_conj(4, a, b), f"brute K4 a={a} b={b}: {s}")
        bc += 1
print(f"[4] brute-force sep(K4,a,b) matches for {bc} cases (b<=3, a<3b)")


def Lcount(n, a):
    subs = [S for r in range(1, n + 1) for S in itertools.combinations(range(n), r)]
    dp = {tuple([0] * n): 1}
    for S in subs:
        nd = {}
        for st, c in dp.items():
            st = list(st)
            while True:
                t = tuple(st)
                nd[t] = nd.get(t, 0) + c
                if any(st[i] + 1 > a for i in S):
                    break
                for i in S:
                    st[i] += 1
        dp = nd
    return dp.get(tuple([a] * n), 0)


for a in range(0, 16):
    check(
        Lcount(3, a) == (a**4 + 8 * a**3 + 24 * a**2 + 32 * a + 16 - (a % 2)) // 16,
        f"Prop 2.1 a={a}",
    )
L4 = [Lcount(4, a) for a in range(0, 9)]
print("[5] |L(4,a)|, a=0..8:", L4)
check(L4[:2] == [1, 15], "Bell(4)")
diff = L4[:]
for _ in range(6):
    diff = [diff[i + 1] - diff[i] for i in range(len(diff) - 1)]
check(all(v != 0 for v in diff), "6th differences vanish")
print("    6th finite differences (zero for any poly of degree <= 5):", diff)
for a in (7, 8):
    check(L4[a] >= (a // 7 + 1) ** 11, f"lower bound a={a}")

if FAIL:
    print("FAILED:", len(FAIL))
    for m in FAIL[:20]:
        print("  ", m)
    sys.exit(1)
print("ALL CHECKS PASSED")
