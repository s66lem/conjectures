r"""Verify the solution of Problem 9.1 of Henke, Hoffman, Stephens, Yuan and Zhuang,
"Restricted Jacobi permutations", Enumerative Combinatorics and Applications 7:1 (2027)
#S2R2 (arXiv:2509.11494): the distribution of the last letter over J_n(123).

With a(n, l) = #{s in J_n(123) : last(s) = l} and F = sum_n j_n(123) x^n:
  (1 - x^2 F^2)(F - 1) = x F,
  a(n, 1) = j_{n-1}(123)                         (n >= 1),
  sum_n a(n, l) x^n = x^2 F^(3-l) (F-1)^(l-1)    (l >= 2),
  a(n, l) = 2/M [u^(M-2)] (1 + (l-2)u^2)(1+u-u^2)^M (1-u^2)^(-(n+1)),  M = n-l+1,
            for 2 <= l <= n-1, and a(n, n) = 0 for n >= 2.
It also checks the lemmas used in the Lean proof: the two-letter decomposition and
N(n, c) = [x^n] q^c, where cap(s) is the least ascent top of s (or n if s is decreasing),
N(n, c) = #{s in J_n(123) : cap(s) = c} and q = 1 - 1/F.

Stdlib only. Checks raise SystemExit, so they also run under `python -O`.
"""
import itertools
from fractions import Fraction
from math import comb

NBRUTE = 9   # direct definition over all of S_n
NLIST = 11   # explicit list of J_n(123) built by the pruned search
NDFS = 13    # counts only


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------------------------------------------------------------- definitions

def is_jacobi(p):
    """|rho(x)| even for every letter x, rho(x) = maximal run right of x of larger letters."""
    n = len(p)
    for i in range(n):
        k = i + 1
        while k < n and p[k] > p[i]:
            k += 1
        if (k - i - 1) % 2:
            return False
    return True


def avoids123(p):
    n = len(p)
    for i in range(n):
        for k in range(i + 1, n):
            if p[k] > p[i]:
                for m in range(k + 1, n):
                    if p[m] > p[k]:
                        return False
    return True


def ascent_tops(p):
    return {p[k] for k in range(len(p)) if any(p[i] < p[k] for i in range(k))}


def cap(p):
    tops = ascent_tops(p)
    return min(tops) if tops else len(p)


# ---------------------------------------------------------------- enumeration

def j123_list(n):
    """All 123-avoiding Jacobi permutations of 0..n-1, built left to right: a letter is a
    new left-to-right minimum (allowed only after an even run of non-minima) or smaller
    than every earlier non-minimum."""
    out = []

    def rec(word, used, mn, t, run):
        if len(word) == n:
            if run % 2 == 0:
                out.append(tuple(word))
            return
        for x in range(n):
            if used >> x & 1:
                continue
            if x < mn:
                if run % 2 == 0:
                    rec(word + [x], used | 1 << x, x, t, 0)
            elif x < t:
                rec(word + [x], used | 1 << x, mn, x, run + 1)

    rec([], 0, n, n, 0)
    return out


def dist_dfs(n):
    c = [0] * (n + 1)

    def rec(pos, used, mn, t, run, last):
        if pos == n:
            if run % 2 == 0:
                c[last] += 1
            return
        for x in range(1, n + 1):
            if used >> x & 1:
                continue
            if x < mn:
                if run % 2 == 0:
                    rec(pos + 1, used | 1 << x, x, t, 0, x)
            elif x < t:
                rec(pos + 1, used | 1 << x, mn, x, run + 1, x)

    rec(0, 0, n + 1, n + 1, 0, 0)
    return c


# ---------------------------------------------------------------- power series

N = NDFS + 1


def mul(a, b):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for k in range(N + 1 - i):
                c[i + k] += x * b[k]
    return c


def inv(a):
    b = [0] * (N + 1)
    b[0] = Fraction(1, a[0])
    for n in range(1, N + 1):
        b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1)) / a[0]
    return b


def pw(a, k):
    r = [1] + [0] * N
    for _ in range(k):
        r = mul(r, a)
    return r


def series_F():
    """Unique solution of F = 1 + x F / (1 - x^2 F^2), by fixed-point iteration."""
    F = [1] + [0] * N
    for _ in range(N + 2):
        xF = [0] + F[:N]
        x2F2 = [0, 0] + mul(F, F)[:N - 1]
        den = [1 - x2F2[0]] + [-v for v in x2F2[1:]]
        F = [(1 if i == 0 else 0) + v for i, v in enumerate(mul(xF, inv(den)))]
    return F


def closed_form(n, l):
    if l == n:
        return 0
    M = n - l + 1
    target = n - l - 1
    tot = 0
    for extra, coef in ((0, 1), (2, l - 2)):
        for jj in range(M + 1):
            for i in range(M - jj + 1):
                rest = target - (i + 2 * jj + extra)
                if rest < 0 or rest % 2:
                    continue
                k = rest // 2
                tot += coef * comb(M, jj) * comb(M - jj, i) * (-1) ** jj * comb(n + k, k)
    return Fraction(2 * tot, M)


# ---------------------------------------------------------------- the Lean decomposition

def shift(v, a):
    return a if a < v else a + 1


def app(w, v):
    return tuple(shift(v, a) for a in w) + (v,)


def check_decomposition(lists):
    """J_{n+1} ending in 0 = {app(t, 0)}; J_{n+2} ending in x >= 1 =
    {app(app(t, y), x) : t in J_n, x <= y <= cap(t)}; caps transform as in the Lean file."""
    for n in range(NLIST - 1):
        got = {app(t, 0) for t in lists[n]}
        want = {s for s in lists[n + 1] if s[-1] == 0}
        require(got == want, f"last-letter-0 decomposition at n={n + 1}")
        for t in lists[n]:
            require(cap(app(t, 0)) == cap(t) + 1, f"cap(app t 0) at n={n + 1}")
    for n in range(NLIST - 1):
        got = set()
        for t in lists[n]:
            for x in range(1, n + 1):
                for y in range(x, cap(t) + 1):
                    s = app(app(t, y), x)
                    require(cap(s) == x, f"cap of two-letter extension at n={n + 2}")
                    got.add(s)
        want = {s for s in lists[n + 2] if s[-1] != 0}
        require(got == want, f"two-letter decomposition at n={n + 2}")
        # extensions outside the admissible range leave J(123)
        for t in lists[n]:
            for x in range(1, n + 2):
                for y in range(x, n + 1):
                    s = app(app(t, y), x)
                    ok = is_jacobi(s) and avoids123(s)
                    require(ok == (y <= cap(t)), f"admissible range at n={n + 2}")


def main():
    # [1] the pruned search agrees with the definition
    for n in range(1, NBRUTE + 1):
        brute = sorted(p for p in itertools.permutations(range(n))
                       if is_jacobi(p) and avoids123(p))
        require(brute == sorted(j123_list(n)), f"search != definition at n={n}")
        c = [0] * (n + 1)
        for p in brute:
            c[p[-1] + 1] += 1
        require(c == dist_dfs(n), f"last-letter counts at n={n}")
    require(is_jacobi((3, 0, 5, 8, 6, 1)) and not is_jacobi((3, 0, 6, 8, 1, 5)),
            "paper examples 416972 / 417926")
    print(f"[1] definition = search for n <= {NBRUTE}")

    # [2] Lean decomposition lemmas
    lists = [j123_list(n) for n in range(NLIST + 1)]
    check_decomposition(lists)
    print(f"[2] one- and two-letter decompositions and cap rules hold for n <= {NLIST}")

    # [3] generating functions
    F = series_F()
    G = F[:]
    G[0] -= 1
    Finv = inv(F)
    q = [(1 if i == 0 else 0) - v for i, v in enumerate(Finv)]
    x2F2 = [0, 0] + mul(F, F)[:N - 1]
    lhs = [g - v for g, v in zip(G, mul(x2F2, G))]
    require(lhs == [0] + F[:N], "(1 - x^2 F^2)(F - 1) = x F")
    eq = [a - b - c for a, b, c in zip(q, [0, 1] + [0] * (N - 1),
                                        [0, 0] + mul(q, mul(F, F))[:N - 1])]
    require(all(v == 0 for v in eq), "q = x + x^2 q F^2")
    for n in range(NLIST + 1):
        require(len(lists[n]) == F[n], f"j_n = [x^n]F at n={n}")
        for c in range(n + 2):
            cnt = sum(1 for s in lists[n] if cap(s) == c)
            require(cnt == pw(q, c)[n], f"N(n,c) = [x^n] q^c at n={n}, c={c}")
    rows = {}
    for n in range(1, NDFS + 1):
        c = dist_dfs(n)
        rows[n] = c
        require(sum(c) == F[n], f"j_n(123) = [x^n]F at n={n}")
        require(c[1] == F[n - 1], f"a(n,1) = j_(n-1) at n={n}")
        for l in range(2, n + 1):
            s = mul(pw(F, 3 - l) if l < 3 else pw(Finv, l - 3), pw(G, l - 1))
            gf = s[n - 2] if n >= 2 else 0
            require(c[l] == gf, f"GF mismatch n={n} l={l}: {c[l]} vs {gf}")
            require(c[l] == closed_form(n, l), f"closed form mismatch n={n} l={l}")
    print(f"[3] F equation, N(n,c) = [x^n]q^c (n <= {NLIST}); GF and closed form for n <= {NDFS}")
    for n in (10, 12):
        print(f"    a({n}, l), l = 1..{n}: {rows[n][1:]}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
