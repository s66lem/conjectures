r"""Check the proof of Joseph-Propp-Roby Conjecture 2.11 (whirling m-surjections).

Run: python -O -W error verify.py   (stdlib only; checks use require(), not assert)

1. The word lemma (psi_one_step): all five cases, k = 2 included, and 0 <= Psi <= m,
   on every {a,b}-word with at least m of each letter.
2. Every orbit of the whirling map w_sigma on Sur_m(n,k) in a range of small cases,
   with w_i implemented literally (Definition 2.3: add 1 mod k until in Sur_m(n,k)).
   For each orbit: Lemma 1, rule (R), the one-step potential identity, the stoplight
   and occurrence balances, homomesy k * sum eta_j = n * |orbit|, and
   k / gcd(n, k) dividing the orbit length.
"""
import itertools
import math
import sys


def require(cond, msg):
    if not cond:
        sys.exit("FAIL: " + msg)


def mu(u):
    """min over cuts of (#a left of the cut + #b right of the cut), u a word over {a,b}."""
    return min(u[:c].count("a") + u[c:].count("b") for c in range(len(u) + 1))


def psi(u, m):
    return max(0, m - mu(u))


def check_words(m, maxlen):
    cnt = 0
    for length in range(2 * m, maxlen + 1):
        for w in itertools.product("ab", repeat=length):
            u = "".join(w)
            ca, cb = u.count("a"), u.count("b")
            if ca < m or cb < m:
                continue
            p = psi(u, m)
            require(0 <= p <= m, "range " + u)
            require(psi(u + "a", m) == p, "append a " + u)
            x, rest = u[0], u[1:]
            if x == "a":
                if ca == m:
                    require(psi(rest + "a", m) == p + 1, "i-stop " + u)
                else:
                    require(psi(rest + "b", m) == p, "i moves " + u)
            else:
                if cb == m:
                    require(psi(rest + "b", m) == p - 1, "(i+1)-stop " + u)
                else:
                    require(psi(rest, m) == p, "i+1 moves, k>=3 " + u)
                    require(psi(rest + "a", m) == p, "i+1 moves, k=2 " + u)
            cnt += 1
    return cnt


def is_sur(g, m, k):
    return all(g.count(v) >= m for v in range(k))


def whirl_at(g, p, m, k):
    """Definition 2.3, literally."""
    g = list(g)
    for _ in range(k):
        g[p] = (g[p] + 1) % k
        if is_sur(g, m, k):
            return g
    sys.exit("FAIL: whirl did not return to Sur")


def orbits(m, n, k, order):
    fam = [f for f in itertools.product(range(k), repeat=n) if is_sur(f, m, k)]
    seen, out = set(), []
    for f in fam:
        if f in seen:
            continue
        orb, g = [], list(f)
        while not orb or tuple(g) != orb[0]:
            orb.append(tuple(g))
            seen.add(tuple(g))
            for p in order:
                h = whirl_at(g, p, m, k)
                # Lemma 1: unchanged iff the value g[p] is taken exactly m times
                if g.count(g[p]) == m:
                    require(h == g, "Lemma 1 (stuck)")
                else:
                    e = list(g)
                    e[p] = (g[p] + 1) % k
                    require(h == e, "Lemma 1 (move)")
                g = h
        out.append(orb)
    require(len(seen) == len(fam), "w is a bijection")
    return out


def check_orbit(orb, m, n, k, order):
    a = [row[p] for row in orb for p in order]
    T = len(a)
    for j in range(k):
        s = sum(row.count(j) for row in orb)
        require(k * s == n * len(orb), "homomesy %r" % ((m, n, k, order, orb[0]),))
    require(len(orb) % (k // math.gcd(n, k)) == 0, "orbit divisibility")
    if k == 1:
        return
    stops = [sum(1 for t in range(T) if a[t] == v == a[(t + n) % T]) for v in range(k)]
    require(len(set(stops)) == 1, "stoplight balance")
    for t in range(T):
        W = [a[(t + s) % T] for s in range(n)]
        require(is_sur(W, m, k), "window is the current function")
        nxt = a[(t + n) % T]
        require((nxt == a[t]) == (W.count(a[t]) == m), "rule (R) stop")
        require(nxt in (a[t], (a[t] + 1) % k), "rule (R) step")
    for i in range(k):
        j = (i + 1) % k

        def word(t):
            return "".join("a" if a[(t + s) % T] == i else "b"
                           for s in range(n) if a[(t + s) % T] in (i, j))
        for t in range(T):
            stop_i = a[t] == i == a[(t + n) % T]
            stop_j = a[t] == j == a[(t + n) % T]
            d = psi(word(t + 1), m) - psi(word(t), m)
            require(d == stop_i - stop_j, "potential %r" % ((m, n, k, i, t),))


def main():
    words = sum(check_words(m, 2 * m + 7) for m in range(1, 4))
    print("word lemma: %d words" % words)
    cases = 0
    for m in range(1, 4):
        for k in range(1, 5):
            for n in range(m * k, m * k + 4):
                if k ** n > 2 * 10 ** 4:
                    continue
                if k ** n <= 300 and n <= 5:
                    orders = list(itertools.permutations(range(n)))
                else:
                    orders = [tuple(range(n)),
                              tuple(range(1, n, 2)) + tuple(reversed(range(0, n, 2)))]
                norb = 0
                for order in orders:
                    for orb in orbits(m, n, k, order):
                        check_orbit(orb, m, n, k, order)
                        norb += 1
                    cases += 1
                print("ok m=%d n=%d k=%d orders=%d orbits=%d" % (m, n, k, len(orders), norb),
                      flush=True)
    print("ALL CHECKS PASSED (%d (m,n,k,order) cases)" % cases)


if __name__ == "__main__":
    main()
