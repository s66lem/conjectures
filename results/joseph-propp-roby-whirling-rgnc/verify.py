r"""Verifier for Joseph-Propp-Roby Conjecture 3.19 (whirling noncrossing RG-words).

Paper conventions: positions 1..n, labels 1..K, f(1) = 1. Families:
  RGnc(n)   noncrossing RG-words, codomain [n], whirl adds 1 mod n;
  RGnc(n,k) noncrossing RG-words with exactly k blocks, whirl adds 1 mod k.
Whirl w_i (Def. 2.3) is implemented literally: add 1 mod K until back in F.

Checks:
  1. family sizes (Catalan, Narayana);
  2. Key Lemma, exhaustive for n <= 8, every family, every position i >= 2:
       [g(i) = g(i+1)] + [i alone in g] = [f(i-1) = f(i)] + [i alone in f],
     with position n+1 read as position 1, and
       #blocks(g) - #blocks(f) = [i alone in g] - [i alone in f];
  3. the round potential Phi is invariant along every round (n <= 6, all orders);
  4. Conjecture 3.19 on every orbit for every order sigma (n <= 6) and for
     random orders (n = 7, 8);
  5. each w_sigma is a bijection of F.
Uses require() instead of assert so that python -O keeps every check.
"""
import itertools
import random


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def noncrossing(f):
    # Prop. 3.15: no subsequence a b a b with a != b.
    for a in set(f):
        for b in set(f):
            if a == b:
                continue
            st = 0
            for v in f:
                if v == (a if st % 2 == 0 else b):
                    st += 1
                    if st == 4:
                        return False
    return True


def rg_words(n):
    out = []

    def rec(w, m):
        if len(w) == n:
            out.append(tuple(w))
            return
        for c in range(1, m + 2):
            rec(w + [c], max(m, c))

    rec([1], 1)
    return out


def family(n, k):
    return frozenset(f for f in rg_words(n) if noncrossing(f) and (k is None or max(f) == k))


def families(n):
    yield None, family(n, None), n
    for k in range(1, n + 1):
        yield k, family(n, k), k


def whirl_at(F, K, f, i):
    # Def. 2.3 at 0-based position i: add 1 mod K (residues 1..K) until back in F.
    g = list(f)
    for _ in range(K):
        g[i] = g[i] % K + 1
        t = tuple(g)
        if t in F:
            return t
    raise SystemExit("FAIL: whirl did not return to F")


def alone(f, i):
    return f.count(f[i]) == 1


def side(f, i, j):
    return int(f[i] == f[j]) + int(alone(f, i))


def check_lemma(nmax):
    for n in range(2, nmax + 1):
        for k, F, K in families(n):
            for f in F:
                for i in range(1, n):
                    g = whirl_at(F, K, f, i)
                    require(all(g[j] == f[j] for j in range(n) if j != i), "whirl moved another position")
                    require(side(g, i, (i + 1) % n) == side(f, i, i - 1),
                            "Key Lemma fails n=%d k=%s f=%s i=%d" % (n, k, f, i + 1))
                    require(len(set(g)) - len(set(f)) == int(alone(g, i)) - int(alone(f, i)),
                            "block-count identity fails")


def phi(n, order, s, h):
    # Potential of the Lean file: blocks + sum_j alpha_j(s) * [h j = h (j+1)], 0-based positions.
    tau = {p: order.index(p) for p in range(1, n)}

    def d(p):
        if p == 0:
            return 1
        return 1 if p < n and tau[p] < s else 0

    def c(j):
        return 1 if 1 <= j and j + 1 < n and tau[j + 1] < tau[j] else 0

    total = len(set(h))
    for j in range(n):
        alpha = d(j) - d(j + 1) + c(j)
        require(alpha in (0, 1), "token weight out of range")
        total += alpha * int(h[j] == h[(j + 1) % n])
    return total


def check_potential(nmax):
    for n in range(2, nmax + 1):
        for k, F, K in families(n):
            for order in itertools.permutations(range(1, n)):
                for f in F:
                    h, base = f, phi(n, order, 0, f)
                    for s, i in enumerate(order):
                        h = whirl_at(F, K, h, i)
                        require(phi(n, order, s + 1, h) == base, "Phi not invariant")
                    shift = int(h[1] == h[0]) - int(h[n - 1] == h[0])
                    require(phi(n, order, 0, h) == base + shift, "Phi boundary identity fails")


def check_orbits(n, F, K, sigma):
    image = set()
    seen = set()
    for f0 in F:
        image.add(apply(F, K, f0, sigma))
        if f0 in seen:
            continue
        f, tot = f0, 0
        while True:
            seen.add(f)
            tot += int(f[1] == 1) - int(f[n - 1] == 1)
            f = apply(F, K, f, sigma)
            if f == f0:
                break
            require(f not in seen, "w_sigma not a permutation")
        require(tot == 0, "homomesy fails n=%d sigma=%s orbit of %s" % (n, sigma, f0))
    require(image == set(F), "w_sigma not onto F")


def apply(F, K, f, sigma):
    for i in sigma:
        f = whirl_at(F, K, f, i)
    return f


def main():
    require([len(family(n, None)) for n in range(1, 9)] == [1, 2, 5, 14, 42, 132, 429, 1430], "Catalan")
    require([len(family(6, k)) for k in range(1, 7)] == [1, 15, 50, 50, 15, 1], "Narayana")
    check_lemma(8)
    print("Key Lemma and block identity: OK for n <= 8 (RGnc(n) and all RGnc(n,k))")
    check_potential(6)
    print("Round potential invariant and boundary identity: OK for n <= 6, every order")
    count = 0
    for n in range(2, 7):
        for k, F, K in families(n):
            for sigma in itertools.permutations(range(1, n)):
                check_orbits(n, F, K, sigma)
                count += 1
    print("Conjecture 3.19: OK for every order, n <= 6 (%d (family, order) pairs)" % count)
    rng = random.Random(154)
    for n in (7, 8):
        for k, F, K in families(n):
            for _ in range(6):
                sigma = list(range(1, n))
                rng.shuffle(sigma)
                check_orbits(n, F, K, sigma)
    print("Conjecture 3.19: OK for 6 random orders per family, n = 7, 8")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
