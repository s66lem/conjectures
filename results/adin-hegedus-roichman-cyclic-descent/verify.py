r"""Verification for Adin-Hegedus-Roichman, Algebr. Comb. 6(6) (2023), Conjecture 7.12.

Claim: for n >= 2, the image of Cellini's cyclic descent map on a conjugacy class of S_n is
closed under cyclic rotation iff (n, type) is (3, (2,1)) or (4, (3,1)).

Positions are 0-indexed: i is a cyclic descent of p when p[(i+1) % n] < p[i].
Stdlib only, single process; run with `python -O -W error verify.py`.
"""
import itertools
from collections import defaultdict


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def cdes(p):
    n = len(p)
    return frozenset(i for i in range(n) if p[(i + 1) % n] < p[i])


def ctype(p):
    """Cycle type as a sorted tuple (descending), fixed points included."""
    n, seen, t = len(p), [False] * len(p), []
    for i in range(n):
        if not seen[i]:
            length, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                length += 1
            t.append(length)
    return tuple(sorted(t, reverse=True))


def nontrivial(t):
    return sum(1 for c in t if c > 1)


def rot(D, n, j=1):
    return frozenset((d + j) % n for d in D)


def partitions(n, maxp=None):
    maxp = n if maxp is None else maxp
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def grass(p, b):
    """p is increasing on positions [0, b) and on [b, n)."""
    n = len(p)
    return all(p[i] < p[i + 1] for i in range(n - 1) if i + 1 != b)


# [1] The conjecture by brute force.
NMAX_BRUTE = 8
for n in range(2, NMAX_BRUTE + 1):
    img = defaultdict(set)
    for p in itertools.permutations(range(n)):
        img[ctype(p)].add(cdes(p))
    closed = sorted(t for t, S in img.items() if all(rot(D, n) in S for D in S))
    expect = {3: [(2, 1)], 4: [(3, 1)]}.get(n, [])
    require(closed == expect, f"n={n}: closed classes {closed}")
print(f"[1] Conjecture 7.12 holds by brute force for 2<=n<={NMAX_BRUTE}")


# [2] The insertion construction used in the Lean proof (`ext`, `ins`, `growth`, `build`, `pad`).
def ext(x, s):
    """Insert a fixed point at position x; old points relabelled by succAbove x."""
    up = lambda v: v if v < x else v + 1
    out = [None] * (len(s) + 1)
    out[x] = x
    for q, v in enumerate(s):
        out[up(q)] = up(v)
    return out


def ins(x, p, s):
    """Insert x into the cycle of s through p, right after p."""
    up = lambda v: v if v < x else v + 1
    out = ext(x, s)
    out[up(p)], out[x] = x, up(s[p])
    return out


def build(parts_asc, n):
    s, ell = [], 0
    for k in reversed(parts_asc):  # longest cycle first
        s = ext(0, s)              # new fixed point at position 0
        for _ in range(k - 1):     # grow it: insert x = s[0] + (ell + 1) after position 0
            s = ins(s[0] + ell + 1, 0, s)
        ell += 1
    while len(s) < n:
        s = ext(len(s), s)         # append fixed points
    return s


NMAX_C = 16
cc = 0
for n in range(2, NMAX_C + 1):
    for lam in partitions(n):
        mu = sorted(c for c in lam if c > 1)
        p = build(mu, n)
        require(sorted(p) == list(range(n)), f"not a permutation {lam}")
        require(ctype(p) == lam, f"wrong type {lam}: {ctype(p)}")
        require(grass(p, len(mu)), f"not two-block {lam}")
        cc += 1
print(f"[2] insertion construction: correct type and two-block shape for all {cc} classes, "
      f"n<={NMAX_C}")


# [3] card_cycleType_le: cdes subset of {d-1, n-2}, 1 <= d <= n-2  =>  <= d nontrivial cycles.
NMAX_H = 9
cnt = 0
for n in range(3, NMAX_H + 1):
    for p in itertools.permutations(range(n)):
        D = cdes(p)
        for d in range(1, n - 1):
            if D <= {d - 1, n - 2}:
                cnt += 1
                require(nontrivial(ctype(p)) <= d, f"Lemma H fails n={n} d={d} p={p}")
print(f"[3] Lemma H verified on {cnt} (permutation, d) pairs, n<={NMAX_H}")

# [4] Fibre lemmas and the witness.
NMAX_F = 8
for n in range(3, NMAX_F + 1):
    perms = list(itertools.permutations(range(n)))
    for p in perms:
        D = cdes(p)
        if 0 in D and all(i <= 1 for i in D):
            require(all(p[i] != i for i in range(n) if i != 1), f"card_support_ge n={n} p={p}")
    one = [p for p in perms if cdes(p) <= {n - 1}]
    require(one == [tuple(range(n))], f"eq_one_of_cdes n={n}")
    if n >= 4:
        fib = [p for p in perms if cdes(p) == frozenset({0, n - 2, n - 1})]
        require(all(nontrivial(ctype(p)) != 1 for p in fib), f"not_isCycle_of_cdes n={n}")
print(f"[4] fibre lemmas (identity, {{0,1}}, {{0,n-2,n-1}}) verified for n<={NMAX_F}")

for n in range(5, 14):
    w = tuple([n - 2, 2, 0, 1] + list(range(3, n - 2)) + [n - 1])
    require(sorted(w) == list(range(n)), f"witness not a permutation n={n}")
    require(ctype(w) == (n - 1, 1), f"witness type n={n}")
    require(cdes(w) == frozenset({0, 1, n - 1}), f"witness cdes n={n}")
print("[5] witness [n-2,2,0,1,3,...,n-3,n-1]: type (n-1,1), cdes {0,1,n-1} for 5<=n<=13")
print("ALL CHECKS PASSED")
