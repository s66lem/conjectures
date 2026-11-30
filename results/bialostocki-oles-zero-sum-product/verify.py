r"""Verifier for the square-free c = -1 case of Bialostocki-Oles (INTEGERS 26 #A25): F_{-1} over Z_n.

Checks, with the Python standard library only:
  A. omega(n) >= 3: the period-3 CRT word has no block (length >= 2) with sum == product.
  B. omega(n) == 2: the period-2 word (1, b) never has two consecutive equal-length bad blocks.
  C. omega(n) == 2: the constructive pigeonhole proof finds a bad block in every tested word
     of the proof's length bound; n = 6 is also checked exhaustively with the suffix automaton.
Run: python -O -W error verify.py  (about 15 s)
"""
import random
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def primes_upto(m):
    return [p for p in range(2, m + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def crt(residues):
    """residues: list of (r, p) with distinct primes p; returns x mod prod p."""
    x, mod = 0, 1
    for r, p in residues:
        while x % p != r % p:
            x += mod
        mod *= p
    return x, mod


def bad(block, n):
    s, q = 0, 1
    for a in block:
        s, q = (s + a) % n, (q * a) % n
    return len(block) >= 2 and s == q


def periodic_avoids(w, n):
    """Exact: True iff w^infinity has no block of length >= 2 with sum == product mod n.
    For each start phase the state (phase, sum, product) is deterministic, so a repeat
    means every later state has already been examined."""
    P = len(w)
    for i in range(P):
        s = p = w[i] % n
        j, seen = i, set()
        while True:
            j = (j + 1) % P
            s, p = (s + w[j]) % n, (p * w[j]) % n
            if s == p:
                return False
            if (j, s, p) in seen:
                break
            seen.add((j, s, p))
    return True


# ---------- A. omega >= 3 ----------
def word3(A, B, C, extra=()):
    """A, B, C distinct primes, C odd. Word mod A: (1,0,-1); mod B: (1,-1,0); mod C: (1,1,-2);
    residue 1 modulo every prime in extra."""
    cols = [[(1, A), (1, B), (1, C)], [(0, A), (-1, B), (1, C)], [(-1, A), (0, B), (-2, C)]]
    out = []
    for col in cols:
        x, n = crt(col + [(1, r) for r in extra])
        out.append(x)
    return out, n


PR = primes_upto(23)
cnt = 0
for A in PR:
    for B in PR:
        for C in PR:
            if len({A, B, C}) < 3 or C == 2:
                continue
            w, n = word3(A, B, C)
            require(periodic_avoids(w, n), f"A: word {w} mod {n} has a bad block")
            cnt += 1
for (A, B, C, extra) in [(2, 3, 5, (7,)), (3, 5, 7, (2,)), (2, 7, 3, (5, 11)), (5, 11, 13, (2, 3))]:
    w, n = word3(A, B, C, extra)
    require(periodic_avoids(w, n), f"A: word {w} mod {n} (4+ primes) has a bad block")
    cnt += 1
for (A, B, C) in [(4, 3, 5), (2, 9, 5), (4, 9, 5), (8, 3, 25), (3, 4, 7)]:
    cols = [[(1, A), (1, B), (1, C)], [(0, A), (-1, B), (1, C)], [(-1, A), (0, B), (-2, C)]]
    w = []
    for col in cols:
        x, n = 0, A * B * C
        while any((x - r) % m for r, m in col):
            x += 1
        w.append(x)
    require(periodic_avoids(w, n), f"A: word {w} mod {n} (coprime A,B,C) has a bad block")
    cnt += 1
print(f"A ok: {cnt} moduli (prime and pairwise-coprime composite A, B, C) avoided by the period-3 word")


# ---------- B. omega == 2, not 2-vanishing ----------
def two_consecutive_bad(w, n, L):
    P = len(w)
    seq = w * (2 * L // P + 4)
    pref = []
    for i in range(P):
        row, s, q = [False] * (L + 1), 0, 1
        for l in range(1, L + 1):
            a = seq[i + l - 1]
            s, q = (s + a) % n, (q * a) % n
            row[l] = l >= 2 and s == q
        pref.append(row)
    for l in range(2, L + 1):
        for i in range(P):
            if pref[i][l] and pref[(i + l) % P][l]:
                return (i, l)
    return None


cnt = 0
for p in primes_upto(19):
    for q in primes_upto(19):
        if p == q:
            continue
        b, n = crt([(-1, p), (0, q)])
        w = [1, b]
        # sums are periodic in l with period 2n; products b^c are eventually periodic with
        # preperiod <= 1 (n square-free) and period dividing lambda(n) < n, so 4n^2 covers them
        hit = two_consecutive_bad(w, n, 4 * n * n)
        require(hit is None, f"B: (1,{b}) mod {n} has two consecutive bad blocks at {hit}")
        # it does have single bad blocks (consistent with 1-vanishing)
        require(not periodic_avoids(w, n), f"B: (1,{b}) mod {n} unexpectedly avoids all")
        cnt += 1
print(f"B ok: {cnt} ordered prime pairs (p,q): (1,b) has no two consecutive bad blocks")


# ---------- C. omega == 2, 1-vanishing (constructive proof) ----------
def phi(n):
    return sum(1 for k in range(1, n + 1) if __import__("math").gcd(k, n) == 1)


def find_bad(word, p, q):
    """Follow the proof; return (start, end) 0-based half-open block that is bad."""
    n = p * q
    N = len(word)
    S = [0] * (N + 1)
    U = {p: [1] * (N + 1), q: [1] * (N + 1)}   # products of r-units mod r
    for k, a in enumerate(word, 1):
        S[k] = (S[k - 1] + a) % n
        for r in (p, q):
            U[r][k] = U[r][k - 1] * (a if a % r else 1) % r
    for r, o in ((p, q), (q, p)):
        z = [k for k in range(1, N + 1) if word[k - 1] % r == 0]   # 1-based r-zero positions
        idx = [z[t] - 1 for t in range(1, len(z), 2)]          # before every 2nd r-zero
        seen = {}
        for k in idx:
            key = (S[k], U[o][k])
            if key in seen:
                i = seen[key]
                if any(word[t] % o == 0 for t in range(i, k)):
                    return (i, k)          # product 0 mod n, sum 0 mod n
                return (i, k + 1)          # append the r-zero at position k+1
            seen[key] = k
    # zero-free segment: pigeonhole on (prefix sum, unit product)
    s = 0
    while s < N:
        if word[s] % p == 0 or word[s] % q == 0:
            s += 1
            continue
        e = s
        while e < N and word[e] % p and word[e] % q:
            e += 1
        seen, prod = {}, 1
        for k in range(s, e):                          # prefix index k = s..e-1
            key = (S[k], prod)
            if key in seen:
                return (seen[key], k + 1)
            seen[key] = k
            prod = prod * word[k] % n
        s = e
    return None


def bound(p, q):
    n = p * q
    Z = 2 * (n * (q - 1) + 1) - 1 + 2 * (n * (p - 1) + 1) - 1
    return (Z + 1) * (n * phi(n) + 1) + Z


rng = random.Random(163)
cnt = 0
for (p, q, trials) in [(2, 3, 30), (2, 5, 30), (3, 5, 30), (2, 7, 30), (3, 7, 15), (5, 7, 3)]:
    n, N = p * q, bound(p, q)
    for trial in range(trials):
        mode = trial % 3
        if mode == 0:
            w = [rng.randrange(n) for _ in range(N)]
        elif mode == 1:            # units only
            units = [a for a in range(n) if a % p and a % q]
            w = [rng.choice(units) for _ in range(N)]
        else:                      # sparse zeros
            w = [rng.choice([a for a in range(n) if a % p and a % q]) if rng.random() > 0.02
                 else rng.choice([p, q]) * rng.randrange(1, max(p, q)) % n for _ in range(N)]
        res = find_bad(w, p, q)
        require(res is not None, f"C: no bad block found n={n}")
        i, j = res
        require(j - i >= 2 and bad(w[i:j], n), f"C: block {res} not bad n={n}")
        cnt += 1
print(f"C ok: proof algorithm found a valid bad block in {cnt} words")


# n = 6 exhaustive: every word avoiding bad blocks has length <= 19
def ext(Sst, a, n):
    new = {(a, a)}
    for (s, pr) in Sst:
        s2, p2 = (s + a) % n, (pr * a) % n
        if s2 == p2:
            return None
        new.add((s2, p2))
    return frozenset(new)


level, longest = {frozenset()}, 0
while level:
    nxt = set()
    for st in level:
        for a in range(6):
            t = ext(st, a, 6)
            if t is not None:
                nxt.add(t)
    if nxt:
        longest += 1
    level = nxt
require(longest == 19, f"C: n=6 longest avoiding word {longest} != 19")
print("C ok: n=6 exhaustive, longest word with no bad block has length 19")

# paper's Lemma 4 word for n = 6, c = -1 is consistent with B
require(two_consecutive_bad([1, 3, 5, 3], 6, 300) is None, "Lemma 4 word fails")
print("ALL CHECKS PASSED")
