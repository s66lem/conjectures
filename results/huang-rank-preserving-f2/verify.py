r"""Standalone checks for Huang, arXiv:2611.31807, Section 7.4, Open Question 1 over F_2.

Exact F_2 arithmetic, standard library only. Run: python -O -W error verify.py

  1. Lemma L: on GF(2^N), u -> a u + b u^2 has rank N-1 if ab != 0 and rank N if exactly one of
     a, b is 0 (N = 3..7, exhaustive).
  2. Existence: phi(X)(u) = r_k(X) u + r_1(X) u^2 on GF(2^(k+1)) sends every rank-k
     X in M_{k,n}(F_2) (n = k, k+1) to rank k and the rank-1 matrix E (row k = e_1) to rank k+1
     (k = 2, 3 exhaustive; k = 4..6 sampled).
  3. Vanishing flat (Lean `R0`, `Rlin`): the (s+1) x n matrix R(t) has rank s at t = 0 and
     rank s+1 for t != 0 (s < n <= 8, exhaustive in t).
  4. The F_2 recursion `core` from the Lean file, exhaustively for s < n <= 6.
  5. Explicit square flats of the Lean file (`Iso2`, `Low2`, `Iso3`, `One3`, `Low3`): base rank
     and rank bounds of all other points.
  5b. The (k+2)-flats in M_{k+1} through rank s <= k-2 (k = 2..6).
  6. Interpolation sanity (exact linear algebra on polynomial evaluations): degree <= 3 on
     M_{2,4} vanishing on rank 2 is zero; on M_3 only det survives; on M_{2,3} a 3-dim space
     survives (so the bound deg < n is sharp at n = k + 1).
"""
import itertools
import random

POLY = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def gmul(a, b, n):
    r, p = 0, POLY[n]
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> n & 1:
            a ^= p
    return r


def rank(rows, ncols):
    rows = list(rows)
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> c & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> c & 1:
                rows[i] ^= rows[r]
        r += 1
    return r


def op_rank(f, n):
    return rank([f(1 << j) for j in range(n)], n)


# 1. Lemma L ----------------------------------------------------------------------------
for N in range(3, 8):
    for a in range(1 << N):
        for b in range(1 << N):
            rk = op_rank(lambda u: gmul(a, u, N) ^ gmul(b, gmul(u, u, N), N), N)
            want = 0 if a == b == 0 else (N if a == 0 or b == 0 else N - 1)
            require(rk == want, 'Lemma L N=%d a=%d b=%d' % (N, a, b))
print('1. Lemma L ok (N = 3..7)')


# 2. Existence -------------------------------------------------------------------------
def phi_rank(rows, k):
    N = k + 1
    a, b = rows[k - 1], rows[0]
    return op_rank(lambda u: gmul(a, u, N) ^ gmul(b, gmul(u, u, N), N), N)


R = random.Random(2611)
for k in range(2, 7):
    for n in (k, k + 1):
        if k <= 3:
            inputs = itertools.product(range(1 << n), repeat=k)
        else:
            inputs = ([R.getrandbits(n) for _ in range(k)] for _ in range(3000))
        cnt = 0
        for rows in inputs:
            if rank(rows, n) == k:
                cnt += 1
                require(phi_rank(rows, k) == k, 'existence k=%d n=%d rows=%s' % (k, n, rows))
        E = [0] * k
        E[k - 1] = 1
        require(rank(E, n) == 1 and phi_rank(E, k) == k + 1, 'witness k=%d n=%d' % (k, n))
        print('2. existence k=%d n=%d ok (%d rank-k inputs)' % (k, n, cnt))


# 3. Vanishing flat, Lean form -----------------------------------------------------------
def R0_row(i, s):
    v = 1 << i
    if i >= 1:
        v |= 1 << (i - 1)
    if i == 0:
        v |= 1 << s
    return v


def R_rows(t, s, n):
    rows = [R0_row(i, s) ^ ((t >> i & 1) << i) for i in range(s)]
    return rows + [t]


for n in range(1, 9):
    for s in range(n):
        for t in range(1 << n):
            r = rank(R_rows(t, s, n), n)
            require(r == (s if t == 0 else s + 1), 'flat s=%d n=%d t=%d' % (s, n, t))
print('3. vanishing flat ok (s < n <= 8)')


# 4. The recursion `core` ----------------------------------------------------------------
for n in range(1, 7):
    for s in range(n):
        for xm in range(1 << s):
            for tm in range(1 << n):
                for d in (0, 1):
                    x = [xm >> j & 1 for j in range(s)] + [0] * (n + 2)
                    t = [tm >> j & 1 for j in range(n)] + [0] * 2
                    ok = all((x[j] * (1 + t[j]) + x[j + 1] + (x[0] if j == s else 0)
                              + d * t[j]) % 2 == 0 for j in range(n))
                    if ok:
                        require(d == 1 or xm == 0, 'core d=0 s=%d n=%d' % (s, n))
                        require(d == 0 or tm == 0, 'core d=1 s=%d n=%d' % (s, n))
print('4. core recursion ok (s < n <= 6)')


# 5. Explicit square flats ---------------------------------------------------------------
def M(rows):
    return [int(r[::-1], 2) for r in rows]


def E1(N, i, j):
    m = [0] * N
    m[i] = 1 << j
    return m


def madd(a, b):
    return [x ^ y for x, y in zip(a, b)]


ISO2 = [['001', '101', '011'], ['101', '110', '111'], ['001', '001', '101'], ['010', '001', '000']]
ISO3 = [['1011', '1001', '1101', '0101'], ['0011', '0011', '1100', '0110'],
        ['1101', '1000', '0101', '0011'], ['0101', '1011', '1110', '1101'],
        ['1010', '1111', '1011', '0001']]
FLATS = {
    'Iso2': (3, M(['100', '000', '000']), [M(g) for g in ISO2], 1, 2, 2),
    'Low2': (3, [0, 0, 0], [E1(3, 2, 0), E1(3, 2, 1), E1(3, 2, 2), E1(3, 0, 1)], 0, 1, 2),
    'Iso3': (4, M(['1000', '0100', '0000', '0000']), [M(g) for g in ISO3], 2, 3, 3),
    'One3': (4, M(['1100', '0000', '0000', '0000']),
             [madd(E1(4, 3, 0), E1(4, 0, 0)), E1(4, 3, 1), E1(4, 3, 2), E1(4, 3, 3),
              E1(4, 1, 2)], 1, 2, 3),
    'Low3': (4, [0, 0, 0, 0], [E1(4, 3, 0), E1(4, 3, 1), E1(4, 3, 2), E1(4, 3, 3),
                               E1(4, 0, 1)], 0, 1, 3),
}
for name, (N, C, G, base, lo, hi) in FLATS.items():
    require(rank(C, N) == base, name + ' base rank')
    require(len(G) == N + 1, name + ' dimension k+2')
    for mask in range(1, 1 << len(G)):
        X = list(C)
        for j, g in enumerate(G):
            if mask >> j & 1:
                X = madd(X, g)
        require(lo <= rank(X, N) <= hi, '%s mask=%d' % (name, mask))
    print('5. flat %s ok (base rank %d, others in [%d, %d])' % (name, base, lo, hi))


# 5b. Square flats for ranks s <= k-2 in M_{k+1}, all k (used only in the open-case remark)
for k in range(2, 7):
    N = k + 1
    for s in range(k - 1):
        for t in range(1 << N):
            for u in (0, 1):
                rows = [R0_row(i, s) ^ ((t >> i & 1) << i) for i in range(s)]
                rows += [u << (s + 1)] + [0] * (N - 2 - s) + [t]
                r = rank(rows, N)
                ok = (r == s) if (t, u) == (0, 0) else (s + 1 <= r <= min(s + 2, k))
                require(ok, 'square flat k=%d s=%d t=%d u=%d' % (k, s, t, u))
print('5b. square flats for s <= k-2 ok (k <= 6)')


# 6. Interpolation sanity ----------------------------------------------------------------
def vanishing_dim(m, n, k, d):
    N = m * n
    mons = [s for e in range(d + 1) for s in itertools.combinations(range(N), e)]
    basis = {}
    for x in range(1 << N):
        if rank([(x >> (i * n)) & ((1 << n) - 1) for i in range(m)], n) != k:
            continue
        v = sum(1 << j for j, s in enumerate(mons) if all(x >> q & 1 for q in s))
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(mons) - len(basis)


require(vanishing_dim(2, 3, 2, 3) == 3, 'M23')
require(vanishing_dim(2, 4, 2, 3) == 0, 'M24')
require(vanishing_dim(3, 3, 2, 3) == 1, 'M3')
print('6. interpolation: M_{2,3}: 3, M_{2,4}: 0, M_3: 1 (det) ok')


print('ALL CHECKS PASSED')
