r"""Standalone verifier: Berman-Levy Conjectures 5.1-5.3 (ELA 41 (2025) 588-594, arXiv:2506.19868).

Theorem. For all a > b >= 0 there are u, v in N^5 with v <= u, |u|^2 = a, u.v = b
(Conjecture 5.3), assuming the "if" direction of Legendre's three-square theorem.
Hence Conjecture 5.2 (|v|^2 <= b) and Conjecture 5.1: every 2x2 integer doubly
nonnegative matrix is B B^T with B a nonnegative integer 2x9 matrix. The matrix
[[8,1],[1,8]] needs 9 columns.

This script re-checks, independently of Lean, every finite ingredient of the proof in
BermanLevyIntegerCPRank9.lean (see PROOF.md):
  1. residues mod 32 accepted by `good` are never 4^e (8l+7); Legendre sanity check;
  2. cover_triple: one of N, N + 8t + 28, N + 16t + 40 is good;
  3. memR_of witness algebra and the ten-zone scheme of `generic` (n >= 40);
  4. the certificate table for 1 <= b <= 1639 (regenerated and checked; if the Lean
     file is present, its table is parsed and checked as well);
  5. Conjecture 5.3 by brute force for a <= 400;
  6. sharpness of [[8,1],[1,8]] by exhaustive search over 8-column factors;
  7. explicit 2x9 factors for all DNN matrices with entries <= 40.
"""
import os
import re
import sys
import time
from itertools import combinations_with_replacement, product
from math import isqrt

T0 = time.time()
FAILS = []


def require(cond, msg):
    if not cond:
        FAILS.append(msg)
        if len(FAILS) <= 20:
            print('FAIL:', msg)


def good(x):
    return x % 8 in (1, 2, 3, 5, 6) or x % 32 in (4, 8, 12, 20, 24)


def is_bad(n):  # n = 4^e (8l+7)
    if n == 0:
        return False
    while n % 4 == 0:
        n //= 4
    return n % 8 == 7


# ---- 1. good residues ----
for n in range(1 << 16):
    if good(n):
        require(not is_bad(n), 'good but 4^e(8l+7): %d' % n)
SQ3 = bytearray(5001)
for x in range(71):
    for y in range(x, 71):
        for z in range(y, 71):
            if x * x + y * y + z * z <= 5000:
                SQ3[x * x + y * y + z * z] = 1
for n in range(5001):
    require(bool(SQ3[n]) == (not is_bad(n)), 'Legendre sanity %d' % n)
print('1. good residues ok')

# ---- 2. cover_triple ----
for x in range(32):
    for y in range(4):
        require(good(x) or good(x + 8 * y + 28) or good(x + 16 * y + 40), 'cover %d %d' % (x, y))


def tsum(s):
    return s * s + (s + 1) * (s + 1)


for t in range(60):
    require(tsum(t + 4) - tsum(t + 2) == 8 * t + 28 and tsum(t + 4) - tsum(t) == 16 * t + 40,
            'T diff %d' % t)
print('2. cover_triple ok')


# ---- 3. memR_of and the zone scheme ----
def memr_cond(t, j, e, k):
    big = j * (j + 1) + k
    return e * t <= big <= e * t + t + 1 and 2 * j + 1 + e + e * t <= big


def memr_witness(t, j, e, k):
    w = j * (j + 1) + k - e * t
    return t + 2 * j + 1 + e - w, w  # v1, v2


# zones in q = n - 5: (lower, upper, base offset, j, (e0, e1, e2)); bounds are (c_q, c_0)
ZONES = [((0, 1), (1, -18), 1, 0, (0, 0, 0)),
         ((1, -17), (1, -10), 0, 1, (0, 0, 1)),
         ((1, -9), (1, -2), 1, 0, (0, 0, 1)),
         ((1, -1), (1, 2), 0, 1, (0, 1, 1)),
         ((1, 3), (1, 6), 1, 0, (0, 1, 1)),
         ((1, 7), (2, -17), 1, 0, (1, 1, 1)),
         ((2, -16), (2, -8), 0, 1, (1, 1, 2)),
         ((2, -7), (2, 1), 1, 0, (1, 1, 2)),
         ((2, 2), (2, 6), 0, 1, (1, 2, 2)),
         ((2, 7), (2, 11), 1, 0, (1, 2, 2))]
for q in range(35, 1200):
    n = q + 5
    seen = [0] * (2 * q + 12)
    for lo, hi, off, j0, es in ZONES:
        base = q + off
        tops = (base + 4, base + 2, base)
        for k in range(lo[0] * q + lo[1], hi[0] * q + hi[1] + 1):
            seen[k] += 1
            b = (n + 1) * n + k
            for c in range(3):
                t, j, e = tops[c], j0 + 2 * c, es[c]
                require(n == t + j and memr_cond(t, j, e, k), 'zone cond q=%d k=%d c=%d' % (q, k, c))
                v1, v2 = memr_witness(t, j, e, k)
                require(0 <= v1 <= t and 0 <= v2 <= t + 1 and v1 * t + v2 * (t + 1) == b,
                        'witness q=%d k=%d c=%d' % (q, k, c))
            require(tsum(tops[0]) <= 2 * b, 'T <= 2b q=%d k=%d' % (q, k))
    require(all(seen[k] == 1 for k in range(1, 2 * q + 12)), 'zones partition q=%d' % q)
print('3. generic zones ok (q in [35, 1200))  %.1fs' % (time.time() - T0))


# ---- 4. certificate table ----
def wit(n, t, s):
    if n < 0 or n > t * t + s * s:
        return None
    for v2 in range(s + 1):
        r = n - v2 * s
        if r < 0:
            break
        if t == 0:
            if r == 0:
                return (0, v2)
        elif r % t == 0 and r // t <= t:
            return (r // t, v2)
    return None


def reps5(a, k=5, mx=None):
    if mx is None:
        mx = isqrt(a)
    if k == 0:
        if a == 0:
            yield ()
        return
    for x in range(min(mx, isqrt(a)), -1, -1):
        if x * x * k < a:
            break
        for r in reps5(a - x * x, k - 1, x):
            yield (x,) + r


def conj53(a, b):
    for u in reps5(a):
        for v in product(*[range(x + 1) for x in u]):
            if sum(x * y for x, y in zip(u, v)) == b:
                return list(u), list(v)
    return None


def cover_ok(ps):
    return all(any(good(r + 32 - (p[0] * p[0] + p[1] * p[1]) % 32) for p in ps) for r in range(32))


def cert_ok(b, c):
    if c[0] == 'div':
        t = c[1]
        return t > 0 and b <= t * t <= 2 * b and b % t == 0
    _, big_x, ps, ds = c
    if not all(v1 <= t and v2 <= s and v1 * t + v2 * s == b and t * t + s * s <= big_x
               for t, s, v1, v2 in ps):
        return False
    if not cover_ok(ps):
        return False
    for a in range(2 * b, big_x):
        if not any(d[0] == a and sum(x * x for x in d[1:6]) == a
                   and sum(x * y for x, y in zip(d[1:6], d[6:11])) == b
                   and all(y <= x for x, y in zip(d[1:6], d[6:11])) for d in ds):
            return False
    return True


def make_cert(b):
    d = next((t for t in range(1, isqrt(2 * b) + 1) if b % t == 0 and b <= t * t <= 2 * b), None)
    if d:
        return ('div', d)
    big_x = 2 * b
    while True:
        ps = [(t, s) + wit(b, t, s) for s in range(1, isqrt(big_x) + 1) for t in range(s + 1)
              if t * t + s * s <= big_x and wit(b, t, s)]
        if cover_ok(ps):
            break
        big_x += 1
    ds = []
    for a in range(2 * b, big_x):
        uv = conj53(a, b)
        require(uv is not None, 'direct a=%d b=%d' % (a, b))
        ds.append(tuple([a] + uv[0] + uv[1]))
    return ('pairs', big_x, ps, ds)


BMAX = 1639
require(max((n + 1) * n + 2 * n + 1 for n in range(40)) == BMAX, 'BMAX')
resid = []
for b in range(1, BMAX + 1):
    c = make_cert(b)
    require(cert_ok(b, c), 'cert b=%d' % b)
    if c[0] == 'pairs' and c[1] > 2 * b:
        resid.append((b, c[1]))
print('4a. regenerated certificates ok; residual (b, X):', resid)

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean', 'Conjectures',
                    'BermanLevyIntegerCPRank9.lean')


def nums(s):
    return [int(x) for x in re.findall(r'\d+', s)]


if os.path.exists(LEAN):
    with open(LEAN, encoding='utf-8') as fh:
        src = fh.read()
    count = 0
    pat = r'def table(\d+) : List Cert := \[(.*?)\]\n\ntheorem table\1_ok : chunkOK (\d+)'
    for m in re.finditer(pat, src, re.S):
        lo = int(m.group(3))
        lines = [ln.strip().rstrip(',') for ln in m.group(2).strip().split('\n')]
        for i, line in enumerate(lines):
            b = lo + i
            if line.startswith('.div'):
                c = ('div', nums(line)[0])
            else:
                mm = re.match(r'\.pairs (\d+) \[(.*?)\] \[(.*?)\]$', line)
                ps = [tuple(nums(x)) for x in re.findall('⟨([^⟩]*)⟩', mm.group(2))]
                ds = [tuple(nums(x)) for x in re.findall('⟨([^⟩]*)⟩', mm.group(3))]
                c = ('pairs', int(mm.group(1)), ps, ds)
            require(cert_ok(b, c), 'Lean table b=%d' % b)
            require(b == count + 1, 'Lean table order b=%d' % b)
            count += 1
    require(count == BMAX, 'Lean table size %d' % count)
    print('4b. Lean table parsed and checked (%d entries)' % count)
else:
    print('4b. Lean file not found; table cross-check skipped')


# ---- 5. brute force Conjecture 5.3 for a <= 400 ----
def r_mask(u, a):
    full = (1 << (a + 1)) - 1
    m = 1
    for x in u:
        if x:
            acc = 0
            for q in range(x + 1):
                acc |= m << (q * x)
            m = acc & full
    return m


for a in range(1, 401):
    full = (1 << (a + 1)) - 1
    cov = 0
    for u in reps5(a):
        cov |= r_mask(u, a)
        if cov == full:
            break
    require(cov == full, 'direct Conj 5.3 a=%d' % a)
print('5. Conjecture 5.3 brute force a <= 400 ok  %.1fs' % (time.time() - T0))

# ---- 6. sharpness ----
COLS = [(x, y) for x in range(3) for y in range(3)]
found = any(sum(x * x for x, _ in m) == 8 and sum(x * y for x, y in m) == 1
            and sum(y * y for _, y in m) == 8 for m in combinations_with_replacement(COLS, 8))
require(not found, '[[8,1],[1,8]] has an 8-column factor')
B9 = [(1, 1), (2, 0), (1, 0), (1, 0), (1, 0), (0, 2), (0, 1), (0, 1), (0, 1)]
require((sum(x * x for x, _ in B9), sum(x * y for x, y in B9), sum(y * y for _, y in B9)) == (8, 1, 8),
        '9-column factor')
print('6. icpr([[8,1],[1,8]]) = 9 ok')


# ---- 7. explicit 2x9 factors via descent ----
def build(a, b, c):
    steps = []
    while b > min(a, c):
        if a <= c:
            steps.append('L')
            a, b, c = a, b - a, c - 2 * b + a
        else:
            steps.append('U')
            a, b, c = a - 2 * b + c, b - c, c
    swap = a > c
    if swap:
        a, c = c, a
    if b == 0:
        rows = [list(next(reps5(a, 4))) + [0] * 5, [0] * 4 + list(next(reps5(c, 4))) + [0]]
    else:
        if a == b:
            u = list(next(reps5(a, 4))) + [0]
            v = list(u)
        else:
            u, v = conj53(a, b)
        rows = [u + [0] * 4, v + list(next(reps5(c - sum(x * x for x in v), 4)))]
    if swap:
        rows = rows[::-1]
    for s in reversed(steps):
        if s == 'L':
            rows = [rows[0], [x + y for x, y in zip(rows[0], rows[1])]]
        else:
            rows = [[x + y for x, y in zip(rows[0], rows[1])], rows[1]]
    return rows


cnt = 0
for a in range(41):
    for c in range(41):
        for b in range(isqrt(a * c) + 1):
            rows = build(a, b, c)
            g = [[sum(x * y for x, y in zip(p, q)) for q in rows] for p in rows]
            require(g == [[a, b], [b, c]] and len(rows[0]) == 9 and min(min(r) for r in rows) >= 0,
                    'factor %d %d %d' % (a, b, c))
            cnt += 1
print('7. explicit 2x9 factors for %d DNN matrices with entries <= 40' % cnt)

print('elapsed %.1fs' % (time.time() - T0))
if FAILS:
    print('VERIFY FAILED (%d)' % len(FAILS))
    sys.exit(1)
print('ALL CHECKS PASSED')
