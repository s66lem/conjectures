"""Verify Conjecture 2.2 of Generalizing OOOOOOB (Version B), using only the stdlib."""
from array import array
from functools import cache
from itertools import product


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL: " + message)


def options(a):
    for i, count in enumerate(a):
        if count:
            b = list(a)
            b[i] -= 1
            if i:
                b[i - 1] += 1
            yield tuple(b)
    if any(a):
        yield a[1:] + (0,)


@cache
def direct(a):
    return not any(direct(b) for b in options(a))


def kappa(c, v):
    return v if v <= c else c + 1 + (v - c - 1) % 2


def certificate(n, c):
    """Store all outcomes for the first coordinate in one bit mask per tail."""
    base = c + 3
    strides = [base**i for i in range(n - 1)]
    rows = array("H", [0]) * base**(n - 1)
    digits = [kappa(c, v) for v in range(base + 2)]
    mask = (1 << (base + 1)) - 1

    def extend(row):
        # Counts base and base+1 have the labels at base-2 and base-1.
        return row | ((row >> (base - 2)) << base)

    def blocked(tail, idx):
        # Alloption gives one value independent of the first count. From the
        # zero tail it is legal precisely when that first count is positive.
        if (rows[idx // base] >> (idx % base)) & 1:
            return mask if idx else mask - 1
        bad = 0
        for j, v in enumerate(tail):
            if not v:
                continue
            dest = idx + (digits[v - 1] - digits[v]) * strides[j]
            if j == 0:
                bad |= extend(rows[dest]) >> 1
            else:
                w = tail[j - 1]
                dest += (digits[w + 1] - digits[w]) * strides[j - 1]
                bad |= extend(rows[dest])
        return bad

    rows[0] = 1  # With only singleton piles every nonempty position can move to zero.
    for idx in range(1, len(rows)):
        tail = [(idx // stride) % base for stride in strides]
        bad = blocked(tail, idx)
        row = 0
        for first in range(base):
            bit = 1 << first
            if not (bad | (row << 1)) & bit:
                row |= bit
        rows[idx] = row

    def value(a):
        idx = sum(kappa(c, v) * s for v, s in zip(a[1:], strides))
        return bool(rows[idx] & (1 << kappa(c, a[0])))

    for tail in product(range(base + 1), repeat=n - 1):
        idx = sum(digits[v] * s for v, s in zip(tail, strides))
        row = extend(rows[idx]) & mask
        # Shifting the proposed row left tests the move from a singleton pile.
        if row != mask & ~(blocked(tail, idx) | (row << 1)):
            raise SystemExit(f"FAIL: recurrence at n={n}, c={c}, tail={tail}")
    require(value((0,) * n), "empty position")
    print(f"certificate n={n} c={c}: {(base + 1)**n:,} positions verified")
    return value


def parity_classes(n, c, value):
    threshold = 2 * n - 4
    classes = {}
    # Every lower-coordinate class has a representative in [0,c+2].
    # In all three positive cases and at n=6 the threshold is c+1.
    require(threshold == c + 1, "threshold representatives")
    for low in product(range(c + 3), repeat=n - 1):
        parity = tuple(v % 2 for v in low)
        for top in (c + 1, c + 2):
            classes.setdefault(parity, set()).add(value(low + (top,)))
    return classes


def main():
    a, b, q = (0, 1, 0, 0, 0, 8), (0, 1, 0, 0, 6, 8), (0, 1, 0, 0, 7, 7)
    require(direct(a) and not direct(b) and q in options(b) and direct(q), "n=6 witnesses")
    print(f"n=6: {a} P; {b} N via {q} P")
    for p, losing_for_previous in [
        ((0, 1, 0, 0, 0, 0, 10), (0, 1, 0, 0, 0, 4, 10)),
        ((1, 0, 1, 0, 0, 0, 4, 12), (1, 0, 1, 0, 0, 0, 0, 12)),
    ]:
        require(direct(p) and not direct(losing_for_previous), f"n={len(p)} witnesses")
        print(f"n={len(p)}: {p} P; {losing_for_previous} N")
        direct.cache_clear()

    sharp = {
        3: ((0, 1, 2), (0, 1, 1)),
        4: ((0, 1, 0, 3), (0, 1, 2, 3)),
        5: ((0, 1, 0, 0, 5), (0, 1, 0, 4, 5)),
    }
    p_classes = {3: {2}, 4: {0, 2, 7}, 5: {2, 6, 8, 12}}
    for n, c in [(3, 1), (4, 3), (5, 5), (6, 7), (7, 7)]:
        value = certificate(n, c)
        for pos in product(range(4), repeat=n):
            if sum(i * v for i, v in enumerate(pos, 1)) <= 40:
                require(value(pos) == direct(pos), f"direct cross-check at {pos}")
        direct.cache_clear()
        if n in sharp:
            classes = parity_classes(n, c, value)
            for parity, labels in classes.items():
                index = sum(v << i for i, v in enumerate(parity))
                require(labels == {index in p_classes[n]}, f"parity class {parity} at n={n}")
            p, other = sharp[n]
            require(min(p[-1], other[-1]) == 2 * n - 5 and
                    all((x - y) % 2 == 0 for x, y in zip(p[:-1], other[:-1])) and
                    value(p) and not value(other), f"sharpness at n={n}")
            print(f"n={n}: least valid threshold {2*n-4}; below it {p} P, {other} N")
        elif n == 6:
            for t in range(3, 10):
                require(value(a[:-1] + (t,)) and not value(b[:-1] + (t,)), f"family at t={t}")
            mixed = sum(len(s) == 2 for s in parity_classes(n, c, value).values())
            require(mixed == 16, "mixed n=6 parity classes")
            print("n=6: opposite outcomes for all t>=3; 16 of 32 parity classes mixed at t>=8")
        else:
            require(value((0, 1, 0, 0, 0, 0, 8)) and not value((0, 1, 0, 0, 0, 4, 8)),
                    "even n=7 family")
            print("n=7: opposite outcomes for every even top count >=8")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
