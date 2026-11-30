r"""Verification: ascending Ramsey indexes of all 2-galaxies S_x + S_y (Chatterjee-Zhang).

Capacity model: a red-blue colouring of S_x + S_y (centres u, v) is a 4-tuple
caps = (a, b, c, d) = (#red at u, #blue at u, #red at v, #blue at v).
A level i of a chain is (colour, pu, pv) with pu + pv = i: the monochromatic
galaxy S_pu (at u) + S_pv (at v). Shapes must increase componentwise after
sorting (S_p + S_q embeds in S_r + S_s iff max<=max and min<=min), and per
(star, colour) loads must not exceed capacities.

Run: python -O -W error verify.py   (standard library only)
"""
import sys
from functools import lru_cache

R, B = 0, 1


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def T(k):
    return k * (k + 1) // 2


def check_chain(caps, k, chain):
    """Independent validator of an explicit chain."""
    if len(chain) != k:
        return False
    load = [0, 0, 0, 0]
    prev = (0, 0)
    for i, (col, pu, pv) in enumerate(chain, 1):
        if pu < 0 or pv < 0 or pu + pv != i or col not in (R, B):
            return False
        shape = (max(pu, pv), min(pu, pv))
        if shape[0] < prev[0] or shape[1] < prev[1]:
            return False
        prev = shape
        load[col] += pu          # index 0/1: u red / u blue
        load[2 + col] += pv      # index 2/3: v red / v blue
    return all(load[j] <= caps[j] for j in range(4))


def chain_exists(caps, k):
    """Exact DP: does a Ramsey chain of length k exist?"""
    a, b, c, d = caps

    @lru_cache(maxsize=None)
    def go(i, s0, s1, lu0, lu1, lv0, lv1):
        if i > k:
            return True
        lu = [lu0, lu1]
        lv = [lv0, lv1]
        cu = (a, b)
        cv = (c, d)
        for big in range((i + 1) // 2, i + 1):
            sm = i - big
            if big < s0 or sm < s1:
                continue
            for col in (R, B):
                for pu, pv in {(big, sm), (sm, big)}:
                    if lu[col] + pu <= cu[col] and lv[col] + pv <= cv[col]:
                        nu = lu[:]
                        nv = lv[:]
                        nu[col] += pu
                        nv[col] += pv
                        if go(i + 1, big, sm, nu[0], nu[1], nv[0], nv[1]):
                            return True
        return False

    return go(1, 0, 0, 0, 0, 0, 0)


def star_pack(caps, items):
    """Assign each item to a bin (index) within capacity; None if impossible."""
    items = sorted(items, reverse=True)
    rem = list(caps)
    out = {}

    def go(t):
        if t == len(items):
            return True
        tried = set()
        for j in range(len(rem)):
            if rem[j] >= items[t] and rem[j] not in tried:
                tried.add(rem[j])
                rem[j] -= items[t]
                out[items[t]] = j
                if go(t + 1):
                    return True
                rem[j] += items[t]
        return False

    return out if go(0) else None


def stars_to_chain(assign, k):
    # bin j -> (colour, star): 0=uR, 1=uB, 2=vR, 3=vB
    ch = []
    for i in range(1, k + 1):
        j = assign[i]
        col = j % 2
        ch.append((col, i, 0) if j < 2 else (col, 0, i))
    return ch


def tuples(total):
    for a in range(total + 1):
        for b in range(total + 1 - a):
            for c in range(total + 1 - a - b):
                yield (a, b, c, total - a - b - c)


def sorted_tuples(total):
    for p1 in range(total + 1):
        for p2 in range(p1, total + 1):
            for p3 in range(p2, total + 1):
                p4 = total - p1 - p2 - p3
                if p4 < p3:
                    break
                yield (p1, p2, p3, p4)


E1 = {(1, 1, 1), (1, 2, 2), (2, 2, 2), (2, 3, 3), (3, 3, 3), (4, 4, 4)}
L0 = {(1, 3, 3), (1, 4, 4), (2, 3, 3), (3, 3, 3), (3, 4, 4), (4, 4, 4)}


def exc1(p):
    return tuple(sorted(p)[:3]) in E1


def exc0(p):
    return p.count(1) >= 2 or p.count(2) >= 2 or tuple(sorted(p)[:3]) in L0


def packable(p, k):
    return star_pack(p, range(1, k + 1)) is not None


# ---- symmetry: colour swap and star swap act transitively on the 4 bins
def sym(caps, chain, sw_col, sw_star):
    a, b, c, d = caps
    if sw_col:
        a, b, c, d = b, a, d, c
        chain = [(1 - col, pu, pv) for col, pu, pv in chain]
    if sw_star:
        a, b, c, d = c, d, a, b
        chain = [(col, pv, pu) for col, pu, pv in chain]
    return (a, b, c, d), chain


def subset_with_sum(items, s):
    """Subset of distinct items with sum s (exact DP), or None."""
    if s < 0:
        return None
    par = {0: None}
    for t in items:
        for r in list(par):
            if r + t <= s and r + t not in par:
                par[r + t] = (r, t)
    if s not in par:
        return None
    out = []
    while par[s] is not None:
        r, t = par[s]
        out.append(t)
        s = r
    return out


# ---- Theorem B exceptional construction (slack 1, three tiny bins, k >= 8)
def beta_chain(caps, k):
    a, b, c, d = caps            # big bin must be d (v blue)
    if not (1 <= b and a <= 4 and c <= 4 and k - b >= 4):
        return None
    pick = {(1, 1): ([1], []), (2, 2): ([2], [1]), (3, 3): ([3], [1, 2]), (4, 4): ([4], [1, 3])}
    A, C = pick.get((a, c), ([a] if a else [], [c] if c else []))
    ch = []
    for i in range(1, k - b + 1):
        if i in A:
            ch.append((R, i, 0))
        elif i in C:
            ch.append((R, 0, i))
        else:
            ch.append((B, 0, i))
    for i in range(k - b + 1, k + 1):
        ch.append((B, 1, i - 1))
    return ch


def oriented_tail(start, k, target, small):
    """Levels start..k with shape (i-small, small); choose orientation so that
    the u-load equals target. Returns list of (pu, pv) or None."""
    base = small * (k - start + 1)
    extra = target - base
    gains = {i: i - 2 * small for i in range(start, k + 1)}
    sel = subset_with_sum([g for g in gains.values() if g > 0], extra) if extra >= 0 else None
    if sel is None:
        return None
    sel = list(sel)
    out = []
    for i in range(start, k + 1):
        g = gains[i]
        if g in sel:
            sel.remove(g)
            out.append((i - small, small))
        else:
            out.append((small, i - small))
    return out


# ---- Theorem C constructions (slack 0, k >= 8); caps normalised so a = t
def case_S1(caps, k):  # a = c = 1
    a, b, c, d = caps
    for e in (0, 1):
        tail = oriented_tail(3, k, b - e, 1)
        if tail is not None:
            return [(B, e, 1 - e), (R, 1, 1)] + [(B, pu, pv) for pu, pv in tail]
    return None


def case_S2(caps, k):  # a = c = 2
    a, b, c, d = caps
    for g2, (pu2, pv2) in ((0, (0, 2)), (1, (1, 1)), (2, (2, 0))):
        tail = oriented_tail(4, k, b - g2, 1)
        if tail is not None:
            return [(R, 1, 0), (B, pu2, pv2), (R, 1, 2)] + [(B, pu, pv) for pu, pv in tail]
    return None


def case_D1(caps, k):  # a = 1 (u red), d = 1 (v blue)
    a, b, c, d = caps
    mid = list(range(2, k))
    S = subset_with_sum(mid, b - (k - 1)) if b - (k - 1) >= 0 else None
    if S is not None:   # option 1
        ch = [(R, 1, 0)] + [(B, i, 0) if i in S else (R, 0, i) for i in mid] + [(B, k - 1, 1)]
        return ch
    S = subset_with_sum(mid, b)
    if S is not None and c - (k - 1) >= 0:  # option 2
        return [(B, 0, 1)] + [(B, i, 0) if i in S else (R, 0, i) for i in mid] + [(R, 1, k - 1)]
    return None


def case_D2(caps, k):  # a = 2 (u red), d = 2 (v blue)
    a, b, c, d = caps
    mid = list(range(3, k))
    S = subset_with_sum(mid, b) if c - 2 - (k - 1) >= 0 else None
    if S is not None:   # option A
        return [(R, 1, 0), (B, 0, 2)] + [(B, i, 0) if i in S else (R, 0, i) for i in mid] + [(R, 1, k - 1)]
    S = subset_with_sum(mid, c) if b - (k - 1) >= 0 else None
    if S is not None:   # option B
        return [(B, 0, 1), (R, 2, 0)] + [(R, 0, i) if i in S else (B, i, 0) for i in mid] + [(B, k - 1, 1)]
    return None


def construct_C(caps, k):
    """Normalise by symmetry so that a = t and the twin bin is c (S) or d (D)."""
    for sc in (0, 1):
        for ss in (0, 1):
            cc, _ = sym(caps, [], sc, ss)
            a, b, c, d = cc
            for t, f in ((1, case_S1), (2, case_S2)):
                if a == c == t:
                    ch = f(cc, k)
                    if ch is not None:
                        return cc, ch, sc, ss
            for t, f in ((1, case_D1), (2, case_D2)):
                if a == d == t:
                    ch = f(cc, k)
                    if ch is not None:
                        return cc, ch, sc, ss
    return None


def main():
    # 1. exhaustive DP, k = 4..7: offsets 0 and 1, all colourings, x <= y
    for k in range(4, 8):
        for off in (0, 1):
            m = T(k) + off
            for x in range(0, m // 2 + 1):
                y = m - x
                for a in range(x + 1):
                    for c in range(y + 1):
                        caps = (a, x - a, c, y - c)
                        ok = chain_exists(caps, k)
                        if off == 1 or x >= k - 1:
                            require(ok, f"no k-chain k={k} caps={caps}")
                        require(chain_exists(caps, k - 1), f"no (k-1)-chain k={k} caps={caps}")
            if off == 0:
                # Prop 3.2(a) colouring: red 2S_1, so AR = k-1 when 1 <= x <= k-2
                for x in range(1, k - 1):
                    require(not chain_exists((1, x - 1, 1, T(k) - x - 1), k), f"Prop3.2a k={k} x={x}")
    print("DP k=4..7 ok")

    # 2. Lemma P / P0 bases k = 8, 9, 10 (all sorted tuples)
    for k in (8, 9, 10):
        for p in sorted_tuples(T(k) + 1):
            if not exc1(p):
                require(packable(p, k), f"LemmaP k={k} {p}")
        for p in sorted_tuples(T(k)):
            if not exc0(p):
                require(packable(p, k), f"LemmaP0 k={k} {p}")
    print("Lemma P/P0 bases ok")

    # 3. gap lemmas for subset sums of {2..n} and {3..n}
    for lo, base, gaps in ((2, 4, lambda S: {1, S - 1}), (3, 6, lambda S: {1, 2, S - 1, S - 2})):
        for n in range(base, 40):
            items = list(range(lo, n + 1))
            S = sum(items)
            reach = {0}
            for t in items:
                reach |= {r + t for r in reach}
            require(reach == set(range(S + 1)) - gaps(S), f"gap lemma lo={lo} n={n}")
    print("gap lemmas ok")

    # 4. explicit constructions, k = 8..24
    for k in range(8, 25):
        # Theorem B exceptions: big bin at d (others by symmetry)
        for tri in E1:
            perms = {(tri[i], tri[j], tri[3 - i - j]) for i in range(3) for j in range(3) if i != j}
            for a, b, c in perms:
                caps = (a, b, c, T(k) + 1 - a - b - c)
                ch = beta_chain(caps, k)
                require(ch is not None and check_chain(caps, k, ch), f"beta k={k} {caps}")
        # Theorem C exceptions with x, y >= k-1 (two equal bins t in {1,2})
        N = T(k)
        for t in (1, 2):
            for x in range(k - 1, N - k + 2):
                y = N - x
                for caps in ((t, x - t, t, y - t), (t, x - t, y - t, t)):
                    r = construct_C(caps, k)
                    require(r is not None, f"C none k={k} {caps}")
                    cc, ch, sc, ss = r
                    require(check_chain(cc, k, ch), f"C bad k={k} {caps}")
    print("constructions k=8..24 ok")

    # 5. L0 pattern at k = 8, 9 (needs two tiny bins on one star): DP
    for k in (8, 9):
        N = T(k)
        for caps in tuples(N):
            a, b, c, d = caps
            if a + b >= k - 1 and c + d >= k - 1 and exc0(caps) and tuple(sorted(caps)[:3]) in L0 \
                    and caps.count(1) < 2 and caps.count(2) < 2:
                require(chain_exists(caps, k), f"L0 k={k} {caps}")
    print("L0 cases ok")

    # 6. star-chain characterization (EJM Question 4.1), k = 8..10, all sorted tuples
    from itertools import combinations
    def tri(p):
        return [tuple(sorted(t)) for t in combinations(p, 3)]
    for k in range(8, 11):
        for p in sorted_tuples(T(k) + 1):
            e1 = any(t in E1 for t in tri(p))
            require(packable(p, k) != e1, f"char1 k={k} {p}")
        for p in sorted_tuples(T(k)):
            e0 = p.count(1) >= 2 or p.count(2) >= 2 or any(t in L0 for t in tri(p))
            require(packable(p, k) != e0, f"char0 k={k} {p}")
    print("star-chain characterization k=8..10 ok")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
