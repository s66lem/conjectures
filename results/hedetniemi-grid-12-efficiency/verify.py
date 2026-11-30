r"""Verifier for 1,2-efficiency in grid graphs (stdlib only). Run: python -O -W error verify.py

Checks the explicit construction proving
  Theorem A: G_{m,n} = P_m [] P_n is 1,2-efficient whenever m or n is even
             (Hedetniemi et al., Utilitas Math. 124 (2025), Conj. 7.2, 7.3, Problems 5.10, 6.1);
  Theorem B: G_{4k+1,4k+1} is 1,2-efficient for all k >= 1 (Conj. 7.6);
plus the lemmas used, the computational remarks on Conj. 7.4 / 7.5, and a 0-indexed model of
the exact construction formalized in lean/Conjectures/HedetniemiGrid12Efficiency.lean.
Cells are 1-indexed (row i in 1..m, column j in 1..n) except in the Lean-model section.
"""
import sys
import time

W = (0, 1, 1, 0)  # the period-4 domino word w


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def nbrs(v, m, n):
    i, j = v
    for a, b in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
        if 1 <= a <= m and 1 <= b <= n:
            yield (a, b)


def is_12eff(D, m, n):
    """outside D: exactly one neighbour in D; inside D: at most one neighbour in D."""
    for i in range(1, m + 1):
        for j in range(1, n + 1):
            c = sum(u in D for u in nbrs((i, j), m, n))
            if ((i, j) in D and c > 1) or ((i, j) not in D and c != 1):
                return False
    return True


def path_12eff(S, n):
    return is_12eff({(1, j) for j in S}, 1, n)


def A(n):
    return {j for j in range(1, n + 1) if j % 4 in (2, 3)}


def cycle(m, n):
    """boundary cycle of G_{m,n} (m,n >= 2), clockwise from (1,1)."""
    c = [(1, j) for j in range(1, n + 1)] + [(i, n) for i in range(2, m + 1)]
    c += [(m, j) for j in range(n - 1, 0, -1)] + [(i, 1) for i in range(m - 1, 1, -1)]
    return c


def ring_phase(D, m, n):
    c = cycle(m, n)
    if len(c) % 4:
        return None
    for phi in range(4):
        if all((v in D) == W[(s + phi) % 4] for s, v in enumerate(c)):
            return phi
    return None


def frame(D, a, b):
    """Frame lemma: ringed D on G_{a,b} -> ringed set on G_{a+4,b+4} with the same phase."""
    phi = ring_phase(D, a, b)
    require(phi is not None, "frame applied to non-ringed set %dx%d" % (a, b))
    E = {(i + 2, j + 2) for i, j in D}
    E |= {v for s, v in enumerate(cycle(a + 4, b + 4)) if W[(s + phi) % 4]}
    return E


def extend_rows(D, m, n):
    """Row-extension lemma: append an empty row and the complement of the bottom row."""
    bottom = {j for (i, j) in D if i == m}
    comp = set(range(1, n + 1)) - bottom
    require(path_12eff(comp, n), "row extension: complement of bottom row not 1,2-eff in P_%d" % n)
    return D | {(m + 2, j) for j in comp}


B22 = {(1, 2), (2, 2)}                          # ringed, phase 0, bottom row A_2
B24 = {(1, 1), (2, 1), (1, 4), (2, 4)}          # ringed, phase 2, bottom row ~A_4
B55 = {(1, 1), (1, 2), (1, 5), (2, 5), (3, 3), (4, 1), (5, 1), (5, 4), (5, 5)}  # ringed, phase 1


def base(n):
    """even n: (h, D) with D ringed 1,2-eff on G_{h,n}, h even <= n, bottom row in {A_n, ~A_n}."""
    h, D, w = (2, set(B22), 2) if n % 4 == 2 else (2, set(B24), 4)
    while w < n:
        D = frame(D, h, w)
        h, w = h + 4, w + 4
    return h, D


def build_even_width(m, n):
    """n even; m odd, or m even with m >= h(n)."""
    if m % 2:
        h, D = 1, {(1, j) for j in A(n)}
    else:
        h, D = base(n)
        require(m >= h, "height below base")
    while h < m:
        D = extend_rows(D, h, n)
        h += 2
    return D


def transpose(D):
    return {(j, i) for i, j in D}


def build(m, n):
    require(m % 2 == 0 or n % 2 == 0, "build needs an even side")
    if n % 2 == 0 and (m % 2 == 1 or m >= base(n)[0]):
        return build_even_width(m, n)
    return transpose(build_even_width(n, m))


# ---------- exhaustive search (independent check of non-efficiency claims) ----------
def nexts(p, c, w):
    forced, free = 0, []
    for i in range(w):
        cnt = ((p >> i) & 1) + (i > 0 and (c >> (i - 1)) & 1) + (i < w - 1 and (c >> (i + 1)) & 1)
        if cnt > 1:
            return
        if cnt == 0:
            if (c >> i) & 1:
                free.append(i)
            else:
                forced |= 1 << i
    for s in range(1 << len(free)):
        x = forced
        for k, i in enumerate(free):
            if (s >> k) & 1:
                x |= 1 << i
        yield x


def efficient_lengths(w, N):
    """set of n <= N such that G_{w,n} (w rows of the transfer = width w) is 1,2-efficient."""
    states = {(0, c) for c in range(1 << w)}
    good = set()
    for n in range(1, N + 1):
        if any(0 in nexts(p, c, w) for p, c in states):
            good.add(n)
        states = {(c, x) for p, c in states for x in nexts(p, c, w)}
    return good


# ---------- 0-indexed model of the Lean constructions (HedetniemiGrid12Efficiency.lean) ----------
def w(s):
    return s % 4 in (1, 2)


def cnt(m, n, D, i, j):
    c = 0
    if i > 0:
        c += D(i - 1, j)
    if i + 1 < m:
        c += D(i + 1, j)
    if j > 0:
        c += D(i, j - 1)
    if j + 1 < n:
        c += D(i, j + 1)
    return c


def eff(m, n, D):
    return all(cnt(m, n, D, i, j) <= 1 and cnt(m, n, D, i, j) + D(i, j) >= 1
               for i in range(m) for j in range(n))


def pos(A, B, i, j):
    if i == 0:
        return j
    if j + 1 == B:
        return B - 1 + i
    if i + 1 == A:
        return (B - 1) + (A - 1) + max(B - 1 - j, 0)
    return 2 * (B - 1) + (A - 1) + max(A - 1 - i, 0)


def ringed(a, b, phi, D):
    return (a + b) % 2 == 0 and all(
        D(i, j) == w(pos(a, b, i, j) + phi)
        for i in range(a) for j in range(b) if i == 0 or i + 1 == a or j == 0 or j + 1 == b)


def frame_set(a, b, phi, D):
    def F(i, j):
        if 2 <= i < a + 2 and 2 <= j < b + 2:
            return D(i - 2, j - 2)
        if i == 0 or i == a + 3 or j == 0 or j == b + 3:
            return w(pos(a + 4, b + 4, i, j) + phi)
        return False
    return F


def ext_rows(m, psi, D):
    """new grid has rows 0..m+2; rows <= m copied, row m+1 empty, row m+2 = w(j + psi + 2)."""
    def E(i, j):
        if i <= m:
            return D(i, j)
        if i == m + 2:
            return w(j + psi + 2)
        return False
    return E


def of_list(L):
    S = set(L)
    return lambda i, j: (i, j) in S


LB22 = of_list([(0, 1), (1, 1)])
LB24 = of_list([(0, 0), (1, 0), (0, 3), (1, 3)])
LB55 = of_list([(0, 0), (0, 1), (0, 4), (1, 4), (2, 2), (3, 0), (4, 0), (4, 3), (4, 4)])


def row0(i, j):
    return i == 0 and w(j)


def bottom_psi(A, B, phi):
    return (18 - (2 * B + A + phi) % 4) % 4


def frames(a, b, phi, D, t):
    for _ in range(t):
        D, a, b = frame_set(a, b, phi, D), a + 4, b + 4
    return D


def even_base(n):
    if n % 4 == 2:
        t = n // 4
        return 2 + 4 * t, frames(2, 2, 0, LB22, t), bottom_psi(2 + 4 * t, n, 0)
    t = n // 4 - 1
    return 2 + 4 * t, frames(2, 4, 2, LB24, t), bottom_psi(2 + 4 * t, n, 2)


def rows(h, n, D, psi, k):
    for _ in range(k):
        D, h, psi = ext_rows(h - 1, psi, D), h + 2, psi + 2
    return D


def eff_even_width(m, n):
    if m % 2 == 1:
        return rows(1, n, row0, 0, (m - 1) // 2)
    h, D, psi = even_base(n)
    return rows(h, n, D, psi, (m - h) // 2)


def lean_build(m, n):
    if n % 2 == 0:
        if m % 2 == 1 or n <= m:
            return eff_even_width(m, n)
        D = eff_even_width(n, m)
    else:
        D = eff_even_width(n, m)
    return lambda i, j: D(j, i)


def check_lean_model():
    require(eff(2, 2, LB22) and ringed(2, 2, 0, LB22), "Lean B22")
    require(eff(2, 4, LB24) and ringed(2, 4, 2, LB24), "Lean B24")
    require(eff(5, 5, LB55) and ringed(5, 5, 1, LB55), "Lean B55")
    for n in range(2, 41, 2):
        require(eff(1, n, row0), "Lean row0 n=%d" % n)
        h, D, psi = even_base(n)
        require(2 <= h <= n and h % 2 == 0 and psi % 2 == 0 and eff(h, n, D), "Lean base n=%d" % n)
        require(all(D(h - 1, j) == w(j + psi) for j in range(n)), "Lean bottom row n=%d" % n)
    for m in range(1, 31):
        for n in range(1, 31):
            if m % 2 == 0 or n % 2 == 0:
                require(eff(m, n, lean_build(m, n)), "Lean model %dx%d" % (m, n))
    for k in range(1, 7):
        s = 4 * k + 1
        D = frames(5, 5, 1, LB55, k - 1)
        require(eff(s, s, D) and ringed(s, s, 1, D), "Lean square %d" % s)


def main():
    t0 = time.time()
    # Lemma 1: A_n and its complement are 1,2-efficient in P_n iff n even (n <= 60).
    for n in range(1, 61):
        both = path_12eff(A(n), n) and path_12eff(set(range(1, n + 1)) - A(n), n)
        require(both == (n % 2 == 0), "Lemma 1 at n=%d" % n)
    # Lemma 2 (corner property of w): w(s) != w(s+2) for all s.
    require(all(W[s] != W[(s + 2) % 4] for s in range(4)), "w corner property")
    # Bases.
    for D, m, n, phi in ((B22, 2, 2, 0), (B24, 2, 4, 2), (B55, 5, 5, 1)):
        require(is_12eff(D, m, n) and ring_phase(D, m, n) == phi, "base %dx%d" % (m, n))
    require({j for i, j in B22 if i == 2} == A(2), "B22 bottom row")
    require({j for i, j in B24 if i == 2} == set(range(1, 5)) - A(4), "B24 bottom row")
    # Frame lemma: ringedness and phase preserved, bottom row stays A-type, sets 1,2-efficient.
    for D0, a, b in ((B22, 2, 2), (B24, 2, 4), (B55, 5, 5)):
        D, x, y, phi = set(D0), a, b, ring_phase(D0, a, b)
        for _ in range(8):
            D, x, y = frame(D, x, y), x + 4, y + 4
            require(is_12eff(D, x, y), "frame %dx%d" % (x, y))
            require(ring_phase(D, x, y) == phi, "phase %dx%d" % (x, y))
    for n in range(2, 43, 2):
        h, D = base(n)
        bot = {j for i, j in D if i == h}
        require(h % 2 == 0 and h <= n and bot in (A(n), set(range(1, n + 1)) - A(n)), "base(%d)" % n)
    # Theorem A: every grid with an even side, m, n <= 40.
    cnt = 0
    for m in range(1, 41):
        for n in range(1, 41):
            if m % 2 == 0 or n % 2 == 0:
                require(is_12eff(build(m, n), m, n), "Theorem A at %dx%d" % (m, n))
                cnt += 1
    # Problem 5.10: G_{6,7k+3}, G_{6,7k+5}, k <= 12.
    for k in range(13):
        for n in (7 * k + 3, 7 * k + 5):
            require(is_12eff(build(6, n), 6, n), "Problem 5.10 n=%d" % n)
    # Theorem B: G_{4k+1,4k+1}, k = 1..10.
    D, s = set(B55), 5
    for k in range(1, 11):
        require(is_12eff(D, s, s), "Theorem B at %d" % s)
        D, s = frame(D, s, s), s + 4
    # Remarks: exhaustive non-efficiency (independent search), m <= 11, n <= 40.
    G = {w: efficient_lengths(w, 40) for w in range(1, 12)}
    for w in range(1, 12):
        for n in range(1, 41):
            if w % 2 == 0 or n % 2 == 0:
                require(n in G[w], "search disagrees with Theorem A at %dx%d" % (w, n))
    require(3 not in G[3] and 5 not in G[3] and 9 not in G[5] and 5 in G[5], "paper's small cases")
    # Conj 7.4 (m = 3+4k) literal: at m=7 it predicts G_{7,11} NOT efficient (true, by search),
    # at m=11 it predicts G_{11,7} efficient; but G_{11,7} = G_{7,11} transposed.
    require(11 not in G[7] and 7 not in G[11], "Conj 7.4 inconsistency witness")
    # Conj 7.5 (m = 5+4k), k=0 literal: G_{5,n} efficient iff n != 5. False: G_{5,5} efficient, G_{5,9} not.
    require(5 in G[5] and 9 not in G[5], "Conj 7.5 witness")
    # Observed odd-by-odd rule (evidence only): for odd m <= n, inefficient iff n <= 2m-1 and
    # (m % 4 == 3 or n >= m+4).
    for w in range(1, 12, 2):
        for n in range(w, 41, 2):
            bad = n <= 2 * w - 1 and (w % 4 == 3 or n >= w + 4)
            require((n not in G[w]) == bad, "odd rule at %dx%d" % (w, n))
    # 0-indexed model of the Lean construction, m, n <= 30.
    check_lean_model()
    print("ALL CHECKS PASSED (%d even-side grids, %.1fs)" % (cnt, time.time() - t0))


if __name__ == "__main__":
    main()
