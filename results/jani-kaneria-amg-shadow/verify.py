r"""Absolute mean graceful (AMG) labelings of D_m(C_3) = K_{m,m,m} (Jani–Kaneria, Utilitas Math. 127, Section 3).

AMG (Kaneria-Chudasama): injective f: V -> {-q..q} (q = |E|) with edge labels ceil(|f(x)-f(y)|/2)
forming {1..q}.  Checks:
  1. explicit AMG labelings of D_2(C_3), D_3(C_3), D_2(C_5), D_3(C_5), D_2(C_7) and of
     Spl_m(C_n) for (m,n) in {(1,3),(2,3),(1,5),(3,5)};
  2. the exhaustive search `search` agrees with brute force on small complete multipartite graphs;
  3. `search` finds no AMG labeling of K_{4,4,4} = D_4(C_3).
Run: python -O -W error verify.py
"""
import itertools
import sys
import time


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def is_amg(f, edges):
    q = len(edges)
    vals = list(f.values())
    if len(set(vals)) != len(vals) or any(abs(v) > q for v in vals):
        return False
    labels = sorted((abs(f[a] - f[b]) + 1) // 2 for a, b in edges)
    return labels == list(range(1, q + 1))


def shadow_edges(m, n):
    return [((i, t), ((i + 1) % n, s)) for i in range(n) for t in range(m) for s in range(m)]


def split_edges(m, n):
    E = [(("u", i), ("u", (i + 1) % n)) for i in range(n)]
    for i in range(n):
        for t in range(m):
            E += [(("c", i, t), ("u", (i - 1) % n)), (("c", i, t), ("u", (i + 1) % n))]
    return E


SHADOW = {  # (m, n): classes listed in cycle order
    (2, 3): [[-12, -4], [5, 7], [9, 12]],
    (3, 3): [[-27, 7, 13], [-25, -23, -20], [-2, 19, 27]],
    (3, 5): [[-45, -33, -21], [-4, 24, 30], [-44, -32, -20], [-9, 39, 45], [-42, -40, -8]],
    (2, 5): [[-20, 20], [-19, 17], [4, -12], [13, 19], [-15, 1]],
}
SHADOW_AFF = {(2, 7): ([-28, -26, -17, 26, -4, -22, -1], [16, 50, -4, -50, 14, -5, 28])}
SPLIT = {  # base values u_0..u_{n-1}, then copies c_i^t (i major)
    (1, 3): ([-9, 9, -3], [[-1], [5], [-6]]),
    (2, 3): ([-15, -13, -6], [[11, 13], [-11, 6], [14, 0]]),
    (1, 5): ([-15, -14, 11, -1, 15], [[-9], [-8], [13], [-6], [-11]]),
    (3, 5): ([-35, -34, -25, -22, -17], [[-2, 27, 33], [2, 30, 28], [11, 35, 1], [34, 22, -4], [-10, 7, -15]]),
}


def search(m, r, want_all=False):
    """All AMG labelings of K_{m,...,m} (r parts) up to class renaming and negation, realising
    labels L = q, q-1, ..., 1 in turn (each by a cross pair with |diff| in {2L-1, 2L})."""
    q = m * m * r * (r - 1) // 2
    vals, cnt, used_v, usedL, sols = [], [0] * r, set(), set(), []

    def new_labels(v, c):
        out = []
        for w, d in vals:
            if d != c:
                L = (abs(v - w) + 1) // 2
                if L in usedL or L in out:
                    return None
                out.append(L)
        return out

    def window(c, L):
        # every new cross label must be <= L (all larger ones are used): |v - w| <= 2L
        lo, hi = -q, q
        for w, d in vals:
            if d != c:
                lo, hi = max(lo, w - 2 * L), min(hi, w + 2 * L)
        return lo, hi

    def push(v, c, nl):
        vals.append((v, c)); used_v.add(v); cnt[c] += 1; usedL.update(nl)

    def pop(v, c, nl):
        vals.pop(); used_v.discard(v); cnt[c] -= 1; usedL.difference_update(nl)

    def rec(L):
        while L >= 1 and L in usedL:
            L -= 1
        if L == 0:
            if len(vals) == m * r:
                sols.append(sorted(vals, key=lambda t: (t[1], t[0])))
                return not want_all
            return False
        if len(vals) == m * r:
            return False
        fe = next((c for c in range(r) if cnt[c] == 0), r)
        open_ok = [cnt[c] < m and (cnt[c] > 0 or c == fe) for c in range(r)]
        cands = set()
        for w, d in vals:
            for D in (2 * L - 1, 2 * L):
                for v in (w - D, w + D):
                    if -q <= v <= q and v not in used_v:
                        for c in range(r):
                            if c != d and open_ok[c]:
                                cands.add((v, c))
        win = [window(c, L) for c in range(r)]
        for v, c in sorted(cands):
            if not win[c][0] <= v <= win[c][1]:
                continue
            nl = new_labels(v, c)
            if nl is None or L not in nl:
                continue
            push(v, c, nl)
            if rec(L - 1):
                return True
            pop(v, c, nl)
        if m * r - len(vals) >= 2:
            # pair (v, w = v + D), v in class c, w in class c2; both must lie in their windows
            for c in range(r):
                if not open_ok[c]:
                    continue
                fe2 = next((e for e in range(r) if cnt[e] == 0 and e != c), r)
                for c2 in range(r):
                    if c2 == c or cnt[c2] >= m or (cnt[c2] == 0 and c2 != fe2):
                        continue
                    for D in (2 * L - 1, 2 * L):
                        lo = max(win[c][0], win[c2][0] - D)
                        hi = min(win[c][1], win[c2][1] - D)
                        for v in range(lo, hi + 1):
                            w = v + D
                            if v in used_v or w in used_v:
                                continue
                            nl1 = new_labels(v, c)
                            if nl1 is None:
                                continue
                            push(v, c, nl1)
                            nl2 = new_labels(w, c2)
                            if nl2 is not None and L in nl2:
                                push(w, c2, nl2)
                                if rec(L - 1):
                                    return True
                                pop(w, c2, nl2)
                            pop(v, c, nl1)
        return False

    # L = q needs a cross pair at distance 2q or 2q-1; up to negation it is (-q, q) or (-q, q-1)
    for a, b in ((-q, q), (-q, q - 1)):
        vals[:] = [(a, 0), (b, 1)]; used_v.clear(); used_v.update((a, b))
        cnt[:] = [0] * r; cnt[0] = cnt[1] = 1; usedL.clear(); usedL.add(q)
        if rec(q - 1) and not want_all:
            break
    return sols


def brute(m, r):
    """Brute force, normalised like `search`: the L=q pair is (-q,q) or (-q,q-1)."""
    q = m * m * r * (r - 1) // 2
    found = set()

    def parts(rest):
        if not rest:
            yield []
            return
        for comb in itertools.combinations(rest[1:], m - 1):
            blk = (rest[0],) + comb
            for p in parts([x for x in rest if x not in blk]):
                yield [blk] + p

    for S in itertools.combinations(range(-q, q + 1), m * r):
        if S[0] != -q:
            continue
        for P in parts(list(S)):
            E = [(u, w) for i in range(r) for j in range(i + 1, r) for u in P[i] for w in P[j]]
            if sorted((abs(u - w) + 1) // 2 for u, w in E) != list(range(1, q + 1)):
                continue
            top = min((min(u, w), max(u, w)) for u, w in E if (abs(u - w) + 1) // 2 == q)
            if top in ((-q, q), (-q, q - 1)):
                found.add(frozenset(P))
    return found


def as_partitions(sols):
    out = set()
    for s in sols:
        P = {}
        for v, c in s:
            P.setdefault(c, []).append(v)
        out.add(frozenset(tuple(sorted(b)) for b in P.values()))
    return out


def main():
    t0 = time.time()
    for (m, n), cls in SHADOW.items():
        f = {(i, t): cls[i][t] for i in range(n) for t in range(m)}
        require(is_amg(f, shadow_edges(m, n)), f"D_{m}(C_{n}) witness")
    for (m, n), (a, b) in SHADOW_AFF.items():
        f = {(i, t): a[i] + t * b[i] for i in range(n) for t in range(m)}
        require(is_amg(f, shadow_edges(m, n)), f"D_{m}(C_{n}) affine witness")
    for (m, n), (base, cop) in SPLIT.items():
        f = {("u", i): base[i] for i in range(n)}
        f.update({("c", i, t): cop[i][t] for i in range(n) for t in range(m)})
        require(is_amg(f, split_edges(m, n)), f"Spl_{m}(C_{n}) witness")
    print("witnesses ok", round(time.time() - t0, 2))

    for m, r in ((1, 3), (1, 4), (2, 2), (1, 5)):
        require(brute(m, r) == as_partitions(search(m, r, want_all=True)), f"search vs brute K_{m}^{r}")
    print("search == brute force on K_{1,1,1}, K_{1,1,1,1}, K_{2,2}, K_{1^5}", round(time.time() - t0, 2))

    for m in (2, 3):
        s = search(m, 3)
        require(len(s) == 1, f"search finds K_{m},{m},{m}")
        f = {(c, i): v for i, (v, c) in enumerate(s[0])}
        E = [(a, b) for a in f for b in f if a < b and a[0] != b[0]]
        require(is_amg(f, E), "found labeling valid")
    require(search(4, 3) == [], "K_{4,4,4} has an AMG labeling")
    print("K_{4,4,4} = D_4(C_3): no AMG labeling (exhaustive)", round(time.time() - t0, 2))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
