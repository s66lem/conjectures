r"""Verify the Blecher-Knopfmacher sojourn conjecture (CDM 20(2) 2025, pp. 98-108).

V(n,r): Dyck paths of semilength n with exactly r sojourns, first sojourn strictly highest.
W(n,r): Dyck paths of semilength n with at least r+1 sojourns, first sojourn weakly highest.
Claim: V(n,r) = W(n,r) for all n,r >= 1 except (n,r) = (1,1), via the explicit bijection phi.
Paths are strings over {'u','d'}. Uses explicit checks (not assert) so it is valid under python -O.
"""
from functools import lru_cache


def require(cond, msg=""):
    if not cond:
        raise SystemExit(f"FAIL {msg}")


@lru_cache(maxsize=None)
def dyck(n):
    if n == 0:
        return ("",)
    return tuple("u" + a + "d" + b for k in range(n) for a in dyck(k) for b in dyck(n - 1 - k))


def sojourns(p):
    out, h, start = [], 0, 0
    for i, c in enumerate(p):
        h += 1 if c == "u" else -1
        if h == 0:
            out.append(p[start:i + 1])
            start = i + 1
    return out


def height(p):
    h = m = 0
    for c in p:
        h += 1 if c == "u" else -1
        m = max(m, h)
    return m


def in_V(p, r):
    s = sojourns(p)
    return len(s) == r and all(height(t) < height(s[0]) for t in s[1:])


def in_W(p, r):
    s = sojourns(p)
    return len(s) >= r + 1 and all(height(t) <= height(s[0]) for t in s[1:])


def phi(p):
    """V -> W.  p = u Q d E_1..E_{r-1};  Q = A D' B with D' the first sojourn of Q of
    maximal height h = height(Q).  Image: D' (u A d) E_1..E_{r-1} B."""
    s = sojourns(p)
    q = sojourns(s[0][1:-1])
    h = max(map(height, q))
    j = next(i for i, t in enumerate(q) if height(t) == h)
    a, dp, b = "".join(q[:j]), q[j], "".join(q[j + 1:])
    return dp + "u" + a + "d" + "".join(s[1:]) + b


def psi(w, r):
    """Inverse: w = D' S E_1..E_{r-1} B with S = u A d."""
    s = sojourns(w)
    return "u" + "".join(sojourns(s[1][1:-1])) + s[0] + "".join(s[r + 1:]) + "d" + "".join(s[2:r + 1])


def main():
    N_COUNT, N_REF, N_BIJ = 11, 10, 9
    for n in range(1, N_COUNT + 1):
        P = dyck(n)
        for r in range(1, n + 1):
            v = sum(in_V(p, r) for p in P)
            w = sum(in_W(p, r) for p in P)
            require(v == w + (1 if (n, r) == (1, 1) else 0), (n, r, v, w))
    # Paper's printed series (Section 5): V_2 and sum_{i>=3} W_i coefficients.
    require([sum(in_V(p, 2) for p in dyck(n)) for n in range(3, 10)] == [1, 2, 6, 19, 61, 200, 671])
    # Bijection check, refined: first-sojourn height drops by exactly 1.
    for n in range(2, N_BIJ + 1):
        P = dyck(n)
        for r in range(1, n):
            Vs = [p for p in P if in_V(p, r)]
            Ws = {p for p in P if in_W(p, r)}
            img = [phi(p) for p in Vs]
            require(len(set(img)) == len(img) and set(img) == Ws, (n, r))
            for p, w in zip(Vs, img):
                require(psi(w, r) == p)
                require(height(sojourns(w)[0]) == height(sojourns(p)[0]) - 1)
    # Boundary case (n, r) = (1, 1): V = {ud}, W is empty.
    require(sum(in_V(p, 1) for p in dyck(1)) == 1 and sum(in_W(p, 1) for p in dyck(1)) == 0)
    # Height-refined counts V_{h+1}(n, r) = W_h(n, r).
    for n in range(1, N_REF + 1):
        P = dyck(n)
        for r in range(1, n + 1):
            for h in range(1, n):
                v = sum(in_V(p, r) and height(sojourns(p)[0]) == h + 1 for p in P)
                w = sum(in_W(p, r) and height(sojourns(p)[0]) == h for p in P)
                require(v == w, ("refined", n, r, h, v, w))
    print(f"V(n,r)=W(n,r) for n<={N_COUNT} except (1,1); refined counts agree for n<={N_REF}; "
          f"phi bijective for n<={N_BIJ}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
