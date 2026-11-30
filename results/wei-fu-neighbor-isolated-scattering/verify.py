r"""Verifier: counterexample to Wei-Fu, Utilitas Math. 126 (2026) 159-169, Conjecture 2.10.

NIS(G) = max{ i(G - N[S]) - |S| : S subset of V, G - N[S] nonempty, every component a clique }.
Conjecture 2.10 claims NIS(G) >= 2 - floor(sqrt n)  if floor(sqrt n)^2 <= n < floor(sqrt n)*ceil(sqrt n),
                        NIS(G) >= 2 - ceil(sqrt n)   if floor(sqrt n)*ceil(sqrt n) <= n < ceil(sqrt n)^2,
for every connected non-complete graph G of order n.

Checks:
 1. W_q = K_1 + q C_6 (hub joined to q disjoint hexagons): exhaustive NIS over all 2^n subsets
    for q = 1, 2, 3 (n = 7, 13, 19); NIS(W_3) = -3 < -2 = bound(19).
 2. Hexagon lemma (2^6 subsets): T empty => C_6 - N[T] = C_6 (not a cluster graph);
    T nonempty and C_6 - N[T] a cluster graph => #components <= |T| - 1, with equality attained.
 3. Closed form NIS(W_q) = -q via the per-hexagon decomposition for q <= 60, and the set of q where
    -q < bound(6q+1) (all q >= 3 in range).
 4. The Lean statements: hexagon_lemma (no three consecutive survivors => T nonempty, survivors
    pairwise adjacent, a survivor forces |T| >= 2), hexSurv {0,1} = {3,4}, the bound's case split
    and ceil-sqrt characterization, and the unbounded-gap witnesses q = 6(k+1)^2.
Stdlib only; run with  python -O -W error verify.py
"""
from math import isqrt
import sys

def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)

def bound(n):
    """Literal case split; for a perfect square n = f^2 both ranges are empty and both
    formulas equal 2 - f, which is returned (W_q with 6q+1 square is not used as evidence)."""
    f = isqrt(n)
    c = f if f * f == n else f + 1
    if f == c:
        return 2 - f
    if f * f <= n < f * c:
        return 2 - f
    require(f * c <= n < c * c, "bound case split")
    return 2 - c

def wheel_windmill(q):
    """Vertex 0 = hub; hexagon j uses vertices 1+6j .. 6+6j in cyclic order."""
    n = 6 * q + 1
    adj = [0] * n
    def edge(a, b):
        adj[a] |= 1 << b; adj[b] |= 1 << a
    for j in range(q):
        base = 1 + 6 * j
        for t in range(6):
            edge(base + t, base + (t + 1) % 6)
            edge(0, base + t)
    return n, adj

def cluster_components(R, closed):
    """Return #components of G[R] if G[R] is a disjoint union of cliques, else None."""
    seen = 0
    comps = 0
    r = R
    while r:
        v = (r & -r).bit_length() - 1
        r &= r - 1
        if seen >> v & 1:
            continue
        block = closed[v] & R
        for u in range(len(closed)):
            if block >> u & 1 and closed[u] & R != block:
                return None
        seen |= block
        comps += 1
    return comps

def nis_exhaustive(n, adj):
    closed = [adj[v] | (1 << v) for v in range(n)]
    full = (1 << n) - 1
    N = [0] * (1 << n)
    pc = [0] * (1 << n)
    best = None
    for S in range(1, 1 << n):
        low = S & -S
        rest = S ^ low
        N[S] = N[rest] | closed[low.bit_length() - 1]
        pc[S] = pc[rest] + 1
        R = full & ~N[S]
        if not R:
            continue
        i = cluster_components(R, closed)
        if i is None:
            continue
        val = i - pc[S]
        if best is None or val > best:
            best = val
    return best

def hexagon_lemma():
    closed = [(1 << v) | (1 << ((v + 1) % 6)) | (1 << ((v - 1) % 6)) for v in range(6)]
    require(cluster_components(63, closed) is None, "C6 itself is not a cluster graph")
    best = {}
    for T in range(1, 64):
        Nt = 0
        for v in range(6):
            if T >> v & 1:
                Nt |= closed[v]
        R = 63 & ~Nt
        i = cluster_components(R, closed) if R else 0
        if i is None:
            continue
        t = bin(T).count("1")
        require(i <= t - 1, f"hexagon lemma fails for T={T:06b}")
        best[t] = max(best.get(t, -1), i - t)
    require(best.get(2) == -1, "value -1 attained with |T| = 2 (T = two adjacent vertices)")
    return max(best.values())

def nis_windmill_formula(q):
    """Exact NIS(W_q) from the decomposition: hub in S kills everything; otherwise every hexagon
    needs T_j nonempty (else C_6 survives), the hub is then killed, and leftover components are
    per-hexagon, each hexagon contributing at most |T_j| - 1, with -1 attained."""
    return q * hexagon_lemma()

def lean_hexagon_lemma():
    """The exact form of `hexagon_lemma` in the Lean file, over all 64 subsets T of Z/6."""
    adj = lambda x, y: (y - x) % 6 in (1, 5)
    for T in range(64):
        t = [T >> v & 1 for v in range(6)]
        R = [x for x in range(6) if not t[x] and not t[(x - 1) % 6] and not t[(x + 1) % 6]]
        if any(x in R and (x + 1) % 6 in R and (x + 2) % 6 in R for x in range(6)):
            continue
        require(T != 0, "T nonempty")
        require(all(adj(x, y) for x in R for y in R if x != y), "survivors pairwise adjacent")
        require(not R or sum(t) >= 2, "a survivor forces |T| >= 2")
    S01 = [x for x in range(6) if all(v not in (0, 1) for v in (x, (x - 1) % 6, (x + 1) % 6))]
    require(S01 == [3, 4], "hexSurv {0,1} = {3,4}")

def ceil_sqrt(n):
    f = isqrt(n)
    return f if f * f == n else f + 1

def lean_bound_checks():
    for n in range(1, 5000):
        f, c = isqrt(n), ceil_sqrt(n)
        require((c - 1) ** 2 < n <= c * c, "ceilSqrt is the ceiling of sqrt")
        require(all((c <= m) == (n <= m * m) for m in range(c + 3)), "ceilSqrt_le_iff")
        lean = 2 - f if (f * f <= n < f * c) else 2 - c
        require(lean == bound(n), "Lean conjBound agrees with the case split")
        require(2 - c <= lean, "conjBound_ge")
    for k in range(40):
        q = 6 * (k + 1) * (k + 1)
        require(q >= 3 and -q + k <= bound(6 * q + 1), "W_gap_unbounded witness")

def main():
    for q in (1, 2, 3):
        n, adj = wheel_windmill(q)
        require(all(bin(adj[v]).count("1") < n - 1 for v in range(1, n)), "non-complete")
        val = nis_exhaustive(n, adj)
        require(val == -q, f"NIS(W_{q}) = {val}, expected {-q}")
        require(nis_windmill_formula(q) == val, "formula agrees with exhaustive search")
        print(f"W_{q}: n={n}  NIS={val} (exhaustive over 2^{n} subsets)  conjectured bound={bound(n)}")
    n19 = 19
    require(bound(n19) == -2, "bound(19) = 2 - floor(sqrt 19) = -2  (16 <= 19 < 20)")
    require(-3 < bound(n19), "NIS(W_3) = -3 < -2: Conjecture 2.10 fails")
    ce = [q for q in range(1, 61) if nis_windmill_formula(q) < bound(6 * q + 1)]
    require(ce == list(range(3, 61)), f"counterexample range {ce[:5]}...")
    gaps = [bound(6 * q + 1) - (-q) for q in (3, 10, 30, 60)]
    print("W_q is a counterexample for every q in 3..60; bound - NIS at q=3,10,30,60:", gaps)
    lean_hexagon_lemma()
    lean_bound_checks()
    print("Lean hexagon_lemma, hexSurv {0,1} = {3,4}, conjBound/ceilSqrt and gap witnesses: OK")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
