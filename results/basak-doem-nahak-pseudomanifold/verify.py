r"""Verify counterexamples to Basak-Doem-Nahak, EJGTA 14(1) (2026) 127-137,
Conjectures 1 and 2 (and Theorem 3.1 / Theorem A).

A discrete d-pseudomanifold (Def. 3.1): a finite simple graph in which every
unit link (subgraph induced on N(x)) is a (d-1)-pseudomanifold; a
1-pseudomanifold is a cycle C_n with n >= 4.

Checks:
  1. T6 := thickening of the Mycielski graph M6 is a 2-pseudomanifold and
     contains M6; M6 is not 5-colourable (exhaustive search), so chi(T6) >= 6
     > 5 = 2d+1 = ceil(3(d+1)/2) for d = 2.
  2. T6 + S^0 is a 3-pseudomanifold with chi >= 7 > 6 = ceil(3*4/2).
  3. T6 + C5 is a 4-pseudomanifold with chi >= 9 > 8 = ceil(3*5/2).
  4. T7 (thickened M7) is a 2-pseudomanifold; with Mycielski's theorem
     chi(M7) = 7 > 6 = 2d+2 this refutes Theorem 3.1 at d = 2.
Run: python -O -W error verify.py
"""
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def mycielski_graph(k):
    # M2 = K2; M_{j+1} = Mycielskian(M_j): v_i, shadows u_i joined to the original neighbors of v_i, apex w
    n, E = 2, {(0, 1)}
    for _ in range(k - 2):
        E2 = set(E)
        for a, b in E:
            E2.add((a, n + b))
            E2.add((b, n + a))
        for i in range(n):
            E2.add((n + i, 2 * n))
        n, E = 2 * n + 1, {tuple(sorted(e)) for e in E2}
    return n, E


def adjacency(n, E):
    A = [set() for _ in range(n)]
    for a, b in E:
        require(a != b, "loop")
        A[a].add(b)
        A[b].add(a)
    return A


def faces(n, A):
    # Orientable rotation system: neighbours in increasing order around each vertex.
    nxt = {}
    for v in range(n):
        r = sorted(A[v])
        for i, u in enumerate(r):
            nxt[(v, u)] = r[(i + 1) % len(r)]
    seen, F = set(), []
    for v in range(n):
        for u in sorted(A[v]):
            if (v, u) in seen:
                continue
            walk, d = [], (v, u)
            while d not in seen:
                seen.add(d)
                walk.append(d[0])
                a, b = d
                d = (b, nxt[(b, a)])
            F.append(walk)
    return F


def thicken(n, E):
    """Inside each face walk v_0..v_{k-1} add a ring w_0..w_{k-1} and a centre c:
    w_i ~ v_{i-1}, v_i, w_{i+1}, c."""
    A = adjacency(n, E)
    E2, N = set(E), n
    for walk in faces(n, A):
        k = len(walk)
        w = list(range(N, N + k))
        c = N + k
        N += k + 1
        for i in range(k):
            E2.add((walk[i - 1], w[i]))
            E2.add((walk[i], w[i]))
            E2.add((w[i], w[(i + 1) % k]))
            E2.add((w[i], c))
    return N, {tuple(sorted(e)) for e in E2}


def join(n1, E1, n2, E2):
    E = set(E1) | {(a + n1, b + n1) for a, b in E2}
    E |= {(a, n1 + b) for a in range(n1) for b in range(n2)}
    return n1 + n2, E


def induced(A, S):
    S = sorted(S)
    idx = {v: i for i, v in enumerate(S)}
    return [{idx[u] for u in A[v] if u in idx} for v in S]


def is_pm(A, d):
    """Def. 3.1 of the paper, by recursion on d (base d = 1: cycle C_n, n >= 4)."""
    n = len(A)
    if d == 1:
        if n < 4 or any(len(a) != 2 for a in A):
            return False
        seen, st = {0}, [0]
        while st:
            x = st.pop()
            for y in A[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return len(seen) == n
    if n == 0:
        return False
    return all(is_pm(induced(A, A[v]), d - 1) for v in range(n))


def k_colourable(A, k):
    n = len(A)
    col = [-1] * n

    def pick():
        best, bk = -1, (-1, -1)
        for v in range(n):
            if col[v] < 0:
                key = (len({col[u] for u in A[v] if col[u] >= 0}), len(A[v]))
                if key > bk:
                    bk, best = key, v
        return best

    def rec(used):
        v = pick()
        if v < 0:
            return True
        forb = {col[u] for u in A[v]}
        for c in range(min(used + 1, k)):  # colours introduced in order
            if c not in forb:
                col[v] = c
                if rec(max(used, c + 1)):
                    return True
                col[v] = -1
        return False

    return rec(0)


def proper(A, col):
    return all(col[u] != col[v] for v in range(len(A)) for u in A[v])


def triangle_free(A):
    return all(not (A[a] & A[b]) for a in range(len(A)) for b in A[a])


def main():
    # M6 facts
    n6, E6 = mycielski_graph(6)
    A6 = adjacency(n6, E6)
    require((n6, len(E6)) == (47, 236), "M6 size")
    require(triangle_free(A6), "M6 triangle-free")
    require(min(len(a) for a in A6) >= 2, "M6 min degree")
    require(not k_colourable(A6, 5), "M6 must not be 5-colourable")
    require(k_colourable(A6, 6), "M6 6-colourable")
    print("M6: 47 vertices, 236 edges, triangle-free, chromatic number 6")

    # d = 2
    N, E = thicken(n6, E6)
    T = adjacency(N, E)
    require(all(A6[v] == {u for u in T[v] if u < n6} for v in range(n6)), "M6 subgraph of T6")
    require(is_pm(T, 2), "T6 is a 2-pseudomanifold")
    tri = sum(len(T[a] & T[b]) for a, b in E) // 3
    require((N, len(E), tri) == (522, 2124, 1416), "T6 face counts")
    print("T6: V=%d E=%d F=%d Euler=%d; 2-pseudomanifold; chi >= 6 > 5" % (N, len(E), tri, N - len(E) + tri))
    require(N - len(E) + tri == -186, "Euler characteristic")

    # d = 3: T6 + S^0
    n3, E3 = join(N, E, 2, set())
    require(is_pm(adjacency(n3, E3), 3), "T6+S0 is a 3-pseudomanifold")
    print("T6+S0: V=%d; 3-pseudomanifold; chi >= 6+1 = 7 > 6 = ceil(3*4/2)" % n3)

    # d = 4: T6 + C5
    c5 = {(i, (i + 1) % 5) for i in range(5)}
    n4, E4 = join(N, E, 5, c5)
    require(is_pm(adjacency(n4, E4), 4), "T6+C5 is a 4-pseudomanifold")
    print("T6+C5: V=%d; 4-pseudomanifold; chi >= 6+3 = 9 > 8 = ceil(3*5/2)" % n4)

    # Theorem 3.1 (chi <= 2d+2): T7 contains M7, chi(M7) = 7 (Mycielski)
    n7, E7 = mycielski_graph(7)
    A7 = adjacency(n7, E7)
    require(triangle_free(A7) and min(len(a) for a in A7) >= 2, "M7 shape")
    N7, EE7 = thicken(n7, E7)
    T7 = adjacency(N7, EE7)
    require(all(A7[v] == {u for u in T7[v] if u < n7} for v in range(n7)), "M7 subgraph of T7")
    require(is_pm(T7, 2), "T7 is a 2-pseudomanifold")
    print("T7: V=%d; 2-pseudomanifold containing M7 (chi 7 > 2d+2 = 6)" % N7)

    # Sanity: the Mycielski reduction used for chi(M7) >= 7 maps a proper
    # colouring of M7 to a proper colouring of M6 with one colour fewer.
    col = [-1] * n7
    for v in sorted(range(n7), key=lambda x: -len(A7[x])):
        used = {col[u] for u in A7[v]}
        col[v] = min(c for c in range(n7) if c not in used)
    require(proper(A7, col), "greedy colouring proper")
    apex = 2 * n6
    red = [col[n6 + v] if col[v] == col[apex] else col[v] for v in range(n6)]
    require(proper(A6, red) and col[apex] not in red, "Mycielski reduction")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
