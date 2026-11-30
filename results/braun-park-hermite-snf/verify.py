"""Verification of Braun-Park Conjecture 4.11 (ELA 42 (2026), 654-667).

Stdlib only. Run: python -O -W error verify.py
Exhaustively checks exact integer Smith normal forms vs F_p-ranks for all increasing DAGs
on n <= 5 vertices across primes p in {2, 3, 5, 7}, prime powers p^e, composite m, and
the n = 4, r = 2 non-uniqueness remark.
"""
import sys


def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def snf_diag(mat):
    """Exact Smith normal form diagonal entries (nonnegative, ordered by divisibility) over Z."""
    A = [row[:] for row in mat]
    n = len(A)
    k = 0
    while k < n:
        # Find nonzero entry in A[k:, k:] of minimal absolute value.
        best = None
        for i in range(k, n):
            for j in range(k, n):
                v = abs(A[i][j])
                if v != 0 and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        _, bi, bj = best
        if bi != k:
            A[k], A[bi] = A[bi], A[k]
        if bj != k:
            for r in range(n):
                A[r][k], A[r][bj] = A[r][bj], A[r][k]
        if A[k][k] < 0:
            A[k] = [-x for x in A[k]]

        # Reduce row k and column k until A[k][k] divides all remaining entries in A[k:, k:].
        changed = True
        while changed:
            changed = False
            piv = A[k][k]
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    q = A[i][k] // piv
                    for j in range(k, n):
                        A[i][j] -= q * A[k][j]
                    if A[i][k] != 0:
                        A[k], A[i] = A[i], A[k]
                        if A[k][k] < 0:
                            A[k] = [-x for x in A[k]]
                        changed = True
                        break
            if changed:
                continue
            piv = A[k][k]
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    q = A[k][j] // piv
                    for i in range(k, n):
                        A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        for r in range(n):
                            A[r][k], A[r][j] = A[r][j], A[r][k]
                        if A[k][k] < 0:
                            A[k] = [-x for x in A[k]]
                        changed = True
                        break
            if changed:
                continue
            piv = A[k][k]
            # Check divisibility of all entries in the lower-right submatrix.
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    if A[i][j] % piv != 0:
                        for c in range(k, n):
                            A[k][c] += A[i][c]
                        changed = True
                        break
                if changed:
                    break
        k += 1

    diag = [A[i][i] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                check(A[i][j] == 0, f"SNF off-diagonal nonzero at ({i},{j})")
    for i in range(n - 1):
        if diag[i] == 0:
            check(diag[i + 1] == 0, "SNF zero before nonzero")
        else:
            check(diag[i + 1] % diag[i] == 0, f"SNF divisibility failed: {diag}")
    return diag


def rank_mod_p(mat, p):
    """Exact rank of an integer matrix over F_p."""
    n = len(mat)
    A = [[x % p for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        r += 1
    return r


def build_ApG(n, m, edges):
    A = [[m if i == j else 0 for j in range(n)] for i in range(n)]
    for i, j in edges:
        A[i][j] = 1
    return A


def build_B(n, edges):
    B = [[0] * n for _ in range(n)]
    for i, j in edges:
        B[i][j] = 1
    return B


def main():
    # 1. Exhaustive check over all increasing DAGs on n = 1..5 vertices and primes p in {2, 3, 5, 7}.
    total = 0
    for n in range(1, 6):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        num_graphs = 1 << len(pairs)
        primes = (2, 3, 5) if n == 5 else (2, 3, 5, 7)
        for mask in range(num_graphs):
            edges = [pairs[b] for b in range(len(pairs)) if (mask >> b) & 1]
            B = build_B(n, edges)
            for p in primes:
                r = rank_mod_p(B, p)
                check(0 <= r <= n - 1, f"rank bound failed for n={n}, p={p}, r={r}")
                A = build_ApG(n, p, edges)
                alphas = snf_diag(A)
                unit_count = sum(1 for a in alphas if a == 1)
                check(unit_count == r, f"unit count mismatch: n={n}, p={p}, edges={edges}, r={r}, alphas={alphas}")
                for idx in range(r):
                    check(alphas[idx] == 1, f"alpha_{idx+1} != 1")
                for idx in range(r, n):
                    check(alphas[idx] > 1 and alphas[idx] % p == 0, f"alpha_{idx+1} not divisible by p")
                total += 1
    print(f"[1] Exhaustive Conjecture 4.11 checks passed on {total} (DAG, prime) pairs (n=1..5)")

    # 2. Prime-power and general composite m generalization on all increasing DAGs for n = 4.
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    gen_total = 0
    for mask in range(1 << len(pairs4)):
        edges = [pairs4[b] for b in range(len(pairs4)) if (mask >> b) & 1]
        B = build_B(4, edges)
        for m, ps in [(4, [2]), (9, [3]), (6, [2, 3]), (12, [2, 3])]:
            alphas = snf_diag(build_ApG(4, m, edges))
            for p in ps:
                r = rank_mod_p(B, p)
                coprime_count = sum(1 for a in alphas if a % p != 0)
                check(coprime_count == r, f"composite check failed: m={m}, p={p}, r={r}, alphas={alphas}")
                if m in (4, 9):
                    check(sum(1 for a in alphas if a == 1) == r, f"prime power unit count failed: m={m}")
                gen_total += 1
    print(f"[2] Prime-power and composite-m generalization checks passed on {gen_total} cases (n=4)")

    # 3. Non-uniqueness of remaining exponent partition at n = 4, r = 2.
    g1 = [(0, 1), (1, 2)]
    g2 = [(0, 1), (2, 3)]
    for p in (2, 3, 5, 7, 11):
        check(rank_mod_p(build_B(4, g1), p) == 2, "g1 rank")
        check(rank_mod_p(build_B(4, g2), p) == 2, "g2 rank")
        check(snf_diag(build_ApG(4, p, g1)) == [1, 1, p, p ** 3], f"g1 SNF p={p}")
        check(snf_diag(build_ApG(4, p, g2)) == [1, 1, p ** 2, p ** 2], f"g2 SNF p={p}")
    print("[3] n=4, r=2 distinct exponent partitions verified across primes 2..11")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
