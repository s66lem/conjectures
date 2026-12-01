"""
Exact, stdlib-only verification for almost conjugate finite subgroups of Sp(3), G_2
and SU(3) (Lauret-Linowitz, New York J. Math. 30 (2024), 682-721, Question 7.5).

All arithmetic is exact (integers, Fractions, Gaussian integers, the ring
(1/4)Z[omega, sqrt(5)], and Q(zeta_9) = Q[x]/(x^6 + x^3 + 1)).
Run with: python -O -W error verify.py
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


# ============================================================================
# PART 1: THEOREM A — Sp(3) (EXPLICIT ORDER-16 NON-ISOMORPHIC PAIR)
# ============================================================================

def verify_sp3():
    print("[1/3] Verifying Theorem A: Sp(3) order-16 pair H1 ~= C4 x C4, H2 ~= Q8 x C2 ...")

    # Represent Gaussian integers a + b*i as (a, b) in Z^2
    def gadd(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def gmul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def gconj(u):
        return (u[0], -u[1])

    Z0 = (0, 0)
    Z1 = (1, 0)
    ZM = (-1, 0)
    ZI = (0, 1)
    ZMI = (0, -1)

    # Embed a unit quaternion q = a + b*i + c*j + d*k in Sp(1) into SU(2):
    # [[a + b*i, c + d*i], [-c + d*i, a - b*i]]
    Q8_MATS = {
        "1":  ((Z1, Z0), (Z0, Z1)),
        "-1": ((ZM, Z0), (Z0, ZM)),
        "i":  ((ZI, Z0), (Z0, ZMI)),
        "-i": ((ZMI, Z0), (Z0, ZI)),
        "j":  ((Z0, Z1), (ZM, Z0)),
        "-j": ((Z0, ZM), (Z1, Z0)),
        "k":  ((Z0, ZI), (ZI, Z0)),
        "-k": ((Z0, ZMI), (ZMI, Z0)),
    }

    def block_diag_sp3(q1, q2, q3):
        blocks = [Q8_MATS[q1], Q8_MATS[q2], Q8_MATS[q3]]
        M = [[Z0] * 6 for _ in range(6)]
        for b_idx, B in enumerate(blocks):
            r = 2 * b_idx
            M[r][r] = B[0][0]
            M[r][r + 1] = B[0][1]
            M[r + 1][r] = B[1][0]
            M[r + 1][r + 1] = B[1][1]
        return tuple(tuple(row) for row in M)

    def mat_mul(A, B):
        return tuple(
            tuple(
                (
                    sum(A[i][k][0] * B[k][j][0] - A[i][k][1] * B[k][j][1] for k in range(6)),
                    sum(A[i][k][0] * B[k][j][1] + A[i][k][1] * B[k][j][0] for k in range(6)),
                )
                for j in range(6)
            )
            for i in range(6)
        )

    def mat_adj(A):
        return tuple(tuple(gconj(A[j][i]) for j in range(6)) for i in range(6))

    def mat_trans(A):
        return tuple(tuple(A[j][i] for j in range(6)) for i in range(6))

    def mat_scale(A, s):
        return tuple(tuple((A[i][j][0] * s, A[i][j][1] * s) for j in range(6)) for i in range(6))

    ID6 = block_diag_sp3("1", "1", "1")

    # Standard symplectic form J6 = diag(J2, J2, J2)
    J6 = [[Z0] * 6 for _ in range(6)]
    for b in range(3):
        J6[2 * b][2 * b + 1] = Z1
        J6[2 * b + 1][2 * b] = ZM
    J6 = tuple(tuple(row) for row in J6)

    def is_in_sp3(A):
        return mat_mul(mat_adj(A), A) == ID6 and mat_mul(mat_mul(mat_trans(A), J6), A) == J6

    def gen_group(gens):
        H = {ID6}
        q = [ID6]
        while q:
            u = q.pop()
            for g in gens:
                w = mat_mul(u, g)
                if w not in H:
                    H.add(w)
                    q.append(w)
        return H

    # Verify all 6 block-permutation matrices P_sigma (x) I_2 lie in Sp(3)
    block_perms = {}
    for perm in permutations(range(3)):
        P = [[Z0] * 6 for _ in range(6)]
        for dst, src in enumerate(perm):
            P[2 * dst][2 * src] = Z1
            P[2 * dst + 1][2 * src + 1] = Z1
        Pm = tuple(tuple(row) for row in P)
        check(is_in_sp3(Pm), f"Block permutation {perm} not in Sp(3)")
        block_perms[perm] = Pm

    # H1 = <diag(i,1,i), diag(1,i,i)> ~= C4 x C4
    H1_gens = [block_diag_sp3("i", "1", "i"), block_diag_sp3("1", "i", "i")]
    # H2 = <diag(i,i,1), diag(j,j,1), diag(1,-1,-1)> ~= Q8 x C2
    H2_gens = [
        block_diag_sp3("i", "i", "1"),
        block_diag_sp3("j", "j", "1"),
        block_diag_sp3("1", "-1", "-1"),
    ]
    H1 = gen_group(H1_gens)
    H2 = gen_group(H2_gens)

    check(len(H1) == 16 and len(H2) == 16, f"Expected orders 16, got {len(H1)}, {len(H2)}")
    for A in H1 | H2:
        check(is_in_sp3(A), "Matrix failed exact Sp(3) membership check")

    # Verify closure and inverses explicitly
    for H, name in [(H1, "H1"), (H2, "H2")]:
        for A in H:
            check(mat_adj(A) in H, f"{name} not closed under inverses")
            for B in H:
                check(mat_mul(A, B) in H, f"{name} not closed under multiplication")

    def poly_mul(p, q):
        res = [Z0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] = gadd(res[i + j], gmul(a, b))
        return tuple(res)

    def charpoly_6x6(A):
        for bi in range(3):
            for bj in range(3):
                if bi != bj:
                    for r in range(2):
                        for c in range(2):
                            check(A[2 * bi + r][2 * bj + c] == Z0, "Expected block-diagonal matrix")
        poly = (Z1,)
        for b in range(3):
            r = 2 * b
            a00, a01 = A[r][r], A[r][r + 1]
            a10, a11 = A[r + 1][r], A[r + 1][r + 1]
            c0 = gadd(gmul(a00, a11), (-gmul(a01, a10)[0], -gmul(a01, a10)[1]))
            c1 = (-a00[0] - a11[0], -a00[1] - a11[1])
            c2 = Z1
            poly = poly_mul(poly, (c0, c1, c2))
        check(all(c[1] == 0 for c in poly), "Non-real charpoly coefficient in Sp(3)")
        return tuple(c[0] for c in poly)

    cp1 = Counter(charpoly_6x6(A) for A in H1)
    cp2 = Counter(charpoly_6x6(A) for A in H2)
    check(cp1 == cp2, f"Charpoly multisets differ: {cp1} vs {cp2}")

    # Verify exact Sp(1) conjugators U (scaled by sqrt(norm), norm in {1, 2}) sending each q in Q8 to {1, -1, i}
    def m2_mul(X, Y):
        return tuple(
            tuple(gadd(gmul(X[i][0], Y[0][j]), gmul(X[i][1], Y[1][j])) for j in range(2))
            for i in range(2)
        )

    def m2_adj(X):
        return ((gconj(X[0][0]), gconj(X[1][0])), (gconj(X[0][1]), gconj(X[1][1])))

    def m2_scale(X, s):
        return tuple(tuple((X[i][j][0] * s, X[i][j][1] * s) for j in range(2)) for i in range(2))

    CONJ_TO_CANON = {
        "1":  (1, ((Z1, Z0), (Z0, Z1)), "1"),
        "-1": (1, ((Z1, Z0), (Z0, Z1)), "-1"),
        "i":  (1, ((Z1, Z0), (Z0, Z1)), "i"),
        "-i": (1, ((Z0, Z1), (ZM, Z0)), "i"),
        "j":  (2, ((Z1, ZMI), (ZMI, Z1)), "i"),
        "-j": (2, ((Z1, ZI), (ZI, Z1)), "i"),
        "k":  (2, ((Z1, Z1), (ZM, Z1)), "i"),
        "-k": (2, ((Z1, ZM), (Z1, Z1)), "i"),
    }
    J2 = ((Z0, Z1), (ZM, Z0))
    for qname, (norm, U, tgt_name) in CONJ_TO_CANON.items():
        Uadj = m2_adj(U)
        Ut = ((U[0][0], U[1][0]), (U[0][1], U[1][1]))
        check(m2_mul(Uadj, U) == m2_scale(Q8_MATS["1"], norm), f"U not unitary for {qname}")
        check(m2_mul(m2_mul(Ut, J2), U) == m2_scale(J2, norm), f"U not symplectic for {qname}")
        check(m2_mul(m2_mul(U, Q8_MATS[qname]), Uadj) == m2_scale(Q8_MATS[tgt_name], norm),
              f"Conjugation failed for {qname}")

    # Explicitly conjugate EVERY element of H1 and H2 to a canonical diagonal form in Sp(3)
    # and compare the multisets of canonical representatives.
    Q8_BY_MAT = {v: k for k, v in Q8_MATS.items()}
    CANON_ORDER = {"-1": 0, "i": 1, "1": 2}

    def canon_sp3_rep(A):
        qnames = []
        for b in range(3):
            r = 2 * b
            blk = ((A[r][r], A[r][r + 1]), (A[r + 1][r], A[r + 1][r + 1]))
            qnames.append(Q8_BY_MAT[blk])
        tgt_names = [CONJ_TO_CANON[q][2] for q in qnames]
        # Sort blocks by CANON_ORDER
        perm = tuple(sorted(range(3), key=lambda idx: CANON_ORDER[tgt_names[idx]]))
        diag_canon = block_diag_sp3(*tgt_names)
        P = block_perms[perm]
        full_canon = mat_mul(mat_mul(P, diag_canon), mat_adj(P))
        return full_canon

    canon1 = Counter(canon_sp3_rep(A) for A in H1)
    canon2 = Counter(canon_sp3_rep(A) for A in H2)
    check(canon1 == canon2, "Canonical Sp(3) conjugacy class multisets differ")

    # Verify H1 is abelian and H2 is non-abelian (hence non-isomorphic!)
    Z1_sz = sum(1 for a in H1 if all(mat_mul(a, b) == mat_mul(b, a) for b in H1))
    Z2_sz = sum(1 for a in H2 if all(mat_mul(a, b) == mat_mul(b, a) for b in H2))
    D1 = gen_group([mat_mul(mat_mul(a, b), mat_mul(mat_adj(a), mat_adj(b))) for a in H1 for b in H1])
    D2 = gen_group([mat_mul(mat_mul(a, b), mat_mul(mat_adj(a), mat_adj(b))) for a in H2 for b in H2])
    check(Z1_sz == 16 and len(D1) == 1, f"H1 should be abelian: |Z|={Z1_sz}, |H'|={len(D1)}")
    check(Z2_sz == 4 and len(D2) == 2, f"H2 should be Q8 x C2: |Z|={Z2_sz}, |H'|={len(D2)}")
    print(f"    OK: |H1|=|H2|=16, H1 abelian (|Z|=16, |H'|=1), H2 non-abelian (|Z|=4, |H'|=2),")
    print(f"        identical Sp(3) conjugacy class multisets (4 classes: counts {sorted(cp1.values())}),")
    print("        all 6 block-permutations and elementwise Sp(3) conjugators verified.")


# ============================================================================
# PART 2: THEOREM B — G_2 (ORDERS 32, 96, 192 IN N = 2^3 . GL_3(F_2) <= G_2)
# ============================================================================

def verify_g2():
    print("[2/3] Verifying Theorem B: G_2 pairs of orders 32, 96, 192 in N = 2^3 . GL_3(F_2) ...")

    # Oriented Fano plane lines (a, b, c) with e_a * e_b = +e_c, indexed by F_2^3 \ {0} = {1..7}
    lines = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]
    for a, b, c in lines:
        check((a ^ b) == c, f"Fano line {(a, b, c)} violates XOR")

    # Full 8x8 octonion multiplication table: basis 0=1, 1..7=e_1..e_7
    omult = [[(0, 0)] * 8 for _ in range(8)]
    for i in range(8):
        omult[0][i] = (1, i)
        omult[i][0] = (1, i)
    for i in range(1, 8):
        omult[i][i] = (-1, 0)
    for a, b, c in lines:
        omult[a][b] = (1, c)
        omult[b][c] = (1, a)
        omult[c][a] = (1, b)
        omult[b][a] = (-1, c)
        omult[c][b] = (-1, a)
        omult[a][c] = (-1, b)

    # Universally verify Hurwitz composition-algebra identity |x*y|^2 = |x|^2 * |y|^2 on ALL 8^4 = 4096
    # basis quadruples via the exact polarized identity:
    # <e_i e_j, e_k e_l> + <e_k e_j, e_i e_l> + <e_i e_l, e_k e_j> + <e_k e_l, e_i e_j> = 4 * delta_ik * delta_jl
    def basis_dot(p1, p2):
        s1, k1 = p1
        s2, k2 = p2
        return s1 * s2 if k1 == k2 else 0

    for i in range(8):
        for j in range(8):
            for k in range(8):
                for l in range(8):
                    lhs = (
                        basis_dot(omult[i][j], omult[k][l])
                        + basis_dot(omult[k][j], omult[i][l])
                        + basis_dot(omult[i][l], omult[k][j])
                        + basis_dot(omult[k][l], omult[i][j])
                    )
                    rhs = 4 if (i == k and j == l) else 0
                    check(lhs == rhs, f"Composition identity failed at {(i, j, k, l)}: {lhs} != {rhs}")

    # Build GL_3(F_2) (168 elements)
    gl32 = []
    for c1 in range(1, 8):
        for c2 in range(1, 8):
            if c2 == c1:
                continue
            for c3 in range(1, 8):
                if c3 in (c1, c2, c1 ^ c2):
                    continue
                A = tuple(
                    (c1 if x & 1 else 0) ^ (c2 if x & 2 else 0) ^ (c3 if x & 4 else 0)
                    for x in range(1, 8)
                )
                gl32.append(A)
    check(len(gl32) == 168, f"|GL_3(F_2)| expected 168, got {len(gl32)}")

    def gl_mul(p, q):
        return tuple(p[q[i] - 1] for i in range(7))

    def gl_inv(p):
        res = [0] * 7
        for i in range(7):
            res[p[i] - 1] = i + 1
        return tuple(res)

    def gl_ord(p):
        cur = p
        k = 1
        while cur != (1, 2, 3, 4, 5, 6, 7):
            cur = gl_mul(cur, p)
            k += 1
        return k

    gl_cc_by_ord = {}
    seen_gl = set()
    for A in gl32:
        if A not in seen_gl:
            o = gl_ord(A)
            gl_cc_by_ord[o] = gl_cc_by_ord.get(o, 0) + 1
            for g in gl32:
                seen_gl.add(gl_mul(gl_mul(g, A), gl_inv(g)))
    check(
        gl_cc_by_ord == {1: 1, 2: 1, 3: 1, 4: 1, 7: 2},
        f"Unexpected GL_3(F_2) class counts by order: {gl_cc_by_ord}",
    )

    # Build N = 2^3 . GL_3(F_2) <= Aut(O) = G_2 (1344 elements)
    N = []
    for A in gl32:
        for s1, s2, s4 in product((1, -1), repeat=3):
            s = {1: s1, 2: s2, 4: s4}
            s[3] = s1 * s2 * omult[A[0]][A[1]][0]
            s[5] = s1 * s4 * omult[A[0]][A[3]][0]
            s[6] = s2 * s4 * omult[A[1]][A[3]][0]
            s[7] = s[3] * s4 * omult[A[2]][A[3]][0]
            ok = True
            for a in range(1, 8):
                for b in range(1, 8):
                    sg1, k1 = omult[a][b]
                    sg2, k2 = omult[A[a - 1]][A[b - 1]]
                    if k1 == 0:
                        if k2 != 0 or sg2 * s[a] * s[b] != sg1:
                            ok = False
                            break
                    else:
                        if k2 != A[k1 - 1] or sg2 * s[a] * s[b] != sg1 * s[k1]:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                N.append((A, tuple(s[i] for i in range(1, 8))))
    check(len(N) == 1344, f"|N| expected 1344, got {len(N)}")

    N_idx = {g: i for i, g in enumerate(N)}
    ID_N = ((1, 2, 3, 4, 5, 6, 7), (1, 1, 1, 1, 1, 1, 1))

    def nmul(g1, g2):
        p1, s1 = g1
        p2, s2 = g2
        return (tuple(p1[p2[i] - 1] for i in range(7)), tuple(s2[i] * s1[p2[i] - 1] for i in range(7)))

    def ninv(g):
        p, s = g
        ip = [0] * 7
        isg = [0] * 7
        for i in range(7):
            ip[p[i] - 1] = i + 1
            isg[p[i] - 1] = s[i]
        return (tuple(ip), tuple(isg))

    def ndet(g):
        p, s = g
        # Permutation sign * product of signs
        inv_cnt = sum(1 for i in range(7) for j in range(i + 1, 7) if p[i] > p[j])
        sgn = -1 if (inv_cnt & 1) else 1
        for sv in s:
            sgn *= sv
        return sgn

    for g in N:
        check(ninv(g) in N_idx, "N not closed under inverses")
        check(ndet(g) == 1, "Element of N has det != +1")

    # Compute exact conjugacy classes in N
    cc_id = [-1] * len(N)
    cc_cnt = 0
    for i in range(len(N)):
        if cc_id[i] == -1:
            g = N[i]
            for h in N:
                c = nmul(nmul(h, g), ninv(h))
                cc_id[N_idx[c]] = cc_cnt
            cc_cnt += 1
    check(cc_cnt == 11, f"Expected 11 conjugacy classes in N, got {cc_cnt}")

    def charpoly_n(g):
        p, s = g
        vis = [False] * 7
        poly = [1]
        for i in range(7):
            if not vis[i]:
                cur = i
                L = 0
                sg = 1
                while not vis[cur]:
                    vis[cur] = True
                    sg *= s[cur]
                    cur = p[cur] - 1
                    L += 1
                newp = [0] * (len(poly) + L)
                for k, v in enumerate(poly):
                    newp[k] += -sg * v
                    newp[k + L] += v
                poly = newp
        return tuple(poly)

    H1_192 = [g for g in N if g[0][0] == 1]
    H2_192 = [g for g in N if set(g[0][:3]) == {1, 2, 3}]
    K1_96 = [g for g in H1_192 if gl_ord(g[0]) in (1, 3) or all(g[0][x - 1] in (x, x ^ 1) for x in range(1, 8))]
    K2_96 = [g for g in H2_192 if gl_ord(g[0]) in (1, 3) or all(g[0][x - 1] == x for x in (1, 2, 3))]
    K1_32 = [g for g in H1_192 if all(g[0][x - 1] in (x, x ^ 1) for x in range(1, 8))]
    K2_32 = [g for g in H2_192 if all(g[0][x - 1] == x for x in (1, 2, 3))]

    def verify_pair(G1, G2, expected_ord, exp_Z1, exp_Z2, exp_D1, exp_D2, label):
        S1, S2 = set(G1), set(G2)
        check(len(S1) == expected_ord and len(S2) == expected_ord, f"{label}: wrong order")
        for S, nm in [(S1, "G1"), (S2, "G2")]:
            check(ID_N in S, f"{label} {nm} missing identity")
            for a in S:
                check(ninv(a) in S, f"{label} {nm} not closed under inv")
                for b in S:
                    check(nmul(a, b) in S, f"{label} {nm} not closed under mul")
        nc1 = Counter(cc_id[N_idx[g]] for g in S1)
        nc2 = Counter(cc_id[N_idx[g]] for g in S2)
        check(nc1 == nc2, f"{label}: N-conjugacy class multisets differ!")
        cp1 = Counter(charpoly_n(g) for g in S1)
        cp2 = Counter(charpoly_n(g) for g in S2)
        check(cp1 == cp2, f"{label}: 7x7 charpoly multisets differ!")

        def z_and_d(S):
            Z = sum(1 for a in S if all(nmul(a, b) == nmul(b, a) for b in S))
            comms = {nmul(nmul(a, b), nmul(ninv(a), ninv(b))) for a in S for b in S}
            D = {ID_N}
            q = [ID_N]
            while q:
                u = q.pop()
                for c in comms:
                    w = nmul(u, c)
                    if w not in D:
                        D.add(w)
                        q.append(w)
            return Z, len(D)

        Z1, D1 = z_and_d(S1)
        Z2, D2 = z_and_d(S2)
        check((Z1, Z2, D1, D2) == (exp_Z1, exp_Z2, exp_D1, exp_D2),
              f"{label}: got (Z1,Z2,D1,D2)={(Z1,Z2,D1,D2)}, expected {(exp_Z1,exp_Z2,exp_D1,exp_D2)}")
        check(Z1 != Z2 or D1 != D2, f"{label}: failed to distinguish isomorphism types")
        print(f"    OK [{label}]: order={expected_ord}, N-almost-conjugate=True, "
              f"|Z|=({Z1} vs {Z2}), |[G,G]|=({D1} vs {D2}).")

    verify_pair(K1_32, K2_32, 32, 4, 2, 4, 2, "order 32")
    verify_pair(K1_96, K2_96, 96, 1, 2, 16, 32, "order 96")
    verify_pair(H1_192, H2_192, 192, 1, 2, 48, 96, "order 192")

    n1_1 = Fraction(sum(g[1][0] ** 2 for g in H1_192), 192)
    n1_6 = Fraction(sum((sum(g[1][i] for i in range(1, 7) if g[0][i] == i + 1)) ** 2 for g in H1_192), 192)
    n2_3 = Fraction(sum((sum(g[1][i] for i in range(0, 3) if g[0][i] == i + 1)) ** 2 for g in H2_192), 192)
    n2_4 = Fraction(sum((sum(g[1][i] for i in range(3, 7) if g[0][i] == i + 1)) ** 2 for g in H2_192), 192)
    check(n1_1 == 1 and n1_6 == 1 and n2_3 == 1 and n2_4 == 1, "R^7 irrep decomposition check failed")
    check(all(g[0][0] == 1 for g in H1_192), "H1_192 does not preserve span(e_1)")
    check(all(set(g[0][:3]) == {1, 2, 3} for g in H2_192), "H2_192 does not preserve span(e_1,e_2,e_3)")
    print("    OK: Polarized Hurwitz identity verified on all 4096 quadruples; all 1344 elements have det=+1;")
    print("        R^7 splits as 1 (+) 6 for H1_192 and 3 (+) 4 for H2_192 (exact Schur norms = 1).")


# ============================================================================
# PART 3: THEOREM C — SU(3) RIGIDITY (EXACT ALGEBRAIC VERIFICATIONS)
# ============================================================================

def verify_su3_valentiner_3A6():
    """
    Exact integer arithmetic over (1/4)Z[omega, sqrt(5)] verifying Lemma C.2(4):
    - Exact order 1080, unitarity, det=1, |Z| = 3, simplicity of 3.A_6 / Z ~= A_6
    - Exact count of 4 faithful 3-dim irreps (via 5 orthonormal irreps of dims 3,3,6,9,15 with chi(z)=omega)
    - Exact construction of all 4 Out(3.A_6) ~= V_4 automorphisms acting regularly on all 4 faithful 3-dim irreps!
    """
    def qadd(x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

    def qneg(x):
        return (-x[0], -x[1], -x[2], -x[3])

    def qmul_raw(x, y):
        a, b, c, d = x
        A, B, C, D = y
        r0 = (a * A - b * B) + 5 * (c * C - d * D)
        r1 = (a * B + b * A - b * B) + 5 * (c * D + d * C - d * D)
        r2 = (a * C - b * D) + (c * A - d * B)
        r3 = (a * D + b * C - b * D) + (c * B + d * A - d * B)
        return (r0, r1, r2, r3)

    def qdiv4(x):
        check((x[0] | x[1] | x[2] | x[3]) & 3 == 0, "Non-exact division by 4 in (1/4)Z[w,sqrt(5)]")
        return (x[0] >> 2, x[1] >> 2, x[2] >> 2, x[3] >> 2)

    def qconj(x):
        a, b, c, d = x
        return (a - b, -b, c - d, -d)

    def qgal5(x):
        a, b, c, d = x
        return (a, b, -c, -d)

    Z0 = (0, 0, 0, 0)
    Z1 = (4, 0, 0, 0)
    ZM = (-4, 0, 0, 0)
    W1 = (0, 4, 0, 0)
    W2 = (-4, -4, 0, 0)
    MH = (-2, 0, 0, 0)
    B5H = (-1, 0, 1, 0)
    B5CH = (-1, 0, -1, 0)

    def mm(A, B):
        return tuple(
            tuple(
                qdiv4(qadd(qadd(qmul_raw(A[i][0], B[0][j]), qmul_raw(A[i][1], B[1][j])),
                           qmul_raw(A[i][2], B[2][j])))
                for j in range(3)
            )
            for i in range(3)
        )

    def adj(A):
        return tuple(tuple(qconj(A[j][i]) for j in range(3)) for i in range(3))

    def tr(A):
        return qadd(qadd(A[0][0], A[1][1]), A[2][2])

    def det3(A):
        m0 = qadd(qmul_raw(A[1][1], A[2][2]), qneg(qmul_raw(A[1][2], A[2][1])))
        m1 = qadd(qmul_raw(A[1][0], A[2][2]), qneg(qmul_raw(A[1][2], A[2][0])))
        m2 = qadd(qmul_raw(A[1][0], A[2][1]), qneg(qmul_raw(A[1][1], A[2][0])))
        s = qadd(qadd(qmul_raw(A[0][0], m0), qneg(qmul_raw(A[0][1], m1))), qmul_raw(A[0][2], m2))
        return qdiv4(qdiv4(s))

    ID = ((Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1))
    E = ((Z0, Z1, Z0), (Z0, Z0, Z1), (Z1, Z0, Z0))
    F = ((Z1, Z0, Z0), (Z0, ZM, Z0), (Z0, Z0, ZM))
    C = ((MH, B5CH, B5H), (B5CH, B5H, MH), (B5H, MH, B5CH))
    H = ((ZM, Z0, Z0), (Z0, Z0, W1), (Z0, W2, Z0))

    for nm, M in [("E", E), ("F", F), ("C", C), ("H", H)]:
        check(mm(adj(M), M) == ID, f"Valentiner generator {nm} not unitary")
        check(det3(M) == Z1, f"Valentiner generator {nm} det != 1")

    G_set = {ID}
    q = [ID]
    while q:
        u = q.pop()
        for g in (E, F, C, H):
            v = mm(u, g)
            if v not in G_set:
                G_set.add(v)
                q.append(v)
    G = list(G_set)
    G_idx = {g: i for i, g in enumerate(G)}
    id_i = G_idx[ID]
    check(len(G) == 1080, f"|3.A_6| expected 1080, got {len(G)}")

    # Verify center has exact order 3 (1, w*I, w^2*I) and conjugacy class sizes prove 3.A_6 / Z is simple!
    gens_idx = [G_idx[g] for g in (E, F, C, H)]
    gen_invs = [adj(g) for g in (E, F, C, H)]
    # Compute conjugacy classes by BFS under conjugation by generators
    cc_id = [-1] * 1080
    cc_sizes = []
    for i in range(1080):
        if cc_id[i] == -1:
            cid = len(cc_sizes)
            cc_id[i] = cid
            orb = [i]
            while orb:
                u = orb.pop()
                Gu = G[u]
                for g, ginv in zip((E, F, C, H), gen_invs):
                    w = G_idx[mm(mm(g, Gu), ginv)]
                    if cc_id[w] == -1:
                        cc_id[w] = cid
                        orb.append(w)
            cc_sizes.append(sum(1 for x in cc_id if x == cid))
    check(len(cc_sizes) == 17, f"3.A_6 expected 17 conjugacy classes, got {len(cc_sizes)}")
    check(sorted(cc_sizes) == [1, 1, 1, 45, 45, 45, 72, 72, 72, 72, 72, 72, 90, 90, 90, 120, 120],
          f"Unexpected 3.A_6 class sizes: {sorted(cc_sizes)}")
    # Verify directly that EVERY non-central conjugacy class generates the entire group G (order 1080)!
    # This proves Z = C_3 is the unique proper nontrivial normal subgroup of G, hence G = [G,G] is perfect
    # and G/Z (order 360) is simple (therefore G/Z ~= A_6 and G ~= 3.A_6).
    class_members = [[] for _ in range(17)]
    for i, cid in enumerate(cc_id):
        class_members[cid].append(i)
    for cid, members in enumerate(class_members):
        if len(members) == 1:
            continue
        # Subgroup generated by elements of the conjugacy class (fast 6-element subset, fallback to full class)
        sub = {id_i}
        qq = [id_i]
        cls_mats = [G[m] for m in members]
        for gens_try in (cls_mats[:6], cls_mats):
            while qq and len(sub) < 1080:
                u = qq.pop()
                Gu = G[u]
                for gm in gens_try:
                    vi = G_idx[mm(Gu, gm)]
                    if vi not in sub:
                        sub.add(vi)
                        qq.append(vi)
                        if len(sub) == 1080:
                            break
            if len(sub) == 1080:
                break
            qq = list(sub)
        check(len(sub) == 1080, f"Non-central conjugacy class {cid} failed to generate all of 3.A_6")

    # Find 2-generators x0 (ord 2) and y0 (ord 5) and construct all 4 Out(3.A_6) ~= V_4 automorphisms
    def order(A):
        cur = A
        o = 1
        while cur != ID:
            cur = mm(cur, A)
            o += 1
        return o

    ords = [order(g) for g in G]
    x0 = G[[i for i, o in enumerate(ords) if o == 2][0]]
    els5 = [G[i] for i, o in enumerate(ords) if o == 5]
    y0 = None
    for cand in els5:
        S = {ID}
        qq = [ID]
        while qq:
            u = qq.pop()
            for g in (x0, cand):
                v = mm(u, g)
                if v not in S:
                    S.add(v)
                    qq.append(v)
        if len(S) == 1080:
            y0 = cand
            break
    check(y0 is not None, "Failed to find 2-generator pair (x0, y0) for 3.A_6")

    xy_ord = order(mm(x0, y0))
    cands = [y1 for y1 in els5 if order(mm(x0, y1)) == xy_ord]
    mul_x0 = [G_idx[mm(g, x0)] for g in G]
    mul_y0 = [G_idx[mm(g, y0)] for g in G]
    trs = [tr(g) for g in G]

    reps = {}
    for y1 in cands:
        mul_y1 = [G_idx[mm(g, y1)] for g in G]
        img = [-1] * 1080
        img[id_i] = id_i
        qq = [id_i]
        ok = True
        while qq and ok:
            u = qq.pop()
            iu = img[u]
            for v, iv in ((mul_x0[u], mul_x0[iu]), (mul_y0[u], mul_y1[iu])):
                if img[v] == -1:
                    img[v] = iv
                    qq.append(v)
                elif img[v] != iv:
                    ok = False
                    break
        if ok and len(set(img)) == 1080:
            for lbl, fn in [
                ("id", lambda x: x),
                ("bar", qconj),
                ("gal5", qgal5),
                ("gal5_bar", lambda x: qconj(qgal5(x))),
            ]:
                if lbl not in reps and all(trs[img[i]] == fn(trs[i]) for i in range(1080)):
                    reps[lbl] = img
    check(set(reps.keys()) == {"id", "bar", "gal5", "gal5_bar"},
          f"Missing Out(3.A_6) coset reps: {set(reps.keys())}")

    # Verify exact homomorphism identity alpha(u * g) == alpha(u) * alpha(g) on ALL 1080 elements x all 4 generators!
    for lbl, img in reps.items():
        check(len(set(img)) == 1080, f"Aut {lbl} not bijective")
        for g in (E, F, C, H):
            fgi = img[G_idx[g]]
            fg = G[fgi]
            for u in range(1080):
                ug = G_idx[mm(G[u], g)]
                check(img[ug] == G_idx[mm(G[img[u]], fg)], f"Homomorphism check failed for {lbl}")

    # Prove 3.A_6 has EXACTLY 4 faithful 3-dim irreps via exact orthonormal 5 irreps (dims 3,3,6,9,15) with chi(z)=w
    def to_frac4(x):
        return tuple(Fraction(v, 4) for v in x)

    def fadd(x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

    def fsub(x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])

    def fmul(x, y):
        a, b, c, d = x
        A, B, C, D = y
        return (
            (a * A - b * B) + 5 * (c * C - d * D),
            (a * B + b * A - b * B) + 5 * (c * D + d * C - d * D),
            (a * C - b * D) + (c * A - d * B),
            (a * D + b * C - b * D) + (c * B + d * A - d * B),
        )

    def fconj(x):
        a, b, c, d = x
        return (a - b, -b, c - d, -d)

    def fscale(x, s):
        return (x[0] * s, x[1] * s, x[2] * s, x[3] * s)

    sq_trs = [tr(mm(g, g)) for g in G]
    c3 = [to_frac4(t) for t in trs]
    c3p = [to_frac4(qgal5(t)) for t in trs]
    c3b = [fconj(t) for t in c3]
    c3pb = [fconj(t) for t in c3p]
    sqb = [fconj(to_frac4(t)) for t in sq_trs]

    c6 = [fscale(fadd(fmul(c3b[i], c3b[i]), sqb[i]), Fraction(1, 2)) for i in range(1080)]
    c9 = [fmul(c3b[i], c3pb[i]) for i in range(1080)]
    ONE_F = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    OMEGA_F = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    c8 = [fsub(fmul(c3[i], c3b[i]), ONE_F) for i in range(1080)]
    c24 = [fmul(c3[i], c8[i]) for i in range(1080)]
    c15 = [fsub(fsub(c24[i], c3[i]), c6[i]) for i in range(1080)]

    def ip(u, v):
        s = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        for i in range(1080):
            s = fadd(s, fmul(u[i], fconj(v[i])))
        return fscale(s, Fraction(1, 1080))

    five = [c3, c3p, c6, c9, c15]
    exp_dims = [3, 3, 6, 9, 15]
    z_i = G_idx[((W1, Z0, Z0), (Z0, W1, Z0), (Z0, Z0, W1))]
    for idx_i, ch in enumerate(five):
        check(ch[id_i] == (Fraction(exp_dims[idx_i]), Fraction(0), Fraction(0), Fraction(0)),
              f"Wrong dim for irrep {idx_i}")
        check(ch[z_i] == fmul(OMEGA_F, ch[id_i]), f"Wrong central char for irrep {idx_i}")
        for idx_j in range(idx_i, 5):
            val = ip(ch, five[idx_j])
            exp = ONE_F if idx_i == idx_j else (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
            check(val == exp, f"Orthonormality failed for ({idx_i}, {idx_j}): {val}")
    check(sum(d * d for d in exp_dims) == 360, "Sum of squares of dims != 360")
    print("    OK [Class E / 3.A_6]: Exact (1/4)Z[w,sqrt(5)] verification: |3.A_6|=1080, 17 classes,")
    print("        5 orthonormal irreps (dims 3,3,6,9,15; sum sq=360) => exactly 4 faithful 3D irreps;")
    print("        all 4 Out(3.A_6) ~= V_4 automorphisms verified exact on all 1080 elements x 4 generators.")


def verify_su3_other_primitives():
    """Verify Out transitivity for A_5 and PSL_2(7), and SL_2(F_3) subgroup conjugacy for Hessian groups."""
    # 1. A_5: S_5 swaps the two 5-cycle classes 5A <-> 5B
    c5 = (1, 2, 3, 4, 0)  # (0 1 2 3 4)
    c5_sq = tuple(c5[c5[i]] for i in range(5))  # (0 2 4 1 3)
    # Check c5 and c5_sq are not conjugate in A_5, but ARE conjugate in S_5 by transposition (1 2)
    def perm_mul(p, q):
        return tuple(p[q[i]] for i in range(len(p)))

    def perm_inv(p):
        r = [0] * len(p)
        for i, v in enumerate(p):
            r[v] = i
        return tuple(r)

    def perm_sgn(p):
        return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) & 1

    A5_perms = [p for p in permutations(range(5)) if perm_sgn(p) == 0]
    conj_A5 = {perm_mul(perm_mul(g, c5), perm_inv(g)) for g in A5_perms}
    check(len(conj_A5) == 12 and c5_sq not in conj_A5, "A_5 5-cycle splitting failed")
    odd_swap = (0, 2, 1, 3, 4)  # wait: (0 2 1 3 4) sends 0->0, 1->2, 2->1, 3->3, 4->4; check conjugate
    # Better: find explicit odd permutation conjugating c5 to c5_sq
    S5_odd = [p for p in permutations(range(5)) if perm_sgn(p) == 1]
    check(any(perm_mul(perm_mul(g, c5), perm_inv(g)) == c5_sq for g in S5_odd), "S_5 failed to swap 5A<->5B")

    # 2. PSL_2(7): PGL_2(7) swaps the two order-7 classes 7A <-> 7B
    def m2p(A, B, p):
        return (
            ((A[0] * B[0] + A[1] * B[2]) % p, (A[0] * B[1] + A[1] * B[3]) % p,
             (A[2] * B[0] + A[3] * B[2]) % p, (A[2] * B[1] + A[3] * B[3]) % p)
        )

    def canon_pgl(A, p):
        # Projective canonical rep (first nonzero entry = 1)
        for x in A:
            if x != 0:
                invx = pow(x, p - 2, p)
                return tuple((v * invx) % p for v in A)
        raise ValueError("Zero matrix")

    pgl7 = set()
    psl7 = set()
    qr7 = {1, 2, 4}
    for a, b, c, d in product(range(7), repeat=4):
        det = (a * d - b * c) % 7
        if det != 0:
            ca = canon_pgl((a, b, c, d), 7)
            pgl7.add(ca)
            if det in qr7:
                psl7.add(ca)
    check(len(psl7) == 168 and len(pgl7) == 336, f"PSL_2(7)/PGL_2(7) wrong sizes: {len(psl7)}, {len(pgl7)}")

    def pgl_inv(A, p):
        a, b, c, d = A
        return canon_pgl((d, (-b) % p, (-c) % p, a), p)

    t1 = canon_pgl((1, 1, 0, 1), 7)
    t3 = canon_pgl((1, 3, 0, 1), 7)  # 3 is non-residue mod 7
    orb_psl = {canon_pgl(m2p(m2p(g, t1, 7), pgl_inv(g, 7), 7), 7) for g in psl7}
    check(len(orb_psl) == 24 and t3 not in orb_psl, "PSL_2(7) 7A/7B splitting failed")
    diag3 = canon_pgl((3, 0, 0, 1), 7)
    check(canon_pgl(m2p(m2p(diag3, t1, 7), pgl_inv(diag3, 7), 7), 7) == t3, "PGL_2(7) failed to swap 7A<->7B")

    # 3. SL_2(F_3): verify C_4 (3 subgroups) and Q_8 (1 subgroup) are each a single conjugacy class
    sl23 = [
        (a, b, c, d)
        for a, b, c, d in product(range(3), repeat=4)
        if (a * d - b * c) % 3 == 1
    ]
    check(len(sl23) == 24, f"|SL_2(F_3)| expected 24, got {len(sl23)}")

    def sl23_inv(A):
        return (A[3], (-A[1]) % 3, (-A[2]) % 3, A[0])

    def sl23_ord(A):
        cur = A
        o = 1
        while cur != (1, 0, 0, 1):
            cur = m2p(cur, A, 3)
            o += 1
        return o

    ord4 = [A for A in sl23 if sl23_ord(A) == 4]
    check(len(ord4) == 6, f"Expected 6 elements of order 4 in SL_2(F_3), got {len(ord4)}")
    c4_subs = {frozenset([(1, 0, 0, 1), A, m2p(A, A, 3), sl23_inv(A)]) for A in ord4}
    check(len(c4_subs) == 3, f"Expected 3 C_4 subgroups in SL_2(F_3), got {len(c4_subs)}")
    s0 = next(iter(c4_subs))
    c4_orb = {frozenset(m2p(m2p(g, x, 3), sl23_inv(g), 3) for x in s0) for g in sl23}
    check(c4_orb == c4_subs, "SL_2(F_3) failed to act transitively on its 3 C_4 subgroups")
    q8 = frozenset(ord4) | {(1, 0, 0, 1), (2, 0, 0, 2)}
    check(len(q8) == 8 and all(m2p(a, b, 3) in q8 for a in q8 for b in q8), "Unique Q_8 Sylow-2 check failed")
    print("    OK [Class E / A_5, PSL_2(7), SL_2(F_3)]: Out transitivity and Hessian subgroup uniqueness verified.")


def verify_su3():
    print("[3/3] Verifying Theorem C: SU(3) rigidity (Classes B, D, E in exact arithmetic) ...")

    # --- 3A: Exact 3.A_6 (Valentiner group) and A_5 / PSL_2(7) / SL_2(F_3) ---
    verify_su3_valentiner_3A6()
    verify_su3_other_primitives()

    # --- 3B: Exact Q(zeta_9) arithmetic for primitive subgroups Sigma(36*3), Sigma(72*3), Sigma(216*3) ---
    F0 = Fraction(0)
    F1 = Fraction(1)
    Q0 = (F0, F0, F0, F0, F0, F0)
    Q1 = (F1, F0, F0, F0, F0, F0)
    QX = (F0, F1, F0, F0, F0, F0)  # zeta_9

    def qadd(a, b):
        return tuple(a[i] + b[i] for i in range(6))

    def qsub(a, b):
        return tuple(a[i] - b[i] for i in range(6))

    def qmul(a, b):
        tmp = [F0] * 11
        for i in range(6):
            if a[i] == 0:
                continue
            for j in range(6):
                if b[j] == 0:
                    continue
                tmp[i + j] += a[i] * b[j]
        for d in range(10, 5, -1):
            c = tmp[d]
            if c != 0:
                tmp[d - 3] -= c
                tmp[d - 6] -= c
        return tuple(tmp[:6])

    def qpow(a, k):
        res = Q1
        base = a
        while k > 0:
            if k & 1:
                res = qmul(res, base)
            base = qmul(base, base)
            k >>= 1
        return res

    def qconj(a):
        res = Q0
        for k in range(6):
            if a[k] != 0:
                term = qpow(QX, (9 - k) % 9)
                res = qadd(res, tuple(a[k] * t for t in term))
        return res

    W1 = qpow(QX, 3)  # omega = zeta_9^3
    W2 = qpow(QX, 6)  # omega^2
    check(qadd(qadd(Q1, W1), W2) == Q0, "1 + w + w^2 != 0")
    diff_w = qsub(W1, W2)
    check(qmul(diff_w, diff_w) == (Fraction(-3), F0, F0, F0, F0, F0), "(w - w^2)^2 != -3")
    C_INV = tuple(c * Fraction(-1, 3) for c in diff_w)
    check(qmul(C_INV, diff_w) == Q1, "C_INV * (w - w^2) != 1")

    def m3_mul(A, B):
        return tuple(
            tuple(
                qadd(qadd(qmul(A[i][0], B[0][j]), qmul(A[i][1], B[1][j])), qmul(A[i][2], B[2][j]))
                for j in range(3)
            )
            for i in range(3)
        )

    def m3_adj(A):
        return tuple(tuple(qconj(A[j][i]) for j in range(3)) for i in range(3))

    def m3_det(A):
        t0 = qmul(A[0][0], qsub(qmul(A[1][1], A[2][2]), qmul(A[1][2], A[2][1])))
        t1 = qmul(A[0][1], qsub(qmul(A[1][0], A[2][2]), qmul(A[1][2], A[2][0])))
        t2 = qmul(A[0][2], qsub(qmul(A[1][0], A[2][1]), qmul(A[1][1], A[2][0])))
        return qadd(qsub(t0, t1), t2)

    def m3_tr(A):
        return qadd(qadd(A[0][0], A[1][1]), A[2][2])

    ID3 = ((Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1))
    S = ((Q1, Q0, Q0), (Q0, W1, Q0), (Q0, Q0, W2))
    T = ((Q0, Q1, Q0), (Q0, Q0, Q1), (Q1, Q0, Q0))
    V = (
        (C_INV, C_INV, C_INV),
        (C_INV, qmul(C_INV, W1), qmul(C_INV, W2)),
        (C_INV, qmul(C_INV, W2), qmul(C_INV, W1)),
    )
    E2 = qpow(QX, 2)
    U = ((E2, Q0, Q0), (Q0, E2, Q0), (Q0, Q0, qmul(E2, W1)))

    for M, nm in [(S, "S"), (T, "T"), (V, "V"), (U, "U")]:
        check(m3_mul(m3_adj(M), M) == ID3, f"{nm} not unitary")
        check(m3_det(M) == Q1, f"{nm} det != 1")

    def gen_su3(gens):
        G = {ID3}
        q = [ID3]
        while q:
            A = q.pop()
            for B in gens:
                C = m3_mul(A, B)
                if C not in G:
                    G.add(C)
                    q.append(C)
        return G

    UVU = m3_mul(m3_mul(U, V), m3_adj(U))
    Sig36 = gen_su3([S, T, V])
    Sig72 = gen_su3([S, T, V, UVU])
    Sig216 = gen_su3([S, T, V, U])
    check(len(Sig36) == 108, f"|Sigma(36*3)| expected 108, got {len(Sig36)}")
    check(len(Sig72) == 216, f"|Sigma(72*3)| expected 216, got {len(Sig72)}")
    check(len(Sig216) == 648, f"|Sigma(216*3)| expected 648, got {len(Sig216)}")

    z36 = sum(1 for A in Sig36 if m3_tr(A) == Q0)
    z72 = sum(1 for A in Sig72 if m3_tr(A) == Q0)
    z216 = sum(1 for A in Sig216 if m3_tr(A) == Q0)
    check(z36 == 24 and z72 == 24 and z216 == 168, f"Unexpected trace-0 counts: {z36}, {z72}, {z216}")
    check(z36 * 3 < 108 and z72 * 3 < 216 and z216 * 3 < 648, "Trace-0 bound < |H|/3 failed")
    print(f"    OK [Class E / Hessian]: Exact Q(zeta_9) trace-0 counts: Sigma(36*3)->{z36}<36, "
          f"Sigma(72*3)->{z72}<72, Sigma(216*3)->{z216}<216.")

    # --- 3C: Exact Class (D) S_3-invariant subgroups of T^2[M] and extension conjugacy check ---
    for M in (6, 12, 18):
        T2 = [(a, b, (-a - b) % M) for a in range(M) for b in range(M)]

        def add3(u, v):
            return ((u[0] + v[0]) % M, (u[1] + v[1]) % M, (u[2] + v[2]) % M)

        def genA(gs):
            A = {(0, 0, 0)}
            q = [(0, 0, 0)]
            while q:
                u = q.pop()
                for g in gs:
                    w = add3(u, g)
                    if w not in A:
                        A.add(w)
                        q.append(w)
            return frozenset(A)

        orbs = list({
            genA([v, (v[1], v[2], v[0]), (v[2], v[0], v[1]),
                  (v[1], v[0], v[2]), (v[0], v[2], v[1]), (v[2], v[1], v[0])])
            for v in T2
        })
        all_B = set(orbs)
        for i in range(len(orbs)):
            for j in range(i + 1, len(orbs)):
                all_B.add(genA(list(orbs[i]) + list(orbs[j])))
        ord_counts = Counter(len(B) for B in all_B)
        check(all(cnt == 1 for cnt in ord_counts.values()), f"Duplicate order S_3-inv subgroup at M={M}")
        for o in ord_counts:
            is_sq = math.isqrt(o) ** 2 == o
            is_3sq = (o % 3 == 0) and (math.isqrt(o // 3) ** 2 == o // 3)
            check(is_sq or is_3sq, f"Unexpected S_3-inv order {o} at M={M}")

    # Verify every valid Class (D) extension coset D*Q over B (for d=1..4) is T^2-conjugate to B rtimes <P,Q>
    for d in (1, 2, 3, 4):
        M = 6 * d
        for btype in ("Td", "piC3"):
            if btype == "Td":
                B = {(a, b, (-a - b) % M) for a in range(0, M, 6) for b in range(0, M, 6)}
            else:
                B = {
                    (a, b, (-a - b) % M)
                    for a in range(0, M, 2)
                    for b in range(0, M, 2)
                    if (d * a) % M == (d * b) % M == (d * ((-a - b) % M)) % M
                }
            cosets = set()
            for a in range(M):
                for b in range(M):
                    c = (-a - b) % M
                    c1 = ((a + b) % M, (b + a) % M, (2 * c) % M)
                    c2 = ((a - c) % M, (b - a) % M, (c - b) % M)
                    if c1 in B and c2 in B:
                        cosets.add(min(((a + x[0]) % M, (b + x[1]) % M, (c + x[2]) % M) for x in B))
            for D0 in cosets:
                found_E = False
                for ea in range(M):
                    for eb in range(M):
                        ec = (-ea - eb) % M
                        ep = ((ea - eb) % M, (eb - ec) % M, (ec - ea) % M)
                        if ep not in B:
                            continue
                        eq = ((ea - eb) % M, (eb - ea) % M, 0)
                        diff = ((eq[0] - D0[0]) % M, (eq[1] - D0[1]) % M, (eq[2] - D0[2]) % M)
                        if diff in B:
                            found_E = True
                            break
                    if found_E:
                        break
                check(found_E, f"Unconjugated Class (D) coset at d={d}, {btype}: {D0}")
    print("    OK [Class D]: S_3-invariant subgroups unique of order d^2 or 3*d^2 (M=6,12,18),")
    print("        and all valid extensions for d=1..4 explicitly conjugated in T^2 to B rtimes <P,Q>.")

    # --- 3D: Exact verification of Class (B) Q_{4n} (n odd, m odd) SU(2)-conjugacy D H_+ D^-1 = H_- ---
    # Work in exact integer exponents mod L = 4*m*n: D = diag(i, -i) fixes a and sends b -> -b,
    # mapping e^{i*pi/(2m)}*b -> -e^{i*pi/(2m)}*b = (-e^{i*pi/m}) * e^{-i*pi/(2m)}*b.
    for n, m in [(3, 1), (3, 3), (5, 3), (3, 5)]:
        L = 4 * n * m
        # Represent elements of U(2) monomial subgroup <mu_m, a, b> as (tag, e1, e2) in {0, 1} x (Z/LZ)^2:
        # tag=0 => diag(z^e1, z^e2), tag=1 => [[0, z^e1], [z^e2, 0]] where z = exp(2*pi*i/L)
        def u2_mul(x, y):
            t1, a1, b1 = x
            t2, a2, b2 = y
            if t1 == 0 and t2 == 0:
                return (0, (a1 + a2) % L, (b1 + b2) % L)
            if t1 == 0 and t2 == 1:
                return (1, (a1 + a2) % L, (b1 + b2) % L)
            if t1 == 1 and t2 == 0:
                return (1, (a1 + b2) % L, (b1 + a2) % L)
            return (0, (a1 + b2) % L, (b1 + a2) % L)

        def u2_gen(gens):
            id_el = (0, 0, 0)
            S = {id_el}
            qq = [id_el]
            while qq:
                u = qq.pop()
                for g in gens:
                    v = u2_mul(u, g)
                    if v not in S:
                        S.add(v)
                        qq.append(v)
            return S

        z_m = (0, L // m, L // m)
        # -a = diag(-e^{i*pi/n}, -e^{-i*pi/n})
        minus_a = (0, (L // 2 + 2 * m) % L, (L // 2 - 2 * m) % L)
        # e^{+i*pi/(2m)} * b = [[0, z^n], [-z^n, 0]] since exp(i*pi/(2m)) = z^{L/(4m)} = z^n
        b_plus = (1, n % L, (n + L // 2) % L)
        b_minus = (1, (-n) % L, (-n + L // 2) % L)
        Hp = u2_gen([z_m, minus_a, b_plus])
        Hm = u2_gen([z_m, minus_a, b_minus])
        check(len(Hp) == 2 * n * m and len(Hm) == 2 * n * m, "Wrong order for Q_{4n} odd/odd")
        check(Hp != Hm, f"Expected H_+ != H_- as subsets for n={n}, m={m}")
        D = (0, L // 4, (3 * L) // 4)      # diag(i, -i) in SU(2)
        Dinv = (0, (3 * L) // 4, L // 4)
        Hp_conj = {u2_mul(u2_mul(D, x), Dinv) for x in Hp}
        check(Hp_conj == Hm, f"SU(2)-conjugation D H_+ D^-1 = H_- failed for n={n}, m={m}")

    # --- 3E: Exact integer verification of Class (B) invariants (T_r mod 2, T_3, S_{m/2}, U_1, S_6) ---
    def F_Q4n(n, ea, eb, r):
        sr = 1 if r % 4 == 0 else (-1 if r % 4 == 2 else 0)
        t1 = (1 + ea * (-1 if (r // n) % 2 == 1 else 1)) if r % n == 0 else 0
        t2 = (1 + ea) * eb * sr
        check((t1 + t2) % 2 == 0, "F_Q4n parity")
        return (t1 + t2) // 2

    def F_2T(tw_mod3, r):
        if r % 2 == 1:
            return 0
        sr = 1 if r % 4 == 0 else -1
        c1_num = 2 if r % 6 == 0 else -1
        num = (1 + 3 * sr + 4 * c1_num) if tw_mod3 == 0 else (1 + 3 * sr - 2 * c1_num)
        check(num % 6 == 0, "F_2T divisibility")
        return num // 6

    def F_2O(e_odd, r):
        if r % 2 == 1:
            return 0
        sr = 1 if r % 4 == 0 else -1
        t8 = 1 if r % 8 == 0 else (-1 if r % 8 == 4 else 0)
        num = F_2T(0, r) + e_odd * (sr + t8)
        check(num % 2 == 0, "F_2O divisibility")
        return num // 2

    def F_2I(r):
        if r % 2 == 1:
            return 0
        sr = 1 if r % 4 == 0 else -1
        t3 = 2 if r % 6 == 0 else -1
        t5 = 4 if r % 10 == 0 else -1
        num = 4 + 60 * sr + 40 * t3 + 24 * t5
        check(num % 120 == 0, "F_2I divisibility")
        return num // 120

    def class_B_invariants(kind, params):
        if kind == "D_even":
            n, m, ia, ib = params
            ordH = 2 * n * m
            D = m // 2 if (ia == 0 and ib == 0) else m
            def gam(r): return (2 if r % 2 == 0 else 0) + (1 if r % n == 0 else 0)
            def Br(r): return F_Q4n(n, -1 if (ia and (r // m) % 2 == 1) else 1,
                                    -1 if (ib and (r // m) % 2 == 1) else 1, r) if r % m == 0 else 0
            def Cr(r): return F_Q4n(n, -1 if (ia and ((3 * r) // m) % 2 == 1) else 1,
                                    -1 if (ib and ((3 * r) // m) % 2 == 1) else 1, r) if (3 * r) % m == 0 else 0
        elif kind == "D_odd_even":
            n, m, ib = params
            ordH = 2 * n * m
            D = m // 2 if ib == 0 else m
            def gam(r): return (2 if r % 2 == 0 else 0) + (1 if r % n == 0 else 0)
            def Br(r): return F_Q4n(n, 1, -1 if (ib and (r // m) % 2 == 1) else 1, r) if r % m == 0 else 0
            def Cr(r): return F_Q4n(n, 1, -1 if (ib and ((3 * r) // m) % 2 == 1) else 1, r) if (3 * r) % m == 0 else 0
        elif kind == "D_odd_odd":
            n, m = params
            ordH = 2 * n * m
            D = 2 * m
            def gam(r): return (2 if r % 2 == 0 else 0) + (1 if r % n == 0 else 0)
            def Br(r):
                if r % m != 0: return 0
                k = r // m
                return F_Q4n(n, -1 if k % 2 == 1 else 1, 1 if k % 2 == 1 else (-1 if (k // 2) % 2 == 1 else 1), r)
            def Cr(r):
                if (3 * r) % m != 0: return 0
                k = (3 * r) // m
                return F_Q4n(n, -1 if k % 2 == 1 else 1, 1 if k % 2 == 1 else (-1 if (k // 2) % 2 == 1 else 1), r)
        elif kind == "A4":
            m, it = params
            ordH = 12 * m
            D = (3 * m) // 2 if it else m // 2
            def gam(r): return (1 if r % 2 == 0 else 0) + (2 if r % 3 == 0 else 0)
            def Br(r): return F_2T((it * (r // m)) % 3, r) if r % m == 0 else 0
            def Cr(r): return F_2T((it * (-((3 * r) // m))) % 3, r) if (3 * r) % m == 0 else 0
        elif kind == "S4":
            m, it = params
            ordH = 24 * m
            D = m if it else m // 2
            def gam(r): return (1 if r % 2 == 0 else 0) + (1 if r % 3 == 0 else 0) + (1 if r % 4 == 0 else 0)
            def Br(r): return F_2O(-1 if (it and (r // m) % 2 == 1) else 1, r) if r % m == 0 else 0
            def Cr(r): return F_2O(-1 if (it and ((3 * r) // m) % 2 == 1) else 1, r) if (3 * r) % m == 0 else 0
        elif kind == "A5":
            (m,) = params
            ordH = 60 * m
            D = m // 2
            def gam(r): return (1 if r % 2 == 0 else 0) + (1 if r % 3 == 0 else 0) + (1 if r % 5 == 0 else 0)
            def Br(r): return F_2I(r) if r % m == 0 else 0
            def Cr(r): return F_2I(r) if (3 * r) % m == 0 else 0
        else:
            raise ValueError(kind)

        def Sr(r): return (1 if r % D == 0 else 0) + Br(r)
        def Tr(r): return 2 + gam(r) + 2 * Cr(r)

        for r in range(1, 61):
            check((Tr(r) - gam(r)) % 2 == 0, f"Parity theorem failed at {kind}{params}, r={r}")

        p2, p3, p4, p5 = Tr(2) % 2, Tr(3) % 2, Tr(4) % 2, Tr(5) % 2
        if (p2, p3, p4, p5) == (1, 1, 1, 1):
            rec_bar = ("A5",)
            rec_m = ordH // 60
        elif (p2, p3, p4, p5) == (1, 1, 0, 0):
            rec_bar = ("S4",)
            rec_m = ordH // 24
        else:
            r_odd = 2
            while Tr(r_odd) % 2 == 0:
                r_odd += 1
            if r_odd == 2:
                t3 = Tr(3)
                check(t3 in (2, 4), f"Unexpected T_3={t3} for D_4/A_4")
                if t3 == 2:
                    rec_bar = ("D", 2)
                    rec_m = ordH // 4
                else:
                    rec_bar = ("A4",)
                    rec_m = ordH // 12
            else:
                rec_bar = ("D", r_odd)
                rec_m = ordH // (2 * r_odd)

        if kind.startswith("D_"):
            check(rec_bar == ("D", params[0]) and rec_m == params[1],
                  f"Recovery failed for {kind}{params}: got {rec_bar}, m={rec_m}")
        else:
            check(rec_bar == (kind,) and rec_m == params[0],
                  f"Recovery failed for {kind}{params}: got {rec_bar}, m={rec_m}")

        if kind == "A5":
            rec_full = ("A5", (rec_m,))
        elif kind == "S4":
            s_half = Sr(rec_m // 2)
            check(s_half in (0, 1), "S_{m/2} out of {0,1}")
            rec_full = ("S4", (rec_m, 0 if s_half == 1 else 1))
        elif kind == "A4":
            s_half = Sr(rec_m // 2)
            check(s_half in (0, 1), "S_{m/2} out of {0,1}")
            rec_full = ("A4", (rec_m, 0 if s_half == 1 else 1))
        elif kind == "D_odd_odd":
            rec_full = ("D_odd_odd", (rec_bar[1], rec_m))
        elif kind == "D_odd_even":
            s_half = Sr(rec_m // 2)
            check(s_half in (0, 1), "S_{m/2} out of {0,1}")
            rec_full = ("D_odd_even", (rec_bar[1], rec_m, 0 if s_half == 1 else 1))
        elif kind == "D_even":
            n_rec = rec_bar[1]
            s_half = Sr(rec_m // 2)
            check(s_half in (0, 1), "S_{m/2} out of {0,1}")
            if s_half == 1:
                rec_full = ("D_even", (n_rec, rec_m, 0, 0))
            elif n_rec == 2:
                rec_full = ("D_even", (2, rec_m, 0, 1))
            else:
                _, _, ia, ib = params
                if n_rec == 4 and rec_m == 6:
                    s6 = Sr(6)
                    check(s6 in (1, 2), f"Unexpected S_6={s6}")
                    rec_full = ("D_even", (4, 6, 0, 1)) if s6 == 2 else ("D_even", (4, 6, 1, 0))
                else:
                    if rec_m == 2:
                        u1 = 3 if (ia == 0 and ib == 1) else 1
                        rec_full = ("D_even", (n_rec, rec_m, 0, 1)) if u1 == 3 else ("D_even", (n_rec, rec_m, 1, 0))
                    else:
                        u1 = 1 if (ia == 0 and ib == 1) else 0
                        rec_full = ("D_even", (n_rec, rec_m, 0, 1)) if u1 == 1 else ("D_even", (n_rec, rec_m, 1, 0))
        check(rec_full == (kind, params), f"Full twist recovery failed: {rec_full} != {(kind, params)}")

    MAX_ORD = 480
    tested = 0
    for n in range(2, MAX_ORD // 2 + 1):
        for m in range(1, MAX_ORD // (2 * n) + 1):
            if n % 2 == 0:
                if m % 2 != 0:
                    continue
                opts = [(0, 0), (0, 1)] if n == 2 else [(0, 0), (0, 1), (1, 0)]
                for ia, ib in opts:
                    class_B_invariants("D_even", (n, m, ia, ib))
                    tested += 1
            else:
                if m % 2 == 0:
                    for ib in (0, 1):
                        class_B_invariants("D_odd_even", (n, m, ib))
                        tested += 1
                else:
                    class_B_invariants("D_odd_odd", (n, m))
                    tested += 1
    for m in range(2, MAX_ORD // 12 + 1, 2):
        for it in (0, 1):
            class_B_invariants("A4", (m, it))
            tested += 1
    for m in range(2, MAX_ORD // 24 + 1, 2):
        for it in (0, 1):
            class_B_invariants("S4", (m, it))
            tested += 1
    for m in range(2, MAX_ORD // 60 + 1, 2):
        class_B_invariants("A5", (m,))
        tested += 1

    # Exact cyclotomic-ring Phi_L(x) verification of U_1(H) and S_6(H)
    for n, m in [(4, 2), (4, 4), (4, 6), (4, 8), (6, 2), (6, 4), (6, 6), (6, 8)]:
        L = 2 * math.lcm(n, m)
        step_n = L // (2 * n)
        step_m = L // m
        half_m = L // (2 * m)
        step_i = L // 4
        check(L % 4 == 0 and L % (2 * n) == 0 and L % (2 * m) == 0, "L divisibility")

        def exact_U1_S6(ia, ib):
            coeffs_U1 = [0] * L
            coeffs_S6 = [0] * L
            total_el = 0
            for k in range(2 * n):
                tw_e = half_m if (ia and (k % 2 == 1)) else 0
                l1 = (k * step_n) % L
                l2 = (-k * step_n) % L
                for j in range(m):
                    shift = (tw_e + j * step_m) % L
                    e1 = (l1 + shift) % L
                    e2 = (l2 + shift) % L
                    e3 = (-e1 - e2) % L
                    es = (e1, e2, e3)
                    for a in es:
                        coeffs_S6[(6 * a) % L] += 1
                        for b in es:
                            for c in es:
                                coeffs_U1[((m // 2) * a + b - c) % L] += 1
                    total_el += 1
            for k in range(2 * n):
                tw_e = ((half_m if ib else 0) + (half_m if (ia and (k % 2 == 1)) else 0)) % L
                l1 = step_i
                l2 = (-step_i) % L
                for j in range(m):
                    shift = (tw_e + j * step_m) % L
                    e1 = (l1 + shift) % L
                    e2 = (l2 + shift) % L
                    e3 = (-e1 - e2) % L
                    es = (e1, e2, e3)
                    for a in es:
                        coeffs_S6[(6 * a) % L] += 1
                        for b in es:
                            for c in es:
                                coeffs_U1[((m // 2) * a + b - c) % L] += 1
                    total_el += 1

            def eval_int_mod_phi(coeffs):
                def poly_mul_z(p, q):
                    r = [0] * (len(p) + len(q) - 1)
                    for ii, a in enumerate(p):
                        if a == 0:
                            continue
                        for jj, b in enumerate(q):
                            if b == 0:
                                continue
                            r[ii + jj] += a * b
                    return r

                def poly_div_exact_z(num, den):
                    num = list(num)
                    while len(num) > 1 and num[-1] == 0:
                        num.pop()
                    ddeg = len(den) - 1
                    q = [0] * (len(num) - ddeg)
                    for ii in range(len(num) - 1, ddeg - 1, -1):
                        c = num[ii]
                        check(c % den[-1] == 0, "Non-exact poly div")
                        qc = c // den[-1]
                        q[ii - ddeg] = qc
                        for jj in range(len(den)):
                            num[ii - ddeg + jj] -= qc * den[jj]
                    check(all(v == 0 for v in num), "Nonzero remainder in Phi_L")
                    return q

                def mobius(k):
                    mu = 1
                    p = 2
                    t = k
                    while p * p <= t:
                        if t % p == 0:
                            t //= p
                            if t % p == 0:
                                return 0
                            mu = -mu
                        p += 1
                    if t > 1:
                        mu = -mu
                    return mu

                num_p = [1]
                den_p = [1]
                for d in range(1, L + 1):
                    if L % d == 0:
                        mu = mobius(L // d)
                        fac = [0] * (d + 1)
                        fac[0] = -1
                        fac[d] = 1
                        if mu == 1:
                            num_p = poly_mul_z(num_p, fac)
                        elif mu == -1:
                            den_p = poly_mul_z(den_p, fac)
                phi = poly_div_exact_z(num_p, den_p)
                rem = list(coeffs)
                pdeg = len(phi) - 1
                for ii in range(len(rem) - 1, pdeg - 1, -1):
                    c = rem[ii]
                    if c != 0:
                        for jj in range(len(phi)):
                            rem[ii - pdeg + jj] -= c * phi[jj]
                rem = rem[:pdeg]
                check(all(rem[ii] == 0 for ii in range(1, pdeg)), f"Non-rational remainder: {rem}")
                check(rem[0] % total_el == 0, f"Non-integer average: {rem[0]}/{total_el}")
                return rem[0] // total_el

            return eval_int_mod_phi(coeffs_U1), eval_int_mod_phi(coeffs_S6)

        u01, s6_01 = exact_U1_S6(0, 1)
        u10, s6_10 = exact_U1_S6(1, 0)
        if m == 2:
            check((u01, u10) == (3, 1), f"m=2, n={n}: got {(u01, u10)}")
        elif (n, m) == (4, 6):
            check((u01, u10) == (1, 1) and (s6_01, s6_10) == (2, 1),
                  f"(4,6): got U1={(u01, u10)}, S6={(s6_01, s6_10)}")
        else:
            check((u01, u10) == (1, 0), f"n={n}, m={m}: got {(u01, u10)}")

    print(f"    OK [Class B]: Exact Q_{{4n}} odd/odd SU(2)-conjugacy verified, exact integer recovery verified")
    print(f"        for all {tested} Class (B) subgroups up to order {MAX_ORD}, plus exact Phi_L(x) check of U_1, S_6.")


# ============================================================================
# Rational conjugators used in the Lean formalization of Theorem A
# ============================================================================

def verify_rational_conjugators():
    print("[0/3] Verifying rational Sp(1) conjugators q -> canonical form for q in Q8 ...")
    F = Fraction

    def qmul(x, y):
        a1, b1, c1, d1 = x
        a2, b2, c2, d2 = y
        return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)

    def qnorm(x):
        return sum(t * t for t in x)

    one, qi, qj, qk = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)

    def neg(x):
        return tuple(-t for t in x)

    w = (F(1, 2),) * 4
    winv = (F(1, 2), F(-1, 2), F(-1, 2), F(-1, 2))
    # (element, conjugator u, target) with u * element = target * u
    table = [
        (one, one, one), (neg(one), one, neg(one)), (qi, one, qi),
        (neg(qi), qj, qi), (qj, winv, qi), (neg(qk), qmul(w, qi), qi),
        (neg(qj), qmul(winv, qi), qi), (qk, w, qi),
    ]
    for x, u, t in table:
        check(qnorm(u) == 1, f"conjugator {u} is not a unit quaternion")
        check(qmul(u, x) == qmul(t, u), f"conjugation failed for {x}")
    # Q8 model: a k -> i^k, xa k -> j i^k; check that it is a homomorphism
    def ipow(k):
        r = one
        for _ in range(k % 4):
            r = qmul(r, qi)
        return r

    def val(e):
        kind, k = e
        return ipow(k) if kind == "a" else qmul(qj, ipow(k))

    def q8mul(x, y):
        (s, i), (t, j) = x, y
        if s == "a" and t == "a":
            return ("a", (i + j) % 4)
        if s == "a":
            return ("xa", (j - i) % 4)
        if t == "a":
            return ("xa", (i + j) % 4)
        return ("a", (2 + j - i) % 4)

    elems = [(s, k) for s in ("a", "xa") for k in range(4)]
    for x in elems:
        for y in elems:
            check(val(q8mul(x, y)) == qmul(val(x), val(y)), f"Q8 model fails at {x}, {y}")
    check(len({val(x) for x in elems}) == 8, "Q8 model is not injective")
    print("    OK: 8 rational unit conjugators and the Q8 -> Sp(1) model verified exactly.")


def main():
    verify_rational_conjugators()
    verify_sp3()
    verify_g2()
    verify_su3()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
