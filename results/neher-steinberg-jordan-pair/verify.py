r"""Exact standalone verifier for ARXM-30122 (arXiv:1901.01313v1, Section 3.2(a), Conjecture (C)).

Disproves Erhard Neher's Conjecture (C) via the rank-2 fully idempotent division-graded
Hermitian Jordan pair V = H_2(F_4, *) over F = F_2 (= exact centroid Gamma(V)) of type C_2^her:
  - dim_{F_2}(V_{e1+e2}) = 2 != 1, yet St(V, R) is perfect and NOT centrally closed.
  - Explicit surjective homomorphism pi: St(V, R) -> PSp_4(F_3) (order 25920) whose pullback
    along 1 -> {+-I_4} -> Sp_4(F_3) -> PSp_4(F_3) -> 1 does not split.
"""

from collections import deque
from itertools import product


def require(condition, message):
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


# ---------------------------------------------------------------------------
# 1. Finite field F_4 = {0, 1, w, w^2} encoded as {0, 1, 2, 3} with w^2 = w+1
# ---------------------------------------------------------------------------
F4_ADD = [[a ^ b for b in range(4)] for a in range(4)]
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
F4_CONJ = [0, 1, 3, 2]  # Frobenius involution x -> x^2


def verify_f4():
    for a in range(4):
        require(F4_CONJ[F4_CONJ[a]] == a, "Frobenius not involutory")
        require(F4_MUL[a][a] == F4_CONJ[a], "Frobenius != squaring")
        for b in range(4):
            require(F4_ADD[a][b] == F4_ADD[b][a], "F4 add not commutative")
            require(F4_MUL[a][b] == F4_MUL[b][a], "F4 mul not commutative")
            require(
                F4_CONJ[F4_ADD[a][b]] == F4_ADD[F4_CONJ[a]][F4_CONJ[b]],
                "Frobenius not additive",
            )
            require(
                F4_CONJ[F4_MUL[a][b]] == F4_MUL[F4_CONJ[a]][F4_CONJ[b]],
                "Frobenius not multiplicative",
            )
            for c in range(4):
                require(
                    F4_MUL[a][F4_ADD[b][c]]
                    == F4_ADD[F4_MUL[a][b]][F4_MUL[a][c]],
                    "F4 not distributive",
                )
    fixed = [a for a in range(4) if F4_CONJ[a] == a]
    require(fixed == [0, 1], "Fixed field of Frobenius is not F_2")


# ---------------------------------------------------------------------------
# 2. Hermitian Jordan pair V = H_2(F_4, *) over F_2
#    Element (a, c, b) represents [[a, b], [b^2, c]] with a, c in F_2, b in F_4
# ---------------------------------------------------------------------------
V_ELEMS = [(a, c, b) for a in range(2) for c in range(2) for b in range(4)]
V_ZERO = (0, 0, 0)
V_BASIS = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 2)]


def h_add(u, v):
    return (u[0] ^ v[0], u[1] ^ v[1], u[2] ^ v[2])


def h_to_mat(u):
    return ((u[0], u[2]), (F4_CONJ[u[2]], u[1]))


def m2_mul(A, B):
    return tuple(
        tuple(
            F4_ADD[F4_MUL[A[i][0]][B[0][j]]][F4_MUL[A[i][1]][B[1][j]]]
            for j in range(2)
        )
        for i in range(2)
    )


def m2_add(A, B):
    return tuple(
        tuple(F4_ADD[A[i][j]][B[i][j]] for j in range(2)) for i in range(2)
    )


def mat_to_h(M):
    require(M[0][0] in (0, 1) and M[1][1] in (0, 1), "Diagonal not in F_2")
    require(M[1][0] == F4_CONJ[M[0][1]], "Matrix not Hermitian")
    return (M[0][0], M[1][1], M[0][1])


def Q_op(x, y):
    X, Y = h_to_mat(x), h_to_mat(y)
    return mat_to_h(m2_mul(m2_mul(X, Y), X))


def trilinear(x, y, z):
    X, Y, Z = h_to_mat(x), h_to_mat(y), h_to_mat(z)
    return mat_to_h(m2_add(m2_mul(m2_mul(X, Y), Z), m2_mul(m2_mul(Z, Y), X)))


def h_det(u):
    a, c, b = u
    return (a & c) ^ (1 if b != 0 else 0)


def verify_jordan_pair_and_centroid():
    # Verify JP1, JP2, JP3 on all triples of V (since V+ = V- = H_2(F_4, *))
    for x in V_ELEMS:
        for y in V_ELEMS:
            qxy = Q_op(x, y)
            qyx = Q_op(y, x)
            for z in V_ELEMS:
                # Linearization check: Q(x+z)y - Q(x)y - Q(z)y = {x, y, z}
                lin = h_add(h_add(Q_op(h_add(x, z), y), qxy), Q_op(z, y))
                require(lin == trilinear(x, y, z), "Q linearization failed")
                # JP1: {x, y, Q(x)z} = Q(x){y, x, z}
                lhs1 = trilinear(x, y, Q_op(x, z))
                rhs1 = Q_op(x, trilinear(y, x, z))
                require(lhs1 == rhs1, "JP1 failed")
                # JP2: {Q(x)y, y, z} = {x, Q(y)x, z}
                lhs2 = trilinear(qxy, y, z)
                rhs2 = trilinear(x, qyx, z)
                require(lhs2 == rhs2, "JP2 failed")
                # JP3: Q(Q(x)y)z = Q(x)Q(y)Q(x)z
                lhs3 = Q_op(qxy, z)
                rhs3 = Q_op(x, Q_op(y, Q_op(x, z)))
                require(lhs3 == rhs3, "JP3 failed")

    # Verify exact centroid Gamma(V) = F_2 by checking ALL 16^4 = 65536 F_2-linear maps T+: V -> V
    def apply_lin(imgs, u):
        a, c, b = u
        out = V_ZERO
        if a:
            out = h_add(out, imgs[0])
        if c:
            out = h_add(out, imgs[1])
        if b & 1:
            out = h_add(out, imgs[2])
        if (b >> 1) & 1:
            out = h_add(out, imgs[3])
        return out

    centroid_plus = []
    for imgs in product(V_ELEMS, repeat=4):
        ok = True
        for x in V_BASIS:
            tx = apply_lin(imgs, x)
            for y in V_BASIS:
                for z in V_BASIS:
                    if apply_lin(imgs, trilinear(x, y, z)) != trilinear(tx, y, z):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            centroid_plus.append(imgs)
    zero_imgs = (V_ZERO, V_ZERO, V_ZERO, V_ZERO)
    id_imgs = tuple(V_BASIS)
    require(
        set(centroid_plus) == {zero_imgs, id_imgs},
        f"Expected centroid F_2, got {len(centroid_plus)} maps",
    )


# ---------------------------------------------------------------------------
# 3. C_2^her fully idempotent division grading and perfection check
# ---------------------------------------------------------------------------
R1 = {
    "2e1": (2, 0),
    "e1+e2": (1, 1),
    "2e2": (0, 2),
}
COROOTS = {
    "2e1": (1, 0),
    "e1+e2": (1, 1),
    "2e2": (0, 1),
}
R_SPACES = {
    "2e1": [(a, 0, 0) for a in range(2)],
    "e1+e2": [(0, 0, b) for b in range(4)],
    "2e2": [(0, c, 0) for c in range(2)],
}
IDEMPOTENTS = {
    "2e1": (1, 0, 0),
    "e1+e2": (0, 0, 1),
    "2e2": (0, 1, 0),
}


def dot2(u, v):
    return u[0] * v[0] + u[1] * v[1]


def verify_root_grading_and_perfection():
    # Direct sum check: sizes 2 * 4 * 2 = 16 = |V|
    sums = set()
    for u1 in R_SPACES["2e1"]:
        for u2 in R_SPACES["e1+e2"]:
            for u3 in R_SPACES["2e2"]:
                sums.add(h_add(h_add(u1, u2), u3))
    require(len(sums) == 16, "Root spaces do not direct-sum to V")
    require(len(R_SPACES["e1+e2"]) == 4, "dim_{F_2}(V_{e1+e2}) must be 2")

    vec_to_root = {v: k for k, v in R1.items()}

    # (RG1) and (RG2)
    for a_name, a_vec in R1.items():
        for b_name, b_vec in R1.items():
            target_q = (2 * a_vec[0] - b_vec[0], 2 * a_vec[1] - b_vec[1])
            allowed_q = (
                set(R_SPACES[vec_to_root[target_q]])
                if target_q in vec_to_root
                else {V_ZERO}
            )
            for x in R_SPACES[a_name]:
                for y in R_SPACES[b_name]:
                    require(Q_op(x, y) in allowed_q, f"RG1 Q failed for {a_name}, {b_name}")
            perp = dot2(a_vec, b_vec) == 0
            for c_name, c_vec in R1.items():
                target_t = (
                    a_vec[0] - b_vec[0] + c_vec[0],
                    a_vec[1] - b_vec[1] + c_vec[1],
                )
                if perp or target_t not in vec_to_root:
                    allowed_t = {V_ZERO}
                else:
                    allowed_t = set(R_SPACES[vec_to_root[target_t]])
                for x in R_SPACES[a_name]:
                    for y in R_SPACES[b_name]:
                        for z in R_SPACES[c_name]:
                            require(
                                trilinear(x, y, z) in allowed_t,
                                f"RG1/RG2 triple failed for {a_name},{b_name},{c_name}",
                            )

    # Full idempotency Eq. (2.6.2): V_beta = cap_{alpha in R_1} V_{<beta, alpha^v>}(e_alpha)
    peirce = {}
    for a_name, e in IDEMPOTENTS.items():
        require(Q_op(e, e) == e and e != V_ZERO, f"e_{a_name} not nonzero idempotent")
        v2 = {x for x in V_ELEMS if Q_op(e, Q_op(e, x)) == x}
        v1 = {x for x in V_ELEMS if trilinear(e, e, x) == x}
        v0 = {
            x
            for x in V_ELEMS
            if Q_op(e, x) == V_ZERO and trilinear(e, e, x) == V_ZERO
        }
        peirce[a_name] = {0: v0, 1: v1, 2: v2}
        require(len(v0) * len(v1) * len(v2) == 16, f"Peirce sum failed for {a_name}")

    for b_name, b_vec in R1.items():
        inter = set(V_ELEMS)
        for a_name, a_coroot in COROOTS.items():
            pairing = dot2(b_vec, a_coroot)
            require(pairing in (0, 1, 2), f"Invalid Cartan pairing {pairing}")
            inter &= peirce[a_name][pairing]
        require(
            inter == set(R_SPACES[b_name]),
            f"Full idempotency Eq. (2.6.2) failed at {b_name}",
        )

    # Division grading: for each alpha in R_1 and nonzero x in V_alpha, Q(x)|_{V_alpha} is bijective
    for a_name, space in R_SPACES.items():
        for x in space:
            if x == V_ZERO:
                continue
            imgs = {Q_op(x, y) for y in space}
            require(imgs == set(space), f"Division grading failed at {a_name}, {x}")

    # Perfection witness identities in Lemma 3:
    u = (1, 0, 0)
    z = (0, 1, 0)
    for b in (1, 2, 3):
        v = (0, 0, b)
        val = h_add(trilinear(u, v, z), Q_op(u, Q_op(v, z)))
        require(val == (1, 0, b), f"Perfection identity failed at b={b}")
    val2 = h_add(trilinear(z, (0, 0, 1), u), Q_op(z, Q_op((0, 0, 1), u)))
    require(val2 == (0, 1, 1), "Symmetric perfection identity failed")


# ---------------------------------------------------------------------------
# 4. Explicit representation pi: St(V, R) -> PSp_4(F_3) = Sp_4(F_3)/{+-I_4}
# ---------------------------------------------------------------------------
OMEGA = (
    (0, 1, 0, 0),
    (2, 0, 0, 0),
    (0, 0, 0, 1),
    (0, 0, 2, 0),
)
I4 = (
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
)


def m4_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(4)) % 3 for j in range(4))
        for i in range(4)
    )


def m4_T(A):
    return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))


def m4_neg(A):
    return tuple(tuple((-A[i][j]) % 3 for j in range(4)) for i in range(4))


NEG_I4 = m4_neg(I4)


def is_sp4(A):
    return m4_mul(m4_mul(m4_T(A), OMEGA), A) == OMEGA


def m4_inv_sp(A):
    return m4_mul(m4_mul(m4_neg(OMEGA), m4_T(A)), OMEGA)


def psp_eq(A, B):
    return A == B or A == m4_neg(B)


def canon_psp(A):
    nA = m4_neg(A)
    return A if A < nA else nA


def kron(B, A):
    return tuple(
        tuple((B[i][j] * A[r][c]) % 3 for j in range(2) for c in range(2))
        for i in range(2)
        for r in range(2)
    )


def transvection(v, c):
    ov = [sum(OMEGA[j][k] * v[k] for k in range(4)) % 3 for j in range(4)]
    return tuple(
        tuple(((1 if i == j else 0) + c * v[i] * ov[j]) % 3 for j in range(4))
        for i in range(4)
    )


def verify_sp4_homomorphism_and_nonsplitting():
    I2 = ((1, 0), (0, 1))
    Iq = ((0, 2), (1, 0))
    Jq = ((1, 1), (1, 2))
    R1_m = ((1, 0), (0, 2))
    R2_m = ((0, 1), (1, 0))

    B_plus = [
        kron(R1_m, I2),  # h11(1)
        kron(R2_m, I2),  # h22(1)
        kron(I2, Iq),    # h12(1)
        kron(I2, Jq),    # h12(w)
    ]
    for idx, M in enumerate(B_plus):
        require(is_sp4(M), f"B_plus[{idx}] not in Sp_4(F_3)")

    # Unipotent conjugator W = I_4 + N with N^2 = 0, W^-1 = I_4 - N, W^3 = I_4
    N_mat = (
        (0, 1, 0, 2),
        (0, 0, 0, 0),
        (0, 2, 0, 2),
        (0, 0, 0, 0),
    )
    W_mat = (
        (1, 1, 0, 2),
        (0, 1, 0, 0),
        (0, 2, 1, 2),
        (0, 0, 0, 1),
    )
    W_inv_expected = (
        (1, 2, 0, 1),
        (0, 1, 0, 0),
        (0, 1, 1, 1),
        (0, 0, 0, 1),
    )
    ZERO4 = ((0, 0, 0, 0),) * 4
    require(m4_mul(N_mat, N_mat) == ZERO4, "N^2 != 0")
    require(is_sp4(W_mat), "W not in Sp_4(F_3)")
    require(m4_inv_sp(W_mat) == W_inv_expected, "W^-1 != I - N")
    require(m4_mul(W_mat, W_inv_expected) == I4, "W * W^-1 != I_4")
    require(m4_mul(m4_mul(W_mat, W_mat), W_mat) == I4, "W^3 != I_4")

    Ep = {}
    for u in V_ELEMS:
        a, c, b = u
        M = I4
        if a:
            M = m4_mul(M, B_plus[0])
        if c:
            M = m4_mul(M, B_plus[1])
        if b & 1:
            M = m4_mul(M, B_plus[2])
        if (b >> 1) & 1:
            M = m4_mul(M, B_plus[3])
        require(is_sp4(M), f"Ep({u}) not in Sp_4(F_3)")
        Ep[u] = M

    Em = {}
    for v in V_ELEMS:
        M = m4_mul(m4_mul(W_mat, Ep[v]), W_inv_expected)
        require(is_sp4(M), f"Em({v}) not in Sp_4(F_3)")
        Em[v] = M

    # Quadratic form match: Ep(u)^2 = (-1)^det(u) I_4
    for u in V_ELEMS:
        expected_sq = NEG_I4 if h_det(u) else I4
        require(m4_mul(Ep[u], Ep[u]) == expected_sq, f"Ep({u})^2 mismatch")

    # (St1): projective homomorphisms on V+ and V-
    for u in V_ELEMS:
        for u2 in V_ELEMS:
            require(
                psp_eq(m4_mul(Ep[u], Ep[u2]), Ep[h_add(u, u2)]),
                f"St1 failed on V+ for {u}, {u2}",
            )
            require(
                psp_eq(m4_mul(Em[u], Em[u2]), Em[h_add(u, u2)]),
                f"St1 failed on V- for {u}, {u2}",
            )

    # (St2): orthogonal root pairs (2e1 perp 2e2)
    for u in R_SPACES["2e1"]:
        for v in R_SPACES["2e2"]:
            require(
                psp_eq(m4_mul(Ep[u], Em[v]), m4_mul(Em[v], Ep[u])),
                "St2 failed for (2e1, 2e2)",
            )
    for u in R_SPACES["2e2"]:
        for v in R_SPACES["2e1"]:
            require(
                psp_eq(m4_mul(Ep[u], Em[v]), m4_mul(Em[v], Ep[u])),
                "St2 failed for (2e2, 2e1)",
            )

    # (St3): exhaustive check over all alpha != beta, all (u, v) in V_a x V_b, all z, y in V
    st3_count = 0
    for a_name, u_list in R_SPACES.items():
        for b_name, v_list in R_SPACES.items():
            if a_name == b_name:
                continue
            for u in u_list:
                epu = Ep[u]
                for v in v_list:
                    emv = Em[v]
                    lhs_m = Em[h_add(v, Q_op(v, u))]
                    rhs_p = Ep[h_add(u, Q_op(u, v))]
                    buv = m4_mul(
                        m4_mul(m4_inv_sp(lhs_m), epu),
                        m4_mul(emv, m4_inv_sp(rhs_p)),
                    )
                    buv_inv = m4_inv_sp(buv)
                    for z in V_ELEMS:
                        epz = Ep[z]
                        comm_p = m4_mul(
                            m4_mul(buv, epz), m4_mul(buv_inv, m4_inv_sp(epz))
                        )
                        rhs_p_val = Ep[
                            h_add(trilinear(u, v, z), Q_op(u, Q_op(v, z)))
                        ]
                        require(
                            psp_eq(comm_p, rhs_p_val),
                            f"St3+ failed for {u},{v},{z}",
                        )
                        emy = Em[z]
                        comm_m = m4_mul(
                            m4_mul(buv_inv, emy), m4_mul(buv, m4_inv_sp(emy))
                        )
                        rhs_m_val = Em[
                            h_add(trilinear(v, u, z), Q_op(v, Q_op(u, z)))
                        ]
                        require(
                            psp_eq(comm_m, rhs_m_val),
                            f"St3- failed for {u},{v},{z}",
                        )
                        st3_count += 2
    require(st3_count == 1280, f"Expected 1280 St3 checks, ran {st3_count}")

    # Injectivity of pi on U+ (order 16)
    u_plus_proj = {canon_psp(Ep[u]) for u in V_ELEMS}
    require(len(u_plus_proj) == 16, f"|pi(x_+(V+))| = {len(u_plus_proj)} != 16")

    # Three independent commutator obstructions in Sp_4(F_3) proving non-splitting:
    def comm_sp(A, B):
        return m4_mul(m4_mul(A, B), m4_mul(m4_inv_sp(A), m4_inv_sp(B)))

    c1 = comm_sp(Ep[(1, 0, 0)], Ep[(0, 1, 0)])
    c2 = comm_sp(Ep[(0, 0, 1)], Ep[(0, 0, 2)])
    c3 = comm_sp(Ep[(1, 0, 0)], Em[(0, 1, 0)])
    require(c1 == NEG_I4, "[Ep(h11(1)), Ep(h22(1))] != -I_4")
    require(c2 == NEG_I4, "[Ep(h12(1)), Ep(h12(w))] != -I_4")
    require(c3 == NEG_I4, "[Ep(h11(1)), Em(h22(1))] != -I_4")

    # Explicit transvection word and depth-<=3 projective transitivity witness (matching Lean proof):
    gens = [Ep[b] for b in V_BASIS] + [Em[b] for b in V_BASIS]
    tv_word = I4
    for idx in (0, 6, 1, 7, 2, 7):
        tv_word = m4_mul(tv_word, gens[idx])
    v0 = (0, 1, 0, 1)
    require(
        tv_word == m4_neg(transvection(v0, 1)),
        "Explicit 6-generator transvection word mismatch",
    )

    def canon_v(v):
        for x in v:
            if x != 0:
                return v if x == 1 else tuple((-y) % 3 for y in v)
        return v

    def mv(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4)) % 3 for i in range(4))

    pseen = {v0: 0}
    pq = deque([v0])
    while pq:
        cur_v = pq.popleft()
        d = pseen[cur_v]
        for g in gens:
            nxt_v = canon_v(mv(g, cur_v))
            if nxt_v not in pseen:
                pseen[nxt_v] = d + 1
                pq.append(nxt_v)
    require(len(pseen) == 40, f"Projective orbit size {len(pseen)} != 40")
    require(max(pseen.values()) == 3, f"Max projective depth {max(pseen.values())} != 3")

    # Full BFS surjectivity onto PSp_4(F_3) (order 25920)
    seen = {canon_psp(I4): I4}
    queue = [I4]
    idx = 0
    while idx < len(queue):
        cur = queue[idx]
        idx += 1
        for g in gens:
            nxt = m4_mul(cur, g)
            cn = canon_psp(nxt)
            if cn not in seen:
                seen[cn] = nxt
                queue.append(nxt)
    require(len(seen) == 25920, f"|Im(pi)| = {len(seen)} != 25920")

    # Exhaustive verification of 2-rank bound in Sp_4(F_3):
    invs = []
    for M in seen.values():
        if M != I4 and M != NEG_I4 and m4_mul(M, M) == I4:
            invs.append(M)
            invs.append(m4_neg(M))
    require(
        len(invs) == 90,
        f"Expected 90 non-central involutions in Sp_4(F_3), got {len(invs)}",
    )
    for g in invs:
        comm_g = [h for h in invs if m4_mul(g, h) == m4_mul(h, g)]
        require(
            set(comm_g) == {g, m4_neg(g)},
            "Found non-central involution commuting with >2 non-central involutions",
        )

    # Also verify exact match with SU_4(F_2) = <E_+(V+), E_-(V-)> <= GL_4(F_4) (order 25920)
    verify_su4_f2_order()

    return st3_count, len(seen), len(invs)


def verify_su4_f2_order():
    def m4f4_mul(A, B):
        return tuple(
            tuple(
                F4_ADD[
                    F4_ADD[F4_MUL[A[i][0]][B[0][j]]][F4_MUL[A[i][1]][B[1][j]]]
                ][
                    F4_ADD[F4_MUL[A[i][2]][B[2][j]]][F4_MUL[A[i][3]][B[3][j]]]
                ]
                for j in range(4)
            )
            for i in range(4)
        )

    def eu_plus(u):
        M = h_to_mat(u)
        return (
            (1, 0, M[0][0], M[0][1]),
            (0, 1, M[1][0], M[1][1]),
            (0, 0, 1, 0),
            (0, 0, 0, 1),
        )

    def eu_minus(v):
        M = h_to_mat(v)
        return (
            (1, 0, 0, 0),
            (0, 1, 0, 0),
            (M[0][0], M[0][1], 1, 0),
            (M[1][0], M[1][1], 0, 1),
        )

    I4_f4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    gens = [eu_plus(b) for b in V_BASIS] + [eu_minus(b) for b in V_BASIS]
    seen = {I4_f4}
    queue = [I4_f4]
    idx = 0
    while idx < len(queue):
        cur = queue[idx]
        idx += 1
        for g in gens:
            nxt = m4f4_mul(cur, g)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    require(len(seen) == 25920, f"|EU_4(F_2)| = {len(seen)} != 25920")
    for lam in (2, 3):
        sc = (
            (lam, 0, 0, 0),
            (0, lam, 0, 0),
            (0, 0, lam, 0),
            (0, 0, 0, lam),
        )
        require(sc not in seen, f"Nontrivial scalar {lam}*I_4 found in EU_4(F_2)")


def main():
    verify_f4()
    verify_jordan_pair_and_centroid()
    verify_root_grading_and_perfection()
    st3_count, psp4_order, inv_count = verify_sp4_homomorphism_and_nonsplitting()
    print("ALL CHECKS PASSED")
    print("  Target: ARXM-30122 (arXiv:1901.01313v1, Section 3.2(a), Conjecture (C))")
    print("  Counterexample: V = H_2(F_4, *), F = F_2 = Gamma(V), (R, R_1) = C_2^her")
    print("  dim_F(V_{e1+e2}) = 2 != 1; fully idempotent division grading verified")
    print(f"  St1 (512 checks), St2 (8 checks), St3 ({st3_count} checks) verified in PSp_4(F_3)")
    print("  Explicit 6-generator transvection -T_{(0,1,0,1),1} and 40-line projective orbit (depth <= 3) verified")
    print(f"  |Im(pi)| = |PSp_4(F_3)| = |SU_4(F_2)| = {psp4_order}")
    print(
        "  Commutator obstructions in Sp_4(F_3): "
        "[Ep(h11(1)), Ep(h22(1))] = [Ep(h12(1)), Ep(h12(w))] = [Ep(h11(1)), Em(h22(1))] = -I_4 != I_4"
    )
    print(
        f"  2-rank obstruction: all {inv_count} non-central involutions in Sp_4(F_3) "
        "yield max elementary abelian 2-subgroup order 4 < 16"
    )
    print("  Conclusion: St(V, R) is perfect and NOT centrally closed -> Conjecture (C) is FALSE.")


if __name__ == "__main__":
    main()
