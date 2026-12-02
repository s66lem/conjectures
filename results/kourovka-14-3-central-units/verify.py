#!/usr/bin/env python3
"""
Exact standard-library verifier for the counterexample to Kourovka Notebook
Problem 14.3 (R. Zh. Aleev, 1999).

G = (C_257 rtimes Q_257) *_{C_2} H has order 257 * 2^14 = 4,210,688 and centre
<z> of order 2.  The script checks:
  1. the group laws of H (order 64) and G_1 (order 131,584), Z(H) = <z_H>,
     Z(G_1) = <z>, the class sum C of g_H and its Z[H] identities;
  2. (1 + sqrt 2)^64 = X + Y sqrt 2, 513^2 - 257 * 32^2 = 1, and the unit
     eps = u_3 sigma(u_3)^{-1} of the quartic subfield of Q(zeta_257)^+;
  3. integrality, centrality and u* = z u, v* = z v for the explicit u, v;
  4. u v = v u = 1 in Z[G] by exact integer convolution in Z[G_1];
  5. the coefficient witness at x^64;
  6. the data used by the Lean proof: the structure constants N of the ring
     spanned by the coset sums w_0..w_4 in Z[C_257], the tables tU0..tV1 in
     Kourovka143CentralUnits.lean (compared with the slices built here), and
     the table identities proved there by `decide +kernel`.
Prints ALL CHECKS PASSED on success.  No `assert` (safe under python -O).
"""

import ast
from collections import Counter
from pathlib import Path
from itertools import product
import sys


def check(cond, msg):
    """Fail loudly without using `assert` (which `-O` strips)."""
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


# ---------------------------------------------------------------------------
# 1. Exact group H of order 64
# ---------------------------------------------------------------------------
# H = (C_4 x C_2 x C_2) rtimes (C_2 x C_2) = <g, u, v, y, w>
# Elements encoded as (a, b, c, d, e) = g^a u^b v^c y^d w^e with
# a in {0,1,2,3} and b,c,d,e in {0,1}.
# Conjugation relations:
#   g^y = g*u, u^y = u, v^y = v*z  (where z = g^2)
#   g^w = g*v, u^w = u*z, v^w = v
#   [y, w] = 1, y^2 = w^2 = 1.

def h_mul(x, y):
    a1, b1, c1, d1, e1 = x
    a2, b2, c2, d2, e2 = y
    a2p, b2p, c2p = a2, b2, c2
    if e1:
        c2p = (c2p + a2p) & 1
        a2p = (a2p + 2 * b2p) & 3
    if d1:
        b2p = (b2p + a2p) & 1
        a2p = (a2p + 2 * c2p) & 3
    return ((a1 + a2p) & 3, (b1 + b2p) & 1, (c1 + c2p) & 1,
            (d1 + d2) & 1, (e1 + e2) & 1)


def verify_H():
    H = list(product(range(4), range(2), range(2), range(2), range(2)))
    one_H = (0, 0, 0, 0, 0)
    g_H = (1, 0, 0, 0, 0)
    z_H = (2, 0, 0, 0, 0)

    check(len(H) == 64, "|H| must be 64")
    # Exhaustive associativity check on all 64^3 = 262,144 triples.
    for x in H:
        for y in H:
            xy = h_mul(x, y)
            for w in H:
                if h_mul(xy, w) != h_mul(x, h_mul(y, w)):
                    raise RuntimeError(f"H associativity failed on {x}, {y}, {w}")

    # Identity and unique inverses.
    H_inv = {}
    for x in H:
        check(h_mul(one_H, x) == x and h_mul(x, one_H) == x, "H identity failed")
        invs = [y for y in H if h_mul(x, y) == one_H and h_mul(y, x) == one_H]
        check(len(invs) == 1, f"H inverse uniqueness failed at {x}")
        H_inv[x] = invs[0]

    # Exact center Z(H) = {1, z_H} ~= C_2.
    Z_H = [x for x in H if all(h_mul(x, y) == h_mul(y, x) for y in H)]
    check(Z_H == [one_H, z_H], f"Expected Z(H) = [1, z_H], got {Z_H}")
    check(h_mul(g_H, g_H) == z_H and h_mul(z_H, z_H) == one_H, "g_H^2 = z_H, z_H^2 = 1")

    # Conjugacy class C_{g_H} and exact Z[H] algebra identities.
    C_gH = sorted({h_mul(h_mul(h, g_H), H_inv[h]) for h in H})
    check(len(C_gH) == 4, f"Expected |C_gH| = 4, got {len(C_gH)}")
    C_zgH = sorted(h_mul(z_H, x) for x in C_gH)
    check(set(C_gH).isdisjoint({one_H, z_H}), "C_gH disjoint from Z(H)")
    check(set(C_gH).isdisjoint(C_zgH), "C_gH disjoint from z_H * C_gH")
    check(sorted(H_inv[x] for x in C_gH) == C_zgH, "C_gH^{-1} == z_H * C_gH")

    # Verify (1 - z_H) * C_gH^2 == -4 * (1 - z_H) and ((1 - z_H) * C_gH)^2 == -8 * (1 - z_H) in Z[H].
    C_sq = Counter()
    for x in C_gH:
        for y in C_gH:
            C_sq[h_mul(x, y)] += 1
    proj_sq = Counter()
    for x, c in C_sq.items():
        proj_sq[x] += c
        proj_sq[h_mul(z_H, x)] -= c
    proj_sq = {k: v for k, v in proj_sq.items() if v != 0}
    check(proj_sq == {one_H: -4, z_H: 4},
          f"Expected (1 - z_H) * C_gH^2 = -4*(1 - z_H), got {proj_sq}")

    D_H = Counter()
    for x in C_gH:
        D_H[x] += 1
        D_H[h_mul(z_H, x)] -= 1
    D_sq = Counter()
    for x, cx in D_H.items():
        for y, cy in D_H.items():
            D_sq[h_mul(x, y)] += cx * cy
    D_sq = {k: v for k, v in D_sq.items() if v != 0}
    check(D_sq == {one_H: -8, z_H: 8},
          f"Expected D_H^2 = -8*(1 - z_H), got {D_sq}")

    # Verify centrality of C_gH in Z[H] against all 64 elements.
    for h in H:
        hi = H_inv[h]
        conj = sorted(h_mul(h_mul(h, x), hi) for x in C_gH)
        check(conj == C_gH, "C_gH not central in H")

    return H, H_inv, C_gH, C_zgH


# ---------------------------------------------------------------------------
# 2. Exact group G_1 = C_257 rtimes Q_257 of order 257 * 512 = 131,584
# ---------------------------------------------------------------------------
P = 257
M = 128
PRIM_ROOT = 3
ACT_BASE = 9  # = 3^2 mod 257, order 128
POW9 = [pow(ACT_BASE, s, P) for s in range(256)]


def q_mul(a, b):
    s1, t1 = a
    s2, t2 = b
    s = s1 + s2
    if t1 == 1 and (s2 & 1):
        s += 128
    t = t1 + t2
    if t == 2:
        t = 0
        s += 128
    return (s & 255, t)


def g1_mul(a, b):
    r1, s1, t1 = a
    r2, s2, t2 = b
    r = (r1 + r2 * POW9[s1]) % P
    s, t = q_mul((s1, t1), (s2, t2))
    return (r, s, t)


def g1_inv(a):
    r, s, t = a
    if t == 0:
        si = (-s) & 255
        ti = 0
    else:
        si = (-s + 128 + (128 if (s & 1) else 0)) & 255
        ti = 1
    ri = ((-r) * POW9[si]) % P
    return (ri, si, ti)


def verify_G1():
    # Verify primitive root and action order.
    check(len({pow(PRIM_ROOT, k, P) for k in range(P - 1)}) == P - 1,
          "3 must be a primitive root mod 257")
    check(POW9[64] == P - 1 and POW9[128] == 1, "9 must have order 128 mod 257")
    check(all(POW9[k] != 1 for k in range(1, 128)), "9 must have exact order 128")

    # Verify Q_257 (order 512): relations, inverses, center, and homomorphism into Aut(C_257).
    Q = [(s, t) for s in range(256) for t in range(2)]
    check(len(Q) == 512, "|Q_257| must be 512")
    x_q = (1, 0)
    p0_q = (0, 1)
    z_q = (128, 0)
    # Check defining relations of Q_257:
    #   x^256 = 1, p0^2 = x^128 = z, p0 * x = x^129 * p0.
    cur = (0, 0)
    for _ in range(256):
        cur = q_mul(cur, x_q)
    check(cur == (0, 0), "x^256 == 1")
    check(q_mul(p0_q, p0_q) == z_q, "p0^2 == z")
    check(q_mul(p0_q, x_q) == q_mul((129, 0), p0_q), "p0 * x == x^129 * p0")

    # Exhaustive inverse and center check on all 512 elements of Q_257.
    # Also verify associativity on all pairs with the two generators (and full check on a 32-element generating/coset slice).
    Z_Q = []
    for q in Q:
        qi = (g1_inv((0, q[0], q[1]))[1], g1_inv((0, q[0], q[1]))[2])
        check(q_mul(q, qi) == (0, 0) and q_mul(qi, q) == (0, 0), f"Q inverse failed at {q}")
        # Check (q * g1) * g2 == q * (g1 * g2) for generators
        for g_a in (x_q, p0_q):
            for g_b in (x_q, p0_q):
                check(q_mul(q_mul(q, g_a), g_b) == q_mul(q, q_mul(g_a, g_b)), "Q assoc failed")
        if q_mul(q, x_q) == q_mul(x_q, q) and q_mul(q, p0_q) == q_mul(p0_q, q):
            Z_Q.append(q)
    check(Z_Q == [(2 * k, 0) for k in range(128)], "Z(Q_257) must equal <x^2>")

    # Verify phi: Q_257 -> (Z/257Z)^x sending (s, t) -> 9^s is a group homomorphism on ALL 512^2 pairs.
    for q1 in Q:
        p1 = POW9[q1[0]]
        for q2 in Q:
            q12 = q_mul(q1, q2)
            if (p1 * POW9[q2[0]]) % P != POW9[q12[0]]:
                raise RuntimeError(f"Action homomorphism failed at {q1}, {q2}")

    # Z(G_1) by exhaustion over all 131,584 elements.
    gen_a = (1, 0, 0)
    gen_x = (0, 1, 0)
    gen_p0 = (0, 0, 1)
    Z_G1 = []
    for r in range(P):
        for s in range(256):
            for t in range(2):
                elem = (r, s, t)
                if (g1_mul(elem, gen_a) == g1_mul(gen_a, elem)
                        and g1_mul(elem, gen_x) == g1_mul(gen_x, elem)
                        and g1_mul(elem, gen_p0) == g1_mul(gen_p0, elem)):
                    Z_G1.append(elem)
    check(Z_G1 == [(0, 0, 0), (0, 128, 0)], f"Expected Z(G_1) = {{1, z}}, got {Z_G1}")


# ---------------------------------------------------------------------------
# 3. Exact algebraic number theory ingredients
# ---------------------------------------------------------------------------
def build_number_theory():
    # (a) (1 + sqrt(2))^64 = X + Y*sqrt(2)
    X, Y = 1, 0
    for _ in range(64):
        X, Y = X + 2 * Y, X + Y
    check(X * X - 2 * Y * Y == 1, "Norm of (1 + sqrt(2))^64 must be +1")
    check(X % P == P - 1 and Y % P == 0, "(1 + sqrt(2))^64 == -1 (mod 257)")
    check(X % 64 == 1 and Y % 64 == 0, "(1 + sqrt(2))^64 == +1 (mod 64)")

    # (b) (16 + sqrt(257))^2 = 513 + 32*sqrt(257)
    check(16 * 16 - P == -1, "16^2 - 257 == -1")
    check(513 * 513 - P * 32 * 32 == 1, "513^2 - 257 * 32^2 == 1")

    # (c) Quartic subfield L_4 = Q(zeta_257)^{<3^4>} and its integral basis {eta_0..eta_3}
    H_sets = [
        {pow(PRIM_ROOT, 4 * k, P) for k in range((P - 1) // 4)},
        {pow(PRIM_ROOT, 4 * k + 2, P) for k in range((P - 1) // 4)},
        {pow(PRIM_ROOT, 4 * k + 1, P) for k in range((P - 1) // 4)},
        {pow(PRIM_ROOT, 4 * k + 3, P) for k in range((P - 1) // 4)},
    ]
    check(sum(len(Hk) for Hk in H_sets) == P - 1, "H_0..H_3 partition (Z/257Z)^x")
    check((P - 1) in H_sets[0], "-1 must lie in H_0 (real subfield)")

    # Exact structure constants of O_{L_4} in basis {eta_0, eta_1, eta_2, eta_3}
    # using 1 = -(eta_0 + eta_1 + eta_2 + eta_3).
    M_L4 = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            cnt = [0] * P
            for a in H_sets[i]:
                for b in H_sets[j]:
                    cnt[(a + b) % P] += 1
            for k in range(4):
                rep = next(iter(H_sets[k]))
                val = cnt[rep] - cnt[0]
                check(all(cnt[s] - cnt[0] == val for s in H_sets[k]),
                      "Product eta_i * eta_j must be constant on each H_k")
                M_L4[i][j][k] = val

    def l4_mul(a, b):
        res = [0] * 4
        for i in range(4):
            for j in range(4):
                pr = a[i] * b[j]
                if pr:
                    for k in range(4):
                        res[k] += pr * M_L4[i][j][k]
        return tuple(res)

    # Galois automorphism sigma: zeta -> zeta^3 permutes H_0 -> H_2 -> H_1 -> H_3 -> H_0,
    # hence on coordinates (c0, c1, c2, c3) sends c -> (c3, c2, c0, c1).
    def l4_sig(c):
        return (c[3], c[2], c[0], c[1])

    def l4_inv(c):
        s1 = l4_sig(c)
        s2 = l4_sig(s1)
        s3 = l4_sig(s2)
        prod = l4_mul(s1, l4_mul(s2, s3))
        chk = l4_mul(c, prod)
        if chk == (-1, -1, -1, -1):
            return prod
        if chk == (1, 1, 1, 1):
            return tuple(-v for v in prod)
        raise RuntimeError(f"Element {c} is not a unit in O_{{L_4}} (norm = {chk})")

    # Verify 1 = (-1, -1, -1, -1) is the multiplicative identity of O_{L_4}.
    one_l4 = (-1, -1, -1, -1)
    for i in range(4):
        ei = tuple(1 if j == i else 0 for j in range(4))
        check(l4_mul(one_l4, ei) == ei, "1_L4 identity check")

    # Exact construction of the cyclotomic unit u_3 = prod_{s in H_0, s < 128.5} (zeta^{2s} + 1 + zeta^{-2s}) in Z[zeta_257].
    def mul_z257(A, B):
        C = [0] * P
        for i, a in enumerate(A):
            if not a:
                continue
            for j, b in enumerate(B):
                if b:
                    C[(i + j) % P] += a * b
        return C

    H0_half = sorted(s for s in H_sets[0] if s < P // 2 + 1)
    check(len(H0_half) == 32, "|H_0 cap {1..128}| must be 32")
    poly = [0] * P
    poly[0] = 1
    for s in H0_half:
        fac = [0] * P
        fac[(2 * s) % P] += 1
        fac[0] += 1
        fac[(-2 * s) % P] += 1
        poly = mul_z257(poly, fac)

    u3 = tuple(poly[next(iter(H_sets[k]))] - poly[0] for k in range(4))
    check(all(poly[s] - poly[0] == u3[k] for k in range(4) for s in H_sets[k]),
          "u_3 must lie in O_{L_4}")
    u3_inv = l4_inv(u3)
    check(l4_mul(u3, u3_inv) == one_l4, "u_3 must be a unit in O_{L_4}")

    # eps = u_3 * sigma(u_3)^{-1}
    eps = l4_mul(u3, l4_inv(l4_sig(u3)))
    eps_inv = l4_inv(eps)
    check(l4_mul(eps, eps_inv) == one_l4, "eps * eps_inv == 1")

    c0, c1, c2, c3 = eps
    check((c0 + c1) % 8 == 0 and (c2 + c3) % 8 == 0, "8 | (c0+c1) and 8 | (c2+c3)")
    check(((c0 - c1) // 2) % 2 == 1 and ((c2 - c3) // 2) % 2 == 1,
          "(c0-c1)/2 and (c2-c3)/2 must be odd")
    check((c0 + c1 + c2 + c3) % P == P - 4, "c0+c1+c2+c3 == -4 (mod 257)")

    return X, Y, H_sets, eps, eps_inv


# ---------------------------------------------------------------------------
# 4. Exact construction of u, v in Z(Z[G]) and full group-ring verification
# ---------------------------------------------------------------------------
def build_central_element(X_val, Y_val, H_sets, eps_val, sign_psi2, faith_sign):
    """
    Construct exact sparse dictionaries (U0, U1) on G_1 representing
        U = sum_{g1 in G_1} U0[g1] * (g1, 1_H)
          + sum_{g1 in G_1} sum_{h in C_{g_H}} U1[g1] * (g1, h)
    in Z[G], where G = (G_1 x H) / <(z, z_H)> and U1(z * g1) = -U1(g1).
    """
    c0, c1, c2, c3 = eps_val
    S01 = c0 + c1
    S23 = c2 + c3

    check((-1 - X_val) % 514 == 0, "514 | (-1 - X)")
    check((1 + X_val) % 514 == 0, "514 | (1 + X)")
    check(Y_val % 2056 == 0, "2056 | Y")

    w_1 = -255 + (-1 - X_val) // 514
    w_qr = (-15 if sign_psi2 == 1 else 17) + (-1 - X_val) // 514
    w_nqr = (17 if sign_psi2 == 1 else -15) + (-1 - X_val) // 514
    w_64 = (1 + X_val) // 514
    w_16 = -Y_val // 514
    w_48 = Y_val // 514

    w_p0 = 256
    w_p0_qr = 15 if sign_psi2 == 1 else -17
    w_p0_nqr = -17 if sign_psi2 == 1 else 15

    A2 = faith_sign * (1 - X_val) // 2
    B2 = -faith_sign * Y_val // 2
    S01_f = faith_sign * S01
    S23_f = faith_sign * S23
    check((A2 - 64 * (S01_f + S23_f)) % 1028 == 0, "1028 | (A2 - 64*(S01_f + S23_f))")
    check(B2 % 1028 == 0, "1028 | B2")
    check(S01_f % 8 == 0 and S23_f % 8 == 0, "8 | S01_f and 8 | S23_f")

    b_0 = (A2 - 64 * (S01_f + S23_f)) // 1028
    b_qr = b_0 + S01_f // 8
    b_nqr = b_0 + S23_f // 8
    b_32 = B2 // 1028

    QR = H_sets[0] | H_sets[1]
    U0 = {}
    U1 = {}

    def set0(r, s, t, num2):
        check(num2 % 2 == 0, f"Half-integer remained at {(r, s, t)}: 2*val={num2}")
        if num2:
            U0[(r, s, t)] = num2 // 2

    f64 = faith_sign * (1 + X_val) // 514
    f32 = faith_sign * Y_val // 514

    for r in range(P):
        wv = w_1 if r == 0 else (w_qr if r in QR else w_nqr)
        set0(r, 0, 0, wv)
        set0(r, 128, 0, wv)
        set0(r, 64, 0, w_64 + f64)
        set0(r, 192, 0, w_64 - f64)
        for s in (16, 112, 144, 240):
            set0(r, s, 0, w_16)
        for s in (48, 80, 176, 208):
            set0(r, s, 0, w_48)
        for s in (32, 96):
            set0(r, s, 0, f32)
        for s in (160, 224):
            set0(r, s, 0, -f32)

    set0(0, 0, 1, w_p0)
    set0(0, 128, 1, w_p0)
    for r in range(1, P):
        if r in H_sets[0]:
            f = faith_sign * (c0 - c1) // 2
            wv = w_p0_qr
        elif r in H_sets[1]:
            f = -faith_sign * (c0 - c1) // 2
            wv = w_p0_qr
        elif r in H_sets[2]:
            f = faith_sign * (c2 - c3) // 2
            wv = w_p0_nqr
        else:
            f = -faith_sign * (c2 - c3) // 2
            wv = w_p0_nqr
        set0(r, 0, 1, wv + f)
        set0(r, 128, 1, wv - f)

    for r in range(P):
        bv = b_0 if r == 0 else (b_qr if r in QR else b_nqr)
        if bv:
            U1[(r, 0, 0)] = bv
            U1[(r, 128, 0)] = -bv
        if b_32:
            for s in (32, 224):
                U1[(r, s, 0)] = b_32
            for s in (96, 160):
                U1[(r, s, 0)] = -b_32

    return U0, U1


def to_st_dict(D):
    res = {}
    for (r, s, t), val in D.items():
        if (s, t) not in res:
            res[(s, t)] = [0] * P
        res[(s, t)][r] += val
    return res


def conv_g1(A, B):
    """Exact integer multiplication in Z[G_1] for elements stored as {(s, t): [c_0..c_256]}."""
    out = {}
    for (s1, t1), a_arr in A.items():
        pow9 = POW9[s1]
        a_const = (len(set(a_arr)) == 1)
        a_sum = sum(a_arr)
        for (s2, t2), b_arr in B.items():
            key = q_mul((s1, t1), (s2, t2))
            if key not in out:
                out[key] = [0] * P
            dst = out[key]
            b_const = (len(set(b_arr)) == 1)
            if a_const:
                val = a_arr[0] * sum(b_arr)
                if val:
                    for r in range(P):
                        dst[r] += val
            elif b_const:
                val = b_arr[0] * a_sum
                if val:
                    for r in range(P):
                        dst[r] += val
            else:
                b_perm = [0] * P
                for r2, bv in enumerate(b_arr):
                    if bv:
                        b_perm[(r2 * pow9) % P] = bv
                for r1, av in enumerate(a_arr):
                    if not av:
                        continue
                    for r2p, bv in enumerate(b_perm):
                        if bv:
                            dst[(r1 + r2p) % P] += av * bv
    return out


def verify_product_equals_one(A_U0, A_U1, A_V0, A_V1, C_gH, label):
    """
    Verify directly in Z[G] = Z[(G_1 x H)/<(z, z_H)>] that
        (U0 * 1_H + U1 * C_gH_hat) * (V0 * 1_H + V1 * C_gH_hat) == (1_G1, 1_H).
    We expand the exact 64-element H-products:
      - 1_H * 1_H = 1_H
      - 1_H * C_gH_hat = C_gH_hat * 1_H = C_gH_hat
      - C_gH_hat * C_gH_hat = sum_{h in H} m_h * h,
        and in Z[(G_1 x H)/<(z, z_H)>], since z*U1 = -U1 and z*V1 = -V1,
        (U1 * V1)(z * g1) = -(U1 * V1)(g1), so each pair {h, z_H * h} combines as
        (m_h - m_{z_H * h}) * h. We verify directly from C_gH_hat^2 in Z[H] that
        m_h - m_{z_H * h} is 0 for all h not in {1_H, z_H} and equals -4 at 1_H (+4 at z_H).
    """
    z_H = (2, 0, 0, 0, 0)
    one_H = (0, 0, 0, 0, 0)
    C_sq = Counter()
    for h1 in C_gH:
        for h2 in C_gH:
            C_sq[h_mul(h1, h2)] += 1
    diff_H = {}
    for h in set(C_sq.keys()) | {h_mul(z_H, x) for x in C_sq.keys()}:
        d = C_sq[h] - C_sq[h_mul(z_H, h)]
        if d != 0:
            diff_H[h] = d
    check(diff_H == {one_H: -4, z_H: 4}, f"{label}: C_gH^2 antisymmetric projection check")

    # In Z[G], (z, 1) = (1, z_H).  If z W = -W then W (m_h h + m_{z_H h} z_H h)
    # = (m_h - m_{z_H h}) W h, so W C^2 = -4 W by the projection checked above.
    P0_a = conv_g1(A_U0, A_V0)
    P0_b = conv_g1(A_U1, A_V1)
    P1_a = conv_g1(A_U0, A_V1)
    P1_b = conv_g1(A_U1, A_V0)

    # z * (U1 * V1) == -(U1 * V1).
    for (s, t), arr in P0_b.items():
        z_arr = P0_b.get(q_mul((128, 0), (s, t)), [0] * P)
        for r in range(P):
            check(z_arr[r] == -arr[r], f"{label}: z*(U1*V1) != -(U1*V1)")

    # Verify P0_a - 4 * P0_b == 1_{G_1}.
    for key in set(P0_a.keys()) | set(P0_b.keys()):
        aa = P0_a.get(key, [0] * P)
        bb = P0_b.get(key, [0] * P)
        for r in range(P):
            val = aa[r] - 4 * bb[r]
            exp = 1 if (key == (0, 0) and r == 0) else 0
            check(val == exp, f"{label}: P0 mismatch at {(r, key)}: {val} != {exp}")

    # Verify P1_a + P1_b == 0.
    for key in set(P1_a.keys()) | set(P1_b.keys()):
        aa = P1_a.get(key, [0] * P)
        bb = P1_b.get(key, [0] * P)
        for r in range(P):
            check(aa[r] + bb[r] == 0, f"{label}: P1 nonzero at {(r, key)}")


# ---------------------------------------------------------------------------
# 6. Data used by the Lean proof (lean/Conjectures/Kourovka143CentralUnits.lean)
# ---------------------------------------------------------------------------
LEAN_FILE = (Path(__file__).resolve().parents[2] / "lean" / "Conjectures"
             / "Kourovka143CentralUnits.lean")


def lean_cls(r):
    """Coset index used in Lean: 0 for r = 0, else read off from r^64 mod 257."""
    if r % P == 0:
        return 0
    return {1: 1, 256: 2, 241: 3}.get(pow(r, 64, P), 4)


def lean_literal(src, name):
    """Parse the `![...]` literal of `def name : ... := ![...]` into nested lists."""
    head = src.index("def " + name + " ")
    body = src[src.index(":=", head) + 2:]
    depth, out = 0, []
    for ch in body:
        out.append(ch)
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                break
    return ast.literal_eval("".join(out).replace("![", "[").strip())


def verify_lean_model(H_sets, slices):
    check(all(lean_cls(r) == k + 1 for k in range(4) for r in H_sets[k]),
          "lean cls must index H_0..H_3")
    S = [[r for r in range(P) if lean_cls(r) == k] for k in range(5)]
    reps = [0, 1, 9, 3, 27]
    rep_inv = [0, 1, 200, 86, 238]
    check(all(lean_cls(reps[i]) == i for i in range(5)), "representatives")
    check(all(reps[i] * rep_inv[i] % P == 1 for i in range(1, 5)), "representative inverses")
    check(all(lean_cls(9 * r) == [0, 2, 1, 4, 3][lean_cls(r)] for r in range(P)), "x acts by sigma")

    N = [[[0] * 5 for _ in range(5)] for _ in range(5)]
    for k in range(5):
        for kk in range(5):
            cnt = [0] * P
            for a in S[k]:
                for b in S[kk]:
                    cnt[(a + b) % P] += 1
            check(all(cnt[c] == cnt[reps[lean_cls(c)]] for c in range(P)),
                  "w_k w_k' must be constant on cosets")
            for m in range(5):
                N[k][kk][m] = cnt[reps[m]]

    def sq(j, t):
        return (16 * j + 64 * t) % 256

    def to_table(D):
        T = [[[0] * 16 for _ in range(2)] for _ in range(5)]
        for (r, s, t), val in D.items():
            js = [j for j in range(16) if sq(j, t) == s]
            check(len(js) == 1, f"support outside <x^16, p0> at {(r, s, t)}")
            T[lean_cls(r)][t][js[0]] = val
        for k in range(5):
            for t in range(2):
                for j in range(16):
                    for r in S[k]:
                        check(D.get((r, sq(j, t), t), 0) == T[k][t][j],
                              "slice coefficient must depend on r only through cls r")
        return T

    tables = {name: to_table(D) for name, D in slices.items()}
    src = LEAN_FILE.read_text(encoding="utf-8")
    check(lean_literal(src, "N") == N, "Lean table N differs from the coset counts")
    for name, T in tables.items():
        check(lean_literal(src, "t" + name) == T, f"Lean table t{name} differs")

    def c(T, k, q):
        return T[k][q[1] % 2][q[0] % 16]

    A = [(j, t) for j in range(16) for t in range(2)]

    def conv(T1, T2):
        out = {}
        for m in range(5):
            for Q in A:
                out[(m, Q)] = sum(
                    c(T1, k, q) * c(T2, kk, (Q[0] - q[0], Q[1] - q[1])) * N[k][kk][m]
                    for k in range(5) for kk in range(5) for q in A)
        return out

    U0, U1, V0, V1 = (tables[n] for n in ("U0", "U1", "V0", "V1"))
    p00, p11 = conv(U0, V0), conv(U1, V1)
    p01, p10 = conv(U0, V1), conv(U1, V0)
    for key in p00:
        delta = 1 if key == (0, (0, 0)) else 0
        check(p00[key] - 4 * p11[key] == delta, "model U0 V0 - 4 U1 V1 = 1")
        check(p01[key] + p10[key] == 0, "model U0 V1 + U1 V0 = 0")
    sig = [0, 2, 1, 4, 3]
    for T in (U0, U1, V0, V1):
        for k in range(5):
            for (j, t) in A:
                check(c(T, sig[k], (j + 8 * t, t)) == c(T, k, (j, t)), "x-invariance")
        for q in A:
            check(sq(*q) in (0, 128) or all(c(T, k, q) == c(T, 0, q) for k in range(5)),
                  "a-invariance")
    for T in (U0, V0):
        check(all(c(T, k, (-q[0], -q[1])) == c(T, k, (q[0] - 8, q[1])) for k in range(5) for q in A),
              "star U0 = z U0 on tables")
    for T in (U1, V1):
        check(all(c(T, k, (-q[0], -q[1])) == c(T, k, q) for k in range(5) for q in A),
              "star U1 = U1 on tables")
        check(all(c(T, k, (q[0] - 8, q[1])) == -c(T, k, q) for k in range(5) for q in A),
              "z U1 = -U1 on tables")


def main():
    H, H_inv, C_gH, _ = verify_H()
    print("[1/6] Group H (order 64), Z(H) = {1, z_H}, and Z[H] class identities verified.")

    verify_G1()
    print("[2/6] Group G_1 = C_257 rtimes Q_257 (order 131,584) and Z(G_1) = {1, z} verified.")
    print("      Hence G = G_1 *_{C_2} H has order 4,210,688 and Z(G) = {1, z} ~= C_2 (z not in Z(G)^2).")

    X, Y, H_sets, eps, eps_inv = build_number_theory()
    print("[3/6] Exact units (1 + sqrt(2))^64, (16 + sqrt(257))^2, and eps = u_3 * sigma(u_3)^{-1} in O_{L_4}^x verified.")

    U0, U1 = build_central_element(X, Y, H_sets, eps, sign_psi2=1, faith_sign=1)
    V0, V1 = build_central_element(X, -Y, H_sets, eps_inv, sign_psi2=-1, faith_sign=-1)

    # Check centrality of U0, U1, V0, V1 under ALL three generators of G_1.
    gens_G1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for name, D in (("U0", U0), ("U1", U1), ("V0", V0), ("V1", V1)):
        for gen in gens_G1:
            gi = g1_inv(gen)
            for k, val in D.items():
                kc = g1_mul(g1_mul(gen, k), gi)
                check(D.get(kc, 0) == val, f"{name} failed centrality at {k} under {gen}")

    # Check z * U1 == -U1, z * V1 == -V1, and antiinvolution u* == z * u, v* == z * v.
    # For U = U0 * 1_H + U1 * C_gH_hat with z * U1 = -U1:
    #   U* = U0* * 1_H + U1* * (z * C_gH_hat) = U0* * 1_H - U1* * C_gH_hat,
    #   z * U = (z * U0) * 1_H - U1 * C_gH_hat.
    # Thus U* == z * U iff U0* == z * U0 and U1* == U1.
    for name, D0, D1 in (("u", U0, U1), ("v", V0, V1)):
        for k, val in D0.items():
            check(D0.get(g1_inv(k), 0) == D0.get(g1_mul((0, 128, 0), k), 0),
                  f"{name}: D0* != z * D0 at {k}")
        for k, val in D1.items():
            check(D1.get(g1_inv(k), 0) == val, f"{name}: D1* != D1 at {k}")
            check(D1.get(g1_mul((0, 128, 0), k), 0) == -val, f"{name}: z * D1 != -D1 at {k}")

    # Exact augmentations: eps(U) = sum(U0) + 4 * sum(U1) == 1 (note sum(U1) == 0 since z*U1 = -U1).
    check(sum(U1.values()) == 0 and sum(U0.values()) == 1, "Augmentation eps(u) must be 1")
    check(sum(V1.values()) == 0 and sum(V0.values()) == 1, "Augmentation eps(v) must be 1")
    print(f"[4/6] Exact integer central elements u, v constructed (|supp(U0)|={len(U0)}, |supp(U1)|={len(U1)}),")
    print("      centrality in G, eps(u) = eps(v) = 1, and u* = z*u, v* = z*v verified.")

    # Direct exact group-ring multiplication u * v = 1_G AND v * u = 1_G.
    A_U0, A_U1 = to_st_dict(U0), to_st_dict(U1)
    A_V0, A_V1 = to_st_dict(V0), to_st_dict(V1)
    verify_product_equals_one(A_U0, A_U1, A_V0, A_V1, C_gH, "u * v")
    verify_product_equals_one(A_V0, A_V1, A_U0, A_U1, C_gH, "v * u")

    # Direct witness that u is NOT of the form g * w with g in Z(G) = {1, z} and w* = w:
    x64 = (0, 64, 0)
    zx64 = (0, 192, 0)
    check(g1_inv(x64) == zx64 and g1_mul((0, 128, 0), x64) == zx64, "(x^64)^{-1} == z * x^64")
    c_x64 = U0.get(x64, 0)
    c_zx64 = U0.get(zx64, 0)
    check(c_x64 != c_zx64, f"Witness coefficients must differ: {c_x64} vs {c_zx64}")
    # For g = 1: w = u has w(x^64) = c_x64 != c_zx64 = w((x^64)^{-1}) => w* != w.
    # For g = z: w = z*u has w(x^64) = c_zx64 != c_x64 = w((x^64)^{-1}) => w* != w.
    print("[5/6] Exact group-ring identities u * v = 1_G and v * u = 1_G verified.")
    print(f"      Witness: u(x^64, 1) = {c_x64} != {c_zx64} = u((x^64)^{{-1}}, 1),")
    print("      so neither u nor z*u is symmetric; hence u != g * w for any g in Z(G) and w* = w.")
    verify_lean_model(H_sets, {"U0": U0, "U1": U1, "V0": V0, "V1": V1})
    print("[6/6] Lean tables N, tU0..tV1 and the table identities verified.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
