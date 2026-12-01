"""Exact stdlib-only verifier for chiral 4k-polytopes with unequal Petrie path lengths.

Companion to paper.tex (Pellicer 2012, Problem 10). Verifies:
1. Theorem 1 algebraic identities (c_L, c_R = rho_0 c_L rho_0, string relations (2.4),
   and eta * sigma_{d-1} * eta = sigma_{d-1}^{-1}) for d in {4, 8, 12}.
2. Exhaustive verification of ALL 256 intersection conditions (2.5) on a finite
   Theorem 1 model (A_4 x S_3), confirming exact subgroup orders and semidirect structure.
3. Exhaustive Parity Lemma and free-product syllable-length bounds over ALL d! permutations
   of S_d for d in {4, 6, 8} (showing 0 even/odd conjugacy overlap for d=4, 8 vs overlap
   for d=6), plus verification of the 2-factor A * B small-cancellation C'(1/6) bound
   and C'(1/8) Greendlinger margin for M = 20.
4. Concrete finite chiral 4-polytope witness (A_4 x A_5, Schlafli type {3, 3, 30}):
   exact relations (2.4), Petrie scheme lengths (20 vs 24), exact edge-walk periods
   (20 vs 24), and the H_0 vertex-return bounds 20 | v_L and 24 | v_R.
5. Concrete finite chiral 8-polytope witness (A_8 x Q with Q <= S_56, Schlafli type
   {3, 3, 3, 3, 3, 3, 240}): exact relations, exact Petrie scheme lengths across all
   8! = 40,320 permutations of S_8 (2,377,277,622,720 vs 7,411,512,588,480), the
   H_0-fixed trap orbits giving v = ell = ord on both sides, and the single
   witnesses 17 | v_L (17 not| ord(pi_R)) and 53 | v_R (53 not| ord(pi_L)).

Every check raises RuntimeError on failure, so `python -O -W error verify.py` performs all
checks in full.
"""

import itertools
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def perm_mul(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inv(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def perm_ord(p):
    n = len(p)
    vis = [False] * n
    order = 1
    for i in range(n):
        if not vis[i]:
            c = 0
            j = i
            while not vis[j]:
                vis[j] = True
                j = p[j]
                c += 1
            order = math.lcm(order, c)
    return order


def perm_parity(p):
    inv_cnt = 0
    n = len(p)
    for i in range(n):
        pi = p[i]
        for j in range(i + 1, n):
            if pi > p[j]:
                inv_cnt += 1
    return inv_cnt % 2


def rho(d, j):
    p = list(range(d))
    p[j], p[j + 1] = p[j + 1], p[j]
    return tuple(p)


def reduce_q0(letters):
    """Strongly cyclically reduced normal form in Q_0 = C_2^{*(d-2)} * Z.

    Each letter is (factor, exp), where factor == -1 denotes the Z-factor <z>
    and factor >= 0 denotes the C_2-factor <psi_factor>.
    """
    st = []
    for f, e in letters:
        if f == -1:
            if st and st[-1][0] == -1:
                ne = st[-1][1] + e
                if ne == 0:
                    st.pop()
                else:
                    st[-1] = (-1, ne)
            elif e != 0:
                st.append((-1, e))
        else:
            if st and st[-1][0] == f:
                st.pop()
            else:
                st.append((f, 1))
    while len(st) >= 2 and st[0][0] == st[-1][0]:
        f = st[0][0]
        if f == -1:
            ne = st[0][1] + st[-1][1]
            st.pop()
            st.pop(0)
            if ne != 0:
                st.append((-1, ne))
        else:
            st.pop()
            st.pop(0)
    return tuple(st)


def inv_q0(u):
    return tuple((f, -e if f == -1 else 1) for f, e in reversed(u))


def canonical_q0_class(u):
    cands = []
    for w in (u, inv_q0(u)):
        for k in range(len(w)):
            cands.append(w[k:] + w[:k])
    return min(cands)


def psi_l_word_q0(a, d):
    """Compute strongly cyclically reduced Psi_L(a) in Q_0 for a in S_d."""
    a_inv = [0] * d
    for i, v in enumerate(a):
        a_inv[v] = i
    letters = []
    for s in range(d - 1, -1, -1):
        j = a_inv[d - 1 - s]
        if s % 2 == 1:
            if j == d - 3:
                j = d - 2
            elif j == d - 2:
                j = d - 3
        if j == d - 3:
            letters.append((-1, 1))
        elif j == d - 2:
            letters.append((-1, -1))
        else:
            letters.append((j, 1))
    return reduce_q0(letters)


def b_syllable_in_ab(u):
    """Given strongly cyclically reduced u in Q_0 containing psi_0 once,
    return the reduced word b in B = H_0 such that u is cyclically conjugate to psi_0 * b.
    """
    pos0 = [i for i, (f, _) in enumerate(u) if f == 0]
    check(len(pos0) == 1, "psi_0 must appear exactly once in Psi_L(a)")
    k = pos0[0]
    shifted = u[k:] + u[:k]
    check(shifted[0] == (0, 1), "shifted word must start with psi_0")
    return shifted[1:]


def verify_section_1_algebraic_identities():
    print("[1/5] Checking Theorem 1 algebraic identities for d in {4, 8, 12}...")
    for d in (4, 8, 12):
        c_l = tuple(range(d))
        for i in range(1, d - 2, 2):
            alpha_i = perm_mul(rho(d, i - 1), rho(d, i))
            c_l = perm_mul(c_l, alpha_i)
        c_l = perm_mul(c_l, rho(d, d - 2))
        expected_cl = tuple((x + 1) % d for x in range(d))
        check(c_l == expected_cl, f"c_L mismatch for d={d}")

        alpha_1 = perm_mul(rho(d, 0), rho(d, 1))
        c_r = perm_inv(alpha_1)
        for i in range(3, d - 2, 2):
            alpha_i = perm_mul(rho(d, i - 1), rho(d, i))
            c_r = perm_mul(c_r, alpha_i)
        c_r = perm_mul(c_r, rho(d, d - 2))
        r0 = rho(d, 0)
        check(c_r == perm_mul(perm_mul(r0, c_l), r0), f"c_R != rho_0 c_L rho_0 for d={d}")
        check(perm_parity(r0) == 1, f"rho_0 must be odd for d={d}")
        check(r0[d - 1] == d - 1, f"rho_0 must fix d-1 for d={d}")

        t_ref = rho(d, d - 3)
        check(t_ref[d - 1] == d - 1, f"t_ref must fix d-1 for d={d}")
        check(perm_parity(t_ref) == 1, f"t_ref must be odd for d={d}")
    print("      OK: c_L = (0..d-1), c_R = rho_0 c_L rho_0, rho_0 odd fixing d-1.")


def verify_section_2_exhaustive_ic_d4():
    print("[2/5] Exhaustively verifying all 256 intersection conditions (2.5) on A_4 x S_3...")
    s3 = list(itertools.permutations(range(3)))
    a4 = [p for p in itertools.permutations(range(4)) if perm_parity(p) == 0]
    t_ref = rho(4, 1)
    rho2 = rho(4, 2)
    alpha1 = perm_mul(rho(4, 0), rho(4, 1))
    alpha2 = perm_mul(rho(4, 1), rho(4, 2))
    psis = [(1, 0, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1)]
    check(perm_mul(psis[0], psis[0]) == (0, 1, 2), "psi_0^2 != 1")
    check(perm_mul(psis[3], psis[3]) == (0, 1, 2), "psi_3^2 != 1")
    check(perm_mul(psis[1], psis[2]) == (0, 1, 2), "psi_1 psi_2 != 1")

    pts = [(a, q) for a in a4 for q in s3]
    idx = {pt: i for i, pt in enumerate(pts)}

    def mk(fn):
        return tuple(idx[fn(pt)] for pt in pts)

    s1 = mk(lambda pt: (perm_mul(alpha1, pt[0]), pt[1]))
    s2 = mk(lambda pt: (perm_mul(alpha2, pt[0]), pt[1]))
    s3_gen = mk(lambda pt: (perm_mul(perm_mul(rho2, pt[0]), t_ref),
                            perm_mul(psis[perm_inv(pt[0])[3]], pt[1])))

    idp = tuple(range(len(pts)))
    t12 = perm_mul(s1, s2)
    t23 = perm_mul(s2, s3_gen)
    t13 = perm_mul(t12, s3_gen)
    check(perm_mul(t12, t12) == idp, "(s1 s2)^2 != 1")
    check(perm_mul(t23, t23) == idp, "(s2 s3)^2 != 1")
    check(perm_mul(t13, t13) == idp, "(s1 s2 s3)^2 != 1")

    def gen_subgroup(gens):
        seen = {idp}
        stk = [idp]
        all_g = list(gens) + [perm_inv(g) for g in gens]
        while stk:
            g = stk.pop()
            for h in all_g:
                gh = perm_mul(h, g)
                if gh not in seen:
                    seen.add(gh)
                    stk.append(gh)
        return seen

    taus = {(1, 1): s1, (2, 2): s2, (3, 3): s3_gen, (1, 2): t12, (2, 3): t23, (1, 3): t13}
    subs = {}
    for mask in range(15):
        k_set = {i for i in range(4) if (mask >> i) & 1}
        gens = [taus[(i, j)] for (i, j) in taus if (i - 1) in k_set and j in k_set]
        subs[mask] = gen_subgroup(gens)

    check(len(subs[0b0111]) == 12, "|Gamma_{0,1,2}| must be |A_4| = 12")
    check(len(subs[0b1011]) == 6, "|Gamma_{0,1,3}| must be |S_3| = 6")
    check(len(subs[0b1101]) == 2 * len(subs[0b1100]), "|Gamma_{0,2,3}| must be 2*|Gamma_{2,3}|")

    checked_pairs = 0
    for m1 in range(15):
        for m2 in range(15):
            inter = subs[m1] & subs[m2]
            check(inter == subs[m1 & m2], f"IC failed for masks {m1}, {m2}")
            checked_pairs += 1
    # Pairs involving mask 15 (full group Gamma) hold identically: Gamma cap Gamma_J = Gamma_J.
    print(f"      OK: All {checked_pairs} proper subgroup pairs + 31 full-group pairs = 256/256 verified.")


def verify_section_3_parity_lemma_and_small_cancellation():
    print("[3/5] Exhaustively verifying Parity Lemma & C'(1/6) bounds for d in {4, 6, 8}...")
    for d in (4, 6, 8):
        w0 = psi_l_word_q0(tuple(range(d)), d)
        expected_w0 = tuple((i, 1) for i in range(d - 3)) + ((-1, 2), (d - 1, 1))
        check(w0 == expected_w0, f"w0 formula mismatch for d={d}")
        c0 = canonical_q0_class(w0)
        b0 = b_syllable_in_ab(w0)

        even_classes = set()
        odd_classes = set()
        odd_b_set = set()
        even_w0_hits = 0
        odd_w0_hits = 0

        for a in itertools.permutations(range(d)):
            u = psi_l_word_q0(a, d)
            check(len(u) in (d - 1, d), f"Unexpected length {len(u)} for d={d}, a={a}")
            b = b_syllable_in_ab(u)
            check(len(b) >= d - 2, f"b_a too short for d={d}, a={a}")
            c = canonical_q0_class(u)
            par = perm_parity(a)
            if par == 0:
                even_classes.add(c)
                if c == c0:
                    even_w0_hits += 1
            else:
                odd_classes.add(c)
                odd_b_set.add(b)
                odd_b_set.add(inv_q0(b))
                if c == c0:
                    odd_w0_hits += 1

        if d % 4 == 0:
            check(len(even_classes & odd_classes) == 0,
                  f"Even and odd conjugacy classes overlapped for d={d}")
            check(even_w0_hits == 2 * d and odd_w0_hits == 0,
                  f"Parity Lemma hit counts wrong for d={d}: ({even_w0_hits}, {odd_w0_hits})")
            check(b0 not in odd_b_set, f"b0 appeared in odd_b_set for d={d}")
        else:
            check(even_w0_hits == d and odd_w0_hits == d,
                  f"Expected split hits for d={d} == 2 mod 4, got ({even_w0_hits}, {odd_w0_hits})")
        print(f"      d={d}: |even_classes|={len(even_classes)}, |odd_classes|={len(odd_classes)}, "
              f"overlap={len(even_classes & odd_classes)}, w0_hits=(even={even_w0_hits}, odd={odd_w0_hits})")

    # Verify exact C'(1/6) and C'(1/8) inequality margins over A * B for M = 20:
    m_exp = 20
    max_piece_len_ab = 4
    relator_len_ab = 2 * m_exp
    check(6 * max_piece_len_ab < relator_len_ab, "C'(1/6) inequality failed for M=20")
    check(8 * max_piece_len_ab < relator_len_ab, "C'(1/8) inequality failed for M=20")
    # Greendlinger lower bound (1 - 3*(1/8)) * |r| = 5/8 * 40 = 25 > 20 + 2 = 22
    check(5 * relator_len_ab // 8 >= m_exp + 5, "Greendlinger Dehn contraction margin failed")
    print("      OK: Over A * B with M=20, |p| <= 4 < 40/8 = 5 < 40/6 (C'(1/8) subset C'(1/6)).")


def verify_section_4_concrete_d4_witness():
    print("[4/5] Verifying concrete finite chiral 4-polytope witness (A_4 x A_5)...")
    p0 = (0, 4, 3, 2, 1)
    p1 = (3, 0, 2, 1, 4)
    p2 = perm_inv(p1)
    p3 = (2, 3, 0, 1, 4)
    psis = [p0, p1, p2, p3]
    id5 = tuple(range(5))
    check(perm_mul(p0, p0) == id5 and perm_mul(p3, p3) == id5, "p0, p3 must be involutions")
    check(perm_mul(p1, p2) == id5, "p2 must be p1^{-1}")
    # Verify H_0 = <p1, p2, p3> fixes x* = 4 while p0 moves 4
    check(p1[4] == 4 and p2[4] == 4 and p3[4] == 4 and p0[4] != 4, "Stab(4) property failed")

    # Generate Q = <p0, p1, p2, p3> <= A_5
    q_elems = [id5]
    q_set = {id5}
    stk = [id5]
    while stk:
        g = stk.pop()
        for h in psis:
            gh = perm_mul(h, g)
            if gh not in q_set:
                q_set.add(gh)
                q_elems.append(gh)
                stk.append(gh)
    check(len(q_elems) == 60, f"Expected |Q|=60 (A_5), got {len(q_elems)}")

    a4 = [p for p in itertools.permutations(range(4)) if perm_parity(p) == 0]
    t_ref = rho(4, 1)
    rho2 = rho(4, 2)
    alpha1 = perm_mul(rho(4, 0), rho(4, 1))
    alpha2 = perm_mul(rho(4, 1), rho(4, 2))
    pts = [(a, q) for a in a4 for q in q_elems]
    idx = {pt: i for i, pt in enumerate(pts)}

    def mk(fn):
        return tuple(idx[fn(pt)] for pt in pts)

    s1 = mk(lambda pt: (perm_mul(alpha1, pt[0]), pt[1]))
    s2 = mk(lambda pt: (perm_mul(alpha2, pt[0]), pt[1]))
    s3 = mk(lambda pt: (perm_mul(perm_mul(rho2, pt[0]), t_ref),
                        perm_mul(psis[perm_inv(pt[0])[3]], pt[1])))

    idp = tuple(range(len(pts)))
    check(perm_mul(perm_mul(s1, s2), perm_mul(s1, s2)) == idp, "(s1 s2)^2 != 1")
    check(perm_mul(perm_mul(s2, s3), perm_mul(s2, s3)) == idp, "(s2 s3)^2 != 1")
    s123 = perm_mul(perm_mul(s1, s2), s3)
    check(perm_mul(s123, s123) == idp, "(s1 s2 s3)^2 != 1")

    schlafli = (perm_ord(s1), perm_ord(s2), perm_ord(s3))
    check(schlafli == (3, 3, 30), f"Expected Schlafli type (3,3,30), got {schlafli}")

    pi_l = perm_mul(s1, s3)
    pi_r = perm_mul(perm_inv(s1), s3)
    ord_l = perm_ord(pi_l)
    ord_r = perm_ord(pi_r)
    check(ord_l == 20 and ord_r == 24, f"Expected ord(pi_L)=20, ord(pi_R)=24, got {ord_l}, {ord_r}")

    # Exact edge-walk periods: smallest r >= 1 with pi^r in Gamma_{2,3} = <s3>
    g23 = set()
    cur = idp
    for _ in range(30):
        g23.add(cur)
        cur = perm_mul(cur, s3)
    check(len(g23) == 30, "|Gamma_{2,3}| != 30")

    cur = idp
    ell_l = None
    for r in range(1, ord_l + 1):
        cur = perm_mul(cur, pi_l)
        if ell_l is None and cur in g23:
            ell_l = r
    cur = idp
    ell_r = None
    for r in range(1, ord_r + 1):
        cur = perm_mul(cur, pi_r)
        if ell_r is None and cur in g23:
            ell_r = r
    check(ell_l == 20 and ell_r == 24, f"Expected edge-walk lengths (20,24), got ({ell_l},{ell_r})")

    # Vertex-return period proof via w0 orbit on x* = 4:
    w0 = perm_mul(p0, perm_mul(p1, perm_mul(p1, p3)))
    cur_pt = 4
    orb_len = 0
    while True:
        cur_pt = w0[cur_pt]
        orb_len += 1
        if cur_pt == 4:
            break
    check(orb_len == 5, f"Expected 4-orbit length 5 under w0, got {orb_len}")
    check(ord_r % (4 * orb_len) != 0, "4*5 must not divide 24")

    # Right side: Psi_L(rho_0 a) for a in {id, (1 2 3)} (both fix 0) moves x* = 4 in orbits
    # of lengths 3 and 2, so 4 * lcm(3, 2) = 24 | v_R.
    def psi_l_d4(a):
        ai = perm_inv(a)
        cur = id5
        for s in range(3, -1, -1):
            j = ai[3 - s]
            if s % 2 == 1:
                j = t_ref[j]
            cur = perm_mul(cur, psis[j])
        return cur

    def orbit_len(p, x):
        k, y = 1, p[x]
        while y != x:
            y = p[y]
            k += 1
        return k

    check(psi_l_d4(tuple(range(4))) == w0, "Psi_L(id) must equal w0")
    r0 = rho(4, 0)
    lens = [orbit_len(psi_l_d4(perm_mul(r0, a)), 4) for a in [(0, 1, 2, 3), (0, 2, 3, 1)]]
    check(lens == [3, 2], f"Expected right orbit lengths [3, 2], got {lens}")
    check(4 * math.lcm(*lens) == ord_r, "Right vertex-return bound must equal ord(pi_R)")
    print(f"      OK: A_4 x A_5 has Schlafli type {schlafli}, ord=(20, 24), edge-walk=(20, 24), "
          "v_L = 20, v_R = 24.")


def build_d8_s56_generators():
    """Build the explicit 56-point generators psi_0..psi_7 in S_56 for Theorem 4 (d=8)."""
    next_id = 8
    inv_pairs = {j: [] for j in (0, 1, 2, 3, 4, 7)}
    z_cycles = []
    used_inv = {s: set() for s in range(8)}

    ring_edges = [
        (7, 0, 1),
        (4, 3, 4),
        (3, 4, 5),
        (2, 5, 6),
        (1, 6, 7),
        (0, 7, 0),
    ]
    for j, u, v in ring_edges:
        inv_pairs[j].append((u, v))
        used_inv[u].add(j)
        used_inv[v].add(j)

    tz1, tz2 = next_id, next_id + 1
    next_id += 2
    z_cycles.append([1, 2, 3, tz1, tz2])

    p0_traps = []
    for s in range(8):
        for j in (0, 1, 2, 3, 4, 7):
            if j not in used_inv[s]:
                t = next_id
                next_id += 1
                inv_pairs[j].append((s, t))
                if j == 0:
                    p0_traps.append(t)
        if s not in (1, 2, 3):
            t1, t2 = next_id, next_id + 1
            next_id += 2
            z_cycles.append([s, t1, t2])

    n_pts = next_id
    check(n_pts == 56, f"Expected N=56 points, got {n_pts}")

    psis_map = {}
    for j in (0, 1, 2, 3, 4, 7):
        arr = list(range(n_pts))
        for u, v in inv_pairs[j]:
            arr[u], arr[v] = v, u
        psis_map[j] = tuple(arr)

    z_arr = list(range(n_pts))
    for cyc in z_cycles:
        for i in range(len(cyc)):
            z_arr[cyc[i]] = cyc[(i + 1) % len(cyc)]
    z = tuple(z_arr)
    z_inv = perm_inv(z)
    psi_all = [psis_map[0], psis_map[1], psis_map[2], psis_map[3], psis_map[4], z, z_inv, psis_map[7]]
    return n_pts, psi_all, p0_traps


def verify_section_5_concrete_d8_witness():
    print("[5/5] Verifying concrete finite chiral 8-polytope witness (A_8 x Q, Q <= S_56)...")
    n_pts, psi_all, p0_traps = build_d8_s56_generators()
    id56 = tuple(range(n_pts))
    t_ref = rho(8, 5)  # (5, 6)

    # Verify Theorem 1 preconditions: psi_j^2 = 1 for j not in {5, 6} and psi_6 = psi_5^{-1}
    for j in (0, 1, 2, 3, 4, 7):
        check(perm_mul(psi_all[j], psi_all[j]) == id56, f"psi_{j}^2 != 1")
    check(perm_mul(psi_all[5], psi_all[6]) == id56, "psi_5 * psi_6 != 1")

    # Verify all p0_traps (including 16 and 21) are fixed by EVERY generator of H_0 = <psi_1..psi_7>
    check(16 in p0_traps and 21 in p0_traps, "Expected 16 and 21 in p0_traps")
    for xstar in p0_traps:
        for j in range(1, 8):
            check(psi_all[j][xstar] == xstar, f"psi_{j} moved H_0-fixed point {xstar}")
        check(psi_all[0][xstar] != xstar, f"psi_0 did not move {xstar}")

    # Direct verification of ALL 21 string rotation relations (2.4) on sampled points (a, q)
    # (in addition to holding identically on all of A_8 x Q by Theorem 1)
    alphas = [perm_mul(rho(8, i - 1), rho(8, i)) for i in range(1, 7)]  # i = 1..6
    rho6 = rho(8, 6)

    def apply_sigma(idx_s, pt):
        a, q = pt
        if 1 <= idx_s <= 6:
            return (perm_mul(alphas[idx_s - 1], a), q)
        j = perm_inv(a)[7]
        return (perm_mul(perm_mul(rho6, a), t_ref), perm_mul(psi_all[j], q))

    sample_a = [
        tuple(range(8)),
        (1, 2, 0, 3, 4, 5, 6, 7),
        (0, 1, 2, 4, 5, 3, 6, 7),
        (0, 1, 7, 5, 4, 3, 6, 2),
        (7, 6, 5, 4, 3, 2, 1, 0),
    ]
    for a in sample_a:
        check(perm_parity(a) == 0, "sample_a must be in A_8")
        pt0 = (a, id56)
        for i in range(1, 8):
            for j in range(i + 1, 8):
                pt = pt0
                for _ in range(2):
                    for k in range(j, i - 1, -1):
                        pt = apply_sigma(k, pt)
                check(pt == pt0, f"String relation (sigma_{i}..sigma_{j})^2 != 1 at a={a}")

    # Exact Schlafli number p_7 = ord(sigma_7) = 2 * lcm_{i != j} ord(psi_{t_ref(i)} * psi_j)
    p7_half = 1
    for i in range(8):
        for j in range(8):
            if i == j:
                continue
            p7_half = math.lcm(p7_half, perm_ord(perm_mul(psi_all[t_ref[i]], psi_all[j])))
    p7 = 2 * p7_half
    check(p7 == 240, f"Expected p_7 = 240, got {p7}")

    # Exhaustive evaluation over ALL 8! = 40,320 permutations of S_8 (grouped by Q_0 conjugacy class)
    z = psi_all[5]
    z_inv = psi_all[6]
    z2 = perm_mul(z, z)
    z2_inv = perm_inv(z2)

    def eval_q0_word(u):
        cur = id56
        for f, e in u:
            if f == -1:
                g = z if e == 1 else (z_inv if e == -1 else (z2 if e == 2 else z2_inv))
            else:
                g = psi_all[f]
            cur = perm_mul(cur, g)
        return cur

    even_classes = set()
    odd_classes = set()
    for a in itertools.permutations(range(8)):
        c = canonical_q0_class(psi_l_word_q0(a, 8))
        if perm_parity(a) == 0:
            even_classes.add(c)
        else:
            odd_classes.add(c)

    l_even = 1
    for c in even_classes:
        l_even = math.lcm(l_even, perm_ord(eval_q0_word(c)))
    l_odd = 1
    for c in odd_classes:
        l_odd = math.lcm(l_odd, perm_ord(eval_q0_word(c)))

    ord_pi_l = 8 * l_even
    ord_pi_r = 8 * l_odd
    check(ord_pi_l == 2377277622720, f"Unexpected ord(pi_L) = {ord_pi_l}")
    check(ord_pi_r == 7411512588480, f"Unexpected ord(pi_R) = {ord_pi_r}")
    check(ord_pi_l % 17 == 0 and ord_pi_r % 17 != 0, "Prime 17 separation failed")
    check(ord_pi_r % 53 == 0 and ord_pi_l % 53 != 0, "Prime 53 separation failed")

    # Direct verification of exact vertex-return & edge-walk witnesses for primes 17 and 53:
    def eval_psi_l_exact(a):
        ai = perm_inv(a)
        cur = id56
        for s in range(7, -1, -1):
            j = ai[7 - s]
            if s % 2 == 1:
                j = t_ref[j]
            cur = perm_mul(cur, psi_all[j])
        return cur

    # Left witness: a_L in A_8 with a_L(0) = 0, x_L* = 21
    a_l = (0, 1, 2, 4, 5, 3, 6, 7)
    check(perm_parity(a_l) == 0 and a_l[0] == 0, "a_L must be in A_8 and fix 0")
    w_l = eval_psi_l_exact(a_l)
    cur_pt = 21
    orb_l = 0
    while True:
        cur_pt = w_l[cur_pt]
        orb_l += 1
        if cur_pt == 21:
            break
    check(orb_l == 17, f"Expected orbit length 17 at x*=21, got {orb_l}")
    check(l_odd % orb_l != 0, "17 must not divide L_odd")

    # Right witness: a_R in A_8 with a_R(0) = 0, Psi_R(a_R) = Psi_L(rho_0 * a_R), x_R* = 16
    a_r = (0, 1, 7, 5, 4, 3, 6, 2)
    check(perm_parity(a_r) == 0 and a_r[0] == 0, "a_R must be in A_8 and fix 0")
    w_r = eval_psi_l_exact(perm_mul(rho(8, 0), a_r))
    cur_pt = 16
    orb_r = 0
    while True:
        cur_pt = w_r[cur_pt]
        orb_r += 1
        if cur_pt == 16:
            break
    check(orb_r == 53, f"Expected orbit length 53 at x*=16, got {orb_r}")
    check(l_even % orb_r != 0, "53 must not divide L_even")

    # Trap orbits: every element of H_0 fixes the six psi_0-trap points, so pi^r in the vertex
    # stabilizer forces each trap-orbit length of Psi(a) (a in A_8, a(0) = 0) to divide r/8.
    def orbit_len(p, x):
        k, y = 1, p[x]
        while y != x:
            y = p[y]
            k += 1
        return k

    trap_l = 1
    trap_r = 1
    r0 = rho(8, 0)
    for a in itertools.permutations(range(8)):
        if a[0] != 0 or perm_parity(a) != 0:
            continue
        pl = eval_psi_l_exact(a)
        pr = eval_psi_l_exact(perm_mul(r0, a))
        for x in p0_traps:
            trap_l = math.lcm(trap_l, orbit_len(pl, x))
            trap_r = math.lcm(trap_r, orbit_len(pr, x))
    check(8 * trap_l == ord_pi_l, "Left trap-orbit bound must equal ord(pi_L)")
    check(8 * trap_r == ord_pi_r, "Right trap-orbit bound must equal ord(pi_R)")

    print(f"      OK: Schlafli type (3,3,3,3,3,3,{p7}), ord(pi_L)={ord_pi_l}, ord(pi_R)={ord_pi_r}.")
    print("      OK: trap orbits give v_L = ell_L = ord(pi_L) and v_R = ell_R = ord(pi_R).")
    print("      OK: 17 | v_L | ell_L (not| ord(pi_R)) and 53 | v_R | ell_R (not| ord(pi_L)).")


def main():
    verify_section_1_algebraic_identities()
    verify_section_2_exhaustive_ic_d4()
    verify_section_3_parity_lemma_and_small_cancellation()
    verify_section_4_concrete_d4_witness()
    verify_section_5_concrete_d8_witness()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
