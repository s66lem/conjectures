r"""Exact verifier for the Neher-Savage (arXiv:1211.1024v2, Sec. 7.2.4) universal central
extension question: is uce((g (x) A)^Gamma) -> (uce(g (x) A))^Gamma an isomorphism?

Checks (stdlib only; exact rational arithmetic, with two large primes for the biggest ranks):
  * structure constants and Jacobi identity for sl_2, sl_3, sp_4, G_2, so_8 (triality grading);
  * brute-force Chevalley-Eilenberg H^2 of truncated equivariant map algebras against the
    closed formulas of Theorems 2, 3, 4 (paper.tex), including perfection of each algebra;
  * Obstruction III for sp_8 with (Z/2)^3: faithful action, missing weight, perfection, and the
    functionals lambda_n of the Lean file (vanishing on all Kassel pairings, independence,
    invariance, cyclic identity);
  * graded H^2 on polynomial rings (sp_4 on Q[x,y,z]: dim ker Phi in degree d is d - 1);
  * the local-triality model of so_8 used in the Lean file (octonion form, dim g_t = 28,
    bijective projections, bracket closure, triality, test element U).

Run: python -O -W error verify.py
"""

from fractions import Fraction


def require(cond, msg):
    r"""Explicit runtime assertion helper (safe under python -O)."""
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact linear algebra over Q (Fraction) and over prime fields F_p
# ---------------------------------------------------------------------------

def mod_rank(rows, p):
    r"""Exact rank of a list of sparse dict rows {col: val} over F_p."""
    mat = {}
    rank = 0
    for r in rows:
        row = {c: v % p for c, v in r.items() if v % p != 0}
        while row:
            c = min(row)
            if c in mat:
                piv = mat[c]
                fac = row[c]
                for k, v in piv.items():
                    nv = (row.get(k, 0) - fac * v) % p
                    if nv:
                        row[k] = nv
                    elif k in row:
                        del row[k]
            else:
                inv = pow(row[c], p - 2, p)
                mat[c] = {k: (v * inv) % p for k, v in row.items()}
                rank += 1
                break
    return rank


def rat_rank(rows):
    r"""Exact rank of a list of sparse dict rows {col: Fraction/int} over Q."""
    mat = {}
    rank = 0
    for r in rows:
        row = {c: Fraction(v) for c, v in r.items() if v != 0}
        while row:
            c = min(row)
            if c in mat:
                piv = mat[c]
                fac = row[c]
                for k, v in piv.items():
                    nv = row.get(k, Fraction(0)) - fac * v
                    if nv != 0:
                        row[k] = nv
                    elif k in row:
                        del row[k]
            else:
                inv = Fraction(1, row[c])
                mat[c] = {k: v * inv for k, v in row.items()}
                rank += 1
                break
    return rank


def nullspace_rat(rows, ncols):
    r"""Exact rational nullspace basis of sparse dict rows in Q^ncols."""
    mat = [[Fraction(r.get(c, 0)) for c in range(ncols)] for r in rows]
    pivs = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, mat[r][c])
        mat[r] = [x * inv for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(ncols)]
        pivs.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivs]
    basis = []
    for fc in free:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_i, pc in enumerate(pivs):
            vec[pc] = -mat[row_i][fc]
        basis.append(vec)
    return basis


def mat_inv_rat(mat_a):
    r"""Exact rational inverse of a square matrix of Fractions."""
    n = len(mat_a)
    m = [
        [Fraction(x) for x in row]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i, row in enumerate(mat_a)
    ]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if m[i][c] != 0:
                piv = i
                break
        require(piv is not None, "Singular matrix in mat_inv_rat")
        m[c], m[piv] = m[piv], m[c]
        inv = Fraction(1, m[c][c])
        m[c] = [x * inv for x in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [m[i][j] - fac * m[c][j] for j in range(2 * n)]
    return [row[n:] for row in m]


# ---------------------------------------------------------------------------
# Chevalley-Eilenberg cohomology & Kahler differentials
# ---------------------------------------------------------------------------

def verify_jacobi_rat(dim, br):
    r"""Verify exact Jacobi identity over Q on all triples (i < j < k)."""
    def bget(i, j):
        if i == j:
            return {}
        if i < j:
            return br.get((i, j), {})
        return {k: -v for k, v in br.get((j, i), {}).items()}

    for i in range(dim):
        for j in range(i + 1, dim):
            for k in range(j + 1, dim):
                acc = {}
                for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                    for m, v1 in bget(a, b).items():
                        for n, v2 in bget(m, c).items():
                            acc[n] = acc.get(n, Fraction(0)) + v1 * v2
                for val in acc.values():
                    require(val == 0, f"Exact Q Jacobi failed on ({i},{j},{k})")


def ce_h2_dim_mod(dim, br_rat, p):
    r"""Brute-force dim [L,L] and dim H^2(L, F_p) from exact Q structure constants."""
    br = {}
    for (i, j), d in br_rat.items():
        nd = {}
        for k, v in d.items():
            f = Fraction(v)
            val = (f.numerator * pow(f.denominator, p - 2, p)) % p
            if val:
                nd[k] = val
        if nd:
            br[(i, j)] = nd

    def bget(i, j):
        if i == j:
            return {}
        if i < j:
            return br.get((i, j), {})
        return {k: (-v) % p for k, v in br.get((j, i), {}).items()}

    dim_der = mod_rank([d for d in br.values() if d], p)

    pair_idx = {}
    npairs = 0
    for i in range(dim):
        for j in range(i + 1, dim):
            pair_idx[(i, j)] = npairs
            npairs += 1

    def add_pair(row, a, b, coeff):
        if a == b or coeff % p == 0:
            return
        if a < b:
            idx = pair_idx[(a, b)]
            row[idx] = (row.get(idx, 0) + coeff) % p
        else:
            idx = pair_idx[(b, a)]
            row[idx] = (row.get(idx, 0) - coeff) % p

    d2_rows = []
    for i in range(dim):
        for j in range(i + 1, dim):
            for k in range(j + 1, dim):
                row = {}
                for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                    for m, v in bget(a, b).items():
                        add_pair(row, m, c, v)
                row = {idx: val for idx, val in row.items() if val % p != 0}
                if row:
                    d2_rows.append(row)

    rank_d2 = mod_rank(d2_rows, p)
    dim_z2 = npairs - rank_d2
    return dim_der, dim_z2 - dim_der


def ce_h2_dim_rat(dim, br_rat):
    r"""Exact Q brute-force dim [L,L] and dim H^2(L, Q)."""
    def bget(i, j):
        if i == j:
            return {}
        if i < j:
            return br_rat.get((i, j), {})
        return {k: -v for k, v in br_rat.get((j, i), {}).items()}

    dim_der = rat_rank([d for d in br_rat.values() if d])

    pair_idx = {}
    npairs = 0
    for i in range(dim):
        for j in range(i + 1, dim):
            pair_idx[(i, j)] = npairs
            npairs += 1

    def add_pair(row, a, b, coeff):
        if a == b or coeff == 0:
            return
        if a < b:
            idx = pair_idx[(a, b)]
            row[idx] = row.get(idx, Fraction(0)) + coeff
        else:
            idx = pair_idx[(b, a)]
            row[idx] = row.get(idx, Fraction(0)) - coeff

    d2_rows = []
    for i in range(dim):
        for j in range(i + 1, dim):
            for k in range(j + 1, dim):
                row = {}
                for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                    for m, v in bget(a, b).items():
                        add_pair(row, m, c, v)
                row = {idx: val for idx, val in row.items() if val != 0}
                if row:
                    d2_rows.append(row)

    rank_d2 = rat_rank(d2_rows)
    dim_z2 = npairs - rank_d2
    return dim_der, dim_z2 - dim_der


def omega1_mod_d_dim_rat(alg_dim, mul_table, grad_weights=None, order=1):
    r"""Exact Q dimension of (Omega^1_A / dA)^{Z/order} via cyclic 1-cocycles."""
    pairs = []
    pidx = {}
    for i in range(alg_dim):
        for j in range(i + 1, alg_dim):
            if grad_weights is not None:
                if (grad_weights[i] + grad_weights[j]) % order != 0:
                    continue
            pidx[(i, j)] = len(pairs)
            pairs.append((i, j))
    npairs = len(pairs)

    def add_b(row, a, b, coeff):
        if a == b or coeff == 0:
            return
        if a < b:
            key = (a, b)
            val = coeff
        else:
            key = (b, a)
            val = -coeff
        if key in pidx:
            idx = pidx[key]
            row[idx] = row.get(idx, Fraction(0)) + val

    rows = []
    for i in range(alg_dim):
        for j in range(i, alg_dim):
            for k in range(j, alg_dim):
                if grad_weights is not None:
                    if (grad_weights[i] + grad_weights[j] + grad_weights[k]) % order != 0:
                        continue
                row = {}
                for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                    for m, v in mul_table[(a, b)].items():
                        add_b(row, m, c, v)
                row = {idx: val for idx, val in row.items() if val != 0}
                if row:
                    rows.append(row)
    return npairs - rat_rank(rows)


def build_ema_rat(g_dim, g_br, g_wt, a_dim, a_mul, a_wt, order):
    r"""Build exact Q structure constants of M = (g \otimes A)^{Z/order}."""
    basis = []
    bidx = {}
    for gi in range(g_dim):
        for ai in range(a_dim):
            if (g_wt[gi] + a_wt[ai]) % order == 0:
                bidx[(gi, ai)] = len(basis)
                basis.append((gi, ai))
    mdim = len(basis)
    mbr = {}
    for i in range(mdim):
        g1, a1 = basis[i]
        for j in range(i + 1, mdim):
            g2, a2 = basis[j]
            if g1 == g2:
                continue
            if g1 < g2:
                gb = g_br.get((g1, g2), {})
            else:
                gb = {k: -v for k, v in g_br.get((g2, g1), {}).items()}
            if not gb:
                continue
            am = a_mul[(a1, a2)]
            if not am:
                continue
            res = {}
            for gk, gv in gb.items():
                for ak, av in am.items():
                    idx = bidx[(gk, ak)]
                    res[idx] = res.get(idx, Fraction(0)) + gv * av
            res = {k: v for k, v in res.items() if v != 0}
            if res:
                mbr[(i, j)] = res
    return mdim, mbr, basis


def build_trunc_poly(nvars, var_wts, order):
    r"""Build commutative algebra Q[x_1 through x_n]/(x_i^2) with Z/order grading."""
    dim = 1 << nvars
    wts = []
    for mask in range(dim):
        w = 0
        for b in range(nvars):
            if (mask >> b) & 1:
                w = (w + var_wts[b]) % order
        wts.append(w)
    mul = {}
    for m1 in range(dim):
        for m2 in range(dim):
            if (m1 & m2) == 0:
                mul[(m1, m2)] = {m1 | m2: Fraction(1)}
            else:
                mul[(m1, m2)] = {}
    return dim, mul, wts


# ---------------------------------------------------------------------------
# Exact constructions of simple Lie algebras with automorphisms over Q
# ---------------------------------------------------------------------------

def build_sl2_type2():
    r"""sl_2 = Q*e + Q*f + Q*h with inner involution Ad(diag(1,-1)): g_0 = Q*h, g_1 = Q*e + Q*f."""
    br = {
        (0, 1): {2: Fraction(1)},
        (0, 2): {0: Fraction(-2)},
        (1, 2): {1: Fraction(2)},
    }
    wt = [1, 1, 0]
    verify_jacobi_rat(3, br)
    return 3, br, wt


def build_sl3_outer():
    r"""sl_3 with outer involution X -> -X^T: g_0 = so_3 (r=1 simple), g_1 = sym_0 (5-dim)."""
    def mat_e(r, c):
        m = [[Fraction(0)] * 3 for _ in range(3)]
        m[r][c] = Fraction(1)
        return m

    def add(a, b, s=1):
        return [[a[i][j] + s * b[i][j] for j in range(3)] for i in range(3)]

    def mul(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def comm(a, b):
        return add(mul(a, b), mul(b, a), -1)

    basis = [
        add(mat_e(0, 1), mat_e(1, 0), -1),
        add(mat_e(0, 2), mat_e(2, 0), -1),
        add(mat_e(1, 2), mat_e(2, 1), -1),
        add(mat_e(0, 1), mat_e(1, 0), 1),
        add(mat_e(0, 2), mat_e(2, 0), 1),
        add(mat_e(1, 2), mat_e(2, 1), 1),
        add(mat_e(0, 0), mat_e(1, 1), -1),
        add(mat_e(1, 1), mat_e(2, 2), -1),
    ]
    half = Fraction(1, 2)
    br = {}
    for i in range(8):
        for j in range(i + 1, 8):
            c = comm(basis[i], basis[j])
            coeffs = [
                (c[0][1] - c[1][0]) * half,
                (c[0][2] - c[2][0]) * half,
                (c[1][2] - c[2][1]) * half,
                (c[0][1] + c[1][0]) * half,
                (c[0][2] + c[2][0]) * half,
                (c[1][2] + c[2][1]) * half,
                c[0][0],
                -c[2][2],
            ]
            d = {k: v for k, v in enumerate(coeffs) if v != 0}
            if d:
                br[(i, j)] = d
    wt = [0, 0, 0, 1, 1, 1, 1, 1]
    verify_jacobi_rat(8, br)
    return 8, br, wt


def build_sp4_r2():
    r"""sp_4 with inner involution Ad(diag(1,1,-1,-1)): g_0 = sl_2 + sl_2 (r=2), g_1 = V_2 x V_2."""
    def mat_e(r, c):
        m = [[Fraction(0)] * 4 for _ in range(4)]
        m[r][c] = Fraction(1)
        return m

    def add(a, b, s=1):
        return [[a[i][j] + s * b[i][j] for j in range(4)] for i in range(4)]

    def mul(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    def comm(a, b):
        return add(mul(a, b), mul(b, a), -1)

    basis = [
        mat_e(0, 1), mat_e(1, 0), add(mat_e(0, 0), mat_e(1, 1), -1),
        mat_e(2, 3), mat_e(3, 2), add(mat_e(2, 2), mat_e(3, 3), -1),
    ]
    j2 = [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]]
    for a in range(2):
        for b in range(2):
            a2 = [[Fraction(1 if (i == a and j == b) else 0) for j in range(2)] for i in range(2)]
            at = [[a2[j][i] for j in range(2)] for i in range(2)]
            tmp = [[sum(j2[i][k] * at[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            b2 = [[sum(tmp[i][k] * j2[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            m = [[Fraction(0)] * 4 for _ in range(4)]
            for i in range(2):
                for j in range(2):
                    m[i][j + 2] = a2[i][j]
                    m[i + 2][j] = b2[i][j]
            basis.append(m)

    coords = [
        (0, 1), (1, 0), (0, 0),
        (2, 3), (3, 2), (2, 2),
        (0, 2), (0, 3), (1, 2), (1, 3),
    ]
    br = {}
    for i in range(10):
        for j in range(i + 1, 10):
            c = comm(basis[i], basis[j])
            d = {k: c[r][col] for k, (r, col) in enumerate(coords) if c[r][col] != 0}
            rec = [[Fraction(0)] * 4 for _ in range(4)]
            for k, v in d.items():
                rec = add(rec, basis[k], v)
            for r in range(4):
                for col in range(4):
                    require(rec[r][col] == c[r][col], "sp_4 basis decomposition error")
            if d:
                br[(i, j)] = d
    wt = [0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
    verify_jacobi_rat(10, br)
    return 10, br, wt


def build_so8_triality():
    r"""Exact Q construction of 28-dim so_8 = G_2 + V_7^(1) + V_7^(2) (Z/3 triality)."""
    triples = [
        (1, 2, 3), (1, 4, 5), (1, 7, 6),
        (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5),
    ]
    cross = [[{} for _ in range(7)] for _ in range(7)]
    for a, b, c in triples:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            cross[x - 1][y - 1] = {z - 1: Fraction(1)}
            cross[y - 1][x - 1] = {z - 1: Fraction(-1)}

    so7_pairs = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    p_map = {pr: idx for idx, pr in enumerate(so7_pairs)}
    eqs = []
    for u in range(7):
        for v in range(u + 1, 7):
            uv = cross[u][v]
            for w in range(7):
                row = {}
                for k, val in uv.items():
                    if w < k:
                        idx = p_map[(w, k)]
                        row[idx] = row.get(idx, Fraction(0)) + val
                    elif k < w:
                        idx = p_map[(k, w)]
                        row[idx] = row.get(idx, Fraction(0)) - val
                for k in range(7):
                    if k == u:
                        continue
                    cval = cross[k][v].get(w, Fraction(0))
                    if cval:
                        if k < u:
                            idx = p_map[(k, u)]
                            row[idx] = row.get(idx, Fraction(0)) - cval
                        else:
                            idx = p_map[(u, k)]
                            row[idx] = row.get(idx, Fraction(0)) + cval
                for k in range(7):
                    if k == v:
                        continue
                    cval = cross[u][k].get(w, Fraction(0))
                    if cval:
                        if k < v:
                            idx = p_map[(k, v)]
                            row[idx] = row.get(idx, Fraction(0)) - cval
                        else:
                            idx = p_map[(v, k)]
                            row[idx] = row.get(idx, Fraction(0)) + cval
                row = {k: val for k, val in row.items() if val != 0}
                if row:
                    eqs.append(row)

    g2_vecs = nullspace_rat(eqs, 21)
    require(len(g2_vecs) == 14, f"Expected dim G_2 = 14, got {len(g2_vecs)}")

    g2_mats = []
    for vec in g2_vecs:
        m = [[Fraction(0)] * 7 for _ in range(7)]
        for idx, (i, j) in enumerate(so7_pairs):
            m[i][j] = vec[idx]
            m[j][i] = -vec[idx]
        g2_mats.append(m)

    gram = [
        [sum(g2_vecs[a][k] * g2_vecs[b][k] for k in range(21)) for b in range(14)]
        for a in range(14)
    ]
    gram_inv = mat_inv_rat(gram)

    def proj_g2(so7_vec):
        dots = [sum(g2_vecs[a][k] * so7_vec[k] for k in range(21)) for a in range(14)]
        coeffs = [sum(gram_inv[a][b] * dots[b] for b in range(14)) for a in range(14)]
        return {a: c for a, c in enumerate(coeffs) if c != 0}

    def skew_vec(u, v):
        vec = [Fraction(0)] * 21
        if u < v:
            vec[p_map[(u, v)]] = Fraction(1)
        elif v < u:
            vec[p_map[(v, u)]] = Fraction(-1)
        return vec

    alpha = Fraction(-3, 2)
    br = {}
    for a in range(14):
        for b in range(a + 1, 14):
            ma, mb = g2_mats[a], g2_mats[b]
            mc = [
                [sum(ma[i][k] * mb[k][j] - mb[i][k] * ma[k][j] for k in range(7)) for j in range(7)]
                for i in range(7)
            ]
            d = proj_g2([mc[i][j] for i, j in so7_pairs])
            if d:
                br[(a, b)] = d
    for a in range(14):
        ma = g2_mats[a]
        for u in range(7):
            d1 = {14 + r: ma[r][u] for r in range(7) if ma[r][u] != 0}
            d2 = {21 + r: ma[r][u] for r in range(7) if ma[r][u] != 0}
            if d1:
                br[(a, 14 + u)] = d1
            if d2:
                br[(a, 21 + u)] = d2
    for u in range(7):
        for v in range(u + 1, 7):
            d1 = {21 + k: val for k, val in cross[u][v].items()}
            d2 = {14 + k: val for k, val in cross[u][v].items()}
            if d1:
                br[(14 + u, 14 + v)] = d1
            if d2:
                br[(21 + u, 21 + v)] = d2
    for u in range(7):
        for v in range(7):
            if u == v:
                continue
            d = {a: alpha * c for a, c in proj_g2(skew_vec(u, v)).items()}
            if d:
                br[(14 + u, 21 + v)] = d

    wt = [0] * 14 + [1] * 7 + [2] * 7
    verify_jacobi_rat(28, br)
    return 28, br, wt


def build_g2_order3():
    r"""Exact Q construction of 14-dim G_2 = sl_3 + Q^3 + (Q^3)^* (order-3 inner automorphism)."""
    def mat3_e(r, c):
        m = [[Fraction(0)] * 3 for _ in range(3)]
        m[r][c] = Fraction(1)
        return m

    def mat3_sub(a, b):
        return [[a[i][j] - b[i][j] for j in range(3)] for i in range(3)]

    sl3_mats = [
        mat3_e(0, 1), mat3_e(0, 2), mat3_e(1, 2),
        mat3_e(1, 0), mat3_e(2, 0), mat3_e(2, 1),
        mat3_sub(mat3_e(0, 0), mat3_e(1, 1)),
        mat3_sub(mat3_e(1, 1), mat3_e(2, 2)),
    ]

    def decomp_sl3(m):
        coeffs = [m[0][1], m[0][2], m[1][2], m[1][0], m[2][0], m[2][1], m[0][0], -m[2][2]]
        return {k: v for k, v in enumerate(coeffs) if v != 0}

    br = {}
    for i in range(8):
        for j in range(i + 1, 8):
            ma, mb = sl3_mats[i], sl3_mats[j]
            mc = [
                [sum(ma[r][k] * mb[k][c] - mb[r][k] * ma[k][c] for k in range(3)) for c in range(3)]
                for r in range(3)
            ]
            d = decomp_sl3(mc)
            if d:
                br[(i, j)] = d
    for i in range(8):
        ma = sl3_mats[i]
        for v in range(3):
            dv = {8 + r: ma[r][v] for r in range(3) if ma[r][v] != 0}
            df = {11 + r: -ma[v][r] for r in range(3) if ma[v][r] != 0}
            if dv:
                br[(i, 8 + v)] = dv
            if df:
                br[(i, 11 + v)] = df
    for a, b, c, s in ((0, 1, 2, 1), (1, 2, 0, 1), (0, 2, 1, -1)):
        br[(8 + a, 8 + b)] = {11 + c: Fraction(2 * s)}
        br[(11 + a, 11 + b)] = {8 + c: Fraction(-2 * s)}
    for v in range(3):
        for f in range(3):
            m = [
                [Fraction(3 if (r == v and c == f) else 0) - Fraction(1 if (v == f and r == c) else 0)
                 for c in range(3)]
                for r in range(3)
            ]
            d = decomp_sl3(m)
            if d:
                br[(8 + v, 11 + f)] = d
    wt = [0] * 8 + [1] * 3 + [2] * 3
    verify_jacobi_rat(14, br)
    return 14, br, wt


# ---------------------------------------------------------------------------
# Verification routines
# ---------------------------------------------------------------------------

def verify_obstruction_iii_sp8():
    r"""Verify Obstruction III: faithful (Z/2)^3 action on sp_8 (dim 36) missing weight (1,1,1)."""
    # Symplectic form J = diag(J_2, J_2, J_2, J_2) on Q^8 = V_0 + V_1 + V_2 + V_3
    # Basis of sp_8: block diagonal sl_2^(a) (a in 0 to 3, weight 0) and off-diag blocks V_a x V_b (a<b, weight chi_a ^ chi_b)
    j2 = [[0, 1], [-1, 0]]
    block_wts = [0b000, 0b100, 0b010, 0b001]
    basis = []
    wts = []

    def mat8_e(r, c):
        m = [[0] * 8 for _ in range(8)]
        m[r][c] = 1
        return m

    def mat8_sub(a, b):
        return [[a[i][j] - b[i][j] for j in range(8)] for i in range(8)]

    def mat8_mul(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(8)) for j in range(8)] for i in range(8)]

    # 4 diagonal sl_2 blocks (12 basis elements, weight 0)
    for blk in range(4):
        o = 2 * blk
        basis.append(mat8_e(o, o + 1))
        basis.append(mat8_e(o + 1, o))
        basis.append(mat8_sub(mat8_e(o, o), mat8_e(o + 1, o + 1)))
        wts.extend([0b000, 0b000, 0b000])

    # 6 off-diagonal pairs (a < b), 4 basis elements each (24 basis elements)
    for a in range(4):
        for b in range(a + 1, 4):
            w = block_wts[a] ^ block_wts[b]
            for r in range(2):
                for c in range(2):
                    a2 = [[1 if (i == r and j == c) else 0 for j in range(2)] for i in range(2)]
                    at = [[a2[j][i] for j in range(2)] for i in range(2)]
                    tmp = [[sum(j2[i][k] * at[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
                    b2 = [[sum(tmp[i][k] * j2[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
                    m = [[0] * 8 for _ in range(8)]
                    for i in range(2):
                        for j in range(2):
                            m[2 * a + i][2 * b + j] = a2[i][j]
                            m[2 * b + i][2 * a + j] = b2[i][j]
                    basis.append(m)
                    wts.append(w)

    require(len(basis) == 36, f"Expected dim sp_8 = 36, got {len(basis)}")

    # Verify X^T J + J X = 0 for all 36 basis matrices
    j8 = [[0] * 8 for _ in range(8)]
    for blk in range(4):
        j8[2 * blk][2 * blk + 1] = 1
        j8[2 * blk + 1][2 * blk] = -1
    for m in basis:
        mt = [[m[j][i] for j in range(8)] for i in range(8)]
        chk = mat8_sub(mat8_mul(mt, j8), [[ -x for x in row] for row in mat8_mul(j8, m)])
        for row in chk:
            for val in row:
                require(val == 0, "Basis element not in sp_8")

    # Verify (Z/2)^3 acts faithfully on sp_8 and weight 0b111 does NOT appear
    realized_wts = set(wts)
    require(realized_wts == {0b000, 0b100, 0b010, 0b001, 0b110, 0b101, 0b011},
            f"Unexpected realized weights in sp_8: {realized_wts}")
    require(0b111 not in realized_wts, "Weight 111 must be absent from sp_8")

    # Faithfulness: every nonzero g in (Z/2)^3 acts as -1 on at least one realized weight
    for g in range(1, 8):
        nontrivial = any(bin(g & w).count("1") % 2 == 1 for w in realized_wts)
        require(nontrivial, f"Group element {g} acts trivially on sp_8")

    # Verify [g_0, g_xi] = g_xi for all 6 nonzero realized weights (so M is perfect for every A)
    for target_w in realized_wts - {0}:
        idx_w = [i for i, w in enumerate(wts) if w == target_w]
        span_vecs = []
        for i0 in range(12):
            for iw in idx_w:
                c = mat8_sub(mat8_mul(basis[i0], basis[iw]), mat8_mul(basis[iw], basis[i0]))
                vec = {8 * r + col: Fraction(c[r][col]) for r in range(8) for col in range(8) if c[r][col] != 0}
                if vec:
                    span_vecs.append(vec)
        rk = rat_rank(span_vecs)
        require(rk == len(idx_w), f"[g_0, g_{target_w}] rank {rk} != {len(idx_w)}")

    # Verify non-surjectivity on A = Q[x1,x2,u,v]/(x1^2,x2^2,u^2,v^2) with wts (100, 010, 111, 111)
    vwts = [0b100, 0b010, 0b111, 0b111]
    adim = 16
    awts = []
    for mask in range(adim):
        w = 0
        for b in range(4):
            if (mask >> b) & 1:
                w ^= vwts[b]
        awts.append(w)

    pairs = [(i, j) for i in range(adim) for j in range(i + 1, adim) if awts[i] == awts[j]]
    pidx = {pr: idx for idx, pr in enumerate(pairs)}
    rows = []
    for i in range(adim):
        for j in range(i, adim):
            for k in range(j, adim):
                if (awts[i] ^ awts[j] ^ awts[k]) != 0:
                    continue
                row = {}
                for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                    if (a & b) == 0:
                        m = a | b
                        if m != c:
                            if m < c:
                                row[pidx[(m, c)]] = row.get(pidx[(m, c)], Fraction(0)) + 1
                            else:
                                row[pidx[(c, m)]] = row.get(pidx[(c, m)], Fraction(0)) - 1
                row = {k: v for k, v in row.items() if v != 0}
                if row:
                    rows.append(row)
    dim_om_inv = len(pairs) - rat_rank(rows)
    extra_rows = rows + [{idx: Fraction(1)} for idx, (i, _j) in enumerate(pairs) if awts[i] != 0b111]
    dim_coker = len(pairs) - rat_rank(extra_rows)
    require(dim_om_inv == 1 and dim_coker == 1,
            f"Expected dim_om_inv=1, dim_coker=1; got {dim_om_inv}, {dim_coker}")

    verify_lambda_n(realized_wts)
    print("[PASS] Obstruction III (sp_8 with (Z/2)^3): faithful action, perfect EMA, coker(Phi) nonzero & infinite-dim")


def verify_graded_polynomial_rings():
    r"""Exact Q verification of graded H^2(M)_d for smooth polynomial rings A = Q[x,y] and Q[x,y,z]."""
    # 1) M = (sl_3 \otimes Q[x,y])^{Z/2} (outer involution, r=1, sigma(x,y)=(-x,-y))
    #    Expected: dim H^2(M)_d = d - 1 = dim (Omega^1_{Q[x,y]}/d)^{Z/2}_d for d = 2, 4, 6.
    def monos2(deg):
        return [(i, deg - i) for i in range(deg + 1)]

    for d in (2, 4, 6):
        vlist = []
        vidx = {}
        for a in range(2, d - 1, 2):
            b = d - a
            for m1 in monos2(a):
                for m2 in monos2(b):
                    k = ("B", m1, m2)
                    vidx[k] = len(vlist)
                    vlist.append(k)
        for a in range(1, d, 2):
            b = d - a
            for m1 in monos2(a):
                for m2 in monos2(b):
                    k = ("C", m1, m2)
                    vidx[k] = len(vlist)
                    vlist.append(k)
        eqs = []
        for k, i in vidx.items():
            typ, m1, m2 = k
            j = vidx[(typ, m2, m1)]
            if i <= j:
                eqs.append({i: Fraction(1), j: Fraction(1)} if i != j else {i: Fraction(2)})
        for a in range(2, d, 2):
            for b in range(2, d - a, 2):
                c = d - a - b
                if c >= 2:
                    for f in monos2(a):
                        for g in monos2(b):
                            for h in monos2(c):
                                r = {}
                                for p1, p2 in (((f[0] + g[0], f[1] + g[1]), h),
                                               ((g[0] + h[0], g[1] + h[1]), f),
                                               ((h[0] + f[0], h[1] + f[1]), g)):
                                    ii = vidx[("B", p1, p2)]
                                    r[ii] = r.get(ii, Fraction(0)) + 1
                                eqs.append(r)
        for a in range(2, d, 2):
            for b in range(1, d - a, 2):
                c = d - a - b
                if c >= 1 and c % 2 == 1:
                    for f in monos2(a):
                        for g in monos2(b):
                            for h in monos2(c):
                                r = {}
                                for key in (("C", (f[0] + g[0], f[1] + g[1]), h),
                                            ("B", (g[0] + h[0], g[1] + h[1]), f),
                                            ("C", (h[0] + f[0], h[1] + f[1]), g)):
                                    ii = vidx[key]
                                    r[ii] = r.get(ii, Fraction(0)) + 1
                                eqs.append(r)
        h2_d = len(vlist) - rat_rank(eqs)
        require(h2_d == d - 1, f"sl_3 on Q[x,y] deg {d}: expected {d - 1}, got {h2_d}")

    # 2) M = (sp_4 \otimes Q[x,y,z])^{Z/2} (r=2, reflection sigma(x,y,z)=(-x,y,z))
    #    In total degree d (d = 2, 3, 4), the g_0-invariant cocycle equations in (B_1, B_2, C)
    #    have solution space of dimension dim (Omega^1_A/dA)^{Z/2}_d + (d - 1), the second term
    #    being dim (Omega^1_{Q[y,z]}/d)_d.
    def monos3(deg, parity):
        out = []
        for i in range(deg + 1):
            if i % 2 != parity:
                continue
            for j in range(deg - i + 1):
                out.append((i, j, deg - i - j))
        return out

    def m3mul(u, v):
        return (u[0] + v[0], u[1] + v[1], u[2] + v[2])

    for d in (2, 3, 4):
        # Compute dim (Omega^1_A/dA)^{Z/2}_d directly (single B + C)
        def solve_bc(num_b):
            vlist = []
            vidx = {}
            for a in range(1, d):
                b = d - a
                for m1 in monos3(a, 0):
                    for m2 in monos3(b, 0):
                        for bi in range(num_b):
                            k = (f"B{bi}", m1, m2)
                            vidx[k] = len(vlist)
                            vlist.append(k)
                for m1 in monos3(a, 1):
                    for m2 in monos3(b, 1):
                        k = ("C", m1, m2)
                        vidx[k] = len(vlist)
                        vlist.append(k)
            eqs = []
            for k, i in vidx.items():
                typ, m1, m2 = k
                j = vidx[(typ, m2, m1)]
                if i <= j:
                    eqs.append({i: Fraction(1), j: Fraction(1)} if i != j else {i: Fraction(2)})
            # (0,0,0) cyclic for each B_bi
            for a in range(1, d):
                for b in range(1, d - a):
                    c = d - a - b
                    if c >= 1:
                        for f in monos3(a, 0):
                            for g in monos3(b, 0):
                                for h in monos3(c, 0):
                                    for bi in range(num_b):
                                        r = {}
                                        for p1, p2 in ((m3mul(f, g), h), (m3mul(g, h), f), (m3mul(h, f), g)):
                                            ii = vidx[(f"B{bi}", p1, p2)]
                                            r[ii] = r.get(ii, Fraction(0)) + 1
                                        eqs.append(r)
            # (0,1,1) mixed for each B_bi
            for a in range(1, d):
                for b in range(1, d - a):
                    c = d - a - b
                    if c >= 1:
                        for f in monos3(a, 0):
                            for g in monos3(b, 1):
                                for h in monos3(c, 1):
                                    for bi in range(num_b):
                                        r = {}
                                        for key in (("C", m3mul(f, g), h),
                                                    (f"B{bi}", m3mul(g, h), f),
                                                    ("C", m3mul(h, f), g)):
                                            ii = vidx[key]
                                            r[ii] = r.get(ii, Fraction(0)) + 1
                                        eqs.append(r)
            return len(vlist) - rat_rank(eqs)

        om_d = solve_bc(1)
        h2_d = solve_bc(2)
        ker_d = h2_d - om_d
        require(ker_d == d - 1, f"sp_4 on Q[x,y,z] deg {d}: expected ker_d={d - 1}, got {ker_d}")
    print("[PASS] Graded smooth polynomial rings: sl_3 on Q[x,y] (d=2,4,6) and sp_4 on Q[x,y,z] (d=2,3,4, ker_d = d-1)")




# ---------------------------------------------------------------------------
# Obstruction III: the functionals lambda_n on Q[x1, x2, u, v, z]
# ---------------------------------------------------------------------------

VAR_WTS_III = (0b100, 0b010, 0b111, 0b111, 0b000)  # x1, x2, u, v, z


def monomials5(max_deg):
    r"""All exponent vectors in 5 variables of total degree <= max_deg."""
    out = []

    def rec(prefix, left):
        if len(prefix) == 5:
            out.append(tuple(prefix))
            return
        for e in range(left + 1):
            rec(prefix + [e], left - e)

    rec([], max_deg)
    return out


def mono_wt(m, var_wts):
    w = 0
    for e, vw in zip(m, var_wts):
        if e % 2:
            w ^= vw
    return w


def poly_d(poly, var):
    r"""Partial derivative of a polynomial {exponent tuple: Fraction}."""
    out = {}
    for m, c in poly.items():
        if m[var]:
            n = list(m)
            n[var] -= 1
            n = tuple(n)
            out[n] = out.get(n, Fraction(0)) + c * m[var]
    return {k: v for k, v in out.items() if v != 0}


def poly_mul(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            out[m] = out.get(m, Fraction(0)) + c1 * c2
    return {k: v for k, v in out.items() if v != 0}


def poly_sub(p, q):
    out = dict(p)
    for m, c in q.items():
        out[m] = out.get(m, Fraction(0)) - c
    return {k: v for k, v in out.items() if v != 0}


def b_lambda(n, p, q):
    r"""B_{lambda_n}(p, q) = [z^n](d_u p d_v q - d_v p d_u q)|_{x1 = x2 = u = v = 0}."""
    poisson = poly_sub(poly_mul(poly_d(p, 2), poly_d(q, 3)), poly_mul(poly_d(p, 3), poly_d(q, 2)))
    return poisson.get((0, 0, 0, 0, n), Fraction(0))


def verify_lambda_n(realized_wts):
    r"""lambda_n kills every Kassel pairing of M_III and the lambda_n are independent."""
    monos = monomials5(4)
    by_wt = {}
    for m in monos:
        by_wt.setdefault(mono_wt(m, VAR_WTS_III), []).append(m)
    # phi^*(lambda_n) = 0: B_n(p, q) = 0 whenever p, q have the same weight xi realized in sp_8.
    for xi in realized_wts:
        for m1 in by_wt.get(xi, []):
            for m2 in by_wt.get(xi, []):
                for n in range(4):
                    require(b_lambda(n, {m1: Fraction(1)}, {m2: Fraction(1)}) == 0,
                            f"lambda_{n} does not vanish on weight {xi}: {m1}, {m2}")
    # Independence: B_n(u, z^m v) = delta_{nm}.
    u_poly = {(0, 0, 1, 0, 0): Fraction(1)}
    for m in range(5):
        zmv = {(0, 0, 0, 1, m): Fraction(1)}
        for n in range(5):
            require(b_lambda(n, u_poly, zmv) == (1 if n == m else 0), "lambda_n not independent")
    # Gamma-invariance on monomials and the cyclic 1-cocycle identity on a sample.
    small = monomials5(2)
    for a in range(3):
        sign = [(-1 if (a == 0) else 1), (-1 if (a == 1) else 1), -1, -1, 1]
        for m1 in small:
            for m2 in small:
                s = 1
                for e, sg in zip(m1 + m2, sign + sign):
                    s *= sg ** e
                for n in range(3):
                    v = b_lambda(n, {m1: Fraction(1)}, {m2: Fraction(1)})
                    require(s * v == v, "lambda_n not Gamma-invariant")
    for m1 in small:
        for m2 in small:
            for m3 in small:
                p, q, r = ({m1: Fraction(1)}, {m2: Fraction(1)}, {m3: Fraction(1)})
                for n in range(3):
                    tot = (b_lambda(n, poly_mul(p, q), r) + b_lambda(n, poly_mul(q, r), p)
                           + b_lambda(n, poly_mul(r, p), q))
                    require(tot == 0, "cyclic 1-cocycle identity fails")


# ---------------------------------------------------------------------------
# Obstruction II: the local-triality model used in the Lean file
# ---------------------------------------------------------------------------

OCT_IDX = [[i ^ j for j in range(8)] for i in range(8)]
OCT_SGN = [
    [1, 1, 1, 1, 1, 1, 1, 1],
    [1, -1, 1, -1, 1, -1, -1, 1],
    [1, -1, -1, 1, 1, 1, -1, -1],
    [1, 1, -1, -1, 1, -1, 1, -1],
    [1, -1, -1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, -1, -1, -1, 1],
    [1, 1, 1, -1, -1, 1, -1, -1],
    [1, -1, 1, 1, -1, -1, 1, -1],
]

VZ = [
    {(0, 1): 2},
    {(0, 1): -1, (2, 3): -1, (4, 5): -1, (6, 7): 1},
    {(0, 1): -1, (2, 3): 1, (4, 5): 1, (6, 7): -1},
]


def oct_t(i, j, l):
    r"""t(e_i, e_j, e_l) = Re((e_i e_j) e_l) for the octonion table of the Lean file."""
    m = OCT_IDX[i][j]
    return OCT_SGN[i][j] * OCT_SGN[m][l] if OCT_IDX[m][l] == 0 else 0


def oct_mul(a, b):
    out = [Fraction(0)] * 8
    for i in range(8):
        if a[i] == 0:
            continue
        for j in range(8):
            if b[j] != 0:
                out[OCT_IDX[i][j]] += OCT_SGN[i][j] * a[i] * b[j]
    return out


PAIRS8 = [(p, q) for p in range(8) for q in range(p + 1, 8)]


def skew_from_vec(vec, off):
    m = [[Fraction(0)] * 8 for _ in range(8)]
    for n, (p, q) in enumerate(PAIRS8):
        m[p][q] = vec[off + n]
        m[q][p] = -vec[off + n]
    return m


def triple_act_rows():
    r"""Linear equations (A, B, C) . t = 0 on (so_8)^3 in 84 coordinates."""
    rows = []
    for i in range(8):
        for j in range(8):
            for l in range(8):
                row = {}
                for n, (p, q) in enumerate(PAIRS8):
                    for r, c, s in ((p, q, 1), (q, p, -1)):
                        # entry (r, c) of a block equals s * coordinate n
                        if c == i:
                            row[n] = row.get(n, Fraction(0)) + s * oct_t(r, j, l)
                        if c == j:
                            row[28 + n] = row.get(28 + n, Fraction(0)) + s * oct_t(i, r, l)
                        if c == l:
                            row[56 + n] = row.get(56 + n, Fraction(0)) + s * oct_t(i, j, r)
                row = {k: v for k, v in row.items() if v != 0}
                if row:
                    rows.append(row)
    return rows


def mat_comm(a, b):
    return [[sum(a[i][k] * b[k][j] - b[i][k] * a[k][j] for k in range(8)) for j in range(8)]
            for i in range(8)]


def triple_to_vec(blocks):
    vec = []
    for m in blocks:
        vec.extend(m[p][q] for p, q in PAIRS8)
    return vec


def in_span(echelon, vec):
    r"""Reduce vec against an echelon basis {pivot: row}; return True if it reduces to 0."""
    v = {i: Fraction(x) for i, x in enumerate(vec) if x != 0}
    while v:
        c = min(v)
        if c not in echelon:
            return False
        fac = v[c]
        for k, val in echelon[c].items():
            nv = v.get(k, Fraction(0)) - fac * val
            if nv != 0:
                v[k] = nv
            elif k in v:
                del v[k]
    return True


def echelon_of(vectors):
    ech = {}
    for vec in vectors:
        v = {i: Fraction(x) for i, x in enumerate(vec) if x != 0}
        while v:
            c = min(v)
            if c in ech:
                fac = v[c]
                for k, val in ech[c].items():
                    nv = v.get(k, Fraction(0)) - fac * val
                    if nv != 0:
                        v[k] = nv
                    elif k in v:
                        del v[k]
            else:
                inv = Fraction(1) / v[c]
                ech[c] = {k: val * inv for k, val in v.items()}
                break
    return ech


# Elements of Q(omega), omega^2 + omega + 1 = 0, stored as (a, b) = a + b*omega.
def w_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def w_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def verify_local_triality():
    r"""Checks for the Lean model g_t = {(A, B, C) in so_8^3 : (A, B, C) . t = 0}."""
    # Octonion table: unit, alternativity on basis elements, and the facts proved by `decide`.
    one = [Fraction(1)] + [Fraction(0)] * 7
    for i in range(8):
        e = [Fraction(1 if k == i else 0) for k in range(8)]
        require(oct_mul(one, e) == e and oct_mul(e, one) == e, "e_0 is not the unit")
        for j in range(8):
            f = [Fraction(1 if k == j else 0) for k in range(8)]
            require(oct_mul(oct_mul(e, e), f) == oct_mul(e, oct_mul(e, f)), "not left alternative")
            require(oct_mul(oct_mul(f, e), e) == oct_mul(f, oct_mul(e, e)), "not right alternative")
            for l in range(8):
                require(oct_t(i, j, l) == oct_t(j, l, i), "t is not cyclic")
            require(oct_t(i, 0, j) == ((1 if j == 0 else -1) if i == j else 0), "octT_p0")
            require(oct_t(0, i, j) == ((1 if j == 0 else -1) if i == j else 0), "octT_0p")
        require(oct_t(0, 0, i) == (1 if i == 0 else 0), "octT_00")
    # g_t has dimension 28 and each projection to a factor is bijective onto so_8.
    basis = nullspace_rat(triple_act_rows(), 84)
    require(len(basis) == 28, f"dim g_t = {len(basis)}, expected 28")
    for off in (0, 28, 56):
        require(rat_rank([{k: v[off + k] for k in range(28) if v[off + k] != 0} for v in basis]) == 28,
                "projection g_t -> so_8 is not bijective")
    ech = echelon_of(basis)
    mats = [[skew_from_vec(v, off) for off in (0, 28, 56)] for v in basis]
    # Closed under the blockwise bracket (so the first projection is a Lie isomorphism onto so_8).
    for a in range(28):
        for b in range(a + 1, 28):
            br = [mat_comm(mats[a][s], mats[b][s]) for s in range(3)]
            require(in_span(ech, triple_to_vec(br)), "g_t not closed under bracket")
    # Triality sigma(A, B, C) = (B, C, A) preserves g_t; its fixed algebra has dimension 14 (G_2).
    fixed_rows = []
    for v in basis:
        shifted = v[28:56] + v[56:84] + v[0:28]
        require(in_span(ech, shifted), "triality does not preserve g_t")
    for n in range(28):
        fixed_rows.append({n: Fraction(1), 28 + n: Fraction(-1)})
        fixed_rows.append({28 + n: Fraction(1), 56 + n: Fraction(-1)})
    require(len(nullspace_rat(triple_act_rows() + fixed_rows, 84)) == 14, "dim g_t^sigma != 14")
    # The integer triple V of the Lean file lies in g_t.
    vblocks = []
    for s in range(3):
        m = [[Fraction(0)] * 8 for _ in range(8)]
        for (p, q), val in VZ[s].items():
            m[p][q] = Fraction(val)
            m[q][p] = Fraction(-val)
        vblocks.append(m)
    for i in range(8):
        for j in range(8):
            for l in range(8):
                tot = sum(vblocks[0][p][i] * oct_t(p, j, l) + vblocks[1][p][j] * oct_t(i, p, l)
                          + vblocks[2][p][l] * oct_t(i, j, p) for p in range(8))
                require(tot == 0, "V is not in g_t")
    # U = V + omega sigma V + omega^2 sigma^2 V over Q(omega): sigma U = omega^2 U,
    # tr_24(U^2) = 0 and sum_r U_{(0,r),(0,0)}^2 = 9.
    coef = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(-1))]
    ublocks = []
    for s in range(3):
        m = [[(Fraction(0), Fraction(0))] * 8 for _ in range(8)]
        for t in range(3):
            c = coef[t]
            src = vblocks[(s + t) % 3]
            for i in range(8):
                for j in range(8):
                    if src[i][j] != 0:
                        m[i][j] = w_add(m[i][j], w_mul(c, (src[i][j], Fraction(0))))
        ublocks.append(m)
    om2 = (Fraction(-1), Fraction(-1))
    for s in range(3):
        for i in range(8):
            for j in range(8):
                require(ublocks[(s + 1) % 3][i][j] == w_mul(om2, ublocks[s][i][j]),
                        "U is not a triality eigenvector")
    tr = (Fraction(0), Fraction(0))
    for s in range(3):
        for i in range(8):
            for j in range(8):
                tr = w_add(tr, w_mul(ublocks[s][i][j], ublocks[s][j][i]))
    require(tr == (0, 0), "tr_24(U^2) != 0")
    tr8 = (Fraction(0), Fraction(0))
    for i in range(8):
        for j in range(8):
            tr8 = w_add(tr8, w_mul(ublocks[0][i][j], ublocks[0][j][i]))
    require(tr8 == (0, 0), "tr_8(U_1^2) != 0")
    col = (Fraction(0), Fraction(0))
    for r in range(8):
        col = w_add(col, w_mul(ublocks[0][r][0], ublocks[0][r][0]))
    require(col == (9, 0), f"sum_r U_r0^2 = {col}, expected 9")
    print("[PASS] Local triality model: t cyclic, dim g_t = 28 = dim so_8 (each projection bijective,"
          " bracket-closed), triality-fixed dim 14, V in g_t, sigma U = omega^2 U, tr(U^2) = 0,"
          " sum U_r0^2 = 9")


def main():
    r"""Run the verification suite."""
    primes = (1000000007, 1000000009)

    d_sl2, br_sl2, wt_sl2 = build_sl2_type2()
    d_sl3, br_sl3, wt_sl3 = build_sl3_outer()
    d_sp4, br_sp4, wt_sp4 = build_sp4_r2()
    d_so8, br_so8, wt_so8 = build_so8_triality()
    d_g2, br_g2, wt_g2 = build_g2_order3()
    print("[PASS] Exact Q Jacobi verified on sl_2 (3), sl_3 (8), sp_4 (10), G_2 (14), so_8 (28)")

    for name, dim, br in (("sl_2", d_sl2, br_sl2), ("sl_3", d_sl3, br_sl3),
                          ("sp_4", d_sp4, br_sp4), ("G_2", d_g2, br_g2), ("so_8", d_so8, br_so8)):
        for p in primes:
            der, h2 = ce_h2_dim_mod(dim, br, p)
            require(der == dim and h2 == 0, f"Whitehead failed for {name}: der={der}, h2={h2}")
    print("[PASS] All five algebras perfect with H^2 = 0 (Whitehead), mod two primes")

    # Theorem 2, r = 2 (Obstruction I): sp_4 on Q[x,y,z]/(x^2,y^2,z^2), sigma(x,y,z) = (-x,y,z).
    a1_dim, a1_mul, a1_wt = build_trunc_poly(3, [1, 0, 0], 2)
    m1_dim, m1_br, _ = build_ema_rat(d_sp4, br_sp4, wt_sp4, a1_dim, a1_mul, a1_wt, 2)
    om1 = omega1_mod_d_dim_rat(a1_dim, a1_mul, a1_wt, 2)
    a0_dim, a0_mul, _ = build_trunc_poly(2, [0, 0], 2)
    om_a0 = omega1_mod_d_dim_rat(a0_dim, a0_mul)
    require(om1 == 1 and om_a0 == 1, f"Unexpected Kahler dims: om1={om1}, om_a0={om_a0}")
    for p in primes:
        der, h2 = ce_h2_dim_mod(m1_dim, m1_br, p)
        require(der == m1_dim and h2 == om1 + om_a0, f"sp_4 reflection failed mod {p}")
    print(f"[PASS] Thm 2 (sp_4, r=2, reflection): dim M={m1_dim}, perfect, H^2 = {om1} + {om_a0}")

    # Theorem 2, isolated fixed point: sp_4 on Q[x,y]/(x^2,y^2), sigma(x,y) = (-x,-y).
    a1b_dim, a1b_mul, a1b_wt = build_trunc_poly(2, [1, 1], 2)
    m1b_dim, m1b_br, _ = build_ema_rat(d_sp4, br_sp4, wt_sp4, a1b_dim, a1b_mul, a1b_wt, 2)
    om1b = omega1_mod_d_dim_rat(a1b_dim, a1b_mul, a1b_wt, 2)
    der_q, h2_q = ce_h2_dim_rat(m1b_dim, m1b_br)
    require(der_q == m1b_dim and h2_q == om1b == 1, "sp_4 isolated fixed point failed")
    print(f"[PASS] Thm 2 (sp_4, r=2, isolated fixed point, exact Q): dim M={m1b_dim}, H^2 = {h2_q}")

    # Theorem 2, r = 1: sl_3 outer on Q[x,y,z]/(x^2,y^2,z^2).
    m2_dim, m2_br, _ = build_ema_rat(d_sl3, br_sl3, wt_sl3, a1_dim, a1_mul, a1_wt, 2)
    for p in primes:
        der, h2 = ce_h2_dim_mod(m2_dim, m2_br, p)
        require(der == m2_dim and h2 == om1, f"sl_3 outer failed mod {p}")
    print(f"[PASS] Thm 2 (sl_3 outer, r=1): dim M={m2_dim}, perfect, H^2 = {om1}")

    # Theorem 2, Type II: sl_2 with A_1^2 = A_0 (perfect) and A_1^2 != A_0 (not perfect).
    a3_dim = 8
    a3_wt = [i >> 2 for i in range(8)]
    a3_mul = {}
    for i in range(8):
        t1, m1 = i >> 2, i & 3
        for j in range(8):
            t2, m2 = j >> 2, j & 3
            a3_mul[(i, j)] = {((t1 ^ t2) << 2) | (m1 | m2): Fraction(1)} if (m1 & m2) == 0 else {}
    m3_dim, m3_br, _ = build_ema_rat(d_sl2, br_sl2, wt_sl2, a3_dim, a3_mul, a3_wt, 2)
    om3 = omega1_mod_d_dim_rat(a3_dim, a3_mul, a3_wt, 2)
    der3_q, h2_3_q = ce_h2_dim_rat(m3_dim, m3_br)
    require(der3_q == m3_dim and h2_3_q == om3 == 1, "sl_2 Type II failed")
    a3b_dim, a3b_mul, a3b_wt = build_trunc_poly(1, [1], 2)
    m3b_dim, m3b_br, _ = build_ema_rat(d_sl2, br_sl2, wt_sl2, a3b_dim, a3b_mul, a3b_wt, 2)
    der3b_q, _ = ce_h2_dim_rat(m3b_dim, m3b_br)
    require(der3b_q < m3b_dim, "sl_2 Type II with A_1^2 != A_0 should not be perfect")
    print(f"[PASS] Thm 2 (sl_2 Type II, exact Q): H^2 = {h2_3_q} when A_1^2 = A_0;"
          f" not perfect ({der3b_q} < {m3b_dim}) otherwise")

    # Theorem 3 (so_8 triality, g^Gamma = G_2): H^2 = (Omega/d)^Gamma + Lambda^2 terms.
    a4a_dim, a4a_wt = 3, [0, 1, 1]
    a4a_mul = {(i, j): ({i | j: Fraction(1)} if (i == 0 or j == 0) else {})
               for i in range(3) for j in range(3)}
    a4b_dim, a4b_mul, a4b_wt = build_trunc_poly(2, [1, 1], 3)
    a4c_dim, a4c_mul, a4c_wt = build_trunc_poly(2, [1, 2], 3)
    a4d_dim, a4d_wt = 6, [0, 0, 1, 1, 1, 1]
    a4d_mul = {(i, j): {} for i in range(6) for j in range(6)}
    for i in range(6):
        a4d_mul[(0, i)] = {i: Fraction(1)}
        a4d_mul[(i, 0)] = {i: Fraction(1)}
    for u, v, w in ((1, 2, 3), (1, 4, 5)):
        a4d_mul[(u, v)] = {w: Fraction(1)}
        a4d_mul[(v, u)] = {w: Fraction(1)}
    for (adim, amul, awt, om_exp, h2_exp) in ((a4a_dim, a4a_mul, a4a_wt, 0, 1),
                                               (a4b_dim, a4b_mul, a4b_wt, 0, 1),
                                               (a4c_dim, a4c_mul, a4c_wt, 1, 1),
                                               (a4d_dim, a4d_mul, a4d_wt, 0, 2)):
        mdim, mbr, _ = build_ema_rat(d_so8, br_so8, wt_so8, adim, amul, awt, 3)
        om = omega1_mod_d_dim_rat(adim, amul, awt, 3)
        for p in primes:
            der, h2 = ce_h2_dim_mod(mdim, mbr, p)
            require(der == mdim and om == om_exp and h2 == h2_exp, f"so_8 triality failed mod {p}")
    print("[PASS] Thm 3 (so_8 triality, g^Gamma = G_2): perfect, H^2 = 1, 1, 1, 2 as predicted")

    # Theorem 4 contrast (G_2, order-3 inner, g_0 = sl_3).
    m5a_dim, m5a_br, _ = build_ema_rat(d_g2, br_g2, wt_g2, a4b_dim, a4b_mul, a4b_wt, 3)
    der5a_q, h2_5a_q = ce_h2_dim_rat(m5a_dim, m5a_br)
    require(der5a_q == m5a_dim and h2_5a_q == 0, "G_2 order-3 (1,1) failed")
    m5b_dim, m5b_br, _ = build_ema_rat(d_g2, br_g2, wt_g2, a4c_dim, a4c_mul, a4c_wt, 3)
    der5b_q, h2_5b_q = ce_h2_dim_rat(m5b_dim, m5b_br)
    require(der5b_q == m5b_dim and h2_5b_q == 1, "G_2 order-3 (1,2) failed")
    print("[PASS] Thm 4 (G_2 order 3, g_0 = sl_3, exact Q): H^2 = 0 and 1 = (Omega^1/d)^Gamma")

    verify_obstruction_iii_sp8()
    verify_graded_polynomial_rings()
    verify_local_triality()

    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
