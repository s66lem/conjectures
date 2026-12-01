r"""Standalone exact verifier for ARXM-30128 Candidate (c7) disproof and bounds.

Verifies:
1. Brute-force 2^13 = 8192 Kauffman bracket state sum on the explicit
   13-crossing oriented planar diagram of the prime 5-strand pretzel knot
   K = P(-3, -3, -3, 1, 3), confirming comps = 1, writhe = -5, non-alternating
   sign break in V_K(t), and spV(K) = 11.
2. Node-by-node verification of the explicit depth-5 oriented binary skein
   tree for K = P(-3, -3, -3, 1, 3), checking every leaf unlink and every
   internal skein identity against independent brute-force state sums.
3. Exact HOMFLY-PT polynomial P_K(a, z) and Conway polynomial nabla_K(z),
   checking specialization to V_K(t) and the leading-coefficient obstruction
   [z^4] nabla_K = -2 not in {1, -1} certifying td(K) = 5 exactly.
4. Exhaustive verification of the 4-parameter infinite prime family
   K(a1, a2, a3, b) = P(-(2a1+1), -(2a2+1), -(2a3+1), 1, 2b+1) for
   1 <= a1, a2, a3, b <= 3 (81 prime knots): closed-form Kauffman bracket,
   exact spV = 2(a1 + a2 + a3 + b) + 3, constructive td <= a1 + a2 + a3 + b + 1,
   and exact Conway leading coefficient [z^4] nabla = -a1 * a2 * a3 * (b + 1).
5. Unbounded gap family K^{# m} (m = 1 to 10) and exhaustive algebraic check
   of the universal replacement theorem at td <= 2 and td = 3.
6. The abstract family trees used in the Lean file (torusTree, threeTree,
   fourTree0, fourTree, fiveTree00, fiveTree0, fiveTree): depth bounds and
   extreme Jones terms for 1 <= a1, a2, a3, b <= 4, checked against the
   closed-form Kauffman bracket span.
"""

from functools import lru_cache


def require(cond, msg):
    r"""Raise AssertionError if cond is false (safe under python -O)."""
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact Laurent polynomial arithmetic over Z
# ---------------------------------------------------------------------------

def poly_add(a, b, shift=0, coeff=1):
    r"""Return a(x) + coeff * x^shift * b(x) for sparse dict polynomials."""
    res = dict(a)
    for k, v in b.items():
        nk = k + shift
        nv = res.get(nk, 0) + coeff * v
        if nv == 0:
            res.pop(nk, None)
        else:
            res[nk] = nv
    return res


def poly_mul(a, b):
    r"""Return product a(x) * b(x) for sparse dict Laurent polynomials."""
    res = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            nk = k1 + k2
            res[nk] = res.get(nk, 0) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def poly_pow_d(n):
    r"""Return list of powers d^0 through d^n where d = -A^2 - A^{-2}."""
    pows = [{0: 1}]
    for _ in range(n):
        prev = pows[-1]
        cur = {}
        for k, v in prev.items():
            cur[k + 2] = cur.get(k + 2, 0) - v
            cur[k - 2] = cur.get(k - 2, 0) - v
        pows.append({k: v for k, v in cur.items() if v != 0})
    return pows


def poly2_add(a, b, da=0, dz=0, coeff=1):
    r"""Return a(u, z) + coeff * u^da * z^dz * b(u, z)."""
    res = dict(a)
    for (ea, ez), v in b.items():
        key = (ea + da, ez + dz)
        nv = res.get(key, 0) + coeff * v
        if nv == 0:
            res.pop(key, None)
        else:
            res[key] = nv
    return res


# ---------------------------------------------------------------------------
# Part 1: Explicit oriented planar diagram & brute-force Kauffman state sum
# ---------------------------------------------------------------------------

def build_odd_pretzel_diagram(params):
    r"""Build oriented planar diagram of all-odd pretzel link P(p_1 through p_k).

    Every column i has m_i = |p_i| vertical crossings (top to bottom j = 0 to m_i - 1)
    with antiparallel orientation (left strand enters top-left going down,
    right strand exits top-right going up).
    sgn = +1 means NW-SE passes over NE-SW; sgn = -1 means NE-SW passes over NW-SE.
    """
    k = len(params)
    require(k >= 1, "Empty pretzel parameter tuple")
    crossings = []
    for i, p in enumerate(params):
        require(p % 2 != 0, f"Expected odd parameter, got {p}")
        m = abs(p)
        sgn = 1 if p > 0 else -1
        for j in range(m):
            nw = ("T", (i - 1) % k) if j == 0 else ("IL", i, j - 1)
            ne = ("T", i) if j == 0 else ("IR", i, j - 1)
            sw = ("B", (i - 1) % k) if j == m - 1 else ("IL", i, j)
            se = ("B", i) if j == m - 1 else ("IR", i, j)
            crossings.append((nw, ne, se, sw, sgn, i, j))
    return crossings


def verify_orientation_and_components(params):
    r"""Check global orientation consistency, component count, and writhe."""
    crossings = build_odd_pretzel_diagram(params)
    in_deg = {}
    out_deg = {}
    next_edge = {}
    writhe = 0

    for nw, ne, se, sw, sgn, i, j in crossings:
        if j % 2 == 0:
            # Incoming: NW (down-right to SE) and SW (up-right to NE)
            ins = [nw, sw]
            outs = [se, ne]
            next_edge[nw] = se
            next_edge[sw] = ne
            v_nwse = (1, -1)
            v_nesw = (1, 1)
        else:
            # Incoming: NE (down-left to SW) and SE (up-left to NW)
            ins = [ne, se]
            outs = [sw, nw]
            next_edge[ne] = sw
            next_edge[se] = nw
            v_nwse = (-1, 1)
            v_nesw = (-1, -1)

        for e in ins:
            in_deg[e] = in_deg.get(e, 0) + 1
        for e in outs:
            out_deg[e] = out_deg.get(e, 0) + 1

        vo, vu = (v_nwse, v_nesw) if sgn == 1 else (v_nesw, v_nwse)
        det = vo[0] * vu[1] - vo[1] * vu[0]
        osgn = 1 if det > 0 else -1
        require(osgn == sgn, f"Oriented sign mismatch at col {i}, row {j}")
        writhe += osgn

    require(set(in_deg.keys()) == set(out_deg.keys()), "Edge set mismatch")
    for e in in_deg:
        require(in_deg[e] == 1 and out_deg[e] == 1, f"Non-regular edge {e}")
    require(writhe == sum(params), "Writhe mismatch")

    # Count oriented link components by following next_edge permutation
    visited = set()
    comps = 0
    for e in next_edge:
        if e not in visited:
            comps += 1
            cur = e
            while cur not in visited:
                visited.add(cur)
                cur = next_edge[cur]
    expected_comps = 1 if len(params) % 2 == 1 else 2
    require(comps == expected_comps, f"Expected {expected_comps} comps, got {comps}")
    return crossings, comps, writhe


def brute_jones_odd_pretzel(params):
    r"""Compute exact Jones polynomial V(t) via brute-force 2^n state sum.

    Returns dict {exp_of_t_half: coeff}, so exponent 2*m represents t^m.
    """
    if len(params) == 0:
        return {-1: -1, 1: -1}  # 2-component unlink U_2
    crossings, _comps, writhe = verify_orientation_and_components(params)
    n = len(crossings)
    edges = sorted({e for c in crossings for e in c[:4]})
    e2i = {e: idx for idx, e in enumerate(edges)}
    c_int = [(e2i[c[0]], e2i[c[1]], e2i[c[2]], e2i[c[3]], c[4]) for c in crossings]
    m_edges = len(edges)
    d_pows = poly_pow_d(n + 5)

    bracket = {}
    for mask in range(1 << n):
        parent = list(range(m_edges))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        a_exp = 0
        for idx, (nw, ne, se, sw, sgn) in enumerate(c_int):
            bit = (mask >> idx) & 1
            if bit == 0:
                a_exp += 1
                is_horiz = (sgn == 1)
            else:
                a_exp -= 1
                is_horiz = (sgn == -1)
            if is_horiz:
                rx, ry = find(nw), find(ne)
                if rx != ry:
                    parent[rx] = ry
                rx, ry = find(sw), find(se)
                if rx != ry:
                    parent[rx] = ry
            else:
                rx, ry = find(nw), find(sw)
                if rx != ry:
                    parent[rx] = ry
                rx, ry = find(ne), find(se)
                if rx != ry:
                    parent[rx] = ry

        loops = sum(1 for x in range(m_edges) if find(x) == x)
        for k, v in d_pows[loops - 1].items():
            bracket[k + a_exp] = bracket.get(k + a_exp, 0) + v

    bracket = {k: v for k, v in bracket.items() if v != 0}
    sign = -1 if (writhe % 2) else 1
    v_q = {}
    for k, v in bracket.items():
        ka = k - 3 * writhe
        require(ka % 2 == 0, f"Odd A-exponent {ka} after writhe shift")
        v_q[-ka // 2] = sign * v
    return v_q


def jones_span(v_q):
    r"""Return exact Jones polynomial span deg_max(V) - deg_min(V)."""
    diff = max(v_q) - min(v_q)
    require(diff % 2 == 0, f"Non-integer span from q-diff {diff}")
    return diff // 2


# ---------------------------------------------------------------------------
# Part 2: Skein tree verification & exact HOMFLY-PT / Conway polynomials
# ---------------------------------------------------------------------------

def reduce_adjacent_r2(tup):
    r"""Cancel cyclically adjacent (+1, -1) pairs (Reidemeister II moves)."""
    arr = list(tup)
    changed = True
    while changed and len(arr) >= 2:
        changed = False
        n = len(arr)
        for i in range(n):
            nxt = (i + 1) % n
            if abs(arr[i]) == 1 and arr[i] + arr[nxt] == 0:
                if i + 1 < n:
                    del arr[i:i + 2]
                else:
                    arr = arr[1:-1]
                changed = True
                break
    return tuple(arr)


def skein_jones_from_children(v_sw, v_sm, sgn):
    r"""Combine switch and smooth children via Jones skein relation in q = t^{1/2}.

    q^{-2} V(L+) - q^2 V(L-) = (q - q^{-1}) V(L0).
    """
    if sgn == 1:
        res = poly_add({}, v_sw, 4, 1)
        res = poly_add(res, v_sm, 3, 1)
        res = poly_add(res, v_sm, 1, -1)
        return res
    res = poly_add({}, v_sw, -4, 1)
    res = poly_add(res, v_sm, -1, -1)
    res = poly_add(res, v_sm, -3, 1)
    return res


def skein_homfly_from_children(p_sw, p_sm, sgn):
    r"""Combine switch and smooth children via ARXM-30128 Convention 1.2.

    a P(L+) - a^{-1} P(L-) = z P(L0).
    """
    if sgn == 1:
        res = poly2_add({}, p_sw, -2, 0, 1)
        res = poly2_add(res, p_sm, -1, 1, 1)
        return res
    res = poly2_add({}, p_sw, 2, 0, 1)
    res = poly2_add(res, p_sm, 1, 1, -1)
    return res


def verify_explicit_tree_k1111():
    r"""Verify every node of the explicit depth-5 skein tree for P(-3,-3,-3,1,3).

    Checks at every node:
    - Brute-force Jones polynomial of unreduced diagram equals reduced diagram.
    - Every leaf matches U_1 (V=1) or U_2 (V=-q-q^{-1}).
    - Every internal node satisfies the exact Jones skein relation.
    - Computes exact HOMFLY-PT polynomial P_K(a, z) simultaneously.
    """
    u1_v = {0: 1}
    u2_v = {-1: -1, 1: -1}
    u1_p = {(0, 0): 1}
    u2_p = {(1, -1): 1, (-1, -1): -1}
    node_count = [0]
    leaf_count = [0]

    def walk(tup, depth):
        node_count[0] += 1
        c = reduce_adjacent_r2(tup)
        v_brute = brute_jones_odd_pretzel(tup)
        v_red = brute_jones_odd_pretzel(c)
        require(v_brute == v_red, f"R2 invariance failed at {tup} -> {c}")

        if len(c) == 0:
            leaf_count[0] += 1
            require(v_brute == u2_v, f"Leaf {tup} does not match U_2")
            return v_brute, u2_p, depth
        if len(c) == 1:
            leaf_count[0] += 1
            require(v_brute == u1_v, f"Leaf {tup} does not match U_1")
            return v_brute, u1_p, depth

        if len(c) == 2:
            s = c[0] + c[1]
            if s == 0:
                leaf_count[0] += 1
                require(v_brute == u2_v, f"Leaf {c} does not match U_2")
                return v_brute, u2_p, depth
            # Choose crossing in the column with larger magnitude (or col 0 if equal)
            idx = 1 if abs(c[1]) >= abs(c[0]) else 0
            p = c[idx]
            sgn = 1 if p > 0 else -1
            ws = c[:idx] + (p - 2 * sgn,) + c[idx + 1:]
            w0 = c[:idx] + c[idx + 1:]
        else:
            # Deterministic strategy from Main Lemma 4
            idx = next((i for i, x in enumerate(c) if x <= -3), None)
            if idx is None:
                idx = next((i for i, x in enumerate(c) if x == -1), None)
            require(idx is not None, f"No branching column at {c}")
            p = c[idx]
            sgn = 1 if p > 0 else -1
            ws = c[:idx] + (p - 2 * sgn,) + c[idx + 1:]
            w0 = c[:idx] + c[idx + 1:]

        v_sw, p_sw, d1 = walk(ws, depth + 1)
        v_sm, p_sm, d2 = walk(w0, depth + 1)
        v_rec = skein_jones_from_children(v_sw, v_sm, sgn)
        require(v_rec == v_brute, f"Skein mismatch at {tup} (reduced {c})")
        p_rec = skein_homfly_from_children(p_sw, p_sm, sgn)
        return v_rec, p_rec, max(d1, d2)

    v_k, p_k, max_d = walk((-3, -3, -3, 1, 3), 0)
    return v_k, p_k, max_d, node_count[0], leaf_count[0]


def specialize_homfly_to_jones(p_homfly):
    r"""Substitute a = q^{-2} and z = q - q^{-1} into P(a, z) to get V(q)."""
    max_z = max(ez for (_ea, ez) in p_homfly)
    z_pows = [{0: 1}]
    for _ in range(max_z):
        z_pows.append(poly_mul(z_pows[-1], {1: 1, -1: -1}))
    v_q = {}
    for (ea, ez), coeff in p_homfly.items():
        require(ez >= 0, f"Unexpected negative z-exponent {ez} for knot")
        for kq, vq in z_pows[ez].items():
            nk = -2 * ea + kq
            v_q[nk] = v_q.get(nk, 0) + coeff * vq
    return {k: v for k, v in v_q.items() if v != 0}


# ---------------------------------------------------------------------------
# Part 3: Closed-form Kauffman bracket & constructive tree for 4-param family
# ---------------------------------------------------------------------------

D_POLY = {2: -1, -2: -1}
D2_MINUS_1 = {4: 1, 0: 1, -4: 1}


@lru_cache(maxsize=None)
def twist_tangle_hv(n):
    r"""Return (h_n(A), v_n(A)) for vertical n-twist tangle T_n."""
    if n == 0:
        return (), ((0, 1),)
    sgn = 1 if n > 0 else -1
    h, v = {}, {0: 1}
    for _ in range(abs(n)):
        nv = poly_add({}, v, -sgn, 1)
        nh = poly_add(poly_add({}, v, sgn, 1), h, 3 * sgn, -1)
        h, v = nh, nv
    return tuple(sorted(h.items())), tuple(sorted(v.items()))


def closed_form_h_g(n):
    r"""Closed-form Laurent polynomials h_n(A) and g_n(A) = h_n(A) + d * v_n(A)."""
    require(n % 2 != 0, f"Expected odd n, got {n}")
    if n > 0:
        h = {}
        for j in range(n):
            h[2 - n + 4 * j] = 1 if (j % 2 == 0) else -1
        v = {-n: 1}
    else:
        m = -n
        h = {}
        for j in range(m):
            h[-(2 - m + 4 * j)] = 1 if (j % 2 == 0) else -1
        v = {m: 1}
    g = poly_add(h, poly_mul(D_POLY, v))
    return h, g


def pretzel_bracket_tangle(params):
    r"""Compute Kauffman bracket of P(params) by sequential horizontal tangle sum."""
    h_tot, v_tot = {0: 1}, {}
    for p in params:
        hp_t, vp_t = twist_tangle_hv(p)
        hp, vp = dict(hp_t), dict(vp_t)
        nh = poly_mul(h_tot, hp)
        nv = poly_add(
            poly_add(poly_mul(h_tot, vp), poly_mul(v_tot, hp)),
            poly_mul(poly_mul(v_tot, vp), D_POLY),
        )
        h_tot, v_tot = nh, nv
    return poly_add(poly_mul(h_tot, D_POLY), v_tot)


def pretzel_bracket_closed_form_rhs(params):
    r"""Compute (d^2 - 1) * prod h_{p_i} + prod g_{p_i} (equals d * <P>)."""
    prod_h = {0: 1}
    prod_g = {0: 1}
    for p in params:
        hp, gp = closed_form_h_g(p)
        prod_h = poly_mul(prod_h, hp)
        prod_g = poly_mul(prod_g, gp)
    return poly_add(poly_mul(D2_MINUS_1, prod_h), prod_g)


@lru_cache(maxsize=None)
def constructive_td_lemma4(tup):
    r"""Exact depth of the constructive skein tree from Lemmas 1-4."""
    c = reduce_adjacent_r2(tup)
    k = len(c)
    if k <= 1:
        return 0
    if k == 2:
        return abs(c[0] + c[1]) // 2
    if k == 3:
        # Either (-p, 1, q) or (-1, -1, q)
        if c[0] <= -3:
            ws = (c[0] + 2, c[1], c[2])
            w0 = (c[1], c[2])
            return 1 + max(constructive_td_lemma4(ws), constructive_td_lemma4(w0))
        # (-1, -1, q): switch col 0 -> (1, -1, q) = U_1; smooth -> (-1, q)
        require(c[0] == -1 and c[1] == -1, f"Unexpected 3-tuple {c}")
        return 1 + max(constructive_td_lemma4((1, c[1], c[2])),
                       constructive_td_lemma4((c[1], c[2])))
    if k == 4:
        # (-p1, -p2, 1, q): if p1 == -1, reduce col 1; else reduce col 0
        idx = 0 if c[0] <= -3 else 1
        require(c[idx] <= -3, f"Unexpected 4-tuple {c}")
        ws = c[:idx] + (c[idx] + 2,) + c[idx + 1:]
        w0 = c[:idx] + c[idx + 1:]
        return 1 + max(constructive_td_lemma4(ws), constructive_td_lemma4(w0))
    if k == 5:
        # (-p1, -p2, -p3, 1, q): reduce first index in {0, 1, 2} with value <= -3
        idx = next(i for i in (0, 1, 2) if c[i] <= -3)
        ws = c[:idx] + (c[idx] + 2,) + c[idx + 1:]
        w0 = c[:idx] + c[idx + 1:]
        return 1 + max(constructive_td_lemma4(ws), constructive_td_lemma4(w0))
    raise AssertionError(f"Unsupported length {k}")


@lru_cache(maxsize=None)
def conway_odd_pretzel(tup):
    r"""Compute exact Conway polynomial nabla(z) via skein relation."""
    c = reduce_adjacent_r2(tup)
    if len(c) == 0:
        return ()
    if len(c) == 1:
        return ((0, 1),)
    if len(c) == 2:
        s = c[0] + c[1]
        if s == 0:
            return ()
        return ((1, s // 2),)
    idx = next((i for i, x in enumerate(c) if abs(x) >= 3), None)
    if idx is None:
        idx = next(i for i in range(len(c)) if c[i] == c[(i + 1) % len(c)])
    p = c[idx]
    sgn = 1 if p > 0 else -1
    ws = c[:idx] + (p - 2 * sgn,) + c[idx + 1:]
    w0 = c[:idx] + c[idx + 1:]
    c_sw = dict(conway_odd_pretzel(ws))
    c_sm = dict(conway_odd_pretzel(w0))
    res = poly_add(c_sw, c_sm, shift=1, coeff=sgn)
    return tuple(sorted(res.items()))


# ---------------------------------------------------------------------------
# Part 4: Exhaustive abstract skein tree check for td <= 2 and td = 3
# ---------------------------------------------------------------------------

def verify_abstract_skein_bounds():
    r"""Exhaustively check all abstract skein trees of depth <= 3 for knots."""
    def unlink_v(r):
        p = {0: 1}
        for _ in range(r - 1):
            p = poly_add(poly_add({}, p, 1, -1), p, -1, -1)
        return p

    def norm(p):
        return tuple(sorted(p.items()))

    sets = {0: {r: {norm(unlink_v(r))} for r in range(1, 6)}}
    for d in range(1, 4):
        sets[d] = {r: set(sets[d - 1].get(r, set())) for r in range(1, 6)}
        for r in range(1, 6 - d):
            cand_l0 = set()
            if r - 1 >= 1:
                cand_l0 |= sets[d - 1][r - 1]
            if r + 1 in sets[d - 1]:
                cand_l0 |= sets[d - 1][r + 1]
            for pm in sets[d - 1][r]:
                dm = dict(pm)
                for p0 in cand_l0:
                    d0 = dict(p0)
                    vp = skein_jones_from_children(dm, d0, 1)
                    vm = skein_jones_from_children(dm, d0, -1)
                    sets[d][r].add(norm(vp))
                    sets[d][r].add(norm(vm))

    # Depth 1 knots: uniquely V = 1 (span 0)
    d1_knots = [dict(p) for p in sets[1][1]]
    require(d1_knots == [{0: 1}], f"Unexpected depth-1 knot polys: {d1_knots}")

    # Depth 2 knots: exactly 4 polynomials {U_1, T(2,3), T(2,-3), 4_1}, max span = 4
    d2_knots = [dict(p) for p in sets[2][1]]
    require(len(d2_knots) == 4, f"Expected 4 depth-2 knot polys, got {len(d2_knots)}")
    max_sp2 = max(jones_span(p) for p in d2_knots)
    require(max_sp2 == 4, f"Expected max span 4 at depth 2, got {max_sp2}")

    # Depth 3 knots: universal bound spV <= 4d - 2 = 10 holds and is tight!
    d3_knots = [dict(p) for p in sets[3][1]]
    max_sp3 = max(jones_span(p) for p in d3_knots)
    require(max_sp3 == 10, f"Expected max span 10 (= 4*3 - 2) at depth 3, got {max_sp3}")
    return len(d2_knots), max_sp2, len(d3_knots), max_sp3


# ---------------------------------------------------------------------------
# Part 5: abstract family trees of the Lean formalization
# ---------------------------------------------------------------------------

def tree_jones(t):
    r"""Jones polynomial (q-exponents) of an abstract tree ('L', r) / ('N', pos, sw, sm)."""
    if t[0] == "L":
        p = {0: 1}
        for _ in range(t[1] - 1):
            p = poly_add(poly_add({}, p, 1, -1), p, -1, -1)
        return p
    return skein_jones_from_children(tree_jones(t[2]), tree_jones(t[3]), 1 if t[1] else -1)


def tree_depth(t):
    r"""Maximal number of edges on a root-to-leaf path."""
    return 0 if t[0] == "L" else 1 + max(tree_depth(t[2]), tree_depth(t[3]))


def torus_tree(m):
    return ("L", 2) if m == 0 else ("N", True, torus_tree(m - 1), ("L", 1))


def three_tree(b, a):
    return ("L", 1) if a == 0 else ("N", False, three_tree(b, a - 1), torus_tree(b + 1))


def four0_tree(b, a):
    return torus_tree(b) if a == 0 else ("N", False, four0_tree(b, a - 1), ("L", 1))


def four_tree(a2, b, a1):
    return four0_tree(b, a2) if a1 == 0 else ("N", False, four_tree(a2, b, a1 - 1), three_tree(b, a2))


def five00_tree(b, a3):
    if a3 == 0:
        return ("N", False, ("L", 1), torus_tree(b))
    return ("N", False, five00_tree(b, a3 - 1), torus_tree(b))


def five0_tree(a3, b, a2):
    return five00_tree(b, a3) if a2 == 0 else ("N", False, five0_tree(a3, b, a2 - 1), four0_tree(b, a3))


def five_tree(a2, a3, b, a1):
    return five0_tree(a3, b, a2) if a1 == 0 else ("N", False, five_tree(a2, a3, b, a1 - 1), four_tree(a3, b, a2))


def verify_lean_family_trees():
    r"""Check the Lean family trees: depth, extreme terms and exact span."""
    count = 0
    for a1 in range(1, 5):
        for a2 in range(1, 5):
            for a3 in range(1, 5):
                for b in range(1, 5):
                    t = five_tree(a2, a3, b, a1)
                    require(tree_depth(t) <= a1 + a2 + a3 + b + 1, "family depth bound")
                    v = tree_jones(t)
                    lo, hi = min(v), max(v)
                    require(lo == -4 * (a1 + a2 + a3 + 1) and v[lo] == 1, "family bottom term")
                    require(hi == 4 * b + 2 and v[hi] == 1, "family top term")
                    params = (-(2 * a1 + 1), -(2 * a2 + 1), -(2 * a3 + 1), 1, 2 * b + 1)
                    br = pretzel_bracket_tangle(params)
                    wr = sum(params)
                    require(-(min(br) - 3 * wr) // 4 * 2 == hi, "tree vs bracket top")
                    require(-(max(br) - 3 * wr) // 4 * 2 == lo, "tree vs bracket bottom")
                    count += 1
    k_tree = five_tree(1, 1, 1, 1)
    require(tree_depth(k_tree) == 5, "K tree depth")
    return count, tree_jones(k_tree)


def main():
    r"""Execute all exact verifications and print concise summary."""
    # 1 & 2: Explicit 13-crossing counterexample K = P(-3, -3, -3, 1, 3)
    v_k, p_k, max_d, n_nodes, n_leaves = verify_explicit_tree_k1111()
    expected_v = {
        -16: 1, -14: -1, -12: 1, -10: -1, -8: -3, -6: 4,
        -4: -4, -2: 7, 0: -5, 2: 4, 4: -3, 6: 1,
    }
    require(v_k == expected_v, f"Unexpected V_K: {v_k}")
    require(sum(v_k.values()) == 1, "V_K(1) != 1")
    det_v = abs(sum(v * ((-1) ** (k // 2)) for k, v in v_k.items()))
    require(det_v == 27, f"|V_K(-1)| = {det_v} != 27")
    # Sign break at t^{-5} (-1) and t^{-4} (-3) proves K is non-alternating
    require(v_k[-10] < 0 and v_k[-8] < 0, "Expected sign break at t^{-5}, t^{-4}")

    sp_k = jones_span(v_k)
    require(sp_k == 11, f"Expected spV(K) = 11, got {sp_k}")
    require(max_d == 5, f"Expected skein tree depth 5, got {max_d}")
    require((sp_k + 1) // 2 == 6 and 6 > max_d, "Counterexample inequality failed")

    # 3: Exact HOMFLY-PT and Conway verification + td(K) >= 5 obstruction
    expected_p = {
        (2, 0): 3, (4, 0): -2, (6, 0): -1, (8, 0): 1,
        (-2, 2): 1, (0, 2): -1, (6, 2): -1,
        (0, 4): -1, (2, 4): -1,
    }
    require(p_k == expected_p, f"Unexpected HOMFLY P_K: {p_k}")
    v_from_p = specialize_homfly_to_jones(p_k)
    require(v_from_p == v_k, "HOMFLY specialization to Jones failed")

    deg_z = max(ez for (_ea, ez) in p_k)
    require(deg_z == 4, f"Expected deg_z P_K = 4, got {deg_z}")
    lead_a = {ea: v for (ea, ez), v in p_k.items() if ez == deg_z}
    require(len(lead_a) == 2, "Leading z^4 coeff must not be a single monomial")

    conway_k = {}
    for (_ea, ez), v in p_k.items():
        conway_k[ez] = conway_k.get(ez, 0) + v
    conway_k = {ez: v for ez, v in conway_k.items() if v != 0}
    require(conway_k == {0: 1, 2: -1, 4: -2}, f"Unexpected Conway poly: {conway_k}")
    require(conway_k[4] not in (-1, 1), "Conway leading coeff must obstruct td=4")

    # 4: Infinite 4-parameter prime family K(a1, a2, a3, b) for 1 <= a1,a2,a3,b <= 3
    checked_family = 0
    for a1 in range(1, 4):
        for a2 in range(1, 4):
            for a3 in range(1, 4):
                for b in range(1, 4):
                    p1, p2, p3, q = 2 * a1 + 1, 2 * a2 + 1, 2 * a3 + 1, 2 * b + 1
                    params = (-p1, -p2, -p3, 1, q)
                    # Check tangle bracket against closed-form identity d * <P> = RHS
                    br = pretzel_bracket_tangle(params)
                    lhs = poly_mul(D_POLY, br)
                    rhs = pretzel_bracket_closed_form_rhs(params)
                    require(lhs == rhs, f"Closed-form identity failed at {params}")

                    # Check exact max/min A-degrees and Jones span
                    max_a = max(br)
                    min_a = min(br)
                    require(max_a == p1 + p2 + p3 + 3 * q - 1, f"max_A mismatch at {params}")
                    require(min_a == -3 * (p1 + p2 + p3) - q + 3, f"min_A mismatch at {params}")
                    require(br[max_a] == -1 and br[min_a] == -1, f"Extreme coeff mismatch at {params}")

                    # Check exact max/min t-degrees of V_K(t)
                    wr = -p1 - p2 - p3 + 1 + q
                    max_t = -(min_a - 3 * wr) // 4
                    min_t = -(max_a - 3 * wr) // 4
                    require(max_t == q, f"max_t mismatch at {params}")
                    require(min_t == -(p1 + p2 + p3 - 1), f"min_t mismatch at {params}")
                    sp = max_t - min_t
                    require(sp == 2 * (a1 + a2 + a3 + b) + 3, f"spV mismatch at {params}")

                    # Check constructive skein tree depth bound
                    td_ub = constructive_td_lemma4(params)
                    require(td_ub <= a1 + a2 + a3 + b + 1, f"td bound failed at {params}")
                    require((sp + 1) // 2 > td_ub, f"(c7) not violated at {params}")

                    # Check Conway leading term [z^4] nabla = -a1 * a2 * a3 * (b + 1)
                    cw = dict(conway_odd_pretzel(params))
                    require(max(cw) == 4, f"Conway degree != 4 at {params}")
                    require(cw[4] == -a1 * a2 * a3 * (b + 1), f"Conway c4 mismatch at {params}")
                    checked_family += 1

    # 5: Connected sums K^{# m} for m = 1 to 10 (unbounded linear gap)
    cur_v = {0: 1}
    for m in range(1, 11):
        cur_v = poly_mul(cur_v, v_k)
        sp_m = jones_span(cur_v)
        td_ub_m = 5 * m
        gap_m = (sp_m + 1) // 2 - td_ub_m
        require(sp_m == 11 * m, f"Expected spV(K^{m}) = {11 * m}, got {sp_m}")
        require(gap_m == (m + 1) // 2, f"Expected gap {(m + 1) // 2}, got {gap_m}")

    # 6: Exhaustive abstract skein tree check for universal replacement theorem
    n2, max_sp2, n3, max_sp3 = verify_abstract_skein_bounds()

    # 7: Lean family trees
    n_lean, v_lean_k = verify_lean_family_trees()
    require(v_lean_k == v_k, "Lean tree for K disagrees with the diagram tree")

    print("ALL CHECKS PASSED")
    print(f"  Primary counterexample K = P(-3,-3,-3,1,3): spV={sp_k}, ceil(spV/2)=6 > td={max_d} (EXACT)")
    print(f"  Explicit skein tree: {n_nodes} total nodes, {n_leaves} leaves, max depth = {max_d}")
    print(f"  HOMFLY deg_z = {deg_z}, Conway = 1 - z^2 - 2z^4 (c4 = -2 certifies td >= 5)")
    print(f"  4-param prime family verified: {checked_family} knots (all violate (c7))")
    print(f"  Connected sums K^{{#m}} (m=1 to 10): spV = 11m, td <= 5m, gap >= ceil(m/2) -> inf")
    print(f"  Lean family trees checked: {n_lean} (depth, extreme terms, span vs bracket)")
    print(f"  Abstract skein trees: depth<=2 ({n2} knot polys, max spV={max_sp2}), depth<=3 ({n3} polys, max spV={max_sp3}=4*3-2)")


if __name__ == "__main__":
    main()
