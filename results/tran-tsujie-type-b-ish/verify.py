r"""Verify Tran-Tsujie Conjecture 1.17 (Algebraic Combinatorics 8(1) 2025, arXiv:2304.12022).

For a digraph G on [l] (loops L, edges (i,j) with i < j) the type B Shi and Ish arrangements are
  S(G) = Cox(B_l) + {x_i = 1 : i in L} + {x_i - x_j = 1 : (i,j) in E},
  I(G) = Cox(B_l) + {x_i = 1 : i in L} + {x_i = l + 2 - j : (i,j) in E}   (1-based j).
Claim: chi_S(G)(t) = chi_I(G)(t) = sum_k (-1)^k r_k(G) prod_{s=k}^{l-1} (t - 1 - 2s),
where r_k(G) counts k-rook placements on the board with cells (i,j) for edges and (i,l+1)
for loops.

Checks (standard library only, single process):
  A. exact characteristic polynomials by Whitney's formula over Q for every digraph with
     l = 2, 3, compared with the rook formula (independent of the finite field method);
  B. complement counts in (Z/q)^l for every digraph, odd q with 5 <= q <= 13 (l = 2),
     7 <= q <= 15 (l = 3), 9 <= q <= 15 (l = 4) and q = 11 (l = 5), including the composite
     moduli 9 and 15, compared with the rook formula;
  C. the block-placement count N(a; p_1..p_r) = 2^r (m-l+r)(m-l+r-1)...(m-l+1).

Run: python -O -W error verify.py
"""
import itertools
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def extra_rows(l, side):
    """Non-Coxeter hyperplanes as (coefficients, constant): loops first, then edges."""
    rows = []
    for i in range(l):
        v = [0] * l
        v[i] = 1
        rows.append((v, 1))
    for i in range(l):
        for j in range(i + 1, l):
            v = [0] * l
            if side == "S":
                v[i], v[j] = 1, -1
                rows.append((v, 1))
            else:
                v[i] = 1
                rows.append((v, l + 2 - (j + 1)))
    return rows


def cox_rows(l):
    rows = []
    for i in range(l):
        v = [0] * l
        v[i] = 1
        rows.append((v, 0))
    for i in range(l):
        for j in range(i + 1, l):
            for s in (1, -1):
                v = [0] * l
                v[i], v[j] = 1, s
                rows.append((v, 0))
    return rows


def board_cells(l, mask):
    cells = [(i, l) for i in range(l) if mask >> i & 1]
    b = l
    for i in range(l):
        for j in range(i + 1, l):
            if mask >> b & 1:
                cells.append((i, j))
            b += 1
    return cells


def rook_numbers(l, mask):
    cells = board_cells(l, mask)
    r = [0] * (l + 1)

    def rec(idx, rows, cols, k):
        if idx == len(cells):
            r[k] += 1
            return
        rec(idx + 1, rows, cols, k)
        i, j = cells[idx]
        if not (rows >> i & 1) and not (cols >> j & 1):
            rec(idx + 1, rows | 1 << i, cols | 1 << j, k + 1)

    rec(0, 0, 0, 0)
    return r


def formula_poly(l, mask):
    """Coefficients (index = power of t) of sum_k (-1)^k r_k prod_{s=k}^{l-1} (t - 1 - 2s)."""
    r = rook_numbers(l, mask)
    total = [0] * (l + 1)
    for k in range(l + 1):
        p = [1]
        for s in range(k, l):
            c = -(1 + 2 * s)
            p = [(p[d - 1] if d else 0) + c * (p[d] if d < len(p) else 0)
                 for d in range(len(p) + 1)]
        for d, x in enumerate(p):
            total[d] += (-1) ** k * r[k] * x
    return total


def evalp(p, t):
    return sum(c * t ** d for d, c in enumerate(p))


def reduce_row(basis, row, l):
    """Reduce an augmented row against an echelon basis [(pivot, row)] over Q."""
    row = list(row)
    for piv, b in basis:
        if row[piv] != 0:
            f = row[piv] / b[piv]
            row = [x - f * y for x, y in zip(row, b)]
    piv = next((c for c in range(l) if row[c] != 0), None)
    return piv, row


def whitney_contributions(l, rows, ncox):
    """For each extra-hyperplane mask e: sum over central S with extra part e of
    (-1)^|S| t^(l - rank S).  Subsets are enumerated by DFS with incremental elimination;
    an inconsistent subset prunes all of its supersets."""
    contrib = {}
    n = len(rows)
    aug = [[Fraction(x) for x in v] + [Fraction(c)] for v, c in rows]

    def dfs(idx, basis, size, emask):
        if idx == n:
            p = contrib.setdefault(emask, [0] * (l + 1))
            p[l - len(basis)] += (-1) ** size
            return
        dfs(idx + 1, basis, size, emask)
        piv, row = reduce_row(basis, aug[idx], l)
        bit = (1 << (idx - ncox)) if idx >= ncox else 0
        if piv is None:
            if row[l] != 0:
                return
            dfs(idx + 1, basis, size + 1, emask | bit)
        else:
            dfs(idx + 1, basis + [(piv, row)], size + 1, emask | bit)

    dfs(0, [], 0, 0)
    return contrib


def check_whitney(l):
    ne = l + l * (l - 1) // 2
    cox = cox_rows(l)
    for side in ("S", "I"):
        contrib = whitney_contributions(l, cox + extra_rows(l, side), len(cox))
        for g in range(1 << ne):
            chi = [0] * (l + 1)
            for e, p in contrib.items():
                if e & ~g == 0:
                    chi = [a + b for a, b in zip(chi, p)]
            require(chi == formula_poly(l, g), "Whitney l=%d side=%s G=%d" % (l, side, g))
    return 2 << ne


def check_counts(l, q):
    ne = l + l * (l - 1) // 2
    rows = {s: extra_rows(l, s) for s in ("S", "I")}
    hist = {s: [0] * (1 << ne) for s in ("S", "I")}
    for x in itertools.product(range(1, q), repeat=l):
        if any(x[i] == x[j] or (x[i] + x[j]) % q == 0
               for i in range(l) for j in range(i + 1, l)):
            continue
        for s in ("S", "I"):
            mk = 0
            for b, (v, c) in enumerate(rows[s]):
                if sum(a * y for a, y in zip(v, x)) % q == c % q:
                    mk |= 1 << b
            hist[s][mk] += 1
    full = (1 << ne) - 1
    for s in ("S", "I"):
        f = hist[s][:]
        for b in range(ne):
            for mk in range(1 << ne):
                if mk >> b & 1:
                    f[mk] += f[mk ^ 1 << b]
        for g in range(1 << ne):
            # points avoiding the hyperplanes of G = points whose hit set lies in ~G
            require(f[full ^ g] == evalp(formula_poly(l, g), q),
                    "count l=%d q=%d side=%s G=%d" % (l, q, s, g))
    return 2 << ne


def check_lemma(q, a, ps):
    """Placements of blocks t_u..t_u+p_u-1 in Z/q avoiding 0, the classes +-1..+-a and each
    other's classes, versus 2^r (m-l+r)...(m-l+1)."""
    m = (q - 1) // 2
    used = {0} | {v % q for v in range(1, a + 1)} | {-v % q for v in range(1, a + 1)}

    def rec(idx, avoid):
        if idx == len(ps):
            return 1
        tot = 0
        for t in range(q):
            blk = {(t + i) % q for i in range(ps[idx])}
            blk |= {-v % q for v in blk}
            if len(blk) == 2 * ps[idx] and not blk & avoid:
                tot += rec(idx + 1, avoid | blk)
        return tot

    l, r = a + sum(ps), len(ps)
    want = 1
    for u in range(1, r + 1):
        want *= 2 * (m - l + u)
    require(rec(0, used) == want, "lemma q=%d a=%d ps=%s" % (q, a, ps))


if __name__ == "__main__":
    n = check_whitney(2) + check_whitney(3)
    print("A. exact Whitney chi(S(G)) = chi(I(G)) = rook formula, l=2,3:", n, "arrangements")
    tot = 0
    for l, qs in ((2, (5, 7, 9, 11, 13)), (3, (7, 9, 11, 13, 15)), (4, (9, 11, 13, 15)),
                  (5, (11,))):
        for q in qs:
            tot += check_counts(l, q)
    print("B. Z/q complement counts S = I = rook formula, l<=5, odd q<=15 (9, 15 composite):",
          tot, "(G, q, side) cases")
    k = 0
    for q in (23, 29):
        for a in range(3):
            for r in range(1, 4):
                for ps in itertools.combinations_with_replacement(range(1, 4), r):
                    if a + sum(ps) <= 6:
                        check_lemma(q, a, list(ps))
                        k += 1
    print("C. block-placement lemma:", k, "cases")
    print("ALL CHECKS PASSED")
