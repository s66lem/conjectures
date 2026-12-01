r"""Finite-model checks for the Hajek-Russo Problem 5.10 (first question) construction.

Countable ordinals are modelled by positions 0..N-1; LIMITS marks the positions that play the
role of limit ordinals (no predecessor). Points of the cube are 0/1 tuples. The checks mirror
the lemmas used in lean/Conjectures/HajekRussoValdiviaExtensionOperator.lean:

  1. Ulam matrix: row disjointness and column exhaustion.
  2. K_k = {a v 1_F : a in L, F subset Lambda_k, |F| <= k}: canonical decoding (first zero,
     finite part), the closed description of P_k, scatteredness, the retractions r_gamma.
  3. T_k: on the generators e_gamma = 1_{(gamma, omega_1]} the formula returns the coordinate
     x(gamma); exact norm max_x ||mu_x||_1 = 2k + 1.
  4. Lower bound: the signed chain test function has sup norm <= 1 on L, T(testFn)(x) equals the
     chain sum, and the chain sum exceeds 2k + 1 - (4k + 1) eps under the Fodor conditions.
  5. Theorem D: q(x)(g) = x(g + 1) maps K into L and q(s(x)) = x for s(x)(g) = x(pred g).

Stdlib only; passes `python -O -W error`.
"""

from fractions import Fraction
from itertools import combinations, product

N = 13
LIMITS = frozenset({4, 8, 12})
LAMBDA = {1: (4,), 2: (8, 12)}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def seg(o: int) -> tuple:
    return tuple(1 if g < o else 0 for g in range(N))


def is_antitone(x: tuple) -> bool:
    return all(x[g] >= x[d] for g in range(N) for d in range(g, N))


def join(a: tuple, fset) -> tuple:
    return tuple(1 if a[g] or g in fset else 0 for g in range(N))


def first_zero(x: tuple) -> int:
    return next((g for g in range(N) if x[g] == 0), N)


def fpart(x: tuple) -> frozenset:
    o = first_zero(x)
    return frozenset(g for g in range(N) if x[g] and g >= o)


def kk_points(k: int) -> set:
    lam = LAMBDA[k]
    pts = set()
    for o in range(N + 1):
        for r in range(k + 1):
            for fset in combinations(lam, r):
                pts.add(join(seg(o), fset))
    return pts


def check_ulam() -> None:
    for m in (6, 12, 20):
        f = {b: {a: (b - 1 - a) for a in range(b)} for b in range(m)}
        cells = {(a, n): {b for b in range(a + 1, m) if f[b][a] == n}
                 for a in range(m) for n in range(m)}
        for n in range(m):
            for a1 in range(m):
                for a2 in range(a1 + 1, m):
                    require(not cells[(a1, n)] & cells[(a2, n)], "row disjointness")
        for a in range(m):
            col = set().union(*(cells[(a, n)] for n in range(m)))
            require(col == set(range(a + 1, m)), "column exhaustion")


def check_spaces() -> None:
    ell = {seg(o) for o in range(N + 1)}
    require(ell == {x for x in product((0, 1), repeat=N) if is_antitone(x)}, "L = antitone")
    for k in LAMBDA:
        lam = LAMBDA[k]
        pts = kk_points(k)
        require(ell <= pts, "L subset K_k")
        for x in pts:
            o, fp = first_zero(x), fpart(x)
            require(join(seg(o), fp) == x, "x = seg(fz x) v 1_F(x)")
            require(fp <= set(lam) and len(fp) <= k, "F(x) subset Lambda_k, |F(x)| <= k")
            require(all(b > o for b in fp), "canonical form: F(x) above fz(x)")
        # closed description of P_k
        p_closed = set()
        for z in product((0, 1), repeat=N):
            supp = [g for g in range(N) if z[g]]
            if all(g in lam for g in supp) and len(supp) <= k:
                p_closed.add(z)
        p_def = {join(seg(0), fs) for r in range(k + 1) for fs in combinations(lam, r)}
        require(p_closed == p_def, "P_k closed description")
        require(pts == {tuple(a[g] | z[g] for g in range(N)) for a in ell for z in p_def},
                "K_k = image of L x P_k")
        # retractions r_gamma(x) = x * 1_[0,gamma)
        for gm in range(N + 1):
            for x in pts:
                r = tuple(x[g] if g < gm else 0 for g in range(N))
                require(r in pts, "r_gamma maps K_k to K_k")
                for dl in range(N + 1):
                    rr = tuple(r[g] if g < dl else 0 for g in range(N))
                    require(rr == tuple(x[g] if g < min(gm, dl) else 0 for g in range(N)),
                            "r_gamma r_delta = r_min")
        # scatteredness: the algorithm of the proof isolates a point of every sampled subset
        pts_list = sorted(pts)
        for size in (1, 2, 3):
            for subset in combinations(pts_list, size):
                isolate(set(subset))
        isolate(set(pts_list))


def isolate(A: set) -> None:
    o = min(first_zero(x) for x in A)
    if o == N:
        require(len(A) == 1, "only the all-ones point has fz = N")
        return
    W = [x for x in A if x[o] == 0]
    require(all(first_zero(x) == o for x in W), "x(o) = 0 iff fz x = o on A")
    if all(not fpart(x) for x in W):
        require(len(W) == 1, "W is a singleton")
        return
    best = max(W, key=lambda x: len(fpart(x)))
    U = [x for x in A if x[o] == 0 and all(x[g] for g in fpart(best))]
    require(U == [best], "isolating neighbourhood")


def mu(x: tuple, k: int) -> dict:
    """Coefficients of T_k f(x) = f(o) + sum_{b in F}(f(b+1) - f(b)) as a signed measure."""
    o, fp = first_zero(x), fpart(x)
    m = {o: Fraction(1)}
    for b in fp:
        m[b + 1] = m.get(b + 1, 0) + 1
        m[b] = m.get(b, 0) - 1
    return m


def apply(m: dict, f) -> Fraction:
    return sum(c * f(p) for p, c in m.items())


def check_operator() -> None:
    for k in LAMBDA:
        pts = kk_points(k)
        best = 0
        for x in pts:
            m = mu(x, k)
            for gm in range(N):
                e = lambda p, gm=gm: 1 if gm < p else 0
                require(apply(m, e) == x[gm], "T_k e_gamma = coordinate gamma")
            require(apply(m, lambda p: 1) == 1, "T_k 1 = 1")
            if x in {seg(o) for o in range(N + 1)}:
                require(m == {first_zero(x): 1}, "extension property")
            best = max(best, sum(abs(c) for c in m.values()))
        require(best == 2 * k + 1, f"||T_{k}|| = {2 * k + 1}")


def chain_terms(E, a: int, lst: list) -> list:
    """Pairs (E(a)-E(b), E(b)-E(b+1)) for consecutive intervals (a, b], {b+1}."""
    out = []
    for b in lst:
        out.append((E[a] - E[b], E[b] - E[b + 1]))
        a = b + 1
    return out


def check_lower_bound() -> None:
    # sup norm of the signed chain test function on L (all sign patterns on four explicit chains)
    for lst in ([2], [1, 5], [1, 4, 8], [0, 3, 6, 9]):
        a = max(0, lst[0] - 1)
        for signs in product((-1, 1), repeat=2 * len(lst)):
            for o in range(N + 2):
                e = [1 if g < o else 0 for g in range(N + 1)]
                val, cur = 0, a
                for i, b in enumerate(lst):
                    val += signs[2 * i] * (e[cur] - e[b]) + signs[2 * i + 1] * (e[b] - e[b + 1])
                    cur = b + 1
                require(abs(val) <= e[a] <= 1, "chain test function norm <= 1")
    # Linearity identity: T_k(testFn)(x) equals the signed chain sum for every x in K_k
    for k in LAMBDA:
        lst = list(LAMBDA[k])
        a = 1
        for x in kk_points(k):
            m = mu(x, k)
            E = {g: apply(m, lambda p, g=g: 1 if g < p else 0) for g in range(N + 1)}
            for signs in product((-1, 1), repeat=2 * len(lst)):
                def test_fn(p, lst=lst, a=a, signs=signs):
                    val, cur = 0, a
                    for i, b in enumerate(lst):
                        ecur = 1 if cur < p else 0
                        eb = 1 if b < p else 0
                        eb1 = 1 if (b + 1) < p else 0
                        val += signs[2 * i] * (ecur - eb) + signs[2 * i + 1] * (eb - eb1)
                        cur = b + 1
                    return val
                lhs = apply(m, test_fn)
                rhs = sum(
                    signs[2 * i] * t1 + signs[2 * i + 1] * t2
                    for i, (t1, t2) in enumerate(chain_terms(E, a, lst))
                )
                require(lhs == rhs, "T_k(testFn)(x) = signed chain sum")
    # chain sum lower bound under the Good conditions, exact arithmetic:
    # eta = 0, alpha_* = 1, list beta_i = 3i + 2; values at the bounds of the open conditions
    for k in range(1, 7):
        lst = [3 * i + 2 for i in range(k)]
        for eps in (Fraction(1, 20), Fraction(1, 100), Fraction(1, 1000)):
            d = eps * Fraction(99, 100)
            for signs in product((-1, 1), repeat=k + 1):
                E = {1: signs[0] * d}
                E[0] = E[1] + 1 - d
                for i, b in enumerate(lst):
                    E[b + 1] = signs[i + 1] * d
                    E[b] = E[b + 1] + 1 - d
                total = abs(E[0] - E[1])
                for t1, t2 in chain_terms(E, 1, lst):
                    total += abs(t1) + abs(t2)
                require(total > 2 * k + 1 - (4 * k + 1) * eps, "lower bound 2k+1-(4k+1)eps")


def check_theorem_d() -> None:
    # successor positions g + 1 with g + 1 not a modelled limit play the role of gamma + 1
    succ_ok = [g for g in range(N - 1) if g + 1 not in LIMITS]

    def pred(g: int) -> int:
        return g if g == 0 or g in LIMITS else g - 1

    for k in LAMBDA:
        for x in kk_points(k):
            for g in succ_ok:
                if x[g + 1]:
                    require(all(x[d] for d in range(g + 2)), "x(g+1) = 1 forces [0, g+1] in x")
    for o in range(N + 1):
        x = seg(o)
        s = tuple(x[pred(g)] for g in range(N))
        require(is_antitone(s), "s maps L into L")
        require(all(s[g + 1] == x[g] for g in succ_ok), "q o s = id")


def main() -> None:
    check_ulam()
    check_spaces()
    check_operator()
    check_lower_bound()
    check_theorem_d()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
