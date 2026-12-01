r"""Standalone stdlib-only exact verifier for the Second Duality Theorem of
Macdonald superpolynomials (ARXP-30070, arXiv:1903.07777v1, Section 4.6.2).

Verifies:
1. Exact symbolic bivariate rational-function identities over Q(q, t) for the
   Second Duality Theorem with canonical fermionic sign (-1)^{C(m, 2)}, its
   dual inverse, and the explicit refutation of the signless literal conjecture
   at Lambda = (1, 0;) (and all m == 2, 3 mod 4).
2. Exhaustive exact Fraction verification across 102 superpartitions spanning
   fermionic degrees m = 0, 1, 2, 3, 4 of every lemma in the proof chain:
   - Lemma 1: rho_{q,t}(g_La(q,t)) = q^{-|La^a|} e_La
   - Lemma 2: rho_{t,q} o rho_{q,t} = id and rho_{q,t}(e_La) = t^{|La^a|} g_La(t,q)
   - Lemma 3: Adjointness <omega_{q,t} f, g>_{t,q} = <f, omega_{t,q} g>_{q,t}
              and scaled isometry <omega_{q,t} f, omega_{q,t} g>_{t^-1,q^-1} = (q/t)^n <f, g>_{q,t}
   - Lemma 4: Adjoint factorization rho_{q,t} = omega_{q,t} o T_{q^-1}^{perp_{q,t}}
   - Lemma 5: Elementary-monomial triangularity e_{La'} = (-1)^{C(m,2)} m_La + sum_{Om < La} a m_Om
   - Lemma 6: First Duality omega_{q,t}(P_La(q,t)) = (-1)^{C(m,2)} (q/t)^n Q_{La'}(t^-1, q^-1)
   - Lemma 7: Parameter Inversion T_q(P_La(q,t)) = q^{|La^a|} P_La(q^-1, t^-1)
   - Theorem 1: Second Duality rho_{q,t}(P_La(q,t)) = (-1)^{C(m,2)} t^{|La'^a|} Q_{La'}(t, q)
                and dual form rho_{q,t}(Q_La(q,t)) = (-1)^{C(m,2)} q^{-|La^a|} P_{La'}(t, q)
   - Corollary 2: Norm-inversion ratio b_La(q^-1,t^-1)/b_La(q,t) = q^{|La|+|La^a|} t^{|La'^a|-|La|}
                  and independent check against the hook-length norm formula.
3. Differential check in explicit Grassmann coordinates (x_1 to x_N, theta_1 to theta_N)
   confirming the change-of-basis matrix P2M, monomial/elementary identities,
   and fermionic-sector scaling T_q.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, gcd


def require(cond, msg):
    r"""Assertion replacement safe under python -O."""
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Superpartition combinatorics
# ---------------------------------------------------------------------------

def gen_partitions(n, max_part=None):
    r"""Generate all partitions of n in non-increasing order."""
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in gen_partitions(n - first, first):
            yield (first,) + rest


def gen_strict_partitions(n, m, max_part=None):
    r"""Generate all strictly decreasing m-tuples of integers >= 0 summing to n."""
    if m == 0:
        if n == 0:
            yield ()
        return
    if n < m * (m - 1) // 2:
        return
    if max_part is None:
        max_part = n
    for first in range(min(n, max_part), m - 2, -1):
        if first < m - 1:
            break
        for rest in gen_strict_partitions(n - first, m - 1, first - 1):
            yield (first,) + rest


def gen_superpartitions(n, m):
    r"""Return all superpartitions of degree (n | m) as pairs (Lambda^a, Lambda^s)."""
    res = []
    for na in range(m * (m - 1) // 2, n + 1):
        for a in gen_strict_partitions(na, m):
            for s in gen_partitions(n - na):
                res.append((a, s))
    return res


def star_and_circledast(la):
    r"""Return the underlying partitions (Lambda^*, Lambda^circledast)."""
    a, s = la
    star = tuple(x for x in sorted(list(a) + list(s), reverse=True) if x > 0)
    circ = tuple(x for x in sorted([x + 1 for x in a] + list(s), reverse=True) if x > 0)
    return star, circ


def conj_part(lam):
    r"""Conjugate (transpose) of an ordinary partition."""
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x >= j) for j in range(1, lam[0] + 1))


def conj_superpart(la):
    r"""Conjugate superpartition Lambda' = ((Lambda^*)', (Lambda^circledast)')."""
    star, circ = star_and_circledast(la)
    starp = conj_part(star)
    circp = conj_part(circ)
    length = max(len(starp), len(circp))
    a_list = []
    s_list = []
    for i in range(length):
        sv = starp[i] if i < len(starp) else 0
        cv = circp[i] if i < len(circp) else 0
        if cv > sv:
            a_list.append(sv)
        elif sv > 0:
            s_list.append(sv)
    return (tuple(a_list), tuple(s_list))


def dom_part(lam, mu):
    r"""Return True iff ordinary partition lam >= mu in dominance order."""
    s1 = 0
    s2 = 0
    length = max(len(lam), len(mu))
    for i in range(length):
        s1 += lam[i] if i < len(lam) else 0
        s2 += mu[i] if i < len(mu) else 0
        if s1 < s2:
            return False
    return s1 == s2


def dom_super(la, om):
    r"""Return True iff superpartition la >= om in dominance order."""
    s1, c1 = star_and_circledast(la)
    s2, c2 = star_and_circledast(om)
    return dom_part(s1, s2) and dom_part(c1, c2)


def z_part(s):
    r"""Standard partition centralizer weight z_lambda."""
    counts = {}
    for x in s:
        counts[x] = counts.get(x, 0) + 1
    res = 1
    for k, c in counts.items():
        res *= (k ** c) * factorial(c)
    return res


def ferm_sign(m):
    r"""Return (-1)^{m(m-1)/2}."""
    return -1 if (m * (m - 1) // 2) % 2 else 1


def bosonic_boxes_and_hooks(la):
    r"""Return list of (a_star, l_circ, a_circ, l_star) for all bosonic boxes s in B(La)."""
    star, circ = star_and_circledast(la)
    starp = conj_part(star)
    circp = conj_part(circ)
    # A box (i, j) (1-indexed) in star is fermionic iff row i is fermionic AND col j is fermionic.
    out = []
    for i in range(len(star)):
        row_ferm = (circ[i] > star[i])
        for j in range(star[i]):
            col_ferm = (circp[j] > starp[j])
            if not (row_ferm and col_ferm):
                a_star = star[i] - (j + 1)
                a_circ = circ[i] - (j + 1)
                l_star = starp[j] - (i + 1)
                l_circ = circp[j] - (i + 1)
                out.append((a_star, l_circ, a_circ, l_star))
    return out


# ---------------------------------------------------------------------------
# Exact field arithmetic over Q(q, t) via bivariate polynomials over Z
# ---------------------------------------------------------------------------

def poly_trim(d):
    r"""Remove zero coefficients from a dict {(dq, dt): int}."""
    return {k: v for k, v in d.items() if v != 0}


def poly_add(a, b):
    r"""Add two bivariate integer polynomials."""
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_sub(a, b):
    r"""Subtract two bivariate integer polynomials."""
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_mul(a, b):
    r"""Multiply two bivariate integer polynomials."""
    if not a or not b:
        return {}
    out = {}
    for (aq, at), av in a.items():
        for (bq, bt), bv in b.items():
            k = (aq + bq, at + bt)
            nv = out.get(k, 0) + av * bv
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def poly_div_binom(p, a, b, sign):
    r"""If bivariate polynomial p is exactly divisible by (1 + sign * q^a t^b),
    return the quotient dict; otherwise return None."""
    if not p:
        return {}
    max_q = max(k[0] for k in p)
    max_t = max(k[1] for k in p)
    rem = dict(p)
    quot = {}
    while rem:
        dq, dt = min(rem.keys())
        c = rem.pop((dq, dt))
        if c == 0:
            continue
        nq = dq + a
        nt = dt + b
        if nq > max_q or nt > max_t:
            return None
        quot[(dq, dt)] = c
        nv = rem.get((nq, nt), 0) - sign * c
        if nv == 0:
            rem.pop((nq, nt), None)
        else:
            rem[(nq, nt)] = nv
    return quot


SMALL_BINOMS = (
    [(a, b, -1) for a in range(5) for b in range(5) if a + b > 0]
    + [(a, b, 1) for a in range(3) for b in range(3) if a + b > 0]
)


def poly_shift_min_monomial(a, b):
    r"""Factor out common monomial q^i t^j, small binomials, and integer content."""
    if not a:
        return {}, {(0, 0): 1}
    min_q = min(min(k[0] for k in a), min(k[0] for k in b))
    min_t = min(min(k[1] for k in a), min(k[1] for k in b))
    if min_q > 0 or min_t > 0:
        a = {(k[0] - min_q, k[1] - min_t): v for k, v in a.items()}
        b = {(k[0] - min_q, k[1] - min_t): v for k, v in b.items()}
    for da, db, sgn in SMALL_BINOMS:
        while True:
            qb = poly_div_binom(b, da, db, sgn)
            if qb is None:
                break
            qa = poly_div_binom(a, da, db, sgn)
            if qa is None:
                break
            a, b = qa, qb
    g = 0
    for v in a.values():
        g = gcd(g, abs(v))
    for v in b.values():
        g = gcd(g, abs(v))
    top_b = max(b.keys())
    if b[top_b] < 0:
        g = -g
    if g != 1:
        a = {k: v // g for k, v in a.items()}
        b = {k: v // g for k, v in b.items()}
    return a, b


def poly_eval_frac(a, qv, tv):
    r"""Evaluate bivariate integer polynomial at Fraction (qv, tv)."""
    res = Fraction(0)
    for (dq, dt), v in a.items():
        res += Fraction(v) * (qv ** dq) * (tv ** dt)
    return res


class RatQT:
    r"""Exact element of Q(q, t) represented as num / den (bivariate Z-polynomials).

    Equality is exact via cross-multiplication num1 * den2 == num2 * den1.
    """

    __slots__ = ("num", "den")

    def __init__(self, num, den=None):
        if isinstance(num, RatQT) and den is None:
            self.num = num.num
            self.den = num.den
            return
        if isinstance(num, int):
            num = {(0, 0): num} if num != 0 else {}
        elif isinstance(num, Fraction):
            if num == 0:
                num = {}
                den = {(0, 0): 1}
            else:
                den = {(0, 0): num.denominator} if den is None else poly_mul(den, {(0, 0): num.denominator})
                num = {(0, 0): num.numerator}
        if den is None:
            den = {(0, 0): 1}
        elif isinstance(den, int):
            den = {(0, 0): den}
        require(bool(den), "Zero denominator in RatQT")
        self.num, self.den = poly_shift_min_monomial(poly_trim(num), poly_trim(den))

    def is_zero(self):
        return not self.num

    def __bool__(self):
        return bool(self.num)

    def __eq__(self, other):
        if not isinstance(other, RatQT):
            other = RatQT(other)
        if not self.num and not other.num:
            return True
        return poly_mul(self.num, other.den) == poly_mul(other.num, self.den)

    def __neg__(self):
        return RatQT({k: -v for k, v in self.num.items()}, self.den)

    def __add__(self, other):
        if not isinstance(other, RatQT):
            other = RatQT(other)
        if not self.num:
            return other
        if not other.num:
            return self
        if self.den == other.den:
            return RatQT(poly_add(self.num, other.num), self.den)
        return RatQT(
            poly_add(poly_mul(self.num, other.den), poly_mul(other.num, self.den)),
            poly_mul(self.den, other.den),
        )

    def __radd__(self, other):
        return RatQT(other) + self

    def __sub__(self, other):
        if not isinstance(other, RatQT):
            other = RatQT(other)
        return self + (-other)

    def __rsub__(self, other):
        return RatQT(other) - self

    def __mul__(self, other):
        if not isinstance(other, RatQT):
            other = RatQT(other)
        if not self.num or not other.num:
            return RAT_ZERO
        if self.den == other.num:
            return RatQT(self.num, other.den)
        if other.den == self.num:
            return RatQT(other.num, self.den)
        return RatQT(poly_mul(self.num, other.num), poly_mul(self.den, other.den))

    def __rmul__(self, other):
        return RatQT(other) * self

    def __truediv__(self, other):
        if not isinstance(other, RatQT):
            other = RatQT(other)
        require(bool(other.num), "Division by zero in RatQT")
        if not self.num:
            return RAT_ZERO
        if self.den == other.den:
            return RatQT(self.num, other.num)
        return RatQT(poly_mul(self.num, other.den), poly_mul(self.den, other.num))

    def __rtruediv__(self, other):
        return RatQT(other) / self

    def __pow__(self, e):
        if e == 0:
            return RAT_ONE
        if e < 0:
            return (RAT_ONE / self) ** (-e)
        res = RAT_ONE
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def eval_frac(self, qv, tv):
        return poly_eval_frac(self.num, qv, tv) / poly_eval_frac(self.den, qv, tv)


RAT_ZERO = RatQT(0)
RAT_ONE = RatQT(1)
Q_VAR = RatQT({(1, 0): 1})
T_VAR = RatQT({(0, 1): 1})


# ---------------------------------------------------------------------------
# Generic superpolynomial algebra over any field (Fraction or RatQT)
# ---------------------------------------------------------------------------

def p_to_m_matrix(n, m, zero, one):
    r"""Exact integer transition matrix P2M[i][j] = [m_{sps[j]}] p_{sps[i]}."""
    sps = gen_superpartitions(n, m)
    mat = [[zero for _ in sps] for _ in sps]
    for i, la in enumerate(sps):
        a_l, s_l = la
        for j, om in enumerate(sps):
            a_o, s_o = om
            num_vars = m + len(s_o)
            target = list(a_o) + list(s_o)
            total = 0
            for pi in permutations(range(m)):
                inv = sum(
                    1
                    for u in range(m)
                    for v in range(u + 1, m)
                    if pi[u] > pi[v]
                )
                sgn = -1 if inv % 2 else 1
                rem = target[:]
                ok = True
                for r in range(m):
                    rem[pi[r]] -= a_l[r]
                    if rem[pi[r]] < 0:
                        ok = False
                        break
                if not ok:
                    continue
                memo = {}

                def cnt(u, rem_t):
                    if u == len(s_l):
                        return 1 if all(x == 0 for x in rem_t) else 0
                    key = (u, rem_t)
                    if key in memo:
                        return memo[key]
                    val = 0
                    part = s_l[u]
                    for v in range(num_vars):
                        if rem_t[v] >= part:
                            nr = list(rem_t)
                            nr[v] -= part
                            val += cnt(u + 1, tuple(nr))
                    memo[key] = val
                    return val

                total += sgn * cnt(0, tuple(rem))
            mat[i][j] = one * total
    return sps, mat


def mat_inv(a_mat, zero, one):
    r"""Gauss-Jordan exact matrix inversion over any field."""
    size = len(a_mat)
    aug = [
        row[:] + [one if i == j else zero for j in range(size)]
        for i, row in enumerate(a_mat)
    ]
    for col in range(size):
        piv = None
        for r in range(col, size):
            if aug[r][col] != zero:
                piv = r
                break
        require(piv is not None, "Singular matrix in mat_inv")
        aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        aug[col] = [x / div for x in aug[col]]
        for r in range(size):
            if r != col and aug[r][col] != zero:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * size)]
    return [row[size:] for row in aug]


def z_super(la, q, t, one):
    r"""Exact scalar product weight z_Lambda(q, t)."""
    a, s = la
    res = (q ** sum(a)) * (one * z_part(s))
    for x in s:
        res = res * ((one - q ** x) / (one - t ** x))
    return res


def multiply_p(la1, la2):
    r"""Multiply power-sum basis elements p_{la1} * p_{la2} with Grassmann sign."""
    a1, s1 = la1
    a2, s2 = la2
    if set(a1) & set(a2):
        return None, 0
    comb_a = list(a1) + list(a2)
    inv = sum(
        1
        for i in range(len(comb_a))
        for j in range(i + 1, len(comb_a))
        if comb_a[i] < comb_a[j]
    )
    sgn = -1 if inv % 2 else 1
    comb_a.sort(reverse=True)
    comb_s = tuple(sorted(list(s1) + list(s2), reverse=True))
    return (tuple(comb_a), comb_s), sgn


def mul_p_dicts(d1, d2, zero):
    r"""Multiply two superpolynomials represented as dicts in the p-basis."""
    res = {}
    for k1, c1 in d1.items():
        if c1 == zero:
            continue
        for k2, c2 in d2.items():
            if c2 == zero:
                continue
            sp, sgn = multiply_p(k1, k2)
            if sp is not None:
                term = c1 * c2 if sgn == 1 else -(c1 * c2)
                nv = res[sp] + term if sp in res else term
                if nv == zero:
                    res.pop(sp, None)
                else:
                    res[sp] = nv
    return res


def e_bos_in_p(r, one):
    r"""Elementary bosonic e_r in power-sum basis."""
    res = {}
    for lam in gen_partitions(r):
        sgn = -1 if (r - len(lam)) % 2 else 1
        res[((), lam)] = (one * sgn) / (one * z_part(lam))
    return res


def e_ferm_in_p(r, one):
    r"""Elementary fermionic tilde_e_r in power-sum basis."""
    res = {}
    for a in range(r + 1):
        eb = e_bos_in_p(r - a, one)
        sgn_a = -1 if a % 2 else 1
        for ((), lam), c in eb.items():
            res[((a,), lam)] = c * sgn_a
    return res


def e_la_in_p(la, zero, one):
    r"""Multiplicative elementary basis element e_Lambda in power-sum basis."""
    a, s = la
    cur = {((), ()): one}
    for x in a:
        cur = mul_p_dicts(cur, e_ferm_in_p(x, one), zero)
    for x in s:
        cur = mul_p_dicts(cur, e_bos_in_p(x, one), zero)
    return cur


def g_bos_in_p(r, q, t, one):
    r"""(q,t)-homogeneous bosonic g_r(q,t) in power-sum basis."""
    res = {}
    for lam in gen_partitions(r):
        res[((), lam)] = one / z_super(((), lam), q, t, one)
    return res


def g_ferm_in_p(r, q, t, one):
    r"""(q,t)-homogeneous fermionic tilde_g_r(q,t) in power-sum basis."""
    res = {}
    for la in gen_superpartitions(r, 1):
        res[la] = one / z_super(la, q, t, one)
    return res


def g_la_in_p(la, q, t, zero, one):
    r"""Multiplicative (q,t)-homogeneous basis element g_Lambda(q,t) in p-basis."""
    a, s = la
    cur = {((), ()): one}
    for x in a:
        cur = mul_p_dicts(cur, g_ferm_in_p(x, q, t, one), zero)
    for x in s:
        cur = mul_p_dicts(cur, g_bos_in_p(x, q, t, one), zero)
    return cur


def rho_on_tilde_p(r, q, one):
    r"""Image of tilde_p_r under the second duality automorphism rho_{q,t}."""
    res = {}
    for la in gen_superpartitions(r, 1):
        _, s = la
        omega_la = -1 if (r - len(s)) % 2 else 1
        coeff = (one * omega_la) / (one * z_part(s))
        for x in s:
            coeff = coeff * (one - q ** x)
        res[la] = coeff
    return res


def apply_rho_dict(d, q, t, zero, one):
    r"""Apply algebra automorphism rho_{q,t} to a p-basis dictionary."""
    out = {}
    for (a, s), c in d.items():
        if c == zero:
            continue
        bos_coeff = c
        for x in s:
            sgn = -1 if (x - 1) % 2 else 1
            bos_coeff = bos_coeff * (one * sgn) * ((one - q ** x) / (one - t ** x))
        cur = {((), ()): one}
        for r in a:
            cur = mul_p_dicts(cur, rho_on_tilde_p(r, q, one), zero)
        cur = mul_p_dicts(cur, {((), s): bos_coeff}, zero)
        for k, v in cur.items():
            nv = out[k] + v if k in out else v
            if nv == zero:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def apply_omega_vec(vec, sps, q, t, one):
    r"""Apply first duality automorphism omega_{q,t} to a vector in p-basis."""
    out = []
    for idx, (a, s) in enumerate(sps):
        n = sum(a) + sum(s)
        w_la = -1 if (n - len(s)) % 2 else 1
        fac = (one * w_la) * (q ** sum(a))
        for x in s:
            fac = fac * ((one - q ** x) / (one - t ** x))
        out.append(vec[idx] * fac)
    return out


def compute_macdonald_basis(n, m, q, t, zero, one, cached_basis=None):
    r"""Construct Macdonald superpolynomials P_La(q,t) and Q_La(q,t) by
    dominance-ordered Gram-Schmidt and verify full pairwise orthogonality."""
    if cached_basis is None:
        sps, p2m = p_to_m_matrix(n, m, zero, one)
        m2p = mat_inv(p2m, zero, one)
    else:
        sps, p2m, m2p = cached_basis
    k = len(sps)
    sgn_m = ferm_sign(m)
    zvals = [(one * sgn_m) * z_super(sp, q, t, one) for sp in sps]

    def ip(v1, v2):
        acc = zero
        for i in range(k):
            if v1[i] != zero and v2[i] != zero:
                acc = acc + v1[i] * v2[i] * zvals[i]
        return acc

    order = []
    remaining = list(range(k))
    while remaining:
        for idx in remaining:
            if not any(dom_super(sps[idx], sps[o]) for o in remaining if o != idx):
                order.append(idx)
                remaining.remove(idx)
                break

    p_in_p = [None] * k
    p_in_m = [None] * k
    for idx in order:
        vec_p = m2p[idx][:]
        vec_m = [one if j == idx else zero for j in range(k)]
        for prev in order:
            if prev == idx:
                break
            if dom_super(sps[idx], sps[prev]):
                num = ip(vec_p, p_in_p[prev])
                if num != zero:
                    den = ip(p_in_p[prev], p_in_p[prev])
                    c = num / den
                    vec_p = [vec_p[j] - c * p_in_p[prev][j] for j in range(k)]
                    vec_m = [vec_m[j] - c * p_in_m[prev][j] for j in range(k)]
        p_in_p[idx] = vec_p
        p_in_m[idx] = vec_m

    # Verify full orthogonality across all pairs (including incomparable pairs!)
    for i in range(k):
        for j in range(i + 1, k):
            require(
                ip(p_in_p[i], p_in_p[j]) == zero,
                f"Macdonald orthogonality failed at {(n, m)}: {sps[i]}, {sps[j]}",
            )

    norms = [ip(p_in_p[i], p_in_p[i]) for i in range(k)]
    b_vals = [(one * sgn_m) / norms[i] for i in range(k)]
    q_in_p = [[b_vals[i] * x for x in p_in_p[i]] for i in range(k)]
    return sps, p2m, m2p, p_in_p, q_in_p, p_in_m, norms, b_vals, zvals


# ---------------------------------------------------------------------------
# Verification Suite 1: Exact Symbolic Bivariate Q(q, t) Checks
# ---------------------------------------------------------------------------

def verify_symbolic_bivariate():
    r"""Verify exact symbolic identities in Q(q, t) (no numerical specialization)."""
    print("[1/4] Exact symbolic Q(q, t) verification:")

    # Explicit symbolic refutation of signless literal conjecture at Lambda = (1, 0;)
    sps, p2m, m2p, p_qt, q_qt, _, _, _, _ = compute_macdonald_basis(
        1, 2, Q_VAR, T_VAR, RAT_ZERO, RAT_ONE
    )
    _, _, _, _, q_tq, _, _, _, _ = compute_macdonald_basis(
        1, 2, T_VAR, Q_VAR, RAT_ZERO, RAT_ONE, (sps, p2m, m2p)
    )
    la_10 = ((1, 0), ())
    require(sps == [la_10], "Expected unique superpartition (1, 0;) at (1|2)")
    lhs = apply_rho_dict({la_10: p_qt[0][0]}, Q_VAR, T_VAR, RAT_ZERO, RAT_ONE)
    rhs_signless = {la_10: T_VAR * q_tq[0][0]}
    rhs_signed = {la_10: -(T_VAR * q_tq[0][0])}
    require(
        lhs[la_10] == -RAT_ONE and rhs_signless[la_10] == RAT_ONE,
        "Explicit counterexample at (1,0;) failed",
    )
    require(
        lhs != rhs_signless,
        "Signless conjecture must fail at Lambda = (1, 0;)",
    )
    require(
        lhs == rhs_signed,
        "Signed Second Duality failed at Lambda = (1, 0;)",
    )

    # Full symbolic verification over Q(q, t) on small sectors
    sym_sectors = [(0, 1), (1, 1), (2, 1), (1, 2), (2, 2), (3, 2), (3, 3)]
    total_sym = 0
    for n, m in sym_sectors:
        sps, p2m = p_to_m_matrix(n, m, RAT_ZERO, RAT_ONE)
        m2p = mat_inv(p2m, RAT_ZERO, RAT_ONE)
        cached = (sps, p2m, m2p)
        sp_idx = {sp: i for i, sp in enumerate(sps)}
        sgn_m = ferm_sign(m)

        _, _, _, p_qt, q_qt, _, _, b_qt, _ = compute_macdonald_basis(
            n, m, Q_VAR, T_VAR, RAT_ZERO, RAT_ONE, cached
        )
        _, _, _, p_tq, q_tq, _, _, _, _ = compute_macdonald_basis(
            n, m, T_VAR, Q_VAR, RAT_ZERO, RAT_ONE, cached
        )
        _, _, _, _, _, _, _, b_qi_ti, _ = compute_macdonald_basis(
            n, m, RAT_ONE / Q_VAR, RAT_ONE / T_VAR, RAT_ZERO, RAT_ONE, cached
        )

        for i, la in enumerate(sps):
            lap = conj_superpart(la)
            ip_idx = sp_idx[lap]
            d_p = {sps[j]: p_qt[i][j] for j in range(len(sps)) if p_qt[i][j] != RAT_ZERO}
            lhs_p = apply_rho_dict(d_p, Q_VAR, T_VAR, RAT_ZERO, RAT_ONE)
            rhs_p = {
                sps[j]: (RAT_ONE * sgn_m) * (T_VAR ** sum(lap[0])) * q_tq[ip_idx][j]
                for j in range(len(sps))
                if q_tq[ip_idx][j] != RAT_ZERO
            }
            require(
                lhs_p == rhs_p,
                f"Symbolic Second Duality on P failed at (n={n}, m={m}) La={la}",
            )

            # Dual form: rho_{q,t}(Q_La(q,t)) = (-1)^{C(m,2)} q^{-|La^a|} P_{La'}(t,q)
            d_q = {sps[j]: q_qt[i][j] for j in range(len(sps)) if q_qt[i][j] != RAT_ZERO}
            lhs_q = apply_rho_dict(d_q, Q_VAR, T_VAR, RAT_ZERO, RAT_ONE)
            rhs_q = {
                sps[j]: (RAT_ONE * sgn_m) * (Q_VAR ** (-sum(la[0]))) * p_tq[ip_idx][j]
                for j in range(len(sps))
                if p_tq[ip_idx][j] != RAT_ZERO
            }
            require(
                lhs_q == rhs_q,
                f"Symbolic Second Duality on Q failed at (n={n}, m={m}) La={la}",
            )

            # Symbolic Norm Inversion Ratio Corollary 2
            lhs_ratio = b_qi_ti[i] / b_qt[i]
            rhs_ratio = (Q_VAR ** (n + sum(la[0]))) * (T_VAR ** (sum(lap[0]) - n))
            require(
                lhs_ratio == rhs_ratio,
                f"Symbolic Norm Inversion Ratio failed at La={la}",
            )
            total_sym += 1

    print(f"    PASSED: {total_sym} superpartitions verified symbolically over Q(q, t).")


# ---------------------------------------------------------------------------
# Verification Suite 2: Exhaustive Exact Fraction Audit of Full Proof Chain
# ---------------------------------------------------------------------------

def verify_full_proof_chain_exact():
    r"""Verify every lemma, main theorem, and corollary across m = 0, 1, 2, 3, 4."""
    print("[2/4] Exhaustive exact Fraction verification of full proof chain (m = 0 to 4):")

    qt_pairs = [
        (Fraction(3, 5), Fraction(7, 11)),
        (Fraction(2, 7), Fraction(5, 13)),
    ]
    sector_bounds = [
        (0, 4),
        (1, 5),
        (2, 5),
        (3, 5),
        (4, 7),
    ]

    f0 = Fraction(0)
    f1 = Fraction(1)
    total_sps_checked = 0

    for m, max_n in sector_bounds:
        for n in range(m * (m - 1) // 2, max_n + 1):
            sps, p2m = p_to_m_matrix(n, m, f0, f1)
            m2p = mat_inv(p2m, f0, f1)
            cached = (sps, p2m, m2p)
            k = len(sps)
            sp_idx = {sp: i for i, sp in enumerate(sps)}
            sgn_m = ferm_sign(m)

            # Lemma 5: Elementary-monomial triangularity (parameter-independent)
            for la in sps:
                lap = conj_superpart(la)
                ep = e_la_in_p(lap, f0, f1)
                m_coeffs = [f0] * k
                for sp_p, cp in ep.items():
                    idx_p = sp_idx[sp_p]
                    for j in range(k):
                        m_coeffs[j] += cp * p2m[idx_p][j]
                require(
                    m_coeffs[sp_idx[la]] == Fraction(sgn_m),
                    f"Lemma 5 leading coeff failed at {la}",
                )
                for j, om in enumerate(sps):
                    if m_coeffs[j] != f0 and om != la:
                        require(
                            dom_super(la, om),
                            f"Lemma 5 triangularity failed: {om} not < {la}",
                        )

            for q, t in qt_pairs:
                _, _, _, p_qt, q_qt, p_qt_m, norms_qt, b_qt, z_qt = compute_macdonald_basis(
                    n, m, q, t, f0, f1, cached
                )
                _, _, _, p_tq, q_tq, _, _, _, z_tq = compute_macdonald_basis(
                    n, m, t, q, f0, f1, cached
                )
                _, _, _, p_qiti, _, p_qiti_m, _, b_qiti, _ = compute_macdonald_basis(
                    n, m, f1 / q, f1 / t, f0, f1, cached
                )
                _, _, _, _, q_tiqi, _, _, _, z_tiqi = compute_macdonald_basis(
                    n, m, f1 / t, f1 / q, f0, f1, cached
                )

                # Build matrix of T_{q^-1}^{perp_{q,t}} in p-basis via g_La(q,t)
                # Wait: T_{q^-1} acts on m_Om as q^{-|Om^a|} m_Om, so in p-basis:
                # T_{q^-1}(p_i) = sum_j P2M[i][j] q^{-|sps[j]^a|} sum_r M2P[j][r] p_r
                t_qinv_p = [[f0] * k for _ in range(k)]
                for i in range(k):
                    for j in range(k):
                        if p2m[i][j] == f0:
                            continue
                        w = p2m[i][j] * (q ** (-sum(sps[j][0])))
                        for r in range(k):
                            t_qinv_p[i][r] += w * m2p[j][r]

                # Adjoint T_{q^-1}^{perp_{q,t}} in p-basis:
                # <T^perp p_i, p_r>_{q,t} = <p_i, T p_r>_{q,t} = t_qinv_p[r][i] * z_qt[i]
                # => (T^perp p_i)_r = t_qinv_p[r][i] * z_qt[i] / z_qt[r]
                t_qinv_adj_p = [
                    [t_qinv_p[r][i] * z_qt[i] / z_qt[r] for r in range(k)]
                    for i in range(k)
                ]

                for i, la in enumerate(sps):
                    lap = conj_superpart(la)
                    ip_idx = sp_idx[lap]

                    # Lemma 1 & Lemma 2: involution and action on g_La, e_La
                    d0 = {la: f1}
                    d_rho = apply_rho_dict(d0, q, t, f0, f1)
                    d_inv = apply_rho_dict(d_rho, t, q, f0, f1)
                    require(d_inv == d0, f"Lemma 2 involution failed at {la}")

                    g_l = g_la_in_p(la, q, t, f0, f1)
                    e_l = e_la_in_p(la, f0, f1)
                    require(
                        apply_rho_dict(g_l, q, t, f0, f1)
                        == {kk: vv * (q ** (-sum(la[0]))) for kk, vv in e_l.items()},
                        f"Lemma 1 failed at {la}",
                    )
                    g_ltq = g_la_in_p(la, t, q, f0, f1)
                    require(
                        apply_rho_dict(e_l, q, t, f0, f1)
                        == {kk: vv * (t ** sum(la[0])) for kk, vv in g_ltq.items()},
                        f"Lemma 2 action on e_La failed at {la}",
                    )

                    # Lemma 3: Adjointness and scaled isometry of omega_{q,t} on p-basis
                    v_i = [f1 if r == i else f0 for r in range(k)]
                    w_i = apply_omega_vec(v_i, sps, q, t, f1)
                    w_tq_i = apply_omega_vec(v_i, sps, t, q, f1)
                    lhs_adj = w_i[i] * z_tq[i]
                    rhs_adj = w_tq_i[i] * z_qt[i]
                    require(lhs_adj == rhs_adj, f"Lemma 3 adjointness failed at {la}")
                    lhs_iso = w_i[i] * w_i[i] * z_tiqi[i]
                    rhs_iso = ((q / t) ** n) * z_qt[i]
                    require(lhs_iso == rhs_iso, f"Lemma 3 scaled isometry failed at {la}")

                    # Lemma 4: Adjoint factorization rho_{q,t} == omega_{q,t} o T_{q^-1}^{perp_{q,t}}
                    rhs_fact = apply_omega_vec(t_qinv_adj_p[i], sps, q, t, f1)
                    lhs_fact = [d_rho.get(sps[r], f0) for r in range(k)]
                    require(lhs_fact == rhs_fact, f"Lemma 4 factorization failed at {la}")

                    # Lemma 6: First Duality
                    lhs_d1 = apply_omega_vec(p_qt[i], sps, q, t, f1)
                    rhs_d1 = [Fraction(sgn_m) * ((q / t) ** n) * x for x in q_tiqi[ip_idx]]
                    require(lhs_d1 == rhs_d1, f"Lemma 6 First Duality failed at {la}")

                    # Lemma 7: Parameter Inversion
                    lhs_inv = [p_qt_m[i][j] * (q ** sum(sps[j][0])) for j in range(k)]
                    rhs_inv = [(q ** sum(la[0])) * p_qiti_m[i][j] for j in range(k)]
                    require(lhs_inv == rhs_inv, f"Lemma 7 Parameter Inversion failed at {la}")

                    # Theorem 1: Second Duality (P -> Q and Q -> P)
                    d_p = {sps[j]: p_qt[i][j] for j in range(k) if p_qt[i][j] != f0}
                    lhs_d2 = apply_rho_dict(d_p, q, t, f0, f1)
                    rhs_d2 = {
                        sps[j]: Fraction(sgn_m) * (t ** sum(lap[0])) * q_tq[ip_idx][j]
                        for j in range(k)
                        if q_tq[ip_idx][j] != f0
                    }
                    require(lhs_d2 == rhs_d2, f"Theorem 1 Second Duality (P) failed at {la}")

                    d_q = {sps[j]: q_qt[i][j] for j in range(k) if q_qt[i][j] != f0}
                    lhs_d2q = apply_rho_dict(d_q, q, t, f0, f1)
                    rhs_d2q = {
                        sps[j]: Fraction(sgn_m) * (q ** (-sum(la[0]))) * p_tq[ip_idx][j]
                        for j in range(k)
                        if p_tq[ip_idx][j] != f0
                    }
                    require(lhs_d2q == rhs_d2q, f"Theorem 1 Second Duality (Q) failed at {la}")

                    # Corollary 2: Norm Inversion Ratio & Hook-Length Cross-Check
                    require(
                        b_qiti[i] / b_qt[i] == (q ** (n + sum(la[0]))) * (t ** (sum(lap[0]) - n)),
                        f"Corollary 2 Norm Inversion Ratio failed at {la}",
                    )
                    hook_norm = (q ** sum(la[0]))
                    for a_st, l_ci, a_ci, l_st in bosonic_boxes_and_hooks(la):
                        hook_norm *= (f1 - (q ** (a_st + 1)) * (t ** l_ci)) / (
                            f1 - (q ** a_ci) * (t ** (l_st + 1))
                        )
                    require(
                        Fraction(sgn_m) * norms_qt[i] == hook_norm,
                        f"Hook-length norm cross-check failed at {la}",
                    )

            total_sps_checked += k

    print(
        f"    PASSED: All {total_sps_checked} superpartitions across m = 0,1,2,3,4 "
        f"verified for all 7 lemmas + Theorem 1 + Corollary 2 (at {len(qt_pairs)} (q,t) pairs)."
    )


# ---------------------------------------------------------------------------
# Verification Suite 3: Independent Finite-N Grassmann Coordinate Check
# ---------------------------------------------------------------------------

def grassmann_mul(g1, g2):
    r"""Multiply two Grassmann superpolynomials in N variables.

    Represented as dict {(theta_tuple_sorted, x_exps_tuple): Fraction}.
    """
    out = {}
    for (th1, x1), c1 in g1.items():
        if c1 == 0:
            continue
        for (th2, x2), c2 in g2.items():
            if c2 == 0:
                continue
            if set(th1) & set(th2):
                continue
            comb = list(th1) + list(th2)
            inv = sum(
                1
                for i in range(len(comb))
                for j in range(i + 1, len(comb))
                if comb[i] > comb[j]
            )
            sgn = -1 if inv % 2 else 1
            comb.sort()
            nx = tuple(a + b for a, b in zip(x1, x2))
            key = (tuple(comb), nx)
            nv = out.get(key, Fraction(0)) + c1 * c2 * sgn
            if nv == 0:
                out.pop(key, None)
            else:
                out[key] = nv
    return out


def verify_finite_n_grassmann():
    r"""Independently build p_La, m_La, e_La, and T_q in explicit (x_1 to x_N, theta_1 to theta_N)
    coordinates and cross-check against abstract power-sum calculations."""
    print("[3/4] Independent finite-N Grassmann coordinate differential check:")
    num_vars = 4
    f0 = Fraction(0)
    f1 = Fraction(1)
    q = Fraction(3, 5)
    t = Fraction(7, 11)

    def p_bos_coord(r):
        out = {}
        for i in range(num_vars):
            exps = [0] * num_vars
            exps[i] = r
            out[((), tuple(exps))] = f1
        return out

    def p_ferm_coord(r):
        out = {}
        for i in range(num_vars):
            exps = [0] * num_vars
            exps[i] = r
            out[((i,), tuple(exps))] = f1
        return out

    def p_la_coord(la):
        a, s = la
        cur = {((), (0,) * num_vars): f1}
        for r in a:
            cur = grassmann_mul(cur, p_ferm_coord(r))
        for r in s:
            cur = grassmann_mul(cur, p_bos_coord(r))
        return cur

    def e_bos_coord(r):
        out = {}
        for idxs in combinations(range(num_vars), r):
            exps = [0] * num_vars
            for i in idxs:
                exps[i] = 1
            out[((), tuple(exps))] = f1
        return out

    def e_ferm_coord(r):
        out = {}
        for i in range(num_vars):
            others = [j for j in range(num_vars) if j != i]
            for idxs in combinations(others, r):
                exps = [0] * num_vars
                for j in idxs:
                    exps[j] = 1
                out[((i,), tuple(exps))] = f1
        return out

    def e_la_coord(la):
        a, s = la
        cur = {((), (0,) * num_vars): f1}
        for r in a:
            cur = grassmann_mul(cur, e_ferm_coord(r))
        for r in s:
            cur = grassmann_mul(cur, e_bos_coord(r))
        return cur

    def t_q_coord(poly, qv):
        # x_i -> qv * x_i for i in fermionic sector th
        out = {}
        for (th, exps), c in poly.items():
            deg_ferm = sum(exps[i] for i in th)
            out[(th, exps)] = c * (qv ** deg_ferm)
        return out

    def canonical_monomial_key(la):
        a, s = la
        m_len = len(a)
        th = tuple(range(m_len))
        exps = list(a) + list(s) + [0] * (num_vars - m_len - len(s))
        return (th, tuple(exps))

    for n, m in [(2, 1), (2, 2), (3, 2)]:
        sps, p2m = p_to_m_matrix(n, m, f0, f1)
        # Check P2M against explicit Grassmann coordinate expansion
        for i, la in enumerate(sps):
            if len(la[0]) + len(la[1]) > num_vars:
                continue
            coord_p = p_la_coord(la)
            for j, om in enumerate(sps):
                if len(om[0]) + len(om[1]) > num_vars:
                    continue
                coeff = coord_p.get(canonical_monomial_key(om), f0)
                require(
                    coeff == p2m[i][j],
                    f"P2M coordinate mismatch at {la}, {om}",
                )

        # Check e_La in coordinates matches e_la_in_p expanded in coordinates
        for la in sps:
            if len(la[0]) + len(la[1]) > num_vars:
                continue
            c_direct = e_la_coord(la)
            ep = e_la_in_p(la, f0, f1)
            c_from_p = {}
            for sp_p, cp in ep.items():
                for k_mon, v_mon in p_la_coord(sp_p).items():
                    nv = c_from_p.get(k_mon, f0) + cp * v_mon
                    if nv == f0:
                        c_from_p.pop(k_mon, None)
                    else:
                        c_from_p[k_mon] = nv
            require(c_direct == c_from_p, f"e_La coordinate check failed at {la}")

        # Check Parameter Inversion T_q directly on Grassmann coordinates
        _, _, _, p_qt, _, _, _, _, _ = compute_macdonald_basis(n, m, q, t, f0, f1)
        _, _, _, p_qiti, _, _, _, _, _ = compute_macdonald_basis(n, m, f1 / q, f1 / t, f0, f1)
        for i, la in enumerate(sps):
            if len(la[0]) + len(la[1]) > num_vars:
                continue
            coord_qt = {}
            coord_qiti = {}
            for j, sp_p in enumerate(sps):
                cp1 = p_qt[i][j]
                cp2 = p_qiti[i][j]
                if cp1 != f0 or cp2 != f0:
                    p_c = p_la_coord(sp_p)
                    for k_mon, v_mon in p_c.items():
                        if cp1 != f0:
                            nv = coord_qt.get(k_mon, f0) + cp1 * v_mon
                            if nv == f0:
                                coord_qt.pop(k_mon, None)
                            else:
                                coord_qt[k_mon] = nv
                        if cp2 != f0:
                            nv = coord_qiti.get(k_mon, f0) + cp2 * v_mon
                            if nv == f0:
                                coord_qiti.pop(k_mon, None)
                            else:
                                coord_qiti[k_mon] = nv
            lhs_tq = t_q_coord(coord_qt, q)
            rhs_tq = {k_mon: v_mon * (q ** sum(la[0])) for k_mon, v_mon in coord_qiti.items()}
            require(lhs_tq == rhs_tq, f"Coordinate T_q inversion failed at {la}")

    print("    PASSED: Finite-N Grassmann coordinate checks match abstract algebra 100%.")


# ---------------------------------------------------------------------------
# Verification Suite 4: conventions used by the Lean formalization
# ---------------------------------------------------------------------------

def mul_bos_part(lam, k):
    r"""Insert part k into the partition lam."""
    return tuple(sorted(list(lam) + [k], reverse=True))


def exp_series_coeffs(c, nmax, one):
    r"""Coefficients E_0..E_nmax (dicts partition -> coefficient) of
    exp(sum_k c(k) u^k p_k / k), via (n+1) E_{n+1} = sum_j (j+1) S_{j+1} E_{n-j}."""
    E = [{(): one}]
    for n in range(nmax):
        acc = {}
        for j in range(n + 1):
            k = j + 1
            sk = c(k) / (one * k)
            for lam, v in E[n - j].items():
                key = mul_bos_part(lam, k)
                acc[key] = acc.get(key, 0 * one) + (one * k) * sk * v
        E.append({lam: v / (one * (n + 1)) for lam, v in acc.items() if v != 0})
    return E


def verify_lean_conventions():
    r"""Check the definitions/hypotheses as stated in the Lean file."""
    print("[4/4] Lean-convention checks (rho via exp series, Cauchy duality, (1,0;) data):")
    f1 = Fraction(1)
    f0 = Fraction(0)
    for q, t in [(Fraction(3, 5), Fraction(7, 11)), (Fraction(2, 7), Fraction(5, 13))]:
        # rho(tilde p_r) = sum_a (-1)^a tilde p_a [u^{r-a}] beta_q(u) agrees with the
        # compendium formula sum_{La |- (r|1)} z_La^{-1} omega_La prod(1 - q^{La^s_i}) p_La.
        beta = exp_series_coeffs(lambda k: (-1) ** (k - 1) * (f1 - q ** k), 7, f1)
        for r in range(8):
            lean_form = {}
            for a in range(r + 1):
                for lam, v in beta[r - a].items():
                    lean_form[((a,), lam)] = v * (-1) ** a
            lean_form = {k: v for k, v in lean_form.items() if v != 0}
            paper = {k: v for k, v in rho_on_tilde_p(r, q, f1).items() if v != 0}
            require(lean_form == paper, f"rho exp-series form differs from paper at r={r}")
        # Cauchy duality <g_Ga(q,t), m_Om>_{q,t} = (-1)^{C(m,2)} delta (hypothesis mB_dual).
        for m in range(0, 4):
            for n in range(m * (m - 1) // 2, m * (m - 1) // 2 + 4):
                sps, p2m = p_to_m_matrix(n, m, f0, f1)
                m2p = mat_inv(p2m, f0, f1)
                sgn = ferm_sign(m)
                zq = [Fraction(sgn) * z_super(sp, q, t, f1) for sp in sps]
                for i, ga in enumerate(sps):
                    g = g_la_in_p(ga, q, t, f0, f1)
                    for j in range(len(sps)):
                        val = sum((g.get(sps[k], f0) * m2p[j][k] * zq[k] for k in range(len(sps))), f0)
                        require(val == (Fraction(sgn) if i == j else f0),
                                f"Cauchy duality fails at {ga}, {sps[j]}")
    # (1,0;) data used in the explicit refutation.
    q, t = Fraction(3, 5), Fraction(7, 11)
    la = ((1, 0), ())
    require(z_super(la, t, q, f1) * ferm_sign(2) == -t, "<P,P>_{t,q} != -t at (1,0;)")
    require(conj_superpart(la) == la, "(1,0;) is not self-conjugate")
    rho = apply_rho_dict({la: f1}, q, t, f0, f1)
    require(rho == {la: -f1}, "rho(p~1 p~0) != -p~1 p~0")
    print("    PASSED: exp-series rho = compendium rho (r <= 7); Cauchy duality (m <= 3); (1,0;) data.")


def main():
    r"""Run all verification suites."""
    verify_symbolic_bivariate()
    verify_full_proof_chain_exact()
    verify_finite_n_grassmann()
    verify_lean_conventions()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
