r"""Exact verifier for Chen-Kauers Problem 12
(Chen & Kauers, arXiv:1609.03768v1, Section 6, Problem 12).

Theorem proved:
  A multivariate sequence (b_{k_1,...,k_s}) on N^s is a binomial sum in the
  sense of Bostan-Lairez-Salvy (arXiv:1510.07487 / JSC 2017) if and only if
  there exist a rational power series
      R(x_1,...,x_r) = sum_{n_1,...,n_r >= 0} a_{n_1,...,n_r} x_1^{n_1}...x_r^{n_r}
  and i_1,...,i_s in N with i_1 + ... + i_s = r such that for all k_1,...,k_s >= 0,
      b_{k_1,...,k_s} = a_{k_1,...,k_1 (i_1 times), ..., k_s,...,k_s (i_s times)}.

This script uses ONLY the Python 3 standard library (exact Fraction arithmetic
and finite-field arithmetic mod p), implements the full constructive pipeline
for BOTH directions (=>) and (<=), and verifies every algebraic lemma and
end-to-end multivariate test case with zero approximation.

Run under: python -O -W error verify.py
"""

from fractions import Fraction
from math import comb
import itertools


def require(cond, msg):
    r"""Runtime invariant check safe under python -O (no bare assert)."""
    if not cond:
        raise AssertionError(f"REQUIRE FAILED: {msg}")


# ============================================================================
# 1. Exact Sparse Multivariate Polynomial Arithmetic over Q (Fraction)
# ============================================================================

class Poly:
    r"""Sparse multivariate polynomial over Q in `nvars` ordered variables."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars, terms=None):
        self.nvars = nvars
        self.terms = {}
        if terms:
            for exp, coeff in terms.items():
                if len(exp) != nvars:
                    raise ValueError("Exponent length mismatch")
                c = coeff if isinstance(coeff, Fraction) else Fraction(coeff)
                if c != 0:
                    self.terms[tuple(exp)] = self.terms.get(tuple(exp), Fraction(0)) + c
                    if self.terms[tuple(exp)] == 0:
                        del self.terms[tuple(exp)]

    @staticmethod
    def zero(nvars):
        return Poly(nvars, {})

    @staticmethod
    def const(nvars, c):
        return Poly(nvars, {(0,) * nvars: Fraction(c)})

    @staticmethod
    def var(nvars, idx):
        e = [0] * nvars
        e[idx] = 1
        return Poly(nvars, {tuple(e): Fraction(1)})

    def is_zero(self):
        return len(self.terms) == 0

    def const_term(self):
        return self.terms.get((0,) * self.nvars, Fraction(0))

    def __add__(self, other):
        require(self.nvars == other.nvars, "nvars mismatch in add")
        res = dict(self.terms)
        for e, c in other.terms.items():
            nc = res.get(e, Fraction(0)) + c
            if nc == 0:
                res.pop(e, None)
            else:
                res[e] = nc
        return Poly(self.nvars, res)

    def __sub__(self, other):
        require(self.nvars == other.nvars, "nvars mismatch in sub")
        res = dict(self.terms)
        for e, c in other.terms.items():
            nc = res.get(e, Fraction(0)) - c
            if nc == 0:
                res.pop(e, None)
            else:
                res[e] = nc
        return Poly(self.nvars, res)

    def __neg__(self):
        return Poly(self.nvars, {e: -c for e, c in self.terms.items()})

    def __mul__(self, other):
        require(self.nvars == other.nvars, "nvars mismatch in mul")
        res = {}
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                res[e] = res.get(e, Fraction(0)) + c1 * c2
        return Poly(self.nvars, res)

    def scale(self, c):
        c = Fraction(c)
        if c == 0:
            return Poly.zero(self.nvars)
        return Poly(self.nvars, {e: v * c for e, v in self.terms.items()})

    def __eq__(self, other):
        return self.nvars == other.nvars and self.terms == other.terms

    def eval_var_zero(self, idx):
        r"""Set variable `idx` to 0 (keeping nvars unchanged)."""
        return Poly(self.nvars, {e: c for e, c in self.terms.items() if e[idx] == 0})

    def drop_var_at_zero(self, idx):
        r"""Set variable `idx` to 0 and remove that coordinate."""
        out = {}
        for e, c in self.terms.items():
            if e[idx] == 0:
                ne = e[:idx] + e[idx + 1:]
                out[ne] = c
        return Poly(self.nvars - 1, out)

    def div_by_var(self, idx):
        r"""Exact division by x_idx."""
        out = {}
        for e, c in self.terms.items():
            require(e[idx] >= 1, f"Not divisible by var {idx}")
            ne = list(e)
            ne[idx] -= 1
            out[tuple(ne)] = c
        return Poly(self.nvars, out)

    def map_exponents(self, fn, new_nvars=None):
        r"""Apply linear/monomial exponent map e -> fn(e)."""
        nv = self.nvars if new_nvars is None else new_nvars
        out = {}
        for e, c in self.terms.items():
            ne = tuple(fn(e))
            out[ne] = out.get(ne, Fraction(0)) + c
        return Poly(nv, out)

    def div_by_var_diff(self, u_idx, v_idx):
        r"""Exact polynomial division by (x_{u_idx} - x_{v_idx})."""
        require(u_idx != v_idx, "Distinct variable indices required")
        # Group terms by all other coordinates; for each group we have a
        # bivariate polynomial P(u, v) vanishing on u = v, so divide by (u - v).
        groups = {}
        for e, c in self.terms.items():
            other = tuple(e[i] for i in range(self.nvars) if i != u_idx and i != v_idx)
            groups.setdefault(other, {})[(e[u_idx], e[v_idx])] = c

        out = {}
        for other, uv_dict in groups.items():
            # Group further by total degree d = a + b; (u - v) is homogeneous!
            by_deg = {}
            for (a, b), c in uv_dict.items():
                by_deg.setdefault(a + b, {})[a] = c
            for d, deg_dict in by_deg.items():
                # P_d(u, v) = sum_{a=0}^d c_a u^a v^{d-a} = (u - v) * sum_{j=0}^{d-1} q_j u^j v^{d-1-j}
                # Matching u^d: q_{d-1} = c_d
                # Matching u^a (1 <= a <= d-1): q_{a-1} - q_a = c_a => q_{a-1} = c_a + q_a
                # Wait: (u - v) * sum_{j=0}^{d-1} q_j u^j v^{d-1-j}
                #   = sum_{j=0}^{d-1} q_j u^{j+1} v^{d-1-j} - sum_{j=0}^{d-1} q_j u^j v^{d-j}
                # Coeff of u^d: q_{d-1} = c_d
                # Coeff of u^a (1 <= a <= d-1): q_{a-1} - q_a = c_a => q_{a-1} = q_a + c_a
                # Coeff of u^0: -q_0 = c_0 => check q_0 + c_0 == 0!
                if d == 0:
                    require(deg_dict.get(0, Fraction(0)) == 0, "Not divisible by (u-v) at deg 0")
                    continue
                q = {}
                cur = Fraction(0)
                for a in range(d, 0, -1):
                    cur = cur + deg_dict.get(a, Fraction(0))
                    if cur != 0:
                        q[a - 1] = cur
                rem = deg_dict.get(0, Fraction(0)) + cur
                require(rem == 0, f"Remainder {rem} != 0 in division by (u-v)")
                for j, qc in q.items():
                    # Reconstruct full exponent tuple
                    e = []
                    o_ptr = 0
                    for i in range(self.nvars):
                        if i == u_idx:
                            e.append(j)
                        elif i == v_idx:
                            e.append(d - 1 - j)
                        else:
                            e.append(other[o_ptr])
                            o_ptr += 1
                    out[tuple(e)] = qc
        res = Poly(self.nvars, out)
        # Double-check exactness: res * (u - v) == self
        uv = Poly.var(self.nvars, u_idx) - Poly.var(self.nvars, v_idx)
        require(res * uv == self, "Exactness check failed for div_by_var_diff")
        return res


class RatPowerSeries:
    r"""Rational power series P(x)/Q(x) with Q(0) != 0."""

    __slots__ = ("num", "den")

    def __init__(self, num, den):
        require(num.nvars == den.nvars, "nvars mismatch in RatPowerSeries")
        c0 = den.const_term()
        require(c0 != 0, "Denominator must have nonzero constant term")
        # Normalize so Q(0) = 1
        if c0 != 1:
            inv = Fraction(1, 1) / c0
            num = num.scale(inv)
            den = den.scale(inv)
        self.num = num
        self.den = den

    @property
    def nvars(self):
        return self.num.nvars

    def coeff_table(self, max_exps):
        r"""Compute exact power series coefficients for all 0 <= e_i <= max_exps[i].

        Uses exact recurrence from Q(x) * F(x) = P(x) with Q(0) = 1:
          [x^e] F = [x^e] P - sum_{0 != d <= e} ([x^d] Q) * ([x^{e-d}] F).
        """
        n = self.nvars
        require(len(max_exps) == n, "max_exps length mismatch")
        q_nonconst = [(d, c) for d, c in self.den.terms.items() if any(x > 0 for x in d)]
        table = {}
        ranges = [range(m + 1) for m in max_exps]
        for e in itertools.product(*ranges):
            val = self.num.terms.get(e, Fraction(0))
            for d, qc in q_nonconst:
                # Check componentwise d <= e
                ok = True
                for a, b in zip(d, e):
                    if a > b:
                        ok = False
                        break
                if ok:
                    prev = tuple(b - a for a, b in zip(d, e))
                    pv = table.get(prev, Fraction(0))
                    if pv != 0:
                        val -= qc * pv
            if val != 0:
                table[e] = val
        return table

    def drop_var_at_zero(self, idx):
        return RatPowerSeries(self.num.drop_var_at_zero(idx), self.den.drop_var_at_zero(idx))

    def split_var(self, idx):
        r"""Rational Variable Splitting Lemma:
        Replace variable y = x_{idx} by two variables (u, v) placed at indices
        (idx, idx+1) via:
            G(u, v, x) = (u F(u, x) - v F(v, x)) / (u - v).
        """
        n = self.nvars
        new_n = n + 1

        def lift_to_u(e):
            return e[:idx] + (e[idx], 0) + e[idx + 1:]

        def lift_to_v(e):
            return e[:idx] + (0, e[idx]) + e[idx + 1:]

        pu = self.num.map_exponents(lift_to_u, new_n)
        pv = self.num.map_exponents(lift_to_v, new_n)
        qu = self.den.map_exponents(lift_to_u, new_n)
        qv = self.den.map_exponents(lift_to_v, new_n)

        u = Poly.var(new_n, idx)
        v = Poly.var(new_n, idx + 1)
        raw_num = u * pu * qv - v * pv * qu
        new_num = raw_num.div_by_var_diff(idx, idx + 1)
        new_den = qu * qv
        return RatPowerSeries(new_num, new_den)

    def pad_var(self):
        r"""Multiply by 1 / (1 - z) where z is a new variable appended at end."""
        n = self.nvars
        new_n = n + 1
        p = self.num.map_exponents(lambda e: e + (0,), new_n)
        q = self.den.map_exponents(lambda e: e + (0,), new_n)
        factor = Poly.const(new_n, 1) - Poly.var(new_n, n)
        return RatPowerSeries(p, q * factor)

    def __add__(self, other):
        require(self.nvars == other.nvars, "nvars mismatch in RatPowerSeries add")
        return RatPowerSeries(
            self.num * other.den + other.num * self.den,
            self.den * other.den,
        )


# ============================================================================
# 2. Constructive Pipeline for Direction (=>):
#    Iterated-Laurent Rational Function -> Monomial Ordering -> Pole Clearing
#    -> Rational Variable Splitting -> Block-Diagonal Rational Power Series
# ============================================================================

def monomial_ordering_matrix(poly_q):
    r"""Construct lower-triangular unipotent matrix M in N^{N x N} (Lemma: Monomial Ordering)
    such that Q^phi(y) = C * y^m * (1 + g(y)) with m in N^N and g(0) = 0.
    """
    N = poly_q.nvars
    require(not poly_q.is_zero(), "Denominator Q must be nonzero")
    a_star = min(poly_q.terms.keys())  # lex-minimum exponent
    diffs = [tuple(b[i] - a_star[i] for i in range(N)) for b in poly_q.terms.keys() if b != a_star]

    # Identity matrix M; we compose phi_K on the left: M <- Phi_K * M
    M = [[1 if i == j else 0 for j in range(N)] for i in range(N)]

    def mat_vec(mat, v):
        return tuple(sum(mat[r][c] * v[c] for c in range(N)) for r in range(N))

    for i in range(N - 2, -1, -1):
        cur_diffs = [mat_vec(M, d) for d in diffs]
        for ell in range(i + 1, N):
            K = 0
            for cd in cur_diffs:
                if all(x == 0 for x in cd[:i]) and cd[i] > 0 and cd[ell] < 0:
                    need = (-cd[ell] + cd[i] - 1) // cd[i]
                    if need > K:
                        K = need
            if K > 0:
                # Elementary shear eta_{i, ell, K}: row ell += K * row i
                for c in range(N):
                    M[ell][c] += K * M[i][c]

    # Verify M is lower-triangular unipotent with nonnegative entries
    for r in range(N):
        for c in range(N):
            if r < c:
                require(M[r][c] == 0, "M must be lower triangular")
            elif r == c:
                require(M[r][c] == 1, "M must have 1s on diagonal")
            else:
                require(M[r][c] >= 0, "M must have nonnegative entries")

    # Verify every transformed diff is in N^N \ {0}
    for d in diffs:
        td = mat_vec(M, d)
        require(all(x >= 0 for x in td) and any(x > 0 for x in td), "Monomial ordering failed")

    m_vec = mat_vec(M, a_star)
    require(all(x >= 0 for x in m_vec), "m_vec must be nonnegative")
    return M, m_vec


def laurent_rat_to_block_diagonal(num_p, den_q, s):
    r"""Convert rational function P/Q in L_{s+p} (variables t_1..t_s < z_1..z_p)
    representing u_{k_1,...,k_s} = [t_1^{k_1}...t_s^{k_s} z_1^0...z_p^0] (P/Q)
    into a rational power series S(x_1,...,x_r) and block sizes (i_1,...,i_s)
    with i_1 + ... + i_s = r and i_j >= 1, such that for all k_1,...,k_s >= 0:
        u_{k_1,...,k_s} = [x_1^{k_1}...x_{i_1}^{k_1} ... x_r^{k_s}] S.
    """
    N = num_p.nvars
    require(den_q.nvars == N and 1 <= s <= N, "Invalid dimensions")

    # Step 1: Monomial ordering phi (lower-triangular unipotent M)
    M, m_vec = monomial_ordering_matrix(den_q)

    def apply_M(e):
        return tuple(sum(M[r][c] * e[c] for c in range(N)) for r in range(N))

    p_phi = num_p.map_exponents(apply_M, N)
    q_phi = den_q.map_exponents(apply_M, N)

    # Factor out y^m from q_phi
    q_red_terms = {}
    for e, c in q_phi.terms.items():
        ne = tuple(a - b for a, b in zip(e, m_vec))
        require(all(x >= 0 for x in ne), "q_phi not divisible by y^m")
        q_red_terms[ne] = c
    q_red = Poly(N, q_red_terms)
    rps = RatPowerSeries(p_phi, q_red)

    # Step 2: Clear monomial pole y^m while preserving [w_1^{k_1}...w_s^{k_s}]
    m_cur = list(m_vec)
    for idx in range(N):
        while m_cur[idx] > 0:
            p0 = rps.num.eval_var_zero(idx)
            if p0.is_zero():
                # Exact divisibility by y_idx without multiplying denominator by q0
                rps = RatPowerSeries(rps.num.div_by_var(idx), rps.den)
            else:
                q0 = rps.den.eval_var_zero(idx)
                diff_num = rps.num * q0 - p0 * rps.den
                new_num = diff_num.div_by_var(idx)
                new_den = rps.den * q0
                rps = RatPowerSeries(new_num, new_den)
            m_cur[idx] -= 1

    # Now u_{k_1,...,k_s} = [prod_{i=0}^{N-1} y_i^{sum_{j=0}^{s-1} M[i][j] k_j}] rps
    # Step 3: Drop variables with A_i = 0, split variables with A_i >= 1 into
    #         A_i variables, and record which block j in {0,...,s-1} owns each!
    cur_rps = rps
    var_owners = []  # owner block j for each variable of cur_rps
    cur_pos = 0
    for i in range(N):
        counts = [M[i][j] for j in range(s)]
        total = sum(counts)
        if total == 0:
            cur_rps = cur_rps.drop_var_at_zero(cur_pos)
        else:
            for _ in range(total - 1):
                cur_rps = cur_rps.split_var(cur_pos)
            # Assign the `total` new variables at cur_pos .. cur_pos + total - 1
            for j in range(s):
                var_owners.extend([j] * counts[j])
            cur_pos += total

    require(len(var_owners) == cur_rps.nvars, "var_owners mismatch")

    # Step 4: Permute variables so blocks appear in order: block 0, block 1, ..., block s-1
    perm = []
    block_sizes = []
    for j in range(s):
        idxs = [pos for pos, owner in enumerate(var_owners) if owner == j]
        require(len(idxs) >= 1, f"Block {j} must have size >= 1 (since M[j][j]=1)")
        block_sizes.append(len(idxs))
        perm.extend(idxs)

    # perm[new_pos] = old_pos => new_exp[new_pos] = old_exp[perm[new_pos]]
    r_total = len(perm)
    require(r_total == sum(block_sizes), "Total variable count mismatch")

    def permute_exp(e):
        return tuple(e[old_pos] for old_pos in perm)

    final_rps = RatPowerSeries(
        cur_rps.num.map_exponents(permute_exp, r_total),
        cur_rps.den.map_exponents(permute_exp, r_total),
    )
    return final_rps, tuple(block_sizes)


def extract_block_diagonal(rps, block_sizes, max_k):
    r"""Extract block-diagonal coefficients a_{k_1,...,k_1, ..., k_s,...,k_s}
    for all 0 <= k_j <= max_k[j].
    """
    max_exps = []
    for sz, mk in zip(block_sizes, max_k):
        max_exps.extend([mk] * sz)
    table = rps.coeff_table(max_exps)
    out = {}
    for ks in itertools.product(*(range(mk + 1) for mk in max_k)):
        exp = []
        for k, sz in zip(ks, block_sizes):
            exp.extend([k] * sz)
        out[ks] = table.get(tuple(exp), Fraction(0))
    return out


# ============================================================================
# 3. Constructive Pipeline for Direction (<=):
#    Block-Diagonal of Rational Power Series -> Explicit Finite Binomial Sum
# ============================================================================

def multinomial(nu):
    r"""Exact multinomial coefficient (nu_1+...+nu_e)! / (nu_1!...nu_e!)
    computed via product of binomial coefficients (BLS Definition 1(c)-(d)).
    """
    rem = sum(nu)
    prod = 1
    for x in nu[:-1]:
        prod *= comb(rem, x)
        rem -= x
    return prod


def eval_explicit_binomial_sum(m0, denom_terms, block_sizes, ks):
    r"""Evaluate the explicit finite binomial sum from our proof of (<=)
    for R(x) = x^{m0} / (1 + sum_{l=1}^e c_l x^{m_l}) at index tuple `ks`:

        b_k = sum_{nu_1=0}^{L(k)} ... sum_{nu_e=0}^{L(k)}
                  (-1)^{sum nu} * multinomial(nu) * prod_l c_l^{nu_l}
                  * prod_{q=1}^r delta(m0_q + sum_l nu_l * m_{l,q} - pi(k)_q)

    where L(k) = sum_{j=1}^s i_j k_j.
    """
    r = len(m0)
    pi_k = []
    for k, sz in zip(ks, block_sizes):
        pi_k.extend([k] * sz)
    require(len(pi_k) == r, "Block sizes do not sum to r")
    if any(k < 0 for k in ks):
        return Fraction(0)

    e = len(denom_terms)
    if e == 0:
        return Fraction(1) if tuple(m0) == tuple(pi_k) else Fraction(0)

    L_k = sum(sz * k for sz, k in zip(block_sizes, ks))
    total = Fraction(0)
    for nu in itertools.product(range(L_k + 1), repeat=e):
        # Check Kronecker delta condition for all r coordinates
        ok = True
        for q in range(r):
            lhs = m0[q] + sum(nu[l] * denom_terms[l][1][q] for l in range(e))
            if lhs != pi_k[q]:
                ok = False
                break
        if ok:
            sign = -1 if (sum(nu) % 2 == 1) else 1
            term = Fraction(sign * multinomial(nu))
            for l in range(e):
                term *= (denom_terms[l][0] ** nu[l])
            total += term
    return total


# ============================================================================
# 4. Positive-Characteristic Check of Rational Variable Splitting (mod p)
# ============================================================================

def verify_splitting_mod_p(p):
    r"""Verify Rational Variable Splitting over F_p (for small prime p),
    splitting y -> (u_1, ..., u_p), which avoids p-th roots of unity
    (impossible in char p!).
    """
    use_quad = (p <= 3)
    lim_u = 2 if p <= 3 else 1
    max_x = 2
    max_y = lim_u * p + 1

    # F(y, x) * Q(y, x) = 1 + 2y + x, where Q = 1 - y - x (- y^2 if use_quad)
    f_tab = {}
    for dy in range(max_y + 1):
        for dx in range(max_x + 1):
            val = 0
            if (dy, dx) == (0, 0):
                val = 1
            elif (dy, dx) == (1, 0):
                val = 2 % p
            elif (dy, dx) == (0, 1):
                val = 1
            if dy >= 1:
                val = (val + f_tab.get((dy - 1, dx), 0)) % p
            if dx >= 1:
                val = (val + f_tab.get((dy, dx - 1), 0)) % p
            if use_quad and dy >= 2:
                val = (val + f_tab.get((dy - 2, dx), 0)) % p
            f_tab[(dy, dx)] = val

    # Construct rational power series over Z (all divisions exact in Z[u,v,x]!),
    # split y (idx 0) p-1 times, reduce coefficients mod p, and verify!
    P = Poly.const(2, 1) + Poly.var(2, 0).scale(2) + Poly.var(2, 1)
    Q = Poly.const(2, 1) - Poly.var(2, 0) - Poly.var(2, 1)
    if use_quad:
        Q = Q - Poly.var(2, 0) * Poly.var(2, 0)
    rps = RatPowerSeries(P, Q)
    for _ in range(p - 1):
        rps = rps.split_var(0)
    # Verify all polynomial coefficients are integers (denominators = 1, valid mod p!)
    for c in rps.num.terms.values():
        require(c.denominator == 1, f"Non-integer coeff in split numerator: {c}")
    for c in rps.den.terms.values():
        require(c.denominator == 1, f"Non-integer coeff in split denominator: {c}")
    require(rps.den.const_term() == 1, "Split denominator constant term must be 1")

    max_exps = [lim_u] * p + [max_x]
    g_tab = rps.coeff_table(max_exps)
    checked = 0
    for exps in itertools.product(*(range(m + 1) for m in max_exps)):
        u_sum = sum(exps[:p])
        dx = exps[p]
        lhs = int(g_tab.get(exps, Fraction(0))) % p
        rhs = f_tab[(u_sum, dx)]
        require(lhs == rhs, f"Char {p} splitting mismatch at {exps}: {lhs} != {rhs}")
        checked += 1
    return checked


# ============================================================================
# 5. Test Suite
# ============================================================================

def run_all_tests():
    print("=== Chen-Kauers Problem 12 (arXiv:1609.03768): exact checks ===")

    # --- Test A: Rational Variable Splitting & Vandermonde/Schur Identity ---
    # F(y, x) = (1 + 3 y x) / (1 - 2 y - x + y^2 x)
    P_a = Poly.const(2, 1) + (Poly.var(2, 0) * Poly.var(2, 1)).scale(3)
    Q_a = Poly.const(2, 1) - Poly.var(2, 0).scale(2) - Poly.var(2, 1) + Poly.var(2, 0) * Poly.var(2, 0) * Poly.var(2, 1)
    F_a = RatPowerSeries(P_a, Q_a)
    G2_a = F_a.split_var(0)        # (u1, u2, x)
    G3_a = G2_a.split_var(0)       # (u1, u2, u3, x)
    tab_F = F_a.coeff_table([9, 3])
    tab_G3 = G3_a.coeff_table([3, 3, 3, 3])
    cnt_a = 0
    for a, b, c, dx in itertools.product(range(4), repeat=4):
        got = tab_G3.get((a, b, c, dx), Fraction(0))
        exp = tab_F.get((a + b + c, dx), Fraction(0))
        require(got == exp, f"3-way split mismatch at {(a,b,c,dx)}: {got} != {exp}")
        cnt_a += 1
    print(f"[PASS] Test A: 3-way Rational Variable Splitting verified on {cnt_a} monomials.")

    # --- Test B: Direction (=>) on 7 diverse multivariate binomial sums ---

    # B1: Bivariate Pascal b_{k1, k2} = C(k1, k2) = [t1^{k1} t2^{k2} z^0] 1 / ((1 - t1*(1+z)) * (1 - t2/z))
    # Clear z in denominator: z / ((1 - t1 - t1*z) * (z - t2))
    # Vars: (t1=0, t2=1, z=2)
    t1, t2, z = Poly.var(3, 0), Poly.var(3, 1), Poly.var(3, 2)
    one3 = Poly.const(3, 1)
    P_b1 = z
    Q_b1 = (one3 - t1 - t1 * z) * (z - t2)
    rps_b1, blk_b1 = laurent_rat_to_block_diagonal(P_b1, Q_b1, s=2)
    diag_b1 = extract_block_diagonal(rps_b1, blk_b1, [5, 5])
    for k1, k2 in itertools.product(range(6), repeat=2):
        require(diag_b1[(k1, k2)] == Fraction(comb(k1, k2)), f"B1 mismatch at {(k1,k2)}")
    print(f"[PASS] Test B1: C(k1, k2) -> r={rps_b1.nvars}, blocks={blk_b1}, 36/36 exact.")

    # B2: Overlapping exponents b_{k1, k2} = C(k1 + 2*k2, k1)
    # = [z^0] (1+z)^{k1+2*k2} z^{-k1} = [t1^{k1} t2^{k2} z^0] 1 / ((1 - t1*(1+z)/z) * (1 - t2*(1+z)^2))
    # = z / ((z - t1 - t1*z) * (1 - t2*(1+z)^2))
    P_b2 = z
    Q_b2 = (z - t1 - t1 * z) * (one3 - t2 * (one3 + z) * (one3 + z))
    rps_b2, blk_b2 = laurent_rat_to_block_diagonal(P_b2, Q_b2, s=2)
    diag_b2 = extract_block_diagonal(rps_b2, blk_b2, [4, 4])
    for k1, k2 in itertools.product(range(5), repeat=2):
        require(diag_b2[(k1, k2)] == Fraction(comb(k1 + 2 * k2, k1)), f"B2 mismatch at {(k1,k2)}")
    print(f"[PASS] Test B2: C(k1 + 2*k2, k1) -> r={rps_b2.nvars}, blocks={blk_b2}, 25/25 exact.")

    # B3: Non-rational (transcendental D-finite!) bivariate binomial sum:
    # b_{k1, k2} = sum_{j=0}^{k1} C(k1, j)^2 * C(k2, j)
    # Notice: C(k1, j)^2 * C(k2, j) = [z1^0 z2^0 z3^0] (1+z1)^{k1} z1^{-j} (1+z2)^{k1} z2^{-j} (1+z3)^{k2} z3^{-j}
    # Summing j >= 0 (note terms with j > k1 vanish automatically because [z1^j](1+z1)^{k1} = 0!):
    # b_{k1, k2} = [z1^0 z2^0 z3^0] (1+z1)^{k1} (1+z2)^{k1} (1+z3)^{k2} / (1 - 1/(z1*z2*z3))
    # Wait: in z1 < z2 < z3, lm(1/(z1 z2 z3)) > 1, so sum_{j=0}^{k1} T^j = (1 - T^{k1+1})/(1 - T)
    # with T = 1/(z1 z2 z3). Even cleaner: replace j by k1 - j? No, just use BLS Theorem 2 directly:
    #   b_{k1, k2} = u^{(1)}_{k1, k2} - u^{(2)}_{k1, k2}, where
    #   u^{(1)} = [1] (1/(1 - T)) * ((1+z1)(1+z2))^{k1} * (1+z3)^{k2}
    #   u^{(2)} = [1] (T/(1 - T)) * ((1+z1)(1+z2) T)^{k1} * (1+z3)^{k2}
    # Actually even better: [z1^0 z2^0] (1+z1)^{k1} (1+z2)^{k1} (1 + 1/(z1 z2))^{k2}
    # Wait: check! [z1^0 z2^0] (1+z1)^{k1} (1+z2)^{k1} (1 + z1^{-1} z2^{-1})^{k2}
    #   = sum_{j=0}^{k2} C(k2, j) [z1^j](1+z1)^{k1} [z2^j](1+z2)^{k1}
    #   = sum_{j=0}^{min(k1, k2)} C(k1, j)^2 C(k2, j)!!
    # Look how compact that is: only 2 auxiliary variables (z1, z2)!
    # R(t1, t2, z1, z2) = 1 / ((1 - t1*(1+z1)*(1+z2)) * (1 - t2*(1 + 1/(z1*z2))))
    #                   = z1*z2 / ((1 - t1*(1+z1)*(1+z2)) * (z1*z2 - t2*(z1*z2 + 1)))
    t1_4, t2_4, z1_4, z2_4 = [Poly.var(4, i) for i in range(4)]
    one4 = Poly.const(4, 1)
    P_b3 = z1_4 * z2_4
    Q_b3 = (one4 - t1_4 * (one4 + z1_4) * (one4 + z2_4)) * (z1_4 * z2_4 - t2_4 * (z1_4 * z2_4 + one4))
    rps_b3, blk_b3 = laurent_rat_to_block_diagonal(P_b3, Q_b3, s=2)
    diag_b3 = extract_block_diagonal(rps_b3, blk_b3, [3, 3])
    for k1, k2 in itertools.product(range(4), repeat=2):
        expected = sum(comb(k1, j) ** 2 * comb(k2, j) for j in range(min(k1, k2) + 1))
        require(diag_b3[(k1, k2)] == Fraction(expected), f"B3 mismatch at {(k1,k2)}: {diag_b3[(k1,k2)]} != {expected}")
    print(f"[PASS] Test B3: sum_j C(k1,j)^2 C(k2,j) (transcendental GF!) -> r={rps_b3.nvars}, blocks={blk_b3}, 16/16 exact.")

    # B4: Directed indefinite sum with linear combination padding:
    # b_{k1, k2} = sum_{m=0}^{k1} 2^m C(m, k2) = [z^0] (1 / (1 - 2(1+z)) - (2(1+z))/(1 - 2(1+z)) * (2(1+z))^{k1}) * z^{-k2}
    # Part 1: R_0 = 1/(1 - 2 - 2z), R_1 = 1, R_2 = 1/z
    #   => 1 / ((1 - 2 - 2z) * (1 - t1) * (1 - t2/z)) = z / ((-1 - 2z) * (1 - t1) * (z - t2))
    # Part 2: R_0 = -2(1+z)/(-1 - 2z), R_1 = 2(1+z), R_2 = 1/z
    #   => -2(1+z)*z / ((-1 - 2z) * (1 - 2*t1*(1+z)) * (z - t2))
    P_b4_1 = z
    Q_b4_1 = (-one3 - z.scale(2)) * (one3 - t1) * (z - t2)
    rps_b4_1, blk_b4_1 = laurent_rat_to_block_diagonal(P_b4_1, Q_b4_1, s=2)

    P_b4_2 = ((one3 + z) * z).scale(-2)
    Q_b4_2 = (-one3 - z.scale(2)) * (one3 - (t1 * (one3 + z)).scale(2)) * (z - t2)
    rps_b4_2, blk_b4_2 = laurent_rat_to_block_diagonal(P_b4_2, Q_b4_2, s=2)

    # Pad both to common block sizes I_j = max(blk_1[j], blk_2[j]) and add!
    I_b4 = tuple(max(a, b) for a, b in zip(blk_b4_1, blk_b4_2))

    def pad_blocks(rps, old_blk, new_blk):
        cur = rps
        # Insert padded variables at the end of each block
        pos = 0
        for ob, nb in zip(old_blk, new_blk):
            pos += ob
            for _ in range(nb - ob):
                # Append a 1/(1 - z) variable then permute it to `pos`
                cur = cur.pad_var()
                n = cur.nvars
                perm = list(range(pos)) + [n - 1] + list(range(pos, n - 1))
                cur = RatPowerSeries(
                    cur.num.map_exponents(lambda e, p=perm: tuple(e[i] for i in p), n),
                    cur.den.map_exponents(lambda e, p=perm: tuple(e[i] for i in p), n),
                )
                pos += 1
        return cur

    rps_b4 = pad_blocks(rps_b4_1, blk_b4_1, I_b4) + pad_blocks(rps_b4_2, blk_b4_2, I_b4)
    diag_b4 = extract_block_diagonal(rps_b4, I_b4, [4, 4])
    for k1, k2 in itertools.product(range(5), repeat=2):
        expected = sum((2 ** m) * comb(m, k2) for m in range(k1 + 1))
        require(diag_b4[(k1, k2)] == Fraction(expected), f"B4 mismatch at {(k1,k2)}: {diag_b4[(k1,k2)]} != {expected}")
    print(f"[PASS] Test B4: sum_{{m=0}}^{{k1}} 2^m C(m,k2) (indefinite sum + padding) -> r={rps_b4.nvars}, blocks={I_b4}, 25/25 exact.")

    # B5: Trivariate (s = 3) cyclically coupled binomial product:
    # b_{k1, k2, k3} = C(k1 + k2, k3) * C(k2 + k3, k1)
    # = [z1^0 z2^0] (1+z1)^{k1+k2} z1^{-k3} (1+z2)^{k2+k3} z2^{-k1}
    # = [t1^{k1} t2^{k2} t3^{k3} z1^0 z2^0] 1 / ((1 - t1*(1+z1)/z2) * (1 - t2*(1+z1)*(1+z2)) * (1 - t3*(1+z2)/z1))
    # = z1*z2 / ((z2 - t1*(1+z1)) * (1 - t2*(1+z1)*(1+z2)) * (z1 - t3*(1+z2)))
    t1_5, t2_5, t3_5, z1_5, z2_5 = [Poly.var(5, i) for i in range(5)]
    one5 = Poly.const(5, 1)
    P_b5 = z1_5 * z2_5
    Q_b5 = (z2_5 - t1_5 * (one5 + z1_5)) * (one5 - t2_5 * (one5 + z1_5) * (one5 + z2_5)) * (z1_5 - t3_5 * (one5 + z2_5))
    rps_b5, blk_b5 = laurent_rat_to_block_diagonal(P_b5, Q_b5, s=3)
    diag_b5 = extract_block_diagonal(rps_b5, blk_b5, [2, 2, 2])
    for k1, k2, k3 in itertools.product(range(3), repeat=3):
        expected = comb(k1 + k2, k3) * comb(k2 + k3, k1)
        require(diag_b5[(k1, k2, k3)] == Fraction(expected), f"B5 mismatch at {(k1,k2,k3)}")
    print(f"[PASS] Test B5: Trivariate C(k1+k2,k3)*C(k2+k3,k1) -> r={rps_b5.nvars}, blocks={blk_b5}, 27/27 exact.")

    # B6: Genuine cross-block overlap in M (both t1 and t2 shear the SAME auxiliary variable z!):
    # b_{k1, k2} = [z^0] (1 + z + 1/z)^{k1} * (1 + 2/z)^{k2}
    # = [t1^{k1} t2^{k2} z^0] z^2 / ((z - t1*(z^2 + z + 1)) * (z - t2*(z + 2)))
    # Here M = [[1,0,0], [0,1,0], [1,1,1]], so y_2 has exponent k1 + k2 and MUST be split across blocks 1 & 2!
    P_b6 = z * z
    Q_b6 = (z - t1 * (z * z + z + one3)) * (z - t2 * (z + one3.scale(2)))
    M_b6, _ = monomial_ordering_matrix(Q_b6)
    require(M_b6[2][0] >= 1 and M_b6[2][1] >= 1, f"B6 must genuinely overlap: M={M_b6}")
    rps_b6, blk_b6 = laurent_rat_to_block_diagonal(P_b6, Q_b6, s=2)
    diag_b6 = extract_block_diagonal(rps_b6, blk_b6, [4, 4])
    for k1, k2 in itertools.product(range(5), repeat=2):
        # Compute exact coefficient [z^0] (1 + z + 1/z)^{k1} * (1 + 2/z)^{k2} directly
        # [z^j] (1 + z + 1/z)^{k1} = sum_{a=0}^{k1} C(k1, a) * C(k1 - a, a + j) (Wait: (z + 1 + z^{-1})^{k1} = z^{-k1}(1+z+z^2)^{k1})
        # Compute via exact 1D Laurent polynomial multiplication
        poly_z = {0: 1}
        for _ in range(k1):
            nxt = {}
            for deg, val in poly_z.items():
                for step in (-1, 0, 1):
                    nxt[deg + step] = nxt.get(deg + step, 0) + val
            poly_z = nxt
        for _ in range(k2):
            nxt = {}
            for deg, val in poly_z.items():
                nxt[deg] = nxt.get(deg, 0) + val
                nxt[deg - 1] = nxt.get(deg - 1, 0) + 2 * val
            poly_z = nxt
        expected = poly_z.get(0, 0)
        require(diag_b6[(k1, k2)] == Fraction(expected), f"B6 mismatch at {(k1,k2)}: {diag_b6[(k1,k2)]} != {expected}")
    print(f"[PASS] Test B6: Cross-block overlap [z^0](1+z+z^-1)^k1 (1+2z^-1)^k2 (M[2]={M_b6[2]}) -> r={rps_b6.nvars}, blocks={blk_b6}, 25/25 exact.")

    # B7: Nonzero pole-clearing branch (p0 != 0 in Step 2!):
    # b_{k1, k2} = [z^0] (1 + z^{-1}) (1+z)^{k1} z^{-k2} = C(k1 + 1, k2 + 1)
    # = [t1^{k1} t2^{k2} z^0] (1 + z) / ((1 - t1*(1+z)) * (z - t2))
    # Here m_vec = (0, 0, 1) and P_b7^phi|_{y_2=0} = 1 != 0, exercising full (P*Q0 - P0*Q)/y_2!
    P_b7 = one3 + z
    Q_b7 = (one3 - t1 * (one3 + z)) * (z - t2)
    rps_b7, blk_b7 = laurent_rat_to_block_diagonal(P_b7, Q_b7, s=2)
    diag_b7 = extract_block_diagonal(rps_b7, blk_b7, [5, 5])
    for k1, k2 in itertools.product(range(6), repeat=2):
        require(diag_b7[(k1, k2)] == Fraction(comb(k1 + 1, k2 + 1)), f"B7 mismatch at {(k1,k2)}")
    print(f"[PASS] Test B7: Nonzero pole-clearing C(k1+1, k2+1) -> r={rps_b7.nvars}, blocks={blk_b7}, 36/36 exact.")

    # --- Test C: Direction (<=) Explicit Finite Binomial Sum Formula ---
    # C1: s=2, blocks=(2, 1), r=3, R = x0 / (1 - x0 - x1*x2 + 2*x0*x1*x2)
    m0_c1 = (1, 0, 0)
    dterms_c1 = [
        (Fraction(-1), (1, 0, 0)),
        (Fraction(-1), (0, 1, 1)),
        (Fraction(2),  (1, 1, 1)),
    ]
    P_c1 = Poly(3, {m0_c1: Fraction(1)})
    Q_c1 = Poly.const(3, 1)
    for c, m in dterms_c1:
        Q_c1 = Q_c1 + Poly(3, {m: c})
    rps_c1 = RatPowerSeries(P_c1, Q_c1)
    diag_c1 = extract_block_diagonal(rps_c1, (2, 1), [3, 3])
    for k1, k2 in itertools.product(range(4), repeat=2):
        bs_val = eval_explicit_binomial_sum(m0_c1, dterms_c1, (2, 1), (k1, k2))
        require(bs_val == diag_c1[(k1, k2)], f"C1 mismatch at {(k1,k2)}: {bs_val} != {diag_c1[(k1,k2)]}")
    print("[PASS] Test C1: (<=) Explicit binomial sum matches (2,1)-block-diagonal on 16/16 entries.")

    # C2: s=3, blocks=(2, 1, 1), r=4, R = x1 / (1 - x0*x1 - x2*x3 - x0*x2)
    m0_c2 = (0, 1, 0, 0)
    dterms_c2 = [
        (Fraction(-1), (1, 1, 0, 0)),
        (Fraction(-1), (0, 0, 1, 1)),
        (Fraction(-1), (1, 0, 1, 0)),
    ]
    P_c2 = Poly(4, {m0_c2: Fraction(1)})
    Q_c2 = Poly.const(4, 1)
    for c, m in dterms_c2:
        Q_c2 = Q_c2 + Poly(4, {m: c})
    rps_c2 = RatPowerSeries(P_c2, Q_c2)
    diag_c2 = extract_block_diagonal(rps_c2, (2, 1, 1), [2, 2, 2])
    for k1, k2, k3 in itertools.product(range(3), repeat=3):
        bs_val = eval_explicit_binomial_sum(m0_c2, dterms_c2, (2, 1, 1), (k1, k2, k3))
        require(bs_val == diag_c2[(k1, k2, k3)], f"C2 mismatch at {(k1,k2,k3)}: {bs_val} != {diag_c2[(k1,k2,k3)]}")
    print("[PASS] Test C2: (<=) Explicit binomial sum matches (2,1,1)-block-diagonal on 27/27 entries.")

    # C3: Zero-size block edge case: s=2, blocks=(1, 0), r=1, R = 1 / (1 - 3*x0)
    m0_c3 = (0,)
    dterms_c3 = [(Fraction(-3), (1,))]
    rps_c3 = RatPowerSeries(Poly.const(1, 1), Poly.const(1, 1) - Poly.var(1, 0).scale(3))
    diag_c3 = extract_block_diagonal(rps_c3, (1, 0), [4, 3])
    for k1, k2 in itertools.product(range(5), range(4)):
        bs_val = eval_explicit_binomial_sum(m0_c3, dterms_c3, (1, 0), (k1, k2))
        require(bs_val == diag_c3[(k1, k2)] == Fraction(3 ** k1), f"C3 mismatch at {(k1,k2)}")
    print("[PASS] Test C3: (<=) Zero-block edge case (1,0) verified on 20/20 entries.")

    # --- Test D: Positive Characteristic (p = 2, 3, 5) ---
    for p in (2, 3, 5):
        n_chk = verify_splitting_mod_p(p)
        print(f"[PASS] Test D (char {p}): {p}-way Rational Variable Splitting exact over F_{p} ({n_chk} monomials).")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    run_all_tests()
