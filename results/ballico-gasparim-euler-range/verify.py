"""
Computational verifier for Question 19 of Ballico-Gasparim-Rubilar,
Proyecciones 41 (2022), 405-437 (arXiv:2106.06434).

Verifies:
  1. Line-bundle identities and discrete convexity lemmas (Lemma 4.2).
  2. Exact positive-tail width intervals W_k(a, b) (Lemma 6.1).
  3. Exact closed-form realizable region R(k, j) vs. balancing-sequence DP
     across all 1 <= k <= 8, 1 <= j <= 22 (Theorem 1 & Theorem 2).
  4. Independent holomorphic Cech block-matrix engine M_p over Q (Theorem 5):
     - BGK (2009) benchmark bundles (generic p = z*u and Z_3 footnote bundle).
     - Complete explicit polynomial witnesses for R(1, 3), R(2, 4), R(3, 6).
     - Explicit non-split counterexamples to Ballico-Gasparim (2003)
       Proposition 0.4(iii) => (i) and Theorem 0.2 on Z_1.
     - Randomized sparse & dense canonical polynomials across Z_1, Z_2, Z_3
       confirming every computed (w, h) lies in Theorem 2's R(k, j).
  5. Exact unfixed-j realizable set R_all(k) (Theorem 3) and zero chi-gaps /
     exact instanton charge spectrum on Z_k (Theorem 4).
  6. The forms used in the Lean file: sum definitions of w_k, h_k, the
     reflection h_k(O(t)) = w_k(O(k-2-t)), the doubled closed form of H_max,
     and the realizable set from a general state (S + c + 1, -c - 1).

Python standard library only; every check raises RuntimeError on failure.
"""

from fractions import Fraction
from functools import lru_cache
import random


def check(condition, message):
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


# ---------------------------------------------------------------------------
# 1. Exact line-bundle invariants and closed-form envelopes (Lemma 4.2, Thm 2)
# ---------------------------------------------------------------------------

def w_line(k, d):
    if d < 0:
        return 0
    q = d // k
    return (d + 1) * q - k * q * (q + 1) // 2


def h_line(k, d):
    if d >= -1:
        return 0
    m = -d
    n1 = (m - 2) // k
    return (m - 1) * (n1 + 1) - k * n1 * (n1 + 1) // 2


def g_bal(k, s):
    return w_line(k, (s + 1) // 2) + w_line(k, s // 2)


def w_min_envelope(k, j, h):
    if j == 0:
        return 0
    m = 1
    while m * (j - 1) - k * m * (m - 1) // 2 < h:
        m += 1
    return g_bal(k, m * k)


def w_max_envelope(k, j, h):
    if j == 0:
        return 0
    delta = h - (j - 1)
    d_best = 0
    for d in range(0, j + 1):
        if h_line(k, k - d) <= delta:
            d_best = d
    return w_line(k, d_best)


def R_formula(k, j):
    if j == 0:
        return frozenset([(0, 0)])
    h_lo = j - 1
    h_hi = h_line(k, -j)
    out = set()
    for h in range(h_lo, h_hi + 1):
        w_lo = w_min_envelope(k, j, h)
        w_hi = w_max_envelope(k, j, h)
        for w in range(w_lo, w_hi + 1):
            out.add((w, h))
    return frozenset(out)


# ---------------------------------------------------------------------------
# 2. Exact balancing-sequence DP (Theorem 1)
# ---------------------------------------------------------------------------

def R_balancing_dp(k, j):
    @lru_cache(maxsize=None)
    def dp(a, b):
        if a - b <= k - 1:
            return frozenset([(w_line(k, a) + w_line(k, b),
                               h_line(k, a) + h_line(k, b))])
        s = a + b + k
        dh = max(-b - 1, 0)
        dw = -max(b + 1, 0)
        out = set()
        for b2 in range(b + k, s // 2 + 1):
            a2 = s - b2
            if a2 <= a:
                for w2, h2 in dp(a2, b2):
                    out.add((w2 + dw, h2 + dh))
        return frozenset(out)
    return dp(j, -j)


def W_tail_dp(k, a, b):
    @lru_cache(maxsize=None)
    def dp(x, y):
        if x - y <= k - 1:
            return frozenset([w_line(k, x) + w_line(k, y)])
        s = x + y + k
        dw = -max(y + 1, 0)
        out = set()
        for y2 in range(y + k, s // 2 + 1):
            x2 = s - y2
            if x2 <= x:
                for w2 in dp(x2, y2):
                    out.add(w2 + dw)
        return frozenset(out)
    return dp(a, b)


# ---------------------------------------------------------------------------
# 3. Independent Holomorphic Cech Block-Matrix Engine over Q (Theorem 5)
# ---------------------------------------------------------------------------

def rank_exact_Q(mat):
    if not mat or not mat[0]:
        return 0
    rows = [row[:] for row in mat]
    m = len(rows)
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        lv = rows[r][c]
        rows[r] = [x / lv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [rows[i][col] - factor * rows[r][col]
                           for col in range(n)]
        r += 1
    return r


def cech_wh(k, j, p_terms):
    """
    Compute (w_k(E(j, p)), h_k(E(j, p))) exactly over Q via Theorem 5.
    p_terms: list of (r, s, coeff) for p(z, u) = sum coeff * z^s * u^r.
    Validates canonical bounds 1 <= r <= (2j-2)//k, kr - j + 1 <= s <= j - 1.
    """
    max_r = (2 * j - 2) // k if j >= 1 else 0
    for rp, sp, _ in p_terms:
        check(1 <= rp <= max_r, f"Invalid u-exponent r={rp} for k={k}, j={j}")
        check(k * rp - j + 1 <= sp <= j - 1,
              f"Invalid z-exponent s={sp} for r={rp}, k={k}, j={j}")

    n1 = (j - 2) // k if j >= 2 else -1
    n2 = j // k
    H_plus = [(r, s) for r in range(0, n1 + 1)
              for s in range(k * r - j + 1, 0)]
    V_minus = [(r, s) for r in range(-n2, 0)
               for s in range(0, k * r + j + 1)]
    V_plus = ([(r, s) for r in range(0, n1)
               for s in range(0, k * r + j + 1)]
              if n1 >= 1 else [])

    H_minus_set = set()
    for rb, sb in V_minus:
        for rp, sp, _ in p_terms:
            r_out = rb + rp
            s_out = sb + sp - j
            if r_out < 0 and k * r_out - j + 1 <= s_out <= -1:
                H_minus_set.add((r_out, s_out))
    H_minus = sorted(H_minus_set)

    idx_Hp = {key: i for i, key in enumerate(H_plus)}
    idx_Hm = {key: i for i, key in enumerate(H_minus)}

    def build_mat(domain, codom_idx):
        M = [[Fraction(0)] * len(domain) for _ in range(len(codom_idx))]
        for col, (rb, sb) in enumerate(domain):
            for rp, sp, coeff in p_terms:
                key = (rb + rp, sb + sp - j)
                if key in codom_idx:
                    M[codom_idx[key]][col] += Fraction(coeff)
        return M

    C = build_mat(V_plus, idx_Hp)
    A = build_mat(V_minus, idx_Hm)
    B = build_mat(V_minus, idx_Hp)

    rC = rank_exact_Q(C)
    h = len(H_plus) - rC
    M_top = [row + [Fraction(0)] * len(V_plus) for row in A]
    M_bot = [B[i] + C[i] for i in range(len(H_plus))]
    rM = rank_exact_Q(M_top + M_bot)
    w = len(V_minus) + rC - rM
    return w, h


# ---------------------------------------------------------------------------
# 4. Run all verification suites
# ---------------------------------------------------------------------------

def verify_lemma_4_2():
    for k in range(1, 26):
        acc = 0
        for d in range(0, 121):
            if d >= 1:
                acc += d // k
            check(w_line(k, d) == acc, f"Lemma 4.2(1) failed at k={k}, d={d}")
            check(w_line(k, d + k) - w_line(k, d) == d + 1,
                  f"Lemma 4.2(2) failed at k={k}, d={d}")
            if d >= 1:
                check(h_line(k, -d) == (d - 1) + h_line(k, k - d),
                      f"Lemma 4.2(4) failed at k={k}, d={d}")
        for s in range(k, 201):
            lhs = g_bal(k, s + k) - g_bal(k, s)
            rhs = (s - k) // 2 + 1
            check(lhs >= rhs,
                  f"Lemma 4.2(5) failed at k={k}, s={s}: {lhs} < {rhs}")
        for m in range(1, 41):
            check(g_bal(k, (m + 1) * k) <= w_line(k, m * k) + 1,
                  f"Lemma 4.2(6) failed at k={k}, m={m}")
    print("[PASS] Suite 1: Lemma 4.2 identities & convexity inequalities (1<=k<=25)")


def verify_lemma_6_1():
    checked = 0
    for k in range(1, 7):
        for b in range(-1, 13):
            for a in range(b, 19):
                if a + b < 0:
                    continue
                actual = W_tail_dp(k, a, b)
                if a - b <= k - 1:
                    expected = frozenset([w_line(k, a) + w_line(k, b)])
                else:
                    lo = g_bal(k, a + b + k) - max(b + 1, 0)
                    hi = w_line(k, a) + w_line(k, b)
                    expected = frozenset(range(lo, hi + 1))
                check(actual == expected,
                      f"Lemma 6.1 failed at k={k}, (a,b)=({a},{b})")
                checked += 1
    print(f"[PASS] Suite 2: Lemma 6.1 exact positive-tail intervals ({checked} cases)")


def verify_theorems_1_2_3_4():
    # Exact R(k, j) match + rectangle threshold + zero chi-gaps across 1<=k<=8, 1<=j<=22
    total_kj = 0
    for k in range(1, 9):
        wmin_global = 1 if k == 1 else 0
        for j in range(1, 23):
            R_dp = R_balancing_dp(k, j)
            R_th = R_formula(k, j)
            check(R_dp == R_th, f"Theorem 2 mismatch at k={k}, j={j}")

            # Verify rectangle threshold (Theorem 3(1))
            h_lo = j - 1
            h_hi = h_line(k, -j)
            w_hi = w_line(k, j)
            w_lo = 0 if (j == 1 and k >= 2) else wmin_global
            rect = frozenset((w, h) for w in range(w_lo, w_hi + 1)
                             for h in range(h_lo, h_hi + 1))
            if j <= k + 1:
                check(R_dp == rect,
                      f"Rectangle should be full for k={k}, j={j} <= k+1")
            else:
                check(R_dp < rect,
                      f"Rectangle should be strict subset for k={k}, j={j} >= k+2")
                check((w_hi, h_lo) not in R_dp,
                      f"Corner (w_max, j-1) must be missing for k={k}, j={j}")
                check((w_lo, h_hi) not in R_dp,
                      f"Corner (w_min, h_max) must be missing for k={k}, j={j}")
                # Check maximal height attained by a non-split width < w_hi
                w_at_hhi = [w for w, h in R_dp if h == h_hi]
                check(min(w_at_hhi) < w_hi,
                      f"Non-split bundle must attain h_max for k={k}, j={j}")

            # Verify zero chi-gaps (Theorem 4(1))
            chis = set(w + h for w, h in R_dp)
            chi_min = 0 if (j == 1 and k >= 2) else (j if k == 1 else j - 1)
            chi_max = w_hi + h_hi
            check(chis == set(range(chi_min, chi_max + 1)),
                  f"Theorem 4(1) chi-gap at k={k}, j={j}")
            total_kj += 1

    print(f"[PASS] Suite 3: Theorems 1, 2, 3(1), 4(1) exact DP vs closed-form ({total_kj} (k,j) pairs)")

    # Verify Theorem 3(3): unfixed-j spectrum R_all(k) for 1<=k<=8, 0<=h<=40
    for k in range(1, 9):
        for h in range(0, 41):
            ws = set()
            if h == 0:
                ws.add(0)
            for j in range(1, h + 2):
                if j - 1 <= h <= h_line(k, -j):
                    for w in range(w_min_envelope(k, j, h), w_max_envelope(k, j, h) + 1):
                        ws.add(w)
            D = 0
            while h_line(k, -(D + 1)) <= h:
                D += 1
            if h == 0:
                expected = set(range(0, w_line(k, 1) + 1))
            else:
                w_lo = 1 if k == 1 else 0
                expected = set(range(w_lo, w_line(k, D) + 1))
            check(ws == expected, f"Theorem 3(3) R_all mismatch at k={k}, h={h}")
    # Specific forbidden unfixed-j examples cited in Theorem 3(3)
    check((4, 1) not in set((w, 1) for w in range(1, w_line(1, 2) + 1)),
          "Z_1 (4, 1) should be unrealizable")
    check((2, 1) not in set((w, 1) for w in range(0, w_line(2, 2) + 1)),
          "Z_2 (2, 1) should be unrealizable")
    print("[PASS] Suite 4: Theorem 3(3) exact unfixed-j spectrum R_all(k) (1<=k<=8, 0<=h<=40)")

    # Verify Theorem 4(2): exact instanton charge spectrum on Z_k (2<=k<=12)
    for k in range(2, 13):
        charges = {0}
        for n in range(1, 10):
            j = n * k
            for w, h in R_formula(k, j):
                charges.add(w + h)
        upper = 9 * 9 * k
        expected = {0, k - 1, k} | set(range(2 * k - 1, upper + 1))
        check(charges == expected, f"Theorem 4(2) instanton spectrum mismatch at k={k}")
        gaps = sorted(set(range(0, upper + 1)) - charges)
        expected_gaps = list(range(1, k - 1)) + list(range(k + 1, 2 * k - 1))
        check(gaps == expected_gaps, f"Theorem 4(2) instanton gaps mismatch at k={k}")
    print("[PASS] Suite 5: Theorem 4(2) exact instanton charge spectrum (2<=k<=12)")


def verify_cech_block_matrix_and_witnesses():
    # 5a. BGK (2009) generic bundles p(z, u) = z*u
    for k in range(1, 6):
        for j in range(max(k, 2), 9):
            w, h = cech_wh(k, j, [(1, 1, 1)])
            exp_w = 1 if k == 1 else 0
            exp_h = j - 1
            check((w, h) == (exp_w, exp_h),
                  f"BGK generic p=z*u failed at k={k}, j={j}: got {(w,h)}")

    # 5b. BGK (2009) footnote bundle on Z_3, j=6: p = z^{-1}u + z^4 u^2 -> chi = 7
    w, h = cech_wh(3, 6, [(1, -1, 1), (2, 4, 1)])
    check((w, h) == (2, 5) and w + h == 7,
          f"BGK Z_3 footnote bundle failed: got {(w, h)}")

    # 5c. Explicit polynomial witnesses covering ALL of R(1,3), R(2,4), R(3,6)
    witness_tables = {
        (1, 3): {
            (1, 2): [(1, 0, 1)],
            (2, 2): [(1, -1, 1), (2, 2, 1)],
            (3, 2): [(1, -1, 1)],
            (2, 3): [(2, 1, 1)],
            (3, 3): [(2, 0, 1)],
            (4, 3): [(3, 1, 1)],
            (5, 3): [(4, 2, 1)],
            (6, 3): [],
        },
        (2, 4): {
            (0, 3): [(1, 1, 1)],
            (1, 3): [(1, 0, 1)],
            (2, 3): [(1, -1, 1)],
            (2, 4): [(2, 1, 1)],
            (3, 4): [(3, 3, 1)],
            (4, 4): [],
        },
        (3, 6): {
            (0, 5): [(1, 1, 1)],
            (1, 5): [(1, 0, 1)],
            (2, 5): [(1, -1, 1)],
            (2, 6): [(1, -2, 1), (2, 3, 1)],
            (3, 6): [(1, -2, 1)],
            (2, 7): [(2, 2, 1)],
            (3, 7): [(2, 1, 1)],
            (4, 7): [(3, 4, 1)],
            (5, 7): [],
        },
    }
    for (k, j), table in witness_tables.items():
        R_expected = R_formula(k, j)
        check(set(table.keys()) == set(R_expected),
              f"Witness table key mismatch for (k,j)=({k},{j})")
        for target_wh, p_terms in table.items():
            got = cech_wh(k, j, p_terms)
            check(got == target_wh,
                  f"Witness failed for k={k}, j={j}: p={p_terms} gave {got}, expected {target_wh}")

    # Explicit verification of BG (2003) Proposition 0.4(iii)=>(i) refutation on Z_1, j=3
    for p_terms, exp_w in [([(2, 1, 1)], 2), ([(2, 0, 1)], 3),
                           ([(3, 1, 1)], 4), ([(4, 2, 1)], 5)]:
        w, h = cech_wh(1, 3, p_terms)
        check(h == 3 and w == exp_w and w < 6,
              f"BG 2003 Prop 0.4 refutation witness failed: {p_terms} -> {(w,h)}")

    # 5d. Randomized canonical polynomials cross-check against Theorem 2
    rng = random.Random(20260401)
    trials = 0
    for k, j in [(1, 3), (1, 4), (2, 4), (2, 5), (3, 5), (3, 6)]:
        R_valid = R_formula(k, j)
        exps = [(r, s) for r in range(1, (2 * j - 2) // k + 1)
                for s in range(k * r - j + 1, j)]
        for _ in range(250):
            cnt = rng.randint(0, len(exps))
            chosen = rng.sample(exps, cnt)
            pts = [(r, s, rng.choice([-3, -2, -1, 1, 2, 3])) for r, s in chosen]
            wh = cech_wh(k, j, pts)
            check(wh in R_valid,
                  f"Cech result {wh} outside R({k},{j}) for p={pts}")
            trials += 1

    print(f"[PASS] Suite 6: Theorem 5 Cech block-matrix verification (witnesses + {trials} random polynomials)")


def verify_lean_forms():
    def fw_sum(k, d):
        return sum((u + 1) // k for u in range(max(d, 0)))

    def hl_sum(k, t):
        return sum(max(-t - 1 - r * k, 0) for r in range(max(-t, 0)))

    def hs(k, c, m):
        return sum(c - i * k for i in range(m))

    for k in range(1, 9):
        for d in range(-10, 60):
            check(fw_sum(k, d) == w_line(k, d), f"sum form of w_k at k={k}, d={d}")
            check(hl_sum(k, d) == h_line(k, d), f"sum form of h_k at k={k}, t={d}")
            check(hl_sum(k, d) == fw_sum(k, k - 2 - d), f"reflection at k={k}, t={d}")
        for c in range(-5, 30):
            for m in range(0, 12):
                check(2 * hs(k, c, m) == 2 * m * c - k * m * (m - 1),
                      f"H_max closed form at k={k}, c={c}, m={m}")
    # Realizable set from a general negative state (a, b) = (S + c + 1, -c - 1).
    states = 0
    for k in range(1, 5):
        for S in range(0, 3 * k + 1):
            for c in range(0, 11):
                a, b = S + c + 1, -c - 1

                @lru_cache(maxsize=None)
                def dp(x, y):
                    if x - y <= k - 1:
                        return frozenset([(w_line(k, x) + w_line(k, y),
                                           h_line(k, x) + h_line(k, y))])
                    out = set()
                    s = x + y + k
                    for y2 in range(y + k, s // 2 + 1):
                        for w2, h2 in dp(s - y2, y2):
                            out.add((w2 - max(y + 1, 0), h2 + max(-y - 1, 0)))
                    return frozenset(out)

                got = set(dp(a, b))
                expect = set()
                for h in range(0, h_line(k, b) + 2):
                    for w in range(0, w_line(k, a) + 2):
                        low = any(h <= hs(k, c, m) and g_bal(k, S + m * k) <= w
                                  for m in range(1, c // k + 3))
                        up = any(c + h_line(k, S + k - d) <= h and w <= w_line(k, d)
                                 for d in range(0, a + 1))
                        if low and up:
                            expect.add((w, h))
                check(got == expect, f"general state k={k}, S={S}, c={c}")
                states += 1
    print(f"[PASS] Suite 7: Lean definitions and general-state characterization ({states} states)")


def main():
    verify_lemma_4_2()
    verify_lemma_6_1()
    verify_theorems_1_2_3_4()
    verify_cech_block_matrix_and_witnesses()
    verify_lean_forms()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
