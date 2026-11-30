r"""Verifier for Grinberg-Lafreniere Conjecture 15.8 (Algebraic Combinatorics 7(2) 2024, alco.346).

Claim: for every n >= 2,
    S(n) := sum_{i=2}^n 1 / (i (H_n - H_{i-1}))  >=  log n + log log n,
equivalently E(tau) = n S(n) >= n log n + n log log n.

Checks (stdlib only):
 [1] 2 <= n <= 24: exact rational S(n) and the certificates q1 >= log n, q2 >= log q1
     used in the Lean file, each certified by x <= (1 + q/256)^256 <= exp(q).
     S(2) = 1 > 2 log 2 - 1 >= log 2 + log log 2 is checked separately.
 [2] tail constants: 25 <= (1 + (13/4)/256)^256, e^3 < 2.7182818286^3 < 25,
     and the margin (1/4 - 13/100) * 3 - 3/8 + 13/200 = 1/20 > 0.
 [3] exact identities sum_{i=3}^m 1/(i(i-1)) = 1/2 - 1/m and
     sum_{i=3}^m 1/(i-1) = sum_{i=3}^m 1/(m+2-i) = H_m - 1 - 1/m for 2 <= m <= 60.
 [4] float checks of every inequality of the proof chain for 25 <= n <= 3000,
     and of the core and per-term lemmas on random inputs.
"""
from fractions import Fraction as F
import math
import random
import sys

K = 256
N0 = 25
CERTS = {  # n: (q1, q2), same table as finite_range in the Lean file
    3: ("111/100", "11/100"), 4: ("7/5", "17/50"), 5: ("81/50", "49/100"),
    6: ("9/5", "59/100"), 7: ("49/25", "17/25"), 8: ("209/100", "37/50"),
    9: ("221/100", "4/5"), 10: ("58/25", "17/20"), 11: ("241/100", "89/100"),
    12: ("5/2", "23/25"), 13: ("129/50", "19/20"), 14: ("133/50", "99/100"),
    15: ("273/100", "101/100"), 16: ("279/100", "103/100"), 17: ("57/20", "21/20"),
    18: ("291/100", "27/25"), 19: ("297/100", "11/10"), 20: ("151/50", "111/100"),
    21: ("307/100", "113/100"), 22: ("311/100", "57/50"), 23: ("79/25", "29/25"),
    24: ("16/5", "117/100"),
}


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def harmonic(k):
    return sum((F(1, j) for j in range(1, k + 1)), F(0))


def S_exact(n):
    hn = harmonic(n)
    return sum((1 / (i * (hn - harmonic(i - 1))) for i in range(2, n + 1)), F(0))


def exp_lower(q):
    """(1 + q/K)^K <= exp(q) for q >= 0, from exp(t) >= 1 + t."""
    return (1 + q / K) ** K


# [1] finite range
require(S_exact(2) == 1, "S(2) = 1")
require(2 * 0.6931471808 - 1 < 1, "n = 2")      # log 2 < 0.6931471808 (Mathlib log_two_lt_d9)
worst = None
for n in range(3, N0):
    q1, q2 = (F(c) for c in CERTS[n])
    require(q1 >= 0 and q2 >= 0, f"nonnegative certificates n={n}")
    require(F(n) <= exp_lower(q1), f"log n <= q1, n={n}")
    require(q1 <= exp_lower(q2), f"log q1 <= q2, n={n}")
    gap = S_exact(n) - q1 - q2
    require(gap > 0, f"S(n) > q1 + q2, n={n}")
    worst = gap if worst is None or gap < worst else worst
require(set(CERTS) == set(range(3, N0)), "certificate table covers 3..24")
print(f"[1] 2 <= n <= 24: S(n) > certified bound on log n + log log n; min gap {float(worst):.4f}")

# [2] tail constants
require(F(N0) <= exp_lower(F(13, 4)), "log 25 <= 13/4")
require(F(27182818286, 10 ** 10) ** 3 < 25, "e^3 < 25")
margin = (F(1, 4) - F(13, 100)) * 3 - F(3, 8) + F(13, 200)
require(margin == F(1, 20), "tail margin")
require(F(13, 4) / N0 == F(13, 100), "log 25 / 25 <= 13/100")
print(f"[2] tail n >= 25: log n >= 3, log n / n <= 13/100, margin {margin}")

# [3] exact finite-sum identities used in T_bound
for m in range(2, 61):
    s1 = sum((F(1, i * (i - 1)) for i in range(3, m + 1)), F(0))
    s2 = sum((F(1, i - 1) for i in range(3, m + 1)), F(0))
    s3 = sum((F(1, m + 2 - i) for i in range(3, m + 1)), F(0))
    require(s1 == F(1, 2) - F(1, m), f"sum1 m={m}")
    require(s2 == harmonic(m) - 1 - F(1, m), f"sum2 m={m}")
    require(s3 == s2, f"sum3 m={m}")
print("[3] sum identities exact for 2 <= m <= 60")


# [4] float checks of the proof chain
def chain(n):
    m = n - 1
    h = [0.0] * (n + 1)
    for k in range(1, n + 1):
        h[k] = h[k - 1] + 1.0 / k
    x = [0.0] * (n + 2)
    for i in range(2, n + 1):
        x[i] = h[n] - h[i - 1]
        require(x[i] * n >= n + 1 - i - 1e-9, f"x_lower n={n} i={i}")
    s = sum(1 / (i * x[i]) for i in range(2, n + 1))
    a, L = h[n] - 1, math.log(n)
    T = sum(1 / x[i] / (i * (i - 1)) for i in range(3, m + 1))
    require(T <= 0.5 - 1 / m + 2 * a / n + 1e-12, f"T_bound n={n}")
    abel = math.log(a) + L - (1 + 1 / m - 1 / a / 2 + T) / 2
    require(abel <= s - 1 + 1e-12, f"abel_bound n={n}")
    require(L - 0.5 <= a <= L, f"harmonic bounds n={n}")
    require(L >= 3 and L / n <= 0.13, f"tail facts n={n}")
    require(1.25 - L / a + 1 / a / 4 - a / n >= 0, f"combine n={n}")
    require(s >= L + math.log(L), f"conjecture n={n}")


for n in range(N0, 3001):
    chain(n)
rng = random.Random(1)
for _ in range(10000):
    t = rng.uniform(0, 0.999)
    require(-math.log(1 - t) <= t + t * t / (2 * (1 - t)) + 1e-12, "core_log_bound")
    N = rng.uniform(2, 100)
    i = rng.uniform(1 + 1e-3, N + 1 - 1e-3)
    z = (N + 1 - i) / N * rng.uniform(1, 3)
    lhs = 1 / z / (i * (i - 1))
    rhs = 1 / (i * (i - 1)) + 1 / N / (i - 1) + 1 / N / (N + 1 - i)
    require(lhs <= rhs * (1 + 1e-12), "term_bound")
print("[4] proof-chain inequalities hold for 25 <= n <= 3000; lemmas on 10^4 random inputs")
print("ALL CHECKS PASSED")
