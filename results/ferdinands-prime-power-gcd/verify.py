r"""Check the prime-power coefficient gcd in Z[A]/(A^N-v).

Run with python -O -W error verify.py. The gcds are computed by exact
integer multiplication. A separate binomial sum checks the recurrence.
"""

from math import comb, gcd


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def regime(p, difference):
    """Valuation truncated at 3, including v_p(0) = infinity."""
    if difference % p:
        return 0
    if difference % (p * p):
        return 1
    if difference % (p**3):
        return 2
    return 3


def exponent(p, k, t, n):
    N = p**k
    M = N // p
    if t == 0:
        return 0
    if t == 1:
        return n // N
    if p == 2 and t == 2:
        a, r = divmod(n, M)
        return a + (a % 6 == 0 or (a % 6 == 3 and r >= M // 2)) - 1
    return max(0, (n - M) // (N - M))


def coefficients(u, v, N, nmax):
    current = [1] + [0] * (N - 1)
    yield current
    for _ in range(nmax):
        previous = current
        current = [u * value for value in previous]
        current[0] += v * previous[-1]
        for j in range(1, N):
            current[j] += previous[j - 1]
        yield current


def binomial_coefficients(u, v, N, n):
    return [
        sum(comb(n, i) * u ** (n - i) * v ** (i // N) for i in range(j, n + 1, N))
        for j in range(N)
    ]


def main():
    grids = [
        (2, 1, 40, 200), (2, 2, 40, 200), (2, 3, 30, 200), (2, 4, 12, 140),
        (2, 5, 6, 80), (3, 1, 30, 200), (3, 2, 30, 200), (3, 3, 8, 100),
        (5, 1, 30, 150), (5, 2, 10, 100), (7, 1, 20, 120), (7, 2, 4, 60),
    ]
    cases = checks = 0
    for p, k, umax, vmax in grids:
        N = p**k
        seen = set()
        for u in range(1, umax):
            for v in range(1, vmax):
                if gcd(u, v) != 1:
                    continue
                t = regime(p, (-u) ** N - v)
                length = (7 if p == 2 and t == 2 else 5) * N + 7
                for n, c in enumerate(coefficients(u, v, N, length)):
                    expected = p ** exponent(p, k, t, n)
                    actual = gcd(*c)
                    if actual != expected:
                        require(False, f"{(p, k, u, v, n)} yielded {actual}, expected {expected}")
                    if u <= 2 and v <= 9 and n <= 2 * N:
                        require(c == binomial_coefficients(u, v, N, n), "binomial coefficients")
                    if p == 2 and t == 2 and n >= 3 * N:
                        require(
                            exponent(p, k, t, n) == exponent(p, k, t, n - 3 * N) + 6,
                            "period 3N",
                        )
                    checks += 1
                cases += 1
                seen.add(t)
        require(seen == {0, 1, 2, 3}, f"missing valuation regime for {(p, k)}: {seen}")

    for n in range(100):
        require(exponent(2, 1, 2, n) == n + (n % 3 == 0) - 1, "quadratic case")
    require(
        [exponent(2, 2, 2, n) for n in range(1, 13)] == [0, 0, 0, 1, 1, 2, 3, 3, 3, 4, 4, 6],
        "quartic example",
    )
    print(f"{checks:,} exact gcd checks across {cases:,} (p, k, u, v) cases")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
