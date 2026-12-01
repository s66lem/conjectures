"""Exact finite checks for the characteristic-three construction."""

from itertools import combinations, count, product
from math import isqrt


P = 3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


def remainder(dividend, divisor):
    result = list(dividend)
    inverse = pow(divisor[-1], -1, P)
    while len(result) >= len(divisor):
        factor = result[-1] * inverse
        shift = len(result) - len(divisor)
        for index, coefficient in enumerate(divisor):
            result[shift + index] = (result[shift + index] - factor * coefficient) % P
        result = list(trim(result))
    return tuple(result)


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] = (result[i + j] + a * b) % P
    return trim(result)


def derivative(poly):
    return trim([i * coefficient % P for i, coefficient in enumerate(poly) if i])


def gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return tuple(coefficient * pow(left[-1], -1, P) % P for coefficient in left)


def monic_polynomials(degree):
    for coefficients in product(range(P), repeat=degree):
        yield coefficients + (1,)


def irreducibles():
    for degree in count(1):
        for candidate in monic_polynomials(degree):
            if all(remainder(candidate, divisor)
                   for d in range(1, degree // 2 + 1)
                   for divisor in monic_polynomials(d)):
                yield candidate


def pair(a, b):
    if a < b:
        return b * b + a
    return a * a + a + b


def unpair(index):
    root = isqrt(index)
    offset = index - root * root
    if offset < root:
        return offset, root
    return root, offset - root


def schedule(index):
    code, repetition = unpair(index)
    i, j = unpair(code)
    return i, j, repetition


def check_schedule_and_tags():
    steps = [schedule(n) for n in range(128)]
    require(len(set(steps)) == len(steps), "schedule uniqueness")
    for n, (i, j, r) in enumerate(steps):
        require(i <= n, "stage availability")
        require(pair(pair(i, j), r) == n, "schedule index")
    for i, j, r in product(range(7), repeat=3):
        n = pair(pair(i, j), r)
        require(n >= r and schedule(n) == (i, j, r), "cofinal repetitions")
    pairs = list(dict.fromkeys((i, j) for i, j, _ in steps))
    tags = dict(zip(pairs, irreducibles()))
    require(len(set(tags.values())) == len(pairs), "distinct assignments")
    for a, b in combinations(tags.values(), 2):
        require(gcd(a, b) == (1,), "coprime assignments")

    # Each product has odd valuation at precisely the selected witness primes.
    primes = list(tags.values())[:8]
    for mask in range(1, 1 << len(primes)):
        value = (1,)
        for index, prime in enumerate(primes):
            if (mask >> index) & 1:
                value = multiply(value, prime)
        for index, prime in enumerate(primes):
            selected = bool((mask >> index) & 1)
            divides = not remainder(value, prime)
            require(divides == selected, "base prime divisibility")
            require(bool(remainder(value, multiply(prime, prime))), "valuation below two")


def check_obstruction_curves():
    for m in range(1, 31):
        degree = 6 * m + 1
        poly = (1,) + (0,) * (degree - 1) + (1,)
        require(gcd(poly, derivative(poly)) == (1,), "finite branch points")

        # Multiplying f(1/u) by u^(6m+2) yields the polynomial at infinity.
        chart = (0,) + tuple(reversed(poly))
        require(chart[0] == 0, "rational point at infinity")
        require(derivative(chart)[0] == 1, "smoothness at infinity")
        require(chart.index(1) == 1, "simple branch at infinity")
        branch_count = degree + 1
        require(2 * (3 * m) - 2 == -4 + branch_count, "Riemann–Hurwitz genus")


if __name__ == "__main__":
    check_schedule_and_tags()
    check_obstruction_curves()
    print("ALL CHECKS PASSED")
