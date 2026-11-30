"""Exact arithmetic checks accompanying the proof for Atanassov's cyclic inequality."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cyclic_sum(values):
    successors = values[1:] + values[:1]
    return sum(Q(1) / (a * (1 + b)) for a, b in zip(values, successors))


def check_inequality(values):
    left = (1 + prod(values)) * cyclic_sum(values)
    require(left >= len(values), f"Failed for {values}: {left}")


def check_large():
    for n in (3, 4, 5):
        for values in product((1, Q(3, 2), 4), repeat=n):
            denominators = sum(
                a * (1 + b) for a, b in zip(values, values[1:] + values[:1])
            )
            require(denominators <= n * (1 + prod(values)), "Sum bound")
            check_inequality(values)
    witness = (1, 3, 2, 4)
    require(witness != tuple(sorted(witness, reverse=True)), "Ordering witness")
    check_inequality(witness)


def check_small():
    for a, b in product((Q(1, 7), Q(1, 2), Q(1), Q(2), Q(7)), repeat=2):
        difference = cyclic_sum((a, b)) - 2 / (1 + a*b)
        exact = (1 - a*b) * (a + b) / (a*b * (1+a) * (1+b) * (1+a*b))
        require(difference == exact and (difference >= 0) == (a*b <= 1),
                "Two-entry factorization")

    for n in (3, 4, 5):
        for values in product((Q(1, 3), Q(1, 2), Q(1)), repeat=n):
            if sum(Q(1) / a for a in values) >= 2*n:
                check_inequality(values)
    witness = (Q(1, 2),) * 4
    require(sum(Q(1) / a for a in witness) == 2 * len(witness), "Reciprocal threshold")
    require(witness[2] > Q(1, 3) and witness[3] > Q(1, 4), "Cap witness")
    check_inequality(witness)


def check_mixed():
    def term(i):
        return Q(i * (i + 1), i + 2)

    bound = sum(map(term, range(1, 5)))
    require(bound == Q(79, 10) and bound + term(5) > 10, "Prefix bounds")
    require(8 - bound == Q(1, 10), "Fifth summand bound")
    require(prod(2*i for i in range(1, 5)) == 384, "First four factors")
    require(all(term(i) + Q(1, 10) <= i for i in range(1, 5)), "Individual bounds")
    certificate = (1 + Q(9, 384)) * bound
    require(certificate == Q(10349, 1280) and certificate > 8, "Mixed bound")
    # For k = 6 + t the numerator of b_k - 2 is t^2 + 11t + 26.
    for t in range(3):
        k = 6 + t
        require((term(k) - 2) * (k + 2) == t*t + 11*t + 26,
                "Induction polynomial")

    for k in (5, 6, 7):
        for n in range(k + 1, 2*k - 1):
            for scales in ((1,) * k, tuple((i % 3) + 1 for i in range(k))):
                prefix = tuple(Q(1, i * scale) for i, scale in enumerate(scales, 1))
                for tail in product((1, 2, 53), repeat=n-k):
                    check_inequality(prefix + tail)
            if k >= 6:
                check_inequality(prefix + (Q(1, 100),) * (n-k))

    witness = tuple(Q(1, i) for i in range(1, 6)) + (1, 1, 1)
    require(all(a == Q(1, i) for i, a in enumerate(witness[:5], 1))
            and all(a >= 1 for a in witness[5:]), "Mixed witness hypotheses")
    require(prod(witness[:4]) * prod(witness[5:7]) == Q(1, 24),
            "Mixed product witness")
    check_inequality(witness)


if __name__ == "__main__":
    check_large()
    check_small()
    check_mixed()
    print("ALL CHECKS PASSED")

