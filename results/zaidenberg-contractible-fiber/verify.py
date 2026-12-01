"""Exact algebraic checks for p = x^2 y + z^2 + t^3 + x(1 + t) (Zaidenberg, Question 2.2)."""

from collections import defaultdict
from fractions import Fraction


VARIABLES = "xyztcsuv"


def monomial(coefficient=1, **powers):
    exponents = tuple(powers.get(name, 0) for name in VARIABLES)
    return {exponents: Fraction(coefficient)} if coefficient else {}


def add(*polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] += coefficient
    return {exponent: value for exponent, value in result.items() if value}


def multiply(*polynomials):
    result = monomial()
    for polynomial in polynomials:
        product = defaultdict(Fraction)
        for left, a in result.items():
            for right, b in polynomial.items():
                product[tuple(i + j for i, j in zip(left, right))] += a * b
        result = {exponent: value for exponent, value in product.items() if value}
    return result


def power(polynomial, degree):
    return multiply(*(polynomial for _ in range(degree)))


def substitute(polynomial, **replacements):
    pieces = []
    for exponent, coefficient in polynomial.items():
        factors = [monomial(coefficient)]
        for name, degree in zip(VARIABLES, exponent):
            if name in replacements:
                factors.append(power(replacements[name], degree))
            else:
                factors.append(monomial(**{name: degree}))
        pieces.append(multiply(*factors))
    return add(*pieces)


def derivative(polynomial, name):
    index = VARIABLES.index(name)
    partial = {}
    for exponent, coefficient in polynomial.items():
        if exponent[index]:
            reduced = list(exponent)
            reduced[index] -= 1
            partial[tuple(reduced)] = coefficient * exponent[index]
    return partial


def coefficient(polynomial, name, degree):
    index = VARIABLES.index(name)
    return {
        exponent[:index] + (0,) + exponent[index + 1:]: value
        for exponent, value in polynomial.items()
        if exponent[index] == degree
    }


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def check_smoothness_and_cusp(polynomial):
    dx, dy, dz, dt = (derivative(polynomial, name) for name in "xyzt")
    require(dy == monomial(x=2), "y coefficient")
    require(dz == monomial(2, z=1), "z derivative")
    require(substitute(dt, x={}) == monomial(3, t=2), "t derivative on divisor")
    require(substitute(dx, x={}, z={}, t={}) == monomial(), "x derivative on cusp line")

    # A unit-ideal certificate that works simultaneously at every parameter.
    t4 = add(multiply(dt, add(monomial(3, t=2), monomial(-1, x=1))), dy)
    require(t4 == monomial(9, t=4), "fourth power of t is in gradient ideal")
    nonconstant = add(dx, monomial(-1))
    inverse = add(*(multiply(monomial((-1) ** k), power(nonconstant, k)) for k in range(5)))
    error = add(multiply(dx, inverse), monomial(-1))
    x_index, t_index = map(VARIABLES.index, "xt")
    require(
        error and all(exponents[x_index] >= 2 or exponents[t_index] >= 4 for exponents in error),
        "x derivative is a unit modulo x squared and t to the fourth",
    )

    curve = substitute(polynomial, x={})
    require(curve == add(monomial(z=2), monomial(t=3)), "exceptional curve equation")
    require(not substitute(curve, z=monomial(u=3), t=monomial(-1, u=2)), "cusp parametrization")
    require(
        multiply(monomial(-1), monomial(u=3)) == multiply(monomial(u=1), monomial(-1, u=2)),
        "cusp parameter recovered as -z/t",
    )
    squared_radius = add(monomial(u=6), monomial(u=4))
    require(
        derivative(squared_radius, "u") == add(monomial(6, u=5), monomial(4, u=3)),
        "cusp link has one radius and is transverse",
    )


def check_residue_and_scaling(polynomial):
    primitive = monomial(-1, z=1, x=-2)
    require(
        multiply(monomial(-1), derivative(primitive, "z")) == monomial(x=-2),
        "d of primitive has the stated coefficient in dx wedge dz wedge dt",
    )
    require(not derivative(primitive, "y"), "no dy term in d of primitive")

    velocity = add(monomial(Fraction(-1, 2), z=-1), monomial(Fraction(-1, 2), z=-1, t=1))
    lift = substitute(polynomial, y={}, z=add(monomial(z=1), multiply(monomial(x=1), velocity)))
    require(not coefficient(lift, "x", 1), "lift preserves level to first order")
    require(coefficient(lift, "x", 0) == substitute(polynomial, x={}), "lift starts on curve")
    eta = multiply(monomial(-1, x=-2), add(monomial(z=1), multiply(monomial(x=1), velocity)))
    residue = coefficient(eta, "x", -1)
    alpha = monomial(Fraction(1, 2), z=-1)
    beta = multiply(alpha, monomial(t=1))
    require(residue == add(alpha, beta), "Laurent residue in the normal coordinate")

    curve = substitute(polynomial, x={})
    scaled_curve = substitute(curve, z=monomial(s=3, z=1), t=monomial(s=2, t=1))
    require(scaled_curve == multiply(monomial(s=6), curve), "level scales by s to the sixth")
    scaled_residue = add(multiply(alpha, monomial(s=-1)), multiply(beta, monomial(s=1)))
    z_index, t_index = map(VARIABLES.index, "zt")
    pulled_back = add(*(
        multiply({exponents: value}, monomial(s=3 * exponents[z_index] + 2 * exponents[t_index] + 2))
        for exponents, value in residue.items()
    ))
    require(pulled_back == scaled_residue, "pullback of residue including differential weight")
    require(
        multiply(monomial(s=1), pulled_back) == add(alpha, multiply(monomial(s=2), beta)),
        "relative coordinate in the projective period line",
    )


def check_cubic():
    branch = add(monomial(t=3), monomial(-1, c=1))
    bezout = add(multiply(monomial(t=1), derivative(branch, "t")), multiply(monomial(-3), branch))
    require(bezout == monomial(3, c=1), "three distinct finite branch points for c nonzero")

    chart = add(monomial(v=1), monomial(u=3), monomial(-1, v=3))
    require(coefficient(derivative(chart, "v"), "v", 0) == monomial(), "smooth point at infinity")
    v_series = add(monomial(-1, u=3), monomial(-1, u=9))
    residual = substitute(chart, v=v_series)
    u_index = VARIABLES.index("u")
    require(min(exponent[u_index] for exponent in residual) == 15, "implicit Taylor expansion of v")
    require(
        coefficient(v_series, "u", 3) == monomial(-1),
        "t = u/v has a pole of order two, giving the fourth branch point",
    )

    # The alpha coefficient is (v - u v')/(2v), and beta multiplies it by u/v.
    numerator = add(v_series, multiply(monomial(-1, u=1), derivative(v_series, "u")))
    twice_v = multiply(monomial(2), v_series)
    require(
        min(exponent[u_index] for exponent in add(numerator, twice_v)) == 9,
        "alpha has constant coefficient -1 and no terms of degrees 1 to 5",
    )
    beta_numerator = multiply(monomial(u=1), numerator)
    beta_denominator = multiply(monomial(2), power(v_series, 2))
    remainder = add(beta_numerator, multiply(monomial(-1, u=-2), beta_denominator))
    require(
        coefficient(beta_denominator, "u", 6) == monomial(2)
        and min(exponent[u_index] for exponent in remainder) == 10,
        "beta has a double pole with coefficient 1 and zero residue",
    )


def check_extra(polynomial):
    dx, dy, dz, dt = (derivative(polynomial, name) for name in "xyzt")
    x, y, t = monomial(x=1), monomial(y=1), monomial(t=1)
    m = add(multiply(monomial(2), x, y), t)
    s_series = add(*(multiply(monomial((-1) ** k), power(m, k)) for k in range(5)))
    r = add(monomial(40, t=3, y=2), monomial(80, t=2, x=1, y=3),
            monomial(80, t=1, x=2, y=4), monomial(32, x=3, y=5))
    lin = add(t, monomial(10, x=1, y=1))
    combo = add(
        multiply(monomial(9), s_series, dx),
        multiply(add(multiply(monomial(-1), lin), multiply(monomial(-9), r)), dy),
        multiply(monomial(-1), lin, add(monomial(3, t=2), monomial(-1, x=1)), dt),
    )
    require(combo == monomial(9), "explicit unit-ideal certificate for the gradient ideal")
    require(not dz or dz == monomial(2, z=1), "z derivative")

    # alpha at infinity: (v - u v')/(2v) = -1/(1 - 3v^2) with v' = -3u^2/(1 - 3v^2)
    u, v = monomial(u=1), monomial(v=1)
    relation = add(v, power(u, 3), multiply(monomial(-1), power(v, 3)))
    lhs = add(multiply(v, add(monomial(), monomial(-3, v=2))), monomial(3, u=3), monomial(2, v=1))
    require(lhs == multiply(monomial(3), relation), "alpha coefficient at infinity")

    # small solutions of v - v^3 = w are unique: factorization used in chart_unique
    diff = add(u, multiply(monomial(-1), power(u, 3)), multiply(monomial(-1), v), power(v, 3))
    factor = multiply(add(u, multiply(monomial(-1), v)),
                      add(monomial(), monomial(-1, u=2), monomial(-1, u=1, v=1), monomial(-1, v=2)))
    require(diff == factor, "factorization of v1 - v1^3 - (v2 - v2^3)")

    # Weierstrass model Y^2 = X^3 + c: b2 = b4 = b8 = 0, b6 = 4c, Delta = -27 b6^2, c4 = 0
    b6 = monomial(4, c=1)
    require(multiply(monomial(-27), power(b6, 2)) == monomial(-432, c=2), "discriminant")
    weierstrass = add(monomial(z=2), multiply(monomial(-1), power(monomial(-1, t=1), 3)), monomial(-1, c=1))
    require(weierstrass == add(monomial(z=2), monomial(t=3), monomial(-1, c=1)), "Weierstrass model")


def main():
    polynomial = add(monomial(x=2, y=1), monomial(z=2), monomial(t=3), monomial(x=1), monomial(x=1, t=1))
    check_smoothness_and_cusp(polynomial)
    check_residue_and_scaling(polynomial)
    check_cubic()
    check_extra(polynomial)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
