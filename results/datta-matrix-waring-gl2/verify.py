r"""Standalone checks for the uniform form of Datta-Ghosh-Maji-Manik Question 1
(arXiv:2611.16651v1): for an odd prime p and k >= 1,

  every C in M_2(F_p) equals A X^k + B Y^k (X, Y in GL_2(F_p)) for all A, B in GL_2(F_p)
  <=> gcd(k, p - 1) = 1.

Checks (stdlib only, run with `python -O -W error verify.py`):
  [1] p in {3, 5, 7}: exhaustive over every k-th power set H_k with gcd(k, p-1) = 1
      (k modulo the exponent of GL_2(F_p)), every B up to conjugacy and scalars, every C.
  [2] Necessity: gcd(k, p-1) > 1, A = I, B = diag(g, 1), C = 0 has no solution (p <= 7).
  [3] Small-prime sets used in the Lean certificates: for p = 5, 7 the set T (scalar or two
      distinct eigenvalues in F_p) satisfies T + B T = M_2 for every B; for p = 3 the set
      {Z : Z^16 = 1} does, and it equals the set of cubes in GL_2(F_3).
  [4] Companion form h^{-1} B h = comp(tr B, det B) with the explicit h of PROOF.md, for every
      non-scalar B in M_2(F_p), p in {3, 5, 7, 11}.
  [5] The p >= 11 construction of PROOF.md (explicit D, parameter t avoiding at most 9 roots)
      on B = I and every companion matrix, p in {11, 13}, and on sampled C for p up to 31,
      with X^k + B Y^k = C checked for the resulting k-th roots.
"""
import random
import sys
from math import gcd


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


I2 = (1, 0, 0, 1)


def mul(X, Y, p):
    a, b, c, d = X
    e, f, g, h = Y
    return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)


def add(X, Y, p):
    return tuple((x + y) % p for x, y in zip(X, Y))


def sub(X, Y, p):
    return tuple((x - y) % p for x, y in zip(X, Y))


def scal(l, X, p):
    return tuple((l * x) % p for x in X)


def det(X, p):
    return (X[0] * X[3] - X[1] * X[2]) % p


def inv(X, p):
    a, b, c, d = X
    di = pow(det(X, p), p - 2, p)
    return ((d * di) % p, (-b * di) % p, (-c * di) % p, (a * di) % p)


def mpow(X, k, p):
    R = I2
    while k:
        if k & 1:
            R = mul(R, X, p)
        X = mul(X, X, p)
        k >>= 1
    return R


def allmat(p):
    return [(a, b, c, d) for a in range(p) for b in range(p) for c in range(p) for d in range(p)]


def gl2(p):
    return [X for X in allmat(p) if det(X, p)]


def comp(t, d, p):
    return (0, (-d) % p, 1, t % p)


def is_scalar(M):
    return M[1] == 0 and M[2] == 0 and M[0] == M[3]


def is_square(x, p):
    x %= p
    return x == 0 or pow(x, (p - 1) // 2, p) == 1


def in_T(M, p):
    if det(M, p) == 0:
        return False
    if is_scalar(M):
        return True
    disc = ((M[0] + M[3]) ** 2 - 4 * det(M, p)) % p
    return disc != 0 and is_square(disc, p)


def exponent(G, p):
    e = 1
    for X in G:
        Y, o = X, 1
        while Y != I2:
            Y, o = mul(Y, X, p), o + 1
        e = e * o // gcd(e, o)
    return e


def b_reps(p):
    """I and every companion matrix: each invertible B is lambda * g * rep * g^-1."""
    return [I2] + [comp(t, d, p) for t in range(p) for d in range(1, p)]


def covers(S, B, p, Ms):
    BS = [mul(B, N, p) for N in S]
    Sset = set(S)
    return all(any(sub(C, E, p) in Sset for E in BS) for C in Ms)


def check_small(p):
    G = gl2(p)
    e = exponent(G, p)
    Hs = {}
    for k in range(1, e + 1):
        if gcd(k, p - 1) == 1:
            Hs.setdefault(frozenset(mpow(X, k, p) for X in G), k)
    Ms = allmat(p)
    for H, k in Hs.items():
        for B in b_reps(p):
            require(covers(sorted(H), B, p, Ms), f"[1] p={p} k={k} B={B}")
    return e, len(Hs)


def check_necessity(p):
    G = gl2(p)
    e = exponent(G, p)
    g = next(x for x in range(2, p) if len({pow(x, i, p) for i in range(p - 1)}) == p - 1)
    negB = scal(p - 1, (g, 0, 0, 1), p)
    cnt = 0
    for k in range(1, e + 1):
        if gcd(k, p - 1) == 1:
            continue
        H = {mpow(X, k, p) for X in G}
        require(not any(mul(negB, Y, p) in H for Y in H), f"[2] p={p} k={k}")
        cnt += 1
    return cnt


def check_small_sets():
    Ms = {p: allmat(p) for p in (3, 5, 7)}
    for p in (5, 7):
        T = [M for M in gl2(p) if in_T(M, p)]
        for B in b_reps(p):
            require(covers(T, B, p, Ms[p]), f"[3] T + B T, p={p} B={B}")
    S16 = [M for M in gl2(3) if mpow(M, 16, 3) == I2]
    cubes = sorted({mpow(X, 3, 3) for X in gl2(3)})
    require(sorted(S16) == cubes, "[3] {Z^16 = 1} = cubes in GL_2(F_3)")
    for B in b_reps(3):
        require(covers(S16, B, 3, Ms[3]), f"[3] S16 + B S16, p=3 B={B}")
    T3 = [M for M in gl2(3) if in_T(M, 3)]
    fails = sum(not covers(T3, B, 3, [C]) for B in b_reps(3) for C in Ms[3])
    require(fails > 0, "[3] T alone should fail for p = 3")
    return len(S16), fails


def companion_h(B, p):
    a, b, c, d = B
    if c:
        return (1, a, 0, c)
    if b:
        return (0, b, 1, d)
    return (1, a, 1, d)


def check_companion(p):
    n = 0
    for B in allmat(p):
        if is_scalar(B):
            continue
        h = companion_h(B, p)
        require(det(h, p) != 0, f"[4] det h, p={p} B={B}")
        target = comp((B[0] + B[3]) % p, det(B, p), p)
        require(mul(B, h, p) == mul(h, target, p), f"[4] B h = h comp, p={p} B={B}")
        n += 1
    return n


def kth_root(M, p, u):
    """k-th root of M in T, via eigenvalues raised to u (u k = 1 mod p-1)."""
    if is_scalar(M):
        return scal(pow(M[0], u, p), I2, p)
    tr, dt = (M[0] + M[3]) % p, det(M, p)
    disc = (tr * tr - 4 * dt) % p
    s = next(x for x in range(p) if x * x % p == disc)
    i2 = pow(2, p - 2, p)
    l1, l2 = (tr + s) * i2 % p, (tr - s) * i2 % p
    cols = []
    for lam in (l1, l2):
        N = sub(M, scal(lam, I2, p), p)
        cols.append(((-N[1]) % p, N[0]) if (N[0] or N[1]) else ((-N[3]) % p, N[2]))
    P = (cols[0][0], cols[1][0], cols[0][1], cols[1][1])
    return mul(mul(P, (pow(l1, u, p), 0, 0, pow(l2, u, p)), p), inv(P, p), p)


def generic_D(B, p):
    """(D, e, s0) with B D = [[0, e], [1, 0]], e = s0^2, D in T (PROOF.md, Lemma 4)."""
    if B == I2:
        return (0, 1, 1, 0), 1, 1
    t, d = B[3], (-B[1]) % p
    e, s0 = (4, 2) if (d + 1) % p == 0 else (1, 1)
    di = pow(d, p - 2, p)
    return (1, t * e * di % p, 0, (-e * di) % p), e, s0


def generic_construct(B, C, p):
    """(N1, N2) in T x T with N1 + B N2 = C, following the p >= 11 proof."""
    D, e, s0 = generic_D(B, p)
    require(in_T(D, p) and mul(B, D, p) == (0, e, 1, 0), f"[5] D p={p} B={B}")
    c11, c12, c21, c22 = C
    inv_ = lambda x: pow(x % p, p - 2, p)
    beta = inv_(s0) * (c12 + e * c21) % p
    delta = (beta * beta - (c11 - c22) ** 2 - 4 * c12 * c21) % p
    roots_mu = [m for m in range(p) if (-e * m * m + (c12 + e * c21) * m + c11 * c22 - c12 * c21) % p == 0]
    require(len(roots_mu) <= 2, "[5] det quadratic")
    W = {(-beta) % p} | {(2 * s0 * m - beta) % p for m in roots_mu}
    bad = {0} | {x for x in range(p) if (x * x - delta) % p == 0}
    bad |= {x for x in range(p) for w in W if (x * x - 2 * w * x + delta) % p == 0}
    require(len(bad) <= 9, "[5] at most 9 excluded t")
    t = next(x for x in range(p) if x not in bad)
    w = (t * t + delta) * inv_(2 * t) % p
    mu = (w + beta) * inv_(2 * s0) % p
    N1 = (c11, (c12 - mu * e) % p, (c21 - mu) % p, c22)
    N2 = scal(mu, D, p)
    require(mu != 0 and in_T(N1, p) and in_T(N2, p), f"[5] T membership p={p} B={B} C={C}")
    require(add(N1, mul(B, N2, p), p) == C, f"[5] identity p={p}")
    return N1, N2


def check_generic(p, rng, n_c, all_b):
    reps = b_reps(p) if all_b else [I2] + [comp(rng.randrange(p), rng.randrange(1, p), p) for _ in range(12)]
    ks = [k for k in range(1, 4 * p) if gcd(k, p - 1) == 1][:2]
    fixed = [(0, 0, 0, 0), I2, (1, 1, 0, 1), (0, 1, 0, 0)]
    n = 0
    for B in reps:
        for C in fixed + [tuple(rng.randrange(p) for _ in range(4)) for _ in range(n_c)]:
            N1, N2 = generic_construct(B, C, p)
            for k in ks:
                u = pow(k, -1, p - 1)
                X, Y = kth_root(N1, p, u), kth_root(N2, p, u)
                require(det(X, p) and det(Y, p), "[5] invertible roots")
                require(add(mpow(X, k, p), mul(B, mpow(Y, k, p), p), p) == C, f"[5] X^k + B Y^k p={p}")
                n += 1
    return n


def main():
    for p in (3, 5, 7):
        e, nh = check_small(p)
        print(f"[1] p={p}: exponent {e}, {nh} distinct H_k with gcd(k,p-1)=1, all B classes, all C: OK")
    for p in (3, 5, 7):
        print(f"[2] p={p}: no solution for B=diag(g,1), C=0 at all {check_necessity(p)} k-residues with gcd>1")
    n16, fails = check_small_sets()
    print(f"[3] T + B T = M_2 for p=5,7; |{{Z^16=1}}| = {n16} = #cubes in GL_2(F_3), covers for p=3 "
          f"(T alone fails at {fails} (B, C) pairs)")
    for p in (3, 5, 7, 11):
        print(f"[4] p={p}: companion form verified for {check_companion(p)} non-scalar B")
    rng = random.Random(143)
    for p in (11, 13):
        print(f"[5] p={p}: construction verified on {check_generic(p, rng, 12, True)} instances (I and all companions)")
    for p in (17, 19, 23, 29, 31):
        print(f"[5] p={p}: construction verified on {check_generic(p, rng, 30, False)} sampled instances")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
