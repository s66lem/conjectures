r"""Verification: t-Fibonacci periods in the Heisenberg group G_p of order p^3.

Theorem (PROOF.md, Lean `Conjectures.HashemiHeisenbergFibonacci`): for an odd prime p, t >= 2 and seed (x, y),
LEN_t(G_p) = p*K(t,p) if p | t-1, and K(t,p) otherwise.
Stdlib only; run with `python -O -W error verify.py`.
"""
import random
from collections import deque


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


# G_p in coordinates x^a y^b z^c, z = [y,x] = y^-1 x^-1 y x central; y^b x^a = x^a y^b z^(ab).
def mul(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2] + u[1] * v[0]) % p)


def initial(seed, t, p, op):
    s = list(seed)
    while len(s) < t:  # x_n = x_1 ... x_{n-1} for j < n <= t
        g = s[0]
        for h in s[1:]:
            g = op(g, h, p)
        s.append(g)
    return s[:t]


def LEN(t, p, seed, cap):
    """Period of the t-Fibonacci sequence, O(1) per step (running sums of the window product)."""
    w = deque(initial(seed, t, p, mul))
    st = tuple(w)
    SA = sum(a for a, _, _ in w) % p
    SB = sum(b for _, b, _ in w) % p
    SC = sum(c for _, _, c in w) % p
    Q, sb = 0, 0  # Q = sum_{i<j in window} b_i a_j, the central cross term of the ordered product
    for a, b, _ in w:
        Q = (Q + sb * a) % p
        sb += b
    for n in range(1, cap + 1):
        new = (SA, SB, (SC + Q) % p)
        a0, b0, c0 = w.popleft()
        SA, SB, SC = (SA - a0) % p, (SB - b0) % p, (SC - c0) % p
        Q = (Q - b0 * SA) % p
        a, b, c = new
        Q = (Q + SB * a) % p
        SA, SB, SC = (SA + a) % p, (SB + b) % p, (SC + c) % p
        w.append(new)
        if w[0] == st[0] and tuple(w) == st:
            return n
    return None


def abel_period(t, p, seed, cap):
    w = deque((a, b) for a, b, _ in initial(seed, t, p, mul))
    st = tuple(w)
    for n in range(1, cap + 1):
        w.append((sum(a for a, _ in w) % p, sum(b for _, b in w) % p))
        w.popleft()
        if tuple(w) == st:
            return n
    return None


def K(t, m, cap=10 ** 8):
    s = deque([0] * (t - 1) + [1])
    S, st = 1, tuple(s)
    for n in range(1, cap + 1):
        v = S % m
        S = (S - s.popleft() + v) % m
        s.append(v)
        if s[-1] == 1 and tuple(s) == st:
            return n
    return None


# Independent implementation: upper unitriangular 3x3 matrices over Z_p.
def mm(A, B, p):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) % p for j in range(3)) for i in range(3))


def LEN_matrix(t, p):
    x = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
    y = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
    w = initial([x, y], t, p, mm)
    st, n = list(w), 0
    while True:
        g = w[0]
        for h in w[1:]:
            g = mm(g, h, p)
        w = w[1:] + [g]
        n += 1
        if w == st:
            return n


HP = [(1, 0, 0), (0, 1, 0)]                      # Hashemi-Pirzadeh seed (x, y)


def seeds_for(p):
    zinv = (0, 0, p - 1)                         # [x,y] = z^-1 in these coordinates
    return {'HP(x,y)': HP,
            'NNTDM(c,a,b)': [zinv, (1, 0, 0), (0, 1, 0)],
            'AMEN(a,b,c)': [(1, 0, 0), (0, 1, 0), zinv]}


def main():
    # 1. Two independent implementations agree; paper Table 2 entry LEN_4(G_3)=26 is wrong.
    for t, p in [(3, 3), (4, 3), (3, 5), (4, 5), (6, 5), (7, 3), (3, 2), (4, 2)]:
        a, b = LEN(t, p, HP, 10 ** 6), LEN_matrix(t, p)
        require(a == b, f'implementations disagree at t={t} p={p}: {a} vs {b}')
    require(K(4, 3) == 26 and LEN(4, 3, HP, 10 ** 6) == 78, 'LEN_4(G_3) should be 78 = 3*K(4,3)')
    require(K(3, 3) == 13 and LEN(3, 3, HP, 10 ** 6) == 13, 'LEN_3(G_3) = 13')
    require(LEN(4, 2, HP, 10 ** 6) == 2 * K(4, 2), 'paper Theorem 3 (p = 2) sanity')
    print('1. matrix and coordinate implementations agree; LEN_4(G_3) = 78 = 3*K(4,3) (paper Table 2 says 26)')

    # 2. Theorem for all three published seeds, every (t, p) in range with p*K small enough.
    checked, resonant, cap = 0, 0, 3 * 10 ** 5
    for p in [3, 5, 7, 11, 13]:
        for t in range(3, 14):
            k = K(t, p, cap)
            if k is None or p * k > cap:
                continue
            want = p * k if (t - 1) % p == 0 else k
            for name, sd in seeds_for(p).items():
                require(abel_period(t, p, sd, cap) == k, f'abelian period != K at {name} t={t} p={p}')
                got = LEN(t, p, sd, p * k + 1)
                require(got == want, f'{name} t={t} p={p}: LEN={got}, predicted {want}')
            checked += 1
            resonant += (t - 1) % p == 0
    require(checked >= 30 and resonant >= 5, 'too few (t,p) pairs checked')
    print(f'2. theorem confirmed for {checked} (t,p) pairs ({resonant} with p | t-1) x 3 seeds, p*K <= 3e5')

    # 3. Counterexample family to the JCMCC conjecture, and AMEN question (L = K(p^2)) fails.
    for t, p in [(4, 3), (6, 5), (7, 3), (8, 7), (10, 3)]:
        require(LEN(t, p, HP, 10 ** 7) == p * K(t, p), f'conjecture counterexample t={t} p={p}')
    amen = seeds_for(3)['AMEN(a,b,c)']
    require(LEN(3, 3, amen, 10 ** 6) == 13 and K(3, 9) == 39, 'AMEN: L_3(H(3,3,3)) = 13 != K_3(9) = 39')
    print('3. LEN = p*K at (t,p) = (4,3),(6,5),(7,3),(8,7),(10,3); AMEN L_3(H(3,3,3)) = 13 != K_3(9) = 39')

    # 4. Invariant criterion: p | t-1 but I = sum_k (k+1) v_k = 0 gives LEN = K (no resonance).
    p, t = 3, 4
    sd = [(1, 0, 0), (0, 1, 0), (0, 0, 0), (2, 1, 0)]  # v1 + 2 v2 + 3 v3 + 4 v4 = 0 mod 3
    require(sum((k + 1) * v[0] for k, v in enumerate(sd)) % p == 0
            and sum((k + 1) * v[1] for k, v in enumerate(sd)) % p == 0, 'I = 0')
    require(abel_period(t, p, sd, 10 ** 6) == K(t, p), 'abelian period K for I=0 seed')
    require(LEN(t, p, sd, 10 ** 6) == K(t, p), 'I = 0 seed should give LEN = K')
    sd2 = [(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0)]  # I != 0
    require(LEN(t, p, sd2, 10 ** 6) == p * K(t, p), 'I != 0 seed should give LEN = pK')
    print('4. invariant criterion: I = 0 seed gives K, I != 0 seed gives 3K (t=4, p=3)')

    # 5. Algebraic identities used in the proof (exact integers).
    rng = random.Random(223)
    for _ in range(200):
        a, b = rng.randint(-50, 50), rng.randint(-50, 50)
        require((2 - a) * (2 - b) - (2 - a * b) == 2 * (1 - a) * (1 - b), 'product lemma identity')
    for t in range(2, 40):
        # f(X) = X^t - sum_{i<t} X^i:  f(1) = 1 - t,  f'(1) = t - t(t-1)/2
        f1 = 1 - t
        fp1 = t - t * (t - 1) // 2
        for p in [3, 5, 7, 11, 13]:
            if (t - 1) % p == 0:
                require(f1 % p == 0 and fp1 % p == 1, f'simple root 1 at t={t} p={p}')
    print('5. product-lemma identity and simple-root facts checked')

    # 6. Window form (Lean `main_window`): for random windows, K-periodic iff p does not divide t-1
    #    or I_b*a_n = I_a*b_n for all n, where I = sum_k (k+1) v_k; always p*K-periodic.
    rng = random.Random(171)
    tested = 0
    for t, p in [(4, 3), (7, 3), (6, 5), (3, 3), (5, 3), (4, 5), (3, 5)]:
        k = K(t, p)
        for _ in range(25):
            w = [(rng.randrange(p), rng.randrange(p), rng.randrange(p)) for _ in range(t)]
            L = LEN(t, p, w, p * k + 1)
            A, B = [x[0] for x in w], [x[1] for x in w]
            while len(A) < t + k:
                A.append(sum(A[-t:]) % p)
                B.append(sum(B[-t:]) % p)
            Ia = sum((i + 1) * A[i] for i in range(t)) % p
            Ib = sum((i + 1) * B[i] for i in range(t)) % p
            crit = all((Ib * A[n] - Ia * B[n]) % p == 0 for n in range(len(A)))
            require(L is not None and (p * k) % L == 0, f'not pK-periodic t={t} p={p}')
            require((k % L == 0) == ((t - 1) % p != 0 or crit), f'window criterion t={t} p={p} w={w}')
            tested += 1
    print(f'6. window criterion confirmed on {tested} random windows')
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
