r"""Verifier: Joseph-Propp-Roby Conjecture 2.28 (DMTCS 27:3, 2025), PL toggling on P_r(n).

Checks, in exact arithmetic (stdlib only):
  A. exact homomesy (orbit average of the coordinate sum = n/2) on every orbit,
     exhaustively for small (n, D, rho, sigma), data in (1/D)Z, r = rho/D;
  B. the unfolding lemma: T_sigma^k(v)_{sigma(j)} = y_{kn+j};
  C. complement symmetry of the y-recursion (uses a + b = n);
  D. the identities (R1), (R2), (R4) and the inequalities F >= 0, H >= 0 of the proof;
  E. the uniform bound |sum_{j=s}^{e} (y_j - 1/2)| <= b/2 on long prefixes with
     random large denominators (non-periodic in practice);
  F. the orbit-level bounds stated in Lean, computed with literal toggles for n >= 1:
     |sum_{k=1}^{K-1} (s(T^k v) - n/2)| <= (n-r)/2 and |sum_{k=0}^{K-1} (s(T^k v) - n/2)| <= (n-r)/2.
Run: python -O -W error verify.py
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

FAILS = []


def require(cond, msg):
    if not cond:
        FAILS.append(msg)
        print('FAIL:', msg)


# ---------- integer-scaled model: entries k/D, r = rho/D ----------

def toggle_int(v, i, rho, n, D):
    S = sum(v) - v[i]
    L = max(0, rho - S)
    R = min(D, n * D - rho - S)
    w = list(v)
    w[i] = L + R - v[i]
    return tuple(w)


def T_int(v, sig, rho, n, D):
    for i in sig:
        v = toggle_int(v, i, rho, n, D)
    return v


def check_A():
    cases = 0
    for n, Dmax, all_perms in [(2, 8, True), (3, 6, True), (4, 4, True), (5, 3, False)]:
        for D in range(1, Dmax + 1):
            perms = list(itertools.permutations(range(n)))
            if not all_perms:
                perms = [tuple(range(n)), tuple(reversed(range(n))), (2, 0, 4, 1, 3)]
            states_all = list(itertools.product(range(D + 1), repeat=n))
            for rho in range(0, n * D // 2 + 1):
                states = [v for v in states_all if rho <= sum(v) <= n * D - rho]
                for sig in perms:
                    seen = set()
                    for v in states:
                        if v in seen:
                            continue
                        orb = [v]
                        seen.add(v)
                        w = T_int(v, sig, rho, n, D)
                        while w != v:
                            require(w not in seen, 'orbit structure n=%d D=%d' % (n, D))
                            seen.add(w)
                            orb.append(w)
                            w = T_int(w, sig, rho, n, D)
                        tot = sum(sum(x) for x in orb)
                        require(2 * tot == len(orb) * n * D,
                                'homomesy n=%d D=%d rho=%d sig=%s v=%s' % (n, D, rho, sig, v))
                        cases += 1
    print('A: orbits checked', cases)


# ---------- exact rational y-sequence ----------

def yseq(v, sig, r, n, steps):
    """y_1..y_n = v_sigma(1..n); y_t = L_t + R_t - y_{t-n}.  Returns 1-based list (index 0 unused)."""
    a, b = r, n - r
    y = [None] + [v[sig[j]] for j in range(n)]
    for t in range(n + 1, steps + 1):
        S = sum(y[t - n + 1:t])
        y.append(max(Fr(0), a - S) + min(Fr(1), b - S) - y[t - n])
    return y


def toggle_fr(v, i, r, n):
    S = sum(v) - v[i]
    w = list(v)
    w[i] = max(Fr(0), r - S) + min(Fr(1), n - r - S) - v[i]
    return tuple(w)


def rand_state(rng, n, r, den):
    while True:
        v = tuple(Fr(rng.randint(0, den), den) for _ in range(n))
        if r <= sum(v) <= n - r:
            return v


def check_B(rng):
    for trial in range(300):
        n = rng.randint(2, 7)
        den = rng.randint(2, 40)
        r = Fr(rng.randint(0, n * den // 2), den)
        v = rand_state(rng, n, r, den)
        sig = list(range(n))
        rng.shuffle(sig)
        K = 6
        y = yseq(v, sig, r, n, (K + 1) * n)
        w = v
        for k in range(1, K + 1):
            for i in sig:
                w = toggle_fr(w, i, r, n)
            require(all(w[sig[j]] == y[k * n + j + 1] for j in range(n)),
                    'unfolding n=%d r=%s' % (n, r))
    print('B: unfolding lemma checked')


def rule_ok(y, t, n, a, b):
    S = sum(y[t - n + 1:t])
    return y[t] + y[t - n] == max(Fr(0), a - S) + min(Fr(1), b - S)


def check_C(rng):
    for trial in range(300):
        n = rng.randint(2, 7)
        den = rng.randint(2, 30)
        r = Fr(rng.randint(0, n * den // 2), den)
        v = rand_state(rng, n, r, den)
        y = yseq(v, list(range(n)), r, n, 8 * n)
        yc = [None] + [1 - x for x in y[1:]]
        require(all(rule_ok(yc, t, n, r, n - r) for t in range(n + 1, 8 * n + 1)),
                'complement rule n=%d r=%s' % (n, r))
        require(yseq(tuple(1 - x for x in v), list(range(n)), r, n, 8 * n)[1:] == yc[1:],
                'complement sequence n=%d r=%s' % (n, r))
    print('C: complement symmetry checked')


def check_D(rng):
    count = 0
    for trial in range(120):
        n = rng.randint(2, 6)
        den = rng.randint(1, 12)
        r = Fr(rng.randint(0, n * den // 2), den)
        a, b = r, n - r
        v = rand_state(rng, n, r, den)
        M = 5 * n
        top = 2 * n + M + n + 2
        y = yseq(v, list(range(n)), r, n, top)
        Sp = lambda t: sum(y[t - n + 1:t])
        L = lambda t: max(Fr(0), a - Sp(t))
        R = lambda t: min(Fr(1), b - Sp(t))
        W = lambda t: sum(y[t - n + 1:t + 1])
        holes = lambda s, e: sum(1 - y[j] for j in range(s, e + 1))
        F = lambda s, e: sum(y[s + 1:e + n + 1]) - holes(s, e)
        H = lambda s, e: b + sum(y[s + 1:e]) - holes(s, e)
        for s in range(n, 2 * n + 1):
            for e in range(s, s + M):
                q = e + n
                require(a <= W(e) <= b and 0 <= y[e] <= 1, 'polytope n=%d' % n)
                require(F(s, e) >= 0, 'F>=0 n=%d r=%s s=%d e=%d' % (n, r, s, e))
                require(H(s, e) >= 0, 'H>=0 n=%d r=%s s=%d e=%d' % (n, r, s, e))
                if e > s:
                    require(F(s, e) == F(s, e - 1) + L(q) + R(q) - 1, 'R1')
                    if R(q) < 1:
                        require(F(s, e) == H(s, e) + L(q), 'R2')
                if e - s >= n:
                    require(H(s, e) == F(s, e - n) + Sp(e) - a, 'R4')
                count += 1
    print('D: lemma instances checked', count)


def check_E(rng):
    for trial in range(40):
        n = rng.randint(2, 8)
        den = rng.randint(10 ** 5, 10 ** 6)
        r = Fr(rng.randint(0, n * den // 2), den)
        b = n - r
        v = rand_state(rng, n, r, den)
        sig = list(range(n))
        rng.shuffle(sig)
        steps = 1500
        y = yseq(v, sig, r, n, steps)
        P = [Fr(0)]
        for j in range(n, steps + 1):
            P.append(P[-1] + y[j] - Fr(1, 2))
        require(max(P) - min(P) <= b / 2, 'partial-sum bound n=%d r=%s' % (n, r))
        # sweep averages: |sum_{k=1}^{K-1} (s(T^k v) - n/2)| <= b/2
        K = steps // n
        dev = sum(sum(y[k * n + 1:k * n + n + 1]) - Fr(n, 2) for k in range(1, K))
        require(abs(dev) <= b / 2, 'sweep deviation n=%d' % n)
    print('E: uniform bound checked')


def check_F(rng):
    count = 0
    for trial in range(400):
        n = rng.randint(1, 7)
        den = rng.randint(1, 50)
        r = Fr(rng.randint(0, n * den // 2), den)
        v = rand_state(rng, n, r, den)
        sig = list(range(n))
        rng.shuffle(sig)
        half = Fr(n, 2)
        b2 = (n - r) / 2
        dev0 = Fr(0)
        dev1 = Fr(0)
        w = v
        for k in range(60):
            require(all(0 <= x <= 1 for x in w) and r <= sum(w) <= n - r, 'toggle_mem n=%d' % n)
            dev0 += sum(w) - half
            if k >= 1:
                dev1 += sum(w) - half
            require(abs(dev0) <= b2 and abs(dev1) <= b2, 'orbit bound n=%d r=%s v=%s' % (n, r, v))
            for i in sig:
                u = toggle_fr(w, i, r, n)
                require(toggle_fr(u, i, r, n) == w, 'involution n=%d' % n)
                w = u
            count += 1
    print('F: orbit-level bounds checked', count)


def main():
    rng = random.Random(158)
    check_A()
    check_B(rng)
    check_C(rng)
    check_D(rng)
    check_E(rng)
    check_F(rng)
    if FAILS:
        print('VERIFY FAILED:', len(FAILS))
        sys.exit(1)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
