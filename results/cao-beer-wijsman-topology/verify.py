"""Exact finite-model checks for the constructions behind the Lean proof.

Run: python -O -W error verify.py

The checks use exact rational arithmetic (fractions.Fraction) on finite subsets of
Q^2 with the l1 metric, which is geodesic on R^2, so "some w with d(x, w) < t and
d(w, q) < r" is equivalent to d(x, q) < t + r.

1. Discrete balls (exists_discrete_balls): radii rad(q) = min(delta, T(q)/4) satisfy
   4 rad(q) <= d(q, q') and every ball B(x, T(x)/4) meets at most one ball B(q, rad(q)).
2. Maximal separated sets (exists_maximal_separated) and the finite-union base property
   used in exists_centres.
3. The isolation metric (exists_isolation_metric): metric axioms, the identity
   {z : D(q_j, z) <= 1} = X \\ O_j, and the bound min(1, d) <= D <= (L + 1) d.
4. The tactic bookkeeping of Theorem 1: tau' <= t/3 for all t > 2 tau forces
   tau' <= 2 tau / 3, and the geometric thread stays inside the eta-ball.
"""

from fractions import Fraction as Fr
import itertools
import random


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def d1(p, q):
    return abs(p[0] - q[0]) + abs(p[1] - q[1])


def rand_point(rng, lo, hi, den):
    return (Fr(rng.randint(lo * den, hi * den), den), Fr(rng.randint(lo * den, hi * den), den))


def check_discrete_balls(seed):
    rng = random.Random(seed)
    Q = list({rand_point(rng, 0, 20, 4) for _ in range(25)})
    delta = Fr(1, 2)
    T = {q: min(d1(q, r) for r in Q if r != q) for q in Q}
    rad = {q: min(delta, T[q] / 4) for q in Q}
    for q, r in itertools.permutations(Q, 2):
        require(4 * rad[q] <= d1(q, r), "discrete balls: separation")
    samples = list(Q) + [rand_point(rng, -1, 21, 8) for _ in range(400)]
    for x in samples:
        others = [q for q in Q if q != x]
        tx = min(d1(x, q) for q in others)
        if x not in Q:
            tx = min(tx, min(d1(x, q) for q in Q))
        t = tx / 4
        hit = [q for q in Q if d1(x, q) < t + rad[q]]
        require(len(hit) <= 1, f"discrete balls: {len(hit)} balls met near {x}")
    return len(samples)


def greedy_separated(points, eps):
    chosen = []
    for p in points:
        if all(d1(p, c) >= eps for c in chosen):
            chosen.append(p)
    return chosen


def check_separated_base(seed):
    rng = random.Random(seed)
    W = [rand_point(rng, 0, 4, 16) for _ in range(300)]
    count = 0
    for m in range(1, 5):
        eps = Fr(1, 2) ** m
        E = greedy_separated(W, eps)
        for a, b in itertools.combinations(E, 2):
            require(d1(a, b) >= eps, "separation")
        for y in W:
            require(any(d1(y, c) < eps for c in E), "maximality")
        # finite-union base: for pairs (b, G) with B(b, 4 eps) contained in G,
        # the chosen c with d(b, c) < eps satisfies b in B(c, eps) subset B(b, 2 eps).
        fam = rng.sample(W, 5)
        centres = [next(c for c in E if d1(b, c) < eps) for b in fam]
        for b, c in zip(fam, centres):
            require(d1(b, c) < eps, "centre close")
            for w in W:
                if d1(w, c) < eps:
                    require(d1(w, b) < 2 * eps, "ball inclusion")
                    require(d1(w, b) < 4 * eps, "inside G")
            count += 1
    return count


def inf_dist(z, S):
    return min(d1(z, s) for s in S) if S else Fr(0)


def check_isolation_metric(seed):
    rng = random.Random(seed)
    x1 = (Fr(0), Fr(0))
    delta = Fr(1)
    W = [p for p in {rand_point(rng, -1, 1, 4) for _ in range(40)} if d1(p, x1) < delta]
    far = [(Fr(10) + Fr(k), Fr(0)) for k in range(6)]
    X = list(dict.fromkeys(W + far + [rand_point(rng, 3, 8, 2) for _ in range(10)]))
    # open sets O_j: finite unions of small balls inside W, one centre q_j per set
    O = []
    for _ in range(len(far)):
        cs = rng.sample(W, 2)
        O.append({z for z in X if z in W and any(d1(z, c) < Fr(1, 2) for c in cs)})
    q = far
    rad = [Fr(1, 4)] * len(q)
    for j in range(len(q)):
        require(all(d1(q[j], z) >= rad[j] for z in O[j]), "h4")
        for k in range(len(q)):
            require(q[j] not in O[k], "h3")
            if j != k:
                require(d1(q[k], q[j]) >= rad[j], "h2")

    def g(j, z):
        psi = min(Fr(1), d1(z, q[j]) / rad[j])
        comp = [w for w in X if w not in O[j]]
        return psi + min(Fr(1), inf_dist(z, comp)) / 4

    G = {(j, z): g(j, z) for j in range(len(q)) for z in X}

    def D(x, y):
        s = max(abs(G[(j, x)] - G[(j, y)]) for j in range(len(q)))
        return max(min(Fr(1), d1(x, y)), s)

    table = {(x, y): D(x, y) for x in X for y in X}
    for x in X:
        require(table[(x, x)] == 0, "D(x,x)")
    for x, y in itertools.combinations(X, 2):
        require(table[(x, y)] == table[(y, x)] and table[(x, y)] > 0, "symmetry/positivity")
    for x, y, z in itertools.product(X, repeat=3):
        require(table[(x, z)] <= table[(x, y)] + table[(y, z)], "triangle")
    L = 1 / min(rad)
    for x, y in itertools.product(X, repeat=2):
        require(min(Fr(1), d1(x, y)) <= table[(x, y)] <= (L + 1) * d1(x, y), "bi-Lipschitz")
    for j in range(len(q)):
        for z in X:
            require((table[(q[j], z)] <= 1) == (z not in O[j]), "closed unit ball identity")
    return len(X)


def check_tactic_bookkeeping():
    n = 0
    for a in range(0, 30):
        tau = Fr(a, 7)
        for b in range(0, 40):
            tau_new = Fr(b, 11)
            if tau_new > Fr(2, 3) * tau:
                t = (2 * tau + 3 * tau_new) / 2
                require(t > 2 * tau and tau_new > t / 3, "contraction witness")
            n += 1
    for eta in [Fr(1, k) for k in range(1, 20)]:
        tau0 = eta / 4
        partial_sums = Fr(0)
        for k in range(60):
            partial_sums += tau0 * Fr(2, 3) ** k
            require(partial_sums <= 3 * tau0 < eta, "geometric thread bound")
    return n


def main():
    total = 0
    for seed in range(6):
        total += check_discrete_balls(seed)
        total += check_separated_base(100 + seed)
        total += check_isolation_metric(200 + seed)
    total += check_tactic_bookkeeping()
    print(f"checked {total} instances")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
