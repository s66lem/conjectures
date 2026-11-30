r"""Verification for Wang, Graph identification index (Utilitas Math. 125), Problem 2.8.

Claim: every non-symmetric caterpillar has IDI(G) = L = max L_i, attained by
f(spine) = 1 and ranks 1..L_i on the leaves of spine vertex s_i.

Checks (distances by BFS, independent of the closed forms in PROOF.md):
  1. the canonical assignment gives distinct strings in every non-symmetric caterpillar of the
     sweep, and uses exactly L distinct ranks;
  2. BFS distances equal the closed forms |i-j|, |i-j|+1, |i-j|+2 (distinct leaves), n <= 5;
  3. twin leaves with equal rank get equal strings (lower bound IDI >= L);
  4. symmetric caterpillars with L = 1: the all-ones assignment fails (Theorem 2.7 of the paper);
  5. the two-reflection lemma, exhaustively over c in {-2..2}^n, n <= 7.

Run: python -O -W error verify.py
"""
import itertools
import random


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def caterpillar(Ls):
    """Vertices 0..n-1 are the spine; leaves follow. Returns adjacency, ranks, labels."""
    n = len(Ls)
    adj = [[] for _ in range(n)]
    rank = [1] * n
    label = [("s", i, 0) for i in range(n)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    for i, L in enumerate(Ls):
        for r in range(1, L + 1):
            adj.append([i])
            adj[i].append(len(adj) - 1)
            rank.append(r)
            label.append(("l", i, r))
    return adj, rank, label


def bfs_all(adj):
    N = len(adj)
    out = []
    for s in range(N):
        dist = [-1] * N
        dist[s] = 0
        fr = [s]
        while fr:
            nf = []
            for x in fr:
                for y in adj[x]:
                    if dist[y] < 0:
                        dist[y] = dist[x] + 1
                        nf.append(y)
            fr = nf
        out.append(dist)
    return out


def strings(dist, rank, diam):
    out = []
    for dv in dist:
        vec = [0] * (diam + 1)
        for w, d in enumerate(dv):
            if d > 0:
                vec[d] += rank[w]
        out.append(tuple(vec[1:]))
    return out


def closed_form(a, b):
    ta, i, r = a
    tb, j, s = b
    if a == b:
        return 0
    return abs(i - j) + (ta == "l") + (tb == "l")


def sweep():
    count = 0
    plans = [(n, 2) for n in range(2, 9)] + [(n, 3) for n in range(2, 7)] + [(n, 1) for n in range(9, 13)]
    for n, Lmax in plans:
        for Ls in itertools.product(range(Lmax + 1), repeat=n):
            if Ls[0] == 0 or Ls[-1] == 0 or max(Ls) != Lmax:
                continue
            adj, rank, label = caterpillar(Ls)
            dist = bfs_all(adj)
            diam = max(map(max, dist))
            require(diam == n + 1 or (n == 1 and Ls[0] == 1), f"diam {diam} on {Ls}")
            if Ls == Ls[::-1]:
                if Lmax == 1:
                    st = strings(dist, [1] * len(rank), diam)
                    require(len(set(st)) < len(st), f"symmetric {Ls} separated by all-ones")
                continue
            for a in range(len(adj) if n <= 5 else 0):
                for b in range(len(adj)):
                    require(dist[a][b] == closed_form(label[a], label[b]), f"distance {Ls} {a} {b}")
            st = strings(dist, rank, diam)
            require(len(set(st)) == len(st), f"canonical assignment fails on {Ls}")
            require(len(set(rank)) == Lmax, f"uses {len(set(rank))} ranks on {Ls}")
            count += 1
    return count


def twins(trials=300, seed=1):
    rng = random.Random(seed)
    done = 0
    for _ in range(trials):
        n = rng.randint(1, 7)
        Ls = [rng.randint(0, 3) for _ in range(n)]
        Ls[0] = max(Ls[0], 2)
        Ls[-1] = max(Ls[-1], 1)
        adj, _, label = caterpillar(Ls)
        dist = bfs_all(adj)
        diam = max(map(max, dist))
        f = [rng.randint(-3, 3) for _ in adj]
        u, v = [x for x in range(len(adj)) if label[x][:2] == ("l", 0)][:2]
        f[v] = f[u]
        st = strings(dist, f, diam)
        require(st[u] == st[v], f"twins separated on {Ls}")
        done += 1
    return done


def lemma(nmax=7, B=2):
    tested = 0
    for n in range(2, nmax + 1):
        for c in itertools.product(range(-B, B + 1), repeat=n):
            def cc(j):
                return c[j - 1] if 1 <= j <= n else 0
            if any(cc(n + 1 - j) != -cc(j) for j in range(1, n + 1)):
                continue
            for k in range(1, n + 1):
                if not 2 * k < n + 1:
                    continue
                if all(cc(2 * k - j) == -cc(j) for j in range(1 - n, 2 * n + 1) if j != k):
                    require(not any(c), f"lemma fails n={n} k={k} c={c}")
                tested += 1
    return tested


if __name__ == "__main__":
    print("non-symmetric caterpillars verified:", sweep())
    print("twin-leaf trials:", twins())
    print("two-reflection instances:", lemma())
    print("ALL CHECKS PASSED")
