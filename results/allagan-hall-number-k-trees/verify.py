r"""Finite checks for the Hall numbers of k-trees (Allagan-Pereyra, UM 127 (2026) 129-139, Sec. 5).

The list assignments and colourings below are the ones used in
lean/Conjectures/AllaganHallNumberKTrees.lean (fkList/fkCol, bigList/bigCol, twoList/twoCol).

Checks:
 A. F_k = P_{k+3}^k, lists fkList (sizes >= k): not colourable, Hall on all subsets, fkCol colours G - v.
 B. S_{k,k+1} on Fin(2k+1), lists bigList: not colourable, Hall, bigCol colours G - v.
 C. S_{k,2} on Fin(k+2), lists twoList (sizes >= k-1): not colourable, Hall, twoCol colours G - v.
 D. Basis lemma: k sets of size >= k with >= 2 SDR images have >= k+1 images.
 E. k = 3: every 3-list assignment on S_{3,3} (palette 5) is colourable or violates Hall.
 F. k-trees for k = 2, 3: non-star <=> contains induced F_k; exactly two k-trees on k+3 vertices.

Run from the repository root: python -O -W error results/allagan-hall-number-k-trees/verify.py
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        print('FAIL:', msg)
        sys.exit(1)


def colourable(adj, L):
    n = len(L)
    order = sorted(range(n), key=lambda v: len(L[v]))
    col = [None] * n

    def go(i):
        if i == n:
            return True
        v = order[i]
        for c in L[v]:
            if all(col[u] != c for u in range(n) if adj[v][u]):
                col[v] = c
                if go(i + 1):
                    return True
        col[v] = None
        return False
    return go(0)


def alpha_table(adj):
    n = len(adj)
    nb = [sum(1 << u for u in range(n) if adj[v][u]) for v in range(n)]
    A = [0] * (1 << n)
    for m in range(1, 1 << n):
        v = (m & -m).bit_length() - 1
        A[m] = max(A[m & ~(1 << v)], 1 + A[m & ~(1 << v) & ~nb[v]])
    return A


def hall_all(adj, L, A=None):
    n = len(L)
    A = A or alpha_table(adj)
    colours = sorted(set().union(*L))
    cm = {c: sum(1 << v for v in range(n) if c in L[v]) for c in colours}
    for m in range(1, 1 << n):
        if sum(A[m & cm[c]] for c in colours) < bin(m).count('1'):
            return False
    return True


def proper_minus(adj, L, col, v):
    n = len(L)
    return all(col[u] in L[u] for u in range(n) if u != v) and all(
        col[u] != col[w] for u in range(n) for w in range(n)
        if u != v and w != v and adj[u][w])


def star(k, s):
    n = k + s
    return [[u != v and (u < k or v < k) for v in range(n)] for u in range(n)]


# A. F_k = P_{k+3}^k
def fk_list(k, v):
    return set(range(k + 1)) if v in (1, k + 1) else set(range(k))


def fk_col(k, v, u):
    if 2 <= u <= k:
        return u if (2 <= v <= k and u < v) else u - 1
    if u == 0:
        return 1 if 2 <= v <= k else 0
    if u == 1:
        return k if k + 1 <= v else 0
    if u == k + 1:
        return 0 if k + 1 <= v else k
    return 0


for k in range(2, 7):
    n = k + 3
    adj = [[0 < abs(i - j) <= k for j in range(n)] for i in range(n)]
    L = [fk_list(k, v) for v in range(n)]
    require(min(map(len, L)) >= k, f'A sizes k={k}')
    require(not colourable(adj, L), f'A colourable k={k}')
    require(hall_all(adj, L), f'A Hall k={k}')
    for v in range(n):
        require(proper_minus(adj, L, [fk_col(k, v, u) for u in range(n)], v), f'A fkCol k={k} v={v}')
    # universal clique {2..k}, path 0-1-(k+1)-(k+2)
    require([u for u in range(n) if all(adj[u][w] for w in range(n) if w != u)] == list(range(2, k + 1)),
            f'A universal k={k}')


# B. S_{k,k+1}
def big_list(k, v):
    return set(range(k + 1)) if v < k else set(range(k + 1)) - {v - k}


def big_col(k, v, u):
    if v < k:
        return u if u < k else (v if u == 2 * k else k)
    return (u if u < v - k else u + 1) if u < k else v - k


for k in range(2, 5):
    n = 2 * k + 1
    adj = star(k, k + 1)
    L = [big_list(k, v) for v in range(n)]
    require(min(map(len, L)) >= k, f'B sizes k={k}')
    require(not colourable(adj, L), f'B colourable k={k}')
    require(hall_all(adj, L), f'B Hall k={k}')
    for v in range(n):
        require(proper_minus(adj, L, [big_col(k, v, u) for u in range(n)], v), f'B bigCol k={k} v={v}')


# C. S_{k,2}
def two_list(k, v):
    E = set(range(3, k + 1))
    if v + 1 < k:
        return {0} | E
    if v + 1 == k:
        return {1, 2} | E
    return ({0, 1} if v == k else {0, 2}) | E


def two_col(k, v, u):
    if v + 1 < k:
        if u + 1 < k:
            return u + 3 if u < v else u + 2
        return 1 if u + 1 == k else 0
    if u + 1 < k:
        return 0 if u == 0 else u + 2
    if u + 1 == k:
        return 2 if v == k + 1 else 1
    return 1 if u == k else 2


for k in range(2, 8):
    n = k + 2
    adj = star(k, 2)
    L = [two_list(k, v) for v in range(n)]
    require(min(map(len, L)) >= k - 1, f'C sizes k={k}')
    require(not colourable(adj, L), f'C colourable k={k}')
    require(hall_all(adj, L), f'C Hall k={k}')
    for v in range(n):
        require(proper_minus(adj, L, [two_col(k, v, u) for u in range(n)], v), f'C twoCol k={k} v={v}')


# D. basis lemma
def images(lists):
    return {frozenset(t) for t in itertools.product(*lists) if len(set(t)) == len(t)}


def lemma_check(k, P, sizes):
    subs = [tuple(c) for r in sizes for c in itertools.combinations(range(P), r)]
    cnt = 0
    for fam in itertools.combinations_with_replacement(subs, k):
        b = len(images(fam))
        require(b <= 1 or b >= k + 1, f'D k={k} fam={fam} b={b}')
        cnt += 1
    return cnt


nD = lemma_check(2, 5, range(2, 6)) + lemma_check(3, 5, range(3, 6)) + lemma_check(4, 6, [4])

# E. S_{3,3}, every 3-list assignment from palette {0..4}
adj = star(3, 3)
A = alpha_table(adj)
subs = [frozenset(c) for c in itertools.combinations(range(5), 3)]
nE = 0
for Q in itertools.combinations_with_replacement(subs, 3):
    imgs = images(Q)
    for X in itertools.combinations_with_replacement(subs, 3):
        nE += 1
        if any(B not in X for B in imgs):
            continue  # some clique colouring leaves every leaf a colour
        require(not hall_all(adj, list(Q) + list(X), A), f'E Hall but not colourable {Q} {X}')


# F. k-trees
def canon(g):
    n = len(g)
    degs = [sum(r) for r in g]
    best = None
    for p in itertools.permutations(range(n)):
        if any(degs[p[i]] > degs[p[i + 1]] for i in range(n - 1)):
            continue
        s = tuple(g[p[i]][p[j]] for i in range(n) for j in range(i + 1, n))
        if best is None or s < best:
            best = s
    return best


def ktrees(k, nmax):
    base = [[i != j for j in range(k + 1)] for i in range(k + 1)]
    out = {k + 1: [base]}
    cur = [base]
    for n in range(k + 2, nmax + 1):
        nxt, seen = [], set()
        for g in cur:
            m = len(g)
            for C in itertools.combinations(range(m), k):
                if all(g[a][b] for a, b in itertools.combinations(C, 2)):
                    h = [row[:] + [i in C] for i, row in enumerate(g)] + [[i in C for i in range(m)] + [False]]
                    key = canon(h)
                    if key not in seen:
                        seen.add(key)
                        nxt.append(h)
        out[n] = nxt
        cur = nxt
    return out


def is_star(g, k):
    n = len(g)
    for Q in itertools.combinations(range(n), k):
        if all(g[a][b] == (a in Q or b in Q) for a in range(n) for b in range(n) if a != b):
            return True
    return False


def has_fk(g, k):
    n = len(g)
    fk = [[0 < abs(i - j) <= k for j in range(k + 3)] for i in range(k + 3)]
    for S in itertools.permutations(range(n), k + 3):
        if all(g[S[i]][S[j]] == fk[i][j] for i in range(k + 3) for j in range(i + 1, k + 3)):
            return True
    return False


nF = 0
for k, nmax in ((2, 7), (3, 7)):
    T = ktrees(k, nmax)
    require(len(T[k + 3]) == 2, f'F two k-trees on k+3 vertices, k={k}')
    for n, gs in T.items():
        for g in gs:
            nF += 1
            require(is_star(g, k) != has_fk(g, k), f'F dichotomy k={k} n={n}')

print(f'A, B, C gadgets ok; D families={nD}; E assignments={nE}; F k-trees={nF}')
print('ALL CHECKS PASSED')
