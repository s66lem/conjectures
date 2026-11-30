r"""Standalone check: mu_s(2C4 u Cn) = 1 for n = 0, 4 (mod 16), n > 4.

Ngurah, Simanjuntak, Baskoro, Electron. J. Graph Theory Appl. 13(1) (2025) 43-56, Open Problem 1.

Checks (stdlib only; uses require(), so it is safe under python -O):
  1. Parity: if a 2-regular graph of order p has p consecutive edge sums s, ..., s+p-1 under a
     bijection onto [1, p], then 2s = p + 3, so p is odd. Checked by brute force on C3..C7 and
     small unions of cycles (no even-order one is SEMT).
  2. The labelings of 2C4 u Cn u K1 (n = 16, n = 20 and the families Z: n = 16R+32,
     F: n = 16R+36, up to n = 4000) satisfy Lemma 1.1: the vertex labels are a bijection onto
     [1, n+9] and the n+8 edge sums are consecutive.
  3. The piecewise formulas gammaZ / gammaF used in the Lean file agree with the block
     description of PROOF.md.
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def cycles_graph(lengths):
    verts, edges, base = [], [], 0
    for m in lengths:
        vs = list(range(base, base + m))
        verts += vs
        edges += [(vs[i], vs[(i + 1) % m]) for i in range(m)]
        base += m
    return verts, edges


def has_sem_labeling(verts, edges):
    p = len(verts)
    for perm in itertools.permutations(range(1, p + 1)):
        sums = sorted(perm[a] + perm[b] for a, b in edges)
        if sums == list(range(sums[0], sums[0] + len(edges))):
            return True
    return False


def is_sem(labels, edges):
    p = len(labels)
    if sorted(labels.values()) != list(range(1, p + 1)):
        return False
    sums = sorted(labels[a] + labels[b] for a, b in edges)
    return sums == list(range(sums[0], sums[0] + len(edges)))


def graph(n):
    """2C4 u Cn u K1 with vertex names (x, i), x in u, v, w and the isolated vertex (z, 0)."""
    edges = []
    for x in "uv":
        for i in range(1, 5):
            edges.append(((x, i), (x, i % 4 + 1)))
    for i in range(1, n + 1):
        edges.append((("w", i), ("w", i % n + 1)))
    verts = [(x, i) for x in "uv" for i in range(1, 5)] + [("w", i) for i in range(1, n + 1)]
    return verts + [("z", 0)], edges


def from_gamma(n, gamma):
    K = n // 2
    rho = [3] + [j + 5 for j in range(1, K)]
    lab = {("u", 1): 1, ("u", 2): K + 5, ("u", 3): 2, ("u", 4): K + 7,
           ("v", 1): 4, ("v", 2): K + 6, ("v", 3): 5, ("v", 4): K + 8,
           ("z", 0): K // 2 + K + 7}
    for j in range(K):
        lab[("w", 2 * j + 1)] = gamma[j] + K + 4
        lab[("w", 2 * j + 2)] = rho[j]
    return lab


def gamma_z_blocks(R):
    g = [7, 8, 6]
    for t in range(R):
        g += [4 * t + 10, 4 * t + 11, 4 * t + 12, 4 * t + 5]
    g += [4 * R + 12, 4 * R + 9, 4 * R + 14, 4 * R + 5, 4 * R + 10, 4 * R + 13]
    return g + list(range(4 * R + 15, 8 * R + 22))


def gamma_f_blocks(R):
    g = []
    for t in range(R + 1):
        g += [4 * t + 7, 4 * t + 8, 4 * t + 9, 5 if t == 0 else 4 * t + 2]
    g += [4 * R + 13, 4 * R + 10, 4 * R + 15, 4 * R + 6, 4 * R + 11, 4 * R + 14]
    return g + list(range(4 * R + 16, 8 * R + 24))


def gamma_z_lean(R, j):
    if j == 0:
        return 7
    if j == 1:
        return 8
    if j == 2:
        return 6
    if j < 4 * R + 3:
        t, i = (j - 3) // 4, (j - 3) % 4
        return 4 * t + 5 if i == 3 else 4 * t + 10 + i
    gadget = {4 * R + 3: 4 * R + 12, 4 * R + 4: 4 * R + 9, 4 * R + 5: 4 * R + 14,
              4 * R + 6: 4 * R + 5, 4 * R + 7: 4 * R + 10, 4 * R + 8: 4 * R + 13}
    return gadget.get(j, j + 6)


def gamma_f_lean(R, j):
    if j < 4 * R + 4:
        if j % 4 == 3:
            return 5 if j == 3 else 4 * (j // 4) + 2
        return 4 * (j // 4) + 7 + j % 4
    gadget = {4 * R + 4: 4 * R + 13, 4 * R + 5: 4 * R + 10, 4 * R + 6: 4 * R + 15,
              4 * R + 7: 4 * R + 6, 4 * R + 8: 4 * R + 11, 4 * R + 9: 4 * R + 14}
    return gadget.get(j, j + 6)


GAMMA_20 = [11, 7, 5, 10, 13, 6, 9, 12, 14, 15]
N16 = {"u": [3, 21, 14, 20], "v": [17, 19, 11, 8],
       "w": [24, 5, 22, 10, 23, 15, 1, 25, 6, 9, 12, 16, 2, 18, 4, 13]}


def labeling_16():
    lab = {(x, i): val for x in "uvw" for i, val in enumerate(N16[x], 1)}
    lab[("z", 0)] = 7
    return lab


def main():
    # 1. parity: the identity 2s = p + 3, and brute force on small 2-regular graphs
    for p in range(3, 400):
        two_s = 2 * (p + 1) - (p - 1)
        require(two_s == p + 3, "identity p=%d" % p)
    for lengths in [(3,), (4,), (5,), (6,), (7,), (3, 3), (3, 4), (4, 4)]:
        verts, edges = cycles_graph(lengths)
        sem = has_sem_labeling(verts, edges)
        require(len(verts) % 2 == 1 or not sem, "parity brute force %s" % (lengths,))
        if lengths in [(3,), (5,), (7,)]:
            require(sem, "odd cycle %s is SEMT" % (lengths,))

    count = 0
    verts, edges = graph(16)
    lab = labeling_16()
    require(set(lab) == set(verts) and is_sem(lab, edges), "n=16")
    sums = sorted(lab[a] + lab[b] for a, b in edges)
    require(sums[0] == 15 and sums[-1] == 38, "n=16 sum range")
    count += 1
    verts, edges = graph(20)
    lab = from_gamma(20, GAMMA_20)
    require(set(lab) == set(verts) and is_sem(lab, edges), "n=20")
    count += 1

    for R in range(0, 249):
        for n, blocks, lean in [(16 * R + 32, gamma_z_blocks, gamma_z_lean),
                                (16 * R + 36, gamma_f_blocks, gamma_f_lean)]:
            if n > 4000:
                continue
            g = blocks(R)
            require(len(g) == n // 2, "length n=%d" % n)
            require(g == [lean(R, j) for j in range(n // 2)], "Lean formula n=%d" % n)
            verts, edges = graph(n)
            lab = from_gamma(n, g)
            require(set(lab) == set(verts) and is_sem(lab, edges), "family n=%d" % n)
            count += 1

    print("%d labelings verified" % count)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
