"""Finite checks for Curtis, Hogben and Roux, Question 7.9."""
from itertools import combinations
from random import Random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def dominates(adj, subset):
    covered = subset
    for v in vertices(subset):
        covered |= adj[v]
    return covered == (1 << len(adj)) - 1


def fort(adj, subset):
    return bool(subset) and all(
        (neighbours & subset).bit_count() != 1
        for v, neighbours in enumerate(adj) if not subset & (1 << v)
    )


def parameters(adj):
    subsets = range(1 << len(adj))
    forts = [f for f in subsets if fort(adj, f)]
    zir = [all(any(f & s == 1 << v for f in forts) for v in vertices(s))
           for s in subsets]
    # ZIr is hereditary: shrinking a set preserves its surviving private forts.
    maximal = (s for s in subsets if zir[s] and all(
        not zir[s | (1 << v)] for v in range(len(adj)) if not s & (1 << v)
    ))
    return (min(s.bit_count() for s in subsets if dominates(adj, s)),
            max(s.bit_count() for s in maximal))


def construct(adj):
    subset = 0
    for leaf, neighbours in enumerate(adj):
        if neighbours.bit_count() == 1 and not (subset & ((1 << leaf) | neighbours)):
            subset |= neighbours
    # Adding an undominated vertex leaves every old outside neighbourhood intact.
    for v, neighbours in enumerate(adj):
        if not subset & ((1 << v) | neighbours):
            require(neighbours.bit_count() != 1, "undominated leaf")
            subset |= 1 << v
    return subset


def check_private_forts(adj, subset):
    outside = ((1 << len(adj)) - 1) ^ subset
    exceptional = {}
    for w in vertices(subset):
        neighbours = adj[w] & outside
        if not adj[w] or neighbours.bit_count() >= 2:
            continue
        require(neighbours.bit_count() == 1, "suitability at a nonisolated vertex")
        leaf = neighbours.bit_length() - 1
        require(adj[leaf] == 1 << w, "outside neighbour must be a leaf")
        exceptional[w] = neighbours
    for v in vertices(subset):
        candidate = outside | (1 << v)
        for w, leaf_bit in exceptional.items():
            if w != v and not adj[w] & (1 << v):
                candidate &= ~leaf_bit
        require(fort(adj, candidate), "constructed set must be a fort")
        require(candidate & subset == 1 << v, "fort must be private")


def check_graph(adj, brute=True):
    subset = construct(adj)
    require(dominates(adj, subset), "constructed set must dominate")
    check_private_forts(adj, subset)
    if brute:
        gamma, upper = parameters(adj)
        require(gamma <= subset.bit_count() <= upper, "cardinality bounds")


def main():
    exhaustive = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            check_graph(graph(n, (pairs[i] for i in vertices(mask))))
            exhaustive += 1
    print(f"Exhaustive: {exhaustive} labelled graphs on 0–5 vertices", flush=True)

    rng = Random(99)
    for n in range(6, 10):
        for _ in range(150):
            density = rng.choice([0.15, 0.25, 0.4, 0.6])
            check_graph(graph(n, (e for e in combinations(range(n), 2) if rng.random() < density)))
    print("Brute force and construction: 600 seeded graphs on 6–9 vertices", flush=True)

    for n in range(10, 17):
        for _ in range(300):
            core = rng.randint(1, n)
            edges = [e for e in combinations(range(core), 2) if rng.random() < 0.3]
            edges.extend((rng.randrange(v), v) for v in range(core, n))
            check_graph(graph(n, edges), brute=False)
    print("Construction and private forts: 2100 seeded graphs on 10–16 vertices", flush=True)

    for n, expected in [(2, 1), (4, 2)]:
        adj = graph(n, ((v, v + 1) for v in range(n - 1)))
        require(parameters(adj) == (expected, expected), f"sharpness on P{n}")
    print("Sharpness: K2 = (1, 1), P4 = (2, 2)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
