"""Finite checks for Bera–Paul–Subramanian Conjecture 1. Python standard library."""

from collections import Counter
from itertools import combinations, combinations_with_replacement


def check(condition, message):
    if not condition:
        raise SystemExit(f"FAILED: {message}")


def hypotheses(counts):
    low, high = min(counts), max(counts)
    if not all(counts.get(d, 0) > 0 for d in range(low, high + 1)):
        return False
    if counts.get(high - 1, 0) < max(high, counts[high]):
        return False
    return sum((-1) ** (high - d) * d * n for d, n in counts.items()) == 0


def bipartite(left, right):
    """Gale–Ryser for a pair of nonnegative degree lists."""
    if sum(left) != sum(right):
        return False
    prefix = 0
    for size, degree in enumerate(sorted(left, reverse=True), 1):
        prefix += degree
        if prefix > sum(min(size, r) for r in right):
            return False
    return True


def realizable(counts):
    low, high = min(counts), max(counts)

    def extend(d, previous_up):
        if d > high:
            return True
        # Each vertex needs distinct neighbors on either side.
        least_down = max(0, d - counts.get(d + 1, 0))
        most_down = min(d, counts.get(d - 1, 0))
        for down in combinations_with_replacement(range(least_down, most_down + 1), counts[d]):
            if bipartite(previous_up, down) and extend(d + 1, tuple(d - x for x in down)):
                return True
        return False

    return extend(low, ())


def sequences(order):
    """Enumerate positive multiplicities on every interval 1 <= m < M < order."""
    for high in range(2, order):
        for low in range(1, high):
            for cuts in combinations(range(1, order), high - low):
                yield {d: b - a for d, a, b in
                       zip(range(low, high + 1), (0,) + cuts, cuts + (order,))}


def degree_tuple(counts):
    return tuple(d for d in sorted(counts) for _ in range(counts[d]))


def brute_force(order):
    pairs = list(combinations(range(order), 2))
    any_graph, connected = set(), set()
    for mask in range(1 << len(pairs)):
        neighbors = [set() for _ in range(order)]
        for i, (a, b) in enumerate(pairs):
            if mask & (1 << i):
                neighbors[a].add(b)
                neighbors[b].add(a)
        degrees = tuple(map(len, neighbors))
        if 0 in degrees or any(abs(degrees[a] - degrees[b]) != 1
                               for a in range(order) for b in neighbors[a]):
            continue
        key = tuple(sorted(degrees))
        any_graph.add(key)
        seen, stack = {0}, [0]
        while stack:
            unseen = neighbors[stack.pop()] - seen
            seen.update(unseen)
            stack.extend(unseen)
        if len(seen) == order:
            connected.add(key)
    return any_graph, connected


def family_a(k):
    return {1: 3*k, 2: k, 3: 5*k, 4: 4*k}


def family_b(k):
    return {1: 1, 2: 2, 3: 1, 4: 5*k, 5: 4*k}


def main():
    a, b = family_a(1), family_b(1)
    c = {2: 2, 3: 1, 4: 6, 5: 5}
    d_connected = {1: 4, 2: 2}
    for counts in (a, b, c):
        check(hypotheses(counts) and not realizable(counts), f"counterexample {counts}")
    check(5*c[5] > 4*c[4], "capacity obstruction in C")

    for k in range(1, 60):
        fa, fb = family_a(k), family_b(k)
        check(hypotheses(fa) and fa[1] > 2*fa[2], f"pendant obstruction, k={k}")
        check(hypotheses(fb) and fb[1] <= fb[2] and fb[3] > 0 and fb[2] < 3
              and 5*fb[5] == 4*fb[4], f"saturation obstruction, k={k}")
        flows = (0, 1, 3, 0, 20*k, 0)
        check(all(flows[d-1] + flows[d] == d*fb[d] for d in fb), f"layer flows, k={k}")
    print("A, B and C pass the hypotheses and fail realization. Family checks pass for 1 <= k <= 59.")

    for order in range(1, 7):
        any_graph, connected = brute_force(order)
        for counts in sequences(order):
            key = degree_tuple(counts)
            check(realizable(counts) == (key in any_graph), f"brute force comparison: {counts}")
            if order < 6 and hypotheses(counts):
                check(key in connected, f"connected minimality: {counts}")
    key = degree_tuple(d_connected)
    check(hypotheses(d_connected) and key in any_graph and key not in connected, "connected D")
    print("All labelled graphs through order 6 agree with the layer test. Connected minimum is 6.")

    bad = []
    totals = Counter()
    for order in range(1, 14):
        for counts in sequences(order):
            if hypotheses(counts):
                totals[order] += 1
                if not realizable(counts):
                    bad.append(degree_tuple(counts))
    check(sorted(bad) == sorted(map(degree_tuple, (a, b))), f"minimal counterexamples: {bad}")
    print(f"Through order 12: {sum(totals[n] for n in range(1, 13))} eligible, all realizable.")
    print(f"Order 13: {totals[13]} eligible, exactly A and B fail.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
