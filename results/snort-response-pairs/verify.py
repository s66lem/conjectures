"""Check Snort response maps by legal play, permutations and cycle-type enumeration."""

from functools import cache
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def graph(n, edges):
    rows = [0] * n
    for u, v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


def ladder(n):
    return graph(n, ((u, (u + d) % n) for u in range(n) for d in (1, n // 2)))


def closed(rows, u, v):
    return u == v or bool(rows[u] & (1 << v))


def criterion(rows, reply):
    n = len(rows)
    return (len(set(reply)) == n
            and all(not closed(rows, x, reply[x]) for x in range(n))
            and all(closed(rows, w, reply[u]) == closed(rows, u, reply[w])
                    for u, w in combinations(range(n), 2)))


def legal(rows, own, other, x):
    return not ((own | other) & (1 << x) or rows[x] & other)


def strategy_wins(rows, reply):
    # Each blue set determines the red set as its image under the fixed map.
    pending = [(0, 0)]
    seen = set()
    while pending:
        blue, red = pending.pop()
        if blue in seen:
            continue
        seen.add(blue)
        for x, y in enumerate(reply):
            if legal(rows, blue, red, x):
                new_blue = blue | (1 << x)
                if not legal(rows, red, new_blue, y):
                    return False
                pending.append((new_blue, red | (1 << y)))
    return True


def first_wins(rows):
    @cache
    def win(own, other):
        return any(legal(rows, own, other, x) and not win(other, own | (1 << x))
                   for x in range(len(rows)))

    return win(0, 0)


def is_isomorphism(rows, target, p):
    return all(((rows[u] >> v) & 1) == ((target[p[u]] >> p[v]) & 1)
               for u, v in combinations(range(len(rows)), 2))


def opposable(rows):
    # Add one transposition at a time, checking edges incident to its endpoints.
    n = len(rows)
    f = [None] * n

    def extend(free):
        if not free:
            return True
        u = min(free)
        for v in sorted(free - {u}):
            if closed(rows, u, v):
                continue
            f[u], f[v] = v, u
            compatible = all(((rows[a] >> x) & 1) == ((rows[f[a]] >> f[x]) & 1)
                             for a in range(n) if f[a] is not None for x in (u, v))
            if compatible and extend(free - {u, v}):
                return True
            f[u] = f[v] = None
        return False

    return n % 2 == 0 and extend(set(range(n)))


def cycle_types(n, largest):
    if n == 0:
        yield ()
    for size in range(min(n, largest), 1, -1):
        for tail in cycle_types(n - size, size):
            yield (size,) + tail


def permitted_graphs(cycles):
    reply = []
    for size in cycles:
        start = len(reply)
        reply.extend(start + (i + 1) % size for i in range(size))
    n = len(reply)
    parent = {}

    def pair(u, v):
        return min(u, v), max(u, v)

    def root(p):
        while parent.setdefault(p, p) != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p

    for x in range(n):
        for y in range(n):
            a, b = root(pair(reply[x], y)), root(pair(x, reply[y]))
            parent[a] = b
    on = {root((x, x)) for x in range(n)}
    off = {root(pair(x, reply[x])) for x in range(n)}
    if on & off:
        return
    free = sorted({root(p) for p in list(parent)} - on - off)
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(free)):
        selected = on | {p for i, p in enumerate(free) if mask & (1 << i)}
        yield reply, graph(n, (p for p in edges if root(p) in selected))


def main():
    wagner = ladder(8)
    require(not any(all(p[p[x]] == x and not closed(wagner, x, p[x]) for x in range(8))
                    and is_isomorphism(wagner, wagner, p) for p in permutations(range(8))),
            "permutation search found an opposition of V8")
    print("V8: all 40320 permutations checked")
    for n in (8, 16, 24):
        rows = ladder(n)
        reply = [(x + (n // 4 if x % 2 == 0 else -n // 4)) % n for x in range(n)]
        require(criterion(rows, reply) and strategy_wins(rows, reply), f"M{n}: strategy")
        if n <= 16:
            require(not opposable(rows), f"M{n}: opposition")
        print(f"M{n}: winning reply confirmed by exhaustive play")

    example = graph(6, [(0, 1), (1, 2), (3, 4), (4, 5), (3, 5)])
    require(not first_wins(example), "P3 + K3: first player can win")
    require(not any(criterion(example, p) for p in permutations(range(6))), "P3 + K3: reply map")
    print("P3 + K3: second player wins, no winning fixed reply map")

    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        maps = list(product(range(n), repeat=n) if n <= 4 else permutations(range(n)))
        for mask in range(1 << len(edges)):
            rows = graph(n, (e for i, e in enumerate(edges) if mask & (1 << i)))
            for reply in maps:
                require(criterion(rows, reply) == strategy_wins(rows, reply),
                        f"criterion disagreement for n={n}, mask={mask}, map={reply}")
    print("Criterion agrees with legal play on all labelled graphs through n=5")
    print("All maps tested through n=4; all permutations tested at n=5")

    # Involutions already give oppositions, including the empty permutation.
    for n in range(9):
        count = 0
        for cycles in cycle_types(n, n):
            if all(k == 2 for k in cycles):
                continue
            for reply, rows in permitted_graphs(cycles):
                require(criterion(rows, reply), "invalid closed-neighborhood matrix")
                if not opposable(rows):
                    require(n == 8 and any(is_isomorphism(rows, wagner, p)
                                           for p in permutations(range(n))), "unexpected graph")
                    count += 1
        require((count > 0) == (n == 8), f"unexpected count at n={n}")
        print(f"n={n}: {count} counterexamples for the chosen cycle representatives")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

