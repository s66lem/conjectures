#!/usr/bin/env python3
r"""Check the Floyd--Knuth reduction and compressed certificates with exact integers."""

from functools import cache
from itertools import combinations
from random import Random


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(size):
    return tuple(tuple(int(i == j) for j in range(size)) for i in range(size))


def apply_move(matrix, i, j, count):
    row = tuple(a + count * b for a, b in zip(matrix[i], matrix[j]))
    return matrix[:i] + (row,) + matrix[i + 1:]


def replay(size, moves):
    matrix = identity(size)
    for i, j, count in moves:
        require(count > 0 and (i != j or count == 1), "invalid generator block")
        matrix = apply_move(matrix, i, j, count)
    return matrix


def compress(size, moves):
    r"""Replace constant row-sum-level intervals by batched additions."""
    state = identity(size)
    block = identity(size)
    levels = [0] * size
    result = []
    events = 0

    def flush():
        order = sorted(range(size), key=levels.__getitem__, reverse=True)
        for i in order:
            for j, count in enumerate(block[i]):
                if i == j:
                    require(count == 1, "block diagonal changed")
                elif count:
                    require(levels[j] < levels[i], "block is not triangular")
                    result.append((i, j, count))

    for i, j, count in moves:
        require(count == 1, "compress expects individual generators")
        state = apply_move(state, i, j, 1)
        level = sum(state[i]).bit_length() - 1
        if level > levels[i]:
            flush()
            result.append((i, j, 1))
            block = identity(size)
            levels[i] = level
            events += 1
        else:
            block = apply_move(block, i, j, 1)
    flush()
    final_height = max(map(sum, state))
    length_bound = (events + 1) * (size * (size - 1) // 2) + events
    require(events <= size * (final_height.bit_length() - 1), "too many events")
    require(len(result) <= length_bound, "certificate length bound exceeded")
    require(all(count <= final_height for _, _, count in result), "oversize coefficient")
    require(replay(size, result) == state, "compressed replay differs")
    return result


class Reduction:
    r"""Construct the determinant-one target of an indexed X3C instance."""

    def __init__(self, universe_size, triples):
        self.triples = tuple(tuple(sorted(triple)) for triple in triples)
        count = len(self.triples)
        require(universe_size >= 3 and universe_size % 3 == 0, "bad universe size")
        self.cover_size = universe_size // 3
        require(count >= self.cover_size, "handle this trivial no-instance separately")
        self.gate = 0
        self.tokens = tuple(range(1, 1 + universe_size))
        self.bundles = tuple(range(1 + universe_size, 1 + universe_size + count))
        self.pad = 1 + universe_size + count
        self.copies = tuple(range(self.pad + 1, self.pad + 1 + count))
        self.target = self.pad + 1 + count
        self.size = self.target + 1
        for triple in self.triples:
            require(len(set(triple)) == len(triple) == 3, "bad triple cardinality")
            require(all(0 <= x < universe_size for x in triple), "bad element")

    def matrix(self):
        rows = [list(row) for row in identity(self.size)]
        rows[self.gate][self.target] = 1
        for token in self.tokens:
            rows[token][self.gate] = 1
            rows[self.target][token] = 1
        rows[self.pad][self.gate] = 3
        rows[self.target][self.pad] = len(self.triples) - self.cover_size
        for triple, bundle, copy in zip(self.triples, self.bundles, self.copies):
            rows[copy][self.gate] = 3
            rows[copy][bundle] = 1
            rows[copy][self.pad] = 1
            rows[self.target][bundle] = 1
            rows[self.target][copy] = 1
            for x in triple:
                token = self.tokens[x]
                rows[bundle][token] = 1
                rows[copy][token] = 1
        return tuple(map(tuple, rows))

    def witness(self, cover):
        cover = set(cover)
        elements = sorted(x for i in cover for x in self.triples[i])
        require(elements == list(range(len(self.tokens))), "not an exact cover")
        moves = []

        def add(i, j):
            moves.append((i, j, 1))

        for k, (bundle, copy) in enumerate(zip(self.bundles, self.copies)):
            if k not in cover:
                add(copy, bundle)
                add(copy, self.pad)
        for triple, bundle in zip(self.triples, self.bundles):
            for x in triple:
                add(bundle, self.tokens[x])
        for token in self.tokens:
            add(token, self.gate)
        for _ in range(3):
            add(self.pad, self.gate)
        add(self.gate, self.target)
        for k, (triple, bundle, copy) in enumerate(
            zip(self.triples, self.bundles, self.copies)
        ):
            add(self.target, copy)
            if k in cover:
                add(self.target, bundle)
                add(copy, bundle)
                add(copy, self.pad)
            else:
                for x in triple:
                    add(copy, self.tokens[x])
        return moves


def determinant(matrix):
    r"""Compute the determinant by fraction-free elimination."""
    rows = [list(row) for row in matrix]
    size = len(rows)
    sign, previous = 1, 1
    for k in range(size - 1):
        pivot_row = next((i for i in range(k, size) if rows[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            rows[k], rows[pivot_row] = rows[pivot_row], rows[k]
            sign = -sign
        pivot = rows[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = pivot * rows[i][j] - rows[i][k] * rows[k][j]
                quotient, remainder = divmod(numerator, previous)
                require(remainder == 0, "inexact Bareiss division")
                rows[i][j] = quotient
            rows[i][k] = 0
        previous = pivot
    return sign * rows[-1][-1]


def small_member(matrix, doubling=False):
    r"""Decide a small instance by trying every admissible last generator."""
    size = len(matrix)
    unit = identity(size)

    @cache
    def visit(current):
        if current == unit:
            return True
        for i, row in enumerate(current):
            if doubling and all(x % 2 == 0 for x in row):
                predecessor = tuple(x // 2 for x in row)
                if visit(current[:i] + (predecessor,) + current[i + 1:]):
                    return True
            for j, donor in enumerate(current):
                if i == j or row[i] <= donor[i]:
                    continue
                predecessor = tuple(a - b for a, b in zip(row, donor))
                if min(predecessor) >= 0:
                    if visit(current[:i] + (predecessor,) + current[i + 1:]):
                        return True
        return False

    try:
        return visit(matrix), visit.cache_info().currsize
    finally:
        visit.cache_clear()


def check_reduction():
    triples = list(combinations(range(6), 3))
    checked, yes = 0, 0
    for count in (2, 3):
        for family in combinations(triples, count):
            case = Reduction(6, family)
            target = case.matrix()
            require(determinant(target) == 1, "reduction produced determinant other than 1")
            for choice in combinations(range(count), case.cover_size):
                if len({x for i in choice for x in family[i]}) != 6:
                    continue
                witness = case.witness(choice)
                require(replay(case.size, witness) == target, "X3C witness failed to replay")
                compress(case.size, witness)
                yes += 1
            checked += 1
    print(f"Reduction: {checked} determinants and {yes} exact-cover factorizations checked")

    yes_case = Reduction(3, ((0, 1, 2),))
    no_case = Reduction(6, ((0, 1, 2), (0, 3, 4), (1, 3, 5)))
    for case, expected in ((yes_case, True), (no_case, False)):
        found, states = small_member(case.matrix())
        require(found == expected, "independent factor search disagrees with X3C")
        print(f"Independent membership search: {found} in {states} states")


def check_examples():
    good = ((1, 1, 1), (1, 1, 0), (1, 2, 2))
    bad = apply_move(good, 2, 1, -1)
    require(bad == ((1, 1, 1), (1, 1, 0), (0, 1, 2)), "wrong greedy move")
    require(small_member(good)[0], "3x3 member rejected")
    require(not small_member(bad)[0], "3x3 nonmember accepted")
    good2 = ((3, 1), (4, 4))
    bad2 = apply_move(good2, 1, 0, -1)
    require(small_member(good2, doubling=True)[0], "2x2 member rejected")
    require(not small_member(bad2, doubling=True)[0], "2x2 nonmember accepted")
    require(determinant(bad) == 1, "3x3 obstruction is not unimodular")
    print("Greedy counterexamples checked")


def check_compression():
    random = Random(20261130)
    for size in range(2, 7):
        for doubling in (False, True):
            for _ in range(15):
                moves = []
                for _ in range(125):
                    i = random.randrange(size)
                    j = random.randrange(size)
                    if doubling or i != j:
                        moves.append((i, j, 1))
                compress(size, moves)
    moves = [(1, 0, 1)] * 4096
    require(len(compress(2, moves)) < 30, "long repeated generator was not compressed")
    print("Compressed certificates checked on 151 factor words")


if __name__ == "__main__":
    check_reduction()
    check_examples()
    check_compression()
    print("ALL CHECKS PASSED")
