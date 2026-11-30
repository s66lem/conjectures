"""Check the constructive labeling on every edge partition of every graph on four vertices."""

from itertools import combinations, permutations


def label_parts(vertex_labels, parts):
    """Reserve the first edge of each part and assign its label by partial weight."""
    part_vertices = [{v for edge in part for v in edge} for part in parts]
    edge_labels = {}
    next_label = len(vertex_labels) + 1
    for part in parts:
        for edge in part[1:]:
            edge_labels[edge] = next_label
            next_label += 1
    partial = [
        sum(vertex_labels[v] for v in vertices) + sum(edge_labels[e] for e in part[1:])
        for vertices, part in zip(part_vertices, parts, strict=True)
    ]
    for i in sorted((i for i, part in enumerate(parts) if part), key=partial.__getitem__):
        edge_labels[parts[i][0]] = next_label
        next_label += 1
    return edge_labels


def check(vertex_labels, parts):
    edges = label_parts(vertex_labels, parts)
    labels = [*vertex_labels, *edges.values()]
    if sorted(labels) != list(range(1, len(vertex_labels) + sum(map(len, parts)) + 1)):
        raise ValueError("Total labeling is not a bijection", vertex_labels, parts, edges)
    weights = []
    for part in parts:
        vertices = set().union(*part)
        weights.append(sum(vertex_labels[v] for v in vertices) + sum(edges[e] for e in part))
    if len(set(weights)) != len(parts):
        raise ValueError("Repeated subgraph weight", vertex_labels, parts, weights)
    order = sorted(
        (i for i, part in enumerate(parts) if part),
        key=lambda i: weights[i] - edges[parts[i][0]],
    )
    if any(weights[i] >= weights[j] for i, j in zip(order, order[1:])):
        raise ValueError("Weights out of order", vertex_labels, parts, weights)
    return weights


def partitions(edges):
    """Insert the first edge either in a singleton part or in an existing part."""
    if not edges:
        yield ()
        return
    first, *rest = edges
    for parts in partitions(rest):
        yield ((first,), *parts)
        for i, part in enumerate(parts):
            yield (*parts[:i], (first, *part), *parts[i + 1 :])


def main():
    # The disjoint edges have equal endpoint sums. The two reserved labels break the tie.
    if check((1, 2, 3, 4), (((0, 3),), ((1, 2),))) != [10, 11]:
        raise ValueError("Tie case failed")
    # A genuine ASD of K4, into stars with one, two and three edges.
    stars = tuple(tuple((i, j) for i in range(j)) for j in (1, 2, 3))
    if check((4, 3, 2, 1), ((), *stars)) != [0, *check((4, 3, 2, 1), stars)]:
        raise ValueError("Empty first part failed")
    if check((), ()) != [] or check((1,), ((),)) != [0]:
        raise ValueError("Edgeless graph failed")

    possible_edges = tuple(combinations(range(4), 2))
    cases = 0
    for size in range(1, len(possible_edges) + 1):
        for graph in combinations(possible_edges, size):
            for parts in partitions(graph):
                for vertex_labels in permutations(range(1, 5)):
                    check(vertex_labels, parts)
                    cases += 1
    if cases != 21024:
        raise ValueError("Incomplete enumeration", cases)
    print(f"PASS: {cases} graph/partition/vertex-label combinations, tied sums, and a K4 ASD.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
