"""Ordinary Baxter numbers use Chung, Graham, Hoggatt and Kleiman (1978),
J. Combin. Theory Ser. A 24, 382–394, doi:10.1016/0097-3165(78)90068-7.
The direct enumeration uses only the two avoidance conditions.
"""

from math import comb

def baxter_number(n):
    if n == 0:
        return 1
    numerator = sum(
        comb(n + 1, j - 1) * comb(n + 1, j) * comb(n + 1, j + 1)
        for j in range(1, n + 1)
    )
    denominator = (n + 1) * comb(n + 1, 2)
    quotient, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError(f"Nonintegral Baxter number at {n}")
    return quotient


def king_baxter_number(n):
    total = baxter_number(n)  # All blocks have length one.
    for k in range(1, n):
        excess = n - k
        orientations = sum(
            comb(k, j) * comb(excess - 1, j - 1) * 2**j
            for j in range(1, min(k, excess) + 1)
        )
        total += (-1)**excess * baxter_number(k) * orientations
    return total


def direct_count(n):
    def extend(prefix, unused):
        if not unused:
            return 1
        count = 0
        for c in unused:
            if prefix and abs(prefix[-1] - c) == 1:
                continue
            remaining = unused - {c}
            # Once b,c are adjacent, every unused d must occur to their right.
            if prefix:
                b = prefix[-1]
                if any(c < a < d < b or b < d < a < c
                       for a in prefix[:-1] for d in remaining):
                    continue
            count += extend(prefix + (c,), remaining)
        return count
    return extend((), set(range(n)))


def main():
    printed = [1, 1, 0, 0, 0, 2, 8, 32, 120, 468, 1858]
    calculated = [king_baxter_number(n) for n in range(16)]
    if calculated[:len(printed)] != printed:
        raise ValueError(f"Disagreement with Li and Kitaev: {calculated}")
    for n in range(12):
        observed = direct_count(n)
        if observed != calculated[n]:
            raise ValueError(f"Direct count at {n}: {observed} != {calculated[n]}")
    print("Direct enumeration OK through n=11; published counts OK through n=10.")
    print("n=0..15:", *calculated)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
