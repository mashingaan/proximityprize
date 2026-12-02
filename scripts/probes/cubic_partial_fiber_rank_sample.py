"""Exact quotient-rank experiment for the (14, 14, 15) profile.

Author: Mikhail Izhutkin (@mashingaan)
"""

from collections import Counter
from math import prod
from random import Random


PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
)
SIZES = (14, 14, 15)


def grid(p):
    for candidate in range(2, 100):
        root = pow(candidate, (p - 1) // 64, p)
        if pow(root, 32, p) != 1 and pow(root, 64, p) == 1:
            return [pow(root, k, p) for k in range(64)]
    raise ValueError("No primitive 64th root found")


def partitions(values, p):
    yield [(j + 32) % 64 for j in range(64)], [x * x % p for x in values]
    for k in range(64):
        partners = [(k - j) % 64 for j in range(64)]
        yield partners, [(x + values[i]) % p for x, i in zip(values, partners)]


def quotient_status(rows, p):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                inverse = pow(row[i], -1, p)
                pivots[i] = [value * inverse % p for value in row]
                break
            scale = row[i]
            row = [(a - scale * b) % p for a, b in zip(row, pivots[i])]
    return len(pivots), 4 in pivots


def quotient_rows(colors, partners, values, p):
    for color, support in enumerate(colors):
        for j in sorted(support):
            if j > partners[j] or partners[j] not in support:
                continue
            y = values[j]
            factors = [
                prod((y - values[i]) % p for i in other) % p
                if label != color else 0
                for label, other in enumerate(colors)
            ]
            a, b, c = factors
            if color == 0:
                yield [0, 0, b, y * b % p, -c % p]
            elif color == 1:
                yield [a, y * a % p, 0, 0, -c % p]
            else:
                yield [a, y * a % p, -b % p, -y * b % p, 0]


def trial(p, tests, colors):
    results = [quotient_status(quotient_rows(colors, *test, p), p) for test in tests]
    return (
        results[0][1],
        any(excluded for _, excluded in results[1:]),
        any(rank == 5 for rank, _ in results),
        any(rank == 4 and not excluded for rank, excluded in results),
    )


def supports(rng, doubles=None):
    colors = [set(), set(), set()]
    if doubles is None:
        indices = rng.sample(range(64), sum(SIZES))
        return [set(indices[:14]), set(indices[14:28]), set(indices[28:])]
    pairs = rng.sample(range(32), sum(SIZES) - sum(doubles))
    for support, size, double in zip(colors, SIZES, doubles):
        for _ in range(double):
            j = pairs.pop()
            support.update((j, j + 32))
        for _ in range(size - 2 * double):
            support.add(pairs.pop() + 32 * rng.randrange(2))
    return colors


def main():
    for p in PRIMES:
        tests = list(partitions(grid(p), p))
        assert len(tests) == 65
        assert all(
            partners[partners[j]] == j and values[j] == values[partners[j]]
            for partners, values in tests for j in range(64)
        )
        assert sum(partners[j] == j for partners, _ in tests for j in range(64)) == 64
        assert quotient_status([[1, 0, 0, 0, 0], [1, 0, 0, 0, 1]], p) == (2, True)
        assert quotient_status([[1, 0, 0, 0, 1], [1, 0, 0, 0, 1]], p) == (1, False)
        assert quotient_status([[1, 0, 0, 0, 0], [1, 0, 0, 0, 1],
                                [0, 1, 0, 0, 1]], p) == (3, True)
        # Three fibers of a fractional linear transform of X^8.
        known = [set(range(i, 64, 8)) for i in range(3)]
        assert not any(trial(p, tests, known)[:2])
        for doubles in (None, (4, 4, 4), (7, 7, 0)):
            rng = Random(859)
            counts = Counter(trial(p, tests, supports(rng, doubles)) for _ in range(256))
            print(
                f"p={p} doubles={doubles} n={sum(counts.values())} "
                f"antipodal={sum(n for (a, _, _, _), n in counts.items() if a)} "
                f"reflection={sum(n for (_, r, _, _), n in counts.items() if r)} "
                f"either={sum(n for (a, r, _, _), n in counts.items() if a or r)} "
                f"rank_five={sum(n for (_, _, f, _), n in counts.items() if f)} "
                f"lower_rank_only={sum(n for (a, r, f, _), n in counts.items() if (a or r) and not f)} "
                f"surviving_unique={sum(n for (a, r, _, u), n in counts.items() if u and not (a or r))}"
            )


if __name__ == "__main__":
    main()
