"""Exact quotient-rank experiment for the (14, 14, 15) profile.

Author: Mikhail Izhutkin (@mashingaan)
"""

from collections import Counter
from itertools import combinations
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
    yield [(j + 32) % 64 for j in range(64)], [x * x % p for x in values], [0, 1]
    for k in range(64):
        partners = [(k - j) % 64 for j in range(64)]
        yield partners, [(x + values[i]) % p for x, i in zip(values, partners)], [
            -4 * values[k] % p, 0, 1
        ]


def quotient_pivots(rows, p):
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
    return pivots


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def multiply(left, right, p):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i + j] = (result[i + j] + x * y) % p
    return trim(result)


def subtract(left, right, p, scale=1):
    result = left + [0] * max(0, len(right) - len(left))
    for i, value in enumerate(right):
        result[i] = (result[i] - scale * value) % p
    return trim(result)


def branch_times_square(poly, branch, p):
    if len(poly) < len(branch):
        return False
    remainder = poly.copy()
    quotient = [0] * (len(poly) - len(branch) + 1)
    for i in reversed(range(len(quotient))):
        coefficient = remainder[i + len(branch) - 1]
        quotient[i] = coefficient
        for j, value in enumerate(branch):
            remainder[i + j] = (remainder[i + j] - coefficient * value) % p
    if any(remainder) or len(quotient) % 2 == 0:
        return False
    leading = quotient[-1]
    if pow(leading, (p - 1) // 2, p) != 1:
        return False
    inverse = pow(leading, -1, p)
    monic = [coefficient * inverse % p for coefficient in quotient]
    degree = (len(monic) - 1) // 2
    root = [0] * degree + [1]
    half = (p + 1) // 2
    for i in reversed(range(degree)):
        middle = sum(root[j] * root[degree + i - j] for j in range(i + 1, degree))
        root[i] = (monic[degree + i] - middle) * half % p
    return multiply(root, root, p) == monic


def discriminant_passes(pivots, colors, values, branch, p):
    solution = [0] * 4 + [1]
    for i in reversed(range(4)):
        solution[i] = -sum(pivots[i][j] * solution[j] for j in range(i + 1, 5)) % p
    locators = []
    for support in colors:
        locator = [1]
        for i in sorted(support):
            locator = multiply(locator, [-values[i] % p, 1], p)
        locators.append(locator)
    a = multiply(locators[0], solution[:2], p)
    b = multiply(locators[1], solution[2:4], p)
    # The normalized coefficient of the third fiber is one.
    trace = subtract(subtract(a, b, p, scale=-1), locators[2], p)
    discriminant = subtract(multiply(trace, trace, p), multiply(a, b, p), p, scale=4)
    return branch_times_square(discriminant, branch, p)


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


def trial(p, tests, colors, check_discriminant=True):
    results = [
        quotient_pivots(quotient_rows(colors, partners, values, p), p)
        for partners, values, _ in tests
    ]
    excluded = any(4 in pivots for pivots in results)
    unique = [
        (pivots, values, branch)
        for pivots, (_, values, branch) in zip(results, tests)
        if len(pivots) == 4 and 4 not in pivots
    ]
    discriminant_excluded = check_discriminant and not excluded and any(
        not discriminant_passes(pivots, colors, values, branch, p)
        for pivots, values, branch in unique
    )
    return (
        4 in results[0],
        any(4 in pivots for pivots in results[1:]),
        any(len(pivots) == 5 for pivots in results),
        bool(unique),
        discriminant_excluded,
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


def signed_fibers(colors, values, p):
    """Recover the three grid fibers, or reject the prescribed support."""
    tables = [
        [prod((x - values[i]) % p for i in support) % p for x in values]
        for support in colors
    ]
    a, b, c = tables

    def interpolate(indices, divisor, sign):
        i, j = sorted(indices)[:2]
        vi = sign * c[i] * pow(divisor[i], -1, p) % p
        vj = sign * c[j] * pow(divisor[j], -1, p) % p
        slope = (vj - vi) * pow((values[j] - values[i]) % p, -1, p) % p
        return (vi - slope * values[i]) % p, slope

    u0, u1 = interpolate(colors[1], a, 1)
    v0, v1 = interpolate(colors[0], b, -1)
    if not (u1 or v1) or (u1 and v1 and (u0 * v1 - u1 * v0) % p == 0):
        return None
    found = [set(), set(), set()]
    for i, x in enumerate(values):
        px = a[i] * (u0 + u1 * x) % p
        qx = b[i] * (v0 + v1 * x) % p
        if (px - qx) % p != c[i] or (px == qx == 0):
            return None
        if px == 0:
            found[0].add(i)
        elif qx == 0:
            found[1].add(i)
        elif px == qx:
            found[2].add(i)
    return found


def sample(p, tests, values, doubles):
    rng = Random(859)
    counts = Counter()
    exact = 0
    for _ in range(256):
        colors = supports(rng, doubles)
        result = trial(p, tests, colors)
        counts[result] += 1
        if signed_fibers(colors, values, p) == colors:
            assert not (result[0] or result[1] or result[4])
            exact += 1
    return counts, exact


def fixed_pair_fibers(a_support, b_support, values, p, anchor, *, rank_only=False):
    """Search all third fibers of size 15 containing a prescribed grid point."""
    available = sorted(set(range(len(values))) - a_support - b_support)
    if anchor not in available:
        raise ValueError("The third-fiber anchor must lie outside the first two fibers")
    ratios = {}
    for i in available:
        x = values[i]
        a = prod((x - values[j]) % p for j in a_support) % p
        b = prod((x - values[j]) % p for j in b_support) % p
        ratios[i] = a * pow(b, -1, p) % p
    fibers = set()
    if rank_only:
        for ratio, count in Counter(ratios.values()).items():
            if count != 14:
                continue
            hits = {i for i, r in ratios.items() if r == ratio}
            extra_sites = set(available) - hits if anchor in hits else {anchor}
            fibers.update(tuple(sorted(hits | {i})) for i in extra_sites)
    if len(set(ratios.values())) < 15:
        return fibers

    x0 = values[anchor]
    r0 = ratios[anchor]
    heights = {
        i: (values[i] - x0) * pow((r - r0) % p, -1, p) % p
        for i, r in ratios.items() if r != r0
    }
    if len(heights) < 14:
        return fibers

    seen = set()
    # The 14 non-anchor roots must put two points in one of 13 blocks.
    remaining = list(heights)
    blocks = [remaining[i::13] for i in range(13)]
    for i, j in (pair for block in blocks for pair in combinations(block, 2)):
        slope = (heights[j] - heights[i]) * pow((values[j] - values[i]) % p, -1, p) % p
        intercept = (heights[i] - slope * values[i]) % p
        if (slope * x0 + intercept) % p == 0 or (slope, intercept) in seen:
            continue
        seen.add((slope, intercept))
        c_support = {anchor}
        c_support.update(
            k for k, height in heights.items()
            if (slope * values[k] + intercept) % p == height
        )
        colors = [a_support, b_support, c_support]
        if len(c_support) == 15 and (rank_only or signed_fibers(colors, values, p) == colors):
            fibers.add(tuple(sorted(c_support)))
    return fibers


def main():
    modular_survivors = {}
    for p in PRIMES:
        values = grid(p)
        tests = list(partitions(values, p))
        assert len(tests) == 65
        assert all(
            partners[partners[j]] == j and values[j] == values[partners[j]]
            for partners, values, _ in tests for j in range(64)
        )
        assert sum(partners[j] == j for partners, _, _ in tests for j in range(64)) == 64
        assert set(quotient_pivots([[1, 0, 0, 0, 0], [1, 0, 0, 0, 1]], p)) == {0, 4}
        assert set(quotient_pivots([[1, 0, 0, 0, 1], [1, 0, 0, 0, 1]], p)) == {0}
        assert branch_times_square([0, 4, 4, 1], [0, 1], p)
        assert not branch_times_square([1, 4, 4, 1], [0, 1], p)
        assert not branch_times_square([0, 5, 4, 1], [0, 1], p)
        # Three fibers of a fractional linear transform of X^8.
        known = [set(range(i, 64, 8)) for i in range(3)]
        assert not any(trial(p, tests, known, check_discriminant=False)[:2])
        partial = [known[0] - {0}, known[1] - {1}, known[2]]
        assert signed_fibers(partial, values, p) == known
        for doubles in (None, (4, 4, 4), (7, 7, 0)):
            counts, exact = sample(p, tests, values, doubles)
            print(
                f"p={p} doubles={doubles} n={sum(counts.values())} "
                f"antipodal={sum(n for (a, _, _, _, _), n in counts.items() if a)} "
                f"reflection={sum(n for (_, r, _, _, _), n in counts.items() if r)} "
                f"either={sum(n for (a, r, _, _, _), n in counts.items() if a or r)} "
                f"rank_five={sum(n for (_, _, f, _, _), n in counts.items() if f)} "
                f"lower_rank_only={sum(n for (a, r, f, _, _), n in counts.items() if (a or r) and not f)} "
                f"discriminant_only={sum(n for (_, _, _, _, d), n in counts.items() if d)} "
                f"surviving_unique={sum(n for (a, r, _, u, d), n in counts.items() if u and not (a or r or d))} "
                f"exact_signed={exact}"
            )
        pair = Random(860).sample(range(1, 64), 28)
        for label, a, b in (
            ("random", set(pair[:14]), set(pair[14:])),
            ("closed", set(range(1, 8)) | set(range(33, 40)),
             set(range(8, 15)) | set(range(40, 47))),
        ):
            answers = fixed_pair_fibers(a, b, values, p, anchor=0)
            rank_candidates = fixed_pair_fibers(a, b, values, p, anchor=0, rank_only=True)
            assert answers <= rank_candidates
            modular_survivors.setdefault(label, rank_candidates.copy()).intersection_update(rank_candidates)
            print(
                f"p={p} fixed_pair={label} anchored_third_fibers={sorted(answers)} "
                f"rank_candidates={len(rank_candidates)}"
            )


    for label, survivors in modular_survivors.items():
        print(f"fixed_pair={label} char_zero_rank_candidates={len(survivors)}")


if __name__ == "__main__":
    main()
