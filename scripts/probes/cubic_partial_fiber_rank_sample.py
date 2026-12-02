"""Exact quotient-rank experiment for the (14, 14, 15) profile.

Author: Mikhail Izhutkin (@mashingaan)
"""

import sys
from collections import Counter
from itertools import combinations, product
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


def unanchored_pair_fibers(a_support, b_support, values, p, *, rank_only=False):
    """Enumerate all third fibers without prescribing a point of C."""
    available = sorted(set(range(len(values))) - a_support - b_support)
    ratios = {}
    for i in available:
        x = values[i]
        a = prod((x - values[j]) % p for j in a_support) % p
        b = prod((x - values[j]) % p for j in b_support) % p
        ratios[i] = a * pow(b, -1, p) % p

    fibers = set()
    if rank_only:
        for ratio, count in Counter(ratios.values()).items():
            if count == 14:
                hits = {i for i in available if ratios[i] == ratio}
                fibers.update(tuple(sorted(hits | {i})) for i in set(available) - hits)
    if len(set(ratios.values())) < 15:
        return fibers

    rows = {
        i: [r, r * values[i] % p, p - 1, -values[i] % p]
        for i, r in ratios.items()
    }
    seen = set()
    for block in (available[i::7] for i in range(7)):
        for triple in combinations(block, 3):
            pivots = quotient_pivots([rows[i] for i in triple], p)
            if len(pivots) != 3:
                continue
            solution = [int(i not in pivots) for i in range(4)]
            for pivot in sorted(pivots, reverse=True):
                solution[pivot] = -sum(
                    pivots[pivot][k] * solution[k] for k in range(pivot + 1, 4)
                ) % p
            u0, u1, v0, v1 = solution
            if (u0 * v1 - u1 * v0) % p == 0:
                continue
            key = tuple(solution)
            if key in seen:
                continue
            seen.add(key)
            hits = {
                i for i, r in ratios.items()
                if (r * (u0 + u1 * values[i]) - v0 - v1 * values[i]) % p == 0
            }
            colors = [a_support, b_support, hits]
            if len(hits) == 15 and (rank_only or signed_fibers(colors, values, p) == colors):
                fibers.add(tuple(sorted(hits)))
    return fibers


def half_turn_square_symmetry(a_support, b_support):
    """Check whether a cyclotomic symmetry preserving the pair squares to a half-turn."""
    occupied = a_support | b_support
    pivot = min(a_support)
    for t in range(1, 64, 2):
        if t * t % 64 != 1:
            continue
        for target in occupied:
            b = (target - t * pivot) % 64
            if (t + 1) * b % 64 != 32:
                continue
            image_a = {(t * j + b) % 64 for j in a_support}
            image_b = {(t * j + b) % 64 for j in b_support}
            if ((image_a, image_b) == (a_support, b_support)
                    or (image_a, image_b) == (b_support, a_support)):
                return True
    return False


def support_pair_stabilizer(a_support, b_support):
    occupied = a_support | b_support
    pivot = min(a_support)
    for multiplier in range(1, 64, 2):
        for target in occupied:
            offset = (target - multiplier * pivot) % 64
            image_a = {(multiplier * i + offset) % 64 for i in a_support}
            if image_a != a_support and image_a != b_support:
                continue
            image_b = {(multiplier * i + offset) % 64 for i in b_support}
            if image_a | image_b == occupied:
                yield multiplier, offset


def compatible_stabilizer_orbit(support, stabilizer):
    second = None
    for multiplier, offset in stabilizer:
        image = {(multiplier * i + offset) % 64 for i in support}
        if image == support:
            continue
        if second is None:
            if len(image & support) > 2:
                return False
            second = image
        elif image != second:
            return False
    return True


def antipodally_closed(support):
    return all((i + 32) % 64 in support for i in support)


def mixed_pair_middle_fibers(a_support, c_support, values, p):
    """Enumerate the rank candidates for B with A and C prescribed."""
    heights = {}
    for i in sorted(set(range(len(values))) - a_support - c_support):
        x = values[i]
        a = prod((x - values[j]) % p for j in a_support) % p
        c = prod((x - values[j]) % p for j in c_support) % p
        heights[i] = c * pow(a, -1, p) % p

    available = list(heights)
    blocks = [available[i::13] for i in range(13)]
    seen = set()
    fibers = set()
    for block in blocks:
        for i, j in combinations(block, 2):
            dx = (values[j] - values[i]) % p
            slope = (heights[j] - heights[i]) * pow(dx, -1, p) % p
            intercept = (heights[i] - slope * values[i]) % p
            if (slope, intercept) in seen:
                continue
            seen.add((slope, intercept))
            hits = [
                k for k, height in heights.items()
                if (slope * values[k] + intercept) % p == height
            ]
            fibers.update(combinations(hits, 14))
    return fibers


def cyclic_gap_parity(a_support, b_support, c_support):
    # A slot is the open arc following an occupied site in the cyclic word.
    word = sorted((i, color) for color, support in
                  enumerate((a_support, b_support, c_support)) for i in support)
    gaps = []
    for color in range(3):
        positions = [j for j, (_, c) in enumerate(word) if c == color]
        successors = positions[1:] + [positions[0] + len(word)]
        gaps.append([
            {j % len(word) for j in range(start, end)}
            for start, end in zip(positions, successors)
        ])
    odd_a, odd_b, odd_c = (
        [gap for gap in color_gaps if len(gap) % 2 == 0] for color_gaps in gaps
    )
    if len(odd_a) != 1 or len(odd_b) != 1:
        return False

    a_gap = odd_a[0]
    b_gap = odd_b[0]
    if not odd_c:
        gap_pairs = [(gap, gap) for gap in gaps[2]]
    elif len(odd_c) == 2:
        first, second = odd_c
        gap_pairs = [(first, second), (second, first)]
    else:
        return False

    for v_gap, u_gap in gap_pairs:
        for v_slot in v_gap & a_gap:
            for u_slot in u_gap & b_gap:
                for order in ((0, 1), (1, 0)) if u_slot == v_slot else ((),):
                    completed = []
                    for j, (_, color) in enumerate(word):
                        completed.append(color)
                        if j == u_slot == v_slot:
                            completed.extend(order)
                        elif j == u_slot:
                            completed.append(0)
                        elif j == v_slot:
                            completed.append(1)
                    positions = [[], [], []]
                    for i, color in enumerate(completed):
                        positions[color].append(i)
                    if all(
                        (end - start) % 2 == 1
                        for sites in positions
                        for start, end in zip(sites, sites[1:] + [sites[0] + len(completed)])
                    ):
                        return True
    return False


def cyclotomic_root(exponent):
    exponent %= 64
    return tuple((1 if exponent < 32 else -1) if i == exponent % 32 else 0 for i in range(32))


def cyclotomic_mul(a, b):
    result = [0] * 32
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            if i + j < 32:
                result[i + j] += x * y
            else:
                result[i + j - 32] -= x * y
    return tuple(result)


def cyclotomic_signed_fibers(a_support, b_support, c_support):
    """Check a full (14, 14, 15) support triple over Q(zeta_64)."""
    roots = [cyclotomic_root(i) for i in range(64)]

    def locator_at(support, i):
        value = roots[0]
        for j in support:
            factor = tuple(x - y for x, y in zip(roots[i], roots[j]))
            value = cyclotomic_mul(value, factor)
        return value

    def row(i):
        a = locator_at(a_support, i)
        b = tuple(-x for x in locator_at(b_support, i))
        return a, cyclotomic_mul(roots[i], a), b, cyclotomic_mul(roots[i], b)

    rows = [row(i) for i in sorted(c_support)[:3]]
    coefficients = []
    for omit in range(4):
        cols = [i for i in range(4) if i != omit]
        determinant = [0] * 32
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            forward = cyclotomic_mul(rows[1][cols[j]], rows[2][cols[k]])
            backward = cyclotomic_mul(rows[1][cols[k]], rows[2][cols[j]])
            minor = tuple(a - b for a, b in zip(forward, backward))
            term = cyclotomic_mul(rows[0][cols[i]], minor)
            determinant = [a + (-1) ** omit * b for a, b in zip(determinant, term)]
        coefficients.append(tuple(determinant))
    u0, u1, v0, v1 = coefficients
    if cyclotomic_mul(u0, v1) == cyclotomic_mul(u1, v0):
        return False

    for i, x in enumerate(roots):
        u = tuple(a + b for a, b in zip(u0, cyclotomic_mul(x, u1)))
        v = tuple(a + b for a, b in zip(v0, cyclotomic_mul(x, v1)))
        au = cyclotomic_mul(locator_at(a_support, i), u)
        bv = cyclotomic_mul(locator_at(b_support, i), v)
        if (not any(au)) != (i in a_support) or (not any(bv)) != (i in b_support):
            return False
        if (au == bv) != (i in c_support):
            return False
    return True



def antipodal_norm_census():
    p = 193
    values = grid(p)
    quotient = [x * x % p for x in values[:32]]
    universe = (0,) + tuple(range(1, 32, 2))
    target = tuple(range(2, 32, 2))
    norm = {
        i: prod((quotient[i] - quotient[j]) % p for j in target) % p
        for i in universe
    }
    tables = {}
    for support in combinations(universe, 7):
        tables[support] = {
            i: norm[i] * pow(prod(
                (quotient[i] - quotient[j]) % p for j in support
            ) % p, -2, p) % p
            for i in universe if i not in support
        }

    def affine_on(support, height):
        first, second, *rest = support
        dx = (quotient[second] - quotient[first]) % p
        dy = (height[second] - height[first]) % p
        return all(
            (dx * (height[j] - height[first]) - dy * (quotient[j] - quotient[first])) % p == 0
            for j in rest
        )

    checked = 0
    survivors = []
    for occupied in combinations(universe, 14):
        first, *rest = occupied
        for tail in combinations(rest, 6):
            a = (first,) + tail
            a_set = set(a)
            b = tuple(i for i in occupied if i not in a_set)
            checked += 1
            if affine_on(a, tables[b]) and affine_on(b, tables[a]):
                survivors.append((a, b))
    assert checked == 1166880
    print(f"p={p} normalized_antipodal_pairs={checked} norm_survivors={len(survivors)}")
    for a, b in survivors:
        a_grid = set(a) | {i + 32 for i in a}
        b_grid = set(b) | {i + 32 for i in b}
        candidates = fixed_pair_fibers(a_grid, b_grid, values, anchor=2, p=p, rank_only=True)
        for c in sorted(candidates):
            if tuple(sorted(i % 32 for i in c)) != target:
                continue
            verified = cyclotomic_signed_fibers(a_grid, b_grid, set(c))
            print(f"normalized_pair={(a, b)} third_support={c} exact={verified}")
    return len(survivors)


def antipodal_signed_census():
    p = 193
    values = grid(p)
    available = (0,) + tuple(range(1, 32, 2))
    factors = {
        i: tuple((values[i] - x) % p for x in values)
        for j in available for i in (j, j + 32)
    }
    target = tuple(range(2, 32, 2))
    checked = 0
    survivors = 0
    verified = 0
    for lifts in product((0, 32), repeat=len(target) - 1):
        c = (target[0],) + tuple(i + shift for i, shift in zip(target[1:], lifts))
        levels = {}
        for j in available:
            plus = prod(factors[j][i] for i in c) % p
            minus = prod(factors[j + 32][i] for i in c) % p
            odd = (plus - minus) % p
            key = (plus + minus) * values[j] * pow(odd, -1, p) % p if odd else None
            levels.setdefault(key, []).append(j)
        checked += 1
        assert all(len(sites) <= 7 for sites in levels.values())
        full_levels = [sites for sites in levels.values() if len(sites) == 7]
        if len(full_levels) != 2:
            continue
        survivors += 1
        a, b = [set(sites) | {i + 32 for i in sites} for sites in full_levels]
        if cyclotomic_signed_fibers(a, b, set(c)):
            verified += 1
            print(f"exact_antipodal_triple={(sorted(a), sorted(b), sorted(c))}")
    assert checked == 16384
    print(f"p={p} signed_third_supports={checked} modular_survivors={survivors} exact={verified}")
    return survivors


def half_turn_exchange_census():
    p = 193
    values = [pow(11, i, p) for i in range(64)]
    assert values[32] == p - 1
    odd = tuple(range(1, 64, 2))
    triples = [
        triple for block in (odd[i::6] for i in range(6))
        for triple in combinations(block, 3)
    ]
    assert len(triples) == 80
    inverse = [0] + [pow(i, -1, p) for i in range(1, p)]
    delta = [[(x - y) % p for y in values] for x in values]
    checked = 0
    dependent = 0
    independent = 0

    for missing in range(2, 32, 2):
        pairs = tuple(i for i in range(2, 32, 2) if i != missing)
        available = odd + (0, 32, missing, missing + 32)
        factors = {
            j: {i: delta[j][i] * inverse[delta[j][(i + 32) % 64]] % p
                for i in pairs + tuple(i + 32 for i in pairs)}
            for j in available
        }
        for signs in product((0, 32), repeat=13):
            a = (pairs[0],) + tuple(i + sign for i, sign in zip(pairs[1:], signs))
            ratio = {j: prod(factors[j][i] for i in a) % p for j in available}
            checked += 1
            if max(Counter(ratio.values()).values()) >= 14:
                dependent += 1
            for i, j, k in triples:
                ri, rj, rk = ratio[i], ratio[j], ratio[k]
                if len({ri, rj, rk}) != 3:
                    continue
                hj = delta[j][i] * inverse[(rj - ri) % p] % p
                hk = delta[k][i] * inverse[(rk - ri) % p] % p
                slope = (hk - hj) * inverse[delta[k][j]] % p
                intercept = (hj - slope * values[j]) % p
                if (slope * values[i] + intercept) % p == 0:
                    continue
                hits = 0
                for remaining, x in enumerate(odd, start=1):
                    if ((ratio[x] - ri) * (slope * values[x] + intercept) - delta[x][i]) % p == 0:
                        hits += 1
                    if hits == 13 or hits + len(odd) - remaining < 13:
                        break
                if hits == 13:
                    independent += 1
                    break
    print(f"p={p} normalized_exchange_pairs={checked} dependent={dependent} independent={independent}")
    assert (checked, dependent, independent) == (122880, 0, 0)


def main():
    quarter_a = set(range(7)) | set(range(32, 39))
    quarter_b = set(range(16, 23)) | set(range(48, 55))
    assert half_turn_square_symmetry(quarter_a, quarter_b)
    # The balanced periodic word remains completable after removing one A and one B.
    periodic = [set(range(i, 45, 3)) for i in range(3)]
    partial = (periodic[0] - {0}, periodic[1] - {1}, periodic[2])
    assert cyclic_gap_parity(*partial)
    assert cyclic_gap_parity(*({-j % 64 for j in support} for support in partial))
    assert cyclotomic_mul(cyclotomic_root(31), cyclotomic_root(1)) == cyclotomic_root(32)
    assert cyclotomic_mul(cyclotomic_root(63), cyclotomic_root(1)) == cyclotomic_root(0)
    modular_survivors = {}
    support_pairs = {}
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
            all_ranks = unanchored_pair_fibers(a, b, values, p, rank_only=True)
            assert {c for c in all_ranks if 0 in c} == rank_candidates
            for c in rank_candidates:
                middle = mixed_pair_middle_fibers(a, set(c), values, p)
                assert tuple(sorted(b)) in middle
                assert len(middle) in {1, 2, 15, 16, 30}
            test_c = set(sorted(set(range(64)) - a - b)[:15])
            assert len(mixed_pair_middle_fibers(a, test_c, values, p)) in {0, 1, 2, 15, 16, 30}
            support_pairs[label] = (a, b)
            survivors = modular_survivors.setdefault(label, rank_candidates.copy())
            survivors.intersection_update(rank_candidates)
            print(
                f"p={p} fixed_pair={label} anchored_third_fibers={sorted(answers)} "
                f"rank_candidates={len(rank_candidates)}"
            )


    for label, survivors in modular_survivors.items():
        a, b = support_pairs[label]
        parity_survivors = []
        symmetry_excluded = half_turn_square_symmetry(a, b)
        closed_pair = antipodally_closed(a) and antipodally_closed(b)
        if closed_pair:
            occupied_by_parity = [sum(i % 2 == parity for i in a | b) for parity in range(2)]
            symmetry_excluded |= min(occupied_by_parity) > 2
        stabilizer = tuple(support_pair_stabilizer(a, b)) if survivors else ()
        if (33, 0) in stabilizer and (33, 32) in stabilizer:
            symmetry_excluded = True
        for c in sorted(survivors) if not symmetry_excluded else ():
            if not compatible_stabilizer_orbit(set(c), stabilizer):
                continue
            if closed_pair and len({i % 2 for i in c}) != 1:
                continue
            for multiplier in range(1, 32, 2):
                conjugate = [{multiplier * i % 64 for i in support} for support in (a, b, c)]
                if not cyclic_gap_parity(*conjugate):
                    break
            else:
                parity_survivors.append(c)
        verified = [c for c in parity_survivors if cyclotomic_signed_fibers(a, b, set(c))]
        print(
            f"fixed_pair={label} char_zero_rank_candidates={len(survivors)} "
            f"symmetry_excluded={symmetry_excluded} "
            f"galois_parity_survivors={len(parity_survivors)} verified={verified}"
        )


if __name__ == "__main__":
    if "--half-turn-exchange-census" in sys.argv[1:]:
        half_turn_exchange_census()
    elif "--antipodal-census" in sys.argv[1:]:
        signed_survivors = antipodal_signed_census()
        norm_survivors = antipodal_norm_census()
        assert signed_survivors == norm_survivors == 0
    else:
        main()
