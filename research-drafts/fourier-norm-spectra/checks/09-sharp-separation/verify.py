"""Exact checks for the two new sections. Uses only the Python standard library."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for start in range(0, len(result), 2 * step):
            for offset in range(step):
                left = start + offset
                right = left + step
                a, b = result[left], result[right]
                result[left], result[right] = a + b, a - b
        step *= 2
    return result


def mixed(values):
    subset_sums = [0]
    for value in values:
        subset_sums += [x + value for x in subset_sums]
    return sum((-1) ** ((len(values) - mask.bit_count()) % 2) * abs(value)
               for mask, value in enumerate(subset_sums))


def sign_tests():
    for size in range(2, 13):
        for negative in range(size + 1):
            result = mixed([-1] * negative + [1] * (size - negative))
            expected = (2 * (-1) ** (size - 1) * comb(size - 2, negative - 1)
                        if 0 < negative < size else 0)
            assert result == expected
        if size >= 4:
            assert mixed([-2] + [1] * (size - 1)) == 2 * (-1) ** size * (size - 3)
            surplus = sum((-1) ** (k + 1) * comb(size - 1, k) for k in range(3, size))
            assert surplus == comb(size - 2, 2)
    for weights in [(1, 1), (1, 2), (1, 1, 1), (1, 1, 2)]:
        total = sum(mixed([a * s for a, s in zip(weights, signs)])
                    for signs in product((-1, 1), repeat=len(weights)))
        assert total * (-1) ** (len(weights) - 1) > 0
    print("Equal and reversed differences and sign surpluses verified through 12 labels.")


def four_coordinate_spaces(capped):
    # At a triple two independent bits are enough for full relative signs.
    labels = tuple(range(4))
    heavy = 3
    axes = []
    signs = [0] * 4
    for triple in combinations(labels, 3):
        lights = [i for i in triple if i != heavy]
        varied = lights[:1] if capped and heavy in triple else lights[:2]
        for label in varied:
            signs[label] |= 1 << len(axes)
            axes.append(set(triple))
    dimensions = [sum(i in users for users in axes) for i in labels]
    height = max(dimensions[i] + (i == heavy) for i in labels)
    for label, dim in enumerate(dimensions):
        for _ in range(height - (label == heavy) - dim):
            axes.append({label})
    support = [sum(1 << j for j, users in enumerate(axes) if i in users) for i in labels]
    terms = {s: 0 for k in range(2, 5) for s in combinations(labels, k)}
    z = []
    for point in range(1 << len(axes)):
        values = []
        for label in labels:
            sign = (-1) ** ((point & signs[label]).bit_count() % 2)
            weight = -2 if label == heavy else 1
            values.append(0 if point & ~support[label] else sign * weight)
        z.append(sum(values))
        for subset in terms:
            terms[subset] += mixed([values[i] for i in subset])
    spectrum = walsh(z)
    assert all(v % (1 << height) == 0 for v in spectrum)
    mass = sum(map(abs, z))
    assert mass == 4 * (1 << height) + sum(terms.values())
    assert all((v < 0) == (len(k) == 2) and v != 0 for k, v in terms.items())
    assert sum(v > 0 for v in terms.values()) == 5
    peak = max(map(abs, z))
    assert peak <= (3 if capped else 4)
    print(f"Direct four-label Walsh test (cap-three marker={capped}): "
          f"{len(axes)} bits, height {height}, mass ratio {Fraction(mass, 1 << height)}, "
          f"peak {peak}, 6 negative and 5 positive terms.")
    # Small examples verify identities. Their exponents need not be separated.


def quadratic_checks():
    def squares(weight, excess):
        outcomes = set()
        # Adding 2 at a site changes |a| without changing its parity.
        # With excess <=4, tracking the first two sites of each parity suffices.
        for increments in product(range(excess // 2 + 1), repeat=4):
            if 2 * sum(increments) != excess:
                continue
            old = [1, 1, 0, 0]
            outcomes.add(weight + sum((v + 2 * n) ** 2 - v ** 2
                                      for v, n in zip(old, increments)))
        return outcomes

    assert squares(28, 0) == {28}
    assert squares(28, 2) == {32, 36}
    assert squares(28, 4) == {36, 40, 44, 52}
    signs = list(product((-1, 1), repeat=8))
    mass = lambda xs: Fraction(sum(abs(sum(t)) for t in xs), len(xs))
    assert mass(signs) == Fraction(35, 16)
    assert mass([t for t in signs if t.count(-1) % 2 == 0]) == Fraction(15, 8)
    assert mass([t for t in signs if t.count(-1) % 2 == 1]) == Fraction(5, 2)

    # A six-dimensional affine circuit, aligned signs. Test all 256 sign choices.
    circuit = [0, 1, 2, 4, 8, 16, 32, 63]
    for pattern in signs:
        f = [0] * 64
        for v, s in zip(circuit, pattern):
            f[v] = s
        transform = walsh(f)
        plus = pattern.count(-1) % 2 == 0
        assert Fraction(sum(map(abs, transform)), 64) == (Fraction(15, 8) if plus else Fraction(5, 2))
        if plus:
            assert all(value % 4 == 0 for value in transform)
            z = [v // 4 for v in transform]
            assert sum(v % 2 for v in z) == 28
            assert sorted(map(abs, z)) == [0] * 35 + [1] * 28 + [2]
    print("Quadratic slice: exact square sums, eight-sign moments, and all 256 circuit signings verified.")


def lift_tests():
    # Test all sign choices on three sample two-flats of the four-cube.
    flats = [(0, 1, 2, 3), (0, 1, 4, 5), (0, 4, 8, 12)]
    count = 0
    for a, b in product(flats, repeat=2):
        for fa, fb, sign in product(range(16), range(16), (-1, 1)):
            z = [(((-1) ** ((x & fa).bit_count()) if x in a else 0) +
                  (sign * (-1) ** ((x & fb).bit_count()) if x in b else 0))
                 for x in range(16)]
            mask = [int(x in a) - int(x in b) for x in range(16)]
            assert all((n - bit) % 2 == 0 for n, bit in zip(z, mask))
            lifted = [(n + s * bit) // 2 for s in (1, -1) for n, bit in zip(z, mask)]
            assert walsh(lifted) == walsh(z) + walsh(mask)
            assert all(t % 4 == 0 for t in walsh(lifted))
            assert sum(map(abs, z)) == sum(map(abs, lifted))
            assert max(map(abs, lifted)) <= (max(map(abs, z)) + 1) // 2
            count += 1
    print(f"Parity lift: all {count} signed-flat pairs preserved mass and divisibility.")



def five_halves_tests():
    # Unnormalized signed tables on the union of three parameterized parity cubes.
    # Each group lists coordinates carrying copies of the same free bit.
    for h in range(5, 11):
        for wanted in (1, 3, 5):
            common = [(bit,) for bit in range(h - 2)]
            x, y, z, w, duplicate = range(h - 2, h + 3)
            first = common + [(x,), (y,)]
            second = common + ([(z, duplicate), (w,)] if wanted == 5 else [(z,), (w,)])
            free = {1: [x], 3: [x, y, z, w], 5: [x, y, z, duplicate, w]}[wanted]
            free = free + list(range(h + 3, h + 3 + h - len(free)))
            third = [(position,) for position in free]
            table = {}
            for groups, global_sign in ((first, 1), (second, -1), (third, -1)):
                for parameter in range(1 << h):
                    point = sum(1 << bit for j, group in enumerate(groups)
                                if parameter & (1 << j) for bit in group)
                    table[point] = table.get(point, 0) + global_sign * (-1) ** (parameter.bit_count() % 2)
            assert max(map(abs, table.values())) <= 2
            assert Fraction(sum(map(abs, table.values())), 1 << h) == (
                Fraction(5, 2) - Fraction(wanted, 1 << (h - 1)))
    print("All three overlap constructions at five halves verified for heights 5 through 10.")



def three_halves_check():
    profiles = [(3, 1, 1, 1), (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)]
    permitted = set()
    for copies in (1, 2):
        for weights in profiles:
            permitted.add(tuple(sorted(Fraction(b, 4 * copies)
                                       for b in weights for _ in range(copies))))
    tested = 0
    for values in product((-1, 0, 1), repeat=8):
        frequency = walsh(values)
        if sum(map(abs, frequency)) == 12:
            profile = tuple(sorted(Fraction(abs(c), 8) for c in frequency if c))
            assert profile in permitted
            tested += 1
    print(f"All {tested} norm-three-halves ternary tables on the three-cube matched the weight profiles.")


if __name__ == "__main__":
    sign_tests()
    for capped_marker in (False, True):
        four_coordinate_spaces(capped_marker)
    quadratic_checks()
    lift_tests()
    five_halves_tests()
    three_halves_check()
