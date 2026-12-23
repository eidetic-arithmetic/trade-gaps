"""Exact five-label anchored face, using PyNormaliz 2.24."""
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, gcd, prod
from functools import reduce
from PyNormaliz import Cone
from verify import basis
from volume4 import determinant


def elemental_rows():
    rows = set()
    def add(positive, negative):
        row = tuple(positive.count(i) - negative.count(i) for i in range(1, 16))
        if any(row):
            rows.add(row)
    labels = (1, 2, 4, 8)
    for i in labels:
        add([15], [15 ^ i])
    for a, b in combinations(labels, 2):
        for s in range(16):
            if not s & (a | b):
                add([s | a, s | b], [s, s | a | b])
        c, d = [i for i in labels if i not in (a, b)]
        add([a|b, a|c, a|d, b|c, b|d], [a, b, c|d, a|b|c, a|b|d])
    return sorted(rows)


def graphic_generators():
    def edge(a, b):
        return (1 << a) | (1 << b)
    edge01 = edge(0, 1)
    models = [[[edge01]] * n + [[]] * (4-n) for n in range(1, 5)]
    triangle = [edge01, edge(1, 2), edge(0, 2)]
    singles = [[e] for e in triangle]
    models += [singles+[[]], singles+[[edge01]], singles+[triangle[:2]]]
    models.append([[edge((a+j) % 5, (a-j) % 5) for j in (1, 2)] for a in range(4)])
    models.append([[edge(i, (i+1) % 4)] for i in range(4)])
    models.append([[edge(3, i)] for i in range(3)] + [[edge(0, 1), edge(1, 2)]])
    result = set()
    for model in models:
        for ordering in permutations(model):
            vector = [len(basis(edge for i, edges in enumerate(ordering) if mask >> i & 1
                                for edge in edges)) for mask in range(1, 16)]
            divisor = reduce(gcd, vector)
            result.add(tuple(x // divisor for x in vector))
    return result


if __name__ == '__main__':
    cone = Cone(inequalities=elemental_rows(), grading=[[0]*14+[1]])
    extreme = {tuple(ray) for ray in cone.ExtremeRays()}
    assert extreme == graphic_generators()
    print(len(extreme), 'linear-rank rays, all matched by finite graphic models')
    cells, generators = cone.Triangulation()
    normalized = Fraction(0)
    for indices, expected, _ in cells:
        cell = [generators[i] for i in indices]
        value = abs(determinant(cell))
        assert value == expected
        normalized += Fraction(value, prod(row[-1] for row in cell))
    assert normalized == Fraction(str(cone.Multiplicity())) == Fraction(137, 8)
    print(len(cells), 'simplices; ordinary volume', normalized / factorial(15))
