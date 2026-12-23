"""Exact labelled four-profile volume. Install PyNormaliz to reproduce."""
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
from PyNormaliz import Cone

def rows():
    masks = [s for s in range(1, 16) if s.bit_count() > 1]
    constraints = set()

    def add(positive, negative=()):
        row = tuple(positive.count(s) - negative.count(s) for s in masks)
        if any(row):
            constraints.add(row)

    for s in range(1, 16):
        for i in (1, 2, 4, 8):
            if not s & i:
                add([s | i], [s])
        for t in range(s + 1, 16):
            if s & t:
                add([s, t], [s | t, s & t])
    for a, b in combinations((1, 2, 4, 8), 2):
        c, d = [i for i in (1, 2, 4, 8) if i not in (a, b)]
        add([a|b, a|c, a|d, b|c, b|d], [a, b, c|d, a|b|c, a|b|d])
    return masks, sorted(constraints)

def determinant(matrix):
    """Fraction-free Gaussian elimination with exact pivot swaps."""
    work = [list(row) for row in matrix]
    sign, previous = 1, 1
    for i in range(len(work)-1):
        pivot = next((j for j in range(i, len(work)) if work[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            work[i], work[pivot] = work[pivot], work[i]
            sign = -sign
        current = work[i][i]
        for j in range(i+1, len(work)):
            for k in range(i+1, len(work)):
                numerator = current * work[j][k] - work[j][i] * work[i][k]
                assert numerator % previous == 0
                work[j][k] = numerator // previous
        previous = current
    return sign * work[-1][-1]


if __name__ == '__main__':
    masks, constraints = rows()
    grading = [int(s == 15) for s in masks]
    cone = Cone(inequalities=constraints, grading=[grading])
    print("dimension", cone.Rank(), "facets", len(cone.SupportHyperplanes()),
          "rays", len(cone.ExtremeRays()), flush=True)
    normalized = Fraction(str(cone.Multiplicity()))
    volume = normalized / factorial(len(masks))
    print("normalized volume", normalized, "ordinary volume", volume, flush=True)
    cells, generators = cone.Triangulation()
    total = Fraction(0)
    for indices, reported_det, _ in cells:
        cell = [generators[i] for i in indices]
        det = abs(determinant(cell))
        assert det == reported_det
        total += Fraction(det, prod(u[masks.index(15)] for u in cell))
    assert total == normalized == Fraction(1005, 16)
    print(len(cells), "simplex determinants checked; exact sum", total)
    # Independent homogenization of the compact body in one more coordinate.
    other = Cone(inequalities=[list(r)+[0] for r in constraints] + [
        [-v for v in grading] + [1]], grading=[[0]*len(masks)+[1]])
    assert Fraction(str(other.Multiplicity())) == normalized
    print("height-one compact section gives the same exact volume")
