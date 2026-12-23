"""Exact verification of the graph covers, convex mixture and local cycle bounds."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb
from collections import Counter

from verify import basis


def subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def component_orders(vertices, edges):
    parent = {v: v for v in vertices}

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for u, v in edges:
        parent[root(u)] = root(v)
    orders = Counter(root(v) for v in vertices)
    sizes = Counter(root(u) for u, _ in edges)
    return [(n, sizes[v]) for v, n in orders.items()]


def cover_profile(colours, edges, doubled, stubs):
    """Compute limiting free components with rational, exhaustive subset averages."""
    physical = list(edges) + [edges[i] for i in doubled]
    degrees = Counter(v for e in physical for v in e) + Counter(stubs)
    assert all(degrees[v] == 3 for v in range(len(colours)))
    assert all(colours[u] != colours[v] for u, v in edges)
    by_size = [[] for _ in range(6)]
    for selected in subsets(list(range(5))):
        vertices = {v for v, colour in enumerate(colours) if colour in selected}
        internal = [(u, v) for u, v in edges if u in vertices and v in vertices]
        parts = component_orders(vertices, internal)
        if len(selected) == 4:
            assert all(vertex_count == edge_count for vertex_count, edge_count in parts)
        untouched = sum(u not in vertices and v not in vertices for u, v in physical)
        untouched += sum(v not in vertices for v in stubs)
        trees = sum(vertex_count == edge_count + 1 for vertex_count, edge_count in parts)
        by_size[len(selected)].append(untouched + trees)
    dimensions = [Q(sum(row), len(row)) for row in by_size]
    return [1 - d / dimensions[1] for d in dimensions[2:]]


def cycle_bounds():
    labels = range(4)
    edges = list(combinations(labels, 2))
    stars = [sum(1 << i for i, edge in enumerate(edges) if v in edge) for v in labels]
    cycles = [z for z in range(1 << len(edges)) if all((s & z).bit_count() % 2 == 0 for s in stars)]
    spaces = {frozenset([0])}
    for z in cycles:
        spaces |= {span | frozenset(x ^ z for x in span) for span in spaces}
    for span in spaces:
        assert len(basis(span)) <= Q(3, 8) * sum(len(basis(v & s for v in span)) for s in stars)
    assert len(spaces) == 16
    f = [Q(0), Q(0), Q(0), Q(2, 5), Q(7, 5), Q(3)]
    for d in range(6):
        counts = [len(set(range(d)) & set(J)) for J in combinations(range(5), 4)]
        assert sum((comb(s-1, 2) if s>=3 else 0 for s in counts), Q(0))/5 == f[d]
    base = lambda d: min(Q(1, d), Q(1, 2))
    for beta, cap in [(Q(3, 4), 5), (Q(11, 12), 4)]:
        for d in range(1, cap + 1):
            maximum = max(base(j) + beta*f[j]/j for j in range(1, d+1))
            assert maximum <= Q(3, 4) and base(d) + 2*maximum <= Q(3, 2)
        for a in range(1,cap+1):
            for b in range(a,cap+1):
                if a+b<6:
                    continue
                t=a+b-5
                star=Q(0)
                for J in combinations(range(5), 4):
                    if 0 in J:
                        s=len(set(range(a))&set(J))
                        coeff={3:Q(1,3),4:Q(3,8)}.get(s,0)
                        star+=coeff * max(0,len(set(range(t))&set(J))-2)/5
                allowance=Q(17,20) if a==b==5 else Q(3,4)
                assert base(a)+base(b)+beta*star <= allowance
    save = [Q(3,4)*(Q(3*l,5)-f[l]) for l in range(6)]
    assert save==[0,Q(9,20),Q(9,10),Q(21,20),Q(3,4),0]
    # Allow arbitrary pivot status on the remaining colours, for every relative
    # order of the distinct matching neighbours and the current vertex.
    for sizes in [(3,1),(2,2),(2,1,1),(1,1,1,1),(3,2),(3,1,1),
                  (2,2,1),(2,1,1,1),(1,1,1,1,1)]:
        p = sum(sizes)
        v = len(sizes)
        costs = []
        for order in permutations(range(v+1)):
            l = sum(sizes[i] for i in order[order.index(v)+1:])
            costs.append(min(save[l:l+6-p]))
        assert sum(costs) / len(costs) >= Q(p,20)


if __name__ == '__main__':
    marked = [(4, 1), (3, 0)]
    edges = marked + [(6, 2), (5, 9), (10, 0), (8, 10), (2, 9), (1, 7), (2, 10),
                      (6, 11), (4, 8), (6, 3), (11, 5), (9, 11), (8, 7), (7, 5)]
    first = cover_profile([0,0,0,1,1,1,2,2,3,3,4,4], edges, [0,1], [])
    edges = [(0,4),(4,1),(2,5),(5,3),(0,2),(0,3),(1,2),(1,3)]
    second = cover_profile([0,1,2,3,4,4],edges,[],[4,5])
    assert first == [Q(23,66),Q(15,22),1,1]
    assert second == [Q(6,19),Q(12,19),Q(18,19),1]
    point = [(88*x+19*y)/107 for x,y in zip(first,second)]
    distance = max(abs(x-y) for x,y in zip(point,[Q(1,3),Q(2,3),1,1]))
    assert distance == Q(1,107)
    assert 66*point[0] + 41*(1-point[2]) == 23
    cycle_bounds()
    print('All 32 subsets checked for each cover; all 16 binary cycle subspaces of K4 checked.')
    print('Mixed profile:', ', '.join(map(str,point)), '  Distance:', distance)
    print('All degree, star and block-budget constants verified by exact arithmetic.')
