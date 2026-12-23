"""Finite exact checks for the neutral generators and the graphical rank section."""
from itertools import combinations
from random import Random


def subsets(labels, minimum=1):
    for size in range(minimum, len(labels) + 1):
        yield from combinations(labels, size)


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return list(pivots.values())


def partition(rows, width):
    """Rows identify at most two bits (a unary row pins a bit to zero)."""
    parent = list(range(width + 1))

    def find(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    for row in rows:
        ends = [i for i in range(width) if row >> i & 1]
        if not ends:
            continue
        assert len(ends) <= 2
        if len(ends) == 1:
            ends.append(width)
        parent[find(ends[0])] = find(ends[1])
    blocks = {}
    for i in range(width):
        root = find(i)
        if root != find(width):
            blocks[root] = blocks.get(root, 0) | 1 << i
    return list(blocks.values())


def check_arrangement(config, width, target):
    # A coordinate from every free block represents the full parity on that label.
    parity = [sum(b & -b for b in partition(rows, width)) for rows in config]
    for indices in subsets(range(len(config))):
        rows = [row for i in indices for row in config[i]]
        kernel_blocks = partition(rows, width)
        assert len(kernel_blocks) == width - len(basis(rows)) == target(indices)
        for block in kernel_blocks:
            values = {(block & parity[i]).bit_count() % 2 for i in indices}
            assert len(values) == 1


def star():
    config = [[]]
    for i in range(3):
        following, preceding = (i + 1) % 3, (i + 2) % 3
        a, b, c = 2 * preceding, 2 * preceding + 1, 2 * following
        config.append([(1 << a) ^ (1 << b), (1 << a) ^ (1 << c), 1 << (c + 1)])
    def target(indices):
        leaves = set(indices) - {0}
        return 6 if not leaves else 3 if len(leaves) == 1 else 0
    check_arrangement(config, 6, target)


def tetrahedron(n):
    stars = [[[] for _ in range(n)] for _ in range(4)]
    width = 0
    for i, j in combinations(range(4), 2):
        for a in range(n):
            stars[i][a].append(width)
            stars[j][(a + 1) % n].append(width)
            width += 1
    config = [[(1 << a) ^ (1 << b) for triple in colour for a, b in zip(triple, triple[1:])]
              for colour in stars]
    check_arrangement(config, width, lambda I: {1: 4*n, 2: 2*n, 3: 1, 4: 1}[len(I)])


def graphic_section(colours, height):
    profile = [[], *[list(rows) for rows in colours]]
    width = height
    for i, edges in enumerate(colours, start=1):
        free_blocks = partition(edges, height)
        even = [b for b in free_blocks if b.bit_count() % 2 == 0]
        budget = height - len(free_blocks)
        assert len(even) <= budget
        copies = [b & -b for b in even] + [0] * (budget - len(even))
        for representative in copies:
            for j, rows in enumerate(profile):
                if i != j:
                    rows.append((1 << width) ^ representative)
            width += 1

    def target(indices):
        if len(indices) == 1:
            return height
        return height - len(basis([row for i in indices if i for row in colours[i-1]]))
    check_arrangement(profile, width, target)



def cancellation():
    random = Random(21973)
    for _ in range(25):
        width, k = 10, 6
        config = []
        for i in range(k):
            # Every pair has large overlap by the dimension bound.
            rows = []
            while len(rows) < 8:
                rows = basis(rows + [random.randrange(1 << width)])
            config.append(rows)
        rowspaces = []
        for rows in config:
            vectors = [0]
            for row in rows:
                vectors += [u ^ row for u in vectors]
            rowspaces.append(set(vectors))
        for trial in range(2000):
            tests = [random.randrange(1 << width) for _ in range(2)]
            def image(u):
                return sum(((u & row).bit_count() % 2) << j for j, row in enumerate(tests))
            if all(len({image(u) for u in a & b}) == 4 for a, b in combinations(rowspaces, 2)):
                break
        else:
            raise AssertionError("no simultaneous surjection found")
        restricted = [basis(u for u in space if not image(u)) for space in rowspaces]
        for indices in subsets(range(k)):
            rank = len(basis(row for i in indices for row in config[i]))
            new_rank = len(basis(row for i in indices for row in restricted[i]))
            assert new_rank == rank - 2
    print('25 simultaneous binary hyperplane tests: all 63 nonempty ranks drop by two.')



def symmetric_covers():
    for order in (3, 4):
        edges = list(combinations(range(order), 2))
        if order == 3:
            edges *= 2
        prime = 67
        colours = []
        for index, (i, j) in enumerate(edges):
            shift = 1 << index
            colours.append([(1 << (i * prime + a)) | (1 << (j * prime + (a+shift) % prime))
                            for a in range(prime)])
        labels = range(len(colours))
        for indices in subsets(labels):
            small_edges = [edges[i] for i in indices]
            groups = partition([(1<<i) | (1<<j) for i, j in small_edges], order)
            tree_count = 0
            for group in groups:
                e = sum(1 for a, b in small_edges if group >> a & 1)
                tree_count += e == group.bit_count() - 1
            assert tree_count == max(order-len(indices), 0)
            rows = [row for i in indices for row in colours[i]]
            blocks = partition(rows, order * prime)
            assert len(blocks) == (prime-1)*tree_count + len(groups)
            if order == 3 and len(indices) == 2:
                for block in blocks:
                    parities = {(block.bit_count() -
                                 sum((edge & block) == edge for edge in colours[i])) % 2
                                for i in indices}
                    assert len(parities) == 1
    print('Six-colour double triangle and K4: all 126 intersection counts and all neutral pair tests verified.')


if __name__ == '__main__':
    star()
    for n in range(1, 14):
        tetrahedron(n)
    print('Scaled star and 13 cyclic covers: all intersection dimensions and relative signs verified.')
    random = Random(4532911)
    for k in range(2, 7):
        for height in range(1, 8):
            pool = [1 << i for i in range(height)] + [
                (1 << i) ^ (1 << j) for i, j in combinations(range(height), 2)]
            for trial in range(3):
                colours = [[row for row in pool if random.random() < 0.2] for _ in range(k)]
                graphic_section(colours, height)
    print('105 coloured-graph sections: all singleton heights, subset ranks and relative signs verified.')
    cancellation()
    symmetric_covers()
