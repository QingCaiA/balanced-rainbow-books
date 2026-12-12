"""Small independent checks. No data from this program enters a proof."""
from itertools import product
from collections import Counter
from functools import lru_cache


def directions(k):
    vectors = list(product(range(3), repeat=k))
    labels = {}

    def label(x, y):
        a = tuple((s-t) % 3 for s, t in zip(x, y))
        b = tuple(-t % 3 for t in a)
        return labels.setdefault(min(a, b), len(labels))

    return [[label(x, y) if x != y else -1 for y in vectors] for x in vectors]


def matching_size(rows, m, ban=None):
    adjacent = [0] * m
    for a, b in rows:
        if a != b and a != ban and b != ban:
            adjacent[a] |= 1 << b
            adjacent[b] |= 1 << a

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << i)
        best = solve(rest)
        choices = adjacent[i] & rest
        while choices:
            bit = choices & -choices
            best = max(best, 1 + solve(rest ^ bit))
            choices -= bit
        return best

    return solve((1 << m)-1)


def check(k, power):
    base = directions(k)
    vertices = list(product(range(len(base)), repeat=power))
    n = len(vertices)
    m = (3**k-1)//2
    d = (n-1)//m

    def color(x, y):
        for u, v in zip(x, y):
            if u != v:
                return base[u][v]
        return -1

    matrix = [[color(x, y) for y in vertices] for x in vertices]
    for i, row in enumerate(matrix):
        assert Counter(row) == {-1: 1, **dict.fromkeys(range(m), d)}
        assert all(c == matrix[j][i] for j, c in enumerate(row))
    hist = Counter()
    # Translation in the vector space of words sends the first pole to zero.
    for j in range(1, n):
        rows = [(a, b) for a, b in zip(matrix[0], matrix[j]) if min(a, b) >= 0]
        k2 = matching_size(rows, m)
        book = matching_size(rows, m, matrix[0][j])
        hist[book, k2] += 1
    print(f"dim={k} power={power} n={n} m={m} d={d}   (book,biclique):frequency {dict(sorted(hist.items()))}")
    assert max(b for b, _ in hist) == (m-1)//3
    assert max(t for _, t in hist) == (m-1)//3 + int(power > 1)


if __name__ == "__main__":
    for dimension in (2, 3):
        for exponent in (1, 2):
            check(dimension, exponent)
