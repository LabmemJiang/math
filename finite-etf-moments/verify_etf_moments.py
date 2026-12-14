"""Exact arithmetic for the finite ETF examples. Requires only Python 3.9+."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, prod


def check(condition):
    if not condition:
        raise ArithmeticError("The integer certificate does not match the stated identity.")


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * x * determinant([r[:i] + r[i+1:] for r in a[1:]])
               for i, x in enumerate(a[0]))


def complex_case():
    # Off-diagonal entries are i^e. A common phase change on indices 0 and 1
    # turns the pair rotation through pi/4 into a Gaussian integer matrix.
    vertices = range(6)
    base = [[0 if 5 in (i, j) or (i - j) % 5 in (1, 4) else 2
             for j in vertices] for i in vertices]
    rotated = [row.copy() for row in base]
    for j in range(2, 6):
        if base[0][j] != base[1][j]:
            for i in (0, 1):
                rotated[i][j] = (base[i][j] - 1) % 4
                rotated[j][i] = -rotated[i][j] % 4
    real_part = (1, 0, -1, 0)
    for phases, reference in [(base, {-1: 10, 1: 10}), (rotated, {-1: 6, 0: 8, 1: 6})]:
        for i in vertices:
            for j in vertices:
                if i == j:
                    continue
                check((phases[i][j] + phases[j][i]) % 4 == 0)
                terms = Counter((phases[i][k] + phases[k][j]) % 4
                                for k in vertices if k not in (i, j))
                check(terms[0] == terms[2] and terms[1] == terms[3])
        triples = Counter(real_part[(phases[i][j] + phases[j][k] + phases[k][i]) % 4]
                          for i, j, k in combinations(vertices, 3))
        check(triples == reference)
        print("Triangle real parts:", sorted(triples.items()))


def latin_signs(product):
    cells = [(a, b, product(a, b)) for a in range(6) for b in range(6)]
    for coordinate in (0, 1):
        for k in range(6):
            check({c[2] for c in cells if c[coordinate] == k} == set(range(6)))
    s = [[0 if x == y else (1 if any(a == b for a, b in zip(x, y)) else -1)
          for y in cells] for x in cells]
    check(multiply(s, s) == [[35 if i == j else 2 * s[i][j] for j in range(36)]
                            for i in range(36)])
    return s


def five_sets(s):
    # Switch the first row and column to +1. The other six signs suffice.
    patterns = Counter()
    for a, b, c, d, e in combinations(range(36), 5):
        row = s[a]
        key = tuple(row[i] * s[i][j] * row[j] for i, j in combinations((b, c, d, e), 2))
        patterns[key] += 1
    signs = Counter()
    dets = Counter()
    traces = [0] * 11
    for key, frequency in patterns.items():
        signs[prod(key)] += frequency
        gram = [[5 if i == j else 1 for j in range(5)] for i in range(5)]
        for (i, j), val in zip(combinations(range(1, 5), 2), key):
            gram[i][j] = gram[j][i] = val
        dets[determinant(gram)] += frequency
        power = gram
        for r in range(1, 11):
            traces[r] += frequency * sum(power[i][i] for i in range(5))
            power = multiply(power, gram)
    check(sum(signs.values()) == comb(36, 5))
    print("Five-set signs:", sorted(signs.items()))
    print("Tenth power sum of 5G:", traces[10])
    print("Determinants of 5G:", sorted(dets.items()))
    return signs[1] - signs[-1], traces, dets


def euler_words():
    edges = {edge: 1 << j for j, edge in enumerate(combinations(range(5), 2))}

    @lru_cache(None)
    def finish(v, unused):
        if unused == 0:
            return int(v == 0)
        total = 0
        for u in range(5):
            if u == v:
                continue
            edge = edges[tuple(sorted((v, u)))]
            if unused & edge:
                total += finish(u, unused ^ edge)
        return total

    return 5 * finish(0, (1 << 10) - 1)


def cyclic(a, b):
    return (a + b) % 6


def dihedral(a, b):
    return (a % 3 + (-1)**(a // 3) * (b % 3)) % 3 + 3 * ((a // 3 + b // 3) % 2)


def main():
    complex_case()
    x, tx, dx = five_sets(latin_signs(cyclic))
    y, ty, dy = five_sets(latin_signs(dihedral))
    check((x, y) == (-14112, -18720))
    check(tx[:10] == ty[:10])
    check(euler_words() == 2640)
    check(ty[10] - tx[10] == 2640 * (y - x) == -12165120)
    check(all((dy[d] - dx[d]) % 72 == 0 for d in set(dx) | set(dy)))
    ratio = prod(Fraction(d)**((dy[d] - dx[d]) // 72) for d in set(dx) | set(dy))
    check(ratio > 1)
    print("Bernoulli moment difference coefficient:", Fraction(ty[10] - tx[10], 36 * 5**10))
    print("Ratio of determinant products to the power 1/72:", ratio)


if __name__ == "__main__":
    main()
