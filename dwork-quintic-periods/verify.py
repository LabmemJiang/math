"""Point and character counts for the Dwork quintic. Python 3.9+, standard library."""
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("certificate mismatch")


def field(p, d=0, base=0):
    """Encode x+y sqrt(d) by x+p*y. Products of nonzero elements use logs."""
    q = p * p if d else p
    check(all(p % j for j in range(2, isqrt(p) + 1)))
    check(not d or pow(d, (p - 1) // 2, p) == p - 1)
    minus = [[(x - y) % p + p * ((x // p - y // p) % p)
              for y in range(q)] for x in range(q)]

    def mul(x, y):
        v, u = divmod(x, p)
        b, a = divmod(y, p)
        return (u * a + d * b * v) % p + p * ((u * b + v * a) % p)

    for g in ([base] if base else range(2, q)):
        powers = [1]
        for _ in range(q - 2):
            powers.append(mul(g, powers[-1]))
        if len(set(powers)) == q - 1 and mul(g, powers[-1]) == 1:
            logs = [-1] * q
            for j, x in enumerate(powers):
                logs[x] = j
            return q, minus, powers, logs
    raise ArithmeticError("invalid generator")


def boundary(q, minus, logs, v):
    """Count homogeneous lifts with a nonempty set of zero coordinates."""
    total = [0] * 5
    add = [minus[minus[0][x]] for x in range(q)]
    for c in set(v):
        for allow_zero in (False, True):
            row = [[0] * q for _ in range(5)]
            row[0][0] = 1
            for e in v:
                new = [[0] * q for _ in range(5)]
                options = [(add[x], (e - c) * logs[x] % 5)
                           for x in range(0 if allow_zero and e == c else 1, q)]
                for j, items in enumerate(row):
                    for s, count in enumerate(items):
                        if count:
                            for plus, h in options:
                                new[(j + h) % 5][plus[s]] += count
                row = new
            for j in range(5):
                total[j] += row[j][0] * (1 if allow_zero else -1)
    check(all(x % (q - 1) == 0 for x in total))
    return [x // (q - 1) for x in total]


def torus(p, q, minus, powers):
    """Count ordered pairs by sum, product and log difference modulo 5."""
    n = q - 1
    pairs = [[None] * q for _ in range(n)]
    groups = [[] for _ in range(n)]
    for i, x in enumerate(powers):
        add = minus[minus[0][x]]
        for j, y in enumerate(powers):
            s, a, e = add[y], (i + j) % n, (i - j) % 5
            if pairs[a][s] is None:
                pairs[a][s] = []
                groups[a].append((s, pairs[a][s]))
            pairs[a][s].append(e)
    counts = [[0] * 5 for _ in range(5)]
    targets = [minus[(-10) % p][powers[-j]] for j in range(n)]
    for a, entries in enumerate(groups):
        for b in range(a + 1):
            sub = minus[targets[(a + b) % n]]
            right = pairs[b]
            for s, first in entries:
                second = right[sub[s]]
                if second is not None:
                    for e in first:
                        for f in second:
                            counts[e][f] += 1
                            if a != b:
                                counts[f][e] += 1
    return ([sum(row) for row in counts],
            [sum(counts[i][(j - i) % 5] for i in range(5)) for j in range(5)])


def main():
    modulus = 7 * 13 * 61 * 101
    check(modulus == 560651)
    for p, d, expect, coeff in [(7, 3, [5, 445], -210), (13, 2, [-85, -3305], 5265)]:
        traces = []
        for u in (0, d):
            q, minus, powers, _ = field(p, u)
            count = sum(torus(p, q, minus, powers)[0])
            traces.append(((q - 1) ** 4 - 1) // q - count)
            print(q, count, traces[-1], flush=True)
        check(traces == expect and traces[0] ** 2 - traces[1] == 2 * coeff)
        check(coeff % p == 0 and coeff % (p * p) and traces[0] % p)
    check(1 - 5 - 210 - 5 * 343 + 343 ** 2 == 115720)
    check(4 - 15 - 420 - 5 * 343 == -2146)
    expected = {
        61: [(2, 0), (-3, 0)], 101: [(12, 5), (2, -10)],
        361: [(-28, -15), (-28, 5)], 841: [(-38, 0), (-53, 0)]
    }
    for p, d, g in [(61, 0, 2), (101, 0, 2), (19, 2, 21), (29, 2, 33)]:
        q, minus, powers, logs = field(p, d, g)
        both = torus(p, q, minus, powers)
        check(sum(both[0]) == sum(both[1]))
        t0 = ((q - 1) ** 4 - 1) // q - sum(both[0])
        if d:
            check(t0 == {19: 9289, 29: -43281}[p] and t0 % p)
        print("invariant", q, t0, flush=True)
        for j, v in enumerate([(1, -1, 0, 0, 0), (1, -1, 1, -1, 0)]):
            interior = both[j]
            edge = boundary(q, minus, logs, v)
            for row in (interior, edge):
                check(row[1] == row[4] and row[2] == row[3])
            a, b, c = [interior[i] + edge[i] for i in range(3)]
            x, y = expected[q][j]
            check((c - a, c - b) == (x * q, y * q))
            u, w = x * x + y * y - 4 * q, 2 * x * y - y * y
            check(u % p or w % p)
            norm = u * u - u * w - w * w
            if q == 101:
                check(norm == [68525, 28400][j])
            print(q, "AB"[j], interior[:3], edge[:3], (x, y), (u, w), norm, flush=True)
    data = [tuple((-2 + modulus * m) % p for p in (19, 29))
            for m in (0, 19, -116, -97)]
    check(data == [(17, 27), (17, 0), (0, 27), (0, 0)])
    print("All counts verified.")


if __name__ == "__main__":
    main()
