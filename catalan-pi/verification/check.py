"""Finite checks for the nine-sheeted cover. Python 3.9+, standard library."""
from collections import deque
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def kummer():
    # Rows are the exponents of Frobenius on the three cube roots d_j^(1/3).
    z = 3
    require((z*z + z + 1) % 13 == 0)
    roots = [pow(z, j, 13) for j in range(3)]
    rows = []
    for i in (5, 8):
        require((i*i + 1) % 13 == 0)
        d = [(1 - i*x) % 13 for x in roots]
        rows.append([roots.index(pow(y, 4, 13)) for y in d])
    require(rows == [[2, 0, 0], [2, 1, 2]])
    change = [(u-v) % 3 for u, v in zip(*rows)]
    require(change == [0, 2, 1])
    return [change[-l % 3] for l in range(3)]


# All 15 coefficients are retained, including the empty word.
words = [''.join(w) for h in range(4) for w in product('XY', repeat=h)]
unit = (1,) + (0,)*14
splits = [[(words.index(w[:j]), words.index(w[j:])) for j in range(len(w)+1)]
          for w in words]


def multiply(u, v):
    return tuple(sum(u[a]*v[b] for a, b in row) % 3 for row in splits)


def substitute(letter, sign):
    return tuple((sign**len(w)) % 3 if w == letter*len(w) and
                 (sign == -1 or len(w) <= 1) else 0 for w in words)


def compose(p, q):
    """First p, then q."""
    return tuple(q[j] for j in p)


def permutation(rule):
    return tuple(3*(x % 3) + (y % 3) for i in range(9)
                 for x, y in [rule(*divmod(i, 3))])


def verify():
    c = kummer()
    ident = tuple(range(9))
    a = permutation(lambda l, m: (l+1, m))
    b = permutation(lambda l, m: (l, m + (l == 1)))
    g = permutation(lambda l, m: (l, m+c[l]))
    inv = lambda p: tuple(p.index(i) for i in ident)
    target = compose(compose(compose(inv(g), a), g), inv(a))
    require(target == permutation(lambda l, m: (l, m+1)))
    generators = []
    for letter, pi in [('X', a), ('Y', b)]:
        pos, neg = (substitute(letter, s) for s in [1, -1])
        require(multiply(pos, neg) == multiply(neg, pos) == unit)
        generators.extend([(pi, pos), (inv(pi), neg)])

    # Traverse the joint image, with no cutoff on word length.
    start = (ident, unit)
    seen, todo = {start}, deque([start])
    witnesses = 0
    while todo:
        pi, mag = todo.popleft()
        if pi == target:
            witnesses += 1
            y, yx, yxx = [mag[words.index(w)] for w in ['Y', 'YX', 'YXX']]
            require((y, yx, yxx) == (0, 0, 1))
            require((5*pow(4, -1, 3)*yx+yxx) % 3 == 1)
        for q, v in generators:
            nxt = compose(pi, q), multiply(mag, v)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    sizes = len(seen), len({pi for pi, mag in seen}), witnesses
    require(sizes == (2187, 81, 27))
    print("Joint states, permutations, target states:", *sizes)
    print("Every target state has (Y, YX, YXX) = (0, 0, 1) modulo 3.")


if __name__ == "__main__":
    verify()
