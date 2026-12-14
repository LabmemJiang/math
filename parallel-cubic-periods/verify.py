"""Integer certificates for the pencil of parallel sections.

Run with Python 3.9 or later. No external packages, file I/O or randomness.
Coefficients are in ascending order. The empty tuple represents zero.
"""
from math import prod, isqrt
from typing import NamedTuple


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def norm(f, p=0):
    v = [a % p if p else a for a in f]
    while v and not v[-1]:
        v.pop()
    return tuple(v)


def add(a, b, k=1, p=0):
    v = list(a) + [0] * max(0, len(b) - len(a))
    for i, z in enumerate(b):
        v[i] += k * z
    return norm(v, p)


def mul(a, b, p=0):
    v = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return norm(v, p)


def derivative(f):
    return norm(i*x for i, x in enumerate(f) if i)


def divmodp(a, b, p):
    require(bool(b), "zero divisor")
    v = [0] * max(0, len(a)-len(b)+1)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        j = len(a)-len(b)
        v[j] = a[-1] * inv % p
        a = add(a, (0,)*j+b, -v[j], p)
    return norm(v, p), a


def monic(a, p):
    return mul(a, (pow(a[-1], -1, p),), p)


def gcdp(a, b, p):
    a, b = norm(a, p), norm(b, p)
    while b:
        a, b = b, divmodp(a, b, p)[1]
    return monic(a, p)


def powpoly(a, n, f, p):
    z = (1,)
    while n:
        if n & 1:
            z = divmodp(mul(z, a, p), f, p)[1]
        a = divmodp(mul(a, a, p), f, p)[1]
        n //= 2
    return z


def degrees(f, p):
    """Remove all degree-k factors using gcd with x^(p^k)-x."""
    require(p > 1 and all(p % i for i in range(2, isqrt(p)+1)), ("not prime", p))
    a = norm(f, p)
    require(len(a) == len(f) and gcdp(a, derivative(a), p) == (1,),
            ("degree drop or repeated factor", f, p))
    a = monic(a, p)
    out = []
    x = (0, 1)
    for k in range(1, len(f)):
        if len(a) <= 1:
            break
        g = gcdp(a, add(powpoly(x, p**k, a, p), x, -1, p), p)
        require((len(g)-1) % k == 0, "factor count")
        out += [k]*((len(g)-1)//k)
        a, r = divmodp(a, g, p)
        require(not r, "exact quotient")
    require(a == (1,), "remaining factors")
    return tuple(out)


def poly_det(mat):
    """Leibniz expansion by subsets of used columns, over Z[t]."""
    partial = {0: (1,)}
    for row in mat:
        nxt = {}
        for mask, v in partial.items():
            for j, entry in enumerate(row):
                if not entry or (mask >> j) & 1:
                    continue
                sign = (-1)**bin(mask >> (j+1)).count("1")
                key = mask | (1 << j)
                nxt[key] = add(nxt.get(key, ()), mul(v, entry), sign)
        partial = nxt
    return partial.get((1 << len(mat))-1, ())


def integer_det(mat):
    """Fraction-free elimination, with row pivoting."""
    a = [list(row) for row in mat]
    n = len(a)
    sign, den = 1, 1
    for i in range(n-1):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            a[k], a[i] = a[i], a[k]
            sign *= -1
        for j in range(i+1, n):
            for k in range(i+1, n):
                t = a[i][i]*a[j][k] - a[j][i]*a[i][k]
                require(t % den == 0, "non-exact Bareiss division")
                a[j][k] = t // den
        den = a[i][i]
    return sign*a[-1][-1]


def resultant(f, g):
    m, n = len(f)-1, len(g)-1
    rows = []
    for h, k in ((f, n), (g, m)):
        rows += [(0,)*i + h[::-1] + (0,)*(k-1-i) for i in range(k)]
    return integer_det(rows)


class Test(NamedTuple):
    full: int
    almost: int
    transposition: int
    factorization: tuple


def symmetric(f, cert):
    n = len(f)-1
    a, b, c, ds = cert
    require(degrees(f, a) == (n,), "irreducibility")
    require(degrees(f, b) == (1, n-1), "long cycle")
    require(degrees(f, c) == ds and ds.count(2) == 1
            and all(d == 2 or d % 2 for d in ds), "transposition")
    print("S_%s tested at %s, %s and %s" % (n, a, b, c))


def pencil():
    diag = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]
    a = [[() for _ in diag] for _ in diag]
    for j, d in enumerate(diag):
        a[j][j] = (-d, 1)
    for i, j, c in [(i, i+1, 1) for i in range(7)] + [(7, 8, 11), (6, 9, 11)]:
        a[i][j] = a[j][i] = (-c,)
    return a


def restrict(a, k):
    """Restrict to v=k w, or to w=0 when k is None."""
    if k is None:
        return [row[:9] for row in a[:9]]
    z = [add(a[i][9], a[i][8], k) for i in range(8)]
    h = add(add(a[9][9], a[8][9], 2*k), a[8][8], k*k)
    return [a[i][:8]+[z[i]] for i in range(8)] + [z+[h]]


def verify_805():
    a = pencil()

    def disc(h):
        n = len(h)-1
        value = (-1)**(n*(n-1)//2) * resultant(h, derivative(h))
        q, rem = divmod(value, h[-1])
        require(rem == 0, "discriminant division")
        return q

    def delta(k):
        return disc(poly_det(restrict(a, k)))

    require([delta(k) % 19**2 for k in (2, 21)] == [19, 133], "simple parameter root")
    f = [poly_det([row[:8] for row in a[:8]]), poly_det(a)]
    d = [poly_det(restrict(a, k)) for k in (None, 0, 11, 22)]
    require([len(x)-1 for x in f+d] == [8, 10, 9, 9, 9, 9], "degrees")
    for h, ds in zip(f+d, [(2, 6), (1, 1, 2, 6)] + [(1, 2, 6)]*4):
        require(degrees(h, 11) == ds, "good 11-adic reductions")
    for h in d:
        for g, k in zip(f, [8, 9]):
            require(len(gcdp(h, g, 11)) == k+1, "common roots at 11")
    tests = [Test(19, 13, 17, (1, 2, 5)), Test(59, 97, 5, (1, 1, 2, 3, 3)),
             Test(5, 19, 59, (2, 7)), Test(13, 19, 23, (2, 7)),
             Test(17, 31, 5, (2, 7)), Test(3, 151, 41, (2, 7))]
    for h, cert in zip(f+d, tests):
        symmetric(h, cert)
    for h, prime, rem in zip(f, [59, 317], [7, 309]):
        require(disc(h) % prime**2 == prime*rem, "discriminant")
        require(len(gcdp(h, derivative(h), prime)) == 2, "node")
        print("discriminant modulo %s^2 = %s * %s" % (prime, rem, prime))
    for h, p, norms in zip(d, [19, 19, 41, 151], [(2, 3), (2, 13), (13, 35), (89, 33)]):
        require(degrees(h, p) == (1, 8), "signed test")
        linear = gcdp(h, (0, -1)+(0,)*(p-2)+(1,), p)
        r, rem = divmodp(monic(norm(h, p), p), linear, p)
        require(not rem and len(r) == 9, "octic")
        for g, expected in zip(f, norms):
            require(gcdp(h, g, p) == (1,), "coprime for signed test")
            u = resultant(r, g) % p
            require(u == expected and pow(u, (p-1)//2, p) == p-1, "nonsquare norm")
        print("signed octic at %s: %s" % (p, norms))
    ps = (17, 23, 31)
    counts = [[degrees(h, p).count(1) for h in d] for p in ps]
    require(counts == [[4, 1, 0, 0], [1, 0, 0, 1], [0, 0, 1, 3]], "fixed roots")
    require(len(set(tuple(i % 2 for i in col) for col in zip(*counts))) == 4,
            "pairwise distinct parity")
    require(9 + 8 + 3*(6+9) == 62, "rank")
    require(1+36+21 + (8+6)*36 + 27*9 == 805, "dimension")
    print("805: determinants, split types, two simple nodes, signs and traces OK")
    modulus = prod((3, 5, 11, 13, 17, 19, 23, 31, 41, 151))
    old = 2*modulus*prod(disc(g) for g in f)
    old *= prod(h[-1]*disc(h)*prod(resultant(h, g) for g in f) for h in d)
    second = 22+2*modulus
    require(second == 6116600957632 and old % 43 == 20, "old unramified groups")
    require((1+second**2) % 43 and delta(second) % 43**2 == 8*43, "new ramification")
    require(58+126*5+81*4 == 598+207*2 == 1012, "joint dimension")
    print("1012: simple parameter root at 19 and new ramification at 43 OK")


if __name__ == "__main__":
    verify_805()
