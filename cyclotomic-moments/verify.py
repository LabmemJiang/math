"""Exact checks for the loop formulas and the reductions at 41 and 109."""

from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def monodromy_coeffs(k, r):
    """Coefficients of minus the z^k term of the suffix series."""
    row = [(r + j) ** k for j in range(k + 1)]
    coeffs = []
    while row:
        coeffs.append(-row[0] / factorial(k))
        row = [b - a for a, b in zip(row, row[1:])]
    return coeffs


def magnus_yx(word, k):
    """Multiply 1+X, 1+Y or inverses, retaining just [YX^j], j <= k."""
    row = [0] * (k + 1)
    for letter in word:
        if letter == "B" or letter == "b":
            row[0] += 1 if letter == "B" else -1
        elif letter == "A":
            for j in range(k, 0, -1):
                row[j] += row[j - 1]
        else:  # a = A^{-1}, right divide by (1+X)
            for j in range(1, k + 1):
                row[j] -= row[j - 1]
    return row


def check_loops():
    cases = [(k, r) for r in (Fraction(1, 4), Fraction(-2, 7), Fraction(1, 2))
             for k in range(2, 9)]
    rows = {(k, r): monodromy_coeffs(k, r) for k, r in cases}
    require(rows[2, Fraction(1, 4)] ==
            [Fraction(-1, 32), Fraction(-3, 4), -1], "Catalan row")
    for row in rows.values():
        require(row[-1] == -1, "last column")
    # Independent evaluation as a sum of changes of branch after each B or b.
    changes = {(k, r, n): -(r + n)**k / factorial(k)
               for k, r in cases for n in range(-6, 7)}
    total = 0
    for size in range(7):
        for word in product("AaBb", repeat=size):
            suffix, terms = 0, []
            for letter in reversed(word):
                if letter in "Aa":
                    suffix += 1 if letter == "A" else -1
                else:
                    terms.append((1 if letter == "B" else -1, suffix))
            coords = magnus_yx(word, 8)
            for (k, r), row in rows.items():
                analytic = sum(sign * changes[k, r, n] for sign, n in terms)
                algebraic = sum(a * b for a, b in zip(row, coords) if b)
                require(analytic == algebraic, "loop monodromy", k, r, word)
                total += 1
    return total


def check_finite46():
    """Non-fifth powers and nonsingular linear terms."""
    require(all(41 % p for p in (2, 3, 5)) and pow(2, 10, 41) == 40 and
            pow(2, 4, 41) == 16, "reduction at 41")
    cert = []
    for k, a, row in [(2, -32, [7, 1, 28, 9]), (3, -1, [17, 11, 38, 19])]:
        terms = [(pow(16, j, 41)-a) % 41 for j in range(1, 5)]
        require(terms == row, "finite factors", k)
        b = prod(pow(x, j**(k-1) % 5, 41) for j, x in enumerate(terms, 1)) % 41
        cert.append((b, pow(b, 8, 41)))
    require(cert == [(37, 18), (20, 37)], "non-fifth powers", cert)
    for a, b in product(range(1, 5), repeat=2):
        u, v = (4-1)*a, (3-1)*b
        require((u*v*(3-4)) % 5 != 0, "singular Jacobian", a, b)
    return cert


def check_all_phases():
    """Exhaust the 5^5 possible phase vectors for conjugation and the log column."""
    count = 0
    half, twelfth = pow(2, -1, 5), pow(12, -1, 5)
    for q in product(range(5), repeat=5):
        # h sends the label j to 2j, and the value of the phase to 2q[j].
        conjugate = [2*q[(half*j) % 5] % 5 for j in range(5)]
        delta = [(q[j]-q[j-1]) % 5 for j in range(5)]
        # Coefficients of sum delta[j] exp(jz), before taking the log column.
        c = [sum(d*j**n for j, d in enumerate(delta))*pow(factorial(n), -1, 5) % 5
             for n in range(4)]
        require(c[0] == 0, "degree zero", q)
        # Multiply by 1-z/2+z^2/12+0*z^3, through degree three.
        rows = {2: c[2]-half*c[1], 3: c[3]-half*c[2]+twelfth*c[1]}
        for k in (2, 3):
            moment = sum(j**(k-1)*q[j] for j in range(5))
            other = sum(j**(k-1)*conjugate[j] for j in range(5))
            require((other-2**k*moment) % 5 == 0, "weight", k, q)
            require((factorial(k-1)*rows[k]+moment) % 5 == 0, "log column", k, q)
        count += 1
    return count


def check_certificate():
    """The reduction at 109 in Q(mu_108), including the next cubic layer."""
    l = 109
    require(all(l % d != 0 for d in range(2, 11)), "109 must be prime")
    require(pow(6, 108, l) == 1 and pow(6, 54, l) == l - 1 and pow(6, 36, l) != 1,
            "order of 6")
    i, w, z = (pow(6, d, l) for d in (27, 12, 36))
    require((i, w, z) == (33, 16, 63), "cyclotomic reduction")
    unit = [j for j in range(9) if j % 3]
    exps = [((j*j-1)//3) % 3 for j in unit]
    require(exps == [0, 1, 2, 2, 1, 0], "unit weights")
    bi = prod(pow(pow(z, j, l) - i, j, l) for j in range(3)) % l
    bm = prod(pow(1 + pow(w, j, l), e, l) for j, e in zip(unit, exps)) % l
    require(prod(1 + pow(w, j, l) for j in unit) % l == 1, "zero mass")
    cert = [(b, pow(b, 36, l)) for b in (bi, bm)]
    require(cert == [(69, 63), (87, 45)], "noncubes", cert)
    return cert


def v3(n):
    assert n > 0
    a = 0
    while n % 3 == 0:
        a += 1
        n //= 3
    return a


def check_weights():
    count = 0
    for r in list(range(1, 181)) + [3**a * t for a in range(5, 19) for t in (1, 2, 7)]:
        a = v3(r)
        m = 3**(a + 2)
        for x in range(-120, 121):
            require(pow(x, 2*r-1, 3) == x % 3, "odd moment", r, x)
            expected = 1 + r*(x*x-1) if x % 3 else 0
            require(pow(x, 2*r, m) == expected % m, "even moment", r, x)
            count += 1
    return count


def phase(word, m, b):
    """Simulate the two layers directly from each starting label."""
    d = [None]*m
    for start in range(m):
        j, t = start, 0
        for letter in word:
            if letter in 'Aa':
                j = (j + (1 if letter == 'A' else -1)) % m
            elif j == b:
                t += 1 if letter == 'B' else -1
        d[j] = t % m
    return d


def mod_frac(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def check_terminal():
    cases = [(3, Fraction(1, 4)), (9, Fraction(1, 2)),
             (5, Fraction(-2, 7)), (7, Fraction(1, 3))]
    k = 7
    matrices = {}
    for m, r in cases:
        matrices[m] = [[mod_frac(-factorial(n)*a, m)
                        for a in monodromy_coeffs(n, r)] for n in range(k+1)]
    count = 0
    for length in range(7):
        for word in product("AaBb", repeat=length):
            v = magnus_yx(word, k)
            for m, r in cases:
                d = phase(word, m, mod_frac(r, m))
                for n, row in enumerate(matrices[m]):
                    actual = sum(j**n * dj for j, dj in enumerate(d))
                    predicted = sum(a*b for a, b in zip(row, v))
                    require((actual - predicted) % m == 0, "terminal", word, m, n)
                    count += 1
    return count


def power(n):
    return 'A'*n if n >= 0 else 'a'*(-n)


def check_logarithm():
    """Construct words with the required difference phases at all terminal labels.

    The two translated positions j-b and j-b+1 are kept distinct even at the
    wraparound. This makes the comparison exact over Q before reduction.
    """
    total = 0
    for m, r in [(3, Fraction(1, 4)), (9, Fraction(1, 2)),
                 (5, Fraction(-2, 7)), (7, Fraction(1, 3))]:
        b = mod_frac(r, m)
        k = 12
        rows = [monodromy_coeffs(n, r) for n in range(k+1)]
        for a in range(1, 9):
            kappa = [(a*j*j + (a-1)*j + 1) % m for j in range(m)]
            parts = ['A']
            for j, c in enumerate(kappa):
                n = j-b
                parts += [power(-n), 'B'*c, power(n), power(-n-1), 'b'*c, power(n+1)]
            word = ''.join(parts)
            require(phase(word, m, b) == [(v-kappa[j-1]) % m for j, v in enumerate(kappa)],
                    "conjugation", m, a)
            # Compute log(word) as a linear combination of actual group powers.
            # Word carries A exponent one, so all truncations use L = k+1.
            L = k+1
            vals = [magnus_yx(word*s, k) for s in range(L+1)]
            coeff = [sum(Fraction((-1)**(j-1) * comb(j, s) * (-1)**(j-s), j)
                         for j in range(max(1, s), L+1)) for s in range(L+1)]
            v = [sum(c*d for c, d in zip(coeff, col)) for col in zip(*vals)]
            for n in range(1, k+1):
                actual = -factorial(n)*sum(c*d for c, d in zip(rows[n], v))
                expected = -n*sum((r+j-b)**(n-1)*d for j, d in enumerate(kappa))
                require(actual == expected, "log", m, a, n)
                require(mod_frac(actual, m) == (-n*sum(j**(n-1)*d
                        for j, d in enumerate(kappa))) % m, "log reduction", m, a, n)
                total += 1
    return total


if __name__ == "__main__":
    print("Loop monodromy checks:", check_loops())
    print("Non-fifth-power certificates at 41:", check_finite46())
    print("Exhaustive phase vectors at 5:", check_all_phases())
    print("Noncube certificates at 109:", check_certificate())
    print("Weight congruences (pairs r,x):", check_weights())
    print("Terminal label moment checks:", check_terminal())
    print("Truncated logarithm checks:", check_logarithm())
