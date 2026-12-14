"""Exact checks for cyclotomic Fourier transforms and Hurwitz ranks."""

from functools import cache
from itertools import combinations
from math import factorial, gcd, lcm


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


@cache
def units(n):
    return tuple(x for x in range(n) if gcd(x, n) == 1)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def squarefree_terms(n, f):
    """Pairs h, mu(h) for h supported on primes dividing n but not f."""
    pairs = [(1, 1)]
    for p in divisors(n):
        if p > 1 and f % p and len(divisors(p)) == 2:
            pairs += [(p * a, -c) for a, c in pairs]
    return pairs


def divide_monic(poly, divisor):
    """Dense polynomial coefficients in increasing degree."""
    work = list(poly)
    deg = len(divisor) - 1
    quot = [0] * max(0, len(work) - deg)
    support = [(i, c) for i, c in enumerate(divisor[:-1]) if c]
    for j in reversed(range(len(quot))):
        a = work.pop()
        if a:
            quot[j] = a
            for i, c in support:
                work[j + i] -= a * c
    return quot, work


@cache
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        poly, rem = divide_monic(poly, cyclotomic(d))
        require(not any(rem), "division", n, d)
    require(len(poly) == len(units(n)) + 1, "degree", n)
    return tuple(poly)


def reduce_at_root(poly):
    """poly represents a sum of len(poly)-th roots with integer coefficients."""
    return divide_monic(poly, cyclotomic(len(poly)))[1]


def characters(n, m):
    """All characters, encoded as exponents of exp(2*pi*i/m), phi(n) | m."""
    group = units(n)
    chars = [{1 % n: 0}]
    for g in group:
        if g in chars[0]:
            continue
        reps = [1 % n]
        a = g
        while a not in chars[0]:
            reps.append(a)
            a = a * g % n
        step = len(reps)
        # Each extension solves step * chi(g) = chi(g^step) mod m.
        extended = []
        for chi in chars:
            require(chi[a] % step == m % step == 0, "extension", n, g)
            for j in range(step):
                angle = (chi[a] + m * j) // step
                extended.append({
                    t * u % n: (chi[t] + i * angle) % m
                    for t in chi for i, u in enumerate(reps)
                })
        chars = extended
    require(len({tuple(c[x] for x in group) for c in chars}) == len(group),
            "character count", n)
    for c in chars:
        require(all((c[x] + c[y] - c[x*y % n]) % m == 0
                    for x in group for y in group), "character law", n)
    return chars


def primitive(n, chi):
    for f in divisors(n):
        base = {a % f: v for a, v in chi.items()}
        if all(base[a % f] == v for a, v in chi.items()):
            require(set(base) == set(units(f)), "reduction", n, f)
            return f, base
    raise ArithmeticError("conductor")


def check_gauss(n):
    m = lcm(n, len(units(n)))
    counts = [0, 0, 0]
    parity = [0, 0]
    for chi in characters(n, m):
        f, star = primitive(n, chi)
        d = n // f
        parity[2 * chi[-1 % n] // m] += 1
        counts[0] += 1
        counts[1] += int(f != n)
        tau = [(star[u] + u * (m // f)) % m for u in units(f)]
        tau_poly = [0] * m
        for j in tau:
            tau_poly[j] += 1
        require(any(reduce_at_root(tau_poly)), "zero Gauss sum", n, f)
        terms = squarefree_terms(n, f)
        # The two Fourier coefficients are periodic in the frequency mod n.
        for t in range(n):
            diff = [0] * m
            for a in units(n):
                diff[(chi[a] + a * t * (m // n)) % m] += 1
            for h, sign in terms:
                step = d // h
                if t % step or (t // step) % f not in star:
                    continue
                shift = star[h % f] - star[(t // step) % f]
                for j in tau:
                    diff[(j + shift) % m] -= sign * step
            require(not any(reduce_at_root(diff)), "Gauss expansion", n, f, t, chi)
            counts[2] += 1
    require(n == 2 or parity[0] == parity[1], "parities", n)
    return counts


def rank(rows):
    """Integer elimination with gcd normalization, rank over Q."""
    pivots = {}
    for row in rows:
        row = list(row)
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            p = pivots[i]
            row = [p[i] * x - a * y for x, y in zip(row, p)]
            g = gcd(*row)
            if g > 1:
                row = [x // g for x in row]
    return len(pivots)


def cyclic_product(x, y, n):
    out = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[(i + j) % n] += a * b
    return out


def check_reflection(n, max_weight):
    # F_k(X) = P_k(X) / (2 (k-1)! (X-1)^k).
    # At nontrivial n-th roots, sum j X^j = n/(X-1), 0 <= j < n.
    numerator, inv = [1, 1], list(range(n))
    for j in range(1, max_weight):
        k = j + 1
        nxt = [0] * (len(numerator) + 1)
        for i, a in enumerate(numerator):
            nxt[i] += i * a
            nxt[i + 1] += (j - i) * a
        numerator = nxt
        inv = cyclic_product(inv, range(n), n)
        poly = cyclic_product(numerator, inv, n)
        values = {}
        for a in units(n):
            permuted = [0] * n
            for i, coeff in enumerate(poly):
                permuted[a * i % n] = coeff
            values[a] = reduce_at_root(permuted)
        for a, x in values.items():
            require(values[-a % n] == [(-1)**k * v for v in x],
                    "reflection parity", n, k, a)
        expected = int(k % 2 == 0) if n == 2 else len(units(n)) // 2
        require(rank(values.values()) == expected, "reflection rank", n, k)
        if k == 2 and n in (2, 4):
            scale = 2 * factorial(k - 1) * n**k
            # F_2(-1) = -1/4 and F_2(i) = -1/2.
            require(values[1] == [-scale // (8 // n)] + [0] * (len(units(n)) - 1),
                    "normalization", n, k)
    return max_weight - 1


def check_overlap(moduli):
    n = lcm(*moduli)
    rows = [[int(b % q == a) for b in units(n)]
            for q in moduli for a in units(q)]
    expected = sum((-1)**(s + 1) * len(units(gcd(*subset)))
                   for s in range(1, len(moduli) + 1)
                   for subset in combinations(moduli, s))
    require(rank(rows) == expected, "overlap", moduli)
    return expected


def check_fourier():
    """Exact rank of the character differences versus the conductor count."""
    count = 0
    for n in range(4, 81, 4):
        G = units(n)
        half = [a for a in G if 2*a < n]
        chars = characters(n, len(G))
        odd = n
        while odd % 2 == 0:
            odd //= 2
        gamma = [a for a in G if (a-1) % odd == 0]
        for sign in (1, -1):
            # Each column of summation over Gamma on the parity space
            # has one contribution per image of +a and of -a.
            trace = sum((int(t*a % n == a) + sign*int(t*a % n == n-a))
                        for a in half for t in gamma)
            number = 0
            for c in chars:
                if (1 if c[n-1] == 0 else -1) != sign:
                    continue
                f, _ = primitive(n, c)
                require(any(c[t] != 0 for t in gamma) == (f % 4 == 0),
                        "conductor 2-part", n, f)
                number += int(f % 4 == 0)
            require((len(half)-number)*len(gamma) == trace, "rank", n, sign)
            count += 1
    return count


def main():
    bounds = list(range(2, 25)) + [27, 30, 36, 40, 42, 48, 60, 72]
    totals = [sum(col) for col in zip(*(check_gauss(n) for n in bounds))]
    print("Characters, imprimitive, Fourier coefficients:", *totals)
    print("Reflection rank and parity checks:",
          sum(check_reflection(n, 8) for n in range(2, 49)))
    tests = [(2, 3, 4), (3, 4, 6, 12), (4, 8, 12, 18),
             (5, 7, 9), (8, 9, 12, 15), (6, 10, 15, 20, 30)]
    print("Ranks of rational row spaces:", *(check_overlap(qs) for qs in tests))
    print("Parity and relative rank:", check_fourier())
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
