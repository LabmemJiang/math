"""Reproduce Appendix A and check the final rational bound in Theorem 1.1."""

from fractions import Fraction
from itertools import accumulate
from math import isqrt

N = 86921


def degrees(p):
    if p <= 3:
        return (1,)
    if p % 3 == 2:
        return (1, 2)
    if pow(2, (p-1)//3, p) == 1:
        return (1, 1, 1)
    return (3,)


# Multiply by each prime ideal factor in descending index order.
prime = [True] * (N+1)
b = [0] * (N+1)
b[1] = 1
for p in range(2, N+1):
    if not prime[p]:
        continue
    for k in range(p*p, N+1, p):
        prime[k] = False
    for f in degrees(p):
        norm = p**f
        for n in range(N//norm, 0, -1):
            b[n*norm] -= b[n]


def terms(step):
    r = isqrt((N-1)//step)
    return [(step*j*(3*j-1)//2, -1 if j % 2 else 1)
            for j in range(-r, r+1)]


# Expand the two pentagonal series, then invert the zeta coefficients.
a = [0] * (N+1)
right = terms(18)
for u, sign in terms(6):
    for v, other in right:
        n = 1 + u + v
        if n <= N:
            a[n] += sign * other

c = [0] * (N+1)
for d in range(1, N+1):
    for n in range(d, N+1, d):
        c[n] += a[d]

inverse = [0] * (N+1)
inverse[1] = 1
for d in range(1, N+1):
    for h in range(2, N//d+1):
        inverse[d*h] -= inverse[d] * c[h]

if inverse != b:
    raise ArithmeticError("The two coefficient arrays disagree.")

M = list(accumulate(b))
indices = (42957, 42958, 86920, 86921)
if tuple(M[n] for n in indices) != (-244, -247, 280, 283):
    raise ArithmeticError("Unexpected Mertens sums.")

# Use pi < 22/7 and the square-root brackets from the proof.
x, y = Fraction("42958.5"), Fraction("86921.5")
x_upper, y_upper = Fraction("207.265"), Fraction("294.825")
if not (207**2 < x < x_upper**2 and 294**2 < y < y_upper**2):
    raise ArithmeticError("Invalid square-root brackets.")
if 4 * Fraction(22, 7)**3 >= 125:
    raise ArithmeticError("Invalid bound for the residue constant.")

change = M[86921] - M[42958]
error_bound = Fraction(125, 207) + Fraction(125, 294)
numerator = Fraction("528.97")
denominator = x_upper + y_upper
if not change - error_bound > numerator > Fraction("1.053") * denominator:
    raise ArithmeticError("The rational lower bound failed.")

for n in indices:
    print(f"M_K({n}) = {M[n]}")
print(f"All {N} coefficients verified.")
print("Certified lower bound > 1.053")
