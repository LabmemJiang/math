"""Rational checks of both one-sided tests in The statistical restricted isometry
threshold for unit norm tight frames. Run with Python 3.9 or later.
"""

from fractions import Fraction as F
from functools import lru_cache

n, m, k = 8, 4, 2
p, c, d = F(k, n), F(n, m), F(1, 4)
indices = tuple(range(n))


def check(condition):
    if not condition:
        raise ArithmeticError("finite identity or estimate failed")


def dot(u, v):
    return sum((x*y for x, y in zip(u, v)), F(0))


def test(blocks, sign):
    # Each vector spans one rank-one block of Q, with disjoint supports.
    check(len(blocks) == m and sum(map(len, blocks)) == n)
    z, t = 1 + F(sign, 2), F(sign, 2)
    B0 = (1 - 2*p)*z - 1 + c*p
    check(t*t*(1-p) == p*z*(c-z))
    G = [[F(0)]*n for _ in indices]
    groups = []
    start = 0
    for u in blocks:
        group = tuple(range(start, start+len(u)))
        groups.append(group)
        for i in group:
            for j in group:
                G[i][j] = c*u[i-start]*u[j-start]/dot(u, u)
        start += len(u)
    for i in indices:
        for j in indices:
            check(dot(G[i], G[j]) == c*G[i][j])

    def cut(x):
        return F(sign*(z-x) < d)

    def resolvent(x):
        return F(0) if cut(x) else 1/(z-x)

    @lru_cache(None)
    def data(mask):
        E, R = ([[F(0)]*n for _ in indices] for _ in range(2))
        count = error = F(0)
        pole = False
        for group in groups:
            selected = [i for i in group if mask & (1 << i)]
            if not selected:
                continue
            lam = sum(G[i][i] for i in selected)
            pole |= lam == z
            mult = len(selected)-1
            count += cut(lam) + mult*cut(0)
            error += cut(lam)*(c-z-lam) + mult*cut(0)*(c-z)
            for H, f in ((E, cut), (R, resolvent)):
                for i in selected:
                    for j in selected:
                        H[i][j] = (i == j)*f(0) + (f(lam)-f(0))*G[i][j]/lam
        return E, R, count, error, pole

    rho = e = ea = v = loss = F(0)
    pairs = poles = 0
    for mask in range(1 << n):
        E, R, count, error, pole = data(mask)
        poles += pole
        size = sum(bool(mask & (1 << i)) for i in indices)
        weight = p**size * (1-p)**(n-size) / n
        rho += weight*count
        e -= weight*error
        for i in indices:
            if mask & (1 << i):
                continue
            pairs += 1
            ET, RT = data(mask | (1 << i))[:2]
            u = [dot(row, G[i]) for row in R]
            w = [dot(row, G[i]) for row in E]
            a, b = z - G[i][i] - dot(G[i], u), RT[i][i]
            u[i] = F(1)
            check(a*b == 1-dot(ET[i], u)+dot(RT[i], w))
            check(a-2*t+t*t*b == b*(a-t)**2 - (a-2*t)*(a*b-1))
            check(sign*b >= 0)
            ea += weight*a/(1-p)
            v += weight*b/(1-p)
            loss += weight*abs(a*b-1)/(1-p)
    check(pairs == n*2**(n-1))
    check((1-p)*ea == B0 + p*z*(z-c)*v + e)
    check(abs(e) <= c*rho)
    A0 = z+c+c*c/d
    # L0 = 18 + 16/sqrt(3). Using 26 < L0 makes these tests stronger.
    lower = 2*(1+c/d) + c/d
    gap = 2*(1-p)*abs(t) - sign*B0
    check(loss**2 <= lower**2*rho)
    check(gap > 0 and rho*(c+(1-p)*(A0+2*abs(t))*lower)**2 >= gap**2)
    return pairs, poles, rho


if __name__ == "__main__":
    examples = (((1, 1),)*4,
                ((1,), (1, 2, -1), (2, 1), (1, -1)),
                ((1, 1, 1, 1), (1, -1), (1,), (1,)))
    for j, blocks in enumerate(examples, 1):
        for sign in (-1, 1):
            pairs, poles, rho = test(blocks, sign)
            if j == 3:
                check(poles > 0)
            print(f"case {j}, sign {sign:+}, pairs {pairs}, pole masks {poles}, rho {rho}")
    print("All rational checks passed.")
