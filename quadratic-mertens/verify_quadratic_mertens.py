"""Reproduce the two quadratic-field oscillation certificates with python-flint 0.9.0.

Run with Python 3 and python-flint installed. All endpoints of the sign
brackets are dyadic. No file or tabulated zero is an input.
"""
from flint import acb, acb_series, arb, ctx, dirichlet_char


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def character(q):
    return dirichlet_char(q, 1 if q == 1 else q - 1)


def theta(q, height):
    parity = int(q == 3)
    s = acb(arb(1) / 2, height)
    return ((s + parity) / 2).lgamma().imag + height / 2 * (arb(q) / arb.pi()).log()


def zero_count(q, cutoff, expected):
    """Certify the argument change along 2 -> 2+iT -> 1/2+iT."""
    chi = character(q)
    for j in range(128):
        center = arb(1) / 2 + arb(3 * (2 * j + 1)) / 512
        sigma = arb(center, arb(3) / 512)
        check(chi.l(acb(sigma, cutoff)).real > 0, f"horizontal segment {q}, {j}")
    t = arb(cutoff)
    value = chi.l(acb(arb(1) / 2, t))
    count = int(q == 1) + (theta(q, t) + value.arg()) / arb.pi()
    check(abs(count - expected) < arb(1) / 4, f"count {q}: {count}")


def hardy_sign(q, chi, t):
    s = acb(arb(1) / 2, t)
    h = acb(0, theta(q, t)).exp() * chi.l(s)
    check(h.imag.contains(0), f"nonreal Hardy value at {q}, {t}")
    if h.real > 0:
        return 1
    if h.real < 0:
        return -1
    raise ArithmeticError(f"indeterminate sign at {q}, {t}")


def isolate(q, cutoff, expected):
    zero_count(q, cutoff, expected)
    chi = character(q)
    roots = []
    prev = hardy_sign(q, chi, arb(0))
    for j in range(1, 8 * cutoff + 1):
        right = arb(j) / 8
        sign = hardy_sign(q, chi, right)
        if sign != prev:
            left = arb(j - 1) / 8
            for _ in range(53):
                middle = (left + right) / 2
                if hardy_sign(q, chi, middle) == prev:
                    left = middle
                else:
                    right = middle
            roots.append(arb((left + right) / 2, (right - left) / 2))
        prev = sign
    check(len(roots) == expected, f"missing zeros of conductor {q}")
    print(f"T={cutoff}, q={q}, count={len(roots)}", flush=True)
    return roots


def smooth_witness(q, cutoff, counts, tests):
    roots = isolate(1, cutoff, counts[0]) + isolate(q, cutoff, counts[1])
    roots.sort(key=lambda t: t.mid())
    check(all(a < b for a, b in zip(roots, roots[1:])), "overlapping enclosures")
    chi = character(q)
    pi = arb.pi()
    sums = [arb(0) for _ in tests]
    for gamma in roots:
        rho = acb(arb(1) / 2, gamma)
        s = acb_series([rho, 1])
        derivative = (s.zeta() * s.dirichlet_l(chi))[1]
        check(not derivative.contains(0), "uncertain derivative")
        x = gamma / cutoff
        check(0 < x < 1, "root outside window")
        weight = (1 - x) * (pi * x).cos() + (pi * x).sin() / pi
        term = 2 * weight / (rho * derivative)
        for j, (time, _, _) in enumerate(tests):
            phase = acb(0, gamma * arb(time)).exp()
            sums[j] += (term * phase).real
    for (time, low, high), total in zip(tests, sums):
        check(arb(low) < total < arb(high), f"witness failed at {time}: {total}")
        print(f"q={q}, y={time}, sum={total.str(17)}", flush=True)


def main():
    ctx.prec = 112
    ctx.cap = 2
    smooth_witness(3, 340, (163, 221), [
        ("84.5043", "1.37255770", "1.37255772"),
        ("1560.5100", "-1.43395623", "-1.43395620"),
    ])
    smooth_witness(5, 350, (169, 258), [
        ("139938.0163", "1.05477394", "1.05477397"),
        ("148101.9494", "-1.04982874", "-1.04982870"),
    ])


if __name__ == "__main__":
    main()
