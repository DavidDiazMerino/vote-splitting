"""Exact small games. Count orders by the *identity* that crosses each quota.
The certificate uses unit pivots instead. No chamber or polynomial code is used.
"""

from itertools import combinations
from math import comb, factorial as fac, prod
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")


def orders(m, b):
    W = m + sum(b)
    r = len(b)
    D = fac(m + r)
    diff = [0] * (W + 2)
    for i, w in enumerate(b):
        others = b[:i] + b[i + 1 :]
        for k in range(r):
            for S in combinations(others, k):
                p = sum(S)
                for j in range(m + 1):
                    mult = comb(m, j) * fac(j + k) * fac(m + r - j - k - 1)
                    diff[p + j + 1] += mult
                    diff[p + j + w + 1] -= mult
    acc = 0
    for t in range(1, W + 1):
        acc += diff[t]
        yield Fraction(acc, D)


def unit_formula(m, b, t):
    n = m + 1
    r = len(b)
    d = t - n
    u = 0
    for k in range(1, r):
        for S in combinations(b, k):
            x = min(n, max(0, sum(S) - d))
            u += prod(range(n - x, n - x + k)) * prod(range(x, x + r - k))
    return Fraction(u, prod(range(n, n + r)))


def parts(a, r, lo=1):
    if r == 1:
        if a >= lo:
            yield (a,)
    else:
        for i in range(lo, a // r + 1):
            for tail in parts(a - i, r - 1, i):
                yield (i,) + tail


def run():
    totals = [0] * 6
    bands = 0
    tight = 0
    for m in range(11):
        for a in range(1, 19):
            pre = list(orders(m, (a,)))
            for r in range(1, 6):
                for b in parts(a, r):
                    for t, post in enumerate(orders(m, b), 1):
                        totals[r] += 1
                        orig = pre[t - 1]
                        assert orig == Fraction(min(m + 1, t, a, m + a + 1 - t), m + 1)
                        if m + 1 <= t <= a:
                            bands += 1
                            assert post + unit_formula(m, b, t) == 1
                        gap = (2 * m + 1) * post - (m + 1) * orig
                        assert gap >= 0
                        eq = (
                            m == 0
                            or (m == 1 and r == 2 and b[0] == b[1] == t - 1)
                            or (m >= 2 and r == t == m + 1 and a == r)
                        )
                        assert (gap == 0) == eq, (m, b, t, post, orig)
                        tight += eq
    print(
        "counts for r=1..5",
        totals[1:],
        "total",
        sum(totals),
        "band",
        bands,
        "equalities",
        tight,
    )
    for m, b, t in [
        (3, (1, 1, 1, 1), 4),
        (7, (2, 2, 2, 2), 8),
        (8, (1, 2, 2, 2, 2), 9),
    ]:
        print(
            m,
            b,
            t,
            "pre",
            list(orders(m, (sum(b),)))[t - 1],
            "post",
            list(orders(m, b))[t - 1],
            "retention bound",
            Fraction(m + 1, 2 * m + 1),
        )


if __name__ == "__main__":
    run()
