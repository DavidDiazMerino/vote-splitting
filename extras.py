"""Small integer checks of the strengthened theorem. Compute pivotal orders
by adding the nonunit powers, then using symmetry in the unit block."""

from examples import orders, parts
from fractions import Fraction
from math import prod
from itertools import combinations


def check():
    tested = 0
    low = 0
    longer = 0
    for M in range(1, 13):
        for r in range(0, 6):
            groups = (
                [()] if not r else (b for B in range(2 * r, 19) for b in parts(B, r, 2))
            )
            for b in groups:
                B = sum(b)
                for t, p in enumerate(orders(M, b), 1):
                    v = (1 - p) / M
                    if t <= min(M, B):
                        n = M + 1
                        w = n - t
                        L = prod(range(w, w + r))
                        for k in range(1, r):
                            for S in combinations(b, k):
                                x = max(0, t - sum(S))
                                L += prod(range(x, x + k)) * prod(
                                    range(n - x, n - x + r - k)
                                )
                        assert 1 - p == Fraction(L, prod(range(n, n + r)))
                        low += 1
                    for s in range(M + 1):
                        m = M - s
                        a = B + s
                        if a == 0:
                            continue
                        c = min(t, m + 1, a, m + a + 1 - t)
                        assert v * (m + c) <= 1, (m, s, b, t)
                        assert (1 - m * v) * (m + c) >= c
                        assert (2 * m + 1) * (1 - m * v) >= c
                        tested += 1
                        longer += r + s > 5
    print(
        "extra-unit tests",
        tested,
        "more than five identities",
        longer,
        "low formula",
        low,
    )


if __name__ == "__main__":
    check()
