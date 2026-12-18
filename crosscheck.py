"""Second geometry implementation via integer extreme rays of a cone.
Intersect opposite-sign neighboring rays at each new cut. Two rays span
a 2-face exactly when their common active normals have rank D-2.
"""

from chambers import chambers
from itertools import combinations as C, product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O")


def simple(v):
    g = gcd(*v)
    return tuple(a // g for a in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def rank(vs):
    if not vs:
        return 0
    a, *vs = vs
    k = next((i for i, x in enumerate(a) if x), None)
    if k == None:
        return rank(vs)
    return 1 + rank([tuple(a[k] * y - x * b[k] for x, y in zip(a, b)) for b in vs])


def fan(r):
    D = r + 2

    def v(S, j):
        return tuple(int(i in S) for i in range(r)) + (-1 + j, -j)

    n = (1,) * r + (-1, -1)
    forms = [
        tuple(int(i == j) - int(i == j - 1) for i in range(D)) for j in range(r)
    ] + [(0,) * r + (1, 0), (0,) * r + (-1, 1), n]
    rays = set()
    for j in range(r):
        for d, e in [(0, 0), (0, 2), (1, 1)]:
            rays.add(simple((0,) * j + (2,) * (r - j) + ((r - j) * d, (r - j) * e)))
    cells = [rays]
    for k in range(1, r):
        for S in C(range(r), k):
            for j in (0, 1):
                f = v(S, j)
                new = []
                for cell in cells:
                    p = {a for a in cell if dot(f, a) > 0}
                    q = {a for a in cell if dot(f, a) < 0}
                    if not p or not q:
                        new.append(cell)
                        continue
                    middle = cell - p - q
                    for a, b in product(p, q):
                        if (
                            rank([c for c in forms if not dot(c, a) and not dot(c, b)])
                            >= D - 2
                        ):
                            middle.add(
                                simple(
                                    tuple(
                                        dot(f, a) * y - dot(f, b) * x
                                        for x, y in zip(a, b)
                                    )
                                )
                            )
                    new.extend([middle | p, middle | q])
                forms.append(f)
                cells = new
    return cells, forms


def check(r):
    cells, _ = fan(r)
    images = []
    for cell in cells:
        points = set()
        for a in cell:
            n = sum(a[:r]) - sum(a[r:])
            assert n >= 0
            if n == 0:
                continue
            vals = [
                60 * max(0, min(n, sum(a[i] for i in S) - a[r]))
                for k in range(1, r)
                for S in C(range(r), k)
            ]
            assert all(v % n == 0 for v in vals)
            points.add(tuple(v // n for v in vals))
        images.append(sorted(points))
    V, H = chambers(r)
    assert sorted(images) == sorted([V[i] for i in h] for h in H)
    print(r, len(images), "cells agree exactly")


if __name__ == "__main__":
    for r in range(2, 6):
        check(r)
