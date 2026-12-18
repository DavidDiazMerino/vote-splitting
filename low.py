"""Low quotas with w = m+1-t and t >= r+1. Check all mixed coefficients."""

from verify import interpolate
from itertools import (
    combinations as choose,
    combinations_with_replacement as multi,
    product,
)
from math import comb, factorial, prod
import ppl
import numpy as np


def low(r):
    b = [ppl.Variable(i) for i in range(r)]
    p = ppl.C_Polyhedron(r, "universe")
    for test in [b[0] >= 0, b[-1] <= 1, sum(b) >= 1] + [
        x <= y for x, y in zip(b, b[1:])
    ]:
        p.add_constraint(test)
    subsets = [s for k in range(1, r) for s in choose(range(r), k)]
    pieces = [p]
    for s in subsets:
        f = -sum(b[i] for i in s) + 1
        new = []
        for p in pieces:
            if any(
                p.relation_with(t).implies(ppl.Poly_Con_Relation.is_included())
                for t in (f >= 0, f <= 0)
            ):
                new.append(p)
            else:
                q = ppl.C_Polyhedron(p)
                p.add_constraint(f >= 0)
                q.add_constraint(f <= 0)
                new.extend((p, q))
        pieces = new
    cells = []
    for p in pieces:
        vs = set()
        assert p.affine_dimension() == r
        for g in p.minimized_generators():
            assert g.is_point()
            d = int(g.divisor())
            assert 60 % d == 0
            vs.add(
                tuple(
                    max(0, d - sum(int(g.coefficient(b[i])) for i in s)) * (60 // d)
                    for s in subsets
                )
            )
        cells.append(sorted(vs))
    V = sorted(set.union(*map(set, cells)))
    return V, sorted(tuple(V.index(v) for v in c) for c in cells)


def rise(x, j):
    return prod(range(x, x + j))


def weights(r, L):
    F = factorial(r)

    def coeff(f):
        M = [
            interpolate([f(t, w) for t in range(r + 1, 2 * r + 3)])
            for w in range(r + 2)
        ]
        return [v for a in zip(*M) for v in interpolate(a)]

    target = coeff(
        lambda t, w: (
            ((t + w - 1) * rise(t + w, r) - (2 * t + w - 1) * rise(w, r)) * F**2 * L**r
        )
    )
    W = []
    for k in range(1, r):
        for j in range(1, r + 1):

            def term(t, w):
                v = [
                    (2 * t + w - 1) * rise(t * h, k) * rise(w + t * (1 - h), r - k)
                    for h in range(r + 1)
                ]
                assert v[0] == 0
                return (
                    interpolate(v)[j] * factorial(j) * factorial(r - j) * L ** (r - j)
                )

            W.append(coeff(term))
    selected = [i for i, y in enumerate(target) if y or any(v[i] for v in W)]
    return (
        np.array(target, dtype=object)[selected],
        np.array(W, dtype=object)[:, selected],
        list(map(lambda i: divmod(i, r + 2), selected)),
    )


def gaps(r, points, tups, L):
    t, W, sel = weights(r, L)
    assert all(type(u) is int for u in W.flat)
    assert max(comb(r, k) ** 2 * L**r for k in range(r + 1)) < 2**63
    assert all(0 <= u <= L for v in points for u in v)
    table = np.array(points, dtype=np.int64)[np.array(tups).T]
    vals = []
    off = 0
    for k in range(1, r):
        end = off + comb(r, k)
        x = table[:, :, off:end]
        e = [1] + [0] * r
        for i in range(r):
            for h in range(i + 1, 0, -1):
                e[h] = e[h] + e[h - 1] * x[i]
        for j in range(1, r + 1):
            vals.append(e[j].sum(axis=1))
        off = end
    return t - np.array(vals, dtype=object).T @ W, sel


def check_rays(r, V, C):
    # Homogeneous coordinates y_1,...,y_r,scale. Intersect the ordered
    # cube simplex with sum y_i >= 1, then cut along all subset planes.
    from crosscheck import simple, dot, rank

    forms = [
        tuple(int(i == j) - int(i == j - 1) for i in range(r + 1)) for j in range(r + 1)
    ] + [(1,) * r + (-1,)]
    rays = {(0,) * (r - j) + (1,) * j + (u,) for j in range(1, r + 1) for u in (1, j)}
    cells = [rays]
    subsets = [s for k in range(1, r) for s in choose(range(r), k)]
    for s in subsets:
        f = tuple(int(i in s) for i in range(r)) + (-1,)
        new = []
        for cell in cells:
            p = {a for a in cell if dot(f, a) > 0}
            q = {a for a in cell if dot(f, a) < 0}
            if not p or not q:
                new.append(cell)
                continue
            mid = cell - p - q
            for a, b in product(p, q):
                if rank([c for c in forms if not dot(c, a) and not dot(c, b)]) == r - 1:
                    mid.add(
                        simple(
                            tuple(dot(f, a) * y - dot(f, b) * x for x, y in zip(a, b))
                        )
                    )
            new.extend((p | mid, q | mid))
        forms.append(f)
        cells = new

    def coords(a):
        assert a[-1] > 0 and 60 % a[-1] == 0
        return tuple(
            max(0, a[-1] - sum(a[i] for i in s)) * (60 // a[-1]) for s in subsets
        )

    assert sorted(sorted({coords(a) for a in cell}) for cell in cells) == sorted(
        [V[i] for i in c] for c in C
    )


def direct(r, L, sel):
    # A second construction of the coefficient table, by multiplying
    # linear factors in X = t-r-1, w and h over the integers.
    from collections import Counter

    one = Counter({(0, 0, 0): 1})
    X = Counter({(1, 0, 0): 1})
    w = Counter({(0, 1, 0): 1})
    h = Counter({(0, 0, 1): 1})

    def add(*terms):
        p = Counter()
        for c, q in terms:
            for a, b in q.items():
                p[a] += b * c
        return p

    def mul(p, q):
        z = Counter()
        for a, b in p.items():
            for i, j in q.items():
                z[tuple(x + y for x, y in zip(a, i))] += b * j
        return z

    def D(p, d):
        v = one
        for i in range(d):
            v = mul(v, add((1, p), (i, one)))
        return v

    t = add((r + 1, one), (1, X))
    n = add((1, t), (1, w))
    F = add((1, n), (1, t), (-1, one))
    m = add((1, n), (-1, one))
    target = add((1, mul(m, D(n, r))), (-1, mul(F, D(w, r))))
    z = mul(t, h)
    U = add((1, n), (-1, z))
    table = [mul(F, mul(D(z, k), D(U, r - k))) for k in range(1, r)]
    assert all(
        (i, j) in sel for p in [target] + table for (i, j, l), v in p.items() if v
    )
    assert all(l != 0 for p in table for (i, j, l), v in p.items() if v)
    T, W, _ = weights(r, L)
    assert [
        target[i, j, 0] * factorial(r + 1) ** 2 * factorial(r) ** 2 * L**r
        for i, j in sel
    ] == T.tolist()
    assert [
        [
            p[i, j, l]
            * factorial(r + 1) ** 2
            * factorial(r)
            * factorial(l)
            * factorial(r - l)
            * L ** (r - l)
            for i, j in sel
        ]
        for p in table
        for l in range(1, r + 1)
    ] == W.tolist()


if __name__ == "__main__":
    for r in range(2, 6):
        V, C = low(r)
        check_rays(r, V, C)
        keys = sorted({x for c in C for x in multi(c, r)})
        gap, sel = gaps(r, V, keys, 60)
        direct(r, 60, sel)
        assert (gap >= 0).all() and (gap[:, sel.index((0, 0))] > 0).all()
        print(
            "low",
            r,
            "images",
            len(V),
            "cells",
            len(C),
            "tuples",
            len(keys),
            "all coefficients nonnegative, positive constants",
        )
