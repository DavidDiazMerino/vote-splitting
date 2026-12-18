"""Recompute the cells, replay a cover, and check every final mixed coefficient.
The search executable and its pass/fail decisions are not used.
"""

from pathlib import Path
from itertools import combinations_with_replacement as multi
from math import comb, factorial, prod
import numpy as np
from chambers import chambers

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are enabled")


def replay(r):
    points, cells = chambers(r)
    print(
        "r =", r, "initial cells", len(cells), "initial images", len(points), flush=True
    )
    # PPL list uses sixtieths. Allow up to five further bits for midpoints.
    points = [tuple(z * 32 for z in v) for v in points]
    lines = iter(Path("cert", f"r{r}.txt").read_text().splitlines())
    while True:
        op, *meta = next(lines).split()
        if op == "end":
            assert list(map(int, meta)) == [len(cells), len(points)]
            assert next(lines, None) is None
            return points, cells
        assert op == "round" and int(meta[0]) == len(cells)
        mids = {}
        new = []
        for c in cells:
            i, j = map(int, next(lines).split())
            if i == j == -1:
                new.append(c)
                continue
            assert i < j and i in c and j in c
            if (i, j) not in mids:
                v = [a + b for a, b in zip(points[i], points[j])]
                assert all(x % 2 == 0 for x in v)
                mids[i, j] = len(points)
                points.append(tuple(x // 2 for x in v))
            # The two hulls cover the parent by transferring twice the
            # smaller barycentric coefficient to the midpoint.
            for drop in (i, j):
                new.append(tuple(x for x in c if x != drop) + (mids[i, j],))
        cells = new


def interpolate(vals):
    # Return coefficients multiplied by factorial(degree), exact Lagrange interpolation.
    d = len(vals) - 1
    out = [0] * (d + 1)
    for x, y in enumerate(vals):
        a = [(-1) ** (d - x) * comb(d, x) * y]
        for j in range(d + 1):
            if j != x:
                a = [t - j * u for t, u in zip([0] + a, a + [0])]
        for j, g in enumerate(a):
            out[j] += g
    return out


def verify(r):
    points, cells = replay(r)
    L = 1920
    assert all(0 <= j <= L for p in points for j in p)
    assert max(comb(r, k) ** 2 * L**r for k in range(r + 1)) < 2**63
    base = len(points)
    assert base**r < 2**63
    codes = np.fromiter(
        (sum(x * base**i for i, x in enumerate(v)) for c in cells for v in multi(c, r)),
        dtype=np.int64,
    )
    ids = np.unique(codes)
    print(
        "final hulls",
        len(cells),
        "images incl. midpoints",
        base,
        "tuples",
        len(codes),
        "distinct",
        len(ids),
        flush=True,
    )
    # Compute polynomials in n-(r+1) by sampling at r+1, ..., 2r+2 and interpolating.
    arr = range(r + 1, 2 * r + 3)
    target = interpolate(
        [(n - 1) * prod(range(n, n + r)) * L**r * factorial(r) ** 2 for n in arr]
    )
    weights = []
    for k in range(1, r):
        # Direct rising products on integer samples, first interpolate in z.
        cols = []
        for n in arr:
            vals = [
                (2 * n - 1)
                * prod(n * z + i for i in range(r - k))
                * prod(n * (1 - z) + i for i in range(k))
                for z in range(r + 1)
            ]
            cols.append(interpolate(vals))
        assert not any(c[0] for c in cols)
        for j in range(1, r + 1):
            weights.append(
                interpolate(
                    [
                        c[j] * factorial(j) * factorial(r - j) * L ** (r - j)
                        for c in cols
                    ]
                )
            )
    points = np.array(points, dtype=np.int64)
    weights = np.array(weights, dtype=object)
    assert all(type(u) is int for u in weights.flat)
    zero = [0] * (r + 2)
    for pos in range(0, len(ids), 16000):
        idx = ids[pos : pos + 16000]
        batch = np.stack([(idx // base**i) % base for i in range(r)])
        tab = points[batch]
        vals = []
        start = 0
        for k in range(1, r):
            end = start + comb(r, k)
            x = tab[:, :, start:end]
            # Polarization of z**j is the j-th elementary symmetric
            # polynomial divided by binomial(r,j).
            e = [1] + [0] * r
            for i in range(r):
                for h in range(i + 1, 0, -1):
                    e[h] = e[h] + e[h - 1] * x[i]
            for j in range(1, r + 1):
                vals.append(e[j].sum(axis=1))
            start = end
        assert start == 2**r - 2
        # The matrix multiplication uses arbitrary-precision Python ints.
        inputs = np.array(vals, dtype=object)
        assert type(inputs[0, 0]) is int
        gap = np.array(target, dtype=object) - inputs.T @ weights
        assert (gap >= 0).all(), (r, pos)
        assert (gap[:, 0] > 0).all(), (r, pos)
        zero = [a + int(b) for a, b in zip(zero, (gap == 0).sum(axis=0))]
    print("zeros per degree", zero, "all coefficients nonnegative", flush=True)


if __name__ == "__main__":
    for r in range(2, 6):
        verify(r)
