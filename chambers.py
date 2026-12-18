"""Enumerate the normalized clipped coordinates in each chamber, using exact PPL."""

from itertools import combinations
import ppl
from pathlib import Path
import sys


def chambers(r):
    # Section sum b_i = 1, with 0 <= d <= e and n = -d-e+1 >= 0.
    # Work in r+1 independent coordinates b_1,...,b_{r-1},d,e.
    vs = [ppl.Variable(i) for i in range(r + 1)]
    d, e = vs[-2:]
    b = vs[:-2] + [(-sum(vs[:-2]) + 1)]
    n = -d - e + 1
    pol = ppl.C_Polyhedron(r + 1, "universe")
    for test in [b[0] >= 0, d >= 0, e >= d, n >= 0] + [
        x <= y for x, y in zip(b, b[1:])
    ]:
        pol.add_constraint(test)
    subsets = [s for k in range(1, r) for s in combinations(range(r), k)]
    pieces = [pol]
    for s in subsets:
        for t in (d, e):
            f = sum(b[i] for i in s) - t
            new = []
            for p in pieces:
                # Cutting at an existing face leaves the entire polytope.
                if p.relation_with(f >= 0).implies(
                    ppl.Poly_Con_Relation.is_included()
                ) or p.relation_with(f <= 0).implies(
                    ppl.Poly_Con_Relation.is_included()
                ):
                    new.append(p)
                else:
                    other = ppl.C_Polyhedron(p)
                    p.add_constraint(f >= 0)
                    other.add_constraint(f <= 0)
                    new.extend((p, other))
            pieces = new
    cells = []
    for p in pieces:
        assert p.affine_dimension() == r + 1
        images = set()
        for v in p.minimized_generators():
            assert v.is_point()
            den = int(v.divisor())
            coords = [int(v.coefficient(z)) for z in vs]
            w = coords[:-2] + [den - sum(coords[:-2])]
            d0, e0 = coords[-2:]
            scale = den - d0 - e0
            assert scale >= 0
            if scale == 0:
                continue
            assert 60 % scale == 0
            images.add(
                tuple(
                    max(0, min(scale, sum(w[i] for i in s) - d0)) * (60 // scale)
                    for s in subsets
                )
            )
        assert images
        cells.append(sorted(images))
    vertices = sorted(set(v for cell in cells for v in cell))
    ids = {v: i for i, v in enumerate(vertices)}
    return vertices, sorted(tuple(ids[v] for v in cell) for cell in cells)


def save(r, folder):
    vs, cc = chambers(r)
    path = folder / f"r{r}.txt"
    with path.open("w") as f:
        print(len(vs), len(cc), file=f)
        for v in vs:
            print(*v, file=f)
        for c in cc:
            print(len(c), *c, file=f)
    print(r, len(vs), len(cc), flush=True)


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    folder.mkdir(exist_ok=True)
    for r in range(2, 6):
        save(r, folder)
